import Mathlib.Tactic.Ring
/-
Carry: общий автомат переносов линейных форм (B2/C4).
Множители M (список), состояние t (список той же длины),
переход по цифре d: t'_i = (t_i + d*M_i)/10, разрешён iff
(t_i + d*M_i) % 10 ≠ 7 для всех i. Инвариант t_i ≤ M_i (B2: ≤k≤14;
C4: t_i < M_i при старте с нуля — здесь доказан ≤).
Замыкание BFS-чекер Bool. Чистый Lean.
-/

abbrev State := List ℕ

def step (M : List ℕ) (t : State) (d : ℕ) : Option State :=
  if (M.zip t).all (fun p => (p.2 + d * p.1) % 10 != 7)
  then some ((M.zip t).map fun p => (p.2 + d * p.1) / 10)
  else none

theorem step_length {M t d s} (h : step M t d = some s) :
    s.length = min M.length t.length := by
  unfold step at h
  split at h
  · injection h with h; rw [← h]; simp
  · contradiction

/-- Инвариант: t_i ≤ M_i сохраняется, если d ≤ 9. -/
theorem step_invariant {M t d s} (hd : d ≤ 9) (h : step M t d = some s)
    (hinv : List.Forall₂ (fun m x => x ≤ m) M t) :
    List.Forall₂ (fun m x => x ≤ m) M s := by
  unfold step at h
  split at h
  · rename_i hall
    injection h with h
    rw [← h]
    clear h s
    revert hall
    induction hinv with
    | nil => intro _; exact List.Forall₂.nil
    | @cons m x M t hle _ ih =>
      simp only [List.zip_cons_cons, List.map_cons]
      intro hall
      apply List.Forall₂.cons _ (ih (by
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
        exact hall.2))
      show (x + d * m) / 10 ≤ m
      apply Nat.div_le_of_le_mul
      have := Nat.mul_le_mul_right m hd
      omega
  · contradiction


/-- Замыкание из начального состояния: BFS до неподвижной точки (топливо). -/
def closureAux (M : List ℕ) : ℕ → List State → List State
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := acc.flatMap fun t =>
      (List.range 10).filterMap fun d => step M t d
    let new := (next.filter fun s => !acc.contains s).foldl (fun a s => if a.contains s then a else a ++ [s]) []
    if new.isEmpty then acc else closureAux M fuel (acc ++ new)

def closure (M : List ℕ) (t0 : State) : List State :=
  closureAux M 10000 [t0]

/-- Чекер замкнутости: все переходы из всех состояний внутри множества. -/
def checkClosed (M : List ℕ) (states : List State) : Bool :=
  states.all fun t =>
    (List.range 10).all fun d =>
      match step M t d with
      | none => true
      | some s => states.contains s

/-- B2: множители 1..14, нулевое состояние: 12 состояний. -/
def M14 : List ℕ := List.range 14 |>.map (· + 1)
def zero14 : State := List.replicate 14 0

#eval (closure M14 zero14).length
#eval checkClosed M14 (closure M14 zero14)

/-- C4: множители M=(1..14, F_1..F_14), F_k=k·2^(k-1): 50 состояний. -/
def F (k : ℕ) : ℕ := k * 2 ^ (k - 1)
def M28 : List ℕ := M14 ++ (List.range 14 |>.map fun t => F (t + 1))
def zero28 : State := List.replicate 28 0

#eval (closure M28 zero28).length
#eval checkClosed M28 (closure M28 zero28)

theorem closure14_length : (closure M14 zero14).length = 12 := by decide
theorem closure14_closed : checkClosed M14 (closure M14 zero14) = true := by decide
theorem closure28_length : (closure M28 zero28).length = 50 := by decide
theorem closure28_closed : checkClosed M28 (closure M28 zero28) = true := by decide
#print axioms step_invariant
#print axioms closure28_closed
