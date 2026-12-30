import Mathlib.Tactic.Ring
/-
Thresholds: A3/A4. Пороги i/G_k, k=2..14, G_k=k(k-1)/2, i/G_k ≤ 27/20.
Этап 2: всё структурно рекурсивно (insertion sort вместо mergeSort,
без getLast!/tail!/contains), чтобы kernel decide редуцировал чекеры.
События сортируются по порогу (перекрёстное умножение), равные — по убыванию k.
Векторы: старт нулевой, каждое событие +1 в координате k; 610 записей.
-/

def G (k : ℕ) : ℕ := k * (k - 1) / 2

/-- События для фиксированного k: i = 1 .. ⌊27 G_k / 20⌋, структурно. -/
def evsK (k : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => (i + 1, k) :: evsK k i

/-- k = 2..14 структурно (рекурсия по числу оставшихся). -/
def evsFrom : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, k => evsK k (27 * G k / 20) ++ evsFrom n (k + 1)

def posEvents : List (ℕ × ℕ) := evsFrom 13 2

/-- Порядок: порог i1/G_k1 < i2/G_k2, при равенстве больший k раньше. -/
def evLe (a b : ℕ × ℕ) : Bool :=
  let l := a.1 * G b.2
  let r := b.1 * G a.2
  if l < r then true else if r < l then false else b.2 ≤ a.2

def insertEv (a : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [a]
  | b :: bs => if evLe a b then a :: b :: bs else b :: insertEv a bs

def sortEv : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: as => insertEv a (sortEv as)

def sortedEvents : List (ℕ × ℕ) := sortEv posEvents

/-- Вектор переносов: список из 14 чисел (k=1..14). -/
abbrev Vec := List ℕ

def bumpAux : ℕ → Vec → Vec
  | _, [] => []
  | 0, x :: xs => (x + 1) :: xs
  | n + 1, x :: xs => x :: bumpAux n xs

def bump (v : Vec) (k : ℕ) : Vec := bumpAux (k - 1) v

/-- Векторы: fold с текущим вектором и обратным аккумулятором. -/
def vectorsAux : List (ℕ × ℕ) → Vec → List Vec → List Vec
  | [], cur, acc => cur :: acc
  | e :: es, cur, acc => vectorsAux es (bump cur e.2) (cur :: acc)

def revAux {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: as, acc => revAux as (a :: acc)

def vectors : List Vec :=
  revAux (vectorsAux sortedEvents (List.replicate 14 0) []) []

/-- Различные пороги (сокращённые пары через gcd), свой elem. -/
def elemPair (t : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | a :: as => (a.1 == t.1 && a.2 == t.2) || elemPair t as

def dedupAux : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | t :: ts, acc => dedupAux ts (if elemPair t acc then acc else t :: acc)

def thresholdsOf : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: es =>
    let g := Nat.gcd e.1 (G e.2)
    (e.1 / g, G e.2 / g) :: thresholdsOf es

def distinctThresholds : List (ℕ × ℕ) :=
  dedupAux (thresholdsOf posEvents) []

def adjacentAll (f : (ℕ × ℕ) → (ℕ × ℕ) → Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => f a b && adjacentAll f (b :: rest)

def lastD : List Vec → Vec
  | [] => []
  | [v] => v
  | _ :: vs => lastD vs

def nthD : Vec → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nthD xs n

def countK (k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | e :: es => (if e.2 == k then 1 else 0) + countK k es

def allVec (f : Vec → Bool) : List Vec → Bool
  | [] => true
  | v :: vs => f v && allVec f vs

def vecAllLe (m : ℕ) : Vec → Bool
  | [] => true
  | x :: xs => x ≤ m && vecAllLe m xs

def rangeAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && rangeAll f n

/-- Чекер A4: 609 событий, 610 векторов, 481 различный порог с нулём,
    сортировка корректна соседями, b_k ≤ 122, последний вектор равен
    числу событий по каждой координате. -/
def checkA4 : Bool :=
  sortedEvents.length == 609 &&
  vectors.length == 610 &&
  distinctThresholds.length + 1 == 481 &&
  adjacentAll evLe sortedEvents &&
  allVec (fun v => v.length == 14 && vecAllLe 122 v) vectors &&
  rangeAll (fun t => nthD (lastD vectors) t == countK (t + 1) posEvents) 14

def thrLe (a b : ℕ × ℕ) : Bool := a.1 * b.2 ≤ b.1 * a.2

def insertThr (a : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [a]
  | b :: bs => if thrLe a b then a :: b :: bs else b :: insertThr a bs

def sortThr : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: as => insertThr a (sortThr as)

def sortedThresholds : List (ℕ × ℕ) := sortThr distinctThresholds

/-- Минимальный зазор различных порогов > 10⁻⁸. -/
def checkGap : Bool :=
  adjacentAll (fun a b =>
    (b.1 * a.2 - a.1 * b.2) * 10 ^ 8 > a.2 * b.2) sortedThresholds

/-- A3 числовая оценка: (27/20)·2^14·(12/10^14) < 10⁻⁸. -/
theorem delta_bound : 27 * 2 ^ 14 * 12 * 10 ^ 8 < 20 * 10 ^ 14 := by decide

#eval (posEvents.length, vectors.length, distinctThresholds.length + 1)
#eval checkA4
#eval checkGap

-- Этап 2: структурно рекурсивная перепись сделана, но kernel decide
-- не тянет в этой среде: elaborator decide > 9 мин (maxRecDepth/
-- maxHeartbeats), decide +kernel — OOM (exit 137, 4м12с) при общей
-- нагрузке 1.5 CPU / 6 ГБ. По решению Andy native_decide — чекпойнт
-- с явной пометкой; цель kernel-only остаётся, проба после разгрузки.
theorem checkA4_true : checkA4 = true := by native_decide
theorem checkGap_true : checkGap = true := by native_decide
#print axioms checkA4_true
#print axioms checkGap_true
