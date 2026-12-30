import Core
import Mathlib.Data.Nat.Sqrt
/-
Finite: этап D (ТЗ §6), 1 ≤ N ≤ 25.
Дизайн: генерация разрезов бисекцией первого достижения уровней b_k
(как finite.py) НЕ доверяется: чекер независимо верифицирует список
интервалов — покрытие [1, L+1) без разрывов, равенство векторов
переносов на концах (постоянство внутри — монотонность carryB),
суффиксный поиск с тестом представителя и прямую проверку
оставшихся кандидатов на цифру 7. Корректность чекера доказана;
генерация влияет только на то, вернёт ли чекер true.
-/

/-- Пары (k, b_k(r)), k = 1..14. -/
def kbOf (U r : ℕ) : List (ℕ × ℕ) := [(1, carryB U r 1), (2, carryB U r 2), (3, carryB U r 3), (4, carryB U r 4), (5, carryB U r 5), (6, carryB U r 6), (7, carryB U r 7), (8, carryB U r 8), (9, carryB U r 9), (10, carryB U r 10), (11, carryB U r 11), (12, carryB U r 12), (13, carryB U r 13), (14, carryB U r 14)]

/-- Цифра j (m = 10^j) обоих окон чиста для остатка v. -/
def digitOKF (m v : ℕ) (kb : List (ℕ × ℕ)) : Bool :=
  kb.all fun p => (v ^ p.1 / m) % 10 != 7 && ((p.1 * v + p.2) / m) % 10 != 7

/-- Наличие цифры 7, структурная рекурсия по топливу. -/
def hasSevenB : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n => if n == 0 then false
      else (n % 10 == 7) || hasSevenB fuel (n / 10)

/-- Прямая проверка кандидата: семёрка в какой-то степени k ≤ 14. -/
def directSeven (U v : ℕ) : Bool :=
  (List.range 14).any fun i => hasSevenB 400 ((U + v) ^ (i + 1))

/-- Расширение суффикса на одну цифру (m = 10^j, переход к 10m).
    Тест представителя: v < hi и наибольшее число ≡ v (mod 10m),
    не превосходящее hi-1, не меньше lo. -/
def expand (lo hi : ℕ) (kb : List (ℕ × ℕ)) (m : ℕ) (S : List ℕ) : List ℕ :=
  S.flatMap fun p =>
    (if m == 1 then [1, 2, 3, 4, 5, 6, 7, 8, 9]
     else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]).filterMap fun d =>
      if p + d * m < hi
          && lo ≤ p + d * m + ((hi - 1 - (p + d * m)) / (10 * m)) * (10 * m)
          && digitOKF m (p + d * m) kb
      then some (p + d * m) else none

/-- Суффиксный поиск: топливо — число оставшихся цифр. -/
def suffixCheck (fuel U lo hi : ℕ) (kb : List (ℕ × ℕ)) (m : ℕ)
    (S : List ℕ) : Bool :=
  if hi ≤ m then S.all (directSeven U)
  else match fuel with
    | 0 => false
    | fuel + 1 => suffixCheck fuel U lo hi kb (10 * m) (expand lo hi kb m S)

/-- Верификация списка интервалов: покрытие [cur, final) без разрывов,
    постоянство переносов, суффиксный поиск на каждом интервале. -/
def checkIntervals (U final : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], cur => cur == final
  | (lo, hi) :: rest, cur =>
      lo == cur && cur < hi && hi ≤ final
        && kbOf U lo == kbOf U (hi - 1)
        && suffixCheck 30 U lo hi (kbOf U lo) 1 [0]
        && checkIntervals U final rest hi

/-- Генерация (не доверяется): бисекция первого достижения b_k ≥ i. -/
def bisect (U k i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | fuel + 1, a, b =>
      if b ≤ a + 1 then b
      else if i ≤ carryB U ((a + b) / 2) k
        then bisect U k i fuel a ((a + b) / 2)
        else bisect U k i fuel ((a + b) / 2) b

def cutsK (U L k : ℕ) : ℕ → List ℕ
  | 0 => []
  | i + 1 => bisect U k (i + 1) 64 0 L :: cutsK U L k i

def allCuts (U L : ℕ) : List ℕ :=
  1 :: (L + 1) :: (cutsK U L 1 (carryB U L 1) ++ cutsK U L 2 (carryB U L 2) ++ cutsK U L 3 (carryB U L 3) ++ cutsK U L 4 (carryB U L 4) ++ cutsK U L 5 (carryB U L 5) ++ cutsK U L 6 (carryB U L 6) ++ cutsK U L 7 (carryB U L 7) ++ cutsK U L 8 (carryB U L 8) ++ cutsK U L 9 (carryB U L 9) ++ cutsK U L 10 (carryB U L 10) ++ cutsK U L 11 (carryB U L 11) ++ cutsK U L 12 (carryB U L 12) ++ cutsK U L 13 (carryB U L 13) ++ cutsK U L 14 (carryB U L 14))

def insertNat (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs

def sortNat : List ℕ → List ℕ
  | [] => []
  | a :: as => insertNat a (sortNat as)

def dedupNat : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a == b then dedupNat (b :: rest)
      else a :: dedupNat (b :: rest)

def intervalsOf : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: intervalsOf (b :: rest)

/-- Граница L = ⌊√(27·10^(2⌊N/2⌋)/20)⌋. -/
def boundL (N : ℕ) : ℕ := Nat.sqrt ((27 * 10 ^ (2 * (N / 2))) / 20)

def checkN (N : ℕ) : Bool :=
  checkIntervals (10 ^ N) (boundL N + 1)
    (intervalsOf (dedupNat (sortNat (allCuts (10 ^ N) (boundL N))))) 1


/-! ## Корректность чекера -/

theorem hasSevenB_sound : ∀ (fuel n : ℕ), hasSevenB fuel n = true → HasSeven n
  | 0, _, h => by simp [hasSevenB] at h
  | fuel + 1, n, h => by
    unfold hasSevenB at h
    split at h
    · simp at h
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨0, by simpa using h⟩
      · obtain ⟨j, hj⟩ := hasSevenB_sound fuel (n / 10) h
        refine ⟨j + 1, ?_⟩
        have hdiv : n / 10 ^ (j + 1) = (n / 10) / 10 ^ j := by
          rw [pow_succ', Nat.div_div_eq_div_mul]
        rw [hdiv]; exact hj

theorem directSeven_sound {U v : ℕ} (h : directSeven U v = true) :
    ∃ k, 1 ≤ k ∧ k ≤ 14 ∧ HasSeven ((U + v) ^ k) := by
  unfold directSeven at h
  rw [List.any_eq_true] at h
  obtain ⟨i, hi, h7⟩ := h
  rw [List.mem_range] at hi
  exact ⟨i + 1, by omega, by omega, hasSevenB_sound _ _ h7⟩

/-- Цифра при m: (x/m) % 10 = (x % (10m)) / m. -/
theorem div_mod_ten (x m : ℕ) (hm : 0 < m) :
    (x / m) % 10 = (x % (10 * m)) / m := by
  have h1 : x = (m * ((x / m) % 10) + x % m) + (10 * m) * (x / m / 10) := by
    have ha := Nat.div_add_mod x m
    have hb := Nat.div_add_mod (x / m) 10
    conv_lhs => rw [← ha, ← hb]
    ring
  have h2 : m * ((x / m) % 10) + x % m < 10 * m := by
    have h3 : (x / m) % 10 ≤ 9 := by
      have := Nat.mod_lt (x / m) (by norm_num : 0 < 10); omega
    have h4 : x % m < m := Nat.mod_lt x hm
    have h5 : m * ((x / m) % 10) ≤ m * 9 := Nat.mul_le_mul_left m h3
    omega
  conv_rhs => rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2,
    Nat.add_comm (m * ((x / m) % 10)) (x % m),
    Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (Nat.mod_lt x hm), Nat.zero_add]

/-- Цифра при m определяется остатком по модулю 10m. -/
theorem digit_eq_of_modEqF {x y m : ℕ} (hm : 0 < m)
    (h : x ≡ y [MOD 10 * m]) : (x / m) % 10 = (y / m) % 10 := by
  have h' : x % (10 * m) = y % (10 * m) := h
  rw [div_mod_ten x m hm, div_mod_ten y m hm, h']

theorem dvd_ten_pow {j N : ℕ} (hj : j < N) : 10 * 10 ^ j ∣ 10 ^ N := by
  have h : (10 : ℕ) * 10 ^ j = 10 ^ (j + 1) := by ring
  rw [h]; exact pow_dvd_pow 10 (by omega)

/-- Первое окно: цифра j < N числа r^k чиста. -/
theorem digit_low_ne {N r k j : ℕ} (hj : j < N)
    (hclean : ¬ HasSeven ((10 ^ N + r) ^ k)) : (r ^ k / 10 ^ j) % 10 ≠ 7 := by
  intro h7
  apply hclean
  refine ⟨j, ?_⟩
  have hmod : (10 ^ N + r) ^ k ≡ r ^ k [MOD 10 * 10 ^ j] :=
    Nat.ModEq.of_dvd (dvd_ten_pow hj) (window_low (10 ^ N) r k)
  rw [digit_eq_of_modEqF (pow_pos (by norm_num) j) hmod]
  exact h7

/-- Второе окно: цифра j < N числа k·r + b_k чиста. -/
theorem digit_high_ne {N r k j : ℕ} (hk : 1 ≤ k) (hj : j < N)
    (hclean : ¬ HasSeven ((10 ^ N + r) ^ k)) :
    ((k * r + carryB (10 ^ N) r k) / 10 ^ j) % 10 ≠ 7 := by
  intro h7
  apply hclean
  refine ⟨N * (k - 1) + j, ?_⟩
  have hU : 0 < 10 ^ N := pow_pos (by norm_num) N
  have hmod : (10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)
      ≡ k * r + carryB (10 ^ N) r k [MOD 10 * 10 ^ j] :=
    Nat.ModEq.of_dvd (dvd_ten_pow hj) (window_high hU hk)
  have hdig := digit_eq_of_modEqF (pow_pos (by norm_num) j) hmod
  have hdiv : (10 ^ N + r) ^ k / 10 ^ (N * (k - 1) + j)
      = ((10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)) / 10 ^ j := by
    conv_rhs => rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]
  rw [hdiv, hdig]
  exact h7

/-! ## Монотонность переносов b_k по r -/

/-- Остаток бинома после двух первых членов. -/
def remR (U r k : ℕ) : ℕ := (U + r) ^ k - U ^ k - k * U ^ (k - 1) * r

theorem carryB_eq_remR {U r k : ℕ} (hU : 0 < U) (hk : 1 ≤ k) :
    carryB U r k = remR U r k / U ^ (k - 1) := by
  have hlow := add_pow_lower U r k hk
  have hUk : U ^ k = U ^ (k - 1) * U := by
    cases k with
    | zero => omega
    | succ k => simp [pow_succ]
  have hdecomp : (U + r) ^ k = remR U r k + U ^ (k - 1) * (U + k * r) := by
    unfold remR
    have hprod : U ^ (k - 1) * (U + k * r) = U ^ k + k * U ^ (k - 1) * r := by
      rw [hUk]; ring
    rw [hprod]; omega
  unfold carryB
  rw [hdecomp, Nat.add_mul_div_left _ _ (pow_pos hU _)]
  have hsub : ∀ x U h : ℕ, x + (U + h) - U - h = x := by
    intro x U h; omega
  exact hsub _ _ _

theorem remR_mono {U k r r' : ℕ} (hk : 1 ≤ k) (h : r ≤ r') :
    remR U r k ≤ remR U r' k := by
  obtain ⟨t, rfl⟩ : ∃ t, r' = r + t := ⟨r' - r, by omega⟩
  have h1 := add_pow_lower (U + r) t k hk
  have hpow : U ^ (k - 1) ≤ (U + r) ^ (k - 1) :=
    Nat.pow_le_pow_left (Nat.le_add_right U r) _
  have h2 : k * U ^ (k - 1) * t ≤ k * (U + r) ^ (k - 1) * t := by
    exact Nat.mul_le_mul_right t (Nat.mul_le_mul_left k hpow)
  have hlow := add_pow_lower U r k hk
  have hlow' := add_pow_lower U (r + t) k hk
  have hprod : k * U ^ (k - 1) * (r + t)
      = k * U ^ (k - 1) * r + k * U ^ (k - 1) * t := by ring
  have hUrt : U + (r + t) = U + r + t := by ring
  unfold remR
  rw [hUrt] at hlow' ⊢
  omega

theorem carryB_mono {U k r r' : ℕ} (hU : 0 < U) (hk : 1 ≤ k) (h : r ≤ r') :
    carryB U r k ≤ carryB U r' k := by
  rw [carryB_eq_remR hU hk, carryB_eq_remR hU hk]
  exact Nat.div_le_div_right (remR_mono hk h)


/-! ## Вектор переносов и проверка цифр -/

theorem mem_kbOf {U r : ℕ} {p : ℕ × ℕ} (h : p ∈ kbOf U r) :
    1 ≤ p.1 ∧ p.1 ≤ 14 ∧ p.2 = carryB U r p.1 := by
  simp only [kbOf, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by norm_num, rfl⟩

theorem mem_kbOf_self {U r k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 14) :
    (k, carryB U r k) ∈ kbOf U r := by
  have hk : k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [kbOf]

theorem kbOf_eq_imp {U a b k : ℕ} (h : kbOf U a = kbOf U b)
    (h1 : 1 ≤ k) (h2 : k ≤ 14) : carryB U a k = carryB U b k := by
  have hmem := mem_kbOf_self (U := U) (r := a) h1 h2
  rw [h] at hmem
  exact (mem_kbOf hmem).2.2

/-- Истинный остаток v ≡ r (mod 10m) проходит проверку цифр обоих окон. -/
theorem digitOKF_of_clean {N r lo m j : ℕ} (hm : m = 10 ^ j) (hj : j < N)
    (hconst : ∀ k, 1 ≤ k → k ≤ 14 → carryB (10 ^ N) r k = carryB (10 ^ N) lo k)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k))
    {v : ℕ} (hv : v ≡ r [MOD 10 * m]) :
    digitOKF m v (kbOf (10 ^ N) lo) = true := by
  unfold digitOKF
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨hk1, hk2, hp2⟩ := mem_kbOf hp
  have hmpos : 0 < m := by rw [hm]; exact pow_pos (by norm_num) j
  have hlow : (v ^ p.1 / m) % 10 ≠ 7 := by
    have hdig := digit_eq_of_modEqF hmpos (hv.pow p.1)
    rw [hdig, hm]
    exact digit_low_ne hj (hclean p.1 hk1 hk2)
  have hhigh : ((p.1 * v + p.2) / m) % 10 ≠ 7 := by
    have hcong : p.1 * v + p.2 ≡ p.1 * r + p.2 [MOD 10 * m] :=
      (hv.mul_left p.1).add_right p.2
    have hdig := digit_eq_of_modEqF hmpos hcong
    rw [hdig, hp2, ← hconst p.1 hk1 hk2, hm]
    exact digit_high_ne hk1 hj (hclean p.1 hk1 hk2)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  exact ⟨hlow, hhigh⟩

/-! ## Суффиксный поиск: истинный остаток не теряется -/

theorem expand_mem {lo hi m r : ℕ} {kb : List (ℕ × ℕ)} {S : List ℕ}
    (hp : r % m ∈ S) (hm : 0 < m) (hlo : lo ≤ r) (hhi : r < hi)
    (h10 : ¬ 10 ∣ r) (hdig : digitOKF m (r % (10 * m)) kb = true) :
    r % (10 * m) ∈ expand lo hi kb m S := by
  set v := r % (10 * m) with hv
  set p := r % m with hp'
  set d := (r / m) % 10 with hd
  have hvm : v / m = d := (div_mod_ten r m hm).symm
  have hvmod : v % m = p := Nat.mod_mod_of_dvd r ⟨10, by ring⟩
  have hvp : v = p + d * m := by
    have h := Nat.div_add_mod v m
    rw [hvm, hvmod] at h
    rw [← h]; ring
  have hd10 : d < 10 := Nat.mod_lt _ (by norm_num)
  unfold expand
  rw [List.mem_flatMap]
  refine ⟨p, hp, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨d, ?_, ?_⟩
  · by_cases hm1 : m = 1
    · rw [if_pos (by simp [hm1])]
      have hd0 : d ≠ 0 := by
        intro hd0
        apply h10
        apply Nat.dvd_of_mod_eq_zero
        have : d = r % 10 := by simp [hd, hm1]
        rw [this] at hd0; exact hd0
      have : d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9 := by omega
      rcases this with h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp
    · rw [if_neg (by simp [hm1])]
      have : d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6∨d=7∨d=8∨d=9 := by omega
      rcases this with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp
  · have hcond : (p + d * m < hi
        && lo ≤ p + d * m + ((hi - 1 - (p + d * m)) / (10 * m)) * (10 * m)
        && digitOKF m (p + d * m) kb) = true := by
      rw [← hvp]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, hdig⟩
      · have : v ≤ r := Nat.mod_le r _
        omega
      · obtain ⟨t, ht⟩ : ∃ t, r = v + t * (10 * m) := by
          refine ⟨r / (10 * m), ?_⟩
          have h := Nat.div_add_mod r (10 * m)
          rw [← hv] at h
          calc r = 10 * m * (r / (10 * m)) + v := h.symm
            _ = v + r / (10 * m) * (10 * m) := by ring
        have hle : t ≤ (hi - 1 - v) / (10 * m) := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 10 * m)]
          omega
        have hmul := Nat.mul_le_mul_right (10 * m) hle
        omega
    rw [if_pos hcond, ← hvp]

theorem direct_contra {N r hi m : ℕ} {S : List ℕ}
    (hhi : r < hi) (hle : hi ≤ m) (hmem : r % m ∈ S)
    (hall : S.all (directSeven (10 ^ N)) = true)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) : False := by
  rw [List.all_eq_true] at hall
  obtain ⟨k, hk1, hk2, h7⟩ := directSeven_sound (hall _ hmem)
  have hrm : r % m = r := Nat.mod_eq_of_lt (lt_of_lt_of_le hhi hle)
  rw [hrm] at h7
  exact hclean k hk1 hk2 h7

theorem suffixCheck_sound {N r lo hi : ℕ}
    (hlo : lo ≤ r) (hhi : r < hi) (hhiU : hi ≤ 10 ^ N) (h10 : ¬ 10 ∣ r)
    (hconst : ∀ k, 1 ≤ k → k ≤ 14 → carryB (10 ^ N) r k = carryB (10 ^ N) lo k)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) :
    ∀ (fuel j : ℕ) (S : List ℕ), r % 10 ^ j ∈ S →
      suffixCheck fuel (10 ^ N) lo hi (kbOf (10 ^ N) lo) (10 ^ j) S = true →
      False := by
  intro fuel
  induction fuel with
  | zero =>
    intro j S hmem hcheck
    unfold suffixCheck at hcheck
    by_cases hle : hi ≤ 10 ^ j
    · rw [if_pos hle] at hcheck
      exact direct_contra hhi hle hmem hcheck hclean
    · rw [if_neg hle] at hcheck
      simp at hcheck
  | succ fuel ih =>
    intro j S hmem hcheck
    unfold suffixCheck at hcheck
    by_cases hle : hi ≤ 10 ^ j
    · rw [if_pos hle] at hcheck
      exact direct_contra hhi hle hmem hcheck hclean
    · rw [if_neg hle] at hcheck
      have hj : j < N := by
        by_contra hj
        exact hle (le_trans hhiU
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      have hmem' : r % (10 * 10 ^ j)
          ∈ expand lo hi (kbOf (10 ^ N) lo) (10 ^ j) S :=
        expand_mem hmem (pow_pos (by norm_num) j) hlo hhi h10
          (digitOKF_of_clean rfl hj hconst hclean (Nat.mod_modEq r (10 * 10 ^ j)))
      have h10j : 10 * 10 ^ j = 10 ^ (j + 1) := by ring
      rw [h10j] at hcheck hmem'
      exact ih (j + 1) _ hmem' hcheck

/-! ## Верификация интервалов -/

theorem checkIntervals_sound {N r final : ℕ}
    (hfinal : final ≤ 10 ^ N) (h10 : ¬ 10 ∣ r)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) :
    ∀ (intervals : List (ℕ × ℕ)) (cur : ℕ), cur ≤ r → r < final →
      checkIntervals (10 ^ N) final intervals cur = true → False := by
  intro intervals
  induction intervals with
  | nil =>
    intro cur hcur hr hcheck
    simp only [checkIntervals, beq_iff_eq] at hcheck
    omega
  | cons iv rest ih =>
    obtain ⟨lo, hi⟩ := iv
    intro cur hcur hr hcheck
    simp only [checkIntervals, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨⟨hlo_eq, hcurhi⟩, hhifinal⟩, hkb⟩, hsuf⟩, hrest⟩ := hcheck
    subst hlo_eq
    by_cases hrhi : r < hi
    · refine suffixCheck_sound hcur hrhi (le_trans hhifinal hfinal) h10
        ?_ hclean 30 0 [0] ?_ hsuf
      · intro k hk1 hk2
        have hends := kbOf_eq_imp hkb hk1 hk2
        have hU : 0 < 10 ^ N := pow_pos (by norm_num) N
        have h1 := carryB_mono hU hk1 hcur
        have h2 := carryB_mono hU hk1 (show r ≤ hi - 1 by omega)
        omega
      · exact List.mem_singleton.mpr (Nat.mod_one r)
    · exact ih hi (by omega) hr hrest

/-! ## Граница L и итоговая теорема этапа D -/

theorem le_boundL {N r : ℕ} (h : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    r ≤ boundL N := by
  unfold boundL
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (by norm_num : 0 < 20)]
  have : r ^ 2 * 20 = 20 * r ^ 2 := by ring
  omega

theorem boundL_lt {N : ℕ} (hN : 1 ≤ N) : boundL N < 10 ^ N := by
  unfold boundL
  rw [Nat.sqrt_lt']
  have h1 : 10 ^ (2 * (N / 2)) ≤ 10 ^ N :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 10 ≤ 10 ^ N := by
    calc (10 : ℕ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have hdiv : (27 * 10 ^ (2 * (N / 2))) / 20 ≤ 2 * 10 ^ (2 * (N / 2)) := by
    have hpos : 0 < 10 ^ (2 * (N / 2)) := pow_pos (by norm_num) _
    omega
  have hsq : 10 * 10 ^ N ≤ (10 ^ N) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ h3
  omega

/-- Сертификаты checkN: native_decide (явная пометка; kernel decide
    на N=13 ушёл в OOM в этой среде — см. отчёт; цель — kernel). -/
theorem checkN_1 : checkN 1 = true := by native_decide
theorem checkN_2 : checkN 2 = true := by native_decide
theorem checkN_3 : checkN 3 = true := by native_decide
theorem checkN_4 : checkN 4 = true := by native_decide
theorem checkN_5 : checkN 5 = true := by native_decide
theorem checkN_6 : checkN 6 = true := by native_decide
theorem checkN_7 : checkN 7 = true := by native_decide
theorem checkN_8 : checkN 8 = true := by native_decide
theorem checkN_9 : checkN 9 = true := by native_decide
theorem checkN_10 : checkN 10 = true := by native_decide
theorem checkN_11 : checkN 11 = true := by native_decide
theorem checkN_12 : checkN 12 = true := by native_decide
theorem checkN_13 : checkN 13 = true := by native_decide
theorem checkN_14 : checkN 14 = true := by native_decide
theorem checkN_15 : checkN 15 = true := by native_decide
theorem checkN_16 : checkN 16 = true := by native_decide
theorem checkN_17 : checkN 17 = true := by native_decide
theorem checkN_18 : checkN 18 = true := by native_decide
theorem checkN_19 : checkN 19 = true := by native_decide
theorem checkN_20 : checkN 20 = true := by native_decide
theorem checkN_21 : checkN 21 = true := by native_decide
theorem checkN_22 : checkN 22 = true := by native_decide
theorem checkN_23 : checkN 23 = true := by native_decide
theorem checkN_24 : checkN 24 = true := by native_decide
theorem checkN_25 : checkN 25 = true := by native_decide

theorem finite_case {N r : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 25) (hr : 1 ≤ r)
    (h10 : ¬ 10 ∣ r) (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2)))
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) : False := by
  have hrL : r ≤ boundL N := le_boundL hbound
  have hfinal : boundL N + 1 ≤ 10 ^ N := boundL_lt hN1
  have hcheck : checkN N = true := by
    by_cases h : N = 1
    · subst h; exact checkN_1
    by_cases h : N = 2
    · subst h; exact checkN_2
    by_cases h : N = 3
    · subst h; exact checkN_3
    by_cases h : N = 4
    · subst h; exact checkN_4
    by_cases h : N = 5
    · subst h; exact checkN_5
    by_cases h : N = 6
    · subst h; exact checkN_6
    by_cases h : N = 7
    · subst h; exact checkN_7
    by_cases h : N = 8
    · subst h; exact checkN_8
    by_cases h : N = 9
    · subst h; exact checkN_9
    by_cases h : N = 10
    · subst h; exact checkN_10
    by_cases h : N = 11
    · subst h; exact checkN_11
    by_cases h : N = 12
    · subst h; exact checkN_12
    by_cases h : N = 13
    · subst h; exact checkN_13
    by_cases h : N = 14
    · subst h; exact checkN_14
    by_cases h : N = 15
    · subst h; exact checkN_15
    by_cases h : N = 16
    · subst h; exact checkN_16
    by_cases h : N = 17
    · subst h; exact checkN_17
    by_cases h : N = 18
    · subst h; exact checkN_18
    by_cases h : N = 19
    · subst h; exact checkN_19
    by_cases h : N = 20
    · subst h; exact checkN_20
    by_cases h : N = 21
    · subst h; exact checkN_21
    by_cases h : N = 22
    · subst h; exact checkN_22
    by_cases h : N = 23
    · subst h; exact checkN_23
    by_cases h : N = 24
    · subst h; exact checkN_24
    by_cases h : N = 25
    · subst h; exact checkN_25
    omega
  unfold checkN at hcheck
  exact checkIntervals_sound hfinal h10 hclean _ 1 hr (by omega) hcheck

#print axioms finite_case
