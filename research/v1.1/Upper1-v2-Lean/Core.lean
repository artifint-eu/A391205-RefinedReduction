import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq

/-- Цифра 7 в десятичной записи (ТЗ §2). -/
def HasSeven (n : ℕ) : Prop := ∃ j : ℕ, (n / 10 ^ j) % 10 = 7

def digit (n j : ℕ) : ℕ := (n / 10 ^ j) % 10

theorem hasSeven_iff_exists_digit (n : ℕ) :
    HasSeven n ↔ ∃ j, digit n j = 7 := Iff.rfl

/-- Умножение на 10 не меняет наличие семёрки (хвостовой ноль). -/
theorem hasSeven_ten_mul (n : ℕ) : HasSeven (10 * n) ↔ HasSeven n := by
  constructor
  · rintro ⟨j, hj⟩
    cases j with
    | zero => simp at hj
    | succ j =>
      refine ⟨j, ?_⟩
      have : 10 * n / 10 ^ (j + 1) = n / 10 ^ j := by
        rw [pow_succ']
        exact Nat.mul_div_mul_left n (10 ^ j) (by norm_num)
      rw [this] at hj; exact hj
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_⟩
    have : 10 * n / 10 ^ (j + 1) = n / 10 ^ j := by
      rw [pow_succ']
      exact Nat.mul_div_mul_left n (10 ^ j) (by norm_num)
    rw [this]; exact hj

theorem hasSeven_pow10_mul (x m : ℕ) :
    HasSeven (10 ^ m * x) ↔ HasSeven x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : 10 ^ (m + 1) * x = 10 * (10 ^ m * x) := by ring
    rw [h, hasSeven_ten_mul]; exact ih

theorem hasSeven_pow_ten_mul (n k : ℕ) :
    HasSeven ((10 * n) ^ k) ↔ HasSeven (n ^ k) := by
  rw [mul_pow]; exact hasSeven_pow10_mul _ _

/-- Граница ТЗ сохраняется при (N,r) → (N-1, r/10), 10 ∣ r, N ≥ 2 (A1). -/
theorem bound_preserved {N r : ℕ} (hN : 2 ≤ N) (hr : 10 ∣ r)
    (h : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    20 * (r / 10) ^ 2 ≤ 27 * 10 ^ (2 * ((N - 1) / 2)) := by
  obtain ⟨s, rfl⟩ := hr
  simp only [Nat.mul_div_cancel_left s (by norm_num : 0 < 10)]
  have h1 : 20 * (10 * s) ^ 2 = 100 * (20 * s ^ 2) := by ring
  rw [h1] at h
  -- (N-1)/2 ≥ N/2 - 1, правая часть падает не более чем в 100 раз
  have hdiv : N / 2 ≤ (N - 1) / 2 + 1 := by omega
  have hpow : 10 ^ (2 * (N / 2)) ≤ 100 * 10 ^ (2 * ((N - 1) / 2)) := by
    have : 2 * (N / 2) ≤ 2 * ((N - 1) / 2) + 2 := by omega
    calc 10 ^ (2 * (N / 2)) ≤ 10 ^ (2 * ((N - 1) / 2) + 2) :=
          Nat.pow_le_pow_right (by norm_num) this
      _ = 100 * 10 ^ (2 * ((N - 1) / 2)) := by ring
  nlinarith [h, hpow]

/-- Нижняя оценка бинома: (U+r)^k ≥ U^k + k·U^(k-1)·r при k ≥ 1. -/
theorem add_pow_lower (U r k : ℕ) (hk : 1 ≤ k) :
    U ^ k + k * U ^ (k - 1) * r ≤ (U + r) ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have ih' := ih (by omega)
      rw [pow_succ (U + r) (k + 1)]
      have e1 : U ^ (k + 2) + (k + 2) * U ^ (k + 1) * r
          ≤ (U ^ (k + 1) + (k + 1) * U ^ k * r) * (U + r) := by
        have hU : U ^ (k + 1) * U = U ^ (k + 2) := by ring
        have h2 : (k + 1) * U ^ k * r * U = (k + 1) * U ^ (k + 1) * r := by ring
        nlinarith [Nat.zero_le (U ^ (k + 1) * r),
          Nat.zero_le ((k + 1) * U ^ k * r * r), hU, h2]
      refine le_trans e1 ?_
      exact Nat.mul_le_mul_right _ ih'

/-- Первое окно A2: (U+r)^k ≡ r^k (mod U). -/
theorem window_low (U r k : ℕ) : (U + r) ^ k % U = r ^ k % U := by
  have h : (U + r) ≡ r [MOD U] := by
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  exact h.pow k

/-- Перенос b_k (натуральное вычитание оправдано add_pow_lower). -/
def carryB (U r k : ℕ) : ℕ := (U + r) ^ k / U ^ (k - 1) - U - k * r

theorem carryB_spec {U r k : ℕ} (hU : 0 < U) (hk : 1 ≤ k) :
    U + k * r ≤ (U + r) ^ k / U ^ (k - 1) := by
  rw [Nat.le_div_iff_mul_le (pow_pos hU _)]
  have h := add_pow_lower U r k hk
  have e : (U + k * r) * U ^ (k - 1) = U ^ k + k * U ^ (k - 1) * r := by
    cases k with
    | zero => omega
    | succ k => simp [pow_succ]; ring
  rw [e]; exact h

/-- Второе окно A2: младшие цифры kr + b_k суть цифры (U+r)^k
    с позиций (k-1)N .. при U = 10^N (формулировка по модулю U). -/
theorem window_high {U r k : ℕ} (hU : 0 < U) (hk : 1 ≤ k) :
    ((U + r) ^ k / U ^ (k - 1)) % U = (k * r + carryB U r k) % U := by
  unfold carryB
  have h := carryB_spec (U := U) (r := r) (k := k) hU hk
  have e : k * r + ((U + r) ^ k / U ^ (k - 1) - U - k * r)
      = (U + r) ^ k / U ^ (k - 1) - U := by omega
  rw [e]
  conv_lhs => rw [show (U + r) ^ k / U ^ (k - 1)
      = ((U + r) ^ k / U ^ (k - 1) - U) + U by omega]
  rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

#print axioms hasSeven_ten_mul
#print axioms bound_preserved
#print axioms window_low
#print axioms window_high
