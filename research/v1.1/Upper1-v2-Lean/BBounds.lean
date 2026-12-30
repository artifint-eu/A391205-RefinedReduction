import Core
import Large
import Mathlib.Tactic.IntervalCases

/-
BBounds: аналитическая связка A3 с Large.
b_k = carryB U r k, U = 10^N, N ≥ 26, граница 20r² ≤ 27·10^(2⌊N/2⌋).
Показываем: loK k b_k ≤ q = r²/U ≤ hiK k b_k (перекрёстно, целыми),
кортеж b ∈ Large.tuples, q ∈ [loOf b, hiOf b], окна чисты.
-/

/-- a ≤ q = r²/U перекрёстным умножением. -/
def FracLeQ (a : ℕ × ℕ) (U r : ℕ) : Prop := a.1 * U ≤ a.2 * r ^ 2

/-- q = r²/U ≤ a перекрёстным умножением. -/
def FracGeQ (a : ℕ × ℕ) (U r : ℕ) : Prop := a.2 * r ^ 2 ≤ a.1 * U

theorem maxFrac_leQ {a b : ℕ × ℕ} {U r : ℕ}
    (ha : FracLeQ a U r) (hb : FracLeQ b U r) :
    FracLeQ (maxFrac a b) U r := by
  unfold maxFrac; split <;> assumption

theorem minFrac_geQ {a b : ℕ × ℕ} {U r : ℕ}
    (ha : FracGeQ a U r) (hb : FracGeQ b U r) :
    FracGeQ (minFrac a b) U r := by
  unfold minFrac; split <;> assumption

theorem foldl_maxFrac_leQ {l : List ℕ} {f : ℕ → ℕ × ℕ} {acc : ℕ × ℕ} {U r : ℕ}
    (hacc : FracLeQ acc U r) (hf : ∀ t ∈ l, FracLeQ (f t) U r) :
    FracLeQ (l.foldl (fun a t => maxFrac a (f t)) acc) U r := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons t l ih =>
    simp only [List.foldl_cons]
    exact ih (maxFrac_leQ hacc (hf t (by simp)))
      (fun s hs => hf s (List.mem_cons_of_mem t hs))

theorem foldl_minFrac_geQ {l : List ℕ} {f : ℕ → ℕ × ℕ} {acc : ℕ × ℕ} {U r : ℕ}
    (hacc : FracGeQ acc U r) (hf : ∀ t ∈ l, FracGeQ (f t) U r) :
    FracGeQ (l.foldl (fun a t => minFrac a (f t)) acc) U r := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons t l ih =>
    simp only [List.foldl_cons]
    exact ih (minFrac_geQ hacc (hf t (by simp)))
      (fun s hs => hf s (List.mem_cons_of_mem t hs))

/-- Слабая граница: 20r² ≤ 27U. -/
theorem bound_weakU {N r : ℕ} (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    20 * r ^ 2 ≤ 27 * 10 ^ N := by
  have h : 10 ^ (2 * (N / 2)) ≤ 10 ^ N :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith [hbound, h]

/-- r < U при N ≥ 1 и границе. -/
theorem r_lt_U {N r : ℕ} (hN : 1 ≤ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) : r < 10 ^ N := by
  by_contra h
  push_neg at h
  have h1 : (10 ^ N) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : 10 ^ (2 * (N / 2)) ≤ 10 ^ N :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hweak := bound_weakU hbound
  have hA : 10 ≤ 10 ^ N := by
    calc (10 : ℕ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  nlinarith [hweak, h1, hA, Nat.mul_le_mul_left 20 h1,
    Nat.mul_le_mul_right (10 ^ N) hA]

/-- r·10^12 ≤ U при N ≥ 26 (y = r/U ≤ 10⁻¹²). -/
theorem r_mul_pow12_le {N r : ℕ} (hN : 26 ≤ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    r * 10 ^ 12 ≤ 10 ^ N := by
  by_contra h
  push_neg at h
  have h1 : (10 ^ N) ^ 2 < (r * 10 ^ 12) ^ 2 := by
    apply Nat.pow_lt_pow_left h (by norm_num)
  have h2 : 10 ^ (2 * (N / 2)) ≤ 10 ^ N :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hweak := bound_weakU hbound
  have hA : 10 ^ 26 ≤ 10 ^ N := Nat.pow_le_pow_right (by norm_num) hN
  have h1' : (10 ^ N) ^ 2 < r ^ 2 * 10 ^ 24 := by
    have e : (r * 10 ^ 12) ^ 2 = r ^ 2 * 10 ^ 24 := by ring
    rwa [e] at h1
  nlinarith [hweak, h1', hA, Nat.mul_le_mul_left 20 h1',
    Nat.mul_le_mul_right (10 ^ N) hA]

/-- Трёхчленная нижняя оценка бинома, форма k+2. -/
theorem add_pow_lower3 (U r : ℕ) : ∀ k : ℕ,
    U ^ (k + 2) + (k + 2) * U ^ (k + 1) * r + Gk (k + 2) * U ^ k * r ^ 2
      ≤ (U + r) ^ (k + 2) := by
  intro k
  induction k with
  | zero =>
    simp [Gk]
    nlinarith [Nat.zero_le (U * r ^ 2), Nat.zero_le (r ^ 3)]
  | succ k ih =>
    have hG : Gk (k + 3) = Gk (k + 2) + (k + 2) := by
      unfold Gk
      have e1 : (k + 3) * (k + 2) = (k + 2) * (k + 1) + 2 * (k + 2) := by ring
      show (k + 3) * (k + 2) / 2 = (k + 2) * (k + 1) / 2 + (k + 2)
      rw [e1]
      exact Nat.add_mul_div_left _ _ (by norm_num)
    have step : (U ^ (k + 2) + (k + 2) * U ^ (k + 1) * r
        + Gk (k + 2) * U ^ k * r ^ 2) * (U + r)
        = U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
          + Gk (k + 3) * U ^ (k + 1) * r ^ 2
          + Gk (k + 2) * U ^ k * r ^ 3 := by
      rw [hG]; ring
    show U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
          + Gk (k + 3) * U ^ (k + 1) * r ^ 2 ≤ (U + r) ^ (k + 3)
    calc U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
          + Gk (k + 3) * U ^ (k + 1) * r ^ 2
        ≤ (U ^ (k + 2) + (k + 2) * U ^ (k + 1) * r
            + Gk (k + 2) * U ^ k * r ^ 2) * (U + r) := by
          rw [step]; omega
      _ ≤ (U + r) ^ (k + 2) * (U + r) := Nat.mul_le_mul_right _ ih
      _ = (U + r) ^ (k + 3) := by ring

/-- Верхняя оценка бинома с остатком, форма k+3, при r ≤ U. -/
theorem add_pow_upper3 {U r : ℕ} (hrU : r ≤ U) : ∀ k : ℕ, k ≤ 11 →
    (U + r) ^ (k + 3) ≤ U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
      + Gk (k + 3) * U ^ (k + 1) * r ^ 2
      + (k + 3) * 2 ^ (k + 3) * r ^ 3 * U ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [Gk]
    nlinarith [Nat.zero_le (r ^ 3)]
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hG : Gk (k + 4) = Gk (k + 3) + (k + 3) := by
      unfold Gk
      have e1 : (k + 4) * (k + 3) = (k + 3) * (k + 2) + 2 * (k + 3) := by ring
      show (k + 4) * (k + 3) / 2 = (k + 3) * (k + 2) / 2 + (k + 3)
      rw [e1]
      exact Nat.add_mul_div_left _ _ (by norm_num)
    have hGle : Gk (k + 3) ≤ 2 ^ (k + 4) := by
      have hk10 : k ≤ 10 := by omega
      interval_cases k <;> decide
    have step : (U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
        + Gk (k + 3) * U ^ (k + 1) * r ^ 2
        + (k + 3) * 2 ^ (k + 3) * r ^ 3 * U ^ k) * (U + r)
        ≤ U ^ (k + 4) + (k + 4) * U ^ (k + 3) * r
          + Gk (k + 4) * U ^ (k + 2) * r ^ 2
          + (k + 4) * 2 ^ (k + 4) * r ^ 3 * U ^ (k + 1) := by
      have e : (U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
          + Gk (k + 3) * U ^ (k + 1) * r ^ 2
          + (k + 3) * 2 ^ (k + 3) * r ^ 3 * U ^ k) * (U + r)
          = U ^ (k + 4) + (k + 4) * U ^ (k + 3) * r
            + Gk (k + 4) * U ^ (k + 2) * r ^ 2
            + Gk (k + 3) * r ^ 3 * U ^ (k + 1)
            + (k + 3) * 2 ^ (k + 3) * r ^ 3 * U ^ (k + 1)
            + (k + 3) * 2 ^ (k + 3) * r ^ 4 * U ^ k := by
        rw [hG]; ring
      rw [e]
      have hr4 : r ^ 4 * U ^ k ≤ r ^ 3 * U ^ (k + 1) := by
        have : r ^ 4 * U ^ k = (r ^ 3 * U ^ k) * r := by ring
        have : r ^ 3 * U ^ (k + 1) = (r ^ 3 * U ^ k) * U := by ring
        rw [this, ‹r ^ 4 * U ^ k = (r ^ 3 * U ^ k) * r›]
        exact Nat.mul_le_mul_left _ hrU
      have h1 := Nat.mul_le_mul_right (r ^ 3 * U ^ (k + 1)) hGle
      have h2 := Nat.mul_le_mul_left ((k + 3) * 2 ^ (k + 3)) hr4
      have e2 : (k + 4) * 2 ^ (k + 4) * r ^ 3 * U ^ (k + 1)
          = 2 ^ (k + 4) * (r ^ 3 * U ^ (k + 1))
            + 2 * ((k + 3) * 2 ^ (k + 3) * (r ^ 3 * U ^ (k + 1))) := by ring
      nlinarith [h1, h2, e2]
    show (U + r) ^ (k + 4) ≤ U ^ (k + 4) + (k + 4) * U ^ (k + 3) * r
      + Gk (k + 4) * U ^ (k + 2) * r ^ 2
      + (k + 4) * 2 ^ (k + 4) * r ^ 3 * U ^ (k + 1)
    calc (U + r) ^ (k + 4) = (U + r) ^ (k + 3) * (U + r) := by ring
      _ ≤ (U ^ (k + 3) + (k + 3) * U ^ (k + 2) * r
            + Gk (k + 3) * U ^ (k + 1) * r ^ 2
            + (k + 3) * 2 ^ (k + 3) * r ^ 3 * U ^ k) * (U + r) :=
          Nat.mul_le_mul_right _ ih
      _ ≤ U ^ (k + 4) + (k + 4) * U ^ (k + 3) * r
            + Gk (k + 4) * U ^ (k + 2) * r ^ 2
            + (k + 4) * 2 ^ (k + 4) * r ^ 3 * U ^ (k + 1) := step

/-- Ключевые оценки carryB: loK ≤ q ≤ hiK при N ≥ 26, 2 ≤ k ≤ 14. -/
theorem carryB_interval {N r k : ℕ} (hN : 26 ≤ N) (hk2 : 2 ≤ k) (hk14 : k ≤ 14)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    FracLeQ (loK k (carryB (10 ^ N) r k)) (10 ^ N) r ∧
    FracGeQ (hiK k (carryB (10 ^ N) r k)) (10 ^ N) r := by
  set U := 10 ^ N with hUdef
  have hU : 0 < U := by positivity
  have hrU : r < U := r_lt_U (by omega) hbound
  have hweak : 20 * r ^ 2 ≤ 27 * U := bound_weakU hbound
  set b := carryB U r k with hbdef
  have hquot : U + k * r + b = (U + r) ^ k / U ^ (k - 1) := by
    unfold carryB at hbdef
    have h := carryB_spec (U := U) (r := r) (k := k) hU (by omega)
    omega
  have hdiv_lt : (U + r) ^ k < (U + k * r + b + 1) * U ^ (k - 1) := by
    have hmod : (U + r) ^ k % U ^ (k - 1) < U ^ (k - 1) :=
      Nat.mod_lt _ (pow_pos hU _)
    have hdm := Nat.div_add_mod ((U + r) ^ k) (U ^ (k - 1))
    rw [← hquot] at hdm
    nlinarith [hdm, hmod]
  have hdiv_le : (U + k * r + b) * U ^ (k - 1) ≤ (U + r) ^ k := by
    rw [hquot]
    exact Nat.div_mul_le_self _ _
  -- верхняя граница q ≤ hiK: Gk k * r² < (b+1) * U
  have hhi : Gk k * r ^ 2 < (b + 1) * U := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hlow := add_pow_lower3 U r k'
    have e1 : (U + (k' + 2) * r + b + 1) * U ^ (k' + 2 - 1)
        = U ^ (k' + 2) + (k' + 2) * U ^ (k' + 1) * r + (b + 1) * U ^ (k' + 1) := by
      have e : k' + 2 - 1 = k' + 1 := by omega
      rw [e]; ring
    rw [e1] at hdiv_lt
    have h2 : Gk (k' + 2) * U ^ k' * r ^ 2 < (b + 1) * U ^ (k' + 1) := by
      nlinarith [hlow, hdiv_lt]
    have e2 : Gk (k' + 2) * U ^ k' * r ^ 2 = (Gk (k' + 2) * r ^ 2) * U ^ k' := by ring
    have e3 : (b + 1) * U ^ (k' + 1) = ((b + 1) * U) * U ^ k' := by ring
    rw [e2, e3] at h2
    exact Nat.lt_of_mul_lt_mul_right h2
  refine ⟨?_, ?_⟩
  · -- loK ≤ q
    unfold FracLeQ loK
    split
    · rename_i hge
      -- (b·10^8 − Gk k)·U ≤ Gk k·10^8·r²
      by_cases hk3 : k = 2
      · subst hk3
        have hb2 : b = r ^ 2 / U := by
          have e : (U + r) ^ 2 = r ^ 2 + U * (U + 2 * r) := by ring
          have hdiv : (U + r) ^ 2 / U ^ (2 - 1) = r ^ 2 / U + (U + 2 * r) := by
            simp only [show 2 - 1 = 1 from rfl, pow_one]
            rw [e, Nat.add_mul_div_left _ _ hU]
          omega
        have hbu : b * U ≤ r ^ 2 := by
          rw [hb2]; exact Nat.div_mul_le_self _ _
        have h := Nat.mul_le_mul_left (10 ^ 8) hbu
        have eprod : b * 10 ^ 8 * U = 10 ^ 8 * (b * U) := by ring
        show (b * 10 ^ 8 - Gk 2) * U ≤ Gk 2 * 10 ^ 8 * r ^ 2
        have hG2 : Gk 2 = 1 := rfl
        rw [hG2, Nat.sub_mul, eprod]
        omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        have hup := add_pow_upper3 (U := U) (r := r) hrU.le k' (by omega)
        have e1 : (U + (k' + 3) * r + b) * U ^ (k' + 3 - 1)
            = U ^ (k' + 3) + (k' + 3) * U ^ (k' + 2) * r + b * U ^ (k' + 2) := by
          have e : k' + 3 - 1 = k' + 2 := by omega
          rw [e]; ring
        rw [e1] at hdiv_le
        have h2 : b * U ^ (k' + 2) ≤ Gk (k' + 3) * U ^ (k' + 1) * r ^ 2
            + (k' + 3) * 2 ^ (k' + 3) * r ^ 3 * U ^ k' := by
          nlinarith [hup, hdiv_le]
        -- делим на U^k': b·U² ≤ Gk·U·r² + K·r³
        have e2 : b * U ^ (k' + 2) = (b * U ^ 2) * U ^ k' := by ring
        have e3 : Gk (k' + 3) * U ^ (k' + 1) * r ^ 2
            + (k' + 3) * 2 ^ (k' + 3) * r ^ 3 * U ^ k'
            = (Gk (k' + 3) * U * r ^ 2 + (k' + 3) * 2 ^ (k' + 3) * r ^ 3) * U ^ k' := by
          ring
        rw [e2, e3] at h2
        have h3 : b * U ^ 2 ≤ Gk (k' + 3) * U * r ^ 2
            + (k' + 3) * 2 ^ (k' + 3) * r ^ 3 :=
          Nat.le_of_mul_le_mul_right h2 (pow_pos hU k')
        have hr12 : r * 10 ^ 12 ≤ U := r_mul_pow12_le hN hbound
        have hK : (k' + 3) * 2 ^ (k' + 3) * 27 ≤ Gk (k' + 3) * 20 * 10 ^ 4 := by
          have hk' : k' ≤ 11 := by omega
          interval_cases k' <;> decide
        -- K·10^8·r³ ≤ Gk·U²
        have hrest : (k' + 3) * 2 ^ (k' + 3) * 10 ^ 8 * r ^ 3
            ≤ Gk (k' + 3) * U ^ 2 := by
          have hr3 : 20 * 10 ^ 12 * r ^ 3 ≤ 27 * U ^ 2 := by
            have e : r ^ 3 = r ^ 2 * r := by ring
            nlinarith [hweak, hr12, e, Nat.zero_le (r ^ 2)]
          have h1 := Nat.mul_le_mul_left ((k' + 3) * 2 ^ (k' + 3)) hr3
          have h2 := Nat.mul_le_mul_right (U ^ 2) hK
          nlinarith [h1, h2]
        -- цель после умножения на U: b·10^8·U² ≤ Gk·10^8·U·r² + Gk·U²
        have hgoalU : (b * 10 ^ 8 - Gk (k' + 3)) * U * U
            ≤ Gk (k' + 3) * 10 ^ 8 * r ^ 2 * U := by
          have h4 : b * 10 ^ 8 * U ^ 2
              ≤ Gk (k' + 3) * 10 ^ 8 * U * r ^ 2 + Gk (k' + 3) * U ^ 2 := by
            have h5 := Nat.mul_le_mul_left (10 ^ 8) h3
            have e1 : 10 ^ 8 * (b * U ^ 2) = b * 10 ^ 8 * U ^ 2 := by ring
            have e2 : 10 ^ 8 * (Gk (k' + 3) * U * r ^ 2
                + (k' + 3) * 2 ^ (k' + 3) * r ^ 3)
                = Gk (k' + 3) * 10 ^ 8 * U * r ^ 2
                  + (k' + 3) * 2 ^ (k' + 3) * 10 ^ 8 * r ^ 3 := by ring
            rw [← e1]
            refine le_trans h5 ?_
            rw [e2]
            exact Nat.add_le_add_left hrest _
          have h6 : Gk (k' + 3) ≤ b * 10 ^ 8 := hge
          rw [Nat.sub_mul, Nat.sub_mul]
          have e1 : b * 10 ^ 8 * U * U = b * 10 ^ 8 * U ^ 2 := by ring
          have e2 : Gk (k' + 3) * U * U = Gk (k' + 3) * U ^ 2 := by ring
          have e3 : Gk (k' + 3) * 10 ^ 8 * r ^ 2 * U
              = Gk (k' + 3) * 10 ^ 8 * U * r ^ 2 := by ring
          clear * - h4 e1 e2 e3
          omega
        have e4 : (b * 10 ^ 8 - Gk (k' + 3)) * U * U
            = ((b * 10 ^ 8 - Gk (k' + 3)) * U) * U := by ring
        have e5 : Gk (k' + 3) * 10 ^ 8 * r ^ 2 * U
            = (Gk (k' + 3) * 10 ^ 8 * r ^ 2) * U := by ring
        rw [e4, e5] at hgoalU
        have := Nat.le_of_mul_le_mul_right hgoalU hU
        calc (b * 10 ^ 8 - Gk (k' + 3)) * U
            ≤ Gk (k' + 3) * 10 ^ 8 * r ^ 2 := this
          _ = Gk (k' + 3) * 10 ^ 8 * r ^ 2 := rfl
    · simp
  · -- q ≤ hiK
    unfold FracGeQ hiK
    exact hhi.le

/-- b_k ≤ 27·Gk k / 20 + 1 (диапазон генерации). -/
theorem carryB_le_range {N r k : ℕ} (hN : 26 ≤ N) (hk2 : 2 ≤ k) (hk14 : k ≤ 14)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    carryB (10 ^ N) r k ≤ 27 * Gk k / 20 + 1 := by
  have h := (carryB_interval hN hk2 hk14 hbound).1
  have hweak : 20 * r ^ 2 ≤ 27 * 10 ^ N := bound_weakU hbound
  have hU : 0 < 10 ^ N := by positivity
  unfold FracLeQ loK at h
  split at h
  · -- (b·10^8 − G)·U ≤ G·10^8·r², 20r² ≤ 27U ⇒ 20b ≤ 27G + 20
    have hG : Gk k ≤ 91 := by
      interval_cases k <;> decide
    have h20 : 20 * carryB (10 ^ N) r k ≤ 27 * Gk k + 20 := by
      by_contra hc
      push_neg at hc
      simp only [] at h
      have h1 := Nat.mul_le_mul_left 20 h
      have h2 := Nat.mul_le_mul_left (Gk k * 10 ^ 8) hweak
      have h3 : (20 * (carryB (10 ^ N) r k * 10 ^ 8 - Gk k)) * 10 ^ N
          ≤ (27 * (Gk k * 10 ^ 8)) * 10 ^ N := by
        have e1 : 20 * ((carryB (10 ^ N) r k * 10 ^ 8 - Gk k) * 10 ^ N)
            = (20 * (carryB (10 ^ N) r k * 10 ^ 8 - Gk k)) * 10 ^ N := by ring
        have e2 : 20 * (Gk k * 10 ^ 8 * r ^ 2)
            = Gk k * 10 ^ 8 * (20 * r ^ 2) := by ring
        have e3 : Gk k * 10 ^ 8 * (27 * 10 ^ N)
            = (27 * (Gk k * 10 ^ 8)) * 10 ^ N := by ring
        omega
      have h4 : 20 * (carryB (10 ^ N) r k * 10 ^ 8 - Gk k)
          ≤ 27 * (Gk k * 10 ^ 8) :=
        Nat.le_of_mul_le_mul_right h3 hU
      rw [Nat.mul_sub] at h4
      have h5 := Nat.mul_lt_mul_right (show 0 < 10 ^ 8 by norm_num) |>.mpr hc
      have e4 : (27 * Gk k + 20) * 10 ^ 8
          = 27 * (Gk k * 10 ^ 8) + 20 * 10 ^ 8 := by ring
      have e5 : 20 * carryB (10 ^ N) r k * 10 ^ 8
          = 20 * (carryB (10 ^ N) r k * 10 ^ 8) := by ring
      omega
    omega
  · -- Gk k > b·10^8 ⇒ b = 0
    rename_i hlt
    push_neg at hlt
    have hG : Gk k ≤ 91 := by
      interval_cases k <;> decide
    have : carryB (10 ^ N) r k = 0 := by
      by_contra hc
      have : 1 ≤ carryB (10 ^ N) r k := Nat.one_le_iff_ne_zero.mpr hc
      nlinarith [hlt, hG, this]
    omega

/-- Кортеж переносов. -/
def bvec (N r : ℕ) : BTuple :=
  0 :: (List.range 13).map fun t => carryB (10 ^ N) r (t + 2)

theorem bvec_getD {N r k : ℕ} (hk1 : 1 ≤ k) (hk14 : k ≤ 14) :
    (bvec N r).getD (k - 1) 0 = carryB (10 ^ N) r k := by
  unfold bvec
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp [carryB]
    | succ k =>
      have h : (0 :: (List.range 13).map fun t => carryB (10 ^ N) r (t + 2)).getD
            (k + 2 - 1) 0
          = ((List.range 13).map fun t => carryB (10 ^ N) r (t + 2)).getD k 0 := rfl
      rw [h]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
      simp
      omega

/-- Принадлежность генерации по интервальной согласованности. -/
theorem mem_genTuples {U r : ℕ} (hU : 0 < U) :
    ∀ (fuel k : ℕ) (lo hi : ℕ × ℕ) (pre bs : List ℕ),
      bs.length = fuel →
      (∀ t, t < fuel →
        FracLeQ (loK (k + t) (bs.getD t 0)) U r ∧
        FracGeQ (hiK (k + t) (bs.getD t 0)) U r ∧
        bs.getD t 0 ≤ 27 * Gk (k + t) / 20 + 1) →
      FracLeQ lo U r → FracGeQ hi U r →
      pre ++ bs ∈ genTuples fuel k lo hi pre := by
  intro fuel
  induction fuel with
  | zero =>
    intro k lo hi pre bs hlen _ _ _
    have : bs = [] := List.length_eq_zero_iff.mp hlen
    simp [genTuples, this]
  | succ fuel ih =>
    intro k lo hi pre bs hlen hcond hlo hhi
    cases bs with
    | nil => simp at hlen
    | cons bk bs =>
      have h0 := hcond 0 (by omega)
      simp only [Nat.add_zero, List.getD_cons_zero] at h0
      have hlen' : bs.length = fuel := by simpa using hlen
      have hcond' : ∀ t, t < fuel →
          FracLeQ (loK (k + 1 + t) (bs.getD t 0)) U r ∧
          FracGeQ (hiK (k + 1 + t) (bs.getD t 0)) U r ∧
          bs.getD t 0 ≤ 27 * Gk (k + 1 + t) / 20 + 1 := by
        intro t ht
        have h := hcond (t + 1) (by omega)
        have e1 : k + (t + 1) = k + 1 + t := by ring
        have e2 : (bk :: bs).getD (t + 1) 0 = bs.getD t 0 := rfl
        rw [e1, e2] at h
        exact h
      have hlo' : FracLeQ (maxFrac lo (loK k bk)) U r :=
        maxFrac_leQ hlo h0.1
      have hhi' : FracGeQ (minFrac hi (hiK k bk)) U r :=
        minFrac_geQ hhi h0.2.1
      have hcross : (maxFrac lo (loK k bk)).1 * (minFrac hi (hiK k bk)).2
          ≤ (minFrac hi (hiK k bk)).1 * (maxFrac lo (loK k bk)).2 := by
        have h1 : (maxFrac lo (loK k bk)).1 * U
            ≤ (maxFrac lo (loK k bk)).2 * r ^ 2 := hlo'
        have h2 : (minFrac hi (hiK k bk)).2 * r ^ 2
            ≤ (minFrac hi (hiK k bk)).1 * U := hhi'
        have h3 : ((maxFrac lo (loK k bk)).1 * (minFrac hi (hiK k bk)).2) * U
            ≤ ((minFrac hi (hiK k bk)).1 * (maxFrac lo (loK k bk)).2) * U := by
          nlinarith [h1, h2,
            Nat.mul_le_mul_right (minFrac hi (hiK k bk)).2 h1,
            Nat.mul_le_mul_right (maxFrac lo (loK k bk)).2 h2]
        exact Nat.le_of_mul_le_mul_right h3 hU
      unfold genTuples
      rw [List.mem_flatMap]
      refine ⟨bk, ?_, ?_⟩
      · rw [List.mem_range]
        omega
      · simp only [hcross, ↓reduceIte]
        have hmem := ih (k + 1) (maxFrac lo (loK k bk)) (minFrac hi (hiK k bk))
          (pre ++ [bk]) bs hlen' hcond' hlo' hhi'
        have e : pre ++ bk :: bs = (pre ++ [bk]) ++ bs := by
          simp [List.append_assoc]
        rw [e]
        exact hmem

theorem bvec_mem_tuples {N r : ℕ} (hN : 26 ≤ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    bvec N r ∈ tuples := by
  unfold tuples bvec
  have hU : 0 < 10 ^ N := by positivity
  have hweak : 20 * r ^ 2 ≤ 27 * 10 ^ N := bound_weakU hbound
  have hmem := mem_genTuples (U := 10 ^ N) (r := r) hU 13 2 (0, 1) (27, 20) [0]
    ((List.range 13).map fun t => carryB (10 ^ N) r (t + 2))
    (by simp)
    (by
      intro t ht
      have hget : ((List.range 13).map fun t => carryB (10 ^ N) r (t + 2)).getD t 0
          = carryB (10 ^ N) r (t + 2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range]
        simp only [Option.map_some, Option.getD_some]
        exact ht
      rw [hget]
      have e : 2 + t = t + 2 := by ring
      rw [e]
      exact ⟨(carryB_interval hN (by omega) (by omega) hbound).1,
        (carryB_interval hN (by omega) (by omega) hbound).2,
        carryB_le_range hN (by omega) (by omega) hbound⟩)
    (by simp [FracLeQ])
    (by
      unfold FracGeQ
      nlinarith [hweak])
  simpa using hmem

theorem bvec_loOf_leQ {N r : ℕ} (hN : 26 ≤ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    FracLeQ (loOf (bvec N r)) (10 ^ N) r := by
  unfold loOf
  refine foldl_maxFrac_leQ (l := List.range 13)
    (f := fun t => loK (t + 2) ((bvec N r).getD (t + 1) 0)) (acc := (0, 1))
    (by simp [FracLeQ]) ?_
  intro t ht
  rw [List.mem_range] at ht
  have hget : (bvec N r).getD (t + 1) 0 = carryB (10 ^ N) r (t + 2) := by
    have h := bvec_getD (N := N) (r := r) (k := t + 2) (by omega) (by omega)
    have e : t + 2 - 1 = t + 1 := by omega
    rw [e] at h
    exact h
  rw [hget]
  exact (carryB_interval hN (by omega) (by omega) hbound).1

theorem bvec_hiOf_geQ {N r : ℕ} (hN : 26 ≤ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    FracGeQ (hiOf (bvec N r)) (10 ^ N) r := by
  unfold hiOf
  refine foldl_minFrac_geQ (l := List.range 13)
    (f := fun t => hiK (t + 2) ((bvec N r).getD (t + 1) 0)) (acc := (27, 20))
    ?_ ?_
  · unfold FracGeQ
    have hweak := bound_weakU hbound
    nlinarith [hweak]
  · intro t ht
    rw [List.mem_range] at ht
    have hget : (bvec N r).getD (t + 1) 0 = carryB (10 ^ N) r (t + 2) := by
      have h := bvec_getD (N := N) (r := r) (k := t + 2) (by omega) (by omega)
      have e : t + 2 - 1 = t + 1 := by omega
      rw [e] at h
      exact h
    rw [hget]
    exact (carryB_interval hN (by omega) (by omega) hbound).2

/-- Цифра сдвига: digit x (m+j) = digit (x / 10^m) j. -/
theorem digit_shift' (x m j : ℕ) : digit x (m + j) = digit (x / 10 ^ m) j := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul]

/-- Чистота окон из отсутствия семёрки в степенях. -/
theorem clean_windows {N r : ℕ}
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) :
    ∀ k, 1 ≤ k → k ≤ 14 → ∀ j, j < N →
      digit (r ^ k) j ≠ 7 ∧
      digit (k * r + (bvec N r).getD (k - 1) 0) j ≠ 7 := by
  intro k hk1 hk14 j hj
  have hU : 0 < 10 ^ N := by positivity
  have hdvd : 10 ^ (j + 1) ∣ 10 ^ N :=
    Nat.pow_dvd_pow 10 (by omega)
  constructor
  · intro hd
    apply hclean k hk1 hk14
    refine ⟨j, ?_⟩
    have hmod : (10 ^ N + r) ^ k % 10 ^ N = r ^ k % 10 ^ N := window_low _ _ _
    have e1 : digit ((10 ^ N + r) ^ k) j = digit (r ^ k) j := by
      apply digit_eq_of_mod_eq
      have h1 : ((10 ^ N + r) ^ k % 10 ^ N) % 10 ^ (j + 1)
          = (10 ^ N + r) ^ k % 10 ^ (j + 1) := Nat.mod_mod_of_dvd _ hdvd
      have h2 : (r ^ k % 10 ^ N) % 10 ^ (j + 1)
          = r ^ k % 10 ^ (j + 1) := Nat.mod_mod_of_dvd _ hdvd
      rw [← h1, ← h2, hmod]
    unfold digit at e1
    rw [e1]; exact hd
  · intro hd
    apply hclean k hk1 hk14
    refine ⟨(k - 1) * N + j, ?_⟩
    have hb : (bvec N r).getD (k - 1) 0 = carryB (10 ^ N) r k :=
      bvec_getD hk1 hk14
    rw [hb] at hd
    have hmod : ((10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)) % 10 ^ N
        = (k * r + carryB (10 ^ N) r k) % 10 ^ N := window_high hU hk1
    have e1 : digit ((10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)) j
        = digit (k * r + carryB (10 ^ N) r k) j := by
      apply digit_eq_of_mod_eq
      have h1 : (((10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)) % 10 ^ N) % 10 ^ (j + 1)
          = ((10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)) % 10 ^ (j + 1) :=
        Nat.mod_mod_of_dvd _ hdvd
      have h2 : ((k * r + carryB (10 ^ N) r k) % 10 ^ N) % 10 ^ (j + 1)
          = (k * r + carryB (10 ^ N) r k) % 10 ^ (j + 1) :=
        Nat.mod_mod_of_dvd _ hdvd
      rw [← h1, ← h2, hmod]
    have e2 : digit ((10 ^ N + r) ^ k) ((k - 1) * N + j)
        = digit ((10 ^ N + r) ^ k / (10 ^ N) ^ (k - 1)) j := by
      rw [digit_shift']
      congr 2
      rw [← pow_mul]
      congr 1
      ring
    unfold digit at e1 e2
    rw [e2, e1]; exact hd

/-- Неособый случай N ≥ 26: связка BBounds + Large. -/
theorem large_case_full {N r : ℕ} (hN : 26 ≤ N) (hr10 : ¬ 10 ∣ r)
    (hr2 : r % 10 ^ 10 ≠ 2)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2)))
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) :
    False := by
  exact large_case_of_mem hN hr10 hr2 (clean_windows hclean)
    (bvec_mem_tuples hN hbound)
    (bvec_loOf_leQ hN hbound) (bvec_hiOf_geQ hN hbound) hbound
