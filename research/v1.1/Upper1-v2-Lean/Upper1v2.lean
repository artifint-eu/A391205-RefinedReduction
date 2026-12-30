import Core
import BBounds
import Finite
import Special

/-
Upper1v2: итоговая теорема ТЗ §2.
Сборка: нормализация A1 (сильная индукция по N), Finite (N ≤ 25),
Special (N ≥ 26, r ≡ 2 mod 10^10), Large+BBounds (N ≥ 26, неособая).
-/

theorem upper1_v2_aux : ∀ N r : ℕ, 1 ≤ N → 1 ≤ r →
    20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2)) →
    (∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro r hN hr hbound hclean
    by_cases h10 : 10 ∣ r
    · -- нормализация: (N, r) → (N-1, r/10)
      by_cases hN1 : N = 1
      · subst hN1
        obtain ⟨s, hs⟩ := h10
        simp at hbound
        have hr10 : 10 ≤ r := by omega
        nlinarith [hr10, hbound]
      · have hN2 : 2 ≤ N := by omega
        obtain ⟨s, hs⟩ := h10
        have h10' : 10 ∣ r := ⟨s, hs⟩
        have hs1 : 1 ≤ s := by omega
        have hr10 : r / 10 = s := by
          rw [hs]; exact Nat.mul_div_cancel_left s (by norm_num)
        apply ih (N - 1) (by omega) s (by omega) hs1
        · have h := bound_preserved hN2 h10' hbound
          rwa [hr10] at h
        · intro k hk1 hk14 hseven
          apply hclean k hk1 hk14
          have e : 10 ^ N + r = 10 * (10 ^ (N - 1) + s) := by
            rw [hs]
            have hpow : (10 : ℕ) ^ N = 10 * 10 ^ (N - 1) := by
              conv_lhs => rw [show N = (N - 1) + 1 by omega]
              rw [pow_succ']
            rw [hpow]; ring
          rw [e]
          exact (hasSeven_pow_ten_mul _ _).mpr hseven
    · by_cases hN25 : N ≤ 25
      · exact finite_case hN hN25 hr h10 hbound hclean
      · have hN26 : 26 ≤ N := by omega
        by_cases hr2 : r % 10 ^ 10 = 2
        · exact special_case hN26 hr hbound hr2 hclean
        · exact large_case_full hN26 h10 hr2 hbound hclean

/-- Теорема Upper1-v2 ровно по ТЗ §2. -/
theorem upper1_v2 (N r : ℕ)
    (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ HasSeven ((10 ^ N + r) ^ k) := by
  by_contra h
  push_neg at h
  exact upper1_v2_aux N r hN hr hbound h

#print axioms upper1_v2
