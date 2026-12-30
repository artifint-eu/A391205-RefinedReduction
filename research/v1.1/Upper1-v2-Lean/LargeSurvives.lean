import LargeAux

/-! ## Сохранение истинного остатка в суффиксном поиске (B1) -/

theorem survives_of_clean {N r : ℕ} {b : BTuple} {lo hi : ℕ × ℕ}
    {table : List (State × List ℕ)}
    (htable : ∀ entry ∈ table, entry.2 = prefixesOf entry.1)
    (hN : 26 ≤ N) (hr10 : ¬ 10 ∣ r) (hr2 : r % 10 ^ 10 ≠ 2)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ∀ j, j < N →
      digit (r ^ k) j ≠ 7 ∧ digit (k * r + b.getD (k - 1) 0) j ≠ 7)
    (hb : ∀ t, t < 14 → b.getD t 0 ≤ 122)
    (hloDen : 0 < lo.2) (hhiDen : 0 < hi.2)
    (hqlo : lo.1 * 10 ^ N ≤ lo.2 * r ^ 2)
    (hqhi : hi.2 * r ^ 2 ≤ hi.1 * 10 ^ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    ∀ (fuel j pj : ℕ), pj = 10 ^ j → j + fuel = 26 →
      survives table b lo hi fuel j pj (r % 10 ^ j) = true := by
  intro fuel
  induction fuel with
  | zero => intro j pj _ _; rfl
  | succ fuel ih =>
    intro j pj hpj hj
    subst hpj
    have hj26 : j < 26 := by omega
    have hjN : j < N := by omega
    unfold survives
    rw [List.any_eq_true]
    refine ⟨digit r j, ?_, ?_⟩
    · -- цифра принадлежит списку кандидатов
      by_cases hj0 : j = 0
      · have hd0 : digit r 0 = r % 10 := by simp [digit]
        have hne : digit r j ≠ 0 := by
          rw [hj0, hd0]
          intro h
          exact hr10 (Nat.dvd_of_mod_eq_zero h)
        have hlt := digit_lt_ten r j
        rw [if_pos hj0, List.mem_range']
        exact ⟨digit r j - 1, by omega, by omega⟩
      · rw [if_neg hj0, List.mem_range]
        exact digit_lt_ten r j
    · -- ветвь d = digit r j выживает
      have hv : r % 10 ^ j + digit r j * 10 ^ j = r % 10 ^ (j + 1) :=
        (mod_succ_eq r j).symm
      simp only [hv]
      have hspecial : (j < 9 || r % 10 ^ (j + 1) % 10 ^ 10 != 2) = true := by
        by_cases hj9 : 9 ≤ j
        · have hmod : r % 10 ^ (j + 1) % 10 ^ 10 = r % 10 ^ 10 :=
            Nat.mod_mod_of_dvd r (pow_dvd_pow 10 (by omega))
          have hbne : (r % 10 ^ 10 != 2) = true := by
            simp only [bne_iff_ne, ne_eq]
            exact hr2
          rw [hmod, hbne, Bool.or_true]
        · simp [show j < 9 by omega]
      have hdig : digitOK b j (10 ^ j) (r % 10 ^ (j + 1)) = true :=
        digitOK_of_clean (fun k hk1 hk14 => hclean k hk1 hk14 j hjN)
      have hprefix : (j != 2 || prefixOKWith table b lo hi (r % 10 ^ (j + 1))) = true := by
        by_cases hj2 : j = 2
        · subst hj2
          have h1000 : r % 10 ^ (2 + 1) = r % 1000 := by norm_num
          rw [h1000]
          simp [prefixOKWith_of_clean htable hN hclean hb hloDen hhiDen hqlo hqhi hbound]
        · simp [hj2]
      have hnext : survives table b lo hi fuel (j + 1) (10 ^ j * 10)
          (r % 10 ^ (j + 1)) = true :=
        ih (j + 1) (10 ^ j * 10) (pow_succ 10 j).symm (by omega)
      simp only [hspecial, hdig, hprefix, hnext, Bool.and_true, Bool.true_and]

/-- Лемма сохранения: чистый неособый r с q ∈ [lo, hi] не теряется поиском,
    т.е. suffixEmpty = false. -/
theorem suffixEmpty_false_of_clean {N r : ℕ} {b : BTuple} {lo hi : ℕ × ℕ}
    {table : List (State × List ℕ)}
    (htable : ∀ entry ∈ table, entry.2 = prefixesOf entry.1)
    (hN : 26 ≤ N) (hr10 : ¬ 10 ∣ r) (hr2 : r % 10 ^ 10 ≠ 2)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ∀ j, j < N →
      digit (r ^ k) j ≠ 7 ∧ digit (k * r + b.getD (k - 1) 0) j ≠ 7)
    (hb : ∀ t, t < 14 → b.getD t 0 ≤ 122)
    (hloDen : 0 < lo.2) (hhiDen : 0 < hi.2)
    (hqlo : lo.1 * 10 ^ N ≤ lo.2 * r ^ 2)
    (hqhi : hi.2 * r ^ 2 ≤ hi.1 * 10 ^ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    suffixEmpty table b lo hi = false := by
  have h := survives_of_clean htable hN hr10 hr2 hclean hb hloDen hhiDen hqlo hqhi hbound 26 0 1 rfl (by norm_num)
  simp only [pow_zero, Nat.mod_one] at h
  unfold suffixEmpty
  simp only [h, Bool.not_true]

