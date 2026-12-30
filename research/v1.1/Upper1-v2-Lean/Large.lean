import LargeSurvives

/-! ## Конечный сертификат и итоговая теорема этапа B -/

theorem tuples_shape {b : BTuple} (hb : b ∈ tuples) :
    b.length = 14 ∧ b.getD 0 0 = 0 ∧ ∀ t, t < 14 → b.getD t 0 ≤ 122 := by
  have hb' := checkAll_mem hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb'
  refine ⟨hb'.1.1.1, hb'.1.1.2, ?_⟩
  intro t ht
  have htb : t < b.length := by omega
  have hmem : b.getD t 0 ∈ b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htb]
    exact List.getElem_mem htb
  have hle := List.all_eq_true.mp hb'.1.2 (b.getD t 0) hmem
  simpa using hle

/-- Знаменатели loOf/hiOf положительны. -/
theorem Gk_pos {k : ℕ} (hk : 2 ≤ k) : 0 < Gk k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  unfold Gk
  apply Nat.div_pos _ (by norm_num)
  show 2 ≤ (k + 2) * (k + 1)
  nlinarith [Nat.zero_le k]

theorem foldl_loK_den_pos {b : BTuple} :
    ∀ (l : List ℕ) (acc : ℕ × ℕ), 0 < acc.2 →
      (∀ t ∈ l, 0 < (loK (t + 2) (b.getD (t + 1) 0)).2) →
      0 < (l.foldl (fun a t => maxFrac a (loK (t + 2) (b.getD (t + 1) 0))) acc).2 := by
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons t l ih =>
    intro acc hacc hf
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun s hs => hf s (List.mem_cons_of_mem t hs))
    unfold maxFrac
    split
    · exact hf t (List.mem_cons_self)
    · exact hacc

theorem foldl_hiK_den_pos {b : BTuple} :
    ∀ (l : List ℕ) (acc : ℕ × ℕ), 0 < acc.2 →
      (∀ t ∈ l, 0 < (hiK (t + 2) (b.getD (t + 1) 0)).2) →
      0 < (l.foldl (fun a t => minFrac a (hiK (t + 2) (b.getD (t + 1) 0))) acc).2 := by
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons t l ih =>
    intro acc hacc hf
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun s hs => hf s (List.mem_cons_of_mem t hs))
    unfold minFrac
    split
    · exact hacc
    · exact hf t (List.mem_cons_self)

theorem loOf_den_pos (b : BTuple) : 0 < (loOf b).2 := by
  unfold loOf
  refine foldl_loK_den_pos (List.range 13) (0, 1) Nat.zero_lt_one ?_
  intro t ht
  rw [List.mem_range] at ht
  unfold loK
  split
  · exact Nat.mul_pos (Gk_pos (by omega)) (by norm_num)
  · exact Nat.zero_lt_one

theorem hiOf_den_pos (b : BTuple) : 0 < (hiOf b).2 := by
  unfold hiOf
  refine foldl_hiK_den_pos (List.range 13) (27, 20) (by norm_num) ?_
  intro t ht
  rw [List.mem_range] at ht
  unfold hiK
  exact Gk_pos (by omega)

theorem large_check : ∀ b ∈ tuples, suffixEmpty prefixTable b (loOf b) (hiOf b) = true := by
  intro b hb
  have hb' := checkAll_mem hb
  simp only [Bool.and_eq_true] at hb'
  exact hb'.2

/-- Итог этапа B для родителя: чистый неособый r при N ≥ 26 с кортежем
    b ∈ tuples и q = r²/10^N ∈ [loOf b, hiOf b] невозможен. -/
theorem large_case_of_mem {N r : ℕ} {b : BTuple}
    (hN : 26 ≤ N) (hr10 : ¬ 10 ∣ r) (hr2 : r % 10 ^ 10 ≠ 2)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ∀ j, j < N →
      digit (r ^ k) j ≠ 7 ∧ digit (k * r + b.getD (k - 1) 0) j ≠ 7)
    (hb : b ∈ tuples)
    (hqlo : (loOf b).1 * 10 ^ N ≤ (loOf b).2 * r ^ 2)
    (hqhi : (hiOf b).2 * r ^ 2 ≤ (hiOf b).1 * 10 ^ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    False := by
  have hfalse := suffixEmpty_false_of_clean prefixTable_spec hN hr10 hr2 hclean
    (tuples_shape hb).2.2 (loOf_den_pos b) (hiOf_den_pos b) hqlo hqhi hbound
  have htrue := large_check b hb
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

