import LargeCheck
import Mathlib.Data.Nat.Log

/-! ## Вспомогательные леммы о цифрах -/

/-- Цифра j определяется остатком по модулю 10^(j+1). -/
theorem digit_eq_mod_div (x j : ℕ) :
    digit x j = (x % 10 ^ (j + 1)) / 10 ^ j := by
  set A := 10 ^ j with hA
  have hApos : 0 < A := pow_pos (by norm_num) j
  have h10 : 10 ^ (j + 1) = 10 * A := by rw [pow_succ']
  have hR : x % (10 * A) < 10 * A := Nat.mod_lt x (by positivity)
  have hdiv : x / A = 10 * (x / (10 * A)) + (x % (10 * A)) / A := by
    have hx : x = (10 * A) * (x / (10 * A)) + x % (10 * A) :=
      (Nat.div_add_mod x (10 * A)).symm
    conv_lhs => rw [hx]
    have e : (10 * A) * (x / (10 * A)) + x % (10 * A)
        = x % (10 * A) + A * (10 * (x / (10 * A))) := by ring
    rw [e, Nat.add_mul_div_left _ _ hApos]
    omega
  unfold digit
  rw [h10, hdiv]
  have hlt : (x % (10 * A)) / A < 10 := by
    rw [Nat.div_lt_iff_lt_mul hApos]
    exact hR
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Равные остатки mod 10^(j+1) дают равную цифру j. -/
theorem digit_eq_of_mod_eq {x y j : ℕ}
    (h : x % 10 ^ (j + 1) = y % 10 ^ (j + 1)) :
    digit x j = digit y j := by
  rw [digit_eq_mod_div, digit_eq_mod_div, h]

theorem digit_lt_ten (x j : ℕ) : digit x j < 10 :=
  Nat.mod_lt _ (by norm_num)

/-- Чистота цифры j истинного r переносится на остаток v = r mod 10^(j+1):
    индукция по digitOKAux с инвариантом powk = v^(k+1) mod 10^(j+1). -/
theorem digitOKAux_of_clean {b : BTuple} {r j : ℕ}
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 →
      digit (r ^ k) j ≠ 7 ∧ digit (k * r + b.getD (k - 1) 0) j ≠ 7) :
    ∀ (fuel k powk : ℕ), k + fuel = 14 →
      powk = (r % 10 ^ (j + 1)) ^ (k + 1) % 10 ^ (j + 1) →
      digitOKAux b (r % 10 ^ (j + 1)) (10 ^ j) (10 ^ j * 10) fuel k powk
        = true := by
  intro fuel
  induction fuel with
  | zero => intro k powk _ _; rfl
  | succ fuel ih =>
    intro k powk hk hpowk
    have hk14 : k < 14 := by omega
    obtain ⟨h1, h2⟩ := hclean (k + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    have hpowdigit : (powk / 10 ^ j) % 10 ≠ 7 := by
      have hdig : digit powk j = digit (r ^ (k + 1)) j := by
        apply digit_eq_of_mod_eq
        rw [hpowk, Nat.mod_mod]
        exact Nat.ModEq.pow (k + 1) (Nat.mod_modEq r (10 ^ (j + 1)))
      show digit powk j ≠ 7
      rw [hdig]; exact h1
    have hlin : (((k + 1) * (r % 10 ^ (j + 1)) + b.getD k 0) / 10 ^ j) % 10
        ≠ 7 := by
      have hdig : digit ((k + 1) * (r % 10 ^ (j + 1)) + b.getD k 0) j
          = digit ((k + 1) * r + b.getD k 0) j := by
        apply digit_eq_of_mod_eq
        exact ((Nat.mod_modEq r (10 ^ (j + 1))).mul_left (k + 1)).add_right _
      show digit ((k + 1) * (r % 10 ^ (j + 1)) + b.getD k 0) j ≠ 7
      rw [hdig]; exact h2
    have hnext : digitOKAux b (r % 10 ^ (j + 1)) (10 ^ j) (10 ^ j * 10)
        fuel (k + 1) ((powk * (r % 10 ^ (j + 1))) % (10 ^ j * 10)) = true := by
      apply ih (k + 1) _ (by omega)
      have hm : 10 ^ j * 10 = 10 ^ (j + 1) := (pow_succ 10 j).symm
      rw [hm, hpowk, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
    simp only [digitOKAux, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨hpowdigit, hlin⟩, hnext⟩

theorem digitOK_of_clean {b : BTuple} {r j : ℕ}
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 →
      digit (r ^ k) j ≠ 7 ∧ digit (k * r + b.getD (k - 1) 0) j ≠ 7) :
    digitOK b j (10 ^ j) (r % 10 ^ (j + 1)) = true := by
  unfold digitOK
  apply digitOKAux_of_clean hclean 14 0 _ rfl
  have hm : 10 ^ j * 10 = 10 ^ (j + 1) := (pow_succ 10 j).symm
  rw [hm]
  simp

/-- Разложение остатка: r mod 10^(j+1) = r mod 10^j + digit_j(r)·10^j. -/
theorem mod_succ_eq (r j : ℕ) :
    r % 10 ^ (j + 1) = r % 10 ^ j + digit r j * 10 ^ j := by
  set A := 10 ^ j with hA
  have hApos : 0 < A := pow_pos (by norm_num) j
  have h10 : 10 ^ (j + 1) = 10 * A := by rw [pow_succ']
  have hQ : r / A = 10 * ((r / A) / 10) + digit r j := by
    unfold digit
    rw [← hA]
    omega
  have hr : r = (r % A) + digit r j * A + ((r / A) / 10) * (10 * A) := by
    have h1 : A * (r / A) + r % A = r := Nat.div_add_mod r A
    have h2 : A * (r / A) = digit r j * A + ((r / A) / 10) * (10 * A) := by
      conv_lhs => rw [hQ]
      ring
    omega
  have hlt : r % A + digit r j * A < 10 * A := by
    have h1 : r % A < A := Nat.mod_lt r hApos
    have h2 : digit r j ≤ 9 := by have := digit_lt_ten r j; omega
    have h3 := Nat.mul_le_mul_right A h2
    omega
  conv_lhs => rw [h10, hr]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Деление сдвинутого числа: (A·X + u)/(A·B) = X/B при u < A. -/
theorem div_shift {A B X u : ℕ} (hA : 0 < A) (hB : 0 < B) (hu : u < A) :
    (A * X + u) / (A * B) = X / B := by
  apply Nat.div_eq_of_lt_le
  · have hX : B * (X / B) ≤ X := Nat.mul_div_le X B
    calc X / B * (A * B) = A * (B * (X / B)) := by ring
      _ ≤ A * X := Nat.mul_le_mul_left A hX
      _ ≤ A * X + u := Nat.le_add_right _ _
  · have hR : X % B < B := Nat.mod_lt X hB
    have hdecomp : X = B * (X / B) + X % B := (Nat.div_add_mod X B).symm
    have hlt : A * X + u < (X / B + 1) * (A * B) := by
      have e1 : A * X + u = A * B * (X / B) + (A * (X % B) + u) := by
        conv_lhs => rw [hdecomp]
        ring
      have e2 : (X / B + 1) * (A * B) = A * B * (X / B) + A * B := by ring
      rw [e1, e2]
      have h3 : A * (X % B) + u < A * B := by
        calc A * (X % B) + u < A * (X % B) + A := by omega
          _ = A * (X % B + 1) := by ring
          _ ≤ A * B := Nat.mul_le_mul_left A hR
      omega
    exact hlt

/-- Цифра сдвинутого числа: digit_{i+m}(10^m·X + u) = digit_i(X), u < 10^m. -/
theorem digit_shift {X u i m : ℕ} (hu : u < 10 ^ m) :
    digit (10 ^ m * X + u) (i + m) = digit X i := by
  unfold digit
  have hpow : 10 ^ (i + m) = 10 ^ m * 10 ^ i := by rw [pow_add]; ring
  rw [hpow, div_shift (pow_pos (by norm_num) m) (pow_pos (by norm_num) i) hu]

theorem noSevenAux_of_forall_digit :
    ∀ (fuel x : ℕ), (∀ j, digit x j ≠ 7) → noSevenAux fuel x = true := by
  intro fuel
  induction fuel with
  | zero => intro x _; rfl
  | succ fuel ih =>
    intro x h
    simp only [noSevenAux, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · have h0 : digit x 0 = x % 10 := by simp [digit]
      rw [← h0]; exact h 0
    · apply ih
      intro j
      have hdig : digit (x / 10) j = digit x (j + 1) := by
        unfold digit
        rw [Nat.div_div_eq_div_mul, show 10 * 10 ^ j = 10 ^ (j + 1) by
          rw [pow_succ']]
      rw [hdig]; exact h (j + 1)

theorem noSeven6_of_forall_digit {x : ℕ} (h : ∀ j, digit x j ≠ 7) :
    noSeven6 x = true :=
  noSevenAux_of_forall_digit 6 x h

/-! ## Автомат переносов: состояние после j цифр -/

/-- Состояние автомата после обработки j младших цифр r:
    s_k = ⌊(k·(r mod 10^j) + b_k)/10^j⌋. -/
def sOf (b : BTuple) (r j : ℕ) : State :=
  (List.range 14).map fun t => ((t + 1) * (r % 10 ^ j) + b.getD t 0) / 10 ^ j

theorem getD_sOf {b : BTuple} {r j t : ℕ} (ht : t < 14) :
    (sOf b r j).getD t 0 = ((t + 1) * (r % 10 ^ j) + b.getD t 0) / 10 ^ j := by
  unfold sOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
  rfl

theorem tOf_eq_sOf (b : BTuple) (r : ℕ) : tOf b (r % 1000) = sOf b r 3 := by
  unfold tOf sOf
  norm_num

/-- Арифметика одного шага переноса для одной координаты k. -/
theorem carry_step_arith (k bk r j : ℕ) :
    ((k * (r % 10 ^ j) + bk) / 10 ^ j + digit r j * k) % 10
        = digit (k * r + bk) j ∧
    (k * (r % 10 ^ (j + 1)) + bk) / 10 ^ (j + 1)
        = ((k * (r % 10 ^ j) + bk) / 10 ^ j + digit r j * k) / 10 := by
  set A := 10 ^ j with hA
  have hApos : 0 < A := pow_pos (by norm_num) j
  have h10 : 10 ^ (j + 1) = 10 * A := by rw [pow_succ']
  set s := (k * (r % A) + bk) / A with hs
  set u := (k * (r % A) + bk) % A with hu
  have hu_lt : u < A := Nat.mod_lt _ hApos
  have hX : k * (r % A) + bk = A * s + u := (Nat.div_add_mod _ A).symm
  have hX' : k * (r % (10 * A)) + bk = A * (s + digit r j * k) + u := by
    have hmod : r % (10 * A) = r % A + digit r j * A := by
      have := mod_succ_eq r j
      rw [h10] at this
      exact this
    rw [hmod]
    have : k * (r % A + digit r j * A) + bk
        = (k * (r % A) + bk) + A * (digit r j * k) := by ring
    rw [this, hX]; ring
  constructor
  · -- digit (k r + bk) j = (s + digit r j * k) % 10
    have hkr : k * r + bk
        = A * (s + digit r j * k) + u + (10 * A) * (k * (r / (10 * A))) := by
      have hr : r = (10 * A) * (r / (10 * A)) + r % (10 * A) :=
        (Nat.div_add_mod r (10 * A)).symm
      calc k * r + bk = (k * (r % (10 * A)) + bk) + (10 * A) * (k * (r / (10 * A))) := by
            conv_lhs => rw [hr]
            ring
        _ = A * (s + digit r j * k) + u + (10 * A) * (k * (r / (10 * A))) := by
            rw [hX']
    show (s + digit r j * k) % 10 = ((k * r + bk) / A) % 10
    have hdiv : (k * r + bk) / A
        = (s + digit r j * k) + 10 * (k * (r / (10 * A))) := by
      rw [hkr]
      have e : A * (s + digit r j * k) + u + (10 * A) * (k * (r / (10 * A)))
          = u + A * (s + digit r j * k + 10 * (k * (r / (10 * A)))) := by ring
      rw [e, Nat.add_mul_div_left _ _ hApos, Nat.div_eq_of_lt hu_lt, Nat.zero_add]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · rw [h10, hX']
    have e : (A * (s + digit r j * k) + u) / (10 * A)
        = (A * (s + digit r j * k) + u) / (A * 10) := by rw [Nat.mul_comm 10 A]
    rw [e, div_shift hApos (by norm_num) hu_lt]

/-- Шаг автомата по очередной цифре r: sOf j → sOf (j+1),
    если цифра j всех линейных форм чиста. -/
theorem step_sOf {b : BTuple} {r j : ℕ}
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → digit (k * r + b.getD (k - 1) 0) j ≠ 7) :
    step M14 (sOf b r j) (digit r j) = some (sOf b r (j + 1)) := by
  have hzip : M14.zip (sOf b r j) = (List.range 14).map fun t =>
      ((t + 1), ((t + 1) * (r % 10 ^ j) + b.getD t 0) / 10 ^ j) := by
    unfold M14 sOf
    rw [List.zip_map,
      show (List.range 14).zip (List.range 14)
          = (List.range 14).map (fun t => (t, t)) from by decide,
      List.map_map]
    apply List.map_congr_left
    intro t _
    rfl
  unfold step
  rw [hzip]
  have hall : ((List.range 14).map fun t =>
      ((t + 1), ((t + 1) * (r % 10 ^ j) + b.getD t 0) / 10 ^ j)).all
      (fun p => (p.2 + digit r j * p.1) % 10 != 7) = true := by
    rw [List.all_map]
    rw [List.all_eq_true]
    intro t ht
    rw [List.mem_range] at ht
    have h := (carry_step_arith (t + 1) (b.getD t 0) r j).1
    have hc := hclean (t + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hc
    simp only [Function.comp_apply, bne_iff_ne, ne_eq, h]
    exact hc
  rw [if_pos hall]
  congr 1
  unfold sOf
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  have h := (carry_step_arith (t + 1) (b.getD t 0) r j).2
  simp only [Function.comp_apply]
  exact h.symm


/-! ## Замыкание автомата: достижимость -/

theorem mem_foldl_insertState {s : State} :
    ∀ (l acc : List State), s ∈ acc ∨ s ∈ l →
      s ∈ l.foldl insertState acc := by
  intro l
  induction l with
  | nil =>
    intro acc h
    cases h with
    | inl h => exact h
    | inr h => cases h
  | cons x l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    unfold insertState
    split
    · rename_i hc
      cases h with
      | inl h => exact Or.inl h
      | inr h =>
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          exact Or.inl (List.contains_iff_mem.mp hc)
        | inr h => exact Or.inr h
    · cases h with
      | inl h => exact Or.inl (List.mem_cons_of_mem x h)
      | inr h =>
        cases List.mem_cons.mp h with
        | inl heq =>
          subst heq
          exact Or.inl List.mem_cons_self
        | inr h => exact Or.inr h

theorem mem_expandStates {s : State} {states : List State}
    (h : s ∈ states) : s ∈ expandStates states := by
  unfold expandStates
  apply mem_foldl_insertState
  exact Or.inr (List.mem_append_left _ h)

theorem mem_closureIter {s : State} :
    ∀ (fuel : ℕ) (states : List State), s ∈ states →
      s ∈ closureIter fuel states := by
  intro fuel
  induction fuel with
  | zero => intro states h; exact h
  | succ fuel ih =>
    intro states h
    simp only [closureIter]
    split
    · exact mem_expandStates h
    · exact ih _ (mem_expandStates h)

theorem mem_closureList_self (t : State) : t ∈ closureList t :=
  mem_closureIter 60 [t] (by simp)

theorem mem_of_checkClosed {states : List State} {s s' : State} {d : ℕ}
    (hclosed : checkClosed M14 states = true) (hs : s ∈ states)
    (hd : d < 10) (hstep : step M14 s d = some s') : s' ∈ states := by
  unfold checkClosed at hclosed
  rw [List.all_eq_true] at hclosed
  have h := hclosed s hs
  rw [List.all_eq_true] at h
  have h2 := h d (List.mem_range.mpr hd)
  rw [hstep] at h2
  exact List.contains_iff_mem.mp h2

/-- Истинное состояние sOf m достижимо из t = sOf 3 и лежит в замыкании,
    если замыкание замкнуто и цифры 3..m−1 линейных форм чисты. -/
theorem sOf_mem_closureList {b : BTuple} {r m : ℕ} (hm : 3 ≤ m)
    (hclosed : checkClosed M14 (closureList (sOf b r 3)) = true)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ∀ j, j < m →
      digit (k * r + b.getD (k - 1) 0) j ≠ 7) :
    sOf b r m ∈ closureList (sOf b r 3) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = 3 + i := ⟨m - 3, by omega⟩
  induction i with
  | zero => simpa using mem_closureList_self (sOf b r 3)
  | succ i ih =>
    have ih' := ih (by omega) (fun k hk1 hk14 j hj => hclean k hk1 hk14 j (by omega))
    have hstep : step M14 (sOf b r (3 + i)) (digit r (3 + i))
        = some (sOf b r (3 + i + 1)) := by
      have h := step_sOf (b := b) (r := r) (j := 3 + i)
        (fun k hk1 hk14 => hclean k hk1 hk14 (3 + i) (by omega))
      rwa [show 3 + i + 1 = 3 + i + 1 from rfl] at h ⊢
    have := mem_of_checkClosed hclosed ih' (digit_lt_ten r _) hstep
    rwa [show 3 + (i + 1) = 3 + i + 1 by omega]

/-! ## Границы на r -/

/-- Из границы ТЗ: r < 2·10^(N/2). -/
theorem r_lt {N r : ℕ}
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    r < 2 * 10 ^ (N / 2) := by
  by_contra h
  push_neg at h
  have hsq : (2 * 10 ^ (N / 2)) ^ 2 ≤ r ^ 2 :=
    Nat.pow_le_pow_left h 2
  have he : (2 * 10 ^ (N / 2)) ^ 2 = 4 * 10 ^ (2 * (N / 2)) := by
    have hpow2 : (10 ^ (N / 2)) ^ 2 = 10 ^ (2 * (N / 2)) := by
      rw [show 2 * (N / 2) = (N / 2) * 2 by omega, pow_mul]
    rw [mul_pow, hpow2]
    norm_num
  rw [he] at hsq
  have hP : 0 < 10 ^ (2 * (N / 2)) := pow_pos (by norm_num) _
  nlinarith [hbound, hsq, hP]

/-- При N ≥ 26: 14r + 122 < 10^N, так что kr + b_k < 10^N при k ≤ 14, b_k ≤ 122. -/
theorem fourteen_r_add_lt {N r : ℕ} (hN : 26 ≤ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    14 * r + 122 < 10 ^ N := by
  have hr := r_lt hbound
  have h1 : 10 ^ (N / 2) ≤ 10 ^ (N - 13) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 10 ^ N = 10 ^ 13 * 10 ^ (N - 13) := by
    rw [← pow_add]; congr 1; omega
  have h3 : 1 ≤ 10 ^ (N - 13) := Nat.one_le_pow _ _ (by norm_num)
  rw [h2]
  nlinarith [hr, h1, h3]

/-- Слабая форма границы: 20r² ≤ 27·10^N (обе чётности). -/
theorem bound_weak {N r : ℕ}
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    20 * r ^ 2 ≤ 27 * 10 ^ N := by
  refine le_trans hbound ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by norm_num)
  omega

/-! ## Префиксный фильтр: сохранение истинного r (B2/B3) -/

theorem prefixOKWith_of_clean {N r : ℕ} {b : BTuple} {lo hi : ℕ × ℕ}
    {table : List (State × List ℕ)}
    (htable : ∀ entry ∈ table, entry.2 = prefixesOf entry.1)
    (hN : 26 ≤ N)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ∀ j, j < N →
      digit (r ^ k) j ≠ 7 ∧ digit (k * r + b.getD (k - 1) 0) j ≠ 7)
    (hb : ∀ t, t < 14 → b.getD t 0 ≤ 122)
    (hloDen : 0 < lo.2) (hhiDen : 0 < hi.2)
    (hqlo : lo.1 * 10 ^ N ≤ lo.2 * r ^ 2)
    (hqhi : hi.2 * r ^ 2 ≤ hi.1 * 10 ^ N)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    prefixOKWith table b lo hi (r % 1000) = true := by
  unfold prefixOKWith
  by_cases hlo : 100 * lo.1 < lo.2
  · rw [if_pos hlo]
  · rw [if_neg hlo]
    dsimp only []
    -- lo ≥ 1/100, значит 10^N ≤ 100 r² и r ≥ 10^12
    have hlo' : lo.2 ≤ 100 * lo.1 := Nat.le_of_not_lt hlo
    have h100 : 10 ^ N ≤ 100 * r ^ 2 := by
      have h1 : lo.2 * 10 ^ N ≤ 100 * lo.2 * r ^ 2 := by
        calc lo.2 * 10 ^ N ≤ (100 * lo.1) * 10 ^ N :=
              Nat.mul_le_mul_right (10 ^ N) hlo'
          _ = 100 * (lo.1 * 10 ^ N) := by ring
          _ ≤ 100 * (lo.2 * r ^ 2) := by
              exact Nat.mul_le_mul_left 100 hqlo
          _ = 100 * lo.2 * r ^ 2 := by ring
      have h2 : lo.2 * 10 ^ N ≤ lo.2 * (100 * r ^ 2) := by
        calc lo.2 * 10 ^ N ≤ 100 * lo.2 * r ^ 2 := h1
          _ = lo.2 * (100 * r ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 hloDen
    have hr12 : 10 ^ 12 ≤ r := by
      by_contra h
      push_neg at h
      have hsq : r ^ 2 < (10 ^ 12) ^ 2 := by
        apply Nat.pow_lt_pow_left h (by norm_num)
      have hN26 : (10 : ℕ) ^ 26 ≤ 10 ^ N :=
        Nat.pow_le_pow_right (by norm_num) hN
      have h26 : (10 : ℕ) ^ 26 = 100 * (10 ^ 12) ^ 2 := by norm_num
      nlinarith [h100, hsq, hN26, h26]
    have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr12
    -- старший блок p: L = log10 r, m = L - 3, p = r / 10^m ∈ [1000, 10000)
    set L := Nat.log 10 r with hL
    have hL12 : 12 ≤ L := by
      rw [hL]
      exact Nat.le_log_of_pow_le (by norm_num) hr12
    have hpowL : 10 ^ L ≤ r := Nat.pow_log_le_self 10 (by omega)
    have hrpowL : r < 10 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
    set m := L - 3 with hm
    have hm9 : 9 ≤ m := by omega
    have hLm : L = m + 3 := by omega
    set p := r / 10 ^ m with hp
    have hp1000 : 1000 ≤ p := by
      rw [hp, Nat.le_div_iff_mul_le (pow_pos (by norm_num) m)]
      calc 1000 * 10 ^ m = 10 ^ L := by rw [hLm, pow_add]; norm_num; ring
        _ ≤ r := hpowL
    have hp10000 : p < 10000 := by
      rw [hp, Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) m)]
      calc r < 10 ^ (L + 1) := hrpowL
        _ = 10000 * 10 ^ m := by
            rw [hLm, show m + 3 + 1 = m + 4 by omega, pow_add]; norm_num; ring
    have h14 : 14 * r + 122 < 10 ^ N := fourteen_r_add_lt hN hbound
    have hmN : m < N := by
      have hrN : r < 10 ^ N := by omega
      have : 10 ^ L < 10 ^ N := lt_of_le_of_lt hpowL hrN
      have hLN : L < N := by
        by_contra h
        push_neg at h
        exact absurd (Nat.pow_le_pow_right (by norm_num : 0 < 10) h)
          (Nat.not_le_of_gt this)
      omega
    -- разложение r = p·10^m + v
    set v := r % 10 ^ m with hv
    have hvlt : v < 10 ^ m := Nat.mod_lt r (pow_pos (by norm_num) m)
    have hrdecomp : r = p * 10 ^ m + v := by
      have h := Nat.div_add_mod r (10 ^ m)
      rw [← hp, ← hv] at h
      have e : 10 ^ m * p = p * 10 ^ m := by ring
      omega
    -- оценки p²·10^(2m) ≤ r² < (p+1)²·10^(2m)
    have hp_le : p * 10 ^ m ≤ r := by omega
    have hr_lt : r < (p + 1) * 10 ^ m := by
      have e : (p + 1) * 10 ^ m = p * 10 ^ m + 10 ^ m := by ring
      omega
    have hsq_form : ∀ x : ℕ, (x * 10 ^ m) ^ 2 = x ^ 2 * 10 ^ (2 * m) := by
      intro x
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    have hp2lo : p ^ 2 * 10 ^ (2 * m) ≤ r ^ 2 := by
      rw [← hsq_form p]
      exact Nat.pow_le_pow_left hp_le 2
    have hr2hi : r ^ 2 < (p + 1) ^ 2 * 10 ^ (2 * m) := by
      rw [← hsq_form (p + 1)]
      exact Nat.pow_lt_pow_left hr_lt (by norm_num)
    -- 2m ≤ N, иначе r слишком велик
    have h2mN : 2 * m ≤ N := by
      by_contra h
      push_neg at h
      have hp2ge : (1000 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1000 2
      have hpow : 10 * 10 ^ N ≤ 10 ^ (2 * m) := by
        have e : 10 * 10 ^ N = 10 ^ (N + 1) := by rw [pow_succ']
        rw [e]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hA : 10 ^ 7 * 10 ^ N ≤ r ^ 2 := by
        calc 10 ^ 7 * 10 ^ N = 1000 ^ 2 * (10 * 10 ^ N) := by ring
          _ ≤ p ^ 2 * 10 ^ (2 * m) := Nat.mul_le_mul hp2ge hpow
          _ ≤ r ^ 2 := hp2lo
      have hw := bound_weak hbound
      have hpos : 0 < 10 ^ N := pow_pos (by norm_num) N
      nlinarith [hw, hA, hpos]
    set e := N - 2 * m with he
    have hNsplit : 10 ^ N = 10 ^ e * 10 ^ (2 * m) := by
      rw [← pow_add]; congr 1; omega
    -- cap по чётности e (= чётности N)
    have hcap : (if e % 2 = 0 then 20 else 200) * r ^ 2 ≤ 27 * 10 ^ N := by
      by_cases heven : e % 2 = 0
      · rw [if_pos heven]
        have hN2 : 2 * (N / 2) = N := by omega
        rwa [hN2] at hbound
      · rw [if_neg heven]
        have hN2 : 2 * (N / 2) = N - 1 := by omega
        rw [hN2] at hbound
        have h10N : 10 ^ N = 10 * 10 ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega]
          rw [pow_succ']
        nlinarith [hbound, h10N]
    -- C·p² ≤ 27·10^e, где C = cap.2
    have hCp2 : (if e % 2 = 0 then 20 else 200) * p ^ 2 ≤ 27 * 10 ^ e := by
      refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 10 ^ (2 * m) from pow_pos (by norm_num) _)
      calc ((if e % 2 = 0 then 20 else 200) * p ^ 2) * 10 ^ (2 * m)
          = (if e % 2 = 0 then 20 else 200) * (p ^ 2 * 10 ^ (2 * m)) := by ring
        _ ≤ (if e % 2 = 0 then 20 else 200) * r ^ 2 :=
            Nat.mul_le_mul_left _ hp2lo
        _ ≤ 27 * 10 ^ N := hcap
        _ = (27 * 10 ^ e) * 10 ^ (2 * m) := by rw [hNsplit]; ring
    -- 6 ≤ e ≤ 10
    have he6 : 6 ≤ e := by
      by_contra h
      push_neg at h
      have hC : 20 ≤ (if e % 2 = 0 then 20 else 200) := by split <;> norm_num
      have hp2ge : (1000 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp1000 2
      have hpow : 10 ^ e ≤ 10 ^ 5 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hp2ge hpow
      have h1 : 20 * 1000000 ≤ (if e % 2 = 0 then 20 else 200) * p ^ 2 :=
        Nat.mul_le_mul hC hp2ge
      have h2 : 27 * 10 ^ e ≤ 27 * 100000 := Nat.mul_le_mul_left 27 hpow
      omega
    have he10 : e ≤ 10 := by
      have hlt : 10 ^ e < 100 * (p + 1) ^ 2 := by
        apply Nat.lt_of_mul_lt_mul_right
        calc 10 ^ e * 10 ^ (2 * m) = 10 ^ N := hNsplit.symm
          _ ≤ 100 * r ^ 2 := h100
          _ < 100 * ((p + 1) ^ 2 * 10 ^ (2 * m)) := by omega
          _ = (100 * (p + 1) ^ 2) * 10 ^ (2 * m) := by ring
      by_contra h
      push_neg at h
      have hpow : 10 ^ 10 ≤ 10 ^ e :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp1 : (p + 1) ^ 2 ≤ 10000 ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      norm_num at hp1 hpow
      omega
    -- совместимость p с [lo, hi]
    have hcompat : compatible p lo hi = true := by
      have i1 : lo.1 * 10 ^ e ≤ lo.2 * (p + 1) ^ 2 := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 10 ^ (2 * m) from pow_pos (by norm_num) _)
        calc (lo.1 * 10 ^ e) * 10 ^ (2 * m) = lo.1 * 10 ^ N := by
              rw [hNsplit]; ring
          _ ≤ lo.2 * r ^ 2 := hqlo
          _ ≤ lo.2 * ((p + 1) ^ 2 * 10 ^ (2 * m)) :=
              Nat.mul_le_mul_left _ hr2hi.le
          _ = (lo.2 * (p + 1) ^ 2) * 10 ^ (2 * m) := by ring
      have i2 : p ^ 2 * hi.2 ≤ hi.1 * 10 ^ e := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 10 ^ (2 * m) from pow_pos (by norm_num) _)
        calc (p ^ 2 * hi.2) * 10 ^ (2 * m) = hi.2 * (p ^ 2 * 10 ^ (2 * m)) := by ring
          _ ≤ hi.2 * r ^ 2 := Nat.mul_le_mul_left _ hp2lo
          _ ≤ hi.1 * 10 ^ N := hqhi
          _ = (hi.1 * 10 ^ e) * 10 ^ (2 * m) := by rw [hNsplit]; ring
      have i5 : lo.1 * hi.2 ≤ hi.1 * lo.2 := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 10 ^ N from pow_pos (by norm_num) _)
        calc (lo.1 * hi.2) * 10 ^ N = hi.2 * (lo.1 * 10 ^ N) := by ring
          _ ≤ hi.2 * (lo.2 * r ^ 2) := Nat.mul_le_mul_left _ hqlo
          _ = lo.2 * (hi.2 * r ^ 2) := by ring
          _ ≤ lo.2 * (hi.1 * 10 ^ N) := Nat.mul_le_mul_left _ hqhi
          _ = (hi.1 * lo.2) * 10 ^ N := by ring
      have i3 : lo.1 * (if e % 2 = 0 then 20 else 200) ≤ 27 * lo.2 := by
        refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 10 ^ N from pow_pos (by norm_num) _)
        calc (lo.1 * (if e % 2 = 0 then 20 else 200)) * 10 ^ N
            = (if e % 2 = 0 then 20 else 200) * (lo.1 * 10 ^ N) := by ring
          _ ≤ (if e % 2 = 0 then 20 else 200) * (lo.2 * r ^ 2) :=
              Nat.mul_le_mul_left _ hqlo
          _ = lo.2 * ((if e % 2 = 0 then 20 else 200) * r ^ 2) := by ring
          _ ≤ lo.2 * (27 * 10 ^ N) := Nat.mul_le_mul_left _ hcap
          _ = (27 * lo.2) * 10 ^ N := by ring
      have i4 : p ^ 2 * (if e % 2 = 0 then 20 else 200) ≤ 27 * 10 ^ e := by
        calc p ^ 2 * (if e % 2 = 0 then 20 else 200)
            = (if e % 2 = 0 then 20 else 200) * p ^ 2 := by ring
          _ ≤ 27 * 10 ^ e := hCp2
      unfold compatible
      rw [List.any_eq_true]
      refine ⟨e - 6, List.mem_range.mpr (by omega), ?_⟩
      have he' : e - 6 + 6 = e := by omega
      simp only [he']
      by_cases heven : e % 2 = 0
      · rw [if_pos heven] at i3 i4
        simp [heven, i1, i2, i3, i4, i5]
      · rw [if_neg heven] at i3 i4
        simp [heven, i1, i2, i3, i4, i5]
    -- p допустим как префикс для t = tOf b (r % 1000)
    have hp_mem : p ∈ prefixesOf (tOf b (r % 1000)) := by
      unfold prefixesOf
      dsimp only []
      by_cases hclosed : checkClosed M14 (closureList (tOf b (r % 1000))) = true
      · rw [if_pos hclosed]
        rw [List.mem_filter]
        constructor
        · rw [List.mem_map]
          exact ⟨p - 1000, List.mem_range.mpr (by omega), by omega⟩
        · rw [List.any_eq_true]
          refine ⟨sOf b r m, ?_, ?_⟩
          · rw [tOf_eq_sOf] at hclosed ⊢
            exact sOf_mem_closureList (by omega) hclosed
              (fun k hk1 hk14 j hj => (hclean k hk1 hk14 j (by omega)).2)
          · rw [List.all_eq_true]
            intro i hi
            rw [List.mem_range] at hi
            -- kp + s_k чист целиком
            have hsk : (sOf b r m).getD i 0
                = ((i + 1) * v + b.getD i 0) / 10 ^ m := getD_sOf hi
            rw [hsk]
            have hdecomp : (i + 1) * r + b.getD i 0
                = 10 ^ m * ((i + 1) * p + ((i + 1) * v + b.getD i 0) / 10 ^ m)
                  + ((i + 1) * v + b.getD i 0) % 10 ^ m := by
              have h1 : (i + 1) * v + b.getD i 0
                  = 10 ^ m * (((i + 1) * v + b.getD i 0) / 10 ^ m)
                    + ((i + 1) * v + b.getD i 0) % 10 ^ m :=
                (Nat.div_add_mod _ _).symm
              calc (i + 1) * r + b.getD i 0
                  = 10 ^ m * ((i + 1) * p) + ((i + 1) * v + b.getD i 0) := by
                    rw [hrdecomp]; ring
                _ = 10 ^ m * ((i + 1) * p + ((i + 1) * v + b.getD i 0) / 10 ^ m)
                    + ((i + 1) * v + b.getD i 0) % 10 ^ m := by
                    conv_lhs => rw [h1]
                    ring
            have hkr_lt : (i + 1) * r + b.getD i 0 < 10 ^ N := by
              have h1 : (i + 1) * r ≤ 14 * r :=
                Nat.mul_le_mul_right r (by omega)
              have h2 := hb i hi
              omega
            apply noSeven6_of_forall_digit
            intro j
            have hdigit : digit ((i + 1) * p + ((i + 1) * v + b.getD i 0) / 10 ^ m) j
                = digit ((i + 1) * r + b.getD i 0) (j + m) := by
              rw [hdecomp]
              exact (digit_shift (Nat.mod_lt _ (pow_pos (by norm_num) m))).symm
            by_cases hjm : j + m < N
            · have hc := (hclean (i + 1) (by omega) (by omega) (j + m) hjm).2
              simp only [Nat.add_sub_cancel] at hc
              rw [hdigit]; exact hc
            · have hzero : digit ((i + 1) * r + b.getD i 0) (j + m) = 0 := by
                have hlt2 : (i + 1) * r + b.getD i 0 < 10 ^ (j + m) :=
                  lt_of_lt_of_le hkr_lt
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
                unfold digit
                rw [Nat.div_eq_of_lt hlt2]
              rw [hdigit, hzero]
              norm_num
      · rw [if_neg hclosed]
        rw [List.mem_map]
        exact ⟨p - 1000, List.mem_range.mpr (by omega), by omega⟩
    -- таблица: либо t нет (ветвь сохранена), либо p в списке префиксов
    cases hfind : table.find? (fun e => e.1 == tOf b (r % 1000)) with
    | none => rfl
    | some entry =>
      have hmem : entry ∈ table := List.mem_of_find?_eq_some hfind
      have hcond := List.find?_some hfind
      have ht0 : entry.1 = tOf b (r % 1000) := beq_iff_eq.mp hcond
      have hentry2 : entry.2 = prefixesOf (tOf b (r % 1000)) := by
        rw [htable entry hmem, ht0]
      show entry.2.any (fun p => compatible p lo hi) = true
      rw [hentry2, List.any_eq_true]
      exact ⟨p, hp_mem, hcompat⟩

theorem prefixTable_spec :
    ∀ entry ∈ prefixTable, entry.2 = prefixesOf entry.1 := by
  intro entry hmem
  unfold prefixTable at hmem
  obtain ⟨t0, -, hentry⟩ := List.mem_map.mp hmem
  rw [← hentry]


