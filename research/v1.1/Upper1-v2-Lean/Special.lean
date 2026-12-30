import Core
import Carry
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
/-
Special: этап C (особая ветвь r ≡ 2 mod 10^10), N ≥ 26.
C1 r=2; C2 разложение r=2+Ba+B²c и первый блок; C3 шесть цифр a;
C4 второй блок и автомат M28; C5 конечный сертификат (9 остатков ×
50 состояний, поиск c пуст). Чекеры — Bool/списки с леммами сохранения
истинного остатка. Ничего не публикуется.
-/

/-- Деление при записи x = s + p*q, s < p. -/
theorem div_eq_of_repr {x p q s : ℕ} (hp : 0 < p) (hs : s < p)
    (h : x = s + p * q) : x / p = q := by
  rw [h, Nat.add_mul_div_left s q hp, Nat.div_eq_of_lt hs, zero_add]

/-- Цифра j определяется остатком по модулю 10^(j+1). -/
theorem digit_eq_mod_divS (x j : ℕ) :
    digit x j = (x % 10 ^ (j + 1)) / 10 ^ j := by
  set p := 10 ^ j with hp_def
  have hp : 0 < p := pow_pos (by norm_num) j
  have hmod : x % (p * 10) = p * ((x / p) % 10) + x % p := by
    have hq : x / p = 10 * ((x / p) / 10) + (x / p) % 10 :=
      (Nat.div_add_mod (x / p) 10).symm
    have hx : x = p * (x / p) + x % p := by
      have h := Nat.div_add_mod x p
      omega
    have hrepr : x = (p * ((x / p) % 10) + x % p) + (p * 10) * ((x / p) / 10) := by
      conv_lhs => rw [hx, hq]
      ring
    conv_lhs => rw [hrepr]
    rw [Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have h1 : (x / p) % 10 ≤ 9 := by
      have := Nat.mod_lt (x / p) (by norm_num : 0 < 10); omega
    have h2 : x % p < p := Nat.mod_lt x hp
    nlinarith [Nat.mul_le_mul_left p h1]
  unfold digit
  rw [← hp_def, pow_succ, hmod]
  rw [show p * ((x / p) % 10) + x % p = x % p + p * ((x / p) % 10) by ring]
  rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt x hp),
    zero_add]

theorem digit_eq_of_modEqS {x y j : ℕ} (h : x ≡ y [MOD 10 ^ (j + 1)]) :
    digit x j = digit y j := by
  rw [digit_eq_mod_divS, digit_eq_mod_divS]
  exact congrArg (· / 10 ^ j) h

/-- Если x ≡ y по модулю, кратному 10^(j+1), цифры j совпадают. -/
theorem digit_eq_of_modEq_dvd {x y j M : ℕ} (hdvd : 10 ^ (j + 1) ∣ M)
    (h : x ≡ y [MOD M]) : digit x j = digit y j :=
  digit_eq_of_modEqS (Nat.ModEq.of_dvd hdvd h)

/-- Сдвиг позиции: цифра m+j есть цифра j частного на 10^m. -/
theorem digit_shift_pow (x m j : ℕ) :
    digit x (m + j) = digit (x / 10 ^ m) j := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul]

/-- Разложение остатка: a % 10^(j+1) = a % 10^j + digit a j * 10^j. -/
theorem mod_pow_succ_decomp (a j : ℕ) :
    a % 10 ^ (j + 1) = a % 10 ^ j + digit a j * 10 ^ j := by
  have h1 : (a % 10 ^ (j + 1)) % 10 ^ j = a % 10 ^ j := by
    apply Nat.mod_mod_of_dvd
    exact ⟨10, by rw [pow_succ]⟩
  have h2 := Nat.div_add_mod (a % 10 ^ (j + 1)) (10 ^ j)
  rw [← digit_eq_mod_divS a j, h1] at h2
  rw [← h2]; ring

/-- Чистота: из ¬HasSeven все цифры ≠ 7. -/
theorem digit_ne_seven_of_clean {n : ℕ} (h : ¬ HasSeven n) (j : ℕ) :
    digit n j ≠ 7 := fun hj => h ⟨j, hj⟩

/-- Нижнее окно A2 по цифрам: позиции p < N у (10^N+r)^k как у r^k. -/
theorem digit_low_window {N r k p : ℕ} (hp : p < N) :
    digit ((10 ^ N + r) ^ k) p = digit (r ^ k) p := by
  apply digit_eq_of_modEq_dvd (M := 10 ^ N)
  · exact pow_dvd_pow 10 (by omega)
  · exact window_low (10 ^ N) r k

/-- Верхнее окно A2 по цифрам: позиция (k-1)N+p, p < N. -/
theorem digit_high_window {N r k p : ℕ} (hk : 1 ≤ k) (hp : p < N) :
    digit ((10 ^ N + r) ^ k) ((k - 1) * N + p)
      = digit (k * r + carryB (10 ^ N) r k) p := by
  rw [digit_shift_pow]
  have hpow : (10 : ℕ) ^ ((k - 1) * N) = (10 ^ N) ^ (k - 1) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow]
  apply digit_eq_of_modEq_dvd (M := 10 ^ N)
  · exact pow_dvd_pow 10 (by omega)
  · exact window_high (pow_pos (by norm_num) N) hk

/-- Оценка переноса b_k ≤ 122 при границе ТЗ и N ≥ 26, k ≤ 14.
    Индукция по k с коэффициентом 675k(k-1)/1000 + k/1000 < 123:
    прирост 1350k/1000 покрывает k·r²/U ≤ 27k/20, запас 1/1000
    покрывает c_k·r/U (r/U ≤ 1/200000). -/
theorem carryB_le {N r k : ℕ} (hN : 26 ≤ N) (hk1 : 1 ≤ k) (hk14 : k ≤ 14)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) :
    carryB (10 ^ N) r k ≤ 122 := by
  set U := 10 ^ N with hU_def
  have hU26 : 10 ^ 26 ≤ U := Nat.pow_le_pow_right (by norm_num) hN
  have hUpos : 0 < U := pow_pos (by norm_num) N
  have h20 : 20 * r ^ 2 ≤ 27 * U := by
    have hpow : (10 : ℕ) ^ (2 * (N / 2)) ≤ U :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [hbound, hpow]
  have hrU : 200000 * r ≤ U := by
    have hsq : (200000 * r) ^ 2 ≤ U ^ 2 := by
      have h1 : 40000000000 * r ^ 2 ≤ 54000000000 * U := by nlinarith [h20]
      have h2 : 54000000000 * U ≤ U * U := by
        apply Nat.mul_le_mul_right
        norm_num at hU26 ⊢; omega
      nlinarith [h1, h2]
    by_contra h
    have h : U < 200000 * r := Nat.lt_of_not_ge h
    have hlt : U ^ 2 < (200000 * r) ^ 2 :=
      Nat.pow_lt_pow_left h (by norm_num)
    omega
  -- ключевая индукция
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      1000 * (U + r) ^ k ≤ 1000 * U ^ k + 1000 * k * U ^ (k - 1) * r
        + (675 * k * (k - 1) + k) * U ^ (k - 1) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      simp
      omega
    | succ n hn ih =>
      intro hn14
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : m ≤ 12 := by omega
      have ih' := ih (by omega)
      simp only [Nat.add_sub_cancel] at ih' ⊢
      -- ih' : для k=m+1; цель для k=m+2 (n+1 = m+2)
      have hmul := Nat.mul_le_mul_right (U + r) ih'
      have hL : 1000 * (U + r) ^ (m + 1 + 1)
          = (1000 * (U + r) ^ (m + 1)) * (U + r) := by
        rw [pow_succ]; ring
      rw [hL]
      set A := U ^ m with hA_def
      have hA1 : U ^ (m + 1) = A * U := pow_succ U m
      have hA2 : U ^ (m + 1 + 1) = A * U ^ 2 := by
        rw [pow_succ, hA1]; ring
      rw [hA1] at hmul
      rw [hA2, hA1]
      have h1 : 1000 * (m + 1) * A * r ^ 2 ≤ 1350 * (m + 1) * A * U := by
        have h := Nat.mul_le_mul_left (50 * (m + 1) * A) h20
        nlinarith [h]
      have hcoeff : 675 * (m + 1) * m + (m + 1) ≤ 200000 := by
        nlinarith [Nat.mul_le_mul (show m + 1 ≤ 13 by omega)
          (show m ≤ 12 by omega)]
      have h2 : (675 * (m + 1) * m + (m + 1)) * A * r ≤ A * U := by
        have h3 : (675 * (m + 1) * m + (m + 1)) * r ≤ U :=
          le_trans (Nat.mul_le_mul_right r hcoeff) hrU
        have h4 := Nat.mul_le_mul_left A h3
        nlinarith [h4]
      nlinarith [hmul, h1, h2]
  have hP := key k hk1 hk14
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : m ≤ 13 := by omega
  simp only [Nat.add_sub_cancel] at hP ⊢
  have hcoeff : 675 * (m + 1) * m + (m + 1) < 123000 := by
    nlinarith [Nat.mul_le_mul (show m + 1 ≤ 14 by omega)
      (show m ≤ 13 by omega)]
  have hApos : 0 < U ^ m := pow_pos hUpos m
  have hlt : (U + r) ^ (m + 1) < (U + (m + 1) * r + 123) * U ^ m := by
    have hexp : 1000 * ((U + (m + 1) * r + 123) * U ^ m)
        = 1000 * U ^ (m + 1) + 1000 * (m + 1) * U ^ m * r + 123000 * U ^ m := by
      rw [pow_succ]; ring
    have h1000 : 1000 * (U + r) ^ (m + 1)
        < 1000 * ((U + (m + 1) * r + 123) * U ^ m) := by
      rw [hexp]
      have hc := (Nat.mul_lt_mul_right hApos).mpr hcoeff
      nlinarith [hP, hc]
    omega
  have hdiv : (U + r) ^ (m + 1) / U ^ m < U + (m + 1) * r + 123 :=
    (Nat.div_lt_iff_lt_mul hApos).mpr hlt
  unfold carryB
  simp only [Nat.add_sub_cancel]
  omega

/-- C1: r = 2, семёрка на позиции 6N+1 в (10^N+2)^9 (коэффициент 672). -/
theorem hasSeven_r2 {N : ℕ} (hN : 26 ≤ N) : HasSeven ((10 ^ N + 2) ^ 9) := by
  set U := 10 ^ N with hU_def
  have hU26 : 10 ^ 26 ≤ U := Nat.pow_le_pow_right (by norm_num) hN
  have hUpos : 0 < U := pow_pos (by norm_num) N
  have hexp : (U + 2) ^ 9
      = U ^ 6 * (U ^ 3 + 18 * U ^ 2 + 144 * U + 672)
        + (2016 * U ^ 5 + 4032 * U ^ 4 + 5376 * U ^ 3 + 4608 * U ^ 2
          + 2304 * U + 512) := by ring
  have hR : 2016 * U ^ 5 + 4032 * U ^ 4 + 5376 * U ^ 3 + 4608 * U ^ 2
      + 2304 * U + 512 < U ^ 6 := by
    have hU1 : 1 ≤ U := hUpos
    have hle : 2016 * U ^ 5 + 4032 * U ^ 4 + 5376 * U ^ 3 + 4608 * U ^ 2
        + 2304 * U + 512 ≤ 18848 * U ^ 5 := by
      have e4 : U ^ 4 ≤ U ^ 5 := Nat.pow_le_pow_right hU1 (by norm_num)
      have e3 : U ^ 3 ≤ U ^ 5 := Nat.pow_le_pow_right hU1 (by norm_num)
      have e2 : U ^ 2 ≤ U ^ 5 := Nat.pow_le_pow_right hU1 (by norm_num)
      have e1 : U ≤ U ^ 5 := by
        calc U = U ^ 1 := (pow_one U).symm
          _ ≤ U ^ 5 := Nat.pow_le_pow_right hU1 (by norm_num)
      have e0 : (1 : ℕ) ≤ U ^ 5 := Nat.one_le_pow 5 U hUpos
      nlinarith [e4, e3, e2, e1, e0]
    have hlt : 18848 * U ^ 5 < U ^ 6 := by
      have h : U ^ 5 * 18848 < U ^ 5 * U :=
        (Nat.mul_lt_mul_left (pow_pos hUpos 5)).mpr
          (by norm_num at hU26 ⊢; omega)
      have e : U ^ 6 = U ^ 5 * U := pow_succ U 5
      nlinarith [h, e]
    omega
  have hdiv : (U + 2) ^ 9 / U ^ 6 = U ^ 3 + 18 * U ^ 2 + 144 * U + 672 := by
    apply div_eq_of_repr (pow_pos hUpos 6) hR
    rw [hexp]; ring
  refine ⟨6 * N + 1, ?_⟩
  have hdig : digit ((U + 2) ^ 9) (6 * N + 1)
      = digit (U ^ 3 + 18 * U ^ 2 + 144 * U + 672) 1 := by
    rw [show 6 * N + 1 = 6 * N + 1 from rfl, digit_shift_pow]
    have hpow : (10 : ℕ) ^ (6 * N) = U ^ 6 := by
      rw [hU_def, ← pow_mul, Nat.mul_comm]
    rw [hpow, hdiv]
  rw [show ((10 ^ N + 2) ^ 9 / 10 ^ (6 * N + 1)) % 10
      = digit ((U + 2) ^ 9) (6 * N + 1) from rfl, hdig]
  -- цифра 1 числа Q: Q % 100 = 72, т.к. 100 ∣ U
  have hdvd : 100 ∣ U := by
    refine ⟨10 ^ (N - 2), ?_⟩
    rw [hU_def, show (100 : ℕ) = 10 ^ 2 by norm_num, ← pow_add]
    congr 1; omega
  have h100 : U % 100 = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, Nat.mul_mod_right]
  have hQmod : (U ^ 3 + 18 * U ^ 2 + 144 * U + 672) % 100 = 72 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, h100]
  unfold digit
  simp only [pow_one]
  have h := Nat.div_add_mod (U ^ 3 + 18 * U ^ 2 + 144 * U + 672) 100
  omega

/-- H_k = C(k,2)·2^(k-2) (H_1=0), задана рекуррентно H_{k+1}=2H_k+F_k. -/
def Hk : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * Hk k + F k

theorem F_succ (k : ℕ) : F (k + 1) = 2 * F k + 2 ^ k := by
  cases k with
  | zero => simp [F]
  | succ k =>
    simp only [F, Nat.add_sub_cancel]
    rw [pow_succ]; ring

/-- Разложение r^k по степеням B, r = 2 + Ba + B²c, до члена B². -/
theorem expand_r_pow (B a c k : ℕ) :
    ∃ T, (2 + B * a + B ^ 2 * c) ^ k
      = 2 ^ k + B * (F k * a) + B ^ 2 * (F k * c + Hk k * a ^ 2) + B ^ 3 * T := by
  induction k with
  | zero => exact ⟨0, by simp [F, Hk]⟩
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨2 * T + a * (F k * c + Hk k * a ^ 2) + c * (F k * a)
      + B * c * (F k * c + Hk k * a ^ 2) + B * a * T + B ^ 2 * c * T, ?_⟩
    rw [pow_succ, hT, F_succ k]
    have hH : Hk (k + 1) = 2 * Hk k + F k := rfl
    rw [hH]; ring

/-- Первый блок линейной формы: ((kr+b)/B) % B = (ka) % B при 2k+b < B. -/
theorem block_first_linear {B a c k b : ℕ} (hB : 0 < B)
    (hsmall : 2 * k + b < B) :
    ((k * (2 + B * a + B ^ 2 * c) + b) / B) % B = (k * a) % B := by
  have hdiv : (k * (2 + B * a + B ^ 2 * c) + b) / B = k * a + B * (k * c) := by
    apply div_eq_of_repr hB hsmall
    ring
  rw [hdiv, Nat.add_mul_mod_self_left]

/-- Первый блок степени: (r^k/B) % B = (F_k a) % B при 2^k < B. -/
theorem block_first_pow {B a c k : ℕ} (hB : 0 < B) (hsmall : 2 ^ k < B) :
    ((2 + B * a + B ^ 2 * c) ^ k / B) % B = (F k * a) % B := by
  obtain ⟨T, hT⟩ := expand_r_pow B a c k
  have hdiv : (2 + B * a + B ^ 2 * c) ^ k / B
      = F k * a + B * (F k * c + Hk k * a ^ 2 + B * T) := by
    apply div_eq_of_repr hB hsmall
    rw [hT]; ring
  rw [hdiv, Nat.add_mul_mod_self_left]

/-- Второй блок линейной формы (точное равенство):
    (kr+b)/B² = kc + ⌊ka/B⌋ при 2k+b < B. -/
theorem block_second_linear {B a c k b : ℕ} (hB : 0 < B)
    (hsmall : 2 * k + b < B) :
    (k * (2 + B * a + B ^ 2 * c) + b) / B ^ 2 = k * c + (k * a) / B := by
  set q := (k * a) / B with hq_def
  set s := (k * a) % B with hs_def
  have hka : k * a = B * q + s := by
    show k * a = B * ((k * a) / B) + (k * a) % B
    exact (Nat.div_add_mod (k * a) B).symm
  have hrem : 2 * k + b + B * s < B ^ 2 := by
    have hs : s < B := Nat.mod_lt _ hB
    calc 2 * k + b + B * s < B + B * s := by omega
      _ = B * (s + 1) := by ring
      _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
      _ = B ^ 2 := by ring
  apply div_eq_of_repr (pow_pos hB 2) hrem
  have : k * (2 + B * a + B ^ 2 * c) + b
      = (2 * k + b) + B * (k * a) + B ^ 2 * (k * c) := by ring
  rw [this, hka]; ring

/-- Второй блок степени: r^k/B² = F_k c + H_k a² + ⌊F_k a/B⌋ + B·T. -/
theorem block_second_pow {B a c k : ℕ} (hB : 0 < B) (hsmall : 2 ^ k < B) :
    ∃ T, (2 + B * a + B ^ 2 * c) ^ k / B ^ 2
      = F k * c + Hk k * a ^ 2 + (F k * a) / B + B * T := by
  obtain ⟨T, hT⟩ := expand_r_pow B a c k
  set q := (F k * a) / B with hq_def
  set s := (F k * a) % B with hs_def
  have hFa : F k * a = B * q + s := by
    show F k * a = B * ((F k * a) / B) + (F k * a) % B
    exact (Nat.div_add_mod (F k * a) B).symm
  have hrem : 2 ^ k + B * s < B ^ 2 := by
    have hs : s < B := Nat.mod_lt _ hB
    calc 2 ^ k + B * s < B + B * s := by omega
      _ = B * (s + 1) := by ring
      _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
      _ = B ^ 2 := by ring
  refine ⟨T, ?_⟩
  apply div_eq_of_repr (pow_pos hB 2) hrem
  rw [hT, hFa]; ring

/-- Цифра первого блока: позиция D+j числа X = цифра j числа Y. -/
theorem digit_block {X Y B D j : ℕ} (hB : B = 10 ^ D) (hj : j < D)
    (h : (X / B) % B = Y % B) : digit X (D + j) = digit Y j := by
  rw [digit_shift_pow, ← hB]
  apply digit_eq_of_modEq_dvd (M := B)
  · rw [hB]; exact pow_dvd_pow 10 (by omega)
  · exact h

/-- Цифра второго блока: позиция 2D+i при равенстве по модулю 10^10. -/
theorem digit_second {X E B D i : ℕ} (hB : B = 10 ^ D) (hi : i < 10)
    (h : X / B ^ 2 ≡ E [MOD 10 ^ 10]) : digit X (2 * D + i) = digit E i := by
  rw [digit_shift_pow]
  have hpow : (10 : ℕ) ^ (2 * D) = B ^ 2 := by
    rw [hB, ← pow_mul]; congr 1; omega
  rw [hpow]
  exact digit_eq_of_modEq_dvd (pow_dvd_pow 10 (by omega)) h

theorem lt_pow10 (n : ℕ) : n < 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos : 0 < 10 ^ n := pow_pos (by norm_num) n
    nlinarith [ih, hpos]

/-- Существование D = v₁₀(s) при 10^10 ∣ s, s > 0. -/
theorem exists_valuation {s : ℕ} (hs : 0 < s) (h10 : 10 ^ 10 ∣ s) :
    ∃ D, 10 ≤ D ∧ 10 ^ D ∣ s ∧ ¬ 10 ^ (D + 1) ∣ s := by
  have hs10 : 10 ≤ s := by
    have h := Nat.le_of_dvd hs h10
    norm_num at h ⊢; omega
  set D := Nat.findGreatest (fun D => 10 ^ D ∣ s) s with hD_def
  refine ⟨D, Nat.le_findGreatest (P := fun D => 10 ^ D ∣ s) hs10 h10,
    Nat.findGreatest_spec (P := fun D => 10 ^ D ∣ s) (m := 10) (n := s)
      hs10 h10, ?_⟩
  intro h
  have hle : D + 1 ≤ s := by
    have h1 := Nat.le_of_dvd hs h
    have h2 := lt_pow10 (D + 1)
    omega
  have hleD : D + 1 ≤ D :=
    Nat.le_findGreatest (P := fun D => 10 ^ D ∣ s) (n := s) hle h
  omega

/-- Разложение множителей M28: m = k или m = F_k, 1 ≤ k ≤ 14. -/
theorem mem_M28 {m : ℕ} (hm : m ∈ M28) :
    ∃ k, 1 ≤ k ∧ k ≤ 14 ∧ (m = k ∨ m = F k) := by
  simp only [M28, M14, List.mem_append, List.mem_map, List.mem_range] at hm
  obtain (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) := hm
  · exact ⟨t + 1, by omega, by omega, Or.inl rfl⟩
  · exact ⟨t + 1, by omega, by omega, Or.inr rfl⟩

theorem M28_length : M28.length = 28 := by decide

/-- getD по map при индексе внутри списка. -/
theorem getD_map_of_lt {l : List ℕ} {f : ℕ → ℕ} {i : ℕ}
    (hi : i < l.length) : (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases h : l[i]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at h
    omega
  | some x => simp

/-- Координаты состояния ⌊M_i a/B⌋: k-я и (14+k)-я. -/
theorem getD_state {a B k : ℕ} (hk1 : 1 ≤ k) (hk14 : k ≤ 14) :
    (M28.map fun m => m * a / B).getD (k - 1) 0 = k * a / B
    ∧ (M28.map fun m => m * a / B).getD (13 + k) 0 = F k * a / B := by
  have h : ∀ k < 15, 1 ≤ k →
      M28.getD (k - 1) 0 = k ∧ M28.getD (13 + k) 0 = F k := by decide
  obtain ⟨h1, h2⟩ := h k (by omega) hk1
  constructor
  · rw [getD_map_of_lt (by rw [M28_length]; omega), h1]
  · rw [getD_map_of_lt (by rw [M28_length]; omega), h2]

/-- Суффиксный чекер для a: уровень j = остатки a % 10^j с чистыми
    цифрами M_i·a на позициях < j и ненулевой первой цифрой. -/
def levelA : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (levelA j).flatMap fun v =>
      (List.range 10).filterMap fun d =>
        let w := v + d * 10 ^ j
        if (j = 0 ∧ d = 0) ∨ ¬ M28.all (fun m => digit (m * w) j != 7)
        then none else some w

/-- Суффиксный чекер для c при остатке aRes и состоянии t:
    уровень j = остатки c % 10^j с чистыми цифрами обоих выражений C4. -/
def levelC (aRes : ℕ) (t : State) : ℕ → List ℕ
  | 0 => [0]
  | j + 1 => (levelC aRes t j).flatMap fun v =>
      (List.range 10).filterMap fun d =>
        let w := v + d * 10 ^ j
        if (List.range 14).all (fun i =>
            digit ((i + 1) * w + t.getD i 0) j != 7
            && digit (F (i + 1) * w + Hk (i + 1) * aRes ^ 2
                + t.getD (14 + i) 0) j != 7)
        then some w else none

/-- C3 сертификат: шесть цифр a дают ровно два остатка. -/
theorem levelA_six : levelA 6 = [203204, 403204] := by decide

/-- C5 сертификат (остатки): десять цифр a дают ровно девять остатков. -/
theorem levelA_ten : levelA 10
    = [203204, 2000203204, 4000203204, 5000203204, 6000203204,
       200203204, 6500203204, 203203204, 3203203204] := by decide

/-- C5 сертификат: для всех 9 остатков и 50 состояний поиск c пуст.
    ВНИМАНИЕ: native_decide (собственная аксиома native_decide в доверенной базе,
    см. #print axioms ниже): kernel decide ушёл в timeout/OOM в данной среде
    (замыкание 50 состояний × поиск c); цель — kernel, чекпойнт — native.
    Остальные сертификаты модуля (levelA_six/ten, замыкание в Carry) —
    kernel decide. -/
theorem levelC_empty_all :
    (closure M28 zero28).all (fun t =>
      (levelA 10).all fun aRes => (levelC aRes t 10).isEmpty) = true := by
  native_decide

/-- Сохранение истинного остатка a в чекере levelA. -/
theorem mem_levelA {a j : ℕ} (ha0 : a % 10 ≠ 0)
    (hclean : ∀ i, i < j → ∀ m ∈ M28, digit (m * a) i ≠ 7) :
    a % 10 ^ j ∈ levelA j := by
  revert hclean
  induction j with
  | zero => intro _; simp only [levelA, pow_zero, Nat.mod_one, List.mem_singleton]
  | succ j ih =>
    intro hclean
    have ih' := ih (fun i hi => hclean i (by omega))
    set v := a % 10 ^ j with hv_def
    set d := digit a j with hd_def
    have hd : d < 10 := Nat.mod_lt _ (by norm_num)
    have hdecomp : a % 10 ^ (j + 1) = v + d * 10 ^ j :=
      mod_pow_succ_decomp a j
    rw [hdecomp]
    simp only [levelA]
    rw [List.mem_flatMap]
    refine ⟨v, ih', ?_⟩
    rw [List.mem_filterMap]
    refine ⟨d, List.mem_range.mpr hd, ?_⟩
    show (if (j = 0 ∧ d = 0)
        ∨ ¬ M28.all (fun m => digit (m * (v + d * 10 ^ j)) j != 7)
      then none else some (v + d * 10 ^ j)) = some (v + d * 10 ^ j)
    have hjd : ¬ (j = 0 ∧ d = 0) := by
      rintro ⟨rfl, hd0⟩
      apply ha0
      have : digit a 0 = a % 10 := by simp [digit]
      omega
    have hall : M28.all (fun m => digit (m * (v + d * 10 ^ j)) j != 7) = true := by
      rw [List.all_eq_true]
      intro m hm
      simp only [bne_iff_ne, ne_eq]
      have hdig : digit (m * (v + d * 10 ^ j)) j = digit (m * a) j := by
        apply digit_eq_of_modEqS
        have h1 : v + d * 10 ^ j ≡ a [MOD 10 ^ (j + 1)] := by
          rw [← hdecomp]
          exact Nat.mod_modEq a _
        exact h1.mul_left m
      rw [hdig]
      exact hclean j (by omega) m hm
    simp [hjd, hall]

/-- Сохранение истинного остатка c в чекере levelC (j ≤ 10):
    подстановка aRes = a % 10^10 сохраняет цифры, включая H_k a². -/
theorem mem_levelC {a c aRes : ℕ} {t : State} {j : ℕ} (hj : j ≤ 10)
    (haRes : aRes = a % 10 ^ 10)
    (hclean : ∀ i, i < j → ∀ k, 1 ≤ k → k ≤ 14 →
      digit (k * c + t.getD (k - 1) 0) i ≠ 7
      ∧ digit (F k * c + Hk k * a ^ 2 + t.getD (13 + k) 0) i ≠ 7) :
    c % 10 ^ j ∈ levelC aRes t j := by
  revert hj hclean
  induction j with
  | zero => intro _ _; simp only [levelC, pow_zero, Nat.mod_one, List.mem_singleton]
  | succ j ih =>
    intro hj hclean
    have ih' := ih (by omega) (fun i hi k hk1 hk14 =>
      hclean i (by omega) k hk1 hk14)
    set v := c % 10 ^ j with hv_def
    set d := digit c j with hd_def
    have hd : d < 10 := Nat.mod_lt _ (by norm_num)
    have hdecomp : c % 10 ^ (j + 1) = v + d * 10 ^ j :=
      mod_pow_succ_decomp c j
    rw [hdecomp]
    simp only [levelC]
    rw [List.mem_flatMap]
    refine ⟨v, ih', ?_⟩
    rw [List.mem_filterMap]
    refine ⟨d, List.mem_range.mpr hd, ?_⟩
    show (if (List.range 14).all (fun i =>
        digit ((i + 1) * (v + d * 10 ^ j) + t.getD i 0) j != 7
        && digit (F (i + 1) * (v + d * 10 ^ j) + Hk (i + 1) * aRes ^ 2
            + t.getD (14 + i) 0) j != 7)
      then some (v + d * 10 ^ j) else none) = some (v + d * 10 ^ j)
    have hw : v + d * 10 ^ j ≡ c [MOD 10 ^ (j + 1)] := by
      rw [← hdecomp]
      exact Nat.mod_modEq c _
    have hall : (List.range 14).all (fun i =>
        digit ((i + 1) * (v + d * 10 ^ j) + t.getD i 0) j != 7
        && digit (F (i + 1) * (v + d * 10 ^ j) + Hk (i + 1) * aRes ^ 2
            + t.getD (14 + i) 0) j != 7) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      obtain ⟨hc1, hc2⟩ := hclean j (by omega) (i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hc1
      constructor
      · have hdig : digit ((i + 1) * (v + d * 10 ^ j) + t.getD i 0) j
            = digit ((i + 1) * c + t.getD i 0) j :=
          digit_eq_of_modEqS ((hw.mul_left (i + 1)).add_right _)
        rw [hdig]; exact hc1
      · have hdig : digit (F (i + 1) * (v + d * 10 ^ j)
              + Hk (i + 1) * aRes ^ 2 + t.getD (14 + i) 0) j
            = digit (F (i + 1) * c + Hk (i + 1) * a ^ 2
              + t.getD (13 + (i + 1)) 0) j := by
          apply digit_eq_of_modEqS
          have haa : aRes ≡ a [MOD 10 ^ 10] := by
            rw [haRes]; exact Nat.mod_modEq a _
          have hH : Hk (i + 1) * aRes ^ 2 ≡ Hk (i + 1) * a ^ 2
              [MOD 10 ^ (j + 1)] :=
            Nat.ModEq.of_dvd (pow_dvd_pow 10 (by omega))
              ((haa.pow 2).mul_left _)
          have hF : F (i + 1) * (v + d * 10 ^ j) ≡ F (i + 1) * c
              [MOD 10 ^ (j + 1)] := hw.mul_left _
          have h13 : 13 + (i + 1) = 14 + i := by omega
          rw [h13]
          exact (hF.add hH).add_right _
        rw [hdig]; exact hc2
    rw [if_pos hall]

/-- Начальное состояние лежит в замыкании. -/
theorem closureAux_mem {M : List ℕ} :
    ∀ (fuel : ℕ) (acc : List State) (x : State),
      x ∈ acc → x ∈ closureAux M fuel acc := by
  intro fuel
  induction fuel with
  | zero => intro acc x hx; exact hx
  | succ fuel ih =>
    intro acc x hx
    unfold closureAux
    dsimp only
    split_ifs with h
    · exact hx
    · apply ih
      exact List.mem_append.mpr (Or.inl hx)

theorem zero_mem_closure : zero28 ∈ closure M28 zero28 :=
  closureAux_mem 10000 [zero28] zero28 (by simp)

/-- Замкнутость: переход из состояния множества остаётся внутри. -/
theorem closed_step_mem {M : List ℕ} {states : List State} {t s : State}
    {d : ℕ} (hclosed : checkClosed M states = true) (ht : t ∈ states)
    (hd : d < 10) (hstep : step M t d = some s) : s ∈ states := by
  unfold checkClosed at hclosed
  rw [List.all_eq_true] at hclosed
  have h1 := hclosed t ht
  rw [List.all_eq_true] at h1
  have h2 := h1 d (List.mem_range.mpr hd)
  rw [hstep] at h2
  simpa using h2

/-- Состояние автомата после j цифр числа a: ⌊M_i (a % 10^j)/10^j⌋. -/
def stateAt (a j : ℕ) : State := M28.map fun m => m * (a % 10 ^ j) / 10 ^ j

theorem zip_map_right' {α β : Type} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- (s + pQ)/(10p) = Q/10 при s < p. -/
theorem div_add_mul_div10 {s p Q : ℕ} (hp : 0 < p) (hs : s < p) :
    (s + p * Q) / (p * 10) = Q / 10 := by
  have hrem : s + p * (Q % 10) < p * 10 := by
    have h9 : Q % 10 ≤ 9 := by
      have := Nat.mod_lt Q (by norm_num : 0 < 10); omega
    nlinarith [Nat.mul_le_mul_left p h9, hs, hp]
  apply div_eq_of_repr (Nat.mul_pos hp (by norm_num)) hrem
  conv_lhs => rw [← Nat.div_add_mod Q 10]
  ring

/-- Перенос при обработке цифры j числа a для множителя m. -/
theorem carry_digit (m a j : ℕ) :
    (m * (a % 10 ^ j) / 10 ^ j + digit a j * m) % 10 = digit (m * a) j
    ∧ (m * (a % 10 ^ j) / 10 ^ j + digit a j * m) / 10
      = m * (a % 10 ^ (j + 1)) / 10 ^ (j + 1) := by
  set p := 10 ^ j with hp_def
  have hp : 0 < p := pow_pos (by norm_num) j
  set v := a % p with hv_def
  set d := digit a j with hd_def
  set f := m * v / p with hf_def
  set s := m * v % p with hs_def
  have hs : s < p := Nat.mod_lt _ hp
  have hdecomp : a % 10 ^ (j + 1) = v + d * p := mod_pow_succ_decomp a j
  have hmv : m * v = s + p * f :=
    (Nat.div_add_mod (m * v) p).symm.trans (add_comm _ _)
  have ha : a = (v + d * p) + (p * 10) * (a / (p * 10)) := by
    have hmod : a % (p * 10) = v + d * p := by
      have : p * 10 = 10 ^ (j + 1) := by rw [hp_def, pow_succ]
      rw [this]; exact hdecomp
    calc a = (p * 10) * (a / (p * 10)) + a % (p * 10) :=
          (Nat.div_add_mod a (p * 10)).symm
      _ = (v + d * p) + (p * 10) * (a / (p * 10)) := by
          rw [hmod, add_comm]
  have hma : m * a = s + p * (f + d * m + 10 * (m * (a / (p * 10)))) := by
    calc m * a = m * v + p * (d * m + 10 * (m * (a / (p * 10)))) := by
          conv_lhs => rw [ha]
          ring
      _ = s + p * (f + d * m + 10 * (m * (a / (p * 10)))) := by
          rw [hmv]; ring
  constructor
  · have hdiv : m * a / p = f + d * m + 10 * (m * (a / (p * 10))) :=
      div_eq_of_repr hp hs hma
    unfold digit
    rw [← hp_def, hdiv, Nat.add_mul_mod_self_left]
  · have hnum : m * (a % 10 ^ (j + 1)) = s + p * (f + d * m) := by
      calc m * (a % 10 ^ (j + 1)) = m * v + p * (d * m) := by
            rw [hdecomp]; ring
        _ = s + p * (f + d * m) := by rw [hmv]; ring
    have hden : (10 : ℕ) ^ (j + 1) = p * 10 := by rw [hp_def, pow_succ]
    rw [hnum, hden, div_add_mul_div10 hp hs]

/-- Переход автомата по цифре j числа a при чистоте цифр M_i·a. -/
theorem step_stateAt {a j : ℕ}
    (hclean : ∀ m ∈ M28, digit (m * a) j ≠ 7) :
    step M28 (stateAt a j) (digit a j) = some (stateAt a (j + 1)) := by
  unfold step stateAt
  rw [zip_map_right']
  simp only [List.all_map, List.map_map]
  have hall : M28.all ((fun p => (p.2 + digit a j * p.1) % 10 != 7)
      ∘ (fun x => (x, x * (a % 10 ^ j) / 10 ^ j))) = true := by
    rw [List.all_eq_true]
    intro m hm
    simp only [Function.comp_apply, bne_iff_ne, ne_eq]
    rw [(carry_digit m a j).1]
    exact hclean m hm
  rw [if_pos hall]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply]
  exact (carry_digit m a j).2

theorem stateAt_zero (a : ℕ) : stateAt a 0 = zero28 := by
  unfold stateAt zero28
  simp only [pow_zero, Nat.mod_one, mul_zero, Nat.div_one, List.map_const',
    M28_length]

/-- Состояние после D цифр a лежит в замыкании из 50 состояний. -/
theorem stateAt_mem_closure {a D : ℕ}
    (hclean : ∀ i, i < D → ∀ m ∈ M28, digit (m * a) i ≠ 7) :
    stateAt a D ∈ closure M28 zero28 := by
  revert hclean
  induction D with
  | zero => intro _; rw [stateAt_zero]; exact zero_mem_closure
  | succ D ih =>
    intro hclean
    have ih' := ih (fun i hi => hclean i (by omega))
    exact closed_step_mem closure28_closed ih'
      (Nat.mod_lt _ (by norm_num))
      (step_stateAt (fun m hm => hclean D (by omega) m hm))

/-- Этап C: особая ветвь r ≡ 2 (mod 10^10), N ≥ 26, противоречие
    с чистотой всех степеней k = 1..14. -/
theorem special_case {N r : ℕ} (hN : 26 ≤ N) (hr : 1 ≤ r)
    (hbound : 20 * r ^ 2 ≤ 27 * 10 ^ (2 * (N / 2))) (hr2 : r % 10 ^ 10 = 2)
    (hclean : ∀ k, 1 ≤ k → k ≤ 14 → ¬ HasSeven ((10 ^ N + r) ^ k)) : False := by
  by_cases hr2eq : r = 2
  · exact hclean 9 (by norm_num) (by norm_num)
      (by rw [hr2eq]; exact hasSeven_r2 hN)
  -- r > 2 и разложение r = 2 + Ba + B²c, B = 10^D, D = v₁₀(r-2) ≥ 10
  have hrgt : 2 < r := by
    rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | h
    · norm_num at hr2
    · omega
  have hdvd10 : 10 ^ 10 ∣ r - 2 := by
    have hmodEq : r ≡ 2 [MOD 10 ^ 10] := by
      unfold Nat.ModEq
      rw [hr2]; norm_num
    exact (Nat.modEq_iff_dvd' (by omega : 2 ≤ r)).mp hmodEq.symm
  obtain ⟨D, hD10, hDdvd, hDnot⟩ :=
    exists_valuation (s := r - 2) (by omega) hdvd10
  set B := 10 ^ D with hB_def
  have hBpos : 0 < B := pow_pos (by norm_num) D
  have hB10 : 10 ^ 10 ≤ B := Nat.pow_le_pow_right (by norm_num) hD10
  have hBbig : 16384 < B := by norm_num at hB10 ⊢; omega
  have h10B : 10 ∣ B := dvd_trans (by norm_num) (pow_dvd_pow 10 hD10)
  obtain ⟨a', ha'⟩ := hDdvd
  have hr_eq : r = 2 + B * a' := by omega
  have ha'pos : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h] at hr_eq; simp at hr_eq; omega
    · exact h
  have h10a' : ¬ 10 ∣ a' := by
    intro h
    obtain ⟨t, ht⟩ := h
    apply hDnot
    refine ⟨t, ?_⟩
    rw [ha', ht, pow_succ]; ring
  set a := a' % B with ha_def
  set c := a' / B with hc_def
  have ha'B : a' = a + B * c := by
    show a' = a' % B + B * (a' / B)
    rw [add_comm]
    exact (Nat.div_add_mod a' B).symm
  have hr_decomp : r = 2 + B * a + B ^ 2 * c := by
    rw [hr_eq, ha'B]; ring
  have ha_lt : a < B := Nat.mod_lt _ hBpos
  have ha_pos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      apply h10a'
      rw [ha'B, h]
      simpa using dvd_mul_of_dvd_left h10B c
    · exact h
  have ha0 : a % 10 ≠ 0 := by
    intro h
    apply h10a'
    rw [ha'B]
    exact Nat.dvd_add (Nat.dvd_of_mod_eq_zero h) (dvd_mul_of_dvd_left h10B c)
  -- граница: 20r² ≤ 27U, U = 10^N; отсюда N ≥ 2D
  set U := 10 ^ N with hU_def
  have h20 : 20 * r ^ 2 ≤ 27 * U := by
    have hpow : (10 : ℕ) ^ (2 * (N / 2)) ≤ U :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [hbound, hpow]
  have hrB : B < r := by
    have h1 : B ≤ B * a := Nat.le_mul_of_pos_right B ha_pos
    omega
  have hN2D : 2 * D ≤ N := by
    by_contra h
    have hlt : N < 2 * D := Nat.lt_of_not_ge h
    have hpow : 10 * U ≤ B ^ 2 := by
      calc 10 * U = 10 ^ (N + 1) := by rw [hU_def, pow_succ']
        _ ≤ 10 ^ (2 * D) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = B ^ 2 := by rw [hB_def, ← pow_mul]; congr 1; omega
    have hsq : B ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hrB (by norm_num)
    nlinarith [h20, hpow, hsq, Nat.mul_le_mul_left 27 (le_of_lt hsq),
      sq_nonneg r, sq_pos_of_pos hBpos]
  -- чистота цифр M_i·a на позициях j < D, D + j < N (первый блок + окна A2)
  have hclean_ma : ∀ j, j < D → D + j < N → ∀ m ∈ M28,
      digit (m * a) j ≠ 7 := by
    intro j hjD hjN m hm
    obtain ⟨k, hk1, hk14, hmk | hmk⟩ := mem_M28 hm
    · rw [hmk]
      have hb := carryB_le hN hk1 hk14 hbound
      have hblock : digit (k * r + carryB (10 ^ N) r k) (D + j)
          = digit (k * a) j := by
        apply digit_block hB_def hjD
        nth_rewrite 1 [hr_decomp]
        exact block_first_linear hBpos (by omega)
      have hwin := digit_high_window (N := N) (r := r) (k := k) (p := D + j)
        hk1 hjN
      have hne := digit_ne_seven_of_clean (hclean k hk1 hk14)
        ((k - 1) * N + (D + j))
      rw [hwin, hblock] at hne
      exact hne
    · rw [hmk]
      have h2k : 2 ^ k < B := by
        have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk14
        norm_num at h; omega
      have hblock : digit (r ^ k) (D + j) = digit (F k * a) j := by
        apply digit_block hB_def hjD
        rw [hr_decomp]
        exact block_first_pow hBpos h2k
      have hwin := digit_low_window (N := N) (r := r) (k := k) (p := D + j) hjN
      have hne := digit_ne_seven_of_clean (hclean k hk1 hk14) (D + j)
      rw [hwin, hblock] at hne
      exact hne
  -- C3: шесть цифр a ⇒ a ≥ 203204 ⇒ N ≥ 2D + 10
  have ha6 : a % 10 ^ 6 ∈ levelA 6 :=
    mem_levelA ha0 (fun i hi m hm =>
      hclean_ma i (by omega) (by omega) m hm)
  rw [levelA_six] at ha6
  simp at ha6
  have ha_ge : 203204 ≤ a := by
    rcases ha6 with h1 | h1
    · rw [← h1]; exact Nat.mod_le a _
    · have h2 : 403204 ≤ a := by
        rw [← h1]; exact Nat.mod_le a _
      omega
  have hN2D10 : 2 * D + 10 ≤ N := by
    by_contra h
    have hlt : N < 2 * D + 10 := Nat.lt_of_not_ge h
    have hpow : 10 * U ≤ 10 ^ 10 * B ^ 2 := by
      calc 10 * U = 10 ^ (N + 1) := by rw [hU_def, pow_succ']
        _ ≤ 10 ^ (2 * D + 10) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 10 ^ 10 * B ^ 2 := by
            rw [pow_add, show (10 : ℕ) ^ (2 * D) = B ^ 2 by
              rw [hB_def, ← pow_mul]; congr 1; omega]
            ring
    have hr_ge : 203204 * B ≤ r := by
      have h1 : B * 203204 ≤ B * a := Nat.mul_le_mul_left B ha_ge
      omega
    have hsq : (203204 * B) ^ 2 ≤ r ^ 2 :=
      Nat.pow_le_pow_left hr_ge 2
    nlinarith [h20, hpow, hsq, sq_pos_of_pos hBpos]
  -- C4/C5: остаток a mod 10^10, состояние автомата, остаток c
  have ha10 : a % 10 ^ 10 ∈ levelA 10 :=
    mem_levelA ha0 (fun i hi m hm =>
      hclean_ma i (by omega) (by omega) m hm)
  set t := M28.map (fun m => m * a / B) with ht_def
  have ht_mem : t ∈ closure M28 zero28 := by
    have h := stateAt_mem_closure (a := a) (D := D) (fun i hi m hm =>
      hclean_ma i hi (by omega) m hm)
    have heq : stateAt a D = t := by
      unfold stateAt
      rw [← hB_def, Nat.mod_eq_of_lt ha_lt]
    rw [heq] at h
    exact h
  have hc_clean : ∀ i, i < 10 → ∀ k, 1 ≤ k → k ≤ 14 →
      digit (k * c + t.getD (k - 1) 0) i ≠ 7
      ∧ digit (F k * c + Hk k * a ^ 2 + t.getD (13 + k) 0) i ≠ 7 := by
    intro i hi k hk1 hk14
    obtain ⟨hget1, hget2⟩ := getD_state (a := a) (B := B) hk1 hk14
    have hb := carryB_le hN hk1 hk14 hbound
    have h2k : 2 ^ k < B := by
      have h := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk14
      norm_num at h; omega
    constructor
    · show digit (k * c + (M28.map (fun m => m * a / B)).getD (k - 1) 0) i ≠ 7
      rw [hget1]
      have hblock : digit (k * r + carryB (10 ^ N) r k) (2 * D + i)
          = digit (k * c + k * a / B) i := by
        apply digit_second hB_def hi
        have heq : (k * r + carryB (10 ^ N) r k) / B ^ 2
            = k * c + k * a / B := by
          nth_rewrite 1 [hr_decomp]
          exact block_second_linear hBpos (by omega)
        rw [heq]
      have hwin := digit_high_window (N := N) (r := r) (k := k)
        (p := 2 * D + i) hk1 (by omega)
      have hne := digit_ne_seven_of_clean (hclean k hk1 hk14)
        ((k - 1) * N + (2 * D + i))
      rw [hwin, hblock] at hne
      exact hne
    · show digit (F k * c + Hk k * a ^ 2
          + (M28.map (fun m => m * a / B)).getD (13 + k) 0) i ≠ 7
      rw [hget2]
      obtain ⟨T, hT⟩ := block_second_pow (B := B) (a := a) (c := c) (k := k)
        hBpos h2k
      rw [← hr_decomp] at hT
      have hblock : digit (r ^ k) (2 * D + i)
          = digit (F k * c + Hk k * a ^ 2 + F k * a / B) i := by
        apply digit_second hB_def hi
        rw [hT]
        have hBT : B * T ≡ 0 [MOD 10 ^ 10] :=
          Nat.modEq_zero_iff_dvd.mpr
            (dvd_trans (pow_dvd_pow 10 hD10) (dvd_mul_right B T))
        simpa using Nat.ModEq.add_left
          (F k * c + Hk k * a ^ 2 + F k * a / B) hBT
      have hwin := digit_low_window (N := N) (r := r) (k := k)
        (p := 2 * D + i) (by omega)
      have hne := digit_ne_seven_of_clean (hclean k hk1 hk14) (2 * D + i)
      rw [hwin, hblock] at hne
      exact hne
  have hc_mem : c % 10 ^ 10 ∈ levelC (a % 10 ^ 10) t 10 :=
    mem_levelC (le_refl 10) rfl hc_clean
  have hcheck := levelC_empty_all
  rw [List.all_eq_true] at hcheck
  have h1 := hcheck t ht_mem
  rw [List.all_eq_true] at h1
  have h2 := h1 (a % 10 ^ 10) ha10
  simp only [List.isEmpty_iff] at h2
  rw [h2] at hc_mem
  exact List.not_mem_nil hc_mem

#print axioms levelC_empty_all
#print axioms special_case
