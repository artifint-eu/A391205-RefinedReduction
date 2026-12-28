import StateTable

namespace LocalSeven.Autom

lemma read {D a : ℕ} (ha : a < 10^D)
    (h : ∀ i : K, ∀ j < D, digit (exp i*a) j ≠ 7) :
    ∃ s : S, ∀ i : K, exp i*a/10^D = T s i := by
  induction D generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    exact ⟨0,fun i => by simp [show a=0 by omega,start]⟩
  | succ D ih =>
    let x := a % 10^D
    have hx : x < 10^D := Nat.mod_lt _ (by positivity)
    let d : Fin 10 := ⟨a/10^D,by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ',Nat.mul_comm] using ha⟩
    have he (i : K) : exp i*a = exp i*x + 10^D*(exp i*d.val) := by
      calc
        exp i * a = exp i * (x+10^D*d.val) := by rw [show x+10^D*d.val=a from Nat.mod_add_div a _]
        _ = _ := by ring
    obtain ⟨s,hs⟩ := ih hx (by
      intro i j hj
      have hh := h i j (by omega)
      rwa [he,splitLow hj] at hh)
    have hd (i : K) : exp i*a/10^D = T s i + exp i*d.val := by
      rw [he,Nat.add_mul_div_left _ _ (by positivity),hs]
    obtain ⟨t,ht⟩ := stable s d (by
      intro i
      rw [←hd]
      exact h i D (by omega))
    exact ⟨t,fun i => by rw [pow_succ,←Nat.div_div_eq_div_mul,hd,ht]⟩

lemma tri_next (k : ℕ) : tri (k+1)=tri k+k := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold tri
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel]
    rw [show (k+1+1)*(k+1)=(k+1)*k+2*(k+1) by ring]
    omega

lemma pow3 (B a k : ℕ) : ∃ q, (1+B*a+B^2)^k =
    1+B*(k*a+B*(tri k*a^2+k+B*q)) := by
  induction k with
  | zero => exact ⟨0,by simp [tri]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*(1+B*a+B^2)+(tri k*a^2+k)*(a+B)+k*a,?_⟩
    rw [pow_succ,hq,tri_next]
    ring

lemma clean_iff (x : ℕ) : clean2 x ↔ digit x 0 ≠ 7 ∧ digit x 1 ≠ 7 := by
  unfold clean2 digit
  have he := Nat.mod_mul_right_div_self x 10 10
  rw [show 100 = 10*10 by decide,he]
  simp
lemma clean_mod {x y : ℕ} (h : x ≡ y [MOD 100]) (hc : clean2 x) : clean2 y := by
  rw [clean_iff] at hc ⊢
  have hh : x ≡ y [MOD 10^2] := h
  rwa [←transfer hh (by decide : 0 < 2),←transfer hh (by decide : 1 < 2)]

lemma close {D a : ℕ} (hD : 2 ≤ D) (ha : a < 10^D) (hn : a%10 ≠ 0)
    (hf : ∀ i : K, ∀ j < D, digit (exp i*a) j ≠ 7)
    (hg : ∀ i : K, clean2 (exp i*a/10^D+tri (exp i)*a^2+exp i)) : False := by
  obtain ⟨s,hs⟩ := read ha hf
  let x : Fin 100 := ⟨a%100,Nat.mod_lt _ (by decide)⟩
  have hx : a ≡ x.val [MOD 100] := by
    change a%100 = a%100%100
    rw [Nat.mod_mod]
  have hx0 : x.val % 10 ≠ 0 := by
    change a%100%10 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  apply terminal x hx0 _ s
  · intro i
    have h := hg i
    rw [hs] at h
    exact clean_mod ((Nat.ModEq.rfl.add ((hx.pow 2).mul_left (tri (exp i)))).add Nat.ModEq.rfl) h
  · intro i
    exact clean_mod (hx.mul_left _) ((clean_iff _).mpr ⟨hf i 0 (by omega),hf i 1 (by omega)⟩)

#print axioms close

lemma decomp (D a k : ℕ) :
    ∃ q, (1+10^D*a+(10^D)^2)^k =
      1+10^D*(k*a%10^D+10^D*(k*a/10^D+tri k*a^2+k+10^D*q)) := by
  obtain ⟨q,hq⟩ := pow3 (10^D) a k
  refine ⟨q,?_⟩
  rw [hq]
  have h := Nat.mod_add_div (k*a) (10^D)
  nlinarith only [congrArg (fun z => 10^D*z) h]

theorem plus_window {D a n : ℕ} (hD : 2 ≤ D) (ha : a < 10^D) (hn : a%10 ≠ 0)
    (hc : n ≡ 1+10^D*a+(10^D)^2 [MOD 10^(2*D+2)]) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ ∃ j, D ≤ j ∧ j < 2*D+2 ∧ digit (n^k) j = 7 := by
  by_contra hb
  have ht : 1 < 10^D := lt_of_lt_of_le (by decide : 1 < 10^2)
      (Nat.pow_le_pow_right (by decide) hD)
  have miss (i : K) (j : ℕ) (hl : D ≤ j) (hu : j < 2*D+2) :
      digit ((1+10^D*a+(10^D)^2)^(exp i)) j ≠ 7 := by
    intro he
    exact hb ⟨exp i,by unfold exp; omega,by unfold exp; omega,j,hl,hu,
      (transfer (hc.pow (exp i)) hu).trans he⟩
  apply close hD ha hn
  · intro i j hj
    obtain ⟨q,hq⟩ := pow3 (10^D) a (exp i)
    have h := miss i (D+j) (by omega) (by omega)
    rwa [hq,splitHigh ht,splitLow hj] at h
  · intro i
    obtain ⟨q,hq⟩ := decomp D a (exp i)
    have hu (j : ℕ) (hj : j < 2) :
        digit (exp i*a/10^D+tri (exp i)*a^2+exp i) j ≠ 7 := by
      have h := miss i (D+(D+j)) (by omega) (by omega)
      rwa [hq,splitHigh ht,splitHigh (Nat.mod_lt _ (by positivity)),
        splitLow (by omega : j < D)] at h
    exact (clean_iff _).mpr ⟨hu 0 (by decide),hu 1 (by decide)⟩

#print axioms plus_window
end LocalSeven.Autom
