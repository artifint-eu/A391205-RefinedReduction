import Window

namespace LocalSeven

/-- A finite certificate on numerators. The nonzero remainder also handles a borrow. -/
def phase (W p L : ℕ) :=
  ∀ z : Fin W, z.val % p ≠ 0 →
    0 < (z.val * 10^L) % W ∧ ∃ i : Fin L, digit (z.val * 10^L / W) i.val = 7

lemma same_floor {X W m S b c : ℕ} (hw : 0 < W) (hb : b < S) (hc : c < S)
    (hu : 0 < m % W) (he : W*X + c = m*S + b) : X/S = m/W := by
  have hm := Nat.div_add_mod' m W
  have hv := Nat.mod_lt m hw
  have hS : 0 < S := by omega
  apply Nat.div_eq_of_lt_le
  · by_contra! h
    have hl := Nat.mul_le_mul_right S hu
    have hx := Nat.mul_le_mul_left W (le_of_lt h)
    nlinarith only [he, hc, hl, hx, Nat.zero_le b, congrArg (· * S) hm]
  · have hl := Nat.mul_le_mul_right S hv
    by_contra! h
    have hx := Nat.mul_le_mul_left W h
    nlinarith only [he, hb, hl, hx, Nat.zero_le c, congrArg (· * S) hm]

lemma active_gap {W p L X t s b c : ℕ} (hw : 0 < W) (hp : p ∣ W)
    (ph : phase W p L) (ht : t % p ≠ 0) (hb : b < 10^s) (hc : c < 10^s)
    (he : W*X + c = t*10^(s+L) + b) :
    ∃ i < L, digit X (s+i) = 7 := by
  let z : Fin W := ⟨t%W,Nat.mod_lt _ hw⟩
  have hz : z.val % p ≠ 0 := by
    change t % W % p ≠ 0
    rwa [Nat.mod_mod_of_dvd _ hp]
  obtain ⟨hr,i,hi⟩ := ph z hz
  have de : t*10^L = z.val*10^L+W*(t/W*10^L) := by
    change _ = t%W*10^L+_
    rw [← mul_assoc W (t/W), ← add_mul, Nat.mod_add_div]
  have hm : 0 < t*10^L % W := by rw [de,Nat.add_mul_mod_self_left]; exact hr
  have eq := same_floor (X:=X) hw hb hc hm (by rw [he,pow_add]; ring)
  refine ⟨i.val,i.isLt,?_⟩
  have heq : X/10^s ≡ z.val*10^L/W [MOD 10^L] := by
    rw [eq,de,Nat.add_mul_div_left _ _ hw]
    show _ % 10^L = _
    rw [Nat.add_mul_mod_self_right]
  simp only [digit,pow_add, ← Nat.div_div_eq_div_mul]
  exact (transfer heq i.isLt).trans hi

set_option maxHeartbeats 8000000 in
lemma phase121 : phase 121 11 21 := by unfold phase; decide +kernel

set_option maxHeartbeats 8000000 in
lemma phase49 : phase 49 7 26 := by unfold phase; decide +kernel

lemma gap_residue {W p X L s b : ℕ} (hw : 0 < W) (hp : p ∣ W) (ph : phase W p L)
    (hb : b < 10^s) (hn : b % p ≠ 0) (he : W*X ≡ b [MOD 10^(s+L)]) :
    ∃ i < L, digit X (s+i) = 7 := by
  let t := W*X / 10^(s+L)
  have heq : W * X + 0 = t*10^(s+L) + b := by
    have hu : b < 10^(s+L) :=
      lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
    have hr : W*X % 10^(s+L) = b := by
      exact Eq.trans he (Nat.mod_eq_of_lt hu)
    rw [add_zero,← hr]
    exact (Nat.div_add_mod' _ _).symm
  have ht : t % p ≠ 0 := by
    intro ht
    have hd : p ∣ W*X+0 := by rw [add_zero]; exact dvd_mul_of_dvd_left hp _
    rw [heq] at hd
    exact hn (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right
      (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero ht) _)).mp hd))
  exact active_gap hw hp ph ht hb (by positivity) heq

lemma elevenSquare {n b s : ℕ} (hb : b < 10^s) (hn : b % 11 ≠ 0)
    (h : 11*n ≡ b [MOD 10^(2*s+21)] ∨ 11*n+b ≡ 0 [MOD 10^(2*s+21)]) : Hit n := by
  have hu : b^2 < 10^(2*s) := by
    rw [mul_comm 2 s,pow_mul]
    exact Nat.pow_lt_pow_left hb (by decide)
  have hr : b^2 % 11 ≠ 0 := by
    have aux : ∀ i : Fin 11, i.val ≠ 0 → i.val^2 % 11 ≠ 0 := by decide
    rw [Nat.pow_mod]
    exact aux ⟨b%11,Nat.mod_lt _ (by decide)⟩ hn
  have he : 121 * n^2 ≡ b^2 [MOD 10^(2*s+21)] := by
    rcases h with h | h
    · have h' := h.pow 2
      rw [mul_pow] at h'
      exact h'
    · have h1 := h.mul_left (11*n)
      have h2 := h.mul_left b
      rw [mul_zero,show 11*n*(11*n+b)=121*n^2+11*n*b by ring] at h1
      rw [mul_zero,show b*(11*n+b)=b^2+11*n*b by ring] at h2
      exact Nat.ModEq.add_right_cancel' _ (h1.trans h2.symm)
  obtain ⟨i,_,hi⟩ := gap_residue (by decide) (by decide) phase121 hu hr he
  exact ⟨2,by decide,by decide,mem_of_digit hi⟩
#print axioms active_gap
#print axioms phase121
#print axioms phase49
#print axioms elevenSquare
end LocalSeven
