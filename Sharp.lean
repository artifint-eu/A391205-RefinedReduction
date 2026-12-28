import Window
namespace LocalSeven

structure Trunc where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def exceptional (B : ℕ) := 1 + 2*B + 4*B^2

def step (p : Trunc) : Trunc :=
  ⟨p.a,p.b+2*p.a,p.c+2*p.b+4*p.a,p.d+2*p.c+4*p.b,p.e+2*p.d+4*p.c⟩

def coeff : ℕ → Trunc
  | 0 => ⟨1,0,0,0,0⟩
  | k+1 => step (coeff k)

def packs (p : Trunc) (B q : ℕ) :=
  p.a+B*(p.b+B*(p.c+B*(p.d+B*(p.e+B*q))))

lemma pack_pow (B k : ℕ) : ∃ q, exceptional B ^ k = packs (coeff k) B q := by
  induction k with
  | zero => exact ⟨0, by simp [packs, coeff]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q * exceptional B + 2*(coeff k).e + 4*(coeff k).d + 4*B*(coeff k).e, ?_⟩
    rw [pow_succ,hq,coeff]
    simp only [packs,step,exceptional]
    ring

def safe (x : ℕ) := x < 10000 ∧ ∀ i : Fin 4, digit x i.val ≠ 7
instance (x : ℕ) : Decidable (safe x) := by unfold safe; infer_instance

def good (p : Trunc) := safe p.a ∧ safe p.b ∧ safe p.c ∧ safe p.d ∧ digit p.e 0 ≠ 7
instance (p : Trunc) : Decidable (good p) := by unfold good; infer_instance

set_option maxHeartbeats 2000000 in
lemma table : ∀ i : Fin 15, good (coeff i.val) := by decide +kernel

lemma packFree {p : Trunc} (h : good p) {D : ℕ} (hD : 4 ≤ D) (q : ℕ) :
    ∀ j < 4*D+1, digit (packs p (10^D) q) j ≠ 7 := by
  have b : 10000 ≤ 10^D := Nat.pow_le_pow_right (by decide : 0 < 10) hD
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  rw [show 4*D+1 = D+(D+(D+(D+1))) by omega]
  apply blockFree (lt_of_lt_of_le ha.1 b) (finiteFree ha.1 ha.2)
  apply blockFree (lt_of_lt_of_le hb.1 b) (finiteFree hb.1 hb.2)
  apply blockFree (lt_of_lt_of_le hc.1 b) (finiteFree hc.1 hc.2)
  apply blockFree (lt_of_lt_of_le hd.1 b) (finiteFree hd.1 hd.2)
  intro j hj
  rw [show j = 0 by omega, splitLow (by omega : 0 < D)]
  exact he

lemma packSeven {D : ℕ} (hD : 4 ≤ D) (q : ℕ) :
    digit (packs (coeff 7) (10^D) q) (4*D+1) = 7 := by
  have b : 10000 ≤ 10^D := Nat.pow_le_pow_right (by decide : 0 < 10) hD
  have hg : good (coeff 7) := table ⟨7,by decide⟩
  obtain ⟨ha,hb,hc,hd,_⟩ := hg
  rw [show 4*D+1 = D+(D+(D+(D+1))) by omega, packs,
      splitHigh (lt_of_lt_of_le ha.1 b), splitHigh (lt_of_lt_of_le hb.1 b),
      splitHigh (lt_of_lt_of_le hc.1 b), splitHigh (lt_of_lt_of_le hd.1 b),
      splitLow (by omega : 1 < D)]
  decide +kernel

theorem sharp {D n : ℕ} (hD : 4 ≤ D) (h : n ≡ exceptional (10^D) [MOD 10^(4*D+2)]) :
    (∀ k ≤ 14, ∀ j < 4*D+1, digit (n^k) j ≠ 7) ∧
    digit (n^7) (4*D+1) = 7 ∧ Hit n := by
  have h7 : digit (n^7) (4*D+1) = 7 := by
    obtain ⟨q,hq⟩ := pack_pow (10^D) 7
    rw [transfer (h.pow 7) (by omega : 4*D+1 < 4*D+2), hq]
    exact packSeven hD q
  refine ⟨?_,h7,⟨7,by decide,by decide,mem_of_digit h7⟩⟩
  intro k hk j hj
  obtain ⟨q,hq⟩ := pack_pow (10^D) k
  rw [transfer (h.pow k) (by omega : j < 4*D+2), hq]
  exact packFree (table ⟨k,by omega⟩) hD q j hj

#print axioms sharp
end LocalSeven
