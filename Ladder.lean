import Window
namespace LocalSeven

/-- Only powers with enough built-in p factors are tested at each level. -/
def leaf (p K j x : ℕ) : Bool :=
  (List.range K).any fun i =>
    decide (j+1 ≤ 3*(i+1)) && decide (digit ((p^3*x)^(i+1)) j = 7)

def cover (p q K : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, j, x =>
    (List.range q).all fun i =>
      let y := x + q^j*i
      (decide (j = 0) && decide (i = 0)) ||
        leaf p K j y || cover p q K fuel (j+1) y

def Early (n K d : ℕ) := ∃ k, 1 ≤ k ∧ k ≤ K ∧ ∃ i < d, digit (n^k) i = 7

lemma scale_mod {p q k d x y : ℕ} (h : p*q = 10) (hk : d ≤ 3*k)
    (hx : x ≡ y [MOD q^d]) : (p^3*x)^k ≡ (p^3*y)^k [MOD 10^d] := by
  have t := (hx.pow k).mul_left' (p^(3*k))
  have hd : 10^d ∣ p^(3*k)*q^d := by
    rw [← h,mul_pow]
    exact mul_dvd_mul (Nat.pow_dvd_pow p hk) (dvd_refl _)
  rw [mul_pow,mul_pow,← pow_mul]
  exact t.of_dvd hd

lemma cover_sound {p q K fuel j x r : ℕ} (hp : p*q = 10)
    (hc : cover p q K fuel j r = true) (hr : x % q^j = r) (hx : x % q ≠ 0) :
    Early (p^3*x) K (j+fuel) := by
  induction fuel generalizing j r with
  | zero => simp [cover] at hc
  | succ fuel ih =>
    have hq : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      simp [this] at hp
    let i := x / q^j % q
    have hi : i < q := Nat.mod_lt _ hq
    have hs : x % q^(j+1) = r+q^j*i := by
      rw [← hr,pow_succ]
      exact Nat.mod_mul
    have hn : ¬ (j = 0 ∧ i = 0) := by
      rintro ⟨hj,hi'⟩
      simp [i,hj,hx] at hi'
    rw [cover,List.all_eq_true] at hc
    have b := hc i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hn,false_or] at b
    rcases b with hb|hb
    · rw [leaf,List.any_eq_true] at hb
      obtain ⟨a,ha,ha'⟩ := hb
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ha'
      have hlt := List.mem_range.mp ha
      refine ⟨a+1,by omega,by omega,j,by omega,?_⟩
      have he : x ≡ r+q^j*i [MOD q^(j+1)] := by
        change x % q^(j+1) = _ % _
        rw [← hs,Nat.mod_mod]
      rw [transfer (scale_mod hp ha'.1 he) (by omega : j < j+1)]
      exact ha'.2
    · rw [show j+(fuel+1) = j+1+fuel by omega]
      exact ih hb hs

set_option maxHeartbeats 4000000 in
theorem eight_cert : cover 2 5 13 5 0 0 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem five_cert : cover 5 2 12 22 0 0 = true := by decide +kernel

theorem eight {n : ℕ} (h : 8 ∣ n) (hn : ¬ 5 ∣ n) : Early n 13 5 := by
  obtain ⟨x,rfl⟩ := h
  have hx : x % 5 ≠ 0 := fun h0 => hn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
  exact cover_sound (by decide : 2*5=10) eight_cert (by simp [Nat.mod_one]) hx

theorem oneTwentyFive {n : ℕ} (h : 125 ∣ n) (hn : ¬ 2 ∣ n) : Early n 12 22 := by
  obtain ⟨x,rfl⟩ := h
  have hx : x % 2 ≠ 0 := fun h0 => hn (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h0) _)
  exact cover_sound (by decide : 5*2=10) five_cert (by simp [Nat.mod_one]) hx

lemma Early.hit {n K d : ℕ} (he : Early n K d) (hk : K ≤ 14) : Hit n := by
  obtain ⟨k,h1,h2,j,_,hj⟩ := he
  exact ⟨k,h1,h2.trans hk,mem_of_digit hj⟩
#print axioms eight
#print axioms oneTwentyFive
end LocalSeven
