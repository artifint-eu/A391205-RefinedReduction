import Gap
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace LocalSeven
open Finset

def P (B : ℕ) (b : ℕ → ℕ) (t : ℕ) := ∑ j ∈ range t, B^j * b j

def Cut (B : ℕ) (b : ℕ → ℕ) (t : ℕ) :=
  ∑ j ∈ range t, B^j * b j * P B b (t-j)

lemma prefix_mod (B : ℕ) (b : ℕ → ℕ) {s t : ℕ} (h : s ≤ t) :
    P B b t ≡ P B b s [MOD B^s] := by
  induction t, h using Nat.le_induction with
  | base => exact Nat.ModEq.rfl
  | succ t ht ih =>
    rw [P,sum_range_succ]
    have he : B^t * b t ≡ 0 [MOD B^s] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ ht) _)
    simpa [P] using ih.add he

lemma cut_mod {B t x : ℕ} {b : ℕ → ℕ} (h : x ≡ P B b t [MOD B^t]) :
    x^2 ≡ Cut B b t [MOD B^t] := by
  apply (h.pow 2).trans
  rw [sq,Cut]
  have e : P B b t * P B b t = ∑ j ∈ range t, B^j * b j * P B b t :=
    Finset.sum_mul .. 
  rw [e]
  apply Nat.ModEq.sum
  intro j hj
  have hj' := mem_range.mp hj
  have hu := ((prefix_mod B b (Nat.sub_le t j)).mul_left (b j)).mul_left' (B^j)
  rwa [←pow_add,Nat.add_sub_of_le hj'.le,←mul_assoc,←mul_assoc] at hu

lemma active_cut {B i : ℕ} {b : ℕ → ℕ}
    (hB : ¬11 ∣ B) (h0 : ∀ j < i, 11 ∣ b j) (hi : ¬ 11 ∣ b i) :
    ¬ 11 ∣ Cut B b (2*i+1) := by
  have prime : Nat.Prime 11 := by decide
  have hz : ∀ s ≤ i, 11 ∣ P B b s := by
    intro s hs
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_right (h0 j ((mem_range.mp hj).trans_le hs)) _
  have hn : ¬ 11 ∣ B^i * b i := by
    intro h
    rcases prime.dvd_mul.mp h with h | h
    · exact hB (prime.dvd_of_dvd_pow h)
    · exact hi h
  have hp : ¬ 11 ∣ P B b (i+1) := by
    rw [P,sum_range_succ]
    change ¬ 11 ∣ P B b i + B^i * b i
    rw [Nat.dvd_add_right (hz i le_rfl)]
    exact hn
  have eq : Cut B b (2*i+1) ≡ B^i*b i*P B b (2*i+1-i) [MOD 11] := by
    apply Nat.sum_modEq_single
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
    intro j hj hji
    apply Nat.modEq_zero_iff_dvd.mpr
    by_cases h : j < i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h0 j h) _) _
    · exact dvd_mul_of_dvd_right (hz _ (by omega)) _
  intro hc
  have hd := Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hc))
  rw [show 2*i+1-i=i+1 by omega] at hd
  exact (prime.dvd_mul.mp hd).elim hn hp

lemma prefix_bound {B H t : ℕ} (hB : 0 < B) (hH : 0 < H) {b : ℕ → ℕ}
    (hb : ∀ j < t, b j ≤ H) : P B b t * (B-1) < H*B^t := by
  induction t with
  | zero => simpa [P]
  | succ t ih =>
    have h := ih (fun j hj => hb j (by omega))
    have h1 := Nat.mul_le_mul_right (B-1) (Nat.mul_le_mul_left (B^t) (hb t (by omega)))
    have h2 : (B-1)+1 = B := by omega
    rw [P,sum_range_succ,add_mul,pow_succ]
    change P B b t * (B-1)+_ < _
    nlinarith only [h,h1,congrArg (fun z => H*B^t*z) h2]

lemma cut_bound {B t H : ℕ} (hB : 0 < B) (ht : 0 < t) (hH : 0 < H) {b : ℕ → ℕ}
    (hb : ∀ j < t, b j ≤ H) : Cut B b t * (B-1) < t*H^2*B^t := by
  rw [Cut,Finset.sum_mul]
  have hc : ∑ _j ∈ range t, H^2*B^t = t*H^2*B^t := by simp [mul_assoc]
  rw [← hc]
  apply Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr ht.ne')
  intro j hj
  have hj' := mem_range.mp hj
  have h := prefix_bound hB hH (b:=b) (t:=t-j) (fun k hk => hb k (by omega))
  calc
    _ = B^j*b j*(P B b (t-j)*(B-1)) := by ring
    _ ≤ B^j*H*(P B b (t-j)*(B-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hb j hj'))
    _ < B^j*H*(H*B^(t-j)) := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = H^2*(B^j*B^(t-j)) := by ring
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le hj'.le]

#print axioms active_cut
#print axioms cut_bound

theorem block_square {n D i H : ℕ} (b : ℕ → ℕ)
    (hD : 21 ≤ D) (hH : 0 < H)
    (hsize : (2*i+1)*H^2*10^21 ≤ 10^D-1)
    (hb : ∀ j < 2*i+1, b j ≤ H)
    (h0 : ∀ j < i, 11 ∣ b j) (hi : ¬ 11 ∣ b i)
    (hx : 11*n ≡ P (10^D) b (2*i+1) [MOD (10^D)^(2*i+1)]) :
    ∃ j < 21, digit (n^2) (D*(2*i+1)-21+j) = 7 := by
  let t := 2*i+1
  let B := 10^D
  let s := D*t-21
  have ht : 0 < t := by unfold t; omega
  have hB : 0 < B := by unfold B; positivity
  have he : B^t = 10^(s+21) := by
    have hu : 21 ≤ D*t := hD.trans (Nat.le_mul_of_pos_right D ht)
    unfold B s
    rw [←pow_mul,Nat.sub_add_cancel hu]
  have hcut := cut_bound hB ht hH hb
  have small : Cut B b t < 10^s := by
    have hu : t*H^2*B^t ≤ 10^s*(B-1) := by
      rw [he,pow_add]
      calc
        _ = 10^s * (t*H^2*10^21) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hsize
    exact lt_of_mul_lt_mul_right (hcut.trans_le hu) (by omega)
  have nn : ¬ 11 ∣ B := by
    intro hd
    exact (by decide : ¬11 ∣ 10) ((by decide : Nat.Prime 11).dvd_of_dvd_pow hd)
  have ne : Cut B b t % 11 ≠ 0 :=
    fun h => active_cut nn h0 hi (Nat.dvd_of_mod_eq_zero h)
  have hm : 121 * n^2 ≡ Cut B b t [MOD 10^(s+21)] := by
    rw [←he]
    have h := cut_mod hx
    rw [mul_pow] at h
    exact h
  exact gap_residue (by decide) (by decide) phase121 small ne hm
#print axioms block_square
end LocalSeven
