import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace LocalSeven

def digit (n j : ℕ) := n / 10 ^ j % 10

def Hit (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧ 7 ∈ Nat.digits 10 (n ^ k)

lemma mem_of_digit {n j : ℕ} (h : digit n j = 7) : 7 ∈ Nat.digits 10 n := by
  induction j generalizing n with
  | zero =>
    simp [digit] at h
    have hpos : 0 < n := by omega
    rw [Nat.digits_def' (by decide : 1 < 10) hpos]
    exact List.mem_cons.mpr (Or.inl h.symm)
  | succ j ih =>
    have hn : n ≠ 0 := by
      intro hx
      simp [digit,hx] at h
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]
    apply List.mem_cons.mpr
    right
    apply ih
    simpa [digit,Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm] using h

lemma transfer {n m j d : ℕ} (hm : n ≡ m [MOD 10^d]) (hj : j < d) :
    digit n j = digit m j := by
  have hh : n % (10^j * 10) = m % (10^j * 10) := by
    rw [← pow_succ]
    exact hm.of_dvd (Nat.pow_dvd_pow 10 hj)
  have := congrArg (fun x => x / 10^j) hh
  simpa only [Nat.mod_mul_right_div_self, digit] using this

lemma splitLow {a b d j : ℕ} (h : j < d) :
    digit (a + 10^d*b) j = digit a j := by
  apply transfer (d:=d) _ h
  show (a+10^d*b) % 10^d = a % 10^d
  simp

lemma splitHigh {a b d j : ℕ} (ha : a < 10^d) :
    digit (a + 10^d*b) (d+j) = digit b j := by
  have h : (a + 10^d*b) / 10^d = b := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
  simp only [digit,pow_add, ← Nat.div_div_eq_div_mul, h]

lemma blockFree {a b d l : ℕ} (ha : a < 10^d)
    (fa : ∀ i : ℕ, digit a i ≠ 7) (fb : ∀ j < l, digit b j ≠ 7) :
    ∀ j < d+l, digit (a+10^d*b) j ≠ 7 := by
  intro j hj
  by_cases h : j < d
  · rw [splitLow h]
    exact fa j
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [splitHigh ha]
    exact fb i (by omega)

lemma finiteFree {a : ℕ} (ha : a < 10000) (h : ∀ i : Fin 4, digit a i.val ≠ 7) :
    ∀ i : ℕ, digit a i ≠ 7 := by
  intro i
  by_cases hi : i < 4
  · exact h ⟨i,hi⟩
  · have lt : a < 10^i :=
      lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 4 ≤ i))
    simp [digit,Nat.div_eq_of_lt lt]

end LocalSeven
