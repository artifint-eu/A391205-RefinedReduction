import Autom
namespace LocalSeven.Autom

def Feasible (h x c : ℕ) :=
  ∃ s : S, ∀ i : K, ∀ j < h,
    digit (exp i*x) j ≠ 7 ∧ digit (T s i+tri (exp i)*x^2+exp i*c) j ≠ 7

lemma general_pow3 (B a c k : ℕ) : ∃ q, (1+B*a+B^2*c)^k =
    1+B*(k*a+B*(tri k*a^2+k*c+B*q)) := by
  induction k with
  | zero => exact ⟨0,by simp [tri]⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q*(1+B*a+B^2*c)+(tri k*a^2+k*c)*(a+B*c)+k*a*c,?_⟩
    rw [pow_succ,hq,tri_next]
    ring

theorem projection {D h a c n : ℕ} (h0 : 1 ≤ D) (hh : h ≤ D) (ha : a < 10^D)
    (hc : n ≡ 1+10^D*a+(10^D)^2*c [MOD 10^(2*D+h)])
    (miss : ¬Hit n) : Feasible h (a%10^h) c := by
  have ht : 1 < 10^D := lt_of_lt_of_le (by decide : 1 < 10^1)
      (Nat.pow_le_pow_right (by decide) h0)
  have no (i : K) (j : ℕ) (hu : j < 2*D+h) :
      digit ((1+10^D*a+(10^D)^2*c)^(exp i)) j ≠ 7 := by
    intro he
    exact miss ⟨exp i,by unfold exp; omega,by unfold exp; omega,
      mem_of_digit ((transfer (hc.pow (exp i)) hu).trans he)⟩
  have hf (i : K) (j : ℕ) (hj : j < D) : digit (exp i*a) j ≠ 7 := by
    obtain ⟨q,hq⟩ := general_pow3 (10^D) a c (exp i)
    have hu := no i (D+j) (by omega)
    rwa [hq,splitHigh ht,splitLow hj] at hu
  obtain ⟨s,hs⟩ := read ha hf
  refine ⟨s,?_⟩
  intro i j hj
  have hx : a%10^h ≡ a [MOD 10^h] := Nat.mod_mod _ _
  constructor
  · rw [transfer (hx.mul_left _) hj]
    exact hf i j (by omega)
  · obtain ⟨q,hq⟩ := general_pow3 (10^D) a c (exp i)
    have hq' : (1+10^D*a+(10^D)^2*c)^(exp i) =
        1+10^D*(exp i*a%10^D+10^D*(T s i+tri (exp i)*a^2+exp i*c+10^D*q)) := by
      rw [hq,←hs]
      nlinarith only [congrArg (fun z => 10^D*z) (Nat.mod_add_div (exp i*a) (10^D))]
    have hu := no i (D+(D+j)) (by omega)
    rw [hq',splitHigh ht,splitHigh (Nat.mod_lt _ (by positivity)),
      splitLow (by omega : j < D)] at hu
    have hm := ((Nat.ModEq.refl (T s i)).add ((hx.pow 2).mul_left (tri (exp i)))).add
      (Nat.ModEq.refl (exp i*c))
    rwa [transfer hm hj]

#print axioms projection
end LocalSeven.Autom
