import Reduction
import Closed
import Blocks
import Affine
namespace LocalSeven

/-- Only powers of ten and finite carry tests appear in these input conditions. -/
def PrefixGate (n : ℕ) :=
  ∀ D h a c : ℕ, 1 ≤ D → h ≤ D → a < 10^D →
    n ≡ 1+10^D*a+(10^D)^2*c [MOD 10^(2*D+h)] →
    Autom.Feasible h (a%10^h) c

def BlockGate (n : ℕ) :=
  ∀ (D i H : ℕ) (b : ℕ → ℕ), 21 ≤ D → 0 < H →
    (2*i+1)*H^2*10^21 ≤ 10^D-1 → (∀ j < 2*i+1, b j ≤ H) →
    (∀ j < i, 11 ∣ b j) → 11*n ≡ P (10^D) b (2*i+1) [MOD (10^D)^(2*i+1)] →
    11 ∣ b i

def Refined := ∀ n : ℕ, Residual n → PrefixGate n → BlockGate n →
    ¬ Filtered n 14 1

theorem refined_reduction : Original ↔ Refined := by
  constructor
  · intro h n hr _ _
    exact reduction.mp h n hr
  · intro h
    apply normalize_iff.mpr
    intro n hn hnd
    by_contra miss
    have hg : PrefixGate n := by
      intro D j a c hD hj ha hc
      exact Autom.projection hD hj ha hc miss
    have hb : BlockGate n := by
      intro D i H b hD hH hsize hu h0 hx
      by_contra hi
      obtain ⟨j,_,hj⟩ := block_square b hD hH hsize hu h0 hi hx
      exact miss ⟨2,by decide,by decide,mem_of_digit hj⟩
    have hno := h n (residual_of_miss hn hnd miss) hg hb
    rw [filtered_iff,no_chain (by omega)] at hno
    exact miss hno

#print axioms refined_reduction
end LocalSeven
