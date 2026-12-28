import Machine
import Sharp
import Gap
import Ladder
namespace LocalSeven

/-- Two local tests on every row, including signed carries across a long gap. -/
def Pass (W p L X : ℕ) :=
  ∀ s t b c : ℕ, b < 10^s → c < 10^s → W*X+c = t*10^(s+L)+b → t%p = 0

def Filtered (m : ℕ) : ℕ → ℕ → Prop
 | 0, _ => True
 | t+1, x => ∃ y, Stream m x 0 y ∧ Pass 121 11 21 y ∧ Pass 49 7 26 y ∧ Filtered m t y

lemma pass_of_clean {y W p L : ℕ} (hy : 7 ∉ Nat.digits 10 y)
    (hw : 0 < W) (hp : p ∣ W) (h : phase W p L) : Pass W p L y := by
  intro s t b c hb hc he
  by_contra ht
  obtain ⟨_,_,hi⟩ := active_gap hw hp h ht hb hc he
  exact hy (mem_of_digit hi)

lemma filtered_iff (m t x : ℕ) : Filtered m t x ↔ Chain m t x := by
  induction t generalizing x with
  | zero => simp [Filtered,Chain]
  | succ t ih =>
    rw [Filtered,Chain]
    constructor
    · rintro ⟨y,hy,_,_,ht⟩
      exact ⟨y,hy,(ih y).mp ht⟩
    · rintro ⟨y,hy,ht⟩
      exact ⟨y,hy,pass_of_clean hy.sound.2 (by decide) (by decide) phase121,
        pass_of_clean hy.sound.2 (by decide) (by decide) phase49, (ih y).mpr ht⟩

def Residual (m : ℕ) : Prop :=
  3 ≤ m ∧ ¬10 ∣ m ∧ ¬8 ∣ m ∧ ¬125 ∣ m ∧
  (∀ D : ℕ, 4 ≤ D → ¬ m ≡ exceptional (10^D) [MOD 10^(4*D+2)]) ∧
  (∀ s b : ℕ, b < 10^s → b%11 ≠ 0 →
    ¬ (11*m ≡ b [MOD 10^(2*s+21)] ∨ 11*m+b ≡ 0 [MOD 10^(2*s+21)]))

def Reduced := ∀ m : ℕ, Residual m → ¬ Filtered m 14 1

theorem residual_of_miss {m : ℕ} (hm : 3 ≤ m) (hn : ¬10 ∣ m) (h : ¬Hit m) :
    Residual m := by
  refine ⟨hm,hn,?_,?_,?_,?_⟩
  · intro h8
    have hu : ¬ 5 ∣ m := by omega
    exact h ((eight h8 hu).hit (by decide))
  · intro h125
    have hu : ¬ 2 ∣ m := by omega
    exact h ((oneTwentyFive h125 hu).hit (by decide))
  · intro D hd he
    exact h (sharp hd he).2.2
  · intro s b hb hu he
    exact h (elevenSquare hb hu he)

/-- No imported A391205 proof and no assumption on completion of the search. -/
theorem reduction : Original ↔ Reduced := by
  rw [normalize_iff]
  constructor
  · intro h m hm
    rw [filtered_iff, no_chain (by have := hm.1; omega)]
    exact h m hm.1 hm.2.1
  · intro h m hm hn
    by_contra hx
    have hh := h m (residual_of_miss hm hn hx)
    rw [filtered_iff, no_chain (by omega)] at hh
    exact hx hh

#print axioms reduction
end LocalSeven
