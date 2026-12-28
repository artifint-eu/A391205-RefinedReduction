import Normal
namespace LocalSeven

/-- Process the units digit first. The three arguments are the remaining
input, the incoming carry, and the remaining output, respectively.
The constructors contain no power test. -/
inductive Stream (m : ℕ) : ℕ → ℕ → ℕ → Prop where
  | stop : Stream m 0 0 0
  | emit {a c b d : ℕ} (small : d < 10) (ok : (m*d+c)%10 ≠ 7)
      (rest : Stream m a ((m*d+c)/10) b) :
      Stream m (d+10*a) c ((m*d+c)%10+10*b)

lemma carry_bound {m c d : ℕ} (hc : c < m) (hd : d < 10) :
    (m*d+c)/10 < m := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
  nlinarith [Nat.mul_le_mul_left m (by omega : d ≤ 9)]

lemma clean_step (b : ℕ) :
    7 ∉ Nat.digits 10 b ↔ b%10 ≠ 7 ∧ 7 ∉ Nat.digits 10 (b/10) := by
  by_cases h : b = 0
  · subst b; decide
  rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero h)]
  simp [eq_comm]

lemma Stream.sound {m a c b : ℕ} (s : Stream m a c b) :
    b = m*a+c ∧ 7 ∉ Nat.digits 10 b := by
  induction s with
  | stop => simp
  | @emit a c b d hd ho ht ih =>
    have hlt : (m*d+c)%10 < 10 := Nat.mod_lt _ (by decide)
    constructor
    · rw [ih.1]
      nlinarith only [Nat.mod_add_div (m*d+c) 10]
    · rw [clean_step,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hlt,zero_add,Nat.mod_eq_of_lt hlt]
      exact ⟨ho,ih.2⟩

lemma stream_complete {m a c b : ℕ} (hm : 0 < m)
    (he : b = m*a+c) (h : 7 ∉ Nat.digits 10 b) : Stream m a c b := by
  induction b using Nat.strong_induction_on generalizing a c with
  | h b ih =>
    by_cases hz : b = 0
    · have ha : a = 0 := by
        by_contra! hne
        have := Nat.mul_pos hm (Nat.pos_of_ne_zero hne)
        omega
      have hc : c = 0 := by omega
      rw [ha,hc,hz]
      exact .stop
    let d := a%10
    have hstep : b = (m*d+c) + 10*(m*(a/10)) := by
      calc
        b = m * (a%10+10*(a/10))+c := by rw [Nat.mod_add_div]; exact he
        _ = _ := by unfold d; ring
    have hdiv : b/10 = m*(a/10)+(m*d+c)/10 := by
      rw [hstep,Nat.add_mul_div_left _ _ (by decide),add_comm]
    have hmod : b%10 = (m*d+c)%10 := by rw [hstep,Nat.add_mul_mod_self_left]
    rw [clean_step] at h
    have hs := ih (b/10) (by omega) hdiv h.2
    have h0 := Stream.emit (d:=d) (Nat.mod_lt _ (by decide : 0 < 10))
      (by rw [← hmod]; exact h.1) hs
    rw [← hmod, Nat.mod_add_div] at h0
    simpa [d,Nat.mod_add_div] using h0

def Chain (m : ℕ) : ℕ → ℕ → Prop
 | 0, _ => True
 | t+1, x => ∃ y, Stream m x 0 y ∧ Chain m t y

theorem chain_iff {m : ℕ} (hm : 0 < m) (t x : ℕ) :
    Chain m t x ↔ ∀ k : ℕ, 1 ≤ k → k ≤ t → 7 ∉ Nat.digits 10 (m^k*x) := by
  induction t generalizing x with
  | zero =>
    simp only [Chain]
    exact ⟨fun _ k h1 h2 => by omega,fun _ => trivial⟩
  | succ t ih =>
    rw [Chain]
    constructor
    · rintro ⟨y,hy,hc⟩ k h1 h2
      have he : y = m*x := by simpa using hy.sound.1
      subst y
      by_cases h : k = 1
      · simpa [h] using hy.sound.2
      have hh := (ih _).mp hc (k-1) (by omega) (by omega)
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel h1] at hh
      exact hh
    · intro h
      refine ⟨m*x,stream_complete hm (by simp) (by simpa using h 1 le_rfl (by omega)),(ih _).mpr ?_⟩
      intro k h1 h2
      rw [← mul_assoc,← pow_succ]
      exact h (k+1) (by omega) (by omega)

theorem no_chain {m : ℕ} (hm : 0 < m) : ¬ Chain m 14 1 ↔ Hit m := by
  rw [chain_iff hm]
  simp only [mul_one]
  unfold Hit
  push Not
  rfl
#print axioms no_chain
end LocalSeven
