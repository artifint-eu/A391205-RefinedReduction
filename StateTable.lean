import Window
namespace LocalSeven.Autom
abbrev K := Fin 14
abbrev S := Fin 12
def exp (i : K) : ℕ := i.val+1
def T (s : S) (i : K) : ℕ :=
  match s.val with
  | 0 => exp i * 0/1
  | 1 => exp i * 1/5
  | 2 => exp i * 2/5
  | 3 => exp i * 1/2
  | 4 => exp i * 3/5
  | 5 => exp i * 4/5
  | 6 => exp i * 4/13
  | 7 => exp i * 9/14
  | 8 => exp i * 3/11
  | 9 => exp i * 9/11
  | 10 => exp i * 2/13
  | 11 => exp i * 1/9
  | _ => 0
def tri (k : ℕ) := k*(k-1)/2
def clean2 (x : ℕ) := x%10 ≠ 7 ∧ x%100/10 ≠ 7
instance (x : ℕ) : Decidable (clean2 x) := by unfold clean2; infer_instance

lemma start (i : K) : T 0 i = 0 := by simp [T]
set_option maxHeartbeats 6000000 in
lemma stable : ∀ s : S, ∀ d : Fin 10,
    (∀ i : K, (T s i+exp i*d.val)%10 ≠ 7) →
    ∃ t : S, ∀ i : K, (T s i+exp i*d.val)/10 = T t i := by decide +kernel

set_option maxHeartbeats 12000000 in
lemma terminal : ∀ x : Fin 100, x.val%10 ≠ 0 →
    (∀ i : K, clean2 (exp i*x.val)) →
    ∀ s : S, ¬ (∀ i : K, clean2 (T s i+tri (exp i)*x.val^2+exp i)) := by decide +kernel

#print axioms stable
#print axioms terminal
end LocalSeven.Autom
