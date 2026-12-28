import Project
namespace LocalSeven.Autom

def excluded (i : Fin 34) : ℕ :=
  [1,6,7,8,9,17,23,27,28,35,36,37,41,45,47,57,63,
   67,70,71,72,73,74,75,76,77,78,79,81,83,85,87,97,99][i.val]!

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem table34 : ∀ x : Fin 100, x.val%10 ≠ 0 →
    (∀ i : K, clean2 (exp i*x.val)) →
    ∀ s : S, ∀ j : Fin 34,
       ¬ (∀ i : K, clean2 (T s i+tri (exp i)*x.val^2+exp i*excluded j)) := by
  decide +kernel

lemma first_two {x : ℕ} (h : ∀ j < 2, digit x j ≠ 7) : clean2 x :=
  (clean_iff _).mpr ⟨h 0 (by decide),h 1 (by decide)⟩

theorem excluded_hit {D a n : ℕ} (idx : Fin 34) (hD : 2 ≤ D) (ha : a < 10^D)
    (hu : a%10 ≠ 0)
    (hc : n ≡ 1+10^D*a+(10^D)^2*excluded idx [MOD 10^(2*D+2)]) : Hit n := by
  by_contra miss
  obtain ⟨s,hs⟩ := projection (by omega) hD ha hc miss
  let x : Fin 100 := ⟨a%100,Nat.mod_lt _ (by decide)⟩
  have hx : x.val % 10 ≠ 0 := by
    change a%100%10 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
  exact table34 x hx (fun i => first_two fun j hj => (hs i j hj).1) s idx
    (fun i => first_two fun j hj => (hs i j hj).2)
#print axioms excluded_hit
end LocalSeven.Autom
