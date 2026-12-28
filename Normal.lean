import Window
import Mathlib.Data.Nat.Find

namespace LocalSeven

-- Local restatement of the A391205 specification, credited to @azmiozgen.
-- No theorem about A391205 is imported.
noncomputable def index (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ k : ℕ, 7 ∈ Nat.digits 10 (n ^ k) then (Nat.find h : ℤ) else -1

def Original := ∀ n : ℕ, 1 ≤ n →
  index n ≤ 15 ∧ (index n = -1 ↔ ∃ j : ℕ, n = 10 ^ j) ∧
  (index n = 15 ↔ ∃ j : ℕ, n = 2 * 10 ^ j)

def Normal := ∀ m : ℕ, 3 ≤ m → ¬ 10 ∣ m → Hit m

lemma normalize {n : ℕ} (h : 0 < n) :
    ∃ m j : ℕ, 0 < m ∧ ¬ 10 ∣ m ∧ n = m * 10^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 10 ∣ n
    · obtain ⟨x,rfl⟩ := hd
      obtain ⟨m,j,hm,hu,he⟩ := ih x (by omega) (by omega)
      exact ⟨m,j+1,hm,hu,by rw [he,pow_succ]; ring⟩
    · exact ⟨n,0,h,hd,by simp⟩

lemma shift {m : ℕ} (hm : 0 < m) (j k : ℕ) :
    7 ∈ Nat.digits 10 ((m*10^j)^k) ↔ 7 ∈ Nat.digits 10 (m^k) := by
  rw [mul_pow,← pow_mul,mul_comm (m^k),Nat.digits_base_pow_mul (by decide) (by positivity)]
  simp [List.mem_append,List.mem_replicate]

lemma index_one (j : ℕ) : index (10^j) = -1 := by
  unfold index
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h
    have hh := (shift (m:=1) (by decide) j k).mp (by simpa using hk)
    simp only [one_pow] at hh
    exact absurd hh (by decide)
  · rfl

set_option maxHeartbeats 1000000 in
lemma index_two (j : ℕ) : index (2*10^j) = 15 := by
  classical
  have ht : 7 ∈ Nat.digits 10 ((2*10^j)^15) :=
    (shift (m:=2) (by decide) j 15).mpr (by decide +kernel)
  have he : ∃ k : ℕ, 7 ∈ Nat.digits 10 ((2*10^j)^k) := ⟨15,ht⟩
  have hs : ∀ i : Fin 15, 7 ∉ Nat.digits 10 (2^i.val) := by decide +kernel
  have hle : Nat.find he ≤ 15 := Nat.find_min' he ht
  have hge : ¬ Nat.find he < 15 := by
    intro hlt
    exact hs ⟨_,hlt⟩ ((shift (m:=2) (by decide) j _).mp (Nat.find_spec he))
  unfold index
  rw [dif_pos he]
  omega

lemma index_of_hit {m : ℕ} (hm : 0 < m) (hh : Hit m) (j : ℕ) :
    0 ≤ index (m*10^j) ∧ index (m*10^j) ≤ 14 := by
  classical
  obtain ⟨k,_,hu,hk⟩ := hh
  have h := (shift hm j k).mpr hk
  have he : ∃ k, 7 ∈ Nat.digits 10 ((m*10^j)^k) := ⟨k,h⟩
  have hmin := Nat.find_min' he h
  unfold index
  rw [dif_pos he]
  omega

theorem normalize_iff : Original ↔ Normal := by
  classical
  constructor
  · intro h n hn hnd
    obtain ⟨hu,h1,h2⟩ := h n (by omega)
    have hne : index n ≠ -1 := by
      intro hx
      obtain ⟨j,rfl⟩ := h1.mp hx
      cases j with
      | zero => simp at hn
      | succ j => exact hnd (by rw [pow_succ]; exact dvd_mul_left _ _)
    have hnt : index n ≠ 15 := by
      intro hx
      obtain ⟨j,rfl⟩ := h2.mp hx
      cases j with
      | zero => simp at hn
      | succ j => exact hnd (by rw [pow_succ,← mul_assoc]; exact dvd_mul_left _ _)
    by_cases he : ∃ k, 7 ∈ Nat.digits 10 (n^k)
    · have hval : index n = (Nat.find he : ℤ) := by unfold index; rw [dif_pos he]
      have hpos : Nat.find he ≠ 0 := by
        intro hz
        have hmem := Nat.find_spec he
        rw [hz,pow_zero] at hmem
        exact absurd hmem (by decide)
      exact ⟨_,by omega,by omega,Nat.find_spec he⟩
    · exact (hne (by unfold index; rw [dif_neg he])).elim
  · intro h n hn
    obtain ⟨m,j,hm,hd,rfl⟩ := normalize hn
    have hb : index (m*10^j) ≤ 15 ∧
        (index (m*10^j) = -1 → ∃ t : ℕ, m*10^j = 10^t) ∧
        (index (m*10^j) = 15 → ∃ t : ℕ, m*10^j = 2*10^t) := by
      by_cases h1 : m = 1
      · rw [h1,one_mul,index_one]
        exact ⟨by decide,fun _ => ⟨j,rfl⟩,by simp⟩
      by_cases h2 : m = 2
      · rw [h2,index_two]
        exact ⟨by decide,by simp,fun _ => ⟨j,rfl⟩⟩
      have hhit := index_of_hit hm (h m (by omega) hd) j
      exact ⟨by omega,by omega,by omega⟩
    exact ⟨hb.1,⟨hb.2.1,by rintro ⟨t,ht⟩; rw [ht,index_one]⟩,
      ⟨hb.2.2,by rintro ⟨t,ht⟩; rw [ht,index_two]⟩⟩
#print axioms normalize_iff
end LocalSeven
