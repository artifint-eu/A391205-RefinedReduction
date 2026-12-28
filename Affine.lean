import Window
namespace LocalSeven

/-- The nonnegative remainder contains every term of order two and above. -/
theorem first_order (a t : ℕ) (k : ℕ) :
    ∃ z, (a+t)^(k+1) = a^(k+1) + (k+1)*a^k*t + t^2*z := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(k+1)*a^k+z*(a+t),?_⟩
    rw [pow_succ (a+t) (k+1),hz,pow_succ a (k+1),pow_succ a k]
    ring

/-- Any affine transition, including a shift v caused by decimal zeros of the derivative. -/
theorem shifted_block {r x d v h k s : ℕ} (hsize : h+v ≤ d)
    (hs : (k+1)*r^k = 10^v*s) :
    ((r+10^d*x)^(k+1)/10^(d+v))%10^h =
    (r^(k+1)/10^(d+v)+s*x)%10^h := by
  obtain ⟨z,hz⟩ := first_order r (10^d*x) k
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hsize
  have he : (10^d*x)^2*z = 10^(d+v)*(10^h*(10^j*x^2*z)) := by
    rw [mul_pow,←pow_mul,mul_assoc (10^j) (x^2) z,←mul_assoc (10^h) (10^j),←pow_add,
      ←mul_assoc (10^(d+v)),←pow_add,show d+v+(h+j)=d*2 by omega]
    ring
  have he' : (r+10^d*x)^(k+1) =
      r^(k+1)+10^(d+v)*(s*x+10^h*(10^j*x^2*z)) := by
    rw [hz,he,hs,pow_add]
    ring
  rw [he',Nat.add_mul_div_left _ _ (by positivity),←add_assoc,Nat.add_mul_mod_self_left]

theorem affine_block {r x d h k : ℕ} (hsize : h ≤ d) :
    ((r+10^d*x)^(k+1)/10^d)%10^h =
    (r^(k+1)/10^d+(k+1)*r^k*x)%10^h := by
  exact shifted_block (v:=0) (by omega) (by simp)

#print axioms shifted_block
end LocalSeven
