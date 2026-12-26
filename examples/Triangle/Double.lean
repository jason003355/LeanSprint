import Triangle.Basic

namespace Triangle

theorem doubled (n : Nat) : total n + total n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, Nat.succ_mul, Nat.mul_succ n (n + 1)]
    omega

end Triangle
