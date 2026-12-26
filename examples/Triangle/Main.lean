import Triangle.Double

namespace Triangle

theorem closedForm (n : Nat) : total n = n * (n + 1) / 2 := by
  rw [← doubled n]
  omega

end Triangle
