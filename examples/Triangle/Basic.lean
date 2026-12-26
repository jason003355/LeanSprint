namespace Triangle

/-- Count the dots in the first n rows of a triangular array. -/
def total : Nat → Nat
  | 0 => 0
  | n + 1 => total n + (n + 1)

end Triangle
