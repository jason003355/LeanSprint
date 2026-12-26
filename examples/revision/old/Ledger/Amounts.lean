module

namespace Ledger

public def amounts : List Nat → List Nat
  | [] => []
  | n :: ns => n :: amounts ns

private theorem head_step (n : Nat) (ns : List Nat) :
    amounts (n :: ns) = n :: amounts ns := rfl

public theorem unchanged (ns : List Nat) : amounts ns = ns := by
  induction ns with
  | nil => rfl
  | cons x xs ih => rw [head_step, ih]

end Ledger
