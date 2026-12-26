module

namespace Ledger

public def amounts : List Nat → List Nat
  | [] => []
  | n :: ns => n :: amounts ns

private theorem amounts_cons (n : Nat) (ns : List Nat) :
    amounts (n :: ns) = n :: amounts ns := rfl

public theorem unchanged (ns : List Nat) : amounts ns = ns := by
  sorry

end Ledger
