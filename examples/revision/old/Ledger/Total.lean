module
public import Ledger.Amounts

namespace Ledger

public theorem unchanged_total (payments : List Nat) :
    (amounts payments).sum = payments.sum := by
  rw [unchanged]

end Ledger
