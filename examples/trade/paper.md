# Sharing the gains from one trade

A buyer values an item at `v`. Producing it costs a seller `c`. All values, prices
and minimum gains are nonnegative integers. At price `p`, both sides participate
when `c ≤ p ≤ v`. The buyer gains `v − p` and the seller gains `p − c`.

**Participation and total gains.** Participation implies `c ≤ v`. Adding the two
gains cancels the price, leaving `v − c`.

**Buyer and seller.** When `p ≤ v`, the buyer gains at least `x` exactly when
`p + x ≤ v`. When `c ≤ p`, the seller gains at least `y` exactly when
`c + y ≤ p`. These conditions matter because subtraction on natural numbers
stops at zero. Raising the price weakly decreases the buyer's gain and weakly
increases the seller's gain.

**Characterization.** There exists a price meeting both minimum gains exactly
when `c + y + x ≤ v`. Necessity follows by adding `x` to the lower bound on
price and comparing it to the upper bound. For sufficiency take `p = c + y`.
At equality the upper and lower bounds coincide, so this price is unique.
