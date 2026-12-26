# Counting a triangular array

Row $k$ contains $k$ dots, with rows numbered from one. Write $T(n)$ for the
number of dots in the first $n$ rows, including the empty array $T(0)=0$.

## Lemma 1

For every natural number $n$, $T(n)+T(n)=n(n+1)$.

**Proof.** At zero both sides vanish. Adding the next row increases the
left side by $2(n+1)$. The right side grows by the same amount.

## Theorem 2

For every natural number $n$, $T(n)=n(n+1)/2$.

**Proof.** Lemma 1 writes the numerator as twice a natural number.
Natural-number division by two therefore recovers that number exactly.
