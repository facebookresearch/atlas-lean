# Savitch's quadratic storage simulation

Let $L$ be a storage function on natural numbers with $L(n) \ge \log_2 n$ for positive input lengths $n$.
If a nondeterministic Turing machine accepts a language over a finite alphabet within storage $L(n)$, a deterministic Turing machine accepts it within storage $O(L(n)^2)$.

The storage condition requires one bounded accepting computation per member, not a bound on rejecting computations.

## Remarks

The source's claims beyond the statement above. For measurable $L$, the simulating machine marks off its registers in advance, works within storage a constant times $L(n)^2$, and its back-tracking step rejects once every register holds its largest value (pp. 180–181, steps D0 to D3).

## Depends on

- [Acceptance within a storage bound](acceptance-within-a-storage-bound.md)

## Proof depends on

- [The Savitch predicate decides bounded reachability](containments-between-time-and-space-classes/savitch-s-midpoint-recursion-for-bounded-reachab/reach-in-iff-relates-within-steps.md)

## Expansion

Give the storage accounting for the bounded configuration search and the simulation when the bound is not measurable.

## Sources

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*, Journal of Computer and System Sciences 4 (1970), Theorem 1, p. 179, and proof, pp. 180–185 (midpoint search, algorithm D0 to D3 for measurable bounds and the general case), <https://doi.org/10.1016/S0022-0000(70)80006-X>.
