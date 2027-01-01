# Savitch's decision procedure for measurable storage bounds

Let $L$ be a measurable storage function on the natural numbers with $L(n) \ge \log_2 n$ for every positive input length $n$.
Suppose a nondeterministic Turing machine accepts a language over a finite alphabet within storage $L(n)$.
Then there are a deterministic Turing machine and a constant $c$ such that on every input of length $n$ the machine halts, accepting exactly the words in the language and rejecting all others. Each work-tape head scans at most $c L(n)^2$ distinct cells on that input, whether the machine accepts or rejects.

## Depends on

- [Acceptance within a storage bound](acceptance-within-a-storage-bound.md)

## Proof depends on

- [The Savitch predicate decides bounded reachability](containments-between-time-and-space-classes/savitch-s-midpoint-recursion-for-bounded-reachab/reach-in-iff-relates-within-steps.md)

## Expansion

Account for the space used by the registers and show that the bounded search terminates on both outcomes.

## Sources

- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*, Journal of Computer and System Sciences 4 (1970), p. 179 (measurability), proof of Theorem 1, pp. 180–181 (measurable case, steps D0 to D3 and storage bound) and pp. 182–184 (correctness and conclusion of the measurable case), <https://doi.org/10.1016/S0022-0000(70)80006-X>.
