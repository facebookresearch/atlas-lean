# Uniform finite run bounds and mortality on arbitrary configurations

For a deterministic Turing machine, these conditions are equivalent: there is one bound $n$ such that the machine halts in at most $n$ steps from every finite configuration; and it halts from every configuration, including those with infinite tape contents, without a bound specified in advance.

## Depends on

- [Mortality over finite configurations](../mortality-of-a-turing-machine.md)

## Proof depends on

None.

## Expansion

Remark 6.3 uses compactness: from configurations admitting arbitrarily long runs, extract a convergent subsequence whose limit admits an infinite run. Isolate this compactness step for configurations of the partial-transition-table machine.

## Sources

- Denis Kuperberg, [*Positive First-order Logic on Words and Graphs*](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §6.2, Remark 6.3, p. 7:24.
