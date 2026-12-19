# A sparse universal Skolem set

Set $s_0=1$. For integers $n\ge1$ define $f(n)=\lfloor\sqrt{\log n}\rfloor$ and $s_n=n!+s_{f(n)}$. Then $\{s_n:n\in\mathbb N\}$ is a [universal Skolem set](universal-skolem-set-definition.md) for integer linear recurrence sequences and has natural density zero.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.
- [Effective zero descent for the sparse Skolem set](sparse-skolem-effective-zero-descent.md)

## Expansion


For density, use $s_n\ge n!\ge 2^{n-1}$ for $n\ge 1$: at most $O(1+\log N)$ elements of the set are at most $N$. For universality, the [predecessor growth bound](sparse-skolem-predecessor-growth.md) controls $s_{f(n)}$. For an integer sequence whose least-order linear recurrence has order $k\ge 1$, integer coefficients, and a nonzero last coefficient, [effective zero descent](sparse-skolem-effective-zero-descent.md) reduces the search to indices below a computable threshold by repeatedly replacing $n$ with $f(n)<n$ (Section III-B, proofs of Proposition 6 and Theorem 3). The remaining steps are to state the factorial-shift congruence with its hypotheses, supply the prime-product estimate used to force a zero, and account for recurrences outside the descent lemma's hypothesis.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*Universal Skolem Sets*](https://doi.org/10.1109/LICS52264.2021.9470513), LICS 2021, the universal-set construction. The same authors record the exact recursion and the density-zero conclusion in [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1 immediately after Definition 2.
