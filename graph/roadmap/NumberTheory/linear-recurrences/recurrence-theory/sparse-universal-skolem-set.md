# A sparse universal Skolem set

Set $s_0=1$. For integers $n\ge1$ define $f(n)=\lfloor\sqrt{\log n}\rfloor$ and $s_n=n!+s_{f(n)}$. Then $\{s_n:n\in\mathbb N\}$ is a [universal Skolem set](universal-skolem-set-definition.md) for integer linear recurrence sequences and has natural density zero.

## Depends on

- [Skolem sets and universal Skolem sets](universal-skolem-set-definition.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

Show $f(n)<n$ so the recursion is well-founded, and bound the counting function by the factorial estimate. Since $s_n\ge n!\ge2^{n-1}$ for $n\ge1$, the number of elements at most $N$ is $O(1+\log N)$, which implies density zero. For universality, isolate the effective zero test on precisely this sparse set as proved in the cited LICS paper; sparsity or the factorial bound alone does not yield decidability on the set.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, [*Universal Skolem Sets*](https://doi.org/10.1109/LICS52264.2021.9470513), LICS 2021, the universal-set construction. The same authors record the exact recursion and the density-zero conclusion in [*A Universal Skolem Set of Positive Lower Density*](https://doi.org/10.4230/LIPIcs.MFCS.2022.73), MFCS 2022, Section 1 immediately after Definition 2.
