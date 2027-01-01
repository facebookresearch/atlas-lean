# Uniform extension counts for weakly self-dual codes

Let $n$ be a positive even integer and let $1\le s\le k\le n/2$ be integers.
Write $1_n$ for the all-ones word in $\mathbb F_2^n$ and $C^\perp$ for the dual of
$C$ under the binary dot product. A subspace $C$ is weakly self-dual if
$1_n\in C\subseteq C^\perp$.

For any $s$-dimensional weakly self-dual code $S$ in $\mathbb F_2^n$, count its
extensions by

$$
N_k(S)=\bigl|\{C\le\mathbb F_2^n : \dim C=k,\ S\subseteq C,\ C\subseteq C^\perp\}\bigr|.
$$

For any two such codes $S$ and $T$, $N_k(S)=N_k(T)$. Write $\sigma_{n,k,s}$
for this common number of distinct subspaces. Containment allows equality,
so for $s=k$ the code itself counts as an extension.

## Depends on

- [Weakly self-dual binary code](weakly-self-dual-binary-code.md)
- [Dual code](../../../InformationTheory/error-correcting-codes/linear-codes/dual.md)

## Proof depends on

- [Adjoining a word in the dual but outside the code](weakly-self-dual-span-bijection.md): enlarge the starting code one dimension at a time.
- [Dimension of the dual code](../../../InformationTheory/error-correcting-codes/linear-codes/finrank-add-finrank-dual.md)
- [Number of codewords of a linear code](../../../InformationTheory/error-correcting-codes/linear-codes/card-filter-mem.md): count choices of the next word, both in the ambient dual and inside a fixed extension.

## Related topics

- [Recurrence for the number of weakly self-dual codes](weakly-self-dual-count-recurrence.md): the count starting from the all-ones line.

## Sources

- A. R. Calderbank and P. W. Shor, [*Good quantum error-correcting codes exist*](https://arxiv.org/abs/quant-ph/9512032v2), Phys. Rev. A 54 (1996), arXiv:quant-ph/9512032v2, §V, p. 15, statement defining $\sigma_{n,k,s}$ after (28). They credit the proof in their reference [13] (p. 22): F. J. MacWilliams, N. J. A. Sloane and J. G. Thompson, *Good self dual codes exist*, Discrete Math. 3 (1972), proof of Theorem 2.1 (not read; unverified).
