# Nonnegativity of the lower joint spectral radius of tropical matrices is undecidable

Let $d$ be a positive integer and $\Gamma$ a nonempty finite set of $d \times d$ matrices over
$\mathbb{Z}_{\max} = \mathbb{Z} \cup \{-\infty\}$. The max-plus product is given by
$(AB)_{ij} = \max_{1 \le r \le d}(A_{ir} + B_{rj})$, with $-\infty$ absorbing for addition.
Write $\lVert M \rVert_\infty$ for the largest entry of $M$, without taking absolute values.

The *lower joint spectral radius* (or *joint spectral subradius*) is

$$
\rho(\Gamma) = \inf_{\ell \ge 1} \frac{a_\ell}{\ell}, \qquad
a_\ell = \min_{M_1,\ldots,M_\ell \in \Gamma} \lVert M_1 \cdots M_\ell \rVert_\infty.
$$

Products may repeat factors. The infimum is in $\mathbb{R} \cup \{-\infty\}$, with
$(-\infty)/\ell = -\infty$ for positive integers $\ell$.

For $k \ge 1$ and $S \subseteq \mathbb{Z}_{\max}$, the problem $\mathrm{JSR}_k(S)$ asks
whether $\rho(\Gamma) \ge 0$ for the set $\Gamma$ of $k$ given matrices with entries in $S$.
Their common dimension is part of the input, and finite entries are integers written in binary.

**Theorem.** $\mathrm{JSR}_3(\{-\infty,-1,0,1\})$ is undecidable.

## Remarks

The source's claims beyond the statement above.

- The normalised minima $a_\ell/\ell$ converge to $\rho(\Gamma)$ (Lemma 2). With a maximum
  instead of a minimum over products in this limit, the usual joint spectral radius is
  computable over $\mathbb{Z}_{\max}$ (footnote 2).
- The lower joint spectral radius admits an algorithmic approximation to precision $1/n$
  for any positive integer $n$ (Theorem 5).
- The published MFCS 2017 version states undecidability already for two matrices
  (Theorems 8 and 9).

## Depends on

- [Semirings for weighted automata](../part-01/semirings-for-weighted-automata.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Comparison of max-plus automata is undecidable with weights ±1](comparison-of-max-plus-automata-is-undecidable-w.md)

## Informally uses

- [The normalised limit of a subadditive sequence](../../../../../Analysis/sequences-and-series/convergence/real-sequences-and-subsequences/fekete-s-subadditive-lemma/the-normalised-limit-of-a-subadditive-sequence.md)

## Sources

- L. Daviaud, P. Guillon and G. Merlet, "Comparison of max-plus automata and joint spectral radius of tropical matrices", in *42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017)*, LIPIcs 83, paper 19, 2017, doi:10.4230/LIPIcs.MFCS.2017.19; read in arXiv:1612.02647v2: Theorems 3 and 4 of Section 4 with the definitions of the joint spectral radius and the ultimate rank, Theorem 5 (approximation), and Lemma 6 and the proof of Theorem 1 in Section 5 (the state count); Theorems 8 and 9 in the MFCS 2017 version.
