# Minimal multiplicity and the almost Gorenstein property

Let $(R,\mathfrak m)$ be a commutative Noetherian local ring that is Cohen–Macaulay. Assume its dimension $d$ is positive, its residue field $k=R/\mathfrak m$ is infinite, and it admits a canonical module $\omega$. The canonical trace is the ideal

$$
\operatorname{tr}_R(\omega)=\sum_{\varphi\in\operatorname{Hom}_R(\omega,R)}\varphi(\omega).
$$

Write $\mu_R(M)$ for the least number of generators of a finite $R$-module $M$, and $e_{\mathfrak m}(M)$ for its Hilbert–Samuel multiplicity. Suppose both of the following hold:

1. $R$ is **nearly Gorenstein**: $\mathfrak m\subseteq\operatorname{tr}_R(\omega)$.
2. $R$ has **minimal multiplicity**: $e_{\mathfrak m}(R)=\mu_R(\mathfrak m)-d+1$.

Then $R$ is **almost Gorenstein** in the sense of Goto, Takahashi and Taniguchi: there is an exact sequence of $R$-modules

$$
0\longrightarrow R\longrightarrow\omega\longrightarrow C\longrightarrow 0
\qquad\text{with}\qquad \mu_R(C)=e_{\mathfrak m}(C).
$$

The cokernel may be zero, in which case both numbers are zero. Herzog, Hibi and Stamate credit a referee with suggesting this theorem and its proof (pp. 22–23).

## Depends on

- [Cohen–Macaulay local ring](../../depth-and-regular-sequences/cohen-macaulay-local-ring.md) means that depth equals Krull dimension; the field assumed infinite is the [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md).
- Use a [Canonical module of a Noetherian local ring](canonical-module.md); by the module form of [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md), each map $\omega\to R$ has an ideal as its range. The trace here sums those ideals, not traces of endomorphisms (§1, p. 4).
- [The minimum number of generators over a local ring](../../../modules/nakayama-and-finite-modules/generator-number.md) gives $\mu_R(\mathfrak m)=\dim_k(\mathfrak m/\mathfrak m^2)$, the embedding dimension in the minimal-multiplicity hypothesis (p. 22).
- Use [Hilbert–Samuel multiplicity](../filtrations-and-hilbert-functions/hilbert-samuel-multiplicity.md) for $R$; for nonzero $C$, $e_{\mathfrak m}(C)$ uses the degree of the Hilbert–Samuel polynomial of $C$ itself, as in [The Hilbert–Samuel function is eventually polynomial](../filtrations-and-hilbert-functions/hilbert-samuel-polynomial.md).
- The additive image–kernel test of [Exact pair of maps and exact sequences of groups](../../../../Algebra/modules/exact-sequence-groups.md) applies to the $R$-linear maps in (6): the first embeds $R$ in $\omega$, and $C$ is the quotient by its image (p. 21).

## Proof depends on

- Proposition 2.3(b) preserves near Gorensteinness on passing to the quotient by an $R$-regular sequence (see [Regular sequence on a module](../../regular-sequence.md)); the proof of Theorem 6.6 uses a suitable quotient of dimension one that retains minimal multiplicity (pp. 7 and 22).
- Goto–Takahashi–Taniguchi, Theorem 3.7, as recalled by Herzog, Hibi and Stamate on p. 22, lifts the almost Gorenstein property from that quotient back to $R$.
- In the one-dimensional non-Gorenstein case, the argument on p. 23 realizes $\omega$ as a fractional module $K$ containing $R$ and uses a [Reduction of an ideal](../../../integral-extensions/integral-closure-and-reductions-of-ideals/reduction.md) and minimal multiplicity to obtain $\mathfrak m K\subseteq R$, so $\mathfrak m$ kills $K/R$.

## Expansion

Formalize Theorem 6.6 as an implication from the trace inclusion and minimal multiplicity to the existence of the canonical-module sequence (6).

## Sources

- Jürgen Herzog, Takayuki Hibi and Dumitru I. Stamate, [*The trace of the canonical module*](https://doi.org/10.1007/s11856-019-1898-y), *Israel Journal of Mathematics* **233** (2019), no. 1, 133–165. Locators for [arXiv:1612.02723v3](https://arxiv.org/abs/1612.02723v3): module trace, §1, p. 4; Definition 2.2 and Proposition 2.3, pp. 6–7; almost Gorenstein sequence (6), p. 21; minimal multiplicity and Theorem 6.6, p. 22; proof and referee credit, pp. 22–23.
- Related: [Canonical trace of a generically Gorenstein height-two quotient](https://github.com/facebookresearch/atlas-lean/blob/04bb8b1fde1b0230a3aac5eb8aae71c532783086/graph/roadmap/RingTheory/syzygies-and-resolutions/canonical-traces-from-hilbert-burch-matrices/canonical-trace-of-a-height-two-quotient.md) computes the trace from minors for a specific class of graded quotients.
