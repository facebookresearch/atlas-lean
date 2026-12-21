# Hilbert polynomial of a finitely generated graded module

Let $S = \bigoplus_{n \ge 0} S_n$ be a Noetherian graded ring whose degree-zero part $S_0$ is an
Artinian local ring and which is generated as an $S_0$-algebra by $S_1$, and let
$M = \bigoplus_{n \in \mathbb Z} M_n$ be a finitely generated graded $S$-module. Then every $M_n$
is a finitely generated $S_0$-module of finite [length](module-length.md), and the *Hilbert function*
$n \mapsto \ell_{S_0}(M_n)$ is a numerical polynomial: there are $r \ge 0$ and integers
$a_0, \ldots, a_r$ with

$$
\ell_{S_0}(M_n) = \sum_{i=0}^{r} a_i \binom{n}{i} \quad \text{for all } n \gg 0.
$$

The polynomial $\sum_i a_i \binom{T}{i} \in \mathbb Q[T]$ is the *Hilbert polynomial* of $M$.

For $S_0 = k$ a field and $S = k[X_1, \ldots, X_d]$ with the standard grading, the lengths are the
dimensions $\dim_k M_n$. The case needed for local rings is $S = \bigoplus_n I^n/I^{n+1}$ for an
ideal of definition $I$ of a Noetherian local ring $R$, with $S_0 = R/I$.

## Proof sketch

Stacks proves the statement with $[M_n]$ in $K'_0(S_0)$ for any Noetherian graded ring generated
in degree $1$, and length is an additive function $K'_0(S_0) \to \mathbb Z$ when $S_0$ is Artinian
local. Induct on the number of degree-one generators $x$ of $S$: reduce to $x$ a nonzerodivisor
on $M$ by splitting off the $x$-power torsion, then the exact sequence
$0 \to M_{n-1} \xrightarrow{x} M_n \to (M/xM)_n \to 0$ shows that the first difference of the
Hilbert function is that of a module over $S/xS$, and a function whose first difference is a
numerical polynomial is one itself.

## Expansion

- Define a graded ring: a ring $S$ with a direct sum decomposition $S=\bigoplus_{d\ge0}S_d$ of its additive group such that $S_dS_e\subseteq S_{d+e}$ (The Stacks Project, Section 10.56, tag 00JL).
- Define a graded module over a graded ring $S$: an $S$-module $M$ with a direct sum decomposition $M=\bigoplus_{n\in\mathbb Z}M_n$ of its additive group such that $S_dM_e\subseteq M_{d+e}$ (The Stacks Project, Section 10.56, tag 00JL).

## Depends on

- [Length of a module](module-length.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Artinian ring](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)

## Proof depends on

None.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.58 (Noetherian graded rings), Definition 10.58.3, Lemmas 10.58.4,
  10.58.5 and 10.58.6, Proposition 10.58.7 and Example 10.58.9, <https://stacks.math.columbia.edu/tag/00JV>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.55 (K-groups), Lemma 10.55.1, <https://stacks.math.columbia.edu/tag/00JC>.
- C. Huneke, *Commutative Algebra III*, lecture notes taken by A. Banerjee, A. De Stefani and B. Stone, University of Kansas, 2011, Chapter 1 (Hilbert Functions and Multiplicities), Section 1 (Hilbert Functions), Proposition 2 and Corollary 4 (for non-negatively graded $M$), <https://home.adelphi.edu/~bstone/commalg-notes/commalg-3/algebra-notes-iii.pdf>.
