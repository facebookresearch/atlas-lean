# Uniform summability of adelic translates on compact sets

Let $K$ be a number field with ring of integers $\mathcal O_K$ and adele ring
$\mathbb A=K_\infty\times\mathbb A_f$, where $K_\infty$ is the product of the archimedean
completions and $\mathbb A_f$ the finite adeles. Let $f$ be a finite sum of functions
$x\mapsto g(x_\infty)h(x_f)$ with $g$ a complex Schwartz function on $K_\infty$ and
$h$ a locally constant complex function of compact support on $\mathbb A_f$.

The archimedean estimate is as follows. For any nonzero fractional ideal $J$ let
$\Lambda$ be its image in $K_\infty$ under the mixed embedding (one embedding per complex
place). For every Schwartz function $g:K_\infty\to\mathbb C$ and every compact set
$B\subseteq K_\infty$, the sum $\sum_{u\in\Lambda}|g(t+u)|$ converges uniformly for $t\in B$.

For each compact set $C\subseteq\mathbb A$ there is a nonzero fractional ideal
$I$ of $\mathcal O_K$ such that $f(x+k)=0$ for every $x\in C$ and every $k\in K\setminus I$,
where $K$ is embedded diagonally. The ideal can be chosen using just the compact supports
$\operatorname{supp}(h)\subseteq\mathbb A_f$ of the finite-adele factors and the projection of $C$ to
$\mathbb A_f$. The sum

$$
\sum_{k\in K}|f(x+k)|
$$

converges uniformly for $x\in C$, with partial sums indexed by the finite subsets of $K$.

## Expansion

- A summable majorant for $|g(t+u)|$ indexed by $u\in\Lambda$, uniform in $t\in B$.
- A common fractional ideal for all contributing shifts, uniform in $x\in C$ and over the finite family of tensors.

## Depends on

- [The ideal lattice under the trace pairing](../../number-fields-embeddings/coe-dual-submodule-flip-trace-form-ideal.md), for the mixed embedding of a nonzero fractional ideal, not the duality assertion.
- [Schwartz functions](../../../../Analysis/distributions/tempered-distributions/definitions-and-examples/schwartz-space.md), in the real coordinates of the mixed space.
- [Schwartz–Bruhat functions on the adeles](../adeles-and-ideles/schwartz-bruhat.md), allowing joint Schwartz functions at infinity.
- [Pure tensors](../adeles-and-ideles/pure-tensor-set.md), for the compactly supported factors on the finite adeles.

## Proof depends on

- [Polynomial decay of Schwartz maps and their derivatives](../../../../Analysis/distributions/schwartz-space/polynomial-decay-of-schwartz-maps-and-their-derivatives.md), for $\|z\|^k|g(z)|\le C_k$ on $K_\infty$ with $k>\operatorname{rank}_{\mathbb Z}\Lambda$.
- [Summability above the rank of a discrete subgroup](../../../../Analysis/sequences-and-series/convergence/convergence-tests/summable-inverse-powers-on-a-lattice/summability-above-the-rank-of-a-discrete-subgrou.md)
- [A common denominator for a compact set of finite adeles](../../../../RingTheory/dedekind-domains/exists-ne-zero-forall-mul-apply-mem-adic.md)
- [The Weierstrass bound for an indexed family](../../../../Analysis/sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md)

## Sources

The uniform convergence estimates and the common fractional ideal bound for joint
Schwartz functions at infinity are **derived here**. No factorization of $g$ over the
infinite places is assumed.

- ATLAS, [pure tensors](../adeles-and-ideles/pure-tensor-set.md), for the definition of the test functions.
- Mathlib, `NumberField.mixedEmbedding.idealLattice` in `Mathlib/NumberTheory/NumberField/CanonicalEmbedding/Basic.lean`, for the definition of $\Lambda$.
- The [adelic Poisson formula](adelic-poisson-summation.md) uses the narrower convention of products over individual places and their finite linear combinations. Its locator for convergence in that setting is B. Poonen, *Tate's thesis*, MIT 18.786, Spring 2015, PDF of 2025-10-11, Lemma 5.6, p. 29 (not read; unverified).
