# Bounds on generating degrees for matrix semi-invariants

Let $K$ be a field of characteristic zero, and let $n,m\ge1$ be integers. On $m$ matrices of size $n\times n$ over $K$, the left–right action of $(A,B)\in\mathrm{SL}_n(K)\times\mathrm{SL}_n(K)$ replaces each $X_i$ by $AX_iB^{-1}$. Write $R(n,m)$ for the invariant subring of the polynomial ring in all $mn^2$ matrix entries, graded by total degree.

Let $\beta(n,m)$ denote the least nonnegative integer $b$ for which the homogeneous invariants of degrees at most $b$ generate $R(n,m)$ as a $K$-algebra. Derksen–Makam give both bounds

$$
\beta(n,m)\le m n^4,\qquad \beta(n,m)\le n^6.
$$

The second bound does not depend on the number of matrices. Neither bound is claimed to be the least possible for a given pair $(n,m)$.

## Depends on

- [Finitely generated algebra](../../../algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md) specifies generation as an algebra rather than finite generation as a module.
- [Block determinants detecting the null cone of the left–right action](block-determinants-and-the-null-cone.md) gives the degree bound on equations for the null cone used in the proof when $n\ge2$.
- Derksen–Makam, Definition 1.1 (p. 1), uses the ordinary degree of invariant polynomials.

## Proof depends on

- For $n\ge2$, Corollary 3.3 (p. 7) uses the degree-$n(n-1)$ null-cone equations and the homogeneous form of [Noether normalization for nonzero finite-type commutative algebras over a field](../../../integral-extensions/noether-normalization.md) to choose a system of parameters all of that degree.
- For $n\ge2$, Proposition 3.2 bounds $\beta(n,m)$ by $\max\{r(D-1),D\}$ for the parameters of degree $D=n(n-1)$, with $r=\dim R(n,m)\le mn^2$ by [Krull dimension equals transcendence degree](../../../local-rings/units-residues-dimension-and-depth-of-local-ring/ring-krull-dim-eq-to-enat-trdeg-of-finit.md) applied to the finite-type domain $R(n,m)\subseteq K[V]$; for $n=1$ the action is trivial and $\beta(1,m)=1$ (proof of Theorem 1.2, v1, pp. 7–8).
- Weyl’s polarization theorem, as recalled immediately before Corollary 1.3 (p. 2), transfers the bound for $n^2$ matrices to an upper bound independent of $m$.

## Expansion

State Theorem 1.2 and Corollary 1.3 for the least degree bound that generates the whole invariant algebra, separately from degree bounds that detect the null cone.

## Sources

- Harm Derksen and Visu Makam, [*Polynomial degree bounds for matrix semi-invariants*](https://doi.org/10.1016/j.aim.2017.01.018), *Adv. Math.* **310** (2017), 44–63. Locators refer to [arXiv:1512.03393v1](https://arxiv.org/pdf/1512.03393v1): §1.1 and Definition 1.1, p. 1; Theorem 1.2 and Corollary 1.3, p. 2; Proposition 3.2, Corollary 3.3 and proof of Theorem 1.2, §3, pp. 7–8.
