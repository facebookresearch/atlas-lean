# The first bracket power determines the threshold of a Calabi–Yau cone

Let $n\ge 1$ be an integer and $K$ a field of characteristic $p>0$. In the polynomial ring $R=K[x_0,\ldots,x_n]$, write $\mathfrak m=(x_0,\ldots,x_n)$ for the homogeneous maximal ideal. Let $f\in R$ be homogeneous of degree $n+1$. Assume that its Jacobian ideal

$$
J=(\partial f/\partial x_0,\ldots,\partial f/\partial x_n)
$$

is $\mathfrak m$-primary. Here the generators of $J$ are the partial derivatives; $f$ is not an additional generator in the hypothesis.

For $q=p^e$ with $e\ge0$, the bracket power $\mathfrak m^{[q]}$ is $(x_0^q,\ldots,x_n^q)$. Define the **first exponent giving membership** and the **$F$-pure threshold at the origin** by

$$
\mu_f(q)=\min\{r\ge1:f^r\in\mathfrak m^{[q]}\},\qquad
\operatorname{fpt}_{\mathfrak m}(f)=\lim_{e\to\infty}\frac{\mu_f(p^e)}{p^e}.
$$

The exponent $r$ is an integer and $f^r$ is an ordinary power. In particular $\mu_f(1)=1$.

**Theorem (Bhatt–Singh, threshold clause of Theorem 4.1(3), with $h$ from (1)).** If $p\ge n-1$, set $h=p-\mu_f(p)$. Then $h$ is an integer with $0\le h\le n-1$, and

$$
\operatorname{fpt}_{\mathfrak m}(f)=\frac{\mu_f(p)}{p}=1-\frac{h}{p}.
$$

## Depends on

- The coefficient [Field](../../../../../Algebra/rings-and-fields/field.md) need not be perfect. Homogeneity here means that every monomial of $f$ with nonzero coefficient has total degree $n+1$; the first derivatives used in $J$ are formal polynomial derivatives, as in [Iterated partial derivatives of a homogeneous polynomial](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/partial-derivatives-of-homogeneous-polynomials/iterate-pderiv.md) with one differentiation.
- The origin corresponds to a [Maximal ideal of a commutative ring](../../../prime-ideals-and-radicals/maximal-ideal.md), since $R/\mathfrak m=K$. In the sense of [Primary ideals and their specified radicals](../../../../noetherian-and-artinian-rings/primary-decomposition/primary-ideal.md), $J$ must be primary with [Radical of an ideal](../../radical-of-ideal.md) equal to $\mathfrak m$.
- [Frobenius power of an ideal](../bracket-power.md) distinguishes bracket powers from ordinary powers. [Generators and iteration of Frobenius powers](../generators-and-iteration.md) records the generator rule in the $F$-finite case; here raising a sum to its $q$th power preserves addition, so the displayed variable-power generators work over every $K$ of characteristic $p$.

## Proof depends on

- If $\mu_f(p)=p$, Lemma 3.4(1) propagates $\mu_f(q)=q$ from $q=p$ through all later Frobenius powers.
- If $\mu_f(p)<p$, this positive integer is not divisible by $p$, so the degree estimate in Lemma 3.3 applied at $q=p$ gives $\mu_f(p)\ge p-n+1$.
- In this latter case, inequality (2.1.1), $p\mu_f(q)-p+1\le\mu_f(pq)\le p\mu_f(q)$, and Lemma 3.3 exclude a strict upper inequality for $q=p^e\ge n-1$ with $e\ge1$, so the ratio stays constant from $q=p$ onward when $p\ge n-1$.

## Expansion

Formalize the first exponent of membership in the bracket power, prove the ratio stabilizes from the first Frobenius step, and identify its limit with the stated threshold.

## Related results

- [The digit formula for a diagonal hypersurface’s F-pure threshold at the origin](https://github.com/facebookresearch/atlas-lean/blob/c58971a8d4e60f0512148f5659f1497fbc56320e/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/thresholds-of-diagonal-hypersurfaces/first-carry-formula-for-the-local-threshold.md) uses base-$p$ digits for a sum of pure powers; the Bhatt–Singh formula does not require a diagonal equation.
- [The F-pure threshold of a generic determinantal ideal](https://github.com/facebookresearch/atlas-lean/blob/db24c65092e1d5f4165b490cb87d14212556d382/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/frobenius-powers-and-roots-of-ideals/f-pure-thresholds-of-generic-minor-ideals/threshold-at-the-homogeneous-maximal-ideal.md) (#49500) computes a threshold for an ideal of minors rather than for a degree-$(n+1)$ hypersurface with $\mathfrak m$-primary Jacobian ideal.

## Sources

- B. Bhatt and A. K. Singh, *The F-pure threshold of a Calabi–Yau hypersurface*, *Mathematische Annalen* **362** (2015), nos. 1–2, 551–567. DOI: `10.1007/s00208-014-1129-0`; Zbl 1328.13006. Locators for [arXiv:1307.1171v2](https://arxiv.org/pdf/1307.1171v2): Definition 2.1, its graded convention, and inequality (2.1.1), p. 2; Lemmas 3.3–3.4, pp. 4–5; Theorem 4.1(1)–(3) and its proof, p. 7.
