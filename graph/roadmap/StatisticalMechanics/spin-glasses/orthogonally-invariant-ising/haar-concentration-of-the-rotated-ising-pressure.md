# Haar concentration of the rotated Ising pressure

For $N\ge1$, $\lambda,h\in\mathbb R^N$ and an orthogonal matrix $U\in O(N)$ let

$$
p_N(\lambda,h,U)=\frac1N\log\Bigl(2^{-N}\sum_{s\in\{-1,1\}^N}\exp\Bigl(\tfrac12\sum_{i=1}^N\lambda_i(Us)_i^2+\sum_{i=1}^Nh_is_i\Bigr)\Bigr)
$$

be the pressure of the Ising model with the couplings $U^{\mathsf T}\operatorname{diag}(\lambda)U$ and the external field $h$, let $m_N(\lambda,h)$ be its mean when $U$ is Haar distributed on $O(N)$, and put $|\lambda|_\infty=\max_i|\lambda_i|$.

1. For all $U,U'\in O(N)$, with the Hilbert–Schmidt norm of matrices, $|p_N(\lambda,h,U)-p_N(\lambda,h,U')|\le|\lambda|_\infty\|U-U'\|_{HS}$.
2. There is a constant $c>0$, independent of $N$, $\lambda$ and $h$, such that for $N\ge3$, $\lambda\ne0$, a Haar distributed $U\in O(N)$ and every $t\ge0$,

    $$
    \mathbb P\bigl(|p_N(\lambda,h,U)-m_N(\lambda,h)|\ge t\bigr)\le2\exp\Bigl(-\frac{cNt^2}{|\lambda|_\infty^2}\Bigr).
    $$

3. On one probability space, for every $N\ge1$ let $\lambda_N,h_N$ be random vectors in $\mathbb R^N$ and $Y_N$ a real random variable such that $(\lambda_N,h_N,Y_N)$ has the law of $(\lambda_N,h_N,p_N(\lambda_N,h_N,U_N))$, with $U_N$ Haar distributed on $O(N)$ and independent of $(\lambda_N,h_N)$. If $\sup_N|\lambda_N|_\infty<\infty$ almost surely, then $Y_N-m_N(\lambda_N,h_N)\to0$ almost surely. Nothing is assumed about the joint law for different $N$ or about the fields $h_N$.

## Depends on

- [The orthogonal group is compact](../../../GroupTheory/linear-groups/orthogonal-and-unitary-groups/is-compact-orthogonal-group.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Haar concentration on the special orthogonal groups](../../../Probability/concentration-inequalities/haar-concentration-on-special-orthogonal-groups.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for part 1
- [Uniqueness of Haar measure up to a factor](../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md), for the passage from $SO(N)$ to $O(N)$
- [First Borel–Cantelli lemma for outer measures](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)

## Expansion

The statement and its proof are derived here from the concentration on the special orthogonal groups. No further steps need pages; a published account of part 2 would settle the page.

## Sources

- Z. Fan and Y. Wu, *The replica-symmetric free energy for Ising spin glasses with orthogonally invariant couplings*, Probability Theory and Related Fields 190 (2024), 1–77, arXiv:2105.02797, §1 (not read; unverified): background on Ising models with orthogonally invariant couplings. No result of this article is used.
- The statement in this form and its proof are derived here.
