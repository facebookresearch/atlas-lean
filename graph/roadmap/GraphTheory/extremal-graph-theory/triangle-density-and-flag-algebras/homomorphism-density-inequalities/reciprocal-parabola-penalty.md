# A penalty polynomial for the reciprocal parabola

Let $s\ge 1$, let $p(x)=\sum_\alpha c_\alpha x^\alpha$ be a real polynomial in $s$ variables, and put $M=100\deg(p)\sum_\alpha |c_\alpha|$ (take $M=0$ if $p=0$). For $x=(x_1,\ldots,x_s)$ and $y=(y_1,\ldots,y_s)$ define

$$
\bar p(x,y)=p(x)\prod_{i=1}^s x_i^6+M\sum_{i=1}^s(y_i-x_i^2).
$$

Write $U=\{1/r:r=1,2,\ldots\}$ and let $\mathcal R$ be the [closed convex hull of $(u,u^2)$ for $u\in U$](reciprocal-parabola-region.md). Then $p$ has a strictly negative value on $U^s$ if and only if $\bar p(x,y)<0$ for some choice of $(x_i,y_i)\in\mathcal R$ for every $i$.

At a negative grid point take $y_i=x_i^2$: the penalty vanishes and every $x_i^6$ is positive. For the converse, lower each $y_i$ to the lower boundary of $\mathcal R$. If any $x_i=0$, the product term vanishes and the penalty is nonnegative. At a negative point, therefore, all $x_i>0$. Minimize on the closed product of the interpolation intervals containing them. For nonconstant $p$, the derivative estimate in the cited proof rules out an interior minimizing coordinate: it would lie near the midpoint, where the gap above the parabola makes the value positive. Hence a negative minimum occurs at grid endpoints. For constant $p$, $M=0$ and the equivalence follows directly from the product term.

## Depends on

- [The region bounded by reciprocal points on the parabola](reciprocal-parabola-region.md)

## Proof depends on

- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)
- [Fermat's theorem at a local minimum](../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)

## Sources

- H. Chen, Y. Lin, J. Ma and F. Wei, “Undecidability of polynomial inequalities in tournaments”, *International Mathematics Research Notices* 2025(11), [rnaf131](https://doi.org/10.1093/imrn/rnaf131). [arXiv:2412.04972v2](https://arxiv.org/abs/2412.04972v2), Lemma 3.4.
- G. Blekherman, A. Raymond and F. Wei, “Undecidability of polynomial inequalities in weighted graph homomorphism densities”, *Forum of Mathematics, Sigma* 12 (2024), [e40](https://doi.org/10.1017/fms.2024.19). [arXiv:2207.12378v1](https://arxiv.org/abs/2207.12378v1), Lemma 2.22 and its proof in Appendix A.
