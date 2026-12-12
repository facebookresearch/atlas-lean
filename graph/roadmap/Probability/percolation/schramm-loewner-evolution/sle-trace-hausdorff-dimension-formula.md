# Hausdorff dimension of the chordal SLE trace

Let $\kappa>0$ and let $\gamma$ be the trace of chordal $\mathrm{SLE}_\kappa$ from $0$ to $\infty$ in the upper half-plane. Then almost surely

$$\dim_{\mathrm H}\bigl(\gamma([0,\infty))\bigr)=\min\{1+\kappa/8,2\}.$$

The set being measured is the trace, not the filled Loewner hull or its outer frontier.

## Depends on

- [Existence of the chordal SLE trace](rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [SLE phase transitions at four and eight](sle-phase-transitions-at-four-and-eight.md)
- [One-point hitting estimate for chordal SLE](sle-one-point-hitting-estimate.md)
- [SLE dimension lower bound from the occupation measures](sle-occupation-measure-dimension-lower-bound.md)
- [Zero–one law for the dimension of the SLE trace](sle-trace-dimension-zero-one-law.md)

## Proof sketch

For $\kappa\ge8$, the trace fills the half-plane and has dimension two. If $0<\kappa<8$, put $s=1-\kappa/8$. On a fixed interior compact square, a grid at radius $\varepsilon$ uses $O(\varepsilon^{-2})$ disks. By the one-point bound the expected number of disks met by the trace is $O(\varepsilon^{s-2})$. For each $a>2-s$, the expected cost of that cover in dimension $a$ is therefore $O(\varepsilon^{a+s-2})$, summable along dyadic scales. The cost tends to zero almost surely. A countable cover by such interior squares and the bound of one for the part on the real axis give the almost-sure upper bound. This is also a consequence of the Rohde–Schramm covering estimate.

The occupation-measure lower bound gives $\dim_{\mathrm H}\gamma([0,\infty))\ge 2-s$ with positive probability. Combine it with the upper bound and apply the zero–one law to the equality event. The case $\kappa=8$ is in the space-filling regime, not obtained by substituting $s=0$ into the subcritical proof.

## Sources

- V. Beffara, [*The dimension of the SLE curves*](https://doi.org/10.1214/07-AOP364), Ann. Probab. 36 (2008), 1421–1452, main theorem and §§1–3; [arXiv:math/0211322v3](https://arxiv.org/abs/math/0211322v3).
- S. Rohde and O. Schramm, [*Basic properties of SLE*](https://doi.org/10.4007/annals.2005.161.883), Ann. of Math. (2) 161 (2005), 883–924, §8.1, Theorem 8.1 (expected covering count on interior sets).
