# SLE dimension lower bound from the occupation measures

Fix $0<\kappa<8$, write $s=1-\kappa/8$, and let $\Gamma$ be the full chordal $\mathrm{SLE}_\kappa$ trace from $0$ to $\infty$ in $\mathbb H$. Then

$$\mathbb P\big(\dim_{\mathrm H}\Gamma\ge 2-s\big)>0.$$

This step gives positive probability, not probability one. The upgrade does not come from the second-moment estimate alone.

## Depends on

- [Existence of the chordal SLE trace](rohde-schramm-existence-of-sle-trace.md)

## Proof depends on

- [One-point hitting estimate for chordal SLE](sle-one-point-hitting-estimate.md)
- [Two-point hitting bound for chordal SLE](sle-two-point-hitting-bound.md)
- [Paley–Zygmund inequality](../../concentration-inequalities/paley-zygmund.md)

## Proof sketch

Apply the lower-bound half of Beffara's Proposition 1 on a closed square $K$ contained in $\mathbb H$, small enough to lie within the two-point estimate's interior regime, and rescale the square in the proposition if necessary. The nested sets are the intersections of $K$ with the $\varepsilon$-neighborhoods of $\Gamma$, and the limiting set is $K\cap\Gamma$, since the full trace is closed. Use the measures with density $\varepsilon^{-s}$ on those neighborhoods relative to planar area on $K$. The one-point estimate bounds their expected masses above and away from zero. The two-point bound gives a uniform bound on their second moments and, for $0<a<2-s$, on their expected $a$-energies: the energy integral is bounded by a constant times $\int_{K^2}|z-w|^{-a-s}\,dz\,dw$, finite in dimension two.

Paley–Zygmund gives a probability bounded away from zero of keeping a fixed positive mass. For each $a$, Markov's inequality allows an energy cutoff losing at most half that probability. Along a deterministic sequence of decreasing radii, the simultaneous mass and energy bounds therefore occur infinitely often on an event of positive probability bounded below independently of $a$. An energy cutoff also bounds the total mass, since $I_a(\mu)\ge \operatorname{diam}(K)^{-a}\mu(K)^2$. Weak compactness on $K$ and lower semicontinuity of the energy give a nonzero measure on $K\cap\Gamma$ with finite $a$-energy there, so its support has dimension at least $a$ by the energy form of Frostman's lemma. Apply continuity of probability to the decreasing dimension events along $a\uparrow2-s$; there is no assertion of finite energy at $a=2-s$.

## Sources

- V. Beffara, [*The dimension of the SLE curves*](https://doi.org/10.1214/07-AOP364), Ann. Probab. 36 (2008), 1421–1452, §1, Proposition 1(2), and §4 for the occupation measures; [arXiv:math/0211322v3](https://arxiv.org/abs/math/0211322v3).
- V. Beffara, [*Hausdorff dimensions for SLE6*](https://arxiv.org/abs/math/0204208v3), Ann. Probab. 32 (2004), 2606–2629, first- and second-moment method in §1.
