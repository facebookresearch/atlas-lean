# Hypercontractivity of the $p$-biased noise operator from 2 to 4

For every $0 < p < 1$ there is a constant $\delta = \delta_p > 0$ such that every $f : \mathcal{P}([n]) \to \mathbb{R}$ satisfies, with the [norms under the $p$-biased measure](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-qnorm.md) and the [$p$-biased noise operator](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-noise-op.md) $T_\delta$ (in the [kernel form](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-kop.md), $T_\delta[f](x)$ is the expectation of $f(y)$, where each coordinate of $y$ independently equals that of $x$ with probability $\delta$ and is otherwise redrawn from $\mu_p$),

$$\|T_\delta[f]\|_4 \le \|f\|_2.$$

Consequently every $g : \mathcal{P}([n]) \to \mathbb{R}$ of [degree at most $k$](p-biased-low-degree-truncation-degree-and-linearity.md) satisfies $\|g\|_4 \le \delta^{-k} \|g\|_2$.

More generally, both inequalities hold on a product of two-point spaces in which coordinate $i$ has its own bias $p_i \in (0, 1)$: the norms are taken under the product measure, $T_\delta$ redraws each coordinate from its own measure, the Walsh products are the corresponding biased ones, and $\delta$ is the smallest of any admissible constants $\delta_{p_i}$, those for which the first inequality holds for $p_i$. In particular they hold on $\mu^l_p \times \mu^m_{1/2}$ with $\delta = \min\{\delta_p, \delta_{1/2}\}$ for any admissible $\delta_p$ and $\delta_{1/2}$.

## Remarks

The source's claims beyond the statement above. Kindler writes: "The best $\delta$ for which the theorem holds was, in fact, found recently by K. Oleszkiewicz [Ole02] to be $\delta_p = (1 + p^{-1/2}(1 - p)^{-1/2})^{-1/2}$, which is of order $p^{1/4}$ for small values of $p$." (Chapter 13), where [Ole02] is K. Oleszkiewicz, "On a nonsymmetric version of the Khinchine–Kahane inequality", in *Stochastic Inequalities and Applications*, Progress in Probability 56, Birkhäuser, 2003, 157–168; see also [the failure of uniform hypercontractivity for small $p$](../../../../Combinatorics/boolean-functions/global-hypercontractivity-and-sharp-thresholds/failure-of-hypercontractivity-small-p.md). The uniform case $p = \tfrac12$ is covered by the [Bonami–Beckner hypercontractivity theorem](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md), which Kindler quotes as Theorem 13.12.

## Depends on

- [Low-degree truncation, degree and linearity under the $p$-biased measure](p-biased-low-degree-truncation-degree-and-linearity.md)
- [$p$-biased noise operator on the Fourier side](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-noise-op.md)
- [$L^q$ norm under the $p$-biased measure](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-qnorm.md)

## Proof depends on

- [$p$-biased hypercontractivity on $\{0, 1\}^n$](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/pbiased-tensorize/ptn-hypercontractivity-fin.md): its $(4/3, 2)$ case, by duality.

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Part III, <https://www.cs.huji.ac.il/w~gkindler/Homepage%20of%20Guy%20Kindler_files/thesis%20homepage.pdf>: Theorem 13.13, proved in Chapter 18 from the two-point case ("As is shown in [Bec75], it is enough to prove the statement for the two-point space"), and Corollary 13.14; for products of two-point spaces with different biases, the footnote to Section 16.2: "As is shown in [Bec75], this theorem can be applied to a product of two-point spaces, even if each is equipped with a different measure." [Bec75] is W. Beckner, "Inequalities in Fourier analysis", *Annals of Mathematics* 102 (1975), 159–182.
