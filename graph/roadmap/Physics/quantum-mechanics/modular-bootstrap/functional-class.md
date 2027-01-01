# Odd radial functionals, vacuum feasibility, and last sign threshold

For fixed $c\ge40$ let $\overline{\mathcal A}$ consist of real continuous $g:[0,\infty)\to\mathbb R$ with $\int_0^\infty|g|\,dt<\infty$, $\widehat g=-g$ on $[0,\infty)$ for the [radial transform](radial-j0-transform.md), and finite [Cardy-weighted mass](cardy-mass.md) $M[g]$. No differentiability, analytic continuation, or prescribed decay rate is an additional membership hypothesis.

For $0<\alpha\le a$, define the value below the threshold by

$$
 g(-\alpha)=-2\pi\int_0^\infty g(t)K_\alpha(t)\,dt.
$$

The formula agrees at $\alpha=0$ with the value given by $\widehat g(0)=-g(0)$. The integrals are absolutely convergent. Then $g_{\mathrm{vac}}=g(-a)-2g(1-a)+g(2-a)=-\int_0^\infty g(t)\rho_C(t)\,dt$. Feasibility at a real threshold $T$ means $g(t)\ge0$ on the allowed tail $t\ge T$ and $g_{\mathrm{vac}}>0$; weak feasibility retains the tail condition and only asks $g_{\mathrm{vac}}\ge0$. Without a named threshold, either word means the respective condition holds at some $T$. The last sign threshold is $t_1(g)=\inf\{T:g\ge0\text{ on }[T,\infty)\}$, with the sign condition applied where $g$ is defined. For a nonzero weakly feasible function this is a finite, nonnegative threshold, reached by continuity. The strict positive vacuum condition is essential for certification; zero vacuum action is not interchangeable with it.

## Depends on

- [Planar radial transform](radial-j0-transform.md)
- [Cardy kernel](cardy-kernel.md)
- [Cardy weight](cardy-weight-2.md)
- [Cardy density](cardy-density.md)
- [Cardy-weighted mass](cardy-mass.md)
- [Vacuum action](cardy-vacuum-action.md)

## Proof depends on

- [Negative Cardy mass at a weakly feasible threshold](weak-feasibility-half-mass.md)
- [Compactly supported temperature distributions give odd radial functionals](finite-order-crossing-functionals.md)

## Expansion

The [Cardy half-mass lemma](weak-feasibility-half-mass.md) excludes nonpositive thresholds for nonzero weakly feasible functionals and gives the half-mass bound at $T=t_1(g)$. The [finite-order inclusion lemma](finite-order-crossing-functionals.md) covers compactly supported temperature distributions, including every finite odd Laguerre combination. It remains to compare $K_\alpha$ with the Cardy weight $V$ uniformly through $\alpha=a$, and to use that comparison to prove absolute convergence and continuity of the below-threshold extension for general $g\in\overline{\mathcal A}$, including agreement with $g(0)$.

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [Definition 2.3 and (2.5), p. 9](https://hexagonmath.org/pdf/2611.00174v1#page=9).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [(2.14)–(2.16), p. 11](https://hexagonmath.org/pdf/2611.00174v1#page=11).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [Definition 2.5, pp. 13–14](https://hexagonmath.org/pdf/2611.00174v1#page=13).
- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [below-threshold extension and Lemma 2.6, p. 14](https://hexagonmath.org/pdf/2611.00174v1#page=14).
