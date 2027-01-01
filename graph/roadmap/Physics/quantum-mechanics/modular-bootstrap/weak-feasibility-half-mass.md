# Negative Cardy mass at a weakly feasible threshold

**Lemma (Claude, §2.4, equations (2.15)–(2.16) and the argument after Figure 1).** Fix $c\ge40$ and let $V$ be its Cardy weight. Let $g:[0,\infty)\to\mathbb R$ be nonzero, continuous, and integrable, with $\widehat g=-g$ for the planar radial transform and finite Cardy mass $M[g]=\int_0^\infty |g(t)|V(t)\,dt$. Let $T\in\mathbb R$, and suppose that $g(t)\ge0$ for all $t\ge0$ with $t\ge T$, and that its vacuum action $g_{\mathrm{vac}}=-2\pi\int_0^\infty g(t)V(t)\,dt$ is nonnegative. Then $T>0$ and

$$
\int_0^T \max(-g(t),0)V(t)\,dt\ge\frac12 M[g].
$$

**Proof.** The weight is strictly positive for $t>0$ by (2.13). If $T\le0$, then $g$ is nonnegative throughout its domain. Continuity and nonvanishing make the integral of $gV$ strictly positive, contradicting $g_{\mathrm{vac}}\ge0$. For $T>0$, write $g_+(t)=\max(g(t),0)$ and $g_-(t)=\max(-g(t),0)$. The vacuum inequality says that the weighted integral of $g_-$ is at least that of $g_+$. These integrals sum to $M[g]$, and $g_-$ vanishes on $[T,\infty)$, giving the stated bound.

## Depends on

- [Planar radial Fourier transform in the shifted-dimension variable](radial-j0-transform.md)
- [The Cardy weight and its transforms](cardy-weight-laplace-transforms.md) and the [Cardy vacuum action](cardy-vacuum-action.md)

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [§2.4, equations (2.13), (2.15)–(2.16), p. 11](https://hexagonmath.org/pdf/2611.00174v1#page=11), and [the zero-threshold argument after Figure 1, p. 12](https://hexagonmath.org/pdf/2611.00174v1#page=12).
