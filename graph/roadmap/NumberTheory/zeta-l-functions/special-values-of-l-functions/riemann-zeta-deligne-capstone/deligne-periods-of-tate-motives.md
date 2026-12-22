# Deligne periods and criticality for Tate motives

For every integer $m \in \mathbb{Z}$, the Tate motive $\mathbb{Q}(m)$ is critical if and only if $m$ is a positive even integer or a negative odd integer, with $c^+(\mathbb{Q}(2k)) \sim (2\pi i)^{2k}$ and $c^+(\mathbb{Q}(1 - 2k)) \sim 1$, verifying Deligne's period conjecture for all critical twists of $\mathbb{Q}(0)$.

**Theorem (Deligne, 1979, §6.1 — Tate motives).** For each integer $m \in \mathbb{Z}$, let $\mathbb{Q}(m)$ be the pure Tate motive of weight $-2m$ over $\mathbb{Q}$ with $H_B(\mathbb{Q}(m)) = (2\pi i)^m\mathbb{Q}$ (on which $F_\infty$ acts by $(-1)^m$), $H_{\mathrm{dR}}(\mathbb{Q}(m)) = \mathbb{Q}$ placed in Hodge degree $(-m, -m)$, and $L(\mathbb{Q}(m), s) = \zeta(s + m)$ with archimedean factor $L_\infty(\mathbb{Q}(m), s) = \Gamma_{\mathbb{R}}(s + m)$. Then:

1. (**Criticality classification**) The motive $\mathbb{Q}(m)$ is critical at $0$ (equivalently $m$ is a critical integer for $\mathbb{Q}(0)$) if and only if

    $$
    m \in \{2, 4, 6, \dots\} \cup \{-1, -3, -5, \dots\}.
    $$

2. (**Explicit Deligne periods**) For every critical twist:

    - if $m = 2k$ ($k \ge 1$), then $H_B^+(\mathbb{Q}(2k)) = (2\pi i)^{2k}\mathbb{Q}$, $F^- H_{\mathrm{dR}}(\mathbb{Q}(2k)) = 0$, $H_B^- = 0$, so $c^+(\mathbb{Q}(2k)) \equiv (2\pi i)^{2k} \pmod{\mathbb{Q}^\times}$ and $c^-(\mathbb{Q}(2k)) \equiv 1 \pmod{\mathbb{Q}^\times}$;
    - if $m = 1 - 2k$ ($k \ge 1$), then $H_B^+(\mathbb{Q}(1 - 2k)) = 0$, $F^- H_{\mathrm{dR}}(\mathbb{Q}(1 - 2k)) = H_{\mathrm{dR}}$, $H_B^- = (2\pi i)^{1 - 2k}\mathbb{Q}$, so $c^+(\mathbb{Q}(1 - 2k)) \equiv 1 \pmod{\mathbb{Q}^\times}$ and $c^-(\mathbb{Q}(1 - 2k)) \equiv (2\pi i)^{1 - 2k} \pmod{\mathbb{Q}^\times}$.

3. (**Verification of Deligne's conjecture**) For every critical integer $m$, $L(\mathbb{Q}(m), 0)/c^+(\mathbb{Q}(m)) = \zeta(m)/c^+(\mathbb{Q}(m)) \in \mathbb{Q}^\times$.

## Depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)
- [Exact critical values of the Riemann zeta function at negative odd integers](critical-values-of-riemann-zeta-at-negative-odd-integers.md)
- [Even zeta values and Bernoulli numbers](../../riemann-zeta/zeta-even-integers-bernoulli.md)

## Proof depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)
- [Exact critical values of the Riemann zeta function at negative odd integers](critical-values-of-riemann-zeta-at-negative-odd-integers.md)
- [Even zeta values and Bernoulli numbers](../../riemann-zeta/zeta-even-integers-bernoulli.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §6.1, pp. 338–339, <https://doi.org/10.1090/pspum/033.2/546622>.
