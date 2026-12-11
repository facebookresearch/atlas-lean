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

## Proof sketch

Since $L_\infty(\mathbb{Q}(m), s) = \Gamma_{\mathbb{R}}(s + m)$ has poles precisely at $s + m \in \{0, -2, -4, \dots\}$ and $L_\infty(\mathbb{Q}(m)^\vee, 1 - s) = \Gamma_{\mathbb{R}}(1 - s - m)$ has poles precisely at $1 - s - m \in \{0, -2, -4, \dots\}$, neither factor has a pole at $s = 0$ if and only if $m \notin 2\mathbb{Z}_{\le 0}$ and $m \notin 2\mathbb{Z}_{\ge 0} + 1$, which leaves exactly positive even and negative odd integers. Computing $I^+$ in the canonical rational bases $(2\pi i)^m$ of $H_B(\mathbb{Q}(m))$ and $1$ of $H_{\mathrm{dR}}(\mathbb{Q}(m))$ yields $c^+(\mathbb{Q}(2k)) \sim (2\pi i)^{2k}$ and $c^+(\mathbb{Q}(1-2k)) \sim 1$ (empty determinant on the zero space). Combining with Euler's formula at $m = 2k$ and the Bernoulli formula at $m = 1 - 2k$ verifies Deligne's conjecture for all critical twists.

## Depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)
- [Exact critical values of the Riemann zeta function at negative odd integers](critical-values-of-riemann-zeta-at-negative-odd-integers.md)
- [Euler's even zeta formula and Deligne's period prediction](euler-even-zeta-values-and-deligne-period.md)

## Proof depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods of a pure motive](../deligne-and-beilinson-conjectures/deligne-periods-of-a-motive.md)
- [Exact critical values of the Riemann zeta function at negative odd integers](critical-values-of-riemann-zeta-at-negative-odd-integers.md)
- [Euler's even zeta formula and Deligne's period prediction](euler-even-zeta-values-and-deligne-period.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §6.1, pp. 338–339, <https://doi.org/10.1090/pspum/033.2/546622>.
