# Montgomery's two-thirds simple-zeros lower bound under RH

Assuming the Riemann hypothesis, at least two thirds of the nontrivial zeros of the Riemann zeta function are simple.

Assume the Riemann hypothesis, and let $N(T)$ and $N_0^*(T)$ denote respectively the total number of nontrivial zeros of $\zeta(s)$ (counted with multiplicity) and the number of simple zeros of $\zeta(s)$ with $0 < \gamma \le T$. Then

$$
\liminf_{T \to \infty} \frac{N_0^*(T)}{N(T)} \ge \frac{2}{3},
$$

that is, for every $\varepsilon > 0$ there exists $T_0(\varepsilon) \ge 2$ such that $N_0^*(T) \ge \bigl(\tfrac{2}{3} - \varepsilon\bigr) N(T)$ for all $T \ge T_0(\varepsilon)$.

## Proof sketch

Under RH every nontrivial zero lies on the critical line, so $N_0(T) = N(T)$. Let $m_\rho \ge 1$ be the multiplicity of each distinct zero $\rho = \tfrac{1}{2} + i\gamma$. Applying the rescaled Fejér test function $r_\lambda(u) = \bigl(\frac{\sin(\pi\lambda u)}{\pi\lambda u}\bigr)^2$ with $\lambda \in (0, 1)$ in Montgomery's pair-correlation theorem yields

$$
\limsup_{T \to \infty} \frac{1}{N(T)} \sum_{\substack{\text{distinct } \rho \\ 0 < \gamma \le T}} m_\rho^2 \le \frac{1}{\lambda} + \frac{\lambda}{3},
$$

and letting $\lambda \uparrow 1$ gives $\limsup_{T \to \infty} \frac{1}{N(T)} \sum_{\text{distinct } \rho} m_\rho^2 \le \frac{4}{3}$. Since the elementary integer inequality $\mathbf{1}_{m = 1} \ge 2m - m^2$ holds for every $m \in \mathbb{Z}_{\ge 1}$ (with equality for $m \in \{1, 2\}$ and strict inequality for $m \ge 3$), summing over distinct zeros up to height $T$ yields

$$
N_0^*(T) \ge \sum_{\substack{\text{distinct } \rho \\ 0 < \gamma \le T}} (2m_\rho - m_\rho^2) = 2 N(T) - \sum_{\substack{\text{distinct } \rho \\ 0 < \gamma \le T}} m_\rho^2 \ge \left(\frac{2}{3} - o(1)\right) N(T).
$$

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](../explicit-formulas-and-zero-distribution/critical-line-zero-count.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](../explicit-formulas-and-zero-distribution/critical-line-zero-count.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](montgomery-pair-correlation-theorem.md)
- [Fejér test-function evaluation for Montgomery's two-thirds simple-zeros bound](../pair-correlation-capstone/fejer-test-function-two-thirds-calculation.md)
- [Riemann–von Mangoldt formula for $N(T)$](../explicit-formulas-and-zero-distribution/riemann-von-mangoldt-formula.md)

## Sources

- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Corollary 1 equation (6) and Corollary 2 equation (7), p. 182.
