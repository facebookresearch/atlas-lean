# First-order Lie–Trotter multi-term commutator error bound

For $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$ Hermitian, the first-order Lie–Trotter formula satisfies $\|S_1(t) - e^{-itH}\| \le \frac{t^2}{2}\alpha_{\mathrm{comm}}^{(1)}$ in terms of pairwise commutators, achieving error $\varepsilon$ in $r = O(\alpha_{\mathrm{comm}}^{(1)} t^2 / \varepsilon)$ steps.

Let $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$ ($\Gamma \ge 1$) be a finite sum of Hermitian matrices on a finite-dimensional complex Hilbert space, let $t \ge 0$, and define the first-order commutator norm

$$
\alpha_{\mathrm{comm}}^{(1)} = \sum_{\gamma_1 = 1}^{\Gamma} \left\| \left[ \sum_{\gamma_2 = \gamma_1 + 1}^{\Gamma} H_{\gamma_2},\; H_{\gamma_1} \right] \right\|.
$$

Then the first-order Lie–Trotter formula $S_1(t) = \prod_{\gamma=1}^{\Gamma}{}^{\leftarrow} e^{-it H_\gamma}$ satisfies

$$
\bigl\|S_1(t) - e^{-itH}\bigr\| \le \frac{t^2}{2}\,\alpha_{\mathrm{comm}}^{(1)},
$$

and for every integer $r \ge 1$,

$$
\bigl\|S_1(t/r)^r - e^{-itH}\bigr\| \le \frac{t^2}{2r}\,\alpha_{\mathrm{comm}}^{(1)}.
$$

In particular, for $\varepsilon > 0$, choosing $r = \bigl\lceil \frac{t^2 \alpha_{\mathrm{comm}}^{(1)}}{2\varepsilon} \bigr\rceil$ (or $r = 1$ when $\alpha_{\mathrm{comm}}^{(1)} = 0$ or $t = 0$) guarantees $\|S_1(t/r)^r - e^{-itH}\| \le \varepsilon$. When all summands commute pairwise ($[H_{\gamma_2}, H_{\gamma_1}] = 0$), $\alpha_{\mathrm{comm}}^{(1)} = 0$ and $S_1(t) = e^{-itH}$ is exact for all $t \in \mathbb{R}$.

## Proof sketch

Apply the variation-of-parameters identity to $S_1(t)$. Differentiating $S_1(s)$ and pulling each $-i H_{\gamma_1}$ to the left past $e^{-is H_\Gamma} \cdots e^{-is H_{\gamma_1 + 1}}$ using the integral Hadamard formula gives a sum over $\gamma_1$ of unitary-conjugated terms $-i \int_0^s e^{-iu \sum_{\gamma_2 > \gamma_1} H_{\gamma_2}} \bigl[\sum_{\gamma_2 > \gamma_1} H_{\gamma_2}, H_{\gamma_1}\bigr] e^{iu \sum_{\gamma_2 > \gamma_1} H_{\gamma_2}}\,du$ (or telescoping one factor at a time). Taking operator norms yields $\|S_1'(s) + i H S_1(s)\| \le |s|\,\alpha_{\mathrm{comm}}^{(1)}$, and integrating over $s \in [0, |t|]$ gives $\frac{t^2}{2}\alpha_{\mathrm{comm}}^{(1)}$; $r$-step subadditivity divides the bound by $r$. For $\Gamma = 2$, $\alpha_{\mathrm{comm}}^{(1)} = \|[H_2, H_1]\|$, recovering the two-term Lie–Trotter bound.

## Depends on

- [Higher-order Suzuki fractal product formulas](suzuki-fractal-product-formulas.md)

## Proof depends on

- [Variation-of-parameters representation for product-formula error](bch-integral-representation-and-trotter-error-variation-of-parameters.md)
- [A Lie–Trotter step is exact for commuting matrices](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/lie-trotter-error-bounds/trotter-step-of-commute.md)
- [Telescoping estimate for differences of powers in a normed ring](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md)

## Sources

- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Proposition 9. <https://doi.org/10.1103/PhysRevX.11.011020>
