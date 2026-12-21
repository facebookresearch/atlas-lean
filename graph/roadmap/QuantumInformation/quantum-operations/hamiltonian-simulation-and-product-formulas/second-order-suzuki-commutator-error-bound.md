# Second-order Suzuki commutator error bound

For a finite sum of Hermitian matrices $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$, the second-order symmetric Suzuki formula $S_2(t)$ cancels all $O(t^2)$ commutator errors and satisfies $\|S_2(t) - e^{-itH}\| \le \alpha_{\mathrm{comm}}^{(2)}\, |t|^3$, yielding $r = O\bigl((\alpha_{\mathrm{comm}}^{(2)})^{1/2} |t|^{3/2} / \varepsilon^{1/2}\bigr)$ steps for accuracy $\varepsilon$.

Let $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$ ($\Gamma \ge 1$) be a finite sum of Hermitian matrices on a finite-dimensional complex Hilbert space, and let $t \ge 0$. Define the second-order nested-commutator constant

$$
\alpha_{\mathrm{comm}}^{(2)} = \frac{1}{12} \sum_{\gamma_1 = 1}^{\Gamma} \left\| \left[ \sum_{\gamma_3 = \gamma_1 + 1}^{\Gamma} H_{\gamma_3},\; \left[ \sum_{\gamma_2 = \gamma_1 + 1}^{\Gamma} H_{\gamma_2},\; H_{\gamma_1} \right] \right] \right\| + \frac{1}{24} \sum_{\gamma_1 = 1}^{\Gamma} \left\| \left[ H_{\gamma_1},\; \left[ H_{\gamma_1},\; \sum_{\gamma_2 = \gamma_1 + 1}^{\Gamma} H_{\gamma_2} \right] \right] \right\|.
$$

Then the second-order Suzuki formula $S_2(t)$ satisfies

$$
\bigl\|S_2(t) - e^{-itH}\bigr\| \le \alpha_{\mathrm{comm}}^{(2)}\,|t|^3,
$$

and for every integer $r \ge 1$,

$$
\bigl\|S_2(t/r)^r - e^{-itH}\bigr\| \le \frac{\alpha_{\mathrm{comm}}^{(2)}\,|t|^3}{r^2}.
$$

For two summands $H = A + B$ (with $S_2(t) = e^{-i(t/2)A} e^{-itB} e^{-i(t/2)A}$), this specializes to $\|S_2(t) - e^{-it(A+B)}\| \le \bigl(\frac{1}{12}\|[B, [B, A]]\| + \frac{1}{24}\|[A, [A, B]]\|\bigr) |t|^3$. For $\varepsilon > 0$, choosing $r = \bigl\lceil |t|^{3/2} \sqrt{\alpha_{\mathrm{comm}}^{(2)} / \varepsilon} \bigr\rceil$ (or $r = 1$ when $\alpha_{\mathrm{comm}}^{(2)} t = 0$) achieves spectral-norm accuracy $\varepsilon$.

## Proof sketch

Apply the variation-of-parameters identity to $S_2(t) = \prod_{\gamma=\Gamma}^{1}{}^{\leftarrow} e^{-i(t/2)H_\gamma} \prod_{\gamma=1}^{\Gamma}{}^{\leftarrow} e^{-i(t/2)H_\gamma}$. Differentiating $S_2(s)$ and expanding the adjoint conjugations to second order in $s$ via the double-integral Hadamard remainder cancels both the $O(1)$ and $O(s)$ terms by left–right symmetry of $S_2(s)$, leaving unitary-conjugated nested commutators of the two forms above integrated against weights summing to $\frac{1}{12}$ and $\frac{1}{24}$ times $s^2$. Integrating $s^2$ from $0$ to $|t|$ yields the $|t|^3$ bound; $r$-step unitarity divides by $r^2$.

## Depends on

- [Higher-order Suzuki fractal product formulas](suzuki-fractal-product-formulas.md)

## Proof depends on

- [Variation-of-parameters representation for product-formula error](bch-integral-representation-and-trotter-error-variation-of-parameters.md)
- [First-order Lie–Trotter multi-term commutator error bound](first-order-trotter-commutator-error-bound.md)
- [Telescoping estimate for differences of powers in a normed ring](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-pow-sub-pow-le.md)

## Sources

- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Proposition 10. <https://doi.org/10.1103/PhysRevX.11.011020>
