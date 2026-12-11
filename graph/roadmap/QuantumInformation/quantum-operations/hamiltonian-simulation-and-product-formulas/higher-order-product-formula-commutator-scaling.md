# Higher-order product-formula commutator scaling

Every $p$-th order product formula $S_p(t)$ for $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$ obeys an additive spectral-norm error bound governed solely by $(p+1)$-fold nested commutators: $\|S_p(t) - e^{-itH}\| = O\bigl(\tilde{\alpha}_{\mathrm{comm}}^{(p)} |t|^{p+1}\bigr)$, yielding Trotter step count $r = O\bigl((\tilde{\alpha}_{\mathrm{comm}}^{(p)})^{1/p} |t|^{1 + 1/p} / \varepsilon^{1/p}\bigr)$.

Let $H = \sum_{\gamma=1}^{\Gamma} H_\gamma$ ($\Gamma \ge 1$) be a finite sum of Hermitian operators on a finite-dimensional complex Hilbert space, and let $S_p(t) = \prod_{\upsilon=1}^{\Upsilon}{}^{\leftarrow} \prod_{\gamma=1}^{\Gamma}{}^{\leftarrow} e^{-i t a_{(\upsilon,\gamma)} H_{\pi_\upsilon(\gamma)}}$ be a $p$-th order product formula ($p \ge 1$, with $\Upsilon$ stages and real coefficients $a_{(\upsilon,\gamma)}$) agreeing with $e^{-itH}$ through order $t^p$. Define the $(p+1)$-fold nested-commutator norm

$$
\tilde{\alpha}_{\mathrm{comm}}^{(p)} = \sum_{\gamma_1, \dots, \gamma_{p+1} = 1}^{\Gamma} \bigl\|\bigl[H_{\gamma_{p+1}}, \bigl[H_{\gamma_p}, \dots [H_{\gamma_2}, H_{\gamma_1}] \dots \bigr]\bigr]\bigr\|.
$$

Then there exists a constant $C_p > 0$ depending only on the formula coefficients $\{a_{(\upsilon,\gamma)}\}$ (independent of $\Gamma$, the Hilbert-space dimension, and the norms $\|H_\gamma\|$) such that for all $t \in \mathbb{R}$,

$$
\bigl\|S_p(t) - e^{-itH}\bigr\| \le C_p\,\tilde{\alpha}_{\mathrm{comm}}^{(p)}\,|t|^{p+1},
$$

and for every $\varepsilon > 0$, choosing $r = \bigl\lceil (C_p \tilde{\alpha}_{\mathrm{comm}}^{(p)} |t|^{p+1} / \varepsilon)^{1/p} \bigr\rceil$ steps (or $r = 1$ when $\tilde{\alpha}_{\mathrm{comm}}^{(p)} t = 0$) achieves $\|S_p(t/r)^r - e^{-itH}\| \le \varepsilon$. For $k$-local lattice Hamiltonians on $n$ sites, $\tilde{\alpha}_{\mathrm{comm}}^{(p)} = O(n)$, giving gate complexity $O\bigl((nt)^{1+1/p}/\varepsilon^{1/p}\bigr)$.

## Expansion

- **Order-$2k$ accuracy of Suzuki's fractal formulas:** Prove by induction on $k \ge 1$ that Suzuki's $S_{2k}(t)$ satisfies the order-$2k$ condition $S_{2k}(t) = e^{-itH} + O(|t|^{2k+1})$ (Suzuki 1991, Section II).
This is an umbrella general-order theorem. A complete expansion adds pages for:

- Exponential-type and Taylor-type order conditions characterizing $p$-th order product formulas in the free Lie algebra of generators.
- Iterative application of the integral Hadamard expansion (`e^{tX} Y e^{-tX}`) with explicit multi-index remainder terms (Childs–Su–Tran–Wiebe–Zhu 2021, Theorem 5 and Appendix C) to obtain the explicit constant $C_p$ from $\sum |a_{(\upsilon,\gamma)}|$.
- Specialization to $k$-local lattice Hamiltonians, power-law decaying interactions, and electronic-structure Hamiltonians showing how $\tilde{\alpha}_{\mathrm{comm}}^{(p)}$ scales with system size $n$.

## Depends on

- [Higher-order Suzuki fractal product formulas](suzuki-fractal-product-formulas.md)
- [Variation-of-parameters representation for product-formula error](bch-integral-representation-and-trotter-error-variation-of-parameters.md)

## Proof depends on

- [First-order Lie–Trotter multi-term commutator error bound](first-order-trotter-commutator-error-bound.md)
- [Second-order Suzuki commutator error bound](second-order-suzuki-commutator-error-bound.md)

## Sources

- A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator scaling*, Phys. Rev. X 11 (2021), 011020, Theorems 5 and 6. <https://doi.org/10.1103/PhysRevX.11.011020>
