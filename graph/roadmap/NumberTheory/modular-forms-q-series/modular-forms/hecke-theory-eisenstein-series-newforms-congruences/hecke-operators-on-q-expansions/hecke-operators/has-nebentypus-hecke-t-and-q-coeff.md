# The Hecke operator `T_p` on cusp forms with character

Let `N ≥ 1`, let `ε` be a Dirichlet
character modulo `N`, let `p` be a prime not dividing `N`, and let `g = ∑ aₙ qⁿ` be a cusp form of
weight `k` on `Γ₁(N)` with character `ε`, that is `g ∣[k] γ = ε(d) g` for every
`γ = (a b; c d) ∈ Γ₀(N)` (`CuspForm.HasNebentypus`). Then the cusp form `T_p g`
(`CuspForm.heckeT`) again has character `ε`, and

$$T_p g = \sum_n a_{pn} q^n + \varepsilon(p)\, p^{k-1} \sum_n a_n q^{pn},$$

that is, its `n`-th `q`-coefficient is `a_{pn} + ε(p) p^{k-1} a_{n/p}`, the last term only when
`p ∣ n`.

On cusp forms, `T_p` is the Hecke operator `ModularForm.heckeTGamma1` on modular forms
(`CuspForm.toModularFormₗ_heckeT`), which preserves the character
(`ModularForm.HasNebentypus.heckeTGamma1`) and acts on `q`-coefficients by this formula
(`ModularForm.qCoeff_heckeTGamma1`).

## Sources

- K. Ribet and W. Stein, *Lectures on Modular Forms and Hecke Operators* (2017), §8.2.1, pp. 66–67 ($\Gamma_1(N)$ is normal in $\Gamma_0(N)$; the space $S_k(\Gamma_1(N), \varepsilon)$), and §8.2.2, p. 68 (the operator $T_p$ on $S_k(\Gamma_1(N), \varepsilon)$ and its effect on $q$-expansions); that $T_p$ preserves $S_k(\Gamma_1(N), \varepsilon)$ is used there without proof, and is derived here from the corresponding facts for modular forms.
