# Galois conjugates of Hecke eigenforms on Γ₁(N)

Assume, as a hypothesis, that the modular forms of weight $k$ on $\Gamma_1(N)$ have an [integral structure](../../../../../modular-forms-q-series/modular-forms/fourier-expansions-of-modular-forms/has-integral-structure-gamma1.md): they, and likewise the [cusp forms](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $k$ on [$\Gamma_1(N)$](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md), are spanned over $\mathbb{C}$ by forms all of whose $\Gamma_0(N)$-translates have integral $q$-expansions.

Let $\sigma : \mathbb{C} \to \mathbb{C}$ be a ring homomorphism (for instance an automorphism of the field $\mathbb{C}$), let $\varepsilon$ be a Dirichlet character modulo $N$, and let $f = \sum_n a_n q^n$ be a modular form of weight $k$ on $\Gamma_1(N)$ of [type $(k, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md) that is an eigenform of the Hecke operators $T_p$, $p \nmid N$, with eigenvalues $a(p)$, in the form of its $q$-coefficients: $a_{pn} + \varepsilon(p)\,p^{k-1} a_{n/p} = a(p)\,a_n$ for every prime $p \nmid N$ and every $n$, where $a_{n/p} = 0$ when $p \nmid n$. Then there is a modular form $\sigma(f) = \sum_n \sigma(a_n) q^n$ of weight $k$ on $\Gamma_1(N)$ such that:

1. $\sigma(f)$ has type $(k, \sigma \circ \varepsilon)$;
2. $\sigma(f)$ is an eigenform of the $T_p$, $p \nmid N$, with eigenvalues $\sigma(a(p))$, in the same form;
3. $\sigma(f) \ne 0$ if $f \ne 0$, and $\sigma(f)$ is a cusp form if $f$ is.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): Proposition 2.7, (2.7.4), and its proof, p. 512. The source deduces (2.7.4) from the integral structure (2.7.1)–(2.7.2), which it proves from (2.6.1) and Remarque 2.8; the statement above takes that integral structure as a hypothesis.
