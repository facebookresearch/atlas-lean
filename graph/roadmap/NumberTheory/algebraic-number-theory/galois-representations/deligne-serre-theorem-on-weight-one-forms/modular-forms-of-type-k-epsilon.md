# Modular forms of type (k, ε) on Γ₀(N)

A modular form of weight $k$ on $\Gamma_1(N)$ has type $(k, \varepsilon)$ on $\Gamma_0(N)$ when the matrices of $\Gamma_0(N)$ act on it through the character $\varepsilon$ of their lower-right entries.

Let $N$ be a natural number and $k$ an integer. For a function $f$ on the upper half-plane
$\mathfrak{H} = \{z \in \mathbb{C} : \operatorname{Im}(z) > 0\}$ and
$\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$, write
$(f|_k\gamma)(z) = (cz + d)^{-k} f(\gamma z)$, where $\gamma z = (az + b)/(cz + d)$. A modular form of weight $k$ on
[$\Gamma_1(N)$](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md) is a holomorphic function
$f$ on $\mathfrak{H}$ with $f|_k\gamma = f$ for every $\gamma \in \Gamma_1(N)$ that is bounded at every cusp of $\Gamma_1(N)$.

Let $\varepsilon$ be a Dirichlet character mod $N$, that is, a homomorphism
$\varepsilon \colon (\mathbb{Z}/N\mathbb{Z})^* \to \mathbb{C}^*$, extended by $0$ to the classes that are not units. A modular form $f$ of
weight $k$ on $\Gamma_1(N)$ has *type $(k, \varepsilon)$ on $\Gamma_0(N)$* if

$$f\left(\frac{az+b}{cz+d}\right) = \varepsilon(d)\,(cz+d)^k f(z) \qquad \text{for all } \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N) \text{ and all } z \in \mathfrak{H},$$

where [$\Gamma_0(N)$](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) is the group of the
matrices of $\mathrm{SL}_2(\mathbb{Z})$ with $c \equiv 0 \pmod N$ and $\varepsilon(d)$ is the value of $\varepsilon$ at the class of $d$
mod $N$. No condition relating $\varepsilon(-1)$ and $k$ is imposed.

## Remarks

The source's claims beyond the statement above.

- Deligne and Serre take $\varepsilon(-1) = (-1)^k$, since otherwise only the zero form has type $(k, \varepsilon)$: [a character and a weight of different parities admit only the zero form](../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-forms-and-the-slash-action/eq-zero-of-ne.md).
- The forms of type $(k, \varepsilon)$ form a subspace with Hecke operators $T_p$, $p \nmid N$, given by formula (1.6.1), whose eigenvectors are the nonzero forms whose coefficients satisfy the corresponding recurrence: [Modular forms of type `(k, ε)` on `Γ₀(N)` and their Hecke eigenvectors](exists-hecke-operators-of-type-kepsilon.md), with the [Hecke coefficient](hecke-type-coefficient.md).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.1, pp. 507–508, for $\Gamma_1(N)$ and
  $\Gamma_0(N)$; §1.2, p. 508, for modular forms and cusp forms of weight $k$ on a subgroup of
  $\mathbf{SL}_2(\mathbf{Z})$ containing $\Gamma(N)$; §1.3, p. 508, for the $q$-expansion of a modular form on
  $\Gamma_1(N)$; §1.5, pp. 508–509, for Dirichlet characters and forms of type $(k, \varepsilon)$ ("On appelle forme
  modulaire de type (k, ε) sur Γ₀(N) une forme modulaire f de poids k sur Γ₁(N) telle que"), and for the remark that a
  character and a weight of different parities would force $f = 0$; formula (1.6.1), p. 509, for $T_p$, $p \nmid N$;
  Théorème 4.1, p. 513, and Proposition 5.1, p. 518, whose eigenvectors $f$ are "non identiquement nulle".
