# Galois conjugates of Hecke eigenforms on `Γ₁(N)`

Assume the integral structure
`ModularForm.HasIntegralStructureGamma1 N k`: the modular forms and the cusp forms of weight $k$ on
$\Gamma_1(N)$ are spanned by forms all of whose $\Gamma_0(N)$-translates have integral
$q$-expansions. Let $\sigma : \mathbb{C} \to \mathbb{C}$ be a ring homomorphism (for instance an
automorphism of the field $\mathbb{C}$), and let $f = \sum a_n q^n$ be a modular form of type
$(k, \varepsilon)$ on $\Gamma_0(N)$ which is an eigenform of the Hecke operators $T_p$, $p \nmid N$,
with eigenvalues $a(p)$, in the form of its $q$-coefficients
$a_{pn} + \varepsilon(p)\,p^{k-1} a_{n/p} = a(p)\,a_n$. Then there is a modular form
$\sigma(f) = \sum \sigma(a_n) q^n$ of weight $k$ on $\Gamma_1(N)$; it has type
$(k, \sigma \circ \varepsilon)$, it is an eigenform of the $T_p$, $p \nmid N$, with eigenvalues
$\sigma(a(p))$, it is nonzero if $f$ is, and it is a cusp form if $f$ is.

Write $f = \sum c_i \ell_i$ with the $\ell_i$ integral (cusp forms when $f$ is one); then
$\sigma(f) = \sum \sigma(c_i) \ell_i$, and the same computation on the $\Gamma_0(N)$-translates
gives $\sigma(f)|R_d = \sigma(\varepsilon(d))\,\sigma(f)$ (`exists_coeffTransport`,
`hasNebentypus_of_coeff`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Proposition 2.7, (2.7.4), and its proof, p. 512.
