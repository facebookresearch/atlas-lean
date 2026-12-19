# Eisenstein series congruent to 1 modulo ℓ

Let $\ell$ be a prime and $n > 2$ an even integer divisible by $\ell - 1$, and let $E_n = \sum_{m \ge 0} c_m q^m$ be the Eisenstein series of
weight $n$ on $\mathrm{SL}_2(\mathbb{Z})$ normalized so that its constant term is $1$. Let $\mathcal{O}$ be a local subring of $\mathbb{C}$ whose maximal ideal $\mathfrak{m}$ contains $\ell$; for instance $\mathbb{Z}_{(\ell)}$, or the valuation ring $\mathcal{O}_\lambda$ of a finite place $\lambda$ above $\ell$ of a number field $K \subset \mathbb{C}$. Then:

1. $c_0 = 1$ and $c_m \in \mathfrak{m}$ for every $m \ge 1$, that is, $E_n \equiv 1 \pmod{\mathfrak{m}}$. For $\mathcal{O} = \mathbb{Z}_{(\ell)}$: the $q$-expansion of $E_n$ is $\ell$-integral, its coefficients being rational numbers with denominators prime to $\ell$, and every coefficient of $E_n - 1$ has positive $\ell$-adic valuation, so $E_n \equiv 1 \pmod{\ell}$.
2. For every [modular form $f = \sum_{m \ge 0} a_m q^m$ of type $(k, \varepsilon)$ on $\Gamma_0(N)$](modular-forms-of-type-k-epsilon.md) with every $a_m \in \mathcal{O}$, the product $f \cdot E_n$ is a modular form of type $(k + n, \varepsilon)$ on $\Gamma_0(N)$ whose $q$-expansion coefficients lie in $\mathcal{O}$ and are congruent to those of $f$ modulo $\mathfrak{m}$, coefficient by coefficient, and its weight satisfies $k + n \equiv k \pmod{\ell - 1}$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.9, p. 522 ("Pour n pair > 2, soit $E_n$ la série
  d'Eisenstein de poids n sur $\mathbf{SL}_2(\mathbf{Z})$ normalisée pour que son terme constant soit 1. Si l'on choisit n
  divisible par l − 1, le développement en série de $E_n$ est l-entier, et $E_n \equiv 1$ (mod l), cf. [25]. Le produit
  $f.E_n$ est donc congru à f mod λ; son poids k + n est congru à k mod (l − 1)"); §6.6, p. 521, for λ-integral forms
  and congruences modulo λ. The statement for every local subring $\mathcal{O}$ of $\mathbb{C}$ whose maximal ideal contains $\ell$ is derived here.
- H. P. F. Swinnerton-Dyer, *On l-adic representations and congruences for coefficients of modular forms*, Lecture
  Notes in Math. 350, Springer (1973), 1–55, as cited in Deligne–Serre (1974), p. 522.
