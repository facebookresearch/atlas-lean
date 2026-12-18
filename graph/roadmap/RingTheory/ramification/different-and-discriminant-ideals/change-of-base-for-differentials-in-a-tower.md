# Change of base field for the differentials in a tower

Let $K' \subset K'' \subset L$ be finite extensions of $\mathbb{Q}_p$, with rings of integers
$\mathcal{O}_{K'} \subset \mathcal{O}_{K''} \subset \mathcal{O}_L$, and let $\mathfrak{D}_{K''/K'}$ be the different of
$K''/K'$. Let $v$ be the valuation of an algebraic closure of $\mathbb{Q}_p$ with $v(p) = 1$; for a nonzero principal
ideal $\mathfrak{a}$ of $\mathcal{O}_L$ or $\mathcal{O}_{K''}$, let $v(\mathfrak{a})$ be the valuation of a generator.
For $\omega$ in the $\mathcal{O}_L$-module $\Omega_{\mathcal{O}_{K'}}(\mathcal{O}_L)$ of Kähler differentials of
$\mathcal{O}_L$ over $\mathcal{O}_{K'}$, let $\operatorname{Ann}(\omega)$ be its annihilator, the ideal of the
$c \in \mathcal{O}_L$ with $c \omega = 0$, and similarly in $\Omega_{\mathcal{O}_{K''}}(\mathcal{O}_L)$. Let
$\nu \colon \Omega_{\mathcal{O}_{K'}}(\mathcal{O}_L) \to \Omega_{\mathcal{O}_{K''}}(\mathcal{O}_L)$ be the canonical
map. Then $\nu$ is surjective, and for every $\omega \in \Omega_{\mathcal{O}_{K'}}(\mathcal{O}_L)$,

$$v(\operatorname{Ann}(\nu(\omega))) = \max\{0, \, v(\operatorname{Ann}(\omega)) - v(\mathfrak{D}_{K''/K'})\}.$$

In particular $\nu$ is an isomorphism if $K''/K'$ is unramified.

## Depends on

- [Module of Kähler differentials](../../algebras-and-differentials/differentials-and-infinitesimal-lifting/module-of-kahler-differentials.md),
  for the modules of differentials

## Proof depends on

- [Monogenicity of extensions with separable residue field extension](../monogenic-extensions-of-discrete-valuation-rings/exists-adjoin-eq-top-of-separable-residu.md),
  for an element generating $\mathcal{O}_L$ as an $\mathcal{O}_{K'}$-algebra
- [Kähler differentials of a monogenic extension of rings of integers](kahler-differentials-of-a-monogenic-extension.md),
  for the generators and annihilators of both modules
- [Tower formula for the different](tower-formula-for-the-different.md), for
  $\mathfrak{D}_{L/K'} = \mathfrak{D}_{L/K''} \mathfrak{D}_{K''/K'} \mathcal{O}_L$
- [An extension of p-adic fields is unramified exactly when its different is trivial](unramified-iff-trivial-different.md),
  for the unramified case

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: Lemme 2, 2.2, p. 385, with its proof there from
  Lemme 1; the valuation and the valuation of a principal ideal as in 1.2, p. 381. Fontaine states it for finite
  separable extensions of a field $K_0$ complete for a discrete valuation with perfect residue field of
  characteristic $p$, with $v$ normalized by the value $1$ at a uniformizer of $K_0$ (1.1–1.2); this page states the
  case of finite extensions of $K_0 = \mathbb{Q}_p$.
