# Eisenstein series congruent to 1 modulo ℓ

Let $\ell$ be a prime and $n > 2$ an even integer divisible by $\ell - 1$. Let $\mathcal O$ be a local subring of
$\mathbb C$ whose maximal ideal $\mathfrak m$ contains $\ell$. Write $E_n = \sum_{m \ge 0} c_m q^m$ for the normalized
Eisenstein series of weight $n$ on $\mathrm{SL}_2(\mathbb Z)$, with $q = e^{2\pi i z}$. Then $c_0 = 1$ and
$c_m \in \mathfrak m$ for every $m > 0$, so $E_n \equiv 1 \pmod{\mathfrak m}$ coefficient by coefficient.

In particular, taking $\mathcal O = \mathbb Z_{(\ell)}$ shows that the coefficients are rational with denominators
prime to $\ell$ and that $E_n \equiv 1 \pmod{\ell}$: every coefficient of $E_n - 1$ belongs to
$\ell\mathbb Z_{(\ell)}$.

Let $N \ge 0$ and $k$ be integers and $\varepsilon$ a Dirichlet character modulo $N$. If $f$ is a
[modular form of type $(k, \varepsilon)$ on $\Gamma_0(N)$](modular-forms-of-type-k-epsilon.md) with coefficients in
$\mathcal O$, then $f \cdot E_n$ has type $(k + n, \varepsilon)$ on $\Gamma_0(N)$, has coefficients in $\mathcal O$
and is congruent to $f$ coefficient by coefficient modulo $\mathfrak m$. Here type $(k, \varepsilon)$ means that
$f$ is a modular form of weight $k$ on $\Gamma_1(N)$ satisfying $f|_k\gamma = \varepsilon(d) f$ for every
$\gamma \in \Gamma_0(N)$ with lower-right entry $d$. This includes $f = 0$, with no assumption on $\varepsilon(-1)$.
The weight of the product satisfies $k + n \equiv k \pmod{\ell - 1}$.

This applies in particular to the valuation ring $\mathcal O_\lambda$ of a finite
place $\lambda$ above $\ell$ of a number field $K \subset \mathbb C$, giving $f \cdot E_n \equiv f \pmod{\lambda}$.

This is the step 6.9 of Deligne–Serre's proof of
[the representations modulo λ attached to eigenforms modulo λ](proof-of-the-representations-mod-lambda/representations-mod-lambda-of-eigenforms-mod-lambda.md),
which brings a form of weight $1$ to weight $1 + n \ge 2$ without changing it modulo $\lambda$ or changing $k$ modulo
$\ell - 1$; they cite Swinnerton-Dyer for the congruence $E_n \equiv 1 \pmod{\ell}$.

Proof. The constant term is $1$ by normalization. For each $m \ge 1$, the
[divisibility of the coefficients of positive index](../../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/eisenstein-series-and-eisenstein-congruences/eisenstein-q-coeff-p-integral-dvd.md)
gives an integer $x$ and a natural number $s$ with $\ell \mid x$, $\ell \nmid s$ and $s c_m = x$.
This divisibility follows from the formula $c_m = -(2n/B_n)\,\sigma_{n-1}(m)$, where $\sigma_{n-1}(m)$ is the sum
of the $(n-1)$st powers of the positive divisors of $m$: for $\ell - 1 \mid n$ the
[Von Staudt–Clausen theorem](../../../special-numbers/bernoulli-numbers/identities-for-bernoulli-numbers/von-staudt-clausen.md)
gives $\ell B_n \equiv -1 \pmod{\ell}$ for the Bernoulli number $B_n$, hence $2n/B_n \in \ell\mathbb Z_{(\ell)}$.
Since $s$ is coprime to $\ell$, Bézout's identity and $\ell \in \mathfrak m$ imply $s \notin \mathfrak m$.
Thus $s$ is a unit in $\mathcal O$ and $c_m = x/s \in \mathfrak m$.

Restrict $E_n$ to $\Gamma_1(N)$. Its invariance under the weight-$n$ slash action of $\mathrm{SL}_2(\mathbb Z)$
means that multiplying the transformation laws of $f$ and $E_n$ adds the weights and leaves $\varepsilon$ unchanged.
The product is holomorphic on the upper half-plane and bounded at the cusps. For $f = \sum_{i \ge 0} a_i q^i$,
the coefficient of $q^m$ in $f \cdot E_n$ is

$$\sum_{i+j=m} a_i c_j = a_m + \sum_{j=1}^m a_{m-j} c_j.$$

Each term in the last sum belongs to $\mathfrak m$, so the coefficient belongs to $\mathcal O$ and is congruent to
$a_m$ modulo $\mathfrak m$. Finally $k + n \equiv k \pmod{\ell - 1}$ since $\ell - 1 \mid n$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §6.9, p. 522 ("Pour n pair > 2, soit $E_n$ la série
  d'Eisenstein de poids n sur $\mathbf{SL}_2(\mathbf{Z})$ normalisée pour que son terme constant soit 1. Si l'on choisit n
  divisible par l − 1, le développement en série de $E_n$ est l-entier, et $E_n \equiv 1$ (mod l), cf. [25]. Le produit
  $f.E_n$ est donc congru à f mod λ; son poids k + n est congru à k mod (l − 1)"); §6.6, p. 521, for λ-integral forms
  and congruences modulo λ.
- H. P. F. Swinnerton-Dyer, *On l-adic representations and congruences for coefficients of modular forms*, Lecture
  Notes in Math. 350, Springer (1973), 1–55, as cited in Deligne–Serre (1974), p. 522; not read.
