# Peierls condition for finite-range lattice interactions

The Peierls condition gives a uniform surface-energy cost for every finite perturbation of a periodic ground state.

Let $d \ge 2$, let $E$ be a finite spin space, and let $\Omega = E^{\mathbb{Z}^d}$. For $r \ge 0$, write

$$
B(r)=\{j\in\mathbb{Z}^d:\lVert j\rVert_\infty\le r\}.
$$

For $S\subset\mathbb Z^d$, use the $\ell^\infty$ inner and exterior boundaries

$$
\partial_{\mathrm{in}}S
 =\{i\in S:d_\infty(i,S^c)\le1\},
\qquad
\partial_{\mathrm{ex}}S
 =\{i\in S^c:d_\infty(i,S)\le1\}.
$$

Let $\Phi$ be a translation-invariant interaction of finite range $r(\Phi)$. Configurations $\omega$ and $\eta$ are equal at infinity when they differ at only finitely many sites, and then

$$
H_\Phi(\omega\mid\eta)
 = \sum_{A\Subset\mathbb{Z}^d}
   \bigl(\Phi_A(\omega)-\Phi_A(\eta)\bigr)
$$

is a finite sum. A configuration $\eta$ is a *ground state* when
$H_\Phi(\omega\mid\eta)\ge0$ for every $\omega$ equal to $\eta$ at infinity. Assume that the periodic ground states form the finite set

$$
\mathcal G_{\mathrm{per}}(\Phi)
 = \{\eta^{(1)},\ldots,\eta^{(m)}\}.
$$

If $(\ell_1^{(q)},\ldots,\ell_d^{(q)})$ is the coordinate period of $\eta^{(q)}$, let $r_*$ be the smallest positive common multiple of all the $\ell_k^{(q)}$ that is at least $r(\Phi)$. A site $i$ is *$q$-correct* in $\omega$ when $\omega$ agrees with $\eta^{(q)}$ on the $\ell^\infty$ cube $i+B(r_*)$. Let $B(\omega)$ be the sites that are not $q$-correct for any $q$, and set

$$
\Gamma(\omega)=\bigcup_{i\in B(\omega)}(i+B(r_*)).
$$

**Definition (Peierls condition).** The interaction $\Phi$ satisfies the Peierls condition when there is $\rho>0$ such that, for every $\eta\in\mathcal G_{\mathrm{per}}(\Phi)$ and every $\omega$ equal to $\eta$ at infinity,

$$
H_\Phi(\omega\mid\eta)\ge \rho\,|\Gamma(\omega)|.
$$

The number $\rho$ is a *Peierls constant*.

## Depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): finite-range lattice interactions and finite-volume Hamiltonians

## Proof depends on

- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): interaction-potential notation and finiteness of the relative-energy sum for local perturbations

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, equations (7.3)–(7.4), Definitions 7.3, 7.7, and 7.10, and equation (7.14), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
