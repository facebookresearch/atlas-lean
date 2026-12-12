# A matrix of finite order with trace 2 in characteristic zero is the identity

Let $F$ be a field of characteristic $0$ and $M \in \mathrm{GL}_2(F)$ an element of finite order with
$\operatorname{Tr} M = 2$. Then $M = 1$.

Proof: if $M^n = 1$ with $n \ge 1$, the eigenvalues $\alpha$, $\beta$ of $M$, in an algebraic closure of $F$, are
$n$-th roots of unity with $\alpha + \beta = 2$. In the field they generate over $\mathbb{Q}$, which embeds into
$\mathbb{C}$, a root of unity has real part at most $1$, with equality only for $1$; so $\alpha = \beta = 1$. Then
$\det M = 1$, and the Cayley–Hamilton theorem gives $(M - 1)^2 = 0$, so $1 = M^n = 1 + n(M - 1)$ and $M = 1$.

In §8.6 of Deligne–Serre this makes the representation unramified at $\ell$: an element of an inertia group at
$\ell$ has finite image and character value $2$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.6, p. 526 ("Il en résulte que ρ est non ramifiée
  en dehors de N").
