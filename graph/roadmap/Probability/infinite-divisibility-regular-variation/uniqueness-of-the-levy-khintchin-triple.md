# Uniqueness of the Lévy–Khintchin triple

Let $\mu$ be any Borel measure on $\mathbb R$. Write
$\widehat\mu(t)=\int_{\mathbb R}e^{itx}\,d\mu(x)$, with the integral taken as zero if the
integrand is not integrable.

Suppose that $(\gamma,\sigma,\nu)$ and $(\gamma',\sigma',\nu')$ both represent $\widehat\mu$
in the [Lévy–Khintchin formula](levy-khintchin.md). That is, for each of the two triples
$(b,s,\rho)$, $b\in\mathbb R$, $s\in[0,\infty)$ and $\rho$ is a Borel
measure on $\mathbb R$ with $\rho(\{0\})=0$ and $\int_{\mathbb R}\min(1,x^2)\,d\rho(x)<\infty$,
and for every $t\in\mathbb R$,

$$
\widehat\mu(t)=\exp\left(ibt-\frac{s^2t^2}{2}
+\int_{\mathbb R}\left(e^{itx}-1-itx\,\mathbf 1_{\{|x|\le 1\}}\right)\,d\rho(x)\right).
$$

Then $\gamma=\gamma'$, $\sigma=\sigma'$ and $\nu=\nu'$. In particular, an infinitely divisible
probability measure on $\mathbb R$ has at most one such triple for this choice of truncation.

## Sources

- E. Baurdoux and A. Papantoleon, *An introduction to Lévy processes*, lecture notes, 2019, <https://actuarweb.aegean.gr/levy2019/uploads/1/1/5/5/115582233/baurdoux_papapantoleon_levyprocesses.pdf>, Section 5, representation (5.2) with $D$ the closed unit ball and Proposition 5.12 (here in dimension one, with $c = \sigma^2$).
