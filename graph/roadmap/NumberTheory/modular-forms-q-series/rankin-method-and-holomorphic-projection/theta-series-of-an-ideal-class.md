# Theta series of an ideal class

Let $K$ be an imaginary quadratic field of discriminant $D$, let $\mathcal{O}$ be its ring of integers and let $u$ be the
order of $\mathcal{O}^\times / \{\pm 1\}$, so that $u = 1$ unless $D = -3$ or $-4$, when $u = 3$ or $2$. For an ideal class
$\mathcal{A}$ of $K$ and $n \ge 1$, let $r_{\mathcal{A}}(n)$ be the number of integral ideals of norm $n$ in $\mathcal{A}$, and
put $r_{\mathcal{A}}(0) = 1/(2u)$. The theta series of $\mathcal{A}$ is

$$
\theta_{\mathcal{A}}(z) = \sum_{n \ge 0} r_{\mathcal{A}}(n)\, e^{2\pi i n z} = \frac{1}{2u} + \sum_{\mathfrak{a} \in \mathcal{A}\ \text{integral}} e^{2\pi i N(\mathfrak{a}) z},
$$

on the upper half-plane. It is a modular form of weight $1$ on $\Gamma_1(|D|)$ whose character is the
[quadratic character](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md)
$\varepsilon$ of $K$.

## Depends on

- [Quadratic Dirichlet character of a fundamental discriminant](../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/quadratic-dirichlet-character.md), for $\varepsilon$

## Proof depends on

None.

## Sources

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  <https://doi.org/10.1007/BF01388809>: Chapter I, §5, (5.2), p. 229 (the series and its modularity, which the authors
  quote from the literature), with $u$ as in §3, p. 227.
