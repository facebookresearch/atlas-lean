# The overlapping equation of a programmed rewriting instance

A programmed rewriting instance defines a strictly regular-ordered word equation with one fresh constant. An overlapping solution obeys a suffix condition at each rule, in addition to solving the equation.

For an instance with endpoints $u_{\mathrm{start}},u_{\mathrm{end}}$ and rules $w_i\to w'_i$ for $1\le i\le r$ over $A$, let $\#$ be a new constant outside $A$ and $x_1,\ldots,x_{r+1}$ distinct variables. Write products of words for concatenation in increasing index order, with an empty product the empty word. Define

$$\alpha_\mu=\left(\prod_{i=1}^r x_iw_i\right)x_{r+1}\#u_{\mathrm{end}},\qquad \beta_\mu=\#u_{\mathrm{start}}\left(\prod_{i=1}^r x_iw'_i\right)x_{r+1}.$$

A substitution $h$ maps the variables to possibly empty words over $A\cup\{\#\}$ and fixes the constants. It is **overlapping** if $h(\alpha_\mu)=h(\beta_\mu)$ and for each $1\le i\le r$ there is a word $z_i$ over that alphabet with $w_i z_i$ a suffix of $h(x_i)$ and

$$h\!\left(\#u_{\mathrm{start}}\left(\prod_{j=1}^{i-1}x_jw'_j\right)x_i\right)=h\!\left(\prod_{j=1}^{i}x_jw_j\right)z_i.$$

When the rule list is empty there are no suffix conditions. Ordinary satisfiability does not impose these conditions.

## Depends on

- [Reachability with programmed rewriting rules](programmed-rewriting-reachability.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Definition 8, p. 18:6.
