# Addition and consecutive squares define multiplication on the natural numbers

Let $\mathbb N=\{0,1,2,\dots\}$, and let $B(a,b)$ hold exactly when $a=k^2$ and $b=(k+1)^2$ for some $k\in\mathbb N$. The graph $xy=z$ is definable in $(\mathbb N;0,1,+,B,=)$ by a formula using only atoms, conjunction and existential quantification. In fact, abbreviate $\exists c\,(B(b,c)\land c=b+a+a+1)$ by $T(a,b)$. For $x,y,z\in\mathbb N$, the defining formula is

$$
\exists u\,\exists v\,\exists w\,\bigl(T(x,u)\land T(y,v)\land T(x+y,w)\land w=u+v+z+z\bigr),
$$

with all quantified variables ranging over $\mathbb N$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Natalia Garcia-Fritz, Hector Pasten and Xavier Vidaux, Effectivity for existence of rational points is undecidable, Journal of Number Theory 276 (2025), 81–97, doi:10.1016/j.jnt.2025.01.023, arXiv:2311.01958v2, Section 4.3, Lemma 4.4, p. 8.
