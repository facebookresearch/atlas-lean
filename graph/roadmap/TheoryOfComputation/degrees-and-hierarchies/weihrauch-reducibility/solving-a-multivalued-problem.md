# Solving a multivalued problem

A partial multivalued problem from $X$ to $Y$ is a relation $f\subseteq X\times Y$.
Write $f(x)=\{y:(x,y)\in f\}$ and $\operatorname{dom}(f)=\{x:f(x)\ne\emptyset\}$.
For two such problems $f$ and $g$, $f$ *solves* $g$, written $f\sqsubseteq g$, if
$\operatorname{dom}(g)\subseteq\operatorname{dom}(f)$ and $f(x)\subseteq g(x)$ for
every $x\in\operatorname{dom}(g)$. There is no condition on $f$ at inputs outside
$\operatorname{dom}(g)$.

## Related topics

- [Realizers of multivalued problems](represented-spaces-and-realizers.md)
- [Composition of multivalued problems](composition-of-multivalued-problems.md)
- [Product of multivalued problems](product-of-multivalued-problems.md)

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definitions 1.2 and 1.4 (pp. 2–3) and Definition 2.2 (p. 4). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4.
