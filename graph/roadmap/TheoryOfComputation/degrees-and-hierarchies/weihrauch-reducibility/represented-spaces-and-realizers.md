# Realizers of multivalued problems

Let $X$ and $Y$ be sets with representations $\delta_X$ and $\delta_Y$, namely
surjective partial functions from Baire space $\mathbb N^{\mathbb N}$ to the respective
sets. For a relation $f\subseteq X\times Y$, write $f(x)=\{y:(x,y)\in f\}$ and
$\operatorname{dom}(f)=\{x:f(x)\ne\emptyset\}$. A partial function
$F:\subseteq\mathbb N^{\mathbb N}\to\mathbb N^{\mathbb N}$ *realizes* $f$, written
$F\vdash f$, if for every $p$ that names a point $x\in\operatorname{dom}(f)$,
$F(p)$ is defined and is a $\delta_Y$-name of a point $y\in f(x)$. Thus

$$
\delta_Y(F(p))\in f(\delta_X(p))
$$

on every valid name of every instance. No condition is imposed on $F$ at any
other input.

## Related topics

- [Represented space](represented-space.md)
- [Solving a multivalued problem](solving-a-multivalued-problem.md)
- [Realizes iff solves](realizes-iff-solves.md)
- [Computable and continuous problems](computable-and-continuous-problems.md)
- [Equivalent representations](equivalent-representations.md)

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definitions 2.1–2.3 (pp. 4–5). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4.
- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*, arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definition 2.2, realizer (p. 9). Published in *Bull. Symbolic Logic* 17(1) (2011), pp. 73–117, [doi:10.2178/bsl/1294186663](https://doi.org/10.2178/bsl/1294186663). Locators refer to arXiv v4.
