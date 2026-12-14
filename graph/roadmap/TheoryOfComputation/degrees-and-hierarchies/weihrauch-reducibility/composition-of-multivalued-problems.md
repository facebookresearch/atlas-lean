# Composition of multivalued problems

For partial multivalued problems $f:\subseteq X\rightrightarrows Y$ and
$h:\subseteq Y\rightrightarrows Z$, the sequential composition $h\circ f$ is defined
at $x$ exactly when $f(x)$ is nonempty and every $y\in f(x)$ lies in the domain of $h$.
On that domain,

$$
(h\circ f)(x)=\{z\in Z:\exists y\in f(x),\ z\in h(y)\}.
$$

Thus an input is excluded if even one of its possible intermediate outputs is not
an instance of $h$. Outside this domain there are no outputs.

## Related topics

- [Dom strong Comp](dom-strong-comp.md)
- [Solving a multivalued problem](solving-a-multivalued-problem.md)

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definition 1.2, item 1 and the remark on the domain (p. 2). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4.
