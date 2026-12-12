# Inducing a one-dimensional character as a left ideal of the group algebra

Let $K$ be a subgroup of a finite group $G$, and let $\chi\colon K\to\mathbb{C}^{\times}$ be a homomorphism. Write $\mathbb{C}_\chi$ for the line on which $s\in K$ acts by multiplication by $\chi(s)$. In the group algebra, write each group element for its basis vector and form the idempotent

$$
e_\chi=\frac{1}{|K|}\sum_{s\in K}\chi(s)^{-1}s\;\in\mathbb{C}[K]\subseteq\mathbb{C}[G].
$$

Then $\operatorname{Ind}_K^G\mathbb{C}_\chi$ is naturally isomorphic, as a $G$-representation, to the left ideal $\mathbb{C}[G]e_\chi$, with $G$ acting by left multiplication.

## Depends on

- [The one-dimensional representation of a character](../../../GroupTheory/group-rings/torsion-endotrivial-modules/character-rep.md), for the action on $\mathbb{C}_\chi$.
- [Coinduced (induced) representation](../../../GroupTheory/characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/induced-representation.md), for the function model of $\operatorname{Ind}_K^G\mathbb{C}_\chi$.

## Proof depends on

- [Coind Equiv](../../../GroupTheory/characters-of-finite-groups/brauer-s-splitting-field-theorem/coind-equiv.md), for the coordinates of an induced function at representatives of the right cosets of $K$.

## Sources

- P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), §5.8, Exercise 5.8.5, p. 108. The function model and its coset coordinates are Definition 5.8.1 and Remark 5.8.3 on the same page; the group-algebra basis is Example 2.2.4(5), p. 9.
- F. Scarabotti and F. Tolli, [*Induced representations and harmonic analysis on finite groups*](https://iris.uniroma1.it/bitstream/11573/911527/1/IndRepHarmAn.pdf), Monatsh. Math. 181 (2016), §5, Proposition 5.2(a–b), pp. 949–950, and the left-ideal identification on p. 951. For $V=\mathbb{C}_\chi$ and $v=1$, their idempotent has coefficient $\psi(s)=\chi(s)^{-1}/|K|$ on $K$ and is zero off $K$.
