# Lifts of effective subshifts to one more dimension are sofic

Let $d \ge 1$ and let $Y \subseteq \Sigma^{\mathbb{Z}^d}$ be an
[effective subshift](subshifts-and-the-aperiodic-domino-problem.md). Its lift

$$
Y^{\uparrow} = \{x \in \Sigma^{\mathbb{Z}^{d+1}} : \text{there is } y \in Y \text{ with } x_{(i, t)} = y_i \text{ for all } i \in \mathbb{Z}^d,\ t \in \mathbb{Z}\}
$$

is a sofic subshift. Moreover, from a Turing machine that enumerates a family of forbidden patterns defining $Y$ one can
compute a finite family of forbidden patterns defining a subshift of finite type $X$ and a letter-to-letter map $\pi$ with
$\pi(X) = Y^{\uparrow}$.

## Expansion

- Check the statement, the range of $d$ and the uniformity in the input against Theorem 4 of the source below and the
  works of Durand, Romashchenko and Shen and of Aubrun and Sablik that it quotes, and find the locators in them.
- Add pages for the steps of one of the two constructions: the simulation of a Turing machine by tiles of a hierarchical
  tiling, and the check of the forbidden patterns by the simulated machines.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Sources

- A. Callard and B. Hellouin de Menibus, "The Aperiodic Domino Problem in Higher Dimension", *39th International Symposium
  on Theoretical Aspects of Computer Science (STACS 2022)*, Leibniz International Proceedings in Informatics 219, 2022,
  Article 19, doi:[10.4230/LIPIcs.STACS.2022.19](https://doi.org/10.4230/LIPIcs.STACS.2022.19), Theorem 4 in the
  numbering of arXiv:2202.07377v1 (not read; unverified).
