# Polynomial expectation property

Let $G = (I, T, U)$ be a [succinct game](succinct-game.md). For an input $z \in I$, let $S = S_1 \times \dots \times S_n$ be the set of strategy profiles of the game $G(z)$ and $u^p$ the utility function of its player $p$. The game $G$ has the *polynomial expectation property* when some polynomial-time algorithm $E$, given an input $z \in I$, a player $p$ of $G(z)$ and a [product distribution](../correlated-equilibria/product-dist.md) $x$ on $S$ with rational coefficients, returns the [expected utility](../nash-s-theorem/expected-payoff.md) of player $p$ under $x$,

$$E(z, p, x) = \sum_{s \in S} u^p(s)\, x_s, \qquad x_s = \prod_{q=1}^{n} x^q_{s_q}.$$

The page assumes that $x$ is given by its factors $x^1, \dots, x^n$, where $x^q$ is a probability vector on $S_q$ with rational entries, and that the running time of $E$ is bounded by a polynomial in the total length of the encodings of $z$, $p$ and $x^1, \dots, x^n$, with integers and rationals written in binary.

## Remarks

Papadimitriou and Roughgarden ask for a polynomial algorithm $\mathcal{E}$ whose input is $z \in I$, a player $p \le n$ and a product distribution $\{x_s : s \in \mathcal{S}\}$ on the strategy profiles of $G(z)$, with rational coefficients, and whose output, obtained in polynomial time, is the expected value of $u^p_s$ under that distribution (§4.1, p. 14:11); for graphical games their $\mathcal{E}$ takes $z$, $p$ and the factors $x^1, \ldots, x^n$ as input and evaluates the expected utility directly (§4.2.1, p. 14:11). The page adds the assumptions on how $x$ is given and on what the running time of $E$ is bounded by.

Jiang and Leyton-Brown state the property for game representations: one algorithm, given an instance together with a player $p$ and a product distribution $x$, evaluates the sum $\sum_{s \in S} u^p_s x_s$ in a number of steps polynomial in the size of the instance (§2, p. 8 of the authors' copy). The page does not follow this bound, which depends on the size of the instance alone.

The source's claims beyond the statement above. Jiang and Leyton-Brown note that the normal form has both properties, its expected-utility algorithm being direct evaluation of the sum $\sum_{s \in S} u^p_s x_s$ (§2, p. 8 of the authors' copy).

## Depends on

- [Succinct game](succinct-game.md)
- [Product distribution of mixed strategies](../correlated-equilibria/product-dist.md)
- [Expected payoff of a mixed profile](../nash-s-theorem/expected-payoff.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Sources

- C. H. Papadimitriou and T. Roughgarden, "Computing correlated equilibria in multi-player games", *Journal of the ACM* 55(3), Article 14 (2008), 29 pp., doi:10.1145/1379759.1379762, §2, p. 14:7, and §§4.1 and 4.2.1, p. 14:11. Read in the journal's typeset copy, <https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/papadimitriou.pdf>.
- A. X. Jiang and K. Leyton-Brown, "Polynomial-time computation of exact correlated equilibrium in compact games", *Games and Economic Behavior* 91 (2015), 347–359, doi:10.1016/j.geb.2013.02.002, §2. Read in the authors' copy, <https://www.cs.ubc.ca/~kevinlb/papers/2013-exactCE.pdf>, whose pages are numbered 1–23: §2 is on pp. 7–8. Preprint: arXiv:1011.0253v1, §2, p. 5.
