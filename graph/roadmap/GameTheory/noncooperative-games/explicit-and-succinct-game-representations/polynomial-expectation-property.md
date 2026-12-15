# Polynomial expectation property

Let $G = (I, T, U)$ be a [succinct game](succinct-game.md). For an input $z \in I$, let $S = S_1 \times \dots \times S_n$ be the set of strategy profiles of the game $G(z)$ and $u^p$ the utility function of its player $p$. The game $G$ has the *polynomial expectation property* if there is a polynomial-time algorithm $E$ that, given an input $z \in I$, a player $p$ of $G(z)$ and a [product distribution](../correlated-equilibria/product-dist.md) $x$ on $S$ with rational coefficients, returns the [expected utility](../nash-s-theorem/expected-payoff.md) of player $p$ under $x$,

$$E(z, p, x) = \sum_{s \in S} u^p(s)\, x_s, \qquad x_s = \prod_{q=1}^{n} x^q_{s_q}.$$

The page assumes that $x$ is given by its factors $x^1, \dots, x^n$, where $x^q$ is a probability vector on $S_q$ with rational entries, and that the running time of $E$ is bounded by a polynomial in the total length of the encodings of $z$, $p$ and $x^1, \dots, x^n$, with integers and rationals written in binary.

## Remarks

Papadimitriou and Roughgarden write: "We say that $G$ has the *polynomial expectation property* if there is a polynomial algorithm $\mathcal{E}$ which, given $z \in I$, $p \le n$ and a *product* distribution $\{x_s : s \in \mathcal{S}\}$ with rational coefficients over the set $\mathcal{S}$ of strategy profiles of $G(z)$, returns in polynomial time the expectation of the utility $u^p_s$ under the given product distribution" (§4.1, p. 14:11), and, of graphical games, "Given $z$, $p$, and $x^1, \ldots, x^n$, $\mathcal{E}$ will calculate explicitly the expected utility under this play" (§4.2.1, p. 14:11). They call a distribution $x$ on $\mathcal{S}$ a product "if for each player $p$ there is a distribution $x^p$ on $S_p$ such that for all $s = (s_1, \ldots, s_n) \in \mathcal{S}$, $x_s = \prod_{p=1}^n x^p_{s_p}$" (§2, p. 14:7). The page adds the assumptions on how $x$ is given and on what the running time of $E$ is bounded by.

Jiang and Leyton-Brown state the property for game representations: "*the polynomial expectation property*: we have access to an algorithm that given an instance of the game representation computes the expected utility of any player $p$ under any product distribution $x$, i.e., $\sum_{s \in S} u^p_s x_s$, in time polynomial in the size of the game instance." (§2, p. 8 of the authors' copy). The page does not follow this bound, which is in the size of the game instance alone.

The source's claims beyond the statement above. Jiang and Leyton-Brown write: "The normal form representation satisfies these properties, with the corresponding expected utility algorithm being the trivial one that directly computes the sum $\sum_{s \in S} u^p_s x_s$." (§2, p. 8 of the authors' copy).

## Depends on

- [Succinct game](succinct-game.md)
- [Product distribution of mixed strategies](../correlated-equilibria/product-dist.md)
- [Expected payoff of a mixed profile](../nash-s-theorem/expected-payoff.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Sources

- C. H. Papadimitriou and T. Roughgarden, "Computing correlated equilibria in multi-player games", *Journal of the ACM* 55(3), Article 14 (2008), 29 pp., doi:10.1145/1379759.1379762, §2, p. 14:7, and §§4.1 and 4.2.1, p. 14:11. Read in the journal's typeset copy, <https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/papadimitriou.pdf>.
- A. X. Jiang and K. Leyton-Brown, "Polynomial-time computation of exact correlated equilibrium in compact games", *Games and Economic Behavior* 91 (2015), 347–359, doi:10.1016/j.geb.2013.02.002, §2. Read in the authors' copy, <https://www.cs.ubc.ca/~kevinlb/papers/2013-exactCE.pdf>, whose pages are numbered 1–23: §2 is on pp. 7–8. Preprint: arXiv:1011.0253v1, §2, p. 5.
