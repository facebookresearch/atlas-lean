# Succinct game

A *succinct game* $G = (I, T, U)$ consists of a set $I$ of bit strings, its inputs, and two functions $T$ and $U$. For each input $z \in I$, $T(z)$ is the *type* of $z$: an integer $n \ge 2$, the number of players, and an $n$-tuple of integers $(t_1, \dots, t_n)$ with $t_q \ge 2$ for every $q$, the numbers of strategies of the players. For each input $z \in I$ of type $(n; t_1, \dots, t_n)$, each player $p \in \{1, \dots, n\}$ and each $n$-tuple of positive integers $s = (s_1, \dots, s_n)$ with $s_q \le t_q$ for every $q$, $U(z, p, s)$ is an integer, the utility $u^p(s)$ of player $p$ at the strategy profile $s$. The game $G(z)$ is the finite game with players $1, \dots, n$, strategy sets $S_q = \{1, \dots, t_q\}$ and utility functions $u^p : S_1 \times \dots \times S_n \to \mathbb{Z}$.

The page assumes that membership in $I$ is decidable in polynomial time, that is, the decision problem whose yes-instances are the elements of $I$ is in P, and that $T$ and $U$, as functions of bit strings, integers and tuples of integers, are polynomial-time computable with respect to canonical bitstring encodings of these types.

## Remarks

Papadimitriou and Roughgarden write: "A *succinct game* $G = (I, T, U)$ is defined, like all computational problems, in terms of a set of efficiently recognizable inputs $I$, and two polynomial algorithms $T$ and $U$. For each $z \in I$, $T(z)$ returns a *type*, that is, an integer $n \ge 2$ (the number of players) and an $n$-tuple of integers $(t_1, \ldots, t_n)$, each at least 2 (the cardinalities of the strategy sets)." and "Given any $n$-tuple of positive integers $s = (s_1, \ldots, s_n)$, with $s_p \le t_p$ for all $p \le n$, $U(z, p, s)$ returns an integer standing for the utility $u^p(s)$. The resulting game is denoted $G(z)$." (§2, p. 14:7). Of a finite game they write: "The *utility* or *payoff* function of player $p$ is a function $u^p$ mapping $\mathcal{S}$ to the integers." (§2, p. 14:6). The page adds the assumptions that "efficiently recognizable" means decidable in polynomial time and that "polynomial algorithms" compute polynomial-time computable functions with respect to canonical bitstring encodings.

## Depends on

- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [Bitstring encodings](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/bitstring-encoding.md)
- [Polynomial-time computable functions](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [Strategic Game](../../not-yet-classified/part-02/strategic-game/strategic-game.md)

## Sources

- C. H. Papadimitriou and T. Roughgarden, "Computing correlated equilibria in multi-player games", *Journal of the ACM* 55(3), Article 14 (2008), 29 pp., doi:10.1145/1379759.1379762, §2, pp. 14:6–14:7. Read in the journal's typeset copy, <https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/papadimitriou.pdf>.
