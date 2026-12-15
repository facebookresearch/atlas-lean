# Succinct game of polynomial type

A [succinct game](succinct-game.md) $G = (I, T, U)$ is *of polynomial type* if there is a polynomial $q$ such that, for every input $z \in I$ of type $T(z) = (n; t_1, \dots, t_n)$, the number of players and the numbers of strategies are at most $q(|z|)$, where $|z|$ is the length of the bit string $z$: $n \le q(|z|)$, and $t_p \le q(|z|)$ for $p = 1, \dots, n$.

## Remarks

Papadimitriou and Roughgarden write: "If $n$ and the $t_p$'s are polynomially bounded in $|z|$, the game is said to be *of polynomial type*." (§2, p. 14:7). Jiang and Leyton-Brown state the property for game representations: "*polynomial type*: for all instances of the game representation, the number of players and the number of pure strategies for each player are bounded by polynomials in the size of the game instance." (§2, p. 7 of the authors' copy).

## Depends on

- [Succinct game](succinct-game.md)

## Sources

- C. H. Papadimitriou and T. Roughgarden, "Computing correlated equilibria in multi-player games", *Journal of the ACM* 55(3), Article 14 (2008), 29 pp., doi:10.1145/1379759.1379762, §2, p. 14:7. Read in the journal's typeset copy, <https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/papadimitriou.pdf>.
- A. X. Jiang and K. Leyton-Brown, "Polynomial-time computation of exact correlated equilibrium in compact games", *Games and Economic Behavior* 91 (2015), 347–359, doi:10.1016/j.geb.2013.02.002, §2. Read in the authors' copy, <https://www.cs.ubc.ca/~kevinlb/papers/2013-exactCE.pdf>, whose pages are numbered 1–23: §2 is on pp. 7–8. Preprint: arXiv:1011.0253v1, §2, p. 5.
