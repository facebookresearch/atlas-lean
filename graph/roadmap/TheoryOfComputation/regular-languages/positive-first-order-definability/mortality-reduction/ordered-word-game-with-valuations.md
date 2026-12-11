# The ordered word game with already played positions

Let $u,v$ be finite words over a finite partially ordered alphabet and let $k,n\in\mathbb N$. For $k$ variables, let $\alpha$ assign each variable a position in $u$ and $\beta$ assign it a position in $v$. Start the ordered game with these $k$ pairs already played, subject to the same validity test as later pairs. Duplicator wins with $n$ further rounds if and only if every positive first-order formula $\varphi$ of quantifier rank at most $n$ with free variables among these $k$ satisfies

$$
(u,\alpha)\models\varphi\quad\Longrightarrow\quad(v,\beta)\models\varphi.
$$

## Depends on

- [The ordered game on words](../ordered-ehrenfeucht-fraisse-game-on-words.md)
- [Satisfaction with free variables](../realize.md)

## Proof depends on

- [Finiteness of bounded-rank positive formulas](../finiteness-of-bounded-rank-positive-formulas.md)

## Sources

- Denis Kuperberg, [*Positive First-order Logic on Words and Graphs*](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §3.3 (word-game positions and validity), p. 7:7, and §5.2, Theorem 5.7 and its specialization to finite words, pp. 7:15–7:16.
