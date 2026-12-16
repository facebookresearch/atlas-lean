# Common p-belief

An event is common p-belief when everyone believes it with probability at least p, everyone believes with probability at least p that everyone so believes, and so on at every finite order; it relaxes common knowledge to high-probability belief.

**Setting.** A finite player set $I$; a countable state space $\Omega$ with a prior $P$ on all subsets; for each player $i$ a partition $\Pi_i$ of $\Omega$ whose cells all have positive probability; and $p\in(0,1]$.

**Definition (Common p-belief).** For an event $E\subseteq\Omega$ define the $p$-belief operators

$$
B_i^p(E)=\{\omega\in\Omega:P(E\mid\Pi_i(\omega))\ge p\},\qquad B_*^p(E)=\bigcap_{i\in I}B_i^p(E),
$$

and the common $p$-belief event

$$
C^p(E)=\bigcap_{k\ge 1}\big(B_*^p\big)^k(E).
$$

The event $E$ is common $p$-belief at $\omega$ when $\omega\in C^p(E)$. An event $F$ is evident $p$-belief when $F\subseteq B_*^p(F)$.

**Remarks.** The conditional probabilities are well defined because every cell has positive probability. The event $E$ is common $p$-belief at $\omega$ if and only if some evident $p$-belief event $F$ satisfies $\omega\in F\subseteq B_*^p(E)$. If all states have positive probability, common $1$-belief coincides with common knowledge. In general this equivalence holds on the support after restricting the state space, event and partitions to positive-probability states; it need not hold for common knowledge on the original state space.

## Depends on

None.

## Proof depends on

None.

## Sources

- Monderer, D., and Samet, D. (1989). Approximating common knowledge with common beliefs. Games and Economic Behavior 1, 170-190. [doi:10.1016/0899-8256(89)90017-1](https://doi.org/10.1016/0899-8256(89)90017-1)
