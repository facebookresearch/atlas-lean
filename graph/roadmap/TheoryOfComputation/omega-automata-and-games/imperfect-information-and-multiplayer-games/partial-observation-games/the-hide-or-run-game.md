# The Hide-or-Run game

The *Hide-or-Run game* $\mathbb{G}_{HR}$ is a concurrent safety game with three states $s_{home}$, $s_{hide}$ and $s_{wet}$, in which Eve chooses between waiting ($w$) and throwing ($t$) her only snowball, and Adam chooses between hiding ($h$) and running ($r$). The initial state is $s_{hide}$, and $s_{home}$ and $s_{wet}$ are sink states. The transitions from $s_{hide}$ are deterministic: if Adam hides and Eve waits, the game stays in $s_{hide}$; if Adam runs and Eve throws the snowball, Adam is hit and the game proceeds to $s_{wet}$; in all other cases, namely $(w, r)$ and $(t, h)$ for the pair of actions of Eve and Adam, Adam gets home and the game proceeds to $s_{home}$. Eve wins the safety objective if she never visits $s_{home}$.

**Claim.** Eve can win only by randomizing. If Eve plays $w$ in round $i$ with probability $p_i$, independently of the play, then her strategy positively wins, that is, wins with positive probability against every strategy of Adam, if and only if $0 < p_i < 1$ for every $i \ge 1$ and $\prod_{i \ge 1} p_i > 0$.

## Proof

Against the strategy of Adam that plays $h$ in every round, Eve wins with probability $\prod_{i \ge 1} p_i$, since she must wait in every round. Against the strategy of Adam that plays $h$ in the first $i - 1$ rounds and $r$ in round $i$, she wins with probability $\bigl(\prod_{j < i} p_j\bigr)(1 - p_i)$, since she must wait in the first $i - 1$ rounds and throw in round $i$. Every other strategy of Adam is an average of strategies of these two kinds, so Eve positively wins if and only if all these probabilities are positive, that is, if and only if $\prod_i p_i > 0$ and $p_i < 1$ for every $i$; the first condition gives $p_i > 0$ for every $i$. (This derivation is mine; the source attributes the claim to the paper of de Alfaro, Henzinger and Kupferman and states it without proof.) $\square$

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)

## Sources

- A. Carayol, C. Löding and O. Serre, "Pure strategies in imperfect information stochastic games", *Fundamenta Informaticae* 160(4):361–384, 2018, doi:10.3233/FI-2018-1687; read in arXiv:1506.09140v2, Section 3 (p. 6): the Hide-or-Run game of Figure 2 and the statement that Eve can only win by using a randomized strategy that plays $w$ in round $i$ with probability $p_i$ such that $0 < p_i < 1$ for every $i$ and $\prod_i p_i > 0$, attributed there to L. de Alfaro, T. A. Henzinger and O. Kupferman, "Concurrent reachability games", *Theoretical Computer Science* 386(3):188–217, 2007 (not read here).
