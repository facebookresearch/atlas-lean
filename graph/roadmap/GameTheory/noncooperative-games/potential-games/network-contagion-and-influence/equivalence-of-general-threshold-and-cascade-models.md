# Equivalence of general threshold and cascade models

Every order-independent cascade model on a finite graph induces a general threshold model (with $g_v(A)$ the probability that some member of $A$ activates $v$) whose distribution of final active sets, from every seed set, coincides with that of the cascade model; and every general threshold model arises from a cascade model in this way. The independent cascade model corresponds to $g_v(A) = 1 - \prod_{u \in A}(1 - p_{uv})$.

Here order independence is required after **any** prior failure set $S$ of in-neighbours of $v$, for every disjoint set $T$ of in-neighbours whose attempts are still to be made. If $u_1,\ldots,u_r$ lists $T$ in any order and $p_v(u,H)$ is the success probability from $u$ given prior failures $H$, the probability of all attempts failing,

$$
\prod_{i=1}^r \bigl(1-p_v(u_i,S\cup\{u_1,\ldots,u_{i-1}\})\bigr),
$$

must be independent of that order. The cascade proceeds in rounds: a newly active vertex makes its attempts on inactive out-neighbours in its activation round, and a successful attempt makes the target active in the next round.

## Proof sketch

Couple the two processes vertex by vertex: the probability that $v$ is still inactive after a set $A$ of its neighbours has tried is $1 - g_v(A)$ in both models, independently of order, so the final sets have the same law.

## Depends on

- [General threshold model](general-threshold-linear-threshold-and-cascade-models-of-influence.md)
- [Final active set of a threshold process](threshold-final-active-set.md)
- [Cascade activation probabilities](cascade-activation-probabilities.md)
- [Independent cascade model](independent-cascade-model.md)
- [Independent uniform coordinates](uniform-coordinates.md)

## Related topics

- [Order independence starting from empty history](cascade-order-independence.md)
- [Final state of a sequential cascade process](cascade-final-state.md)

## Sources

- David Kempe, Jon Kleinberg and Eva Tardos, "Influential Nodes in a Diffusion Model for Social Networks", Automata, Languages and Programming (ICALP 2005), 2005, §1.1 (rounds and the all-history condition) and §3, Lemma 1 (equivalence), <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007.
