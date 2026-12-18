# Linear weights as threshold scores

Let $G$ be a directed graph on a finite vertex set $V$ with decidable equality.
Let $w$ be a linear threshold weight model on $G$: the weights are nonnegative
and the sum of the incoming weights at every vertex is at most one. The induced
general threshold model assigns, to each vertex $v$ and finite subset $A\subseteq V$,
the score

$$g_v(A)=\sum_{u\in A\cap N^-(v)}w(u,v),$$

where $N^-(v)$ is the set of in-neighbours of $v$. Thus the score counts incoming
weights only, and the value at the empty set is zero.

## Related topics

- [General threshold model](general-threshold-linear-threshold-and-cascade-models-of-influence.md)
- [Linear threshold weights](linear-threshold-weights.md)
- [Final active set of a threshold process](threshold-final-active-set.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Maximizing the Spread of Influence through a Social Network”, KDD 2003, the linear activation rule in §1, <https://www.cs.cornell.edu/home/kleinber/kdd03-inf.pdf>.
