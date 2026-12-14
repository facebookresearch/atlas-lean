# Final active set of a threshold process

Let $G$ be a directed graph on a finite vertex set $V$ with decidable equality. Take a
general threshold model with scores $g_v$, a seed set $S\subseteq V$, and a vector of
real thresholds $\theta=(\theta_v)_{v\in V}$. Write $N^-(v)$ for the in-neighbours of $v$.
One simultaneous update of the current active set $A$ is

$$F_\theta(A)=A\cup\{v\in V:\theta_v\le g_v(A\cap N^-(v))\}.$$

The final active set is $F_\theta^{\,|V|}(S)$, where the exponent denotes iteration
and zero iterations return $S$. This definition takes the thresholds as inputs;
it does not sample them.

## Related topics

- [General threshold model](general-threshold-linear-threshold-and-cascade-models-of-influence.md)
- [Influence in a threshold process](threshold-influence.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Influential Nodes in a Diffusion Model for Social Networks”, ICALP 2005, §3, the activation rule, <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
