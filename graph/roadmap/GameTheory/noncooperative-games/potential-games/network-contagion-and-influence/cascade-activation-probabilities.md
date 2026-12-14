# Cascade activation probabilities

On a vertex set $V$, a cascade model gives a function $p$ that assigns
$p(u,v,H)\in[0,1]$ to every ordered pair $(u,v)$ and finite subset $H\subseteq V$.
The value is the conditional success probability for a trial from $u$ to $v$ when
the vertices in $H$ have previously tried and failed at $v$. The function is defined
on all such arguments; the graph, eligible trials, and any order-independence condition
are separate.

## Related topics

- [Order independence of cascade trials](cascade-order-independence.md)
- [Independent cascade model](independent-cascade-model.md)
- [Final state of a cascade process](cascade-final-state.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Influential Nodes in a Diffusion Model for Social Networks”, ICALP 2005, §1.1, the conditional probabilities $p_v(u,S)$, <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
