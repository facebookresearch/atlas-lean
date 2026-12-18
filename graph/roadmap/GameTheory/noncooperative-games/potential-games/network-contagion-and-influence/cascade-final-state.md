# Final state of a cascade process

Let $G$ be a directed graph on a finite vertex set $V$ with decidable equality. Take
cascade probabilities $p$, a seed set $S$, and a real sample $x(u,v)$ for every
ordered pair $(u,v)\in V\times V$. Also fix a deterministic rule that selects one
pair from every nonempty finite set of ordered pairs; the rule is applied to the
eligible set at each step.

A state consists of the active vertices $A$ and the ordered pairs $J$ already tried.
Start at $(S,\emptyset)$. An eligible pair $(u,v)$ is an edge of $G$ with $u$ active,
$v$ inactive, and $(u,v)\notin J$. If there is no eligible pair, keep the state. Otherwise
choose $(u,v)$ by the fixed rule, set $H=\{z\in V:(z,v)\in J\}$, and add $(u,v)$ to $J$.
Add $v$ to $A$ exactly when $x(u,v)<p(u,v,H)$, using $H$ from before the trial.
There is at most one attempt for each ordered pair.

The final state is the result of $|V\times V|$ iterations of this update. Both the
active set and the tried set are returned. The definition takes the samples as
inputs and does not require order independence.

## Related topics

- [Cascade activation probabilities](cascade-activation-probabilities.md)
- [Order independence of cascade trials](cascade-order-independence.md)
- [Influence in a cascade process](cascade-influence.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Influential Nodes in a Diffusion Model for Social Networks”, ICALP 2005, §1.1, the one-attempt and conditional-probability conventions, <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
