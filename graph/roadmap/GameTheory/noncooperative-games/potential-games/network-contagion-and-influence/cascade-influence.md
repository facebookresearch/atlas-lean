# Influence in a cascade process

Let $G$ be a directed graph on a finite vertex set $V$ with decidable equality,
let $p$ be a cascade model, and fix a deterministic rule that selects a pair from
every nonempty finite set of ordered pairs. For a seed set $S$ and a sample vector $x$ indexed by
$V\times V$, let $A_x(S)$ be the active component of the final state for that rule.
The cascade influence of $S$ is the nonnegative extended-real integral

$$\sigma_{p}(S)=\int^-_{\mathbb R^{V\times V}}|A_x(S)|\,d\mu_{V\times V}(x),$$

where $\mu_{V\times V}$ is the product of uniform measures on $[0,1]$, one for
every ordered pair. Coordinates for nonedges are unused. The trial rule is fixed
in this definition; independence of the value from that rule is not assumed.

## Related topics

- [Final state of a cascade process](cascade-final-state.md)
- [Independent uniform coordinates](uniform-coordinates.md)

## Sources

- D. Kempe, J. Kleinberg and É. Tardos, “Influential Nodes in a Diffusion Model for Social Networks”, ICALP 2005, §1.1, the expected size of the final active set, <https://www.cs.cornell.edu/home/kleinber/icalp05-inf.pdf>.
