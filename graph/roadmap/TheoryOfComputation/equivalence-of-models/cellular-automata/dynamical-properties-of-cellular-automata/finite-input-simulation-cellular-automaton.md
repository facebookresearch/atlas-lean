# The finite-input simulation automaton $G_{\langle i\rangle}$

Fix a standard enumeration $(M_i)_{i\in\mathbb N}$ of Turing machines. Effectively slow each machine so that its head takes two time steps to move one tape cell, and effectively form a Wang tile set $\tau_i$ whose valid tilings are space-time diagrams of $M_i$. The tile set has a blank tile $\beta_i$, an initial marker $\alpha_i$, and no tile for a final state. A row containing $\alpha_i$ has blank tiles to its left, then $\alpha_i$, then a possibly right-infinite sequence $w$ of nonblank input symbols; when $w$ is finite, blank tiles follow it to the right. The tile constraints alone do not force $w$ to be finite. The tile immediately right of $\alpha_i$ carries the initial-state head reading the first symbol of $w$.

The two-dimensional cellular automaton $G_{\langle i\rangle}$ modifies the [conservative-erosion automaton $G_{\tau_i}$](conservative-erosion-cellular-automaton.md). Its obstacle subshift $\Sigma_{\langle i\rangle}$ consists of the configurations in $\Sigma_{G,\tau_i}$ that also satisfy:

- $\alpha_i$ is the only tile allowed at the central arrow state $\bot$;
- a solid cell whose tile is not $\beta_i$ may not lie immediately to the left of a liquid cell.

The local rule is otherwise the conservative-erosion rule for this stricter subshift: it tests $5\times5$ neighborhoods, erases the same forbidden liquid or solid cells, applies the same $3\times3$ particle rules when possible, fixes any remaining solid cell, and turns any remaining liquid cell into $0$.

## Depends on

- [The conservative-erosion cellular automaton $G_\tau$](conservative-erosion-cellular-automaton.md)

## Proof depends on

None: this page states the effective tile-set and cellular-automaton construction in Section 6 of the source.

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: Section 6, from the Turing-machine tile sets through the definition of $G_{\langle i\rangle}$.
