# The three-dimensional stacked-simulation automaton $I_i$

Let $Q_i$ be the state set of the [finite-input simulation automaton $G_{\langle i\rangle}$](finite-input-simulation-cellular-automaton.md). The three-dimensional cellular automaton $I_i$ has states

$$
Q_i\times\{+,-,=\}.
$$

On each horizontal plane it follows $G_{\langle i\rangle}$. Its second component also obeys these local constraints, where east, west, north and south stay in a plane and top and bottom change the third coordinate:

- an $=$ cell has $=$ to its east, west, top and bottom;
- a $+$ cell has $+$ to its east, west and top, and $=$ to its north and south;
- a $-$ cell has $-$ to its east, west and bottom, and $=$ to its north and south;
- a solid cell whose tile is $\alpha_i$ has sign $+$ or $-$, and its top and bottom neighbors are solid $\alpha_i$ cells;
- if a solid $+$ cell has tile $\beta_i$, and its west-of-bottom neighbor is solid with sign $+$, then that neighbor also has tile $\beta_i$;
- if a solid $-$ cell has tile $\beta_i$, and its west-of-top neighbor is solid with sign $-$, then that neighbor also has tile $\beta_i$.

If one of these constraints fails in the neighborhood of a solid cell surrounded only by solid cells, $I_i$ changes that cell to $(0,=)$. Otherwise its first component evolves by $G_{\langle i\rangle}$ using only the same horizontal plane, and its sign is unchanged.

## Remarks

The source prints $+$ for the west-of-top neighbor in the final rule. With that sign the rule does not constrain consecutive planes of the bottom half and does not yield the last conclusion of Lemma 7. The symmetric sign $-$ is used here, as required by Figure 6 and Lemma 7's strictly increasing input lengths below the center.

## Depends on

- [The finite-input simulation automaton $G_{\langle i\rangle}$](finite-input-simulation-cellular-automaton.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)

## Proof depends on

None: this page states the construction from Section 6 of the source.

## Sources

- M. Sablik and G. Theyssier, "Topological dynamics of cellular automata: dimension matters", *Theory of Computing Systems* 48(3):693–714, 2011 (published online 2010), doi:10.1007/s00224-010-9255-x; read in arXiv:0811.2731v2: the subsection "The 3-dimensional cellular automaton $I_i$", including its six local constraints and the update rule after Lemma 7.
