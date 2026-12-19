# Sablik and Theyssier's layer-coupled tiling construction

The 2011 construction $I_i$ puts the planar automaton [$G_{\langle i\rangle}$](finite-input-tiling-automaton.md) on each horizontal plane $P_c=\{(a,b,c):a,b\in\mathbb Z\}$, and augments a cell's planar state with a coordinate $Z$ taking the values $+$, $-$ or $=$. North, south, east and west are the horizontal neighbors; top and bottom are the two vertical neighbors. The paper states the following local tests (pp. 711–712):

- An $=$ cell requires $=$ to its east, west, top and bottom.
- A $+$ cell requires $+$ to its east, west and top, and $=$ to its north and south.
- A $-$ cell requires $-$ to its east, west and bottom, and $=$ to its north and south.
- A solid cell with tile $\alpha_i$ requires a sign ($+$ or $-$) at that cell and solid cells with tile $\alpha_i$ directly above and below.
- A solid $+$ cell with tile $\beta_i$ requires tile $\beta_i$ one step west of its bottom neighbor if that site is solid and has sign $+$.
- A solid $-$ cell with tile $\beta_i$ requires tile $\beta_i$ one step west of its top neighbor if that site is solid and has sign $+$, as printed.

A violation in the neighborhood of a solid cell surrounded only by solid cells erases that cell to $(0,=)$. Otherwise the paper specifies the horizontal $G_{\langle i\rangle}$ behavior. This differs from the [canonical lift](canonical-lift-preserves-sensitivity.md), whose neighborhood never uses vertical neighbors. The paper describes the purpose of the extra coordinate as distinguishing the simulated inputs in successive planes; its Figure 6 depicts the intended alignment of the start tiles.

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §6, pp. 711–712 (the six local constraints, Figure 6 and the erasure rule following Lemma 7); also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2).
