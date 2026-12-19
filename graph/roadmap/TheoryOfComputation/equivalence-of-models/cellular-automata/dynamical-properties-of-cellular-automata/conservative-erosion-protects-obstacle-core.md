# Conservative erosion preserves the core of a valid square obstacle

Let $\tau$ be a tile set and let $x$ be a configuration of the [conservative-erosion automaton $G_\tau$](conservative-erosion-automaton.md) with only finitely many solid cells. Suppose $x$ contains a valid $n\times n$ square obstacle centered at $z_0$, where $n$ is odd and $n\ge7$. Here a valid obstacle consists of solid states with the arrow-coordinate marker $\bot$ at the center and forms an allowed pattern of $\Sigma_{G,\tau}$. For every $t\in\mathbb N$, the central $(n-4)\times(n-4)$ square is present in $G_\tau^t(x)$ with the same states and center $z_0$.

The protected square is the inner square, not the original boundary: the proof uses that its cells initially see valid neighborhoods, so after one step their inside regions remain valid even when cells in the exterior region are erased.

## Depends on

- [The conservative-erosion automaton of a tile set](conservative-erosion-automaton.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §4.2, the definition of a valid square obstacle and Lemma 5(2) with its proof; also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2).
