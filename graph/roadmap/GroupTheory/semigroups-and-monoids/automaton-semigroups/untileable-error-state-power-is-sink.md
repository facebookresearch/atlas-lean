# With no valid tiling, a power of the error state is the sink state

Let $T$ be a finite [NW-deterministic](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) [Wang tile set](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md), and let $\mathcal A_T=(A,\Sigma,\delta,\sigma)$ be the [Mealy automaton of $T$](mealy-automaton-of-a-tile-set.md), with $A=\Sigma=T\sqcup\{\bot\}$. Let $\mathcal A_T^c$ be $\mathcal A_T$ with one more state $c$, where $\sigma(c,y)=\bot$ and $\delta(c,y)=c$ for every letter $y\in\Sigma$. If there is no [valid Wang tiling](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) $t:\mathbb Z^2\to T$, then $\sigma_\bot^m=\sigma_c$ in the [automaton semigroup](automaton-semigroups.md) of $\mathcal A_T^c$ for some integer $m\ge1$.

## Depends on

- [Wang tiles and valid tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)
- [Mealy automaton of a tile set](mealy-automaton-of-a-tile-set.md)
- [Automaton semigroups and monoids](automaton-semigroups.md)

## Proof depends on

- [Compactness criterion for Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)

## Sources

- P. Gillibert, "The finiteness problem for automaton semigroups is undecidable", *International Journal of Algebra and Computation* 24 (2014), no. 1, 1–9, doi:10.1142/S0218196714500015; read as arXiv:1304.2295v2, <https://arxiv.org/abs/1304.2295v2>: the Claim in the proof of Lemma 3.12, and the proof of Corollary 3.14.
