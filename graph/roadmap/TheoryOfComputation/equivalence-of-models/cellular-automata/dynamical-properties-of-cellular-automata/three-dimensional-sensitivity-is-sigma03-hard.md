# Sensitivity of three-dimensional cellular automata is Σ⁰₃-hard

Use a computable coding of a nonempty finite alphabet, finite neighborhood in $\mathbb Z^3$, and complete finite local rule table. Let $\mathrm{Sens}_3$ be the set of valid codes of automata that are [sensitive to initial conditions](sensitivity-and-equicontinuity-of-cellular-automata.md) on the full configuration space in the product metric. Invalid codes are not members. Then $\mathrm{Sens}_3$ is $\Sigma^0_3$-hard under computable many-one reductions.

In particular, let $W_e$ be the halting domain of the machine at index $e$ in a standard effective enumeration. There is a total computable map from $e$ to a valid rule code $c_e$ such that

$$
\mathbb N\setminus W_e\text{ is finite}\quad\Longleftrightarrow\quad c_e\in\mathrm{Sens}_3.
$$

The supporting construction here takes the finite table of the [planar rectangular-tape reduction](cofinite-halting-reduces-to-planar-sensitivity.md) and applies the [canonical lift](canonical-lift-preserves-sensitivity.md). It is not the [layer-coupled tiling construction](layer-coupled-tiling-construction.md) described in the original 2011 paper. The companion [one-dimensional upper bound](one-dimensional-sensitivity-is-pi02.md) uses the separate centered-blocking-word characterization.

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [The arithmetical class Σₙ](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Computable many-one reductions and completeness](../../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md)

## Proof depends on

- [The cofiniteness index set is Σ⁰₃-complete](../../../degrees-and-hierarchies/arithmetical-hierarchy/cofiniteness-index-set-is-sigma03-complete.md)
- [Cofinite halting reduces to sensitivity of the rectangular-tape automaton](cofinite-halting-reduces-to-planar-sensitivity.md)
- [The canonical lift preserves sensitivity](canonical-lift-preserves-sensitivity.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §2 and the statement of Proposition 12, p. 712; also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2), §§2 and 6.
- T. Favereau and V. Salo, "Descriptive Complexity of Sensitivity of Cellular Automata", in *Cellular Automata and Discrete Complex Systems*, Springer, 2025, pp. 123–138, [doi:10.1007/978-3-032-01570-9_9](https://doi.org/10.1007/978-3-032-01570-9_9); read in [arXiv:2504.05012v2](https://arxiv.org/abs/2504.05012v2), §2, Lemma 9 and the lower-bound part of the proof of Theorem 2 (slicing).
