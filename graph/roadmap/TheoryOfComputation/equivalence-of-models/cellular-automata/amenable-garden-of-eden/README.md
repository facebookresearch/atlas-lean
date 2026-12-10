# The amenable Garden-of-Eden theorem

For a cellular automaton on a full shift over a countable amenable group, surjectivity is equivalent to pre-injectivity: no two distinct configurations differing only at finitely many sites have the same image. The proof links a local information-loss witness to a strict loss of pattern entropy. It does not confuse pre-injectivity with injectivity, and it needs no quiescent state.

Start with [group foundations](../group-foundations/README.md), then follow the definitions, counting lemmas and two entropy implications below. The alphabet is always finite and nonempty. Pattern entropy is defined only for nonempty sets, so no argument relies on a value for $\log 0$. All entropy comparisons use one fixed right Følner sequence.

## Følner sets and pattern counts

- [Right Følner sequences](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md)
- [The countable Følner criterion](../../../../GroupTheory/geometric-group-theory/amenable-groups/countable-folner-criterion.md)
- [Finite thickening is negligible along a right Følner sequence](../../../../GroupTheory/geometric-group-theory/amenable-groups/finite-thickening-is-negligible.md)
- [Pattern entropy along a Følner sequence](pattern-entropy.md)
- [Pattern entropy upper bound](folner-pattern-entropy-le-log-card.md)
- [Restrictions of configurations to a finite window](pattern-set.md)
- [Entropy of the full shift](entropy-of-full-shift.md)
- [Cellular automata do not increase pattern entropy](entropy-does-not-increase.md)

## Packing local losses

- [$E$-tilings of groups](../../../../GroupTheory/geometric-group-theory/amenable-groups/separated-covering-sets.md)
- [Existence of $E$-tilings](../../../../GroupTheory/geometric-group-theory/amenable-groups/existence-of-separated-coverings.md)
- [Interior tiles have positive density along a right Følner sequence](../../../../GroupTheory/geometric-group-theory/amenable-groups/positive-density-of-tiles.md)
- [A missing pattern on each tile forces an entropy gap](missing-pattern-entropy-gap.md)
- [Proper nonempty subshifts have an entropy gap](proper-subshift-entropy-gap.md)

## Flagship theorem and consequences

- [Pre-injective cellular automata $A^G\to A^G$ have full-entropy images](pre-injective-images-full-entropy.md)
- [Full-entropy images force pre-injectivity for cellular automata $A^G\to A^G$](full-entropy-images-pre-injective.md)
- [Garden-of-Eden theorem for countable amenable groups](garden-of-eden-amenable-groups.md)
- [Surjunctivity of countable amenable groups](surjunctivity-of-amenable-groups.md)
- [Surjective cellular automata over countable amenable groups cannot increase alphabet size](no-alphabet-increasing-factor.md)

## Related topics

- [The classical lattice Garden-of-Eden theorem](../garden-of-eden-theorem.md) is the quiescent-state formulation on $\mathbb Z^d$.
- [Amenable groups](../../../../GroupTheory/geometric-group-theory/amenable-groups/README.md) supplies the group-theoretic context.
- [Rule 110 universality](../rule-110-is-computationally-universal.md) and [Game of Life universality](../the-game-of-life-is-computationally-universal.md) concern computation, not invertibility or entropy preservation.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §§3–5.
