# Cellular automata

A cellular automaton updates every cell of the lattice $\mathbb{Z}^d$ synchronously by one local rule applied to a
finite neighborhood. Its global map is injective exactly when it is bijective, and then its inverse is again a cellular
automaton; by the Garden-of-Eden theorem a cellular automaton with a quiescent state is surjective exactly when it is injective on
finite configurations.
Injectivity and surjectivity are decidable in dimension one and undecidable in dimension two, nilpotency is undecidable in
every dimension, and the elementary rule 110 and the Game of Life are computationally universal. One-dimensional cellular
automata as continuous shift-commuting maps are in
[full shift and cellular automata](../../../Dynamics/topological-symbolic-dynamics/full-shift-and-cellular-automata/README.md).

## Foundations

- [Cellular automata on groups](group-foundations/README.md): configurations, finite patterns, local rules,
  the Curtis–Hedlund–Lyndon theorem, reversibility, and finite witnesses of information loss.

- [The amenable Garden-of-Eden theorem](amenable-garden-of-eden/README.md): Følner sequences, pattern entropy,
  the counting proof of surjectivity iff pre-injectivity, and surjunctivity.

The group conventions specialize to the lattice model below.

## Lattice automata and computation

- [Cellular automata on $\mathbb{Z}^d$](cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](finite-periodic-and-garden-of-eden-configurations.md)
- [Elementary cellular automata and Wolfram numbers](elementary-cellular-automata-and-wolfram-numbers.md)
- [Curtis–Hedlund–Lyndon theorem on $\mathbb{Z}^d$](curtis-hedlund-lyndon-theorem-on-z-d.md)
- [Bijective cellular automata are reversible](bijective-cellular-automata-are-reversible.md)
- [Garden-of-Eden theorem](garden-of-eden-theorem.md)
- [Injective cellular automata are surjective](injective-cellular-automata-are-surjective.md)
- [Injectivity and surjectivity on finite and periodic configurations](injectivity-and-surjectivity-on-finite-and-periodic.md)
- [Injectivity and surjectivity of one-dimensional cellular automata are decidable](injectivity-and-surjectivity-are-decidable-in-dimension-one.md)
- [Injectivity and surjectivity of two-dimensional cellular automata are undecidable](injectivity-and-surjectivity-are-undecidable-in-dimension-two.md)
- [Nilpotency of cellular automata is undecidable](nilpotency-of-cellular-automata-is-undecidable.md)
- [The Game of Life is computationally universal](the-game-of-life-is-computationally-universal.md)
- [Periodic-background input encodings for Rule 110](rule-110-periodic-background-inputs.md)
- [One-dimensional glider systems](one-dimensional-glider-systems.md)
- [Glider packets for the Rule 110 simulation](rule-110-glider-packets.md)
- [Preservation of data spacing in Rule 110 crossings](rule-110-preservation-of-data-spacing.md)
- [Cook's cyclic-tag simulation by Rule 110 gliders](rule-110-cyclic-tag-glider-simulation.md)
- [Rule 110 is universal with periodic-background inputs](rule-110-periodic-background-universality.md)
- [Communication-bounded cellular automata](communication-bounded-cellular-automata/README.md)
- [Conjugacy of cellular automata is undecidable](conjugacy-of-cellular-automata-is-undecidable.md)
- [Stochastic cellular automata and their global functions](stochastic-cellular-automata-and-global-functions.md)
- [Surjectivity is equivalent to preserving the uniform configuration measure](cellular-automaton-surjective-iff-preserves-uniform-measure.md)
- [Surjectivity of cellular automata is undecidable in every fixed dimension at least two](cellular-automaton-surjectivity-undecidable-in-dimension-at-least-two.md)
- [Equality of non-deterministic and stochastic global functions is undecidable in dimension at least two](equality-of-nondeterministic-and-stochastic-global-functions-is-undecidable.md)
- [Equal stochastic global functions have equal non-deterministic global functions](equal-stochastic-global-functions-imply-equal-nondeterministic-global-functions.md)
- [Couplings characterize equality of stochastic global functions](couplings-characterize-equal-stochastic-global-functions.md)
- [Non-deterministic automata with equal stochastic global functions have random alphabets with a common prime factor](random-alphabet-prime-factor-obstruction.md)
- [Noisiness of stochastic cellular automata is undecidable in dimension at least two](stochastic-cellular-automaton-noisiness-is-undecidable.md)
- [Noisiness of correlation-free cellular automata is decidable](correlation-free-cellular-automaton-noisiness-is-decidable.md)
- [White noise and noisiness of squares of correlation-free cellular automata are undecidable in dimension at least two](correlation-free-square-noisiness-is-undecidable.md)
- [Freezing and convergent cellular automata](freezing-and-convergent-cellular-automata/README.md)
- [Whether a periodic configuration has a periodic preimage under the Game of Life is Σ⁰₁-complete](whether-a-periodic-configuration-has-a-periodic.md)
- [Whether a periodic configuration has a preimage under the Game of Life is Π⁰₁-complete](whether-a-periodic-configuration-has-a-preimage.md)
- [Cellular automata on finite graphs](cellular-automata-on-finite-graphs/README.md)
- [Dynamical properties of cellular automata](dynamical-properties-of-cellular-automata/README.md)

- [Memory can include the identity](exists-memory-set-one-mem.md)

- [Dependence on the translated pattern](eq-of-mem-cylinder.md)

- [Enlarge a memory set](mono.md)

- [Right translation](exists-right-translation-subshift.md)

- [Full-shift extension](is-cellular-automaton-iff-exists-full-sh.md)

- [Memory of the identity](is-memory-set-id.md)

- [A rule on an indexed neighborhood](is-memory-set-of-indexed-local-rule.md)

- [Topology of cellular automata](cellular-automaton-topology-wanted.md)

- [Cellular Automaton](cellular-automaton.md)

- [Configuration](configuration.md)

- [Is Nilpotent](is-nilpotent.md)

- [Is Reversible](is-reversible.md)

- [Global Trans](global-trans.md)

- [Shift](shift.md)
