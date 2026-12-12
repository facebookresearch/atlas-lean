# Color flips at obscured Robinson crosses

The two-cross flips start at order 2 in the two-color Robinson hierarchy. At each order from 2 onward, a macro-tile is eligible for a flip when both of its designated bicolored crosses are obscured. Distinct macro-tiles use disjoint pairs of sites. At a fixed positive Bernoulli parameter, the proof of Proposition 3.1 tosses independent fair coins for the eligible flips and averages the resulting laws over clean tilings.

The construction task includes the sites and boundary symbols left fixed by each flip and the limiting random coloring. It also requires the spatial-frequency argument: two distant bumpy corners have independent opportunities to flip below the first macro-tile they share. As the separation grows, the order of that common macro-tile tends to infinity. Use the resulting decorrelation and the pointwise ergodic theorem on the bumpy-corner sublattice to obtain almost-sure frequencies of one half red and one half black **among the corners**. A fair marginal at one corner is not the spatial-frequency assertion.

For the machine simulations, track the scale at which a blue–green square is first available and the differences visible when clean and noisy macro-tiles align or fail to align. These are the color-flip arguments reused in §5.

## Depends on

- [The red–black Robinson tile set](red-black-robinson-tiles.md)
- [Invariant measures with Bernoulli noise](bernoulli-noise-model/bernoulli-noisy-measures.md)
- [Besicovitch distance between invariant measures](bernoulli-noise-model/besicovitch-distance-of-measures.md)

## Proof depends on

- [Second Borel–Cantelli lemma](../../../../Probability/foundations/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Sources

- L. Gayral and M. Sablik, [“Arithmetical Hierarchy of the Besicovitch-Stability of Noisy Tilings”](https://doi.org/10.1007/s00224-023-10142-y), *Theory of Computing Systems* 67 (2023), 1209–1240, proof of Proposition 3.1 (pp. 1215–1217), Figure 4, proof of Proposition 5.6, Remark 5.1 and proof of Lemma 5.9.
