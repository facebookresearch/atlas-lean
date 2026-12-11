# Reducing nonhalting to tiling the heptagrid

Given a Turing machine $M$ on a semi-infinite tape and finite input data $d$, Margenstern’s construction effectively produces a finite set of marked heptagonal prototiles. The set tiles the hyperbolic plane if $M$ does not halt on $d$. If $M$ halts on $d$, the halting tile prevents the tiling from being completed.

For a machine with $s$ states, $\ell$ tape letters and exactly $I$ instructions, and input data of length $D$ written with those letters, the set in Lemma 18 has $240+7I+12\ell+D$ prototiles.

## Depends on

- [Marked heptagonal tiles and the general tiling problem](marked-heptagonal-tiles.md)
- [Halting of a single-tape machine](../../../computability/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Simulating a Turing machine in red triangles](red-triangle-simulation-construction.md)

## Sources

- Maurice Margenstern, [“The Domino Problem of the Hyperbolic Plane Is Undecidable: New Proof”](https://doi.org/10.25088/ComplexSystems.32.1.19), *Complex Systems* 32(1), 19–56 (2023), §§3.3–3.4, p. 47 (semi-infinite tape, finite initial configuration, and the two halting cases), and §3.6.2, Lemma 18 and the paragraph following it, p. 52 (count and algorithmic reduction). The corresponding count is Lemma 20 in [arXiv:2205.07317v2](https://arxiv.org/abs/2205.07317v2).
