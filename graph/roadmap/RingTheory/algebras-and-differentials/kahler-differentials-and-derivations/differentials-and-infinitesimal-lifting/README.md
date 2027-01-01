# Kahler differentials and infinitesimal lifting

The module of Kähler differentials $\Omega_{S/R}$ of an algebra, smooth algebras, the Jacobian criterion over a field and the local
structure of smooth and étale algebras, by standard smooth and standard étale algebras. Further results on differentials of particular algebras
are in [Kähler differentials](../k-hler-differentials/README.md), and finite étale algebras over
fields in [Étale algebras and the trace form](../../norms-traces-and-discriminants/tale-algebras-and-the-trace-form/README.md).

- [Module of Kähler differentials](module-of-kahler-differentials.md)
- [Derivations and square-zero lifts](derivations-and-square-zero-lifts/README.md)
- [Smooth algebra](smooth-algebra.md)
- [Finite-order differential operators and modules of principal parts](differential-operators-and-principal-parts/README.md)
- [Jacobian criterion for smoothness over a field](jacobian-criterion-over-a-field.md)
- [Standard smooth algebra](standard-smooth-algebra.md)
- [Smooth algebras are locally standard smooth](smooth-algebras-are-locally-standard-smooth.md)
- [Standard étale algebras are étale](standard-etale-algebras-are-etale.md)
- [Étale algebras are locally standard étale](etale-algebras-are-locally-standard-etale.md)
- [Prime spectrum and residue fields of a ring](prime-spectrum-of-a-ring.md) — the Zariski topology, principal opens, and residue fields at primes.
- [Krull dimension of a scheme at a point](krull-dimension-at-a-point.md) — the minimum Krull dimension of an open neighborhood.
- [Kähler differentials of a standard smooth algebra](differentials-of-a-standard-smooth-algebra.md) — the variables outside an invertible Jacobian block give a basis.
- [Relative global complete intersection](relative-global-complete-intersection.md)
- [Dimension of a relative global complete intersection over a field](relative-global-complete-intersection-dimension.md) — a witnessing presentation gives dimension equal to the number of variables minus the number of equations at every point.

## Cotangent complexes and deformation obstructions

For a commutative ring map $R\to A$, the [resolution complex](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-complex.md)
puts simplicial degree $n$ in cochain degree $-n$. The questions below ask
how to pass from a chosen resolution to $L_{A/R}$, recover Kähler
differentials in degree zero and use higher relations to study lifts.
In the [rational derived Harrison comparison](../../../../CategoryTheory/homological-algebra/complexes-and-homology/hochschild-cyclic-and-mixed-complexes/shuffle-hodge-harrison-methods.md),
the proposed comparison for an $A$-module $M$ pairs Harrison degree
$n\ge 1$ with cotangent homology $D_{n-1}(A/R;M)$ in cochain degree
$1-n$. The resolution questions concern arbitrary commutative rings.

- [The standard simplicial polynomial resolution](standard-polynomial-resolution.md)
- [Normalization and the alternating face complex](moore-normalization.md)
- [Comparison of polynomial cotangent models](cotangent-model-comparison.md)
- [Cotangent maps for commutative squares](cotangent-functoriality.md)
- [The augmentation on zeroth cotangent homology](cotangent-augmentation.md)
- [The cotangent complex of a polynomial algebra](cotangent-polynomial-algebras.md)

### Towers, base change and quotients

- [The transitivity triangle of a tower](cotangent-transitivity.md)
- [Base change to a derived pushout](cotangent-pushout.md)
- [Ordinary base change under Tor independence](cotangent-tor-independent.md)
- [The presentation kernel and the first naive cotangent homology](presentation-kernel.md)
- [Low cotangent homology of a surjection](cotangent-surjection.md)
- [The conormal presentation of the first two degrees](cotangent-conormal-truncation.md)
- [The cotangent complex of a regular quotient](cotangent-regular-quotient.md)

### Coefficients and lifting

- [Cotangent homology and derived derivations with coefficients](cotangent-coefficients.md)
- [Lifts relative to a chosen algebra map](lifts-relative-to-a-chosen-map.md)
- [Framed square-zero extensions and cotangent Ext](cotangent-extension-classes.md)
- [The obstruction to lifting a map across a square-zero surjection](cotangent-lifting-obstruction.md)

For example, the reduction $\mathbb Z/4\to\mathbb Z/2$ is a nonsplit
square-zero extension over $\mathbb Z$, with the kernel framed by
$2\mapsto 1$. The identity of $\mathbb Z/2$ has no lift. See
`MathlibExtTest.SquareZeroZModFour.extension`, `frame_two` and
`no_algebra_section`, and the [natural-number test for nonzero classes](../../conormal-modules-and-cotangent-complexes/framed-square-zero-extensions-and-baer-addition/exalcomm-mk-ne-zero-of-nat-cast.md).
The degree-one obstruction here concerns lifting a **map**. Other
deformation problems require their own coefficient action and degree.

### Sources for cotangent and deformation methods

The following references give the reading list for these questions, not
evidence for the proposed comparisons. The individual pages identify the
precise constructions and special cases used to formulate each question.

- Daniel Quillen, [*On the (co-)homology of commutative rings*](https://doi.org/10.1090/pspum/017/0257068), Proceedings of Symposia in Pure Mathematics, 1970 (not read; unverified).
- Charles A. Weibel, [*An Introduction to Homological Algebra*](https://doi.org/10.1017/CBO9781139644136), Cambridge University Press, 1994, chapters *Simplicial Methods in Homological Algebra* and *Hochschild and Cyclic Homology* (not read; unverified).
- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Smooth Algebras and Other Examples](https://doi.org/10.1007/978-3-662-11389-9_3) (not read; unverified).
- Srikanth B. Iyengar, [*André–Quillen homology of commutative algebras*](https://doi.org/10.1090/conm/436/08410), Contemporary Mathematics, 2007; [lecture preprint](https://arxiv.org/abs/math/0609151) (not read; unverified).

## Standard étale presentations

- [Standard étale presentations](etale-presentation-data/README.md)
