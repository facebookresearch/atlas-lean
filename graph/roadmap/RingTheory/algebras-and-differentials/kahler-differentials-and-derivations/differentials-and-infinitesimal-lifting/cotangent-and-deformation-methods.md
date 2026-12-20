# Cotangent complexes and deformation obstructions

For an arbitrary map R → A of commutative rings, the cotangent complex L_{A/R}
organizes derivations, higher relations, and square-zero extension classes. Its
degree-zero homology recovers Kähler differentials. Higher homology measures
information that the module of differentials alone does not retain.

Use a homological model in nonnegative degrees, or equivalently a cohomological
model in nonpositive degrees. Record this conversion when comparing cotangent
homology with Harrison chains or derived Ext.

## Expansion

### Mathematical dependency scaffold

1. Begin with the universal derivation and a simplicial polynomial R-algebra
   resolution P• → A. Apply the differentials termwise and extend coefficients
   to A to form $\Omega_{P_\bullet/R}\otimes_{P_\bullet}A$.
2. Normalize this simplicial module and compare polynomial resolutions through
   actual resolution maps and homotopies. Construct the resulting cotangent
   object in the derived category.
3. Prove functoriality for commutative squares of ring maps, including identity
   and composition of the coefficient and algebra maps.
4. Construct transitivity and derived base-change maps. Use derived tensor and
   exact triangles to establish their naturality and comparison criteria.
5. Interpret derived Hom from L_{A/R} through derivations and square-zero
   extensions, then formulate lifting obstructions for specified problems.

The [resolution cotangent complex](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-complex.md)
fixes the polynomial-resolution expression and its grading. Model independence
and the derived universal properties must compare those actual complexes.

### Universal properties and computation

The augmentation to $\Omega_{A/R}$ should induce

$$
H_0(L_{A/R})\cong\Omega_{A/R}.
$$

Characterize this map on a differential da and show it agrees with the universal
derivation. For a polynomial algebra, compute the whole cotangent object using
its polynomial generators. For a quotient, construct the conormal map from the
ideal modulo its square and describe the resulting low-degree exact sequence.

A regular quotient has a sharper computation than an arbitrary quotient. State
the regularity and module conditions needed for that computation. The general
definition and transitivity construction retain arbitrary commutative ring maps.

### Transitivity and base change

For R → A → B, construct the triangle

$$
B\otimes_A^{\mathbf L}L_{A/R}\longrightarrow L_{B/R}
\longrightarrow L_{B/A}
\longrightarrow(B\otimes_A^{\mathbf L}L_{A/R})[1].
$$

Identify each arrow through polynomial models and the corresponding universal
derivation. Naturality should hold for diagrams of composable ring maps and be
compatible with their coefficient transport.

For an ordinary pushout $B=A\otimes_R S$, construct the cotangent base-change map and
state the Tor-independence condition needed by its comparison theorem. Derived
pushouts provide a separate general formulation. Comparing a derived pushout
with its ordinary ring requires its own computation hypotheses.

### Square-zero extensions and lifting

For an A-module M, compare square-zero R-algebra extensions of A by M with
Ext¹_A(L_{A/R}, M). Construct the extension class and recover the extension from
it. A split extension corresponds to the zero class, and the space of splittings,
when nonempty, has the derivation group as its translation group.

Given an R-algebra map f: A → C and a square-zero surjection C′ → C, pull back the
extension to A. Its class in Ext¹_A(L_{A/R}, ker(C′ → C)) is the obstruction to
lifting f, with the kernel regarded as an A-module through f. When this class
vanishes, identify the lifts as a torsor for R-derivations into that module.

Other deformation problems can have obstruction groups in different degrees.
Their degree and coefficient action must be derived from the specified problem
and transitivity triangle. They are separate results, rather than consequences
of the phrase “cotangent obstruction.”

### Exit criteria

- Polynomial model comparison gives a functorial cotangent object and a
  characterized augmentation to Kähler differentials.
- Transitivity has actual natural maps and a proved triangle for arbitrary
  composable commutative ring maps.
- Ordinary base change retains its Tor-independence condition; derived base
  change specifies its derived pushout.
- Square-zero extension classes and lifting obstructions have proved inverse
  constructions, with the module action and cohomological degree explicit.
- Computations include polynomial and regular-quotient models and an actual
  nonsplit extension or obstructed lift.

## Depends on

- [The derived category](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/derived-category-of-an-abelian-category/derived-category.md)
- [Derived balanced tensor and tensor–Hom](../../../../CategoryTheory/homological-algebra/complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/derived-balanced-tensor-hom.md)
- [Cochain complexes](../../../../CategoryTheory/homological-algebra/complexes-and-homology/cochain-complex.md)
- [Kähler differentials](module-of-kahler-differentials.md)
- [The polynomial-resolution cotangent complex](../../conormal-modules-and-cotangent-complexes/resolution-cotangent/resolution-cotangent-complex.md)

## Proof depends on

- [Homotopy equivalence](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [The comparison with derived Ext](../../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/linear-yoneda-homology-iso-ext.md)

## Sources

- Daniel Quillen, [*On the (co-)homology of commutative rings*](https://doi.org/10.1090/pspum/017/0257068), Proceedings of Symposia in Pure Mathematics, 1970.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “Simplicial Methods in Homological Algebra” and “Hochschild and Cyclic Homology”.
- Jean-Louis Loday, *Cyclic Homology*, second edition, Springer, 1998, [Smooth Algebras and Other Examples](https://doi.org/10.1007/978-3-662-11389-9_3).
- Srikanth B. Iyengar, [*André–Quillen homology of commutative algebras*](https://doi.org/10.1090/conm/436/08410), Contemporary Mathematics, 2007; [lecture preprint](https://arxiv.org/abs/math/0609151), for cotangent-complex constructions and their computation conditions.
