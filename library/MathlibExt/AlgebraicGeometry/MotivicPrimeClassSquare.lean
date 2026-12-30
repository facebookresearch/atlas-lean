/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCanonicalPowerBetaPrimeC
public import MathlibExt.AlgebraicGeometry.MotivicPowerCoefficients
public import MathlibExt.AlgebraicGeometry.MotivicPowerSuspensions
import MathlibExt.AlgebraicGeometry.MotivicCupSquare
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The square of the based prime class for an odd prime

Over a perfect field $k$ and for an odd prime $ℓ$ invertible in $k$, take the given motivic
interface and independent affine/Tate comparison data, a geometric approximation of $BS_ℓ$ with its
base point and global Thom class of the permutation cokernel bundle, and integral Bockstein data.
If $c$ is a based lift of the integral Euler class, then $c ∪ c = 0$ in the mod-$ℓ$ motivic
cohomology of $BS_ℓ$.

## Proof outline

The theorem follows from a general fact on cup squares (part 6): for the cup product given by a
symmetric bilinear map of coefficients, the square of a class of degree `p` in the reduced motivic
cohomology of a pointed space `X` is `(-1) ^ p` times itself.

This fact rests on two homotopies for the exchange of the two factors of a tensor product of
complexes, with its Koszul sign (part 1). The diagonal of `X` followed by the exchange is homotopic
to the diagonal, because the Alexander–Whitney map is symmetric up to homotopy (part 4). The
exchange followed by the product `A(q) ⊗ A(q) ⟶ A'(q + q)` of motivic complexes is homotopic to this
product (part 5), because the permutations of the coordinates of a reduced torus act by their signs
up to homotopy (parts 2 and 3). The shift of both factors by `p` gives the sign `(-1) ^ p`.

The proof works over any field `k`, with the motivic interface data of the statement and these
hypotheses on them:

* the tensor product of Nisnevich sheaves is additive in both variables;
* finite correspondences form a preadditive category for the addition of cycles, in which taking
  graphs is functorial (`CorrespondenceLaws`, `CorrespondenceAdditivity`), and external products of
  cycles define a bifunctor on it (`CorrespondenceProductModel`);
* the comparison map from the derived to the ordinary tensor product of the reduced free complexes
  of two pointed spaces is always an isomorphism (`IsFreeTensorComparison`).

It uses neither that `k` is perfect, nor that `ℓ` is invertible in `k`, nor the affine comparison
data `CanonicalAffineSource`.

Parts 1 to 5 are in the folder `MotivicCupSquare/Internal`. The statements named there, unless they
are private, are in the namespace `MathlibExt.AlgebraicGeometry.MotivicCupSquare.Internal`.

### 1. The exchange of the factors of a tensor product of complexes (`TotalSwap`)

An exchange `F ⊗ H ⟶ H ⊗ F` of the factors of the tensor product of Nisnevich sheaves, natural in
both variables, induces a map `K ⊗ L ⟶ L ⊗ K` for complexes, with the Koszul signs (`totalSwap`,
`ι_totalSwap`). It is compatible with the extension by zero of complexes indexed by `ℕ` to complexes
indexed by `ℤ` (`totalSwap_negativeTensor`). On `K⟦a⟧ ⊗ K⟦a⟧`, identified with `(K ⊗ K)⟦a + a⟧`, it
is `(-1) ^ (a * a)` times the shift of the exchange on `K ⊗ K` (`totalSwap_tensorShiftIso`). Parts 5
and 6 use both properties.

### 2. Finite correspondences (`FiniteTransfers`, `ExternalProducts`)

Finite correspondences are integer combinations of generators, and a generator is determined by its
support: two generators with nested supports are equal (`generator_eq_of_support_subset`, in
`FiniteTransfers`). Part 3 needs three main results, the first one from `FiniteTransfers` and the
other two from `ExternalProducts`.

* `exists_transfer`: let `m : W ⟶ B` be a finite surjective morphism of integral smooth schemes, of
  residue degree at most `2` at the generic point of `W`, and let `s` be an involution of `W` over
  `B` which moves a point of the underlying space of `W`. If two points of `W` with values in the
  same field and with the same image in `B` are always equal or exchanged by `s`, then `m` followed
  by some finite correspondence from `B` to `W` is the sum of the identity and of `s`.
* `exists_crossing`: if `X` is integral, a finite correspondence `c` from `W × X` to `Y` gives
  additive maps, natural in `V`, from the finite correspondences `V ⟶ X` to those `W × V ⟶ Y`. At a
  rational point of `W`, that is a morphism to `W` from a scheme isomorphic to the base, the value
  at `z` is `z` followed by the restriction of `c` to this point.
* `composeCycles_externalCycles_swap`: if `X × X` is integral and `z` and `w` are finite
  correspondences from `U` to `X`, then, along a morphism to `U × U` with equal coordinates, the
  external product `w × z` is `z × w` followed by the exchange of the factors of `X × X`.

### 3. Permutations of the coordinates of a torus (`TorusTransposition`, `TorusPermutations`)

Let `T` be a torus and `Δ¹` the algebraic interval. In `TorusTransposition`, for two distinct
coordinates of `T`, `exists_transposition_deformation` gives a finite correspondence from `Δ¹ × T`
to `T`. At one end of `Δ¹` it is the sum of the identity and of the transposition of the two
coordinates. At the other end it is the sum of two endomorphisms of `T` given by maps of the set of
coordinates which are not surjective (`coordinateMap`). It is a deformation over `Δ¹` of the
morphism from `T` given by the sum and the product of the two coordinates and by the other
coordinates, followed by the finite correspondence which `exists_transfer` gives for this morphism.

The rest of this part is in `TorusPermutations`. The reduced torus is the quotient of the presheaf
with transfers represented by `T` by the images of the insertions of a unit coordinate. In it, a
finite correspondence followed by one of the last two endomorphisms has class zero. As `T` is
integral, `exists_crossing` applies to the finite correspondences to `T`, and it passes to the
reduced torus because the projection to this quotient has a section
(`exists_reducedSection`, private). So, on the simplicial presheaf `U ↦ F(Δᵐ × U)`, where `F` is the
reduced torus, the sum of the identity and of the transposition is simplicially homotopic to zero
(`nonempty_transpositionHomotopy`, private). It follows that, on the alternating complex of the
singular simplicial sheaf of the reduced torus, each permutation of the coordinates is chain
homotopic to the multiplication by its sign (`nonempty_homotopy_singularPerm`, private).

Part 5 uses two statements. With `q + q` coordinates, this sheaf has an endomorphism which exchanges
the two factors of the classes of products of cycles and which, on the alternating complex, is chain
homotopic to the multiplication by the sign of the exchange of the two blocks of `q` coordinates
(`exists_exchange_homotopic_sign`); the first property comes from
`composeCycles_externalCycles_swap`, as the product of two tori is integral. Every section of the
reduced torus is the class of a finite correspondence to the torus (`torusClass_surjective`).

### 4. The Alexander–Whitney map (`AlexanderWhitney`)

The Alexander–Whitney map of two simplicial Nisnevich sheaves `F` and `H`, from the alternating
complex of `F ⊗ H` to the tensor product of those of `F` and `H`, uses the front faces of `F` and
the back faces of `H`. Let `τ` be an exchange of the factors of the tensor product of sheaves which
is natural in both variables and its own inverse. By `nonempty_homotopy_alexanderWhitney`, this map
is chain homotopic to the exchange `τ` in each degree, followed by the Alexander–Whitney map of `H`
and `F` and by the `totalSwap` of `τ`. Part 6 applies this to the diagonal of a pointed space, which
is symmetric before passing to chains when `τ` also sends the tensor of two sections `x` and `y` to
that of `y` and `x`, as the exchange of part 5 does.

### 5. The product of the motivic complexes (`CoefficientCommutativity`, `BlockExchange`)

Let `A(q)` be the motivic complex of integer weight `q` with coefficients in an abelian group `A`.
In `CoefficientCommutativity`, `exists_exchange` gives an exchange `τ` of the factors of the tensor
product of sheaves which is natural in both variables, is its own inverse and sends the tensor of
two sections `x` and `y` to that of `y` and `x`. For every symmetric bilinear map `A ⊗ A ⟶ A'`, the
`totalSwap` of `τ` followed by the product `A(q) ⊗ A(q) ⟶ A'(q + q)` is chain homotopic to the
product.

For `q ≥ 0`, the product comes from the shuffle map of the singular complexes, followed by the
product of cycles. The shuffle map commutes with the exchange (`shuffle_simplicialSwap`, private).
By `torusClass_surjective`, the classes of finite correspondences generate the singular sheaves, so
on the product of cycles the exchange is given by the endomorphism of part 3, hence up to homotopy
by the sign of the exchange of two blocks of `q` coordinates. This sign is `(-1) ^ (q * q)`
(`sign_blockExchange`, the statement of `BlockExchange`), and it cancels the one which part 1 gives
for the shift of both factors by `-q`. For `q < 0` the product is zero. Part 6 also uses that an
integer which annihilates `A` annihilates the identity of `A(q)` (`zsmul_id_weightFunctor`).

### 6. The cup square (`MotivicCupSquare`)

Let `C(X)` be the reduced free complex of a pointed space `X`, let `τ` be the exchange of part 5,
let `u` be a class of bidegree `(p, q)` on `X` with coefficients in `A`, and take the cup product
given by a symmetric bilinear map `A ⊗ A ⟶ A'`. The square `u ∪ u` is the map `C(X) ⟶ C(X) ⊗ C(X)`
given by the diagonal, followed by the inverse of the comparison map from the derived tensor
product, by `u ⊗ u`, by the comparison map and by the product on `A(q)⟦p⟧ ⊗ A(q)⟦p⟧`. Insert the
exchange of the two factors before this product.

* By part 4, by the values of `τ` on tensors of sections (part 5), and by part 1 for the extension
  by zero, the first map followed by `totalSwap` is chain homotopic to the first map
  (`reducedDiagonalHomotopy`, private).
* On derived tensor products the exchange, defined on K-flat resolutions, is natural for all
  morphisms of the derived category (`derivedTensorMap_derivedSwap`, private), so it moves across
  `u ⊗ u`, whose factors are equal. The comparison map takes it to `totalSwap`
  (`derivedSwap_tensorComparison`, private).
* By part 5, as the bilinear map is symmetric, and by part 1 for the shifts, `totalSwap` followed by
  the product on `A(q)⟦p⟧ ⊗ A(q)⟦p⟧` is `(-1) ^ p` times this product in the derived category
  (`Q_map_totalSwap_shifted`, private).

This proves three theorems, in the namespace `MathlibExt.AlgebraicGeometry.MotivicCupSquare`.

* `cup_self`: for this cup product, given by a symmetric bilinear map `A ⊗ A ⟶ A'`, the square
  `u ∪ u` is `(-1) ^ p` times itself.
* `cup_self_eq_zero`: if moreover `p` is odd and an odd integer annihilates `A'`, then `u ∪ u = 0`,
  because both `2` and this integer annihilate `u ∪ u`.
* `cupRing_self_eq_zero`: the case of a class of odd degree with coefficients in a commutative ring
  of odd characteristic.

### 7. The class `c` (this module)

The class `c` has bidegree `(2ℓ - 3, ℓ - 1)`, so its degree is odd, and its coefficient ring `ℤ/ℓ`
has characteristic `ℓ`, which is odd because `ℓ` is a prime other than `2`. So `odd_prime_c_square`
is `cupRing_self_eq_zero` for the class underlying `c`. The other two properties of `c`, on its
integral Bockstein and on its value at the base point, are not used.

## References

The result is due to V. Voevodsky, and it is formalized here:
[V. Voevodsky, *Reduced power operations in motivic cohomology*
(§6, v1)][Voevodsky2001ReducedPowerOperations] (not read; unverified).
This formalization makes no claim of independence or priority.
-/

set_option autoImplicit false

public section

namespace WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels
open MotivicRealizationComparisons MotivicAffineQuotientModels MotivicAffineTateComparisons
open MotivicCycleProducts MotivicTensorOperations MotivicCohomologyProducts MotivicPointedProducts
open GeneralMotivicBundleThom MotivicFinitePermutationModels
open MotivicGeometricClassifyingSpaces MotivicPrimeClassGeometry MotivicPrimeClasses
open MotivicBocksteinModels MotivicTorusClassModels

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R₀ : RepresentableSystem D₀ G₀} {S₀ : TransferSheafificationModel D₀ G₀}
  (T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀))
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀) (S := S₀) T N)
  (I : KInjectiveResolutionSystem k) (Q : PointedSimplicialModuleFunctor k)
  (F : ReducedFreeNisSystem k) (J : ReducedFreeAdjunction F Q)
  (Msec : ModuleSectionSystem Q)
  (V : AffineTateMapSystem (N := N) (B := B) (I := I) (Q := Q))
  (T₀ : AffineThomCycleSections (D₀ := D₀) (G := G₀) (P := P)
    (A := A) (R := R₀) (N := N) (Q := Q) (M := Msec))
  {J₀ : TorusConcatenation A}
  {M₀ : SingularCycleProduct (S := S₀) N T J₀} {EZ : EilenbergZilberModel N}
  {V₀ : NegativeTensorComparison N}
  (K₀ : CoefficientMultiplicationSystem N T B M₀ EZ V₀)
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)
  (S : DerivedTensorShifts N F₀ D) (M₁ : ReducedSmashComultiplication N F)
  (hF : IsFreeTensorComparison N F₀ D F)
  (Kt : PointedTateProducts N B I Q F J K₀ F₀ D S M₁ hF)
  (Et : AffineCycleProduct (D := D₀) (G := G₀) (P := P) (A := A) (R := R₀) N Q E Msec)
  (O : MotivicTateThomModels.TorusOpenAffine (P := P) (A := A))
  (Raff : MotivicTateThomModels.RelativeA1CofiberSource O)
  (Caff : MotivicCofiberComparisons.CofiberChainSource F
    (MotivicTateThomModels.relativeTorusMap O))
  (Lt : TorusCycleLinearization (S := S₀) T F)
  (Zi : IntegerCoefficientInclusions (N := N) (T := T) (B := B))
  {ell : ℕ} [Fact ell.Prime]
  [Gprime : ConstantGroupGeometry (k := k) (H := Equiv.Perm (Fin ell))]
  {G : GeometricApproximation (k := k) (H := Equiv.Perm (Fin ell))}
  (Eprime : PrimeThomDiagram G) (point : BasedApproximation P G)
  (t : GlobalPrimeThomClass N B I Q F J V T₀ Eprime)
  (delta : CoefficientConeSource B (integralSequence ell) (primeWeight ell))
  (c : BasedIntegralLift N B I Q F J V T₀ Eprime point t delta)

/-- $c^2 = 0$ for odd $ℓ$ (Voevodsky, §6): over a perfect field $k$, for an odd prime $ℓ$ invertible
in $k$ and the given motivic interface data (whose comparison maps
$\mathbb{Z}_{tr}(\mathbb{A}^m)/\mathbb{Z}_{tr}(\mathbb{A}^m - 0) \otimes M \to K(M(m), 2m)$ are
assumed to be motivic weak equivalences, natural in $M$, multiplicative and normalized in rank one),
the based class `c` (for a base point, a universal Thom class `t` and integral Bockstein data
`delta`: a class in $\tilde H^{2ℓ-3, ℓ-1}(BS_ℓ, \mathbb Z/ℓ)$ whose integral Bockstein is the
pullback of `t` along the zero section and whose pullback to the base point vanishes) satisfies
$c ∪ c = 0$ in the mod-$ℓ$ motivic cohomology of $BS_ℓ$. -/
theorem odd_prime_c_square [PerfectField k]
    (independentCanonicalAffineSource : CanonicalAffineSource N B I Q F J V T₀ K₀ F₀ D S M₁ hF
      Kt Et O Raff Caff Lt Zi) (hchar : (ell : k) ≠ 0) (hodd : ell ≠ 2) :
    cupRing N B K₀ F₀ D S F M₁ hF (ULift.{1} (ZMod ell)) (geometricClassifyingSpace G)
      (cDegree ell) (primeWeight ell) (cDegree ell) (primeWeight ell) c.value c.value = 0 := by
  -- The square vanishes for every class of this degree and weight.
  have _source := independentCanonicalAffineSource
  have _characteristic := hchar
  exact MotivicCupSquare.cupRing_self_eq_zero N B K₀ F₀ D S F M₁ hF (ULift.{1} (ZMod ell)) ell
    ((Fact.out : ell.Prime).odd_of_ne_two hodd) (geometricClassifyingSpace G) (cDegree ell)
    (primeWeight ell) ⟨primeWeight ell - 1, by simp only [cDegree, dDegree]; ring⟩ c.value

end WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted
