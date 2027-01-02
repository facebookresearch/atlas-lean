/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.FieldTheory.Perfect
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.RingHom.QuasiFinite

/-!
# Finiteness of the relative normalization

Let `p : X ⟶ Y` be a quasi-compact and quasi-separated morphism locally of finite type, where `Y` is
locally of finite type over a perfect field and `X` is reduced. The relative normalization of `Y` in
`X` is then finite over `Y`. Mathlib shows that this morphism is integral, for any quasi-compact and
quasi-separated `p`.

Mathlib also has Zariski's main theorem in the form that a separated quasi-finite morphism of finite
type factors as an open immersion into the relative normalization followed by an integral morphism.
In the setting above, the second morphism is finite.

## Main results

* `MathlibExt.AlgebraicGeometry.FiniteRelativeNormalization.finite`: the relative normalization of
  `Y` in `X` is finite over `Y`.
* `MathlibExt.AlgebraicGeometry.FiniteRelativeNormalization.compactify`: if `p` is also separated
  and locally quasi-finite, it is a dominant open immersion followed by a finite morphism.

## Proof

It suffices to show that for a finitely generated algebra `A` over a perfect field `k` and a reduced
finitely generated `A`-algebra `B`, the integral closure of `A` in `B` is a finite `A`-module.

* Let `A` be integrally closed with fraction field `K`, and let `L` be a finite extension of `K`.
  Over the separable closure `E` of `K` in `L`, Mathlib's trace argument applies. A power of
  Frobenius maps `L` into `E`, hence embeds the integral closure of `A` in `L` into the one in `E`.
  This is linear over a power of the Frobenius of `A`, which is finite because `k` is perfect.
* Noether normalization extends this to every finitely generated `A` and every field `L`
  quasi-finite over `A`.
* If `B` is a domain, map it to the residue field `L` of a closed point of the generic fibre of `B`
  over the image of `A`. The kernel contains no nonzero element integral over `A`, so the integral
  closure of `A` in `B` embeds into the one in `L`.
* A reduced `B` embeds into the product of its quotients by the finitely many minimal primes.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV: Étude locale des schémas et des morphismes
  de schémas, Seconde partie*, Publ. Math. IHÉS 24 (1965), 5–231 (not read; unverified).
* A. Grothendieck, *Éléments de géométrie algébrique IV: Étude locale des schémas et des morphismes
  de schémas, Troisième partie*, Publ. Math. IHÉS 28 (1966), 5–255 (not read; unverified).
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.FiniteRelativeNormalization

open CategoryTheory Limits Opposite
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open scoped TensorProduct

universe u v

/-! ### Finite field extensions of the fraction field -/

section Frobenius

/-- Over a Noetherian ring, finiteness descends along an injective ring map to a finite algebra. -/
private theorem finite_of_comp_injective {A B C : Type*} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) (hg : Function.Injective g)
    (h : (g.comp f).Finite) : f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Module.Finite A C := RingHom.finite_algebraMap.mp h
  let a : B →ₐ[A] C := { g with commutes' := fun _ => rfl }
  exact RingHom.finite_algebraMap.mpr (Module.Finite.of_injective a.toLinearMap hg)

variable (k R : Type u) [Field k] [PerfectField k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R]

include k in
/-- The iterated Frobenius maps of a finitely generated algebra over a perfect field are finite. -/
private theorem frobenius_finite (p n : ℕ) [ExpChar k p] [ExpChar R p] :
    (iterateFrobenius R p n).Finite := by
  have hi : (iterateFrobenius R p n).IsIntegral := by
    intro x
    let f := iterateFrobenius R p n
    let := f.toAlgebra
    change IsIntegral R x
    exact IsIntegral.of_pow (pow_pos (expChar_pos R p) n)
      (show IsIntegral R (algebraMap R R x) from isIntegral_algebraMap)
  apply hi.to_finite
  have hs : Function.Surjective (iterateFrobenius k p n) := (bijective_iterateFrobenius k p n).2
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k R)
  have eq : (iterateFrobenius R p n).comp (algebraMap k R) =
      (algebraMap k R).comp (iterateFrobenius k p n) :=
    RingHom.ext fun x => ((algebraMap k R).map_iterateFrobenius p x n).symm
  rw [eq]
  exact (RingHom.finiteType_algebraMap.mpr ‹_›).comp (RingHom.FiniteType.of_surjective _ hs)

open IsPurelyInseparable

variable (K L : Type u) [Field K] [Field L] [Algebra R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]

include k in
/-- An integrally closed domain finitely generated over a perfect field has finite integral closure
in every finite extension of its fraction field, separable or not. -/
private theorem finite_extension [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R K] :
    Module.Finite R (integralClosure R L) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let E := separableClosure K L
  let p := ringExpChar k
  have : ExpChar R p := expChar_of_injective_algebraMap (algebraMap k R).injective p
  have : ExpChar K p := expChar_of_injective_algebraMap (IsFractionRing.injective R K) p
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap K E).injective p
  have : Module.Finite R (integralClosure R E) := IsIntegralClosure.finite R K E _
  have : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply R K L, IsScalarTower.algebraMap_apply R K E]
    exact IsScalarTower.algebraMap_apply K E L _
  let n := exponent E L
  let g := IsPurelyInseparable.iterateFrobenius E L p le_rfl
  let f := g.comp (integralClosure R L).val.toRingHom
  have hf (x : integralClosure R L) : f x ∈ integralClosure R E := by
    apply isIntegral_algebraMap_iff (R := R) (B := L) |>.mp
    change IsIntegral R (algebraMap E L (g x.val))
    rw [IsPurelyInseparable.algebraMap_iterateFrobenius]
    exact (show IsIntegral R x.val from x.property).pow _
  let d := f.codRestrict (integralClosure R E) hf
  have hd : Function.Injective d := by
    intro x y h
    exact Subtype.ext (g.injective (congrArg Subtype.val h))
  apply RingHom.finite_algebraMap.mp
  apply finite_of_comp_injective _ d hd
  have he : d.comp (algebraMap R (integralClosure R L)) =
      (algebraMap R (integralClosure R E)).comp (_root_.iterateFrobenius R p n) := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change g (algebraMap R L x) = algebraMap R E (x ^ p ^ n)
    rw [IsScalarTower.algebraMap_apply R E L, map_pow]
    exact IsPurelyInseparable.iterateFrobenius_algebraMap L p le_rfl _
  rw [he]
  exact (RingHom.finite_algebraMap.mpr ‹_›).comp (frobenius_finite k R p n)

end Frobenius

/-! ### Quasi-finite field algebras -/

section QuasiFinite

variable (k A L : Type u) [Field k] [PerfectField k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Field L] [Algebra A L] [Algebra.QuasiFinite A L]

include k in
/-- The case of `finite_of_field` where `A` embeds into `L`. -/
private theorem finite_of_field_aux [IsDomain A] [FaithfulSMul A L] :
    Module.Finite A (integralClosure A L) := by
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let : Algebra R A := f.toRingHom.toAlgebra
  let : Algebra R L := ((algebraMap A L).comp f.toRingHom).toAlgebra
  have : IsScalarTower R A L := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite R A := RingHom.finite_algebraMap.mp hfin
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).mpr
    ((FaithfulSMul.algebraMap_injective A L).comp hf)
  have : Algebra.QuasiFinite R L := Algebra.QuasiFinite.trans R A L
  let K := FractionRing R
  let : Algebra K L := FractionRing.liftAlgebra R L
  have : IsScalarTower R K L := FractionRing.isScalarTower_liftAlgebra R L
  have : Algebra.QuasiFinite K L := Algebra.QuasiFinite.of_restrictScalars R K L
  have : Module.Finite K L := Module.Finite.of_quasiFinite
  have := finite_extension k R K L
  have hi (x : integralClosure A L) : x.val ∈ integralClosure R L :=
    isIntegral_trans x.val (show IsIntegral A x.val from x.property)
  let B := integralClosure A L
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  let i : B →ₐ[R] integralClosure R L :=
    { B.val.toRingHom.codRestrict (integralClosure R L) hi with commutes' := fun _ => rfl }
  have : Module.Finite R B := Module.Finite.of_injective i.toLinearMap
    (fun _ _ h => Subtype.ext (congrArg (fun x : integralClosure R L => x.val) h))
  exact Module.Finite.of_restrictScalars_finite R A B

include k in
/-- A finitely generated algebra over a perfect field has finite integral closure in every field
quasi-finite over it. -/
private theorem finite_of_field : Module.Finite A (integralClosure A L) := by
  let : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq' rfl
  let f := IsScalarTower.toAlgHom k A L
  let R := f.range
  let : Algebra A R := f.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType k R := Algebra.FiniteType.of_surjective _ f.rangeRestrict_surjective
  have : Algebra.QuasiFinite R L := Algebra.QuasiFinite.of_restrictScalars A _ _
  have : Module.Finite A R := RingHom.finite_algebraMap.mp
    (RingHom.Finite.of_surjective _ f.rangeRestrict_surjective)
  have : Module.Finite R (integralClosure R L) := finite_of_field_aux k R L
  let B := integralClosure R L
  let : Algebra A B := ((algebraMap R B).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite A B := Module.Finite.trans R B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hi (x : integralClosure A L) : x.val ∈ B :=
    (show IsIntegral A x.val from x.property).tower_top
  let i : integralClosure A L →ₐ[A] B :=
    { (integralClosure A L).val.toRingHom.codRestrict B hi with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective i.toLinearMap
    (fun _ _ he => Subtype.ext (congrArg (fun x : B => x.val) he))

end QuasiFinite

/-! ### Jointly injective families -/

section Joint

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Over a Noetherian ring, finiteness of the integral closure in `B` follows from finiteness of the
integral closures in the targets of finitely many jointly injective algebra maps from `B`. -/
private theorem finite_of_jointly_injective [IsNoetherianRing A] {I : Type v} [Finite I]
    (S : I → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)] (f : ∀ i, B →ₐ[A] S i)
    (hinj : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (h : ∀ i, Module.Finite A (integralClosure A (S i))) :
    Module.Finite A (integralClosure A B) := by
  let g (i : I) : integralClosure A B →ₐ[A] integralClosure A (S i) :=
    ((f i).comp (integralClosure A B).val).codRestrict _ fun x =>
      IsIntegral.map (f i) (show IsIntegral A x.val from x.property)
  let l := LinearMap.pi fun i => (g i).toLinearMap
  refine Module.Finite.of_injective l fun x y he => Subtype.ext (hinj _ _ fun i => ?_)
  exact congrArg (fun z : integralClosure A (S i) => z.val) (congrFun he i)

end Joint

/-! ### Reduced algebras of finite type -/

section Specialization

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]

/-- A domain `B` finitely generated over `A` has a map to a field quasi-finite over `A` whose kernel
has the same contraction to `A` as the zero ideal. -/
private theorem exists_quasiFinite_field [IsDomain B] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra A L) (_ : Algebra.QuasiFinite A L) (f : B →ₐ[A] L),
      (RingHom.ker f).under A = (⊥ : Ideal B).under A := by
  let p := (⊥ : Ideal B).under A
  have : p.IsPrime := Ideal.comap_isPrime _ _
  let K := p.ResidueField
  let R := p.Fiber B
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨PrimeSpectrum.primesOverOrderIsoFiber A B p ⟨⊥, inferInstance, ⟨rfl⟩⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let L := R ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Algebra.FiniteType K L := Algebra.FiniteType.quotient K m
  have : Module.Finite K L := finite_of_finite_type_of_isJacobsonRing K L
  have : Algebra.QuasiFinite A L := Algebra.QuasiFinite.trans A K L
  let g : B →ₐ[A] R := Algebra.TensorProduct.includeRight
  let f := (Ideal.Quotient.mkₐ A m).comp g
  refine ⟨L, inferInstance, inferInstance, inferInstance, f, ?_⟩
  ext x
  change f (algebraMap A B x) = 0 ↔ x ∈ p
  rw [f.commutes, IsScalarTower.algebraMap_apply A K L,
    map_eq_zero_iff _ (algebraMap K L).injective]
  exact Ideal.algebraMap_residueField_eq_zero

variable (k : Type u) [Field k] [PerfectField k] [Algebra k A] [Algebra.FiniteType k A]

include k in
/-- The case of `finite_integralClosure` where `B` is a domain. -/
private theorem finite_integralClosure_of_isDomain [IsDomain B] :
    Module.Finite A (integralClosure A B) := by
  obtain ⟨L, _, _, _, f, h⟩ := exists_quasiFinite_field A B
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := finite_of_field k A L
  let g : integralClosure A B →ₐ[A] integralClosure A L :=
    (f.comp (integralClosure A B).val).codRestrict _ fun x =>
      IsIntegral.map f (show IsIntegral A x.val from x.property)
  apply Module.Finite.of_injective g.toLinearMap
  intro x y he
  have hz : f x.val = f y.val := congrArg (fun z : integralClosure A L => z.val) he
  apply Subtype.ext
  by_contra hn
  have hd : x.val - y.val ∈ RingHom.ker f := RingHom.mem_ker.mpr (by rwa [map_sub, sub_eq_zero])
  have hi : IsIntegral A (x.val - y.val) := (x - y).property
  exact (Ideal.under_lt_under_of_integral_mem_sdiff (I := (⊥ : Ideal B)) (J := RingHom.ker f)
    bot_le ⟨hd, sub_ne_zero.mpr hn⟩ hi).ne h.symm

include k in
/-- A finitely generated algebra `A` over a perfect field has finite integral closure in every
reduced finitely generated `A`-algebra. -/
private theorem finite_integralClosure [_root_.IsReduced B] :
    Module.Finite A (integralClosure A B) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have : Finite (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  refine finite_of_jointly_injective (fun P : minimalPrimes B => B ⧸ P.val)
    (fun P => Ideal.Quotient.mkₐ A P.val) ?_ ?_
  · intro x y h
    have he : x - y ∈ sInf (⊥ : Ideal B).minimalPrimes :=
      Ideal.mem_sInf.mpr fun P hP => Ideal.Quotient.eq.mp (h ⟨P, hP⟩)
    rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at he
    exact sub_eq_zero.mp he
  · intro P
    have : P.val.IsPrime := P.property.1.1
    have := Algebra.FiniteType.quotient A P.val
    exact finite_integralClosure_of_isDomain A (B ⧸ P.val) k

end Specialization

/-! ### Relative normalization -/

section Schemes

variable {X Y : Scheme.{u}} {k : Type u} [Field k] [PerfectField k]
    (p : X ⟶ Y) [QuasiCompact p] [QuasiSeparated p]
    [LocallyOfFiniteType p] [IsReduced X] (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType b]

omit [IsReduced X] [PerfectField k] in
/-- Sections over an affine open of a scheme locally of finite type over a field form a finitely
generated algebra over that field. -/
private theorem finite_type (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {V : X.Opens}
    (hV : IsAffineOpen V) : ∃ _ : Algebra k Γ(X, V), Algebra.FiniteType k Γ(X, V) := by
  let g := (ΓSpecIso (.of k)).inv
  let a := f.appLE ⊤ V (by simp)
  have hg : g.hom.FiniteType := RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso g).2
  have ha : a.hom.FiniteType := f.finiteType_appLE (isAffineOpen_top _) hV (by simp)
  let l : Algebra k Γ(X, V) := (a.hom.comp g.hom).toAlgebra
  exact ⟨l, RingHom.finiteType_algebraMap.mp (ha.comp hg)⟩

omit [QuasiSeparated p] in
include b in
/-- Finiteness of the relative normalization over one affine open, in terms of sections. -/
private theorem integral_sections {U : Y.Opens} (hU : IsAffineOpen U) :
    let := (p.app U).hom.toAlgebra
    Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, p ⁻¹ᵁ U)) := by
  let V := p ⁻¹ᵁ U
  let := (p.app U).hom.toAlgebra
  obtain ⟨I, hI, e⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (p.isCompact_preimage hU.isCompact)
  have := hI.to_subtype
  let W (i : I) : X.Opens := i.1
  have hw (i : I) : IsAffineOpen (W i) := i.1.2
  have he (i : I) : W i ≤ V := (le_biSup (fun i : X.affineOpens => (i : X.Opens)) i.2).trans e.ge
  have hcov (x : X) (hx : x ∈ V) : ∃ i, x ∈ W i := by
    have hx' : x ∈ ⨆ i ∈ I, (i : X.Opens) := e.le hx
    simpa [W] using hx'
  let S : I → Type u := fun i => Γ(X, W i)
  let a (i : I) := (p.appLE U (W i) (he i)).hom
  let (i : I) : CommRing (S i) := inferInstanceAs (CommRing Γ(X, W i))
  let (i : I) : Algebra Γ(Y, U) (S i) := (a i).toAlgebra
  let r (i : I) := X.presheaf.map (homOfLE (he i)).op
  let f (i : I) : Γ(X, V) →ₐ[Γ(Y, U)] S i := { (r i).hom with
    commutes' := fun x => by
      have eq : p.app U ≫ r i = p.appLE U (W i) (he i) := by
        rw [Hom.app_eq_appLE, Hom.appLE_map]
      exact congrArg (fun m => m.hom x) eq }
  obtain ⟨_, hft⟩ := finite_type b hU
  have : IsNoetherianRing Γ(Y, U) := Algebra.FiniteType.isNoetherianRing k _
  apply finite_of_jointly_injective S f
  · intro x y h
    apply TopCat.Presheaf.IsSheaf.section_ext (F := X.presheaf) X.sheaf.property (U := op V)
    intro z hz
    obtain ⟨i, hi⟩ := hcov z hz
    exact ⟨W i, he i, hi, h i⟩
  · intro i
    have : Algebra.FiniteType Γ(Y, U) (S i) := RingHom.finiteType_algebraMap.mp
      (p.finiteType_appLE hU (hw i) (he i))
    have : _root_.IsReduced (S i) := IsReduced.component_reduced (W i)
    exact finite_integralClosure _ _ k

include b in
/-- **Finiteness of the relative normalization.** Let $k$ be a perfect field, $Y$ a scheme locally
of finite type over $k$, $X$ a reduced scheme and $p \colon X \to Y$ a quasi-compact and
quasi-separated morphism locally of finite type. Let $Y'$ be the relative normalization of $Y$ in
$X$: over an affine open $U \subseteq Y$ it is the spectrum of the integral closure of
$\mathcal{O}_Y(U)$ in $\mathcal{O}_X(p^{-1}(U))$. Then the morphism $Y' \to Y$ is finite.

Source: A. Grothendieck, *Éléments de géométrie algébrique IV: Étude locale des schémas et des
morphismes de schémas, Seconde partie*, Publ. Math. IHÉS 24 (1965), 5–231 (not read; unverified).
Formalized here. -/
public theorem finite : IsFinite p.fromNormalization := by
  constructor
  intro U hU
  let := (p.app U).hom.toAlgebra
  have hi := integral_sections p b hU
  rw [p.fromNormalization_app hU, CommRingCat.hom_comp]
  exact (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (p.normalizationObjIso hU).inv).2).comp
    (RingHom.finite_algebraMap.mpr hi)

omit [QuasiSeparated p] in
include b in
/-- **Zariski's main theorem with a finite second factor.** Let $k$ be a perfect field, $Y$ a scheme
locally of finite type over $k$, $X$ a reduced scheme and $p \colon X \to Y$ a separated,
quasi-compact and locally quasi-finite morphism locally of finite type. Then there are a scheme $Z$,
an open immersion $j \colon X \to Z$ with dense image and a finite morphism $q \colon Z \to Y$ such
that $p = q \circ j$.

Source: A. Grothendieck, *Éléments de géométrie algébrique IV: Étude locale des schémas et des
morphismes de schémas, Troisième partie*, Publ. Math. IHÉS 28 (1966), 5–255 (not read; unverified).
Formalized here. -/
public theorem compactify [LocallyQuasiFinite p] [IsSeparated p] :
    ∃ (Z : Scheme.{u}) (j : X ⟶ Z) (q : Z ⟶ Y), IsOpenImmersion j ∧ IsDominant j ∧
      IsFinite q ∧ j ≫ q = p :=
  ⟨p.normalization, p.toNormalization, p.fromNormalization, inferInstance, inferInstance,
    finite p b, p.toNormalization_fromNormalization⟩

end Schemes

end MathlibExt.AlgebraicGeometry.FiniteRelativeNormalization
