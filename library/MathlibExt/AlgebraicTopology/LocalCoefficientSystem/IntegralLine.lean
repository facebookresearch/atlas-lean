/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.Final.Type
import Mathlib.CategoryTheory.Limits.Shapes.SingleObj
import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Sections of an integral rank-one local system after change of coefficients

At a chosen point of a path-connected space, sections evaluate to all coefficients if every
loop preserves the integral generator, or to the elements killed by two if a loop reverses it.
The transport maps are those of the given local system; sign transport is a conclusion, not
an extra hypothesis.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3, pp. 235–236,
  the description of sections of the orientation system and the proof of Theorem 3.26(a,b).
  See also §3.H, Example 3H.3, p. 329, for the two automorphisms of an infinite cyclic fibre.
  Page numbers here are those of that edition.
-/

@[expose] public noncomputable section

open CategoryTheory Function ModuleCat TensorProduct
open scoped ChangeOfRings

namespace LocalCoefficientSystem.IntegralLine

universe u v w

variable {X : Type u} [TopologicalSpace X] (L : FundamentalGroupoid X ⥤ ModuleCat.{v} ℤ)
variable (R : Type w) [CommRing R] {x : X} (e : ℤ ≃ₗ[ℤ] L.obj (.mk x))

abbrev withCoefficients := L ⋙ ModuleCat.extendScalars (Int.castRingHom R)

-- A coefficient r corresponds to r tensored with the chosen integral generator.
def fibreBasis (e : ℤ ≃ₗ[ℤ] L.obj (.mk x)) : R ≃ₗ[R] (withCoefficients L R).obj (.mk x) := by
  letI : Module ℤ R := Module.compHom R (Int.castRingHom R)
  letI : Algebra ℤ R := (Int.castRingHom R).toAlgebra
  letI : SMul ℤ R := (Module.compHom R (Int.castRingHom R)).toSMul
  letI : IsScalarTower ℤ R R := IsScalarTower.of_compHom ℤ R R
  exact (AlgebraTensorModule.rid ℤ R R).symm.trans (e.baseChange ℤ R _ _)

lemma fibreBasis_apply (r : R) :
    fibreBasis L R e r = r ⊗ₜ[ℤ, Int.castRingHom R] (e 1) := rfl

/-- **Evaluation of a section in a local generator.**
Let $L$ be an integral local system on $X$, with a chosen generator of an infinite cyclic fibre
at $x$. For a commutative ring $R$ with identity, a section of $R\otimes_{\mathbb Z} L$ is a
family of fibre elements preserved by every path transport. Evaluation sends a section to the
coefficient of its value at $x$ in the chosen generator, and is $R$-linear.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 235–236, for sections of the manifold orientation system. The
formulation for integral local systems with a chosen fibre generator is derived here. -/
def evaluation (e : ℤ ≃ₗ[ℤ] L.obj (.mk x)) :
    ModuleCat.sectionsSubmodule (withCoefficients L R) →ₗ[R] R :=
  (fibreBasis L R e).symm.toLinearMap.comp
    ((LinearMap.proj (FundamentalGroupoid.mk x)).comp (ModuleCat.sectionsSubmodule _).subtype)

lemma evaluation_apply (s : ModuleCat.sectionsSubmodule (withCoefficients L R)) :
    evaluation L R e s = (fibreBasis L R e).symm (s.val (.mk x)) := rfl

private lemma loop_sign (g : FundamentalGroup X x) :
    L.map g.toArrow (e 1) = e 1 ∨ L.map g.toArrow (e 1) = -(e 1) := by
  let f := (L.mapIso (asIso g.toArrow)).toLinearEquiv
  let h := (e.trans (f.trans e.symm)).toAddEquiv
  have app : e (h 1) = L.map g.toArrow (e 1) := e.apply_symm_apply _
  rcases Int.addEquiv_eq_refl_or_neg h with he | he
  · left; rw [← app, he]; rfl
  · right; rw [← app, he]; exact map_neg e 1

variable [PathConnectedSpace X]

private def fixedEquiv {S : Type*} [Ring S] (F : FundamentalGroupoid X ⥤ ModuleCat.{v} S)
    (x : X) : ModuleCat.sectionsSubmodule F ≃
      {a : F.obj (.mk x) // ∀ g : FundamentalGroup X x, F.map g.toArrow a = a} := by
  let P := F ⋙ forget (ModuleCat S)
  let i := (basedLoopsEquivalence x).functor
  let J := i ⋙ P
  exact (Functor.sectionsEquivOfInitial i P).trans
    (Limits.SingleObj.Types.sections.equivFixedPoints J)

-- Evaluation at one fibre point is the underlying map of the fixed-point equivalence.
private lemma fixedEquiv_apply {S : Type*} [Ring S] (F : FundamentalGroupoid X ⥤ ModuleCat.{v} S)
    (x : X) (s : ModuleCat.sectionsSubmodule F) : (fixedEquiv F x s).val = s.val (.mk x) := rfl

/-- **A parallel section is determined by one value.**
For an integral local system on a path-connected space, choose an identification of the fibre
at $x$ with $\mathbb Z$. After extending scalars to any commutative ring $R$ with identity,
evaluation of parallel sections in this coordinate is injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Theorem 3.26, p. 236, for determination of a section of the
orientation system by its value at one point. The local-system version is derived here. -/
theorem evaluation_injective : Injective (evaluation L R e) := by
  intro s t h
  exact (fixedEquiv (withCoefficients L R) x).injective
    (Subtype.ext ((fibreBasis L R e).symm.injective h))

omit [PathConnectedSpace X] in
private lemma transport_of_neg {g : FundamentalGroup X x}
    (h : L.map g.toArrow (e 1) = -(e 1)) (r : R) :
    (withCoefficients L R).map g.toArrow (fibreBasis L R e r) = fibreBasis L R e (-r) := by
  rw [fibreBasis_apply, fibreBasis_apply]
  let _ : Module ℤ R := Module.compHom R (Int.castRingHom R)
  change r ⊗ₜ[ℤ] (L.map g.toArrow (e 1)) = (-r) ⊗ₜ[ℤ] e 1
  rw [h]
  exact (TensorProduct.tmul_neg _ _).trans (TensorProduct.neg_tmul _ _).symm

/-- **Which coefficients extend to a parallel section.**
Let $L$ be an integral local system on a path-connected space, and choose a generator $u$ of
its infinite cyclic fibre at $x$. Let $R$ be a commutative ring with identity. Which values
$r\otimes u$ occur at $x$ for parallel sections of $R\otimes_{\mathbb Z}L$? If every loop
preserves $u$, every $r\in R$ occurs. If a loop reverses $u$, the values are precisely those
with $r+r=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 235–236, for sections of the orientation system in the proof of
Theorem 3.26(a,b). The computation for any integral rank-one local system is derived here. -/
theorem mem_range_evaluation_iff (r : R) : r ∈ LinearMap.range (evaluation L R e) ↔
    ∀ g : FundamentalGroup X x, L.map g.toArrow (e 1) = -(e 1) → r + r = 0 := by
  let F := withCoefficients L R
  have hr : r ∈ LinearMap.range (evaluation L R e) ↔
      ∀ g : FundamentalGroup X x, F.map g.toArrow (fibreBasis L R e r) = fibreBasis L R e r := by
    constructor
    · rintro ⟨s, rfl⟩ g
      rw [evaluation_apply, LinearEquiv.apply_symm_apply]
      exact s.property g.toArrow
    · intro h
      let z := (fixedEquiv F x).symm ⟨fibreBasis L R e r, h⟩
      refine ⟨z, ?_⟩
      rw [evaluation_apply, ← fixedEquiv_apply F x z]
      simp [z]
  rw [hr]
  constructor
  · intro h g hg
    have he := (transport_of_neg L R e hg r).symm.trans (h g)
    exact neg_eq_iff_add_eq_zero.mp ((fibreBasis L R e).injective he)
  · intro h g
    rcases loop_sign L e g with he | he
    · rw [fibreBasis_apply]
      exact congrArg (fun m => r ⊗ₜ[ℤ, Int.castRingHom R] m) he
    · exact (transport_of_neg L R e he r).trans (congrArg _ (neg_eq_iff_add_eq_zero.mpr (h g he)))

private lemma basisAt_iff (s : ModuleCat.sectionsSubmodule (withCoefficients L R)) :
    (∀ y : X, Bijective (fun a : R => a • s.val (.mk y))) ↔ IsUnit (evaluation L R e s) := by
  let F := withCoefficients L R
  have hb : (fun a : R => a • s.val (.mk x)) =
      fibreBasis L R e ∘ (fun a : R => a * evaluation L R e s) := by
    funext a; simp only [Function.comp_apply, ← smul_eq_mul, map_smul, evaluation_apply,
      LinearEquiv.apply_symm_apply]
  rw [IsUnit.isUnit_iff_mulRight_bijective]
  constructor
  · intro h
    have := h x
    rw [hb] at this
    exact ((fibreBasis L R e).bijective.of_comp_iff' _).mp this
  · intro h y
    let p : FundamentalGroupoid.mk x ⟶ .mk y := ⟦PathConnectedSpace.somePath x y⟧
    let f := (F.mapIso (asIso p)).toLinearEquiv
    have hy : (fun a : R => a • s.val (.mk y)) = f ∘ (fun a : R => a • s.val (.mk x)) := by
      funext a
      change _ = f (a • _)
      rw [map_smul, show f (s.val (.mk x)) = s.val (.mk y) from s.property p]
    rw [hy, hb]
    exact f.bijective.comp ((fibreBasis L R e).bijective.comp h)

/-- **When a parallel section generates every fibre.**
For an integral local system on a path-connected space, choose a generator $u$ of an infinite
cyclic fibre. After extending scalars to a commutative ring $R$ with identity, a parallel section
which is a basis at every point exists exactly when either no loop at the chosen point reverses
$u$ or $2=0$ in $R$. The zero ring is included.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 235, for the possible coefficient rings for orientations of manifolds.
The criterion for a supplied integral rank-one local system is derived here. -/
theorem exists_basis_section_iff :
    (∃ s : ModuleCat.sectionsSubmodule (withCoefficients L R),
      ∀ y : X, Bijective (fun a : R => a • s.val (.mk y))) ↔
    (¬∃ g : FundamentalGroup X x, L.map g.toArrow (e 1) = -(e 1)) ∨ (2 : R) = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    refine or_iff_not_imp_left.mpr fun hr => ?_
    obtain ⟨g, hg⟩ := not_not.mp hr
    have hu := (basisAt_iff L R e s).mp hs
    have hz := (mem_range_evaluation_iff L R e _).mp ⟨s, rfl⟩ g hg
    exact hu.mul_left_injective (by simpa only [two_mul, zero_mul] using hz)
  · intro h
    have h1 : (1 : R) ∈ LinearMap.range (evaluation L R e) := by
      apply (mem_range_evaluation_iff L R e _).mpr
      intro g hg
      rcases h with hn | hz
      · exact (hn ⟨g, hg⟩).elim
      · simpa only [one_add_one_eq_two] using hz
    obtain ⟨s, hs⟩ := h1
    exact ⟨s, (basisAt_iff L R e s).mpr (hs ▸ isUnit_one)⟩

/-- **Existence of a basis section of a local system.**
A system $F$ of modules over a commutative ring $R$ on a space $X$ admits a basis section
if there exists a family $(s_y)_{y\in X}$ preserved by every path transport such that, for
all $y\in X$, the map $a\mapsto a s_y$ is a bijection from $R$ to $F_y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 235, for a section with generator values in the orientation system.
The formulation for arbitrary module-valued local systems is used here. -/
abbrev HasBasisSection {S : Type*} [CommRing S] (F : FundamentalGroupoid X ⥤ ModuleCat.{v} S) :=
  ∃ s : ModuleCat.sectionsSubmodule F, ∀ y : X, Bijective (fun a : S => a • s.val (.mk y))

omit [PathConnectedSpace X] in
private lemma basisSection_mapIso {S : Type*} [CommRing S]
    {F G : FundamentalGroupoid X ⥤ ModuleCat.{v} S} (i : F ≅ G) :
    HasBasisSection F → HasBasisSection G := by
  rintro ⟨s, hs⟩
  let t := (Functor.sectionsFunctor _).map (Functor.whiskerRight i.hom (forget _)) s
  refine ⟨t, fun y => ?_⟩
  let j := (i.app (.mk y)).toLinearEquiv
  have eq : (fun a : S => a • t.val (.mk y)) = j ∘ (fun a : S => a • s.val (.mk y)) :=
    funext fun a => (j.map_smul a _).symm
  rw [eq]; exact j.bijective.comp (hs y)

/-- **Change of coefficient ring for a basis section.**
Let $L$ be an integral local system on a path-connected space with an infinite cyclic fibre at
one point. For a commutative ring $R$ with identity, $R\otimes_{\mathbb Z} L$ has a parallel
section generating each fibre freely if and only if $L$ has such an integral section or $2=0$
in $R$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 235, for change of coefficients in manifold orientations. The statement
for a supplied integral local system is derived here. -/
theorem hasBasisSection_iff_integral_or_two_eq_zero (e : ℤ ≃ₗ[ℤ] L.obj (.mk x)) :
    HasBasisSection (withCoefficients L R) ↔
    HasBasisSection L ∨ (2 : R) = 0 := by
  let i : withCoefficients L ℤ ≅ L := by
    unfold withCoefficients; rw [Int.castRingHom_int]
    exact Functor.isoWhiskerLeft L (ModuleCat.extendScalarsId ℤ) ≪≫ L.rightUnitor
  have hi : HasBasisSection (withCoefficients L ℤ) ↔ HasBasisSection L :=
    ⟨basisSection_mapIso i, basisSection_mapIso i.symm⟩
  have hz : HasBasisSection L ↔ ¬∃ g : FundamentalGroup X x, L.map g.toArrow (e 1) = -(e 1) := by
    rw [← hi]; exact (exists_basis_section_iff L ℤ e).trans (or_iff_left (by decide))
  exact (exists_basis_section_iff L R e).trans (or_congr hz.symm Iff.rfl)

end LocalCoefficientSystem.IntegralLine
