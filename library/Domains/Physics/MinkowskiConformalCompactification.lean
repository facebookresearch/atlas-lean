/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.FinCases
import MathlibExt.Geometry.Manifold.Instances.RealProjectiveSpace
import MathlibExt.Geometry.Manifold.LocalDiffeomorphOfBijectiveMFDeriv
import MathlibExt.Geometry.Manifold.SmoothCoveringMap

/-!
# Conformal compactification of Minkowski space

Proves the conformal compactification of Minkowski space via affine charts on the projective null
quadric and its double cover by `S¹ × S³`.

## References

* [R. Penrose, *Republication of: Conformal treatment of infinity*
  (pp. 901–922)][penrose2011conformal]
* [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 2*
  (ch. 9)][penroseRindler1986spinors2]
* [S. A. Huggett and K. P. Tod, *An Introduction to Twistor Theory*][huggettTod1994twistor]
* [A. Jadczyk, *Conformally Compactified Minkowski Space: A Re-Examination with Emphasis on the
  Double Cover and Conformal Infinity* (§§6.6–6.7)][jadczyk2026compactified]
* [T. Adamo, *Lectures on twistor theory* (§2.3)][adamo2018twistor]
-/

open scoped Manifold ContDiff LinearAlgebra.Projectivization
open Metric (sphere)

namespace WantedExt.Physics

-- Named proofs of the side conditions of the `Fin 4` and `Fin 6` numerals and the real numeral
-- `2` below, so that the public definitions mention these public theorems rather than private
-- auxiliary proofs.
public theorem neZero_four : NeZero (4 : ℕ) := ⟨by decide⟩
public theorem neZero_six : NeZero (6 : ℕ) := ⟨by decide⟩
public theorem atLeastTwo_two : Nat.AtLeastTwo 2 := ⟨le_refl 2⟩

attribute [local instance 2000] neZero_four neZero_six atLeastTwo_two

/-- Minkowski space `ℝ^{1,3}`, as a smooth manifold with its standard structure. -/
public abbrev Minkowski := EuclideanSpace ℝ (Fin 4)

/-- The ambient space `ℝ^{2,4} = ℝ^{1,3} ⊕ ℝ^2`, with coordinates `(x, U, V)`. -/
public abbrev Ambient := Fin 6 → ℝ

/-- The Minkowski quadratic form `η(x, x) = t^2 - x_1^2 - x_2^2 - x_3^2`. -/
public noncomputable def minkowskiQuad (x : Minkowski) : ℝ :=
  (x 0) ^ 2 - (x 1) ^ 2 - (x 2) ^ 2 - (x 3) ^ 2

/-- The Minkowski bilinear form `η(x, y) = x_0 y_0 - x_1 y_1 - x_2 y_2 - x_3 y_3`. -/
public noncomputable def minkowskiBilin (x y : Minkowski) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The standard Minkowski bilinear form `x_0 y_0 - x_1 y_1 - x_2 y_2 - x_3 y_3` on
`Fin 4 → ℝ`, used for signatures. -/
public noncomputable def stdBilin (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The quadratic form `q(x, U, V) = η(x, x) - U * V` of signature `(2, 4)`. -/
public noncomputable def ambientQuad (X : Ambient) : ℝ :=
  (X 0) ^ 2 - (X 1) ^ 2 - (X 2) ^ 2 - (X 3) ^ 2 - X 4 * X 5

/-- The polarization `B(X, Y) = η(x, y) - (U * V' + U' * V) / 2` of `q`. -/
public noncomputable def ambientBilin (X Y : Ambient) : ℝ :=
  X 0 * Y 0 - X 1 * Y 1 - X 2 * Y 2 - X 3 * Y 3 - 1 / 2 * (X 4 * Y 5 + X 5 * Y 4)

/-- Ambient coordinates `(x, U, V)` from Minkowski coordinates and two scalars. -/
public noncomputable def repvec (x : Minkowski) (U V : ℝ) : Ambient :=
  ![x 0, x 1, x 2, x 3, U, V]

/-- The coordinate representative `(x, 1, η(x, x))` of `ι(x)`. -/
public noncomputable def iotaRep (x : Minkowski) : Ambient :=
  repvec x 1 (minkowskiQuad x)

/-- The projective null quadric `Q = {[X] ∈ ℝP^5 : q(X) = 0}`. -/
public noncomputable def nullQuadric : Set (ℙ ℝ Ambient) :=
  {p | ∃ X : Ambient, ∃ _hX : X ≠ 0, Projectivization.mk ℝ X _hX = p ∧ ambientQuad X = 0}

-- The representative `(x, 1, η(x, x))` is nonzero.
public theorem iotaRep_ne_zero (x : Minkowski) : iotaRep x ≠ 0 := by
  intro h
  have h4 := congrFun h 4
  simp [iotaRep, repvec] at h4

-- The point `[x : 1 : η(x, x)]` lies on the null quadric.
public theorem iota_mem (x : Minkowski) :
    Projectivization.mk ℝ (iotaRep x) (iotaRep_ne_zero x) ∈ nullQuadric := by
  refine ⟨iotaRep x, iotaRep_ne_zero x, rfl, ?_⟩
  simp [iotaRep, repvec, ambientQuad, minkowskiQuad]

/-- The map `ι(x) = [x : 1 : η(x, x)]` from Minkowski space into `Q`. -/
public noncomputable def iota (x : Minkowski) : ↥nullQuadric :=
  ⟨Projectivization.mk ℝ (iotaRep x) (iotaRep_ne_zero x), iota_mem x⟩

/-- Points `[X], [Y]` of `Q` are null separated when `B(X, Y) = 0`. -/
public noncomputable def NullSeparated (p r : ℙ ℝ Ambient) : Prop :=
  ∃ X : Ambient, ∃ _hX : X ≠ 0, ∃ Y : Ambient, ∃ _hY : Y ≠ 0,
    Projectivization.mk ℝ X _hX = p ∧ Projectivization.mk ℝ Y _hY = r ∧
    ambientBilin X Y = 0

-- The representative `(0, 0, 1)` of the point at infinity is nonzero.
public theorem repvec_zero_zero_one_ne_zero : repvec 0 0 1 ≠ 0 := by
  intro h
  have h5 := congrFun h 5
  simp [repvec] at h5

/-- The point at infinity `[0 : 0 : 1]`. -/
public noncomputable def pointAtInfinity : ℙ ℝ Ambient :=
  Projectivization.mk ℝ (repvec 0 0 1) repvec_zero_zero_one_ne_zero

/-- The set `{U ≠ 0}` of projective points with a representative of nonzero `U`. -/
public noncomputable def U_nonzero : Set (ℙ ℝ Ambient) :=
  {q | ∃ X : Ambient, ∃ _hX : X ≠ 0, Projectivization.mk ℝ X _hX = q ∧ X 4 ≠ 0}

/-- The antipodal map on `S^1`. -/
public noncomputable def sphereNeg1 (x : ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  -x

/-- The antipodal map on `S^3`. -/
public noncomputable def sphereNeg3 (x : ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  -x

/-- The product `S^1 × S^3`. -/
public abbrev S1xS3 :=
  ↥(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The diagonal antipodal map on `S^1 × S^3`. -/
public noncomputable def antipode (p : S1xS3) : S1xS3 :=
  (sphereNeg1 p.1, sphereNeg3 p.2)

-- The antipodal relation on `S^1 × S^3` is an equivalence relation.
public theorem antipodal_equivalence :
    Equivalence (fun x y : S1xS3 => x = y ∨ x = antipode y) :=
    have hinv : ∀ p : S1xS3, antipode (antipode p) = p := fun p =>
      Prod.ext (Subtype.ext (neg_neg _)) (Subtype.ext (neg_neg _))
    ⟨fun x => Or.inl rfl,
     fun h => h.elim (fun heq => Or.inl heq.symm) (fun hxy => Or.inr (by
       have h2 := congrArg antipode hxy
       rw [hinv] at h2
       exact h2.symm)),
     fun h1 h2 => by
       rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
       · exact Or.inl rfl
       · exact Or.inr h2
       · exact Or.inr h1
       · left
         have h3 := congrArg antipode h2
         rw [hinv] at h3
         exact h1.trans h3⟩

/-- The antipodal relation on `S^1 × S^3`, identifying `x` with `-x`. -/
public noncomputable def antipodalSetoid : Setoid S1xS3 where
  r := fun x y => x = y ∨ x = antipode y
  iseqv := antipodal_equivalence

/-- The quotient `(S^1 × S^3)/{±1}` by the diagonal antipodal map. -/
public abbrev AntipodalQuot := Quotient antipodalSetoid

/-- A pointwise bilinear form on the tangent spaces of a 4-manifold. -/
@[expose] public noncomputable def TangentBilin (Q' : Type) [TopologicalSpace Q']
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q'] :=
  (p : Q') → (TangentSpace (𝓡 4) p →ₗ[ℝ] TangentSpace (𝓡 4) p →ₗ[ℝ] ℝ)

/-- A bilinear form has Minkowski signature when equivalent to the standard one. -/
public noncomputable def HasMinkowskiSignature {E : Type} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  ∃ e : E ≃ₗ[ℝ] (Fin 4 → ℝ), ∀ v w, B v w = stdBilin (e v) (e w)

/-- The linear equivalence of `ℝ^{2,4}` given by an invertible `6 × 6` matrix. -/
public noncomputable def equivOf (g : GL (Fin 6) ℝ) : Ambient ≃ₗ[ℝ] Ambient :=
  (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

-- The identity preserves `B`.
public theorem o24_one_mem :
    ∀ X Y, ambientBilin (equivOf 1 X) (equivOf 1 Y) = ambientBilin X Y := by
  intro X Y
  simp [equivOf]

-- Products of matrices preserving `B` preserve `B`.
public theorem o24_mul_mem {a b : GL (Fin 6) ℝ}
    (ha : ∀ X Y, ambientBilin (equivOf a X) (equivOf a Y) = ambientBilin X Y)
    (hb : ∀ X Y, ambientBilin (equivOf b X) (equivOf b Y) = ambientBilin X Y) :
    ∀ X Y, ambientBilin (equivOf (a * b) X) (equivOf (a * b) Y) = ambientBilin X Y := by
  intro X Y
  have hmul : equivOf (a * b) = equivOf a * equivOf b := by
    simp [equivOf, map_mul, LinearMap.GeneralLinearGroup.toLinearEquiv_mul]
  rw [hmul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact (ha _ _).trans (hb _ _)

-- Inverses of matrices preserving `B` preserve `B`.
public theorem o24_inv_mem {a : GL (Fin 6) ℝ}
    (ha : ∀ X Y, ambientBilin (equivOf a X) (equivOf a Y) = ambientBilin X Y) :
    ∀ X Y, ambientBilin (equivOf a⁻¹ X) (equivOf a⁻¹ Y) = ambientBilin X Y := by
  intro X Y
  have hinv : equivOf a⁻¹ = (equivOf a).symm := by
    simp only [equivOf, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
    rfl
  have h := ha ((equivOf a).symm X) ((equivOf a).symm Y)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  rw [hinv]
  exact h.symm

/-- The group `O(2,4)` of invertible matrices preserving `B`, with the subspace topology. -/
public noncomputable def O24 : Subgroup (GL (Fin 6) ℝ) where
  carrier := {g | ∀ X Y, ambientBilin (equivOf g X) (equivOf g Y) = ambientBilin X Y}
  one_mem' := o24_one_mem
  mul_mem' := o24_mul_mem
  inv_mem' := o24_inv_mem

-- The linear map of an element of `O(2,4)` is injective.
public theorem o24_injective (g : O24) :
    Function.Injective (equivOf g.1 : Ambient →ₗ[ℝ] Ambient) :=
  (equivOf g.1).injective

-- An element of `O(2,4)` maps the null quadric to itself.
public theorem o24Act_mem (g : O24) (p : ↥nullQuadric) :
    Projectivization.map (equivOf g.1 : Ambient →ₗ[ℝ] Ambient) (o24_injective g) p.1 ∈
      nullQuadric := by
  obtain ⟨X, hX, heq, hq⟩ := p.2
  have hne : equivOf g.1 X ≠ 0 := by
    intro h0
    apply hX
    have h1 : (equivOf g.1).symm (equivOf g.1 X) = (equivOf g.1).symm 0 := by rw [h0]
    simpa using h1
  refine ⟨equivOf g.1 X, hne, ?_, ?_⟩
  · rw [← heq, Projectivization.map_mk]
    rfl
  · have hB := g.2 X X
    have hquad : ∀ Z : Ambient, ambientQuad Z = ambientBilin Z Z := by
      intro Z
      simp [ambientQuad, ambientBilin]
      ring
    rw [hquad, hB, ← hquad, hq]

/-- The action of `O(2,4)` on `Q` induced by its linear action. -/
public noncomputable def o24Act (g : O24) (p : ↥nullQuadric) : ↥nullQuadric :=
  ⟨Projectivization.map (equivOf g.1 : Ambient →ₗ[ℝ] Ambient) (o24_injective g) p.1,
    o24Act_mem g p⟩

-- Homogeneous equations and incidence.

open Projectivization

private theorem quad_smul (a : ℝ) (X : Ambient) :
    ambientQuad (a • X) = a ^ 2 * ambientQuad X := by
  simp only [ambientQuad, Pi.smul_apply, smul_eq_mul]
  ring

private theorem bilin_smul (a b : ℝ) (X Y : Ambient) :
    ambientBilin (a • X) (b • Y) = a * b * ambientBilin X Y := by
  simp only [ambientBilin, Pi.smul_apply, smul_eq_mul]
  ring

private theorem quad_add_smul (X Y : Ambient) (a b : ℝ) :
    ambientQuad (a • X + b • Y) = a ^ 2 * ambientQuad X + b ^ 2 * ambientQuad Y +
      2 * a * b * ambientBilin X Y := by
  simp only [ambientQuad, ambientBilin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem mk_mem_quad (X : Ambient) (hX : X ≠ 0) :
    mk ℝ X hX ∈ nullQuadric ↔ ambientQuad X = 0 := by
  constructor
  · rintro ⟨Y, hY, h, hq⟩
    obtain ⟨a, rfl⟩ := (mk_eq_mk_iff ℝ ..).1 h
    change ambientQuad ((a : ℝ) • X) = 0 at hq
    simpa [quad_smul, a.ne_zero] using hq
  · exact fun h ↦ ⟨X, hX, rfl, h⟩

private theorem mk_mem_patch (X : Ambient) (hX : X ≠ 0) :
    mk ℝ X hX ∈ U_nonzero ↔ X 4 ≠ 0 := by
  constructor
  · rintro ⟨Y, hY, h, hU⟩
    obtain ⟨a, rfl⟩ := (mk_eq_mk_iff' ℝ ..).1 h
    exact fun he ↦ hU (by simp [he])
  · exact fun h ↦ ⟨X, hX, rfl, h⟩

private theorem mk_separated (X Y : Ambient) (hX : X ≠ 0) (hY : Y ≠ 0) :
    NullSeparated (mk ℝ X hX) (mk ℝ Y hY) ↔ ambientBilin X Y = 0 := by
  constructor
  · rintro ⟨V, hV, W, hW, hx, hy, hB⟩
    obtain ⟨a, rfl⟩ := (mk_eq_mk_iff ℝ ..).1 hx
    obtain ⟨b, rfl⟩ := (mk_eq_mk_iff ℝ ..).1 hy
    change ambientBilin ((a : ℝ) • X) ((b : ℝ) • Y) = 0 at hB
    simpa [bilin_smul, a.ne_zero, b.ne_zero] using hB
  · exact fun h ↦ ⟨X, hX, Y, hY, rfl, rfl, h⟩

private theorem line_criterion (p r : ↥nullQuadric) (hpr : p ≠ r) :
    NullSeparated p.val r.val ↔
      ∀ (X Y : Ambient) (hX : X ≠ 0) (hY : Y ≠ 0) (a b : ℝ) (hne : a • X + b • Y ≠ 0),
        mk ℝ X hX = p.val → mk ℝ Y hY = r.val → mk ℝ (a • X + b • Y) hne ∈ nullQuadric := by
  constructor
  · intro h X Y hX hY a b hne hXp hYr
    have hx := (mk_mem_quad X hX).1 (hXp ▸ p.2)
    have hy := (mk_mem_quad Y hY).1 (hYr ▸ r.2)
    rw [← hXp, ← hYr, mk_separated] at h
    exact (mk_mem_quad _ _).2 (by simp [quad_add_smul, hx, hy, h])
  · obtain ⟨X, hX, hXp, hx⟩ := p.2
    obtain ⟨Y, hY, hYr, hy⟩ := r.2
    intro h
    have hne : (1 : ℝ) • X + (1 : ℝ) • Y ≠ 0 := by
      intro he
      apply hpr
      apply Subtype.ext
      rw [← hXp, ← hYr, mk_eq_mk_iff']
      exact ⟨-1, by simpa using (eq_neg_of_add_eq_zero_left (by simpa using he : X + Y = 0)).symm⟩
    have hq := (mk_mem_quad _ _).1 (h X Y hX hY 1 1 hne hXp hYr)
    rw [← hXp, ← hYr, mk_separated]
    rw [quad_add_smul, hx, hy] at hq
    linarith

-- The affine patch and its boundary.

private noncomputable def spacePart (X : Ambient) : Minkowski :=
  WithLp.toLp 2 ![X 0, X 1, X 2, X 3]

private theorem coordinates (X : Ambient) : repvec (spacePart X) (X 4) (X 5) = X := by
  funext i
  fin_cases i <;> rfl

private theorem quad_coordinates (X : Ambient) :
    minkowskiQuad (spacePart X) - X 4 * X 5 = ambientQuad X := rfl

private theorem quad_spacePart_smul (a : ℝ) (x : Minkowski) :
    minkowskiQuad (a • x) = a ^ 2 * minkowskiQuad x := by
  simp only [minkowskiQuad, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem normalize_chart (X : Ambient) (hq : ambientQuad X = 0) (hU : X 4 ≠ 0) :
    X 4 • iotaRep ((X 4)⁻¹ • spacePart X) = X := by
  have hV : minkowskiQuad (spacePart X) = X 4 * X 5 := sub_eq_zero.mp <|
    (quad_coordinates X).trans hq
  funext i
  fin_cases i <;> simp [iotaRep, repvec, quad_spacePart_smul, spacePart, hU]
  field_simp
  exact hV

private theorem range_patch : Set.range iota = {p | p.val ∈ U_nonzero} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact (mk_mem_patch _ _).2 one_ne_zero
  · obtain ⟨X, hX, he, hq⟩ := p.2
    intro hp
    have hU := (mk_mem_patch X hX).1 (he ▸ hp)
    refine ⟨(X 4)⁻¹ • spacePart X, Subtype.ext ?_⟩
    rw [← he]
    exact ((mk_eq_mk_iff' ℝ ..).2 ⟨X 4, normalize_chart X hq hU⟩).symm

private theorem range_open : IsOpen (Set.range iota) := by
  rw [range_patch]
  apply IsOpen.preimage continuous_subtype_val
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have he : (mk' ℝ : {v : Ambient // v ≠ 0} → _) ⁻¹' U_nonzero =
      {v | v.val 4 ≠ 0} := Set.ext fun v ↦ mk_mem_patch v.val v.property
  rw [he]
  exact isOpen_ne_fun ((continuous_apply 4).comp continuous_subtype_val) continuous_const

private theorem quad_compact : CompactSpace ↥nullQuadric := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have he : (mk' ℝ : {v : Ambient // v ≠ 0} → _) ⁻¹' nullQuadric =
      {v | ambientQuad v.val = 0} := Set.ext fun v ↦ mk_mem_quad v.val v.property
  rw [he]
  have hc (i : Fin 6) : Continuous (fun v : {v : Ambient // v ≠ 0} ↦ v.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact isClosed_eq (((((hc 0).pow 2).sub ((hc 1).pow 2)).sub ((hc 2).pow 2)).sub
    ((hc 3).pow 2) |>.sub ((hc 4).mul (hc 5))) continuous_const

private theorem boundary_coordinates : (Set.range iota)ᶜ =
    {p | ∃ (x : Minkowski) (V : ℝ) (hV : repvec x 0 V ≠ 0),
      mk ℝ (repvec x 0 V) hV = p.val ∧ minkowskiQuad x = 0} := by
  ext p
  obtain ⟨X, hX, he, hq⟩ := p.2
  rw [range_patch]
  change (¬ p.val ∈ U_nonzero) ↔ _
  rw [← he, mk_mem_patch, not_not]
  constructor
  · intro hU
    have he' : repvec (spacePart X) 0 (X 5) = X := hU ▸ coordinates X
    refine ⟨spacePart X, X 5, he' ▸ hX, ?_, ?_⟩
    · exact (show mk ℝ (repvec (spacePart X) 0 (X 5)) _ = mk ℝ X hX by congr 1).trans he
    · simpa [hU] using (quad_coordinates X).trans hq
  · rintro ⟨x, V, hv, h, -⟩
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℝ ..).1 (he.trans h.symm)
    simpa [repvec] using (congrFun ha 4).symm

private theorem boundary_infinity :
    (Set.range iota)ᶜ = {p | NullSeparated p.val pointAtInfinity} := by
  ext p
  obtain ⟨X, hX, he, -⟩ := p.2
  rw [range_patch]
  change (¬ p.val ∈ U_nonzero) ↔ NullSeparated p.val (mk ℝ _ _)
  rw [← he, mk_mem_patch, not_not, mk_separated]
  simp [ambientBilin, repvec]

-- The differential of the affine null-cone lift.

private theorem smooth_iotaRep : ContDiff ℝ ∞ iotaRep := by
  apply contDiff_pi.mpr
  intro i
  have coord (j : Fin 4) : ContDiff ℝ ∞ fun x : Minkowski ↦ x j :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j).contDiff
  fin_cases i
  · exact coord 0
  · exact coord 1
  · exact coord 2
  · exact coord 3
  · exact contDiff_const
  · exact ((((coord 0).pow 2).sub ((coord 1).pow 2)).sub ((coord 2).pow 2)).sub ((coord 3).pow 2)

private theorem deriv_iotaRep (x v : Minkowski) : fderiv ℝ iotaRep x v =
    repvec v 0 (2 * minkowskiBilin x v) := by
  have h := hasFDerivAt_pi'.1 (((smooth_iotaRep.differentiable (by simp)) x).hasFDerivAt)
  have coord (i : Fin 4) := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i
  let ev := fun l : Minkowski →L[ℝ] ℝ ↦ l v
  funext i
  fin_cases i
  · exact congrArg ev ((h 0).unique (coord 0))
  · exact congrArg ev ((h 1).unique (coord 1))
  · exact congrArg ev ((h 2).unique (coord 2))
  · exact congrArg ev ((h 3).unique (coord 3))
  · exact congrArg ev ((h 4).unique (hasFDerivAt_const (1 : ℝ) x))
  · have h01 := ((coord 0).pow 2).sub ((coord 1).pow 2)
    have hq := (h01.sub ((coord 2).pow 2)).sub ((coord 3).pow 2)
    have he := congrArg ev ((h 5).unique hq)
    change fderiv ℝ iotaRep x v 5 = 2 * minkowskiBilin x v
    rw [show fderiv ℝ iotaRep x v 5 = _ from he]
    simp [ev, minkowskiBilin]
    ring

private theorem pullback_iotaRep (x v w : Minkowski) :
    ambientBilin (fderiv ℝ iotaRep x v) (fderiv ℝ iotaRep x w) = minkowskiBilin v w := by
  simp [deriv_iotaRep, ambientBilin, repvec, minkowskiBilin]

-- The radial terms from differentiating the scale of a section do not affect its metric.
private theorem cone_pairing (x v w : Minkowski) (k a b : ℝ) :
    ambientBilin (k • fderiv ℝ iotaRep x v + a • iotaRep x)
      (k • fderiv ℝ iotaRep x w + b • iotaRep x) = k ^ 2 * minkowskiBilin v w := by
  simp [deriv_iotaRep, ambientBilin, minkowskiBilin, iotaRep, repvec, minkowskiQuad]
  ring

-- Density by time translations in the opposite affine patch.

open Filter Topology

-- Translation in the chart opposite U = 1, in the time direction.
private noncomputable def slide (t : ℝ) (X : Ambient) : Ambient :=
  ![X 0 + t * X 5, X 1, X 2, X 3, X 4 + 2 * t * X 0 + t ^ 2 * X 5, X 5]

private theorem slide_zero (X : Ambient) : slide 0 X = X := by
  funext i
  fin_cases i <;> simp [slide]

private theorem slide_add (s t : ℝ) (X : Ambient) : slide s (slide t X) = slide (s + t) X := by
  funext i
  fin_cases i <;> simp [slide] <;> ring

private theorem slide_ne (t : ℝ) (X : Ambient) (hX : X ≠ 0) : slide t X ≠ 0 := by
  intro h
  have he := congrArg (slide (-t)) h
  rw [slide_add, neg_add_cancel, slide_zero] at he
  apply hX
  rw [he]
  funext i
  fin_cases i <;> simp [slide]

private theorem slide_quad (t : ℝ) (X : Ambient) : ambientQuad (slide t X) = ambientQuad X := by
  simp [ambientQuad, slide]
  ring

private theorem slide_cont (X : Ambient) : Continuous (fun t ↦ slide t X) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous fun t : ℝ ↦ X 0 + t * X 5
    fun_prop
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · change Continuous fun t : ℝ ↦ X 4 + 2 * t * X 0 + t ^ 2 * X 5
    fun_prop
  · exact continuous_const

private theorem range_dense : Dense (Set.range iota) := by
  intro p
  obtain ⟨X, hX, he, hq⟩ := p.2
  let f (t : ℝ) : ↥nullQuadric := ⟨mk ℝ (slide t X) (slide_ne t X hX),
    (mk_mem_quad ..).2 ((slide_quad t X).trans hq)⟩
  have hf : Continuous f := (continuous_mk (slide_cont X) _).subtype_mk _
  have h0 : f 0 = p := by
    apply Subtype.ext
    change mk ℝ _ _ = _
    simpa [slide_zero] using he
  by_cases hu : X 4 ≠ 0
  · apply subset_closure
    rw [range_patch]
    change p.val ∈ U_nonzero
    rw [← he, mk_mem_patch]
    exact hu
  replace hu := not_ne_iff.mp hu
  rw [← h0]
  apply mem_closure_of_tendsto (hf.continuousAt.continuousWithinAt (s := ({0} : Set ℝ)ᶜ))
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 := self_mem_nhdsWithin
  have hv : X 0 ≠ 0 ∨ X 5 ≠ 0 := by
    by_contra! hz
    simp [ambientQuad, hz.1, hu] at hq
    have hx1 : X 1 = 0 := by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2), sq_nonneg (X 3)]
    have hx2 : X 2 = 0 := by nlinarith [sq_nonneg (X 2), sq_nonneg (X 3)]
    have hx3 : X 3 = 0 := by nlinarith [sq_nonneg (X 3)]
    exact hX (by funext i; fin_cases i <;> simp [hz.1, hz.2, hx1, hx2, hx3, hu])
  have hpoly : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * X 0 + t * X 5 ≠ 0 := by
    by_cases hx : X 0 = 0
    · filter_upwards [ht] with t h
      simpa [hx] using mul_ne_zero h (hv.resolve_left (not_not_intro hx))
    · have hc : Continuous (fun t : ℝ ↦ 2 * X 0 + t * X 5) := by fun_prop
      exact hc.continuousAt.continuousWithinAt.eventually_ne (by simpa using hx)
  filter_upwards [ht, hpoly] with t h₁ h₂
  rw [range_patch]
  apply (mk_mem_patch (slide t X) _).2
  convert mul_ne_zero h₁ h₂ using 1
  simp [slide, hu]
  ring

-- Normalization of null representatives and the antipodal quotient.

private abbrev Pos := EuclideanSpace ℝ (Fin 2)
private abbrev Neg := EuclideanSpace ℝ (Fin 4)

-- Completing the square in U,V splits the quadratic form as a difference of norm squares.
private noncomputable def split : Ambient ≃ₗ[ℝ] Pos × Neg where
  toFun X := (WithLp.toLp 2 ![X 0, (X 4 - X 5) / 2],
    WithLp.toLp 2 ![X 1, X 2, X 3, (X 4 + X 5) / 2])
  invFun z := ![z.1 0, z.2 0, z.2 1, z.2 2, z.2 3 + z.1 1, z.2 3 - z.1 1]
  left_inv X := by funext i; fin_cases i <;> simp <;> ring
  right_inv z := by
    apply Prod.ext
    · ext i; fin_cases i <;> dsimp; ring
    · ext i; fin_cases i <;> dsimp; ring
  map_add' X Y := by
    apply Prod.ext
    · ext i; fin_cases i <;> dsimp; ring
    · ext i; fin_cases i <;> dsimp; ring
  map_smul' a X := by
    apply Prod.ext
    · ext i; fin_cases i <;> dsimp; ring
    · ext i; fin_cases i <;> dsimp; ring

private theorem split_quad (X : Ambient) :
    ambientQuad X = ‖(split X).1‖ ^ 2 - ‖(split X).2‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, split, ambientQuad]
  ring

private theorem split_norm (X : Ambient) (hq : ambientQuad X = 0) : ‖(split X).1‖ = ‖(split X).2‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp ((split_quad X).symm.trans hq))

private theorem split_norm_pos {X : Ambient} (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    0 < ‖(split X).1‖ := by
  apply lt_of_le_of_ne (norm_nonneg _) (Ne.symm _)
  intro h
  exact hX (split.map_eq_zero_iff.mp (Prod.ext (norm_eq_zero.mp h)
    (norm_eq_zero.mp ((split_norm X hq).symm.trans h))))

private noncomputable def pairVec (p : S1xS3) : Ambient := split.symm (p.1.val, p.2.val)

private theorem pairVec_ne (p : S1xS3) : pairVec p ≠ 0 := by
  intro he
  have h := congrArg (fun X ↦ ‖(split X).1‖) he
  simp [pairVec] at h

private theorem pairVec_null (p : S1xS3) : ambientQuad (pairVec p) = 0 := by
  simp [split_quad, pairVec]

private noncomputable def pairProj (p : S1xS3) : ↥nullQuadric :=
  ⟨mk ℝ (pairVec p) (pairVec_ne p), (mk_mem_quad ..).2 (pairVec_null p)⟩

private theorem continuous_pairProj : Continuous pairProj := by
  have hc : Continuous pairVec := split.symm.toContinuousLinearEquiv.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact (continuous_mk hc _).subtype_mk _

private noncomputable def weight (X : Ambient) : ℝ := ‖(split X).1‖

private theorem weight_smul (a : ℝ) (X : Ambient) : weight (a • X) = |a| * weight X := by
  simp [weight, norm_smul]

private theorem weight_smoothAt {X : Ambient} (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    ContDiffAt ℝ ∞ weight X :=
  ((contDiff_fst.comp split.toContinuousLinearEquiv.contDiff).contDiffAt).norm ℝ
    (norm_pos_iff.mp (split_norm_pos hX hq))

private noncomputable def normalizePair (X : Ambient) (hX : X ≠ 0)
    (hq : ambientQuad X = 0) : S1xS3 :=
  (⟨(weight X)⁻¹ • (split X).1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, weight,
      abs_of_pos (inv_pos.mpr (split_norm_pos hX hq))]
    exact inv_mul_cancel₀ (split_norm_pos hX hq).ne'⟩,
   ⟨(weight X)⁻¹ • (split X).2, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, weight,
      abs_of_pos (inv_pos.mpr (split_norm_pos hX hq)),
      ← split_norm X hq]
    exact inv_mul_cancel₀ (split_norm_pos hX hq).ne'⟩)

private theorem pairProj_normalize (X : Ambient) (hn : X ≠ 0) (hq : ambientQuad X = 0) :
    (pairProj (normalizePair X hn hq)).val = mk ℝ X hn := by
  apply (mk_eq_mk_iff' ℝ ..).2
  exact ⟨(weight X)⁻¹, split.injective (by rw [map_smul, pairVec, split.apply_symm_apply]; rfl)⟩

private theorem pairProj_surj : Function.Surjective pairProj := by
  intro p
  obtain ⟨X, hn, he, hq⟩ := p.2
  exact ⟨normalizePair X hn hq, Subtype.ext ((pairProj_normalize X hn hq).trans he)⟩

private theorem pairProj_fiber (p q : S1xS3) :
    pairProj p = pairProj q ↔ p = q ∨ p = antipode q := by
  change (Subtype.mk _ _ = Subtype.mk _ _) ↔ _
  rw [Subtype.mk.injEq, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have he := congrArg split ha
    simp only [map_smul, pairVec, LinearEquiv.apply_symm_apply] at he
    have hn := congrArg (fun z : Pos × Neg ↦ ‖z.1‖) he
    simp only [Prod.smul_fst, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one] at hn
    have hh := abs_cases a
    rcases hh with h | h
    · left
      have : a = 1 := h.1.symm.trans hn
      subst a
      simp only [one_smul] at he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he.symm))
        (Subtype.ext (congrArg Prod.snd he.symm))
    · right
      have : a = -1 := by linarith [h.1]
      subst a
      simp only [neg_one_smul] at he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he.symm))
        (Subtype.ext (congrArg Prod.snd he.symm))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · exact ⟨-1, by rw [neg_one_smul, pairVec, ← map_neg]; rfl⟩

private noncomputable def fromQuot : AntipodalQuot → ↥nullQuadric :=
  Quotient.lift pairProj (fun a b ↦ (pairProj_fiber a b).2)

private noncomputable def cylinderHomeo : AntipodalQuot ≃ₜ ↥nullQuadric := by
  have hb : Function.Bijective fromQuot := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with | _ p =>
        induction b using Quotient.inductionOn with | _ q =>
          exact fun h ↦ Quotient.sound ((pairProj_fiber p q).1 h)
    · intro p
      obtain ⟨z, he⟩ := pairProj_surj p
      exact ⟨Quotient.mk _ z, he⟩
  let e := Equiv.ofBijective fromQuot hb
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_quot_lift _ continuous_pairProj)

-- Smooth structure from affine charts.

private noncomputable def slideL (t : ℝ) : Ambient ≃ₗ[ℝ] Ambient where
  toFun := slide t
  invFun := slide (-t)
  left_inv X := by rw [slide_add, neg_add_cancel, slide_zero]
  right_inv X := by rw [slide_add, add_neg_cancel, slide_zero]
  map_add' X Y := by funext i; fin_cases i <;> simp [slide] <;> ring
  map_smul' a X := by funext i; fin_cases i <;> simp [slide] <;> ring

private noncomputable def liftedPoint (X : Ambient) (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    ↥nullQuadric := ⟨mk ℝ X hX, (mk_mem_quad X hX).2 hq⟩

private noncomputable def slideOnQ (t : ℝ) (p : ↥nullQuadric) : ↥nullQuadric :=
  ⟨Projectivization.map (slideL t).toLinearMap (slideL t).injective p.val, by
    obtain ⟨X, hX, he, hq⟩ := p.2
    rw [← he, map_mk, mk_mem_quad]
    exact (slide_quad t X).trans hq⟩

private theorem slideOnQ_mk (t : ℝ) (X : Ambient) (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    slideOnQ t (liftedPoint X hX hq) =
      liftedPoint (slide t X) (slide_ne t X hX) ((slide_quad t X).trans hq) := rfl

private theorem slideOnQ_left (t : ℝ) (p : ↥nullQuadric) : slideOnQ (-t) (slideOnQ t p) = p := by
  obtain ⟨X, hX, he, hq⟩ := p.2
  have ep : p = liftedPoint X hX hq := Subtype.ext he.symm
  rw [ep, slideOnQ_mk, slideOnQ_mk]
  apply Subtype.ext
  change mk ℝ _ _ = mk ℝ X hX
  congr 1
  rw [slide_add, neg_add_cancel, slide_zero]

private theorem slideOnQ_cont (t : ℝ) : Continuous (slideOnQ t) :=
  ((continuous_map (slideL t).injective (slideL t).toContinuousLinearEquiv.continuous).comp
    continuous_subtype_val).subtype_mk _

private noncomputable def slideHomeo (t : ℝ) : ↥nullQuadric ≃ₜ ↥nullQuadric where
  toFun := slideOnQ t
  invFun := slideOnQ (-t)
  left_inv := slideOnQ_left t
  right_inv p := by simpa using slideOnQ_left (-t) p
  continuous_toFun := slideOnQ_cont t
  continuous_invFun := slideOnQ_cont (-t)

private noncomputable def dropLast (z : EuclideanSpace ℝ (Fin 5)) : Minkowski :=
  WithLp.toLp 2 fun i ↦ z i.castSucc

private noncomputable def baseCoord (p : ↥nullQuadric) : Minkowski :=
  dropLast (affineChart (n := 5) 4 p.val)

private theorem baseCoord_mk (X : Ambient) (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    baseCoord (liftedPoint X hX hq) = (X 4)⁻¹ • spacePart X := by
  ext i
  simp only [baseCoord, liftedPoint, affineChart_mk, dropLast]
  have hi : (4 : Fin 6).succAbove i.castSucc = i.castSucc.castSucc := by fin_cases i <;> rfl
  change X ((4 : Fin 6).succAbove i.castSucc) / X 4 = _
  rw [hi, div_eq_inv_mul]
  fin_cases i <;> rfl

private theorem baseCoord_iota (x : Minkowski) : baseCoord (iota x) = x := by
  ext i
  simp only [baseCoord, iota, affineChart_mk, dropLast]
  fin_cases i <;> simp [iotaRep, repvec] <;> rfl

private noncomputable def baseChart : OpenPartialHomeomorph ↥nullQuadric Minkowski where
  toFun := baseCoord
  invFun := iota
  source := Set.range iota
  target := Set.univ
  map_source' _ _ := trivial
  map_target' x _ := Set.mem_range_self x
  left_inv' := by rintro _ ⟨x, rfl⟩; rw [baseCoord_iota]
  right_inv' x _ := baseCoord_iota x
  open_source := range_open
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hd : Continuous dropLast := by
      apply (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 5 ↦ ℝ) i.castSucc).continuous
    apply hd.comp_continuousOn
    apply (affineChart (n := 5) 4).continuousOn.comp continuous_subtype_val.continuousOn
    rintro _ ⟨x, rfl⟩
    exact (mk_mem_affineChart_source ..).2 one_ne_zero
  continuousOn_invFun := ((continuous_mk smooth_iotaRep.continuous _).subtype_mk _).continuousOn

private noncomputable def nullChart (t : ℝ) := (slideHomeo t).toOpenPartialHomeomorph ≫ₕ baseChart

private theorem coord_formula (t : ℝ) (X : Ambient) (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    nullChart t (liftedPoint X hX hq) = ((slide t X) 4)⁻¹ • spacePart (slide t X) :=
  baseCoord_mk (slide t X) (slide_ne t X hX) ((slide_quad t X).trans hq)

private theorem coord_source (t : ℝ) (X : Ambient) (hX : X ≠ 0) (hq : ambientQuad X = 0) :
    liftedPoint X hX hq ∈ (nullChart t).source ↔ slide t X 4 ≠ 0 := by
  change True ∧ slideOnQ t (liftedPoint X hX hq) ∈ Set.range iota ↔ _
  rw [true_and, range_patch]
  exact mk_mem_patch ..

private theorem coord_cover (p : ↥nullQuadric) : ∃ t : ℝ, p ∈ (nullChart t).source := by
  obtain ⟨X, hX, he, hq⟩ := p.2
  rw [show p = liftedPoint X hX hq from Subtype.ext he.symm]
  by_contra! hn
  have h (t : ℝ) : X 4 + 2 * t * X 0 + t ^ 2 * X 5 = 0 :=
    not_ne_iff.mp fun h ↦ hn t ((coord_source ..).2 h)
  have h4 : X 4 = 0 := by simpa using h 0
  have h0 : X 0 = 0 := by linarith [h 1, h (-1)]
  have h5 : X 5 = 0 := by linarith [h 1]
  have hh : (X 1)^2 + (X 2)^2 + (X 3)^2 = 0 := by simp [ambientQuad, h4, h0] at hq; linarith
  have h1 : X 1 = 0 := by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2), sq_nonneg (X 3)]
  have h2 : X 2 = 0 := by nlinarith [sq_nonneg (X 2), sq_nonneg (X 3)]
  have h3 : X 3 = 0 := by nlinarith [sq_nonneg (X 3)]
  exact hX (by funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5])

@[instance_reducible] private noncomputable def nullCharts :
    ChartedSpace Minkowski ↥nullQuadric where
  atlas := Set.range nullChart
  chartAt p := nullChart (coord_cover p).choose
  mem_chart_source p := (coord_cover p).choose_spec
  chart_mem_atlas _ := Set.mem_range_self _

attribute [local instance] nullCharts

private theorem coord_target (t : ℝ) : (nullChart t).target = Set.univ := by
  ext x
  exact iff_of_true ⟨trivial, trivial⟩ trivial

private noncomputable def sectionVec (t : ℝ) (x : Minkowski) : Ambient := slide (-t) (iotaRep x)

private theorem section_null (t : ℝ) (x : Minkowski) : ambientQuad (sectionVec t x) = 0 :=
  (slide_quad ..).trans ((mk_mem_quad ..).1 (iota_mem x))

private theorem coord_inv (t : ℝ) (x : Minkowski) : (nullChart t).symm x =
    liftedPoint (sectionVec t x) (slide_ne _ _ (iotaRep_ne_zero x)) (section_null t x) := rfl

private theorem slide_smooth (t : ℝ) : ContDiff ℝ ∞ (slide t) :=
  (slideL t).toContinuousLinearEquiv.contDiff

private theorem spacePart_smooth : ContDiff ℝ ∞ spacePart := by
  rw [contDiff_piLp]
  intro i
  fin_cases i <;> exact contDiff_apply ℝ _ _

private theorem nullSmooth : IsManifold (𝓡 4) ∞ ↥nullQuadric := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
  let v (x : Minkowski) := slide t (sectionVec s x)
  have hv : ContDiff ℝ ∞ v := (slide_smooth t).comp ((slide_smooth (-s)).comp smooth_iotaRep)
  have hu : ContDiff ℝ ∞ (fun x ↦ v x 4) := (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 4).comp hv
  suffices ht : ContDiffOn ℝ ∞ (fun x ↦ nullChart t ((nullChart s).symm x))
      ((nullChart s).symm ≫ₕ nullChart t).source by simpa [Function.comp_def] using ht
  have eqf : (fun x ↦ nullChart t ((nullChart s).symm x)) = fun x ↦ (v x 4)⁻¹ • spacePart (v x) :=
    funext fun x ↦ coord_formula t _ _ (section_null s x)
  rw [eqf]
  refine (hu.contDiffOn.inv ?_).smul (spacePart_smooth.comp hv).contDiffOn
  intro x hx
  have h := hx.2
  change (nullChart s).symm x ∈ (nullChart t).source at h
  exact (coord_source t (sectionVec s x) _ (section_null s x)).1 h

-- Smooth embedding and smoothness of projectivized lifts.

attribute [local instance] nullSmooth

private theorem coord_mem (t : ℝ) : nullChart t ∈ IsManifold.maximalAtlas (𝓡 4) ∞ ↥nullQuadric :=
  IsManifold.subset_maximalAtlas (Set.mem_range_self t)

private theorem inv_zero_eq (x : Minkowski) : (nullChart 0).symm x = iota x := by
  rw [coord_inv]
  apply Subtype.ext
  change mk ℝ _ _ = mk ℝ _ _
  congr 1
  simp [sectionVec, slide_zero]

private theorem embed_iota : Manifold.IsSmoothEmbedding (𝓡 4) (𝓡 4) ∞ iota := by
  have hopen : Topology.IsOpenEmbedding iota := baseChart.symm.isOpenEmbedding rfl
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) ?_, hopen.isEmbedding⟩
  intro x
  have hsrc (y : Minkowski) : iota y ∈ (nullChart 0).source := by
    rw [← inv_zero_eq]
    exact (nullChart 0).map_target (coord_target 0 ▸ Set.mem_univ _)
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts (.prodUnique ..) (chartAt Minkowski x)
    (nullChart 0) (mem_chart_source ..) (hsrc x) (IsManifold.chart_mem_maximalAtlas _) (coord_mem 0)
    (fun y _ ↦ hsrc y)
  intro y _
  change nullChart 0 (iota y) = y
  rw [← inv_zero_eq]
  exact (nullChart 0).right_inv (coord_target 0 ▸ Set.mem_univ _)

private theorem smooth_lift {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {v : M → Ambient} (hv : ContMDiff I 𝓘(ℝ, Ambient) ∞ v) (hn : ∀ z, v z ≠ 0)
    (hq : ∀ z, ambientQuad (v z) = 0) :
    ContMDiff I (𝓡 4) ∞ (fun z ↦ liftedPoint (v z) (hn z) (hq z)) := by
  let f z := liftedPoint (v z) (hn z) (hq z)
  have hc : Continuous f := (continuous_mk hv.continuous _).subtype_mk _
  intro z
  let t := (coord_cover (f z)).choose
  have hs := (coord_cover (f z)).choose_spec
  change ContMDiffWithinAt I (𝓡 4) ∞ f Set.univ z
  rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (coord_mem t) hs]
  refine ⟨hc.continuousWithinAt, ?_⟩
  have hcoord : (nullChart t).extend (𝓡 4) ∘ f =
      fun z ↦ ((slide t (v z)) 4)⁻¹ • spacePart (slide t (v z)) :=
    funext fun z ↦ coord_formula t (v z) (hn z) (hq z)
  rw [hcoord]
  have hsl := (slide_smooth t).contMDiff.comp hv
  have hu := ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) (4 : Fin 6)).contMDiff.comp hsl)
  exact (((hu z).inv₀ ((coord_source t (v z) (hn z) (hq z)).1 hs)).smul
    ((spacePart_smooth.contMDiff.comp hsl) z)).contMDiffWithinAt

private noncomputable abbrev prodModel := (𝓡 1).prod (𝓡 3)

private theorem smooth_pairProj : ContMDiff prodModel (𝓡 4) ∞ pairProj := by
  have : Fact (Module.finrank ℝ Pos = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ Neg = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  apply smooth_lift (hn := pairVec_ne) (hq := pairVec_null)
  apply split.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
  exact (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space
    (contMDiff_coe_sphere.comp contMDiff_snd)

-- The two smooth sheets over each chart.

private theorem section_ne (t : ℝ) (x : Minkowski) : sectionVec t x ≠ 0 :=
  slide_ne _ _ (iotaRep_ne_zero x)

private theorem section_smooth (t : ℝ) : ContDiff ℝ ∞ (sectionVec t) :=
  (slide_smooth (-t)).comp smooth_iotaRep

private noncomputable def sheet (t : ℝ) (x : Minkowski) :=
  normalizePair _ (section_ne t x) (section_null t x)

private theorem sheet_smooth (t : ℝ) : ContMDiff (𝓡 4) prodModel ∞ (sheet t) := by
  have : Fact (Module.finrank ℝ Pos = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ Neg = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs := split.toContinuousLinearEquiv.contDiff.comp (section_smooth t)
  have hw : ContDiff ℝ ∞ (fun x ↦ weight (sectionVec t x)) := contDiff_iff_contDiffAt.mpr fun x ↦
    (weight_smoothAt (section_ne t x) (section_null t x)).comp x ((section_smooth t).contDiffAt)
  have hi := hw.inv (fun x ↦ (split_norm_pos (section_ne t x) (section_null t x)).ne')
  exact ((hi.smul hs.fst).contMDiff.codRestrict_sphere _).prodMk
    ((hi.smul hs.snd).contMDiff.codRestrict_sphere _)

private theorem proj_sheet (t : ℝ) (x : Minkowski) :
    pairProj (sheet t x) = (nullChart t).symm x := by
  rw [coord_inv]
  exact Subtype.ext (pairProj_normalize _ (section_ne t x) (section_null t x))

private theorem smooth_antipode : ContMDiff prodModel prodModel ∞ antipode := by
  have : Fact (Module.finrank ℝ Pos = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Fact (Module.finrank ℝ Neg = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_neg_sphere.comp contMDiff_fst).prodMk (contMDiff_neg_sphere.comp contMDiff_snd)

private noncomputable def coordDiffeo (t : ℝ) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) ↥nullQuadric Minkowski ∞ where
  toPartialEquiv := (nullChart t).toPartialEquiv
  open_source := (nullChart t).open_source
  open_target := (nullChart t).open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (coord_mem t)
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (coord_mem t)

private theorem pair_local : IsLocalDiffeomorph prodModel (𝓡 4) ∞ pairProj := by
  apply IsLocalDiffeomorph.of_surjective_mfderiv (by simp [Module.finrank_prod])
    (by simp) smooth_pairProj
  intro z
  obtain ⟨t, ht⟩ := coord_cover (pairProj z)
  let x := nullChart t (pairProj z)
  have hx : (nullChart t).symm x = pairProj z := (nullChart t).left_inv ht
  obtain ⟨s, hs, hsz, hcomp⟩ : ∃ s : Minkowski → S1xS3, ContMDiff (𝓡 4) prodModel ∞ s ∧
      s x = z ∧ pairProj ∘ s = (nullChart t).symm := by
    rcases (pairProj_fiber z (sheet t x)).1 (hx.symm.trans (proj_sheet t x).symm) with h | h
    · exact ⟨sheet t, sheet_smooth t, h.symm, funext (proj_sheet t)⟩
    · refine ⟨antipode ∘ sheet t, smooth_antipode.comp (sheet_smooth t), h.symm, funext fun y ↦ ?_⟩
      exact ((pairProj_fiber ..).2 (Or.inr rfl)).trans (proj_sheet t y)
  have hlocal : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (nullChart t).symm x :=
    (coordDiffeo t).symm.isLocalDiffeomorphAt _ _ _
      (show x ∈ (nullChart t).target from coord_target t ▸ Set.mem_univ _)
  have hsurj := (hlocal.isInvertible_mfderiv (by simp)).surjective
  rw [← hcomp, mfderiv_comp _ (smooth_pairProj.mdifferentiable (by simp) _)
    (hs.mdifferentiable (by simp) _)] at hsurj
  rw [← hsz]
  exact fun w ↦ let ⟨v, hv⟩ := hsurj w; ⟨_, hv⟩

private theorem quotient_smooth : ∃ _cN : ChartedSpace Minkowski AntipodalQuot,
    letI := _cN;
    IsManifold (𝓡 4) ∞ AntipodalQuot ∧
      IsLocalDiffeomorph prodModel (𝓡 4) ∞ (Quotient.mk antipodalSetoid) ∧
      Nonempty (↥nullQuadric ≃ₘ⟮𝓡 4, 𝓡 4⟯ AntipodalQuot) := by
  let h := cylinderHomeo.isLocalHomeomorph
  let _ := h.pullbackChartedSpace (H := Minkowski)
  have hm : IsManifold (𝓡 4) ∞ AntipodalQuot := h.isManifold_pullbackChartedSpace
  have hd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ cylinderHomeo :=
    h.isLocalDiffeomorph_pullbackChartedSpace
  let e : AntipodalQuot ≃ₘ⟮𝓡 4, 𝓡 4⟯ ↥nullQuadric :=
    { cylinderHomeo.toEquiv with
      contMDiff_toFun := hd.contMDiff
      contMDiff_invFun := (hd.contMDiff_iff_comp cylinderHomeo.symm.continuous).2
        (by simpa using (contMDiff_id (I := 𝓡 4) (M := ↥nullQuadric) (n := ∞))) }
  have he (u : AntipodalQuot) : e u = cylinderHomeo u := rfl
  refine ⟨inferInstance, hm, ?_, ⟨e.symm⟩⟩
  have eqf : (Quotient.mk antipodalSetoid) = e.symm ∘ pairProj := by
    funext z
    apply e.injective
    change e (Quotient.mk antipodalSetoid z) = e (e.symm (pairProj z))
    rw [e.apply_symm_apply]
    exact he _
  rw [eqf]
  exact fun z ↦ (pair_local z).comp (𝓡 4) AntipodalQuot (e.symm.isLocalDiffeomorph _)

-- The normalized tangent form and its transformation under rescaling.

private noncomputable def chosen (p : ↥nullQuadric) : ℝ := (coord_cover p).choose

private theorem in_chosen (p : ↥nullQuadric) : p ∈ (nullChart (chosen p)).source :=
  (coord_cover p).choose_spec

private noncomputable def localRep (t : ℝ) (p : ↥nullQuadric) := sectionVec t (nullChart t p)

private theorem localRep_class (t : ℝ) {p : ↥nullQuadric} (hp : p ∈ (nullChart t).source) :
    liftedPoint (localRep t p) (section_ne _ _) (section_null _ _) = p :=
  (coord_inv t _).symm.trans ((nullChart t).left_inv hp)

private theorem localRep_smooth (t : ℝ) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient) ∞ (localRep t) (nullChart t).source :=
  (section_smooth t).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas (coord_mem t))

private noncomputable def minkForm : Minkowski →ₗ[ℝ] Minkowski →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ minkowskiBilin (by intros; simp [minkowskiBilin]; ring)
    (by intros; simp [minkowskiBilin]; ring) (by intros; simp [minkowskiBilin]; ring)
    (by intros; simp [minkowskiBilin]; ring)

private noncomputable def chartDerivative (p : ↥nullQuadric) :
    TangentSpace (𝓡 4) p ≃L[ℝ] Minkowski :=
  let h := (coordDiffeo (chosen p)).isLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (in_chosen p)
  h.mfderivToContinuousLinearEquiv (by simp)

private noncomputable def normalizedDerivative (p : ↥nullQuadric) :
    TangentSpace (𝓡 4) p ≃ₗ[ℝ] Minkowski :=
  (chartDerivative p).toLinearEquiv.trans <| LinearEquiv.smulOfNeZero _ _
    (weight (localRep (chosen p) p))⁻¹
      (inv_ne_zero (split_norm_pos (section_ne _ _) (section_null _ _)).ne')

private noncomputable def metricRep : TangentBilin ↥nullQuadric := fun p ↦
  minkForm.compl₁₂ (normalizedDerivative p).toLinearMap (normalizedDerivative p).toLinearMap

private theorem metric_signature (p : ↥nullQuadric) : HasMinkowskiSignature (metricRep p) :=
  ⟨(normalizedDerivative p).trans (WithLp.linearEquiv 2 ℝ _), fun _ _ ↦ rfl⟩

private theorem metric_eq (p : ↥nullQuadric) (v w : TangentSpace (𝓡 4) p) :
    metricRep p v w = (weight (localRep (chosen p) p))⁻¹ ^ 2 *
      minkowskiBilin (mfderiv (𝓡 4) (𝓡 4) (nullChart (chosen p)) p v)
        (mfderiv (𝓡 4) (𝓡 4) (nullChart (chosen p)) p w) := by
  let a := (weight (localRep (chosen p) p))⁻¹
  have h (y : TangentSpace (𝓡 4) p) : normalizedDerivative p y =
      a • mfderiv (𝓡 4) (𝓡 4) (nullChart (chosen p)) p y := rfl
  change minkowskiBilin (normalizedDerivative p v) (normalizedDerivative p w) = _
  rw [h, h]
  change minkowskiBilin (a • _) (a • _) = a ^ 2 * _
  have hscale (b : ℝ) (y z : Minkowski) :
      minkowskiBilin (b • y) (b • z) = b ^ 2 * minkowskiBilin y z := by
    simp [minkowskiBilin]; ring
  exact hscale _ _ _

private theorem slide_bilin (t : ℝ) (X Y : Ambient) :
    ambientBilin (slide t X) (slide t Y) = ambientBilin X Y := by
  simp [slide, ambientBilin]
  ring

private theorem reconstruct {X : Ambient} (hX : X ≠ 0) (hq : ambientQuad X = 0) {t : ℝ}
    (hp : liftedPoint X hX hq ∈ (nullChart t).source) :
    slide t X = slide t X 4 • iotaRep (nullChart t (liftedPoint X hX hq)) := by
  rw [coord_formula t X hX hq]
  exact (normalize_chart _ ((slide_quad ..).trans hq) ((coord_source t X hX hq).1 hp)).symm

-- A section along any smooth map pulls back the metric with factor equal to its squared weight.
private theorem section_pullback {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ↥nullQuadric} {s : M → Ambient} {x : M}
    (hf : ContMDiffAt I (𝓡 4) ∞ f x) (hs : ContMDiffAt I 𝓘(ℝ, Ambient) ∞ s x)
    (hrep : ∀ᶠ y in 𝓝 x, ∃ hn : s y ≠ 0, ∃ hq : ambientQuad (s y) = 0,
      liftedPoint (s y) hn hq = f y) (v w : TangentSpace I x) :
    ambientBilin (mfderiv I 𝓘(ℝ, Ambient) s x v) (mfderiv I 𝓘(ℝ, Ambient) s x w) =
      weight (s x) ^ 2 * metricRep (f x) (mfderiv I (𝓡 4) f x v) (mfderiv I (𝓡 4) f x w) := by
  let t := chosen (f x)
  let u := nullChart t ∘ f
  let k (y : M) := slide t (s y) 4
  have hp : f x ∈ (nullChart t).source := in_chosen _
  have hc := contMDiffAt_of_mem_maximalAtlas (coord_mem t) hp
  have hu := hc.comp x hf
  have hsl := (slide_smooth t).contMDiff.contMDiffAt.comp x hs
  have hk := (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) (4 : Fin 6)).contMDiff.contMDiffAt.comp x hsl
  have hlocal := hf.continuousAt.preimage_mem_nhds ((nullChart t).open_source.mem_nhds hp)
  have he : slide t ∘ s =ᶠ[𝓝 x] k • (iotaRep ∘ u) := by
    filter_upwards [hrep, hlocal] with y ⟨hn, hq, hy⟩ hys
    have hr := reconstruct hn hq (hy ▸ hys : liftedPoint (s y) hn hq ∈ (nullChart t).source)
    rwa [hy] at hr
  have hvec : s x = k x • localRep t (f x) := by
    have h := congrArg (slideL (-t)) he.self_of_nhds
    change slide (-t) (slide t (s x)) = slideL (-t) (k x • iotaRep (u x)) at h
    change s x = k x • slideL (-t) (iotaRep (u x))
    simpa only [slide_add, neg_add_cancel, slide_zero, map_smul] using h
  have hd (z : TangentSpace I x) : slide t (mfderiv I 𝓘(ℝ, Ambient) s x z) =
      k x • fderiv ℝ iotaRep (u x) (mfderiv I (𝓡 4) u x z) +
        mvfderiv I k x z • iotaRep (u x) := by
    have hh := congrArg (fun l ↦ l z) (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, Ambient)))
    have hdi := smooth_iotaRep.contMDiff.contMDiffAt.comp x hu
    have hprod := congrArg (fun l : TangentSpace I x →L[ℝ] Ambient ↦ l z)
      (mvfderiv_smul (hk.mdifferentiableAt (by simp)) (hdi.mdifferentiableAt (by simp)))
    have hleft := mfderiv_comp_apply x ((slide_smooth t).contMDiff.mdifferentiable (by simp) _)
      (hs.mdifferentiableAt (by simp)) z
    have hright := mfderiv_comp_apply x (smooth_iotaRep.contMDiff.mdifferentiable (by simp) _)
      (hu.mdifferentiableAt (by simp)) z
    rw [mfderiv_eq_fderiv] at hleft hright
    have hlin : fderiv ℝ (slide t) (s x) =
        (slideL t).toContinuousLinearEquiv.toContinuousLinearMap :=
      (slideL t).toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [hlin] at hleft
    exact hleft.symm.trans (hh.trans (hprod.trans (congrArg (fun b : Ambient ↦ k x • b +
      mvfderiv I k x z • iotaRep (u x)) hright)))
  erw [← slide_bilin t, hd, hd, cone_pairing, metric_eq]
  rw [show weight (s x) = |k x| * weight (localRep t (f x)) by rw [hvec, weight_smul]]
  have hw : weight (localRep t (f x)) ≠ 0 :=
    (split_norm_pos (section_ne _ _) (section_null _ _)).ne'
  have du (z : TangentSpace I x) := mfderiv_comp_apply x (hc.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) z
  change k x ^ 2 * minkowskiBilin (mfderiv I (𝓡 4) u x v) (mfderiv I (𝓡 4) u x w) = _
  rw [du, du, mul_pow, sq_abs]
  change _ = k x ^ 2 * weight (localRep t (f x)) ^ 2 * ((weight (localRep t (f x)))⁻¹ ^ 2 * _)
  field_simp
  rfl

-- Conformal factors for local sections.

private abbrev IsSectionOn (U : Set ↥nullQuadric) (s : ↥nullQuadric → Ambient) :=
  ∀ p ∈ U, ∃ hne : s p ≠ 0, ambientQuad (s p) = 0 ∧ mk ℝ (s p) hne = p.val

private theorem smooth_weight {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {s : M → Ambient} {p : M} (hs : ContMDiffAt I 𝓘(ℝ, Ambient) ∞ s p)
    (hn : s p ≠ 0) (hq : ambientQuad (s p) = 0) : ContMDiffAt I 𝓘(ℝ) ∞ (weight ∘ s) p :=
  (weight_smoothAt hn hq).contMDiffAt.comp p hs

private theorem all_sections (U : Set ↥nullQuadric) (hU : IsOpen U) (s : ↥nullQuadric → Ambient)
    (hs : ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient) ∞ s U) (hr : IsSectionOn U s) :
    ∃ Λsec : ↥nullQuadric → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ Λsec U ∧ (∀ p ∈ U, 0 < Λsec p) ∧
      ∀ p ∈ U, ∀ v w, ambientBilin (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p v)
        (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p w) = (Λsec p) ^ 2 * metricRep p v w := by
  refine ⟨weight ∘ s, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hn, hq, -⟩ := hr p hp
    exact (smooth_weight (hs.contMDiffAt (hU.mem_nhds hp)) hn hq).contMDiffWithinAt
  · intro p hp
    obtain ⟨hn, hq, -⟩ := hr p hp
    exact split_norm_pos hn hq
  · intro p hp v w
    have hh : ∀ᶠ y in 𝓝 p, ∃ hn : s y ≠ 0, ∃ hq : ambientQuad (s y) = 0,
        liftedPoint (s y) hn hq = id y := by
      filter_upwards [hU.mem_nhds hp] with y hy
      obtain ⟨hn, hq, he⟩ := hr y hy
      exact ⟨hn, hq, Subtype.ext he⟩
    simpa using section_pullback (f := id) contMDiffAt_id (hs.contMDiffAt (hU.mem_nhds hp)) hh v w

private theorem local_is_section (t : ℝ) : IsSectionOn (nullChart t).source (localRep t) :=
  fun _p hp ↦ ⟨section_ne _ _, section_null _ _, congrArg Subtype.val (localRep_class t hp)⟩

private noncomputable def omegaFactor (x : Minkowski) := (weight (iotaRep x))⁻¹

private theorem iotaRep_null (x : Minkowski) : ambientQuad (iotaRep x) = 0 :=
  (mk_mem_quad ..).1 (iota_mem x)

private theorem omega_pos (x : Minkowski) : 0 < omegaFactor x :=
  inv_pos.mpr (split_norm_pos (iotaRep_ne_zero x) (iotaRep_null x))

private theorem omega_smooth : ContDiff ℝ ∞ omegaFactor := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hw := weight_smoothAt (iotaRep_ne_zero x) (iotaRep_null x)
  exact (hw.comp x smooth_iotaRep.contDiffAt).inv
    (split_norm_pos (iotaRep_ne_zero x) (iotaRep_null x)).ne'

private theorem metric_iota (x v w : Minkowski) :
    metricRep (iota x) (mfderiv (𝓡 4) (𝓡 4) iota x v) (mfderiv (𝓡 4) (𝓡 4) iota x w) =
    omegaFactor x ^ 2 * minkowskiBilin v w := by
  have hh := section_pullback (embed_iota.contMDiff x) (smooth_iotaRep.contMDiff x)
    (.of_forall fun y ↦ ⟨iotaRep_ne_zero y, iotaRep_null y, rfl⟩) v w
  erw [mfderiv_eq_fderiv] at hh
  change ambientBilin (fderiv ℝ iotaRep x v) (fderiv ℝ iotaRep x w) = _ at hh
  rw [pullback_iotaRep] at hh
  rw [omegaFactor, hh]
  have hw : weight (iotaRep x) ≠ 0 := (split_norm_pos (iotaRep_ne_zero x) (iotaRep_null x)).ne'
  field_simp

-- The orthogonal action and its conformal factor.

private theorem action_mk (g : O24) (X : Ambient) (hn : X ≠ 0) (hq : ambientQuad X = 0) :
    (o24Act g (liftedPoint X hn hq)).val =
    mk ℝ (equivOf g.1 X) ((equivOf g.1).map_ne_zero_iff.mpr hn) := rfl

private theorem action_null (g : O24) {X : Ambient} (hn : X ≠ 0) (hq : ambientQuad X = 0) :
    ambientQuad (equivOf g.1 X) = 0 :=
  (mk_mem_quad _ _).1 ((action_mk g X hn hq) ▸ (o24Act g (liftedPoint X hn hq)).property)

private theorem action_smooth (g : O24) : ContMDiff (𝓡 4) (𝓡 4) ∞ (o24Act g) := by
  intro p
  let t := chosen p
  let F (x : Minkowski) := equivOf g.1 (sectionVec t x)
  have hs : ContDiff ℝ ∞ F := (equivOf g.1).toContinuousLinearEquiv.contDiff.comp (section_smooth t)
  have hn (x : Minkowski) : F x ≠ 0 := (equivOf g.1).map_ne_zero_iff.mpr (section_ne t x)
  have hq (x : Minkowski) : ambientQuad (F x) = 0 :=
    action_null g (section_ne t x) (section_null t x)
  have h := (smooth_lift hs.contMDiff hn hq).contMDiffAt.comp p
    (contMDiffAt_of_mem_maximalAtlas (coord_mem t) (in_chosen p))
  apply h.congr_of_eventuallyEq
  filter_upwards [(nullChart t).open_source.mem_nhds (in_chosen p)] with y hy
  conv_lhs => rw [← localRep_class t hy]
  rfl

private theorem action_left (g : O24) (p : ↥nullQuadric) : o24Act g⁻¹ (o24Act g p) = p := by
  have hi : equivOf (g⁻¹ : O24).1 = (equivOf g.1).symm := by
    change equivOf g.1⁻¹ = _
    simp only [equivOf, map_inv, LinearMap.GeneralLinearGroup.toLinearEquiv_inv]
    rfl
  obtain ⟨X, hn, he, hq⟩ := p.2
  rw [show p = liftedPoint X hn hq from Subtype.ext he.symm]
  apply Subtype.ext
  change mk ℝ (equivOf (g⁻¹ : O24).1 (equivOf g.1 X)) _ = mk ℝ X _
  congr 1
  rw [hi, LinearEquiv.symm_apply_apply]

private noncomputable def actionDiffeo (g : O24) : ↥nullQuadric ≃ₘ⟮𝓡 4, 𝓡 4⟯ ↥nullQuadric where
  toFun := o24Act g
  invFun := o24Act g⁻¹
  left_inv := action_left g
  right_inv p := by simpa using action_left g⁻¹ p
  contMDiff_toFun := action_smooth g
  contMDiff_invFun := action_smooth g⁻¹

private noncomputable def scaleRatio (g : O24) (X : Ambient) := weight X / weight (equivOf g.1 X)
private noncomputable def actionScale (g : O24) (p : ↥nullQuadric) :=
  scaleRatio g (localRep (chosen p) p)

private theorem scale_indep (g : O24) {X Y : Ambient} {hn : X ≠ 0} {hm : Y ≠ 0}
    (h : mk ℝ X hn = mk ℝ Y hm) : scaleRatio g X = scaleRatio g Y := by
  obtain ⟨a, he⟩ := (mk_eq_mk_iff ℝ ..).1 h
  change (a : ℝ) • Y = X at he
  subst X
  simp only [scaleRatio, map_smul, weight_smul]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr a.ne_zero)

private theorem actionScale_pos (g : O24) (p : ↥nullQuadric) : 0 < actionScale g p :=
  div_pos (split_norm_pos (section_ne _ _) (section_null _ _)) <|
    split_norm_pos ((equivOf g.1).map_ne_zero_iff.mpr (section_ne _ _))
      (action_null g (section_ne _ _) (section_null _ _))

private theorem actionScale_smooth (g : O24) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (actionScale g) := by
  intro p
  let t := chosen p
  let s := localRep t
  have hs := (localRep_smooth t).contMDiffAt ((nullChart t).open_source.mem_nhds (in_chosen p))
  have hgs := (equivOf g.1).toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp p hs
  have hn := (equivOf g.1).map_ne_zero_iff.mpr (section_ne t (nullChart t p))
  have hq := action_null g (section_ne t (nullChart t p)) (section_null t (nullChart t p))
  have hpos : weight (equivOf g.1 (s p)) ≠ 0 := (split_norm_pos hn hq).ne'
  have h := (smooth_weight hs (section_ne _ _) (section_null _ _)).smul
    ((smooth_weight hgs hn hq).inv₀ hpos)
  apply h.congr_of_eventuallyEq
  filter_upwards [(nullChart t).open_source.mem_nhds (in_chosen p)] with y hy
  change scaleRatio g _ = _ * _⁻¹
  rw [← div_eq_mul_inv]
  apply scale_indep g
  exact congrArg Subtype.val ((localRep_class _ (in_chosen y)).trans (localRep_class t hy).symm)

private theorem action_metric (g : O24) (p : ↥nullQuadric) (v w : TangentSpace (𝓡 4) p) :
    metricRep (actionDiffeo g p) (mfderiv (𝓡 4) (𝓡 4) (actionDiffeo g) p v)
      (mfderiv (𝓡 4) (𝓡 4) (actionDiffeo g) p w) = actionScale g p ^ 2 * metricRep p v w := by
  let t := chosen p
  let s := localRep t
  let e := (equivOf g.1).toContinuousLinearEquiv
  have U := (nullChart t).open_source.mem_nhds (in_chosen p)
  have hs : ContMDiffAt (𝓡 4) 𝓘(ℝ, Ambient) ∞ s p := (localRep_smooth t).contMDiffAt U
  have hh : ∀ᶠ y in 𝓝 p, ∃ hn : s y ≠ 0, ∃ hq : ambientQuad (s y) = 0,
      liftedPoint (s y) hn hq = id y := by
    filter_upwards [U] with y hy
    exact ⟨section_ne _ _, section_null _ _, localRep_class t hy⟩
  have hh' : ∀ᶠ y in 𝓝 p, ∃ hn : e (s y) ≠ 0, ∃ hq : ambientQuad (e (s y)) = 0,
      liftedPoint (e (s y)) hn hq = actionDiffeo g y := by
    filter_upwards [hh] with y ⟨hn, hq, he⟩
    exact ⟨(equivOf g.1).map_ne_zero_iff.mpr hn, action_null g hn hq, congrArg (o24Act g) he⟩
  have h₁ := section_pullback (I := 𝓡 4) (f := id) contMDiffAt_id hs hh v w
  simp only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] at h₁
  have h₂ := section_pullback (f := actionDiffeo g) ((actionDiffeo g).contMDiff p)
    (e.contDiff.contMDiff.contMDiffAt.comp p hs) hh' v w
  have d (z : TangentSpace (𝓡 4) p) : mfderiv (𝓡 4) 𝓘(ℝ, Ambient) (e ∘ s) p z =
      e (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p z) := by
    rw [mfderiv_comp_apply _ ((e.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _)
      (hs.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, e.hasFDerivAt.fderiv]
    rfl
  erw [d, d, g.2, h₁] at h₂
  have hd : weight (e (s p)) ≠ 0 :=
    (split_norm_pos ((equivOf g.1).map_ne_zero_iff.mpr (section_ne _ _))
    (action_null g (section_ne _ _) (section_null _ _))).ne'
  change _ = (weight (s p) / weight (e (s p))) ^ 2 * _
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hd), mul_comm]
  exact h₂.symm

-- The kernel on projective null lines.

private noncomputable abbrev infRep := repvec 0 0 1

private theorem fixes_lines (g : O24) (hg : ∀ p, o24Act g p = p) {X : Ambient} (hn : X ≠ 0)
    (hq : ambientQuad X = 0) : ∃ a : ℝˣ, (a : ℝ) • X = equivOf g.val X := by
  have he := congrArg Subtype.val (hg (liftedPoint X hn hq))
  exact (mk_eq_mk_iff ℝ ..).1 he

private theorem affine_inf (x : Minkowski) : ambientBilin (iotaRep x) infRep = -(1 / 2) := by
  simp [ambientBilin, iotaRep, repvec]

private theorem scalar_on_affine (g : O24) (hg : ∀ p, o24Act g p = p) :
    ∃ c : ℝ, ∀ x, equivOf g.val (iotaRep x) = c • iotaRep x := by
  obtain ⟨d, hd⟩ := fixes_lines g hg repvec_zero_zero_one_ne_zero (by simp [ambientQuad, repvec])
  refine ⟨(d : ℝ)⁻¹, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := fixes_lines g hg (iotaRep_ne_zero x) (iotaRep_null x)
  have hp := g.2 (iotaRep x) infRep
  rw [← hd, ← ha, bilin_smul, affine_inf] at hp
  have had : (a : ℝ) * d = 1 := by linarith
  rw [← ha, ← eq_inv_of_mul_eq_one_left had]

-- Affine representatives span: the odd part yields the four spacetime coordinates;
-- a second difference in the time direction gives the remaining infinity coordinate.
private theorem linear_from_affine (L : Ambient →ₗ[ℝ] Ambient) (c : ℝ)
    (h : ∀ x, L (iotaRep x) = c • iotaRep x) (X : Ambient) : L X = c • X := by
  let t : Minkowski := WithLp.toLp 2 ![1, 0, 0, 0]
  have hi : infRep = (1 / 2 : ℝ) • (iotaRep t + iotaRep (-t)) - iotaRep 0 := by
    funext i; fin_cases i <;> norm_num [t, iotaRep, minkowskiQuad, repvec]
  have hinf : L infRep = c • infRep := by
    rw [hi, map_sub, map_smul, map_add, h, h, h, smul_sub, smul_comm c]
    simp only [smul_add]
  have hor (x : Minkowski) : repvec x 0 0 = (1 / 2 : ℝ) • (iotaRep x - iotaRep (-x)) := by
    funext i; fin_cases i <;> simp [iotaRep, repvec, minkowskiQuad] <;> ring
  have hhor (x : Minkowski) : L (repvec x 0 0) = c • repvec x 0 0 := by
    rw [hor, map_smul, map_sub, h, h, smul_comm c]
    simp only [smul_sub]
  have hx : X = repvec (spacePart X) 0 0 + X 4 • iotaRep 0 + X 5 • infRep := by
    funext i; fin_cases i <;> simp [iotaRep, minkowskiQuad, repvec, spacePart]
  conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, hinf, h, hhor]
  conv_rhs => rw [hx, smul_add, smul_add, smul_comm c (X 4), smul_comm c (X 5)]

private theorem kernel_criterion (g : O24) :
    (∀ p : ↥nullQuadric, o24Act g p = p) ↔
      ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ X, equivOf g.1 X = c • X := by
  constructor
  · intro hg
    obtain ⟨c, hc⟩ := scalar_on_affine g hg
    have he := linear_from_affine (equivOf g.1).toLinearMap c hc
    refine ⟨c, ?_, he⟩
    have hB := g.2 (iotaRep 0) infRep
    change ambientBilin ((equivOf g.1).toLinearMap _) ((equivOf g.1).toLinearMap _) = _ at hB
    rw [he, he, bilin_smul, affine_inf] at hB
    exact sq_eq_one_iff.mp (by nlinarith)
  · rintro ⟨c, -, hc⟩ p
    obtain ⟨X, hn, he, hq⟩ := p.2
    rw [show p = liftedPoint X hn hq from Subtype.ext he.symm]
    exact Subtype.ext ((mk_eq_mk_iff' ℝ ..).2 ⟨c, (hc X).symm⟩)

-- The determinant and the path from the identity to its negative.

private noncomputable def gram : LinearMap.BilinForm ℝ Ambient := LinearMap.mk₂ ℝ ambientBilin
  (by intros; simp [ambientBilin]; ring) (by intros; simp [ambientBilin]; ring)
  (by intros; simp [ambientBilin]; ring) (by intros; simp [ambientBilin]; ring)

private theorem gram_det_ne : gram.toMatrix'.det ≠ 0 := by
  rw [← LinearMap.BilinForm.toMatrix_basisFun, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero]
  have hl : gram.SeparatingLeft := by
    intro X h
    have hcoord (i : Fin 6) : ambientBilin X (Pi.single i 1) = 0 := h (Pi.single i 1)
    funext i
    fin_cases i
    · simpa [ambientBilin, Pi.single_apply] using hcoord 0
    · simpa [ambientBilin, Pi.single_apply] using hcoord 1
    · simpa [ambientBilin, Pi.single_apply] using hcoord 2
    · simpa [ambientBilin, Pi.single_apply] using hcoord 3
    · simpa [ambientBilin, Pi.single_apply] using hcoord 5
    · simpa [ambientBilin, Pi.single_apply] using hcoord 4
  refine ⟨hl, fun X h ↦ hl X (fun Y ↦ ?_)⟩
  have he : ambientBilin X Y = ambientBilin Y X := by unfold ambientBilin; ring
  exact he.trans (h Y)

private theorem det_sq_one (g : O24) : (Matrix.GeneralLinearGroup.det g.1 : ℝ) ^ 2 = 1 := by
  let M : Matrix (Fin 6) (Fin 6) ℝ := g.1.val
  have he : gram.comp M.toLin' M.toLin' = gram := by
    exact LinearMap.ext (fun X ↦ LinearMap.ext (fun Y ↦ g.2 X Y))
  have hh := congrArg (fun B : LinearMap.BilinForm ℝ Ambient ↦ B.toMatrix'.det) he
  simp only [LinearMap.BilinForm.toMatrix'_comp, LinearMap.toMatrix'_toLin', Matrix.det_mul,
    Matrix.det_transpose] at hh
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change M.det ^ 2 = 1
  apply mul_right_cancel₀ gram_det_ne
  simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hh

private theorem component_det (g : O24) (hg : g ∈ Subgroup.connectedComponentOfOne O24) :
    Matrix.GeneralLinearGroup.det g.1 = 1 := by
  let D (a : O24) : ℝ := Matrix.GeneralLinearGroup.det a.1
  have hd : Continuous D := Units.continuous_val.comp
    (Matrix.GeneralLinearGroup.continuous_det.comp continuous_subtype_val)
  have h1 : D 1 = 1 := by simp [D]
  apply Units.ext
  change D g = 1
  rcases sq_eq_one_iff.mp (det_sq_one g) with h | h
  · exact h
  · change D g = -1 at h
    have hh := isPreconnected_connectedComponent.intermediate_value
      (a := g) (b := (1 : O24)) hg mem_connectedComponent hd.continuousOn
    obtain ⟨a, _, ha⟩ := hh (show (0 : ℝ) ∈ Set.Icc (D g) (D 1)
        by rw [h, h1]; constructor <;> norm_num)
    exact False.elim ((Matrix.GeneralLinearGroup.det a.1).ne_zero ha)

-- Quarter turns in the positive two-plane and in each of the two negative two-planes.
private noncomputable def quarter (X : Ambient) : Ambient :=
  ![(X 5 - X 4) / 2, -(X 2), X 1, -(X 4 + X 5) / 2, X 3 + X 0, X 3 - X 0]

private noncomputable def rot (c s : ℝ) (X : Ambient) : Ambient := fun i ↦ c * X i + s * quarter X i

private theorem rot_cancel (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (X : Ambient) :
    rot c (-s) (rot c s X) = X := by
  have he : rot c (-s) (rot c s X) = (c ^ 2 + s ^ 2) • X := by
    funext i; fin_cases i <;> simp [rot, quarter] <;> ring
  simpa [h] using he

private theorem rot_bilin (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (X Y : Ambient) :
    ambientBilin (rot c s X) (rot c s Y) = ambientBilin X Y := by
  have he : ambientBilin (rot c s X) (rot c s Y) = (c ^ 2 + s ^ 2) * ambientBilin X Y := by
    simp [rot, quarter, ambientBilin]; ring
  simpa [h] using he

private noncomputable def rotEquiv (t : ℝ) : Ambient ≃ₗ[ℝ] Ambient where
  toFun := rot (Real.cos t) (Real.sin t)
  invFun := rot (Real.cos t) (-Real.sin t)
  left_inv := rot_cancel _ _ (Real.cos_sq_add_sin_sq t)
  right_inv X := by
    simpa using rot_cancel (Real.cos t) (-Real.sin t) (by simp [Real.cos_sq_add_sin_sq]) X
  map_add' X Y := by funext i; fin_cases i <;> simp [rot, quarter] <;> ring
  map_smul' a X := by funext i; fin_cases i <;> simp [rot, quarter] <;> ring

private noncomputable def pathGL (t : ℝ) : GL (Fin 6) ℝ :=
  Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv (rotEquiv t))

private theorem pathGL_apply (t : ℝ) (X : Ambient) :
    equivOf (pathGL t) X = rot (Real.cos t) (Real.sin t) X := by
  simp only [equivOf, pathGL, MulEquiv.apply_symm_apply]
  rfl

private noncomputable def rotPath (t : ℝ) : O24 := ⟨pathGL t, fun X Y ↦ by
  rw [pathGL_apply, pathGL_apply]
  exact rot_bilin _ _ (Real.cos_sq_add_sin_sq t) X Y⟩

private theorem rotPath_cont : Continuous rotPath := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  have hc (X : Ambient) (b : ℝ → ℝ) (hb : Continuous b) :
      Continuous (fun t : ℝ ↦ rot (Real.cos t) (b t) X) :=
    (Real.continuous_cos.smul continuous_const).add (hb.smul continuous_const)
  constructor
  · apply continuous_matrix
    intro i j
    change Continuous (fun t ↦ (LinearMap.toMatrix' (rotEquiv t).toLinearMap) i j)
    exact (continuous_apply i).comp (hc (Pi.single j 1) _ Real.continuous_sin)
  · apply continuous_matrix
    intro i j
    change Continuous (fun t ↦ (LinearMap.toMatrix' (rotEquiv t).symm.toLinearMap) i j)
    exact (continuous_apply i).comp (hc (Pi.single j 1) _ Real.continuous_sin.neg)

private theorem orth_ext {g h : O24} (he : ∀ X, equivOf g.1 X = equivOf h.1 X) : g = h := by
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.toLin.injective
  apply Units.ext
  exact LinearMap.ext he

private theorem path_zero : rotPath 0 = 1 := by
  apply orth_ext
  intro X
  change equivOf (pathGL 0) X = equivOf 1 X
  rw [pathGL_apply]
  funext i
  simp [rot, equivOf]

private theorem path_pi (X : Ambient) : equivOf (rotPath Real.pi).1 X = -X := by
  change equivOf (pathGL Real.pi) X = -X
  rw [pathGL_apply]
  funext i
  simp [rot]

private theorem minus_component : rotPath Real.pi ∈ Subgroup.connectedComponentOfOne O24 :=
  (isPreconnected_range rotPath_cont).subset_connectedComponent ⟨0, path_zero⟩
    (Set.mem_range_self _)

/-- Minkowski space embeds conformally as an open dense subset of the projective null quadric of
`ℝ^{2,4}`, a compact manifold diffeomorphic to `(S^1 × S^3)/{±1\}` with its standard smooth
quotient structure; the complement of the image is the light cone of a single point at infinity.

More precisely: with `η` the Minkowski form on `ℝ^{1,3}`, `q(x, U, V) = η(x, x) - U * V` on
`ℝ^{2,4}` and `Q = {[X] ∈ ℝP^5 : q(X) = 0}`,
(1) `Q` is a smooth compact four-manifold; the quotient map from `S^1 × S^3` (with the product of
the standard sphere manifold structures) to `(S^1 × S^3)/{±1\}` is a smooth local diffeomorphism,
and `Q` is diffeomorphic to that quotient;
(2) `ι(x) = [x : 1 : η(x, x)]` is a smooth embedding with open dense image `{U ≠ 0\}`;
(3) `q` induces a conformal class of Lorentzian metrics on `Q`: around every point of `Q` there is
a smooth section of the null cone whose `B`-pullback is a positive smooth multiple of the
representative `gQ`, and the same holds for every smooth null-cone section; the pullback of the
class along `ι` is the class of `η` (indeed `η` on the nose for the `U = 1` section);
(4) the complement of the image is `{[x : 0 : V] : η(x, x) = 0\}`, the light cone of `[0 : 0 : 1]`.
Moreover `O(2,4)` (as `6 × 6` matrices preserving `B`) acts on `Q` by conformal transformations
with kernel `{±1\}`, and its identity component acts through `SO_0(2,4)/{±1\}`: `-1` lies in the
identity component, the restricted action has kernel exactly `{1, -1}`, and every element of the
identity component acts as a determinant-one element of it does.
For distinct points of `Q`, null separation holds exactly when the projective line through them
lies in `Q`.

Sources: R. Penrose, "Republication of: Conformal treatment of infinity", General Relativity and
Gravitation 43 (2011), 901-922, https://doi.org/10.1007/s10714-010-1110-5 ;
R. Penrose and W. Rindler, Spinors and Space-Time, Volume 2, Cambridge University Press, 1986,
Chapter 9, https://doi.org/10.1017/CBO9780511524486 ;
S. A. Huggett and K. P. Tod, An Introduction to Twistor Theory, 2nd edition, Cambridge University
Press, 1994, https://doi.org/10.1017/CBO9780511624018 ;
A. Jadczyk, "Conformally Compactified Minkowski Space", Mathematics 14 (2026), 1228,
https://doi.org/10.3390/math14071228 ;
T. Adamo, "Lectures on twistor theory", PoS Modave2017, 003 (2018), arXiv:1712.02196v2. -/
public theorem minkowski_conformal_compactification :
  ∃ _cQ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ↥nullQuadric,
    letI := _cQ;
    ∃ _mQ : IsManifold (𝓡 4) ∞ ↥nullQuadric,
      ∃ _cN : ChartedSpace (EuclideanSpace ℝ (Fin 4)) AntipodalQuot,
        letI := _cN;
        ∃ _mN : IsManifold (𝓡 4) ∞ AntipodalQuot,
          ∃ (gQ : TangentBilin ↥nullQuadric) (Ω : Minkowski → ℝ),
            (∀ x, 0 < Ω x) ∧
            ContDiff ℝ ∞ Ω ∧
            CompactSpace ↥nullQuadric ∧
            IsLocalDiffeomorph ((𝓡 1).prod (𝓡 3)) (𝓡 4) ∞
              (Quotient.mk antipodalSetoid) ∧
            Nonempty (↥nullQuadric ≃ₘ⟮𝓡 4, 𝓡 4⟯ AntipodalQuot) ∧
            Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) ∞ iota ∧
            Set.range iota = {p | p.val ∈ U_nonzero} ∧
            IsOpen (Set.range iota) ∧ Dense (Set.range iota) ∧
            (∀ p, HasMinkowskiSignature (gQ p)) ∧
            (∀ p₀ : ↥nullQuadric, ∃ U : Set ↥nullQuadric, p₀ ∈ U ∧ IsOpen U ∧
              ∃ s : ↥nullQuadric → Ambient, ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient) ∞ s U ∧
                (∀ p ∈ U, ∃ hne : s p ≠ 0, ambientQuad (s p) = 0 ∧
                  Projectivization.mk ℝ (s p) hne = p.val) ∧
                ∃ Λsec : ↥nullQuadric → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ Λsec U ∧
                  (∀ p ∈ U, 0 < Λsec p) ∧
                  ∀ p ∈ U, ∀ v w,
                    ambientBilin (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p v)
                      (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p w) = (Λsec p) ^ 2 * gQ p v w) ∧
            (∀ (U : Set ↥nullQuadric) (_ : IsOpen U) (s : ↥nullQuadric → Ambient),
              ContMDiffOn (𝓡 4) 𝓘(ℝ, Ambient) ∞ s U →
              (∀ p ∈ U, ∃ hne : s p ≠ 0, ambientQuad (s p) = 0 ∧
                Projectivization.mk ℝ (s p) hne = p.val) →
              ∃ Λsec : ↥nullQuadric → ℝ, ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ Λsec U ∧
                (∀ p ∈ U, 0 < Λsec p) ∧
                ∀ p ∈ U, ∀ v w,
                  ambientBilin (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p v)
                    (mfderiv (𝓡 4) 𝓘(ℝ, Ambient) s p w) = (Λsec p) ^ 2 * gQ p v w) ∧
            (∀ x v w,
              gQ (iota x) (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) iota x v)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡 4) iota x w) =
                (Ω x) ^ 2 * minkowskiBilin v w) ∧
            (∀ x v w,
              ambientBilin (fderiv ℝ iotaRep x v) (fderiv ℝ iotaRep x w) =
                minkowskiBilin v w) ∧
            (Set.range iota)ᶜ =
              {p | ∃ (x : Minkowski) (V : ℝ) (hV : repvec x 0 V ≠ 0),
                Projectivization.mk ℝ (repvec x 0 V) hV = p.val ∧ minkowskiQuad x = 0} ∧
            (Set.range iota)ᶜ = {p | NullSeparated p.val pointAtInfinity} ∧
            (∀ g : O24,
              ∃ Φ : ↥nullQuadric ≃ₘ⟮𝓡 4, 𝓡 4⟯ ↥nullQuadric,
                (∀ p, Φ p = o24Act g p) ∧
                ∃ Λ : ↥nullQuadric → ℝ,
                  (∀ p, 0 < Λ p) ∧
                  ContMDiff (𝓡 4) 𝓘(ℝ) ∞ Λ ∧
                  ∀ p v w,
                    gQ (Φ p) (mfderiv (𝓡 4) (𝓡 4) Φ p v) (mfderiv (𝓡 4) (𝓡 4) Φ p w) =
                      (Λ p) ^ 2 * gQ p v w) ∧
            (∀ g : O24,
              (∀ p : ↥nullQuadric, o24Act g p = p) ↔
                ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ X, equivOf g.1 X = c • X) ∧
            (∃ mneg : O24, (∀ X, equivOf mneg.1 X = -X) ∧
              mneg ∈ Subgroup.connectedComponentOfOne O24 ∧
              (∀ g : O24, g ∈ Subgroup.connectedComponentOfOne O24 →
                ((∀ p : ↥nullQuadric, o24Act g p = p) ↔ g = 1 ∨ g = mneg)) ∧
              ∀ g : O24, g ∈ Subgroup.connectedComponentOfOne O24 →
                ∃ h : O24, h ∈ Subgroup.connectedComponentOfOne O24 ∧
                  Matrix.GeneralLinearGroup.det h.1 = 1 ∧
                  ∀ p : ↥nullQuadric, o24Act h p = o24Act g p) ∧
            ∀ p r : ↥nullQuadric, p ≠ r →
              (NullSeparated p.val r.val ↔
                ∀ (X Y : Ambient) (hX : X ≠ 0) (hY : Y ≠ 0) (a b : ℝ)
                  (hne : a • X + b • Y ≠ 0),
                  Projectivization.mk ℝ X hX = p.val →
                    Projectivization.mk ℝ Y hY = r.val →
                      Projectivization.mk ℝ (a • X + b • Y) hne ∈ nullQuadric) := by
  obtain ⟨cN, hN, hquot, heq⟩ := quotient_smooth
  refine ⟨nullCharts, nullSmooth, cN, hN, metricRep, omegaFactor, omega_pos, omega_smooth,
    quad_compact, hquot, heq, embed_iota, range_patch, range_open, range_dense, metric_signature,
    ?_, all_sections, metric_iota, pullback_iotaRep, boundary_coordinates, boundary_infinity,
    ?_, kernel_criterion, ?_, line_criterion⟩
  · intro p
    let t := chosen p
    exact ⟨(nullChart t).source, in_chosen p, (nullChart t).open_source, localRep t,
      localRep_smooth t, local_is_section t,
      all_sections _ (nullChart t).open_source _ (localRep_smooth t) (local_is_section t)⟩
  · intro g
    exact ⟨actionDiffeo g, fun _ ↦ rfl, actionScale g, actionScale_pos g, actionScale_smooth g,
      action_metric g⟩
  · refine ⟨rotPath Real.pi, path_pi, minus_component, ?_, ?_⟩
    · intro g _
      rw [kernel_criterion]
      constructor
      · rintro ⟨c, rfl | rfl, h⟩
        · left
          exact orth_ext (fun X ↦ by rw [h]; simp [equivOf])
        · right
          exact orth_ext (fun X ↦ by rw [h, path_pi, neg_one_smul])
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl rfl, fun X ↦ by simp [equivOf]⟩
        · exact ⟨-1, Or.inr rfl, fun X ↦ by rw [path_pi, neg_one_smul]⟩
    · exact fun g hg ↦ ⟨g, hg, component_det g hg, fun _ ↦ rfl⟩

end WantedExt.Physics
