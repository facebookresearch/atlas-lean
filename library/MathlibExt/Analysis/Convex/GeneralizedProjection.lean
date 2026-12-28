/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Matrix.Measurable
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Compactness.Compact

/-!
# Generalized projections in matrix quadratic forms

This module provides the generic quadratic-form projection API: the
generalized-projection predicate for the
quadratic form of a matrix (`Matrix.toQuadraticForm'`), existence of a
generalized projection onto a compact nonempty set, and the one-comparator
non-expansiveness inequality for positive semidefinite matrices over convex
sets. For positive definite matrices it further provides uniqueness of the
projection over convex sets, the totalized projection `genProj` which returns a
chosen generalized projection when the set is compact and nonempty and the matrix
is positive definite and `0` otherwise, and its joint continuity and measurability
on the positive definite subtype over convex sets.

Composition measurability for measurable matrix and point maps holds over a convex
set for an arbitrary σ-algebra, and global joint measurability of `genProj` on all
matrices needs convexity only. Borel measurability of the positive definite matrices
over a finite index type (`measurableSet_posDef`), and measurability of matrix
inversion (`measurable_matrix_inv`), live in `MathlibExt.Analysis.Matrix.Measurable`.

## Main results

* `IsGenProj`: generalized projection onto a set.
* `exists_isGenProj`: existence of a generalized projection when K is compact and nonempty.
* `quadForm_le_of_isGenProj`: generalized-projection non-expansiveness for posSemidef A, convex K.
* `eq_of_isGenProj`: uniqueness of the generalized projection when A positive definite and K convex.
* `existsUnique_isGenProj`: existence and uniqueness for posDef A onto compact convex nonempty K.
* `genProj`: totalized generalized projection.
* `genProj_spec`: totalized projection is a generalized projection for compact nonempty K, posDef A.
* `genProj_mem`: totalized projection lies in the set for compact nonempty K, posDef A.
* `genProj_eq_of_isGenProj`: equals any generalized projection for compact convex K, posDef A.
* `continuous_genProj_posDef`: joint continuity on the positive definite subtype over convex K.
* `measurable_genProj_posDef`: joint measurability on the positive definite subtype over convex K.
* `measurable_genProj_comp`: composition measurability over convex K for an arbitrary σ-algebra.
* `measurable_genProj`: global measurability of the totalized projection over convex K.
-/

@[expose] public section

open scoped InnerProductSpace
open scoped Matrix
open scoped MeasureTheory

namespace MathlibExt.Analysis.Convex.GeneralizedProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem toQuadraticForm'_apply (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    Matrix.toQuadraticForm' A w = w ⬝ᵥ (A *ᵥ w) := by
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- Generalized projection of `y` onto `K`: a point `x ∈ K` minimizing the
quadratic objective to `y` over `K`. No definiteness hypothesis on `A`. -/
def IsGenProj (K : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (y x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ K ∧ ∀ z ∈ K, Matrix.toQuadraticForm' A (WithLp.ofLp (x - y)) ≤
    Matrix.toQuadraticForm' A (WithLp.ofLp (z - y))

/-- A generalized projection onto `K` exists whenever `K` is compact and
nonempty. -/
theorem exists_isGenProj {K : Set (EuclideanSpace ℝ ι)} (A : Matrix ι ι ℝ)
    (hK : IsCompact K) (hne : K.Nonempty) (y : EuclideanSpace ℝ ι) :
    ∃ x, IsGenProj K A y x := by
  have hpoly : Continuous fun w : ι → ℝ => w ⬝ᵥ (A *ᵥ w) := by
    have hexpand : (fun w : ι → ℝ => w ⬝ᵥ (A *ᵥ w)) =
        (fun w => ∑ i, (w i * ∑ j, A i j * w j)) := by
      funext w
      simp [dotProduct, Matrix.mulVec]
    rw [hexpand]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    refine Continuous.mul (continuous_apply i) ?_
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact Continuous.mul continuous_const (continuous_apply j)
  have hsub : Continuous fun z : EuclideanSpace ℝ ι => z - y :=
    continuous_id.sub continuous_const
  have hO : Continuous fun z : EuclideanSpace ℝ ι => WithLp.ofLp (z - y) :=
    (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp hsub
  have hcont : Continuous fun z : EuclideanSpace ℝ ι =>
      Matrix.toQuadraticForm' A (WithLp.ofLp (z - y)) := by
    simp only [toQuadraticForm'_apply]
    exact hpoly.comp hO
  obtain ⟨x, hxm, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  exact ⟨x, hxm, fun z hz => hmin hz⟩

/-- A real positive semidefinite matrix is symmetric. -/
theorem transpose_eq_of_posSemidef {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : Aᵀ = A := by
  ext i j
  have h2 := congrFun (congrFun hA.isHermitian j) i
  rw [Matrix.conjTranspose_apply, star_trivial] at h2
  rw [Matrix.transpose_apply]
  exact h2.symm

/-- For a symmetric real matrix `A`, the bilinear form `v ⬝ᵥ A w` is symmetric. -/
private theorem dot_mulVec_symm {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w) =
      WithLp.ofLp w ⬝ᵥ (A *ᵥ WithLp.ofLp v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
theorem quadForm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ Matrix.toQuadraticForm' A (WithLp.ofLp v) := by
  have h := hA.dotProduct_mulVec_nonneg (WithLp.ofLp v)
  simpa [toQuadraticForm'_apply] using h

/-- Expansion of the quadratic form of a symmetric matrix at a sum:
`Q (v + w) = Q v + 2 (v ⬝ᵥ A w) + Q w`. -/
theorem quadForm_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (v + w)) =
      Matrix.toQuadraticForm' A (WithLp.ofLp v) +
      2 * (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) +
      Matrix.toQuadraticForm' A (WithLp.ofLp w) := by
  have hsym := dot_mulVec_symm A hT w v
  simp only [toQuadraticForm'_apply, WithLp.ofLp_add, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add]
  linarith

/-- The quadratic form is homogeneous of degree two: `Q (c • v) = c ^ 2 * Q v`. -/
theorem quadForm_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (c • v)) =
      c ^ 2 * Matrix.toQuadraticForm' A (WithLp.ofLp v) := by
  simp only [toQuadraticForm'_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Expansion of the quadratic form of a symmetric matrix at a difference:
`Q (v - w) = Q v - 2 (v ⬝ᵥ A w) + Q w`. -/
theorem quadForm_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (v w : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (v - w)) =
      Matrix.toQuadraticForm' A (WithLp.ofLp v) -
      2 * (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) +
      Matrix.toQuadraticForm' A (WithLp.ofLp w) := by
  have hsub : v - w = v + (-1 : ℝ) • w := by module
  rw [hsub, quadForm_add A hT v ((-1 : ℝ) • w)]
  have hcross : WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp ((-1 : ℝ) • w)) =
      - (WithLp.ofLp v ⬝ᵥ (A *ᵥ WithLp.ofLp w)) := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [hcross, quadForm_smul]
  ring

/-- Generalized-projection non-expansiveness: the projected point is no further
from any `u ∈ K` than the unprojected point, when `A` is positive semidefinite
and `K` is convex. -/
theorem quadForm_le_of_isGenProj {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    {y x u : EuclideanSpace ℝ ι} (hA : A.PosSemidef) (hK : Convex ℝ K)
    (h : IsGenProj K A y x) (hu : u ∈ K) :
    Matrix.toQuadraticForm' A (WithLp.ofLp (x - u)) ≤
      Matrix.toQuadraticForm' A (WithLp.ofLp (y - u)) := by
  obtain ⟨hxK, hmin⟩ := h
  have hT : Aᵀ = A := transpose_eq_of_posSemidef hA
  set d : EuclideanSpace ℝ ι := x - y with hd
  set e : EuclideanSpace ℝ ι := u - x with he
  set C : ℝ := WithLp.ofLp d ⬝ᵥ (A *ᵥ WithLp.ofLp e) with hC
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (0 : ℝ) ≤ 2 * t * C + t ^ 2 *
        Matrix.toQuadraticForm' A (WithLp.ofLp e) := by
    intro t ht0 ht1
    have hxt : (1 - t) • x + t • u ∈ K :=
      hK hxK hu (by linarith) ht0 (by linarith)
    have hle := hmin _ hxt
    have hdecomp : (1 - t) • x + t • u - y = d + t • e := by
      rw [hd, he]
      module
    rw [hdecomp] at hle
    have hexp := quadForm_add A hT d (t • e)
    have hsm : Matrix.toQuadraticForm' A (WithLp.ofLp (t • e)) =
        t ^ 2 * Matrix.toQuadraticForm' A (WithLp.ofLp e) :=
      quadForm_smul A t e
    have hcross : WithLp.ofLp d ⬝ᵥ (A *ᵥ WithLp.ofLp (t • e)) = t * C := by
      rw [hC, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    rw [hexp, hcross, hsm] at hle
    linarith
  have hCnn : 0 ≤ C := by
    by_contra hneg
    have hneg : C < 0 := lt_of_not_ge hneg
    by_cases hQ : Matrix.toQuadraticForm' A (WithLp.ofLp e) ≤ 0
    · have h1 := hseg 1 zero_le_one le_rfl
      linarith
    · have hQ : 0 < Matrix.toQuadraticForm' A (WithLp.ofLp e) :=
        lt_of_not_ge hQ
      have hQne : Matrix.toQuadraticForm' A (WithLp.ofLp e) ≠ 0 := ne_of_gt hQ
      set t₀ : ℝ := min 1 (-C / Matrix.toQuadraticForm' A (WithLp.ofLp e))
      have hC' : 0 < -C := neg_pos.mpr hneg
      have ht0 : 0 < t₀ := lt_min (by norm_num) (div_pos hC' hQ)
      have ht1 : t₀ ≤ 1 := min_le_left _ _
      have htQ : t₀ * Matrix.toQuadraticForm' A (WithLp.ofLp e) ≤ -C := by
        calc t₀ * Matrix.toQuadraticForm' A (WithLp.ofLp e)
            ≤ (-C / Matrix.toQuadraticForm' A (WithLp.ofLp e)) *
              Matrix.toQuadraticForm' A (WithLp.ofLp e) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hQ.le
          _ = -C := by field_simp
      have h2 := hseg t₀ ht0.le ht1
      have h3 : t₀ * (t₀ * Matrix.toQuadraticForm' A (WithLp.ofLp e)) ≤
          t₀ * (-C) :=
        mul_le_mul_of_nonneg_left htQ ht0.le
      have h5 : t₀ * C < 0 := mul_neg_of_pos_of_neg ht0 hneg
      linarith
  have hdecomp2 : y - u = (x - u) - (x - y) := by module
  rw [hdecomp2, quadForm_sub A hT (x - u) (x - y)]
  have hcross2 : WithLp.ofLp (x - u) ⬝ᵥ (A *ᵥ WithLp.ofLp (x - y)) = -C := by
    have hneg : x - u = (-1 : ℝ) • e := by
      rw [he]
      module
    have hsym := dot_mulVec_symm A hT e d
    rw [hneg, ← hd, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul, hsym, ← hC]
    ring
  rw [hcross2]
  have hqnn : 0 ≤ Matrix.toQuadraticForm' A (WithLp.ofLp (x - y)) :=
    quadForm_nonneg hA _
  linarith

private theorem quadForm_pos_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < Matrix.toQuadraticForm' A (WithLp.ofLp v) := by
  have hx0 : WithLp.ofLp v ≠ 0 := fun h => hv ((WithLp.ofLp_eq_zero 2).mp h)
  have h := hA.dotProduct_mulVec_pos hx0
  rw [toQuadraticForm'_apply]
  simpa only [star_trivial] using h

private theorem quadForm_mid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hT : Aᵀ = A)
    (a b : EuclideanSpace ℝ ι) :
    Matrix.toQuadraticForm' A (WithLp.ofLp ((1 / 2 : ℝ) • (a + b))) =
      (Matrix.toQuadraticForm' A (WithLp.ofLp a) +
        Matrix.toQuadraticForm' A (WithLp.ofLp b)) / 2 -
      Matrix.toQuadraticForm' A (WithLp.ofLp ((1 / 2 : ℝ) • (a - b))) := by
  have e1 := quadForm_add A hT a b
  have e2 := quadForm_sub A hT a b
  have m1 := quadForm_smul A (1 / 2 : ℝ) (a + b)
  have m2 := quadForm_smul A (1 / 2 : ℝ) (a - b)
  rw [m1, m2, e1, e2]
  ring

private theorem continuous_quadForm_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [TopologicalSpace X] {A : X → Matrix ι ι ℝ} {w : X → ι → ℝ}
    (hA : Continuous A) (hw : Continuous w) :
    Continuous fun x => Matrix.toQuadraticForm' (A x) (w x) := by
  simp only [toQuadraticForm'_apply]
  exact hw.dotProduct (hA.matrix_mulVec hw)

/-- Uniqueness of the generalized projection when `A` is positive definite and `K` is convex. -/
theorem eq_of_isGenProj {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    {y x₁ x₂ : EuclideanSpace ℝ ι} (hA : A.PosDef) (hK : Convex ℝ K)
    (h₁ : IsGenProj K A y x₁) (h₂ : IsGenProj K A y x₂) : x₁ = x₂ := by
  obtain ⟨hx₁K, hmin₁⟩ := h₁
  obtain ⟨hx₂K, hmin₂⟩ := h₂
  have hT : Aᵀ = A := transpose_eq_of_posSemidef hA.posSemidef
  have hab : Matrix.toQuadraticForm' A (WithLp.ofLp (x₁ - y)) =
      Matrix.toQuadraticForm' A (WithLp.ofLp (x₂ - y)) :=
    le_antisymm (hmin₁ x₂ hx₂K) (hmin₂ x₁ hx₁K)
  have hmidK : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ K :=
    hK hx₁K hx₂K (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ - y =
      (1 / 2 : ℝ) • ((x₁ - y) + (x₂ - y)) := by
    module
  have hQmid := hmin₁ _ hmidK
  rw [hmid] at hQmid
  have hpar := quadForm_mid A hT (x₁ - y) (x₂ - y)
  have hnn : 0 ≤ Matrix.toQuadraticForm' A
      (WithLp.ofLp ((1 / 2 : ℝ) • ((x₁ - y) - (x₂ - y)))) :=
    quadForm_nonneg hA.posSemidef _
  have hzero : Matrix.toQuadraticForm' A
      (WithLp.ofLp ((1 / 2 : ℝ) • ((x₁ - y) - (x₂ - y)))) = 0 := by
    linarith [hQmid, hpar, hnn, hab]
  have hdiff0 : (1 / 2 : ℝ) • ((x₁ - y) - (x₂ - y)) = 0 := by
    by_contra hne
    have hpos := quadForm_pos_of_ne_zero hA hne
    rw [hzero] at hpos
    exact ne_of_lt hpos rfl
  have hab0 : (x₁ - y) - (x₂ - y) = 0 := by
    rcases smul_eq_zero.mp hdiff0 with h | h
    · norm_num at h
    · exact h
  have h2 : (x₁ - y) - (x₂ - y) = x₁ - x₂ := by module
  rw [h2] at hab0
  exact sub_eq_zero.mp hab0

/-- Existence and uniqueness of the generalized projection for positive definite `A`
onto a nonempty compact convex set `K`. -/
theorem existsUnique_isGenProj {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hK : IsCompact K) (hKcvx : Convex ℝ K) (hne : K.Nonempty)
    (y : EuclideanSpace ℝ ι) :
    ∃! x, IsGenProj K A y x := by
  obtain ⟨x, hx⟩ := exists_isGenProj A hK hne y
  exact ⟨x, hx, fun z hz => eq_of_isGenProj hA hKcvx hz hx⟩

/-- Totalized generalized projection onto `K`: returns a chosen generalized projection
when `K` is compact and nonempty and `A` is positive definite (unique when `K` is
also convex), and `0` otherwise. -/
noncomputable def genProj (K : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  letI := Classical.propDecidable
  if h : IsCompact K ∧ K.Nonempty ∧ A.PosDef then
    Classical.choose (exists_isGenProj A h.1 h.2.1 y)
  else 0

/-- The totalized projection is a generalized projection when `K` is compact and
nonempty and `A` is positive definite. -/
theorem genProj_spec {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hK : IsCompact K) (hne : K.Nonempty) (y : EuclideanSpace ℝ ι) :
    IsGenProj K A y (genProj K A y) := by
  have hcond : IsCompact K ∧ K.Nonempty ∧ A.PosDef := ⟨hK, hne, hA⟩
  unfold genProj
  rw [dite_eq_left hcond]
  exact Classical.choose_spec (exists_isGenProj A hK hne y)

omit [DecidableEq ι] in
/-- The totalized projection lies in `K` when `K` is compact and nonempty and `A` is
positive definite. -/
theorem genProj_mem {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hK : IsCompact K) (hne : K.Nonempty) (y : EuclideanSpace ℝ ι) :
    genProj K A y ∈ K := by
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  exact (genProj_spec hA hK hne y).1

/-- The totalized projection equals any generalized projection when `K` is compact and
convex and `A` is positive definite. -/
theorem genProj_eq_of_isGenProj {K : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (hK : IsCompact K) (hKcvx : Convex ℝ K)
    {y x : EuclideanSpace ℝ ι} (hx : IsGenProj K A y x) :
    genProj K A y = x := by
  have hne : K.Nonempty := ⟨x, hx.1⟩
  have hspec : IsGenProj K A y (genProj K A y) := genProj_spec hA hK hne y
  exact eq_of_isGenProj hA hKcvx hspec hx

omit [DecidableEq ι] in
/-- Joint continuity of the totalized projection `genProj K` on
`{A // A.PosDef} × EuclideanSpace ℝ ι` over a convex set `K`: when `K` is also
compact and nonempty, `genProj K` is the unique generalized projection, and
otherwise it is the constant zero map. -/
theorem continuous_genProj_posDef {K : Set (EuclideanSpace ℝ ι)}
    (hKcvx : Convex ℝ K) :
    Continuous fun p : {A : Matrix ι ι ℝ // A.PosDef} × EuclideanSpace ℝ ι =>
      genProj K p.1.1 p.2 := by
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  let _ : Decidable (IsCompact K ∧ K.Nonempty) := Classical.propDecidable _
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨⟨A₀, hA₀⟩, y₀⟩ := p₀
  by_cases hmem : IsCompact K ∧ K.Nonempty
  · obtain ⟨hK, hne⟩ := hmem
    set f : {A : Matrix ι ι ℝ // A.PosDef} × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι :=
      fun p => genProj K p.1.1 p.2
    have hev_in : Filter.Eventually (fun p => f p ∈ K)
        (nhds (⟨A₀, hA₀⟩, y₀)) :=
      Filter.Eventually.of_forall fun p => genProj_mem p.1.2 hK hne p.2
    have huniq : ∀ x ∈ K, MapClusterPt x (nhds (⟨A₀, hA₀⟩, y₀)) f →
        x = genProj K A₀ y₀ := by
      intro x hxK hcl
      have hmin : ∀ z ∈ K,
          Matrix.toQuadraticForm' A₀ (WithLp.ofLp (x - y₀)) ≤
          Matrix.toQuadraticForm' A₀ (WithLp.ofLp (z - y₀)) := by
        intro z hzK
        by_contra hlt
        rw [not_le] at hlt
        set S : Set (({A : Matrix ι ι ℝ // A.PosDef} × EuclideanSpace ℝ ι) ×
            EuclideanSpace ℝ ι) :=
          {q | Matrix.toQuadraticForm' q.1.1.1 (WithLp.ofLp (z - q.1.2)) <
            Matrix.toQuadraticForm' q.1.1.1 (WithLp.ofLp (q.2 - q.1.2))}
        have hAcont : Continuous (fun q : (({A : Matrix ι ι ℝ // A.PosDef} ×
            EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) => q.1.1.1) :=
          continuous_subtype_val.comp (continuous_fst.fst)
        have hwz : Continuous (fun q : (({A : Matrix ι ι ℝ // A.PosDef} ×
            EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) =>
            WithLp.ofLp (z - q.1.2)) :=
          (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp
            (continuous_const.sub continuous_fst.snd)
        have hwx : Continuous (fun q : (({A : Matrix ι ι ℝ // A.PosDef} ×
            EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) =>
            WithLp.ofLp (q.2 - q.1.2)) :=
          (PiLp.continuous_ofLp 2 (fun _ => ℝ)).comp
            (continuous_snd.sub continuous_fst.snd)
        have hlhs : Continuous (fun q : (({A : Matrix ι ι ℝ // A.PosDef} ×
            EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) =>
            Matrix.toQuadraticForm' q.1.1.1 (WithLp.ofLp (z - q.1.2))) :=
          continuous_quadForm_comp hAcont hwz
        have hrhs : Continuous (fun q : (({A : Matrix ι ι ℝ // A.PosDef} ×
            EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι) =>
            Matrix.toQuadraticForm' q.1.1.1 (WithLp.ofLp (q.2 - q.1.2))) :=
          continuous_quadForm_comp hAcont hwx
        have hSopen : IsOpen S := isOpen_lt hlhs hrhs
        have hqS : ((⟨A₀, hA₀⟩, y₀), x) ∈ S := hlt
        obtain ⟨U, hU, V, hV, hUV⟩ :=
          mem_nhds_prod_iff.mp (hSopen.mem_nhds hqS)
        have hfreq : Filter.Frequently (fun p => f p ∈ V)
            (nhds (⟨A₀, hA₀⟩, y₀)) :=
          (mapClusterPt_iff_frequently.mp hcl) V hV
        have hevU : Filter.Eventually (fun p => p ∈ U)
            (nhds (⟨A₀, hA₀⟩, y₀)) :=
          Filter.eventually_of_mem hU (fun p hp => hp)
        obtain ⟨p, hpV, hpU⟩ :=
          Filter.Frequently.exists (hfreq.and_eventually hevU)
        have hpS : (p, f p) ∈ S := hUV (Set.mk_mem_prod hpU hpV)
        have hlt' : Matrix.toQuadraticForm' p.1.1 (WithLp.ofLp (z - p.2)) <
            Matrix.toQuadraticForm' p.1.1 (WithLp.ofLp (f p - p.2)) := hpS
        have hmin' : Matrix.toQuadraticForm' p.1.1 (WithLp.ofLp (f p - p.2)) ≤
            Matrix.toQuadraticForm' p.1.1 (WithLp.ofLp (z - p.2)) :=
          (genProj_spec p.1.2 hK hne p.2).2 z hzK
        exact (not_lt_of_ge hmin') hlt'
      have hxIs : IsGenProj K A₀ y₀ x := ⟨hxK, hmin⟩
      have htIs : IsGenProj K A₀ y₀ (genProj K A₀ y₀) :=
        genProj_spec hA₀ hK hne y₀
      exact eq_of_isGenProj hA₀ hKcvx hxIs htIs
    change Filter.Tendsto f (nhds (⟨A₀, hA₀⟩, y₀))
      (nhds (genProj K A₀ y₀))
    exact IsCompact.tendsto_nhds_of_unique_mapClusterPt hK hev_in huniq
  · have heq : (fun p : {A : Matrix ι ι ℝ // A.PosDef} × EuclideanSpace ℝ ι =>
        genProj K p.1.1 p.2) = fun _ => 0 := by
      funext p
      obtain ⟨⟨A, _⟩, y⟩ := p
      change genProj K A y = 0
      unfold genProj
      rw [dite_eq_right (fun h => hmem ⟨h.1, h.2.1⟩)]
    rw [heq]
    exact continuousAt_const

omit [DecidableEq ι] in
/-- Joint measurability of the totalized projection `genProj K` on
`{A // A.PosDef} × EuclideanSpace ℝ ι` over a convex set `K`: when `K` is also
compact and nonempty, `genProj K` is the unique generalized projection, and
otherwise it is the constant zero map. -/
theorem measurable_genProj_posDef {K : Set (EuclideanSpace ℝ ι)}
    (hKcvx : Convex ℝ K) :
    Measurable fun p : {A : Matrix ι ι ℝ // A.PosDef} × EuclideanSpace ℝ ι =>
      genProj K p.1.1 p.2 :=
  (continuous_genProj_posDef hKcvx).measurable

omit [DecidableEq ι] in
/-- Global joint measurability of totalized `genProj K` on `Matrix ι ι ℝ × EuclideanSpace ℝ ι`
over a convex set `K`. -/
theorem measurable_genProj {K : Set (EuclideanSpace ℝ ι)}
    (hKcvx : Convex ℝ K) :
    Measurable (Function.uncurry (genProj K)) := by
  classical
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  have hG : Measurable fun q : {A : Matrix ι ι ℝ // A.PosDef} ×
      EuclideanSpace ℝ ι => genProj K q.1.1 q.2 :=
    measurable_genProj_posDef hKcvx
  have hpos1 : ∀ A : Matrix ι ι ℝ,
      (if A.PosDef then A else Matrix.diagonal (fun _ : ι => (1 : ℝ))).PosDef := by
    intro A
    by_cases h : A.PosDef
    · rw [ite_eq_left h]
      exact h
    · rw [ite_eq_right h]
      exact Matrix.PosDef.diagonal fun _ => one_pos
  have hr : Measurable fun A : Matrix ι ι ℝ =>
      (⟨if A.PosDef then A else Matrix.diagonal (fun _ : ι => (1 : ℝ)),
        hpos1 A⟩ :
        {A : Matrix ι ι ℝ // A.PosDef}) :=
    Measurable.subtype_mk (Measurable.ite
      MathlibExt.Analysis.Matrix.Measurable.measurableSet_posDef
      measurable_id measurable_const)
  have hf : Measurable fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι =>
      genProj K (if p.1.PosDef then p.1 else
        Matrix.diagonal (fun _ : ι => (1 : ℝ))) p.2 :=
    hG.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  have hset : MeasurableSet
      (Set.prod {A : Matrix ι ι ℝ | A.PosDef}
        (Set.univ : Set (EuclideanSpace ℝ ι))) :=
    MathlibExt.Analysis.Matrix.Measurable.measurableSet_posDef.prod
      MeasurableSet.univ
  have heq : Function.uncurry (genProj K) =
      Set.piecewise
        (Set.prod {A : Matrix ι ι ℝ | A.PosDef}
          (Set.univ : Set (EuclideanSpace ℝ ι)))
        (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι =>
          genProj K (if p.1.PosDef then p.1 else
            Matrix.diagonal (fun _ : ι => (1 : ℝ))) p.2)
        (fun _ => 0) := by
    funext ⟨A, y⟩
    by_cases hA : A.PosDef
    · have hmem' : (A, y) ∈
          Set.prod {A : Matrix ι ι ℝ | A.PosDef}
            (Set.univ : Set (EuclideanSpace ℝ ι)) :=
        ⟨hA, Set.mem_univ y⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hmem']
      change genProj K A y = genProj K (if A.PosDef then A else
        Matrix.diagonal (fun _ : ι => (1 : ℝ))) y
      rw [ite_eq_left hA]
    · have hmem' : (A, y) ∉
          Set.prod {A : Matrix ι ι ℝ | A.PosDef}
            (Set.univ : Set (EuclideanSpace ℝ ι)) :=
        fun h => hA h.1
      have h0 : genProj K A y = 0 := by
        unfold genProj
        rw [dite_eq_right (fun h => hA h.2.2)]
      have hrhs : Set.piecewise
          (Set.prod {A : Matrix ι ι ℝ | A.PosDef}
            (Set.univ : Set (EuclideanSpace ℝ ι)))
          (fun p : Matrix ι ι ℝ × EuclideanSpace ℝ ι =>
            genProj K (if p.1.PosDef then p.1 else
              Matrix.diagonal (fun _ : ι => (1 : ℝ))) p.2)
          (fun _ => 0) (A, y) = 0 := by
        simp only [Set.piecewise, ite_eq_right hmem']
      rw [hrhs]
      change genProj K A y = 0
      exact h0
  rw [heq]
  exact Measurable.piecewise hset hf measurable_const

omit [DecidableEq ι] in
/-- Composition measurability of the totalized projection `genProj K` for
measurable matrix and point maps over a convex set `K` and any σ-algebra `m`:
at each sample point with positive definite matrix and compact nonempty set the
value is the unique generalized projection, and at any sample point where positive
definiteness, compactness, or nonemptiness fails the value is zero. -/
theorem measurable_genProj_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {K : Set (EuclideanSpace ℝ ι)} (hKcvx : Convex ℝ K)
    {A : Ω → Matrix ι ι ℝ} (hA : Measurable[m] A)
    {y : Ω → EuclideanSpace ℝ ι} (hy : Measurable[m] y) :
    Measurable[m] fun ω => genProj K (A ω) (y ω) :=
  (measurable_genProj hKcvx).comp (hA.prodMk hy)

end MathlibExt.Analysis.Convex.GeneralizedProjection
