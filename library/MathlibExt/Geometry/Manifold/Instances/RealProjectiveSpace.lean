/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Algebra.Projectivization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.LocalAtTarget

/-!
# Real projective space as a smooth manifold

`ℙ ℝ (Fin (n + 1) → ℝ)`, the space of lines through the origin in `ℝⁿ⁺¹` with the quotient
topology `Projectivization.instTopologicalSpace`, is a compact Hausdorff second-countable
analytic (hence smooth) manifold modelled on `EuclideanSpace ℝ (Fin n)`.

For each coordinate index `i : Fin (n + 1)` the affine chart `Projectivization.affineChart i`
is defined on the open set of lines whose `i`-th coordinate is nonzero. It sends the line
through `v` to the vector `(v (i.succAbove k) / v i)ₖ` of the remaining coordinates divided by
the `i`-th one, and its inverse sends `u` to the line through the vector obtained from `u` by
inserting `1` at position `i`. The transition map from chart `i` to chart `j` is a rational map
of the coordinates whose denominator does not vanish on its domain, hence analytic.

## Main declarations

* `Projectivization.affineChart i`: the affine chart of index `i`, an open partial
  homeomorphism from `ℙ ℝ (Fin (n + 1) → ℝ)` onto `EuclideanSpace ℝ (Fin n)`.
* `Projectivization.affineChart_apply`, `Projectivization.affineChart_mk`,
  `Projectivization.affineChart_symm_apply`, `Projectivization.mem_affineChart_source`,
  `Projectivization.mk_mem_affineChart_source`, `Projectivization.affineChart_target`:
  its formula, inverse, source and target. Outside its source the chart takes the value `0`.
* `Projectivization.affineChart_symm_trans_affineChart_source`,
  `Projectivization.affineChart_affineChart_symm`,
  `Projectivization.contDiffOn_affineChart_affineChart_symm`: domain, formula and analyticity
  of the transition maps.
* Instances: `T2Space`, `CompactSpace`, `SecondCountableTopology`,
  `ChartedSpace (EuclideanSpace ℝ (Fin n))` (the chart at a point uses a coordinate of maximal
  absolute value) and `IsManifold (𝓡 n) ω`, which gives `IsManifold (𝓡 n) m` for every `m`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Example 1.33 (with the charts of
  Example 1.5).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Function
open scoped LinearAlgebra.Projectivization Manifold ContDiff

noncomputable section

namespace Projectivization

variable {n : ℕ}

/-- A representative of the line through `v` is a unit multiple of `v`, coordinatewise. -/
private theorem exists_rep_mk_apply (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) :
    ∃ a : ℝˣ, ∀ j, (mk ℝ v hv).rep j = a * v j := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v hv
  exact ⟨a, fun j ↦ by rw [← ha]; rfl⟩

private theorem rep_mk_apply_ne_zero_iff (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) (j : Fin (n + 1)) :
    (mk ℝ v hv).rep j ≠ 0 ↔ v j ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_rep_mk_apply v hv
  rw [ha, mul_ne_zero_iff, and_iff_right a.ne_zero]

private theorem rep_mk_div_rep_mk (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) (j l : Fin (n + 1)) :
    (mk ℝ v hv).rep j / (mk ℝ v hv).rep l = v j / v l := by
  obtain ⟨a, ha⟩ := exists_rep_mk_apply v hv
  rw [ha, ha, mul_div_mul_left _ _ a.ne_zero]

/-- The set of lines through nonzero vectors satisfying a scale-invariant condition is open in
projective space as soon as the condition defines an open set of nonzero vectors. -/
private theorem isOpen_setOf_rep {P : (Fin (n + 1) → ℝ) → Prop}
    (hP : ∀ (a : ℝˣ) (v : Fin (n + 1) → ℝ), P (a • v) ↔ P v)
    (hopen : IsOpen {v : {v : Fin (n + 1) → ℝ // v ≠ 0} | P v.1}) :
    IsOpen {p : ℙ ℝ (Fin (n + 1) → ℝ) | P p.rep} := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  convert hopen using 1
  ext v
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℝ v.1 v.2
  change P (mk ℝ v.1 v.2).rep ↔ P v.1
  rw [← ha, hP]

/-- For `i : Fin (n + 1)`, the set of lines in `ℝⁿ⁺¹` whose representative has nonzero `i`-th
coordinate is open in real projective space. -/
theorem isOpen_setOf_rep_apply_ne_zero (i : Fin (n + 1)) :
    IsOpen {p : ℙ ℝ (Fin (n + 1) → ℝ) | p.rep i ≠ 0} := by
  refine isOpen_setOf_rep (P := fun v ↦ v i ≠ 0) (fun a v ↦ ?_) ?_
  · simp [Units.smul_def, a.ne_zero]
  · exact isOpen_compl_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)

/-- The affine chart of real projective space of index `i : Fin (n + 1)`. Its source is the
open set of lines whose `i`-th coordinate is nonzero and its target is all of
`EuclideanSpace ℝ (Fin n)`. It sends the line through a nonzero vector `v` with `v i ≠ 0` to
the vector with coordinates `v (i.succAbove k) / v i` for `k : Fin n`, and its inverse sends
`u` to the line through the vector obtained from `u` by inserting `1` at position `i`. Outside
its source, where `p.rep i = 0`, the chart returns `0`, since every coordinate is then a division
by zero. -/
def affineChart (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ℙ ℝ (Fin (n + 1) → ℝ)) (EuclideanSpace ℝ (Fin n)) where
  toFun p := WithLp.toLp 2 fun k ↦ p.rep (i.succAbove k) / p.rep i
  invFun u := mk ℝ (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) fun h ↦ by
    simpa using congrFun h i
  source := {p | p.rep i ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' u _ := by
    change (mk ℝ (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) _).rep i ≠ 0
    rw [rep_mk_apply_ne_zero_iff]
    simp
  left_inv' p hp := by
    change p.rep i ≠ 0 at hp
    conv_rhs => rw [← mk_rep p]
    rw [mk_eq_mk_iff']
    refine ⟨(p.rep i)⁻¹, ?_⟩
    ext j
    refine Fin.succAboveCases i ?_ (fun k ↦ ?_) j
    · simp [hp]
    · simp [div_eq_inv_mul]
  right_inv' u _ := by
    ext k
    simp [rep_mk_div_rep_mk]
  open_source := isOpen_setOf_rep_apply_ne_zero i
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hq := (isOpenQuotientMap_mk' (K := ℝ) (V := Fin (n + 1) → ℝ)).restrictPreimage
      {p | p.rep i ≠ 0}
    rw [hq.isQuotientMap.continuous_iff]
    have hformula : ({p : ℙ ℝ (Fin (n + 1) → ℝ) | p.rep i ≠ 0}.domRestrict fun p ↦
        WithLp.toLp 2 fun k ↦ p.rep (i.succAbove k) / p.rep i) ∘
          {p : ℙ ℝ (Fin (n + 1) → ℝ) | p.rep i ≠ 0}.restrictPreimage (mk' ℝ) =
        fun v ↦ WithLp.toLp 2 fun k ↦ v.1.1 (i.succAbove k) / v.1.1 i := by
      funext v
      ext k
      exact rep_mk_div_rep_mk v.1.1 v.1.2 _ _
    rw [hformula]
    have hnz : ∀ v : (mk' ℝ ⁻¹' {p : ℙ ℝ (Fin (n + 1) → ℝ) | p.rep i ≠ 0}), v.1.1 i ≠ 0 :=
      fun v ↦ (rep_mk_apply_ne_zero_iff v.1.1 v.1.2 i).mp v.2
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
    have hc : ∀ l, Continuous fun v : (mk' ℝ ⁻¹' {p : ℙ ℝ (Fin (n + 1) → ℝ) | p.rep i ≠ 0}) ↦
        v.1.1 l := fun l ↦
      (continuous_apply l).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (hc _).div (hc i) hnz
  continuousOn_invFun := by
    rw [continuousOn_univ]
    exact continuous_mk (by fun_prop) _

variable (i j : Fin (n + 1))

/-- The affine chart of index `i` evaluated at a line `p`: the coordinates of the chosen
representative `p.rep` other than the `i`-th one, each divided by the `i`-th one. (Outside the
source of the chart that coordinate is zero, and so is every coordinate of the value.) -/
theorem affineChart_apply (p : ℙ ℝ (Fin (n + 1) → ℝ)) :
    affineChart i p = WithLp.toLp 2 fun k ↦ p.rep (i.succAbove k) / p.rep i :=
  rfl

/-- The affine chart of index `i` sends the line through a nonzero vector `v` to the vector
with coordinates `v (i.succAbove k) / v i`. (When `v i = 0`, both sides are zero.) -/
@[simp]
theorem affineChart_mk (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) :
    affineChart i (mk ℝ v hv) = WithLp.toLp 2 fun k ↦ v (i.succAbove k) / v i := by
  ext k
  exact rep_mk_div_rep_mk v hv _ _

/-- The inverse of the affine chart of index `i` sends `u` to the line through the vector
obtained from `u` by inserting `1` at position `i`. -/
@[simp]
theorem affineChart_symm_apply (u : EuclideanSpace ℝ (Fin n)) :
    (affineChart i).symm u = mk ℝ (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ)
      (fun h ↦ by simpa using congrFun h i) :=
  rfl

/-- The source of the affine chart of index `i` is the set of lines whose representative has
nonzero `i`-th coordinate. -/
theorem affineChart_source :
    (affineChart (n := n) i).source = {p | p.rep i ≠ 0} :=
  rfl

/-- A line lies in the source of the affine chart of index `i` if and only if the `i`-th
coordinate of its representative is nonzero. -/
theorem mem_affineChart_source {p : ℙ ℝ (Fin (n + 1) → ℝ)} :
    p ∈ (affineChart i).source ↔ p.rep i ≠ 0 :=
  Iff.rfl

/-- The line through a nonzero vector `v` lies in the source of the affine chart of index `i`
if and only if `v i ≠ 0`. -/
@[simp]
theorem mk_mem_affineChart_source (v : Fin (n + 1) → ℝ) (hv : v ≠ 0) :
    mk ℝ v hv ∈ (affineChart i).source ↔ v i ≠ 0 :=
  rep_mk_apply_ne_zero_iff v hv i

/-- The target of every affine chart is the whole Euclidean space. -/
@[simp]
theorem affineChart_target : (affineChart (n := n) i).target = univ :=
  rfl

/-- The transition map from the affine chart of index `i` to the one of index `j` is defined
exactly at those `u` for which the vector obtained from `u` by inserting `1` at position `i`
has nonzero `j`-th coordinate. -/
theorem affineChart_symm_trans_affineChart_source :
    ((affineChart i).symm ≫ₕ affineChart j).source =
      {u : EuclideanSpace ℝ (Fin n) | (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) j ≠ 0} := by
  ext u
  simp

/-- The transition map from the affine chart of index `i` to the one of index `j`: writing
`z` for the vector obtained from `u` by inserting `1` at position `i`, it sends `u` to the
vector with coordinates `z (j.succAbove k) / z j`. -/
theorem affineChart_affineChart_symm (u : EuclideanSpace ℝ (Fin n)) :
    affineChart j ((affineChart i).symm u) =
      WithLp.toLp 2 fun k ↦
        (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) (j.succAbove k) /
          (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) j := by
  simp

/-- Every coordinate of the vector obtained from `u : EuclideanSpace ℝ (Fin n)` by inserting `1`
at position `i` is an analytic function of `u`. -/
private theorem contDiff_insertNth_apply {m : ℕ∞ω} (l : Fin (n + 1)) :
    ContDiff ℝ m fun u : EuclideanSpace ℝ (Fin n) ↦
      (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) l := by
  refine Fin.succAboveCases i ?_ (fun k ↦ ?_) l
  · simpa using contDiff_const
  · simpa using contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin n ↦ ℝ) (i := k)

/-- The transition map from the affine chart of index `i` to the one of index `j` is analytic
(in particular `C^m` for every `m`) on its domain. -/
theorem contDiffOn_affineChart_affineChart_symm {m : ℕ∞ω} :
    ContDiffOn ℝ m (affineChart j ∘ (affineChart i).symm)
      ((affineChart i).symm ≫ₕ affineChart j).source := by
  rw [affineChart_symm_trans_affineChart_source]
  have h : EqOn (affineChart j ∘ (affineChart i).symm)
      (fun u : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 fun k ↦
        (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) (j.succAbove k) /
          (Fin.insertNth i 1 u.ofLp : Fin (n + 1) → ℝ) j)
      univ := fun u _ ↦ affineChart_affineChart_symm i j u
  refine ContDiffOn.congr ?_ (h.mono (subset_univ _))
  rw [contDiffOn_euclidean]
  intro k
  exact ((contDiff_insertNth_apply i _).contDiffOn).div
    (contDiff_insertNth_apply i j).contDiffOn fun u hu ↦ hu

/-- An index of a coordinate of maximal absolute value of the representative of a line `p`.
(The maximum is attained at the same indices for every nonzero multiple of the
representative.) -/
def maxAbsCoordIndex (p : ℙ ℝ (Fin (n + 1) → ℝ)) : Fin (n + 1) :=
  (Finite.exists_max fun l ↦ |p.rep l|).choose

/-- The coordinate of index `maxAbsCoordIndex p` of the representative of `p` has the largest
absolute value among its coordinates. -/
theorem abs_rep_le_abs_rep_maxAbsCoordIndex (p : ℙ ℝ (Fin (n + 1) → ℝ)) (l : Fin (n + 1)) :
    |p.rep l| ≤ |p.rep (maxAbsCoordIndex p)| :=
  (Finite.exists_max fun l ↦ |p.rep l|).choose_spec l

/-- The coordinate of index `maxAbsCoordIndex p` of the representative of `p` is nonzero. -/
theorem rep_maxAbsCoordIndex_ne_zero (p : ℙ ℝ (Fin (n + 1) → ℝ)) :
    p.rep (maxAbsCoordIndex p) ≠ 0 := by
  obtain ⟨l, hl⟩ : ∃ l, p.rep l ≠ 0 := by
    by_contra! h
    exact p.rep_ne_zero (funext h)
  exact abs_pos.mp ((abs_pos.mpr hl).trans_le (abs_rep_le_abs_rep_maxAbsCoordIndex p l))

/-- Real projective space `ℙ ℝ (Fin (n + 1) → ℝ)` is Hausdorff. -/
instance instT2SpaceRealProjectiveSpace : T2Space (ℙ ℝ (Fin (n + 1) → ℝ)) := by
  refine ⟨fun p q hpq ↦ ?_⟩
  by_cases hcommon : ∃ i, p.rep i ≠ 0 ∧ q.rep i ≠ 0
  · -- Some coordinate is nonzero for both lines: the chart of that index is injective on a set
    -- containing both, so open sets separating their images pull back to separating sets.
    obtain ⟨i, hp, hq⟩ := hcommon
    have hp' : p ∈ (affineChart i).source := hp
    have hq' : q ∈ (affineChart i).source := hq
    obtain ⟨V, W, hV, hW, hpV, hqW, hVW⟩ :=
      t2_separation fun h ↦ hpq ((affineChart i).injOn hp' hq' h)
    exact ⟨_, _, (affineChart i).isOpen_inter_preimage hV,
      (affineChart i).isOpen_inter_preimage hW, ⟨hp', hpV⟩, ⟨hq', hqW⟩,
      disjoint_left.mpr fun r hr1 hr2 ↦ disjoint_left.mp hVW hr1.2 hr2.2⟩
  · -- Otherwise let `i` and `k` index coordinates of largest absolute value of `p` and `q`.
    -- Then `q.rep i = 0` and `p.rep k = 0`, and the open conditions `|x k| < 2 |x i|` and
    -- `|x i| < |x k| / 2` on a line `x` hold at `p` and at `q` respectively, but never together.
    push Not at hcommon
    set i := maxAbsCoordIndex p
    have hpi := rep_maxAbsCoordIndex_ne_zero p
    have hqi : q.rep i = 0 := by_contra fun h ↦ h (hcommon i hpi)
    set k := maxAbsCoordIndex q
    have hqk := rep_maxAbsCoordIndex_ne_zero q
    have hpk : p.rep k = 0 := by_contra fun h ↦ hqk (hcommon k h)
    have hinv : ∀ (c : ℝ) (l l' : Fin (n + 1)) (a : ℝˣ) (v : Fin (n + 1) → ℝ),
        |(a • v) l| < c * |(a • v) l'| ↔ |v l| < c * |v l'| := by
      intro c l l' a v
      have ha : 0 < |(a : ℝ)| := abs_pos.mpr a.ne_zero
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, abs_mul]
      rw [mul_left_comm, mul_lt_mul_iff_right₀ ha]
    have hopen : ∀ (c : ℝ) (l l' : Fin (n + 1)),
        IsOpen {x : ℙ ℝ (Fin (n + 1) → ℝ) | |x.rep l| < c * |x.rep l'|} := by
      intro c l l'
      refine isOpen_setOf_rep (P := fun v ↦ |v l| < c * |v l'|) (hinv c l l') ?_
      have hc : ∀ l'' : Fin (n + 1), Continuous fun v : {v : Fin (n + 1) → ℝ // v ≠ 0} ↦
          |v.1 l''| := fun l'' ↦ ((continuous_apply l'').comp continuous_subtype_val).abs
      exact isOpen_lt (hc l) (continuous_const.mul (hc l'))
    refine ⟨{x | |x.rep k| < 2 * |x.rep i|}, {x | |x.rep i| < (1 / 2) * |x.rep k|},
      hopen _ _ _, hopen _ _ _, ?_, ?_, ?_⟩
    · change |p.rep k| < 2 * |p.rep i|
      rw [hpk, abs_zero]
      positivity
    · change |q.rep i| < (1 / 2) * |q.rep k|
      rw [hqi, abs_zero]
      positivity
    · refine disjoint_left.mpr fun x (hx1 : |x.rep k| < 2 * |x.rep i|)
        (hx2 : |x.rep i| < (1 / 2) * |x.rep k|) ↦ ?_
      have := abs_nonneg (x.rep i)
      linarith

/-- Real projective space `ℙ ℝ (Fin (n + 1) → ℝ)` is compact: it is the image of the unit
sphere of `Fin (n + 1) → ℝ` under the quotient map. -/
instance instCompactSpaceRealProjectiveSpace : CompactSpace (ℙ ℝ (Fin (n + 1) → ℝ)) := by
  have : CompactSpace (Metric.sphere (0 : Fin (n + 1) → ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let f : Metric.sphere (0 : Fin (n + 1) → ℝ) 1 → ℙ ℝ (Fin (n + 1) → ℝ) :=
    fun x ↦ mk ℝ x.1 (ne_zero_of_mem_unit_sphere x)
  have hf : Continuous f := continuous_mk (by fun_prop) _
  have hsurj : Surjective f := by
    intro p
    have hnorm : ‖p.rep‖ ≠ 0 := norm_ne_zero_iff.mpr p.rep_ne_zero
    refine ⟨⟨‖p.rep‖⁻¹ • p.rep, ?_⟩, ?_⟩
    · simp [norm_smul, hnorm]
    · conv_rhs => rw [← mk_rep p]
      exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖p.rep‖⁻¹, rfl⟩
  exact ⟨by simpa [hsurj.range_eq] using isCompact_range hf⟩

/-- Real projective space `ℙ ℝ (Fin (n + 1) → ℝ)` is a charted space modelled on
`EuclideanSpace ℝ (Fin n)`: its atlas consists of the `n + 1` affine charts, and the chart at
a line `p` is the affine chart whose index is a coordinate of maximal absolute value of the
representative of `p`. -/
instance instChartedSpaceRealProjectiveSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (ℙ ℝ (Fin (n + 1) → ℝ)) where
  atlas := range affineChart
  chartAt p := affineChart (maxAbsCoordIndex p)
  mem_chart_source p := rep_maxAbsCoordIndex_ne_zero p
  chart_mem_atlas _ := mem_range_self _

/-- The atlas of real projective space consists exactly of the affine charts. -/
theorem atlas_eq_range_affineChart :
    atlas (EuclideanSpace ℝ (Fin n)) (ℙ ℝ (Fin (n + 1) → ℝ)) = range affineChart :=
  rfl

/-- The chart of real projective space at a line `p` is the affine chart whose index is a
coordinate of maximal absolute value of the representative of `p`. -/
theorem chartAt_eq_affineChart (p : ℙ ℝ (Fin (n + 1) → ℝ)) :
    chartAt (EuclideanSpace ℝ (Fin n)) p = affineChart (maxAbsCoordIndex p) :=
  rfl

/-- Real projective space `ℙ ℝ (Fin (n + 1) → ℝ)` is second countable. -/
instance instSecondCountableTopologyRealProjectiveSpace :
    SecondCountableTopology (ℙ ℝ (Fin (n + 1) → ℝ)) :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) _

/-- Real projective space `ℙ ℝ (Fin (n + 1) → ℝ)` is an analytic manifold modelled on
`EuclideanSpace ℝ (Fin n)` without boundary; by the general instances it is then a `C^m`
manifold for every `m`, in particular a smooth one. -/
instance instIsManifoldRealProjectiveSpace : IsManifold (𝓡 n) ω (ℙ ℝ (Fin (n + 1) → ℝ)) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa using contDiffOn_affineChart_affineChart_symm i j

end Projectivization
