/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
public import MathlibExt.AlgebraicGeometry.SemialgebraicSets
public import Mathlib.Analysis.Convex.Intrinsic
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalZariskiClosure
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraCoalSetStrictGrowth
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraFiniteEpochSaturation
public import Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectraSpectrumNonconvexBeforeSaturation
import MathlibExt.Analysis.SpecialFunctions.ExpSumZeros
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General spectrum realization

`general_spectrum_realization`: for `n ≥ 2` and an admissible measurable size history `η`,
the occupation spectrum of `η` is the spectrum of a piecewise-constant history with `2n−1`
epochs.

The proof first writes the occupation spectrum as `sfsMatrix n` applied to the
first-coalescence vector of `η`. That vector is an integral of the exponential curve
`s ↦ (exp(−choose(m,2) s))ₘ` in the coalescent clock. A separation argument shows that it lies
in the interior of the cone spanned by dyadic clock cells: a functional that is nonpositive on
every cell and nonnegative on the first-coalescence vector gives a nonpositive exponential
sum, which must vanish at `n − 1` distinct clock values and is therefore zero.
Subtracting a small constant-size baseline leaves a finite
nonnegative combination of cells, which is a finite-epoch history; finite epoch saturation
then bounds the number of epochs by `2n−1`.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, remark following Theorem 8.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open MathlibExt.Biology.PopulationGenetics.Coalescent.VariableSFS
open MeasureTheory SFSClassLength

section Helpers

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset KingmanBlockCounting Filter Topology

/-! ### The coalescent clock of an admissible history -/

private lemma cumRate_lt {η : ℝ → ℝ} (hη : Admissible η) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : cumRate η a < cumRate η b := by
  have hia := hη.localRate a ha
  have hib := hη.localRate b (ha.trans hab.le)
  have hab' : IntervalIntegrable (fun s => (η s)⁻¹) volume a b := hia.symm.trans hib
  have hpos : 0 < ∫ s in a..b, (η s)⁻¹ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hab'
      (fun x hx => inv_pos.mpr (hη.pos x (ha.trans hx.1.le))) hab
  have e := intervalIntegral.integral_add_adjacent_intervals hia hab'
  unfold cumRate
  linarith

private lemma cumRate_pos {η : ℝ → ℝ} (hη : Admissible η) {t : ℝ} (ht : 0 < t) :
    0 < cumRate η t := by
  simpa [cumRate] using cumRate_lt hη le_rfl ht

private lemma integrableOn_survival {η : ℝ → ℝ} (hη : Admissible η) {a : ℕ} (ha : 1 ≤ a) :
    IntegrableOn (fun t => Real.exp (-(a : ℝ) * cumRate η t)) (Set.Ioi 0) := by
  have hf := hη.pairSurvival
  refine Integrable.mono' hf ((hf.aestronglyMeasurable.pow a).congr
    (Eventually.of_forall fun t => ?_)) ?_
  · change Real.exp (-cumRate η t) ^ a = Real.exp (-(a : ℝ) * cumRate η t)
    rw [← Real.exp_nat_mul]
    ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := cumRate_pos hη ht
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith

/-! ### The occupation spectrum of an admissible history -/

private lemma integratedBlock_general {n : ℕ} {η : ℝ → ℝ} (hη : Admissible η)
    (j : Fin (n - 1)) :
    (∫ t in Set.Ioi (0 : ℝ), tavareProb n (j.val + 2) (cumRate η t)) =
      ∑ m : Fin (n - 1), blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
        blockCountingLeftEigen n (lineageIndex m) (lineageIndex j) * coalVector n η m := by
  let w (m : Fin (n - 1)) := blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
    blockCountingLeftEigen n (lineageIndex m) (lineageIndex j)
  let f (m : Fin (n - 1)) (t : ℝ) := Real.exp (-((m.val + 2).choose 2 : ℝ) * cumRate η t)
  have e (t : ℝ) : tavareProb n (j.val + 2) (cumRate η t) = ∑ m, w m * f m t := by
    change tavareProb (Fin.last n).val (lineageIndex j).val _ = _
    rw [← exp_blockCountingGenerator_apply n _ (Fin.last n) (lineageIndex j) (by
      change 1 ≤ j.val + 2; omega) (Fin.le_last _), exp_smul_blockCountingGenerator,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    refine (Finset.sum_of_injOn (s := (univ : Finset (Fin (n - 1))))
      (t := (univ : Finset (Fin (n + 1)))) lineageIndex ?_ ?_ ?_ ?_).symm
    · intro a _ b _ hab
      apply Fin.ext
      have := congrArg Fin.val hab
      change a.val + 2 = b.val + 2 at this
      omega
    · simp
    · intro m _ hm
      have hm2 : m.val < 2 := by
        by_contra! hge
        apply hm
        refine ⟨⟨m.val - 2, by have := m.isLt; omega⟩, mem_univ _, Fin.ext ?_⟩
        exact Nat.sub_add_cancel hge
      have he : blockCountingLeftEigen n m (lineageIndex j) = 0 := by
        change (if m.val = 0 then (if j.val + 2 = 0 then 1 else 0) else
          if j.val + 2 ≤ m.val then _ else 0) = 0
        simp [show ¬ j.val + 2 ≤ m.val by omega]
      rw [he, mul_zero]
    · intro m _
      dsimp [w, f, blockCountingEigenvalue, lineageIndex]
      rw [mul_comm (cumRate _ _)]
      ring
  change (∫ t in Set.Ioi (0 : ℝ), tavareProb n (j.val + 2) (cumRate η t)) = _
  simp_rw [e]
  rw [integral_finsetSum _ (fun m _ =>
    (integrableOn_survival hη (a := (m.val + 2).choose 2)
      (Nat.choose_pos (by omega))).const_mul (w m))]
  exact sum_congr rfl fun m _ => integral_const_mul _ _

private lemma occupationSpectrum_eq_general {n : ℕ} {η : ℝ → ℝ} (hη : Admissible η) :
    occupationSpectrum n η = (sfsMatrix n).mulVec (coalVector n η) := by
  funext i
  let g (j : ℕ) := sfsKernel n (i.val + 1) j *
    ∫ t in Set.Ioi (0 : ℝ), tavareProb n j (cumRate η t)
  have reindex : ∑ j ∈ Icc 2 n, g j = ∑ j : Fin (n - 1), g (j.val + 2) := by
    symm
    apply sum_of_injOn (fun j : Fin (n - 1) => j.val + 2)
    · intro j _ l _ hjl
      exact Fin.ext (Nat.add_right_cancel hjl)
    · intro j _
      change j.val + 2 ∈ Icc 2 n
      exact mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩
    · intro m hm hm'
      exfalso
      apply hm'
      obtain ⟨h₂, hn⟩ := mem_Icc.mp hm
      exact ⟨⟨m - 2, by omega⟩, mem_univ _, Nat.sub_add_cancel h₂⟩
    · simp
  change 2 / 2 * (∑ j ∈ Icc 2 n, g j) = _
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, reindex]
  simp only [g, integratedBlock_general hη, mul_sum, Matrix.mulVec, dotProduct, sfsMatrix,
    Matrix.of_apply, classWeight_eq_shifted, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

/-! ### Dyadic clock cells -/

/-- Mesh `2⁻ᵏ` of the `k`-th dyadic grid in the coalescent clock. -/
private def mesh (k : ℕ) : ℝ := ((2 : ℝ) ^ k)⁻¹

private lemma mesh_pos (k : ℕ) : 0 < mesh k := inv_pos.mpr (pow_pos two_pos k)

private lemma mesh_succ (k : ℕ) : mesh k = 2 * mesh (k + 1) := by
  unfold mesh
  rw [pow_succ]
  field_simp

/-- The pair count `choose(i+2,2)` as a real rate. -/
private def pairRate {n : ℕ} (i : Fin (n - 1)) : ℝ := ((i.val + 2).choose 2 : ℕ)

private lemma pairRate_pos {n : ℕ} (i : Fin (n - 1)) : 0 < pairRate i :=
  Nat.cast_pos.mpr (Nat.choose_pos (by omega))

private lemma pairRate_strictMono {n : ℕ} : StrictMono (pairRate (n := n)) := by
  intro i i' h
  have h' : (i.val : ℝ) < i'.val := Nat.cast_lt.mpr h
  simp only [pairRate, Nat.cast_choose_two]
  push_cast
  nlinarith

/-- The first-coalescence vector of the clock cell `[j 2⁻ᵏ, (j+1) 2⁻ᵏ]` with unit size. -/
private def cellVec (n k j : ℕ) : Fin (n - 1) → ℝ := fun i =>
  (Real.exp (-(mesh k * pairRate i)) ^ j - Real.exp (-(mesh k * pairRate i)) ^ (j + 1)) /
    pairRate i

private lemma cell_split (n k j : ℕ) :
    cellVec n k j = cellVec n (k + 1) (2 * j) + cellVec n (k + 1) (2 * j + 1) := by
  ext i
  have hr : Real.exp (-(mesh k * pairRate i)) = Real.exp (-(mesh (k + 1) * pairRate i)) ^ 2 := by
    rw [mesh_succ, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp only [cellVec, Pi.add_apply, hr, ← pow_mul]
  ring

/-- Nonnegative combinations of the cells of the `k`-th dyadic grid. -/
private def InLevel (n k : ℕ) (v : Fin (n - 1) → ℝ) : Prop :=
  ∃ (L : ℕ) (w : ℕ → ℝ), (∀ j, 0 ≤ w j) ∧ v = ∑ j ∈ range L, w j • cellVec n k j

private lemma inLevel_succ {n k : ℕ} {v : Fin (n - 1) → ℝ} (hv : InLevel n k v) :
    InLevel n (k + 1) v := by
  obtain ⟨L, w, hw, rfl⟩ := hv
  refine ⟨2 * L, fun l => w (l / 2), fun l => hw _, ?_⟩
  induction L with
  | zero => simp
  | succ L ih =>
    have e2 : ∑ l ∈ range (2 * (L + 1)), w (l / 2) • cellVec n (k + 1) l =
        (∑ l ∈ range (2 * L), w (l / 2) • cellVec n (k + 1) l) +
          w (2 * L / 2) • cellVec n (k + 1) (2 * L) +
          w ((2 * L + 1) / 2) • cellVec n (k + 1) (2 * L + 1) := by
      rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    rw [sum_range_succ, e2, ih, cell_split, show (2 * L + 1) / 2 = L by omega,
      show 2 * L / 2 = L by omega, smul_add, add_assoc]

private lemma inLevel_mono {n k k' : ℕ} (hk : k ≤ k') {v : Fin (n - 1) → ℝ}
    (hv : InLevel n k v) : InLevel n k' v := by
  induction k', hk using Nat.le_induction with
  | base => exact hv
  | succ k' _ ih => exact inLevel_succ ih

private lemma sum_pad (n k : ℕ) (w : ℕ → ℝ) {L L' : ℕ} (h : L ≤ L') :
    ∑ j ∈ range L', (if j < L then w j else 0) • cellVec n k j =
      ∑ j ∈ range L, w j • cellVec n k j := by
  rw [← sum_range_add_sum_Ico _ h,
    sum_eq_zero (s := Ico L L') (fun j hj => by
      simp only [mem_Ico] at hj
      simp [show ¬ j < L by omega]), add_zero]
  exact sum_congr rfl fun j hj => by simp [mem_range.mp hj]

private lemma inLevel_add {n k : ℕ} {v u : Fin (n - 1) → ℝ} (hv : InLevel n k v)
    (hu : InLevel n k u) : InLevel n k (v + u) := by
  obtain ⟨L₁, w₁, hw₁, rfl⟩ := hv
  obtain ⟨L₂, w₂, hw₂, rfl⟩ := hu
  refine ⟨L₁ + L₂, fun j => (if j < L₁ then w₁ j else 0) + (if j < L₂ then w₂ j else 0),
    fun j => add_nonneg (by split_ifs; exacts [hw₁ j, le_rfl])
      (by split_ifs; exacts [hw₂ j, le_rfl]), ?_⟩
  simp only [add_smul, sum_add_distrib]
  rw [sum_pad n k w₁ (by omega), sum_pad n k w₂ (by omega)]

private lemma inLevel_smul {n k : ℕ} {v : Fin (n - 1) → ℝ} (hv : InLevel n k v) {t : ℝ}
    (ht : 0 ≤ t) : InLevel n k (t • v) := by
  obtain ⟨L, w, hw, rfl⟩ := hv
  refine ⟨L, fun j => t * w j, fun j => mul_nonneg ht (hw j), ?_⟩
  rw [smul_sum]
  exact sum_congr rfl fun j _ => smul_smul _ _ _

/-- The cone spanned by all dyadic clock cells. -/
private def cellCone (n : ℕ) : Set (Fin (n - 1) → ℝ) := {v | ∃ k, InLevel n k v}

private lemma cellCone_convex (n : ℕ) : Convex ℝ (cellCone n) := by
  rintro v ⟨k₁, h₁⟩ u ⟨k₂, h₂⟩ a b ha hb _
  exact ⟨k₁ + k₂, inLevel_add (inLevel_smul (inLevel_mono (by omega) h₁) ha)
    (inLevel_smul (inLevel_mono (by omega) h₂) hb)⟩

private lemma zero_mem_cellCone (n : ℕ) : (0 : Fin (n - 1) → ℝ) ∈ cellCone n :=
  ⟨0, 0, fun _ => 0, fun _ => le_rfl, by simp⟩

private lemma smul_mem_cellCone {n : ℕ} {v : Fin (n - 1) → ℝ} (hv : v ∈ cellCone n) {t : ℝ}
    (ht : 0 ≤ t) : t • v ∈ cellCone n := by
  obtain ⟨k, hk⟩ := hv
  exact ⟨k, inLevel_smul hk ht⟩

private lemma cellVec_mem_cellCone (n k j : ℕ) : cellVec n k j ∈ cellCone n :=
  ⟨k, j + 1, fun l => if l = j then 1 else 0, fun l => by dsimp only; split_ifs <;> norm_num, by
    simp [ite_smul]⟩

/-! ### Separation -/

private lemma mem_interior_of_sep {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : Convex ℝ C) (h0 : (0 : V) ∈ C)
    (hsmul : ∀ v ∈ C, ∀ t : ℝ, 0 ≤ t → t • v ∈ C) {c : V}
    (hsep : ∀ f : V →L[ℝ] ℝ, (∀ v ∈ C, f v ≤ 0) → 0 ≤ f c → f = 0) : c ∈ interior C := by
  by_contra hc
  by_cases hne : (interior C).Nonempty
  · obtain ⟨f, u, hf0, hfC, hfc⟩ := geometric_hahn_banach_of_nonempty_interior hC
      (convex_singleton c) (Set.disjoint_singleton_right.mpr hc) hne (Set.singleton_nonempty c)
    have hu : 0 ≤ u := by simpa using hfC 0 h0
    have hfc' : u ≤ f c := hfc c rfl
    refine hf0 (hsep f (fun v hv => ?_) (hu.trans hfc'))
    by_contra hpos
    have hpos' : 0 < f v := lt_of_not_ge hpos
    have := hfC _ (hsmul v hv ((u + 1) / f v) (div_nonneg (by linarith) hpos'.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos'.ne'] at this
    linarith
  · have hspan : affineSpan ℝ C ≠ ⊤ := fun h =>
      hne ((hC.interior_nonempty_iff_affineSpan_eq_top).mpr h)
    have hlt : Submodule.span ℝ C < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun h => hspan ?_
      rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0, h0⟩,
        vectorSpan_eq_span_vsub_set_right ℝ h0]
      simpa using h
    obtain ⟨g, hg0, hgk⟩ := (Submodule.span ℝ C).exists_le_ker_of_lt_top hlt
    have hgC : ∀ v ∈ C, g v = 0 := fun v hv => hgk (Submodule.subset_span hv)
    let f : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap g
    have hf : ∀ v, f v = g v := fun _ => rfl
    rcases le_total 0 (g c) with h | h
    · have := hsep f (fun v hv => by rw [hf, hgC v hv]) (by rw [hf]; exact h)
      exact hg0 (LinearMap.ext fun v => by rw [← hf, this]; rfl)
    · have := hsep (-f) (fun v hv => by simp [hf, hgC v hv]) (by simp [hf, h])
      exact hg0 (LinearMap.ext fun v => by
        have hv := congrArg (fun φ : V →L[ℝ] ℝ => φ v) this
        simpa [hf] using hv)

private lemma exists_pos_sub_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C : Set V} {c : V} (hc : c ∈ interior C) (v₀ : V) :
    ∃ b : ℝ, 0 < b ∧ c - b • v₀ ∈ C := by
  have hcont : Continuous fun b : ℝ => c - b • v₀ := by fun_prop
  have hmem : (fun b : ℝ => c - b • v₀) ⁻¹' interior C ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hc)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε / 2, half_pos hε, interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  linarith

/-! ### The exponential sum attached to a functional -/

/-- `∑ᵢ φᵢ exp(−s choose(i+2,2))`, the functional `φ` evaluated on the exponential curve. -/
private def expPoly {n : ℕ} (φ : Fin (n - 1) → ℝ) (s : ℝ) : ℝ :=
  ∑ i, φ i * Real.exp (-(s * pairRate i))

private lemma continuous_expPoly {n : ℕ} (φ : Fin (n - 1) → ℝ) : Continuous (expPoly φ) := by
  unfold expPoly
  fun_prop

private lemma integral_expPoly {n : ℕ} (φ : Fin (n - 1) → ℝ) (k j : ℕ) :
    ∫ s in (j * mesh k)..((j + 1) * mesh k), expPoly φ s = ∑ i, cellVec n k j i * φ i := by
  let F (s : ℝ) := ∑ i, φ i * (-Real.exp (-(s * pairRate i)) / pairRate i)
  have hF (s : ℝ) : HasDerivAt F (expPoly φ s) s := by
    apply HasDerivAt.fun_sum
    intro i _
    have h1 := (((((hasDerivAt_id' s).mul_const (pairRate i)).neg.exp).neg.div_const
      (pairRate i)).const_mul (φ i))
    exact h1.congr_deriv (by simp only [Pi.neg_apply, one_mul, mul_neg, neg_neg, mul_div_assoc,
      div_self (pairRate_pos i).ne', mul_one])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((continuous_expPoly φ).intervalIntegrable _ _), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [cellVec, ← Real.exp_nat_mul]
  push_cast
  field_simp [(pairRate_pos i).ne']
  ring_nf

/-- A functional that is nonpositive on every dyadic cell gives an exponential sum that is
nonpositive at every positive clock value. -/
private lemma expPoly_nonpos {n : ℕ} (φ : Fin (n - 1) → ℝ)
    (hcell : ∀ k j, ∑ i, cellVec n k j i * φ i ≤ 0) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    expPoly φ s₀ ≤ 0 := by
  by_contra hpos
  have hpos' : 0 < expPoly φ s₀ := lt_of_not_ge hpos
  have hmem : expPoly φ ⁻¹' Set.Ioi 0 ∈ 𝓝 s₀ :=
    (continuous_expPoly φ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos')
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hmk : mesh k < ε := by rw [mesh, ← inv_pow]; exact hk
  have hδ := mesh_pos k
  set δ := mesh k
  set j := ⌊s₀ / δ⌋₊
  have hj₁ : (j : ℝ) * δ ≤ s₀ := by
    have := Nat.floor_le (div_nonneg hs₀.le hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hj₂ : s₀ < ((j : ℝ) + 1) * δ := by
    have := Nat.lt_floor_add_one (s₀ / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hint := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_expPoly φ).intervalIntegrable ((j : ℝ) * δ) (((j : ℝ) + 1) * δ))
    (fun x hx => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> nlinarith [hx.1, hx.2])) (by nlinarith)
  rw [integral_expPoly] at hint
  linarith [hcell k j]

/-- The analytic core: a functional nonpositive on the cell cone and nonnegative at the
first-coalescence vector of an admissible history vanishes. -/
private lemma cone_sep {n : ℕ} {η : ℝ → ℝ} (hη : Admissible η)
    (f : (Fin (n - 1) → ℝ) →L[ℝ] ℝ) (hfC : ∀ v ∈ cellCone n, f v ≤ 0)
    (hfc : 0 ≤ f (coalVector n η)) : f = 0 := by
  let φ (i : Fin (n - 1)) : ℝ := f fun j => if i = j then 1 else 0
  have hf (v : Fin (n - 1) → ℝ) : f v = ∑ i, v i * φ i := by
    simpa [smul_eq_mul] using LinearMap.pi_apply_eq_sum_univ (f : (Fin (n - 1) → ℝ) →ₗ[ℝ] ℝ) v
  have hcell (k j : ℕ) : ∑ i, cellVec n k j i * φ i ≤ 0 := by
    rw [← hf]
    exact hfC _ (cellVec_mem_cellCone n k j)
  have hint (i : Fin (n - 1)) : IntegrableOn
      (fun t => φ i * Real.exp (-(cumRate η t * pairRate i))) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ((integrableOn_survival hη (a := (i.val + 2).choose 2)
      (Nat.choose_pos (by omega))).const_mul (φ i)) (fun t _ => ?_) measurableSet_Ioi
    simp only [pairRate]
    ring_nf
  have hfc' : f (coalVector n η) = ∫ t in Set.Ioi 0, expPoly φ (cumRate η t) := by
    rw [hf]
    simp only [expPoly]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, mul_comm]
    congr 1
    simp only [coalVector, firstCoalMean_eq_integral, pairRate]
    congr 1
    ext t
    ring_nf
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun t => -expPoly φ (cumRate η t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa using expPoly_nonpos φ hcell (cumRate_pos hη ht)
  have hintp : Integrable (fun t => -expPoly φ (cumRate η t)) (volume.restrict (Set.Ioi 0)) := by
    simp only [expPoly]
    exact (integrable_finsetSum _ fun i _ => hint i).neg
  have hzero : ∫ t in Set.Ioi 0, -expPoly φ (cumRate η t) = 0 :=
    le_antisymm (by rw [integral_neg]; linarith) (integral_nonneg_of_ae hnn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hintp).mp hzero
  have hpt (i : Fin (n - 1)) : ∃ t ∈ Set.Ioo (i.val : ℝ) (i.val + 1),
      expPoly φ (cumRate η t) = 0 := by
    have hvol : volume (Set.Ioo (i.val : ℝ) (i.val + 1)) ≠ 0 := by simp [Real.volume_Ioo]
    have hsub : Set.Ioo (i.val : ℝ) (i.val + 1) ⊆ Set.Ioi 0 := fun t ht =>
      lt_of_le_of_lt (Nat.cast_nonneg _) ht.1
    have hae' := ae_restrict_of_ae_restrict_of_subset hsub hae
    refine Measure.exists_mem_of_measure_ne_zero_of_ae hvol ?_
    filter_upwards [hae'] with t ht
    simpa using ht
  choose T hT hT0 using hpt
  let s (i : Fin (n - 1)) : ℝ := cumRate η (T i)
  have hs : StrictMono s := by
    intro i i' h
    have h' : (i.val : ℝ) + 1 ≤ i'.val := by exact_mod_cast Nat.succ_le_of_lt h
    exact cumRate_lt hη (lt_of_le_of_lt (Nat.cast_nonneg _) (hT i).1).le
      (by linarith [(hT i).2, (hT i').1])
  let cf (u : ℝ) : ℝ := ∑ i, if pairRate i = u then φ i else 0
  have hcf (i : Fin (n - 1)) : cf (pairRate i) = φ i := by
    simp [cf, pairRate_strictMono.injective.eq_iff]
  have hzeroφ := Real.eq_zero_of_sum_mul_exp_eq_zero (S := univ.image pairRate)
    (P := univ.image s)
    (by rw [card_image_of_injective _ hs.injective]; exact card_image_le) cf (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      rw [sum_image (fun x _ y _ hxy => pairRate_strictMono.injective hxy)]
      simp only [hcf]
      have := hT0 i
      simp only [expPoly] at this
      rw [← this])
  have hφ (i : Fin (n - 1)) : φ i = 0 := by
    rw [← hcf]
    exact hzeroφ _ (mem_image_of_mem _ (mem_univ _))
  ext v
  rw [hf]
  simp [hφ]

/-! ### Realization by finite-epoch histories -/

private lemma epochSum_geom (L a : ℕ) (ha : 0 < a) (q b : ℝ) (w : ℕ → ℝ) :
    epochSum (L + 1) a (fun j => if j < L then q else 0) (fun j => b + if j < L then w j else 0) =
      ∑ j ∈ range L, w j * (((q ^ a) ^ j - (q ^ a) ^ (j + 1)) / a) + b / a := by
  rw [epochSum, sum_range_succ]
  have hprod (j : ℕ) (hj : j ≤ L) :
      ∏ l ∈ range j, (if l < L then q else 0) ^ a = (q ^ a) ^ j := by
    rw [prod_congr rfl (fun l hl => by
      rw [ite_eq_left (by simp only [mem_range] at hl; omega)]), prod_const, card_range]
  have hterm : ∀ j ∈ range L, (b + if j < L then w j else 0) / a *
      (∏ l ∈ range j, (if l < L then q else 0) ^ a) * (1 - (if j < L then q else 0) ^ a) =
        w j * (((q ^ a) ^ j - (q ^ a) ^ (j + 1)) / a) +
          b / a * ((q ^ a) ^ j - (q ^ a) ^ (j + 1)) := by
    intro j hj
    have hjL := mem_range.mp hj
    rw [hprod j hjL.le, ite_eq_left hjL, ite_eq_left hjL]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, sum_range_sub' (fun j => (q ^ a) ^ j),
    hprod L le_rfl, ite_eq_right (lt_irrefl L), ite_eq_right (lt_irrefl L), add_zero,
    zero_pow ha.ne']
  ring

private lemma mem_coalSet_of_inLevel {n k : ℕ} {v : Fin (n - 1) → ℝ} (hv : InLevel n k v)
    {b : ℝ} (hb : 0 < b) :
    ∃ K, 0 < K ∧ v + b • (fun i : Fin (n - 1) => 1 / pairRate i) ∈ coalSet n K := by
  obtain ⟨L, w, hw, rfl⟩ := hv
  refine ⟨L + 1, L.succ_pos, (mem_coalSet_iff_epochSum L.succ_pos _).mpr
    ⟨fun j => if j < L then Real.exp (-mesh k) else 0, fun j => b + if j < L then w j else 0,
      fun j hj => ?_, by simp, fun j _ => ?_, fun i => ?_⟩⟩
  · dsimp only
    rw [ite_eq_left (by omega)]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mesh_pos k))⟩
  · dsimp only
    split_ifs
    · linarith [hw j]
    · linarith
  · have ha : 0 < (i.val + 2).choose 2 := Nat.choose_pos (by omega)
    rw [epochSum_geom L _ ha]
    have hq : Real.exp (-mesh k) ^ ((i.val + 2).choose 2) =
        Real.exp (-(mesh k * pairRate i)) := by
      rw [← Real.exp_nat_mul]
      simp only [pairRate]
      ring_nf
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cellVec, hq]
    simp only [pairRate]
    ring

private lemma coalSet_succ_subset {n l : ℕ} : coalSet n (l + 1) ⊆ coalSet n (l + 2) := by
  intro c hc
  obtain ⟨x, y, hx, hlast, hy, hc⟩ := (mem_coalSet_iff_epochSum l.succ_pos c).mp hc
  refine (mem_coalSet_iff_epochSum (by omega) c).mpr
    ⟨fun j => if j < l then x j else if j = l then 1 / 2 else 0,
      fun j => if j ≤ l then y j else y l, fun j hj => ?_, by simp, fun j hj => ?_,
      fun i => ?_⟩
  · dsimp only
    split_ifs with h₁ h₂
    · exact hx j (by omega)
    · exact ⟨by norm_num, by norm_num⟩
    · omega
  · dsimp only
    split_ifs
    · exact hy j (by omega)
    · exact hy l (by omega)
  · rw [hc i]
    have ha : (i.val + 2).choose 2 ≠ 0 := (Nat.choose_pos (by omega)).ne'
    set a := (i.val + 2).choose 2
    have hlast' : x l = 0 := by simpa using hlast
    simp only [epochSum]
    rw [show l + 2 = l + 1 + 1 from rfl, sum_range_succ _ (l + 1), sum_range_succ _ l,
      sum_range_succ _ l, prod_range_succ _ l]
    have hP : ∏ r ∈ range l, (if r < l then x r else if r = l then 1 / 2 else 0) ^ a =
        ∏ r ∈ range l, x r ^ a :=
      prod_congr rfl fun r hr => by rw [ite_eq_left (mem_range.mp hr)]
    have hS : ∑ j ∈ range l, (if j ≤ l then y j else y l) / a *
        (∏ r ∈ range j, (if r < l then x r else if r = l then 1 / 2 else 0) ^ a) *
          (1 - (if j < l then x j else if j = l then 1 / 2 else 0) ^ a) =
        ∑ j ∈ range l, y j / a * (∏ r ∈ range j, x r ^ a) * (1 - x j ^ a) := by
      refine sum_congr rfl fun j hj => ?_
      have hjl := mem_range.mp hj
      rw [ite_eq_left hjl.le, ite_eq_left hjl, prod_congr rfl fun r hr => by
        rw [ite_eq_left (by simp only [mem_range] at hr; omega)]]
    rw [hS, hP]
    simp only [lt_irrefl, ite_false, le_refl, ite_true, hlast', zero_pow ha,
      show ¬ l + 1 < l by omega, show l + 1 ≠ l by omega, show ¬ l + 1 ≤ l by omega]
    ring

private lemma coalSet_mono {n k k' : ℕ} (hk : 0 < k) (hkk : k ≤ k') :
    coalSet n k ⊆ coalSet n k' := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ k' hk' ih =>
    obtain ⟨l, rfl⟩ : ∃ l, k' = l + 1 := ⟨k' - 1, by omega⟩
    exact ih.trans coalSet_succ_subset

end Helpers

set_option linter.unusedVariables false in
/-- For `n ≥ 2` and measurable `η` positive on nonnegative times, assume locally integrable
reciprocal size and integrable pair survival `exp(−Rη(t))` on `(0,∞)`. The occupation spectrum
of `η` is attained by a piecewise-constant history with `2n−1` epochs; adjacent sizes may
agree. This is the finite-mean formulation of the remark following Theorem 8, not a density
assertion or an already proved extension of the piecewise formula. -/
public theorem general_spectrum_realization {n : ℕ} (hn : 2 ≤ n) (η : ℝ → ℝ)
    (hmeas : Measurable η) (hη : Admissible η) :
    occupationSpectrum n η ∈ spectrumSet n (2 * n - 1)
    := by
  have hint : coalVector n η ∈ interior (cellCone n) :=
    mem_interior_of_sep (cellCone_convex n) (zero_mem_cellCone n)
      (fun _ hv _ ht => smul_mem_cellCone hv ht) (cone_sep hη)
  obtain ⟨b, hb, ⟨k, hk⟩⟩ := exists_pos_sub_mem hint (fun i : Fin (n - 1) => 1 / pairRate i)
  obtain ⟨K, hK, hKmem⟩ := mem_coalSet_of_inLevel hk hb
  rw [sub_add_cancel] at hKmem
  obtain ⟨κ, ⟨⟨hκ0, hκ⟩, -⟩, -, hκle⟩ := finite_epoch_saturation hn
  obtain ⟨c, hc, he⟩ := hκ K hK ⟨_, hKmem, rfl⟩
  rw [occupationSpectrum_eq_general hη]
  exact ⟨c, coalSet_mono hκ0 hκle hc, he⟩

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
