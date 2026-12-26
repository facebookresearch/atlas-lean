/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
import MathlibExt.Analysis.ODE.InvariantRegions
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.LinearAlgebra.Matrix.MoorePenrose
import MathlibExt.LinearAlgebra.Matrix.SylvesterEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Small-gain criterion for Hill-type gene networks

The small-gain criterion for global exponential stability of a Hill-type gene
network relative to the nonnegative orthant is stated in
`small_gain_criterion_hill_gene_network`.
-/

@[expose] public section

namespace WantedExt.Biology.HillGeneNetworkSmallGainWanted

open Matrix

/-- Regulatory role of protein `j` on mRNA species `i`: no regulation, activation
(`+α g` term) or repression (`α - α g` term). -/
inductive GeneRegulation
  | none | activation | repression
  deriving DecidableEq

/-- Regulation matrix entry: $0$ for no regulation, $-\alpha_{ij}$ for activation and
$\alpha_{ij}$ for repression. -/
def regulationMatrix {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) : Matrix (Fin n) (Fin m) ℝ :=
  fun i j ↦ match mode i j with
    | .none => 0
    | .activation => -α i j
    | .repression => α i j

/-- Constant offset of repressor terms on mRNA species `i`: the sum of `α i j`
over repressor inputs. -/
def repressorOffset {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) (i : Fin n) : ℝ :=
  ∑ j, match mode i j with
    | .repression => α i j
    | _ => 0

/-- Hill activation function `g p = (p / β) ^ H / (1 + (p / β) ^ H)` with
threshold `β` and coefficient `H`, via `Real.rpow`. The source domain is `p ≥ 0`. -/
noncomputable def hillActivation (β H : ℝ) (p : ℝ) : ℝ :=
  Real.rpow (p / β) H / (1 + Real.rpow (p / β) H)

/-- Sector (slope) condition for `g` on $[0, \infty)$ with constant `γ`: monotonicity
$0 \le \big(g(p+e) - g(p)\big)e$, the sector bound $\big(g(p+e) - g(p)\big)e \le \gamma e^2$
and the Lipschitz bound $\lvert g(p+e) - g(p)\rvert \le \gamma\lvert e\rvert$. -/
def IsSectorBound (g : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∀ p e : ℝ, 0 ≤ p → 0 ≤ p + e →
    0 ≤ (g (p + e) - g p) * e ∧ (g (p + e) - g p) * e ≤ γ * e ^ 2 ∧
      |g (p + e) - g p| ≤ γ * |e|

/-- Closed-loop state matrix `A_c = (A, 0; D, C)` with `A = diag(-k_m)`,
`C = diag(-k_p)` and translation block `D`. -/
def closedLoopA {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal fun i ↦ -k_m i)
    (0 : Matrix (Fin n) (Fin m) ℝ) D (Matrix.diagonal fun j ↦ -k_p j)

/-- Closed-loop input matrix `B_c = (B; 0)` stacking the regulation matrix over
a zero block. -/
def closedLoopB {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) :
    Matrix (Fin n ⊕ Fin m) (Fin m) ℝ :=
  fun s j ↦ match s with
    | .inl i => regulationMatrix α mode i j
    | .inr _ => 0

/-- Closed-loop output matrix `C_c = (0, I)` selecting protein concentrations. -/
def closedLoopC (n m : ℕ) : Matrix (Fin m) (Fin n ⊕ Fin m) ℝ :=
  fun j s ↦ match s with
    | .inl _ => 0
    | .inr j' => if j' = j then 1 else 0

/-- Constant offset vector `l`, with the repressor offsets on the mRNA block and
zeros on the protein block. -/
def closedLoopOffset {n m : ℕ} (α : Fin n → Fin m → ℝ)
    (mode : Fin n → Fin m → GeneRegulation) : Fin n ⊕ Fin m → ℝ :=
  fun s ↦ match s with
    | .inl i => repressorOffset α mode i
    | .inr _ => 0

/-- Lur'e vector field `F x = A_c x - B_c g (C_c x) + l` of the mRNA–protein
network with state `x = (m, p)`. -/
noncomputable def geneField {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (β H : ℝ) :
    (Fin n ⊕ Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ) :=
  fun x ↦ closedLoopA k_m k_p D *ᵥ x
    - closedLoopB α mode *ᵥ (fun j ↦ hillActivation β H ((closedLoopC n m *ᵥ x) j))
    + closedLoopOffset α mode

/-- Complex transfer matrix `G(s) = C_c (s I - A_c)⁻¹ B_c`. -/
noncomputable def transferMatrix {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  (closedLoopC n m).map (algebraMap ℝ ℂ) *
    (s • (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) -
      (closedLoopA k_m k_p D).map (algebraMap ℝ ℂ))⁻¹ *
    (closedLoopB α mode).map (algebraMap ℝ ℂ)

/-- Induced Euclidean operator norm of the complex transfer matrix at `i ω`. -/
noncomputable def frequencyGain {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (ω : ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (transferMatrix k_m k_p α mode D (Complex.I * (ω : ℂ))))‖

/-- A uniform upper bound strictly below `1 / γ`, equivalently the strict supremum
bound `sup_ω ‖G(i ω)‖₂ < 1 / γ`. -/
def HasStrictFrequencyGainBound {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) : Prop :=
  ∃ q : ℝ, q < 1 / γ ∧ ∀ ω : ℝ, frequencyGain k_m k_p α mode D ω ≤ q

/-- A symmetric positive definite matrix `P` such that
$A_c^{\mathsf T}P + PA_c + PB_cB_c^{\mathsf T}P + \gamma^2 C_c^{\mathsf T}C_c$ is negative definite
(the strict small-gain matrix inequality). -/
def IsSmallGainCertificate {n m : ℕ} (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) : Prop :=
  P.IsSymm ∧ P.PosDef ∧
    (-((closedLoopA k_m k_p D)ᵀ * P + P * closedLoopA k_m k_p D +
      P * closedLoopB α mode * (closedLoopB α mode)ᵀ * P +
      γ ^ 2 • ((closedLoopC n m)ᵀ * closedLoopC n m))).PosDef

open Set Filter
open scoped Topology

private lemma sector_pos {β H γ : ℝ} (hβ : 0 < β) (hH : 1 ≤ H)
    (hsector : IsSectorBound (hillActivation β H) γ) : 0 < γ := by
  have h := (hsector 0 β le_rfl (by simpa using hβ.le)).2.2
  have hH0 : H ≠ 0 := by linarith
  have hhalf : hillActivation β H β = 1 / 2 := by
    simp [hillActivation, hβ.ne', show (1 : ℝ) + 1 = 2 by norm_num]
  rw [zero_add, hhalf, show hillActivation β H 0 = 0 by
    simp [hillActivation, Real.zero_rpow hH0], sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_pos hβ] at h
  exact pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) h) hβ.le

private lemma closedLoopA_hurwitz {n m : ℕ} {k_m : Fin n → ℝ} {k_p : Fin m → ℝ}
    (D : Matrix (Fin m) (Fin n) ℝ) (hkm : ∀ i, 0 < k_m i) (hkp : ∀ j, 0 < k_p j) :
    (closedLoopA k_m k_p D).IsHurwitz := by
  intro μ hμ
  rw [closedLoopA, fromBlocks_map, Matrix.map_zero _ (map_zero _),
    mem_spectrum_iff_isRoot_charpoly, charpoly_fromBlocks_zero₁₂, Polynomial.IsRoot,
    Polynomial.eval_mul, mul_eq_zero, ← Polynomial.IsRoot, ← Polynomial.IsRoot,
    ← mem_spectrum_iff_isRoot_charpoly, ← mem_spectrum_iff_isRoot_charpoly,
    Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
    spectrum_diagonal, spectrum_diagonal] at hμ
  rcases hμ with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · simpa using hkm i
  · simpa using hkp j

@[simp] private lemma closedLoopC_mulVec {n m : ℕ} (x : Fin n ⊕ Fin m → ℝ) (j : Fin m) :
    (closedLoopC n m *ᵥ x) j = x (Sum.inr j) := by
  simp [closedLoopC, mulVec, dotProduct, Fintype.sum_sum_type, ite_mul]

private lemma hillActivation_bounds {β H p : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) :
    0 ≤ hillActivation β H p ∧ hillActivation β H p ≤ 1 := by
  have hn : 0 ≤ Real.rpow (p / β) H := Real.rpow_nonneg (div_nonneg hp hβ.le) H
  exact ⟨div_nonneg hn (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

private lemma geneField_boundary {n m : ℕ} {k_m : Fin n → ℝ} {k_p : Fin m → ℝ}
    {α : Fin n → Fin m → ℝ} {mode : Fin n → Fin m → GeneRegulation}
    {D : Matrix (Fin m) (Fin n) ℝ} {β H : ℝ}
    (hα : ∀ i j, 0 ≤ α i j) (hD : ∀ i j, 0 ≤ D i j) (hβ : 0 < β)
    (y : Fin n ⊕ Fin m → ℝ) (hy : ∀ s, 0 ≤ y s) (s : Fin n ⊕ Fin m) (hs : y s = 0) :
    0 ≤ geneField k_m k_p α mode D β H y s := by
  cases s with
  | inl i =>
    have hA : (closedLoopA k_m k_p D *ᵥ y) (Sum.inl i) = 0 := by
      simp [closedLoopA, fromBlocks_mulVec, mulVec_diagonal, hs]
    unfold geneField
    simp only [Pi.add_apply, Pi.sub_apply, hA, closedLoopOffset, repressorOffset,
      closedLoopC_mulVec]
    rw [zero_sub, add_comm, ← sub_eq_add_neg]
    change 0 ≤ (∑ j, _) - ∑ j, regulationMatrix α mode i j * hillActivation β H (y (Sum.inr j))
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro j _
    have hg := hillActivation_bounds (H := H) hβ (hy (Sum.inr j))
    cases hm : mode i j
    · simp [regulationMatrix, hm]
    · simpa [regulationMatrix, hm] using mul_nonneg (hα i j) hg.1
    · simpa [regulationMatrix, hm, mul_sub] using
        mul_nonneg (hα i j) (sub_nonneg.mpr hg.2)
  | inr j =>
    have hA : (closedLoopA k_m k_p D *ᵥ y) (Sum.inr j) = (D *ᵥ (y ∘ Sum.inl)) j := by
      simp [closedLoopA, fromBlocks_mulVec, mulVec_diagonal, hs]
    have hB (p : Fin m → ℝ) : (closedLoopB α mode *ᵥ p) (Sum.inr j) = 0 := by
      simp [mulVec, dotProduct, closedLoopB]
    simp only [geneField, Pi.add_apply, Pi.sub_apply, hA, hB, sub_zero, closedLoopOffset, add_zero]
    exact Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_nonneg (hD j i) (hy (Sum.inl i)))

private lemma locallyLipschitz_comp_of_contDiffAt {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {g : E → F} (hf : LocallyLipschitz f)
    (hg : ∀ x, ContDiffAt ℝ 1 g (f x)) : LocallyLipschitz (g ∘ f) := by
  intro x
  obtain ⟨K, U, hU, hKU⟩ := (hg x).exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hf x
  exact ⟨K * L, V ∩ f ⁻¹' U, inter_mem hV (hf.continuous.continuousAt hU),
    hKU.comp (hLV.mono inter_subset_left) ((mapsTo_preimage f U).mono_left inter_subset_right)⟩

private lemma geneField_orthant {n m : ℕ} {k_m : Fin n → ℝ} {k_p : Fin m → ℝ}
    {α : Fin n → Fin m → ℝ} {mode : Fin n → Fin m → GeneRegulation}
    {D : Matrix (Fin m) (Fin n) ℝ} {β H : ℝ}
    (hα : ∀ i j, 0 ≤ α i j) (hD : ∀ i j, 0 ≤ D i j) (hβ : 0 < β) (hH : 1 ≤ H)
    (x : ℝ → (Fin n ⊕ Fin m → ℝ))
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t)
    (hx₀ : ∀ s, 0 ≤ x 0 s) (T : ℝ) (hT : 0 ≤ T) : ∀ s, 0 ≤ x T s := by
  -- Keep the denominator away from zero while preserving the field near the orthant.
  let raw (y : Fin n ⊕ Fin m → ℝ) (j : Fin m) := Real.rpow (y (Sum.inr j) / β) H
  let clip (v : Fin m → ℝ) (j : Fin m) := max (-(1 / 2)) (v j)
  let field (v : Fin m → ℝ) (y : Fin n ⊕ Fin m → ℝ) :=
    closedLoopA k_m k_p D *ᵥ y - closedLoopB α mode *ᵥ (fun j => v j / (1 + v j)) +
      closedLoopOffset α mode
  let g (y : Fin n ⊕ Fin m → ℝ) := (clip (raw y), y)
  let Φ (z : (Fin m → ℝ) × (Fin n ⊕ Fin m → ℝ)) := field z.1 z.2
  let F := Φ ∘ g
  have hraw : ContDiff ℝ 1 raw := by
    exact contDiff_pi.mpr fun j => (Real.contDiff_rpow_const_of_le (by simpa using hH)).comp
      ((contDiff_apply ℝ (fun _ : Fin n ⊕ Fin m => ℝ) (Sum.inr j)).div_const β)
  have hclip : LipschitzWith 1 clip := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro j
    exact ((LipschitzWith.id.const_max (-(1 / 2))).dist_le_mul (v j) (w j)).trans
      (by simpa using dist_le_pi_dist v w j)
  have hg : LocallyLipschitz g :=
    (hclip.locallyLipschitz.comp hraw.locallyLipschitz).prodMk LocallyLipschitz.id
  have hF : LocallyLipschitz F := by
    apply locallyLipschitz_comp_of_contDiffAt hg
    intro y
    have hv : ContDiffAt ℝ 1 (fun z : (Fin m → ℝ) × (Fin n ⊕ Fin m → ℝ) =>
        fun j => z.1 j / (1 + z.1 j)) (g y) := by
      apply contDiffAt_pi.mpr
      intro j
      have hcoord : ContDiffAt ℝ 1 (fun z : (Fin m → ℝ) × (Fin n ⊕ Fin m → ℝ) =>
          z.1 j) (g y) :=
        ((contDiff_apply ℝ (fun _ : Fin m => ℝ) j).comp contDiff_fst).contDiffAt
      exact hcoord.div (contDiffAt_const.add hcoord)
        (ne_of_gt (by
          change 0 < 1 + max (-(1 / 2)) (raw y j)
          linarith [le_max_left (-(1 / 2) : ℝ) (raw y j)]))
    exact (((closedLoopA k_m k_p D).mulVecLin.toContinuousLinearMap.contDiff.comp
      contDiff_snd).contDiffAt.sub
      ((closedLoopB α mode).mulVecLin.toContinuousLinearMap.contDiff.contDiffAt.comp _ hv)).add
      contDiffAt_const
  have hagree {y : Fin n ⊕ Fin m → ℝ} (hy : ∀ j, -(1 / 2) ≤ raw y j) :
      F y = geneField k_m k_p α mode D β H y := by
    have hvec : (fun j => clip (raw y) j / (1 + clip (raw y) j)) =
        fun j => hillActivation β H ((closedLoopC n m *ᵥ y) j) := by
      funext j
      rw [closedLoopC_mulVec]
      change max (-(1 / 2)) (raw y j) / (1 + max (-(1 / 2)) (raw y j)) =
        raw y j / (1 + raw y j)
      rw [max_eq_right (hy j)]
    simp only [F, Function.comp_apply, Φ, g, field, geneField, hvec]
  have hbd (y : Fin n ⊕ Fin m → ℝ) (hy : ∀ s, 0 ≤ y s)
      (s : Fin n ⊕ Fin m) (hs : y s = 0) : 0 ≤ F y s := by
    rw [hagree (fun j => (by norm_num : -(1 / 2) ≤ (0 : ℝ)).trans
      (Real.rpow_nonneg (div_nonneg (hy (Sum.inr j)) hβ.le) H))]
    exact geneField_boundary hα hD hβ y hy s hs
  let S : Set (Fin n ⊕ Fin m → ℝ) := {y | ∀ s, 0 ≤ y s}
  have hS : IsClosed S := by
    rw [show S = ⋂ s : Fin n ⊕ Fin m, (fun y : Fin n ⊕ Fin m → ℝ => y s) ⁻¹' Ici 0 by
      ext y
      simp [S]]
    exact isClosed_iInter fun s => isClosed_Ici.preimage (continuous_apply s)
  have hxcont : ContinuousOn x (Icc 0 T) :=
    fun t ht => (hx t ht.1).continuousAt.continuousWithinAt
  have hclosed := hxcont.preimage_isClosed_of_isClosed isClosed_Icc hS
  rw [inter_comm] at hclosed
  have hstay : Icc 0 T ⊆ x ⁻¹' S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset hx₀
    intro t ht hprev
    have hyt : x t ∈ S := hprev ⟨ht.1, le_rfl⟩
    let U : Set (Fin n ⊕ Fin m → ℝ) := {y | ∀ j, -(1 / 2) < raw y j}
    have hU : IsOpen U := by
      rw [show U = ⋂ j : Fin m, (fun y => raw y j) ⁻¹' Ioi (-(1 / 2)) by
        ext y
        simp [U]]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_Ioi.preimage ((continuous_apply j).comp hraw.continuous)
    have hytU : x t ∈ U := fun j => (by norm_num : -(1 / 2) < (0 : ℝ)).trans_le
      (Real.rpow_nonneg (div_nonneg (hyt (Sum.inr j)) hβ.le) H)
    have hn := (hx t ht.1).continuousAt (hU.mem_nhds hytU)
    obtain ⟨b, htb, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (nhdsWithin_le_nhds hn)
    apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
    refine ⟨b, htb, fun u hu => ?_⟩
    have hode (v : ℝ) (hv : v ∈ Icc t u) : HasDerivAt x (F (x v)) v := by
      have hvU : x v ∈ U := by
        rcases hv.1.eq_or_lt with h | h
        · exact h ▸ hytU
        · exact hb ⟨h, hv.2.trans_lt hu.2⟩
      rw [hagree (fun j => (hvU j).le)]
      exact hx v (ht.1.trans hv.1)
    exact MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF hbd (convex_Icc t u) hode
      ⟨le_rfl, hu.1.le⟩ hyt u ⟨hu.1.le, le_rfl⟩ hu.1.le
  exact hstay ⟨hT, le_rfl⟩

private lemma quadratic_bounds {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ v : ι → ℝ,
      l * ‖v‖ ^ 2 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ u * ‖v‖ ^ 2 := by
  let q (v : ι → ℝ) := v ⬝ᵥ (P *ᵥ v)
  have hq : Continuous q := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hscale (a : ℝ) (v : ι → ℝ) : q (a • v) = a ^ 2 * q v := by
    simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  by_cases h : (Metric.sphere (0 : ι → ℝ) 1).Nonempty
  · obtain ⟨v₁, hv₁, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn h hq.continuousOn
    obtain ⟨v₂, hv₂, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn h hq.continuousOn
    have hpos (w : ι → ℝ) (hw : w ∈ Metric.sphere 0 1) : 0 < q w := by
      apply hP.dotProduct_mulVec_pos
      rintro rfl
      simp at hw
    refine ⟨q v₁, q v₂, hpos v₁ hv₁, hpos v₂ hv₂, fun v => ?_⟩
    change q v₁ * ‖v‖ ^ 2 ≤ q v ∧ q v ≤ q v₂ * ‖v‖ ^ 2
    rcases eq_or_ne v 0 with rfl | hv
    · simp [q]
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ Metric.sphere 0 1 := by simp [w, norm_smul, norm_ne_zero_iff.mpr hv]
    have hvw : v = ‖v‖ • w := by simp [w, smul_smul, norm_ne_zero_iff.mpr hv]
    have hqv : q v = ‖v‖ ^ 2 * q w := by
      calc q v = q (‖v‖ • w) := congrArg q hvw
        _ = ‖v‖ ^ 2 * q w := hscale _ _
    rw [hqv, mul_comm (q v₁), mul_comm (q v₂)]
    exact ⟨mul_le_mul_of_nonneg_left (hmin hw) (sq_nonneg _),
      mul_le_mul_of_nonneg_left (hmax hw) (sq_nonneg _)⟩
  · refine ⟨1, 1, one_pos, one_pos, fun v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      exact h ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.mpr hv]⟩
    simp [hv]

private lemma dissipation {ι υ : Type*} [Fintype ι] [Fintype υ] {A P : Matrix ι ι ℝ}
    (B : Matrix ι υ ℝ) (C : Matrix υ ι ℝ) (γ : ℝ) (hP : Pᵀ = P)
    (v : ι → ℝ) (w : υ → ℝ) :
    2 * ((P *ᵥ v) ⬝ᵥ (A *ᵥ v + B *ᵥ w)) + γ ^ 2 * ((C *ᵥ v) ⬝ᵥ (C *ᵥ v)) - w ⬝ᵥ w ≤
      v ⬝ᵥ ((Aᵀ * P + P * A + P * B * Bᵀ * P + γ ^ 2 • (Cᵀ * C)) *ᵥ v) := by
  let b := Bᵀ *ᵥ (P *ᵥ v)
  have hlinear := Matrix.dotProduct_transpose_mul_add_mul_mulVec (M := A) hP v
  have hb : (P *ᵥ v) ⬝ᵥ (B *ᵥ w) = b ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hpb : v ⬝ᵥ ((P * B * Bᵀ * P) *ᵥ v) = b ⬝ᵥ b := by
    simp only [← mulVec_mulVec]
    rw [dotProduct_mulVec v P, ← mulVec_transpose, hP, dotProduct_mulVec (P *ᵥ v),
      ← mulVec_transpose]
  have hcc : v ⬝ᵥ ((γ ^ 2 • (Cᵀ * C)) *ᵥ v) = γ ^ 2 * ((C *ᵥ v) ⬝ᵥ (C *ᵥ v)) := by
    rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, smul_eq_mul]
  have hsq : 0 ≤ b ⬝ᵥ b - 2 * (b ⬝ᵥ w) + w ⬝ᵥ w := by
    have h : 0 ≤ (b - w) ⬝ᵥ (b - w) := by
      exact Finset.sum_nonneg (fun i _ => mul_self_nonneg ((b - w) i))
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm w b] at h
    linarith
  rw [dotProduct_add, hb, add_mulVec, dotProduct_add, add_mulVec, dotProduct_add,
    hlinear, hpb, hcc]
  linarith

private lemma exponential_of_dissipation {ι υ : Type*} [Fintype ι] [Fintype υ]
    (A P : Matrix ι ι ℝ) (B : Matrix ι υ ℝ) (C : Matrix υ ι ℝ) (γ : ℝ)
    (hPs : Pᵀ = P) (hP : P.PosDef)
    (hR : (-(Aᵀ * P + P * A + P * B * Bᵀ * P + γ ^ 2 • (Cᵀ * C))).PosDef) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (e : ℝ → ι → ℝ) (w : ℝ → υ → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt e (A *ᵥ e t + B *ᵥ w t) t) →
      (∀ t, 0 ≤ t → w t ⬝ᵥ w t ≤ γ ^ 2 * ((C *ᵥ e t) ⬝ᵥ (C *ᵥ e t))) →
      ∀ t, 0 ≤ t → ‖e t‖ ≤ K * Real.exp (-(c * t)) * ‖e 0‖ := by
  obtain ⟨l, u, hl, hu, hPbd⟩ := quadratic_bounds hP
  obtain ⟨δ, _, hδ, _, hRbd⟩ := quadratic_bounds hR
  have ha : 0 < δ / u := div_pos hδ hu
  refine ⟨Real.sqrt (u / l), δ / u / 2, Real.sqrt_pos.2 (div_pos hu hl), by positivity,
    fun e w he hw t ht => ?_⟩
  let v (t : ℝ) := e t ⬝ᵥ (P *ᵥ e t)
  let d (t : ℝ) := A *ᵥ e t + B *ᵥ w t
  have hderiv (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt v (2 * ((P *ᵥ e t) ⬝ᵥ d t)) t := by
    have hd : HasDerivAt (fun s => P *ᵥ e s) (P *ᵥ d t) t := by
      exact P.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (he t ht)
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => e s i * (P *ᵥ e s) i)
      (A' := fun i => d t i * (P *ᵥ e t) i + e t i * (P *ᵥ d t) i)
      (fun i _ => (hasDerivAt_pi.mp (he t ht) i).mul (hasDerivAt_pi.mp hd i))
    have h' : HasDerivAt v (d t ⬝ᵥ (P *ᵥ e t) + e t ⬝ᵥ (P *ᵥ d t)) t := by
      simpa only [v, dotProduct, Finset.sum_add_distrib] using h
    apply h'.congr_deriv
    rw [dotProduct_mulVec (e t) P, ← mulVec_transpose, hPs, dotProduct_comm (d t), two_mul]
  have hdecay := le_exp_mul_of_hasDerivWithinAt_Ici
    (fun s hs => (hderiv s hs).hasDerivWithinAt) (a := δ / u) (by
      intro s hs
      have hdiss := dissipation (A := A) B C γ hPs (e s) (w s)
      have hneg := (hRbd (e s)).1
      rw [neg_mulVec, dotProduct_neg] at hneg
      have hbound : δ / u * v s ≤ δ * ‖e s‖ ^ 2 :=
        calc δ / u * v s ≤ δ / u * (u * ‖e s‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (hPbd (e s)).2 ha.le
          _ = δ * ‖e s‖ ^ 2 := by field_simp
      have hws := hw s hs
      change 2 * ((P *ᵥ e s) ⬝ᵥ (A *ᵥ e s + B *ᵥ w s)) ≤ -(δ / u) * v s
      linarith only [hdiss, hneg, hbound, hws]) ht
  have hpow : Real.exp (-(δ / u / 2 * t)) ^ 2 = Real.exp (-(δ / u) * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow]
  apply le_of_mul_le_mul_left _ hl
  calc l * ‖e t‖ ^ 2 ≤ v t := (hPbd (e t)).1
    _ ≤ Real.exp (-(δ / u) * t) * v 0 := hdecay
    _ ≤ Real.exp (-(δ / u) * t) * (u * ‖e 0‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hPbd (e 0)).2 (Real.exp_pos _).le
    _ = l * (u / l * Real.exp (-(δ / u) * t) * ‖e 0‖ ^ 2) := by
      field_simp

private lemma certificate_stability {n m : ℕ} {k_m : Fin n → ℝ} {k_p : Fin m → ℝ}
    {α : Fin n → Fin m → ℝ} {mode : Fin n → Fin m → GeneRegulation}
    {D : Matrix (Fin m) (Fin n) ℝ} {β H γ : ℝ} {xstar : Fin n ⊕ Fin m → ℝ}
    {P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hγ : 0 < γ) (hsector : IsSectorBound (hillActivation β H) γ)
    (hxstar : geneField k_m k_p α mode D β H xstar = 0)
    (hxstar₀ : ∀ s, 0 ≤ xstar s) (hP : IsSmallGainCertificate k_m k_p α mode D γ P)
    (hinvariant : ∀ x : ℝ → (Fin n ⊕ Fin m → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t) →
      (∀ s, 0 ≤ x 0 s) → ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) :
    (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x : ℝ → (Fin n ⊕ Fin m → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t) →
      (∀ s, 0 ≤ x 0 s) →
      ∀ t, 0 ≤ t → ‖x t - xstar‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - xstar‖) ∧
    ∀ y, geneField k_m k_p α mode D β H y = 0 → (∀ s, 0 ≤ y s) → y = xstar := by
  let A := closedLoopA k_m k_p D
  let B := closedLoopB α mode
  let C := closedLoopC n m
  let g (y : Fin n ⊕ Fin m → ℝ) (j : Fin m) := hillActivation β H ((C *ᵥ y) j)
  let w (y : Fin n ⊕ Fin m → ℝ) := g xstar - g y
  have herror (y : Fin n ⊕ Fin m → ℝ) :
      geneField k_m k_p α mode D β H y = A *ᵥ (y - xstar) + B *ᵥ w y := by
    have he : geneField k_m k_p α mode D β H y - geneField k_m k_p α mode D β H xstar =
        A *ᵥ (y - xstar) + B *ᵥ w y := by
      change (A *ᵥ y - B *ᵥ g y + closedLoopOffset α mode) -
        (A *ᵥ xstar - B *ᵥ g xstar + closedLoopOffset α mode) = _
      simp only [mulVec_sub, w]
      abel
    simpa only [hxstar, sub_zero] using he
  have hw (y : Fin n ⊕ Fin m → ℝ) (hy : ∀ s, 0 ≤ y s) :
      w y ⬝ᵥ w y ≤ γ ^ 2 * ((C *ᵥ (y - xstar)) ⬝ᵥ (C *ᵥ (y - xstar))) := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have heq : xstar (Sum.inr j) + (y (Sum.inr j) - xstar (Sum.inr j)) = y (Sum.inr j) := by
      ring
    have hb := (hsector _ _ (hxstar₀ (Sum.inr j)) (heq ▸ hy (Sum.inr j))).2.2
    rw [heq] at hb
    have h := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hγ.le (abs_nonneg _))).mpr hb
    rw [mul_pow, sq_abs, sq_abs] at h
    dsimp [w, g, C]
    simp only [Pi.sub_apply, closedLoopC_mulVec]
    nlinarith only [h]
  obtain ⟨K, c, hK, hc, hdec⟩ := exponential_of_dissipation A P B C γ hP.1 hP.2.1 hP.2.2
  refine ⟨⟨K, c, hK, hc, fun x hx hx₀ => ?_⟩, fun y hy hy₀ => ?_⟩
  · exact hdec (fun t => x t - xstar) (fun t => w (x t))
      (fun t ht => herror (x t) ▸ (hx t ht).sub_const xstar)
      (fun t ht => hw (x t) (hinvariant x hx hx₀ t ht))
  · by_contra hne
    have hev : y - xstar ≠ 0 := sub_ne_zero.mpr hne
    have hz : A *ᵥ (y - xstar) + B *ᵥ w y = 0 := (herror y).symm.trans hy
    have h := dissipation (A := A) B C γ hP.1 (y - xstar) (w y)
    have hneg := hP.2.2.dotProduct_mulVec_pos hev
    change 0 < star (y - xstar) ⬝ᵥ (-(Aᵀ * P + P * A + P * B * Bᵀ * P +
      γ ^ 2 • (Cᵀ * C)) *ᵥ (y - xstar)) at hneg
    rw [star_trivial, neg_mulVec, dotProduct_neg] at hneg
    rw [hz, dotProduct_zero, mul_zero, zero_add] at h
    linarith only [h, hneg, hw y hy₀]

private lemma norm_toLp_sq {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 =
      (fun i => (u i).re) ⬝ᵥ (fun i => (u i).re) + (fun i => (u i).im) ⬝ᵥ (fun i => (u i).im) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply,
    dotProduct, Finset.sum_add_distrib]

private lemma re_mulVec_map {ι υ : Type*} [Fintype υ] (A : Matrix ι υ ℝ) (z : υ → ℂ) (i : ι) :
    (((A.map (algebraMap ℝ ℂ)) *ᵥ z) i).re = (A *ᵥ fun j => (z j).re) i := by
  simp [mulVec, dotProduct, Complex.re_sum, Complex.mul_re]

private lemma im_mulVec_map {ι υ : Type*} [Fintype υ] (A : Matrix ι υ ℝ) (z : υ → ℂ) (i : ι) :
    (((A.map (algebraMap ℝ ℂ)) *ᵥ z) i).im = (A *ᵥ fun j => (z j).im) i := by
  simp [mulVec, dotProduct, Complex.im_sum, Complex.mul_im]

private lemma resolvent_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHurwitz) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ)) := by
  have h : Complex.I * (ω : ℂ) ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    intro hm
    have hn := hA _ hm
    simp [Complex.mul_re] at hn
  simpa only [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.mp h

private lemma harmonic_dissipation {ι υ : Type*} [Fintype ι] [Fintype υ] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (B : Matrix ι υ ℝ) (C : Matrix υ ι ℝ)
    {γ : ℝ} (hPs : Pᵀ = P) (hA : A.IsHurwitz)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ ((Aᵀ * P + P * A + P * B * Bᵀ * P +
      γ ^ 2 • (Cᵀ * C)) *ᵥ v) ≤ 0) (ω : ℝ) (u : υ → ℂ) :
    γ ^ 2 * ‖(WithLp.toLp 2 (((C.map (algebraMap ℝ ℂ)) *
      ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
      (B.map (algebraMap ℝ ℂ))) *ᵥ u) : EuclideanSpace ℂ υ)‖ ^ 2 ≤
        ‖(WithLp.toLp 2 u : EuclideanSpace ℂ υ)‖ ^ 2 := by
  let R := (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ)
  let x := R⁻¹ *ᵥ ((B.map (algebraMap ℝ ℂ)) *ᵥ u)
  have hx : R *ᵥ x = (B.map (algebraMap ℝ ℂ)) *ᵥ u := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det R).mp (resolvent_isUnit hA ω)),
      one_mulVec]
  have hosc : (A.map (algebraMap ℝ ℂ)) *ᵥ x + (B.map (algebraMap ℝ ℂ)) *ᵥ u =
      (Complex.I * (ω : ℂ)) • x := by
    unfold R at hx
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hx
    rw [← hx]
    abel
  let xr : ι → ℝ := fun i => (x i).re
  let xi : ι → ℝ := fun i => (x i).im
  let ur : υ → ℝ := fun j => (u j).re
  let ui : υ → ℝ := fun j => (u j).im
  have hr : A *ᵥ xr + B *ᵥ ur = (-ω) • xi := by
    funext i
    have hi := congrArg (fun v : ι → ℂ => (v i).re) hosc
    change (((A.map (algebraMap ℝ ℂ)) *ᵥ x) i +
      ((B.map (algebraMap ℝ ℂ)) *ᵥ u) i).re = _ at hi
    rw [Complex.add_re, re_mulVec_map, re_mulVec_map] at hi
    simpa [xr, xi, ur, Complex.mul_re, neg_mul] using hi
  have hi : A *ᵥ xi + B *ᵥ ui = ω • xr := by
    funext i
    have hi := congrArg (fun v : ι → ℂ => (v i).im) hosc
    change (((A.map (algebraMap ℝ ℂ)) *ᵥ x) i +
      ((B.map (algebraMap ℝ ℂ)) *ᵥ u) i).im = _ at hi
    rw [Complex.add_im, im_mulVec_map, im_mulVec_map] at hi
    simpa [xr, xi, ui, Complex.mul_im, mul_comm] using hi
  have hs : (P *ᵥ xr) ⬝ᵥ xi = (P *ᵥ xi) ⬝ᵥ xr := by
    rw [dotProduct_comm _ xi, dotProduct_mulVec, ← mulVec_transpose, hPs]
  have hdr := (dissipation (A := A) B C γ hPs xr ur).trans (h xr)
  have hdi := (dissipation (A := A) B C γ hPs xi ui).trans (h xi)
  rw [hr, dotProduct_smul, smul_eq_mul, hs] at hdr
  rw [hi, dotProduct_smul, smul_eq_mul] at hdi
  simp only [← mulVec_mulVec, norm_toLp_sq, re_mulVec_map, im_mulVec_map]
  nlinarith only [hdr, hdi]

private lemma certificate_frequency {n m : ℕ} {k_m : Fin n → ℝ} {k_p : Fin m → ℝ}
    {α : Fin n → Fin m → ℝ} {mode : Fin n → Fin m → GeneRegulation}
    {D : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hA : (closedLoopA k_m k_p D).IsHurwitz)
    {P : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ}
    (hP : IsSmallGainCertificate k_m k_p α mode D γ P) :
    HasStrictFrequencyGainBound k_m k_p α mode D γ := by
  let A := closedLoopA k_m k_p D
  let B := closedLoopB α mode
  let C := closedLoopC n m
  obtain ⟨δ, _, hδ, _, hQ⟩ := quadratic_bounds hP.2.2
  let ε := δ / ((m : ℝ) + 1)
  let γ' := Real.sqrt (γ ^ 2 + ε)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hs : γ' ^ 2 = γ ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hlt : γ < γ' := (sq_lt_sq₀ hγ.le (Real.sqrt_nonneg _)).mp (by linarith)
  have hγ' : 0 < γ' := hγ.trans hlt
  have hstrength (v : Fin n ⊕ Fin m → ℝ) :
      v ⬝ᵥ ((Aᵀ * P + P * A + P * B * Bᵀ * P + γ' ^ 2 • (Cᵀ * C)) *ᵥ v) ≤ 0 := by
    have hv := (hQ v).1
    change δ * ‖v‖ ^ 2 ≤
      v ⬝ᵥ (-(Aᵀ * P + P * A + P * B * Bᵀ * P + γ ^ 2 • (Cᵀ * C)) *ᵥ v) at hv
    rw [neg_mulVec, dotProduct_neg] at hv
    have hC : (C *ᵥ v) ⬝ᵥ (C *ᵥ v) ≤ (m : ℝ) * ‖v‖ ^ 2 := by
      calc
        (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = ∑ j : Fin m, (v (Sum.inr j)) ^ 2 := by
          simp only [C, dotProduct, closedLoopC_mulVec, pow_two]
        _ ≤ ∑ _j : Fin m, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs (v (Sum.inr j))]
          exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm v _)
        _ = _ := by simp
    have hb : ε * ((C *ᵥ v) ⬝ᵥ (C *ᵥ v)) ≤ δ * ‖v‖ ^ 2 :=
      calc
        _ ≤ ε * (((m : ℝ) + 1) * ‖v‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left (hC.trans ?_) hε.le
          nlinarith only [sq_nonneg ‖v‖]
        _ = _ := by dsimp [ε]; field_simp
    have he : v ⬝ᵥ ((Cᵀ * C) *ᵥ v) = (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, he] at hv ⊢
    rw [hs]
    linarith only [hv, hb]
  refine ⟨1 / γ', one_div_lt_one_div_of_lt hγ hlt, fun ω => ?_⟩
  unfold frequencyGain
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := harmonic_dissipation B C hP.1 hA hstrength ω (WithLp.ofLp u)
  change γ' ^ 2 *
    ‖LinearMap.toContinuousLinearMap
      (toEuclideanLin (transferMatrix k_m k_p α mode D (Complex.I * (ω : ℂ)))) u‖ ^ 2 ≤
      ‖u‖ ^ 2 at h
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ hγ').mpr
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  simpa only [mul_pow, mul_comm _ (γ' ^ 2)] using h

private lemma harmonic_gain {ι υ : Type*} [Fintype ι] [Fintype υ] [DecidableEq ι] [DecidableEq υ]
    {A : Matrix ι ι ℝ} {B : Matrix ι υ ℝ} {C : Matrix υ ι ℝ}
    {q : ℝ} (hA : A.IsHurwitz)
    (hq : ∀ ω : ℝ, ‖LinearMap.toContinuousLinearMap (toEuclideanLin
      (C.map (algebraMap ℝ ℂ) *
        ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
        B.map (algebraMap ℝ ℂ)))‖ ≤ q)
    (ω : ℝ) (x : ι → ℂ) (u : υ → ℂ)
    (h : A.map (algebraMap ℝ ℂ) *ᵥ x + B.map (algebraMap ℝ ℂ) *ᵥ u =
      (Complex.I * (ω : ℂ)) • x) :
    ‖(WithLp.toLp 2 (C.map (algebraMap ℝ ℂ) *ᵥ x) : EuclideanSpace ℂ υ)‖ ≤
      q * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ υ)‖ := by
  let R := (Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ)
  have hRx : R *ᵥ x = B.map (algebraMap ℝ ℂ) *ᵥ u := by
    dsimp only [R]
    rw [sub_mulVec, smul_mulVec, one_mulVec, ← h, add_sub_cancel_left]
  have hx : x = R⁻¹ *ᵥ (B.map (algebraMap ℝ ℂ) *ᵥ u) := by
    rw [← hRx, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det R).mp
      (resolvent_isUnit hA ω)), one_mulVec]
  rw [hx]
  rw [mulVec_mulVec, mulVec_mulVec]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (hq ω) (WithLp.toLp 2 u))

private lemma trace_gram_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    (trace (M * Mᴴ)).re = ∑ j, ‖(WithLp.toLp 2 (M.col j) : EuclideanSpace ℂ ι)‖ ^ 2 := by
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    EuclideanSpace.norm_sq_eq, Matrix.col_apply, Complex.sq_norm]
  have h (z : ℂ) : (z * star z).re = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply]
  simp_rw [h]
  exact Finset.sum_comm

private lemma map_real_gram {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) :
    (M * Mᵀ).map (algebraMap ℝ ℂ) =
      M.map (algebraMap ℝ ℂ) * (M.map (algebraMap ℝ ℂ))ᴴ := by
  rw [Matrix.map_mul]
  congr 1
  ext i j
  simp

private lemma trace_gram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    0 ≤ trace (M * Mᵀ) := by
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg (M i j)

private lemma trace_gram_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι κ ℝ}
    (h : trace (M * Mᵀ) = 0) : M = 0 := by
  have hsum : (∑ i, ∑ j, M i j * M i j) = 0 := h
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (M i j)))).mp hsum
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (M i j))).mp (hi i (Finset.mem_univ _)) j (Finset.mem_univ _)
  simpa using hj

private lemma trace_gram_unitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (V : unitaryGroup κ ℂ) :
    trace (M * Mᵀ) =
      ∑ j, ‖(WithLp.toLp 2 ((M.map (algebraMap ℝ ℂ) * (V : Matrix κ κ ℂ)).col j) :
        EuclideanSpace ℂ ι)‖ ^ 2 := by
  have hV : (V : Matrix κ κ ℂ) * (V : Matrix κ κ ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self V
  rw [← trace_gram_eq_sum, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (V : Matrix κ κ ℂ), hV, Matrix.one_mul, ← map_real_gram,
    ← AddMonoidHom.map_trace (algebraMap ℝ ℂ)]
  simp

private lemma harmonic_gram_bound {ι υ κ : Type*} [Fintype ι] [Fintype υ] [Fintype κ]
    [DecidableEq ι] [DecidableEq υ]
    {A : Matrix ι ι ℝ} {B : Matrix ι υ ℝ} {C : Matrix υ ι ℝ}
    {q : ℝ} (hA : A.IsHurwitz) (hq₀ : 0 ≤ q)
    (hq : ∀ ω : ℝ, ‖LinearMap.toContinuousLinearMap (toEuclideanLin
      (C.map (algebraMap ℝ ℂ) *
        ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
        B.map (algebraMap ℝ ℂ)))‖ ≤ q)
    (E : Matrix ι κ ℝ) (U : Matrix υ κ ℝ)
    (h : (A * E + B * U) * Eᵀ + E * (A * E + B * U)ᵀ = 0) :
    trace ((C * E) * (C * E)ᵀ) ≤ q ^ 2 * trace (U * Uᵀ) := by
  let := Classical.decEq κ
  -- Project onto the row space of E to obtain skew-symmetric dynamics there.
  let F := A * E + B * U
  let J := E.moorePenrose
  let T := J * E
  let S := J * (F * T)
  obtain ⟨hE, _, _, hT⟩ := isMoorePenroseInverse_moorePenrose E
  change E * J * E = E at hE
  change Tᵀ = T at hT
  have hEP : E * T = E := by
    change E * (J * E) = E
    rwa [← Matrix.mul_assoc]
  have hP₂ : T * T = T := by
    change (J * E) * T = T
    rw [Matrix.mul_assoc, hEP]
  have hFE : F * Eᵀ = -(E * Fᵀ) := eq_neg_of_add_eq_zero_left h
  have hFT : F * T = -(E * Fᵀ) * Jᵀ := by
    conv_lhs => rw [← hT]
    change F * (J * E)ᵀ = _
    rw [transpose_mul, ← Matrix.mul_assoc, hFE]
  have hES : E * S = F * T := by
    calc
      E * S = (E * J) * (F * T) := (Matrix.mul_assoc E J _).symm
      _ = F * T := by
        rw [hFT, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc (E * J),
          ← Matrix.mul_assoc (E * J), hE]
  have hS : Sᵀ = -S := by
    change (J * (F * T))ᵀ = -(J * (F * T))
    rw [transpose_mul, transpose_mul, hT, hFT]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    change (J * E) * Fᵀ * Jᵀ = J * (E * Fᵀ * Jᵀ)
    simp only [Matrix.mul_assoc]
  let f := algebraMap ℝ ℂ
  -- Diagonalizing the Hermitian matrix gives the real frequencies of the modes.
  let H := (-Complex.I) • S.map f
  have hH : H.IsHermitian := by
    ext i j
    have hentry := congrArg (fun T : Matrix κ κ ℝ => T i j) hS
    change S j i = -S i j at hentry
    simp [H, f, hentry, mul_comm]
  let V := hH.eigenvectorUnitary
  have hev (j : κ) : S.map f *ᵥ (V : Matrix κ κ ℂ).col j =
      (Complex.I * (hH.eigenvalues j : ℂ)) • (V : Matrix κ κ ℂ).col j := by
    have hj := hH.mulVec_eigenvectorBasis j
    rw [← hH.eigenvectorUnitary_col_eq j] at hj
    change H *ᵥ ((V : Matrix κ κ ℂ).col j) =
      (hH.eigenvalues j : ℂ) • ((V : Matrix κ κ ℂ).col j) at hj
    have hh := congrArg (fun w : κ → ℂ => Complex.I • w) hj
    simpa only [H, smul_mulVec, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using hh
  have hstate : A * E + B * (U * T) = E * S := by
    rw [hES]
    dsimp only [F]
    rw [Matrix.add_mul, Matrix.mul_assoc A, hEP, Matrix.mul_assoc B]
  have hcols (j : κ) :
      ‖(WithLp.toLp 2 (((C * E).map f * (V : Matrix κ κ ℂ)).col j) : EuclideanSpace ℂ υ)‖ ≤
        q * ‖(WithLp.toLp 2 (((U * T).map f * (V : Matrix κ κ ℂ)).col j) :
          EuclideanSpace ℂ υ)‖ := by
    let v := (V : Matrix κ κ ℂ).col j
    have hv := congrArg (fun M : Matrix ι κ ℝ => M.map f *ᵥ v) hstate
    change (A * E + B * (U * T)).map f *ᵥ v = (E * S).map f *ᵥ v at hv
    have hadd : (A * E + B * (U * T)).map f = (A * E).map f + (B * (U * T)).map f := by
      ext i k
      exact map_add f _ _
    rw [hadd, Matrix.map_mul (L := A) (M := E), Matrix.map_mul (L := B) (M := U * T),
      Matrix.map_mul (L := E) (M := S), add_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hev j, mulVec_smul] at hv
    simpa only [Matrix.map_mul, Matrix.col_mul_eq_mulVec_col, ← mulVec_mulVec, v] using
      harmonic_gain hA hq (hH.eigenvalues j) (E.map f *ᵥ v) ((U * T).map f *ᵥ v) hv
  have htr : trace ((C * E) * (C * E)ᵀ) ≤ q ^ 2 * trace ((U * T) * (U * T)ᵀ) := by
    rw [trace_gram_unitary (C * E) V, trace_gram_unitary (U * T) V, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hq₀ (norm_nonneg _))).mpr (hcols j)
  have hproj : (U * T) * (U * T)ᵀ + (U * (1 - T)) * (U * (1 - T))ᵀ = U * Uᵀ := by
    simp only [transpose_mul, transpose_sub, transpose_one, hT]
    calc
      _ = U * (T * T + (1 - T) * (1 - T)) * Uᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [show T * T + (1 - T) * (1 - T) = 1 from by
          calc
            _ = 1 - (T + T) + (T * T + T * T) := by noncomm_ring
            _ = 1 := by rw [hP₂, sub_add_cancel], Matrix.mul_one]
  have hp := trace_gram_nonneg (U * (1 - T))
  have hsum := congrArg Matrix.trace hproj
  rw [trace_add] at hsum
  exact htr.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg q))

private noncomputable def symmetrize {κ : Type*} (M : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma symmetrize_eq {κ : Type*} {M : Matrix κ κ ℝ} (h : Mᵀ = M) :
    symmetrize M = M := by
  rw [symmetrize, h, ← two_smul ℝ, smul_smul]
  norm_num

private lemma symmetrize_transpose {κ : Type*} (M : Matrix κ κ ℝ) :
    (symmetrize M)ᵀ = symmetrize M := by
  rw [symmetrize, transpose_smul, transpose_add, transpose_transpose, add_comm]

private lemma positive_cone_open {κ : Type*} [Finite κ] :
    IsOpen {M : Matrix κ κ ℝ | (symmetrize M).PosDef} := by
  let := Fintype.ofFinite κ
  let q (p : Matrix κ κ ℝ × (κ → ℝ)) := p.2 ⬝ᵥ (symmetrize p.1 *ᵥ p.2)
  have hsym : Continuous (symmetrize : Matrix κ κ ℝ → Matrix κ κ ℝ) := by
    change Continuous (fun M : Matrix κ κ ℝ => (1 / 2 : ℝ) • (M + Mᵀ))
    apply continuous_matrix
    intro i j
    exact ((continuous_apply_apply i j).add (continuous_apply_apply j i)).const_mul _
  have hq : Continuous q := continuous_snd.dotProduct
    ((hsym.comp continuous_fst).matrix_mulVec continuous_snd)
  apply isOpen_iff_forall_mem_open.mpr
  intro M hM
  have ht : ({M} : Set (Matrix κ κ ℝ)) ×ˢ Metric.sphere (0 : κ → ℝ) 1 ⊆ q ⁻¹' Ioi 0 := by
    rintro ⟨N, v⟩ ⟨rfl, hv⟩
    have hv₀ : v ≠ 0 := by rintro rfl; simp at hv
    exact (posDef_iff_dotProduct_mulVec.mp hM).2 hv₀
  obtain ⟨U, V, hU, _, hMU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _)
      (isOpen_Ioi.preimage hq) ht
  refine ⟨U, ?_, hU, hMU (mem_singleton M)⟩
  intro N hN
  apply PosDef.of_dotProduct_mulVec_pos
  · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using symmetrize_transpose N
  · intro v hv
    have hn := norm_pos_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ Metric.sphere 0 1 := by simp [w, norm_smul, hn.ne']
    have hp : 0 < w ⬝ᵥ (symmetrize N *ᵥ w) :=
      hUV (show (N, w) ∈ U ×ˢ V from ⟨hN, hV hw⟩)
    have he : v = ‖v‖ • w := by simp [w, smul_smul, hn.ne']
    rw [star_trivial, he, mulVec_smul, smul_dotProduct, dotProduct_smul]
    exact mul_pos hn (mul_pos hn hp)

private lemma positive_cone_convex {κ : Type*} [Finite κ] :
    Convex ℝ {M : Matrix κ κ ℝ | (symmetrize M).PosDef} := by
  let := Fintype.ofFinite κ
  intro M hM N hN a b ha hb hab
  refine PosDef.of_dotProduct_mulVec_pos
    (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      symmetrize_transpose (a • M + b • N)) ?_
  intro v hv
  have h₁ := (posDef_iff_dotProduct_mulVec.mp hM).2 hv
  have h₂ := (posDef_iff_dotProduct_mulVec.mp hN).2 hv
  have he : symmetrize (a • M + b • N) = a • symmetrize M + b • symmetrize N := by
    simp only [symmetrize, transpose_add, transpose_smul, smul_add, smul_smul]
    rw [mul_comm (1 / 2 : ℝ) a, mul_comm (1 / 2 : ℝ) b]
    abel
  rw [he, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_smul, zero_add] at hab ⊢
    simpa only [hab, one_smul] using h₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' h₁) (mul_nonneg hb h₂.le)

private lemma trace_dual_matrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (g : Matrix κ κ ℝ →ₗ[ℝ] ℝ) (M : Matrix κ κ ℝ) :
    g M = trace ((of fun i j => g (Matrix.single j i 1) : Matrix κ κ ℝ) * M) := by
  have hM : (∑ i : κ, ∑ j : κ, M i j • Matrix.single i j 1) = M := by
    ext i j
    simp [Matrix.single_apply, Matrix.sum_apply, smul_eq_mul, ite_and]
  calc
    g M = ∑ i, ∑ j, M i j * g (Matrix.single i j 1) := by
      calc
        g M = g (∑ i, ∑ j, M i j • Matrix.single i j 1) := congrArg g hM.symm
        _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      simp only [trace, diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [of_apply, mul_comm]

private lemma separation_for_certificate {κ W : Type*} [Fintype κ]
    [AddCommGroup W] [Module ℝ W] (L : W →ₗ[ℝ] Matrix κ κ ℝ) (N : Matrix κ κ ℝ)
    (hL : ∀ w, (L w)ᵀ = L w) (hN : Nᵀ = N)
    (hno : ∀ w, ¬(N + L w).PosDef) :
    ∃ X : Matrix κ κ ℝ, X.PosSemidef ∧ X ≠ 0 ∧
      (∀ w, trace (X * L w) = 0) ∧ trace (X * N) ≤ 0 := by
  let := Classical.decEq κ
  let S : Set (Matrix κ κ ℝ) := {M | (symmetrize M).PosDef}
  let F : Set (Matrix κ κ ℝ) := Set.range fun w => N + L w
  have hF : Convex ℝ F := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ hab
    refine ⟨a • u + b • v, ?_⟩
    simp only [map_add, map_smul, smul_add]
    rw [show a • N + a • L u + (b • N + b • L v) =
      (a • N + b • N) + (a • L u + b • L v) by abel, ← add_smul, hab, one_smul]
  have hd : Disjoint S F := by
    rw [Set.disjoint_left]
    rintro _ hM ⟨w, rfl⟩
    have he : (N + L w)ᵀ = N + L w := by rw [transpose_add, hN, hL]
    exact hno w (symmetrize_eq he ▸ hM)
  obtain ⟨f, a, hf, hF⟩ :=
    geometric_hahn_banach_open positive_cone_convex positive_cone_open hF hd
  -- Scaling inside the cone and along the affine space makes zero a separating level.
  have hscaled (c : ℝ) (hc : 0 < c) {M : Matrix κ κ ℝ} (hM : M ∈ S) : c • M ∈ S := by
    have he : symmetrize (c • M) = c • symmetrize M := by
      simp [symmetrize, smul_add, smul_smul, mul_comm]
    change (symmetrize (c • M)).PosDef
    rw [he]
    exact PosDef.of_dotProduct_mulVec_pos
      (by simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul,
        symmetrize_transpose])
      (fun v hv => by
        rw [smul_mulVec, dotProduct_smul]
        exact mul_pos hc ((posDef_iff_dotProduct_mulVec.mp hM).2 hv))
  have hI : (1 : Matrix κ κ ℝ) ∈ S := by
    change (symmetrize (1 : Matrix κ κ ℝ)).PosDef
    rw [symmetrize_eq transpose_one]
    exact PosDef.one
  have ha : 0 ≤ a := by
    have hc : Continuous (fun t : ℝ => f (t • (1 : Matrix κ κ ℝ))) :=
      f.continuous.comp (continuous_id.smul continuous_const)
    have ht : Tendsto (fun t : ℝ => f (t • (1 : Matrix κ κ ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) :=
        hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
      simpa using h
    exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht =>
      (hf _ (hscaled t ht hI)).le)
  have hfcone {M : Matrix κ κ ℝ} (hM : M ∈ S) : f M ≤ 0 := by
    by_contra! hpos
    have h := hf _ (hscaled ((a + 1) / f M) (div_pos (by linarith) hpos) hM)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  have hfF (w : W) : 0 ≤ f (N + L w) := ha.trans (hF _ ⟨w, rfl⟩)
  have hzero (w : W) : f (L w) = 0 := by
    by_contra h
    have hn := hfF ((-(f N + 1) / f (L w)) • w)
    rw [map_smul, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at hn
    linarith
  let symm : Matrix κ κ ℝ →ₗ[ℝ] Matrix κ κ ℝ :=
    { toFun := symmetrize
      map_add' := by
        intro x y
        simp only [symmetrize, transpose_add, smul_add]
        abel
      map_smul' := by
        intro c x
        change symmetrize (c • x) = c • symmetrize x
        simp [symmetrize, transpose_smul, smul_add, smul_smul, mul_comm] }
  let g : Matrix κ κ ℝ →ₗ[ℝ] ℝ := (-f).toLinearMap.comp symm
  let X : Matrix κ κ ℝ := of fun i j => g (Matrix.single j i 1)
  have htr (M : Matrix κ κ ℝ) : g M = trace (X * M) := trace_dual_matrix g M
  have hg (M : Matrix κ κ ℝ) : g M = -f (symmetrize M) := rfl
  have hXt : Xᵀ = X := by
    ext i j
    change g (Matrix.single i j 1) = g (Matrix.single j i 1)
    simp only [hg, symmetrize, transpose_single, add_comm]
  have hXpos : X.PosSemidef := by
    refine (posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun v => ?_⟩
    · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hXt
    let M := vecMulVec v v
    have hMt : Mᵀ = M := by ext i j; exact mul_comm _ _
    have hvv : ∀ (z : κ → ℝ), z ⬝ᵥ (M *ᵥ z) = (z ⬝ᵥ v) ^ 2 := by
      intro z
      rw [vecMulVec_mulVec, dotProduct_smul]
      change (z ⬝ᵥ v) * (v ⬝ᵥ z) = (z ⬝ᵥ v) ^ 2
      rw [dotProduct_comm v z, sq]
    -- Test the separating functional on positive definite perturbations of vvᵀ.
    have hlim : Tendsto (fun t : ℝ => f (M + t • (1 : Matrix κ κ ℝ)))
        (𝓝[>] 0) (𝓝 (f M)) := by
      have hc : Continuous (fun t : ℝ => f (M + t • (1 : Matrix κ κ ℝ))) :=
        f.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h : Tendsto _ (𝓝[>] (0 : ℝ)) (𝓝 _) :=
        hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)
      simpa using h
    have hfM : f M ≤ 0 := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht => by
      apply hfcone
      change (symmetrize (M + t • (1 : Matrix κ κ ℝ))).PosDef
      have hsym : (M + t • (1 : Matrix κ κ ℝ))ᵀ = M + t • 1 := by
        rw [transpose_add, transpose_smul, transpose_one, hMt]
      rw [symmetrize_eq hsym]
      refine PosDef.of_dotProduct_mulVec_pos
        (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsym) ?_
      intro z hz
      rw [star_trivial, add_mulVec, dotProduct_add, hvv, smul_mulVec, one_mulVec,
        dotProduct_smul]
      have hzz : 0 < z ⬝ᵥ z := lt_of_le_of_ne
        (Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i)))
        (Ne.symm (dotProduct_self_eq_zero.not.mpr hz))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht hzz))
    have hq : trace (X * M) = v ⬝ᵥ (X *ᵥ v) := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    rw [star_trivial, ← hq, ← htr, hg, symmetrize_eq hMt]
    exact neg_nonneg.mpr hfM
  refine ⟨X, hXpos, ?_, ?_, ?_⟩
  · intro hX
    have hb (M : Matrix κ κ ℝ) (hM : Mᵀ = M) : f M = 0 := by
      have h := htr M
      rw [hg, symmetrize_eq hM, hX, zero_mul, trace_zero, neg_eq_zero] at h
      exact h
    have ht := hf _ hI
    have hn := hF _ (mem_range_self (0 : W))
    rw [map_zero, add_zero] at hn
    rw [hb _ transpose_one] at ht
    rw [hb _ hN] at hn
    exact ht.not_ge hn
  · intro w
    rw [← htr, hg, symmetrize_eq (hL w), hzero, neg_zero]
  · rw [← htr, hg, symmetrize_eq hN]
    simpa using neg_nonpos.mpr (hfF (0 : W))

private lemma real_gram_factor {κ : Type*} [Fintype κ] {X : Matrix κ κ ℝ}
    (hX : X.PosSemidef) : ∃ G : Matrix κ κ ℝ, X = G * Gᵀ := by
  let := Classical.decEq κ
  let V := (hX.1.eigenvectorUnitary : Matrix κ κ ℝ)
  let D := diagonal fun i => Real.sqrt (hX.1.eigenvalues i)
  refine ⟨V * D, ?_⟩
  have hs : D * D = diagonal hX.1.eigenvalues := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hX.eigenvalues_nonneg i)
  calc
    X = V * diagonal hX.1.eigenvalues * Vᵀ := by
      conv_lhs => rw [hX.1.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, V, RCLike.ofReal_real_eq_id, Function.id_comp,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    _ = (V * D) * (V * D)ᵀ := by
      rw [transpose_mul, show Dᵀ = D from diagonal_transpose _, ← hs]
      simp only [Matrix.mul_assoc]

private lemma trace_blocks {ι υ : Type*} [Fintype ι] [Fintype υ] (A : Matrix ι ι ℝ)
    (B : Matrix ι υ ℝ) (C : Matrix υ ι ℝ) (D : Matrix υ υ ℝ) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp only [trace, diag, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]

private noncomputable def certificateLinear {ι υ : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι υ ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix (ι ⊕ υ) (ι ⊕ υ) ℝ where
  toFun P := fromBlocks (-(Aᵀ * symmetrize P + symmetrize P * A))
    (-(symmetrize P * B)) (-(Bᵀ * symmetrize P)) 0
  map_add' P Q := by
    have hs : symmetrize (P + Q) = symmetrize P + symmetrize Q := by
      simp only [symmetrize, transpose_add, smul_add]
      abel
    change fromBlocks (-(Aᵀ * symmetrize (P + Q) + symmetrize (P + Q) * A))
      (-(symmetrize (P + Q) * B)) (-(Bᵀ * symmetrize (P + Q))) (0 : Matrix υ υ ℝ) = _
    rw [fromBlocks_add, hs, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
    congr 1 <;> abel
  map_smul' a P := by
    have hs : symmetrize (a • P) = a • symmetrize P := by
      simp [symmetrize, transpose_smul, smul_add, smul_smul, mul_comm]
    change fromBlocks (-(Aᵀ * symmetrize (a • P) + symmetrize (a • P) * A))
      (-(symmetrize (a • P) * B)) (-(Bᵀ * symmetrize (a • P))) (0 : Matrix υ υ ℝ) = _
    rw [RingHom.id_apply, fromBlocks_smul, hs]
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_neg, smul_zero]

private lemma trace_certificateLinear {ι υ κ : Type*} [Fintype ι] [Fintype υ] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι υ ℝ) (E : Matrix ι κ ℝ) (U : Matrix υ κ ℝ)
    (P : Matrix ι ι ℝ) :
    trace (fromBlocks (E * Eᵀ) (E * Uᵀ) (U * Eᵀ) (U * Uᵀ) *
      certificateLinear A B P) =
      -trace ((((A * E + B * U) * Eᵀ + E * (A * E + B * U)ᵀ)) * symmetrize P) := by
  let Q := symmetrize P
  change trace (fromBlocks (E * Eᵀ) (E * Uᵀ) (U * Eᵀ) (U * Uᵀ) *
    fromBlocks (-(Aᵀ * Q + Q * A)) (-(Q * B)) (-(Bᵀ * Q)) 0) = _
  rw [fromBlocks_multiply, trace_blocks]
  simp only [Matrix.mul_zero, add_zero, Matrix.mul_neg, trace_add, trace_neg, Matrix.mul_add,
    Matrix.add_mul, transpose_add, transpose_mul]
  have ha : trace (E * Eᵀ * (Q * A)) = trace (A * E * Eᵀ * Q) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  have hb : trace (U * Eᵀ * (Q * B)) = trace (B * U * Eᵀ * Q) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ B]
    simp only [Matrix.mul_assoc]
  rw [ha, hb]
  simp only [Q, Matrix.mul_assoc]
  ring

private lemma schur_identity_posDef {ι υ : Type*} [Finite ι] [Fintype υ] [DecidableEq υ]
    {Q : Matrix ι ι ℝ} {R : Matrix ι υ ℝ}
    (h : (fromBlocks Q R Rᵀ (1 : Matrix υ υ ℝ)).PosDef) :
    (Q - R * Rᵀ).PosDef := by
  let := Fintype.ofFinite ι
  let := invertibleOne (α := Matrix υ υ ℝ)
  have hR : Rᴴ = Rᵀ := conjTranspose_eq_transpose_of_trivial R
  have hI : (1 : Matrix υ υ ℝ).IsHermitian := isHermitian_one
  have h' : (fromBlocks Q R Rᴴ (1 : Matrix υ υ ℝ)).PosDef := hR.symm ▸ h
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · simpa only [inv_one, Matrix.mul_one, hR] using
      (IsHermitian.fromBlocks₂₂ Q R hI).mp h'.isHermitian
  let z : ι ⊕ υ → ℝ := x ⊕ᵥ -(Rᴴ *ᵥ x)
  have hz : z ≠ 0 := by
    intro he
    apply hx
    funext i
    exact congrFun he (Sum.inl i)
  have hp := h'.dotProduct_mulVec_pos hz
  rw [dotProduct_mulVec] at hp
  have he := schur_complement_eq₂₂ Q R x (-(Rᴴ *ᵥ x)) hI
  simp only [inv_one, Matrix.one_mul, add_neg_cancel, star_zero, zero_vecMul, zero_dotProduct,
    zero_add, Matrix.mul_one, hR] at he
  change 0 < star z ᵥ* fromBlocks Q R Rᴴ 1 ⬝ᵥ z at hp
  simpa only [z, hR, he, ← dotProduct_mulVec] using hp

private lemma frequency_affine_certificate {ι υ : Type*} [Fintype ι] [Fintype υ]
    [DecidableEq ι] [DecidableEq υ]
    {A : Matrix ι ι ℝ} {B : Matrix ι υ ℝ} {C : Matrix υ ι ℝ} {γ q : ℝ}
    (hA : A.IsHurwitz) (hγ : 0 < γ) (hq₀ : 0 ≤ q) (hq₁ : q < 1 / γ)
    (hq : ∀ ω : ℝ, ‖LinearMap.toContinuousLinearMap (toEuclideanLin
      (C.map (algebraMap ℝ ℂ) *
        ((Complex.I * (ω : ℂ)) • (1 : Matrix ι ι ℂ) - A.map (algebraMap ℝ ℂ))⁻¹ *
        B.map (algebraMap ℝ ℂ)))‖ ≤ q) :
    ∃ P : Matrix ι ι ℝ, Pᵀ = P ∧
      (-(Aᵀ * P + P * A + P * B * Bᵀ * P + γ ^ 2 • (Cᵀ * C))).PosDef := by
  let N : Matrix (ι ⊕ υ) (ι ⊕ υ) ℝ := fromBlocks (-(γ ^ 2 • (Cᵀ * C))) 0 0 1
  let L := certificateLinear A B
  have hN : Nᵀ = N := by
    simp [N, fromBlocks_transpose, transpose_smul, transpose_mul]
  have hL (P : Matrix ι ι ℝ) : (L P)ᵀ = L P := by
    change (fromBlocks (-(Aᵀ * symmetrize P + symmetrize P * A)) (-(symmetrize P * B))
      (-(Bᵀ * symmetrize P)) (0 : Matrix υ υ ℝ))ᵀ = _
    simp only [L, certificateLinear, LinearMap.coe_mk, AddHom.coe_mk, fromBlocks_transpose,
      transpose_zero, transpose_neg, transpose_add, transpose_mul, transpose_transpose,
      symmetrize_transpose, add_comm]
  obtain ⟨W, hW⟩ : ∃ W, (N + L W).PosDef := by
    by_contra! hno
    obtain ⟨X, hX, hX₀, hXL, hXN⟩ := separation_for_certificate L N hL hN hno
    -- The two block rows of a Gram factor encode state and input amplitudes.
    obtain ⟨G, hG⟩ := real_gram_factor hX
    let E := G.submatrix Sum.inl id
    let U := G.submatrix Sum.inr id
    have hXb : X = fromBlocks (E * Eᵀ) (E * Uᵀ) (U * Eᵀ) (U * Uᵀ) := by
      rw [hG]
      ext (i | i) (j | j) <;> rfl
    let Y := A * E + B * U
    let K := Y * Eᵀ + E * Yᵀ
    have hKt : Kᵀ = K := by simp [K, transpose_add, transpose_mul, add_comm]
    have hK : K = 0 := by
      have h := hXL K
      rw [hXb, trace_certificateLinear A B E U K, symmetrize_eq hKt, neg_eq_zero] at h
      apply trace_gram_zero
      rwa [hKt]
    have hbound := harmonic_gram_bound hA hq₀ hq E U hK
    have hNtrace : trace (X * N) =
        trace (U * Uᵀ) - γ ^ 2 * trace ((C * E) * (C * E)ᵀ) := by
      rw [hXb]
      dsimp only [N]
      rw [fromBlocks_multiply, trace_blocks]
      simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg,
        mul_smul_comm, trace_neg, trace_smul, smul_eq_mul, transpose_mul]
      have he : trace (E * Eᵀ * (Cᵀ * C)) = trace (C * E * (Eᵀ * Cᵀ)) := by
        rw [← Matrix.mul_assoc, trace_mul_comm _ C]
        simp only [Matrix.mul_assoc]
      rw [he]
      ring
    have hq' : (γ * q) ^ 2 < 1 := by
      have hlt : γ * q < 1 := by simpa [mul_comm γ q] using (lt_div_iff₀ hγ).mp hq₁
      simpa only [one_pow] using (sq_lt_sq₀ (mul_nonneg hγ.le hq₀) zero_le_one).mpr hlt
    have hU₀ : U = 0 := by
      apply trace_gram_zero
      have hUn := trace_gram_nonneg U
      have hu := mul_le_mul_of_nonneg_left hbound (sq_nonneg γ)
      rw [hNtrace] at hXN
      have hh : trace (U * Uᵀ) ≤ (γ * q) ^ 2 * trace (U * Uᵀ) := by
        rw [mul_pow, mul_assoc]
        linarith only [hXN, hu]
      by_contra hne
      exact (not_lt_of_ge hh)
        (by
          simpa only [one_mul] using
            (mul_lt_mul_of_pos_right hq' (lt_of_le_of_ne hUn (Ne.symm hne))))
    obtain ⟨P, _, hP⟩ := Matrix.exists_transpose_mul_add_mul_eq (M := A) (fun μ hμ ν hν h =>
      by have hre := congrArg Complex.re h
         simp only [Complex.add_re, Complex.zero_re] at hre
         linarith [hA μ hμ, hA ν hν]) (D := 1) transpose_one
    have hE₀ : E = 0 := by
      apply trace_gram_zero
      have hh := congrArg (fun M => trace (M * P)) hK
      change trace (K * P) = trace (0 * P) at hh
      simp only [K, Y, hU₀, Matrix.mul_zero, add_zero, zero_mul, trace_zero,
        Matrix.add_mul, transpose_mul, trace_add] at hh
      have he : trace (E * Eᵀ * (Aᵀ * P + P * A)) = trace (K * P) := by
        have hc : trace (E * Eᵀ * (P * A)) = trace (A * E * Eᵀ * P) := by
          rw [← Matrix.mul_assoc, trace_mul_comm _ A]
          simp only [Matrix.mul_assoc]
        rw [Matrix.mul_add, trace_add, hc]
        simp only [K, Y, hU₀, Matrix.mul_zero, add_zero, Matrix.add_mul,
          transpose_mul, trace_add, Matrix.mul_assoc]
        ac_rfl
      rw [hP, Matrix.mul_one] at he
      rw [he]
      simpa only [K, Y, hU₀, Matrix.mul_zero, add_zero, Matrix.add_mul, transpose_mul,
        trace_add] using hh
    apply hX₀
    rw [hXb, hE₀, hU₀]
    simp
  let P := symmetrize W
  have hs : Pᵀ = P := symmetrize_transpose W
  have hpos : (fromBlocks (-(Aᵀ * P + P * A + γ ^ 2 • (Cᵀ * C)))
      (-(P * B)) (-(P * B))ᵀ (1 : Matrix υ υ ℝ)).PosDef := by
    have he : N + L W = fromBlocks (-(Aᵀ * P + P * A + γ ^ 2 • (Cᵀ * C)))
        (-(P * B)) (-(P * B))ᵀ (1 : Matrix υ υ ℝ) := by
      change fromBlocks (-(γ ^ 2 • (Cᵀ * C))) 0 0 (1 : Matrix υ υ ℝ) +
        fromBlocks (-(Aᵀ * P + P * A)) (-(P * B)) (-(Bᵀ * P)) 0 = _
      rw [fromBlocks_add, transpose_neg, transpose_mul, hs, ← neg_add, add_comm
        (γ ^ 2 • (Cᵀ * C))]
      simp
    exact he ▸ hW
  refine ⟨P, hs, ?_⟩
  have h := schur_identity_posDef hpos
  simp only [transpose_neg, transpose_mul, hs, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at h
  convert h using 1
  simp only [Matrix.mul_assoc]
  abel

open scoped Matrix.Norms.Operator in
private lemma certificate_posDef_of_hurwitz {ι υ : Type*} [Fintype ι] [Fintype υ]
    [DecidableEq ι] {A P : Matrix ι ι ℝ} (B : Matrix ι υ ℝ) (C : Matrix υ ι ℝ) (γ : ℝ)
    (hA : A.IsHurwitz) (hs : Pᵀ = P)
    (hP : (-(Aᵀ * P + P * A + P * B * Bᵀ * P + γ ^ 2 • (Cᵀ * C))).PosDef) :
    P.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hs) ?_
  intro v hv
  let x (t : ℝ) := NormedSpace.exp (t • A) *ᵥ v
  let V (t : ℝ) := x t ⬝ᵥ (P *ᵥ x t)
  let L := A.mulVecLin.toContinuousLinearMap
  have hpoint (t : ℝ) : (NormedSpace.exp (t • L)) v = x t := Matrix.exp_to_clm A t v
  have hdx (t : ℝ) : HasDerivAt x (A *ᵥ x t) t := by
    have he := (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t v)
    have hderiv : HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • L)) v)
        (L ((NormedSpace.exp (t • L)) v)) t := by
      simpa only [mul_apply_eq_comp, Function.comp_apply, map_zero, add_zero] using he
    simp only [hpoint] at hderiv
    exact hderiv
  have hx₀ : x 0 = v := by simp [x, NormedSpace.exp_zero]
  have hne (t : ℝ) : x t ≠ 0 := by
    intro h
    have hh := congrArg (fun y => (NormedSpace.exp (t • A))⁻¹ *ᵥ y) h
    have hi := (isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (t • A))
    exact hv (by simpa [x, mulVec_mulVec, nonsing_inv_mul _ hi] using hh)
  have hder (t : ℝ) : HasDerivAt V (2 * ((P *ᵥ x t) ⬝ᵥ (A *ᵥ x t))) t := by
    have hp := P.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hdx t)
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun i s => x s i * (P *ᵥ x s) i)
      (A' := fun i => (A *ᵥ x t) i * (P *ᵥ x t) i + x t i * (P *ᵥ (A *ᵥ x t)) i)
      (fun i _ => (hasDerivAt_pi.mp (hdx t) i).mul (hasDerivAt_pi.mp hp i))
    rw [Finset.sum_add_distrib] at h
    apply h.congr_deriv
    change (A *ᵥ x t) ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ (A *ᵥ x t)) = _
    rw [dotProduct_mulVec (x t) P, ← mulVec_transpose, hs, dotProduct_comm (A *ᵥ x t), two_mul]
  have hneg (t : ℝ) : deriv V t < 0 := by
    rw [(hder t).deriv]
    have h := hP.dotProduct_mulVec_pos (hne t)
    rw [star_trivial, neg_mulVec, dotProduct_neg] at h
    have hd := dissipation (A := A) B C γ hs (x t) 0
    simp only [mulVec_zero, add_zero, dotProduct_zero, sub_zero] at hd
    have hsq : 0 ≤ (C *ᵥ x t) ⬝ᵥ (C *ᵥ x t) :=
      Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_self_nonneg ((C *ᵥ x t) i))
    linarith only [hd, h, mul_nonneg (sq_nonneg γ) hsq]
  have hanti : StrictAnti V := strictAnti_of_deriv_neg hneg
  obtain ⟨M, c, _, hc, hdec⟩ := hA.exists_norm_exp_smul_mulVec_le
  have hxlim : Tendsto x atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hl : Tendsto (fun t : ℝ => Real.exp (-(c * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by
      simpa using (hl.const_mul M).mul_const ‖v‖)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdec t ht v
  have hVlim : Tendsto V atTop (𝓝 0) := by
    have hh : Continuous (fun z : ι → ℝ => z ⬝ᵥ (P *ᵥ z)) :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hlim := hh.continuousAt.tendsto.comp hxlim
    simpa [V, Function.comp_def] using hlim
  -- Strict decrease towards zero makes the initial quadratic energy positive.
  have hV₁ : 0 ≤ V 1 := le_of_tendsto hVlim <|
    (eventually_ge_atTop 1).mono fun _ ht => hanti.antitone ht
  have hV := hV₁.trans_lt (hanti zero_lt_one)
  simpa only [V, hx₀, star_trivial] using hV

private lemma frequency_certificate {n m : ℕ} {k_m : Fin n → ℝ} {k_p : Fin m → ℝ}
    {α : Fin n → Fin m → ℝ} {mode : Fin n → Fin m → GeneRegulation}
    {D : Matrix (Fin m) (Fin n) ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hA : (closedLoopA k_m k_p D).IsHurwitz)
    (h : HasStrictFrequencyGainBound k_m k_p α mode D γ) :
    ∃ P, IsSmallGainCertificate k_m k_p α mode D γ P := by
  obtain ⟨q, hq, hbound⟩ := h
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans (hbound 0)
  obtain ⟨P, hs, hP⟩ := frequency_affine_certificate hA hγ hq₀ hq hbound
  exact ⟨P, hs, certificate_posDef_of_hurwitz _ _ γ hA hs hP, hP⟩

/-- **Small-gain criterion for global stability of Hill-type gene networks.**
With positive decay rates, nonnegative regulation and translation strengths,
`β > 0` and real Hill coefficient `H ≥ 1`, the nonnegative orthant is forward
invariant. A sector bound for the Hill function necessarily has `γ > 0`, and
`A_c` is Hurwitz. The bounded-real lemma gives the equivalence between existence
of a symmetric positive definite `P` satisfying
`A_cᵀ P + P A_c + P B_c B_cᵀ P + γ² C_cᵀ C_c ≺ 0` and
`sup_ω ‖C_c (i ω I - A_c)⁻¹ B_c‖₂ < 1 / γ`, using the induced Euclidean norm.
Hurwitz stability ensures the imaginary-axis resolvents are genuine inverses.

If either equivalent criterion holds, every nonnegative equilibrium `x⋆` is
globally exponentially stable relative to the orthant, with constants `K, c > 0`
uniform over all forward solutions, and is its only equilibrium there.
Trajectories are assumed defined and solving the ODE for every `t ≥ 0`;
this statement gives forward invariance and decay, not forward existence.

Source for the model: Y. Jin and M. Lindsey, "Stability analysis of genetic
regulatory network with additive noises", BMC Genomics 9 (Suppl. 1) (2008), S21,
Eqs. 1–6, https://doi.org/10.1186/1471-2164-9-s1-s21. The frequency-domain condition is the source's
small-gain condition (Methods, Remark 2), used here as a sufficient condition only; the
matrix-inequality form is the strict bounded-real lemma, and the source's Lemma 1 (Eqs. 8–10) states
a passivity criterion instead. -/
public theorem small_gain_criterion_hill_gene_network {n m : ℕ}
    (k_m : Fin n → ℝ) (k_p : Fin m → ℝ)
    (α : Fin n → Fin m → ℝ) (mode : Fin n → Fin m → GeneRegulation)
    (D : Matrix (Fin m) (Fin n) ℝ) (β H γ : ℝ) (xstar : Fin n ⊕ Fin m → ℝ)
    (hkm : ∀ i, 0 < k_m i) (hkp : ∀ j, 0 < k_p j)
    (hα : ∀ i j, 0 ≤ α i j) (hD : ∀ i j, 0 ≤ D i j)
    (hβ : 0 < β) (hH : 1 ≤ H)
    (hsector : IsSectorBound (hillActivation β H) γ)
    (hxstar : geneField k_m k_p α mode D β H xstar = 0)
    (hxstar_nonneg : ∀ s, 0 ≤ xstar s) :
    0 < γ ∧ (closedLoopA k_m k_p D).IsHurwitz ∧
    (∀ x : ℝ → (Fin n ⊕ Fin m → ℝ),
      (∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t) →
      (∀ s, 0 ≤ x 0 s) → ∀ t, 0 ≤ t → ∀ s, 0 ≤ x t s) ∧
    ((∃ P, IsSmallGainCertificate k_m k_p α mode D γ P) ↔
      HasStrictFrequencyGainBound k_m k_p α mode D γ) ∧
    ((∃ P, IsSmallGainCertificate k_m k_p α mode D γ P) →
      (∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ x : ℝ → (Fin n ⊕ Fin m → ℝ),
        (∀ t, 0 ≤ t → HasDerivAt x (geneField k_m k_p α mode D β H (x t)) t) →
        (∀ s, 0 ≤ x 0 s) →
        ∀ t, 0 ≤ t → ‖x t - xstar‖ ≤ K * Real.exp (-(c * t)) * ‖x 0 - xstar‖) ∧
      ∀ y, geneField k_m k_p α mode D β H y = 0 →
        (∀ s, 0 ≤ y s) → y = xstar)
    := by
  refine ⟨sector_pos hβ hH hsector, closedLoopA_hurwitz D hkm hkp,
    geneField_orthant hα hD hβ hH, ?_, ?_⟩
  · constructor
    · rintro ⟨P, hP⟩
      exact certificate_frequency (sector_pos hβ hH hsector) (closedLoopA_hurwitz D hkm hkp) hP
    · exact frequency_certificate (sector_pos hβ hH hsector) (closedLoopA_hurwitz D hkm hkp)
  · rintro ⟨P, hP⟩
    exact certificate_stability (sector_pos hβ hH hsector) hsector hxstar hxstar_nonneg hP
      (geneField_orthant hα hD hβ hH)

end WantedExt.Biology.HillGeneNetworkSmallGainWanted
