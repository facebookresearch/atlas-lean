/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Fast die-out of the SIS epidemic on a finite graph

Proves Theorem 3.1 (Eqs. (2)–(3)) of A. Ganesh, L. Massoulié and D. Towsley, "The effect of
network topology on the spread of epidemics", Proc. IEEE INFOCOM 2005, vol. 2, 1455–1466:
* `prob_ne_empty_le`: if `β ρ(A) < 1`, then `P(X(t) ≠ ∅) ≤ √(n |X(0)|) exp ((β ρ(A) - 1) t)`;
* `lintegral_extinctionTime_le`: `E τ ≤ (log n + 1) / (1 - β ρ(A))`.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Biology.Epidemiology.GraphSISExtinctionTimeProbExtinctionTimeGtGe

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The spectral radius `ρ(A)` of the adjacency matrix of `G`, as a real number. -/
noncomputable def adjSpectralRadius (G : SimpleGraph V) : ℝ :=
  (spectralRadius ℂ ((G.adjMatrix ℝ).map (algebraMap ℝ ℂ))).toReal

/-! ## Spectral Rayleigh quotient bound -/

namespace graphSISFastDieOut

omit [Fintype V] [DecidableEq V] in
open Classical in
private lemma adjMatrix_isHermitian (G : SimpleGraph V) :
    (G.adjMatrix ℝ).IsHermitian :=
  G.isSymm_adjMatrix

open Classical in
private lemma eigenvalue_le_adjSpectralRadius (G : SimpleGraph V) (i : V) :
    (adjMatrix_isHermitian G).eigenvalues i ≤ adjSpectralRadius G := by
  set A := G.adjMatrix ℝ
  set AC := A.map (algebraMap ℝ ℂ)
  have hA := adjMatrix_isHermitian G
  have hchar : AC.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
    simpa [AC] using Matrix.charpoly_map (f := algebraMap ℝ ℂ) A
  have hcharA : A.charpoly = ∏ j : V, (Polynomial.X - Polynomial.C (hA.eigenvalues j)) := by
    simpa using hA.charpoly_eq
  have hcharAC : AC.charpoly =
      ∏ j : V, (Polynomial.X - Polynomial.C ((hA.eigenvalues j : ℂ))) := by
    rw [hchar, hcharA, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hmem_iff : ∀ z : ℂ, z ∈ spectrum ℂ AC ↔ ∃ j : V, z = (hA.eigenvalues j : ℂ) := by
    intro z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hdet : (algebraMap ℂ (Matrix V V ℂ) z - AC).det = AC.charpoly.eval z := by
      rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext a b
      simp [Matrix.charmatrix, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      by_cases h : a = b <;> simp [h]
    rw [hdet, hcharAC, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have hrad_eq : spectralRadius ℂ AC = ⨆ j : V, (‖(hA.eigenvalues j : ℂ)‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]
    apply le_antisymm
    · refine iSup₂_le fun z hz => ?_
      obtain ⟨j, rfl⟩ := (hmem_iff z).mp hz
      exact le_iSup (fun j : V => (‖(hA.eigenvalues j : ℂ)‖₊ : ℝ≥0∞)) j
    · refine iSup_le fun j => ?_
      exact le_iSup_of_le (hA.eigenvalues j : ℂ) (le_iSup_of_le ((hmem_iff _).mpr ⟨j, rfl⟩) le_rfl)
  have hrad_ne_top : spectralRadius ℂ AC ≠ ⊤ := by
    rw [hrad_eq]
    have hfin : (⨆ j : V, (‖(hA.eigenvalues j : ℂ)‖₊ : ℝ≥0∞)) < ⊤ := by
      rw [iSup_lt_iff]
      by_cases hV : Nonempty V
      · obtain ⟨M, hM⟩ := Finset.exists_max_image Finset.univ
          (fun j : V => ‖(hA.eigenvalues j : ℂ)‖) Finset.univ_nonempty
        refine ⟨ENNReal.ofReal (‖(hA.eigenvalues M : ℂ)‖ + 1), ENNReal.ofReal_lt_top, fun j => ?_⟩
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact ENNReal.ofReal_le_ofReal (by linarith [hM.2 j (Finset.mem_univ j)])
      · refine ⟨0, ENNReal.zero_lt_top, fun j => (hV ⟨j⟩).elim⟩
    exact hfin.ne
  have hle : (‖(hA.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ AC := by
    rw [hrad_eq]
    exact le_iSup (fun j : V => (‖(hA.eigenvalues j : ℂ)‖₊ : ℝ≥0∞)) i
  have hle' : ‖(hA.eigenvalues i : ℂ)‖ ≤ adjSpectralRadius G := by
    unfold adjSpectralRadius
    have h1 := ENNReal.toReal_mono hrad_ne_top hle
    simpa [AC, A] using h1
  have hre : hA.eigenvalues i ≤ ‖(hA.eigenvalues i : ℂ)‖ := by
    rw [Complex.norm_real]
    exact le_abs_self _
  exact hre.trans hle'

omit [DecidableEq V] in
open Classical in
/-- Rayleigh quotient upper bound for the adjacency matrix of `G`:
`∑ v, ∑ u, x v * A v u * x u ≤ adjSpectralRadius G * ∑ v, (x v) ^ 2`. -/
private lemma rayleigh_le_adjSpectralRadius (G : SimpleGraph V) (x : V → ℝ) :
    ∑ v, ∑ u, x v * G.adjMatrix ℝ v u * x u ≤ adjSpectralRadius G * ∑ v, x v ^ 2 := by
  set A := G.adjMatrix ℝ
  have hA := adjMatrix_isHermitian G
  set b := hA.eigenvectorBasis
  set xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hinner : ∑ v, ∑ u, x v * A v u * x u =
      @inner ℝ _ _ xE (WithLp.toLp 2 (A *ᵥ x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.mulVec, xE]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  have hnorm : ∑ v, x v ^ 2 = ∑ i : V, (b.repr xE i) ^ 2 := by
    have h1 : ‖xE‖ ^ 2 = ∑ v, x v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [xE]
    have h2 : ‖b.repr xE‖ ^ 2 = ∑ i : V, (b.repr xE i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    rw [← h1, ← h2, b.repr.norm_map]
  have hAx : WithLp.toLp 2 (A *ᵥ x) = ∑ i : V, (hA.eigenvalues i * b.repr xE i) • b i := by
    have hx : xE = ∑ i : V, (b.repr xE i) • b i := (b.sum_repr xE).symm
    have hx_fun : x = ∑ i : V, (b.repr xE i) • (b i : V → ℝ) := by
      ext v
      have := congrArg (fun y : EuclideanSpace ℝ V => y v) hx
      simpa [xE, Finset.sum_apply] using this
    rw [hx_fun, Matrix.mulVec_sum]
    apply PiLp.ext fun v => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
      WithLp.ofLp_sum, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (A *ᵥ (b i).ofLp) v = hA.eigenvalues i * (b i).ofLp v := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hA.mulVec_eigenvectorBasis i) v
    rw [hi]
    ring
  rw [hinner, hAx, inner_sum, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_smul_right, real_inner_comm]
  have hrepr : @inner ℝ _ _ (b i) xE = b.repr xE i := (b.repr_apply_apply xE i).symm
  rw [hrepr]
  have heig : hA.eigenvalues i ≤ adjSpectralRadius G := eigenvalue_le_adjSpectralRadius G i
  have hsq : 0 ≤ (b.repr xE i) ^ 2 := sq_nonneg _
  nlinarith

/-! ## SIS generator action on single-vertex indicators -/

open Classical in
private lemma sisRateMatrix_sum_mem (G : SimpleGraph V) (β : ℝ) (v : V) (S : Finset V) :
    ∑ T ∈ univ.filter (v ∈ ·), sisRateMatrix G β 1 S T =
      if v ∈ S then (-1 : ℝ) else β * ((S.filter (G.Adj v)).card : ℝ) := by
  have hgen : ∑ T ∈ univ.filter (v ∈ ·), sisRateMatrix G β 1 S T =
      (sisRateMatrix G β 1 *ᵥ (fun T => if v ∈ T then (1 : ℝ) else 0)) S := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_filter]
  rw [hgen]
  set f : Finset V → ℝ := fun T => if v ∈ T then (1 : ℝ) else 0
  have hmul : (sisRateMatrix G β 1 *ᵥ f) S =
      ∑ T ∈ univ.erase S, jumpRate G β 1 S T * (f T - f S) := by
    simp only [Matrix.mulVec, dotProduct, sisRateMatrix]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S)]
    simp only [ite_true, Finset.sum_mul, neg_mul]
    have her : ∑ x ∈ univ.erase S, (if x = S then -∑ U ∈ univ.erase S, jumpRate G β 1 S U
        else jumpRate G β 1 S x) * f x =
        ∑ x ∈ univ.erase S, jumpRate G β 1 S x * f x :=
      Finset.sum_congr rfl fun x hx => by
        simp [Finset.ne_of_mem_erase hx]
    rw [her, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hmul]
  have hsum : ∑ T ∈ univ.erase S, jumpRate G β 1 S T * (f T - f S) =
      ∑ i : V, ((if i ∈ S then (1 : ℝ) * (f (S.erase i) - f S) else 0) +
        (if i ∉ S then β * ((S.filter (G.Adj i)).card : ℝ) * (f (insert i S) - f S) else 0)) := by
    simp only [jumpRate, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases hi : i ∈ S
      · have hne : S.erase i ≠ S := fun h => by
          have := Finset.notMem_erase i S; rw [h] at this; exact this hi
        simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single (S.erase i)]
        · simp
        · intro T _ hT; simp [hT]
        · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
      · simp [hi]
    · by_cases hi : i ∈ S
      · simp [hi]
      · have hne : insert i S ≠ S := fun h => by
          have := Finset.mem_insert_self i S; rw [h] at this; exact hi this
        simp only [hi, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_eq_single (insert i S)]
        · simp
        · intro T _ hT; simp [hT]
        · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)).elim
  rw [hsum, Finset.sum_eq_single v]
  · by_cases hv : v ∈ S
    · simp [f, hv]
    · simp [f, hv]
  · intro i _ hiv
    have h1 : f (S.erase i) = f S := by simp [f, Finset.mem_erase, hiv.symm]
    have h2 : f (insert i S) = f S := by simp [f, Finset.mem_insert, hiv.symm]
    simp [h1, h2]
  · intro hnot; exact (hnot (Finset.mem_univ v)).elim

/-! ## Marginal infection probability ODE and L² decay -/

open Classical in
private lemma prob_ne_empty_eq_sum_ctmcTransition (G : SimpleGraph V) (β : ℝ)
    (hQ : IsRateMatrix (sisRateMatrix G β 1)) (X₀ : Finset V) (t : ℝ≥0) :
    (ctmcInputMeasure hQ).real {ω | ctmcPath (sisRateMatrix G β 1) X₀ ω t ≠ ∅} =
      ∑ S ∈ univ.erase ∅, ctmcTransition (sisRateMatrix G β 1) t X₀ S := by
  set Q := sisRateMatrix G β 1
  have hset : {ω | ctmcPath Q X₀ ω t ≠ ∅} =
      ⋃ S ∈ univ.erase (∅ : Finset V), {ω | ctmcPath Q X₀ ω t = S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => ⟨ctmcPath Q X₀ ω t, h, rfl⟩, fun ⟨S, hS, hEq⟩ => hEq ▸ hS⟩
  rw [hset, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun S _ => ?_
    exact hQ.ctmcInputMeasure_real_ctmcPath_eq X₀ S t
  · intro S₁ _ S₂ _ hne
    exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  · intro S _
    exact measurableSet_eq_fun (measurable_ctmcPath X₀ t) measurable_const

open Classical in
private lemma sum_erase_empty_le_sum_marginals (G : SimpleGraph V) (β : ℝ)
    (hQ : IsRateMatrix (sisRateMatrix G β 1)) (X₀ : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ univ.erase ∅, ctmcTransition (sisRateMatrix G β 1) t X₀ S ≤
      ∑ v : V, ∑ S ∈ univ.filter (v ∈ ·), ctmcTransition (sisRateMatrix G β 1) t X₀ S := by
  set Q := sisRateMatrix G β 1
  have hswap : ∑ v : V, ∑ S ∈ univ.filter (v ∈ ·), ctmcTransition Q t X₀ S =
      ∑ S : Finset V, (S.card : ℝ) * ctmcTransition Q t X₀ S := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact congrArg (Nat.cast : ℕ → ℝ) (by simp)
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset V))]
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun S hS => ?_
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
  have hnn : 0 ≤ ctmcTransition Q t X₀ S := hQ.ctmcTransition_nonneg ht X₀ S
  nlinarith

open Classical in
private lemma hasDerivAt_marginal (G : SimpleGraph V) (β : ℝ) (X₀ : Finset V) (s : ℝ) (v : V) :
    HasDerivAt (fun r => ∑ S ∈ univ.filter (v ∈ ·),
        ctmcTransition (sisRateMatrix G β 1) r X₀ S)
      (∑ S : Finset V, ctmcTransition (sisRateMatrix G β 1) s X₀ S *
        ∑ T ∈ univ.filter (v ∈ ·), sisRateMatrix G β 1 S T) s := by
  set Q := sisRateMatrix G β 1
  have hmat := hasDerivAt_ctmcTransition_forward (Q := Q) s
  have hcomp : ∀ T : Finset V,
      HasDerivAt (fun r => ctmcTransition Q r X₀ T) ((ctmcTransition Q s * Q) X₀ T) s := by
    intro T
    have h1 := hasDerivAt_pi.mp hmat X₀
    exact hasDerivAt_pi.mp h1 T
  have hsum := HasDerivAt.fun_sum (u := univ.filter (v ∈ ·)) (fun T _ => hcomp T)
  convert hsum using 1
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

open Classical in
private lemma marginal_deriv_le (G : SimpleGraph V) (β : ℝ) (hβ : 0 < β)
    (hQ : IsRateMatrix (sisRateMatrix G β 1)) (X₀ : Finset V) {s : ℝ} (hs : 0 ≤ s) (v : V) :
    (∑ S : Finset V, ctmcTransition (sisRateMatrix G β 1) s X₀ S *
        ∑ T ∈ univ.filter (v ∈ ·), sisRateMatrix G β 1 S T) ≤
      -(∑ S ∈ univ.filter (v ∈ ·), ctmcTransition (sisRateMatrix G β 1) s X₀ S) +
        β * ∑ u : V, G.adjMatrix ℝ v u *
          ∑ S ∈ univ.filter (u ∈ ·), ctmcTransition (sisRateMatrix G β 1) s X₀ S := by
  simp_rw [sisRateMatrix_sum_mem]
  set Q := sisRateMatrix G β 1
  have hsplit : ∑ S : Finset V, ctmcTransition Q s X₀ S *
      (if v ∈ S then (-1 : ℝ) else β * ((S.filter (G.Adj v)).card : ℝ)) ≤
      ∑ S : Finset V, ctmcTransition Q s X₀ S *
        ((if v ∈ S then (-1 : ℝ) else 0) + β * ((S.filter (G.Adj v)).card : ℝ)) := by
    refine Finset.sum_le_sum fun S _ => ?_
    have hnn := hQ.ctmcTransition_nonneg hs X₀ S
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]
      have hpos : 0 ≤ β * ((S.filter (G.Adj v)).card : ℝ) := by positivity
      nlinarith
    · simp [hv]
  refine hsplit.trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · simp only [mul_ite, mul_neg, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_neg_distrib]
  · simp only [← Finset.mul_sum, mul_left_comm (ctmcTransition Q s X₀ _)]
    congr 1
    have hcard : ∀ S : Finset V, ((S.filter (G.Adj v)).card : ℝ) =
        ∑ u : V, G.adjMatrix ℝ v u * (if u ∈ S then (1 : ℝ) else 0) := by
      intro S
      simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext u
      simp [and_comm]
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring

end graphSISFastDieOut

open graphSISFastDieOut in
/-- **Fast die-out, survival probability** (Ganesh, Massoulié and Towsley 2005, Theorem 3.1,
Eq. (2)). Let `G` be a finite connected graph on `n` vertices with adjacency spectral radius
`ρ(A)`, let `β > 0` with `β ρ(A) < 1`, and run the SIS process with infection rate `β` and
recovery rate `1` from the set `X₀` (`hQ` records that its rate matrix is a rate matrix). Then
for every `t ≥ 0`, `P(X(t) ≠ ∅) ≤ √(n |X₀|) exp ((β ρ(A) - 1) t)`.

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 3.1,
doi:10.1109/INFCOM.2005.1498374. -/
theorem prob_ne_empty_le (G : SimpleGraph V) (hG : G.Connected) (β : ℝ) (hβ : 0 < β)
    (hρ : β * adjSpectralRadius G < 1) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) (t : ℝ≥0) :
    (ctmcInputMeasure hQ).real {ω | ctmcPath (sisRateMatrix G β 1) X₀ ω t ≠ ∅} ≤
      Real.sqrt (Fintype.card V * X₀.card) * Real.exp ((β * adjSpectralRadius G - 1) * t) := by
  classical
  have _ := hG
  have _ := hρ
  set Q := sisRateMatrix G β 1
  set ρ := adjSpectralRadius G
  let p : ℝ → V → ℝ := fun s v => ∑ S ∈ univ.filter (v ∈ ·), ctmcTransition Q s X₀ S
  let p' : ℝ → V → ℝ := fun s v =>
    ∑ S : Finset V, ctmcTransition Q s X₀ S * ∑ T ∈ univ.filter (v ∈ ·), Q S T
  have hp_nonneg : ∀ {s : ℝ}, 0 ≤ s → ∀ v : V, 0 ≤ p s v := fun hs v =>
    Finset.sum_nonneg fun S _ => hQ.ctmcTransition_nonneg hs X₀ S
  let f : ℝ → ℝ := fun s => ∑ v : V, (p s v) ^ 2
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (2 * ∑ v : V, p s v * p' s v) s := by
    intro s
    have h1 := HasDerivAt.fun_sum (u := (univ : Finset V))
      fun v _ => (hasDerivAt_marginal G β X₀ s v).pow 2
    convert h1 using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have hf'_le : ∀ {s : ℝ}, 0 ≤ s →
      2 * ∑ v : V, p s v * p' s v ≤ 2 * (β * ρ - 1) * f s := by
    intro s hs
    have h1 : ∑ v : V, p s v * p' s v ≤
        ∑ v : V, p s v * (-p s v + β * ∑ u : V, G.adjMatrix ℝ v u * p s u) :=
      Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (marginal_deriv_le G β hβ hQ X₀ hs v) (hp_nonneg hs v)
    have h2 : ∑ v : V, p s v * (-p s v + β * ∑ u : V, G.adjMatrix ℝ v u * p s u) =
        β * (∑ v : V, ∑ u : V, p s v * G.adjMatrix ℝ v u * p s u) - f s := by
      simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, f, sq,
        Finset.mul_sum]
      ring_nf
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
    have hray := rayleigh_le_adjSpectralRadius G (p s)
    nlinarith
  let g : ℝ → ℝ := fun s => Real.exp (-(2 * (β * ρ - 1)) * s) * f s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (Real.exp (-(2 * (β * ρ - 1)) * s) *
        (2 * ∑ v : V, p s v * p' s v - 2 * (β * ρ - 1) * f s)) s := by
    intro s
    have hexp : HasDerivAt (fun r => Real.exp (-(2 * (β * ρ - 1)) * r))
        (Real.exp (-(2 * (β * ρ - 1)) * s) * -(2 * (β * ρ - 1))) s := by
      simpa using ((hasDerivAt_id s).const_mul (-(2 * (β * ρ - 1)))).exp
    convert hexp.mul (hf_deriv s) using 1
    ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s _ => (hg_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg_deriv s).deriv]
      have hpos : 0 ≤ Real.exp (-(2 * (β * ρ - 1)) * s) := (Real.exp_pos _).le
      have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      have hle := hf'_le hs0
      nlinarith
  have hg_le : g t ≤ g 0 := hg_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) t.2 t.2
  have hf0 : f 0 = X₀.card := by
    have hp0 : ∀ v : V, p 0 v = if v ∈ X₀ then 1 else 0 := by
      intro v
      simp only [p, ctmcTransition_zero, Matrix.one_apply]
      by_cases hv : v ∈ X₀
      · simp only [hv, ↓reduceIte]
        rw [Finset.sum_eq_single X₀]
        · simp
        · intro S _ hS; simp [Ne.symm hS]
        · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)).elim
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hne : X₀ ≠ S := fun h => hv (h ▸ (Finset.mem_filter.mp hS).2)
        simp [hne]
    simp only [f, hp0]
    simp
  have hft : f t ≤ X₀.card * Real.exp (2 * (β * ρ - 1) * t) := by
    simp only [g, mul_zero, Real.exp_zero, one_mul, hf0] at hg_le
    have hpos : 0 < Real.exp (2 * (β * ρ - 1) * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hg_le hpos.le
    rw [← mul_assoc, ← Real.exp_add] at hmul
    have h0 : 2 * (β * ρ - 1) * (t : ℝ) + -(2 * (β * ρ - 1)) * (t : ℝ) = 0 := by ring
    rw [h0, Real.exp_zero, one_mul] at hmul
    linarith
  have hcs : (∑ v : V, p t v) ^ 2 ≤ (Fintype.card V : ℝ) * f t := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => p t v)
    simpa [f] using h
  have hsum_le : ∑ v : V, p t v ≤
      Real.sqrt (Fintype.card V * X₀.card) * Real.exp ((β * ρ - 1) * t) := by
    have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card V * X₀.card) * Real.exp ((β * ρ - 1) * t) :=
      by positivity
    have hsq : (∑ v : V, p t v) ^ 2 ≤
        (Real.sqrt (Fintype.card V * X₀.card) * Real.exp ((β * ρ - 1) * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      calc (∑ v : V, p t v) ^ 2 ≤ (Fintype.card V : ℝ) * f t := hcs
        _ ≤ (Fintype.card V : ℝ) * (X₀.card * Real.exp (2 * (β * ρ - 1) * t)) :=
          mul_le_mul_of_nonneg_left hft (Nat.cast_nonneg _)
        _ = (Fintype.card V : ℝ) * X₀.card * Real.exp (↑2 * ((β * ρ - 1) * t)) := by
          ring_nf
    exact le_of_sq_le_sq hsq hrhs_nn
  rw [prob_ne_empty_eq_sum_ctmcTransition G β hQ X₀ t]
  exact (sum_erase_empty_le_sum_marginals G β hQ X₀ t.2).trans hsum_le

/-! ## Expected extinction time upper bound -/

/-- **Fast die-out, expected extinction time** (Ganesh, Massoulié and Towsley 2005,
Theorem 3.1, Eq. (3)). Let `G` be a finite connected graph on `n` vertices with adjacency
spectral radius `ρ(A)`, let `β > 0` with `β ρ(A) < 1`, and run the SIS process with infection
rate `β` and recovery rate `1` from any set `X₀` (`hQ` records that its rate matrix is a rate
matrix). Then the expected extinction time satisfies `E τ ≤ (log n + 1) / (1 - β ρ(A))`.

Source: A. Ganesh, L. Massoulié and D. Towsley, "The effect of network topology on the spread of
epidemics", in *Proceedings of IEEE INFOCOM 2005*, vol. 2, pp. 1455–1466, Theorem 3.1,
doi:10.1109/INFCOM.2005.1498374. -/
theorem lintegral_extinctionTime_le (G : SimpleGraph V) (hG : G.Connected) (β : ℝ)
    (hβ : 0 < β) (hρ : β * adjSpectralRadius G < 1) (hQ : IsRateMatrix (sisRateMatrix G β 1))
    (X₀ : Finset V) :
    ∫⁻ ω, ctmcHittingTime (sisRateMatrix G β 1) X₀ {∅} ω ∂(ctmcInputMeasure hQ) ≤
      ENNReal.ofReal ((Real.log (Fintype.card V) + 1) / (1 - β * adjSpectralRadius G)) := by
  classical
  have _ := hG
  have _ := hρ
  set Q := sisRateMatrix G β 1
  set μ := ctmcInputMeasure hQ
  set n : ℝ := (Fintype.card V : ℝ)
  set γ : ℝ := 1 - β * adjSpectralRadius G
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  have hn_ge1 : (1 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hV_pos
  have hn_pos : 0 < n := by linarith
  have hpt : ∀ ω, ctmcHittingTime Q X₀ {∅} ω ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ({t : ℝ | ctmcPath Q X₀ ω t.toNNReal ≠ ∅}).indicator (fun _ => (1 : ℝ≥0∞)) t := by
    intro ω
    have heq : ctmcHittingTime Q X₀ {∅} ω =
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ({t : ℝ | ENNReal.ofReal t < ctmcHittingTime Q X₀ {∅} ω}).indicator
            (fun _ => (1 : ℝ≥0∞)) t := by
      cases hτ : ctmcHittingTime Q X₀ {∅} ω with
      | top =>
        have hset : {t : ℝ | ENNReal.ofReal t < ⊤} = Set.univ := by
          ext t; simp [ENNReal.ofReal_lt_top]
        rw [hset, Set.indicator_univ, lintegral_const, one_mul, Measure.restrict_apply_univ,
          Real.volume_Ioi]
      | coe r =>
        rcases eq_or_lt_of_le (NNReal.coe_nonneg r) with hr0 | hrpos
        · have hr : r = 0 := NNReal.eq hr0.symm
          subst hr
          simp
        · have hset : Set.Ioi (0 : ℝ) ∩ {t : ℝ | ENNReal.ofReal t < (r : ℝ≥0∞)} =
              Set.Ioo (0 : ℝ) (r : ℝ) := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
            constructor
            · rintro ⟨ht0, hlt⟩
              refine ⟨ht0, ?_⟩
              rw [← ENNReal.ofReal_coe_nnreal] at hlt
              exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hlt
            · rintro ⟨ht0, htr⟩
              refine ⟨ht0, ?_⟩
              rw [← ENNReal.ofReal_coe_nnreal]
              exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mpr htr
          rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
            lintegral_const, one_mul, Measure.restrict_apply_univ,
            Measure.restrict_apply (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
            Set.inter_comm, hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]
    rw [heq]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    by_cases h0 : ctmcPath Q X₀ ω t.toNNReal = ∅
    · have hle : ctmcHittingTime Q X₀ {∅} ω ≤ ENNReal.ofReal t := by
        rw [← Real.coe_toNNReal t (le_of_lt ht), ENNReal.ofReal_coe_nnreal]
        exact iInf₂_le t.toNNReal h0
      have hnot : ¬ ENNReal.ofReal t < ctmcHittingTime Q X₀ {∅} ω := not_lt.mpr hle
      rw [Set.indicator_of_notMem (by simpa using hnot)]
      exact zero_le
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} from h0)]
      exact Set.indicator_le_self _ _ _
  let ind : (ℕ → (Finset V → Finset V) × ℝ) → ℝ → ℝ≥0∞ :=
    fun ω t => ({t : ℝ | ctmcPath Q X₀ ω t.toNNReal ≠ ∅}).indicator (fun _ => (1 : ℝ≥0∞)) t
  have hmeas_ind : Measurable (Function.uncurry ind) := by
    have hset : MeasurableSet {q : (ℕ → (Finset V → Finset V) × ℝ) × ℝ |
        ctmcPath Q X₀ q.1 q.2.toNNReal ≠ ∅} := by
      have hm : Measurable fun q : (ℕ → (Finset V → Finset V) × ℝ) × ℝ =>
          ctmcPath Q X₀ q.1 q.2.toNNReal :=
        (measurable_ctmcPath_uncurry X₀).comp
          ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
      exact (measurableSet_eq_fun hm measurable_const).compl
    have heq_fn : Function.uncurry ind =
        ({q : (ℕ → (Finset V → Finset V) × ℝ) × ℝ |
          ctmcPath Q X₀ q.1 q.2.toNNReal ≠ ∅}).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ⟨ω, t⟩
      by_cases h : ctmcPath Q X₀ ω t.toNNReal ≠ ∅ <;> simp [ind, h]
    rw [heq_fn]
    exact measurable_const.indicator hset
  have htonelli : ∫⁻ ω, ctmcHittingTime Q X₀ {∅} ω ∂μ ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} := by
    calc ∫⁻ ω, ctmcHittingTime Q X₀ {∅} ω ∂μ
        ≤ ∫⁻ ω, (∫⁻ t in Set.Ioi (0 : ℝ), ind ω t) ∂μ := lintegral_mono hpt
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ ω, ind ω t ∂μ) :=
          lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
            hmeas_ind.aemeasurable
      _ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} := by
          refine lintegral_congr fun t => ?_
          have hm : MeasurableSet {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} :=
            (measurableSet_eq_fun (measurable_ctmcPath X₀ t.toNNReal) measurable_const).compl
          have hind_eq : (fun ω => ind ω t) =
              ({ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅}).indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext ω
            by_cases h : ctmcPath Q X₀ ω t.toNNReal ≠ ∅ <;> simp [ind, h]
          rw [hind_eq, lintegral_indicator hm, lintegral_const, one_mul,
            Measure.restrict_apply_univ]
  have htail : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} ≤
        ENNReal.ofReal (min 1 (n * Real.exp (-γ * t))) := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    have hprob : IsProbabilityMeasure μ := inferInstance
    have hle1 : μ.real {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} ≤ 1 :=
      (measureReal_mono (μ := μ) (Set.subset_univ _)).trans_eq (by simp)
    have hle2 : μ.real {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} ≤ n * Real.exp (-γ * t) := by
      have h1 := prob_ne_empty_le G hG β hβ hρ hQ X₀ t.toNNReal
      have hcard_le : (X₀.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Finset.card_le_univ X₀
      have hsqrt : Real.sqrt (n * X₀.card) ≤ n := by
        calc Real.sqrt (n * X₀.card) ≤ Real.sqrt (n * n) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard_le hn_pos.le)
          _ = n := Real.sqrt_mul_self hn_pos.le
      have hexp_eq : (β * adjSpectralRadius G - 1) * (t.toNNReal : ℝ) = -γ * t := by
        rw [Real.coe_toNNReal t ht0]; dsimp [γ]; ring
      rw [hexp_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hsqrt (Real.exp_pos _).le)
    rw [← ofReal_measureReal (μ := μ) (s := {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅})]
    exact ENNReal.ofReal_le_ofReal (le_min hle1 hle2)
  set t₀ : ℝ := Real.log n / γ
  have ht₀ : 0 ≤ t₀ := div_nonneg (Real.log_nonneg hn_ge1) hγ.le
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 t₀ ∪ Set.Ioi t₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi ht₀).symm
  have hpart1 : ∫⁻ t in Set.Ioc (0 : ℝ) t₀,
      ENNReal.ofReal (min 1 (n * Real.exp (-γ * t))) ≤ ENNReal.ofReal t₀ := by
    calc ∫⁻ t in Set.Ioc (0 : ℝ) t₀, ENNReal.ofReal (min 1 (n * Real.exp (-γ * t)))
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) t₀, (1 : ℝ≥0∞) :=
          lintegral_mono fun t =>
            (ENNReal.ofReal_le_ofReal (min_le_left 1 _)).trans_eq ENNReal.ofReal_one
      _ = ENNReal.ofReal t₀ := by
          rw [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  have hpart2 : ∫⁻ t in Set.Ioi t₀,
      ENNReal.ofReal (min 1 (n * Real.exp (-γ * t))) ≤ ENNReal.ofReal (1 / γ) := by
    calc ∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (min 1 (n * Real.exp (-γ * t)))
        ≤ ∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (n * Real.exp (-γ * t)) :=
          lintegral_mono fun t => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal (∫ t in Set.Ioi t₀, n * Real.exp (-γ * t)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · exact (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) t₀).const_mul n
          · exact ae_of_all _ fun t => by positivity
      _ = ENNReal.ofReal (1 / γ) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -γ < 0) t₀]
          congr 1
          have hexp : Real.exp (-γ * t₀) = n⁻¹ := by
            have h1 : -γ * t₀ = -Real.log n := by
              dsimp [t₀]; field_simp [hγ.ne']
            rw [h1, Real.exp_neg, Real.exp_log hn_pos]
          rw [hexp]
          field_simp [hγ.ne', hn_pos.ne']
  calc ∫⁻ ω, ctmcHittingTime Q X₀ {∅} ω ∂μ
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | ctmcPath Q X₀ ω t.toNNReal ≠ ∅} := htonelli
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (min 1 (n * Real.exp (-γ * t))) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ htail)
    _ ≤ (∫⁻ t in Set.Ioc (0 : ℝ) t₀, ENNReal.ofReal (min 1 (n * Real.exp (-γ * t)))) +
        (∫⁻ t in Set.Ioi t₀, ENNReal.ofReal (min 1 (n * Real.exp (-γ * t)))) := by
        rw [hsplit]
        exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal t₀ + ENNReal.ofReal (1 / γ) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((Real.log n + 1) / γ) := by
        rw [← ENNReal.ofReal_add ht₀ (by positivity)]
        congr 1
        dsimp [t₀]
        ring

end WantedExt.Biology.Epidemiology.GraphSISExtinctionTimeWanted
