/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Universality of the production rate in long random ribosome flow models

The theorem `ribosome_flow_universality` gives the almost sure spectral and
production limits and a finite length probability estimate.
-/

@[expose] public section

namespace WantedExt.Biology.RibosomeFlowUniversalityWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- The ribosome flow model matrix `Tₙ`: the `(n+2)×(n+2)` symmetric tridiagonal
matrix with zero diagonal and off-diagonal entries `(lam i) ^ (-1/2)`, for
`i = 0, …, n`, on both the superdiagonal and the subdiagonal. For positive
rates these entries are `λᵢ ^ (-1/2)`; the real power totalizes nonpositive
bases to zero. -/
noncomputable def ribosomeMatrix (lam : ℕ → ℝ) (n : ℕ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  fun i j =>
    if i.val + 1 = j.val then (lam i.val) ^ (-(1 / 2) : ℝ)
    else if j.val + 1 = i.val then (lam j.val) ^ (-(1 / 2) : ℝ)
    else 0

/-- The largest eigenvalue `λₘₐₓ(Tₙ)`, as the supremum of the Hermitian
eigenvalues of `ribosomeMatrix lam n`, and zero if the matrix is not Hermitian.
For positive rates the matrix is symmetric, and this is what the source calls the
Perron eigenvalue `σ`. -/
noncomputable def ribosomePerronRoot (lam : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : (ribosomeMatrix lam n).IsHermitian then
    Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ (n + 1)⟩, Finset.mem_univ _⟩ (fun i => h.eigenvalues i)
  else 0

/-- The steady-state protein production rate `Rₙ = σₙ⁻²` through the spectral
representation, where `σₙ` is `ribosomePerronRoot lam n`. Under the model's
hypotheses the source identifies this with `R = λₙeₙ` at the unique steady
state in `(0,1)ⁿ`. -/
noncomputable def ribosomeProductionRate (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  ribosomePerronRoot lam n ^ (-2 : ℤ)

/-- The essential supremum `‖X⁻¹ᐟ²‖∞` of the inverse square root under the rate
law. `ribosome_flow_universality` states that, for rates supported on `[δ,∞)` with
`δ > 0`, this equals `(essInf X)⁻¹ᐟ²`. -/
noncomputable def invSqrtEssSup (Xlaw : Measure ℝ) : ℝ :=
  essSup (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) Xlaw

/-- The level probability `a(ε) = P(X⁻¹ᐟ² ≥ ‖X⁻¹ᐟ²‖∞ - ε)` under the rate law. -/
noncomputable def essSupLevelProb (Xlaw : Measure ℝ) (ε : ℝ) : ℝ :=
  Xlaw.real {x : ℝ | invSqrtEssSup Xlaw - ε ≤ x ^ (-(1 / 2) : ℝ)}

section Helpers

open Matrix Finset

private lemma symmetric (l : ℕ → ℝ) (n : ℕ) : (ribosomeMatrix l n).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, ribosomeMatrix]
  split_ifs <;> first | rfl | omega

private lemma quadratic {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.IsHermitian) {r : ℝ} (hr : ∀ i, h.eigenvalues i ≤ r) (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ r * (v ⬝ᵥ v) := by
  have hp : (r • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
    let U := h.eigenvectorUnitary
    have hd : (r • (1 : Matrix ι ι ℝ) -
        diagonal (RCLike.ofReal ∘ h.eigenvalues)).PosSemidef := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
      intro i
      simpa using sub_nonneg.mpr (hr i)
    have he : r • (1 : Matrix ι ι ℝ) - A = Unitary.conjStarAlgAut ℝ _ U
        (r • (1 : Matrix ι ι ℝ) - diagonal (RCLike.ofReal ∘ h.eigenvalues)) := by
      rw [map_sub, map_smul, map_one]
      exact congrArg (r • (1 : Matrix ι ι ℝ) - ·) h.spectral_theorem
    rw [he, Unitary.conjStarAlgAut_apply]
    exact hd.mul_mul_conjTranspose_same U.val
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
    using hp.dotProduct_mulVec_nonneg v

private lemma root_upper (l : ℕ → ℝ) (n : ℕ) {M : ℝ} (hM : 0 < M)
    (hl : ∀ i, 0 ≤ l i ^ (-(1 / 2) : ℝ) ∧ l i ^ (-(1 / 2) : ℝ) ≤ M) :
    ribosomePerronRoot l n ≤ 2 * M := by
  classical
  have h := symmetric l n
  unfold ribosomePerronRoot
  rw [dite_eq_left h]
  apply Finset.sup'_le
  intro j _
  let v : Fin (n + 2) → ℝ := ⇑(h.eigenvectorBasis j)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero j)
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun a => |v a|) univ_nonempty
  have hm (a) : |v a| ≤ |v i| := hi a (mem_univ _)
  have hp : 0 < |v i| := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    exact (abs_pos.mpr ha).trans_le (hm a)
  let S := univ.filter fun a : Fin (n + 2) => i.val + 1 = a.val ∨ a.val + 1 = i.val
  have hc : S.card ≤ 2 := by
    have hs : S.image Fin.val ⊆ {i.val + 1, i.val - 1} := by
      intro a ha
      simp [S] at ha
      simp
      grind
    rw [← card_image_of_injective S Fin.val_injective]
    exact (card_le_card hs).trans (card_le_two)
  have he : ∑ a ∈ S, ribosomeMatrix l n i a * v a = h.eigenvalues j * v i := by
    rw [show h.eigenvalues j * v i = (ribosomeMatrix l n *ᵥ v) i from
      (congrFun (h.mulVec_eigenvectorBasis j) i).symm]
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro a _ hn
    simp at hn
    simp [ribosomeMatrix, hn]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ ≤ |h.eigenvalues j * v i| := by rw [abs_mul]; gcongr; exact le_abs_self _
    _ ≤ ∑ a ∈ S, |ribosomeMatrix l n i a * v a| := he ▸ abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S, M * |v i| := by
      apply sum_le_sum
      intro a _
      rw [abs_mul]
      have hb : |ribosomeMatrix l n i a| ≤ M := by
        unfold ribosomeMatrix
        split_ifs
        · rw [abs_of_nonneg (hl _).1]
          exact (hl _).2
        · rw [abs_of_nonneg (hl _).1]
          exact (hl _).2
        · simpa using hM.le
      exact mul_le_mul hb (hm a) (abs_nonneg _) hM.le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      gcongr
      exact_mod_cast hc

-- The trial vector vanishes at both ends of the block. Only interior rows contribute.
private lemma root_lower (l : ℕ → ℝ) {n b k : ℕ} (hk : 2 ≤ k) (hb : b + k ≤ n)
    {s : ℝ}
    (hl : ∀ j, b ≤ j → j < b + k → s ≤ l j ^ (-(1 / 2) : ℝ)) :
    2 * s * Real.cos (Real.pi / k) ≤ ribosomePerronRoot l n := by
  classical
  let θ := Real.pi / k
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have ht : 0 < θ := by unfold θ; positivity
  have he : (k : ℝ) * θ = Real.pi := mul_div_cancel₀ _ (by linarith : (k : ℝ) ≠ 0)
  let v (i : Fin (n + 2)) :=
    if b ≤ i.val ∧ i.val ≤ b + k then Real.sin ((i.val - (b : ℝ)) * θ) else 0
  have hv (i) : 0 ≤ v i := by
    unfold v
    split
    · next h =>
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast h.1)) ht.le
        · rw [← he]
          exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr
            (by exact_mod_cast (show i.val ≤ k + b by omega))) ht.le
    · exact le_rfl
  have hp : 0 < v ⬝ᵥ v := by
    let i : Fin (n + 2) := ⟨b + 1, by omega⟩
    have hi : 0 < v i := by
      have hh : θ < Real.pi := by nlinarith
      simpa [v, i, show b + 1 ≤ b + k by omega] using Real.sin_pos_of_pos_of_lt_pi ht hh
    exact sum_pos' (fun a _ => mul_self_nonneg _) ⟨i, mem_univ _, mul_pos hi hi⟩
  have h := symmetric l n
  have hr : ∀ j, h.eigenvalues j ≤ ribosomePerronRoot l n := by
    intro j
    unfold ribosomePerronRoot
    rw [dite_eq_left h]
    exact le_sup' (f := fun i => h.eigenvalues i) (mem_univ j)
  apply le_of_mul_le_mul_right _ hp
  refine le_trans ?_ (quadratic h hr v)
  rw [dotProduct, dotProduct, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  by_cases hi : b < i.val ∧ i.val < b + k
  · apply mul_le_mul_of_nonneg_left _ (hv i)
    let a : Fin (n + 2) := ⟨i.val - 1, by omega⟩
    let c : Fin (n + 2) := ⟨i.val + 1, by omega⟩
    have ha : a.val + 1 = i.val := by dsimp [a]; omega
    have hc : c.val = i.val + 1 := rfl
    have hac : a ≠ c := by intro e; rw [e] at ha; omega
    have ht' : v a + v c = 2 * Real.cos θ * v i := by
      have ea : (a.val : ℝ) + 1 = i.val := by exact_mod_cast ha
      have ec : (c.val : ℝ) = i.val + 1 := by exact_mod_cast hc
      simp only [v, ite_eq_left (show b ≤ a.val ∧ a.val ≤ b + k by omega),
        ite_eq_left (show b ≤ c.val ∧ c.val ≤ b + k by omega),
        ite_eq_left (show b ≤ i.val ∧ i.val ≤ b + k by omega)]
      rw [show (a.val - (b : ℝ)) * θ = (i.val - (b : ℝ)) * θ - θ by
            rw [← ea]; ring,
          show (c.val - (b : ℝ)) * θ = (i.val - (b : ℝ)) * θ + θ by rw [ec]; ring,
          Real.sin_sub, Real.sin_add]
      ring
    calc
      _ = s * (v a + v c) := by rw [ht']; unfold θ; ring
      _ ≤ ∑ j ∈ ({a, c} : Finset _), ribosomeMatrix l n i j * v j := by
        rw [mul_add, sum_pair hac]
        simp only [ribosomeMatrix, ite_eq_right (show i.val + 1 ≠ a.val by omega), ite_eq_left ha,
          ite_eq_left hc.symm]
        exact add_le_add (mul_le_mul_of_nonneg_right (hl _ (by omega) (by omega)) (hv a))
          (mul_le_mul_of_nonneg_right (hl _ (by omega) (by omega)) (hv c))
      _ = _ := by
        refine Finset.sum_subset (subset_univ _) ?_
        intro j _ hj
        simp only [mem_insert, mem_singleton, not_or] at hj
        have h₁ : i.val + 1 ≠ j.val := fun e => hj.2 (Fin.ext (e.symm.trans hc.symm))
        have h₂ : j.val + 1 ≠ i.val := fun e => hj.1 (Fin.ext (by omega))
        simp [ribosomeMatrix, h₁, h₂]
  · have hz : v i = 0 := by
      unfold v
      split
      · have : i.val = b ∨ i.val = b + k := by omega
        rcases this with e | e <;> simp [e, he]
      · rfl
    simp [hz]

private lemma law_bounds (μ : Measure ℝ) [IsProbabilityMeasure μ] {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ᵐ x ∂μ, δ ≤ x) :
    0 < invSqrtEssSup μ ∧
    (∀ᵐ x ∂μ, 0 ≤ x ^ (-(1 / 2) : ℝ) ∧ x ^ (-(1 / 2) : ℝ) ≤ invSqrtEssSup μ) ∧
    invSqrtEssSup μ = (essInf (fun x : ℝ => x) μ) ^ (-(1 / 2) : ℝ) ∧
    ∀ ε : ℝ, 0 < ε → 0 < essSupLevelProb μ ε ∧ essSupLevelProb μ ε ≤ 1 := by
  let f (x : ℝ) := x ^ (-(1 / 2) : ℝ)
  let d := essInf (fun x : ℝ => x) μ
  have hc : IsCoboundedUnder (· ≥ ·) (ae μ) (fun x : ℝ => x) := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∃ᶠ x in ae μ, x ≤ (n : ℝ) := by
      by_contra! h
      obtain ⟨x, hx⟩ := (ae_all_iff.mpr h).exists
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact (hx n).not_ge hn.le
    exact IsCoboundedUnder.of_frequently_le hn
  have hd' : 0 < d := hd.trans_le (le_essInf_of_ae_le _ hs hc)
  have hm : ∀ᵐ x ∂μ, d ≤ x := ae_essInf_le ⟨δ, hs⟩
  have h₀ : ∀ᵐ x ∂μ, 0 ≤ f x := hs.mono fun x hx => Real.rpow_nonneg (hd.le.trans hx) _
  have h₁ : ∀ᵐ x ∂μ, f x ≤ f d :=
    hm.mono fun x hx => Real.rpow_le_rpow_of_nonpos hd' hx (by norm_num)
  have h₂ : ∀ᵐ x ∂μ, f x ≤ invSqrtEssSup μ := ae_le_essSup ⟨f d, h₁⟩
  have h₃ : IsCoboundedUnder (· ≤ ·) (ae μ) f :=
    isCoboundedUnder_le_of_eventually_le _ h₀
  have he : invSqrtEssSup μ = f d := by
    refine le_antisymm (essSup_le_of_ae_le _ h₁ h₃) (le_of_not_gt fun h => ?_)
    have ht : ContinuousAt f d := Real.continuousAt_rpow_const _ _ (Or.inl hd'.ne')
    obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (lt_mem_nhds h))
    obtain ⟨x, hx, hdx, hfx⟩ :=
      ((frequently_lt_of_liminf_lt hc (show d < d + a by linarith)).and_eventually
        (hm.and h₂)).exists
    have hdist : dist x d < a := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdx)]
      linarith
    exact (ha' hdist).not_ge hfx
  refine ⟨he.symm ▸ Real.rpow_pos_of_pos hd' _, h₀.and h₂, he, fun ε hε =>
    ⟨?_, measureReal_le_one⟩⟩
  apply lt_of_le_of_ne measureReal_nonneg
  intro hz
  have hz' : ∀ᵐ x ∂μ, ¬ invSqrtEssSup μ - ε ≤ f x := by
    rw [ae_iff]
    simpa only [not_not] using ((measureReal_eq_zero_iff (by finiteness)).mp hz.symm)
  exact (sub_lt_self _ hε).not_ge
    (essSup_le_of_ae_le _ (hz'.mono fun _ h => (lt_of_not_ge h).le) h₃)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {l : ℕ → Ω → ℝ}

private def block (l : ℕ → Ω → ℝ) (s : ℝ) (k m : ℕ) : Set Ω :=
  ⋂ j ∈ Ico (m * k) (m * k + k), {ω | s ≤ l j ω ^ (-(1 / 2) : ℝ)}

-- Disjoint intervals give independent block events. Their complements factor as well.
private lemma failures (hm : ∀ i, Measurable (l i)) (hl : ∀ i, HasLaw (l i) μ P)
    (hi : iIndepFun l P) (ε : ℝ) (k N : ℕ) :
    MeasurableSet (⋂ m ∈ range N, (block l (invSqrtEssSup μ - ε) k m)ᶜ) ∧
    P.real (⋂ m ∈ range N, (block l (invSqrtEssSup μ - ε) k m)ᶜ) =
      (1 - essSupLevelProb μ ε ^ k) ^ N := by
  let s := invSqrtEssSup μ - ε
  let D := {x : ℝ | s ≤ x ^ (-(1 / 2) : ℝ)}
  let A (j : ℕ) := l j ⁻¹' D
  let B := block l s k
  let I (m : ℕ) := Ico (m * k) (m * k + k)
  have hd : MeasurableSet D := measurableSet_le measurable_const (by fun_prop)
  have hb (m) : MeasurableSet (B m) :=
    MeasurableSet.biInter (I m).countable_toSet fun j _ => (hm j) hd
  have ha (t : Finset ℕ) : P (⋂ j ∈ t, A j) = ∏ j ∈ t, P (A j) :=
    hi.meas_biInter fun _ _ => ⟨D, hd, rfl⟩
  have hind : iIndepSet B P := by
    apply (iIndepSet_iff_meas_biInter hb).mpr
    intro t
    have dis : Set.PairwiseDisjoint (↑t) I := by
      have aux (i j : ℕ) (h : i < j) : Disjoint (I i) (I j) := by
        have hh := Nat.mul_le_mul_right k h
        rw [Nat.succ_mul] at hh
        exact Finset.disjoint_left.mpr fun a ha' hb' =>
          (mem_Ico.mp ha').2.not_ge (hh.trans (mem_Ico.mp hb').1)
      intro i _ j _ h
      exact h.lt_or_gt.elim (aux i j) fun h' => (aux j i h').symm
    have e : (⋂ m ∈ t, B m) = ⋂ j ∈ t.biUnion I, A j := by
      ext ω
      simp only [B, block, I, A, D, Set.mem_iInter, mem_biUnion, Set.mem_preimage,
        Set.mem_ofPred_eq]
      grind
    rw [e, ha, prod_biUnion dis]
    exact prod_congr rfl fun i _ => (ha (I i)).symm
  have hprob (m) : P.real (B m) = essSupLevelProb μ ε ^ k := by
    have eq (j) : P (A j) = μ D := by
      rw [← (hl j).map_eq, Measure.map_apply (hm j) hd]
    change (P (⋂ j ∈ I m, A j)).toReal = (μ D).toReal ^ k
    rw [ha]
    simp [eq, I]
  refine ⟨MeasurableSet.biInter (range N).countable_toSet fun i _ => (hb i).compl, ?_⟩
  have eq := (iIndepSet_iff B P).mp hind (range N) (f := fun i => (B i)ᶜ)
    fun i _ => (MeasurableSpace.measurableSet_generateFrom (by simp : B i ∈ ({B i} : Set _))).compl
  change (P (⋂ i ∈ range N, (B i)ᶜ)).toReal = _
  rw [eq, ENNReal.toReal_prod]
  change ∏ i ∈ range N, P.real (B i)ᶜ = _
  simp [probReal_compl_eq_one_sub (hb _), hprob]

private lemma block_ae (hm : ∀ i, Measurable (l i)) (hl : ∀ i, HasLaw (l i) μ P)
    (hi : iIndepFun l P) {ε : ℝ} (hp : 0 < essSupLevelProb μ ε ∧ essSupLevelProb μ ε ≤ 1)
    (k : ℕ) : ∀ᵐ ω ∂P, ∃ m, ω ∈ block l (invSqrtEssSup μ - ε) k m := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  have h₀ := pow_pos hp.1 k
  have h₁ := pow_le_one₀ hp.1.le hp.2 (n := k)
  refine le_antisymm (ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₁) (by linarith)) ?_)
    measureReal_nonneg
  filter_upwards with N
  rw [← (failures hm hl hi ε k N).2]
  refine measureReal_mono ?_
  intro ω hω
  exact Set.mem_iInter₂.mpr fun i _ hi' => hω ⟨i, hi'⟩

omit [MeasurableSpace Ω] in
private lemma spectral_estimate {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    {k n m : ℕ} (hk : 2 ≤ k) (hn : m * k + k ≤ n)
    {ω : Ω} (hw : ω ∈ block l (M - ε) k m) :
    2 * M - (2 + M * Real.pi ^ 2) * (ε + (k : ℝ) ^ (-2 : ℤ)) ≤
      ribosomePerronRoot (fun j => l j ω) n := by
  refine le_trans ?_ (root_lower _ hk hn (s := M - ε) fun j hj hj' =>
    Set.mem_iInter₂.mp hw j (mem_Ico.mpr ⟨hj, hj'⟩))
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi / k)
  rw [div_pow, div_eq_mul_inv (Real.pi ^ 2)] at hc
  rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num, _root_.zpow_neg, _root_.zpow_natCast]
  nlinarith [mul_le_mul_of_nonneg_left hc hM.le,
    mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi / k)) hε.le,
    show 0 ≤ M * Real.pi ^ 2 * ε by positivity, inv_nonneg.mpr (sq_nonneg (k : ℝ))]

private lemma error_limit {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun i => ε i + (k i : ℝ) ^ (-2 : ℤ)) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have ht := (h.inv_tendsto_atTop.pow 2)
  simpa [Function.comp_def, _root_.zpow_neg, inv_pow] using he.add ht

-- Once the root exceeds half its limit, the inverse square has a uniform error bound.
private lemma rate_estimate {r y D x : ℝ} (hr : 0 < r) (hd : 0 < D) (hx : 0 < x)
    (hsmall : D * x < r / 2) (hy : r - D * x ≤ y) (hu : y ≤ r) :
    r ^ (-2 : ℤ) ≤ y ^ (-2 : ℤ) ∧
    y ^ (-2 : ℤ) ≤ r ^ (-2 : ℤ) * (1 + 8 * D / r * x) := by
  have hp : 0 < y := by linarith
  have hs : r ^ 2 ≤ 4 * y ^ 2 := by nlinarith
  have hdif : r ^ 2 - y ^ 2 ≤ D * x * (2 * r) := by
    have := mul_le_mul (show r - y ≤ D * x by linarith)
      (show r + y ≤ 2 * r by linarith) (by linarith) (by positivity)
    nlinarith
  have hb : D * x * (2 * r) ≤ 8 * D / r * x * y ^ 2 := by
    field_simp
    nlinarith
  simp only [_root_.zpow_neg, _root_.zpow_ofNat]
  refine ⟨inv_anti₀ (by positivity) (by gcongr), ?_⟩
  rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma root_limit (hm : ∀ i, Measurable (l i)) (hl : ∀ i, HasLaw (l i) μ P)
    (hi : iIndepFun l P) (hM : 0 < invSqrtEssSup μ)
    (hp : ∀ ε : ℝ, 0 < ε → 0 < essSupLevelProb μ ε ∧ essSupLevelProb μ ε ≤ 1)
    (hu : ∀ᵐ ω ∂P, ∀ n, ribosomePerronRoot (fun j => l j ω) n ≤ 2 * invSqrtEssSup μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ribosomePerronRoot (fun i => l i ω) n) atTop
      (𝓝 (2 * invSqrtEssSup μ)) := by
  let M := invSqrtEssSup μ
  let ε (k : ℕ) := 1 / (k + 1 : ℝ)
  have he (k) : 0 < ε k := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun k : ℕ => 2 * M - (2 + M * Real.pi ^ 2) *
      (ε k + (k : ℝ) ^ (-2 : ℤ))) atTop (𝓝 (2 * M)) := by
    simpa using (error_limit tendsto_id ht).const_mul (2 + M * Real.pi ^ 2)
      |>.const_sub (2 * M)
  filter_upwards [hu, ae_all_iff.mpr fun k => block_ae hm hl hi (hp _ (he k)) k]
    with ω hω hb
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨k, hk, hak⟩ := ((eventually_ge_atTop 2).and
      (hlim.eventually (lt_mem_nhds ha))).exists
    obtain ⟨m, hw⟩ := hb k
    filter_upwards [eventually_ge_atTop (m * k + k)] with n hn
    exact hak.trans_le (spectral_estimate hM (he k) hk hn hw)
  · intro a ha
    exact Eventually.of_forall fun n => (hω n).trans_lt ha

private lemma event_bound (hm : ∀ i, Measurable (l i)) (hl : ∀ i, HasLaw (l i) μ P)
    (hi : iIndepFun l P) {ε : ℝ} (hp : 0 < essSupLevelProb μ ε ∧ essSupLevelProb μ ε ≤ 1)
    (k N : ℕ) {E : Set Ω}
    (h : ∀ᵐ ω ∂P, ∀ m < N, ω ∈ block l (invSqrtEssSup μ - ε) k m → ω ∈ E) :
    1 - Real.exp (-(N : ℝ) * essSupLevelProb μ ε ^ k) ≤ P.real E := by
  obtain ⟨hm', he⟩ := failures hm hl hi ε k N
  refine le_trans ?_ (show P.real (⋂ i ∈ range N, (block l (invSqrtEssSup μ - ε) k i)ᶜ)ᶜ ≤
      P.real E from ?_)
  · rw [probReal_compl_eq_one_sub hm', he, neg_mul, ← mul_neg, Real.exp_nat_mul]
    apply sub_le_sub_left
    apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp.1.le hp.2))
    linarith [Real.add_one_le_exp (-(essSupLevelProb μ ε ^ k))]
  · apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [h] with ω hω
    intro hw
    by_contra hn
    exact hw (Set.mem_iInter₂.mpr fun i hi' hwi => hn (hω i (mem_range.mp hi') hwi))

end Helpers

/-- **Universality of the production rate in long random ribosome flow models.**
The rates `lam i` are i.i.d. copies of a random variable with law `Xlaw`
supported on `[δ,∞)` for some `δ > 0`. Almost surely, the largest eigenvalue
`λₘₐₓ(Tₙ)` tends to `2‖X⁻¹ᐟ²‖∞` and the production rate `Rₙ` tends to
`(2‖X⁻¹ᐟ²‖∞)⁻²` as `n → ∞`, so the limit sees the rate distribution only
through `‖X⁻¹ᐟ²‖∞`, which equals `(essInf X)⁻¹ᐟ²`. Moreover `a(ε) ∈ (0,1]`
for every `ε > 0`. Finally, as in Theorem 2, for strictly increasing sequences of
positive integers `(nᵢ)` and `(kᵢ)` with `kᵢ < nᵢ` and a decreasing sequence
`εᵢ > 0` tending to `0`, there is `C > 0` such that for all sufficiently large `i`
both sides of `(2‖X⁻¹ᐟ²‖∞)⁻² ≤ R_{nᵢ} ≤ (2‖X⁻¹ᐟ²‖∞)⁻²(1 + C(εᵢ + kᵢ⁻²))` hold with
probability at least `1 - exp(-⌊(nᵢ-1)/kᵢ⌋·a(εᵢ)^{kᵢ})`.

The measurability of each `lam i` and `0 < kᵢ` are supplied hypotheses: the page
calls each rate a random variable and the bound needs `kᵢ ≥ 1`. The source's
`O(εᵢ + kᵢ⁻²)` is rendered as the existential constant `C` for the given
sequences, eventually in `i`.

Source: M. Margaliot, W. Huleihel, T. Tuller, "Variability in mRNA translation:
a random matrix theory approach", Scientific Reports 11 (2021), 5300,
"The ribosome flow model" (Eqs. 1-5), "Main results" (Theorems 1-2, Eqs. 6-8)
and proofs (Propositions 1-2), https://doi.org/10.1038/s41598-021-84738-0. -/
public theorem ribosome_flow_universality
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Xlaw : Measure ℝ) [IsProbabilityMeasure Xlaw]
    (δ : ℝ) (hδ : 0 < δ)
    (hsupp : ∀ᵐ x ∂Xlaw, δ ≤ x)
    (lam : ℕ → Ω → ℝ)
    (hmeas : ∀ i, Measurable (lam i))
    (hlaw : ∀ i, HasLaw (lam i) Xlaw P)
    (hind : iIndepFun lam P) :
    (∀ᵐ ω ∂P, Tendsto (fun n => ribosomePerronRoot (fun i => lam i ω) n) atTop
      (𝓝 (2 * invSqrtEssSup Xlaw))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ribosomeProductionRate (fun i => lam i ω) n) atTop
      (𝓝 ((2 * invSqrtEssSup Xlaw) ^ (-2 : ℤ)))) ∧
    (invSqrtEssSup Xlaw = (essInf (fun x : ℝ => x) Xlaw) ^ (-(1 / 2) : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → 0 < essSupLevelProb Xlaw ε ∧ essSupLevelProb Xlaw ε ≤ 1) ∧
    ∀ (ns ks : ℕ → ℕ) (εs : ℕ → ℝ), StrictMono ns → StrictMono ks →
      (∀ i, 0 < ks i) → (∀ i, ks i < ns i) → Antitone εs → (∀ i, 0 < εs i) →
      Tendsto εs atTop (𝓝 0) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
        1 - Real.exp (-(((ns i - 1) / ks i : ℕ) : ℝ) * essSupLevelProb Xlaw (εs i) ^ ks i) ≤
          P.real {ω | (2 * invSqrtEssSup Xlaw) ^ (-2 : ℤ) ≤
            ribosomeProductionRate (fun j => lam j ω) (ns i) ∧
            ribosomeProductionRate (fun j => lam j ω) (ns i) ≤
            (2 * invSqrtEssSup Xlaw) ^ (-2 : ℤ) *
              (1 + C * (εs i + (ks i : ℝ) ^ (-2 : ℤ)))}
    := by
  obtain ⟨hM, hb, he, hp⟩ := law_bounds Xlaw hδ hsupp
  have hu : ∀ᵐ ω ∂P, ∀ n, ribosomePerronRoot (fun j => lam j ω) n ≤
      2 * invSqrtEssSup Xlaw := by
    have ha (i) : ∀ᵐ ω ∂P, 0 ≤ lam i ω ^ (-(1 / 2) : ℝ) ∧
        lam i ω ^ (-(1 / 2) : ℝ) ≤ invSqrtEssSup Xlaw := by
      refine ae_of_ae_map (p := fun x : ℝ => 0 ≤ x ^ (-(1 / 2) : ℝ) ∧
        x ^ (-(1 / 2) : ℝ) ≤ invSqrtEssSup Xlaw) (hmeas i).aemeasurable ?_
      rw [(hlaw i).map_eq]
      exact hb
    filter_upwards [ae_all_iff.mpr ha] with ω hω
    exact fun n => root_upper _ n hM hω
  have ht := root_limit hmeas hlaw hind hM hp hu
  refine ⟨ht, ?_, he, hp, ?_⟩
  · filter_upwards [ht] with ω hw
    exact hw.zpow₀ _ (Or.inl (by positivity))
  intro ns ks εs _ hk _ _ _ hε htε
  let r := 2 * invSqrtEssSup Xlaw
  let D := 2 + invSqrtEssSup Xlaw * Real.pi ^ 2
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < D := by unfold D; positivity
  refine ⟨8 * D / r, by positivity, ?_⟩
  have hlim := (error_limit hk.tendsto_atTop htε).const_mul D
  rw [mul_zero] at hlim
  filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop 2),
    hlim.eventually (gt_mem_nhds (half_pos hr))] with i hki hsmall
  apply event_bound hmeas hlaw hind (hp _ (hε i)) (ks i) ((ns i - 1) / ks i)
  filter_upwards [hu] with ω hω
  intro m hm hw
  have hn : m * ks i + ks i ≤ ns i := by
    rw [← Nat.succ_mul]
    exact ((Nat.le_div_iff_mul_le (by omega : 0 < ks i)).mp hm).trans (Nat.sub_le _ _)
  exact rate_estimate hr hd (add_pos_of_pos_of_nonneg (hε i) (by positivity)) hsmall
    (spectral_estimate hM (hε i) hki hn hw) (hω _)

end WantedExt.Biology.RibosomeFlowUniversalityWanted
