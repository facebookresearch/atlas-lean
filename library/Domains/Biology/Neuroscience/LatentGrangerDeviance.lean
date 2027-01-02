/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.LatentGrangerDevianceDefs
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# De-biased deviance for a block of latent VAR coefficients

The null and local-alternative laws are central and noncentral chi-square, respectively,
under local quadratic expansions, score normality and tightness of both fitted parameters.
-/

namespace WantedExt.Biology.LatentGrangerDevianceWanted

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal Topology BigOperators

private lemma parameter_counts (s : Specification) :
    Fintype.card (Link s) = degrees s ∧
    Fintype.card (Coefficient s) = fullVARCount s ∧
    Fintype.card (FreeCoefficient s) = reducedVARCount s ∧
    fullVARCount s - reducedVARCount s = degrees s := by
  let block : Link s ≃ {a : Coefficient s // a.2.1.1 = s.target ∧ a.2.2.1 = s.source} :=
    { toFun := fun a => ⟨(a.1, (s.target, a.2.1), (s.source, a.2.2)), rfl, rfl⟩
      invFun := fun a => (a.val.1, a.val.2.1.2, a.val.2.2.2)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨k, i, j⟩, hi, hj⟩
        apply Subtype.ext
        simp [← hi, ← hj] }
  have hl : Fintype.card (Link s) = degrees s := by simp [Link, degrees, sq]
  have hc : Fintype.card (Coefficient s) = fullVARCount s := by
    simp [Coefficient, fullVARCount, Source, sq, mul_comm]
  have hp := Fintype.card_subtype_compl (fun a : Coefficient s =>
    a.2.1.1 = s.target ∧ a.2.2.1 = s.source)
  have hle : Fintype.card (Link s) ≤ Fintype.card (Coefficient s) :=
    Fintype.card_le_of_injective (fun a => (block a).val)
      (Subtype.val_injective.comp block.injective)
  rw [← Fintype.card_congr block, hl, hc] at hp
  rw [hl, hc] at hle
  exact ⟨hl, hc, hp, by unfold reducedVARCount; omega⟩

private noncomputable def wilks (s : Specification) (I : Matrix (Index s) (Index s) ℝ)
    (v : Parameter s) : ℝ := by
  classical
  exact v ⬝ᵥ I⁻¹ *ᵥ v - (v ∘ Sum.inl) ⬝ᵥ (I.submatrix Sum.inl Sum.inl)⁻¹ *ᵥ (v ∘ Sum.inl)

open scoped MatrixOrder RealInnerProductSpace

-- Block Gaussian law and the Schur complement.
private lemma gram_factor {ι : Type} [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) : ∃ W, A = W * Wᵀ := by
  classical
  let W := CFC.sqrt A
  have hw : W.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  exact ⟨W, by rw [← conjTranspose_eq_transpose_of_trivial, hw.eq];
               exact (CFC.sqrt_mul_sqrt_self A hA.nonneg).symm⟩

private lemma gram_unit {ι : Type} [Fintype ι] [DecidableEq ι]
    {A W : Matrix ι ι ℝ} (hA : A.PosDef) (he : A = W * Wᵀ) : IsUnit W.det := by
  have hh := hA.det_pos.ne'
  rw [he, det_mul, det_transpose] at hh
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hh)

private lemma block_factor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ)
    (hA : A.PosDef) (h : (fromBlocks A B Bᵀ D).PosDef) :
    ∃ (P : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (H : Matrix κ κ ℝ),
      A = P * Pᵀ ∧ D - Bᵀ * A⁻¹ * B = H * Hᵀ ∧
      fromBlocks A B Bᵀ D = fromBlocks P 0 C H * (fromBlocks P 0 C H)ᵀ := by
  let := hA.isUnit.invertible
  have hS := PosDef.fromBlocks₁₁ B D hA
  rw [conjTranspose_eq_transpose_of_trivial] at hS
  obtain ⟨P, hp⟩ := gram_factor A hA.posSemidef
  obtain ⟨H, he⟩ := gram_factor _ (hS.mp h.posSemidef)
  have hu := gram_unit hA hp
  let C := Bᵀ * (Pᵀ)⁻¹
  have hc : Cᵀ = P⁻¹ * B := by simp [C, transpose_nonsing_inv]
  have hpc : P * Cᵀ = B := by rw [hc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  have hcp : C * Pᵀ = Bᵀ := by rw [← hpc, transpose_mul, transpose_transpose]
  have hcc : C * Cᵀ = Bᵀ * A⁻¹ * B := by
    rw [hc, hp, Matrix.mul_inv_rev]
    simp only [C, Matrix.mul_assoc]
  refine ⟨P, C, H, hp, he, ?_⟩
  rw [fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, hpc, hcp,
    hcc, ← he, add_sub_cancel, ← hp]

private lemma gram_quad {ι : Type} [Fintype ι] [DecidableEq ι]
    {A W : Matrix ι ι ℝ} (hA : A.PosDef) (he : A = W * Wᵀ) (v : ι → ℝ) :
    W *ᵥ v ⬝ᵥ A⁻¹ *ᵥ W *ᵥ v = v ⬝ᵥ v := by
  have hu := gram_unit hA he
  have hut : IsUnit Wᵀ.det := by rwa [det_transpose]
  have hi : Wᵀ * A⁻¹ * W = 1 := by
    rw [he, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hut,
      Matrix.one_mul, nonsing_inv_mul _ hu]
  conv_lhs => lhs; rw [← vecMul_transpose]
  rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hi, one_mulVec]

private lemma normals_orthogonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ * Q = 1) :
    (standardNormals ι).map Q.mulVec = standardNormals ι := by
  let E := EuclideanSpace ℝ ι
  let e : E →ₗᵢ[ℝ] E :=
    { Q.toEuclideanLin with
      norm_map' := by
        intro v
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖WithLp.toLp 2 (Q *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [sq]
        change Q *ᵥ v.ofLp ⬝ᵥ Q *ᵥ v.ofLp = v.ofLp ⬝ᵥ v.ofLp
        conv_lhs => lhs; rw [← vecMul_transpose]
        rw [← dotProduct_mulVec, mulVec_mulVec, hQ, one_mulVec] }
  let u := e.toLinearIsometryEquiv rfl
  have hm : (standardNormals ι).map (WithLp.toLp 2) = stdGaussian E := map_pi_eq_stdGaussian
  have hf : Q.mulVec = WithLp.ofLp ∘ (u ∘ WithLp.toLp 2) := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), hm, stdGaussian_map, ← hm,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

private lemma shifted_norm_law {ι : Type} [Fintype ι] {d : ℕ} (hd : 0 < d)
    (hc : Fintype.card ι = d) (m : ι → ℝ) :
    (standardNormals ι).map (fun v => (v + m) ⬝ᵥ (v + m)) = noncentralChiSquare d (m ⬝ᵥ m) := by
  let v := WithLp.toLp 2 m
  let w : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i => if i.val = 0 then Real.sqrt (m ⬝ᵥ m) else 0)
  let g := (EuclideanSpace.basisFun ι ℝ).equiv (EuclideanSpace.basisFun (Fin d) ℝ)
    (Fintype.equivFinOfCardEq hc)
  have he : ‖g v‖ = ‖w‖ := by
    rw [g.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have h0 : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have heq (i : Fin d) : i.val = 0 ↔ i = ⟨0, hd⟩ := ⟨fun h => Fin.ext h, by rintro rfl; rfl⟩
    simp only [v, w, heq, ite_pow, zero_pow (by decide : 2 ≠ 0), Real.sq_sqrt h0]
    simp [dotProduct, sq]
  let u := g.trans (ℝ ∙ (g v - w))ᗮ.reflection
  have hu : u v = w := Submodule.reflection_sub he
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖x + w‖ ^ 2
  have hleft : (fun z => (z + m) ⬝ᵥ (z + m)) = f ∘ (u ∘ WithLp.toLp 2) := by
    funext z
    change _ = ‖u (WithLp.toLp 2 z) + w‖ ^ 2
    rw [← hu, ← map_add, u.norm_map, EuclideanSpace.real_norm_sq_eq]
    simp [v, dotProduct, sq]
  have hright : noncentralChiSquare d (m ⬝ᵥ m) =
      (standardNormals (Fin d)).map (f ∘ WithLp.toLp 2) := by
    unfold noncentralChiSquare
    congr 1
    funext z
    simp [f, EuclideanSpace.real_norm_sq_eq, w]
  rw [hleft, hright, ← Measure.map_map (by unfold f; fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by unfold f; fun_prop)
      (by fun_prop), standardNormals, standardNormals, map_pi_eq_stdGaussian,
    map_pi_eq_stdGaussian, stdGaussian_map]

private lemma gaussian_wilks (s : Specification) (hd : 0 < degrees s)
    (I L : Matrix (Index s) (Index s) ℝ) (hI : I.PosDef) (hfactor : I = L * L.transpose)
    (δ : Link s → ℝ) :
    0 ≤ noncentrality s I δ ∧ (standardNormals (Index s)).map
      (fun z => wilks s I (L.mulVec z + I.mulVec (Sum.elim 0 δ))) =
      noncentralChiSquare (degrees s) (noncentrality s I δ) := by
  classical
  let A := I.submatrix Sum.inl Sum.inl
  let B := I.submatrix Sum.inl Sum.inr
  let D := I.submatrix Sum.inr Sum.inr
  have hA : A.PosDef := hI.submatrix Sum.inl_injective
  have ht : I.submatrix Sum.inr Sum.inl = Bᵀ := by
    have hi : Iᵀ = I := by rw [← conjTranspose_eq_transpose_of_trivial, hI.isHermitian.eq]
    exact congrArg (fun M : Matrix (Index s) (Index s) ℝ => M.submatrix Sum.inr Sum.inl) hi.symm
  have hb : fromBlocks A B Bᵀ D = I := by rw [← ht]; exact fromBlocks_toBlocks I
  obtain ⟨P, C, H, hp, he, hw⟩ := block_factor A B D hA (hb.symm ▸ hI)
  let W := fromBlocks P 0 C H
  have hW : I = W * Wᵀ := hb.symm.trans hw
  have hu := gram_unit hI hW
  let m := Hᵀ *ᵥ δ
  have hm : noncentrality s I δ = m ⬝ᵥ m := by
    unfold noncentrality efficientInformation
    rw [ht, show D - Bᵀ * A⁻¹ * B = H * Hᵀ from he, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
  rw [hm]
  refine ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg (m i), ?_⟩
  let Q := W⁻¹ * L
  have hQ : Qᵀ * Q = 1 := by
    apply mul_eq_one_comm.mp
    have hw' : IsUnit Wᵀ.det := by rwa [det_transpose]
    unfold Q
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, ← hfactor, hW,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.one_mul,
      transpose_nonsing_inv, mul_nonsing_inv _ hw']
  have hl : L = W * Q := by simp only [Q, ← Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.one_mul]
  let proj := fun z : Parameter s => z ∘ Sum.inr
  have hproj : (standardNormals (Index s)).map proj = standardNormals (Link s) := by
    have hpres := measurePreserving_sumPiEquivProdPi
      (fun _ : Nuisance s ⊕ Link s => gaussianReal 0 1)
    exact (measurePreserving_snd.comp hpres).map_eq
  have hq (z : Parameter s) : wilks s I (W *ᵥ z) = proj z ⬝ᵥ proj z := by
    have hP : (W *ᵥ z) ∘ Sum.inl = P *ᵥ (z ∘ Sum.inl) := by
      ext i
      simp [W, fromBlocks_mulVec, Function.comp_def]
    unfold wilks
    rw [gram_quad hI hW, hP, gram_quad hA hp]
    simp [proj, dotProduct, Fintype.sum_sum_type, Function.comp_def]
  have hshift : proj (Wᵀ *ᵥ Sum.elim 0 δ) = m := by
    ext i
    simp [W, proj, fromBlocks_transpose, fromBlocks_mulVec, m, Function.comp_def]
  let f := fun z : Link s → ℝ => (z + m) ⬝ᵥ (z + m)
  have hid : (fun z => wilks s I (L.mulVec z + I.mulVec (Sum.elim 0 δ))) =
      f ∘ (proj ∘ Q.mulVec) := by
    funext z
    have hIv : I *ᵥ Sum.elim 0 δ = W *ᵥ Wᵀ *ᵥ Sum.elim 0 δ := by rw [mulVec_mulVec, ← hW]
    rw [hl, hIv, ← mulVec_mulVec, ← mulVec_add, hq]
    change (proj (Q *ᵥ z) + proj (Wᵀ *ᵥ Sum.elim 0 δ)) ⬝ᵥ
      (proj (Q *ᵥ z) + proj (Wᵀ *ᵥ Sum.elim 0 δ)) = _
    rw [hshift]; rfl
  have hmf : Measurable f := by unfold f dotProduct; fun_prop
  have hmp : Measurable proj := by simp only [proj, Function.comp_def]; fun_prop
  have hmq : Measurable Q.mulVec := by unfold mulVec dotProduct; fun_prop
  rw [hid, ← Measure.map_map hmf (hmp.comp hmq), ← Measure.map_map hmp hmq,
    normals_orthogonal _ hQ, hproj]
  exact shifted_norm_law hd (parameter_counts s).1 m


-- Weak convergence and localisation for a sequence of sample laws.
private lemma varying_slutsky {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} [∀ t, IsProbabilityMeasure (μ t)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hx : TendstoInDistribution X atTop Z μ ν)
    (hy : ∀ t, AEMeasurable (Y t) (μ t))
    (he : ∀ r : ℝ, 0 < r → Tendsto (fun t => μ t {ω | r < dist (X t ω) (Y t ω)}) atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μ ν := by
  refine ⟨hy, hx.aemeasurable_limit, tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_⟩
  change limsup (fun t => (μ t).map (Y t) F) atTop ≤ ν.map Z F
  have hc := tendsto_measure_cthickening_of_isClosed (μ := ν.map Z)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  let G := Metric.cthickening r F
  have hg : IsClosed G := Metric.isClosed_cthickening
  have hs : limsup (fun t => (μ t).map (X t) G) atTop ≤ ν.map Z G :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hx.tendsto hg
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have hv := eventually_lt_of_limsup_lt (hs.trans_lt ha)
  have hu := (tendsto_const_nhds (x := a) |>.add (he r hr)).eventually_lt_const
    (show a + 0 < b by simpa)
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hv, hu] with t ht hu'
  refine le_trans ?_ (le_trans (add_le_add_left ht.le _) hu'.le)
  rw [Measure.map_apply_of_aemeasurable (hy t) hF.measurableSet,
    Measure.map_apply_of_aemeasurable (hx.forall_aemeasurable t) hg.measurableSet]
  apply le_trans (measure_mono _) (measure_union_le _ _)
  intro ω hω
  exact or_iff_not_imp_right.mpr fun h => Metric.mem_cthickening_of_dist_le _ _ _ _ hω (not_lt.mp h)

private lemma tight_of_distribution {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ : ℕ → Measure Ω} [∀ t, IsProbabilityMeasure (μ t)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {X : ℕ → Ω → E} {Z : Ω' → E}
    (hx : TendstoInDistribution X atTop Z μ ν) :
    IsTightMeasureSet (Set.range fun t => (μ t).map (X t)) := by
  have ht := isTightMeasureSet_of_isCompact_closure
    (hx.tendsto.isCompact_insert_range.closure_of_subset (Set.subset_insert _ _))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  obtain ⟨K, hk, h⟩ := ht ε hε
  refine ⟨K, hk, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact h _ ⟨_, Set.mem_range_self t, rfl⟩

private lemma localize {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure Ω} {X : ℕ → Ω → E}
    (hx : ∀ t, AEMeasurable (X t) (μ t))
    (ht : IsTightMeasureSet (Set.range fun t => (μ t).map (X t))) (F : ℕ → Set Ω)
    (h : ∀ c : ℝ, 0 < c → Tendsto (fun t => μ t ({ω | ‖X t ω‖ ≤ c} ∩ F t)) atTop (𝓝 0)) :
    Tendsto (fun t => μ t (F t)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hε' := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, hk⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht _ hε'
  obtain ⟨b, hb⟩ := hK.isBounded.exists_norm_le
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h (max b 1) (by positivity)) _ hε'] with t ht'
  have hh := hk _ (Set.mem_range_self t)
  rw [Measure.map_apply_of_aemeasurable (hx t) hK.measurableSet.compl] at hh
  refine le_trans ?_ ((add_le_add hh ht').trans_eq (ENNReal.add_halves _))
  apply le_trans (measure_mono _) (measure_union_le _ _)
  intro ω hω
  by_cases hω' : X t ω ∈ K
  · exact Or.inr ⟨(hb _ hω').trans (le_max_left _ _), hω⟩
  · exact Or.inl hω'


-- Uniform control of the Newton correction on bounded sets.
section Newton
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma inv_scalar (H : Matrix ι ι ℝ) (t : ℝ) (ht : t ≠ 0) :
    (t • H)⁻¹ = t⁻¹ • H⁻¹ := by
  by_cases h : IsUnit H.det
  · let := (isUnit_iff_ne_zero.mpr ht).invertible
    rw [Matrix.inv_smul _ _ h, invOf_eq_inv]
  · have hh : ¬IsUnit (t • H).det := by
      simp only [isUnit_iff_ne_zero, not_not] at h ⊢
      rw [det_smul, h, mul_zero]
    rw [nonsing_inv_apply_not_isUnit _ hh, nonsing_inv_apply_not_isUnit _ h, smul_zero]

private lemma scale_bias (H : Matrix ι ι ℝ) (v : ι → ℝ) {T : ℕ} (hT : 0 < T) :
    ((Real.sqrt T)⁻¹ • v) ⬝ᵥ ((T : ℝ)⁻¹ • H)⁻¹ *ᵥ ((Real.sqrt T)⁻¹ • v) =
      v ⬝ᵥ H⁻¹ *ᵥ v := by
  have h : 0 < Real.sqrt T := by positivity
  rw [inv_scalar _ _ (by positivity), inv_inv, smul_mulVec, mulVec_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

private lemma complete_square (I : Matrix ι ι ℝ) (hi : I.PosDef) (v x : ι → ℝ) :
    2 * (v ⬝ᵥ x - x ⬝ᵥ I *ᵥ x / 2) - (v - I *ᵥ x) ⬝ᵥ (-I)⁻¹ *ᵥ (v - I *ᵥ x) -
      v ⬝ᵥ I⁻¹ *ᵥ v = 0 := by
  have hu : IsUnit I.det := isUnit_iff_ne_zero.mpr hi.det_pos.ne'
  have ht : Iᵀ = I := by rw [← conjTranspose_eq_transpose_of_trivial, hi.isHermitian.eq]
  have hn : (-I)⁻¹ = -I⁻¹ := by simpa using inv_scalar I (-1) (by norm_num)
  have hcross : I *ᵥ x ⬝ᵥ I⁻¹ *ᵥ v = v ⬝ᵥ x := by
    rw [← vecMul_transpose, ht, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ hu, one_mulVec, dotProduct_comm]
  rw [hn, neg_mulVec, dotProduct_neg, mulVec_sub, mulVec_mulVec,
    nonsing_inv_mul _ hu, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hcross, dotProduct_comm (I *ᵥ x) x]
  ring

private lemma uniform_zero {X E : Type} [NormedAddCommGroup X] [ProperSpace X]
    [NormedAddCommGroup E] (f : X × E → ℝ)
    (hf : ∀ x : X, ContinuousAt f (x, 0) ∧ f (x, 0) = 0)
    (c ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x e, ‖x‖ ≤ c → ‖e‖ ≤ η → |f (x, e)| < ε := by
  let K := Metric.closedBall (0 : X) c
  have hsub : K ×ˢ ({0} : Set E) ⊆ interior {z | |f z| < ε} := by
    rintro ⟨x, e⟩ ⟨_, he⟩
    obtain rfl : e = 0 := he
    obtain ⟨hc, hz⟩ := hf x
    exact mem_interior_iff_mem_nhds.mpr (hc.abs.eventually (gt_mem_nhds (by simpa [hz] using hε)))
  obtain ⟨u, w, _, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_closedBall _ c)
    isCompact_singleton isOpen_interior hsub
  obtain ⟨r, hr, hrw⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hw0 rfl))
  refine ⟨r / 2, by positivity, fun x e hx he => ?_⟩
  have hew : e ∈ w := hrw (by simpa using he.trans_lt (half_lt_self hr))
  have hxk : x ∈ K := by simpa [K] using hx
  exact interior_subset (huw ⟨hu hxk, hew⟩)

private lemma continuous_quad {X : Type} [TopologicalSpace X] {x : X}
    {G : X → ι → ℝ} {M : X → Matrix ι ι ℝ} (hg : Continuous G) (hm : Continuous M)
    (hdet : (M x).det ≠ 0) : ContinuousAt (fun y => G y ⬝ᵥ (M y)⁻¹ *ᵥ G y) x := by
  have hmi : ContinuousAt (fun y => (M y)⁻¹) x := by
    refine (continuousAt_matrix_inv (M x) ?_).comp hm.continuousAt
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by funext t; exact Ring.inverse_eq_inv t]
    exact continuousAt_inv₀ hdet
  have hp : Continuous (fun y : (ι → ℝ) × Matrix ι ι ℝ => y.1 ⬝ᵥ y.2 *ᵥ y.1) :=
    continuous_fst.dotProduct (continuous_snd.matrix_mulVec continuous_fst)
  exact hp.continuousAt.comp (f := fun y => (G y, (M y)⁻¹)) (hg.continuousAt.prodMk_nhds hmi)

private abbrev PairVec (ι : Type) := (ι → ℝ) × (ι → ℝ)
private abbrev Errors (ι : Type) := (ι → ℝ) × (ι → ι → ℝ)

private lemma uniform_newton (I : Matrix ι ι ℝ) (hi : I.PosDef) (c ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (v x g : ι → ℝ) (H : Matrix ι ι ℝ),
      ‖v‖ ≤ c → ‖x‖ ≤ c → ‖g - v + I *ᵥ x‖ ≤ η → ‖fun a b => H a b + I a b‖ ≤ η →
      |2 * (v ⬝ᵥ x - x ⬝ᵥ I *ᵥ x / 2) - g ⬝ᵥ H⁻¹ *ᵥ g - v ⬝ᵥ I⁻¹ *ᵥ v| < ε := by
  let G : PairVec ι × Errors ι → ι → ℝ := fun z => z.2.1 + z.1.1 - I *ᵥ z.1.2
  let M : PairVec ι × Errors ι → Matrix ι ι ℝ := fun z => Matrix.of z.2.2 - I
  let f : PairVec ι × Errors ι → ℝ := fun z =>
    2 * (z.1.1 ⬝ᵥ z.1.2 - z.1.2 ⬝ᵥ I *ᵥ z.1.2 / 2) - G z ⬝ᵥ (M z)⁻¹ *ᵥ G z -
      z.1.1 ⬝ᵥ I⁻¹ *ᵥ z.1.1
  have hG : Continuous G :=
    (continuous_snd.fst.add continuous_fst.fst).sub
      (continuous_const.matrix_mulVec continuous_fst.snd)
  have hM : Continuous M := by
    have hh : Continuous (fun z : PairVec ι × Errors ι => Matrix.of z.2.2) := continuous_snd.snd
    exact hh.sub continuous_const
  have hf : ∀ p, ContinuousAt f (p, 0) ∧ f (p, 0) = 0 := by
    rintro ⟨v, x⟩
    let z : PairVec ι × Errors ι := ((v, x), 0)
    have hm : M z = -I := zero_sub _
    have hdet : (M z).det ≠ 0 := by
      rw [hm, det_neg]; exact mul_ne_zero (by norm_num) hi.det_pos.ne'
    constructor
    · have h1 : Continuous (fun y : PairVec ι × Errors ι =>
          2 * (y.1.1 ⬝ᵥ y.1.2 - y.1.2 ⬝ᵥ I *ᵥ y.1.2 / 2)) := by fun_prop
      have h2 : Continuous (fun y : PairVec ι × Errors ι => y.1.1 ⬝ᵥ I⁻¹ *ᵥ y.1.1) := by fun_prop
      exact (h1.continuousAt.sub (continuous_quad hG hM hdet)).sub h2.continuousAt
    · change f z = 0
      unfold f
      rw [hm]
      simpa [G, z] using complete_square I hi v x
  obtain ⟨η, hη, h⟩ := uniform_zero f hf c ε hε
  refine ⟨η, hη, fun v x g H hv hx hg hh => ?_⟩
  let e : Errors ι := (g - v + I *ᵥ x, fun a b => H a b + I a b)
  have hh' := h (v, x) e (max_le hv hx) (max_le hg hh)
  have h1 : G ((v, x), e) = g := by unfold G e; dsimp; abel
  have h2 : M ((v, x), e) = H := by ext i j; simp [M, e]
  unfold f at hh'
  rw [h1, h2] at hh'
  exact hh'

end Newton

-- Restriction to the nuisance coordinates inside the smooth parameter set.
private noncomputable def embedding (s : Specification) : (Nuisance s → ℝ) →L[ℝ] Parameter s :=
  ContinuousLinearMap.pi fun a => Sum.elim (fun i => ContinuousLinearMap.proj i) (fun _ => 0) a

private lemma embedding_apply (s : Specification) (x : Nuisance s → ℝ) :
    embedding s x = reducedParameter s x := by
  ext (a | a) <;> rfl

open scoped Classical in
private lemma embedding_single (s : Specification) (a : Nuisance s) :
    embedding s (Pi.single a 1) = Pi.single (Sum.inl a : Index s) 1 := by
  rw [embedding_apply]
  ext (i | i) <;> simp [reducedParameter, Pi.single_apply]

private lemma restrict_score (s : Specification) (ℓ : Parameter s → ℝ) (x : Nuisance s → ℝ)
    (h : DifferentiableAt ℝ ℓ (embedding s x)) :
    likelihoodScore (ℓ ∘ embedding s) x = likelihoodScore ℓ (embedding s x) ∘ Sum.inl := by
  ext i
  simp only [likelihoodScore, (h.hasFDerivAt.comp x (embedding s).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, embedding_single, Function.comp_apply]
  congr 1
  ext k
  simp [Pi.single_apply]

private lemma restrict_hessian (s : Specification) (ℓ : Parameter s → ℝ) (x : Nuisance s → ℝ)
    (h : ContDiffAt ℝ 2 ℓ (embedding s x)) :
    likelihoodHessian (ℓ ∘ embedding s) x =
      (likelihoodHessian ℓ (embedding s x)).submatrix Sum.inl Sum.inl := by
  ext i j
  have he : (fun y => likelihoodScore (ℓ ∘ embedding s) y i) =ᶠ[𝓝 x]
      (fun y => likelihoodScore ℓ y (Sum.inl i)) ∘ embedding s := by
    have hd := h.eventually (by norm_num)
    filter_upwards [(embedding s).continuous.continuousAt.eventually hd] with y hy
    exact congrFun (restrict_score s ℓ y (hy.differentiableAt (by norm_num))) i
  have hh : DifferentiableAt ℝ (fun y => likelihoodScore ℓ y (Sum.inl i)) (embedding s x) :=
    ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  simp only [likelihoodHessian, submatrix_apply, he.fderiv_eq,
    (hh.hasFDerivAt.comp x (embedding s).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, embedding_single]
  congr 1
  ext k
  simp [Pi.single_apply]

private lemma project_mul (s : Specification) (I : Matrix (Index s) (Index s) ℝ)
    (y : Nuisance s → ℝ) :
    (I *ᵥ embedding s y) ∘ Sum.inl = I.submatrix Sum.inl Sum.inl *ᵥ y := by
  ext i
  simp [embedding_apply, reducedParameter, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma project_dot (s : Specification) (v : Parameter s) (y : Nuisance s → ℝ) :
    v ⬝ᵥ embedding s y = (v ∘ Sum.inl) ⬝ᵥ y := by
  simp [embedding_apply, reducedParameter, dotProduct, Fintype.sum_sum_type]

open scoped Classical in
private lemma restricted_newton (s : Specification) (I : Matrix (Index s) (Index s) ℝ)
    (hi : I.PosDef) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (T : ℕ) (ℓ : Parameter s → ℝ) (v : Parameter s)
      (θ₀ y : Nuisance s → ℝ),
      let x := Real.sqrt T • (embedding s y - embedding s θ₀)
      let J := I.submatrix Sum.inl Sum.inl
      0 < T → ContDiffAt ℝ 2 ℓ (embedding s y) → ‖v‖ ≤ c → ‖x‖ ≤ c →
      ‖(Real.sqrt T)⁻¹ • likelihoodScore ℓ (embedding s y) - v + I *ᵥ x‖ ≤ η →
      ‖fun a b => (T : ℝ)⁻¹ * likelihoodHessian ℓ (embedding s y) a b + I a b‖ ≤ η →
      |2 * (v ⬝ᵥ x - x ⬝ᵥ I *ᵥ x / 2) + regularizationBias (ℓ ∘ embedding s) y -
        (v ∘ Sum.inl) ⬝ᵥ J⁻¹ *ᵥ (v ∘ Sum.inl)| < ε := by
  classical
  obtain ⟨η, hη, hu⟩ := uniform_newton _ (hi.submatrix (Sum.inl_injective (β := Link s))) c ε hε
  refine ⟨η, hη, ?_⟩
  intro T ℓ v θ₀ y x J ht hℓ hv hx hg hh
  let q := Real.sqrt T • (y - θ₀)
  have he : x = embedding s q := by simp only [x, q, map_smul, map_sub]
  have hpr : x ∘ Sum.inl = q := by rw [he, embedding_apply]; rfl
  have hp : (I *ᵥ x) ∘ Sum.inl = J *ᵥ q := by rw [he, project_mul]
  let g := (Real.sqrt T)⁻¹ • likelihoodScore ℓ (embedding s y)
  let H := (T : ℝ)⁻¹ • likelihoodHessian ℓ (embedding s y)
  have hq : ‖q‖ ≤ c := by
    rw [← hpr]
    exact (pi_norm_le_iff_of_nonneg hc.le).mpr fun a => (norm_le_pi_norm _ (Sum.inl a)).trans hx
  have hgg : ‖g ∘ Sum.inl - v ∘ Sum.inl + J *ᵥ q‖ ≤ η := by
    rw [← hp]
    exact (pi_norm_le_iff_of_nonneg hη.le).mpr fun a =>
      (norm_le_pi_norm (g - v + I *ᵥ x) (Sum.inl a)).trans hg
  have hhh : ‖fun a b => H (Sum.inl a) (Sum.inl b) + J a b‖ ≤ η := by
    exact (pi_norm_le_iff_of_nonneg hη.le).mpr fun a => (pi_norm_le_iff_of_nonneg hη.le).mpr
      fun b => ((pi_norm_le_iff_of_nonneg hη.le).mp
        ((pi_norm_le_iff_of_nonneg hη.le).mp hh (Sum.inl a)) (Sum.inl b))
  have hvc : ‖v ∘ Sum.inl‖ ≤ c := (pi_norm_le_iff_of_nonneg hc.le).mpr fun a =>
    (norm_le_pi_norm v (Sum.inl a)).trans hv
  have est := hu (v ∘ Sum.inl) q (g ∘ Sum.inl) (H.submatrix Sum.inl Sum.inl) hvc hq hgg hhh
  have hxx : x ⬝ᵥ I *ᵥ x = q ⬝ᵥ J *ᵥ q := by
    rw [dotProduct_comm, ← hp, he, project_dot, dotProduct_comm]
  have hvx : v ⬝ᵥ x = (v ∘ Sum.inl) ⬝ᵥ q := by rw [he, project_dot]
  rw [hvx, hxx, regularizationBias, restrict_score _ _ _ (hℓ.differentiableAt (by norm_num)),
    restrict_hessian _ _ _ hℓ, ← scale_bias _ _ ht, ← sub_eq_add_neg]
  exact est


-- The reduced fit can leave the smooth set at any fixed sample size. We therefore need
-- completed measurability of projections over Polish spaces, even for an arbitrary sample space.
section Projection
open Set Function PiNat

-- A measurable cover of least measure is a.e. contained in every measurable cover.
private lemma envelope_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s t : Set Ω} (ht : MeasurableSet t) (h : s ⊆ t) :
    ∀ᵐ x ∂μ, x ∈ toMeasurable μ s → x ∈ t := by
  have he : toMeasurable μ s ∩ t =ᵐ[μ] toMeasurable μ s :=
    ae_eq_of_subset_of_measure_ge inter_subset_left
      (by rw [measure_toMeasurable]; exact measure_mono (subset_inter (subset_toMeasurable _ _) h))
      ((measurableSet_toMeasurable _ _).inter ht).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [he] with x hx hs
  exact (show x ∈ toMeasurable μ s ∩ t from hx.mpr hs).2

-- Outside a null set every point of a cylinder envelope lies in a child envelope and
-- in the closure of the image. A branch through those children recovers a preimage.
private lemma nullMeasurable_range (μ : Measure (ℕ → ℕ)) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → (ℕ → ℕ)} (hf : Continuous f) : NullMeasurableSet (range f) μ := by
  classical
  let T := fun n x => toMeasurable μ (f '' cylinder x n)
  have step (n : ℕ) (x : ℕ → ℕ) : ∀ᵐ y ∂μ, y ∈ T n x →
      y ∈ closure (f '' cylinder x n) ∧ ∃ z ∈ cylinder x n, y ∈ T (n + 1) z := by
    have hu : f '' cylinder x n ⊆ ⋃ k, T (n + 1) (update x n k) := by
      conv_lhs => rw [← iUnion_cylinder_update x n, image_iUnion]
      exact iUnion_mono fun k => subset_toMeasurable _ _
    filter_upwards [envelope_le μ isClosed_closure.measurableSet
      (subset_closure (s := f '' cylinder x n)), envelope_le μ
      (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _) hu] with y h₁ h₂ hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp (h₂ hy)
    exact ⟨h₁ hy, update x n k, update_mem_cylinder _ _ _, hk⟩
  let pad := fun (n : ℕ) (p : Fin n → ℕ) (i : ℕ) => if hi : i < n then p ⟨i, hi⟩ else 0
  have hall := ae_all_iff.mpr fun n => ae_all_iff.mpr fun p => step n (pad n p)
  refine ⟨toMeasurable μ (range f), measurableSet_toMeasurable _ _, ?_⟩
  filter_upwards [hall] with y hy
  refine ⟨fun h => subset_toMeasurable μ _ h, fun h => ?_⟩
  have hs (n : ℕ) (x : ℕ → ℕ) (hx : y ∈ T n x) :
      y ∈ closure (f '' cylinder x n) ∧ ∃ z ∈ cylinder x n, y ∈ T (n + 1) z := by
    let p : Fin n → ℕ := fun i => x i
    have hp : cylinder (pad n p) n = cylinder x n :=
      mem_cylinder_iff_eq.mp fun i hi => by simp [pad, hi, p]
    have ha := hy n p
    unfold T at ha hx ⊢
    rw [hp] at ha
    exact ha hx
  choose! F hF hT using fun n x hx => (hs n x hx).2
  let p : ℕ → ℕ → ℕ := Nat.rec 0 fun n x => F n x
  have hp : ∀ n, y ∈ T n (p n) := by
    intro n
    induction n with
    | zero => simpa [T] using h
    | succ n ih => exact hT n (p n) ih
  let z : ℕ → ℕ := fun k => p (k + 1) k
  have hc (n : ℕ) : cylinder z n = cylinder (p n) n := by
    refine mem_cylinder_iff_eq.mp fun i hi => ?_
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans ((hF n (p n) (hp n)) i hn).symm
  refine ⟨z, ?_⟩
  by_contra hne
  obtain ⟨u, v, hu, hv, hzu, hyv, huv⟩ := t2_separation hne
  obtain ⟨n, hn⟩ := exists_disjoint_cylinder (hu.preimage hf).isClosed_compl
    (show z ∉ (f ⁻¹' u)ᶜ from not_not.mpr hzu)
  have hcl := (hs n (p n) (hp n)).1
  rw [← hc] at hcl
  obtain ⟨_, hyv', w, hw, rfl⟩ := mem_closure_iff.mp hcl v hv hyv
  exact disjoint_left.mp huv (show f w ∈ u from by
    by_contra h; exact disjoint_left.mp hn h hw) hyv'

-- A product-measurable set uses only countably many bits from the first space.
private lemma coded_set {Ω E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace E]
    {s : Set (Ω × E)} (hs : MeasurableSet s) :
    ∃ g : Ω → ℕ → ℕ, Measurable g ∧ ∃ b : Set ((ℕ → ℕ) × E), MeasurableSet b ∧
      s = (fun x : Ω × E => (g x.1, x.2)) ⁻¹' b := by
  classical
  let M : MeasurableSpace (Ω × E) := {
    MeasurableSet' := fun s => ∃ g : Ω → ℕ → ℕ, Measurable g ∧
      ∃ b : Set ((ℕ → ℕ) × E), MeasurableSet b ∧ s = (fun x : Ω × E => (g x.1, x.2)) ⁻¹' b
    measurableSet_empty := ⟨fun _ => 0, measurable_const, ∅, MeasurableSet.empty, rfl⟩
    measurableSet_compl := by
      rintro _ ⟨g, hg, b, hb, rfl⟩
      exact ⟨g, hg, bᶜ, hb.compl, rfl⟩
    measurableSet_iUnion := by
      intro a ha
      choose g hg b hb he using ha
      let G := fun (x : Ω) (i : ℕ) => g (Nat.unpair i).1 x (Nat.unpair i).2
      let P := fun (n : ℕ) (y : (ℕ → ℕ) × E) => ((fun i => y.1 (Nat.pair n i)), y.2)
      refine ⟨G, Measurable.of_eval fun i => (hg (Nat.unpair i).1).eval (a := (Nat.unpair i).2),
        ⋃ n, P n ⁻¹' b n,
        MeasurableSet.iUnion fun n => (hb n).preimage (by unfold P; fun_prop), ?_⟩
      ext x
      simp [he, P, G] }
  have hle : m.prod m' ≤ M := by
    apply sup_le
    · rintro _ ⟨a, ha, rfl⟩
      let g := fun x : Ω => fun _ : ℕ => if x ∈ a then 1 else 0
      refine ⟨g, Measurable.of_eval fun i => Measurable.ite ha measurable_const measurable_const,
        {y | y.1 0 = 1}, measurableSet_eq_fun (by fun_prop) measurable_const, ?_⟩
      ext x
      simp [g]
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨fun _ => 0, measurable_const, Prod.snd ⁻¹' a, measurable_snd ha, rfl⟩
  exact hle _ hs

private lemma nullMeasurable_exists {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [StandardBorelSpace E] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P : Ω → E → Prop} (hp : MeasurableSet {z : Ω × E | P z.1 z.2}) :
    NullMeasurableSet {ω | ∃ x, P ω x} μ := by
  obtain ⟨g, hg, b, hb, he⟩ := coded_set hp
  have hnull : NullMeasurableSet (Prod.fst '' b) (μ.map g) := by
    obtain ⟨Z, _, _, f, hf, h⟩ := analyticSet_iff_exists_polishSpace_range.mp
      (hb.analyticSet_image measurable_fst)
    rw [← h]
    cases isEmpty_or_nonempty Z with
    | inl _ => rw [range_eq_empty]; exact MeasurableSet.empty.nullMeasurableSet
    | inr _ =>
      obtain ⟨u, hu, hs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
      rw [← hs.range_comp f]
      exact nullMeasurable_range _ (hf.comp hu)
  have eq : {ω | ∃ x, P ω x} = g ⁻¹' (Prod.fst '' b) := by
    ext ω
    have h (x) : P ω x ↔ (g ω, x) ∈ b := Set.ext_iff.mp he (ω, x)
    simp only [mem_ofPred_eq, h, mem_preimage, mem_image]
    exact ⟨fun ⟨x, hx⟩ => ⟨(_, x), hx, rfl⟩, fun ⟨⟨y, x⟩, hx, hy⟩ => ⟨x, by
      change y = g ω at hy; rwa [← hy]⟩⟩
  rw [eq]
  exact hnull.preimage ⟨hg.aemeasurable, Measure.absolutelyContinuous_refl _⟩

end Projection

section Differentiability
open Set
variable {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

-- A Borel candidate for the gradient, equal to the actual score wherever a derivative exists.
private noncomputable def slopes (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (i : ι) : ℝ := by
  classical
  exact limsup (fun n : ℕ => (1 / ((n : ℝ) + 1))⁻¹ *
    (f (x + (1 / ((n : ℝ) + 1)) • (Pi.single i 1 : ι → ℝ)) - f x)) atTop

private lemma slopes_eq {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : DifferentiableAt ℝ f x) :
    slopes f x = likelihoodScore f x := by
  classical
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity⟩
  funext i
  exact ((h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)).tendsto_slope_zero_right.comp ht).limsup_eq

omit [Fintype ι] in
private lemma measurable_slopes (f : Ω → (ι → ℝ) → ℝ)
    (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2)) :
    Measurable (fun p : Ω × (ι → ℝ) => slopes (f p.1) p.2) := by
  classical
  apply Measurable.of_eval
  intro i
  unfold slopes
  apply Measurable.limsup
  intro n
  apply Measurable.mul measurable_const
  apply Measurable.sub _ hf
  exact hf.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))

private noncomputable def candidate (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (v i)

private lemma candidate_apply (v y : ι → ℝ) : candidate v y = y ⬝ᵥ v := by
  simp [candidate, dotProduct]

private noncomputable def residual (f : (ι → ℝ) → ℝ) (x y : ι → ℝ) : ℝ :=
  ‖y - x‖⁻¹ * ‖f y - f x - (y - x) ⬝ᵥ slopes f x‖

private lemma differentiable_iff {f : (ι → ℝ) → ℝ} {x : ι → ℝ} :
    DifferentiableAt ℝ f x ↔ Tendsto (residual f x) (𝓝 x) (𝓝 0) := by
  classical
  have hiff : HasFDerivAt f (candidate (slopes f x)) x ↔
      Tendsto (residual f x) (𝓝 x) (𝓝 0) := by
    unfold residual
    simp only [hasFDerivAt_iff_tendsto, candidate_apply]
  rw [← hiff]
  refine ⟨fun h => ?_, fun h => h.differentiableAt⟩
  suffices candidate (slopes f x) = fderiv ℝ f x by rw [this]; exact h.hasFDerivAt
  ext y
  rw [candidate_apply, slopes_eq h]
  conv_rhs => arg 2; rw [pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, likelihoodScore]

private lemma bad_witness {f : (ι → ℝ) → ℝ} {x : ι → ℝ} :
    ¬ DifferentiableAt ℝ f x ↔ ∃ ε : ℝ, 0 < ε ∧ ∃ y : ℕ → ι → ℝ, ∀ n,
      dist (y n) x < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (residual f x (y n)) 0 := by
  rw [differentiable_iff, Metric.tendsto_nhds_nhds]
  push Not
  constructor
  · rintro ⟨ε, hε, h⟩
    choose y hy using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ε, hε, y, hy⟩
  · rintro ⟨ε, hε, y, hy⟩
    refine ⟨ε, hε, fun δ hδ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨y n, (hy n).1.trans hn, (hy n).2⟩

private lemma measurable_residual {Z : Type*} [MeasurableSpace Z]
    (f : Ω → (ι → ℝ) → ℝ) (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2))
    {g : Z → Ω} {x y : Z → ι → ℝ} (hg : Measurable g) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun z => residual (f (g z)) (x z) (y z)) := by
  have hs := (measurable_slopes f hf).comp (hg.prodMk hx)
  simp only [Function.comp_def] at hs
  have hfx : Measurable (fun z => f (g z) (x z)) := hf.comp (hg.prodMk hx)
  have hfy : Measurable (fun z => f (g z) (y z)) := hf.comp (hg.prodMk hy)
  unfold residual dotProduct
  fun_prop

omit [Fintype ι] in
private lemma null_bad [Finite ι] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → (ι → ℝ) → ℝ)
    (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2))
    {A : Ω → (ι → ℝ) → Prop} (hA : MeasurableSet {p : Ω × (ι → ℝ) | A p.1 p.2}) :
    NullMeasurableSet {ω | ∃ x, A ω x ∧ ¬ DifferentiableAt ℝ (f ω) x} μ := by
  let := Fintype.ofFinite ι
  let P := fun ω (z : (ι → ℝ) × ℝ × (ℕ → ι → ℝ)) => A ω z.1 ∧ 0 < z.2.1 ∧
    ∀ n : ℕ, dist (z.2.2 n) z.1 < 1 / ((n : ℝ) + 1) ∧
      z.2.1 ≤ dist (residual (f ω) z.1 (z.2.2 n)) 0
  have he : {ω | ∃ x, A ω x ∧ ¬ DifferentiableAt ℝ (f ω) x} = {ω | ∃ z, P ω z} := by
    ext ω
    simp only [mem_ofPred_eq, bad_witness, P, Prod.exists]
    exact ⟨fun ⟨x, hx, ε, hε, y, hy⟩ => ⟨x, ε, y, hx, hε, hy⟩,
      fun ⟨x, ε, y, hx, hε, hy⟩ => ⟨x, hx, ε, hε, y, hy⟩⟩
  rw [he]
  apply nullMeasurable_exists μ
  unfold P
  simp only [ofPred_and, ofPred_forall]
  refine MeasurableSet.inter (hA.preimage (measurable_fst.prodMk measurable_snd.fst))
    (MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd.snd.fst) ?_)
  apply MeasurableSet.iInter
  intro n
  refine MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
    (measurableSet_le (by fun_prop) ?_)
  exact (measurable_residual f hf measurable_fst measurable_snd.fst
    (measurable_snd.snd.snd.eval (a := n))).dist measurable_const

end Differentiability

section Bias
open Set
variable {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype ι] in
private lemma null_near_diff [Finite ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → (ι → ℝ) → ℝ) (x : Ω → ι → ℝ)
    (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2)) (hx : Measurable x) :
    NullMeasurableSet {ω | ∀ᶠ y in 𝓝 (x ω), DifferentiableAt ℝ (f ω) y} μ := by
  let := Fintype.ofFinite ι
  have he : {ω | ∀ᶠ y in 𝓝 (x ω), DifferentiableAt ℝ (f ω) y} =
      ⋃ n : ℕ, {ω | ∃ y, dist y (x ω) < 1 / ((n : ℝ) + 1) ∧ ¬ DifferentiableAt ℝ (f ω) y}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, Metric.eventually_nhds_iff, mem_iUnion, mem_compl_iff, not_exists,
      not_and, not_not]
    constructor
    · rintro ⟨r, hr, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, fun _ hy => h (hy.trans hn)⟩
    · rintro ⟨n, hn⟩
      exact ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy => hn y hy⟩
  rw [he]
  exact NullMeasurableSet.iUnion fun n => (null_bad μ f hf
    (A := fun ω y => dist y (x ω) < 1 / ((n : ℝ) + 1))
    (measurableSet_lt (by fun_prop) measurable_const)).compl

omit [Fintype ι] in
private lemma null_at_diff [Finite ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → (ι → ℝ) → ℝ) (x : Ω → ι → ℝ)
    (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2)) (hx : Measurable x) :
    NullMeasurableSet {ω | DifferentiableAt ℝ (f ω) (x ω)} μ := by
  have h := (null_bad μ f hf (A := fun ω y => y = x ω)
    (measurableSet_eq_fun measurable_snd (hx.comp measurable_fst))).compl
  simpa [Set.compl_ofPred] using h

private noncomputable def proxyHessian (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  fun i => slopes (fun y => slopes f y i) x

private def goodJet (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) ∧ ∀ i, DifferentiableAt ℝ (fun y => slopes f y i) x

omit [Fintype ι] in
private lemma null_goodJet [Finite ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → (ι → ℝ) → ℝ) (x : Ω → ι → ℝ)
    (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2)) (hx : Measurable x) :
    NullMeasurableSet {ω | goodJet (f ω) (x ω)} μ := by
  unfold goodJet
  rw [ofPred_and, ofPred_forall]
  exact (null_near_diff μ f x hf hx).inter (NullMeasurableSet.iInter fun i =>
    null_at_diff μ (fun ω y => slopes (f ω) y i) x (measurable_slopes f hf).eval hx)

-- A missing derivative gives a zero Hessian row and hence a zero inverse. When the
-- bias is nonzero the score is continuous and stays nonzero in a neighbourhood.
private lemma goodJet_of_bias_ne {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (h : regularizationBias f x ≠ 0) : goodJet f x := by
  classical
  have hs : likelihoodScore f x ≠ 0 := by
    intro h0
    simp [regularizationBias, h0] at h
  have hd (i) : DifferentiableAt ℝ (fun y => likelihoodScore f y i) x := by
    by_contra hnot
    have hz : (likelihoodHessian f x).det = 0 :=
      det_eq_zero_of_row_eq_zero i fun j => by
        simp [likelihoodHessian, fderiv_zero_of_not_differentiableAt hnot]
    have hinv := nonsing_inv_apply_not_isUnit (likelihoodHessian f x) (by simp [hz])
    simp [regularizationBias, hinv] at h
  have hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
    filter_upwards [(hd i).continuousAt.eventually_ne hi] with y hy
    by_contra hnot
    simp [likelihoodScore, fderiv_zero_of_not_differentiableAt hnot] at hy
  refine ⟨hn, fun i => ?_⟩
  have he : (fun y => slopes f y i) =ᶠ[𝓝 x] (fun y => likelihoodScore f y i) :=
    hn.mono fun y hy => congrFun (slopes_eq hy) i
  exact he.differentiableAt_iff.mpr (hd i)

open scoped Classical in
private lemma hessian_eq {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : goodJet f x) :
    proxyHessian f x = likelihoodHessian f x := by
  ext i j
  have he : (fun y => slopes f y i) =ᶠ[𝓝 x] (fun y => likelihoodScore f y i) :=
    h.1.mono fun y hy => congrFun (slopes_eq hy) i
  simp only [proxyHessian, slopes_eq (h.2 i), likelihoodScore, likelihoodHessian]
  exact congrArg (fun g : (ι → ℝ) →L[ℝ] ℝ => g (Pi.single j 1)) he.fderiv_eq

omit [Fintype ι] in
private lemma measurable_proxy (f : Ω → (ι → ℝ) → ℝ) (x : Ω → ι → ℝ)
    (hf : Measurable (fun p : Ω × (ι → ℝ) => f p.1 p.2)) (hx : Measurable x) :
    Measurable (fun ω => fun i j => proxyHessian (f ω) (x ω) i j) := by
  refine Measurable.of_eval fun i => ?_
  have hm := measurable_slopes (fun ω y => slopes (f ω) y i) (measurable_slopes f hf).eval
  have h := hm.comp (measurable_id.prodMk hx)
  exact h

private lemma measurable_inverse [DecidableEq ι] (H : Ω → Matrix ι ι ℝ)
    (hh : Measurable (fun ω i j => H ω i j)) :
    Measurable (fun ω i j => (H ω)⁻¹ i j) := by
  have hm : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) := continuous_id
  have hd : Measurable (fun ω => (H ω).det) := hm.matrix_det.measurable.comp hh
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have ha : Continuous (fun M : ι → ι → ℝ => (Matrix.of M).adjugate i j) :=
    (hm.matrix_adjugate.matrix_elem i j)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hd.inv.mul (ha.measurable.comp hh)

private lemma measurable_bias (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → (ι → ℝ) → ℝ) (x : Ω → (ι → ℝ))
    (hf : Measurable (fun z : Ω × (ι → ℝ) => f z.1 z.2)) (hx : Measurable x) :
    AEMeasurable (fun ω => regularizationBias (f ω) (x ω)) μ := by
  classical
  let V := fun ω => slopes (f ω) (x ω)
  let H := fun ω => proxyHessian (f ω) (x ω)
  let B := fun ω => -(V ω ⬝ᵥ (H ω)⁻¹ *ᵥ V ω)
  let S := {ω | goodJet (f ω) (x ω)}
  have hv := (measurable_slopes f hf).comp (measurable_id.prodMk hx)
  change Measurable V at hv
  have hi := measurable_inverse H (measurable_proxy f x hf hx)
  have hb : Measurable B := by
    unfold B mulVec dotProduct
    refine Measurable.neg (Finset.measurable_sum _ fun i _ => hv.eval.mul ?_)
    exact Finset.measurable_sum _ fun j _ => hi.eval.eval.mul hv.eval
  have he : (fun ω => regularizationBias (f ω) (x ω)) = S.indicator B := by
    funext ω
    by_cases h : goodJet (f ω) (x ω)
    · rw [indicator_of_mem h]
      unfold B V H
      rw [slopes_eq h.1.self_of_nhds, hessian_eq h]
      rfl
    · rw [indicator_of_notMem h]
      exact not_ne_iff.mp (mt goodJet_of_bias_ne h)
  rw [he]
  exact hb.aemeasurable.indicator₀ (null_goodJet μ f x hf hx)

end Bias

private lemma eventually_mem_of_scaled_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {x : E} (h : U ∈ 𝓝 x) (c : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ y, ‖Real.sqrt T • (y - x)‖ ≤ c → y ∈ U := by
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp h
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (c / r))] with T hT
  intro y hy
  apply hru
  rw [Metric.mem_ball, dist_eq_norm]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hy
  exact lt_of_mul_lt_mul_left (hy.trans_lt ((div_lt_iff₀ hr).mp hT)) (Real.sqrt_nonneg _)

private lemma continuous_wilks (s : Specification) (I : Matrix (Index s) (Index s) ℝ) :
    Continuous (wilks s I) := by
  classical
  have h : Continuous (fun v : Parameter s => v ∘ Sum.inl) := by
    simp only [Function.comp_def]; fun_prop
  exact (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).sub
    (h.dotProduct (continuous_const.matrix_mulVec h))

private lemma measurable_deviance (s : Specification) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℓ : Ω → Parameter s → ℝ)
    (θf : Ω → Parameter s) (θr : Ω → Nuisance s → ℝ)
    (hℓ : Measurable (fun z : Ω × Parameter s => ℓ z.1 z.2))
    (hf : Measurable θf) (hr : Measurable θr) :
    AEMeasurable (fun ω => debiasedDeviance s (ℓ ω) (θf ω) (θr ω)) μ := by
  have hρ : Measurable (reducedParameter s) := by
    rw [← show ⇑(embedding s) = reducedParameter s from funext (embedding_apply s)]
    exact (embedding s).continuous.measurable
  have he : Measurable (fun z : Ω × (Nuisance s → ℝ) => ℓ z.1 (reducedParameter s z.2)) :=
    hℓ.comp (measurable_fst.prodMk (hρ.comp measurable_snd))
  exact ((aemeasurable_const.mul (((hℓ.comp (measurable_id.prodMk hf)).sub
    (he.comp (measurable_id.prodMk hr))).aemeasurable)).sub
    (measurable_bias μ (fun ω => ℓ ω ∘ reducedParameter s) θr he hr)).add
    (measurable_bias μ ℓ θf hℓ hf)

private lemma bias_eq {ι : Type} [Fintype ι] [d : DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : regularizationBias f x =
      -(likelihoodScore f x ⬝ᵥ (likelihoodHessian f x)⁻¹ *ᵥ likelihoodScore f x) := by
  have he : d = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst d
  rfl

private lemma combine_errors {f g b v x w y p q F G ε r : ℝ} (hr : r ≤ ε / 8)
    (hf : |f - b - v + x / 2| ≤ r) (hg : |g - b - w + y / 2| ≤ r)
    (hp : |2 * (v - x / 2) - p - F| < ε / 4)
    (hq : |2 * (w - y / 2) + q - G| < ε / 4) :
    dist (F - G) (2 * (f - g) - q + -p) ≤ ε := by
  rw [Real.dist_eq, abs_le]
  rw [abs_le] at hf hg
  rw [abs_lt] at hp hq
  constructor <;> linarith

private lemma approx_wilks (s : Specification) {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameter s → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (U : Set (Parameter s)) (hU : IsOpen U) (θ₀ : Nuisance s → ℝ)
    (hinterior : reducedParameter s θ₀ ∈ U) (ℓ : ℕ → Ω → Parameter s → ℝ)
    (hsmooth : ∀ T ω, ContDiffOn ℝ 2 (ℓ T ω) U)
    (I L : Matrix (Index s) (Index s) ℝ) (hI : I.PosDef)
    (θf : ℕ → Ω → Parameter s) (θr : ℕ → Ω → (Nuisance s → ℝ))
    (δ : Link s → ℝ) (hreg : IsRegularLikelihood s P ℓ θ₀ I L θf θr δ) :
    TendstoInDistribution (fun T ω => debiasedDeviance s (ℓ T ω) (θf T ω) (θr T ω)) atTop
      (fun z => wilks s I (L.mulVec z + I.mulVec (Sum.elim 0 δ)))
      (fun T => P (localParameter s θ₀ δ T)) (standardNormals (Index s)) := by
  classical
  let θ := reducedParameter s θ₀
  let μ := fun T => P (localParameter s θ₀ δ T)
  let V := fun (T : ℕ) ω => (Real.sqrt T)⁻¹ • likelihoodScore (ℓ T ω) θ
  let X := fun (T : ℕ) ω => Real.sqrt T • (θf T ω - θ)
  let Y := fun (T : ℕ) ω => Real.sqrt T • (reducedParameter s (θr T ω) - θ)
  obtain ⟨hm, hv, hx, hy, he⟩ := hreg
  have hρ : Measurable (reducedParameter s) := by
    rw [← show ⇑(embedding s) = reducedParameter s from funext (embedding_apply s)]
    exact (embedding s).continuous.measurable
  have hxm (t) : AEMeasurable (X t) (μ t) := by
    have := (hm t).2.2.2.1
    unfold X; fun_prop
  have hym (t) : AEMeasurable (Y t) (μ t) := by
    have := (hm t).2.2.2.2
    unfold Y; fun_prop
  have hdm (t) := measurable_deviance s (μ t) (ℓ t) (θf t) (θr t) (hm t).1
    (hm t).2.2.2.1 (hm t).2.2.2.2
  refine varying_slutsky (hv.continuous_comp (continuous_wilks s I)) hdm fun ε hε => ?_
  refine localize hv.forall_aemeasurable (tight_of_distribution hv) _ fun a ha => ?_
  refine localize hxm hx _ fun b hb => ?_
  refine localize hym hy _ fun d hd => ?_
  let c := max a (max b d)
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  obtain ⟨η, hη, hf⟩ := uniform_newton I hI c (ε / 4) (by positivity)
  obtain ⟨ξ, hξ, hr⟩ := restricted_newton s I hI c (ε / 4) hc (by positivity)
  let r := min (ε / 8) (min η ξ)
  have hr0 : 0 < r := by unfold r; positivity
  have hη' : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hξ' : r ≤ ξ := (min_le_right _ _).trans (min_le_right _ _)
  have hr' : r ≤ ε / 8 := min_le_left _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he c r hc hr0)
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_mem_of_scaled_bound
    (hU.mem_nhds hinterior) c] with T ht hT
  apply measure_mono
  rintro ω ⟨hY, hX, hV, hbad⟩
  have hvc : ‖V T ω‖ ≤ c := hV.trans (le_max_left _ _)
  have hxc : ‖X T ω‖ ≤ c := hX.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hyc : ‖Y T ω‖ ≤ c := hY.trans ((le_max_right _ _).trans (le_max_right _ _))
  by_contra hgood
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_or, not_lt] at hgood
  obtain ⟨hlf, hgf, hhf⟩ := hgood (θf T ω) hxc
  obtain ⟨hlr, hgr, hhr⟩ := hgood (reducedParameter s (θr T ω)) hyc
  have full := hf (V T ω) (X T ω) ((Real.sqrt T)⁻¹ • likelihoodScore (ℓ T ω) (θf T ω))
    ((T : ℝ)⁻¹ • likelihoodHessian (ℓ T ω) (θf T ω)) hvc hxc (hgf.trans hη') (hhf.trans hη')
  rw [scale_bias _ _ ht] at full
  have hred := hr T (ℓ T ω) (V T ω) θ₀ (θr T ω)
  dsimp only at hred
  simp only [embedding_apply, show ⇑(embedding s) = reducedParameter s from
    funext (embedding_apply s)] at hred
  specialize hred ht ((hsmooth T ω).contDiffAt (hU.mem_nhds (hT _ hyc))) hvc hyc
    (hgr.trans hξ') (hhr.trans hξ')
  apply (not_lt_of_ge (b := ε) (a := dist (wilks s I (V T ω))
    (debiasedDeviance s (ℓ T ω) (θf T ω) (θr T ω))) ?_) hbad
  change |ℓ T ω (θf T ω) - ℓ T ω θ - V T ω ⬝ᵥ X T ω + X T ω ⬝ᵥ I *ᵥ X T ω / 2| ≤ r at hlf
  change |ℓ T ω (reducedParameter s (θr T ω)) - ℓ T ω θ - V T ω ⬝ᵥ Y T ω +
    Y T ω ⬝ᵥ I *ᵥ Y T ω / 2| ≤ r at hlr
  change |2 * (V T ω ⬝ᵥ Y T ω - Y T ω ⬝ᵥ I *ᵥ Y T ω / 2) +
    regularizationBias (ℓ T ω ∘ reducedParameter s) (θr T ω) - (V T ω ∘ Sum.inl) ⬝ᵥ
    (I.submatrix Sum.inl Sum.inl)⁻¹ *ᵥ (V T ω ∘ Sum.inl)| < ε / 4 at hred
  rw [debiasedDeviance, bias_eq (ℓ T ω), wilks]
  exact combine_errors hr' hlf hlr full hred

private lemma central_eq {d : ℕ} (hd : 0 < d) :
    noncentralChiSquare d 0 = chiSquareMeasure d := by
  let : NeZero d := ⟨hd.ne'⟩
  simpa [noncentralChiSquare, standardNormals] using
    pi_gaussianReal_map_sum_sq (Finset.univ_nonempty (α := Fin d))

/-- **De-biased deviance for latent Granger causality.** For positive component, lag and sensor
counts, a distinct directed pair, an interior reduced-model parameter, and an identifiable positive
Fisher information, the statistic `2(ℓf - ℓr) - Br + Bf` tends under the null to `χ²(Kr²)`. Under
the contiguous alternatives with cross-coefficients `δ/√T`, it tends to the noncentral chi-square
law with the same degree and noncentrality `δᵀ (I11 - I10 I00⁻¹ I01) δ`.

The likelihood is the marginal sensor likelihood of the stated Gaussian state-space model, with
positive definite observation-noise covariance `R`: for each `T` and each parameter in the open
set, the law of the first `T` observations has an everywhere positive measurable density, and
the log-likelihood is twice continuously differentiable on the open set. The full and reduced
fits lie in the open parameter set and maximize the likelihood with an ℓ₁ penalty with
nonnegative weights on VAR coefficients on events whose probabilities tend to one under each
fixed local alternative. The unknown positive diagonal process variances are nuisance parameters in
both fits. The regularity conditions are made explicit as local score normality, uniform
likelihood/score/Hessian expansions, and root-sample-size tightness of both fits. This states the
result in that regular fixed-dimensional regime; it makes no claim for arbitrary penalty sequences
or singular, unidentifiable models. Degrees are positive because the existing central chi-square
measure at degree zero is the zero measure.

Source: B. Soleimani, P. Das, I. M. D. Karunathilake, S. E. Kuchinsky, J. Z. Simon and
B. Babadi, “NLGC: Network localized Granger causality with application to MEG directional
functional connectivity analysis”, NeuroImage 260:119496 (2022), Section 4, Theorem 1 and
Appendix B, https://doi.org/10.1016/j.neuroimage.2022.119496. -/
public theorem latent_granger_debiased_deviance_limits
    (s : Specification) (hK : 0 < s.lags) (hr : 0 < s.components)
    (hN : 0 < s.sensors) (hpair : s.source ≠ s.target)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Parameter s → Measure Ω) [∀ θ, IsProbabilityMeasure (P θ)]
    (U : Set (Parameter s)) (hU : IsOpen U) (θ₀ : Nuisance s → ℝ)
    (hinterior : reducedParameter s θ₀ ∈ U)
    (Y : ℤ → Ω → Sensor s)
    (X w : Parameter s → ℤ → Ω → (Source s → ℝ))
    (n : Parameter s → ℤ → Ω → Sensor s)
    (C : Matrix (Fin s.sensors) (Source s) ℝ)
    (R : Matrix (Fin s.sensors) (Fin s.sensors) ℝ) (hR : R.PosDef)
    (hmodel : IsStateSpaceModel s P U Y X w n C R)
    (ν : (T : ℕ) → Measure (Fin T → Sensor s))
    (p : (T : ℕ) → Parameter s → (Fin T → Sensor s) → ℝ)
    (hdensity : ∀ T θ, θ ∈ U →
      Measurable (p T θ) ∧ (∀ y, 0 < p T θ y) ∧
      (P θ).map (fun ω t => Y (t.val + 1) ω) =
        (ν T).withDensity (fun y => ENNReal.ofReal (p T θ y)))
    (hsmooth : ∀ T ω, ContDiffOn ℝ 2 (observationLogLikelihood s p Y T ω) U)
    (I L : Matrix (Index s) (Index s) ℝ) (hI : I.PosDef)
    (hfactor : I = L * L.transpose)
    (hFisher : ∀ a b, Tendsto (fun T => (∫ ω,
      likelihoodScore (observationLogLikelihood s p Y T ω) (reducedParameter s θ₀) a *
      likelihoodScore (observationLogLikelihood s p Y T ω) (reducedParameter s θ₀) b
        ∂P (reducedParameter s θ₀)) / (T : ℝ)) atTop (𝓝 (I a b)))
    (penaltyWeight : ℕ → ℝ) (hpenalty : ∀ T, 0 ≤ penaltyWeight T)
    (θf : ℕ → Ω → Parameter s) (θr : ℕ → Ω → (Nuisance s → ℝ))
    (hfit : ∀ δ : Link s → ℝ,
      Tendsto (fun T => P (localParameter s θ₀ δ T) {ω |
        θf T ω ∈ U ∧ reducedParameter s (θr T ω) ∈ U ∧
        (∀ θ ∈ U, observationLogLikelihood s p Y T ω θ - penaltyWeight T * varPenalty s θ ≤
          observationLogLikelihood s p Y T ω (θf T ω) - penaltyWeight T * varPenalty s (θf T ω)) ∧
        (∀ η, reducedParameter s η ∈ U →
          observationLogLikelihood s p Y T ω (reducedParameter s η) -
            penaltyWeight T * varPenalty s (reducedParameter s η) ≤
          observationLogLikelihood s p Y T ω (reducedParameter s (θr T ω)) -
            penaltyWeight T * varPenalty s (reducedParameter s (θr T ω)))}) atTop (𝓝 1))
    (hregular : ∀ δ, IsRegularLikelihood s P (observationLogLikelihood s p Y)
      θ₀ I L θf θr δ) :
    Fintype.card (Link s) = degrees s ∧
    Fintype.card (Coefficient s) = fullVARCount s ∧
    Fintype.card (FreeCoefficient s) = reducedVARCount s ∧
    fullVARCount s - reducedVARCount s = degrees s ∧
    (∃ hcentral : IsProbabilityMeasure (chiSquareMeasure (degrees s)),
      letI := hcentral
      TendstoInDistribution
        (fun T ω => debiasedDeviance s (observationLogLikelihood s p Y T ω)
          (θf T ω) (θr T ω)) atTop (id : ℝ → ℝ)
        (fun _ => P (reducedParameter s θ₀)) (chiSquareMeasure (degrees s))) ∧
    (∀ δ : Link s → ℝ, 0 ≤ noncentrality s I δ ∧
      ∃ hnoncentral : IsProbabilityMeasure
          (noncentralChiSquare (degrees s) (noncentrality s I δ)),
        letI := hnoncentral
        TendstoInDistribution
          (fun T ω => debiasedDeviance s (observationLogLikelihood s p Y T ω)
            (θf T ω) (θr T ω)) atTop (id : ℝ → ℝ)
          (fun T => P (localParameter s θ₀ δ T))
          (noncentralChiSquare (degrees s) (noncentrality s I δ))) := by
  -- The model and optimality hypotheses specify the application. Once regularity is
  -- assumed, the general approximation works for any two root-sample-size tight fits.
  clear hN hpair hR hmodel hdensity hFisher hpenalty hfit
  have hd : 0 < degrees s := by unfold degrees; positivity
  obtain ⟨hl, hc, hf, hr'⟩ := parameter_counts s
  refine ⟨hl, hc, hf, hr', ?_, ?_⟩
  · have := isProbabilityMeasure_chiSquareMeasure hd
    refine ⟨this, ?_⟩
    have h := approx_wilks s P U hU θ₀ hinterior _ hsmooth I L hI θf θr 0 (hregular 0)
    have he : (fun T => P (localParameter s θ₀ 0 T)) =
        (fun _ : ℕ => P (reducedParameter s θ₀)) := by
      funext T
      simp [localParameter, reducedParameter, Pi.zero_def]
    have hmap := (gaussian_wilks s hd I L hI hfactor 0).2
    rw [show noncentrality s I 0 = 0 by simp [noncentrality], central_eq hd] at hmap
    simpa only [he] using h.congr_hasLaw ⟨h.aemeasurable_limit, hmap⟩
      (MeasurePreserving.id _).hasLaw
  · intro δ
    obtain ⟨hn, hmap⟩ := gaussian_wilks s hd I L hI hfactor δ
    have h := approx_wilks s P U hU θ₀ hinterior _ hsmooth I L hI θf θr δ (hregular δ)
    have : IsProbabilityMeasure (noncentralChiSquare (degrees s) (noncentrality s I δ)) := by
      rw [← hmap]
      exact ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit
        MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    exact ⟨hn, this, h.congr_hasLaw ⟨h.aemeasurable_limit, hmap⟩ (MeasurePreserving.id _).hasLaw⟩

end WantedExt.Biology.LatentGrangerDevianceWanted
