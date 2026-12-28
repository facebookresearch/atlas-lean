/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.NormConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Dynamics.Ergodic.PolynomialAverages.PeriodicApproximation

/-!
# Bilinear polynomial averages of bounded integrable functions converge in `L¹`

Let `T` be an invertible transformation preserving a measure, which may be infinite.

## Main definitions and results

* `measurePreserving_zpow`: the integer powers of `T` are measure preserving.
* `meanSystemOfMeasure`: the `MeanSystem` of the powers of `T` for a finite invariant measure.
* `bilinearAvg T p₁ p₂ u v K`: the averages over `n < K` of `u (T ^ (p₁ n) x) * v (T ^ (p₂ n) x)`.
* `exists_integral_abs_bilinearAvg_sub_le`: for bounded integrable `u` and `v` and polynomial
  sequences `p₁` and `p₂` whose difference is not constant, these averages are Cauchy in `L¹`.
-/

@[expose] public section

namespace MathlibExt.Dynamics.PolynomialAverages

open MeasureTheory Filter Topology Finset
open scoped InnerProductSpace ENNReal NNReal

universe u

variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}

/-- The integer powers of an invertible measure preserving transformation are measure
preserving. -/
lemma measurePreserving_zpow (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (⇑((T : X ≃ X) ^ k)) μ μ := by
  induction k using Int.induction_on with
  | zero => simpa using MeasurePreserving.id μ
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.coe_mul]
    exact ih.comp hT
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.coe_mul]
    exact ih.comp hT.symm

private lemma measurable_zpow (T : X ≃ᵐ X) (k : ℤ) : Measurable (⇑((T : X ≃ X) ^ k)) := by
  induction k using Int.induction_on with
  | zero => simpa using measurable_id
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.coe_mul]
    exact ih.comp T.measurable
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.coe_mul]
    exact ih.comp T.symm.measurable

/-! ### Finite measures -/

/-- The mean system of an invertible transformation preserving a finite measure: the group `ℤ`
acts by the powers of the transformation, and the mean of a bounded measurable function is its
integral. -/
noncomputable def meanSystemOfMeasure (ν : Measure X) [IsFiniteMeasure ν]
    (hT : MeasurePreserving T ν ν) : MeanSystem ℤ X where
  act k x := ((T : X ≃ X) ^ k) x
  alg :=
    { carrier := {f | Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C}
      mul_mem' := by
        rintro f g ⟨hf, C, hC⟩ ⟨hg, C', hC'⟩
        refine ⟨hf.mul hg, C * C', fun x => ?_⟩
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
      add_mem' := by
        rintro f g ⟨hf, C, hC⟩ ⟨hg, C', hC'⟩
        exact ⟨hf.add hg, C + C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩
      algebraMap_mem' := fun c => ⟨measurable_const, |c|, fun _ => le_rfl⟩ }
  mean f := ∫ x, f x ∂ν
  act_zero x := by simp
  act_add g h x := by rw [zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]
  bounded f hf := hf.2
  comp_mem f hf k := by exact ⟨hf.1.comp (measurable_zpow T k), hf.2.imp fun C hC x => hC _⟩
  mean_add f hf g hg := by
    obtain ⟨hf, C, hC⟩ := hf
    obtain ⟨hg, C', hC'⟩ := hg
    exact integral_add (Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC))
      (Integrable.of_bound hg.aestronglyMeasurable C' (Eventually.of_forall hC'))
  mean_smul c f _ := integral_const_mul c f
  mean_nonneg f _ h0 := integral_nonneg h0
  mean_comp f hf k := by
    have h := measurePreserving_zpow hT k
    have h1 := integral_map (μ := ν) (measurable_zpow T k).aemeasurable (f := f)
      hf.1.aestronglyMeasurable
    rw [h.map_eq] at h1
    exact h1.symm

/-- The averages of `u (T ^ (p₁ n) x) * v (T ^ (p₂ n) x)` over `n < K`. -/
noncomputable def bilinearAvg (T : X ≃ᵐ X) (p₁ p₂ : ℕ → ℤ) (u v : X → ℝ) (K : ℕ) (x : X) : ℝ :=
  (K : ℝ)⁻¹ * ∑ n ∈ range K, u (((T : X ≃ X) ^ p₁ n) x) * v (((T : X ≃ X) ^ p₂ n) x)

/-- Bilinear polynomial averages of bounded measurable functions are Cauchy in mean square for a
finite invariant measure. -/
private lemma exists_integral_sq_bilinearAvg_sub_le (ν : Measure X) [IsFiniteMeasure ν]
    (hT : MeasurePreserving T ν ν) {e : ℕ} {p₁ p₂ : ℕ → ℤ} (hp₁ : IsPolySeq e p₁)
    (hp₂ : IsPolySeq e p₂) {u v : X → ℝ} (hu : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C)
    (hv : Measurable v) (hvb : ∃ C, ∀ x, |v x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ K ≥ K₀, ∀ K' ≥ K₀,
      ∫ x, (bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x) ^ 2 ∂ν ≤ ε := by
  have hconv := normConverges_of_isPolySeq e ℤ {p₁, p₂} (Set.toFinite _) (by
    rintro q (rfl | rfl)
    exacts [hp₁, hp₂]) X (meanSystemOfMeasure ν hT) (Fin 2) ![p₁, p₂] ![u, v] (by
      intro i; fin_cases i <;> simp) (by
      intro i; fin_cases i
      exacts [⟨hu, hub⟩, ⟨hv, hvb⟩]) ε hε
  refine hconv.imp fun K₀ h K hK K' hK' => ?_
  have h1 := h K hK K' hK'
  simpa [MeanSystem.avg, meanSystemOfMeasure, Fin.prod_univ_two, bilinearAvg] using h1

/-! ### Small averages outside an invariant set of finite measure -/

/-- The operators of composition with the powers of `T` on `L²`. -/
private noncomputable def koopmanPow (hT : MeasurePreserving T μ μ) (k : ℤ) :
    Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_zpow hT k)

private lemma koopmanPow_ae_eq (hT : MeasurePreserving T μ μ) (k : ℤ) (f : Lp ℝ 2 μ) :
    koopmanPow hT k f =ᵐ[μ] f ∘ ⇑((T : X ≃ X) ^ k) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_zpow hT k)

private lemma koopmanPow_zero (hT : MeasurePreserving T μ μ) (f : Lp ℝ 2 μ) :
    koopmanPow hT 0 f = f := by
  refine Lp.ext ((koopmanPow_ae_eq hT 0 f).trans ?_)
  simp

private lemma koopmanPow_add (hT : MeasurePreserving T μ μ) (j k : ℤ) (f : Lp ℝ 2 μ) :
    koopmanPow hT (j + k) f = koopmanPow hT j (koopmanPow hT k f) := by
  refine Lp.ext ?_
  have h1 := (measurePreserving_zpow hT j).quasiMeasurePreserving.ae_eq_comp
    (koopmanPow_ae_eq hT k f)
  refine (koopmanPow_ae_eq hT (j + k) f).trans (((koopmanPow_ae_eq hT j _).trans h1).trans ?_).symm
  rw [add_comm j k, zpow_add, Equiv.Perm.coe_mul]
  rfl

/-- For nonnegative `u` and square integrable `v`, and for a nonconstant polynomial sequence `Q`,
the averages of the integrals of `u * v ∘ T ^ Q n` outside a suitable invariant set of finite
measure are eventually at most `ε`. -/
private lemma exists_invariant_set_average_le (hT : MeasurePreserving T μ μ) {e : ℕ} {Q : ℕ → ℤ}
    (hQ : IsPolySeq e Q) (hnc : ¬ IsPolySeq 0 Q) {u v : X → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hu : MemLp u 2 μ) (hui : Integrable u μ) (hv : MemLp v 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, MeasurableSet Y ∧ (∀ x, T x ∈ Y ↔ x ∈ Y) ∧ μ Y < ∞ ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀,
      (K : ℝ)⁻¹ * ∑ n ∈ range K, ∫ x in Yᶜ, u x * v (((T : X ≃ X) ^ Q n) x) ∂μ ≤ ε := by
  have hε₁ : 0 < ε / (2 * (‖hu.toLp u‖ + 1)) := by positivity
  obtain ⟨q, hq1, w, hw, hwQ⟩ := exists_periodic_average_sub_le (koopmanPow_add hT)
    (koopmanPow_zero hT) (hv.toLp v) hε₁
  obtain ⟨K₀, hK₀⟩ := hwQ e Q hQ hnc
  have hI0 : 0 ≤ ∫ x, u x ∂μ := integral_nonneg hu0
  set δ : ℝ≥0 := ⟨ε / (2 * ((∫ x, u x ∂μ) + 1)), by positivity⟩ with hδdef
  have hδ0 : 0 < (δ : ℝ) := by
    change 0 < ε / (2 * ((∫ x, u x ∂μ) + 1))
    positivity
  have hwm : Measurable (w : X → ℝ) := (Lp.stronglyMeasurable w).measurable
  let E : Set X := {x | δ ≤ ‖w x‖₊}
  have hE : MeasurableSet E := measurableSet_le measurable_const hwm.nnNorm
  have hEfin : μ E < ∞ := (Lp.memLp w).meas_ge_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (by exact_mod_cast hδ0.ne')
  let Y : Set X := ⋃ k : ℤ, ⇑((T : X ≃ X) ^ k) ⁻¹' E
  have hY : MeasurableSet Y := MeasurableSet.iUnion fun k => measurable_zpow T k hE
  have hYinv : ∀ x, T x ∈ Y ↔ x ∈ Y := by
    intro x
    have h1 : ∀ k : ℤ, ((T : X ≃ X) ^ (k + 1)) x = ((T : X ≃ X) ^ k) (T x) := fun k => by
      rw [zpow_add_one, Equiv.Perm.coe_mul]; rfl
    simp only [Y, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, by rwa [h1]⟩
    · rintro ⟨k, hk⟩
      exact ⟨k - 1, by rwa [← h1, sub_add_cancel]⟩
  -- the invariant set has finite measure because `w` is periodic
  have hper : ∀ᵐ x ∂μ, ∀ k : ℤ, w (((T : X ≃ X) ^ k) x) = w (((T : X ≃ X) ^ (k % q)) x) := by
    rw [ae_all_iff]
    intro k
    have h1 : (w : X → ℝ) ∘ ⇑((T : X ≃ X) ^ (k / q * q)) =ᵐ[μ] w := by
      have h2 := koopmanPow_ae_eq hT (k / q * q) w
      rw [fixed_mul_of_action (koopmanPow_add hT) (koopmanPow_zero hT) hw] at h2
      exact h2.symm
    have h3 := (measurePreserving_zpow hT (k % q)).quasiMeasurePreserving.ae_eq_comp h1
    refine h3.mono fun x hx => ?_
    have h4 : (T : X ≃ X) ^ k = (T : X ≃ X) ^ (k / q * q) * (T : X ≃ X) ^ (k % q) := by
      rw [← zpow_add, Int.ediv_mul_add_emod]
    rw [h4]
    exact hx
  have hYfin : μ Y < ∞ := by
    have hsub : Y ≤ᵐ[μ] ⋃ i ∈ range q, ⇑((T : X ≃ X) ^ (i : ℤ)) ⁻¹' E := by
      refine hper.mono fun x hx hxY => ?_
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hxY
      have hq0 : (0 : ℤ) < q := by exact_mod_cast hq1
      have h1 := Int.emod_nonneg k hq0.ne'
      have h2 := Int.emod_lt_of_pos k hq0
      refine Set.mem_iUnion₂.2 ⟨(k % q).toNat, mem_range.2 (by omega), ?_⟩
      rw [Set.mem_preimage, Int.toNat_of_nonneg h1]
      change δ ≤ ‖w _‖₊
      rw [← hx k]
      exact hk
    refine (measure_mono_ae hsub).trans_lt ((measure_biUnion_finset_le _ _).trans_lt ?_)
    refine ENNReal.sum_lt_top.2 fun i _ => ?_
    rw [(measurePreserving_zpow hT i).measure_preimage hE.nullMeasurableSet]
    exact hEfin
  refine ⟨Y, hY, hYinv, hYfin, K₀, fun K hK => ?_⟩
  -- express the integrals as inner products
  have hu' : MemLp (Yᶜ.indicator u) 2 μ := hu.indicator hY.compl.nullMeasurableSet
  set û := hu'.toLp (Yᶜ.indicator u) with hûdef
  have hûn : ‖û‖ ≤ ‖hu.toLp u‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hu.eLpNorm_ne_top (eLpNorm_indicator_le u hY.compl.nullMeasurableSet)
  have hinner : ∀ n, ∫ x in Yᶜ, u x * v (((T : X ≃ X) ^ Q n) x) ∂μ =
      ⟪û, koopmanPow hT (Q n) (hv.toLp v)⟫_ℝ := by
    intro n
    rw [L2.inner_def, ← integral_indicator hY.compl]
    refine integral_congr_ae ?_
    have h1 := (measurePreserving_zpow hT (Q n)).quasiMeasurePreserving.ae_eq_comp hv.coeFn_toLp
    filter_upwards [hu'.coeFn_toLp, koopmanPow_ae_eq hT (Q n) (hv.toLp v), h1] with x h2 h3 h4
    rw [h2, h3, h4]
    simp only [Set.indicator, Function.comp_apply, RCLike.inner_apply, conj_trivial]
    split_ifs
    · ring
    · simp
  have hsmall : ∀ n, ⟪û, koopmanPow hT (Q n) w⟫_ℝ ≤ δ * ∫ x, u x ∂μ := by
    intro n
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner _ _) (hui.const_mul _) ?_
    filter_upwards [hu'.coeFn_toLp, koopmanPow_ae_eq hT (Q n) w] with x h2 h3
    rw [h2, h3]
    simp only [Set.indicator, Function.comp_apply, RCLike.inner_apply, conj_trivial]
    split_ifs with hx
    · have h4 : ((T : X ≃ X) ^ Q n) x ∉ E := fun h => hx (Set.mem_iUnion.2 ⟨Q n, h⟩)
      have h5 : ‖w (((T : X ≃ X) ^ Q n) x)‖₊ < δ := not_le.1 h4
      have h6 : w (((T : X ≃ X) ^ Q n) x) ≤ δ :=
        (le_abs_self _).trans (by exact_mod_cast h5.le)
      exact mul_le_mul_of_nonneg_right h6 (hu0 x)
    · simpa using mul_nonneg hδ0.le (hu0 x)
  have h1 : (K : ℝ)⁻¹ * ∑ n ∈ range K, ∫ x in Yᶜ, u x * v (((T : X ≃ X) ^ Q n) x) ∂μ =
      ⟪û, (K : ℝ)⁻¹ • ∑ n ∈ range K, koopmanPow hT (Q n) (hv.toLp v - w)⟫_ℝ +
        (K : ℝ)⁻¹ * ∑ n ∈ range K, ⟪û, koopmanPow hT (Q n) w⟫_ℝ := by
    rw [real_inner_smul_right, inner_sum, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [hinner n, ← inner_add_right, ← map_add, sub_add_cancel]
  have h2 : ⟪û, (K : ℝ)⁻¹ • ∑ n ∈ range K, koopmanPow hT (Q n) (hv.toLp v - w)⟫_ℝ ≤ ε / 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    calc _ ≤ (‖hu.toLp u‖ + 1) * (ε / (2 * (‖hu.toLp u‖ + 1))) :=
          mul_le_mul (hûn.trans (by linarith)) (hK₀ K hK) (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have h3 : (K : ℝ)⁻¹ * ∑ n ∈ range K, ⟪û, koopmanPow hT (Q n) w⟫_ℝ ≤ ε / 2 := by
    have h4 : (δ : ℝ) * ∫ x, u x ∂μ ≤ ε / 2 := by
      change ε / (2 * ((∫ x, u x ∂μ) + 1)) * ∫ x, u x ∂μ ≤ ε / 2
      calc _ ≤ ε / (2 * ((∫ x, u x ∂μ) + 1)) * ((∫ x, u x ∂μ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 2 := by field_simp
    refine le_trans ?_ h4
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simpa using mul_nonneg hδ0.le hI0
    have hK' : (0 : ℝ) < K := by exact_mod_cast hKpos
    rw [inv_mul_le_iff₀ hK']
    calc _ ≤ ∑ _n ∈ range K, (δ : ℝ) * ∫ x, u x ∂μ := sum_le_sum fun n _ => hsmall n
      _ = _ := by simp
  rw [h1]
  linarith

/-! ### Convergence in `L¹` -/

/-- For a measurable equivalence `T` and measurable functions `u` and `v` the averages
`bilinearAvg T p₁ p₂ u v K` are measurable. -/
lemma measurable_bilinearAvg {p₁ p₂ : ℕ → ℤ} {u v : X → ℝ} (hu : Measurable u)
    (hv : Measurable v) (K : ℕ) : Measurable (bilinearAvg T p₁ p₂ u v K) := by
  unfold bilinearAvg
  exact (Finset.measurable_sum _ fun n _ => (hu.comp (measurable_zpow T _)).mul
    (hv.comp (measurable_zpow T _))).const_mul _

private lemma integrable_mul_zpow (hT : MeasurePreserving T μ μ) {u v : X → ℝ} (hu : Measurable u)
    (hub : ∃ C, ∀ x, |u x| ≤ C) (hvi : Integrable v μ) (j k : ℤ) :
    Integrable (fun x => u (((T : X ≃ X) ^ j) x) * v (((T : X ≃ X) ^ k) x)) μ := by
  obtain ⟨C, hC⟩ := hub
  exact ((measurePreserving_zpow hT k).integrable_comp_of_integrable hvi).bdd_mul
    (hu.comp (measurable_zpow T j)).aestronglyMeasurable
    (Eventually.of_forall fun x => hC _)

/-- Let `T` be an invertible transformation preserving the measure `μ`. For bounded measurable `u`
and integrable `v` the averages `bilinearAvg T p₁ p₂ u v K` are integrable. -/
lemma integrable_bilinearAvg (hT : MeasurePreserving T μ μ) {p₁ p₂ : ℕ → ℤ} {u v : X → ℝ}
    (hu : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C) (hvi : Integrable v μ) (K : ℕ) :
    Integrable (bilinearAvg T p₁ p₂ u v K) μ := by
  unfold bilinearAvg
  exact (integrable_finsetSum _ fun n _ => integrable_mul_zpow hT hu hub hvi _ _).const_mul _

/-- An integral outside an invariant set does not change under the powers of `T`. -/
private lemma setIntegral_compl_comp_zpow (hT : MeasurePreserving T μ μ) {Y : Set X}
    (hY : MeasurableSet Y) (hYinv : ∀ x, T x ∈ Y ↔ x ∈ Y) {F : X → ℝ} (hF : Measurable F) (k : ℤ) :
    ∫ x in Yᶜ, F (((T : X ≃ X) ^ k) x) ∂μ = ∫ x in Yᶜ, F x ∂μ := by
  have hinv : ∀ x, ((T : X ≃ X) ^ k) x ∈ Y ↔ x ∈ Y := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      exact hYinv x
    | pred n ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.coe_mul, Function.comp_apply, ih, ← hYinv]
      exact iff_of_eq (congrArg (· ∈ Y) (T.apply_symm_apply x))
  rw [← integral_indicator hY.compl, ← integral_indicator hY.compl]
  have h1 := integral_map (μ := μ) (measurable_zpow T k).aemeasurable (f := Yᶜ.indicator F)
    (hF.indicator hY.compl).aestronglyMeasurable
  rw [(measurePreserving_zpow hT k).map_eq] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : ((T : X ≃ X) ^ k) x ∈ Yᶜ ↔ x ∈ Yᶜ := not_congr (hinv x)
  by_cases hx : x ∈ Yᶜ
  · exact (Set.indicator_of_mem hx _).trans (Set.indicator_of_mem (h2.2 hx) F).symm
  · exact (Set.indicator_of_notMem hx _).trans
      (Set.indicator_of_notMem (fun h => hx (h2.1 h)) F).symm

/-- **Bilinear polynomial averages converge in `L¹`.** Let `T` be an invertible transformation
preserving the measure `μ`, which may be infinite, and let `p₁` and `p₂` be polynomial sequences of
integers whose difference is not constant. For bounded integrable `u` and `v` the averages of
`u (T ^ p₁ n x) * v (T ^ p₂ n x)` are Cauchy in `L¹`. -/
theorem exists_integral_abs_bilinearAvg_sub_le (hT : MeasurePreserving T μ μ) {e : ℕ}
    {p₁ p₂ : ℕ → ℤ} (hp₁ : IsPolySeq e p₁) (hp₂ : IsPolySeq e p₂)
    (hnc : ¬ IsPolySeq 0 (p₂ - p₁)) {u v : X → ℝ} (hu : Measurable u) (hub : ∃ C, ∀ x, |u x| ≤ C)
    (hui : Integrable u μ) (hv : Measurable v) (hvb : ∃ C, ∀ x, |v x| ≤ C)
    (hvi : Integrable v μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀, ∀ K ≥ K₀, ∀ K' ≥ K₀,
      ∫ x, |bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x| ∂μ ≤ ε := by
  have hL2 : ∀ f : X → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → Integrable f μ →
      MemLp (fun x => |f x|) 2 μ := by
    rintro f hf ⟨C, hC⟩ hfi
    rw [memLp_two_iff_integrable_sq hf.abs.aestronglyMeasurable]
    have h1 : (fun x => |f x| ^ 2) = fun x => |f x| * |f x| := by funext x; ring
    rw [h1]
    exact hfi.abs.bdd_mul (c := C) hf.abs.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hC x)
  -- an invariant set of finite measure outside which the averages are small
  obtain ⟨Y, hY, hYinv, hYfin, K₁, hK₁⟩ := exists_invariant_set_average_le hT (hp₂.sub hp₁) hnc
    (fun x => abs_nonneg (u x)) (hL2 u hu hub hui) hui.abs (hL2 v hv hvb hvi)
    (show 0 < ε / 4 by positivity)
  have hTY : MeasurePreserving T (μ.restrict Y) (μ.restrict Y) := by
    have h1 := hT.restrict_preimage hY
    have h2 : T ⁻¹' Y = Y := Set.ext hYinv
    rwa [h2] at h1
  have : IsFiniteMeasure (μ.restrict Y) := ⟨by simpa using hYfin⟩
  set M : ℝ := (μ Y).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set η : ℝ := ε / (2 * (M + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨K₂, hK₂⟩ := exists_integral_sq_bilinearAvg_sub_le (μ.restrict Y) hTY hp₁ hp₂ hu hub hv hvb
    (show 0 < η * ε / 2 by positivity)
  refine ⟨max K₁ K₂, fun K hK K' hK' => ?_⟩
  have ha := integrable_bilinearAvg hT (p₁ := p₁) (p₂ := p₂) hu hub hvi
  have hmeas := measurable_bilinearAvg (T := T) (p₁ := p₁) (p₂ := p₂) hu hv
  -- the part inside the invariant set
  have hin : ∫ x in Y, |bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x| ∂μ ≤ ε / 2 := by
    have h1 := hK₂ K (le_trans (le_max_right _ _) hK) K' (le_trans (le_max_right _ _) hK')
    set D : X → ℝ := fun x => bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x with hD
    have hDb : ∃ C, ∀ x, |D x| ≤ C := by
      obtain ⟨C, hC⟩ := hub
      obtain ⟨C', hC'⟩ := hvb
      have h2 : ∀ J x, |bilinearAvg T p₁ p₂ u v J x| ≤ |C| * |C'| := by
        intro J x
        rcases Nat.eq_zero_or_pos J with rfl | hJ
        · simpa [bilinearAvg] using mul_nonneg (abs_nonneg C) (abs_nonneg C')
        have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
        rw [bilinearAvg, abs_mul, abs_of_nonneg (inv_nonneg.2 hJ'.le), inv_mul_le_iff₀ hJ']
        calc _ ≤ ∑ n ∈ range J, |u (((T : X ≃ X) ^ p₁ n) x) * v (((T : X ≃ X) ^ p₂ n) x)| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ range J, |C| * |C'| := sum_le_sum fun n _ => by
              rw [abs_mul]
              exact mul_le_mul ((hC _).trans (le_abs_self _)) ((hC' _).trans (le_abs_self _))
                (abs_nonneg _) (abs_nonneg _)
          _ = _ := by simp
      exact ⟨|C| * |C'| + |C| * |C'|, fun x => (abs_sub _ _).trans (add_le_add (h2 K x) (h2 K' x))⟩
    have hDm : Measurable D := (hmeas K).sub (hmeas K')
    have hDsq : Integrable (fun x => D x ^ 2) (μ.restrict Y) := by
      obtain ⟨C, hC⟩ := hDb
      refine Integrable.of_bound (hDm.pow_const 2).aestronglyMeasurable (C ^ 2)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
    have h3 : ∀ x, |D x| ≤ (2 * η)⁻¹ * D x ^ 2 + η / 2 := by
      intro x
      have h4 : 0 ≤ (|D x| - η) ^ 2 := sq_nonneg _
      have h5 : |D x| * (2 * η) ≤ D x ^ 2 + η ^ 2 := by
        rw [← sq_abs (D x)]; nlinarith
      have h6 : |D x| ≤ (D x ^ 2 + η ^ 2) / (2 * η) := (le_div_iff₀ (by positivity)).2 h5
      refine h6.trans (le_of_eq ?_)
      field_simp
    calc ∫ x in Y, |D x| ∂μ ≤ ∫ x in Y, ((2 * η)⁻¹ * D x ^ 2 + η / 2) ∂μ :=
          integral_mono ((ha K).sub (ha K')).abs.integrableOn
            ((hDsq.const_mul _).add (integrable_const _)) h3
      _ = (2 * η)⁻¹ * ∫ x in Y, D x ^ 2 ∂μ + η / 2 * M := by
          rw [integral_add (hDsq.const_mul _) (integrable_const _), integral_const_mul,
            integral_const]
          simp [hM, Measure.real, mul_comm]
      _ ≤ (2 * η)⁻¹ * (η * ε / 2) + η / 2 * (M + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = ε / 2 := by rw [hη]; field_simp; ring
  -- the part outside the invariant set
  have hout : ∀ J ≥ K₁, ∫ x in Yᶜ, |bilinearAvg T p₁ p₂ u v J x| ∂μ ≤ ε / 4 := by
    intro J hJ
    refine le_trans ?_ (hK₁ J hJ)
    have hint : ∀ n, Integrable (fun x => |u (((T : X ≃ X) ^ p₁ n) x)| *
        |v (((T : X ≃ X) ^ p₂ n) x)|) μ := fun n => by
      simpa only [abs_mul] using (integrable_mul_zpow hT hu hub hvi (p₁ n) (p₂ n)).abs
    have h1 : ∀ n, ∫ x in Yᶜ, |u (((T : X ≃ X) ^ p₁ n) x)| * |v (((T : X ≃ X) ^ p₂ n) x)| ∂μ =
        ∫ x in Yᶜ, |u x| * |v (((T : X ≃ X) ^ (p₂ - p₁) n) x)| ∂μ := by
      intro n
      rw [← setIntegral_compl_comp_zpow hT hY hYinv
        (F := fun x => |u x| * |v (((T : X ≃ X) ^ (p₂ - p₁) n) x)|)
        (hu.abs.mul (hv.comp (measurable_zpow T _)).abs) (p₁ n)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      have h2 : (T : X ≃ X) ^ p₂ n = (T : X ≃ X) ^ (p₂ - p₁) n * (T : X ≃ X) ^ p₁ n := by
        rw [← zpow_add, Pi.sub_apply, sub_add_cancel]
      rw [h2, Equiv.Perm.coe_mul, Function.comp_apply]
    have h3 : ∫ x in Yᶜ, |bilinearAvg T p₁ p₂ u v J x| ∂μ ≤ ∫ x in Yᶜ, (J : ℝ)⁻¹ *
        ∑ n ∈ range J, |u (((T : X ≃ X) ^ p₁ n) x)| * |v (((T : X ≃ X) ^ p₂ n) x)| ∂μ := by
      refine integral_mono (ha J).abs.integrableOn
        ((integrable_finsetSum _ fun n _ => (hint n)).const_mul _).integrableOn fun x => ?_
      simp only [bilinearAvg]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg J))]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
        (inv_nonneg.2 (Nat.cast_nonneg J))
      exact sum_congr rfl fun n _ => abs_mul _ _
    refine h3.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_finsetSum _ fun n _ => (hint n).integrableOn]
    simp only [h1]
  have hD := ((ha K).sub (ha K')).abs
  have hsplit : ∫ x, |bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x| ∂μ =
      ∫ x in Y, |bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x| ∂μ +
      ∫ x in Yᶜ, |bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x| ∂μ :=
    (integral_add_compl hY hD).symm
  have hcompl : ∫ x in Yᶜ, |bilinearAvg T p₁ p₂ u v K x - bilinearAvg T p₁ p₂ u v K' x| ∂μ ≤
      ∫ x in Yᶜ, |bilinearAvg T p₁ p₂ u v K x| ∂μ +
        ∫ x in Yᶜ, |bilinearAvg T p₁ p₂ u v K' x| ∂μ := by
    rw [← integral_add (ha K).abs.integrableOn (ha K').abs.integrableOn]
    exact integral_mono hD.integrableOn ((ha K).abs.add (ha K').abs).integrableOn
      fun x => abs_sub _ _
  have h1 := hout K (le_trans (le_max_left _ _) hK)
  have h2 := hout K' (le_trans (le_max_left _ _) hK')
  rw [hsplit]
  linarith

end MathlibExt.Dynamics.PolynomialAverages
