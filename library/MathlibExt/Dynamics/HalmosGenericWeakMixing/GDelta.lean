/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Defs

/-!
# Weak mixing is a `G_δ` condition

On a standard Borel probability space, the weakly mixing automorphisms form a countable
intersection of open sets in the weak topology.
-/

@[expose] public section

-- The frozen namespace of the wanted statement repeats `Dynamics`.
set_option linter.dupNamespace false

namespace MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
namespace Dynamics
namespace HalmosGenericWeakMixingProblem

open MeasureTheory Filter Topology
open scoped symmDiff ENNReal

variable {X : Type*} [MeasurableSpace X]

/-! ### Correlations and Cesàro averages -/

-- The correlation defect $m(T^{-k}(A) \cap B) - m(A) m(B)$.
private noncomputable def corr (m : Measure X) (T : Automorphism m) (A B : Set X) (k : ℕ) :
    ℝ :=
  m.real ((T.toEquiv : X → X)^[k] ⁻¹' A ∩ B) - m.real A * m.real B

-- The Cesàro average of the first `n` terms of a real sequence.
private noncomputable def ces (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, u k) / n

private theorem ces_mono {u v : ℕ → ℝ} (h : ∀ k, u k ≤ v k) (n : ℕ) : ces u n ≤ ces v n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => h k) n.cast_nonneg

private theorem ces_nonneg {u : ℕ → ℝ} (h : ∀ k, 0 ≤ u k) (n : ℕ) : 0 ≤ ces u n :=
  div_nonneg (Finset.sum_nonneg fun k _ => h k) n.cast_nonneg

private theorem ces_add_const_le {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ces (fun k => u k + c) n ≤ ces u n + c := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ces, hc]
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [ces, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hn', le_refl]

-- Cauchy–Schwarz: the average of $|u_k|$ is at most the square root of the average of $u_k^2$.
private theorem ces_abs_le_sqrt (u : ℕ → ℝ) (n : ℕ) :
    ces (fun k => |u k|) n ≤ √(ces (fun k => u k ^ 2) n) := by
  apply Real.le_sqrt_of_sq_le
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [ces]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := fun k => |u k|)
  simp only [sq_abs, Finset.card_range] at h
  unfold ces
  rw [div_pow, sq (n : ℝ), ← div_div, div_le_div_iff_of_pos_right hn', div_le_iff₀ hn']
  linarith

private theorem abs_corr_le_one {m : Measure X} [IsProbabilityMeasure m] (T : Automorphism m)
    (A B : Set X) (k : ℕ) : |corr m T A B k| ≤ 1 := by
  unfold corr
  have hp0 : 0 ≤ m.real ((T.toEquiv : X → X)^[k] ⁻¹' A ∩ B) := measureReal_nonneg
  have hp1 : m.real ((T.toEquiv : X → X)^[k] ⁻¹' A ∩ B) ≤ 1 := measureReal_le_one
  have ha0 : 0 ≤ m.real A := measureReal_nonneg
  have ha1 : m.real A ≤ 1 := measureReal_le_one
  have hb0 : 0 ≤ m.real B := measureReal_nonneg
  have hb1 : m.real B ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ha0 hb0, mul_le_mul ha1 hb1 hb0 zero_le_one]

private theorem corr_sq_le_abs {m : Measure X} [IsProbabilityMeasure m] (T : Automorphism m)
    (A B : Set X) (k : ℕ) : corr m T A B k ^ 2 ≤ |corr m T A B k| := by
  rw [← sq_abs, sq]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_corr_le_one T A B k)

-- Correlations move by at most twice the measure of the symmetric differences of the sets.
private theorem abs_corr_sub_le {m : Measure X} [IsProbabilityMeasure m] (T : Automorphism m)
    {A B E F : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (hF : MeasurableSet F) (k : ℕ) :
    |corr m T A B k - corr m T E F k| ≤ 2 * (m.real (A ∆ E) + m.real (B ∆ F)) := by
  set f : X → X := (T.toEquiv : X → X)^[k] with hf
  have hfm : Measurable f := T.measurable.iterate k
  have h1 : |m.real (f ⁻¹' A ∩ B) - m.real (f ⁻¹' E ∩ F)| ≤
      m.real (A ∆ E) + m.real (B ∆ F) := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff ((hfm hA).inter hB).nullMeasurableSet
      ((hfm hE).inter hF).nullMeasurableSet).trans ?_
    have hsub : (f ⁻¹' A ∩ B) ∆ (f ⁻¹' E ∩ F) ⊆ f ⁻¹' (A ∆ E) ∪ B ∆ F := by
      intro x
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
      tauto
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_def, hf, T.measure_preimage_iterate, ← measureReal_def]
  have h2 := abs_measureReal_sub_le_measureReal_symmDiff (μ := m) hA.nullMeasurableSet
    hE.nullMeasurableSet
  have h3 := abs_measureReal_sub_le_measureReal_symmDiff (μ := m) hB.nullMeasurableSet
    hF.nullMeasurableSet
  have hb0 : 0 ≤ m.real B := measureReal_nonneg
  have hb1 : m.real B ≤ 1 := measureReal_le_one
  have he0 : 0 ≤ m.real E := measureReal_nonneg
  have he1 : m.real E ≤ 1 := measureReal_le_one
  have h4 : |m.real A * m.real B - m.real E * m.real F| ≤
      |m.real A - m.real E| + |m.real B - m.real F| := by
    have : m.real A * m.real B - m.real E * m.real F =
        (m.real A - m.real E) * m.real B + m.real E * (m.real B - m.real F) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hb0]
      exact mul_le_of_le_one_right (abs_nonneg _) hb1
    · rw [abs_mul, abs_of_nonneg he0]
      exact mul_le_of_le_one_left (abs_nonneg _) he1
  unfold corr
  rw [← hf]
  have h5 := abs_sub (m.real (f ⁻¹' A ∩ B) - m.real (f ⁻¹' E ∩ F))
    (m.real A * m.real B - m.real E * m.real F)
  have : m.real (f ⁻¹' A ∩ B) - m.real A * m.real B - (m.real (f ⁻¹' E ∩ F) -
      m.real E * m.real F) = m.real (f ⁻¹' A ∩ B) - m.real (f ⁻¹' E ∩ F) -
      (m.real A * m.real B - m.real E * m.real F) := by ring
  rw [this]
  linarith

/-! ### Continuity in the weak topology -/

-- With $D = S^{-1}(A)$: $m(T^{-1}(A) \mathbin{\triangle} S^{-1}(A))$
-- $= m(T(D) \mathbin{\triangle} S(D))$.
private theorem measure_preimage_symmDiff_eq {m : Measure X} (S T : Automorphism m)
    (A : Set X) :
    m (((T.toEquiv : X → X) ⁻¹' A) ∆ ((S.toEquiv : X → X) ⁻¹' A)) =
      m (((T.toEquiv : X → X) '' ((S.toEquiv : X → X) ⁻¹' A)) ∆
        ((S.toEquiv : X → X) '' ((S.toEquiv : X → X) ⁻¹' A))) := by
  rw [← T.measure_image, Set.image_symmDiff T.toEquiv.injective,
    Set.image_preimage_eq A T.toEquiv.surjective,
    Set.image_preimage_eq A S.toEquiv.surjective, symmDiff_comm]

-- Near $S$, the preimages $T^{-n}(A)$ and $S^{-n}(A)$ are close in measure.
private theorem eventually_measure_iterate_symmDiff_lt {m : Measure X} (S : Automorphism m)
    (n : ℕ) : ∀ A : Set X, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ T in 𝓝 S, m (((T.toEquiv : X → X)^[n] ⁻¹' A) ∆ ((S.toEquiv : X → X)^[n] ⁻¹' A)) <
        ENNReal.ofReal ε := by
  induction n with
  | zero =>
    intro A _ ε hε
    simpa using hε
  | succ n ih =>
    intro A hA ε hε
    have hD : MeasurableSet ((S.toEquiv : X → X) ⁻¹' A) := S.measurable hA
    have h1 := ih _ hD (ε / 2) (half_pos hε)
    have h2 : ∀ᶠ T in 𝓝 S, m (((T.toEquiv : X → X) '' ((S.toEquiv : X → X) ⁻¹' A)) ∆
        ((S.toEquiv : X → X) '' ((S.toEquiv : X → X) ⁻¹' A))) < ENNReal.ofReal (ε / 2) :=
      (isOpen_setOf_measure_image_symmDiff_lt S hD (ε / 2)).mem_nhds (by simp [hε])
    filter_upwards [h1, h2] with T hT1 hT2
    rw [Function.iterate_succ', Function.iterate_succ', Set.preimage_comp, Set.preimage_comp]
    calc _ ≤ m (((T.toEquiv : X → X)^[n] ⁻¹' ((T.toEquiv : X → X) ⁻¹' A)) ∆
          ((T.toEquiv : X → X)^[n] ⁻¹' ((S.toEquiv : X → X) ⁻¹' A))) +
          m (((T.toEquiv : X → X)^[n] ⁻¹' ((S.toEquiv : X → X) ⁻¹' A)) ∆
          ((S.toEquiv : X → X)^[n] ⁻¹' ((S.toEquiv : X → X) ⁻¹' A))) :=
          measure_symmDiff_le _ _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        refine ENNReal.add_lt_add ?_ hT1
        rw [← Set.preimage_symmDiff, T.measure_preimage_iterate,
          measure_preimage_symmDiff_eq S T A]
        exact hT2
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

-- For fixed $n$, $A$ and $B$, the map $T \mapsto m(T^{-n}(A) \cap B)$ is continuous.
private theorem continuous_measureReal_iterate_inter {m : Measure X} [IsFiniteMeasure m]
    (n : ℕ) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Continuous fun T : Automorphism m => m.real ((T.toEquiv : X → X)^[n] ⁻¹' A ∩ B) := by
  refine continuous_iff_continuousAt.2 fun S => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [eventually_measure_iterate_symmDiff_lt S n A hA ε hε] with T hT
  rw [Real.dist_eq]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    ((T.measurable.iterate n hA).inter hB).nullMeasurableSet
    ((S.measurable.iterate n hA).inter hB).nullMeasurableSet).trans_lt ?_
  rw [← Set.inter_symmDiff_distrib_right]
  exact (measureReal_mono Set.inter_subset_left).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hT)

-- The Cesàro averages of squared correlations depend continuously on the automorphism.
private theorem isOpen_setOf_ces_sq_lt {m : Measure X} [IsFiniteMeasure m] {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) (r : ℝ) :
    IsOpen {T : Automorphism m | ces (fun k => corr m T A B k ^ 2) n < r} :=
  isOpen_lt ((continuous_finsetSum _ fun k _ =>
    ((continuous_measureReal_iterate_inter k hA hB).sub continuous_const).pow 2).div_const _)
    continuous_const

/-! ### Existence of the limit, by the mean ergodic theorem -/

-- The $L^2$ identity: Cesàro averages of $\mu(S^{-k}(E) \cap F)$ are inner products of the
-- ergodic averages of $1_E$ with $1_F$, so they converge by von Neumann's theorem.
private theorem exists_tendsto_ces_measureReal {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {S : Y → Y} (hS : MeasurePreserving S μ μ)
    {E F : Set Y} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    ∃ L, Tendsto (ces fun k => μ.real (S^[k] ⁻¹' E ∩ F)) atTop (𝓝 L) := by
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ S hS).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hiter : ∀ k, (⇑U)^[k] (indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)) =
      indicatorConstLp 2 (hS.measurable.iterate k hE) (measure_ne_top μ _) 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      exact Lp.indicatorConstLp_compMeasurePreserving _ _ _ hS
  have h := (U.tendsto_birkhoffAverage_orthogonalProjection hU
    (indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ))).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := indicatorConstLp 2 hF (measure_ne_top μ F) (1 : ℝ)))
  refine ⟨_, h.congr fun N => ?_⟩
  simp only [birkhoffAverage, birkhoffSum, id, hiter, real_inner_smul_left, sum_inner,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, ces, div_eq_inv_mul]

private theorem measureReal_prod_iterate {m : Measure X} [SFinite m] (f : X → X) (k : ℕ)
    (A B : Set X) : (m.prod m).real ((Prod.map f f)^[k] ⁻¹' (A ×ˢ A) ∩ B ×ˢ B) =
      m.real (f^[k] ⁻¹' A ∩ B) ^ 2 := by
  rw [Prod.map_iterate, Set.preimage_prod_map_prod, Set.prod_inter_prod, measureReal_def,
    Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]

-- The Cesàro averages of squared correlations converge.
private theorem exists_tendsto_ces_corr_sq {m : Measure X} [IsProbabilityMeasure m]
    (T : Automorphism m) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ L, Tendsto (ces fun k => corr m T A B k ^ 2) atTop (𝓝 L) := by
  obtain ⟨L₁, h₁⟩ := exists_tendsto_ces_measureReal
    (T.measurePreserving.prod T.measurePreserving) (hA.prod hA) (hB.prod hB)
  obtain ⟨L₂, h₂⟩ := exists_tendsto_ces_measureReal T.measurePreserving hA hB
  have h₃ : Tendsto (ces fun _ => (1 : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [ces, hN']
  set c := m.real A * m.real B
  refine ⟨_, ((h₁.sub (h₂.const_mul (2 * c))).add (h₃.const_mul (c ^ 2))).congr fun N => ?_⟩
  simp only [ces, corr, measureReal_prod_iterate]
  rw [mul_div_assoc', mul_div_assoc', ← sub_div, ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Weakly mixing automorphisms form a $G_\delta$ set.** Let $X$ be a standard Borel space and
$m$ a probability measure on $X$. In the weak topology on the automorphisms of $(X, m)$, the set
of weakly mixing automorphisms is a countable intersection of open sets. -/
theorem isGδ_setOf_isWeaklyMixing [StandardBorelSpace X] (m : Measure X)
    [IsProbabilityMeasure m] : IsGδ {T : Automorphism m | IsWeaklyMixing m T} := by
  obtain ⟨𝒜, h𝒜c, h𝒜⟩ := exists_countable_measureDense m
  have : Countable 𝒜 := h𝒜c.to_subtype
  -- `T` is in `G` when, for all $E, F$ in the dense family and every $j$, some Cesàro average
  -- of squared correlations of index at least $j$ is below $1 / (j + 1)$.
  let G : Set (Automorphism m) := ⋂ p : 𝒜 × 𝒜 × ℕ, ⋃ N : ℕ,
    {T | ces (fun k => corr m T p.1 p.2.1 k ^ 2) (N + p.2.2) < 1 / (p.2.2 + 1)}
  suffices hEq : {T : Automorphism m | IsWeaklyMixing m T} = G by
    rw [hEq]
    exact IsGδ.iInter fun p => (isOpen_iUnion fun N => isOpen_setOf_ces_sq_lt
      (h𝒜.measurable _ p.1.2) (h𝒜.measurable _ p.2.1.2) _ _).isGδ
  ext T
  simp only [G, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · rintro hT ⟨⟨E, hE⟩, ⟨F, hF⟩, j⟩
    have h : Tendsto (ces fun k => |corr m T E F k|) atTop (𝓝 0) :=
      hT E F (h𝒜.measurable E hE) (h𝒜.measurable F hF)
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (j + 1) by positivity)))
    exact ⟨M, (ces_mono (fun k => corr_sq_le_abs T E F k) _).trans_lt (hM _ (by omega))⟩
  · intro hT
    -- Squared correlations of the dense family average to zero.
    have hsq : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, Tendsto (ces fun k => corr m T E F k ^ 2) atTop (𝓝 0) := by
      intro E hE F hF
      obtain ⟨L, hL⟩ := exists_tendsto_ces_corr_sq T (h𝒜.measurable E hE) (h𝒜.measurable F hF)
      choose N hN using fun j => hT (⟨E, hE⟩, ⟨F, hF⟩, j)
      have hsub : Tendsto (fun j => N j + j) atTop atTop :=
        tendsto_atTop_mono (fun j => Nat.le_add_left j (N j)) tendsto_id
      have hle : L ≤ 0 := le_of_tendsto_of_tendsto (hL.comp hsub)
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun j => (hN j).le)
      have hge : 0 ≤ L := ge_of_tendsto' hL fun n => ces_nonneg (fun k => sq_nonneg _) n
      rwa [le_antisymm hle hge] at hL
    -- Hence, by Cauchy–Schwarz, so do their absolute values.
    have habs : ∀ E ∈ 𝒜, ∀ F ∈ 𝒜, Tendsto (ces fun k => |corr m T E F k|) atTop (𝓝 0) := by
      intro E hE F hF
      have h := (Real.continuous_sqrt.tendsto 0).comp (hsq E hE F hF)
      rw [Real.sqrt_zero] at h
      exact squeeze_zero (fun n => ces_nonneg (fun k => abs_nonneg _) n)
        (fun n => ces_abs_le_sqrt _ n) h
    -- Approximate arbitrary measurable sets by members of the dense family.
    intro A B hA hB
    change Tendsto (ces fun k => |corr m T A B k|) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨E, hE, hAE⟩ := h𝒜.approx A hA (measure_ne_top m A) (ε / 8) (by positivity)
    obtain ⟨F, hF, hBF⟩ := h𝒜.approx B hB (measure_ne_top m B) (ε / 8) (by positivity)
    have hδA : m.real (A ∆ E) < ε / 8 := ENNReal.toReal_lt_of_lt_ofReal hAE
    have hδB : m.real (B ∆ F) < ε / 8 := ENNReal.toReal_lt_of_lt_ofReal hBF
    have hδ : 0 ≤ 2 * (m.real (A ∆ E) + m.real (B ∆ F)) := by positivity
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (habs E hE F hF) (ε / 2) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    have h1 := hM n hn
    have h2 : ces (fun k => |corr m T A B k|) n ≤
        ces (fun k => |corr m T E F k|) n + 2 * (m.real (A ∆ E) + m.real (B ∆ F)) := by
      refine (ces_mono (fun k => ?_) n).trans (ces_add_const_le hδ n)
      have := abs_corr_sub_le T hA hB (h𝒜.measurable E hE) (h𝒜.measurable F hF) k
      have := abs_sub_abs_le_abs_sub (corr m T A B k) (corr m T E F k)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ces_nonneg (fun k => abs_nonneg _) n)] at h1 ⊢
    linarith

end HalmosGenericWeakMixingProblem
end Dynamics

end MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
