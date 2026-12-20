/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.HalmosGenericWeakMixing.Defs
public import MathlibExt.Dynamics.RokhlinLemma
public import MathlibExt.MeasureTheory.Measure.Atomless

/-!
# Basic properties of weakly mixing automorphisms

A weakly mixing automorphism is ergodic, every conjugate of it is weakly mixing, and on an
atomless standard probability space it is aperiodic.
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

-- Nonnegative terms whose Cesàro means tend to `0` cannot all be at least a fixed positive
-- constant along the multiples of a positive integer `n`.
private theorem cesaro_false {f : ℕ → ℝ}
    (h : Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, f k) / (N : ℝ)) atTop (𝓝 0))
    (hf : ∀ k, 0 ≤ f k) {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (hfc : ∀ j, c ≤ f (n * j)) : False := by
  have hsub : Tendsto (fun M : ℕ => n * M) atTop atTop :=
    tendsto_atTop_mono (fun M => Nat.le_mul_of_pos_left M hn) tendsto_id
  have h2 : Tendsto (fun M : ℕ => (∑ k ∈ Finset.range (n * M), f k) / ((n * M : ℕ) : ℝ))
      atTop (𝓝 0) := h.comp hsub
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlow : ∀ᶠ M : ℕ in atTop,
      c / n ≤ (∑ k ∈ Finset.range (n * M), f k) / ((n * M : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hsum : (M : ℝ) * c ≤ ∑ k ∈ Finset.range (n * M), f k := by
      calc (M : ℝ) * c = ∑ _j ∈ Finset.range M, c := by simp
        _ ≤ ∑ j ∈ Finset.range M, f (n * j) := Finset.sum_le_sum fun j _ => hfc j
        _ = ∑ k ∈ (Finset.range M).image (n * ·), f k := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left hn hab
        _ ≤ ∑ k ∈ Finset.range (n * M), f k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
            obtain ⟨j, hj, rfl⟩ := hk
            exact Nat.mul_lt_mul_of_pos_left hj hn
          · intro k _ _
            exact hf k
    have hnM : (0 : ℝ) < ((n * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hn hM)
    rw [le_div_iff₀ hnM]
    push_cast
    calc c / n * (n * M) = M * c := by field_simp
      _ ≤ _ := hsum
  have h3 := ge_of_tendsto h2 hlow
  have h4 : 0 < c / n := div_pos hc (Nat.cast_pos.mpr hn)
  linarith

/-- **Weak mixing implies ergodicity.** A weakly mixing automorphism $T$ of a probability space
$(X, m)$ is ergodic: every measurable set $A$ with $T^{-1}(A) = A$ has measure $0$ or $1$. -/
theorem IsWeaklyMixing.ergodic {m : Measure X} [IsProbabilityMeasure m] {T : Automorphism m}
    (hT : IsWeaklyMixing m T) : Ergodic (T.toEquiv : X → X) m := by
  refine Ergodic.of_preimage_eq T.measurePreserving ?_
  intro s hs hinv
  have hiter : ∀ k, (T.toEquiv : X → X)^[k] ⁻¹' s = s := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
  have h := hT s s hs hs
  simp only [hiter, Set.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have h' : Tendsto (fun n : ℕ => (n : ℝ) * |(m s).toReal - (m s).toReal * (m s).toReal| / n)
      atTop (𝓝 |(m s).toReal - (m s).toReal * (m s).toReal|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_div_cancel_left₀ _ hn').symm
  have hc := tendsto_nhds_unique h' h
  rw [abs_eq_zero, sub_eq_zero] at hc
  rw [eventuallyEmptyOrUniv_iff']
  rcases eq_or_ne (m s).toReal 0 with h0 | h0
  · left
    rw [ae_eq_empty]
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top m s)
  · right
    have h1 : (m s).toReal = 1 := mul_left_cancel₀ h0 (hc.symm.trans (mul_one _).symm)
    rw [ae_eq_univ, prob_compl_eq_zero_iff hs]
    exact (ENNReal.toReal_eq_one_iff _).mp h1

/-- **Conjugates of weakly mixing automorphisms.** If $T$ is a weakly mixing automorphism of
$(X, m)$, then so is $R T R^{-1}$ for every automorphism $R$ of $(X, m)$. -/
theorem IsWeaklyMixing.conj {m : Measure X} {T : Automorphism m} (hT : IsWeaklyMixing m T)
    (R : Automorphism m) : IsWeaklyMixing m (Automorphism.conj R T) := by
  intro A B hA hB
  refine (hT _ _ (R.measurable hA) (R.measurable hB)).congr fun n => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hset : ((Automorphism.conj R T).toEquiv : X → X)^[k] ⁻¹' A ∩ B =
      (R.symm.toEquiv : X → X) ⁻¹' ((T.toEquiv : X → X)^[k] ⁻¹' ((R.toEquiv : X → X) ⁻¹' A) ∩
        (R.toEquiv : X → X) ⁻¹' B) := by
    ext x
    simp [Automorphism.iterate_conj]
  rw [hset, R.symm.measure_preimage, R.measure_preimage A, R.measure_preimage B]

/-- **Weak mixing implies aperiodicity.** On a standard Borel space with an atomless
probability measure $m$, a weakly mixing automorphism $T$ is aperiodic: the set of points
$x$ with $T^k(x) = x$ for some $k \ge 1$ has measure $0$. -/
theorem IsWeaklyMixing.isAperiodic [StandardBorelSpace X] {m : Measure X}
    [IsProbabilityMeasure m] (hA : IsAtomless m) {T : Automorphism m}
    (hT : IsWeaklyMixing m T) :
    RokhlinLemmaWanted.Dynamics.IsAperiodic (T.toEquiv : X → X) m := by
  unfold RokhlinLemmaWanted.Dynamics.IsAperiodic
  have hsub : Function.periodicPts (T.toEquiv : X → X) ⊆
      ⋃ n : ℕ, {x | (T.toEquiv : X → X)^[n + 1] x = x} := by
    rintro x ⟨n, hn, hx⟩
    refine Set.mem_iUnion.2 ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hn]
    exact hx
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  by_contra hpos
  set P := {x | (T.toEquiv : X → X)^[n + 1] x = x} with hPdef
  have hPm : MeasurableSet P := measurableSet_eq_fun (T.measurable.iterate _) measurable_id
  obtain ⟨A, hAP, hAm, hmA⟩ :=
    isAtomless_exists_subset_measure_eq hA hPm (ENNReal.half_le_self (a := m P))
  -- Every point of `P` is fixed by `T^[(n + 1) * j]`, so `A ⊆ P` is invariant under it.
  have hfix : ∀ j, ∀ x ∈ P, (T.toEquiv : X → X)^[(n + 1) * j] x = x := by
    intro j x hx
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hx j
  have hinvA : ∀ j, (T.toEquiv : X → X)^[(n + 1) * j] ⁻¹' A = A := by
    intro j
    ext x
    simp only [Set.mem_preimage]
    constructor
    · intro hx
      have hy := hfix j _ (hAP hx)
      rw [(T.toEquiv.injective.iterate ((n + 1) * j)) hy] at hx
      exact hx
    · intro hx
      rw [hfix j x (hAP hx)]
      exact hx
  have hApos : 0 < (m A).toReal := by
    rw [hmA]
    exact ENNReal.toReal_pos (ENNReal.half_pos hpos).ne' (ENNReal.div_ne_top (measure_ne_top _ _)
      (by norm_num))
  have hAlt : (m A).toReal < 1 := by
    have hlt : m A < 1 := by
      rw [hmA]
      exact (ENNReal.half_lt_self hpos (measure_ne_top _ _)).trans_le prob_le_one
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt
  have hc : 0 < |(m A).toReal - (m A).toReal * (m A).toReal| :=
    abs_pos_of_pos (by nlinarith)
  refine cesaro_false (hT A A hAm hAm) (fun k => abs_nonneg _) (by omega : 0 < n + 1) hc
    fun j => ?_
  simp only [hinvA, Set.inter_self, le_refl]

end HalmosGenericWeakMixingProblem
end Dynamics

end MathlibExt.Dynamics.HalmosGenericWeakMixingWanted
