/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.BoxRiemannExhaustion
import Mathlib.MeasureTheory.Measure.Real

open Filter Set BoxIntegral BoxRiemannExhaustion MeasureTheory
open scoped Topology

local notation "RI" => IntegrationParams.Riemann
local notation "vol" => BoxAdditiveMap.volume

-- Lebl II, Exercise 10.1.12: on a closed cover both integrability and convergence follow from
-- eventual equality; no separate bound on f is needed for these nondegenerate boxes.
example {ι : Type*} [Fintype ι] (I : Box ι) (J : ℕ →o Box ι) {f : (ι → ℝ) → ℝ}
    (hs : ∀ n, J n ≤ I) (hc : Box.Icc I ⊆ ⋃ n, Box.Icc (J n))
    (hi : ∀ n, BoxIntegral.Integrable (J n) RI f vol) :
    BoxIntegral.Integrable I RI f vol ∧
      Tendsto (fun n => integral (J n) RI f vol) atTop (𝓝 (integral I RI f vol)) := by
  have h : ∀ᶠ n in atTop, Box.Icc (J n) = Box.Icc I := eventually_eq_of_closed_cover
    I.lower_le_upper (fun i j hij => Box.le_iff_Icc.mp (J.monotone hij))
    (fun i => Box.le_iff_Icc.mp (hs i)) hc
  have he : ∀ᶠ n in atTop, J n = I := h.mono fun n hn =>
    le_antisymm (hs n) (Box.le_iff_Icc.mpr hn.ge)
  obtain ⟨n, hn⟩ := he.exists
  refine ⟨hn ▸ hi n, Filter.EventuallyEq.tendsto ?_⟩
  exact he.mono (fun _ hn => congrArg (fun B => integral B RI f vol) hn)

-- A flat rectangle causes no exception to the closed-cover stabilization claim.
example {u v : ℕ → ℝ × ℝ} (hm : Monotone (fun n => Icc (u n) (v n)))
    (hs : ∀ n, Icc (u n) (v n) ⊆ Icc (0, 0) (1, 0))
    (hc : Icc (0, 0) (1, 0) ⊆ ⋃ n, Icc (u n) (v n)) :
    ∀ᶠ n in atTop, Icc (u n) (v n) = Icc (0, 0) (1, 0) := by
  have hab : ((0, 0) : ℝ × ℝ) ≤ (1, 0) := by constructor <;> norm_num
  exact eventually_eq_of_closed_cover hab hm hs hc

-- On an interior exhaustion the limit still exists when every smaller closed box misses
-- both endpoints. Use the pin's strictly interior construction, not an eventually constant cover.
example (I : Box (Fin 1)) {f : (Fin 1 → ℝ) → ℝ} (hb : ∃ C, ∀ x ∈ Box.Icc I, |f x| ≤ C)
    (hi : ∀ B : Box (Fin 1), Box.Icc B ⊆ Box.Ioo I → BoxIntegral.Integrable B RI f vol) :
    ∃ J : ℕ →o Box (Fin 1), (∀ n, Box.Icc (J n) ⊆ Box.Ioo I) ∧
      BoxIntegral.Integrable I RI f vol ∧
      Tendsto (fun n => integral (J n) RI f vol) atTop (𝓝 (integral I RI f vol)) := by
  obtain ⟨J, hint, hl, hu⟩ := I.exists_seq_mono_tendsto
  refine ⟨J, hint, integrable_tendsto_of_interior_cover J.monotone
    (fun n => Box.le_iff_Icc.mpr ((hint n).trans I.Ioo_subset_Icc)) ?_ hb (fun n => hi _ (hint n))⟩
  exact (Box.iUnion_Ioo_of_tendsto J.monotone hl hu).ge

-- For the constant one, the error is exactly the omitted volume, even for a proper subbox.
example {ι : Type*} [Fintype ι] (I K : Box ι) (hK : K ≤ I) :
    |integral I RI (fun _ => (1 : ℝ)) vol - integral K RI (fun _ => (1 : ℝ)) vol| =
      volume.real ((I : Set (ι → ℝ)) \ K) := by
  have h : (K : Set (ι → ℝ)) ⊆ I := Box.coe_subset_coe.mpr hK
  have hf : volume (I : Set (ι → ℝ)) ≠ ⊤ :=
    measure_ne_top_of_subset I.coe_subset_Icc I.isCompact_Icc.measure_lt_top.ne
  have H := integral_subbox_error hK (BoxIntegral.integrable_const (1 : ℝ))
    (C := 1) (fun _ _ => by simp)
  refine le_antisymm (by simpa only [one_mul] using H) ?_
  rw [measureReal_sdiff h K.measurableSet_coe hf,
    BoxIntegral.integral_const, BoxIntegral.integral_const]
  change volume.real _ - volume.real _ ≤ |volume.toBoxAdditive I • (1 : ℝ) -
    volume.toBoxAdditive K • (1 : ℝ)|
  simp only [Measure.toBoxAdditive_apply, smul_eq_mul, mul_one]; exact le_abs_self _
