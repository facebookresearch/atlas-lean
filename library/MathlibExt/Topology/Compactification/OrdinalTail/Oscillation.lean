/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Cap
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-!
# Oscillation of a continuous metric observation on an ordinal tail
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

variable {M : Type*} [PseudoMetricSpace M]

/-- **Every positive oscillation tolerance holds on a tail at uncountable cofinality.**
For any continuous map from the ordinals below an ordinal of uncountable cofinality into a
pseudometric space, and every positive tolerance, there is a final segment on which the
distance between any two images is strictly less than that tolerance.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem small_tail (cof : ℵ₀ < o.cof) (f : C(Iio o, M)) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : Iio o, ∀ x ≥ a, ∀ y ≥ a, dist (f x) (f y) < ε := by
  classical
  have lim := one_lt_cof_iff.mp (one_lt_aleph0.trans cof)
  by_contra! bad
  choose x hx y hy gap using bad
  let b : ℕ → Iio o := Nat.rec ⟨0, lim.pos⟩ (fun _ a => max (x a) (y a))
  have step (n : ℕ) : b n ≤ b (n+1) := (hx _).trans (le_max_left ..)
  let s := ⨆ n, (b n).val
  have lt : s < o := Ordinal.lift_iSup_lt_of_lt_cof (by simpa using cof) fun n => (b n).property
  let t : Iio o := ⟨s, lt⟩
  have L : Tendsto (fun n => (b n).val) atTop (𝓝 s) := tendsto_atTop_ciSup
    (monotone_nat_of_le_succ (fun n => show (b n).val ≤ (b (n+1)).val from step n))
    ⟨o, forall_mem_range.mpr (fun n => (b n).property.le)⟩
  have R := L.comp (tendsto_add_atTop_nat 1)
  have X : Tendsto (fun n => x (b n)) atTop (𝓝 t) := tendsto_subtype_rng.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le L R (fun n => hx (b n)) (fun n => le_max_left ..))
  have Y : Tendsto (fun n => y (b n)) atTop (𝓝 t) := tendsto_subtype_rng.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le L R (fun n => hy (b n)) (fun n => le_max_right ..))
  have d := (f.continuous.continuousAt.tendsto.comp X).dist
    (f.continuous.continuousAt.tendsto.comp Y)
  have e : ε ≤ dist (f t) (f t) := ge_of_tendsto d (Eventually.of_forall fun n => gap (b n))
  exact pos.not_ge (by simpa using e)

end Topology.OrdinalTail
