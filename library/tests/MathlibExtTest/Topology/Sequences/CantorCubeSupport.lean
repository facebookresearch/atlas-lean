/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sequences.CantorCubeSupport

/-! # Boundary cases for convergence in the binary cube -/

open Set Filter Topology CantorCubeSupport
namespace CantorCubeSupportTest

-- For a countable index set, every point (not just a dense family) is a sequential limit.
example (ι : Type*) [Countable ι] :
    seqClosure {x : ι → Bool | (x ⁻¹' {true}).Finite} = univ := by
  rw [(closures ι).2]; exact eq_univ_of_forall fun x => to_countable _

-- For an uncountable index set, no countable selection of finite-support points has the
-- all-ones point in its ordinary closure, despite density of all finite-support points.
example (ι : Type*) [Uncountable ι] (A : Set (ι → Bool)) (hA : A.Countable)
    (hfin : ∀ x ∈ A, (x ⁻¹' {true}).Finite) : (fun _ => true) ∉ closure A := by
  let J := ⋃ x ∈ A, x ⁻¹' {true}
  have hc : J.Countable := hA.biUnion fun x hx => (hfin x hx).countable
  have outside : ∃ i, i ∉ J := by
    by_contra! hall
    exact not_countable (countable_univ_iff.mp (eq_univ_of_forall hall ▸ hc))
  obtain ⟨i, hi⟩ := outside
  have miss (x : ι → Bool) (hx : x ∈ A) : x i ≠ true := fun h => hi (mem_biUnion hx h)
  have sub : A ⊆ (fun x : ι → Bool => x i) ⁻¹' {false} := by
    intro x hx; cases e : x i with
    | false => exact e
    | true => exact (miss x hx e).elim
  intro h; exact Bool.noConfusion ((closure_minimal sub (isClosed_singleton.preimage
    (continuous_apply i))) h : true = false)

private noncomputable def discreteDetector {J : Type*} (x : J → Bool) : Bool := by
  classical exact decide (x ∉ countablePart J)

-- With the discrete two-point target, even sequential continuity fails: entire uncountable
-- rows escape to infinity in the first coordinate, while every fixed coordinate becomes zero.
example (D : Type*) [Uncountable D] :
    ∃ u : ℕ → (ℕ × D → Bool), (∀ n, u n ∉ countablePart (ℕ × D)) ∧
      Tendsto u atTop (𝓝 (fun _ => false)) ∧
      ¬ SeqContinuous (discreteDetector (J := ℕ × D)) := by
  classical
  let u (n : ℕ) (p : ℕ × D) := decide (p.1 = n)
  have row (n : ℕ) : u n ∉ countablePart _ := by
    intro h; let g (i : D) : (u n ⁻¹' {true}) := ⟨(n, i), by simp [u]⟩
    have : Countable (u n ⁻¹' {true}) := h
    exact not_countable (show Countable D from Function.Injective.countable (f := g)
      fun _ _ eq => congrArg (fun z : (u n ⁻¹' {true}) => z.val.2) eq)
  have lim : Tendsto u atTop (𝓝 (fun _ => false)) := by
    apply tendsto_pi_nhds.mpr; rintro ⟨k, i⟩; apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop k] with n hn; simp [u, hn.ne]
  refine ⟨u, row, lim, fun h => ?_⟩
  have he := h lim
  have eq : discreteDetector (fun _ : ℕ × D => false) = false := by
    simp [discreteDetector, countablePart]
  rw [eq] at he
  have hx : ∀ᶠ n in atTop, discreteDetector (u n) = false :=
    he ((isOpen_discrete _).mem_nhds (show false ∈ {false} from rfl))
  obtain ⟨n, hn⟩ := hx.exists; simp [discreteDetector, row n] at hn

end CantorCubeSupportTest
