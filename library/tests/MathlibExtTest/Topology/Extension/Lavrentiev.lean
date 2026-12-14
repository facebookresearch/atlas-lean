/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Extension.Lavrentiev
import MathlibExt.Topology.Extension.PrescribedDomain
import MathlibExt.Topology.Extension.SplitEnds
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

open Set Filter Function Topology TopologicalSpace ExtensionDomain
open scoped NNReal OnePoint

namespace ExtensionDomainTest

local notation "Q₀" => range ((↑) : ℚ → ℝ)
local notation "tr(" x ")" => Filter.comap (Subtype.val : Q₀ → ℝ) (nhds x)

-- The same input labels and the same rational identity have very different limit loci
-- in the rational and real codomains. Merely metrizable targets do not guarantee Gδ.
example : ∃ q : C(Q₀, ℚ), (∀ a, (q a : ℝ) = a.val) ∧ locus q = Q₀ ∧ ¬ IsGδ (locus q) ∧
    locus (fun a ↦ (q a : ℝ)) = univ := by
  let e := Rat.isEmbedding_coe_real.toHomeomorph
  let q : C(Q₀, ℚ) := ⟨e.symm, e.symm.continuous⟩
  have mark (a : Q₀) : (q a : ℝ) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have d : Dense Q₀ := Rat.denseRange_cast
  have eq : locus q = Q₀ := by
    refine subset_antisymm (fun x h ↦ ?_) (greatest q).choose
    obtain ⟨y, lim⟩ := h.2; let := d.comap_val_nhds_neBot x
    have l : Tendsto (Subtype.val : Q₀ → ℝ) tr(x) (𝓝 (y : ℝ)) := by
      convert (Rat.continuous_coe_real.tendsto y).comp lim using 1; exact funext fun a ↦ (mark a).symm
    exact ⟨y, tendsto_nhds_unique l tendsto_comap⟩
  refine ⟨q, mark, eq, ?_, ?_⟩
  · rw [eq]; intro gd
    have both : {x : ℝ | Irrational x ∧ x ∈ Q₀} ∈ residual ℝ :=
      eventually_residual_irrational.and (residual_of_dense_Gδ gd d)
    obtain ⟨_, hi, hq⟩ := (dense_of_mem_residual both).nonempty; exact hi hq
  · apply eq_univ_of_forall; intro x; refine ⟨d x, x, ?_⟩
    rw [show (fun a : Q₀ ↦ (q a : ℝ)) = Subtype.val from funext mark]; exact tendsto_comap

-- The graph is marked, not just an unmarked existence of some homeomorphic superspaces:
-- on the rationals, extending negation in *both* directions gives negation on all reals.
example : ∃ e : Q₀ ≃ₜ Q₀, ∃ (P Q : Set ℝ) (E : P ≃ₜ Q), P = univ ∧ Q = univ ∧
    (∀ a, (e a).val = -a.val) ∧ ∀ x, (E x).val = -x.val := by
  let tag := Rat.isEmbedding_coe_real.toHomeomorph
  let e := (tag.symm.trans (Homeomorph.neg ℚ)).trans tag
  have mark (a : Q₀) : (e a).val = -a.val := by
    have eq : (tag.symm a : ℝ) = a.val := congrArg Subtype.val (tag.apply_symm_apply a)
    change ((-(tag.symm a) : ℚ) : ℝ) = -a.val; rw [Rat.cast_neg, eq]
  obtain ⟨P, Q, _, _, _, _, _, _, E, _, _, bound⟩ := lavrentiev e
  let all := (univ : Set ℝ)
  let k := ((Homeomorph.Set.univ ℝ).trans (Homeomorph.neg ℝ)).trans (Homeomorph.Set.univ ℝ).symm
  have d : Dense Q₀ := Rat.denseRange_cast
  obtain ⟨j, j', forced⟩ := bound all all (subset_univ _) (subset_univ _)
    (by rw [d.closure_eq]) (by rw [d.closure_eq]) k (fun a ↦ (mark a).symm)
  exact ⟨e, P, Q, E, eq_univ_iff_forall.mpr (fun x ↦ j (mem_univ x)),
    eq_univ_iff_forall.mpr (fun y ↦ j' (mem_univ y)), mark, fun x ↦ forced ⟨x.val, trivial⟩⟩

-- Prescribe the exact domain for a map on the rationals. The intermediate-domain test
-- detects adding just sqrt(2), not merely the failure of an extension to all reals.
example : ∃ f : C(Q₀, ℕ → ℝ≥0), ∀ (S : Set ℝ) (i : Q₀ ⊆ S),
    (∃ g : C(S, ℕ → ℝ≥0), ∀ a, g (inclusion i a) = f a) ↔ Real.sqrt 2 ∉ S := by
  let G := ({Real.sqrt 2} : Set ℝ)ᶜ
  have sub : Q₀ ⊆ G := fun _ hx he ↦ irrational_sqrt_two ((show _ = Real.sqrt 2 from he) ▸ hx)
  obtain ⟨f, h⟩ := realization (show IsGδ G from isClosed_singleton.isOpen_compl.isGδ) sub
  rw [Rat.denseRange_cast.closure_eq, univ_inter] at h
  refine ⟨f, fun S i ↦ ?_⟩
  rw [(kuratowski f isClosed_closure.isGδ).2.2.2 S i (by rw [Rat.denseRange_cast.closure_eq]; exact subset_univ _),h]
  exact ⟨fun inc mem ↦ inc mem rfl, fun no x hx eq ↦ no ((show x = Real.sqrt 2 from eq) ▸ hx)⟩

-- Apply the marked example to an attempted global homeomorphism. The forward map
-- does extend continuously, but no ambient homeomorphism agrees on all finite labels.
example : let u := Prod.map (id : Bool → Bool) ((↑) : ℕ → OnePoint ℕ)
    (∃ p : C(Bool × OnePoint ℕ, OnePoint (Bool × ℕ)),
      (∀ z, p (u z) = (z : OnePoint (Bool × ℕ))) ∧ ∀ b, p (b, ∞) = ∞) ∧
    ¬ ∃ H : (Bool × OnePoint ℕ) ≃ₜ OnePoint (Bool × ℕ), ∀ z, H (u z) = (z : OnePoint (Bool × ℕ)) := by
  obtain ⟨e, p, old, pinch, _, _, maximal⟩ := two_ends
  refine ⟨⟨p, fun z ↦ (old z).2, pinch⟩, ?_⟩; rintro ⟨H, eq⟩
  let k := ((Homeomorph.Set.univ _).trans H).trans (Homeomorph.Set.univ _).symm
  have agree (a) : (k (inclusion (subset_univ _) a)).val = (e a).val := by
    obtain ⟨z, hz⟩ := a.prop
    have ex : a = ⟨_, mem_range_self z⟩ := Subtype.ext hz.symm
    rw [ex, (old z).1]; exact eq z
  have bad := (maximal _ _ (subset_univ _) (subset_univ _) k agree).2
  have hit := bad ▸ (mem_univ (∞ : OnePoint (Bool × ℕ)))
  obtain ⟨z, hz⟩ := (show (∞ : OnePoint (Bool × ℕ)) ∈ range ((↑) : Bool × ℕ → _) from hit)
  exact OnePoint.coe_ne_infty z hz

-- Outside the closure, distinct continuous extensions can agree on the original set.
example : let A : Set Bool := {false}
    ∃ f g : C(Bool, Bool), EqOn f g A ∧ f true ≠ g true ∧ true ∉ closure A := by
  refine ⟨ContinuousMap.id _, ContinuousMap.const _ false, ?_, by decide, ?_⟩
  · intro x hx; exact hx
  · rw [isClosed_singleton.closure_eq]; decide

-- Even a constant function on the empty set has empty locus: trivial approach
-- filters outside the closure are not interpreted as extension points.
example : locus (fun _ : (∅ : Set ℝ) ↦ (0 : ℝ)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro x hx
  simpa using (show x ∈ closure (∅ : Set ℝ) from hx.1)

end ExtensionDomainTest
