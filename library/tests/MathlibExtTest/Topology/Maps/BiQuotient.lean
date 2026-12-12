/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Maps.BiQuotient
import MathlibExt.Topology.Maps.CollapsedAxes
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-! # Collapsing the endpoints of countably many intervals

This is the closed non-bi-quotient map of Michael's Example 8.1, p. 298. We do not use
its stronger assertion about every non-locally-compact metric test space.
-/

open Filter Function Set Topology
noncomputable section
namespace IntervalRoseTest
private abbrev D := ℕ × unitInterval
private def coordinates (z : D) (i : ℕ) : ℝ := if z.1 = i then z.2.val else 0
private abbrev R := Setoid.ker coordinates
private abbrev Rose := Quotient R
private abbrev q : D → Rose := Quotient.mk R
private def center : Rose := q (0, 0)
private lemma same_center (n : ℕ) : q (n, 0) = center := by
  apply Quotient.sound; funext i; simp [coordinates]
private lemma coordinates_continuous : Continuous coordinates := by
  apply continuous_pi; intro i
  let g (n : ℕ) := if n = i then (1 : ℝ) else 0
  have c : Continuous (fun z : D ↦ g z.1) :=
    (show Continuous g from continuous_of_discreteTopology).comp continuous_fst
  convert c.mul (continuous_subtype_val.comp continuous_snd) using 1
  funext z; simp [coordinates, g, ite_mul]
private local instance roseHausdorff : T2Space Rose := by
  let g : Rose → ℕ → ℝ := Quotient.lift coordinates (fun _ _ h ↦ h)
  exact .of_injective_continuous (f := g) (fun a b ↦ Quotient.inductionOn₂ a b
    (fun _ _ h ↦ Quotient.sound h))
    (isQuotientMap_quotient_mk'.continuous_iff.mpr coordinates_continuous)
private lemma same_arm {m n : ℕ} {a b : unitInterval} (h : q (m, a) = q (n, b))
    (hne : m ≠ n) : a = 0 := by
  have eq := congrFun (show coordinates (m, a) = coordinates (n, b) from Quotient.exact h) m
  apply Subtype.ext; simpa [coordinates, hne.symm] using eq
private lemma closed_q : IsClosedMap q := by
  apply isClosedMap_of_quotient_single_collapsed_class q isQuotientMap_quotient_mk'
    (Prod.snd ⁻¹' {0}) _ (isClosed_singleton.preimage continuous_snd)
  rintro ⟨m, a⟩ ⟨n, b⟩; constructor
  · intro he; by_cases h : m = n
    · subst n
      have eq := congrFun (show coordinates (m, a) = coordinates (m, b) from Quotient.exact he) m
      exact Or.inl (Prod.ext rfl (Subtype.ext (by simpa [coordinates] using eq)))
    · exact Or.inr ⟨same_arm he h, same_arm he.symm (Ne.symm h)⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact congrArg q h
    · change a = 0 at h₁; change b = 0 at h₂; subst a; subst b
      exact (same_center m).trans (same_center n).symm
private lemma not_biquotient : ¬ IsBiQuotientMap q := by
  intro h
  let V (n : ℕ) : Set D := Prod.fst ⁻¹' {n}
  obtain ⟨s, hs⟩ := h.finite_subfamily center V
    (fun n ↦ (isOpen_discrete _).preimage continuous_fst) (fun z _ ↦ mem_iUnion.mpr ⟨z.1, rfl⟩)
  obtain ⟨m, hm⟩ := s.exists_notMem
  let branch (t : unitInterval) := q (m, t)
  have c : Continuous branch := continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)
  have zero : branch 0 = center := same_center m
  have hn := c.continuousAt (x := 0) (zero ▸ hs)
  apply not_isOpen_singleton (0 : unitInterval); apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl; refine mem_of_superset hn ?_
  intro t ht; obtain ⟨n, hn, ⟨z, hz, he⟩⟩ := mem_iUnion₂.mp ht
  exact same_arm he.symm (by intro h; exact hm (h ▸ (show z.1 = n from hz) ▸ hn))

-- Continuous closed surjections are quotient maps, but this closed quotient fails a product test
-- with a Hausdorff paracompact factor. The assertion is about ordinary products.
example : IsClosedMap q ∧ IsQuotientMap q ∧
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (_ : ParacompactSpace T),
      ¬ IsQuotientMap (Prod.map q (@id T)) := by
  refine ⟨closed_q, isQuotientMap_quotient_mk', ?_⟩
  by_contra! H
  exact not_biquotient ((IsBiQuotientMap.iff_prod_id
    continuous_quotient_mk' Quotient.mk_surjective).2.mpr H)
end IntervalRoseTest

namespace SplitIntervalTest
private def fold : unitInterval ⊕ ℕ → unitInterval := Sum.elim id (fun _ ↦ 0)

-- The product theorem applies even when *none* of the factors is open or proper.
example : (¬ IsOpenMap fold ∧ ¬ IsProperMap fold) ∧
    IsBiQuotientMap (Pi.map fun _ : ℕ ↦ fold) := by
  refine ⟨⟨?_, ?_⟩, IsBiQuotientMap.piMap fun _ ↦ ?_⟩
  · intro ho; apply not_isOpen_singleton (0 : unitInterval)
    have eq : fold '' range Sum.inr = {0} := by
      ext v; constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; rfl
      · rintro rfl; exact ⟨Sum.inr 0, ⟨0, rfl⟩, rfl⟩
    exact eq ▸ ho _ isOpen_range_inr
  · intro hp
    have h : IsProperMap (fun _ : ℕ ↦ (0 : unitInterval)) :=
      hp.comp IsClosedEmbedding.inr.isProperMap
    exact not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℕ)
      ((isProperMap_const_iff _).mp h)
  · exact IsBiQuotientMap.of_comp (f := Sum.inl) continuous_inl
      (continuous_id.sumElim continuous_const) (IsBiQuotientMap.of_open IsOpenQuotientMap.id)
end SplitIntervalTest
