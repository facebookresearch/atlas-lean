/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Crossings on real intervals

Only subintervals between two specified points need to be compact. These lemmas
work on an arbitrary order-connected subset of the real line, including open
and unbounded intervals. The strict inequalities before or after a selected
crossing will isolate first returns in the proof of Sharkovsky forcing.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
-/

open Set Function
namespace MathlibExt.Dynamics.Sharkovsky

variable {I : Set ℝ} [I.OrdConnected] {f g : I → I}
variable {a b c d x y z : I} {m n : ℕ}

/-- Existence of a point with the specified value of `Function.minimalPeriod`. -/
@[expose] public def HasPeriod {X : Type*} (F : X → X) (n : ℕ) : Prop :=
  ∃ x : X, minimalPeriod F x = n

/-- A closed segment in an interval is compact even if the interval is unbounded. -/
public lemma compact_segment (a b : I) : IsCompact (Icc a b) := by
  rw [Subtype.isCompact_iff, image_subtype_val_Icc]
  exact isCompact_Icc

/-- A closed segment in an interval is connected whenever it is nonempty. -/
private lemma connected_segment (a b : I) : IsPreconnected (Icc a b) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_subtype_val_Icc]
  exact isPreconnected_Icc

/-- An intersection of two graphs between ordered endpoints. -/
public lemma crossing (hf : Continuous f) (hg : Continuous g)
    (hab : a ≤ b) (ha : g a ≤ f a) (hb : f b ≤ g b) :
    ∃ x ∈ Icc a b, f x = g x :=
  (connected_segment a b).intermediate_value₂ (right_mem_Icc.mpr hab) (left_mem_Icc.mpr hab)
    hf.continuousOn hg.continuousOn hb ha

/-- Select the first crossing of a pair of graphs, from left to right. -/
public lemma first_crossing (hf : Continuous f) (hg : Continuous g)
    (hab : a ≤ b) (ha : g a < f a) (hb : f b ≤ g b) :
    ∃ x ∈ Ioc a b, f x = g x ∧ ∀ t ∈ Ico a x, g t < f t := by
  let S := Icc a b ∩ {x | f x ≤ g x}
  have hc : IsCompact S := (compact_segment a b).inter_right (isClosed_le hf hg)
  obtain ⟨x, hx, hmin⟩ := hc.exists_isLeast ⟨b, right_mem_Icc.mpr hab, hb⟩
  obtain ⟨u, hu, he⟩ := crossing hf hg hx.1.1 ha.le hx.2
  have hu' : u ∈ S := ⟨⟨hu.1, hu.2.trans hx.1.2⟩, he.le⟩
  have heq := hu.2.antisymm (hmin hu')
  subst u
  refine ⟨x, ⟨lt_of_le_of_ne hx.1.1 ?_, hx.1.2⟩, he, ?_⟩
  · rintro rfl
    exact ha.ne he.symm
  · intro t ht
    exact lt_of_not_ge fun ht' => ht.2.not_ge
      (hmin ⟨⟨ht.1, ht.2.le.trans hx.1.2⟩, ht'⟩)

/-- Select the last crossing of a pair of graphs, from left to right. -/
public lemma last_crossing (hf : Continuous f) (hg : Continuous g)
    (hab : a ≤ b) (ha : g a ≤ f a) (hb : f b < g b) :
    ∃ x ∈ Ico a b, f x = g x ∧ ∀ t ∈ Ioc x b, f t < g t := by
  let S := Icc a b ∩ {x | g x ≤ f x}
  have hc : IsCompact S := (compact_segment a b).inter_right (isClosed_le hg hf)
  obtain ⟨x, hx, hmax⟩ := hc.exists_isGreatest ⟨a, left_mem_Icc.mpr hab, ha⟩
  obtain ⟨u, hu, he⟩ := crossing hf hg hx.1.2 hx.2 hb.le
  have hu' : u ∈ S := ⟨⟨hx.1.1.trans hu.1, hu.2⟩, he.ge⟩
  have heq := hu.1.antisymm (hmax hu')
  subst u
  refine ⟨x, ⟨hx.1.1, lt_of_le_of_ne hx.1.2 ?_⟩, he, ?_⟩
  · rintro rfl
    exact hb.ne he
  · intro t ht
    exact lt_of_not_ge fun ht' => ht.1.not_ge
      (hmax ⟨⟨hx.1.1.trans ht.1.le, ht.2⟩, ht'⟩)

end MathlibExt.Dynamics.Sharkovsky
