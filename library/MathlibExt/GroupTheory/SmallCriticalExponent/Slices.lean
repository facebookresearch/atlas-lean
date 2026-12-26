/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCriticalExponent.Transport
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Tactic.FunProp

/-!
# Labels on open sets with convex parallel slices

A real linear projection with convex fibers in the domain admits a continuous section over
its image. Interpolate in the image and then in each fiber to transport labels from a locally
constant map to the identity. The domain need not be connected.
-/

open Set Filter Topology
open scoped unitInterval

namespace MathlibExt.LocalIncrement

variable {E X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [Group P] {s : Set E} {d : X → X → P}

private theorem section_exists (hs : IsOpen s) (l : E →L[ℝ] ℝ)
    (hc : ∀ t : ℝ, Convex ℝ {x ∈ s | l x = t}) :
    ∃ g : C(↥(l '' s), E), ∀ t, g t ∈ s ∧ l (g t) = t.val := by
  apply exists_continuous_forall_mem_convex_of_local (t := fun t : ↥(l '' s) =>
    {x ∈ s | l x = t.val}) (fun t => hc t.val)
  rintro ⟨_, x, hx, rfl⟩
  by_cases h : ∃ v, l v ≠ 0
  · obtain ⟨v, hv⟩ := h
    let f (t : ↥(l '' s)) := x + ((t.val - l x) / l v) • v
    have hf : Continuous f := by unfold f; fun_prop
    refine ⟨f ⁻¹' s, (hs.preimage hf).mem_nhds ?_, f, hf.continuousOn, fun t ht => ⟨ht, ?_⟩⟩
    · simpa [f] using hx
    · simp [f, hv]
  · push Not at h
    refine ⟨univ, univ_mem, fun _ => x, continuousOn_const, ?_⟩
    rintro ⟨_, y, _, rfl⟩ _
    exact ⟨hx, (h x).trans (h y).symm⟩

private theorem anchor_exists (hs : IsOpen s) (l : E →L[ℝ] ℝ) :
    ∃ a : s → E, IsLocallyConstant a ∧ ∀ x : s,
      ∀ t : I, (1 - (t : ℝ)) * l (a x) + t * l x ∈ l '' s := by
  classical
  let pick (u : Set E) := if h : u.Nonempty then h.choose else 0
  refine ⟨fun x => pick (connectedComponentIn s x), ?_, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h := hs.connectedComponentIn.mem_nhds (mem_connectedComponentIn x.property)
    filter_upwards [continuousAt_subtype_val.eventually h] with y hy
    exact congrArg pick (connectedComponentIn_eq hy).symm
  · intro x t
    have hx := mem_connectedComponentIn x.property
    have hu : (connectedComponentIn s x.val).Nonempty := ⟨x, hx⟩
    have hp : pick (connectedComponentIn s x.val) ∈ connectedComponentIn s x.val := by
      simp only [pick, dite_eq_left hu]
      exact hu.choose_spec
    have hcv : Convex ℝ (l '' connectedComponentIn s x.val) :=
      (isPreconnected_connectedComponentIn.image _ l.continuous.continuousOn).ordConnected.convex
    exact image_mono (connectedComponentIn_subset _ _) (hcv (mem_image_of_mem l hp)
      (mem_image_of_mem l hx) (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _))

/-- An open chart with convex parallel slices has a single labeling for the local increments.
Taking the zero functional gives the convex case. -/
public theorem exists_label (e : E ≃ₜ X) (hs : IsOpen s) (l : E →L[ℝ] ℝ)
    (hc : ∀ t : ℝ, Convex ℝ {x ∈ s | l x = t}) (hd : LocalOn d (e '' s)) :
    ∃ b, ∀ x ∈ e '' s, RealizesAt d b x := by
  obtain ⟨g, hg⟩ := section_exists hs l hc
  obtain ⟨a, ha, hat⟩ := anchor_exists hs l
  let p (x : s) : ↥(l '' s) := ⟨l x, mem_image_of_mem l x.property⟩
  have hp : Continuous p := (l.continuous.comp continuous_subtype_val).subtype_mk _
  let k (z : I × s) : ↥(l '' s) :=
    ⟨(1 - (z.1 : ℝ)) * l (a z.2) + z.1 * l z.2, hat z.2 z.1⟩
  have hk : Continuous k := by
    have := ha.continuous
    unfold k
    fun_prop
  let F (z : I × s) := e (g (k z))
  have hF : Continuous F := e.continuous.comp (g.continuous.comp hk)
  have hm (z) : F z ∈ e '' s := mem_image_of_mem e (hg _).1
  have h₀ : ∃ b, ∀ x, RealizesAt (fun u v => d (F (0, u)) (F (0, v))) b x := by
    refine ⟨fun _ => 1, fun x => ?_⟩
    obtain ⟨b, hb⟩ := hd _ (hm (0, x))
    have he := hb.self_of_nhds.self_of_nhds
    have h1 : d (F (0, x)) (F (0, x)) = 1 := mul_left_cancel (he.symm.trans (mul_one _).symm)
    filter_upwards [(IsLocallyConstant.iff_eventually_eq a).mp ha x] with y hy
    have eq : k (0, y) = k (0, x) := Subtype.ext (by simp [k, hy])
    have eq' : F (0, y) = F (0, x) := congrArg (fun z => e (g z)) eq
    rw [eq', h1, mul_one]
  obtain ⟨b, hb⟩ := transport hd F hF hm h₀
  let H (z : I × s) := e ((1 - (z.1 : ℝ)) • g (p z.2) + (z.1 : ℝ) • z.2.val)
  have hH : Continuous H := by unfold H; fun_prop
  have hmem (z) : H z ∈ e '' s := by
    refine mem_image_of_mem e ((hc (l z.2) (hg (p z.2)) ⟨z.2.property, rfl⟩
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _))).1
  have hstart (x : s) : H (0, x) = F (1, x) := by
    have hk' : k (1, x) = p x := Subtype.ext (by simp [k, p])
    simp [H, F, hk']
  have hend (x : s) : H (1, x) = e x := by simp [H]
  obtain ⟨c, hc'⟩ := transport hd H hH hmem ⟨b, by simpa only [hstart] using hb⟩
  simp only [hend] at hc'
  let f : s → X := fun x => e x
  have he : IsOpenEmbedding f := e.isOpenEmbedding.comp hs.isOpenEmbedding_subtypeVal
  refine ⟨Function.extend f c (fun _ => 1), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let u : s := ⟨x, hx⟩
  change ∀ᶠ y in 𝓝 (f u), Function.extend f c (fun _ => 1) y =
    Function.extend f c (fun _ => 1) (f u) * d (f u) y
  rw [← he.map_nhds_eq, eventually_map]
  simp only [he.injective.extend_apply]
  exact hc' u

end MathlibExt.LocalIncrement
