/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Sequences
import Mathlib.Topology.LocallyFinite

/-!
# Countable closed discrete tests for closed maps

For a continuous map into a Hausdorff space, if the image of a sequence converges to a point
missed even by the image of the closure of its range, its terms cannot accumulate anywhere in
the domain. This gives a small witness to the failure of the reverse closure-image inclusion.
-/

public section

open Set Filter Topology Function

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T2Space Y]

private theorem closed_discrete_of_image_limit {f : X → Y} (hf : Continuous f)
    {u : ℕ → X} {y : Y} (hu : Tendsto (f ∘ u) atTop (𝓝 y)) (hy : y ∉ f '' closure (range u)) :
    IsClosed (range u) ∧ IsDiscrete (range u) := by
  have hloc : LocallyFinite (fun n ↦ ({u n} : Set X)) := by
    intro x
    by_cases hx : x ∈ closure (range u)
    · have hne : f x ≠ y := fun he ↦ hy ⟨x, hx, he⟩
      obtain ⟨V, W, hV, hW, hxV, hyW, hd⟩ := t2_separation hne
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (hW.mem_nhds hyW))
      refine ⟨f ⁻¹' V, (hV.preimage hf).mem_nhds hxV, (finite_lt_nat N).subset ?_⟩
      rintro i ⟨_, hi, hiV⟩
      subst_vars
      exact lt_of_not_ge fun hn ↦ hd.notMem_of_mem_left hiV (hN i hn)
    · refine ⟨(closure (range u))ᶜ, isClosed_closure.isOpen_compl.mem_nhds hx,
        finite_empty.subset ?_⟩
      rintro i ⟨z, hz, hc⟩
      exact (hc (subset_closure (hz ▸ mem_range_self i))).elim
  have hclosed (D : Set X) (hD : D ⊆ range u) : IsClosed D := by
    have h := (hloc.subset fun i ↦ (inter_subset_right : D ∩ {u i} ⊆ {u i})).isClosed_iUnion
      (fun i ↦ ((finite_singleton (u i)).subset inter_subset_right).isClosed)
    rwa [← inter_iUnion, iUnion_singleton_eq_range, inter_eq_left.mpr hD] at h
  exact ⟨hclosed _ Subset.rfl, isDiscrete_iff_forall_mem_exists_isClosed.mpr
    (fun D hD ↦ ⟨D, hclosed D hD, inter_eq_left.mpr hD⟩)⟩

/-- **A missing image limit is witnessed on a closed discrete sequence range.**
Let $f:X\to Y$ be continuous, with $X$ a $T_1$ space and $Y$ Hausdorff and Fréchet–Urysohn.
If $y\in\overline{f(S)}$ does not lie in $f(\overline S)$, there is a sequence in $S$ with
closed discrete range $D$ whose image converges to $y$. The closure of $f(D)$ consists of
$f(D)$ together with just the missing point $y$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.3(a,b), p. 294,
https://www.jirka.org/ra/, poses the forward inclusion for metric spaces and asks for an
example of strict inclusion, not this description of each missing point. -/
theorem exists_closed_discrete_witness_of_mem_closure_image {f : X → Y} (hf : Continuous f)
    [FrechetUrysohnSpace Y] {S : Set X} {y : Y} (hy : y ∈ closure (f '' S) \ f '' closure S) :
    ∃ u : ℕ → X, range u ⊆ S ∧ IsClosed (range u) ∧ IsDiscrete (range u) ∧
      Tendsto (f ∘ u) atTop (𝓝 y) ∧ y ∉ f '' range u ∧
        closure (f '' range u) = insert y (f '' range u) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hy.1
  choose u hu he using hv
  have hS : range u ⊆ S := range_subset_iff.mpr hu
  have hlim' : Tendsto (f ∘ u) atTop (𝓝 y) := hlim.congr (fun n ↦ (he n).symm)
  have hc := closed_discrete_of_image_limit hf hlim' (fun h ↦ hy.2 (image_mono (closure_mono hS) h))
  refine ⟨u, hS, hc.1, hc.2, hlim', fun h ↦ hy.2 (image_mono (hS.trans subset_closure) h), ?_⟩
  have hcomp : range (f ∘ u) = f '' range u := range_comp ..
  have hclosed := hlim'.isCompact_insert_range.isClosed
  rw [hcomp] at hclosed
  exact Subset.antisymm (closure_minimal (subset_insert ..) hclosed) (insert_subset
    (mem_closure_of_tendsto hlim' (Eventually.of_forall fun n ↦
      mem_image_of_mem _ (mem_range_self n)))
    subset_closure)

/-- **Countable closed discrete sets suffice to test whether a continuous map is closed.**
Let $X$ be a $T_1$ space and $Y$ a Hausdorff sequential space. A continuous map from $X$ to
$Y$ sends every closed set to a closed set if and only if it does so for all countable closed
discrete subsets of $X$. The domain need not be first-countable.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.3, p. 294,
https://www.jirka.org/ra/, asks about the relation between closing a set and taking its image
under a continuous map of metric spaces. -/
theorem isClosedMap_iff_countable_closed_discrete [SequentialSpace Y] {f : X → Y}
    (hf : Continuous f) : IsClosedMap f ↔
      ∀ D : Set X, D.Countable → IsClosed D → IsDiscrete D → IsClosed (f '' D) := by
  constructor
  · exact fun h D _ hD _ ↦ h D hD
  · intro test S hS
    apply IsSeqClosed.isClosed
    intro v y hv hlim
    by_contra hy
    choose u hu he using hv
    have hsub : range u ⊆ S := range_subset_iff.mpr hu
    have hlim' : Tendsto (f ∘ u) atTop (𝓝 y) := hlim.congr (fun n ↦ (he n).symm)
    have hc := closed_discrete_of_image_limit hf hlim'
      (fun h ↦ hy (image_mono (closure_minimal hsub hS) h))
    have hD := test _ (countable_range u) hc.1 hc.2
    exact hy (image_mono hsub (hD.mem_of_tendsto hlim'
      (Eventually.of_forall fun n ↦ mem_image_of_mem _ (mem_range_self n))))

end Topology
