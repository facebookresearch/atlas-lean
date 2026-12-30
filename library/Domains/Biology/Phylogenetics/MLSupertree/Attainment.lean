/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MLSupertree.Model
import Mathlib.Topology.Order.Compact

/-!
# Attainment of the maximum-likelihood supertree

For a positive branch cap and locally Lipschitz log densities, `exists_mle` gives a maximizer
for every finite sample. The candidate trees include unresolved trees, and no tie-breaking rule
is required.

## References

- [L. S. T. Ho and V. Dinh, *Convergence of maximum likelihood supertree reconstruction*
  (arXiv v1, §§2 and 3.2)][hoDinh2021supertree].
-/

namespace Domains.Biology.Phylogenetics.MLSupertree

open Filter Finset
open scoped Topology

variable {S : Type}

private abbrev Box (S : Type) (g₀ : ℝ) := Sym2 (Finset S) → Set.Icc 0 g₀

-- All positive coordinates of a profile stay positive throughout one neighborhood.
private theorem eventually_support [Finite S] {g₀ : ℝ} (x : Box S g₀) :
    ∀ᶠ z in 𝓝 x, ∀ a, 0 < (x a : ℝ) → 0 < (z a : ℝ) := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
  have h : Continuous (fun z : Box S g₀ => (z a : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply a)
  exact (isOpen_lt continuous_const h).mem_nhds ha

private def coords [DecidableEq S] {A : Finset S} {g₀ : ℝ} (T : BoundedTree A g₀) : Box S g₀ :=
  fun a => ⟨T.val.length a, T.val.nonneg a, T.property a⟩

local instance instTopologicalSpaceBoundedTree [DecidableEq S] {A : Finset S} {g₀ : ℝ} :
    TopologicalSpace (BoundedTree A g₀) :=
  TopologicalSpace.induced coords inferInstance

section

variable [Finite S] [DecidableEq S] {A : Finset S} {g₀ : ℝ}

-- A limit profile inherits its split and compatibility conditions from one nearby tree
-- whose support contains its own, including when some branch lengths have vanished.
private theorem isClosed_range_coords : IsClosed (Set.range (coords (A := A) (g₀ := g₀))) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨_, hs, T, rfl⟩ := mem_closure_iff_nhds.mp hx _ (eventually_support x)
  let U : Tree A := {
    length := fun a => x a
    nonneg := fun a => (x a).property.1
    split_of_pos := fun a ha => T.val.split_of_pos a (hs a ha)
    compatible := fun P Q R V hp hr => T.val.compatible P Q R V (hs _ hp) (hs _ hr) }
  exact ⟨⟨U, fun a => (x a).property.2⟩, rfl⟩

private theorem compact_boundedTrees : IsCompact (Set.univ : Set (BoundedTree A g₀)) := by
  have hi : Topology.IsInducing (coords (A := A) (g₀ := g₀)) := ⟨rfl⟩
  rw [hi.isCompact_iff, Set.image_univ]
  exact isClosed_range_coords.isCompact

end

variable [Fintype S] [DecidableEq S] {A : Finset S}

-- A single segment is an admissible BHV path inside a common closed orthant.
private theorem bhvDistance_le_segmentLength {T U : Tree A} (h : T.SameOrthant U) :
    T.bhvDistance U ≤ T.segmentLength U := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, p, _, _, _, rfl⟩
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · let p : Fin 2 → Tree A := Fin.cases T fun _ => U
    refine ⟨1, p, rfl, rfl, ?_, ?_⟩
    · intro i
      obtain rfl := Subsingleton.elim i 0
      exact h
    · simp [p]

-- Near T the direct segment is available and its Euclidean length tends to zero.
private theorem eventually_bhvDistance_lt {g₀ : ℝ} (T : BoundedTree A g₀) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ U : BoundedTree A g₀ in 𝓝 T, T.val.bhvDistance U.val < r := by
  have hc : Continuous (coords (A := A) (g₀ := g₀)) := continuous_induced_dom
  have hlen (a) : Continuous (fun U : BoundedTree A g₀ => U.val.length a) :=
    continuous_subtype_val.comp ((continuous_apply a).comp hc)
  have hseg : Continuous (fun U : BoundedTree A g₀ => T.val.segmentLength U.val) :=
    Real.continuous_sqrt.comp <| continuous_finsetSum _ fun a _ =>
      (continuous_const.sub (hlen a)).pow 2
  have hself : T.val.segmentLength T.val < r := by simpa [Tree.segmentLength] using hr
  filter_upwards [hc.continuousAt.tendsto.eventually (eventually_support (coords T)),
    hseg.continuousAt.tendsto.eventually_lt_const hself] with U hs hu
  exact (bhvDistance_le_segmentLength ⟨U.val, fun a ha => ha.elim (hs a) id⟩).trans_lt hu

variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ}

private theorem continuous_logDensity (M : Model S g₀) (hLip : M.LocalLogLipschitz)
    (y : Tree A) : Continuous (fun T => M.logDensity T A y) := by
  refine continuous_iff_continuousAt.mpr fun T => Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨r, C, hr, hC, h⟩ := hLip A T
  have hself := (eventually_bhvDistance_lt T hr).self_of_nhds
  filter_upwards [eventually_bhvDistance_lt T (lt_min hr (div_pos hδ hC))] with U hU
  rw [dist_comm, Real.dist_eq]
  exact (h T U hself (lt_min_iff.mp hU).1 y).trans_lt <| by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp (lt_min_iff.mp hU).2

public section

/-- The maximum likelihood is attained on the bounded BHV tree space, which includes
unresolved trees. This is a statement about maximizers, not about a particular tie-breaking
rule.

Source: Ho and Dinh, [arXiv:2105.01723v1, §2 and §3.2](https://arxiv.org/abs/2105.01723v1).

Attainment is derived from the stated compact geometry and continuous log likelihood. -/
theorem exists_mle (M : Model S g₀) (hg₀ : 0 < g₀)
    (hLip : M.LocalLogLipschitz) {L : ℕ → Finset S} {k : ℕ} (y : Sample L k) :
    ∃ T : BoundedTree (univ : Finset S) g₀, M.IsMLE y T := by
  let star : Tree (univ : Finset S) := {
    length := fun _ => 0
    nonneg := fun _ => le_rfl
    split_of_pos := fun _ h => (lt_irrefl _ h).elim
    compatible := fun _ _ _ _ h _ => (lt_irrefl _ h).elim }
  have hne : (Set.univ : Set (BoundedTree (univ : Finset S) g₀)).Nonempty :=
    ⟨⟨star, fun _ => hg₀.le⟩, Set.mem_univ _⟩
  have hll : Continuous (fun T => M.logLikelihood T y) :=
    continuous_finsetSum _ fun i _ => continuous_logDensity M hLip (y i)
  obtain ⟨T, _, hT⟩ := compact_boundedTrees.exists_isMaxOn hne hll.continuousOn
  exact ⟨T, fun U => hT (Set.mem_univ U)⟩

end

end Domains.Biology.Phylogenetics.MLSupertree
