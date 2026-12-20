/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import MathlibExt.Data.Set.Density
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-!
# A density-zero set of unavoidable cycle lengths (Erdős Problem 72)

We use two scales of nearly divisible lengths. In a graph expanding on small sets,
depth-first exploration cuts off a region of intermediate size attached to a path.
If the region is shallow, two of its many attachments have congruent positions on
the path. Otherwise we sample a geodesic at regular intervals: rapid growth puts
an attachment near each sample, and we can again match two residues. The modulus
in the first case is much larger than the sampling period in the second case.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ZeroDensityCycleLengthsErdosProblem72Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #72, https://www.erdosproblems.com/72 (status PROVED).
UnsolvedMath record UM-30006711 (`EP-72`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Density is natural density (`Set.HasDensity`, MathlibExt). Average degree `≥ c` on `n` vertices is
`c n ≤ 2 |E(G)|`; cycles are `Walk.IsCycle`, whose lengths are at least `3`. Compared with the
formal-conjectures statement `ErdosProblems/72.lean` (equivalent; no code imported).
-/

/-- Erdős Problem 72: there are a set `A ⊆ ℕ` of natural density `0` and a constant `c > 0` such
that every graph on sufficiently many vertices with average degree at least `c` (i.e.
`2 |E(G)| ≥ c |V(G)|`) contains a cycle whose length lies in `A`. -/
def zeroDensityUnavoidableCycleLengths : Prop :=
  ∃ A : Set ℕ, A.HasDensity 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ G : SimpleGraph (Fin n), c * n ≤ 2 * (G.edgeSet.ncard : ℝ) →
      ∃ (v : Fin n) (p : G.Walk v v), p.IsCycle ∧ p.length ∈ A

open Finset SimpleGraph

section Exploration

variable {V : Type*} {G : SimpleGraph V} {S U : Finset V} {k B : ℕ}

-- Every small set grows by a factor of at least 1 + 1/k in one step.
private def Grows (G : SimpleGraph V) (S : Finset V) (k B : ℕ) : Prop :=
  ∀ X Y : Finset V, X.Nonempty → X ⊆ Y → Y ⊆ S → Y.card ≤ 4 * B →
    (∀ u ∈ X, ∀ v ∈ S, G.Adj u v → v ∈ Y) → (k + 1) * X.card < k * Y.card

-- A union of components of the graph on U.
private def Sealed (G : SimpleGraph V) (U T : Finset V) : Prop :=
  T ⊆ U ∧ ∀ u ∈ T, ∀ v ∈ U, G.Adj u v → v ∈ T

private lemma component_exists (G : SimpleGraph V) (hu : U.Nonempty) :
    ∃ T, T.Nonempty ∧ Sealed G U T ∧
      ∀ W, W.Nonempty → Sealed G T W → W = T := by
  classical
  let F := U.powerset.filter fun T => T.Nonempty ∧ Sealed G U T
  have h : U ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hu,
    Subset.rfl, fun _ _ _ hv _ => hv⟩
  obtain ⟨T, hT, small⟩ := exists_min_image F Finset.card ⟨U, h⟩
  obtain ⟨ht, sub, closed⟩ := (mem_filter.mp hT).2
  refine ⟨T, ht, ⟨sub, closed⟩, ?_⟩
  rintro W hw ⟨ws, wc⟩
  have wu := ws.trans sub
  exact eq_of_subset_of_card_le ws (small W (mem_filter.mpr ⟨mem_powerset.mpr wu, hw,
    wu, fun a ha b hb e => wc _ ha _ (closed _ (ws ha) _ hb e) e⟩))

-- U lies off the stack path p. Every component of U touches the top x, and
-- vertices of U have no other exits except to vertices of the stack.
private structure Pocket (G : SimpleGraph V) (S U : Finset V) {x z : V}
    (p : G.Walk x z) : Prop where
  path : p.IsPath
  inside : U ⊆ S
  disj : ∀ u ∈ U, u ∉ p.support
  exits : ∀ u ∈ U, ∀ v ∈ S, G.Adj u v → v ∈ U ∨ v ∈ p.support
  touches : ∀ W, W.Nonempty → Sealed G U W → ∃ y ∈ W, G.Adj x y

private lemma touches_of_component [DecidableEq V] {T : Finset V} {x : V}
    (minimal : ∀ W, W.Nonempty → Sealed G T W → W = T) (hx : x ∈ T) :
    ∀ W, W.Nonempty → Sealed G (T.erase x) W → ∃ y ∈ W, G.Adj x y := by
  rintro W hw ⟨sub, closed⟩
  by_contra! no
  have eq := minimal W hw ⟨sub.trans (erase_subset ..), fun a ha b hb e =>
    closed a ha b (mem_erase.mpr ⟨by rintro rfl; exact no a ha e.symm, hb⟩) e⟩
  exact notMem_erase x T (sub (eq.symm ▸ hx))

private lemma exists_pocket (grow : Grows G S k B) (hs : S.Nonempty) (hb : 0 < B) :
    ∃ (U : Finset V) (x z : V) (p : G.Walk x z),
      Pocket G S U p ∧ B ≤ U.card ∧ U.card ≤ 2 * B := by
  classical
  let P (n : ℕ) := ∃ (U : Finset V) (x z : V) (p : G.Walk x z),
    Pocket G S U p ∧ B ≤ U.card ∧ U.card = n
  have start : ∃ n, P n := by
    obtain ⟨T, ht, ⟨ts, tc⟩, minimal⟩ := component_exists G hs
    have big : 4 * B < T.card := by
      by_contra! h
      have := grow T T ht Subset.rfl ts h tc
      rw [Nat.add_mul, one_mul] at this
      omega
    obtain ⟨x, hx⟩ := ht
    refine ⟨_, T.erase x, x, x, .nil, ⟨.nil, (erase_subset ..).trans ts, ?_, ?_,
      touches_of_component minimal hx⟩, ?_, rfl⟩
    · intro u hu; simpa using (mem_erase.mp hu).1
    · intro u hu v hv e
      by_cases h : v = x
      · simp [h]
      exact .inl (mem_erase.mpr ⟨h, tc _ (mem_of_mem_erase hu) _ hv e⟩)
    · rw [card_erase_of_mem hx]; omega
  obtain ⟨U, x, z, p, h, big, size⟩ := Nat.find_spec start
  refine ⟨U, x, z, p, h, big, ?_⟩
  obtain ⟨T, ht, hseal, minimal⟩ := component_exists G (card_pos.mp (hb.trans_le big))
  obtain ⟨y, hy, xy⟩ := h.touches T ht hseal
  -- A large component lets us push y. Otherwise discarding it shrinks U.
  have small : T.card ≤ B := by
    by_contra! large
    have next : Pocket G S (T.erase y) (p.cons xy.symm) := by
      refine ⟨h.path.cons (h.disj y (hseal.1 hy)),
        (erase_subset ..).trans (hseal.1.trans h.inside), ?_, ?_, touches_of_component minimal hy⟩
      · intro a ha
        simp [h.disj a (hseal.1 (mem_of_mem_erase ha)), (mem_erase.mp ha).1]
      · intro a ha b hb' e
        obtain ⟨_, at'⟩ := mem_erase.mp ha
        rcases h.exits _ (hseal.1 at') _ hb' e with bu | bp
        · by_cases by' : b = y
          · simp [by']
          exact .inl (mem_erase.mpr ⟨by', hseal.2 _ at' _ bu e⟩)
        · exact .inr (by simp [bp])
    have low := Nat.find_min' start (show P (T.erase y).card from
      ⟨_, _, _, _, next, by rw [card_erase_of_mem hy]; omega, rfl⟩)
    rw [card_erase_of_mem hy] at low
    have := card_le_card hseal.1
    omega
  by_contra! large
  have next : Pocket G S (U \ T) p := by
    refine ⟨h.path, sdiff_subset.trans h.inside,
      fun a ha => h.disj a (mem_sdiff.mp ha).1, ?_, ?_⟩
    · intro a ha b hb' e
      obtain ⟨au, off⟩ := mem_sdiff.mp ha
      exact (h.exits a au b hb' e).imp_left fun bu => mem_sdiff.mpr
        ⟨bu, fun bt => off (hseal.2 b bt a au e.symm)⟩
    · rintro W hw ⟨ws, wc⟩
      refine h.touches W hw ⟨ws.trans sdiff_subset, ?_⟩
      intro a ha b bu e
      obtain ⟨au, off⟩ := mem_sdiff.mp (ws ha)
      exact wc a ha b (mem_sdiff.mpr ⟨bu, fun bt => off (hseal.2 b bt a au e.symm)⟩) e
  have low := Nat.find_min' start (show P (U \ T).card from
    ⟨_, _, _, _, next, by rw [card_sdiff_of_subset hseal.1]; omega, rfl⟩)
  rw [card_sdiff_of_subset hseal.1] at low
  have := card_pos.mpr ht
  omega

end Exploration

end MathlibExt.GraphTheory.ZeroDensityCycleLengthsErdosProblem72Wanted
