/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GreedyChoice
public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.SlotReference
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# From failure of an embedding to a blocked choice tree

At each stage the least remaining rank forms an independent batch. Vertices already
placed respect all earlier edges and see the seed rows of all other colours. Thus the
cost of every vertex in this batch equals its full candidate deficit.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

open Equiv

variable {V J I X : Type*} [Fintype V] [LinearOrder J] {s : ℕ}

open Classical in
/-- The neighbours of `v` in strictly earlier batches under the rank function `r`. -/
def earlier (H : SimpleGraph V) (r : V → J) (v : V) : Finset V :=
  univ.filter fun u => H.Adj v u ∧ r u < r v

variable {H : SimpleGraph V} {r : V → J} {v u : V}

/-- By `Finset.mem_filter`, a parent is precisely an adjacent vertex of lower rank. -/
lemma mem_earlier : u ∈ earlier H r v ↔ H.Adj v u ∧ r u < r v := by
  simp [earlier]

variable [DecidableEq V] [Fintype X] [DecidableEq X]
  {G : SimpleGraph X} {a : V → I} {pool : V → Finset X}

private def Placed (H : SimpleGraph V) (r : V → J) (a : V → I) (pool : V → Finset X)
    (G : SimpleGraph X) (z : I → Fin s → X) (σ : Perm X) (T : Finset V) (f : V → X) : Prop :=
  (∀ u ∉ T, ∀ v ∈ T, r u < r v) ∧
  (∀ v ∉ T, f v ∈ pool v ∧ (∀ i, a v ≠ i → ∀ b, G.Adj (σ (f v)) (z i b)) ∧
    ∀ u ∈ earlier H r v, G.Adj (σ (f v)) (σ (f u))) ∧
  ∀ u ∉ T, ∀ v ∉ T, r u = r v → f u = f v → u = v

variable {T : Finset V} {f : V → X} {z : I → Fin s → X} {σ : Perm X}

omit [DecidableEq V] [Fintype X] [DecidableEq X] in
private lemma Placed.done (h : Placed H r a pool G z σ ∅ f)
    (hr : ∀ v u, H.Adj v u → r v ≠ r u)
    (sep : ∀ v u, r v ≠ r u → Disjoint (pool v) (pool u)) : H.IsContained G := by
  refine ⟨⟨⟨σ ∘ f, ?_⟩, σ.injective.comp ?_⟩⟩
  · intro v u e
    rcases lt_or_gt_of_ne (hr v u e) with hl | hl
    · exact ((h.2.1 u (notMem_empty _)).2.2 v (mem_earlier.mpr ⟨e.symm, hl⟩)).symm
    · exact (h.2.1 v (notMem_empty _)).2.2 u (mem_earlier.mpr ⟨e, hl⟩)
  · intro v u he
    by_cases hr' : r v = r u
    · exact h.2.2 v (notMem_empty _) u (notMem_empty _) hr' he
    exact (disjoint_left.mp (sep v u hr') (h.2.1 v (notMem_empty _)).1
      (he.symm ▸ (h.2.1 u (notMem_empty _)).1)).elim

omit [DecidableEq X] in
private lemma Placed.extend (h : Placed H r a pool G z σ T f) {j : V} (hj : j ∈ T)
    (hmin : ∀ v ∈ T, r j ≤ r v) {A : Finset V}
    (ha : ∀ v, v ∈ A ↔ v ∈ T ∧ r v = r j) (g : V → X)
    (outside : ∀ v ∉ A, g v = f v)
    (inside : ∀ v ∈ A, g v ∈ pool v ∧
      σ (g v) ∈ supply G z (a v) (earlier H r v) (σ ∘ f))
    (inj : Set.InjOn g A) : Placed H r a pool G z σ (T \ A) g := by
  have cases' (v) (hv : v ∉ T \ A) : v ∉ T ∨ v ∈ A := by
    by_cases ht : v ∈ T
    · exact Or.inr (by_contra fun h' => hv (mem_sdiff.mpr ⟨ht, h'⟩))
    · exact Or.inl ht
  have eq (v) (hv : v ∉ T) := outside v fun h' => hv ((ha v).mp h').1
  have bound (v) (hv : v ∈ A) := ((ha v).mp hv).2
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hv
    rcases cases' u hu with ho | hi
    · exact h.1 u ho v ht
    · rw [bound u hi]
      exact lt_of_le_of_ne (hmin v ht) fun e => hn ((ha v).mpr ⟨ht, e.symm⟩)
  · intro v hv
    have before : r v ≤ r j := (cases' v hv).elim
      (fun ho => (h.1 v ho j hj).le) fun hi => (bound v hi).le
    have old (u) (hu : u ∈ earlier H r v) : g u = f u :=
      eq u fun h' => ((mem_earlier.mp hu).2.trans_le before).not_ge (hmin u h')
    rcases cases' v hv with ho | hi
    · rw [eq v ho]
      obtain ⟨p, q, e⟩ := h.2.1 v ho
      exact ⟨p, q, fun u hu => by rw [old u hu]; exact e u hu⟩
    · obtain ⟨p, h'⟩ := inside v hi
      obtain ⟨q, e⟩ := mem_supply.mp h'
      exact ⟨p, q, fun u hu => by rw [old u hu]; exact e u hu⟩
  · intro v hv u hu he hgu
    rcases cases' v hv with vo | vi <;> rcases cases' u hu with uo | ui
    · rw [eq v vo, eq u uo] at hgu
      exact h.2.2 v vo u uo he hgu
    · exact ((h.1 v vo j hj).ne (he.trans (bound u ui))).elim
    · exact ((h.1 u uo j hj).ne (he.symm.trans (bound v vi))).elim
    · exact inj vi ui hgu

/-- If adjacent vertices have distinct ranks and distinct colours, all pools are
nonempty, and different ranks use disjoint pools, then failure of containment gives
a blocked tree for every seed, permutation and initial assignment. -/
theorem blocked_of_not_contained (hr : ∀ v u, H.Adj v u → r v ≠ r u)
    (ha : ∀ v u, H.Adj v u → a v ≠ a u)
    (hp : ∀ v, (pool v).Nonempty)
    (sep : ∀ v u, r v ≠ r u → Disjoint (pool v) (pool u)) (fail : ¬H.IsContained G)
    (z : I → Fin s → X) (σ : Perm X) (f : V → X) :
    Blocked pool (earlier H r) (charge pool)
      (fun v => cost G z (a v) (earlier H r v) (pool v) σ) univ f := by
  suffices ∀ T : Finset V, ∀ g : V → X, Placed H r a pool G z σ T g →
      Blocked pool (earlier H r) (charge pool)
        (fun v => cost G z (a v) (earlier H r v) (pool v) σ) T g by
    exact this _ f (by simp [Placed])
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro g hg
    rcases eq_empty_or_nonempty T with ht | ht
    · subst T
      exact (fail (hg.done hr sep)).elim
    obtain ⟨j, hj, hmin⟩ := exists_min_image T r ht
    let A := T.filter fun v => r v = r j
    have ha' (v) : v ∈ A ↔ v ∈ T ∧ r v = r j := mem_filter
    have sub : A ⊆ T := filter_subset _ _
    have ready (v) (hv : v ∈ A) : Disjoint (earlier H r v) T := by
      refine disjoint_left.mpr fun u hu ht' => ?_
      exact (((mem_earlier.mp hu).2.trans_eq ((ha' v).mp hv).2).not_ge (hmin u ht'))
    let C := fun v => available (pool v) σ (supply G z (a v) (earlier H r v) (σ ∘ g))
    refine blocked_batch (C := C) hp sub ready (fun _ _ => filter_subset _ _) ?_ ?_
    · intro g' outside v hv
      have old (u) (hu : u ∈ earlier H r v) : u ∉ T := disjoint_left.mp (ready v hv) hu
      have see : ∀ u ∈ earlier H r v, ∀ b, G.Adj (z (a v) b) (σ (g u)) :=
        fun u hu b => ((hg.2.1 u (old u hu)).2.1 (a v)
          (ha u v (mem_earlier.mp hu).1.symm) b).symm
      rw [cost_congr (g := g) (P := earlier H r v)
        (fun u hu => outside u (fun h => old u hu (sub h)))]
      unfold cost
      split
      · exact rfl
      · contradiction
    · intro g' outside inside inj
      have strict : T \ A ⊂ T := ⟨sdiff_subset, fun hs =>
        (mem_sdiff.mp (hs hj)).2 ((ha' j).mpr ⟨hj, rfl⟩)⟩
      exact ih _ strict g' (hg.extend hj hmin ha' g' outside
        (fun v hv => mem_filter.mp (inside v hv)) inj)

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
