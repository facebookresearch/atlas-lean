/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Ports
public import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartiteDefs
public import Mathlib.Tactic.DeriveFintype

/-!
# The two mirrored networks

An occurrence is a test together with one of its input positions. At each occurrence there
are two blocks, distinguished by a Boolean. The permutation of occurrences specifies the
row-one wires. Neighbors are indexed locally, with index zero reserved for a row's port.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network

open Function TotalColoring

/-- The degree is `n + 3`, so that rows zero, one and two are always available. -/
abbrev Ix (n : ℕ) := Fin (n + 3)

/-- The `n + 4` colors available at degree `n + 3`. -/
abbrev Hue (n : ℕ) := Fin (n + 4)

/-- Vertex positions at one test group, including both copies of each block. -/
inductive Slot (n : ℕ)
  | test (s : Bool)
  | row (s : Bool) (t i : Ix n)
  | col (s : Bool) (t : Ix n) (j : Fin (n + 2))
  deriving DecidableEq, Fintype

open Slot

variable {n : ℕ} {E : Type}

/-- On the second copy, follow wires backwards. -/
def turn (p : Equiv.Perm (E × Ix n)) (s : Bool) : Equiv.Perm (E × Ix n) :=
  if s then p.symm else p

/-- The other endpoint of a row's external edge. -/
def far (p : Equiv.Perm (E × Ix n)) (s : Bool) (o : E × Ix n) (i : Ix n) : E × Slot n :=
  if i = 0 then (o.1, test s)
  else if i = 1 then ((turn p s o).1, row (!s) (turn p s o).2 i)
  else (o.1, row (!s) o.2 i)

/-- The list of neighbors at each vertex, indexed by `Fin (n + 3)`. -/
def nbr (p : Equiv.Perm (E × Ix n)) : E × Slot n → Ix n → E × Slot n
  | (e, test s) => fun t => (e, row s t 0)
  | (e, col s t _) => fun i => (e, row s t i)
  | (e, row s t i) => Fin.cons (far p s (e, t) i) (fun j => (e, col s t j))

/-- Rows on side `s` meet tests and columns on the other side. -/
def side : Slot n → Bool
  | row s _ _ => s
  | col s _ _ | test s => !s

variable (p : Equiv.Perm (E × Ix n))

theorem nbr_injective (v : E × Slot n) : Injective (nbr p v) := by
  rcases v with ⟨e, _ | _ | _⟩
  · intro i j h
    simpa [nbr] using h
  · apply Fin.cons_injective_of_injective
    · simp [far, Set.mem_range]; split_ifs <;> simp
    · intro i j h
      simpa using h
  · intro i j h
    simpa [nbr] using h

theorem nbr_side (v : E × Slot n) (i : Ix n) : side (nbr p v i).2 ≠ side v.2 := by
  rcases v with ⟨e, _ | _ | _⟩
  · simp [nbr, side]
  · cases i using Fin.cases with
    | zero => simp [nbr, far]; split_ifs <;> simp [side]
    | succ j => simp [nbr, side]
  · simp [nbr, side]

theorem nbr_symm (v : E × Slot n) (i : Ix n) : ∃ j, nbr p (nbr p v i) j = v := by
  rcases v with ⟨e, s | ⟨s, t, r⟩ | ⟨s, t, j⟩⟩
  · exact ⟨0, by simp [nbr, far]⟩
  · cases i using Fin.cases with
    | succ j => exact ⟨r, by simp [nbr]⟩
    | zero =>
      by_cases h : r = 0
      · exact ⟨t, by simp [nbr, far, h]⟩
      refine ⟨0, ?_⟩
      by_cases hr : r = 1 <;> cases s <;> simp [nbr, far, h, hr, turn]
  · exact ⟨j.succ, by simp [nbr]⟩

/-- A vertex color and a distinct color per incident edge, with consistency across edges. -/
def Paint : Prop :=
  ∃ (c : E × Slot n → Hue n) (d : E × Slot n → Ix n → Hue n),
    (∀ v i, c v ≠ c (nbr p v i)) ∧ (∀ v i, d v i ≠ c v) ∧ (∀ v, Injective (d v)) ∧
    ∀ v i w j, nbr p v i = w → nbr p w j = v → d v i = d w j

open Classical in
/-- A bijection onto the vertices of a graph with exactly the neighborhoods specified by
`p` makes that graph `(n + 3)`-regular and bipartite. A total coloring with `n + 4` colors
exists exactly when the indexed network has a consistent local coloring. -/
theorem realization {N : ℕ} {es : List (ℕ × ℕ)} (f : E × Slot n ≃ Fin N)
    (hadj : ∀ v w, (Graph (N, es, n + 4)).Adj (f v) (f w) ↔ ∃ i, nbr p v i = w) :
    (Graph (N, es, n + 4)).IsRegularOfDegree (n + 3) ∧ (Graph (N, es, n + 4)).IsBipartite ∧
      (TotalColoringFeasible (N, es, n + 4) ↔ Paint p) := by
  classical
  let G := Graph (N, es, n + 4)
  have adj (v i) : G.Adj (f v) (f (nbr p v i)) := (hadj _ _).mpr ⟨i, rfl⟩
  have at_v (v : E × Slot n) (w : Fin N) (h : G.Adj (f v) w) :
      ∃ i, f (nbr p v i) = w := by
    obtain ⟨w, rfl⟩ := f.surjective w
    obtain ⟨i, rfl⟩ := (hadj _ _).mp h
    exact ⟨i, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨v, rfl⟩ := f.surjective v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have he : G.neighborFinset (f v) = Finset.univ.image (f ∘ nbr p v) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      exact ⟨fun h => (at_v _ _ h).imp fun i hi => ⟨Finset.mem_univ i, hi⟩,
        by rintro ⟨i, _, rfl⟩; exact adj v i⟩
    rw [he, Finset.card_image_of_injective _ (f.injective.comp (nbr_injective p v))]
    simp [Ix]
  · refine ⟨SimpleGraph.Coloring.mk (fun v => if side (f.symm v).2 then (1 : Fin 2) else 0) ?_⟩
    intro v w h
    obtain ⟨v, rfl⟩ := f.surjective v
    obtain ⟨i, rfl⟩ := at_v _ _ h
    simp only [Equiv.symm_apply_apply]
    have := nbr_side p v i
    split_ifs <;> simp_all only [ne_eq, not_true_eq_false, zero_ne_one, one_ne_zero,
      not_false_eq_true]
  let ed (v i) : G.edgeSet := ⟨s(f v, f (nbr p v i)), G.mem_edgeSet.mpr (adj v i)⟩
  have inj (v) : Injective (ed v) := by
    intro i j h
    apply nbr_injective p v
    apply f.injective
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with h' | h'
    · exact h'.2
    · exact h'.2.trans h'.1
  constructor
  · rintro ⟨c, d, hd⟩
    refine ⟨fun v => c (f v), fun v i => d (ed v i), fun v i => c.valid (adj v i),
      fun v i => hd _ _ (by simp [ed]), ?_, ?_⟩
    · intro v i j he
      by_contra hn
      exact d.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨(inj v).ne hn, f v, by simp [ed], by simp [ed]⟩) he
    · intro v i w j h h'
      exact congrArg d (Subtype.ext (by simp [ed, h, h', Sym2.eq_swap]))
  rintro ⟨c, d, hc, hd, hi, hsame⟩
  -- Every edge has a representative at either endpoint. Its color is independent of
  -- which representative is chosen, since the local colors agree across a wire.
  have rep (e : G.edgeSet) (v) (hv : f v ∈ e.val) : ∃ i, ed v i = e := by
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hv
    have h : G.Adj (f v) w := G.mem_edgeSet.mp (hw ▸ e.property)
    obtain ⟨i, rfl⟩ := at_v _ _ h
    exact ⟨i, Subtype.ext hw.symm⟩
  have reps (e : G.edgeSet) : ∃ v i, ed v i = e := by
    have hm : ∃ x, x ∈ e.val := by
      induction e.val using Sym2.inductionOn with
      | _ x y => exact ⟨x, by simp⟩
    obtain ⟨x, hx⟩ := hm
    obtain ⟨v, rfl⟩ := f.surjective x
    exact ⟨v, rep e v hx⟩
  choose root idx he using reps
  let D (e) := d (root e) (idx e)
  have spec (v i) : D (ed v i) = d v i := by
    let e := ed v i
    rcases Sym2.eq_iff.mp (congrArg Subtype.val (he e) :
        s(f (root e), f (nbr p (root e) (idx e))) = s(f v, f (nbr p v i))) with h | h
    · have h1 := f.injective h.1
      have h2 := f.injective h.2
      rw [h1] at h2
      change d (root e) (idx e) = _
      rw [h1, nbr_injective p v h2]
    · exact hsame _ _ _ _ (f.injective h.2) (f.injective h.1.symm)
  refine ⟨SimpleGraph.Coloring.mk (fun x => c (f.symm x)) ?_,
    SimpleGraph.Coloring.mk D ?_, ?_⟩
  · intro v w h
    obtain ⟨v, rfl⟩ := f.surjective v
    obtain ⟨i, rfl⟩ := at_v _ _ h
    simpa using hc v i
  · intro e e' h
    obtain ⟨hne, x, hx, hx'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    obtain ⟨v, rfl⟩ := f.surjective x
    obtain ⟨i, rfl⟩ := rep e v hx
    obtain ⟨j, rfl⟩ := rep e' v hx'
    rw [spec, spec]
    exact (hi v).ne (ne_of_apply_ne _ hne)
  · intro e x hx
    obtain ⟨v, rfl⟩ := f.surjective x
    obtain ⟨i, rfl⟩ := rep e v hx
    change D (ed v i) ≠ c (f.symm (f v))
    rw [spec, f.symm_apply_apply]
    exact hd _ _

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Network
