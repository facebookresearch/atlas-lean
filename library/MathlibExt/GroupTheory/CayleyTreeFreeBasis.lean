/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import MathlibExt.Combinatorics.Digraph.DirectedCayley
public import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Free generation from a Cayley tree

When no two elements of the generating set, equal or not, multiply to the identity, a reduced
word gives a walk without immediate backtracking in the undirected Cayley graph.
In a tree, such a walk is a path, so the only reduced word whose evaluation is the identity
is the empty word.

## References

* Clara Löh, *Geometric Group Theory*, July 29, 2022, Theorem 2.3.3, proof on pp. 52–53,
  <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>.
-/

public section

namespace FreeGroupBasis

open SimpleGraph MetaMathlibExt

variable {G : Type*} [Group G] {S : Set G}

private abbrev shadow (S : Set G) := SimpleGraph.fromRel (directedCayleyGraph S).Adj

omit [Group G] in
/-- The undirected graph underlying the directed Cayley graph of `S` is Mathlib's Cayley graph
`SimpleGraph.mulCayley S`. -/
public theorem _root_.MetaMathlibExt.fromRel_directedCayleyGraph_adj_eq_mulCayley [Mul G]
    (S : Set G) :
    SimpleGraph.fromRel (directedCayleyGraph S).Adj = mulCayley S := by
  ext x y
  rw [SimpleGraph.fromRel_adj, mulCayley_adj']
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨s, hs, e⟩ := h
      exact ⟨hne, s, hs, Or.inl e⟩
    · obtain ⟨s, hs, e⟩ := h
      exact ⟨hne, s, hs, Or.inr e.symm⟩
  · rintro ⟨hne, s, hs, e | e⟩
    · exact ⟨hne, Or.inl ⟨s, hs, e⟩⟩
    · exact ⟨hne, Or.inr ⟨s, hs, e.symm⟩⟩

private abbrev signed (a : S × Bool) : G := cond a.2 (a.1 : G) (a.1 : G)⁻¹

private theorem stepAdj (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1) (x : G) (a : S × Bool) :
    (shadow S).Adj x (x * signed a) := by
  obtain ⟨s, b⟩ := a
  have hs : (s : G) ≠ 1 := fun e ↦ h s s.property s s.property (by simp [e])
  cases b
  · refine ⟨?_, Or.inr ⟨s, s.property, inv_mul_cancel_right _ _⟩⟩
    simpa [signed] using hs
  · refine ⟨?_, Or.inl ⟨s, s.property, rfl⟩⟩
    simpa [signed] using hs

private theorem signed_mul_ne_one (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1) (a b : S × Bool)
    (hr : a.1 = b.1 → a.2 = b.2) : signed a * signed b ≠ 1 := by
  obtain ⟨s, p⟩ := a
  obtain ⟨t, q⟩ := b
  cases p <;> cases q
  · simpa [signed, ← mul_inv_rev] using h t t.property s s.property
  · intro e
    have he : (s : G) = t := inv_mul_eq_one.mp e
    exact Bool.noConfusion (hr (Subtype.ext he))
  · intro e
    have he : (s : G) = t := mul_inv_eq_one.mp e
    exact Bool.noConfusion (hr (Subtype.ext he))
  · exact h s s.property t t.property

private def endpoint : G → List (S × Bool) → G
  | x, [] => x
  | x, a :: w => endpoint (x * signed a) w

private theorem endpoint_eq (x : G) (w : List (S × Bool)) :
    endpoint x w = x * (w.map signed).prod := by
  induction w generalizing x with
  | nil => simp [endpoint]
  | cons a w ih => simp [endpoint, ih, mul_assoc]

private def wordWalk (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1) (x : G) (w : List (S × Bool)) :
    (shadow S).Walk x (endpoint x w) :=
  match w with
  | [] => .nil
  | a :: w => .cons (stepAdj h x a) (wordWalk h (x * signed a) w)

private theorem wordWalk_length (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1) (x : G)
    (w : List (S × Bool)) : (wordWalk h x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact congrArg (· + 1) (ih (x * signed a))

private theorem wordWalk_chain (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1) (x : G)
    (w : List (S × Bool)) (hr : FreeGroup.IsReduced w) :
    (wordWalk h x w).edges.IsChain (· ≠ ·) := by
  induction w generalizing x with
  | nil => exact List.isChain_nil
  | cons a w ih =>
    cases w with
    | nil => exact List.isChain_singleton _
    | cons b w =>
      obtain ⟨hab, hbw⟩ := FreeGroup.isReduced_cons_cons.mp hr
      change List.IsChain (· ≠ ·) (s(x, x * signed a) ::
        s(x * signed a, x * signed a * signed b) :: (wordWalk h _ w).edges)
      refine List.isChain_cons_cons.mpr ⟨?_, ih (x * signed a) hbw⟩
      intro e
      rcases Sym2.eq_iff.mp e with hforward | hreverse
      · exact (stepAdj h x a).ne hforward.1
      · apply signed_mul_ne_one h a b hab
        apply mul_left_cancel (a := x)
        simpa only [← mul_assoc, mul_one] using hreverse.1.symm

private theorem reduced_eq_nil (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1) (ht : (shadow S).IsTree)
    (w : List (S × Bool)) (hr : FreeGroup.IsReduced w) (he : (w.map signed).prod = 1) :
    w = [] := by
  let p := wordWalk h 1 w
  have hp : p.IsPath := (ht.isAcyclic.isPath_iff_isChain p).2 (wordWalk_chain h 1 w hr)
  have hend : (1 : G) = endpoint 1 w := by simp [endpoint_eq, he]
  have hz := Walk.length_eq_zero_iff.mpr (hp.nil_iff_eq.mpr hend)
  exact List.length_eq_zero_iff.mp ((wordWalk_length h 1 w).symm.trans hz)

/-- If `S` generates `G`, no two elements of `S`, equal or not, multiply to the identity (so
`1 ∉ S`, `S` contains no involution and `S ∩ S⁻¹ = ∅`), and the undirected Cayley graph of `S`
is a tree, then `G` is free on `S`: the basis is indexed by `S` and sends each formal generator
to its given element of `G`. -/
theorem exists_basis_of_cayley_isTree (S : Set G) (hg : Subgroup.closure S = ⊤)
    (h : ∀ s ∈ S, ∀ t ∈ S, s * t ≠ 1)
    (ht : (SimpleGraph.fromRel (directedCayleyGraph S).Adj).IsTree) :
    IsFreeGroup G ∧ ∃ b : FreeGroupBasis S G, ∀ s : S, b s = s.val := by
  classical
  let φ : FreeGroup S →* G := FreeGroup.lift ((↑) : S → G)
  have hinj : Function.Injective φ := by
    apply φ.ker_eq_bot_iff.mp
    refine bot_unique fun x hx ↦ ?_
    change φ x = 1 at hx
    have he : (x.toWord.map signed).prod = 1 := by
      change φ (FreeGroup.mk x.toWord) = 1
      rwa [FreeGroup.mk_toWord]
    have hw := reduced_eq_nil h ht (FreeGroup.toWord x) FreeGroup.isReduced_toWord he
    change x = 1
    rw [← FreeGroup.mk_toWord (x := x), hw]
    rfl
  have hsurj : Function.Surjective φ :=
    MonoidHom.range_eq_top.mp ((FreeGroup.closure_eq_range S).symm.trans hg)
  let b : FreeGroupBasis S G := .ofRepr (MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm
  exact ⟨b.isFreeGroup, b, fun _ ↦ FreeGroup.lift_apply_of⟩

end FreeGroupBasis
