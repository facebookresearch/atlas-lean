/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Spaces
public import MathlibExt.CategoryTheory.DGCoherentPosetIndex.Contraction

/-!
# The contraction preserves endpoints

On the word space from `a` to `b`, the contraction at `b` preserves both endpoints and
lowers cohomological degree from `p` to `p - 1`.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGCoherentPosetIndex

open DGCoherentIndexModels

variable {J k : Type*} [Field k] [PartialOrder J] {a b c : J} {m : ℕ} {p : ℤ}

/-- A generating strict chain has distinct, comparable endpoints. -/
theorem endpoints_lt (g : Generator J a b m) : a < b := by
  simpa only [g.first, g.last] using g.strict
    (show (0 : Fin (m + 2)) < Fin.last (m + 1) from Nat.zero_lt_succ _)

/-- Words point in the direction of the partial order. -/
theorem endpoints_le (w : Word J a b) : a ≤ b := by
  induction w with
  | nil => rfl
  | cons g _ ih => exact (endpoints_lt g).le.trans ih

private def prepend (h : a < b) (g : Generator J b c m) : Generator J a c (m + 1) where
  vertices := Fin.cons a g.vertices
  strict := Fin.strictMono_cons.mpr ⟨fun j ↦ h.trans_le
    (by simpa only [g.first] using g.strict.monotone j.zero_le), g.strict⟩
  first := rfl
  last := g.last

private theorem prepend_interior (h : a < b) (g : Generator J b c m) :
    interior (prepend h g) = b :: interior g := by
  unfold interior
  rw [List.ofFn_succ]
  congr 1
  exact g.first

private theorem prepend_face_segment (h : a < b) (g : Generator J b c m) :
    segment ((prepend h g).face 0) = segment g := by
  simp [segment, interior_face, prepend_interior]

private theorem lower_source (h : a < b) (hbc : b < c) : space k b c p ≤ space k a c p := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨w, rfl⟩, rfl⟩
  cases w with
  | nil => exact (lt_irrefl _ hbc).elim
  | cons g t =>
    simpa only [monomial, encode, prepend_face_segment, Word.degree, SetLike.mem_coe] using
      monomial_mem (k := k) (.cons ((prepend h g).face 0) t) rfl

private theorem cone_monomial_mem (w : Word J a b) :
    cone b (monomial w) ∈ space k a b (w.degree - 1) := by
  induction w with
  | nil a =>
    change cone a (1 : Strings k J) ∈ _
    simp
  | @cons a b c m g w ih =>
    have hab := endpoints_lt g
    cases m with
    | succ m =>
      obtain ⟨v, l, hl⟩ : ∃ v l, interior g = v :: l := ⟨_, _, List.ofFn_succ⟩
      simp only [monomial, encode, segment, hl, List.map_cons, List.cons_append]
      simp only [atom, FreeMonoid.ofList_cons, map_mul]
      change cone c (atom [.inl v] * _) ∈ _
      rw [cone_free_mul]
      exact Submodule.zero_mem _
    | zero =>
      have hg : segment g = [.inr b] := by simp [segment, interior]
      cases w with
      | nil => simp only [monomial, encode, hg, List.append_nil, cone_terminal, Submodule.zero_mem]
      | @cons _ d _ n t z =>
        have hbc := (endpoints_lt t).trans_le (endpoints_le z)
        change cone c (atom (segment g ++ encode (.cons t z))) ∈ _
        simp only [hg, atom, FreeMonoid.ofList_append, map_mul]
        rw [cone_cut_mul hbc.ne]
        apply Submodule.sub_mem
        · simpa only [Word.degree, Nat.cast_zero, neg_zero, zero_add, monomial] using
            lower_source hab hbc ih
        · have hseg : segment (prepend hab t) = .inl b :: segment t := by
            simp [segment, prepend_interior]
          have hm := monomial_mem (k := k) (.cons (prepend hab t) z) rfl
          simpa only [Word.degree, Nat.cast_succ, Nat.cast_zero, neg_zero, zero_add,
            monomial, encode, hseg, List.cons_append, atom, ← map_mul (MonoidAlgebra.of k _),
            ← FreeMonoid.ofList_append, List.nil_append, neg_add_rev,
            sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hm

/-- The contracting homotopy restricts to degree `p - 1` with the same endpoints. -/
theorem cone_mem {x : Strings k J} (hx : x ∈ space k a b p) : cone b x ∈ space k a b (p - 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨⟨w, rfl⟩, rfl⟩ := hx; exact cone_monomial_mem w
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using (space k a b _).add_mem hx hy
  | smul r x _ hx => simpa only [map_smul] using (space k a b _).smul_mem r hx

end MathlibExt.CategoryTheory.DGCoherentPosetIndex
