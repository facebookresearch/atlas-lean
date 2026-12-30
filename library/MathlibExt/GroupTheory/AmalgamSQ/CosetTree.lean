/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Intervals
public import MathlibExt.GroupTheory.AmalgamSQ.Galleries
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.PushoutI

/-!
# The coset tree of an amalgam

Work with the edges of the Bass–Serre tree, represented by cosets of the
amalgamated subgroup. A turn of type `i` passes from one edge to another
incident at a vertex of that type. A gallery therefore spells a reduced word.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ.CosetTree

open Monoid PushoutI

variable {G : Fin 2 → Type} [∀ i, Group (G i)] {C : Type} [Group C]
    (φ : ∀ i, C →* G i)

/-- Edges are left cosets of the image of the common subgroup. -/
abbrev Edge := PushoutI φ ⧸ (base φ).range

/-- The edge at the identity. -/
def origin : Edge φ := ↑(1 : PushoutI φ)

/-- Translating the base edge gives the coset of the translating element, by
`MulAction.Quotient.smul_coe` at the identity. -/
theorem at_origin (p : PushoutI φ) : p • origin φ = (↑p : Edge φ) := by
  rw [origin, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- The stabilizer of the base edge is the image of the common group, by
`MulAction.stabilizer_quotient`. -/
theorem fixes_origin (p : PushoutI φ) : p • origin φ = origin φ ↔ p ∈ (base φ).range := by
  rw [origin, ← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]

private theorem change_rep {p q : PushoutI φ} (he : (↑p : Edge φ) = ↑q) {i : Fin 2}
    (a : G i) : ∃ b : G i, p * of i b = q * of (φ := φ) i a := by
  obtain ⟨c, hc⟩ := QuotientGroup.eq.mp he
  exact ⟨φ i c * a, by rw [map_mul, of_apply_eq_base, hc, ← mul_assoc, mul_inv_cancel_left]⟩

/-- A turn of type `i` is right multiplication of an edge representative by an
element of factor `i`, requiring the edge to change. -/
def turns : Turns (Edge φ) (Fin 2) where
  step x i y := x ≠ y ∧ ∃ (p : PushoutI φ) (a : G i), ↑p = x ∧ ↑(p * of (φ := φ) i a) = y
  flip := by
    rintro _ i _ ⟨ne, p, a, rfl, rfl⟩
    exact ⟨ne.symm, p * of (φ := φ) i a, a⁻¹, rfl, by rw [map_inv, mul_inv_cancel_right]⟩
  fold := by
    rintro _ i _ _ ⟨_, p, a, rfl, rfl⟩ ⟨_, q, b, he, rfl⟩
    obtain ⟨c, hc⟩ := change_rep φ he.symm b
    refine or_iff_not_imp_left.mpr fun h => ⟨h, p, a * c, rfl, ?_⟩
    rw [map_mul, ← mul_assoc, hc]

variable {φ}

theorem translate (p : PushoutI φ) ⦃x : Edge φ⦄ ⦃i : Fin 2⦄ ⦃y : Edge φ⦄
    (s : (turns φ).step x i y) :
    (turns φ).step (p • x) i (p • y) := by
  obtain ⟨ne, q, a, rfl, rfl⟩ := s
  exact ⟨fun e => ne (smul_left_cancel p e), p * q, a, rfl, by rw [mul_assoc]; rfl⟩

theorem of_step (i : Fin 2) (a : G i) (hn : of (φ := φ) i a • origin φ ≠ origin φ) :
    (turns φ).step (origin φ) i (of (φ := φ) i a • origin φ) :=
  ⟨hn.symm, 1, a, rfl, by rw [one_mul, at_origin]⟩

private theorem factor {p : PushoutI φ} {i : Fin 2} {y : Edge φ}
    (s : (turns φ).step (↑p) i y) :
    ∃ a : G i, a ∉ (φ i).range ∧ (↑(p * of (φ := φ) i a) : Edge φ) = y := by
  obtain ⟨ne, q, b, he, rfl⟩ := s
  obtain ⟨a, ha⟩ := change_rep φ he.symm b
  refine ⟨a, ?_, by rw [ha]⟩
  rintro ⟨c, rfl⟩
  apply ne
  rw [← ha, of_apply_eq_base, QuotientGroup.eq, inv_mul_cancel_left]
  exact ⟨c, rfl⟩

open CoprodI (Word)

private theorem word {x y : Edge φ} {i j : Fin 2} {n : ℕ}
    (h : (turns φ).Gallery x i y j n) (p : PushoutI φ) (hp : ↑p = x) :
    ∃ w : Word G, Reduced φ w ∧ w.fstIdx = some i ∧
      (↑(p * ofCoprodI (φ := φ) w.prod) : Edge φ) = y := by
  induction h generalizing p with
  | @one x y i s =>
    subst x
    obtain ⟨a, ha, he⟩ := factor s
    have ne : a ≠ 1 := fun e => ha (e.symm ▸ (φ i).range.one_mem)
    have hi : (Word.empty : Word G).fstIdx ≠ some i := by simp [Word.fstIdx, Word.empty]
    refine ⟨Word.cons a .empty hi ne, ?_, rfl, ?_⟩
    · intro l hl
      simp only [Word.cons_toList, List.mem_cons, Word.empty, List.not_mem_nil, or_false] at hl
      subst l
      exact ha
    · rwa [Word.prod_cons, Word.prod_empty, mul_one, ofCoprodI_of]
  | @cons x y z i j k n s ne _ ih =>
    subst x
    obtain ⟨a, ha, he⟩ := factor s
    obtain ⟨w, hw, hj, hz⟩ := ih _ he
    have hi : w.fstIdx ≠ some i := by rw [hj]; exact fun e => ne (Option.some.inj e.symm)
    have ha' : a ≠ 1 := fun e => ha (e.symm ▸ (φ i).range.one_mem)
    refine ⟨Word.cons a w hi ha', ?_, rfl, ?_⟩
    · intro l hl
      rw [Word.cons_toList, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact ha
      · exact hw l hl
    · rwa [Word.prod_cons, map_mul, ofCoprodI_of, ← mul_assoc]

/-- Mathlib's `Monoid.PushoutI.Reduced.eq_empty_of_mem_range` rules out a nonempty
closed gallery when the common subgroup maps are injective. -/
theorem acyclic (hφ : ∀ i, Function.Injective (φ i)) : (turns φ).Acyclic := by
  intro x i j n h
  obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨w, hw, hi, he⟩ := word h p rfl
  rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left] at he
  rw [Reduced.eq_empty_of_mem_range hφ hw he] at hi
  cases hi

variable (φ)

private theorem from_origin (p : PushoutI φ) :
    ∃ n, (turns φ).Reach (origin φ) (p • origin φ) n := by
  induction p using PushoutI.induction_on with
  | of i a =>
    by_cases e : of (φ := φ) i a • origin φ = origin φ
    · exact ⟨0, Or.inl e.symm⟩
    · exact ⟨1, (Turns.Gallery.one (of_step i a e)).reach⟩
  | base c => exact ⟨0, Or.inl (((fixes_origin φ _).mpr ⟨c, rfl⟩).symm)⟩
  | mul a b ha hb =>
    obtain ⟨n, p⟩ := ha
    obtain ⟨m, q⟩ := hb
    rw [mul_smul]
    refine ⟨n + m, p.trans ?_⟩
    obtain e | ⟨i, j, k, t, hk⟩ := q
    · exact Or.inl (congrArg (a • ·) e)
    · exact (t.map (a • ·) id Function.injective_id (translate a)).reach.mono hk

theorem connected : (turns φ).Connected := by
  intro x y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨n, p⟩ := from_origin φ a
  obtain ⟨m, q⟩ := from_origin φ b
  rw [at_origin] at p q
  exact ⟨_, p.symm.trans q⟩

/-- The metric counting turns between edges of the amalgam. -/
noncomputable def tree (hφ : ∀ i, Function.Injective (φ i)) : Tree (Edge φ) :=
  (connected φ).tree (acyclic hφ)

theorem isometric (hφ : ∀ i, Function.Injective (φ i)) : (tree φ hφ).Isometric (PushoutI φ) :=
  fun p => (connected φ).map_dist (acyclic hφ) _ id Function.injective_id (translate p)

end MathlibExt.GroupTheory.AmalgamSQ.CosetTree
