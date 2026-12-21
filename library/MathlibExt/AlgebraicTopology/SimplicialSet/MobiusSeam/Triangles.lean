/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Two folded triangles with a common boundary circle

Identify edges 01 and 12 of each triangle in the indicated order. The remaining edge 02
is its boundary circle. For bookkeeping put the two triangles in the nerve of the cyclic
group of order four: the successive arrows are 1,1 and 3,3 respectively, so their middle
faces coincide and no other positive-dimensional cells are identified. The ambient cyclic
group is only a labelling device, not the fundamental group of the surface.
-/

@[expose] public noncomputable section

open CategoryTheory SimplexCategory Opposite SSet
open scoped Simplicial

namespace MobiusSeam

abbrev Label := Multiplicative (ZMod 4)
abbrev O := SingleObj.star Label
abbrev N := nerve (SingleObj Label)

def mark : Bool → Label | false => Multiplicative.ofAdd (1 : ZMod 4)
                        | true => Multiplicative.ofAdd (3 : ZMod 4)
abbrev twice : Label := Multiplicative.ofAdd (2 : ZMod 4)
abbrev edge (g : O ⟶ O) : N _⦋1⦌ := ComposableArrows.mk₁ g
abbrev rim := edge twice
abbrev face (b : Bool) : N _⦋2⦌ :=
  ComposableArrows.mk₂ (show O ⟶ O from mark b) (show O ⟶ O from mark b)
abbrev pt : N _⦋0⦌ := ComposableArrows.mk₀ O

lemma face_read (b : Bool) : N.δ 0 (face b) = edge (mark b) ∧ N.δ 1 (face b) = rim ∧
    N.δ 2 (face b) = edge (mark b) := by
  refine ⟨nerve.δ₀_mk₂_eq .., (nerve.δ₁_mk₂_eq ..).trans ?_, nerve.δ₂_mk₂_eq ..⟩
  apply congrArg edge; change mark b * mark b = twice; cases b <;> decide +kernel

lemma only_pt (x : N _⦋0⦌) : x = pt := ComposableArrows.ext₀ (Subsingleton.elim _ _)

private lemma edge_nd (g : O ⟶ O) (hg : g ≠ 𝟙 O) : edge g ∈ N.nonDegenerate 1 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
  rintro ⟨_,⟨j,rfl⟩,v,hv⟩; fin_cases j; rw [only_pt v] at hv
  change N.σ 0 (ComposableArrows.mk₀ O) = _ at hv
  have H := (nerve.σ₀_mk₀_eq O).symm.trans hv
  exact hg (congrArg (fun x : N _⦋1⦌ => x.hom) hv.symm)

private lemma face_nd (b : Bool) : face b ∈ N.nonDegenerate 2 := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
  rintro ⟨_,⟨j,rfl⟩,v,hv⟩
  have hn : mark b ≠ (1 : Label) := by cases b <;> decide +kernel
  fin_cases j
  · have h := congrArg (fun z : N _⦋2⦌ => z.map' 0 1 (by decide) (by decide)) hv
    exact hn (h.symm.trans (v.map_id _))
  · have h := congrArg (fun z : N _⦋2⦌ => z.map' 1 2 (by decide) (by decide)) hv
    exact hn (h.symm.trans (v.map_id _))

abbrev seamSub := Subcomplex.ofSimplex rim
abbrev bandSub (b : Bool) := Subcomplex.ofSimplex (face b)

-- Empty T gives the seam; singletons give the bands; univ gives their double.
def pieces (T : Set Bool) : N.Subcomplex := seamSub ⊔ ⨆ b : T, bandSub b.val

lemma mem_pieces (T : Set Bool) {n : ℕ} (x : N _⦋n⦌) : x ∈ (pieces T).obj _ ↔
    x ∈ seamSub.obj _ ∨ ∃ b : T, x ∈ (bandSub b.val).obj _ := by simp [pieces]

lemma seam_le (b : Bool) : seamSub ≤ bandSub b := by
  rw [Subcomplex.ofSimplex_le_iff, ← (face_read b).2.1]
  exact (bandSub b).map _ (Subcomplex.mem_ofSimplex_obj _)

abbrev Cell (T : Set Bool) : ℕ → Type
  | 0 => Unit | 1 => Option T | 2 => T | _ + 3 => Empty

def raw {T : Set Bool} : (n : ℕ) → Cell T n → N _⦋n⦌
  | 0, _ => pt | 1, none => rim | 1, some b => edge (mark b.val)
  | 2, b => face b.val | _+3, i => i.elim

lemma raw_mem (T : Set Bool) (n : ℕ) (i : Cell T n) : raw n i ∈ (pieces T).obj _ := by
  rw [mem_pieces]; match n, i with
  | 0, _ =>
    left; change pt ∈ _; rw [← only_pt (N.δ 0 rim)]
    exact seamSub.map _ (Subcomplex.mem_ofSimplex_obj _)
  | 1, none => exact Or.inl (Subcomplex.mem_ofSimplex_obj _)
  | 1, some b =>
    right; refine ⟨b,?_⟩; change edge _ ∈ _; rw [← (face_read b.val).1]
    exact (bandSub b.val).map _ (Subcomplex.mem_ofSimplex_obj _)
  | 2, b => exact Or.inr ⟨b, Subcomplex.mem_ofSimplex_obj _⟩
  | _+3, i => exact i.elim

abbrev K (T : Set Bool) := (pieces T).toSSet

def cell (T : Set Bool) (n : ℕ) (i : Cell T n) : K T _⦋n⦌ := ⟨raw n i, raw_mem T n i⟩

lemma cell_nd (T : Set Bool) (n : ℕ) (i : Cell T n) : cell T n i ∈ (K T).nonDegenerate n := by
  apply (SSet.nonDegenerate_iff_of_mono (pieces T).ι _).mp
  match n, i with
  | 0, _ => simp
  | 1, none => exact edge_nd twice (show twice ≠ (1 : Label) by decide +kernel)
  | 1, some b => apply edge_nd; change mark _ ≠ (1 : Label)
                 exact (show ∀ t : Bool, mark t ≠ (1 : Label) by decide +kernel) b.val
  | 2, b => exact face_nd _
  | _+3,i => exact i.elim

private lemma mark_inj : Function.Injective mark := by decide +kernel
private lemma mark_ne (b : Bool) : mark b ≠ twice := by cases b <;> decide +kernel

lemma raw_inj (T : Set Bool) (n : ℕ) : Function.Injective (raw (T := T) n) := by
  match n with
  | 0 => exact fun x y _ => Subsingleton.elim x y
  | 1 =>
    intro x y h; have e := congrArg (fun z : N _⦋1⦌ => z.hom) h
    cases x with
    | none => cases y with
      | none => rfl
      | some c => exact (mark_ne c.val e.symm).elim
    | some c => cases y with
      | none => exact (mark_ne c.val e).elim
      | some t => exact congrArg some (Subtype.ext (mark_inj e))
  | 2 =>
    intro c t h; apply Subtype.ext; apply mark_inj
    exact congrArg (fun z : N _⦋2⦌ => z.map' 0 1 (by decide) (by decide)) h
  | _+3 => exact fun x => x.elim

lemma census (T : Set Bool) (n : ℕ) (x : (K T).nonDegenerate n) :
    ∃ i : Cell T n, raw n i = x.val.val := by
  have nd : x.val.val ∈ N.nonDegenerate n := (SSet.nonDegenerate_iff_of_mono (pieces T).ι _).mpr x.2
  obtain h | ⟨b,h⟩ := (mem_pieces T _).mp x.val.property
  · obtain ⟨f,hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp h
    have := N.mono_of_nonDegenerate ⟨_,nd⟩ f _ hf
    have bound := len_le_of_mono f; change n ≤ 1 at bound
    match n with
    | 0 => exact ⟨(),(only_pt _).symm⟩
    | 1 => rw [eq_id_of_mono f] at hf; exact ⟨none,hf⟩
    | n+2 => omega
  · obtain ⟨f,hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp h
    have := N.mono_of_nonDegenerate ⟨_,nd⟩ f _ hf
    have bound := len_le_of_mono f; change n ≤ 2 at bound
    match n with
    | 0 => exact ⟨(),(only_pt _).symm⟩
    | 1 =>
      obtain ⟨j,rfl⟩ := eq_δ_of_mono f
      fin_cases j
      · exact ⟨some b,(face_read _).1.symm.trans hf⟩
      · exact ⟨none,(face_read _).2.1.symm.trans hf⟩
      · exact ⟨some b,(face_read _).2.2.symm.trans hf⟩
    | 2 => rw [eq_id_of_mono f] at hf; exact ⟨b,hf⟩
    | n+3 => omega

/-- **The nondegenerate cells of the double of the folded triangle.** The model with both
Möbius triangles has one vertex, one common seam edge, one core edge for each band, and one
triangle for each band. There are no higher nondegenerate simplices. Keeping just one or
neither triangle gives, respectively, the band and its boundary circle with the same labels.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the two-band gluing.
The common folded-triangle presentation and exact simplex census are derived here. -/
def cells (T : Set Bool) (n : ℕ) : Cell T n ≃ (K T).nonDegenerate n := Equiv.ofBijective
  (fun i => ⟨cell T n i,cell_nd T n i⟩) ⟨fun _ _ h => raw_inj T n
    (congrArg (fun z : (K T).nonDegenerate n => z.val.val) h), fun x => by
      obtain ⟨i,h⟩ := census T n x; exact ⟨i,Subtype.ext (Subtype.ext h)⟩⟩

end MobiusSeam
