/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
import Mathlib.Data.List.Chain

/-!
# Cutting a null word into monochromatic polygons

A boundary is a list of letters, tagged by their free-product factors. To remove a polygon,
delete a consecutive nonempty block in one factor whose labels multiply to one. After deletion,
positions on opposite sides of the block become adjacent, so subsequent polygons may surround
it but cannot interleave with it.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

variable {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]

/-- A planar disk reduction, built by inserting the boundary labels of one polygon at a time. -/
public inductive DiskReduction : List (Σ i, M i) → Prop
  | nil : DiskReduction []
  | insert (u v : List (Σ i, M i)) (i : ι) (l : List (M i)) (hne : l ≠ [])
      (hone : l.prod = 1) (rest : DiskReduction (u ++ v)) :
      DiskReduction (u ++ l.map (Sigma.mk i) ++ v)

private abbrev Chunk (M : ι → Type*) := Σ i, List (M i)

private def expand (C : List (Chunk M)) : List (Σ i, M i) :=
  C.flatMap fun c ↦ c.2.map (Sigma.mk c.1)

private def contract (c : Chunk M) : Σ i, M i := ⟨c.1, c.2.prod⟩

private def evalWord (l : List (Σ i, M i)) : Monoid.CoprodI M :=
  (l.map fun t ↦ Monoid.CoprodI.of t.2).prod

private theorem eval_expand (C : List (Chunk M)) :
    evalWord (expand C) = evalWord (C.map contract) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    change evalWord (c.2.map (Sigma.mk c.1) ++ expand C) = _
    simpa [evalWord, List.map_append, List.prod_append, List.map_map, Function.comp_def,
      contract, map_list_prod] using congrArg ((Monoid.CoprodI.of (M := M) c.2.prod) * ·) ih

private theorem chunks_nil_of_reduced {C : List (Chunk M)}
    (hc : C.IsChain fun a b ↦ a.1 ≠ b.1) (hn : ∀ c ∈ C, c.2.prod ≠ 1)
    (he : evalWord (expand C) = 1) : C = [] := by
  classical
  let w : Monoid.CoprodI.Word M := {
    toList := C.map contract
    ne_one := by
      intro l hl
      obtain ⟨c, h, rfl⟩ := List.mem_map.mp hl
      exact hn c h
    chain_ne := (List.isChain_map contract).mpr hc }
  have hprod : w.prod = Monoid.CoprodI.Word.empty.prod := (eval_expand C).symm.trans he
  have hw : w = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.equiv.symm.injective hprod
  have hh : C.map contract = [] := congrArg Monoid.CoprodI.Word.toList hw
  simpa using hh

private theorem reduction_of_chunks (C : List (Chunk M)) (he : evalWord (expand C) = 1) :
    DiskReduction (expand C) := by
  classical
  induction C using (measure (List.length (α := Chunk M))).wf.induction with
  | h C ih =>
    have shorter (D : List (Chunk M)) (hD : D.length < C.length) := ih D hD
    by_cases hcut : ∃ c ∈ C, c.2.prod = 1
    · obtain ⟨⟨i, l⟩, hl, h₁⟩ := hcut
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hl
      change l.prod = 1 at h₁
      have hval : evalWord (expand (u ++ v)) = 1 := by
        rw [eval_expand] at he ⊢
        simpa [evalWord, contract, List.map_map, Function.comp_def, h₁, mul_assoc] using he
      have hr := shorter (u ++ v) (by simp) hval
      cases l with
      | nil => simpa [expand] using hr
      | cons a l =>
        simpa [expand, List.append_assoc] using
          DiskReduction.insert (expand u) (expand v) i (a :: l) (List.cons_ne_nil _ _) h₁
            (by simpa [expand] using hr)
    · by_cases hc : C.IsChain fun a b ↦ a.1 ≠ b.1
      · rw [chunks_nil_of_reduced hc (fun c h e ↦ hcut ⟨c, h, e⟩) he]
        exact .nil
      · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
        push Not at hc
        obtain ⟨⟨i, a⟩, ⟨j, b⟩, u, v, rfl, hij⟩ := hc
        change i = j at hij
        subst j
        have hm : expand (u ++ ⟨i, a⟩ :: ⟨i, b⟩ :: v) = expand (u ++ ⟨i, a ++ b⟩ :: v) := by
          simp [expand, List.append_assoc]
        exact hm ▸ shorter (u ++ ⟨i, a ++ b⟩ :: v) (by simp) (hm ▸ he)

/-- A list of letters in an indexed free product represents the identity precisely when it
admits a disk reduction. The cutting procedure never inserts cancelling inverse pairs. -/
public theorem diskReduction_iff {l : List (Σ i, M i)} :
    DiskReduction l ↔ (l.map fun t ↦ Monoid.CoprodI.of t.2).prod = 1 := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | insert u v i b _ hb _ ih =>
      have hcell : (b.map (fun x ↦ Monoid.CoprodI.of (M := M) (i := i) x)).prod = 1 :=
        (map_list_prod _ b).symm.trans (hb ▸ map_one _)
      simpa [List.map_map, Function.comp_def, hcell] using ih
  · intro h
    let C : List (Chunk M) := l.map fun x ↦ ⟨x.1, [x.2]⟩
    have he : expand C = l := by simp [expand, C, List.flatMap_map]
    exact he ▸ reduction_of_chunks C (by rw [he]; exact h)

open Monoid.Coprod

/-- In the binary free product, every null boundary has the same polygon deletion certificate.
The tag `false` denotes the left factor and `true` the right. -/
public theorem diskReduction_of_coprod_eq_one {A : Type*} [Monoid A]
    (l : List (Σ _ : Bool, A))
    (h : (l.map fun t ↦ (if t.1 then inr t.2 else inl t.2 : A ∗ A)).prod = 1) :
    DiskReduction l := by
  let j (b : Bool) : A →* Monoid.CoprodI (fun _ : Bool ↦ A) :=
    Monoid.CoprodI.of (M := fun _ : Bool ↦ A) (i := b)
  let f : A ∗ A →* Monoid.CoprodI (fun _ : Bool ↦ A) := lift (j false) (j true)
  have ht (t : Σ _ : Bool, A) : f (if t.1 then inr t.2 else inl t.2) = j t.1 t.2 := by
    obtain ⟨b, a⟩ := t
    cases b <;> rfl
  apply diskReduction_iff.mpr
  simpa only [map_list_prod, List.map_map, Function.comp_def, ht, map_one] using congrArg f h

end MathlibExt.GroupTheory.WiegoldNormalRank
