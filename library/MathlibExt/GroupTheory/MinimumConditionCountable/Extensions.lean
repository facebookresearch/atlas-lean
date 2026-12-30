/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Tactic.Group

/-!
# Extensions and increasing unions of groups with the minimum condition

Directed unions and countable extensions with restrictions on proper subgroups.
-/

/-! ## Unions of chains and the extension criterion -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable

open Set

/- every subgroup of `K` meeting the image of `H` nontrivially is comparable with it -/
private def Rel {H K : Type} [Group H] [Group K] (f : H →* K) : Prop :=
  ∀ M : Subgroup K, M ⊓ f.range ≠ ⊥ → M ≤ f.range ∨ f.range ≤ M

/-- The identity is the only element whose square is one. -/
@[expose] public def NoInv (G : Type) [Group G] : Prop := ∀ g : G, g ^ 2 = 1 → g = 1

private def OneStep : Prop := ∀ (H : Type) [Group H], Countable H → WellFoundedLT (Subgroup H) →
  NoInv H → ∃ (K : Type) (_ : Group K) (f : H →* K), Countable K ∧ WellFoundedLT (Subgroup K) ∧
    NoInv K ∧ Function.Injective f ∧ ¬ Function.Surjective f ∧ Rel f

private structure Str (U : Type) where
  S : Set U
  grp : Group S
  dcc : WellFoundedLT (Subgroup S)
  ninv : NoInv S

attribute [instance] Str.grp

variable {U : Type}

private def Le (A B : Str U) : Prop := ∃ h : A.S ⊆ B.S, ∃ f : A.S →* B.S,
  (∀ a, f a = Set.inclusion h a) ∧ Rel f

private theorem Rel.comp {H K L : Type} [Group H] [Group K] [Group L] {f : H →* K} {g : K →* L}
    (hf : Rel f) (hr : Rel g) : Rel (g.comp f) := by
  intro M hM
  have hle : (g.comp f).range ≤ g.range := by
    rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩
  rcases hr M (fun h => hM (le_bot_iff.1 (h ▸ inf_le_inf_left _ hle))) with h | h
  · have := hf (M.comap g) (by
      intro h0
      apply hM
      rw [eq_bot_iff]
      rintro _ ⟨hx, y, rfl⟩
      have : f y ∈ M.comap g ⊓ f.range := ⟨hx, y, rfl⟩
      rw [h0, Subgroup.mem_bot] at this
      simp [this])
    rcases this with h1 | h1
    · left
      intro x hx
      obtain ⟨k, rfl⟩ := h hx
      obtain ⟨y, rfl⟩ := h1 (show k ∈ M.comap g from hx)
      exact ⟨y, rfl⟩
    · right
      rintro _ ⟨y, rfl⟩
      exact h1 ⟨y, rfl⟩
  · right; exact hle.trans h

private theorem Le.refl (A : Str U) : Le A A :=
  ⟨subset_rfl, MonoidHom.id _, fun a => rfl, fun M _ => Or.inl (by
    intro x _; exact ⟨x, rfl⟩)⟩

private theorem Le.trans {A B C : Str U} (h1 : Le A B) (h2 : Le B C) : Le A C := by
  obtain ⟨h1, f, hf, rf⟩ := h1
  obtain ⟨h2, g, hg, rg⟩ := h2
  refine ⟨h1.trans h2, g.comp f, fun a => ?_, Rel.comp rf rg⟩
  simp [hf, hg]

section union
variable (c : Set (Str U)) (hc : IsChain Le c)

/- underlying set of the union -/
private def US : Set U := ⋃ A ∈ c, A.S

include hc in
private theorem dir {A B : Str U} (hA : A ∈ c) (hB : B ∈ c) : ∃ C ∈ c, Le A C ∧ Le B C := by
  by_cases h : A = B
  · subst h; exact ⟨A, hA, Le.refl _, Le.refl _⟩
  · rcases hc hA hB h with h | h
    · exact ⟨B, hB, h, Le.refl _⟩
    · exact ⟨A, hA, Le.refl _, h⟩

private theorem Le.mul {A B : Str U} (h : Le A B) (x y : A.S) :
    ((x * y : A.S) : U) = ((⟨x, h.1 x.2⟩ * ⟨y, h.1 y.2⟩ : B.S) : U) := by
  obtain ⟨h, f, hf, -⟩ := h
  have := congrArg Subtype.val (map_mul f x y)
  rw [hf, hf, hf] at this
  exact this

private theorem Le.one {A B : Str U} (h : Le A B) : ((1 : A.S) : U) = ((1 : B.S) : U) := by
  obtain ⟨h, f, hf, -⟩ := h
  have := congrArg Subtype.val (map_one f)
  rw [hf] at this
  exact this

private theorem Le.inv {A B : Str U} (h : Le A B) (x : A.S) :
    ((x⁻¹ : A.S) : U) = (((⟨x, h.1 x.2⟩ : B.S)⁻¹ : B.S) : U) := by
  obtain ⟨h, f, hf, -⟩ := h
  have := congrArg Subtype.val (map_inv f x)
  rw [hf, hf] at this
  exact this

include hc in
private theorem exists_two (x y : US c) : ∃ C ∈ c, (x : U) ∈ C.S ∧ (y : U) ∈ C.S := by
  obtain ⟨A, hA, hx⟩ := Set.mem_iUnion₂.1 x.2
  obtain ⟨B, hB, hy⟩ := Set.mem_iUnion₂.1 y.2
  obtain ⟨C, hC, h1, h2⟩ := dir c hc hA hB
  exact ⟨C, hC, h1.1 hx, h2.1 hy⟩

include hc in
private theorem exists_three (x y z : US c) :
    ∃ C ∈ c, (x : U) ∈ C.S ∧ (y : U) ∈ C.S ∧ (z : U) ∈ C.S := by
  obtain ⟨A, hA, hx, hy⟩ := exists_two c hc x y
  obtain ⟨B, hB, hz⟩ := Set.mem_iUnion₂.1 z.2
  obtain ⟨C, hC, h1, h2⟩ := dir c hc hA hB
  exact ⟨C, hC, h1.1 hx, h1.1 hy, h2.1 hz⟩

private theorem subUS {A : Str U} (hA : A ∈ c) : A.S ⊆ US c :=
    fun _ hx => Set.mem_iUnion₂.2 ⟨A, hA, hx⟩

private noncomputable def umul (x y : US c) : US c :=
  let h := exists_two c hc x y
  ⟨((⟨x, h.choose_spec.2.1⟩ * ⟨y, h.choose_spec.2.2⟩ : h.choose.S) : U),
    subUS c h.choose_spec.1 (Subtype.prop _)⟩

private theorem umul_eq {A : Str U} (hA : A ∈ c) (x y : A.S) :
    umul c hc ⟨x, subUS c hA x.2⟩ ⟨y, subUS c hA y.2⟩ = ⟨(x * y : A.S), subUS c hA (x * y).2⟩ := by
  apply Subtype.ext
  have h := exists_two c hc ⟨x, subUS c hA x.2⟩ ⟨y, subUS c hA y.2⟩
  obtain ⟨C, hC, h1, h2⟩ := dir c hc hA (h.choose_spec.1)
  change ((_ * _ : h.choose.S) : U) = _
  rw [h2.mul, h1.mul]

private noncomputable def uinv (x : US c) : US c :=
  let h := Set.mem_iUnion₂.1 x.2
  ⟨(((⟨x, h.choose_spec.2⟩ : h.choose.S)⁻¹ : h.choose.S) : U),
    subUS c h.choose_spec.1 (Subtype.prop _)⟩

include hc in
private theorem uinv_eq {A : Str U} (hA : A ∈ c) (x : A.S) :
    uinv c ⟨x, subUS c hA x.2⟩ = ⟨(x⁻¹ : A.S), subUS c hA (x⁻¹).2⟩ := by
  apply Subtype.ext
  have h := Set.mem_iUnion₂.1 (subUS c hA x.2)
  obtain ⟨C, hC, h1, h2⟩ := dir c hc hA (h.choose_spec.1)
  change (((_ : h.choose.S)⁻¹ : h.choose.S) : U) = _
  rw [h2.inv, h1.inv]

private noncomputable def uone (hne : c.Nonempty) : US c :=
  ⟨((1 : hne.choose.S) : U), subUS c hne.choose_spec (Subtype.prop _)⟩

include hc in
private theorem uone_eq (hne : c.Nonempty) {A : Str U} (hA : A ∈ c) :
    uone c hne = ⟨((1 : A.S) : U), subUS c hA (1 : A.S).2⟩ := by
  apply Subtype.ext
  obtain ⟨C, hC, h1, h2⟩ := dir c hc hA hne.choose_spec
  change ((1 : hne.choose.S) : U) = _
  rw [h2.one, h1.one]

@[reducible] private noncomputable def ugrp (hne : c.Nonempty) : Group (US c) :=
  letI : Mul (US c) := ⟨umul c hc⟩
  letI : One (US c) := ⟨uone c hne⟩
  letI : Inv (US c) := ⟨uinv c⟩
  Group.ofLeftAxioms
    (by
      rintro ⟨x, hx'⟩ ⟨y, hy'⟩ ⟨z, hz'⟩
      obtain ⟨C, hC, hx, hy, hz⟩ := exists_three c hc ⟨x, hx'⟩ ⟨y, hy'⟩ ⟨z, hz'⟩
      change umul c hc (umul c hc _ _) _ = umul c hc _ (umul c hc _ _)
      rw [umul_eq c hc hC ⟨x, hx⟩ ⟨y, hy⟩, umul_eq c hc hC _ ⟨z, hz⟩,
        umul_eq c hc hC ⟨y, hy⟩ ⟨z, hz⟩, umul_eq c hc hC ⟨x, hx⟩, mul_assoc])
    (by
      rintro ⟨x, hx'⟩
      obtain ⟨C, hC, hx⟩ := Set.mem_iUnion₂.1 hx'
      change umul c hc (uone c hne) _ = _
      rw [uone_eq c hc hne hC, umul_eq c hc hC 1 ⟨x, hx⟩]
      simp)
    (by
      rintro ⟨x, hx'⟩
      obtain ⟨C, hC, hx⟩ := Set.mem_iUnion₂.1 hx'
      change umul c hc (uinv c _) _ = uone c hne
      rw [uinv_eq c hc hC ⟨x, hx⟩, umul_eq c hc hC _ ⟨x, hx⟩, uone_eq c hc hne hC]
      simp)

end union

private theorem acc_of_le {K : Type} [Group K] (N : Subgroup K) (hw : WellFoundedLT (Subgroup N))
    (M : Subgroup K) (hM : M ≤ N) : Acc (· < ·) M := by
  have : ∀ P : Subgroup N, Acc (· < ·) (P.map N.subtype) := by
    intro P
    induction P using hw.induction with
    | _ P ih =>
      constructor
      intro Q hQ
      have hQ' : Q = (Q.comap N.subtype).map N.subtype := by
        rw [Subgroup.map_comap_eq, Subgroup.range_subtype]
        exact (inf_eq_right.2 (hQ.le.trans (by rintro _ ⟨x, _, rfl⟩; exact x.2))).symm
      rw [hQ']
      apply ih
      rw [hQ'] at hQ
      exact lt_of_le_of_ne ((Subgroup.map_le_map_iff_of_injective N.subtype_injective).1 hQ.le)
        (by rintro h; rw [h] at hQ; exact lt_irrefl _ hQ)
  have h2 := this (M.comap N.subtype)
  rwa [Subgroup.map_comap_eq, Subgroup.range_subtype, inf_eq_right.2 hM] at h2

/- A directed cover by comparable subgroups with the minimum condition. -/
private theorem dcc_of_cover {K : Type} [Group K] {ι : Type} [Nonempty ι] (N : ι → Subgroup K)
    (hcov : ∀ x, ∃ i, x ∈ N i) (hd : Directed (· ≤ ·) N)
    (hr : ∀ i, Rel (N i).subtype) (hw : ∀ i, WellFoundedLT (Subgroup (N i))) :
    WellFoundedLT (Subgroup K) := by
  classical
  have key (i : ι) := acc_of_le (N i) (hw i)
  have key2 : ∀ M : Subgroup K, M ≠ ⊤ → Acc (· < ·) M := by
    intro M hM
    by_cases hbot : M = ⊥
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact key i M (hbot ▸ bot_le)
    obtain ⟨x, hx, hx1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hbot
    obtain ⟨i, hi⟩ := hcov x
    by_contra hacc
    apply hM
    rw [eq_top_iff]
    intro y _
    obtain ⟨j, hj⟩ := hcov y
    obtain ⟨k, hik, hjk⟩ := hd i j
    rcases hr k M (fun h => hx1 (by
      have : (x : K) ∈ M ⊓ (N k).subtype.range := ⟨hx, by
        rw [Subgroup.range_subtype]; exact hik hi⟩
      rwa [h, Subgroup.mem_bot] at this)) with h | h
    · rw [Subgroup.range_subtype] at h
      exact absurd (key k M h) hacc
    · rw [Subgroup.range_subtype] at h
      exact h (hjk hj)
  refine ⟨fun M => ?_⟩
  by_cases h : M = ⊤
  · subst h
    exact ⟨_, fun Q hQ => key2 Q hQ.ne⟩
  · exact key2 M h

/- the inclusion of a member of the chain into the union -/
private noncomputable def uincl {U : Type} (c : Set (Str U)) (hc : IsChain Le c) (hne : c.Nonempty)
    {A : Str U} (hA : A ∈ c) :
    letI := ugrp c hc hne
    A.S →* US c :=
  letI := ugrp c hc hne
  MonoidHom.mk' (fun x => ⟨x, subUS c hA x.2⟩) (fun x y => (umul_eq c hc hA x y).symm)

private theorem uincl_rel {U : Type} (c : Set (Str U)) (hc : IsChain Le c) (hne : c.Nonempty)
    {A : Str U} (hA : A ∈ c) :
    letI := ugrp c hc hne
    Rel (uincl c hc hne hA) := by
  let := ugrp c hc hne
  intro M hM
  by_cases hall : (uincl c hc hne hA).range ≤ M
  · exact Or.inr hall
  left
  intro x hx
  obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.1 x.2
  obtain ⟨C, hC, h1, h2⟩ := dir c hc hA hB
  obtain ⟨h1s, f, hf, rf⟩ := h1
  have hfi : ∀ a, uincl c hc hne hC (f a) = uincl c hc hne hA a := by
    intro a
    apply Subtype.ext
    rw [hf]; rfl
  rcases rf (M.comap (uincl c hc hne hC)) (by
    obtain ⟨_, ⟨hyM, a, rfl⟩, hy1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hM
    intro hb
    have hfa : f a ∈ M.comap (uincl c hc hne hC) ⊓ f.range := ⟨by
      change uincl c hc hne hC (f a) ∈ M
      rw [hfi]; exact hyM, a, rfl⟩
    rw [hb, Subgroup.mem_bot] at hfa
    exact hy1 (by rw [← hfi, hfa, map_one])) with h | h
  · have hxC : (x : U) ∈ C.S := h2.1 hxB
    obtain ⟨a, ha⟩ := h (show (⟨x, hxC⟩ : C.S) ∈ _ from by
      change uincl c hc hne hC _ ∈ M
      exact hx)
    refine ⟨a, ?_⟩
    rw [← hfi, ha]; rfl
  · exfalso
    apply hall
    rintro _ ⟨a, rfl⟩
    rw [← hfi]
    exact h ⟨a, rfl⟩

private theorem uincl_injective {U : Type} (c : Set (Str U)) (hc : IsChain Le c) (hne : c.Nonempty)
    {A : Str U} (hA : A ∈ c) :
    letI := ugrp c hc hne
    Function.Injective (uincl c hc hne hA) := by
  let := ugrp c hc hne
  intro x y h
  exact Subtype.ext (congrArg (fun z : US c => (z : U)) h)

private theorem dcc_congr {H K : Type} [Group H] [Group K] (e : H ≃* K)
    (h : WellFoundedLT (Subgroup H)) : WellFoundedLT (Subgroup K) :=
  (OrderIso.strictMono e.mapSubgroup.symm).wellFoundedLT

private theorem Rel.range {H K : Type} [Group H] [Group K] {f : H →* K} (h : Rel f) :
    Rel f.range.subtype := by
  intro M hM
  rw [Subgroup.range_subtype] at hM ⊢
  exact h M hM

private theorem uincl_range_le {U : Type} (c : Set (Str U)) (hc : IsChain Le c) (hne : c.Nonempty)
    {A C : Str U} (hA : A ∈ c) (hC : C ∈ c) (h : Le A C) :
    letI := ugrp c hc hne
    (uincl c hc hne hA).range ≤ (uincl c hc hne hC).range := by
  let := ugrp c hc hne
  obtain ⟨h1s, f, hf, -⟩ := h
  rintro _ ⟨a, rfl⟩
  refine ⟨f a, ?_⟩
  apply Subtype.ext
  rw [hf]; rfl

private noncomputable def ustr {U : Type} (c : Set (Str U)) (hc : IsChain Le c) (hne : c.Nonempty) :
    Str U where
  S := US c
  grp := ugrp c hc hne
  dcc := by
    let := ugrp c hc hne
    have : Nonempty c := hne.to_subtype
    refine dcc_of_cover (fun A : c => (uincl c hc hne A.2).range) ?_ ?_ ?_ ?_
    · intro x
      obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.1 x.2
      exact ⟨⟨B, hB⟩, ⟨x, hxB⟩, rfl⟩
    · rintro ⟨A, hA⟩ ⟨B, hB⟩
      obtain ⟨C, hC, h1, h2⟩ := dir c hc hA hB
      exact ⟨⟨C, hC⟩, uincl_range_le c hc hne hA hC h1, uincl_range_le c hc hne hB hC h2⟩
    · intro A
      exact (uincl_rel c hc hne A.2).range
    · intro A
      exact dcc_congr (MonoidHom.ofInjective (uincl_injective c hc hne A.2)) A.1.dcc
  ninv := by
    let := ugrp c hc hne
    intro g hg
    obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.1 g.2
    have h1 : g = uincl c hc hne hB ⟨g, hxB⟩ := rfl
    rw [h1, ← map_pow] at hg
    rw [h1, B.ninv _ (uincl_injective c hc hne hB (hg.trans (map_one _).symm)), map_one]

private theorem le_ustr {U : Type} (c : Set (Str U)) (hc : IsChain Le c) (hne : c.Nonempty)
    {A : Str U} (hA : A ∈ c) : Le A (ustr c hc hne) :=
  ⟨subUS c hA, uincl c hc hne hA, fun _ => rfl, uincl_rel c hc hne hA⟩

/- transport of a proper extension into the ambient uncountable type -/
private theorem exists_lt_of_extension {U : Type} [Uncountable U] (A : Str U) (hA : A.S.Countable)
    (he : ∃ (K : Type) (_ : Group K) (f : A.S →* K), Countable K ∧ WellFoundedLT (Subgroup K) ∧
      NoInv K ∧ Function.Injective f ∧ ¬ Function.Surjective f ∧ Rel f) :
    ∃ B : Str U, Le A B ∧ ¬ Le B A := by
  classical
  have : Countable A.S := hA.to_subtype
  obtain ⟨K, _, f, hK, hKd, hKn, hfi, hfs, hr⟩ := he
  have hunc : (A.Sᶜ).Infinite := by
    intro hfin
    apply not_countable (α := U)
    rw [← Set.countable_univ_iff, ← Set.union_compl_self A.S]
    exact hA.union hfin.countable
  have : Infinite ↥(A.Sᶜ) := hunc.to_subtype
  obtain ⟨g, hg⟩ : ∃ g : K → ↥(A.Sᶜ), Function.Injective g := by
    have : Encodable K := Encodable.ofCountable K
    exact ⟨fun k => Infinite.natEmbedding _ (Encodable.encode k),
      (Infinite.natEmbedding _).injective.comp Encodable.encode_injective⟩
  let j : K → U := fun k => if h : ∃ a, f a = k then (h.choose : U) else g k
  have hj1 : ∀ a, j (f a) = a := by
    intro a
    have h : ∃ b, f b = f a := ⟨a, rfl⟩
    simp only [j, dite_eq_left h]
    exact congrArg Subtype.val (hfi h.choose_spec)
  have hj2 : ∀ k, (¬ ∃ a, f a = k) → j k = g k := fun k h => by simp only [j, dite_eq_right h]
  have hj : Function.Injective j := by
    intro k l hkl
    by_cases h1 : ∃ a, f a = k <;> by_cases h2 : ∃ a, f a = l
    · obtain ⟨a, rfl⟩ := h1
      obtain ⟨b, rfl⟩ := h2
      rw [hj1, hj1] at hkl
      rw [Subtype.ext hkl]
    · obtain ⟨a, rfl⟩ := h1
      rw [hj1, hj2 l h2] at hkl
      exact absurd (hkl ▸ a.2) (g l).2
    · obtain ⟨b, rfl⟩ := h2
      rw [hj1, hj2 k h1] at hkl
      exact absurd (hkl ▸ b.2 : (g k : U) ∈ A.S) (g k).2
    · rw [hj2 k h1, hj2 l h2] at hkl
      exact hg (Subtype.ext hkl)
  let e : K ≃ Set.range j := Equiv.ofInjective j hj
  let : Group (Set.range j) := e.symm.group
  let em : K ≃* Set.range j := (e.symm.mulEquiv).symm
  have hem : ∀ k, (em k : U) = j k := fun k => rfl
  let B : Str U := ⟨Set.range j, inferInstance, dcc_congr em hKd, by
    intro x hx
    have := hKn (em.symm x) (by rw [← map_pow, hx, map_one])
    rw [← em.apply_symm_apply x, this, map_one]⟩
  refine ⟨B, ⟨?_, em.toMonoidHom.comp f, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact ⟨f ⟨x, hx⟩, hj1 _⟩
  · intro a
    apply Subtype.ext
    change (em (f a) : U) = a
    rw [hem, hj1]
  · refine Rel.comp hr ?_
    intro M _
    exact Or.inl (by intro x _; exact ⟨em.symm x, em.apply_symm_apply x⟩)
  · rintro ⟨h, -⟩
    apply hfs
    intro k
    by_contra hk
    have : j k ∈ A.S := h ⟨k, rfl⟩
    rw [hj2 k hk] at this
    exact (g k).2 this

private theorem exists_lt {U : Type} [Uncountable U] (hO : OneStep) (A : Str U)
    (hA : A.S.Countable) :
    ∃ B : Str U, Le A B ∧ ¬ Le B A :=
  exists_lt_of_extension A hA (hO A.S hA.to_subtype A.dcc A.ninv)

private theorem exists_uncountable (hO : OneStep) :
    ∃ (G : Type) (_ : Group G), Uncountable G ∧ WellFoundedLT (Subgroup G) := by
  by_contra hcon
  push Not at hcon
  have hc : ∀ A : Str ℝ, A.S.Countable := by
    intro A
    by_contra h
    refine hcon A.S inferInstance ?_ A.dcc
    rw [← not_countable_iff]
    exact fun h' => h (Set.countable_coe_iff.1 h')
  have : Uncountable ℝ := by
    rw [← not_countable_iff]
    intro h
    exact Cardinal.not_countable_real (Set.countable_univ_iff.2 h)
  -- a starting point
  let A0 : Str ℝ := ⟨{0}, letI : Unique ({0} : Set ℝ) := inferInstance
      { mul := fun _ _ => default, one := default, inv := fun _ => default
        mul_assoc := fun _ _ _ => Subsingleton.elim _ _
        one_mul := fun _ => Subsingleton.elim _ _
        mul_one := fun _ => Subsingleton.elim _ _
        inv_mul_cancel := fun _ => Subsingleton.elim _ _ }, by
      have : Subsingleton (({0} : Set ℝ)) := inferInstance
      exact Finite.to_wellFoundedLT, fun g _ => Subsingleton.elim _ _⟩
  have : Nonempty (Str ℝ) := ⟨A0⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded (r := Le (U := ℝ))
    (fun c hc hne => ⟨ustr c hc hne, fun A hA => le_ustr c hc hne hA⟩)
    (fun h1 h2 => Le.trans h1 h2)
  obtain ⟨B, h1, h2⟩ := exists_lt hO m (hc m)
  exact h2 (hm B h1)

/-- The conjugate `g N g⁻¹` of a subgroup `N`. -/
@[expose] public def cj {K : Type} [Group K] (g : K) (N : Subgroup K) : Subgroup K :=
  N.map (MulAut.conj g).toMonoidHom

/-- Every countable group `H` with the minimum condition on subgroups and without involutions
embeds, properly and malnormally, in a countable group without involutions whose proper subgroups
are finite cyclic or lie in a conjugate of the image of `H`. -/
@[expose] public def RelMonster : Prop := ∀ (H : Type) [Group H], Countable H →
  WellFoundedLT (Subgroup H) → NoInv H →
  ∃ (K : Type) (_ : Group K) (f : H →* K), Countable K ∧ NoInv K ∧ Function.Injective f ∧
    ¬ Function.Surjective f ∧
    (∀ g : K, g ∉ f.range → f.range ⊓ cj g f.range = ⊥) ∧
    ∀ M : Subgroup K, M ≠ ⊤ → (IsCyclic M ∧ Finite M) ∨ ∃ g : K, M ≤ cj g f.range

/-- Membership in `g N g⁻¹` is equivalent to membership of `g⁻¹ x g` in `N`. -/
public theorem mem_cj {K : Type} [Group K] {g x : K} {N : Subgroup K} :
    x ∈ cj g N ↔ g⁻¹ * x * g ∈ N := by
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy
  · intro h; exact ⟨_, h, by simp [mul_assoc]⟩

/- A malnormal embedding with controlled proper subgroups preserves the minimum condition. -/
private theorem oneStep (hR : RelMonster) (H : Type) [Group H] (hc : Countable H)
    (hd : WellFoundedLT (Subgroup H)) (hn : NoInv H) :
    ∃ (K : Type) (_ : Group K) (f : H →* K), Countable K ∧ WellFoundedLT (Subgroup K) ∧
      NoInv K ∧ Function.Injective f ∧ ¬ Function.Surjective f ∧ Rel f := by
  obtain ⟨K, _, f, hK, hKn, hfi, hfs, hmal, hsub⟩ := hR H hc hd hn
  -- conjugates of the image have DCC
  have hconj : ∀ g : K, WellFoundedLT (Subgroup (cj g f.range)) := by
    intro g
    exact dcc_congr ((MonoidHom.ofInjective hfi).trans
      (f.range.equivMapOfInjective _ (MulAut.conj g).injective)) hd
  have hacc : ∀ M : Subgroup K, M ≠ ⊤ → Acc (· < ·) M := by
    intro M hM
    rcases hsub M hM with ⟨-, hfin⟩ | ⟨g, hg⟩
    · exact acc_of_le M (Finite.to_wellFoundedLT) M le_rfl
    · exact acc_of_le _ (hconj g) M hg
  refine ⟨K, inferInstance, f, hK, ⟨fun M => ?_⟩, hKn, hfi, hfs, ?_⟩
  · by_cases h : M = ⊤
    · subst h; exact ⟨_, fun Q hQ => hacc Q hQ.ne⟩
    · exact hacc M h
  · intro M hM
    by_cases htop : M = ⊤
    · exact Or.inr (htop ▸ le_top)
    obtain ⟨x, ⟨hxM, hxf⟩, hx1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hM
    left
    rcases hsub M htop with ⟨hcyc, -⟩ | ⟨g, hg⟩
    · obtain ⟨c, hc⟩ := hcyc.exists_generator
      have hcM : (c : K) ∈ f.range := by
        by_contra hcn
        have hb := hmal c hcn
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨x, hxM⟩)
        have hk' : (c : K) ^ k = x := congrArg Subtype.val hk
        have hcomm : (c : K)⁻¹ * x * c = x := by
          rw [← hk', ← zpow_neg_one, ← zpow_add, ← zpow_add_one]; congr 1; ring
        have : x ∈ f.range ⊓ cj (c : K) f.range := ⟨hxf, mem_cj.2 (by rw [hcomm]; exact hxf)⟩
        rw [hb, Subgroup.mem_bot] at this
        exact hx1 this
      intro y hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hc ⟨y, hy⟩)
      have hk' : (c : K) ^ k = y := congrArg Subtype.val hk
      rw [← hk']
      exact f.range.zpow_mem hcM k
    · have hgf : g ∈ f.range := by
        by_contra hgn
        have : x ∈ f.range ⊓ cj g f.range := ⟨hxf, hg hxM⟩
        rw [hmal g hgn, Subgroup.mem_bot] at this
        exact hx1 this
      have he : cj g f.range = f.range := Subgroup.conj_smul_eq_self_of_mem hgf
      rwa [he] at hg

/-- If `RelMonster` holds, some uncountable group has the minimum condition on subgroups. -/
public theorem exists_uncountable_of_relMonster (hR : RelMonster) :
    ∃ (G : Type) (_ : Group G), Uncountable G ∧ WellFoundedLT (Subgroup G) :=
  exists_uncountable (fun H _ hc hd hn => oneStep hR H hc hd hn)

end MathlibExt.GroupTheory.MinimumConditionCountable

/-! ## Countable quotients with controlled proper subgroups -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable

variable {H K L W : Type} [Group H] [Group K] [Group L] [Group W]

/-- An involution-free codomain, a malnormal embedding and a point outside its image. -/
public structure Protected (f : H →* K) (t : K) : Prop where
  /-- The base homomorphism is injective. -/
  inj : Function.Injective f
  /-- The marked element is outside the image of the base group. -/
  outside : t ∉ f.range
  /-- The codomain has no involutions. -/
  odd : NoInv K
  /-- An element conjugating one nonidentity image element into the image lies in it. -/
  conj : ∀ g a b, a ≠ 1 → g * f a * g⁻¹ = f b → g ∈ f.range

/-- Either `x = 1`, or `x` and `y` lie in one conjugate of the image of `f`, or `x` has finite order
and `y ∈ ⟨x⟩`, or every subgroup containing `x` and `y` contains `z`. -/
@[expose] public def Decision (f : H →* K) (x y z : K) : Prop :=
  x = 1 ∨ (∃ g : K, x ∈ cj g f.range ∧ y ∈ cj g f.range) ∨
    (IsOfFinOrder x ∧ y ∈ Subgroup.zpowers x) ∨
    ∀ M : Subgroup K, x ∈ M → y ∈ M → z ∈ M

private theorem Decision.map {f : H →* K} {x y z : K} (d : Decision f x y z) (p : K →* L) :
    Decision (p.comp f) (p x) (p y) (p z) := by
  rcases d with h | ⟨g, hx, hy⟩ | ⟨hx, hy⟩ | h
  · exact Or.inl (by rw [h, map_one])
  · have aux : ∀ a ∈ cj g f.range, p a ∈ cj (p g) (p.comp f).range := by
      intro a ha
      rw [mem_cj] at ha ⊢
      obtain ⟨b, hb⟩ := ha
      exact ⟨b, by simp only [MonoidHom.comp_apply, hb, map_mul, map_inv]⟩
    exact Or.inr (Or.inl ⟨p g, aux x hx, aux y hy⟩)
  · obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact Or.inr (Or.inr (Or.inl ⟨isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n, hn, by rw [← map_pow, he, map_one]⟩, Subgroup.mem_zpowers_iff.mpr
      ⟨k, (map_zpow p x k).symm⟩⟩))
  · exact Or.inr (Or.inr (Or.inr fun M => h (M.comap p)))

private theorem Protected.malnormal {f : H →* K} {t : K} (hp : Protected f t)
    (g : K) (hg : g ∉ f.range) : f.range ⊓ cj g f.range = ⊥ := by
  by_contra h
  obtain ⟨x, ⟨⟨b, hb⟩, y, ⟨a, rfl⟩, rfl⟩, hx⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left h
  apply hg
  exact hp.conj g a b (by rintro rfl; simp at hx) hb.symm

private theorem classify {f : H →* K} {t : K} (hp : Protected f t)
    (hd : ∀ x y z, Decision f x y z) (M : Subgroup K) (hm : M ≠ ⊤) :
    (IsCyclic M ∧ Finite M) ∨ ∃ g : K, M ≤ cj g f.range := by
  by_cases h : M = ⊥
  · exact Or.inr ⟨1, h ▸ bot_le⟩
  obtain ⟨x, hx, hx1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left h
  obtain ⟨z, -, hz⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hm)
  have pair (y : K) (hy : y ∈ M) : (∃ g : K, x ∈ cj g f.range ∧ y ∈ cj g f.range) ∨
      (IsOfFinOrder x ∧ y ∈ Subgroup.zpowers x) := by
    rcases hd x y z with h1 | h1 | h1 | h1
    · exact absurd h1 hx1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact absurd (h1 M hx hy) hz
  by_cases hxc : ∃ g : K, x ∈ cj g f.range
  · obtain ⟨g, hg⟩ := hxc
    refine Or.inr ⟨g, ?_⟩
    intro y hy
    rcases pair y hy with ⟨u, hu, hyu⟩ | ⟨-, hyp⟩
    · have hc : g⁻¹ * u ∈ f.range := by
        by_contra hnu
        have hx' : g⁻¹ * x * g ∈ f.range ⊓ cj (g⁻¹ * u) f.range :=
          ⟨mem_cj.mp hg, mem_cj.mpr (by simpa [mul_assoc] using mem_cj.mp hu)⟩
        rw [hp.malnormal _ hnu, Subgroup.mem_bot] at hx'
        apply hx1
        simpa [mul_assoc] using congrArg (fun b => g * b * g⁻¹) hx'
      have he : cj (g⁻¹ * u) f.range = f.range := Subgroup.conj_smul_eq_self_of_mem hc
      rw [mem_cj, ← he, mem_cj]
      simpa [mul_assoc] using mem_cj.mp hyu
    · exact Subgroup.zpowers_le.mpr hg hyp
  · have all (y : K) (hy : y ∈ M) : IsOfFinOrder x ∧ y ∈ Subgroup.zpowers x := by
      rcases pair y hy with ⟨g, hg, -⟩ | h'
      · exact absurd ⟨g, hg⟩ hxc
      · exact h'
    have heq : M = Subgroup.zpowers x :=
      le_antisymm (fun y hy => (all y hy).2) (Subgroup.zpowers_le.mpr hx)
    rw [heq]
    exact Or.inl ⟨inferInstance, (all x hx).1.finite_zpowers⟩

/-- A quotient of `W` protecting the map from `H` and the marked element. -/
public structure Stage (i : H →* W) (t : W) where
  /-- The quotient group at this stage. -/
  G : Type
  /-- The group structure on the quotient. -/
  group : Group G
  /-- The quotient homomorphism from the original group. -/
  q : W →* G
  /-- Every group element at this stage has a representative in the original group. -/
  onto : Function.Surjective q
  /-- The quotient protects the base map and the marked element. -/
  keep : Protected (q.comp i) (q t)

attribute [instance] Stage.group

variable {i : H →* W} {t : W}

/-- Every triple of words admits a decision at a further quotient in the family. -/
@[expose] public def Dense (A : Set (Stage i t)) : Prop := ∀ s ∈ A, ∀ x y z : W,
  ∃ u ∈ A, s.q.ker ≤ u.q.ker ∧ Decision (u.q.comp i) (u.q x) (u.q y) (u.q z)

private theorem sequence [Countable W] {A : Set (Stage i t)} (ha : A.Nonempty) (hd : Dense A) :
    ∃ s : ℕ → Stage i t, Monotone (fun n => (s n).q.ker) ∧
      ∀ x y z : W, ∃ n, Decision ((s n).q.comp i) ((s n).q x) ((s n).q y) ((s n).q z) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (W × W × W)
  have step (n : ℕ) (s : A) : ∃ u : A, s.val.q.ker ≤ u.val.q.ker ∧
      Decision (u.val.q.comp i) (u.val.q (e n).1) (u.val.q (e n).2.1) (u.val.q (e n).2.2) := by
    obtain ⟨u, hu, hle, d⟩ := hd s.val s.property (e n).1 (e n).2.1 (e n).2.2
    exact ⟨⟨u, hu⟩, hle, d⟩
  choose next hn using step
  let s : ℕ → A := Nat.rec ⟨ha.choose, ha.choose_spec⟩ next
  refine ⟨fun n => (s n).val, monotone_nat_of_le_succ (fun n => (hn n (s n)).1), ?_⟩
  intro x y z
  obtain ⟨n, h⟩ := he (x, y, z)
  refine ⟨n + 1, ?_⟩
  have d := (hn n (s n)).2
  rw [h] at d
  exact d

private theorem limitProtected (s : ℕ → Stage i t) (hs : Monotone (fun n => (s n).q.ker))
    (p : W →* K) (honto : Function.Surjective p) (hker : p.ker = ⨆ n, (s n).q.ker) :
    Protected (p.comp i) (p t) := by
  have eq (x y : W) : p x = p y ↔ ∃ n, (s n).q x = (s n).q y := by
    simp only [MonoidHom.eq_iff, hker, Subgroup.mem_iSup_of_directed hs.directed_le]
  constructor
  · intro a b hab
    obtain ⟨n, hn⟩ := (eq (i a) (i b)).mp hab
    exact (s n).keep.inj hn
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := (eq (i a) t).mp ha
    exact (s n).keep.outside ⟨a, hn⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := honto x
    obtain ⟨n, hn⟩ := (eq (a ^ 2) 1).mp (by rw [map_pow, map_one, hx])
    rw [map_pow, map_one] at hn
    rw [← map_one p, eq]
    exact ⟨n, by rw [map_one, (s n).keep.odd _ hn]⟩
  · intro g a b ha he
    obtain ⟨w, rfl⟩ := honto g
    obtain ⟨n, hn⟩ := (eq (w * i a * w⁻¹) (i b)).mp (by
      simpa only [map_mul, map_inv, MonoidHom.comp_apply] using he)
    rw [map_mul, map_mul, map_inv] at hn
    obtain ⟨c, hc⟩ := (s n).keep.conj _ a b ha hn
    exact ⟨c, (eq (i c) w).mpr ⟨n, hc⟩⟩

/-- If `W` is countable and a nonempty family of stages for `i : H →* W` and `t` is dense,
then `H` embeds properly and malnormally in a countable group without involutions whose proper
subgroups are finite cyclic or lie in a conjugate of the image of `H`. -/
public theorem monsterOfDense [Countable W] {A : Set (Stage i t)} (ha : A.Nonempty) (hd : Dense A) :
    ∃ (K : Type) (_ : Group K) (f : H →* K), Countable K ∧ NoInv K ∧ Function.Injective f ∧
      ¬ Function.Surjective f ∧ (∀ g : K, g ∉ f.range → f.range ⊓ cj g f.range = ⊥) ∧
      ∀ M : Subgroup K, M ≠ ⊤ → (IsCyclic M ∧ Finite M) ∨ ∃ g : K, M ≤ cj g f.range := by
  obtain ⟨s, hs, hd'⟩ := sequence ha hd
  let N := ⨆ n, (s n).q.ker
  let p := QuotientGroup.mk' N
  have honto := QuotientGroup.mk'_surjective N
  have hker : p.ker = N := QuotientGroup.ker_mk' N
  have hp := limitProtected s hs p honto hker
  refine ⟨W ⧸ N, inferInstance, p.comp i, honto.countable, hp.odd, hp.inj,
    fun h => hp.outside (h (p t)), hp.malnormal, classify hp ?_⟩
  intro x y z
  obtain ⟨a, rfl⟩ := honto x
  obtain ⟨b, rfl⟩ := honto y
  obtain ⟨c, rfl⟩ := honto z
  obtain ⟨n, d⟩ := hd' a b c
  have hle : (s n).q.ker ≤ p.ker := hker.symm ▸ le_iSup (fun j => (s j).q.ker) n
  let u := (s n).q.liftOfSurjective (G₃ := W ⧸ N) (s n).onto ⟨p, hle⟩
  have hu : u.comp (s n).q = p := by
    exact congrArg Subtype.val (((s n).q.liftOfSurjective (s n).onto).symm_apply_apply
      (⟨p, hle⟩ : {g : W →* W ⧸ N // (s n).q.ker ≤ g.ker}))
  change Decision (p.comp i) (p a) (p b) (p c)
  rw [← hu]
  exact d.map u

end MathlibExt.GroupTheory.MinimumConditionCountable

/-! ## The initial free product -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.FreeExtension

open Monoid CoprodI

variable {I : Type} {F : I → Type} [∀ i, Group (F i)] {i j k : I}

private theorem nontrivialWord (w : NeWord F i j) : w.prod ≠ 1 := by
  classical
  intro h
  have he : w.toWord = Word.empty := Word.equiv.symm.injective h
  exact w.toList_ne_nil (congrArg Word.toList he)

private theorem reducedWord {x : CoprodI F} (h : x ≠ 1) : ∃ (i j : I)
    (w : NeWord F i j), w.prod = x := by
  classical
  let e : CoprodI F ≃ Word F := Word.equiv
  have hne : e x ≠ Word.empty := by
    intro hx
    apply h
    rw [← e.symm_apply_apply x, hx]
    rfl
  obtain ⟨i, j, w, hw⟩ := NeWord.of_word _ hne
  exact ⟨i, j, w, (congrArg e.symm hw).trans (e.symm_apply_apply x)⟩

/-- A free product of countably many countable groups is countable. -/
public theorem wordCountable [Countable I] [∀ i, Countable (F i)] : Countable (CoprodI F) := by
  classical
  have hi : Function.Injective (Word.toList : Word F → List (Σ i, F i)) :=
    fun _ _ h => Word.ext h
  exact (hi.comp Word.equiv.injective).countable

private theorem first (w : NeWord F i j) :
    (i = j ∧ ∃ a : F i, w.prod = of a ∧ w.toList.length = 1) ∨
    ∃ (k : I) (a : F i) (u : NeWord F k j), i ≠ k ∧ w.prod = of a * u.prod ∧
      w.toList.length = u.toList.length + 1 := by
  induction w with
  | singleton a ha => exact Or.inl ⟨rfl, a, NeWord.prod_singleton _ _, rfl⟩
  | @append i j k l u h v ih _ =>
    right
    rcases ih with ⟨rfl, a, ha, hl⟩ | ⟨m, a, w, hne, ha, hl⟩
    · exact ⟨k, a, v, h, by simp [ha], by simp [hl, Nat.add_comm]⟩
    · exact ⟨m, a, w.append h v, hne, by simp [ha, mul_assoc], by simp; omega⟩

private theorem last (w : NeWord F i j) :
    (i = j ∧ ∃ a : F j, w.prod = of a ∧ w.toList.length = 1) ∨
    ∃ (k : I) (a : F j) (u : NeWord F i k), k ≠ j ∧ w.prod = u.prod * of a ∧
      w.toList.length = u.toList.length + 1 := by
  induction w with
  | singleton a ha => exact Or.inl ⟨rfl, a, NeWord.prod_singleton _ _, rfl⟩
  | @append i j k l u h v _ ih =>
    right
    rcases ih with ⟨rfl, a, ha, hl⟩ | ⟨m, a, w, hne, ha, hl⟩
    · exact ⟨j, a, u, h, by simp [ha], by simp [hl]⟩
    · exact ⟨m, a, u.append h w, hne, by simp [ha, mul_assoc], by simp; omega⟩

private theorem infiniteOrder (w : NeWord F i j) (hne : j ≠ i) : ¬ IsOfFinOrder w.prod := by
  have aux (n : ℕ) : ∃ u : NeWord F i j, u.prod = w.prod ^ (n + 1) := by
    induction n with
    | zero => exact ⟨w, (pow_one _).symm⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨u.append hne w, by rw [NeWord.append_prod, hu, pow_succ _ (n + 1)]⟩
  intro h
  obtain ⟨_ | n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  · exact lt_irrefl _ hn
  obtain ⟨u, hu⟩ := aux n
  exact nontrivialWord u (hu.trans he)

private theorem torsion (w : NeWord F i j) (hf : IsOfFinOrder w.prod) :
    ∃ (k : I) (a : F k), IsConj w.prod (of a) := by
  generalize hlen : w.toList.length = n
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    by_cases hij : j = i
    case neg => exact absurd hf (infiniteOrder w hij)
    subst j
    rcases first w with ⟨-, a, ha, -⟩ | ⟨k, a, u, hik, hu, hlu⟩
    · exact ⟨i, a, by rw [ha]⟩
    rcases last u with ⟨h, -⟩ | ⟨l, b, v, hli, hv, hlv⟩
    · exact absurd h hik.symm
    have hc : IsConj w.prod (v.prod * of (b * a)) := by
      rw [isConj_iff]
      exact ⟨(of a)⁻¹, by rw [hu, hv, map_mul]; group⟩
    have hf' : IsOfFinOrder (v.prod * of (b * a)) := by
      obtain ⟨g, hg⟩ := isConj_iff.mp hc
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← hg, conj_pow, he]; simp⟩
    by_cases he : b * a = 1
    · rw [he, map_one, mul_one] at hc hf'
      obtain ⟨m, x, hx⟩ := ih v.toList.length (by omega) v hf' rfl
      exact ⟨m, x, hc.trans hx⟩
    · apply False.elim
      exact infiniteOrder (v.append hli (NeWord.singleton _ he)) hik (by simpa using hf')

variable (H : Type) [Group H]

/-- The two factors `H` and the infinite cyclic group, indexed by Booleans. -/
@[expose] public def factor : Bool → Type
  | false => H
  | true => Multiplicative ℤ

/-- Group structures on the factors of the free product. -/
public instance factorGroup : ∀ b, Group (factor H b)
  | false => ‹Group H›
  | true => inferInstanceAs (Group (Multiplicative ℤ))

/-- Both factors are countable if `H` is countable. -/
public instance factorCountable [Countable H] : ∀ b, Countable (factor H b)
  | false => ‹Countable H›
  | true => inferInstanceAs (Countable (Multiplicative ℤ))

/-- The free product of `H` with an infinite cyclic group. -/
public abbrev Words := CoprodI (factor H)

/-- The canonical homomorphism of `H` into the free product. -/
public abbrev inc : H →* Words H := of (M := factor H) (i := false)

/-- The image of the positive generator of the infinite cyclic factor. -/
@[expose]
public def marker : Words H := of (M := factor H) (i := true) (Multiplicative.ofAdd (1 : ℤ))

/-- Every finite-order element of `H ∗ ℤ` lies in a conjugate of the first factor. -/
public theorem parabolic {x : Words H} (hx : IsOfFinOrder x) : ∃ g, x ∈ cj g (inc H).range := by
  by_cases he : x = 1
  · subst x; exact ⟨1, Subgroup.one_mem _⟩
  obtain ⟨i, j, w, rfl⟩ := reducedWord he
  obtain ⟨b, a, ha⟩ := torsion w hx
  obtain ⟨g, hg⟩ := isConj_iff.mp ha.symm
  cases b with
  | false => exact ⟨g, of a, ⟨a, rfl⟩, hg⟩
  | true =>
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    rw [← hg, conj_pow] at hp
    have hpa : a ^ n = 1 := by
      apply of_injective (M := factor H) true
      rw [map_pow, map_one]
      simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) hp
    have ha1 : a = 1 := (isOfFinOrder_iff_eq_one (G := Multiplicative ℤ) a).mp
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpa⟩)
    exact absurd (by rw [← hg, ha1, map_one]; simp) he

end MathlibExt.GroupTheory.MinimumConditionCountable.FreeExtension

/-! ## The marked group and the commuting case -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable

open FreeExtension

variable {H K : Type} [Group H] [Group K]

/-- A stage for the free product with the cyclic generator marked. -/
public abbrev Marked (H : Type) [Group H] := Stage (inc H) (marker H)

/-- An element belongs to a conjugate of the image of `f`. -/
@[expose] public def Parabolic (f : H →* K) (x : K) : Prop := ∃ g : K, x ∈ cj g f.range

/-- Nonparabolic elements of finite order generate malnormal cyclic subgroups. -/
@[expose] public def Isolated (f : H →* K) : Prop := ∀ x, IsOfFinOrder x → ¬ Parabolic f x →
  ∀ y, y ∉ Subgroup.zpowers x → Subgroup.zpowers x ⊓ cj y (Subgroup.zpowers x) = ⊥

/-- Suppose `Protected f t` and `Isolated f` hold. Let `x ≠ 1` commute with `y` and be parabolic
for `f` or of finite order. Then `x` and `y` lie in one conjugate of the image of `f`, or
`x` has finite order and `y ∈ ⟨x⟩`. -/
public theorem commute_case {f : H →* K} {t x y : K} (hp : Protected f t) (hi : Isolated f)
    (hx : x ≠ 1) (he : Parabolic f x ∨ IsOfFinOrder x) (hc : Commute x y) :
    (∃ g, x ∈ cj g f.range ∧ y ∈ cj g f.range) ∨ (IsOfFinOrder x ∧ y ∈ Subgroup.zpowers x) := by
  have hcomm : y⁻¹ * x * y = x := by rw [mul_assoc, hc.eq, inv_mul_cancel_left]
  by_cases h : Parabolic f x
  · obtain ⟨g, hg⟩ := h
    refine Or.inl ⟨g, hg, mem_cj.mpr ?_⟩
    by_contra hn
    have aux : g⁻¹ * x * g ∈ cj (g⁻¹ * y * g) f.range := by
      rw [mem_cj]
      convert mem_cj.mp hg using 1
      calc
        _ = g⁻¹ * (y⁻¹ * x * y) * g := by group
        _ = _ := by rw [hcomm]
    have hm : g⁻¹ * x * g ∈ f.range ⊓ cj (g⁻¹ * y * g) f.range := ⟨mem_cj.mp hg, aux⟩
    rw [hp.malnormal _ hn, Subgroup.mem_bot] at hm
    apply hx
    simpa [mul_assoc] using congrArg (fun z => g * z * g⁻¹) hm
  · have hf := he.resolve_left h
    refine Or.inr ⟨hf, ?_⟩
    by_contra hn
    have hm : x ∈ Subgroup.zpowers x ⊓ cj y (Subgroup.zpowers x) :=
      ⟨Subgroup.mem_zpowers _, mem_cj.mpr (by rw [hcomm]; exact Subgroup.mem_zpowers _)⟩
    rw [hi x hf h y hn, Subgroup.mem_bot] at hm
    exact hx hm

end MathlibExt.GroupTheory.MinimumConditionCountable
