/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.LiftedDependence
public import MathlibExt.ModelTheory.Internal.RelativeComplement
import Mathlib.Algebra.Group.Subgroup.Finite

/-! # Independent names for unprotected syllables of a tuple -/

@[expose] public section

namespace Palette.Internal.Diagram
open Merz Monoid
variable {r n m : ℕ} {I : Type}

/-- Relabellings of syllable values that respect inverses, send only `1` to `1` and fix `E`. -/
def Fixes (E : Finset C) (d : C → C) : Prop := Regular d ∧ ∀ a ∈ E, d a = a

private lemma finite_mark (r : ℕ) (E : Finset C) (he : ∀ a ∈ E, a⁻¹ ∈ E)
    (T : Finset C) (ht : ∀ a ∈ T, a⁻¹ ∈ T) :
    ∃ (n : ℕ) (R : Fin r → C → Formal r n), Admissible E R ∧
      (∀ i a, a ∉ E → ∃ v, R i a = vars r n v) ∧
      ∀ d, Fixes E d → ∃ y : Fin n → F r, ∀ i a, a ∈ T →
        specialize y (R i a) = atom i (d a) := by
  classical
  let K := Fin r × T
  let n := Fintype.card K
  let e := Fintype.equivFin K
  let token := fun (i : Fin r) (a : C) => if h : a ∈ T then sym r (e (i,⟨a,h⟩)) else 1
  let R : Fin r → C → Formal r n := fun i a =>
    if a ∈ E then base r n (atom i a) else if a = 1 then 1 else
    if 0 < (ex a).toAdd then token i a else (token i a⁻¹)⁻¹
  refine ⟨n,R,⟨?_,fun i a h => ite_eq_left h⟩,?_,?_⟩
  · intro i a
    have hiff : a⁻¹ ∈ E ↔ a ∈ E := ⟨fun h => by simpa using he _ h,he _⟩
    by_cases h : a ∈ E
    · simp [R,hiff,h,atom]
    by_cases ha : a = 1
    · subst a; simp [R,h]
    have hz : (ex a).toAdd ≠ 0 := by
      intro h0
      have heq := ex_spec a; rw [h0,zpow_zero] at heq; exact ha heq.symm
    simp only [R,hiff,h,ha,inv_eq_one,ite_false,inv_inv,map_inv,toAdd_inv]
    split_ifs <;> first | omega | simp
  · intro i a h
    have htok : ∀ b : C, ∃ v, token i b = vars r n v := by
      intro b; unfold token; split
      · exact ⟨_,rfl⟩
      · exact ⟨1,(map_one _).symm⟩
    rw [show R i a = _ from ite_eq_right h]
    split
    · exact ⟨1,(map_one _).symm⟩
    split
    · exact htok a
    · obtain ⟨v,hv⟩ := htok a⁻¹
      exact ⟨v⁻¹,by rw [hv,map_inv]⟩
  · intro d hd
    let y := fun j : Fin n => atom (e.symm j).1 (d (e.symm j).2.val)
    have htok : ∀ i a, a ∈ T → specialize y (token i a) = atom i (d a) := by
      intro i a h
      simp [token,h,y]
    refine ⟨y,fun i a h => ?_⟩
    unfold R
    split
    next he => rw [specialize_base,hd.2 _ he]
    split
    next ha => rw [map_one,ha,(hd.1.2 1).mp rfl]; simp [atom]
    split
    · exact htok _ _ h
    · rw [map_inv,htok _ _ (ht _ h),hd.1.1]; simp [atom]

private abbrev Tag (r n : ℕ) := Σ i, Part r n i

private lemma run_split (P : Letter r → Prop) (l : Word r) (hl : l ≠ []) :
    ∃ A B : Word r, l = A ++ B ∧ A ≠ [] ∧
      (∀ p ∈ A, ∀ q ∈ l.head?, P p ↔ P q) ∧
      (∀ p ∈ B.head?, ∀ q ∈ l.head?, ¬(P p ↔ P q)) := by
  classical
  induction l with
  | nil => contradiction
  | cons p l ih =>
    cases l with
    | nil => exact ⟨[p],[],by simp⟩
    | cons q l =>
      by_cases he : P q ↔ P p
      · obtain ⟨A,B,h,_,hA,hB⟩ := ih (by simp)
        refine ⟨p :: A,B,by rw [h]; rfl,by simp,?_,?_⟩
        · intro a ha b hb
          obtain rfl : p = b := by simpa using hb
          rcases List.mem_cons.mp ha with rfl | ha
          · rfl
          exact (hA _ ha q rfl).trans he
        · intro a ha b hb
          obtain rfl : p = b := by simpa using hb
          exact fun e => hB a ha q rfl (e.trans he.symm)
      · exact ⟨[p],q :: l,by simp [he]⟩

/-- The marked initial factor records whether the first syllable was protected. -/
private lemma mark_over {E : Finset C} {u : I → C} (hu : ∀ a ∈ E, a ∈ Set.range u)
    (R : Fin r → C → Formal r n) (hR : Admissible E R)
    (hV : ∀ i a, a ∉ E → ∃ v, R i a = vars r n v)
    (y : Fin n → F r) (l : Word r) (h : Val l)
    (he : ∀ p ∈ l, specialize y (R p.1 p.2) = atom p.1 p.2) :
    Over u (pr R l) ∧ ∀ p ∈ l.head?, ∀ q ∈ (syl (pr R l)).head?, (p.2 ∈ E ↔ q.1 = false) := by
  classical
  by_cases hn : l = []
  · subst l
    have hs : syl (pr R []) = [] := syl_eq ⟨by simp,List.isChain_nil⟩ rfl
    simp [Over,hs]
  obtain ⟨A,B,e,hA,ha,hb⟩ := run_split (fun p => p.2 ∈ E) l hn
  let p := l.head hn
  have hp : p ∈ l.head? := List.head?_eq_some_head hn
  have va := val_left (show Val (A ++ B) by rwa [← e])
  have vb := val_right (show Val (A ++ B) by rwa [← e])
  have hh : specialize y (pr R A) = eval A := by
    rw [map_pr]; exact pr_congr fun a hm => he a (e ▸ List.mem_append_left _ hm)
  have neq : pr R A ≠ 1 := by
    intro hz; rw [hz,map_one] at hh
    have heq := word_eval va
    rw [← hh,word_one] at heq; exact hA heq.symm
  have block : ∃ t : Tag r n, pr R A = CoprodI.of t.2 ∧ (p.2 ∈ E ↔ t.1 = false) ∧
      (∀ a : F r, (⟨false,a⟩ : Tag r n) = t → Covers u a) := by
    by_cases h1 : p.2 ∈ E
    · refine ⟨⟨false,eval A⟩,?_,by simp [h1],?_⟩
      · change pr R A = base r n (eval A)
        rw [eval,map_pr]
        exact pr_congr fun a hm => hR.2 _ _ ((ha a hm p hp).mpr h1)
      · intro a h'
        have eq : a = eval A := by simpa using h'
        rw [eq]
        apply cover_of_mem
        change ∀ t ∈ word (eval A), _
        rw [word_eval va]; exact fun t ht => hu _ ((ha t ht _ hp).mpr h1)
    · have hm : pr R A ∈ (vars r n).range := by
        unfold pr
        apply Subgroup.list_prod_mem
        intro a haa
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp haa
        obtain ⟨v,hv⟩ := hV q.1 q.2 (mt (ha q hq p hp).mp h1)
        exact ⟨v,hv.symm⟩
      obtain ⟨v,hv⟩ := hm
      exact ⟨⟨true,v⟩,hv.symm,by simp [h1],by simp⟩
  obtain ⟨t,ht,htp,htc⟩ := block
  have htne : t.2 ≠ 1 := fun h => neq (by rw [ht,h,map_one])
  obtain ⟨hb1,hb2⟩ := mark_over hu R hR hV y B vb
    (fun a ha => he a (e ▸ List.mem_append_right _ ha))
  have v : Val (t :: syl (pr R B)) := by
    refine ⟨List.forall_mem_cons.mpr ⟨htne,(syl_val _).1⟩,
      List.isChain_cons.mpr ⟨?_,(syl_val _).2⟩⟩
    intro q hq heq
    have hBn : B ≠ [] := by
      intro hnil; subst B
      rw [show syl (pr R []) = [] from syl_eq ⟨by simp,List.isChain_nil⟩ rfl] at hq
      simp at hq
    have hh := hb2 _ (List.head?_eq_some_head hBn) _ hq
    rw [← heq] at hh
    exact hb _ (List.head?_eq_some_head hBn) p hp (hh.trans htp.symm)
  have hs : syl (pr R l) = t :: syl (pr R B) := by
    apply syl_eq v
    rw [e,pr_append,ht]
    have hpr : ∀ v : List (Tag r n), pr (fun _ a => CoprodI.of a) (t :: v) =
        CoprodI.of t.2 * pr (fun _ a => CoprodI.of a) v := by intro v; simp [pr]
    rw [hpr,pr_syl]
  unfold Over
  rw [hs]
  constructor
  · intro a hm; exact (List.mem_cons.mp hm).elim (htc a) (hb1 a)
  · intro q hq t' ht'
    have hpq : p = q := Option.some.inj (hp.symm.trans hq)
    have htt : t = t' := Option.some.inj ht'
    rwa [← hpq,← htt]
termination_by l.length
decreasing_by
  have := congrArg List.length e
  rw [List.length_append] at this
  have := List.length_pos_of_ne_nil hA
  omega

/-- A marking of the tuple `x` that keeps the syllables with values in `E`, sends the others to the
other factor, and recovers every regular relabelling fixing `E` by specialization. -/
structure Code (E : Finset C) (x : Fin m → F r) (n : ℕ) where
  /-- The common substitution for all coordinates. -/
  R : Fin r → C → Formal r n
  /-- The substitution is compatible with inverses and protected syllables. -/
  adm : Admissible E R
  /-- An unprotected syllable goes to the other factor. -/
  other : ∀ i a, a ∉ E → ∃ v, R i a = vars r n v
  /-- Each regular relabelling fixing `E` is obtained by specializing the marking. -/
  recovery : ∀ d, Fixes E d → ∃ y : Fin n → F r, ∀ i, ∀ p ∈ word (x i),
    specialize y (R p.1 p.2) = atom p.1 (d p.2)

/-- Every finite tuple admits a common marking over a symmetric palette. -/
theorem has_code (E : Finset C) (he : ∀ a ∈ E, a⁻¹ ∈ E) (x : Fin m → F r) :
    ∃ n, Nonempty (Code E x n) := by
  classical
  let T := Finset.univ.biUnion (fun i => ((word (x i)).map Sigma.snd).toFinset)
  let U := T ∪ T.image Inv.inv
  have hU : ∀ a ∈ U, a⁻¹ ∈ U := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ ha))
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [inv_inv]; exact Finset.mem_union.mpr (Or.inl hb)
  obtain ⟨n,R,ha,hv,hh⟩ := finite_mark r E he U hU
  have hmem : ∀ i, ∀ p ∈ word (x i), p.2 ∈ U := fun i p hp =>
    Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩))
  refine ⟨n,⟨R,ha,hv,fun d hd => ?_⟩⟩
  obtain ⟨y,hy⟩ := hh d hd
  exact ⟨y,fun i p hp => hy _ _ (hmem i p hp)⟩

/-- All the coefficient blocks of a marking come from the protected palette. -/
theorem Code.over {E : Finset C} {x : Fin m → F r} (c : Code E x n) {u : I → C}
    (hu : ∀ a ∈ E, a ∈ Set.range u) (i : Fin m) : Over u (mark c.R (x i)) := by
  obtain ⟨y,hy⟩ := c.recovery id ⟨⟨fun _ => rfl,fun _ => Iff.rfl⟩,fun _ _ => rfl⟩
  exact (mark_over hu c.R c.adm c.other y _ (val_word _) (hy i)).1

end Palette.Internal.Diagram
