/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.FreeRelativeRank
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-! # Splitting off the coefficient group at the identity coset -/

@[expose] public section

namespace Palette.Internal.Diagram
open Monoid Merz
variable {r m n k : ℕ} {I : Type}

/-- Each coefficient block of the reduced formal word uses the indicated exponent palette. -/
def Over (u : I → C) (x : Formal r n) : Prop :=
  ∀ a : F r, (⟨false,a⟩ : Σ i, Part r n i) ∈ syl x → Covers u a

private abbrev Block (r n : ℕ) := Σ i, Part r n i
private def evaluate (l : List (Block r n)) : Formal r n := pr (fun _ a => CoprodI.of a) l

section Cosets
variable (H : Subgroup (Formal r n)) (hb : ∀ a, base r n a ∈ H)

include hb in
private lemma stable (a : F r) (x : Formal r n) : base r n a * x ∈ H ↔ x ∈ H := by
  exact ⟨fun h => by simpa using H.mul_mem (H.inv_mem (hb a)) h, H.mul_mem (hb a)⟩

private noncomputable def skip (H : Subgroup (Formal r n))
    (hb : ∀ a, base r n a ∈ H) : F r →* Equiv.Perm (Formal r n) := by
  classical
  let act := fun (a : F r) (x : Formal r n) => if x ∈ H then x else base r n a * x
  have mul : ∀ a b x, act (a*b) x = act a (act b x) := by
    intro a b x
    by_cases h : x ∈ H <;> simp [act,h,stable H hb,mul_assoc]
  have one : ∀ x, act 1 x = x := fun x => by simp [act]
  exact {
    toFun := fun a => {
      toFun := act a
      invFun := act a⁻¹
      left_inv := fun x => by rw [← mul,inv_mul_cancel,one]
      right_inv := fun x => by rw [← mul,mul_inv_cancel,one] }
    map_one' := Equiv.ext one
    map_mul' := fun a b => Equiv.ext (mul a b) }

private noncomputable def walk (H : Subgroup (Formal r n))
    (hb : ∀ a, base r n a ∈ H) : Formal r n →* Equiv.Perm (Formal r n) :=
  substHom (skip H hb) (fun i => Equiv.mulLeft (sym r i))

private noncomputable def erase (H : Subgroup (Formal r n))
    (hb : ∀ a, base r n a ∈ H) (x : Formal r n) : Formal r n := walk H hb x 1

private lemma step (a : F r) (x : Formal r n) :
    walk H hb (base r n a) x = @ite _ (x ∈ H) (Classical.propDecidable _) x (base r n a * x) := by
  rw [walk,subst_base]; rfl

private lemma variable_step (v : F n) (x : Formal r n) :
    walk H hb (vars r n v) x = vars r n v * x := by
  let regular : F n →* Equiv.Perm (Formal r n) := {
    toFun := fun a => Equiv.mulLeft (vars r n a)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp }
  have eq : (walk H hb).comp (vars r n) = regular := by
    ext i : 1
    change walk H hb (sym r i) = _
    rw [walk,subst_sym]; rfl
  exact DFunLike.congr_fun (DFunLike.congr_fun eq v) x

private lemma coset (x : Formal r n) : x⁻¹ * erase H hb x ∈ H := by
  classical
  induction x using CoprodI.induction_left with
  | one => simp [erase]
  | @mul i a x ih =>
    unfold erase at ih ⊢
    rw [map_mul,Equiv.Perm.mul_apply,mul_inv_rev,mul_assoc]
    cases i
    · change x⁻¹ * ((base r n a)⁻¹ * walk H hb (base r n a) (walk H hb x 1)) ∈ H
      rw [step]
      split
      next h =>
        have hx : x⁻¹ ∈ H := by simpa using H.mul_mem ih (H.inv_mem h)
        exact H.mul_mem hx (H.mul_mem (H.inv_mem (hb a)) h)
      next => rw [inv_mul_cancel_left]; exact ih
    · change x⁻¹ * ((vars r n a)⁻¹ * walk H hb (vars r n a) (walk H hb x 1)) ∈ H
      rw [variable_step,inv_mul_cancel_left]; exact ih

private lemma erase_mem (x : Formal r n) : erase H hb x ∈ H ↔ x ∈ H := by
  have h := coset H hb x
  constructor
  · intro he; simpa using H.inv_mem (H.mul_mem h (H.inv_mem he))
  · intro hx; simpa using H.mul_mem hx h

private lemma equivariant (x y : Formal r n) (hy : y ∈ H) (z : Formal r n) :
    walk H hb x (z*y) = walk H hb x z * y := by
  classical
  induction x using CoprodI.induction_left with
  | one => simp
  | @mul i a x ih =>
    rw [map_mul (walk H hb),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih]
    cases i
    · change walk H hb (base r n a) _ = walk H hb (base r n a) _ * y
      have eq : ∀ w, w * y ∈ H ↔ w ∈ H := fun w =>
        ⟨fun h => by simpa using H.mul_mem h (H.inv_mem hy), fun h => H.mul_mem h hy⟩
      rw [step,step,eq]; split <;> simp [mul_assoc]
    · change walk H hb (vars r n a) _ = walk H hb (vars r n a) _ * y
      rw [variable_step,variable_step,mul_assoc]

private noncomputable def forget (H : Subgroup (Formal r n))
    (hb : ∀ a, base r n a ∈ H) : H →* H where
  toFun x := ⟨erase H hb x, (erase_mem H hb x).mpr x.property⟩
  map_one' := by apply Subtype.ext; change erase H hb 1 = 1; simp [erase]
  map_mul' := by
    intro a b
    apply Subtype.ext
    change erase H hb (a.val * b.val) = erase H hb a.val * erase H hb b.val
    have h := equivariant H hb a.val (erase H hb b.val) ((erase_mem H hb b.val).mpr b.property) 1
    simpa [erase] using h

private lemma erase_base (a : F r) : erase H hb (base r n a) = 1 := by
  rw [erase,step,ite_eq_left (H.one_mem)]

private lemma no_return (l : List (Block r n))
    (hl : ¬∃ (A : List (Block r n)) (a : F r) (B : List (Block r n)),
      l = A ++ (⟨false,a⟩ : Block r n) :: B ∧ evaluate B ∈ H) :
    erase H hb (evaluate l) = evaluate l := by
  induction l with
  | nil => change erase H hb 1 = 1; simp [erase]
  | cons q l ih =>
    specialize ih (by
      rintro ⟨A,a,B,e,h⟩
      exact hl ⟨q :: A,a,B,by rw [e]; rfl,h⟩)
    have e : evaluate (q :: l) = CoprodI.of q.2 * evaluate l := by simp [evaluate,pr]
    rw [e,erase,map_mul,Equiv.Perm.mul_apply]
    unfold erase at ih
    rw [ih]
    rcases q with ⟨i,a⟩
    cases i
    · have h : evaluate l ∉ H := fun k => hl ⟨[],a,l,rfl,k⟩
      exact (step H hb a _).trans (ite_eq_right h)
    · exact variable_step H hb a _

private def outside (l : List (Block r n)) : Prop := ∀ p ∈ l.head?, p.1 ≠ false
private def outsideLast (l : List (Block r n)) : Prop := ∀ p ∈ l.getLast?, p.1 ≠ false

private lemma factor_list (u : I → C) (e : (forget H hb).range ≃* F k)
    (y : Fin k → Formal r n) (hy : ∀ v : F k, FreeGroup.lift y v = (e.symm v).val.val)
    (l : List (Block r n)) (hv : Val l) (hl : evaluate l ∈ H)
    (hu : ∀ a : F r, (⟨false,a⟩ : Block r n) ∈ l → Covers u a) :
    ∃ t : List (Block r k), Val t ∧ substHom (base r n) y (evaluate t) = evaluate l ∧
      (∀ a : F r, (⟨false,a⟩ : Block r k) ∈ t → Covers u a) ∧
      (outside l → outside t) ∧ (outsideLast l → outsideLast t) ∧ (t = [] ↔ l = []) := by
  classical
  by_cases h : ∃ (A : List (Block r n)) (a : F r) (B : List (Block r n)),
      l = A ++ (⟨false,a⟩ : Block r n) :: B ∧ evaluate B ∈ H
  · obtain ⟨A,a,B,rfl,hB⟩ := h
    have he : evaluate (A ++ (⟨false,a⟩ : Block r n) :: B) =
        evaluate A * (base r n a * evaluate B) := by simp [evaluate,pr,base]
    have hA : evaluate A ∈ H := by
      rw [he] at hl
      simpa only [mul_inv_cancel_right] using H.mul_mem hl (H.inv_mem (H.mul_mem (hb a) hB))
    have vA : Val A := ⟨fun p hp => hv.1 p (List.mem_append_left _ hp),
      (List.isChain_append.mp hv.2).1⟩
    have vB : Val B := ⟨fun p hp => hv.1 p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)),
      (List.isChain_append.mp hv.2).2.1.tail⟩
    have va : a ≠ 1 := hv.1 ⟨false,a⟩ (by simp)
    have ha := hu a (by simp)
    have oa : outsideLast A := fun p hp =>
      (List.isChain_append.mp hv.2).2.2 p hp ⟨false,a⟩ (by simp)
    have ob : outside B := fun p hp =>
      ((List.isChain_cons.mp (List.isChain_append.mp hv.2).2.1).1 p hp).symm
    obtain ⟨P,vP,eP,hP,oP,kP,nP⟩ := factor_list u e y hy A vA hA
      (fun _ h => hu _ (List.mem_append_left _ h))
    obtain ⟨Q,vQ,eQ,hQ,oQ,kQ,nQ⟩ := factor_list u e y hy B vB hB
      (fun _ h => hu _ (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
    refine ⟨P ++ (⟨false,a⟩ : Block r k) :: Q,⟨?_,?_⟩,?_,?_,?_,?_,by simp⟩
    · intro p hp
      simp only [List.mem_append,List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · exact vP.1 _ hp
      · exact va
      · exact vQ.1 _ hp
    · apply List.isChain_append.mpr
      refine ⟨vP.2,List.isChain_cons.mpr ⟨fun p hp => (oQ ob p hp).symm,vQ.2⟩,?_⟩
      intro p hp q hq
      simp only [List.head?_cons,Option.mem_def,Option.some.injEq] at hq
      subst q; exact kP oa p hp
    · have ht : evaluate (P ++ (⟨false,a⟩ : Block r k) :: Q) =
          evaluate P * (base r k a * evaluate Q) := by simp [evaluate,pr,base]
      rw [ht,map_mul,map_mul,eP,eQ,subst_base,he]
    · intro b hb'
      simp only [List.mem_append,List.mem_cons] at hb'
      rcases hb' with h | h | h
      · exact hP _ h
      · have hba : b = a := by simpa using h
        rwa [hba]
      · exact hQ _ h
    · intro h
      have hn : A ≠ [] := by intro hm; subst A; exact h ⟨false,a⟩ (by simp) rfl
      have hp : P ≠ [] := mt nP.mp hn
      unfold outside at h ⊢
      rw [List.head?_append_of_ne_nil _ hn] at h
      rw [List.head?_append_of_ne_nil _ hp]; exact oP h
    · intro h
      have hn : B ≠ [] := by intro hm; subst B; exact h ⟨false,a⟩ (by simp) rfl
      have hq : Q ≠ [] := mt nQ.mp hn
      unfold outsideLast at h ⊢
      rw [← List.singleton_append, ← List.append_assoc,List.getLast?_append_of_ne_nil _ hn] at h
      rw [← List.singleton_append, ← List.append_assoc,List.getLast?_append_of_ne_nil _ hq]
      exact kQ h
  · by_cases hn : l = []
    · subst l
      exact ⟨[],⟨by simp,List.isChain_nil⟩,map_one _,by simp,fun _ => by simp [outside],
        fun _ => by simp [outsideLast],by simp⟩
    have he := no_return H hb l h
    let t : H := ⟨evaluate l,hl⟩
    let b := e ((forget H hb).rangeRestrict t)
    have ht : FreeGroup.lift y b = evaluate l := by
      rw [hy]; unfold b; rw [e.symm_apply_apply]; exact he
    have hne : b ≠ 1 := by
      intro e'; rw [e',map_one] at ht
      have ho : syl (evaluate l) = l := syl_eq hv rfl
      rw [← ht,syl_one] at ho
      exact hn ho.symm
    refine ⟨[(⟨true,b⟩ : Block r k)],⟨by simpa using hne,List.isChain_singleton _⟩,?_,
      by simp,fun _ => by simp [outside],fun _ => by simp [outsideLast],by simp [hn]⟩
    rw [show evaluate [(⟨true,b⟩ : Block r k)] = vars r k b by simp [evaluate,pr,vars],
      substHom,vars,CoprodI.lift_of]
    exact ht
termination_by l.length
decreasing_by all_goals subst_vars; simp only [List.length_append,List.length_cons]; omega

private lemma skipped (E : Finset C) (R : Fin r → C → Formal r n)
    (ha : ∀ i a, a ∈ E → R i a = base r n (atom i a))
    (hv : ∀ i a, a ∉ E → ∃ v, R i a = vars r n v)
    (l : Word r) (h : ¬∃ (A : Word r) (p : Letter r) (B : Word r),
      l = A ++ p :: B ∧ p.2 ∈ E ∧ pr R B ∈ H) :
    erase H hb (pr R l) = pr R l := by
  classical
  induction l with
  | nil => change erase H hb 1 = 1; simp [erase]
  | cons p w ih =>
    specialize ih (by
      rintro ⟨A,t,B,h1,h2,h3⟩
      exact h ⟨p :: A,t,B,by rw [h1]; rfl,h2,h3⟩)
    have hp : pr R (p :: w) = R p.1 p.2 * pr R w := by simp [pr]
    rw [hp,erase,map_mul,Equiv.Perm.mul_apply]
    unfold erase at ih; rw [ih]
    by_cases he : p.2 ∈ E
    · have hn : pr R w ∉ H := fun ht => h ⟨[],p,w,rfl,he,ht⟩
      rw [ha _ _ he,step,ite_eq_right hn]
    · obtain ⟨v,hv⟩ := hv p.1 p.2 he
      rw [hv,variable_step]

private lemma loop_piece (e : (forget H hb).range ≃* F k)
    (y : Fin k → Formal r n) (hy : ∀ v : F k, FreeGroup.lift y v = (e.symm v).val.val)
    (E : Finset C) (R : Fin r → C → Formal r n)
    (ha : ∀ i a, a ∈ E → R i a = base r n (atom i a))
    (hv : ∀ i a, a ∉ E → ∃ v, R i a = vars r n v)
    (l : Word r) (hl : Val l) (hm : pr R l ∈ H) (h : ∃ p ∈ l, p.2 ∉ E) :
    ∃ (s : Word r) (b : F k), Val s ∧ s ≠ [] ∧ s.Sublist l ∧ FreeGroup.lift y b = pr R s := by
  classical
  let cuts := fun w : Word r => ∃ (A : Word r) (p : Letter r) (B : Word r),
    w = A ++ p :: B ∧ p.2 ∈ E ∧ pr R B ∈ H
  by_cases hc : cuts l
  · obtain ⟨A,p,B,rfl,hp,hB⟩ := hc
    have ht : pr R (A ++ p :: B) = pr R A * (base r n (atom p.1 p.2) * pr R B) := by
      simp [pr,ha _ _ hp]
    rw [ht] at hm
    have hA : pr R A ∈ H := by
      simpa only [mul_inv_cancel_right] using
        H.mul_mem hm (H.inv_mem (H.mul_mem (hb (atom p.1 p.2)) hB))
    obtain ⟨q,hq,hqe⟩ := h
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨s,b,hs,hn,hsub,hb⟩ := loop_piece e y hy E R ha hv A (val_left hl) hA ⟨q,hq,hqe⟩
      exact ⟨s,b,hs,hn,hsub.trans (List.sublist_append_left ..),hb⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact False.elim (hqe hp)
      have hval := val_right hl
      have v : Val B := ⟨fun a ha => hval.1 _ (List.mem_cons_of_mem _ ha),hval.2.tail⟩
      obtain ⟨s,b,hs,hn,hsub,hb⟩ := loop_piece e y hy E R ha hv B v hB ⟨q,hq,hqe⟩
      exact ⟨s,b,hs,hn,(hsub.cons p).trans (List.sublist_append_right ..),hb⟩
  · have aux := skipped H hb E R ha hv l hc
    have hn : l ≠ [] := by rintro rfl; simp at h
    let b := (forget H hb).rangeRestrict (⟨pr R l,hm⟩ : H)
    exact ⟨l,e b,hl,hn,List.Sublist.refl _,by rw [hy,e.symm_apply_apply]; exact aux⟩
termination_by l.length
decreasing_by all_goals subst_vars; simp only [List.length_append,List.length_cons]; omega

end Cosets

/-- If the coordinates of `z` satisfy a nontrivial relation over the coefficients, they are words
in fewer elements `y`, with coefficient blocks from the same palette. If moreover `z i` is the
marking of a reduced word with an unprotected syllable, then some nonempty reduced word with
syllables from that word is marked by a word in `y`. -/
theorem lower_arity (u : I → C) (z : Fin m → Formal r n) (hz : ∀ i, Over u (z i))
    (hn : ¬Function.Injective (substHom (base r n) z)) :
    ∃ (k : ℕ) (_ : k < m) (y : Fin k → Formal r n) (w : Fin m → Formal r k),
      (∀ i, Over u (w i)) ∧ (∀ i, substHom (base r n) y (w i) = z i) ∧
      ∀ (E : Finset C) (R : Fin r → C → Formal r n),
        (∀ i a, a ∈ E → R i a = base r n (atom i a)) →
        (∀ i a, a ∉ E → ∃ v, R i a = vars r n v) →
        ∀ (i : Fin m) (l : Word r), Val l → pr R l = z i → (∃ p ∈ l, p.2 ∉ E) →
          ∃ (s : Word r) (b : F k), Val s ∧ s ≠ [] ∧ s ⊆ l ∧ FreeGroup.lift y b = pr R s := by
  let H := (substHom (base r n) z).range
  have hb : ∀ x, base r n x ∈ H := fun x => ⟨base r m x,subst_base _ _ _⟩
  have hZ : ∀ i, z i ∈ H := fun i => ⟨sym r i,subst_sym _ _ _⟩
  obtain ⟨l,hl,⟨e⟩⟩ := range_rank _ hn
  let a := (base r n).codRestrict H hb
  let p := (specialize (1 : Fin n → F r)).comp H.subtype
  have hp : ∀ x, p (a x) = x := fun x => specialize_base (1 : Fin n → F r) x
  have hq : ∀ x, forget H hb (a x) = 1 := fun x => Subtype.ext (erase_base H hb x)
  obtain ⟨k,hk,⟨d⟩⟩ := complement_rank e a p hp (forget H hb) hq hl
  let b := H.subtype.comp ((forget H hb).range.subtype.comp d.symm.toMonoidHom)
  let y := b ∘ FreeGroup.of
  have hy : ∀ v : F k, FreeGroup.lift y v = (d.symm v).val.val := by
    intro v; exact (FreeGroup.lift_unique b (fun _ => rfl)).symm
  have hmem : ∀ i, evaluate (syl (z i)) ∈ H := by
    intro i; rw [evaluate,pr_syl]; exact hZ i
  choose t ht he hu _ using fun i =>
    factor_list H hb u d y hy _ (syl_val (z i)) (hmem i) (hz i)
  refine ⟨k,hk,y,fun i => evaluate (t i),?_,fun i => (he i).trans (pr_syl _),?_⟩
  · intro i; unfold Over; rw [show syl (evaluate (t i)) = t i from syl_eq (ht i) rfl]; exact hu i
  · intro E R h1 h2 i l hv hl h
    obtain ⟨s,c,hs,hn,hsub,hc⟩ := loop_piece H hb d y hy E R h1 h2 l hv (by rw [hl]; exact hZ i) h
    exact ⟨s,c,hs,hn,hsub.subset,hc⟩

end Palette.Internal.Diagram
