/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.GroupTheory.MetabelianConjugacy.IntegralUnitsRE

/-!
# Decidability of conjugacy in metabelian quotients of finite-rank free groups

For each normal subgroup of a finite-rank free group containing its second derived subgroup,
the pairs of words that represent conjugate elements in the quotient form a computable
predicate (`quotient_conjugacy`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.MetabelianConjugacy.Internal

noncomputable section

open FreeAbelianGroup (of)

variable {A M G I J : Type} [CommGroup A] [AddCommGroup M] [Group G]

namespace OrbitReduction

open PolynomialSearch

variable {B : Type} [AddCommGroup B] [Module (Pol I) B]

variable {s t : List I} {x y z : B}

variable (K : Submodule (Pol I) (Row I J))

namespace ExtraVariable

variable {D : Type} [AddCommGroup D] [Module (Pol (Option I)) D]

variable {D' : Type} [AddCommGroup D'] [Module (Pol I) D']

namespace Eliminate

variable {R E H : Type} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup H] [Module R H]

variable (T : Module.End R E) (U : Submodule R E)

variable [DecidableEq I]

section Ann

variable {V D : Type} [AddCommGroup V] [Module (Pol I) V]

namespace Separation
open Rank

variable {D : Type} [CommRing D]

variable [Finite I] [Primcodable I]

variable {Z : Type} [Primcodable Z]

/-- For finite, primitively codable `I` and a duplicate-free `s`, families of independent
units on `s` integral in both directions are recursively enumerable. -/
private theorem integral_RE (s : List I) (hs : s.Nodup) : REPred
    (fun p => integral s p ∧ good s p) :=
  integral_RE_proof s hs

/-- For finite, primitively codable `I`, if all members on `s` are units but they are not
all integral in both directions, there is an `i` on `s` with a witness for eliminating `i`
from the list. -/
private theorem proper_pivot (s : List I) (p : Family I) (h : ∀ j ∈ s, IsUnit (member p j))
    (hn : ¬ integral s p) : ∃ i ∈ s, ∃ z, witness (s.erase i) i p z := by
  unfold integral at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨hi,hbad⟩ := not_imp.mp hi
  obtain ⟨a,b,hab,ha,hb⟩ := Places.orient _ (h i hi) hbad
  obtain ⟨K,fieldK,f,V,hv,c,hc,hr⟩ := Places.place p.1 b hb
  have hl : V.valuation (f a) < 1 := by
    have e := congrArg (fun z => V.valuation (f z)) hab
    simp only [map_mul,map_one] at e
    by_contra! h'
    exact hv.not_ge ((le_mul_of_one_le_left zero_le h').trans e.le)
  exact ⟨i,hi,Places.build p i _ (h i hi) (fun j hj => h j (List.mem_of_mem_erase hj))
    a ha f V hl c hc hr⟩

private theorem good_perm {s t : List I} (h : List.Perm s t) (p : Family I)
    : good s p ↔ good t p := by
  simp only [good,distinct,inside,h.mem_iff]

private theorem finite_or {P : I → Z → Prop} (l : List I) (h : ∀ i ∈ l, REPred (P i)) :
    REPred (fun z => ∃ i ∈ l, P i z) := by
  induction l with
  | nil =>
    have he : PrimrecPred (fun _ : Z => false = true) :=
      Primrec.eq.comp (Primrec.const _) (Primrec.const _)
    exact he.computablePred.to_re.of_eq fun _ => by simp
  | cons i l ih =>
    refine (MetaMathlibExt.REPred.or (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).of_eq fun z => ?_
    simp [or_and_right,exists_or]

private theorem good_RE (s : List I) (hs : s.Nodup) : REPred (good s) := by
  induction s using WellFounded.induction (measure List.length).wf with
  | h s ih =>
    let P (i : I) (p : Family I) := ∃ z, witness (s.erase i) i p z ∧ good (s.erase i) (p.1,z.2.1)
    have hw : REPred (fun p => ∃ i ∈ s, P i p) := by
      apply finite_or
      intro i hi
      have hperm := List.perm_cons_erase hi
      have hd := (List.nodup_cons.mp (hperm.nodup_iff.mp hs)).2
      have lt : (s.erase i).length < s.length := by
        have e := hperm.length_eq
        rw [List.length_cons] at e
        omega
      have hrec := ih (s.erase i) lt hd
      have hf : Primrec (fun z : Family I × Step I => (z.1.1,z.2.2.1)) :=
        (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      exact MetaMathlibExt.REPred.exists (R := fun p z => witness (s.erase i) i p z ∧
        good (s.erase i) (p.1,z.2.1)) (MetaMathlibExt.REPred.and (witness_RE _ _) (pull hrec hf))
    refine (MetaMathlibExt.REPred.or (integral_RE s hs)
      (MetaMathlibExt.REPred.and (member_unit_RE s) hw)).of_eq fun p => ?_
    have equiv (i : I) (hi : i ∈ s) (z : Step I) (hw : witness (s.erase i) i p z)
        (hu : ∀ j ∈ s, IsUnit (member p j)) : good s p ↔ good (s.erase i) (p.1,z.2.1) := by
      have e := List.perm_cons_erase hi
      exact (good_perm e p).trans (good_step (List.nodup_cons.mp (e.nodup_iff.mp hs)).1 p z
        (fun j hj => hu j (e.mem_iff.mpr hj)) hw)
    constructor
    · rintro (⟨_,hg⟩ | ⟨hu,i,hi,z,hw,hg⟩)
      · exact hg
      · exact (equiv i hi z hw hu).mpr hg
    · intro hg
      by_cases ht : integral s p
      · exact Or.inl ⟨ht,hg⟩
      obtain ⟨i,hi,z,hw⟩ := proper_pivot s p hg.1 ht
      exact Or.inr ⟨hg.1,i,hi,z,hw,(equiv i hi z hw hg.1).mp hg⟩

end Separation

/-- For finite, primitively codable `I` and fixed `s`, the relation lists making `s` a
duplicate-free list of independent coordinate units in the quotient are r.e. -/
private theorem unitVariables_RE [Finite I] [Primcodable I] (s : List I) : REPred
    (unitVariables s) := by
  by_cases hs : s.Nodup
  · obtain ⟨xs,hxs⟩ := Rank.identity_family (I := I)
    have hf : Primrec (fun l : List (Scalar I) => (l,xs)) := Primrec.id.pair (Primrec.const _)
    refine (pull (Separation.good_RE s hs) hf).of_eq fun l => ?_
    rw [Rank.variables_iff,and_iff_right hs]
    simp only [Rank.good,hxs]
  · have he : PrimrecPred (fun _ : List (Scalar I) => false = true) :=
      Primrec.eq.comp (Primrec.const _) (Primrec.const _)
    exact he.computablePred.to_re.of_eq fun l => by simp [Rank.variables_iff,hs]

end Ann
end Eliminate

open Eliminate in
private theorem freeRows_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (s : List I) : REPred (freeRows (J := J) s) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl h =>
    have H : PrimrecPred (fun _ : Eliminate.Data I J => s = []) := by
      by_cases e : s = []
      · exact (Primrec.eq.comp (Primrec.const true) (Primrec.const true)).of_eq fun _ => by simp [e]
      · exact (Primrec.eq.comp (Primrec.const false)
          (Primrec.const true)).of_eq fun _ => by simp [e]
    refine H.computablePred.to_re.of_eq fun p => ?_
    cases s with
    | nil => simp [freeRows,freeAt,units]
    | cons i s =>
      have he : value ⊥ p.2 p.1 = 0 := by
        have hz : row p.1 = 0 := by ext j; exact isEmptyElim j
        simp [value,hz]
      simp only [List.cons_ne_nil,freeRows,freeAt,he,smul_zero]
      exact ⟨False.elim, fun h => h.1.2 0 (refl _ _)⟩
  | inr h =>
    let j := Classical.choice h
    have H := MetaMathlibExt.REPred.and (ann_eq_RE (I := I) j)
      (pull (unitVariables_RE s) Primrec.snd)
    refine (MetaMathlibExt.REPred.exists (R := fun (p : Eliminate.Data I J) l =>
      ann p = ideal l ∧ unitVariables s l) H).of_eq fun p => ?_
    constructor
    · rintro ⟨l,hp,hl⟩
      exact (unitVariables_iff p l hp s).mpr hl
    · intro hf
      obtain ⟨l,hp⟩ := ann_exists p
      exact ⟨l,hp,(unitVariables_iff p l hp s).mp hf⟩

private theorem is_unit_RE [Finite I] [Primcodable I] [Primcodable J] (hK : K.FG) :
    REPred (fun z : Query I J × Scalar I => invertibleAt K z.1 z.2) := by
  let f (z : Query I J × Scalar I) := (z.1.1, applyScalar z.2 z.1.1 :: z.1.2.2)
  have hf : Primrec f := by
    open Primrec in
      exact (fst.comp fst).pair (list_cons.comp (applyScalar_rec.comp snd (fst.comp fst))
        (snd.comp (snd.comp fst)))
  refine (pull (mem_RE K hK) hf).of_eq fun z => ?_
  rw [invertibleAt, multiple_iff]
  exact (Submodule.Quotient.mk_eq_zero _).symm

private theorem full_units (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) (q : Query I J) : units s (value K q.2.2 q.1) := by
  intro i _
  obtain ⟨w,hw⟩ := hu i
  refine ⟨mono w, ?_⟩
  rw [← mul_smul, mul_comm, show MvPolynomial.X i * mono w = mono (i :: w) by simp [mono],
    value, ← map_smul]
  exact (Submodule.Quotient.eq _).mpr ((le_sup_right : K ≤ relations K q.2.2) (hw (row q.1)))

private theorem base_and_extra [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) : REPred (freeQuery K s) ∧ REPred (fun z : Query I J × Scalar I =>
      freeQuery K s z.1 ∧ invertibleAt K z.1 z.2 ∧ larger K s z.1 z.2) := by
  obtain ⟨rs,hrs⟩ := fixed_rows K hK
  have rel (q : Query I J) : relations ⊥ (q.2.2 ++ rs) = relations K q.2.2 := by
    have he : row '' {z | z ∈ q.2.2 ++ rs} =
        row '' {z | z ∈ q.2.2} ∪ row '' {z | z ∈ rs} := by
      rw [← Set.image_union]; simp [Set.ofPred_or]
    rw [relations, sup_bot_eq, he, Submodule.span_union,hrs,relations]
  have un (q : Query I J) : units s (value ⊥ (q.2.2 ++ rs) q.1) := by
    unfold value Space
    rw [rel]
    exact full_units K hu s q
  constructor
  · let f (q : Query I J) := (q.1,q.2.2 ++ rs)
    have hf : Primrec f := by
      open Primrec in exact fst.pair (list_append.comp (snd.comp snd) (const rs))
    refine (pull (freeRows_RE s) hf).of_eq fun q => ?_
    change freeAt s (value ⊥ (q.2.2 ++ rs) q.1) ∧ units s (value ⊥ (q.2.2 ++ rs) q.1) ↔ _
    rw [and_iff_left (un q)]
    unfold freeQuery value Space
    rw [rel]
  · let f (z : Query I J × Scalar I) := (up z.1.1, presentation rs z.1 z.2)
    have hf : Primrec f := by
      open Primrec in
        exact (up_rec.comp (fst.comp fst)).pair (list_cons.comp join_rec
          (list_map (list_append.comp (snd.comp (snd.comp fst)) (const rs))
            (up_rec.comp₂ Primrec₂.right)))
    refine (MetaMathlibExt.REPred.and (is_unit_RE K hK)
      (pull (freeRows_RE (none :: s.map some)) hf)).of_eq ?_
    rintro ⟨q,r⟩
    change invertibleAt K q r ∧ freeRows _ (f (q,r)) ↔
      freeQuery K s q ∧ invertibleAt K q r ∧ larger K s q r
    rw [and_left_comm]
    by_cases h : invertibleAt K q r
    · obtain ⟨p,hp⟩ := h
      have eq : p • scalar r • value ⊥ (q.2.2 ++ rs) q.1 = value ⊥ (q.2.2 ++ rs) q.1 := by
        unfold value Space
        rw [rel]
        simp only [value,scalar_eval,map_smul] at hp
        exact hp
      have e := extra_iff rs q r s (un q) ⟨p,eq⟩
      have hr : freeRows (none :: s.map some) (f (q,r)) ↔ freeQuery K s q ∧ larger K s q r := by
        refine e.trans ?_
        unfold freeQuery larger value Space
        rw [rel]
      rw [hr]
    · simp [h]

end ExtraVariable

/-- For finite, primitively codable `I, J` and a finitely generated `K` modulo which
every variable has a monomial inverse, this predicate is r.e.: the first class is free
along `s` and the optional scalar acts invertibly there with no positive return along `s`. -/
private theorem unit_independence_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) : REPred (fun z : Query I J × Option (Scalar I) =>
      freeQuery K s z.1 ∧ ∀ r ∈ z.2, invertibleAt K z.1 r ∧ larger K s z.1 r) := by
  obtain ⟨h1,h2⟩ := ExtraVariable.base_and_extra K hK hu s
  have hn : PrimrecPred (fun z : Query I J × Option (Scalar I) => z.2 = none) :=
    Primrec.eq.comp Primrec.snd (Primrec.const _)
  have H := MetaMathlibExt.REPred.or
    (MetaMathlibExt.REPred.and hn.computablePred.to_re (pull h1 Primrec.fst))
    (MetaMathlibExt.REPred.and hn.not.computablePred.to_re (pull h2
      (Primrec.fst.pair (Primrec.option_getD.comp Primrec.snd (Primrec.const [])))))
  refine H.of_eq ?_
  rintro ⟨q, _ | r⟩ <;> simp

/-- For finite, primitively codable `I, J` and a finitely generated `K` modulo which
every variable has a monomial inverse, this predicate is r.e.: the first class is nonzero
and free along `s`, and no positive power of the optional scalar returns it along `s`. -/
private theorem independence_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) : REPred (fun z : Query I J × Option (Scalar I) =>
      value K z.1.2.2 z.1.1 ≠ 0 ∧ freeQuery K s z.1 ∧ ∀ r ∈ z.2, larger K s z.1 r) := by
  let Z := Query I J × Option (Scalar I)
  let f (z : Z) : Query I J :=
    (z.1.1, [], applyScalar (z.2.getD []) z.1.1 :: z.1.2.2)
  have hf : Primrec f := by
    open Primrec in
      exact (fst.comp fst).pair ((const []).pair (list_cons.comp
        (applyScalar_rec.comp (option_getD.comp snd (const [])) (fst.comp fst))
        (snd.comp (snd.comp fst))))
  have hz := pull (nonzero_direct K hK) (show Primrec (fun z : Z => z.1) from Primrec.fst)
  have hu' := unit_independence_RE K hK hu s
  have h0 := pull hu' (show Primrec (fun z : Z => (z.1,(none : Option (Scalar I))))
    from Primrec.fst.pair (Primrec.const _))
  have h := MetaMathlibExt.REPred.and hz (MetaMathlibExt.REPred.or hu'
    (MetaMathlibExt.REPred.and h0 (pull (nonzero_direct K hK) hf)))
  refine h.of_eq ?_
  rintro ⟨q, _ | r⟩
  · simp; tauto
  · have iff' := multiple_iff K (applyScalar r q.1,q.1,q.2.2)
    have e : value K (applyScalar r q.1 :: q.2.2) q.1 = 0 ↔ invertibleAt K q r := iff'.symm
    simp [f, e]
    have := larger_of_nonunit K hu s q r
    tauto

private theorem free_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) : REPred (freeQuery K s) := by
  cases s with
  | nil =>
    have ht : PrimrecPred (fun q : Query I J => q = q) := Primrec.eq.comp Primrec.id Primrec.id
    exact ht.computablePred.to_re.of_eq fun q => by simp [freeQuery, freeAt]
  | cons i s =>
    refine (pull (independence_RE K hK hu (i :: s))
      (Primrec.id.pair (Primrec.const none))).of_eq fun q => ?_
    simp only [id_eq, Option.not_mem_none, false_implies, implies_true, and_true,
        and_iff_right_iff_imp]
    intro hf hx
    unfold freeQuery at hf
    rw [freeAt, hx] at hf
    exact hf.2 0 (by rw [smul_zero]; exact refl _ _)

private theorem nonzero_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K) :
    REPred (fun q : Query I J => value K q.2.2 q.1 ≠ 0) := by
  refine (pull (independence_RE K hK hu [])
    (Primrec.id.pair (Primrec.const none))).of_eq fun q => ?_
  simp [freeQuery, freeAt]

private theorem different_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K) :
    REPred (fun q => ¬ same K q) := by
  let f (q : Query I J) : Query I J := (q.1 ++ negRow q.2.1, q.2)
  have hf : Primrec f := by
    open Primrec in exact (list_append.comp fst (neg_rec.comp (fst.comp snd))).pair snd
  exact (pull (nonzero_RE K hK hu) hf).of_eq fun q => (not_congr (same_iff K q)).symm

private abbrev Cert (I : Type) := ℕ × List I × List I

private def bounded (s : List I) (q : Query I J) (r : Scalar I) (c : Cert I) :=
  (∀ i ∈ c.2.1, i ∈ s) ∧ (∀ i ∈ c.2.2, i ∈ s) ∧
    same K (tr c.2.1 q.1, tr c.2.2 (powerCode (r,q.1) (c.1+1)), q.2.2) ∧
    ∀ u ∈ c.2.1.sublists, ∀ v ∈ c.2.2.sublists, ¬ same K (tr u q.1, tr v q.2.1, q.2.2)

private theorem bounded_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) : REPred (fun z : Query I J × Scalar I => ∃ c, bounded K s z.1 z.2 c) := by
  let Z := (Query I J × Scalar I) × Cert I
  let q (z : Z) := z.1.1
  let u (z : Z) := z.2.2.1
  let v (z : Z) := z.2.2.2
  have hq : Primrec q := Primrec.fst.comp Primrec.fst
  have ha : Primrec u := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec v := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm : PrimrecPred (fun i : I => i ∈ s) := by
    classical
    exact ⟨inferInstance, Primrec.dom_finite _⟩
  let f (z : Z) : Query I J := (tr (u z) (q z).1,
    tr (v z) (powerCode (z.1.2,(q z).1) (z.2.1+1)), (q z).2.2)
  have hf : Primrec f := by
    open Primrec in
      exact (tr_rec.comp ha (fst.comp hq)).pair ((tr_rec.comp hb
        (power_rec.comp ((snd.comp fst).pair (fst.comp hq)) (succ.comp (fst.comp snd)))).pair
          (snd.comp (snd.comp hq)))
  let g (z : (Z × List I) × List I) : Query I J :=
    (tr z.1.2 (q z.1.1).1, tr z.2 (q z.1.1).2.1, (q z.1.1).2.2)
  have hg : Primrec g := by
    have p : Primrec (fun z : (Z × List I) × List I => q z.1.1) :=
      hq.comp (Primrec.fst.comp Primrec.fst)
    open Primrec in
      exact (tr_rec.comp (snd.comp fst) (fst.comp p)).pair
        ((tr_rec.comp snd (fst.comp (snd.comp p))).pair (snd.comp (snd.comp p)))
  let P (z : Z) (a b : List I) := ¬ same K (tr a (q z).1, tr b (q z).2.1, (q z).2.2)
  have hlast := MetaMathlibExt.REPred.forall_mem (R := fun (z : Z × List I) b => P z.1 z.2 b)
    (pull (different_RE K hK hu) hg) (sublists_rec.comp (hb.comp Primrec.fst))
  have hall := MetaMathlibExt.REPred.forall_mem (R := fun (z : Z) a => ∀ b ∈ (v z).sublists,
      P z a b)
    hlast (sublists_rec.comp ha)
  have h := MetaMathlibExt.REPred.and (hm.forall_mem_list.comp ha).computablePred.to_re
    (MetaMathlibExt.REPred.and (hm.forall_mem_list.comp hb).computablePred.to_re
      (MetaMathlibExt.REPred.and (pull (same_RE K hK) hf) hall))
  exact MetaMathlibExt.REPred.exists (R := fun (z : Query I J × Scalar I) c =>
    bounded K s z.1 z.2 c) (h.of_eq fun _ => Iff.rfl)

private theorem independent_iff
    (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) (q : Query I J) :
    (freeQuery K s q ∧ ¬ reachable K s q) ↔
    ((freeQuery K s q ∧ ¬ multiple K q) ∨ ∃ r : Scalar I,
      same K (applyScalar r q.1, q.2) ∧
      ((value K q.2.2 q.1 ≠ 0 ∧ freeQuery K s q ∧ larger K s q r) ∨
        (freeQuery K s q ∧ ∃ c, bounded K s q r c))) := by
  let x := value K q.2.2 q.1
  let y := value K q.2.2 q.2.1
  have es (r : Scalar I) : same K (applyScalar r q.1, q.2) ↔ scalar r • x = y := by
    simp only [same, x, y, value, scalar_eval, map_smul]
  have eb (r : Scalar I) (k : ℕ) (u v : List I) :
      bounded K s q r (k,u,v) ↔ (∀ i ∈ u, i ∈ s) ∧ (∀ i ∈ v, i ∈ s) ∧
        mono u • x = mono v • scalar r ^ (k+1) • x ∧
        ∀ a ∈ u.sublists, ∀ b ∈ v.sublists, mono a • x ≠ mono b • y := by
    simp only [bounded, same, x, y, value, row_tr, power_eval, map_smul, ne_eq]
  constructor
  · rintro ⟨hf,hn⟩
    by_cases hm : multiple K q
    · obtain ⟨a,ha⟩ := hm
      obtain ⟨r,rfl⟩ := scalar_onto a
      change scalar r • x = y at ha
      refine Or.inr ⟨r,(es r).mpr ha,?_⟩
      by_cases hi : larger K s q r
      · refine Or.inl ⟨?_,hf,hi⟩
        intro hx
        change x = 0 at hx
        apply hn
        change moves s x y
        rw [← ha,hx,smul_zero]
        exact refl _ _
      · unfold larger at hi
        push Not at hi
        obtain ⟨k,u,v,hu',hv,e⟩ := hi
        refine Or.inr ⟨hf, (k,u,v), (eb r k u v).mpr ⟨hu',hv,e,?_⟩⟩
        intro p hp t ht he
        exact hn ⟨p,t,fun i h => hu' i ((List.mem_sublists.mp hp).subset h),
          fun i h => hv i ((List.mem_sublists.mp ht).subset h),he⟩
    · exact Or.inl ⟨hf,hm⟩
  · rintro (⟨hf,hn⟩ | ⟨r,hr,hd⟩)
    · exact ⟨hf,mt (moves_multiple K hu s q) hn⟩
    have ha := (es r).mp hr
    rcases hd with ⟨_,hf,hi⟩ | ⟨hf,⟨⟨k,u,v⟩,hc⟩⟩
    · refine ⟨hf,fun hm => hi 0 ?_⟩
      change moves s x (scalar r ^ (0+1) • x)
      rw [pow_one,ha]
      exact hm
    · obtain ⟨hu',hv,e,hn⟩ := (eb r k u v).mp hc
      refine ⟨hf, fun hm => ?_⟩
      change moves s x y at hm
      rw [← ha] at hm
      obtain ⟨p,hp,t,ht,he⟩ := (short_transport (regular_space K hu q.2.2) hf (scalar r)
        u v (k+1) (Nat.succ_pos _) hu' hv e).mp hm
      exact hn p hp t ht (by rw [← ha]; exact he)

private theorem independent_negative [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (s : List I) : REPred (fun q => freeQuery K s q ∧ ¬ reachable K s q) := by
  let f (q : Query I J) : Query I J := (q.2.1, [], q.1 :: q.2.2)
  have hf : Primrec f := by
    open Primrec in
      exact (fst.comp snd).pair ((const []).pair (list_cons.comp fst (snd.comp snd)))
  have hm : REPred (fun q => ¬ multiple K q) :=
    (pull (nonzero_RE K hK hu) hf).of_eq fun q => (not_congr (multiple_iff K q)).symm
  let g (z : Query I J × Scalar I) : Query I J := (applyScalar z.2 z.1.1, z.1.2)
  have hg : Primrec g := by
    open Primrec in exact (applyScalar_rec.comp snd (fst.comp fst)).pair (snd.comp fst)
  have hi := pull (independence_RE K hK hu s) (show Primrec
      (fun z : Query I J × Scalar I => (z.1, some z.2)) from
        Primrec.fst.pair (Primrec.option_some.comp Primrec.snd))
  have hb := MetaMathlibExt.REPred.and (pull (free_RE K hK hu s)
    (show Primrec (fun z : Query I J × Scalar I => z.1) from Primrec.fst)) (bounded_RE K hK hu s)
  have hr := MetaMathlibExt.REPred.and (pull (same_RE K hK) hg) (MetaMathlibExt.REPred.or hi hb)
  have he := MetaMathlibExt.REPred.exists (R := fun (q : Query I J) (r : Scalar I) =>
    same K (applyScalar r q.1,q.2) ∧ ((value K q.2.2 q.1 ≠ 0 ∧ freeQuery K s q ∧ larger K s q r) ∨
    (freeQuery K s q ∧ ∃ c, bounded K s q r c))) (hr.of_eq fun z => by simp [g])
  exact (MetaMathlibExt.REPred.or (MetaMathlibExt.REPred.and (free_RE K hK hu s) hm) he).of_eq
    fun q => (independent_iff K hu s q).symm

private theorem negative_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (hK : K.FG) (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (l s : List I) : REPred (fun q => freeQuery K s q ∧ ¬ reachable K (l ++ s) q) := by
  induction l generalizing s with
  | nil => exact independent_negative K hK hu s
  | cons i l ih =>
    let test (q : Query I J) (k : ℕ) :=
      reachable K s (tr (List.replicate (k+1) i) q.1, q.1, q.2.2) ∧
      ∀ n ∈ List.range (k+1), freeQuery K s (shiftX i q n) ∧
        ¬ reachable K (l ++ s) (shiftX i q n)
    have ht : REPred (fun z : Query I J × ℕ => test z.1 z.2) := by
      open Primrec in
        exact MetaMathlibExt.REPred.and
          (pull (reachable_RE K hK s) ((fst.comp ((shiftX_rec i).comp fst (succ.comp snd))).pair
            ((fst.comp fst).pair (snd.comp (snd.comp fst)))))
          (MetaMathlibExt.REPred.forall_mem (R := fun (z : Query I J × ℕ) n =>
            freeQuery K s (shiftX i z.1 n) ∧ ¬ reachable K (l ++ s) (shiftX i z.1 n))
            (pull (ih s) ((shiftX_rec i).comp (fst.comp fst) snd)) (list_range.comp
                (succ.comp snd)))
    refine (MetaMathlibExt.REPred.or (ih (i :: s))
      (MetaMathlibExt.REPred.exists (R := test) ht)).of_eq fun q => ?_
    have e := step_iff (regular_space K hu q.2.2) s l i (value K q.2.2 q.1) (value K q.2.2 q.2.1)
    simp only [freeQuery, reachable, test, shiftX, value, row_tr, map_smul, mono_rep] at *
    exact e.symm

private theorem moves_iff (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K)
    (l : List I) (hl : ∀ i, i ∈ l) (q : Query I J) : reachable K l q ↔ polyOrbit K q := by
  let N := relations K q.2.2
  let x := value K q.2.2 q.1
  let y := value K q.2.2 q.2.1
  have e (w : List I) : mono w • x = y ↔ mono w • row q.1 - row q.2.1 ∈ N := by
    unfold x y value
    rw [← map_smul]
    exact Submodule.Quotient.eq _
  have inv (v : List I) : ∃ u : List I, ∀ z : Space K q.2.2, mono u • mono v • z = z := by
    induction v with
    | nil => exact ⟨[], by simp [mono]⟩
    | cons i v ih =>
      obtain ⟨u,hu'⟩ := ih
      obtain ⟨w,hw⟩ := hu i
      have he (z : Space K q.2.2) : mono w • (MvPolynomial.X i : Pol I) • z = z := by
        obtain ⟨r,rfl⟩ := N.mkQ_surjective z
        rw [← mul_smul, mul_comm, show MvPolynomial.X i * mono w = mono (i :: w) by simp [mono],
          ← map_smul]
        exact (Submodule.Quotient.eq _).mpr ((le_sup_right : K ≤ N) (hw r))
      refine ⟨u ++ w, fun z => ?_⟩
      rw [mono_append, show mono (i :: v) = MvPolynomial.X i * mono v by simp [mono],
        mul_smul, mul_smul, he, hu']
  constructor
  · rintro ⟨u,v,_,_,he⟩
    obtain ⟨w,hw⟩ := inv v
    refine ⟨w ++ u, (e _).mp ?_⟩
    change mono u • x = mono v • y at he
    rw [mono_append, mul_smul, he, hw]
  · rintro ⟨w,hw⟩
    exact ⟨w, [], fun i _ => hl i, by simp, by simpa [mono] using (e w).mpr hw⟩

end OrbitReduction

/-- For finite, primitively codable `I, J` and a finitely generated `K` modulo which
every variable has a monomial inverse, failure of `polyOrbit K` is r.e. -/
private theorem polyOrbit_complement_RE [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (K : Submodule (Pol I) (Row I J)) (hK : K.FG)
    (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K) :
    REPred (fun q => ¬ polyOrbit K q) := by
  classical
  let _ := Fintype.ofFinite I
  let l := (Finset.univ : Finset I).toList
  refine (OrbitReduction.negative_RE K hK hu l []).of_eq fun q => ?_
  rw [List.append_nil, OrbitReduction.moves_iff K hu l (by simp [l])]
  exact and_iff_right trivial

/-- For finite, primitively codable `I, J` and a finitely generated `K` modulo which
every variable has a monomial inverse, `polyOrbit K` is decidable on coded queries. -/
private theorem polyOrbit_computable [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (K : Submodule (Pol I) (Row I J)) (hK : K.FG)
    (hu : ∀ i : I, ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ K) :
    ComputablePred (polyOrbit K) :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨PolynomialSearch.polyOrbit_RE K hK, polyOrbit_complement_RE K hK hu⟩

private theorem shifts_module (T : Shifts A M) (p : List I → A)
    (hm : ∀ l r, p (l ++ r) = p l * p r) :
    ∃ _ : Module (Pol I) M, ∀ l : List I, ∀ m : M, mono l • m = T.t (p l) m := by
  let t : A →* AddMonoid.End M :=
    { toFun := T.t
      map_one' := AddMonoidHom.ext T.unit
      map_mul' := fun a b => AddMonoidHom.ext (T.mul a b) }
  let f := MonoidAlgebra.lift ℤ (AddMonoid.End M) A t
  let e : Pol I →+* MonoidAlgebra ℤ A :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => MonoidAlgebra.of ℤ A (p [i]))
  letI : Module (Pol I) M := Module.compHom M (f.toRingHom.comp e)
  refine ⟨inferInstance, ?_⟩
  intro l m
  have h0 : p [] = 1 := by simpa using (hm [] []).symm
  have h : e (mono l) = MonoidAlgebra.of ℤ A (p l) := by
    induction l with
    | nil => rw [h0, map_one, show mono ([] : List I) = 1 by simp [mono], map_one]
    | cons i l ih =>
      rw [show mono (i :: l) = MvPolynomial.X i * mono l by simp [mono], map_mul, ih,
        show p (i :: l) = p [i] * p l from hm [i] l, map_mul]
      simp [e]
  change (f (e (mono l))) m = _
  rw [h, MonoidAlgebra.lift_of]
  rfl

private theorem shifts_span (T : Shifts A M) (p : List I → A) (hp : Function.Surjective p)
    [Module (Pol I) M] (ht : ∀ l : List I, ∀ m : M, mono l • m = T.t (p l) m)
    (s : Set M) (x : M) : x ∈ spanShifts T s ↔ x ∈ Submodule.span (Pol I) s := by
  constructor
  · suffices spanShifts T s ≤ (Submodule.span (Pol I) s).toAddSubgroup from fun h => this h
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨a, y, hy, rfl⟩
    obtain ⟨w, rfl⟩ := hp a
    rw [← ht]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  · have stable (a : A) {y} (hy : y ∈ spanShifts T s) : T.t a y ∈ spanShifts T s := by
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨b, u, hu, rfl⟩ := hz
        exact AddSubgroup.subset_closure ⟨a*b, u, hu, T.mul _ _ _⟩
      | zero => rw [map_zero]; exact (spanShifts T s).zero_mem
      | add _ _ _ _ h k => rw [map_add]; exact (spanShifts T s).add_mem h k
      | neg _ _ h => rw [map_neg]; exact (spanShifts T s).neg_mem h
    intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact AddSubgroup.subset_closure ⟨1, y, hy, T.unit _⟩
    | zero => exact (spanShifts T s).zero_mem
    | add _ _ _ _ h k => exact (spanShifts T s).add_mem h k
    | smul r y _ h =>
      induction r using MvPolynomial.induction_on with
      | C a =>
        rw [show (MvPolynomial.C a : Pol I) = (a : Pol I) by
              simpa only [Int.cast_id] using (map_intCast (MvPolynomial.C : ℤ →+* Pol I) a),
            Int.cast_smul_eq_zsmul]
        exact (spanShifts T s).zsmul_mem h a
      | add _ _ g k => rw [add_smul]; exact (spanShifts T s).add_mem g k
      | mul_X f i ih =>
        rw [mul_comm, mul_smul, show (MvPolynomial.X i : Pol I) = mono [i] by simp [mono], ht]
        exact stable _ ih

private theorem orbit_computable [Finite I] [Finite J] [Primcodable I] [Primcodable J]
    (T : Shifts A M) (p : List I → A) (hp : Function.Surjective p)
    (hm : ∀ l r, p (l ++ r) = p l * p r) (v : J → M) :
    ComputablePred (inOrbit T p v) := by
  obtain ⟨modM, ht⟩ := shifts_module T p hm
  let F := Finsupp.linearCombination (Pol I) v
  have hu (i : I) : ∃ w : List I, ∀ z : Row I J, mono (i :: w) • z - z ∈ F.ker := by
    obtain ⟨w, hw⟩ := hp (p [i])⁻¹
    refine ⟨w, fun z => ?_⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, ht,
      show p (i :: w) = p [i] * p w from hm [i] w, hw, mul_inv_cancel, T.unit, sub_self]
  have hv (l : VecCode I J) : F (row l) = vector T p v l := by
    induction l with
    | nil => simp [row, vector]
    | cons z l ih =>
      obtain ⟨w, j, b⟩ := z
      unfold row vector at *
      cases b <;> simp only [List.map_cons, List.sum_cons, map_add, ih,
        Bool.cond_false, Bool.cond_true] <;>
        simp [F, Finsupp.linearCombination_single, ht]
  haveI : IsNoetherianRing ℤ := inferInstance
  haveI : IsNoetherianRing (Pol I) := inferInstance
  haveI : Module.Finite (Pol I) (J →₀ Pol I) := inferInstance
  have hK : F.ker.FG := isNoetherian_def.mp (isNoetherian_of_isNoetherianRing_of_finite _ _) _
  refine ComputablePred.of_eq (polyOrbit_computable F.ker hK hu) fun q => ?_
  unfold inOrbit polyOrbit
  conv_rhs => rw [hp.exists]
  apply exists_congr
  intro w
  rw [← Submodule.comap_map_eq F, Submodule.mem_comap, Submodule.map_span,
    Set.image_image, map_sub, map_smul, ht, hv, hv, shifts_span T p hp ht]
  simp only [hv]

/-- A cocycle embedding of a group into a module over an abelian quotient, with a degree map. -/
private structure Cocycle (G A M : Type) [Group G] [CommGroup A] [AddCommGroup M] where
  /-- The map onto the abelian quotient. -/
  π : G →* A
  /-- The map onto the quotient is surjective. -/
  onto : Function.Surjective π
  /-- The action of the quotient on the module. -/
  T : Shifts A M
  /-- The cocycle. -/
  d : G → M
  /-- The cocycle is injective. -/
  inj : Function.Injective d
  /-- The cocycle rule. -/
  rule : ∀ x y, d (x * y) = d x + T.t (π x) (d y)
  /-- The degree map from the module to the quotient. -/
  deg : M →+ Additive A
  /-- The degree of a cocycle value is the image in the quotient. -/
  deg_d : ∀ x, deg (d x) = Additive.ofMul (π x)
  /-- The action preserves degrees. -/
  deg_t : ∀ a m, deg (T.t a m) = deg m

private theorem exists_cocycle (h : Subgroup.derivedSeries G 2 = ⊥) :
    ∃ (A M : Type) (_ : CommGroup A) (_ : AddCommGroup M), Nonempty (Cocycle G A M) := by
  let A := Group.Abelianization G
  let p : G →* A := Group.Abelianization.of
  have hp : Function.Surjective p := Group.Abelianization.surjective_of G
  choose s hs using hp
  have hc : ⁅p.ker, p.ker⁆ = ⊥ := by
    rw [show p.ker = commutator G from Group.Abelianization.ker_of G]
    exact h
  letI : CommGroup p.ker :=
    { (inferInstance : Group p.ker) with
      mul_comm := fun x y => Subtype.ext
        ((Subgroup.commutator_eq_bot_iff_le_centralizer.mp hc) y.property _ x.property) }
  let D := Additive p.ker
  let f (x : G) (a : A) : D := Additive.ofMul
    (⟨s a * x * (s (a * p x))⁻¹, by rw [MonoidHom.mem_ker]; simp [hs]⟩ : p.ker)
  let T : Shifts A (Additive A × (A → D)) :=
    { t := fun b =>
        { toFun := fun z => (z.1, fun a => z.2 (a*b))
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      unit := by intro z; exact Prod.ext rfl (funext fun a => congrArg z.2 (mul_one a))
      mul := by
        intro b c z
        exact Prod.ext rfl (funext fun a => congrArg z.2 (mul_assoc a b c).symm) }
  refine ⟨A, Additive A × (A → D), inferInstance, inferInstance,
    ⟨⟨p, (fun a => ⟨s a, hs a⟩), T, fun x => (Additive.ofMul (p x), f x), ?_, ?_,
        AddMonoidHom.fst _ _,
      fun _ => rfl, fun _ _ => rfl⟩⟩⟩
  · intro x y he
    have e : p x = p y := congrArg Prod.fst he
    have e' : s 1 * x * (s (1 * p x))⁻¹ = s 1 * y * (s (1 * p y))⁻¹ :=
      congrArg (fun z : Additive A × (A → D) => (z.2 1).toMul.val) he
    rw [e] at e'
    exact mul_left_cancel (mul_right_cancel e')
  · intro x y
    refine Prod.ext (congrArg Additive.ofMul (map_mul p x y)) (funext fun a => ?_)
    change f (x*y) a = f x a + f y (a * p x)
    apply Additive.toMul.injective
    apply Subtype.ext
    change s a * (x*y) * (s (a * p (x*y)))⁻¹ =
      s a * x * (s (a * p x))⁻¹ * (s (a * p x) * y * (s (a * p x * p y))⁻¹)
    simp [map_mul, mul_assoc]

namespace Cocycle


/-- The diagonal action on the free abelian group of the quotient times the module. -/
private def diag (C : Cocycle G A M) : Shifts A (FreeAbelianGroup A × M) where
  t a := (FreeAbelianGroup.lift fun b => of (a * b)).prodMap (C.T.t a)
  unit := by
    rintro ⟨u, v⟩
    refine Prod.ext ?_ (C.T.unit v)
    exact FreeAbelianGroup.lift_unique (fun b : A => of (1 * b)) (AddMonoidHom.id _)
      (by intro b; simp) |>.symm
  mul := by
    rintro a b ⟨u, v⟩
    refine Prod.ext ?_ (C.T.mul a b v)
    exact (FreeAbelianGroup.lift_unique (fun c : A => of (a*b*c))
      ((FreeAbelianGroup.lift fun c => of (a*c)).comp (FreeAbelianGroup.lift fun c => of (b*c)))
      (by intro c; simp [mul_assoc]) (x := u)).symm

/-- The pair `of (π g) - of 1` and `T.t (π x) (d g) - d g` associated to `x` and `g`. -/
private def edge (C : Cocycle G A M) (x g : G) : FreeAbelianGroup A × M :=
  (of (C.π g) - of 1, C.T.t (C.π x) (C.d g) - C.d g)

/-- The vector recording the cocycle value of `x`. -/
private def point (C : Cocycle G A M) (x : G) : FreeAbelianGroup A × M := (of 1, C.d x)

/-- The edge vectors satisfy the cocycle rule along products. -/
private theorem edge_mul (C : Cocycle G A M) (x g k : G) :
    C.edge x (g*k) = C.edge x g + C.diag.t (C.π g) (C.edge x k) := by
  refine Prod.ext ?_ ?_
  · simp [edge, diag]
  · change C.T.t (C.π x) (C.d (g * k)) - C.d (g * k) =
      (C.T.t (C.π x) (C.d g) - C.d g) + C.T.t (C.π g) (C.T.t (C.π x) (C.d k) - C.d k)
    simp only [C.rule, map_add, map_sub, ← C.T.mul]
    rw [mul_comm (C.π x) (C.π g)]
    abel

/-- A combination of edge vectors with the shape of a group element comes from an element. -/
private theorem graph_exact (C : Cocycle G A M) (x : G) (a : A) (m : M)
    (h : (of a - of 1, m) ∈ spanShifts C.diag (Set.range (C.edge x))) :
    ∃ g : G, C.π g = a ∧ (C.edge x g).2 = m := by
  let r (g : G) := (C.edge x g).2
  have mul (g k : G) : r (g*k) = r g + C.T.t (C.π g) (r k) :=
    congrArg Prod.snd (C.edge_mul x g k)
  have sub (g k : G) (e : C.π g = C.π k) : r (g*k⁻¹) = r g - r k := by
    have ht := mul (g*k⁻¹) k
    rw [inv_mul_cancel_right, map_mul, map_inv, e, mul_inv_cancel, C.T.unit] at ht
    exact (eq_sub_iff_add_eq.mpr ht.symm)
  choose s hs using C.onto
  let L := FreeAbelianGroup.lift (r ∘ s)
  have aux (z : FreeAbelianGroup A × M) (hz : z ∈ spanShifts C.diag (Set.range (C.edge x))) :
      ∃ k : G, C.π k = 1 ∧ r k = z.2 - L z.1 := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨b, _, ⟨g, rfl⟩, rfl⟩ := hz
      have e : C.π (s b * g) = C.π (s (b * C.π g)) := by rw [map_mul, hs, hs]
      refine ⟨s b * g * (s (b * C.π g))⁻¹, by rw [map_mul, map_inv, e, mul_inv_cancel], ?_⟩
      rw [sub _ _ e, mul, hs]
      change _ = C.T.t b (r g) - L ((FreeAbelianGroup.lift fun t => of (b*t)) (of (C.π g) - of 1))
      simp only [L, map_sub, FreeAbelianGroup.lift_apply_of, Function.comp_apply, mul_one]
      abel
    | zero =>
      refine ⟨1, map_one _, ?_⟩
      simpa using sub 1 1 rfl
    | add z w _ _ hz hw =>
      obtain ⟨g, hg, eg⟩ := hz
      obtain ⟨k, hk, ek⟩ := hw
      refine ⟨g*k, by simp [hg, hk], ?_⟩
      rw [mul, hg, C.T.unit, eg, ek, Prod.snd_add, Prod.fst_add, map_add]
      abel
    | neg z _ hz =>
      obtain ⟨g, hg, eg⟩ := hz
      refine ⟨g⁻¹, by simp [hg], ?_⟩
      have h1 : r 1 = 0 := by simpa using sub 1 1 rfl
      simpa [h1, eg, sub_eq_add_neg, add_comm] using sub 1 g ((map_one _).trans hg.symm)
  obtain ⟨k, hk, ek⟩ := aux _ h
  simp only [L, map_sub, FreeAbelianGroup.lift_apply_of, Function.comp_apply] at ek
  refine ⟨k * (s 1)⁻¹ * s a, by simp [hk, hs], ?_⟩
  change r _ = m
  rw [mul, sub _ _ (hk.trans (hs 1).symm), map_mul, map_inv, hk, hs, inv_one, one_mul,
    C.T.unit, ek]
  abel

/-- The product of the images of the letters of a word. -/
private def evalWord (s : I → G) (w : List I) : G := (w.map s).prod

/-- Given a cocycle embedding and letters generating the group as a monoid, two elements
are conjugate iff a shift of the first point minus the second lies in the shifted span of
the first element's edge vectors for those letters. -/
private theorem orbit_iff (C : Cocycle G A M) (s : I → G) (hs : Function.Surjective (evalWord s))
    (x y : G) :
    (∃ a : A, C.diag.t a (C.point x) - C.point y ∈
      spanShifts C.diag (Set.range (fun i => C.edge x (s i)))) ↔
      ∃ g : G, g * x = y * g := by
  let S := Set.range (fun i => C.edge x (s i))
  have diff (a : A) : C.diag.t a (C.point x) - C.point y =
      (of a - of 1, C.T.t a (C.d x) - C.d y) := by
    simp [diag, point]
  constructor
  · rintro ⟨a, ha⟩
    rw [diff] at ha
    have le : spanShifts C.diag S ≤ spanShifts C.diag (Set.range (C.edge x)) := by
      apply AddSubgroup.closure_mono
      rintro z ⟨b, _, ⟨i, rfl⟩, rfl⟩
      exact ⟨b, _, ⟨s i, rfl⟩, rfl⟩
    obtain ⟨g, rfl, he⟩ := C.graph_exact x a _ (le ha)
    change C.T.t (C.π x) (C.d g) - C.d g = C.T.t (C.π g) (C.d x) - C.d y at he
    have hd := congrArg C.deg he
    simp only [map_sub, C.deg_t, C.deg_d, sub_self] at hd
    have ep : C.π x = C.π y := Additive.ofMul.injective (sub_eq_zero.mp hd.symm)
    refine ⟨g, C.inj ?_⟩
    rw [C.rule, C.rule, ← ep, ← sub_add_cancel (C.T.t (C.π x) (C.d g)) (C.d g), he]
    abel
  · rintro ⟨g, eg⟩
    have mem (k : G) (a : A) : C.diag.t a (C.edge x k) ∈ spanShifts C.diag S := by
      obtain ⟨w, rfl⟩ := hs k
      induction w generalizing a with
      | nil =>
        have e : C.edge x 1 = 0 := by simpa [C.diag.unit] using (C.edge_mul x 1 1).symm
        simp [evalWord, e]
      | cons i w ih =>
        rw [show evalWord s (i :: w) = s i * evalWord s w by simp [evalWord],
          C.edge_mul, map_add, ← C.diag.mul]
        exact (spanShifts C.diag S).add_mem (AddSubgroup.subset_closure
          ⟨a, _, ⟨i, rfl⟩, rfl⟩) (ih _)
    have ep := congrArg C.π eg
    rw [map_mul, map_mul, mul_comm (C.π y)] at ep
    have eqp := mul_left_cancel ep
    have he := congrArg C.d eg
    rw [C.rule, C.rule, ← eqp] at he
    have ht : C.T.t (C.π g) (C.d x) - C.d y = C.T.t (C.π x) (C.d g) - C.d g := by
      rw [← add_sub_cancel_left (C.d g) (C.T.t (C.π g) (C.d x)), he]
      abel
    refine ⟨C.π g, ?_⟩
    rw [diff, ht]
    have hmem := mem g 1
    rw [C.diag.unit] at hmem
    exact hmem

/-- The code of the cocycle value of a word in the letters. -/
private def walk (w : List I) : VecCode I (Option I) :=
  w.foldr (fun i t => ([], some i, true) :: t.map (fun z => (i :: z.1, z.2))) []

/-- The code of the cocycle value of a word is primitive recursive in the word. -/
private theorem walk_primrec [Primcodable I] : Primrec (walk (I := I)) := by
  open Primrec in
    exact list_foldr (h := fun _ (z : I × VecCode I (Option I)) =>
        ([], some z.1, true) :: z.2.map fun y => (z.1 :: y.1, y.2)) .id (const [])
      (list_cons.comp ((const []).pair ((option_some.comp (fst.comp snd)).pair (const true)))
        (list_map (snd.comp snd) (to₂ ((list_cons.comp (fst.comp (snd.comp fst))
          (fst.comp snd)).pair (snd.comp snd))))).to₂

/-- The evaluation vectors for the codes of cocycle values. -/
private def bases (C : Cocycle G A M) (s : I → G) : Option I → FreeAbelianGroup A × M
  | none => (of 1, 0)
  | some i => (0, C.d (s i))

/-- The code of the cocycle value of a word evaluates to that value. -/
private theorem walk_eval (C : Cocycle G A M) (s : I → G) (w : List I) :
    vector C.diag (C.π ∘ evalWord s) (C.bases s) (walk w) = (0, C.d (evalWord s w)) := by
  have shift (i : I) (l : VecCode I (Option I)) :
      vector C.diag (C.π ∘ evalWord s) (C.bases s) (l.map fun z => (i :: z.1, z.2)) =
      C.diag.t (C.π (s i)) (vector C.diag (C.π ∘ evalWord s) (C.bases s) l) := by
    induction l with
    | nil => simp [vector]
    | cons z l ih =>
      obtain ⟨u, j, b⟩ := z
      unfold vector at *
      simp only [Function.comp_apply] at ih
      cases b <;> simp only [List.map_cons, List.sum_cons, map_add, ih, Bool.cond_true,
        Bool.cond_false, map_neg, Function.comp_apply,
        show evalWord s (i :: u) = s i * evalWord s u by simp [evalWord], map_mul, C.diag.mul]
  induction w with
  | nil =>
    have e : C.d 1 = 0 := by simpa [C.T.unit] using (C.rule 1 1).symm
    simp [vector, walk, evalWord, e]
    rfl
  | cons i w ih =>
    change C.diag.t (C.π (evalWord s [])) (C.bases s (some i)) +
      vector C.diag (C.π ∘ evalWord s) (C.bases s) ((walk w).map fun z => (i :: z.1, z.2)) = _
    rw [shift, ih, show evalWord s [] = 1 by rfl, map_one, C.diag.unit,
      show evalWord s (i :: w) = s i * evalWord s w by simp [evalWord], C.rule]
    simp [diag, bases]

/-- Given a cocycle embedding and a finite, primitively codable alphabet of group elements,
there are vectors and a primitive recursive map from word pairs to queries whose orbit
condition is that a shift of the first point minus the second lies in the shifted edge span. -/
private theorem encode_query (C : Cocycle G A M) [Finite I] [Primcodable I] (s : I → G) :
    ∃ (v : Option I → FreeAbelianGroup A × M) (f : List I × List I → Query I (Option I)),
      Primrec f ∧ ∀ w, inOrbit C.diag (C.π ∘ evalWord s) v (f w) ↔
        ∃ a : A, C.diag.t a (C.point (evalWord s w.1)) - C.point (evalWord s w.2) ∈
          spanShifts C.diag (Set.range (fun i => C.edge (evalWord s w.1) (s i))) := by
  classical
  let _ := Fintype.ofFinite I
  let iset := (Finset.univ : Finset I).toList
  let pt (w : List I) : VecCode I (Option I) := ([], none, true) :: walk w
  let rel (w : List I) (i : I) : VecCode I (Option I) :=
    [([i], none, true), ([], none, false), (w, some i, true), ([], some i, false)]
  let val := vector C.diag (C.π ∘ evalWord s) (C.bases s)
  have pt_val (w : List I) : val (pt w) = C.point (evalWord s w) := by
    change C.diag.t (C.π (evalWord s [])) (C.bases s none) + val (walk w) = _
    unfold val
    rw [C.walk_eval, show evalWord s [] = 1 by rfl, map_one, C.diag.unit]
    simp [point, bases]
  have rel_val (w : List I) (i : I) : val (rel w i) = C.edge (evalWord s w) (s i) := by
    simp [val, vector, rel, evalWord, bases, diag, edge, C.T.unit, sub_eq_add_neg]
  have hpt : Primrec pt := Primrec.list_cons.comp (Primrec.const _) walk_primrec
  have hrel : Primrec₂ rel := by
    open Primrec in
      exact to₂ (list_cons.comp ((dom_finite (fun i : I => ([i], (none : Option I),
          true))).comp snd)
        (list_cons.comp (const _) (list_cons.comp (fst.pair ((option_some.comp snd).pair
            (const true)))
          ((dom_finite (fun i : I => [(([] : List I), some i, false)])).comp snd))))
  refine ⟨C.bases s, fun w => (pt w.1, pt w.2, iset.map (rel w.1)), ?_, ?_⟩
  · exact (hpt.comp .fst).pair ((hpt.comp .snd).pair
      (Primrec.list_map (Primrec.const iset) (hrel.comp (Primrec.fst.comp Primrec.fst)
          Primrec.snd).to₂))
  · intro w
    have hr : val '' {l | l ∈ iset.map (rel w.1)} = Set.range (fun i => C.edge (evalWord s w.1)
        (s i)) := by
      ext z
      simp [iset, rel_val]
    change (∃ a, C.diag.t a (val (pt w.1)) - val (pt w.2) ∈
      spanShifts C.diag (val '' {l | l ∈ iset.map (rel w.1)})) ↔ _
    rw [hr, pt_val, pt_val]

/-- For a group with a cocycle embedding and a finite, primitively codable alphabet whose
words map onto the group, conjugacy of pairs of words is decidable. -/
private theorem conjugacy (C : Cocycle G A M) [Finite I] [Primcodable I] (s : I → G)
    (hs : Function.Surjective (evalWord s)) :
    ComputablePred fun w : List I × List I =>
      ∃ g : G, g * evalWord s w.1 = evalWord s w.2 * g := by
  obtain ⟨v, f, hf, he⟩ := C.encode_query s
  have H := orbit_computable C.diag (C.π ∘ evalWord s) (C.onto.comp hs)
    (by intros; simp [evalWord]) v
  obtain ⟨b, hb, h⟩ := ComputablePred.computable_iff.mp H
  refine ComputablePred.computable_iff.mpr ⟨b ∘ f, hb.comp hf.to_comp, ?_⟩
  funext w
  exact (propext ((he w).trans (C.orbit_iff s hs _ _))).symm.trans (congrFun h (f w))

end Cocycle

/-- For every normal subgroup `K` of a finite-rank free group that contains its second
derived subgroup, conjugacy of words modulo `K` is decidable. -/
theorem quotient_conjugacy {n : ℕ} (K : Subgroup (FreeGroup (Fin n))) [K.Normal]
    (h : Subgroup.derivedSeries (FreeGroup (Fin n)) 2 ≤ K) :
    ComputablePred fun w : List (Fin n × Bool) × List (Fin n × Bool) =>
      ∃ g : FreeGroup (Fin n),
        g * FreeGroup.mk w.1 * g⁻¹ * (FreeGroup.mk w.2)⁻¹ ∈ K := by
  let p := QuotientGroup.mk' K
  have hp := QuotientGroup.mk'_surjective K
  have hk : Subgroup.derivedSeries (FreeGroup (Fin n) ⧸ K) 2 = ⊥ := by
    rw [← Subgroup.map_derivedSeries_eq hp, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h
  obtain ⟨A, M, ca, cm, ⟨C⟩⟩ := exists_cocycle hk
  let s := fun i : Fin n × Bool => p (FreeGroup.mk [i])
  have ev (w : List (Fin n × Bool)) : Cocycle.evalWord s w = p (FreeGroup.mk w) := by
    induction w with
    | nil => simp [Cocycle.evalWord, ← FreeGroup.one_eq_mk]
    | cons i w ih =>
      rw [show Cocycle.evalWord s (i :: w) = s i * Cocycle.evalWord s w by simp [Cocycle.evalWord],
        ih, show i :: w = [i] ++ w from rfl, ← FreeGroup.mul_mk, map_mul]
  have hs : Function.Surjective (Cocycle.evalWord s) := by
    intro y
    obtain ⟨g, rfl⟩ := hp y
    exact ⟨g.toWord, by rw [ev, FreeGroup.mk_toWord]⟩
  refine ComputablePred.of_eq (C.conjugacy s hs) fun w => ?_
  rw [ev, ev, hp.exists]
  apply exists_congr
  intro g
  rw [← QuotientGroup.eq_one_iff]
  change p g * _ = _ * p g ↔ p _ = 1
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul]

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
