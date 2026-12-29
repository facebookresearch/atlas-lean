/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MetabelianConjugacy.Elimination

/-!
# Integer steps, annihilators and the rank of multiplicative groups of units

Certificates for implications between spans over the integers, annihilator ideals of coded
classes, and the distinctness of products of powers of units.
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

section IntegerStep

variable {D V : Type} [AddCommGroup V] [Module (Pol I) V]

private abbrev Summand (I D : Type) := D × List I × Bool

private def ok (s : List I) (l : List D) (a : Summand I D) := a.1 ∈ l ∧ ∀ i ∈ a.2.1, i ∈ s

private def contribution (f : D → V) (a : Summand I D) : V :=
  cond a.2.2 (mono a.2.1 • f a.1) (-(mono a.2.1 • f a.1))

private theorem sp_iff (s : List I) (f : D → V) (l : List D) (x : V) :
    x ∈ sp s f l ↔ ∃ cs : List (Summand I D), (∀ a ∈ cs, ok s l a) ∧
      (cs.map (contribution f)).sum = x := by
  let P (y : V) := ∃ cs : List (Summand I D), (∀ a ∈ cs, ok s l a) ∧
      (cs.map (contribution f)).sum = y
  have ha : ∀ x y, P x → P y → P (x+y) := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u ++ v, fun a h => (List.mem_append.mp h).elim (hu a) (hv a), by simp⟩
  have hn : ∀ x, P x → P (-x) := by
    rintro _ ⟨u,hu,rfl⟩
    let flip (a : Summand I D) : Summand I D := (a.1,a.2.1,!a.2.2)
    refine ⟨u.map flip,?_,?_⟩
    · intro b hb
      obtain ⟨a,h,rfl⟩ := List.mem_map.mp hb
      exact hu a h
    · clear hu
      induction u with
      | nil => simp
      | cons a u ih =>
        obtain ⟨z,p,b⟩ := a
        rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons]
        cases b <;> simp [flip,contribution,add_comm]
  let M : AddSubgroup V :=
    { carrier := {y | P y}
      zero_mem' := ⟨[],by simp⟩
      add_mem' := fun h k => ha _ _ h k
      neg_mem' := fun h => hn _ h }
  constructor
  · intro hx
    have hcl : ∀ j ∈ s, ∀ y ∈ M, (MvPolynomial.X j : Pol I) • y ∈ M := by
      rintro j hj _ ⟨u,hu,rfl⟩
      let lift (a : Summand I D) : Summand I D := (a.1,j :: a.2.1,a.2.2)
      refine ⟨u.map lift,?_,?_⟩
      · intro b hb
        obtain ⟨a,h,rfl⟩ := List.mem_map.mp hb
        exact ⟨(hu a h).1,by simpa [lift,hj] using (hu a h).2⟩
      · clear hu
        induction u with
        | nil => simp
        | cons a u ih =>
          obtain ⟨z,p,b⟩ := a
          rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,smul_add]
          have e : mono (j :: p) = MvPolynomial.X j * mono p := by simp [mono]
          cases b <;> simp [lift,contribution,e,mul_smul]
    apply generated s _ M hcl _ hx
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨[(z,[],true)],by simpa [ok,contribution,mono] using hz⟩
  · rintro ⟨cs,hc,rfl⟩
    apply (sp s f l).toAddSubgroup.list_sum_mem
    intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    have he : mono a.2.1 • f a.1 ∈ sp s f l := by
      have hf : f a.1 ∈ sp s f l := Submodule.subset_span ⟨a.1,(hc a ha).1,rfl⟩
      have h := (hc a ha).2
      generalize a.2.1 = w at h ⊢
      induction w with
      | nil => simpa [mono]
      | cons i w ih =>
        rw [show mono (i :: w) = MvPolynomial.X i * mono w by simp [mono],mul_smul]
        exact shift_mem _ _ (h i List.mem_cons_self) _ _ (ih fun j hj => h j
            (List.mem_cons_of_mem _ hj))
    unfold contribution
    cases a.2.2
    · exact (sp s f l).neg_mem he
    · exact he

private theorem lift_empty (f : D → V) (l : List D) (M : AddSubgroup V)
    (h : ∀ d ∈ l, f d ∈ M) : (sp ([] : List I) f l).toAddSubgroup ≤ M := by
  apply generated
  · simp
  · rintro _ ⟨d,hd,rfl⟩; exact h d hd

private abbrev Mark (I J : Type) := PairCode I J × Term I J

private def coord (t : Term I J) : (Row I J × Row I J) →ₗ[ℤ] ℤ :=
  let f : (Row I J × Row I J) →+ ℤ := AddMonoidHom.mk'
    (fun z => (z.1 t.2.1).coeff (deg t.1)) (by intros; simp)
  f.toIntLinearMap

private def triangular (l : List (Mark I J)) : Prop :=
  (∀ a ∈ l, coord a.2 (pairRow a.1) ≠ 0) ∧
    l.Pairwise fun a b => coord a.2 (pairRow b.1) = 0

private def pivots (l : List (Mark I J)) := sp ([] : List I) pairRow (l.map Prod.fst)

private theorem pivots_sound (l : List (Mark I J)) (h : triangular l) :
    ∀ z ∈ pivots l, z.1 = 0 → z = 0 := by
  induction l with
  | nil => simp [pivots,sp]
  | cons a l ih =>
    have ha := h.1 a List.mem_cons_self
    obtain ⟨hz,ht⟩ := List.pairwise_cons.mp h.2
    specialize ih ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb),ht⟩
    let Q := (pivots l).toAddSubgroup
    let v := pairRow a.1
    have le : (pivots (a::l)).toAddSubgroup ≤ AddSubgroup.zmultiples v ⊔ Q := by
      apply lift_empty
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (le_sup_left : AddSubgroup.zmultiples v ≤ AddSubgroup.zmultiples v ⊔ Q)
          (AddSubgroup.mem_zmultiples v)
      · exact (le_sup_right : Q ≤ AddSubgroup.zmultiples v ⊔ Q) (Submodule.subset_span ⟨d,hd,rfl⟩)
    have ker : Q ≤ (coord a.2).ker.toAddSubgroup := by
      apply lift_empty
      intro d hd
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
      exact hz b hb
    intro z hmem hzero
    obtain ⟨u,hu,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp (le hmem)
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    have h0 : coord a.2 (n • v + w) = 0 := by
      change ((n • v + w).1 a.2.2.1).coeff (deg a.2.1) = 0
      rw [hzero]; rfl
    have eh : coord a.2 w = 0 := ker hw
    rw [map_add,map_zsmul,eh,add_zero,zsmul_eq_mul,Int.cast_id] at h0
    have hn := (mul_eq_zero.mp h0).resolve_right ha
    rw [hn,zero_smul,zero_add] at hzero ⊢
    exact ih _ hw hzero

private theorem pair_onto : Function.Surjective (pairRow (I := I) (J := J)) := by
  rintro ⟨u,v⟩
  obtain ⟨l,rfl⟩ := row_surjective u
  obtain ⟨r,rfl⟩ := row_surjective v
  exact ⟨(l,r),rfl⟩

private theorem triangularize (L : List (Term I J)) (H : Submodule ℤ (Row I J × Row I J)) :
    ∃ bs : List (Mark I J), triangular bs ∧ (∀ b ∈ bs, pairRow b.1 ∈ H) ∧
      ∀ z ∈ H, ∃ w ∈ pivots bs, z-w ∈ H ∧ ∀ t ∈ L, coord t (z-w) = 0 := by
  induction L generalizing H with
  | nil => exact ⟨[],by simp [triangular],by simp,fun z hz => ⟨0,Submodule.zero_mem _,by simpa⟩⟩
  | cons t l ih =>
    let N := H ⊓ (coord t).ker
    obtain ⟨bs,ht,hb,hs⟩ := ih N
    by_cases hz : ∀ z ∈ H, coord t z = 0
    · refine ⟨bs,ht,fun b h => (hb b h).1, ?_⟩
      intro z h
      obtain ⟨w,hw,hm,he⟩ := hs z ⟨h,hz z h⟩
      exact ⟨w,hw,hm.1,List.forall_mem_cons.mpr ⟨hm.2,he⟩⟩
    let A : Ideal ℤ := H.map (coord t)
    let a := Submodule.IsPrincipal.generator A
    have gen : Submodule.span ℤ ({a} : Set ℤ) = A :=
      Submodule.IsPrincipal.span_singleton_generator A
    have ha : a ∈ A := gen ▸ Submodule.mem_span_singleton_self a
    obtain ⟨x,hx,ex⟩ := ha
    obtain ⟨p,rfl⟩ := pair_onto x
    have hrepr (z) (h : z ∈ H) : ∃ n : ℤ, n • coord t (pairRow p) = coord t z := by
      rw [ex, ← Submodule.mem_span_singleton,gen]
      exact ⟨z,h,rfl⟩
    have ne : coord t (pairRow p) ≠ 0 := by
      intro he
      apply hz
      intro z h
      obtain ⟨n,hn⟩ := hrepr z h
      rw [← hn,he,smul_zero]
    refine ⟨(p,t)::bs,?_,?_,?_⟩
    · exact ⟨List.forall_mem_cons.mpr ⟨ne,ht.1⟩, List.pairwise_cons.mpr
        ⟨fun b h => (hb b h).2,ht.2⟩⟩
    · exact List.forall_mem_cons.mpr ⟨hx,fun b h => (hb b h).1⟩
    · intro z h
      obtain ⟨n,hn⟩ := hrepr z h
      have hn' : z - n • pairRow p ∈ N := by
        refine ⟨H.sub_mem h (H.smul_mem _ hx), ?_⟩
        change coord t (z - n • pairRow p) = 0
        rw [map_sub,map_smul,hn,sub_self]
      obtain ⟨w,hw,hm,he⟩ := hs _ hn'
      let M := pivots ((p,t) :: bs)
      have le : pivots bs ≤ M := Submodule.span_mono
        (Set.image_mono (fun _ h => List.mem_cons_of_mem _ h))
      have hp : pairRow p ∈ M := Submodule.subset_span ⟨p,List.mem_cons_self,rfl⟩
      refine ⟨n • pairRow p + w, M.add_mem (M.toAddSubgroup.zsmul_mem hp n) (le hw),?_⟩
      rw [← sub_sub]
      exact ⟨hm.1,List.forall_mem_cons.mpr ⟨hm.2,he⟩⟩

private def termsOf (P : List (PairCode I J)) := (P.map Prod.fst).flatten

private theorem terms_separate (P : List (PairCode I J)) (z : Row I J × Row I J)
    (hz : z ∈ sp ([] : List I) pairRow P) (ht : ∀ t ∈ termsOf P, coord t z = 0) : z.1 = 0 := by
  have hc (t : Term I J) : coord t z = 0 := by
    by_cases h : ∃ a ∈ termsOf P, a.2.1 = t.2.1 ∧ deg a.1 = deg t.1
    · obtain ⟨a,ha,ej,ed⟩ := h
      change (z.1 t.2.1).coeff (deg t.1) = 0
      rw [← ej,← ed]
      exact ht a ha
    · have le : (sp ([] : List I) pairRow P).toAddSubgroup ≤ (coord t).ker.toAddSubgroup := by
        apply lift_empty
        intro p hp
        change (row p.1 t.2.1).coeff (deg t.1) = 0
        rw [coeff_hit]
        have h0 (b : Bool) : hits b t p.1 = 0 := by
          unfold hits
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
          apply if_neg
          rintro ⟨hd,hj,_⟩
          exact h ⟨a,List.mem_flatten.mpr ⟨p.1,List.mem_map_of_mem hp,ha⟩,hj,hd⟩
        simp [h0]
      exact le hz
  obtain ⟨l,hl⟩ := row_surjective z.1
  rw [← hl,row_zero_iff]
  intro t _
  have h := hc t
  change (z.1 t.2.1).coeff (deg t.1) = 0 at h
  rw [← hl,coeff_hit] at h
  omega

private def covers (t : List I) (q : Obligation I J) (bs : List (Mark I J)) :=
  ∀ p ∈ q.1, ∃ w ∈ pivots bs, w.1 = row p.1 ∧ row p.2 - w.2 ∈ sp t row q.2

private theorem base_iff (t : List I) (q : Obligation I J) :
    implies [] t q ↔ ∃ bs, triangular bs ∧ covers t q bs := by
  let H := sp ([] : List I) pairRow q.1
  let N := sp t row q.2
  constructor
  · intro h
    obtain ⟨bs,ht,_,hs⟩ := triangularize (termsOf q.1) H.toAddSubgroup.toIntSubmodule
    refine ⟨bs,ht,fun p hp => ?_⟩
    have hmem : pairRow p ∈ H := Submodule.subset_span ⟨p,hp,rfl⟩
    obtain ⟨w,hw,hm,he⟩ := hs (pairRow p) hmem
    have hz := terms_separate q.1 _ hm he
    exact ⟨w,hw,(sub_eq_zero.mp hz).symm,h _ hm hz⟩
  · rintro ⟨bs,ht,hs⟩
    let M : AddSubgroup (Row I J × Row I J) :=
      { carrier := {x | ∃ w ∈ pivots bs, w.1 = x.1 ∧ x.2 - w.2 ∈ N}
        zero_mem' := ⟨0, Submodule.zero_mem _,rfl,by simp⟩
        add_mem' := by
          rintro x y ⟨u,hu,eu,fu⟩ ⟨v,hv,ev,fv⟩
          refine ⟨u+v,Submodule.add_mem _ hu hv,by simp [eu,ev],?_⟩
          simp only [Prod.snd_add,add_sub_add_comm]
          exact N.add_mem fu fv
        neg_mem' := by
          rintro x ⟨u,hu,eu,fu⟩
          exact ⟨-u,Submodule.neg_mem _ hu,by simp [eu],by
            simpa [sub_eq_add_neg,add_comm] using N.neg_mem fu⟩ }
    have le : H.toAddSubgroup ≤ M := lift_empty pairRow q.1 M hs
    intro z hz he
    obtain ⟨w,hw,ew,fw⟩ := le hz
    rw [pivots_sound bs ht w hw (ew.trans he)] at fw
    simpa using fw

section Checks
variable [Finite I] [Primcodable I] [Primcodable J]

private theorem ok_rec [Primcodable D] (s : List I) :
    PrimrecRel (fun (a : Summand I D) (L : List D) => ok s L a) := by
  have he : PrimrecRel (fun (z : D) (a : Summand I D) => z = a.1) :=
    Primrec.eq.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hm : PrimrecPred (fun i : I => i ∈ s) := ⟨inferInstance,Primrec.dom_finite _⟩
  exact (he.exists_mem_list.swap.and (hm.forall_mem_list.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).of_eq fun z => by simp [ok]

private theorem check_all_rec [Primcodable D] (s : List I) :
    PrimrecRel (fun (cs : List (Summand I D)) (L : List D) => ∀ a ∈ cs, ok s L a) :=
  (ok_rec s).forall_mem_list

private theorem contribution_eq (a : Factor I J) : row (term a) = contribution row a := by
  rcases a with ⟨l,w,b⟩
  cases b <;> simp [term,contribution]

/-- For finite `I` and primitively codable `I, J`, membership of a coded vector in the
span of coded vectors over `s` is r.e. -/
theorem sp_rec (s : List I) :
    REPred fun z : VecCode I J × List (VecCode I J) => row z.1 ∈ sp s row z.2 := by
  let P (z : VecCode I J × List (VecCode I J)) (cs : List (Factor I J)) :=
    (∀ a ∈ cs, ok s z.2 a) ∧ row (cs.flatMap term ++ negRow z.1) = 0
  have hp : PrimrecRel P := by
    open Primrec in
      exact ((check_all_rec s).comp snd (snd.comp fst)).and
        (row_zero_rec.comp (list_append.comp (list_flatMap snd (term_rec.comp₂ Primrec₂.right))
          (neg_rec.comp (fst.comp fst))))
  refine (MetaMathlibExt.REPred.exists (R := P) hp.computablePred.to_re).of_eq fun z => ?_
  have e (cs : List (Factor I J)) :
      row (cs.flatMap term) = (cs.map (contribution row)).sum := by
    induction cs with
    | nil => simp
    | cons a cs ih => rw [List.flatMap_cons,row_add,ih,contribution_eq,List.map_cons,List.sum_cons]
  rw [sp_iff]
  simp only [P,row_add,row_neg,← sub_eq_add_neg,sub_eq_zero,e]

private theorem pairwise_rec {α : Type} [Primcodable α] {r : α → α → Prop} (h : PrimrecRel r) :
    PrimrecPred (List.Pairwise r) := by
  classical
  let d (z : α × List α) := decide (∀ a ∈ z.2, r z.1 a)
  have hd : Primrec d := (h.swap.forall_mem_list.swap).decide
  let f (l : List α) := l.rec (motive := fun _ => Bool) true
    fun a l b => cond (d (a,l)) b false
  have hf : Primrec f := by
    open Primrec in
      exact list_rec (h := fun _ (z : α × List α × Bool) => cond (d (z.1,z.2.1)) z.2.2 false)
        .id (const true) (Primrec.cond (hd.comp ((fst.comp snd).pair (fst.comp (snd.comp snd))))
          (snd.comp (snd.comp snd)) (const false)).to₂
  refine (Primrec.eq.comp hf (Primrec.const true)).of_eq fun l => ?_
  induction l with
  | nil => simp [f]
  | cons a l ih =>
    change cond (d (a,l)) (f l) false = true ↔ _
    simp [d,Bool.cond_eq_ite,List.pairwise_cons,ih]

private theorem coord_rec : PrimrecRel fun (t : Term I J) (l : PairCode I J) =>
    coord t (pairRow l) = 0 := by
  have h : PrimrecRel (fun (t : Term I J) (l : PairCode I J) =>
      hits true t l.1 = hits false t l.1) := by
    open Primrec in
      exact Primrec.eq.comp ((hits_rec true).comp fst (fst.comp snd))
        ((hits_rec false).comp fst (fst.comp snd))
  refine h.of_eq fun t l => ?_
  change _ ↔ (row l.1 t.2.1).coeff (deg t.1) = 0
  rw [coeff_hit]; omega

private theorem triangular_rec : PrimrecPred (triangular (I := I) (J := J)) := by
  open Primrec in
    exact (coord_rec.comp snd fst).not.forall_mem_list.and
      (pairwise_rec (r := fun a b : Mark I J => coord a.2 (pairRow b.1) = 0)
        (coord_rec.comp (snd.comp fst) (fst.comp snd)))

private abbrev Addends (I J : Type) := List (Summand I (PairCode I J))

private def mulRows (f : PairCode I J → VecCode I J) (cs : Addends I J) :=
  cs.flatMap fun z => term (f z.1,z.2)

private theorem mulRows_rec {f : PairCode I J → VecCode I J} (hf : Primrec f) :
    Primrec (mulRows f) := by
  open Primrec in
    exact list_flatMap .id (term_rec.comp ((hf.comp (fst.comp snd)).pair (snd.comp snd))).to₂

private theorem mulRows_val (cs : Addends I J) :
    (row (mulRows Prod.fst cs),row (mulRows Prod.snd cs)) = (cs.map
        (contribution pairRow)).sum := by
  induction cs with
  | nil => simp [mulRows]
  | cons z l ih =>
    obtain ⟨⟨p,q⟩,w,b⟩ := z
    unfold mulRows at *
    rw [List.map_cons,List.sum_cons,← ih,List.flatMap_cons,List.flatMap_cons,row_add,row_add]
    cases b <;> simp [term,contribution,pairRow]

private theorem covers_rec (t : List I) : REPred (fun z : Obligation I J × List (Mark I J) =>
    covers t z.1 z.2) := by
  let Z := (Obligation I J × List (Mark I J)) × PairCode I J
  let P (z : Z) (cs : Addends I J) :=
    (∀ a ∈ cs, ok [] (z.1.2.map Prod.fst) a) ∧
    row (mulRows Prod.fst cs ++ negRow z.2.1) = 0 ∧
    row (z.2.2 ++ negRow (mulRows Prod.snd cs)) ∈ sp t row z.1.1.2
  let f (z : Z × Addends I J) := (z.1.2.2 ++ negRow (mulRows Prod.snd z.2),z.1.1.1.2)
  have hf : Primrec f := by
    open Primrec in
      exact (list_append.comp (snd.comp (snd.comp fst))
        (neg_rec.comp ((mulRows_rec snd).comp snd))).pair (snd.comp (fst.comp (fst.comp fst)))
  have hp : PrimrecPred (fun z : Z × Addends I J =>
      (∀ a ∈ z.2,
          ok [] (z.1.1.2.map Prod.fst) a) ∧ row (mulRows Prod.fst z.2 ++ negRow z.1.2.1) = 0) := by
    open Primrec in
      exact ((check_all_rec []).comp snd (list_map (snd.comp (fst.comp fst))
        (fst.comp₂ Primrec₂.right))).and (row_zero_rec.comp (list_append.comp
          ((mulRows_rec fst).comp snd) (neg_rec.comp (fst.comp (snd.comp fst)))))
  have h := MetaMathlibExt.REPred.and hp.computablePred.to_re (pull (sp_rec t) hf)
  have he := MetaMathlibExt.REPred.exists (R := P) (h.of_eq fun z => by simp only [f,P,and_assoc])
  have hall := MetaMathlibExt.REPred.forall_mem (R := fun (z : Obligation I J × List (Mark I J))
    (p : PairCode I J) => ∃ cs, P (z,p) cs) he (Primrec.fst.comp Primrec.fst)
  refine hall.of_eq fun z => ?_
  unfold covers
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp'
  simp only [P,row_add,row_neg,← sub_eq_add_neg,sub_eq_zero,pivots,sp_iff ([] : List I) pairRow]
  constructor
  · rintro ⟨cs,hc,hx,hy⟩
    exact ⟨_,⟨cs,hc,(mulRows_val cs).symm⟩,hx,hy⟩
  · rintro ⟨_,⟨cs,hc,rfl⟩,hx,hy⟩
    rw [← mulRows_val] at hx hy
    exact ⟨cs,hc,hx,hy⟩

/-- For finite `I` and primitively codable `I, J`, the span implication with no variables
on the premise side and a fixed list `t` on the conclusion side is r.e. -/
theorem base_RE (t : List I) : REPred (implies (J := J) [] t) := by
  have ht : PrimrecPred (fun z : Obligation I J × List (Mark I J) => triangular z.2) :=
    triangular_rec.comp Primrec.snd
  have h := MetaMathlibExt.REPred.and ht.computablePred.to_re (covers_rec t)
  exact (MetaMathlibExt.REPred.exists (R := fun q bs => triangular bs ∧ covers t q bs) h).of_eq
    fun q => (base_iff t q).symm

end Checks
end IntegerStep

section Ann

variable {V D : Type} [AddCommGroup V] [Module (Pol I) V]

private theorem sp_all (s : List I) (h : ∀ i, i ∈ s) (f : D → V) (L : List D) (x : V) :
    x ∈ sp s f L ↔ x ∈ Submodule.span (Pol I) (f '' {a | a ∈ L}) := by
  let U := f '' {a | a ∈ L}
  have all (a : Pol I) : a ∈ scalars s := by
    induction a using MvPolynomial.induction_on with
    | C n =>
      have e : (MvPolynomial.C n : Pol I) = (n : Pol I) := by
        simpa only [Int.cast_id] using map_intCast (MvPolynomial.C : ℤ →+* Pol I) n
      rw [e]
      simpa using (scalars s).toAddSubgroup.zsmul_mem (scalars s).one_mem n
    | add _ _ hp hq => exact (scalars s).add_mem hp hq
    | mul_X p i hp => exact (scalars s).mul_mem hp (Subring.subset_closure ⟨i,h i,rfl⟩)
  constructor
  · exact fun hx => generated s U (Submodule.span (Pol I) U).toAddSubgroup
      (fun i _ y hy => Submodule.smul_mem _ _ hy) (fun _ hu => Submodule.subset_span hu) hx
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ hu => exact Submodule.subset_span hu
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ a b => exact Submodule.add_mem _ a b
    | smul a _ _ ih => exact (sp s f L).smul_mem (⟨a,all a⟩ : scalars s) ih

/-- A coded vector together with coded relations. -/
abbrev Data (I J : Type) := VecCode I J × List (VecCode I J)

/-- The annihilator of the class of the coded vector modulo the coded relations. -/
def ann (p : Data I J) : Ideal (Pol I) :=
  (LinearMap.toSpanSingleton (Pol I) (Space ⊥ p.2) (value ⊥ p.2 p.1)).ker

/-- The ideal generated by the polynomials of a list of scalar codes. -/
def ideal (l : List (Scalar I)) : Ideal (Pol I) := Ideal.span (scalar '' {a | a ∈ l})

private def basisCode (j : J) : VecCode I J := [([],j,true)]

private def graphCode (j : J) (p : Data I J) (l : List (Scalar I)) : Obligation I J :=
  ((p.1,basisCode j) :: p.2.map (fun a => (a,[])), l.map (fun a => applyScalar a (basisCode j)))

private theorem graph_iff (s : List I) (hs : ∀ i,
    i ∈ s) (j : J) (p : Data I J) (l : List (Scalar I)) :
    implies s s (graphCode j p l) ↔ ann p ≤ ideal l := by
  let e : Pol I →ₗ[Pol I] Row I J := Finsupp.lsingle j
  have eb : row (basisCode j) = e 1 := by simp [row,basisCode,e,mono]
  have ei : Function.Injective e := fun a b he => by
    simpa [e] using congrArg (fun r : Row I J => r j) he
  let F := LinearMap.inl (Pol I) (Row I J) (Row I J)
  let v : Row I J × Row I J := (row p.1,e 1)
  let N := relations ⊥ p.2
  have he : Submodule.span (Pol I) (row '' {a | a ∈ (graphCode j p l).2}) =
      Submodule.map e (ideal l) := by
    change _ = Submodule.map e (Submodule.span (Pol I) (scalar '' {a | a ∈ l}))
    rw [Submodule.map_span]
    congr 1
    have h (a : Scalar I) : row (applyScalar a (basisCode j)) = e (scalar a) := by
      rw [scalar_eval,eb,← map_smul,smul_eq_mul,mul_one]
    ext z
    simp [graphCode,h]
  have hg : Submodule.span (Pol I) (pairRow '' {a | a ∈ (graphCode j p l).1}) =
      Submodule.span (Pol I) {v} ⊔ N.map F := by
    unfold N
    rw [relations,sup_bot_eq,Submodule.map_span,← Submodule.span_union]
    congr 1
    ext z
    simp [graphCode,pairRow,or_and_right,exists_or,F,v,eb,eq_comm]
  unfold implies
  simp only [sp_all s hs,he,hg]
  have hr (a : Pol I) : a ∈ ann p ↔ a • row p.1 ∈ N := by
    change (a • N.mkQ (row p.1) = 0) ↔ _
    rw [← map_smul]
    exact Submodule.Quotient.mk_eq_zero _
  constructor
  · intro h a ha
    have hh := N.neg_mem ((hr a).mp ha)
    have mem : a • v + F (-(a • row p.1)) ∈ Submodule.span (Pol I) {v} ⊔ N.map F :=
      Submodule.mem_sup.mpr ⟨_,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,_,⟨_,hh,rfl⟩,rfl⟩
    obtain ⟨b,hb,hbe⟩ := h _ mem (by simp [v,F])
    have : e b = e a := by simpa [v,F,← map_smul] using hbe
    exact (ei this) ▸ hb
  · intro h z hz h0
    obtain ⟨u,hu,_,⟨w,hw,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    change a • row p.1 + w = 0 at h0
    have ha := h ((hr a).mpr (by rw [eq_neg_of_add_eq_zero_left h0]; exact N.neg_mem hw))
    exact ⟨a,ha,by simp [v,F,← map_smul]⟩

private theorem ann_le_RE [Finite I] [Primcodable I] [Primcodable J] (j : J) :
    REPred (fun z : Data I J × List (Scalar I) => ann z.1 ≤ ideal z.2) := by
  let _ := Fintype.ofFinite I
  let s := (Finset.univ : Finset I).toList
  have hr := implication_RE (J := J) base_RE s (Finset.nodup_toList _) s (fun _ h => h)
  have hg : Primrec₂ (graphCode (I := I) j) := by
    open Primrec in
      exact ((list_cons.comp ((fst.comp fst).pair (const (basisCode j)))
        (list_map (snd.comp fst) (snd.pair (const [])).to₂)).pair
        (list_map snd (applyScalar_rec.comp snd (const (basisCode j))).to₂)).to₂
  exact (pull hr hg).of_eq fun z => graph_iff s (by simp [s]) j z.1 z.2

private theorem ideal_le_RE [Finite I] [Primcodable I] [Primcodable J] :
    REPred (fun z : Data I J × List (Scalar I) => ideal z.2 ≤ ann z.1) := by
  let Z := Data I J × List (Scalar I)
  let f (z : Z × Scalar I) := (applyScalar z.2 z.1.1.1,z.1.1.2)
  have hf : Primrec f := by
    open Primrec in
      exact (applyScalar_rec.comp snd (fst.comp (fst.comp fst))).pair (snd.comp (fst.comp fst))
  have h := pull (mem_RE (⊥ : Submodule (Pol I) (Row I J)) Submodule.fg_bot) hf
  have he : REPred (fun z : Z × Scalar I => scalar z.2 ∈ ann z.1.1) := by
    refine h.of_eq fun z => ?_
    change row (applyScalar z.2 z.1.1.1) ∈ relations ⊥ z.1.1.2 ↔
      scalar z.2 • (relations ⊥ z.1.1.2).mkQ (row z.1.1.1) = 0
    rw [scalar_eval,← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  refine (MetaMathlibExt.REPred.forall_mem (R := fun z : Z => fun r => scalar r ∈ ann z.1)
    he Primrec.snd).of_eq fun z => ?_
  rw [ideal,Ideal.span_le]
  exact ⟨fun h _ ⟨r,hr,e⟩ => e ▸ h r hr, fun h r hr => h ⟨r,hr,rfl⟩⟩

/-- With finite `I`, primitively codable `I, J` and a chosen `j : J`, equality of the
annihilator with a coded ideal is recursively enumerable. -/
theorem ann_eq_RE [Finite I] [Primcodable I] [Primcodable J] (j : J) :
    REPred (fun z : Data I J × List (Scalar I) => ann z.1 = ideal z.2) :=
  (MetaMathlibExt.REPred.and (ann_le_RE j) ideal_le_RE).of_eq fun _ => le_antisymm_iff.symm

/-- For finite `I`, every annihilator of a coded class has finitely many coded generators. -/
theorem ann_exists [Finite I] (p : Data I J) : ∃ l : List (Scalar I), ann p = ideal l := by
  classical
  have hfg : (ann p).FG := IsNoetherian.noetherian _
  obtain ⟨t,ht⟩ := hfg
  choose enc e using (scalar_onto (I := I))
  refine ⟨t.toList.map enc,?_⟩
  have he : scalar '' {a | a ∈ t.toList.map enc} = (t : Set (Pol I)) := by ext; simp [e]
  rw [ideal,he]
  exact ht.symm

private theorem invariant {x : B} {y : V} (h : ∀ a b : Pol I, a • x = b • x ↔ a • y = b • y)
    (s : List I) : (freeAt s x ∧ units s x) ↔ (freeAt s y ∧ units s y) := by
  have hf (l : List I) : freeAt l x ↔ freeAt l y := by
    induction l with
    | nil => exact Iff.rfl
    | cons i l ih =>
      rw [freeAt,freeAt]
      refine and_congr ih (forall_congr' fun k => not_congr ?_)
      unfold moves
      refine exists_congr fun u => exists_congr fun v =>
        and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [← mul_smul,← mul_smul]
      exact h _ _
  refine and_congr (hf _) (forall_congr' fun i => forall_congr' fun _ => exists_congr fun a => ?_)
  rw [← mul_smul,← mul_smul]
  simpa only [one_smul] using h (a * MvPolynomial.X i) 1

/-- In the quotient by the coded ideal, one is free along `s` and each variable in `s`
is a unit. -/
def unitVariables (s : List I) (l : List (Scalar I)) : Prop :=
  let x := (ideal l).mkQ 1
  freeAt s x ∧ units s x

/-- If `l` generates the annihilator of the coded class, freeness with invertible actions
along `s` for that class is equivalent to the same condition on one modulo `ideal l`. -/
theorem unitVariables_iff (p : Data I J) (l : List (Scalar I)) (hp : ann p = ideal l)
    (s : List I) : freeRows s p ↔ unitVariables s l := by
  apply invariant
  intro a b
  rw [← sub_eq_zero,← sub_smul,← sub_eq_zero (a := a • (ideal l).mkQ 1),← sub_smul]
  change a - b ∈ ann p ↔ (a-b) • (ideal l).mkQ 1 = 0
  rw [hp,← map_smul,smul_eq_mul,mul_one]
  exact (Submodule.Quotient.mk_eq_zero _).symm

namespace Rank

variable {C : Type} [CommMonoid C]

/-- The product of the values of `f` along a list. -/
def ev (f : I → C) (u : List I) := (u.map f).prod

/-- Every entry of `u` belongs to `s`. -/
def inside (s u : List I) := ∀ i ∈ u, i ∈ s

/-- Products of values of `f` along lists in `s` are equal only for equal counts. -/
def distinct (s : List I) (f : I → C) :=
  ∀ u v : List I, inside s u → inside s v → ev f u = ev f v → ∀ i, u.count i = v.count i

private theorem ev_append (f : I → C) (u v : List I) : ev f (u ++ v) = ev f u * ev f v := by
  simp [ev]

private theorem ev_perm {u v : List I} (e : ∀ i,
    u.count i = v.count i) (f : I → C) : ev f u = ev f v :=
  ((List.perm_iff_count.mpr e).map f).prod_eq

private theorem ev_unit (s : List I) (f : I → C) (h : ∀ i ∈ s, IsUnit (f i)) (u : List I)
    (hu : inside s u) : IsUnit (ev f u) := by
  induction u with
  | nil => exact isUnit_one
  | cons i u ih =>
    rw [show ev f (i :: u) = f i * ev f u by simp [ev]]
    exact (h _ (hu _ List.mem_cons_self)).mul (ih fun a ha => hu _ (List.mem_cons_of_mem _ ha))

private theorem split_ev (f : I → C) (i : I) (s u : List I) (h : inside (i :: s) u) :
    ∃ p : List I, inside s p ∧ i ∉ p ∧ ev f u = f i ^ u.count i * ev f p ∧
      ∀ j, j ≠ i → u.count j = p.count j := by
  induction u with
  | nil => exact ⟨[],by simp [inside]⟩
  | cons j u ih =>
    obtain ⟨p,hp,hn,e,hc⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [show ev f (j :: u) = f j * ev f u by simp [ev],e]
    by_cases hji : j = i
    · subst j
      exact ⟨p,hp,hn,by simp [pow_succ',mul_assoc],fun a ha => by
        simp [List.count_cons,Ne.symm ha,hc a ha]⟩
    · have hj := (List.mem_cons.mp (h j List.mem_cons_self)).resolve_left hji
      refine ⟨j :: p,?_,by simp [Ne.symm hji,hn],?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hj
        · exact hp a ha
      · simp [ev,hji,mul_left_comm]
      · intro a ha; simp only [List.count_cons,hc a ha]

private theorem no_offset {a b c : C} (hc : IsUnit c) (h : ∀ k : ℕ, a^(k+1) * b ≠ c)
    {m n : ℕ} (hmn : a^m * b = a^n * c) (ha : IsUnit a) : m ≤ n := by
  by_contra! lt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
  rw [hk,add_assoc,pow_add,mul_assoc] at hmn
  exact h k ((ha.pow n).mul_right_inj.mp hmn)

/-- No positive power of `a` times a product along `s` equals another product along `s`. -/
def infiniteModulo (s : List I) (a : C) (f : I → C) :=
  ∀ u v : List I, inside s u → inside s v → ∀ k : ℕ, a^(k+1) * ev f u ≠ ev f v

/-- For `i ∉ s` and unit values on `i :: s`, distinctness on `i :: s` is equivalent to
distinctness on `s` and `infiniteModulo s (f i) f`. -/
theorem cons_iff (i : I) (s : List I) (hi : i ∉ s) (f : I → C)
    (hu : ∀ j ∈ i :: s, IsUnit (f j)) :
    distinct (i :: s) f ↔ distinct s f ∧ infiniteModulo s (f i) f := by
  have incl (u : List I) (h : inside s u) : inside (i :: s) u :=
    fun j hj => List.mem_cons_of_mem _ (h j hj)
  constructor
  · intro h
    refine ⟨fun u v a b => h u v (incl _ a) (incl _ b), ?_⟩
    intro u v a b k e
    have hp : inside (i :: s) (List.replicate (k+1) i ++ u) := by
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · rw [(List.mem_replicate.mp hj).2]; simp
      · exact incl u a _ hj
    have ep := h _ _ hp (incl v b) (by rw [ev_append]; simpa [ev] using e) i
    have hv : i ∉ v := fun he => hi (b i he)
    simp [List.count_eq_zero_of_not_mem hv] at ep
  · rintro ⟨hf,hinf⟩ u v a b e j
    obtain ⟨p,hp,_,ep,cp⟩ := split_ev f i s u a
    obtain ⟨q,hq,_,eq,cq⟩ := split_ev f i s v b
    rw [ep,eq] at e
    have hfi := hu i List.mem_cons_self
    have cn := Nat.le_antisymm
      (no_offset (ev_unit _ _ hu q (incl _ hq)) (hinf p q hp hq) e hfi)
      (no_offset (ev_unit _ _ hu p (incl _ hp)) (hinf q p hq hp) e.symm hfi)
    rw [cn] at e
    by_cases hj : j = i
    · exact hj.symm ▸ cn
    · rw [cp j hj,cq j hj]
      exact hf p q hp hq ((hfi.pow _).mul_right_inj.mp e) j

variable (s : List I) (a : C) (f g : I → C) (k : ℕ)

/-- For each `i` in `s`, `g i` equals `f i ^ k` up to powers of `a` on both sides. -/
def changeBy : Prop := ∀ i ∈ s, ∃ m n : ℕ, g i * a^m = f i ^ k * a^n

private theorem change_word (h : changeBy s a f g k) (u : List I) (hu : inside s u) :
    ∃ m n : ℕ, ev g u * a^m = ev f u ^ k * a^n := by
  induction u with
  | nil => exact ⟨0,0,by simp [ev]⟩
  | cons i u ih =>
    obtain ⟨m,n,e⟩ := h i (hu i List.mem_cons_self)
    obtain ⟨p,q,ep⟩ := ih fun j hj => hu _ (List.mem_cons_of_mem _ hj)
    refine ⟨m+p,n+q,?_⟩
    rw [show ev g (i :: u) = g i * ev g u by simp [ev],
      show ev f (i :: u) = f i * ev f u by simp [ev],mul_pow,pow_add,pow_add,
      mul_mul_mul_comm (g i),e,ep]
    ac_rfl

private theorem apart (h : infiniteModulo s a f) (ha : IsUnit a)
    (hf : ∀ i ∈ s, IsUnit (f i)) {u v : List I} (hu : inside s u) (hv : inside s v)
    {m n : ℕ} (e : ev f u * a^m = ev f v * a^n) : m = n ∧ ev f u = ev f v := by
  rw [mul_comm (ev _ _),mul_comm (ev _ v)] at e
  have eq := Nat.le_antisymm (no_offset (ev_unit _ _ hf _ hv) (h u v hu hv) e ha)
    (no_offset (ev_unit _ _ hf _ hu) (h v u hv hu) e.symm ha)
  subst n
  exact ⟨rfl,(ha.pow _).mul_right_inj.mp e⟩

/-- Let `a` and the values of `f, g` on `s` be units, with `g` obtained from the positive
`k`-th powers of `f` by adjustments by powers of `a`. If `infiniteModulo s a g` holds,
then `distinct s g` is equivalent to `distinct s f` together with `infiniteModulo s a f`. -/
theorem change_iff (ha : IsUnit a) (hf : ∀ i ∈ s, IsUnit (f i)) (hg : ∀ i ∈ s, IsUnit (g i))
    (hk : 0 < k) (ht : changeBy s a f g k) (hSep : infiniteModulo s a g) :
    (distinct s f ∧ infiniteModulo s a f) ↔ distinct s g := by
  constructor
  · rintro ⟨h,hm⟩ u v hu hv he j
    obtain ⟨m,n,ep⟩ := change_word s a f g k ht u hu
    obtain ⟨p,q,eq⟩ := change_word s a f g k ht v hv
    let rep (u : List I) := (List.replicate k u).flatten
    have inside' (u : List I) (hu : inside s u) : inside s (rep u) := by
      intro i hi
      obtain ⟨w,hw,hi⟩ := List.mem_flatten.mp hi
      rw [(List.mem_replicate.mp hw).2] at hi; exact hu _ hi
    have val (u : List I) (n : ℕ) : ev f (List.replicate n u).flatten = ev f u ^ n := by
      induction n with
      | zero => simp [ev]
      | succ n ih => rw [List.replicate_succ,List.flatten_cons,ev_append,ih,pow_succ']
    have cnt (u : List I) (n : ℕ) : (List.replicate n u).flatten.count j = n * u.count j := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.count_append,ih,Nat.succ_mul,
          add_comm]
    have ew : ev f (rep u) * a^(n+p) = ev f (rep v) * a^(q+m) := by
      unfold rep
      rw [val,val,pow_add,pow_add,← mul_assoc,← mul_assoc,← ep,← eq,he]
      ac_rfl
    have ce := h _ _ (inside' u hu) (inside' v hv)
      (apart _ _ _ hm ha hf (inside' u hu) (inside' v hv) ew).2 j
    unfold rep at ce
    rw [cnt,cnt] at ce
    exact Nat.eq_of_mul_eq_mul_left hk ce
  · intro h
    have test (u v : List I) (hu : inside s u) (hv : inside s v) (m : ℕ)
        (he : a^m * ev f u = ev f v) : ∀ j, u.count j = v.count j := by
      obtain ⟨b,c,ep⟩ := change_word s a f g k ht u hu
      obtain ⟨p,q,eq⟩ := change_word s a f g k ht v hv
      have ew : ev g u * a^(b+m*k+q) = ev g v * a^(p+c) := by
        rw [pow_add,pow_add,pow_add,← mul_assoc,← mul_assoc,← mul_assoc,ep,eq,← he,mul_pow,pow_mul]
        ac_rfl
      exact h _ _ hu hv (apart _ _ _ hSep ha hg hu hv ew).2
    refine ⟨fun u v hu hv he => test u v hu hv 0 (by simpa), ?_⟩
    intro u v hu hv n e
    have he := ev_perm (test u v hu hv (n+1) e) g
    have ef := ev_perm (test u v hu hv (n+1) e) f
    rw [ef] at e
    have ha1 : a^(n+1) = 1 := (ev_unit _ _ hf _ hv).mul_left_inj.mp (by simpa using e)
    exact hSep u v hu hv n (by rw [ha1,one_mul,he])

/-- The ring of integer polynomials modulo the coded ideal. -/
abbrev AlgebraQ (l : List (Scalar I)) := Pol I ⧸ ideal l

/-- The class of the variable `i` in the quotient ring. -/
def letter (l : List (Scalar I)) (i : I) : AlgebraQ l :=
  Ideal.Quotient.mk (ideal l) (MvPolynomial.X i)

private theorem letter_eval (l : List (Scalar I)) (u : List I) :
    ev (letter l) u = Ideal.Quotient.mk (ideal l) (mono u) := by
  induction u with
  | nil => simp [ev,mono]
  | cons i u ih =>
    rw [show ev (letter l) (i :: u) = letter l i * ev (letter l) u by simp [ev], ih,
      show mono (i :: u) = MvPolynomial.X i * mono u by simp [mono], map_mul]
    rfl

private theorem units_iff (l : List (Scalar I)) (s : List I) :
    units s ((ideal l).mkQ 1) ↔ ∀ i ∈ s, IsUnit (letter l i) := by
  let p := Ideal.Quotient.mk (ideal l)
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have e (a : Pol I) : a • (MvPolynomial.X i : Pol I) • (ideal l).mkQ 1 = (ideal l).mkQ 1 ↔
      letter l i * p a = 1 := by
    rw [← mul_smul,← map_smul,smul_eq_mul,mul_one,mul_comm,letter,← map_mul]
    exact Iff.rfl
  constructor
  · rintro ⟨a,h⟩
    exact isUnit_iff_exists_inv.mpr ⟨_,(e a).mp h⟩
  · intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨a,(e a).mpr hb⟩

private theorem free_iff (l : List (Scalar I)) (s : List I) (hu : ∀ i ∈ s, IsUnit (letter l i)) :
    freeAt s ((ideal l).mkQ 1) ↔ s.Nodup ∧ distinct s (letter l) := by
  induction s with
  | nil =>
    simp only [freeAt,List.nodup_nil,true_and,true_iff]
    intro u v hu hv
    have hn (w : List I) (h : inside [] w) : w = [] := by
      cases w with
      | nil => rfl
      | cons i w => exact (List.not_mem_nil (h i List.mem_cons_self)).elim
    rw [hn u hu,hn v hv]; simp
  | cons i s ih =>
    rw [freeAt,List.nodup_cons,ih (fun j hj => hu j (List.mem_cons_of_mem _ hj))]
    by_cases hi : i ∈ s
    · have hm : moves s ((MvPolynomial.X i ^ (0+1) : Pol I) • (ideal l).mkQ 1)
          ((ideal l).mkQ 1) := by
        exact ⟨[],[i],by simp,by simpa using hi,by simp [mono]⟩
      exact iff_of_false (fun h => h.2 0 hm) (fun h => h.1.1 hi)
    rw [cons_iff i s hi _ hu]
    have e (u v : List I) (k : ℕ) :
        mono u • (MvPolynomial.X i ^ (k+1) : Pol I) • (ideal l).mkQ 1 =
          mono v • (ideal l).mkQ 1 ↔
        letter l i ^ (k+1) * ev (letter l) u = ev (letter l) v := by
      rw [← mul_smul,mul_comm,← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
        letter_eval,letter_eval,letter,← map_pow,← map_mul]
      exact Iff.rfl
    constructor
    · rintro ⟨⟨hd,hf⟩,hm⟩
      exact ⟨⟨hi,hd⟩,hf,fun u v a b k he => hm k ⟨u,v,a,b,(e u v k).mpr he⟩⟩
    · rintro ⟨⟨_,hd⟩,hf,h⟩
      refine ⟨⟨hd,hf⟩,?_⟩
      rintro k ⟨u,v,a,b,he⟩
      exact h u v a b k ((e u v k).mp he)

/-- Unit variables means a duplicate-free list of units with distinct products. -/
theorem variables_iff (l : List (Scalar I)) (s : List I) :
    unitVariables s l ↔ s.Nodup ∧ (∀ i ∈ s, IsUnit (letter l i)) ∧ distinct s (letter l) := by
  unfold unitVariables
  dsimp only
  rw [units_iff]
  constructor
  · rintro ⟨hf,hu⟩
    obtain ⟨hd,h⟩ := (free_iff l s hu).mp hf
    exact ⟨hd,hu,h⟩
  · rintro ⟨hd,hu,h⟩
    exact ⟨(free_iff l s hu).mpr ⟨hd,h⟩,hu⟩

/-- Relation codes and an association list from variables to polynomial codes, possibly
omitting variables. -/
abbrev Family (I : Type) := List (Scalar I) × List (I × Scalar I)

/-- The polynomial code assigned to a variable, empty when none is assigned. -/
def codeAt (xs : List (I × Scalar I)) (i : I) : Scalar I := (xs.lookup i).getD []

/-- The class of the polynomial assigned to the variable `i`. -/
def member (p : Family I) (i : I) : AlgebraQ p.1 :=
  Ideal.Quotient.mk (ideal p.1) (scalar (codeAt p.2 i))

/-- The members on `s` are units with distinct products of powers. -/
def good (s : List I) (p : Family I) :=
  (∀ i ∈ s, IsUnit (member p i)) ∧ distinct s (member p)

/-- For a finite variable type, a single assignment makes each member the class of its
own variable for every list of relations. -/
theorem identity_family [Finite I] : ∃ xs : List (I × Scalar I),
    ∀ l : List (Scalar I), member (l,xs) = letter l := by
  let _ := Fintype.ofFinite I
  let c (i : I) : Scalar I := [([i],(),true)]
  have e (w : List I) (i : I) (hi : i ∈ w) :
      (w.map fun j => (j,c j)).lookup i = some (c i) := by
    induction w with
    | nil => simp at hi
    | cons j w ih =>
      by_cases h : i = j
      · subst j; simp
      · have hb : (i == j) = false := by simpa using h
        rw [List.map_cons,List.lookup]
        simp only [hb]
        exact ih ((List.mem_cons.mp hi).resolve_left h)
  refine ⟨Finset.univ.toList.map (fun j => (j,c j)), fun l => funext fun i => ?_⟩
  simp only [member,codeAt,e (Finset.univ : Finset I).toList i (by simp)]
  simp [letter,c,row,scalar,mono]

end Rank

end Ann

end Eliminate

end ExtraVariable

end OrbitReduction

end

end MathlibExt.GroupTheory.MetabelianConjugacy.Internal
