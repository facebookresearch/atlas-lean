/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Normalization of leaf-loss laws in a laminar sibling family -/

@[expose] public section
namespace PruneKernel
open Finset

/-- **The loss register sums the deletion charges on all sibling subtrees containing the target.**
When one leaf is removed from a named full binary parse, only the leaves in
its sibling subtree survive one level closer to the root. For an arbitrary
finite family of such supports H and a rational charge per deletion name,
add its charge to every leaf of its support. Signed charges also describe
differences between two probability laws. Repeating a target reading adds no
new restriction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parses. The deletion-loss register is local. Defined here. -/
def loss {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I) (w : J → ℚ) (x : I) :=
  ∑ j,if x ∈ H j then w j else 0

/-- **The immediate children exclude any intervening recorded support.**
In a finite named collection of leaf sets, the children of a support are
those strictly smaller recorded sets inside it with no recorded set strictly
between. They need not be immediate syntactic children of the parse itself.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
nested parse subtrees. The restricted children are local. Defined here. -/
def kids {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I) (j : J) : Finset J :=
  univ.filter (fun k => H k ⊂ H j ∧ ∀ z, H k ⊂ H z → ¬H z ⊂ H j)

private theorem between {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I) {u j : J}
    (lt : H u ⊂ H j) : ∃ k ∈ kids H j,H u⊆H k := by
  classical
  let Q:=univ.filter (fun k => H u⊆H k ∧ H k ⊂ H j)
  obtain ⟨k,km,top⟩:=exists_max_image Q (fun k => (H k).card)
    ⟨u,mem_filter.mpr ⟨mem_univ _,Subset.rfl,lt⟩⟩
  obtain ⟨sub,sm⟩:=(mem_filter.mp km).2; refine ⟨k,mem_filter.mpr ⟨mem_univ _,sm,?_⟩,sub⟩
  intro z kz zj; have zm : z ∈ Q := mem_filter.mpr ⟨mem_univ _,sub.trans kz.subset,zj⟩
  exact (top z zm).not_gt (card_lt_card kz)

private theorem separate {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I)
    (inj : Function.Injective H)
    (lam : ∀ a b, Disjoint (H a) (H b) ∨ H a ⊆ H b ∨ H b ⊆ H a)
    {j a b : J} (am : a ∈ kids H j) (bm : b ∈ kids H j) (ne : a ≠ b) : Disjoint (H a) (H b) := by
  obtain ⟨_,sa,maxA⟩:=mem_filter.mp am; obtain ⟨_,sb,maxB⟩:=mem_filter.mp bm
  rcases lam a b with d|ab|ba
  · exact d
  · exact False.elim (maxA b (Finset.ssubset_iff_subset_ne.mpr ⟨ab,inj.ne ne⟩) sb)
  · exact False.elim (maxB a (Finset.ssubset_iff_subset_ne.mpr ⟨ba,inj.ne ne.symm⟩) sa)

private def level {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I)
    (w : J → ℚ) (a : J) :=
  ∑ j,if H a⊆H j then w j else 0
private def unit {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] (H : J → Finset I)
    (a j : J) : ℚ :=
  (if a=j then 1 else 0)-(if j ∈ kids H a then 1 else 0)

private theorem delta {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] (H : J → Finset I)
    (live : ∀ i, (H i).Nonempty) (inj : Function.Injective H)
    (lam : ∀ a b, Disjoint (H a) (H b) ∨ H a ⊆ H b ∨ H b ⊆ H a) (a j : J) :
    level H (unit H a) j=if a=j then 1 else 0 := by
  classical
  let K:=(kids H a).filter (fun k => H j⊆H k)
  have part k : (if H j⊆H k then unit H a k else 0) =
      (if k=a then (if H j⊆H a then (1:ℚ) else 0) else 0)-(if k ∈ K then 1 else 0) := by
    by_cases e : k=a <;> by_cases sub : H j⊆H k <;> by_cases kid : k ∈ kids H a <;>
      simp_all [K,unit,eq_comm]
  dsimp only [level]; simp_rw [part]; rw [sum_sub_distrib,sum_ite_eq',sum_boole]
  simp only [mem_univ,ite_true,filter_mem_eq_inter,univ_inter]
  by_cases e : a=j
  · subst j; have empty : K=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro k km
      obtain ⟨kid,sub⟩:=mem_filter.mp km; exact ((mem_filter.mp kid).2.1).not_ge sub
    simp [empty]
  by_cases sub : H j⊆H a
  · obtain ⟨k,km,lower⟩:=between H (Finset.ssubset_iff_subset_ne.mpr ⟨sub,inj.ne (Ne.symm e)⟩)
    have only : K={k} := by
      ext u; rw [mem_singleton]; constructor
      · intro um; obtain ⟨uk,uj⟩:=mem_filter.mp um; by_contra ne
        obtain ⟨x,xm⟩:=live j
        exact disjoint_left.mp (separate H inj lam uk km ne) (uj xm) (lower xm)
      · rintro rfl; exact mem_filter.mpr ⟨km,lower⟩
    simp [only,sub,e]
  · have empty : K=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro k km; obtain ⟨kid,lower⟩:=mem_filter.mp km
      exact sub (lower.trans ((mem_filter.mp kid).2.1.subset))
    simp [empty,sub,e]

private theorem level_inj {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I)
    (inj : Function.Injective H) (f g : J → ℚ) (eq : level H f = level H g) : f = g := by
  classical
  by_contra ne; let Q:=univ.filter (fun j => f j≠g j)
  obtain ⟨x,diff⟩:=Function.ne_iff.mp ne
  obtain ⟨j,jm,max⟩:=exists_max_image Q (fun j => (H j).card) ⟨x,mem_filter.mpr ⟨mem_univ _,diff⟩⟩
  let h:=fun k => (if H j⊆H k then f k else 0)-(if H j⊆H k then g k else 0)
  have zero : (∑ k,h k)=0 := by
    dsimp [h]; rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun eq j)
  rw [sum_eq_single j] at zero
  · exact (mem_filter.mp jm).2 (sub_eq_zero.mp (by simpa [h] using zero))
  · intro k _ kn; dsimp [h]; by_cases sub : H j⊆H k
    · have gt:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,inj.ne kn.symm⟩)
      have same : f k=g k := by by_contra d; exact (max k (mem_filter.mpr ⟨mem_univ _,d⟩)).not_gt gt
      simp [sub,same]
    · simp [sub]
  · simp

private theorem atom {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I)
    (lam : ∀ a b, Disjoint (H a) (H b) ∨ H a ⊆ H b ∨ H b ⊆ H a)
    (j : J) (x : I) (inJ : x ∈ H j) (priv : ∀ k ∈ kids H j, x ∉ H k) (w : J → ℚ) :
    loss H w x=level H w j := by
  apply sum_congr rfl; intro k _; have iff : x ∈ H k ↔ H j⊆H k := by
    constructor
    · intro m; rcases lam j k with d|s|s; · exact False.elim (disjoint_left.mp d inJ m)
      · exact s
      by_contra no; have lt : H k ⊂ H j := Finset.ssubset_iff_subset_ne.mpr ⟨s,fun e => no e.ge⟩
      obtain ⟨v,vm,sub⟩:=between H lt; exact priv v vm (sub m)
    · exact fun sub => sub inJ
  simp only [iff]

/-- **Only supports completely covered by their immediate children can hide a deletion change.**
Take finitely many distinct, nonempty deletion supports over named leaves.
They are laminar: two are disjoint or one contains the other. A support is
covered if every one of its leaves lies in one of its immediate recorded
children. The full leaf-loss table of signed rational charges vanishes exactly
when the charge vector is a unique linear combination of these cover changes:
add one unit on a covered support and subtract one on each immediate child.
Requiring total mass zero adds one scalar equation: the sum of each coefficient
times one minus its number of children must vanish. Thus the total loss can
be zero even though its normalized deletion law has changed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
parse subtrees. The normalized loss kernel is local. Proved here. -/
theorem kernel {I J : Type*} [Fintype J] [DecidableEq I] [DecidableEq J] (H : J → Finset I)
    (live : ∀ j, (H j).Nonempty) (inj : Function.Injective H)
    (lam : ∀ a b, Disjoint (H a) (H b) ∨ H a ⊆ H b ∨ H b ⊆ H a) (w : J → ℚ) :
    let covered:=fun j => ∀ x ∈ H j,∃ k ∈ kids H j,x ∈ H k
    let mix:=fun (coef : J → ℚ) (i : J) => coef i-∑ j ∈ univ.filter (fun j => i ∈ kids H j),coef j
    ((∀ x,loss H w x=0) ↔ ∃! coef : J → ℚ,(∀ j,¬covered j → coef j=0) ∧ w=mix coef) ∧
      ∀ coef : J → ℚ,w=mix coef → (∑ i,w i)=∑ j,coef j*(1-(kids H j).card:ℚ) := by
  classical
  intro covered mix
  have gen (v : J → ℚ) i : mix v i=∑ j,v j*unit H j i := by
    dsimp [mix,unit]; simp [mul_sub, mul_ite,sum_sub_distrib,sum_filter]
  have inv (v : J → ℚ) : level H (mix v)=v := by
    funext i; dsimp only [level]; simp_rw [gen];
    have swap k : (if H i⊆H k then ∑ j,v j*unit H j k else 0)=
        ∑ j,v j*(if H i⊆H k then unit H j k else 0) := by by_cases sub : H i⊆H k <;> simp [sub]
    simp_rw [swap]; rw [sum_comm]; simp_rw [←mul_sum]
    change (∑ j,v j*level H (unit H j) i)=v i
    simp_rw [delta H live inj lam]; simp [mul_ite]
  have zero (v : J → ℚ) : (∀ x,loss H v x=0) ↔ ∀ j,¬covered j → level H v j=0 := by
    constructor
    · intro read j no; obtain ⟨x,xm,free⟩ : ∃ x ∈ H j,∀ k ∈ kids H j, x ∉ H k := by
        simpa [covered] using no
      rw [←atom H lam j x xm free,read]
    · intro h x; let Q:=univ.filter (fun j => x ∈ H j); by_cases non : Q.Nonempty
      · obtain ⟨j,jm,least⟩:=exists_min_image Q (fun j => (H j).card) non
        have m:=(mem_filter.mp jm).2
        have free k (km : k ∈ kids H j) : x ∉ H k := by
          intro xm; exact (least k (mem_filter.mpr ⟨mem_univ _,xm⟩)).not_gt
            (card_lt_card (mem_filter.mp km).2.1)
        rw [atom H lam j x m free]; exact h j (fun all => by
          obtain ⟨k,km,xm⟩:=all x m; exact free k km xm)
      · apply sum_eq_zero; intro j _
        have off : x ∉ H j := fun m => non ⟨j,mem_filter.mpr ⟨mem_univ _,m⟩⟩
        simp [off]
  constructor
  · rw [zero]; constructor
    · intro h; refine ⟨level H w,⟨h,level_inj H inj _ _ (inv _).symm⟩,?_⟩
      intro v ⟨_,eq⟩; rw [eq,inv]
    · rintro ⟨v,⟨vanish,rfl⟩,_⟩; rw [inv]; exact vanish
  · intro v eq; subst w; simp_rw [gen]; rw [sum_comm]; simp_rw [←mul_sum]; apply sum_congr rfl
    intro j _; congr 1; dsimp [unit]; simp [sum_sub_distrib]

/-- **Deleting a leaf lowers depth exactly on the opposite child of its parent.**
Use binary root-to-leaf addresses in a finite full parse. The deleted address
is the parent prefix followed by its final bit. A surviving leaf in the
opposite child has that prefix, the opposite bit and its own suffix: removing
the parent fork returns the prefix followed by the suffix. All other surviving
addresses stay unchanged. Thus the lost-depth indicator is one on the sibling
subtree and zero elsewhere, also when the parent is the root.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies full binary parse addresses. The deletion readout is local. Proved here. -/
theorem depth (p : List Bool) (b : Bool) (q : List Bool) :
    let saved:=p++[!b]
    let after:=if saved <+: q then p++q.drop saved.length else q
    q.length-after.length=(if saved <+: q then 1 else 0) := by
  intro saved after; dsimp only [after]; by_cases inside : saved <+: q
  · rw [ite_eq_left inside,ite_eq_left inside,List.length_append,List.length_drop]
    have h:=inside.length_le; dsimp [saved] at h ⊢; simp only [List.length_append,List.length_cons,
      List.length_nil,zero_add] at h ⊢; omega
  · simp [inside]

private theorem atLeast {I J : Type*} [Fintype J] [DecidableEq I] (H : J → Finset I)
    (j : J) (live : (H j).Nonempty) (cover : ∀ x ∈ H j, ∃ k ∈ kids H j, x ∈ H k) :
    2≤(kids H j).card := by
  classical
  obtain ⟨x,m⟩:=live; obtain ⟨k,km,_⟩:=cover x m
  have pos:=card_pos.mpr ⟨k,km⟩; by_contra! low
  obtain ⟨v,only⟩:=card_eq_one.mp (show (kids H j).card=1 by omega)
  have vk : v ∈ kids H j := only ▸ mem_singleton_self v
  apply ((mem_filter.mp vk).2.1).not_ge; intro i im
  obtain ⟨a,am,ax⟩:=cover i im; rw [only,mem_singleton] at am; exact am ▸ ax

/-- **One covered support is resolved by total mass; two give indistinguishable interior laws.**
On a finite nonempty roster of deletion names, the leaf-loss supports must be
nonempty, distinct and laminar. Start with any strictly positive rational law
of total one. There is another strictly positive law of total one with the
same entire loss table exactly when two different supports are completely
covered by their immediate recorded children. A single such cover has a
nonzero total-mass change, so it cannot hide alone; two can cancel. No lower
bound on the original masses other than strict positivity is required.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
leaf deletion in binary parses. The normalization cutoff is local. Proved here. -/
theorem ambiguity {I J : Type*} [Fintype J] [Nonempty J] [DecidableEq I]
    (H : J → Finset I) (live : ∀ j, (H j).Nonempty) (inj : Function.Injective H)
    (lam : ∀ a b, Disjoint (H a) (H b) ∨ H a ⊆ H b ∨ H b ⊆ H a) (p : J → ℚ)
    (positive : ∀ i, 0 < p i) (total : ∑ i, p i = 1) :
    let cover:=fun j => ∀ x ∈ H j,∃ k ∈ kids H j,x ∈ H k
    (∃ q : J → ℚ,q≠p ∧ (∀ i,0<q i) ∧ (∑ i,q i)=1 ∧ loss H q=loss H p) ↔
      ∃ a b : J,a≠b ∧ cover a ∧ cover b := by
  classical
  intro cover
  let mix:=fun (v : J → ℚ) (i : J) => v i-∑ j ∈ univ.filter (fun j => i ∈ kids H j),v j
  let c:=fun i => 1-((kids H i).card:ℚ)
  have neg j (h : cover j) : c j<0 := by
    have n:=atLeast H j (live j) h; dsimp [c]
    exact sub_neg.mpr (by exact_mod_cast (by omega : 1<_))
  have linear (p q : J → ℚ) (t : ℚ) (x : I) :
      loss H (fun i => p i+t*q i) x=loss H p x+t*loss H q x := by
    dsimp [loss]; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro j _
    by_cases m : x ∈ H j <;> simp [m]
  have info (w : J → ℚ) := kernel H live inj lam w
  have faith (v : J → ℚ) (h : ∀ j,¬cover j → v j=0) :
      (∀ x, loss H (mix v) x=0) ∧ (mix v=(fun _ => 0) → v=fun _ => 0) := by
    have g:=info (mix v); have uniqueness : ∀ {f f' : J → ℚ}, mix f=mix f' → f=f' := by
      intro f f' same; funext i
      have inv (v : J → ℚ) : level H (mix v) i=v i := by
        dsimp [mix,level];
        have gen k : v k-(∑ j ∈ univ.filter (fun j => k ∈ kids H j),v j)=∑ j,v j*unit H j k := by
          dsimp [unit]; simp [mul_sub,mul_ite,sum_sub_distrib,sum_filter]
        simp_rw [gen]; have sw k : (if H i⊆H k then ∑ j,v j*unit H j k else 0)=
            ∑ j,v j*(if H i⊆H k then unit H j k else 0) := by by_cases t : H i⊆H k <;> simp [t]
        simp_rw [sw]; rw [sum_comm]; simp_rw [←mul_sum]
        change (∑ j,v j*level H (unit H j) i)=v i; simp_rw [delta H live inj lam]; simp [mul_ite]
      rw [←inv f,←inv f',same]
    refine ⟨g.1.mpr ⟨v,⟨h,rfl⟩,fun w hw => uniqueness hw.2.symm⟩,?_⟩
    intro eq; apply uniqueness; rw [eq]; funext j; simp [mix]
  constructor
  · rintro ⟨q,ne,qp,qt,same⟩; let w:=fun i => q i-p i
    have zero x : loss H w x=0 := by
      have h:=linear q p (-1) x; simp only [neg_one_mul,←sub_eq_add_neg] at h
      exact h.trans (sub_eq_zero.mpr (congrFun same x))
    obtain ⟨v,⟨outside,eq⟩,_⟩:=(info w).1.mp zero
    have sum0 : (∑ j,v j*c j)=0 := by
      rw [←(info w).2 v eq]; dsimp [w]; rw [sum_sub_distrib,qt,total,sub_self]
    obtain ⟨a,an⟩ : ∃ a,v a≠0 := by
      by_contra! all; apply ne; funext i; have h:=congrFun eq i
      simp only [all,sum_const_zero,sub_zero] at h; exact sub_eq_zero.mp h
    have ac : cover a := by by_contra no; exact an (outside a no)
    by_contra! only; have alone j (ne : j≠a) : v j*c j=0 := by
      rw [outside j (fun cj => only j a ne cj ac),zero_mul]
    rw [sum_eq_single a (fun j _ ne => alone j ne) (fun m => False.elim (m (mem_univ a)))] at sum0
    exact (mul_ne_zero an (neg a ac).ne) sum0
  · rintro ⟨a,b,ne,ac,bc⟩; let v:=fun j => (if j=a then c b else 0)-(if j=b then c a else 0)
    have out j (h : ¬cover j) : v j=0 := by simp [v,show j≠a by rintro rfl; contradiction,
      show j≠b by rintro rfl; contradiction]
    obtain ⟨invis,inject⟩:=faith v out
    have balance : (∑ i,mix v i)=0 := by
      rw [(info (mix v)).2 v rfl]; change (∑ j,v j*c j)=0
      dsimp [v]; simp [sub_mul,ite_mul,sum_sub_distrib,mul_comm]
    obtain ⟨j,_,min⟩:=exists_min_image univ (fun i => p i/(1+|mix v i|)) univ_nonempty
    let t:=p j/(1+|mix v j|); have tp : 0<t := div_pos (positive _) (by positivity)
    refine ⟨fun i => p i+t*mix v i,?_,?_,?_,?_⟩
    · intro same; have z : mix v=fun _ => 0 := by
        funext i; have h:=congrFun same i; change p i+t*mix v i=p i at h
        exact (mul_eq_zero.mp (by linarith : t*mix v i=0)).resolve_left tp.ne'
      have h:=congrFun (inject z) a; apply (neg b bc).ne; simpa [v,ne] using h
    · intro i; have small : t*(1+|mix v i|)≤p i :=
        (le_div_iff₀ (by positivity)).mp (min i (mem_univ i))
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (mix v i)) tp.le]
    · rw [sum_add_distrib,←mul_sum,balance,mul_zero,add_zero,total]
    · funext x; rw [linear,invis,mul_zero,add_zero]

end PruneKernel
