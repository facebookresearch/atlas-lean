/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory

private def reach {V : Type*} (e : V → V → Prop) := Relation.ReflTransGen e
private def link {I J : Type*} (A B : Finset (I × J)) : I ⊕ J → I ⊕ J → Prop
  | .inl i,.inr j => (i,j)∈A
  | .inr j,.inl i => (i,j)∈B
  | _,_ => False

private theorem back {V : Type*} [Fintype V] (w : V → V → ℤ) (pos : ∀ i j, 0 ≤ w i j)
    (bal : ∀ i, (∑ j, w i j) = ∑ j, w j i) (u v : V) (edge : 0 < w u v) :
    reach (fun i j => 0 < w i j) v u := by
  classical
  let h := fun i => if reach (fun a b => 0 < w a b) v i then (1:ℤ) else 0
  have inc (i j) : 0≤w i j*(h j-h i) := by
    by_cases e : 0 < w i j
    · apply mul_nonneg e.le; by_cases hi : reach (fun a b => 0 < w a b) v i
      · have hj : reach (fun a b => 0 < w a b) v j := Relation.ReflTransGen.tail hi e
        simp [h,hi,hj]
      · dsimp [h]; split_ifs <;> omega
    · rw [le_antisymm (le_of_not_gt e) (pos i j),zero_mul]
  have sum : ∑ i,∑ j,w i j*(h j-h i)=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]; rw [sub_eq_zero,Finset.sum_comm]
    simp only [← Finset.sum_mul,bal]
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (
    fun i _ => Finset.sum_nonneg fun j _ => inc i j)).mp sum u (by simp)
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => inc u j)).mp zero v (by simp)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left edge.ne')
  by_contra no; simp [h,no,show reach (fun a b => 0 < w a b) v v from .refl] at eq

private theorem tally {V : Type*} [Fintype V] [DecidableEq V] (e : V → V → Prop)
    (s t : V) (walk : reach e s t) : ∃ w : V → V → ℤ,(∀ i j, 0 ≤ w i j) ∧
    (∀ i j, 0 < w i j → e i j) ∧ ∀ i,(∑ j, w i j) - (∑ j, w j i)=
      (if i = s then 1 else 0) - (if i = t then 1 else 0) := by
  induction walk with
  | refl => exact ⟨fun _ _ => 0,by simp,by simp,by simp⟩
  | @tail u v _ edge ih =>
    obtain ⟨w,pos,supp,bal⟩ := ih
    let x := fun i j => w i j+if i=u ∧ j=v then 1 else 0
    refine ⟨x,fun i j => by dsimp [x]; split_ifs <;> linarith only [pos i j],?_,?_⟩
    · intro i j h; dsimp [x] at h; split_ifs at h with eq
      · exact eq.1 ▸ eq.2 ▸ edge
      · exact supp i j (by omega)
    · intro i; have a : (∑ j : V,if i=u ∧ j=v then (1:ℤ) else 0)=if i=u then 1 else 0 := by
        by_cases h : i=u <;> simp [h]
      have b : (∑ j : V,if j=u ∧ i=v then (1:ℤ) else 0)=if i=v then 1 else 0 := by
        by_cases h : i=v <;> simp [h]
      dsimp [x]; rw [Finset.sum_add_distrib,Finset.sum_add_distrib,a,b]; linarith only [bal i]

private theorem obstruction {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a : I) (b : J) (s : ℕ) (free : Set (I × J)) :
    let ok := fun (p : I → J → ℤ) => (∀ i j,0≤p i j) ∧
      (Finset.univ.filter fun c : I × J => 0 < p c.1 c.2).card≤s
    let step := fun (A B : Finset (I × J)) (x y : I ⊕ J) => match x,y with
      | .inl i,.inr j => (i,j)∈A | .inr j,.inl i => (i,j)∈B | _,_ => False
    (∃ p q,ok p ∧ ok q ∧ q a b < p a b ∧ (∀ i,(∑ j,p i j)=∑ j,q i j) ∧
      (∀ j,(∑ i,p i j)=∑ i,q i j) ∧ ∀ i j,(i,j)∉free → p i j=q i j) ↔
    ∃ A B : Finset (I × J),Disjoint A B ∧ A.card≤s ∧ B.card≤s ∧
      (∀ c∈A∪B,c∈free) ∧ (a,b)∈A ∧ Relation.ReflTransGen (step A B) (.inr b) (.inl a) := by
  classical
  constructor
  · rintro ⟨p,q,pp,pq,ab,row,col,lock⟩
    let d := fun i j => p i j-q i j
    let A := Finset.univ.filter (fun c : I × J => 0 < d c.1 c.2)
    let B := Finset.univ.filter (fun c : I × J => d c.1 c.2 < 0)
    let W : I ⊕ J → I ⊕ J → ℤ := fun u v => match u,v with
      | .inl i,.inr j => max (d i j) 0 | .inr j,.inl i => max (-d i j) 0 | _,_ => 0
    have Wp (i j) : 0≤W i j := by cases i <;> cases j <;> simp [W]
    have id (z : ℤ) : max z 0-max (-z) 0=z := by omega
    have bal (u) : (∑ v,W u v)=∑ v,W v u := by
      cases u with
      | inl i =>
        simp only [Fintype.sum_sum_type,W,Finset.sum_const_zero,zero_add]
        rw [← sub_eq_zero,← Finset.sum_sub_distrib]
        simp only [id,d,Finset.sum_sub_distrib,row i,sub_self]
      | inr j =>
        simp only [Fintype.sum_sum_type,W,Finset.sum_const_zero,add_zero]; symm
        rw [← sub_eq_zero,← Finset.sum_sub_distrib]
        simp only [id,d,Finset.sum_sub_distrib,col j,sub_self]
    have ij : 0 < W (.inl a) (.inr b) := by change 0 < max (p a b-q a b) 0; omega
    have ret := back W Wp bal (.inl a) (.inr b) ij
    have leA : A ⊆ Finset.univ.filter fun c : I × J => 0 < p c.1 c.2 := by
      intro c m; have h := (Finset.mem_filter.mp m).2; dsimp [d] at h
      simp [lt_of_le_of_lt (pq.1 _ _) (sub_pos.mp h)]
    have leB : B ⊆ Finset.univ.filter fun c : I × J => 0 < q c.1 c.2 := by
      intro c m; have h := (Finset.mem_filter.mp m).2; dsimp [d] at h
      simp [lt_of_le_of_lt (pp.1 _ _) (sub_neg.mp h)]
    refine ⟨A,B,?_,(Finset.card_le_card leA).trans pp.2,
      (Finset.card_le_card leB).trans pq.2,?_,by simp [A,d,ab],?_⟩
    · rw [Finset.disjoint_left]; intro c ha hb; have := (Finset.mem_filter.mp ha).2
      exact (lt_asymm this ((Finset.mem_filter.mp hb).2))
    · intro c h; by_contra no; have eq := lock c.1 c.2 no
      simp [A,B,d,eq] at h
    · refine Relation.ReflTransGen.mono (r:=fun i j => 0 < W i j) (p:=link A B) ?_ _ _ ret
      intro i j e; cases i <;> cases j
      · exact (lt_irrefl (0:ℤ) e).elim
      · simpa [W,A,link] using e
      · simpa [W,B,link] using e
      · exact (lt_irrefl (0:ℤ) e).elim
  · rintro ⟨A,B,dis,sa,sb,allow,mem,ret⟩; change reach (link A B) (.inr b) (.inl a) at ret
    obtain ⟨w,nn,use,bal⟩ := tally _ _ _ ret
    let P := fun i j => w (.inl i) (.inr j)+(if i=a ∧ j=b then 1 else 0)
    let Q := fun i j => w (.inr j) (.inl i)
    have sp (i j) (h : 0 < P i j) : (i,j)∈A := by
      dsimp [P] at h; split_ifs at h with e
      · exact e.1 ▸ e.2 ▸ mem
      · exact use (.inl i) (.inr j) (by omega)
    have sq (i j) (h : 0 < Q i j) : (i,j)∈B := use _ _ h
    have pos (i j) : 0≤P i j := by dsimp [P]; split_ifs <;> linarith only [nn (.inl i) (.inr j)]
    have sizes {D : Finset (I × J)} {F : I → J → ℤ} (h : ∀ i j,0 < F i j → (i,j)∈D) :
        (Finset.univ.filter fun c : I × J => 0 < F c.1 c.2).card≤D.card :=
      Finset.card_le_card fun c hc => h c.1 c.2 (Finset.mem_filter.mp hc).2
    have zz (u v : I ⊕ J) (h : ¬link A B u v) : w u v=0 := by
      have n := nn u v; by_contra ne; exact h (use _ _ (lt_of_le_of_ne n (Ne.symm ne)))
    have ll (i k : I) := zz (.inl i) (.inl k) id; have rr (j k : J) := zz (.inr j) (.inr k) id
    refine ⟨P,Q,⟨pos,(sizes sp).trans sa⟩,⟨fun i j => nn _ _,(sizes sq).trans sb⟩,?_,?_,?_,?_⟩
    · have no := Finset.disjoint_left.mp dis mem; have z := zz (.inr b) (.inl a) no
      dsimp [P,Q]; simp [z,nn (.inl a) (.inr b)]
    · intro i; have h := bal (.inl i)
      simp only [Fintype.sum_sum_type,ll,Finset.sum_const_zero,zero_add,
        Sum.inl.injEq,reduceCtorEq,ite_false] at h
      dsimp [P,Q]; rw [Finset.sum_add_distrib]; by_cases e : i=a <;> simp [e] at h ⊢ <;> omega
    · intro j; have h := bal (.inr j)
      simp only [Fintype.sum_sum_type,rr,Finset.sum_const_zero,add_zero,
        Sum.inr.injEq,reduceCtorEq,ite_false] at h
      dsimp [P,Q]; rw [Finset.sum_add_distrib]; by_cases e : j=b <;> simp [e] at h ⊢ <;> omega
    · intro i j h; have u : ¬0 < P i j := fun v => h (allow _ (Finset.mem_union_left _ (sp _ _ v)))
      have v : ¬0 < Q i j := fun v => h (allow _ (Finset.mem_union_right _ (sq _ _ v)))
      exact le_antisymm ((le_of_not_gt u).trans (nn _ _)) ((le_of_not_gt v).trans (pos _ _))

/-- **Sparse marginal tables hide a marked cell exactly along an affordable alternating return.**
Two finite, labeled axes carry nonnegative integer contingency counts. Row totals and column
totals are trusted. The two explanations must each use at most $s$ nonzero cells; individual
cell readings are available except on a specified family of cells where disagreement is allowed.
A pair of such tables with a strictly higher marked entry in the first exists exactly when
one can select disjoint forward and backward sets of allowed cells, each of size at most $s$,
including the marked entry forward, so that its column can return to its row by alternating
backward and forward selected cells. Repeated visits are permitted: the budget counts distinct
cells, not flow units or path length. With hidden faults, one common reported table
can hide an increase exactly when the forward and backward cells fit inside the original
free cells and the union of two permitted fault masks, one for each explanation.
The witness gives genuine integer populations with the
same marginals, without assuming either set of margins in advance.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §23.3.1, Remark 23.2(1), p. 451, for support-based confusability.
Proved here: a marked-cell obstruction under simultaneous marginal, sparsity and audit constraints.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sparse_transport_cell_audit_distance {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (a : I) (b : J) (s : ℕ) (free : Set (I × J)) :
    let ok := fun (p : I → J → ℤ) => (∀ i j,0≤p i j) ∧
      (Finset.univ.filter fun c : I × J => 0 < p c.1 c.2).card≤s
    let step := fun (A B : Finset (I × J)) (x y : I ⊕ J) => match x,y with
      | .inl i,.inr j => (i,j)∈A | .inr j,.inl i => (i,j)∈B | _,_ => False
    let route := fun (U : Set (I × J)) => ∃ A B : Finset (I × J),Disjoint A B ∧
      A.card≤s ∧ B.card≤s ∧ (∀ c∈A∪B,c∈U) ∧ (a,b)∈A ∧
      Relation.ReflTransGen (step A B) (.inr b) (.inl a)
    let marg := fun (p q : I → J → ℤ) => (∀ i,(∑ j,p i j)=∑ j,q i j) ∧
      ∀ j,(∑ i,p i j)=∑ i,q i j
    ((∃ p q,ok p ∧ ok q ∧ q a b < p a b ∧ (∀ i,(∑ j,p i j)=∑ j,q i j) ∧
      (∀ j,(∑ i,p i j)=∑ i,q i j) ∧ ∀ i j,(i,j)∉free → p i j=q i j) ↔ route free) ∧
    (∀ allow : Set (I × J) → Prop,
      (∃ p q,ok p ∧ ok q ∧ q a b < p a b ∧ marg p q ∧ ∃ H : I → J → ℤ,∃ F G,
        allow F ∧ allow G ∧ (∀ i j,(i,j)∉free∪F → H i j=p i j) ∧
        (∀ i j,(i,j)∉free∪G → H i j=q i j)) ↔ ∃ F G,allow F ∧ allow G ∧ route (free∪F∪G)) := by
  classical
  refine ⟨obstruction a b s free,?_⟩; intro allow; constructor
  · rintro ⟨p,q,pp,pq,ab,⟨row,col⟩,H,F,G,hf,hg,l,r⟩
    refine ⟨F,G,hf,hg,(obstruction a b s (free∪F∪G)).mp ⟨p,q,pp,pq,ab,row,col,?_⟩⟩
    intro i j ne
    have a' : (i,j)∉free∪F := fun e => ne (Or.inl e)
    have b' : (i,j)∉free∪G := by
      rintro (u|v)
      · exact ne (Or.inl (Or.inl u))
      · exact ne (Or.inr v)
    exact (l i j a').symm.trans (r i j b')
  · rintro ⟨F,G,hf,hg,cert⟩
    obtain ⟨p,q,pp,pq,ab,row,col,eq⟩ := (obstruction a b s (free∪F∪G)).mpr cert
    let H := fun i j => if (i,j)∈free∪F then q i j else p i j
    refine ⟨p,q,pp,pq,ab,⟨row,col⟩,H,F,G,hf,hg,?_,?_⟩
    · intro i j h; change (if (i,j)∈free∪F then q i j else p i j)=p i j; rw [ite_eq_right h]
    intro i j h; dsimp [H]; split_ifs with m; · rfl
    exact eq i j (fun e => e.elim m (fun g => h (Or.inr g)))

end InformationTheory
