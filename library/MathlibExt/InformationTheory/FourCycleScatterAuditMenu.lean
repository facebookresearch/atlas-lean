/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def powerSum {I : Type*} [Fintype I] (x : I → ℝ) := ∑ i,(x i)^2
private noncomputable def singleBill {I : Type*} [Fintype I] (x : I → ℝ) (i : I) :=
  powerSum x-((Fintype.card I:ℝ)/(Fintype.card I-1))*(x i)^2
private noncomputable def doubleBill {I : Type*} [Fintype I] (x : I → ℝ) (i j : I) :=
  powerSum x-(x i)^2-(x j)^2-(x i+x j)^2/(Fintype.card I-2)

private theorem bills {I : Type*} [Fintype I] (n : 4 ≤ Fintype.card I) (x y : I → ℝ)
    (E : I → I → Prop) :
    ((∀ i,singleBill x i=singleBill y i) ∧ (∀ i j,E i j → doubleBill x i j=doubleBill y i j)) ↔
    (∀ i,(x i)^2=(y i)^2) ∧ (∀ i j,E i j → x i*x j=y i*y j) := by
  let N : ℝ := Fintype.card I; have hn : (4:ℝ)≤N := by dsimp [N]; exact_mod_cast n
  have nz : N-2≠0 := by linarith
  let c := N/(N-1); have pc : 0<c := div_pos (by linarith) (by linarith)
  have gt : c<N := (div_lt_iff₀ (by linarith : 0<N-1)).mpr (by nlinarith [sq_nonneg (N-4)])
  constructor
  · rintro ⟨h,e⟩
    have one (i) : powerSum x-c*(x i)^2=powerSum y-c*(y i)^2 := h i
    have tot : (∑ i : I,(powerSum x-c*(x i)^2))=∑ i : I,(powerSum y-c*(y i)^2) :=
      Finset.sum_congr rfl fun i _ => one i
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum] at tot
    change N*powerSum x-c*powerSum x=N*powerSum y-c*powerSum y at tot
    have en : powerSum x=powerSum y := sub_eq_zero.mp ((mul_eq_zero.mp (show
        (N-c)*(powerSum x-powerSum y)=0 by linear_combination tot)).resolve_left
           (sub_pos.mpr gt).ne')
    have sq (i) : (x i)^2=(y i)^2 := by
      apply mul_left_cancel₀ pc.ne'; linarith only [one i,en]
    refine ⟨sq,?_⟩; intro i j ed; have u := e i j ed; dsimp only [doubleBill] at u
    rw [en,sq i,sq j,sub_right_inj,div_left_inj₀ nz] at u
    linear_combination (u-sq i-sq j)/2
  · rintro ⟨sq,prod⟩; have en : powerSum x=powerSum y := Finset.sum_congr rfl fun i _ => sq i
    refine ⟨fun i => by dsimp [singleBill]; rw [en,sq i],?_⟩
    intro i j ed; dsimp [doubleBill]
    have ep : (x i+x j)^2=(y i+y j)^2 := by linear_combination sq i+2*prod i j ed+sq j
    rw [en,ep,sq i,sq j]

private theorem two_sites {I : Type*} [Fintype I] (x : I → ℝ) (zx : ∑ i, x i = 0)
    (nz : ∃ i, x i ≠ 0) : ∃ a b, a ≠ b ∧ x a ≠ 0 ∧ x b ≠ 0 := by
  classical
  obtain ⟨a,ha⟩ := nz; by_contra! no
  have eq : (∑ i,x i)=x a := Finset.sum_eq_single a
    (fun j _ ne => by simpa [ne.symm,ha] using no a j) (by simp)
  exact ha (eq.symm.trans zx)

private theorem obstruction {I : Type*} [Fintype I] (n : 4 ≤ Fintype.card I)
    (E : I → I → Prop) (sym : ∀ i j, E i j → E j i) :
    let N : ℝ := Fintype.card I
    let one := fun (x : I → ℝ) i => (∑ t,(x t)^2)-N/(N-1)*(x i)^2
    let two := fun (x : I → ℝ) i j => (∑ t,(x t)^2)-(x i)^2-(x j)^2-(x i+x j)^2/(N-2)
    (∀ x y : I → ℝ,(∑ i,x i)=0 → (∑ i,y i)=0 → (∀ i,one x i=one y i) →
      (∀ i j,E i j → two x i j=two y i j) → x=y ∨ x= -y) ↔
    ∀ a b c d : I,a≠b → c≠d → a≠c → a≠d → b≠c → b≠d →
      E a c ∨ E a d ∨ E b c ∨ E b d := by
  classical
  constructor
  · intro rec a b c d ab cd ac ad bc bd; by_contra! no
    let U := fun i : I => (if i=a then (1:ℝ) else 0)-(if i=b then 1 else 0)
    let V := fun i : I => (if i=c then (1:ℝ) else 0)-(if i=d then 1 else 0)
    have su : ∑ i,U i=0 := by dsimp [U]; rw [Finset.sum_sub_distrib]; simp
    have sv : ∑ i,V i=0 := by dsimp [V]; rw [Finset.sum_sub_distrib]; simp
    have dis (i j : I) (ai : U i≠0) (bj : V j≠0) : i≠j ∧ ¬E i j := by
      have mem {i a b : I} (h : (if i=a then (1:ℝ) else 0)-(if i=b then 1 else 0)≠0) :
          i=a ∨ i=b := by
        by_contra! hh; simp [hh.1,hh.2] at h
      rcases mem ai with rfl|rfl <;> rcases mem bj with rfl|rfl <;> tauto
    have uv (i) : U i*V i=0 := by
      by_contra h; exact (dis i i (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)).1 rfl
    have edges (i j) (h : E i j) : U i*V j=0 := by
      by_contra nz; exact (dis i j (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)).2 h
    have B := (bills n (U+V) (U-V) E).mpr ⟨fun i => by
      change (U i+V i)^2=(U i-V i)^2; linear_combination 4*uv i,fun i j e => by
      change (U i+V i)*(U j+V j)=(U i-V i)*(U j-V j)
      linear_combination 2*edges i j e+2*edges j i (sym i j e)⟩
    have h := rec (U+V) (U-V) (by simp [Pi.add_apply,Finset.sum_add_distrib,su,sv])
      (by simp [Pi.sub_apply,Finset.sum_sub_distrib,su,sv]) B.1 B.2
    rcases h with h|h
    · have e := congrFun h c; simp [U,V,cd,ac.symm,bc.symm] at e; linarith
    · have e := congrFun h a; simp [U,V,ab,ac,ad] at e; linarith
  · intro menu x y zx zy h1 h2; obtain ⟨sq,prod⟩ := (bills n x y E).mp ⟨h1,h2⟩
    by_contra! no
    have some (f g : I → ℝ) (h : f≠g) : ∃ i,f i≠g i := by by_contra! e; exact h (funext e)
    obtain ⟨i,hi⟩ := some x y no.1; obtain ⟨j,hj⟩ := some x (-y) no.2
    obtain ⟨a,b,ab,na,nb⟩ := two_sites (x-y) (by simp [Finset.sum_sub_distrib,zx,zy,Pi.sub_apply])
      ⟨i,sub_ne_zero.mpr hi⟩
    obtain ⟨c,d,cd,nc,nd⟩ := two_sites (x+y) (by simp [Finset.sum_add_distrib,zx,zy,Pi.add_apply])
      ⟨j,fun z => hj (by change x j= -y j; linarith only [show x j+y j=0 from z])⟩
    have missing (i j : I) (m : (x-y) i≠0) (p : (x+y) j≠0) : i≠j ∧ ¬E i j := by
      have mi : x i≠y i := sub_ne_zero.mp m
      have pj : x j≠ -y j := by intro h; apply p; change x j+y j=0; rw [h,neg_add_cancel]
      have a := (sq_eq_sq_iff_eq_or_eq_neg.mp (sq i)).resolve_left mi
      have b := (sq_eq_sq_iff_eq_or_eq_neg.mp (sq j)).resolve_right pj
      refine ⟨fun eq => mi (eq ▸ b),?_⟩
      intro ed; have e := prod i j ed; rw [a,b] at e
      rcases mul_eq_zero.mp (show y i*y j=0 by linarith only [e]) with z|z
      · exact mi (by rw [a,z,neg_zero])
      · exact pj (by rw [b,z,neg_zero])
    have ac := missing a c na nc; have ad := missing a d na nd
    have bc := missing b c nb nc; have bd := missing b d nb nd
    rcases menu a b c d ab cd ac.1 ad.1 bc.1 bd.1 with e|e|e|e <;> tauto

private noncomputable def scatterOf {I : Type*} (x : I → ℝ) (S : Finset I) :=
  (∑ i ∈ S,(x i)^2)-(∑ i ∈ S,x i)^2/S.card

private theorem omit_eq {I : Type*} [Fintype I] [DecidableEq I] (n : 4 ≤ Fintype.card I)
    (x : I → ℝ) (zx : ∑ i, x i = 0) (i : I) :
    scatterOf x (Finset.univ.erase i)=singleBill x i ∧ ∀ j : I,i≠j →
      scatterOf x ((Finset.univ.erase i).erase j)=doubleBill x i j := by
  let U := (Finset.univ : Finset I); let T := U.erase i
  have incl : i∈U := Finset.mem_univ i
  have c : T.card+1=Fintype.card I := by simpa [T,U] using Finset.card_erase_add_one incl
  have cnt : (T.card:ℝ)=(Fintype.card I:ℝ)-1 := by
    exact_mod_cast (show (T.card:ℤ)=(Fintype.card I:ℤ)-1 by omega)
  have sx : (∑ t∈T,x t) = -x i := by
    have e := Finset.sum_erase_add U x incl; change (∑ t∈T,x t)+x i=∑ t,x t at e; linarith
  have xx : (∑ t∈T,(x t)^2)=powerSum x-(x i)^2 := by
    have e := Finset.sum_erase_add U (fun t => (x t)^2) incl
    change (∑ t∈T,(x t)^2)+(x i)^2=powerSum x at e; linarith
  have hn : (4:ℝ)≤Fintype.card I := by exact_mod_cast n
  constructor
  · change (∑ t∈T,(x t)^2)-(∑ t∈T,x t)^2/T.card=_; rw [xx,sx,cnt]; dsimp [singleBill]
    field_simp [show (Fintype.card I:ℝ)-1≠0 by linarith]; ring
  · intro j ne; have hj : j∈T := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
    have cc := Finset.card_erase_add_one hj
    have sz : ((T.erase j).card:ℝ)=(Fintype.card I:ℝ)-2 := by
      exact_mod_cast (show ((T.erase j).card:ℤ)=(Fintype.card I:ℤ)-2 by omega)
    have e := Finset.sum_erase_add T x hj; have e' := Finset.sum_erase_add T (fun t => (x t)^2) hj
    rw [sx] at e; rw [xx] at e'
    have m : (∑ t∈T.erase j,x t)= -(x i+x j) := by linarith only [e]
    have q : (∑ t∈T.erase j,(x t)^2)=powerSum x-(x i)^2-(x j)^2 := by linarith only [e']
    change (∑ t∈T.erase j,(x t)^2)-(∑ t∈T.erase j,x t)^2/(T.erase j).card=_
    rw [m,q,sz,neg_sq]; rfl

/-- **Missing rectangles are exactly the obstructions to universal deletion-scatter recovery.**
On a common finite roster of at least four labels, real scores have sum zero. Read the total
squared scatter about the remaining mean after deleting each single label. Additionally read
that scatter after deleting each pair on a prescribed symmetric menu of distinct labels. No
full-roster scatter is supplied. Every centered score is then identified up to one overall sign
if and only if there are no two disjoint pairs of labels with all four cross-pair audits absent.
No within-pair observation is needed for this obstruction. For each failing menu the proof
constructs a witness on four labels, independently of the original score support.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §24.1, pp. 477–479, for squared error around a reconstruction level.
Proved here: the universal four-label obstruction for a partial deck of re-centered scatters.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem four_cycle_scatter_audit_menu {I : Type*} [Fintype I] [DecidableEq I]
    (n : 4 ≤ Fintype.card I) (E : I → I → Prop) (sym : ∀ i j, E i j → E j i) (ir : ∀ i, ¬E i i) :
    let S := fun (x : I → ℝ) (T : Finset I) => (∑ i∈T,(x i)^2)-(∑ i∈T,x i)^2/T.card
    let U := (Finset.univ : Finset I)
    (∀ x y : I → ℝ,(∑ i,x i)=0 → (∑ i,y i)=0 →
      (∀ i,S x (U.erase i)=S y (U.erase i)) →
      (∀ i j,E i j → S x ((U.erase i).erase j)=S y ((U.erase i).erase j)) → x=y ∨ x= -y) ↔
    ∀ a b c d : I,a≠b → c≠d → a≠c → a≠d → b≠c → b≠d → E a c ∨ E a d ∨ E b c ∨ E b d := by
  have old := obstruction n E sym
  dsimp only at old ⊢; rw [← old]; constructor
  · intro raw x y zx zy a b
    apply raw x y zx zy
    · intro i; exact (omit_eq n x zx i).1.trans ((a i).trans (omit_eq n y zy i).1.symm)
    · intro i j e; have ne : i≠j := fun h => ir j (h ▸ e)
      exact ((omit_eq n x zx i).2 j ne).trans ((b i j e).trans ((omit_eq n y zy i).2 j ne).symm)
  · intro cmp x y zx zy a b
    apply cmp x y zx zy
    · intro i; exact (omit_eq n x zx i).1.symm.trans ((a i).trans (omit_eq n y zy i).1)
    · intro i j e; have ne : i≠j := fun h => ir j (h ▸ e)
      exact ((omit_eq n x zx i).2 j ne).symm.trans ((b i j e).trans ((omit_eq n y zy i).2 j ne))

end InformationTheory
