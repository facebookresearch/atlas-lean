/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # Fault tolerance of a two-depot tape ruler -/

@[expose] public section
namespace DepotFit
open Finset

/-- **Both depot bills include the same unknown additive time correction.**
Use signed positions relative to the midpoint and an oriented positive half-gap.
Each named landmark supplies two quadratic bills, kept together as one row.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape addresses. The paired readout is local. Defined here. -/
def bill (a b x : ℚ) := ((x-a)^2+b,(x+a)^2+b)

/-- **Every rival ruler loses all rows outside one squared radius, and the loss is sharp.**
Neither the positive spacing, the additive pedestal nor the finitely many centered landmarks are
known. Consider rivals with positive spacing that change the spacing or pedestal. For any
possible reference radius there is a different ruler matching exactly the landmarks on that
shell. Thus a common table within $e$ corrupt paired rows of both fits exists exactly when
discarding at most $2e$ landmarks can leave just one squared radius. Signed positions within a
retained shell need not agree with each other.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed head positions. The calibration distance is local. Proved here. -/
theorem shells {I : Type*} [Fintype I] (a b : ℚ) (pos : 0 < a) (x : I → ℚ) :
    let row := fun i => bill a b (x i)
    let other := fun A B => 0<A ∧ (A≠a ∨ B≠b)
    (∀ A B,other A B → ∀ y : I → ℚ,∃ r : ℚ,∀ i,row i=bill A B (y i) → (x i)^2=r) ∧
      (∀ r : ℚ,∃ A B,other A B ∧ ∃ y : I → ℚ,∀ i,row i=bill A B (y i) ↔ (x i)^2=r) ∧
      ∀ e : Nat,(∃ A B,other A B ∧ ∃ y : I → ℚ,∃ z : I → ℚ × ℚ,
        (univ.filter (fun i => row i≠z i)).card≤e ∧
        (univ.filter (fun i => bill A B (y i)≠z i)).card≤e) ↔
        ∃ r : ℚ,(univ.filter (fun i => (x i)^2≠r)).card≤2*e := by
  classical
  intro row other
  have gate A B (fit : other A B) (y : I → ℚ) : ∃ r : ℚ,∀ i,row i=bill A B (y i) → (x i)^2=r := by
    by_cases eq : a=A
    · subst A; refine ⟨0,?_⟩; intro i hit; obtain ⟨l,h⟩ := Prod.mk.inj hit
      have p : 4*a*(x i-y i)=0 := by nlinarith only [l,h]
      have xy := (mul_eq_zero.mp p).resolve_left (by positivity : 4*a≠0)
      have same : x i=y i := by linarith
      rw [same] at l; have bb : b=B := by linarith
      exact False.elim (fit.2.elim (fun z => z rfl) (fun z => z bb.symm))
    · let k := a/A; have ap := fit.1; have kpos : 0<k := div_pos pos ap
      have neq : k≠1 := by intro one; apply eq; exact (div_eq_one_iff_eq ap.ne').1 one
      have nz : 1-k^2≠0 := by
        intro zero; have z : (1-k)*(1+k)=0 := by nlinarith
        rcases mul_eq_zero.mp z with u|u
        · exact neq (by linarith)
        · linarith
      refine ⟨(A^2+B-a^2-b)/(1-k^2),?_⟩; intro i hit; obtain ⟨l,h⟩ := Prod.mk.inj hit
      have xy : y i=k*x i := by
        dsimp [k]; rw [div_mul_eq_mul_div]; apply (eq_div_iff ap.ne').2; nlinarith
      rw [xy] at l h; apply (eq_div_iff nz).2; nlinarith only [l,h]
  have rival r : ∃ A B,other A B ∧ ∃ y : I → ℚ,∀ i,row i=bill A B (y i) ↔ (x i)^2=r := by
    refine ⟨2*a,b+a^2-(2*a)^2+3*r/4,⟨by positivity,Or.inl (by linarith)⟩,fun i => x i/2,?_⟩
    intro i; change (_,_) = (_,_) ↔ _; rw [Prod.mk.injEq]; constructor
    · rintro ⟨h,_⟩; nlinarith only [h]
    · intro h; constructor <;> nlinarith only [h]
  refine ⟨gate,rival,?_⟩; intro e; constructor
  · rintro ⟨A,B,fit,y,z,left,right⟩; obtain ⟨r,keep⟩ := gate A B fit y; refine ⟨r,?_⟩
    calc
      _ ≤ ((univ.filter (fun i => row i≠z i)) ∪
          (univ.filter (fun i => bill A B (y i)≠z i))).card := by
        apply card_le_card; intro i im; simp only [mem_filter,mem_univ,true_and,mem_union] at *
        by_contra! no; exact im (keep _ (no.1.trans no.2.symm))
      _ ≤ _ := (card_union_le ..).trans (by omega)
  · rintro ⟨r,low⟩; obtain ⟨A,B,fit,y,keep⟩ := rival r
    let D := univ.filter (fun i => (x i)^2≠r); have bound : D.card≤2*e := low
    obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (min_le_left D.card e)
    let z := fun i => if i∈U then bill A B (y i) else row i
    refine ⟨A,B,fit,y,z,?_,?_⟩
    · apply le_trans (card_le_card (t:=U) ?_) (by omega); intro i im
      by_contra no; exact (mem_filter.mp im).2 (by simp [z,no])
    · apply le_trans (card_le_card (t:=D \ U) ?_) (by rw [card_sdiff_of_subset sub,sz]; omega)
      intro i im; have ne := (mem_filter.mp im).2
      by_cases um : i∈U; · exact False.elim (ne (by simp [z,um]))
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,um⟩
      intro eq; exact ne (by simp [z,um,(keep i).2 eq])

/-- **Connected partial observations tie all depot gaps to one scale.**
Take nonempty sets of depot pairs and noncentral targets. The pairs have positive, possibly
different, spacings. Each target is inspected by at least one pair. Suppose the overlap graph
is connected: a path of shared targets joins any two pairs. A competing fit rescales every
target by one common factor and every oriented half-gap by its reciprocal. Unless that factor
is one, every depot pair must have the same spacing and all
targets the same absolute offset. In that exceptional case exactly one scalar mean-bill equation
remains. This also describes the ambiguity when the pedestal is fixed by another component.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape positions. The partial-network calibration is local. Proved here. -/
theorem network {I J : Type*} (E : I → J → Prop) (s₀ : I) (i₀ : J) (covered : ∀ i, ∃ s, E s i)
    (conn : ∀ s, Relation.EqvGen (fun u v => ∃ i, E u i ∧ E v i) s₀ s)
    (a A : I → ℚ) (x y : J → ℚ) (b B : ℚ) (pos : ∀ s, 0 < a s ∧ 0 < A s) (off : ∀ i, x i ≠ 0) :
    (∀ s i,E s i → bill (a s) b (x i)=bill (A s) B (y i)) ↔ ∃ k : ℚ,0<k ∧
      (∀ s,a s=k*A s) ∧ (∀ i,y i=k*x i) ∧ ((k=1 ∧ b=B) ∨
        (∀ s,a s=a s₀) ∧ (∀ i,(x i)^2=(x i₀)^2) ∧
          (a s₀)^2+(x i₀)^2+b=(A s₀)^2+(y i₀)^2+B) := by
  have propagate (f : I → ℚ) (edge : ∀ s u i,E s i → E u i → f s=f u) s : f s₀=f s := by
    have along {u v} (path : Relation.EqvGen (fun u v => ∃ i,E u i ∧ E v i) u v) : f u=f v := by
      induction path with
      | rel s u en => obtain ⟨i,l,r⟩ := en; exact edge s u i l r
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact along (conn s)
  constructor
  · intro same
    have prod s i (en : E s i) : a s*x i=A s*y i := by
      obtain ⟨l,r⟩ := Prod.mk.inj (same s i en); nlinarith only [l,r]
    have avg s i (en : E s i) : (a s)^2+(x i)^2+b=(A s)^2+(y i)^2+B := by
      obtain ⟨l,r⟩ := Prod.mk.inj (same s i en); nlinarith only [l,r]
    let k := a s₀/A s₀; have kp : 0<k := div_pos (pos _).1 (pos _).2
    have rate s : a s=k*A s := by
      symm; apply (eq_div_iff (pos s).2.ne').1
      apply propagate (fun u => a u/A u) _ s
      intro u v i l r; apply (div_eq_div_iff (pos u).2.ne' (pos v).2.ne').2
      apply mul_right_cancel₀ (off i)
      linear_combination A v*(prod _ _ l)-A u*(prod _ _ r)
    have xy i : y i=k*x i := by
      obtain ⟨s,en⟩ := covered i; have p:=prod _ _ en; rw [rate s] at p
      apply mul_left_cancel₀ (pos s).2.ne'; linarith only [p]
    refine ⟨k,kp,rate,xy,?_⟩; obtain ⟨s,en⟩ := covered i₀
    by_cases unit : k=1
    · left; refine ⟨unit,?_⟩; have e:=avg _ _ en
      rw [rate,xy,unit,one_mul,one_mul] at e; linarith
    · right; have nz : k^2-1≠0 := by
        intro z; have eq : (k-1)*(k+1)=0 := by nlinarith
        rcases mul_eq_zero.mp eq with e|e
        · exact unit (by linarith)
        · linarith
      have edge u v i (l : E u i) (r : E v i) : A u=A v := by
        have e:=avg _ _ l; have f:=avg _ _ r; rw [rate u] at e; rw [rate v] at f
        have z : (k^2-1)*((A u)^2-(A v)^2)=0 := by nlinarith only [e,f]
        have sq := (mul_eq_zero.mp z).resolve_left nz
        nlinarith only [sq,(pos u).2,(pos v).2,sq_nonneg (A u-A v)]
      have constant u := (propagate A edge u).symm
      have ca u : a u=a s₀ := by rw [rate u,rate s₀,constant u]
      have ref:=avg _ _ en; rw [ca s,constant s] at ref; refine ⟨ca,?_,ref⟩
      intro i; obtain ⟨u,ee⟩ := covered i; have now:=avg _ _ ee
      rw [ca u,constant u,xy] at now; rw [xy] at ref
      have z : (k^2-1)*((x i)^2-(x i₀)^2)=0 := by nlinarith only [now,ref]
      have sq := (mul_eq_zero.mp z).resolve_left nz; linarith
  · rintro ⟨k,kp,rate,xy,u|⟨ca,cx,ref⟩⟩ s i _
    · obtain ⟨rfl,rfl⟩ := u; simp [rate,xy]
    · have ac : A s=A s₀ := mul_left_cancel₀ kp.ne' (by rw [←rate,←rate,ca])
      have cy : (y i)^2=(y i₀)^2 := by rw [xy i,xy i₀,mul_pow,mul_pow,cx i]
      have now : (a s)^2+(x i)^2+b=(A s)^2+(y i)^2+B := by rw [ca s,cx i,ac,cy]; exact ref
      have pr : a s*x i=A s*y i := by rw [rate,xy]; ring
      apply Prod.ext <;> dsimp [bill] <;> nlinarith only [now,pr]

end DepotFit
