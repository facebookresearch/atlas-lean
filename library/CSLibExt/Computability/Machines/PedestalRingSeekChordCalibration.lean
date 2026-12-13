/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # An unknown common setup fee in sparse ring-seek measurements -/

@[expose] public section
namespace SeekChord
open Finset

/-- **A neighboring seek can travel around the ring instead of using its one link.**
The finite list of named link tolls supplies two route prices: the link itself
and the sum of the other links. For strictly positive link tolls this is the
fee-free distance; otherwise it is the raw two-route minimum. The common
setup charge is added only after the cheaper route has been chosen.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape cells. The cyclic metric meter is local. Defined here. -/
def neighbor {I : Type*} [Fintype I] (d : I → ℚ) (i : I) := min (d i) ((∑ j,d j)-d i)

/-- **A chord reading compares the two complementary portions of a cyclic seek.**
The indicated finite set contains the links on one route between the measured
terminals. Its complement in the finite link set is the other route. The same
rational fee is paid in either direction, once per seek.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give
addressed positions. The two-route bill is local. Defined here. -/
def chord {I : Type*} [Fintype I] [DecidableEq I] (h : ℚ) (d : I → ℚ) (S : Finset I) :=
  h + min (∑ i ∈ S,d i) (∑ i ∈ univ \ S,d i)

private theorem sides {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℚ) (pos : ∀ i, 0 ≤ d i)
    (S : Finset I) : chord 0 d S = chord 0 (neighbor d) S := by
  let T:=∑ i,d i
  by_cases balanced : ∀ i,d i≤T-d i
  · have eq : neighbor d=d := by funext i; exact min_eq_left (balanced i)
    rw [eq]
  push Not at balanced; obtain ⟨j,large⟩:=balanced
  have rest : ∑ i ∈ univ.erase j,d i=T-d j := by
    have h:=sum_erase_add univ d (mem_univ j); dsimp only [T]; linarith
  have e j' (ne : j'≠j) : neighbor d j'=d j' := by
    have sub : j' ∈ univ.erase j := mem_erase.mpr ⟨ne,mem_univ _⟩
    have b:=single_le_sum (f:=d) (fun i _ => pos i) sub; rw [rest] at b
    exact min_eq_left (by change d j'≤T-d j'; linarith)
  have atJ : neighbor d j=T-d j := min_eq_right large.le
  have nn i : 0 ≤ neighbor d i := by
    by_cases eq : i=j
    · subst i; rw [atJ,←rest]; exact sum_nonneg (fun a _ => pos a)
    · rw [e i eq]; exact pos i
  have half (A B : Finset I) (outside : j ∉ A) (inside : j ∈ B) :
      min (∑ i ∈ A,d i) (∑ i ∈ B,d i) = min (∑ i ∈ A,neighbor d i) (∑ i ∈ B,neighbor d i) := by
    have same : (∑ i ∈ A,neighbor d i)=∑ i ∈ A,d i :=
      sum_congr rfl (fun i im => e i (fun eq => outside (eq ▸ im)))
    have sub : A⊆univ.erase j := by
      intro i m; exact mem_erase.mpr ⟨fun eq => outside (eq ▸ m),mem_univ _⟩
    have low:=sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i); rw [rest] at low
    have orig:=single_le_sum (f:=d) (fun i _ => pos i) inside
    have cut:=single_le_sum (f:=neighbor d) (fun i _ => nn i) inside; rw [atJ] at cut
    rw [same,min_eq_left (low.trans (large.le.trans orig)),min_eq_left (low.trans cut)]
  simp only [chord,zero_add]; by_cases jm : j ∈ S
  · rw [min_comm (∑ i ∈ S,d i),min_comm (∑ i ∈ S,neighbor d i)]; apply half _ _ (by simp [jm]) jm
  · exact half _ _ jm (by simp [jm])

/-- **One interior chord fixes the uncalibrated fee in the complete neighboring panel.**
On a finite ring every physical link has a strictly positive rational toll and
every seek pays the same nonnegative setup fee. All neighboring bills are
known. Choose a chord with at least two links on *each* side. Its single bill
and the neighbor sums on its two sides determine the fee, even if one physical
link is dearer than travelling all the way around it. Conversely the computed
fee fits these observations precisely when it is nonnegative, all centered
neighbor bills are positive, and none exceeds the sum of the others. Those
centered bills are themselves an actual realizing choice of physical links.
With no chord the same three inequalities alone test any proposed fee.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives tape
locations. The sparse calibration and its converse are local. Proved here. -/
theorem calibrate {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (left : 2 ≤ S.card) (right : 2 ≤ (univ \ S).card) (b : I → ℚ) (c : ℚ) :
    let U:=univ \ S
    let f:=min (((∑ i ∈ S,b i)-c)/(S.card-1:ℚ)) (((∑ i ∈ U,b i)-c)/(U.card-1:ℚ))
    let legal:=fun h : ℚ => 0≤h ∧ (∀ i,0<b i-h) ∧ ∀ i,2*(b i-h)≤∑ j,(b j-h)
    let fits:=fun (h : ℚ) (d : I → ℚ) => 0≤h ∧ (∀ i,0<d i) ∧ ∀ i,h+neighbor d i=b i
    (∀ h,(∃ d, fits h d) ↔ legal h) ∧
      ∀ h,(∃ d, fits h d ∧ chord h d S=c) ↔ h=f ∧ legal h := by
  intro U f legal fits
  have big : 2≤Fintype.card I := left.trans (card_le_univ _)
  have test (d : I → ℚ) (pos : ∀ i,0<d i) i :
      0<neighbor d i ∧ 2*neighbor d i≤∑ j,neighbor d j := by
    have sumRest (g : I → ℚ) : (∑ j ∈ univ.erase i,g j)=(∑ j,g j)-g i := by
      have h:=sum_erase_add univ g (mem_univ i); linarith
    have non : (univ.erase i).Nonempty := by
      apply card_pos.mp; rw [card_erase_of_mem (mem_univ i),card_univ]; omega
    have p:=sum_pos (fun j (_ : j ∈ univ.erase i) => pos j) non; rw [sumRest] at p
    have tr:=sides d (fun j => (pos j).le) {i}; simp only [chord,zero_add,sum_singleton] at tr
    have ce : univ \ ({i} : Finset I)=univ.erase i := by ext j; simp
    rw [ce,sumRest,sumRest] at tr; change neighbor d i=min _ _ at tr
    exact ⟨lt_min (pos i) p,by linarith [tr.le.trans (min_le_right _ _)]⟩
  have neighborFit h : (∃ d, fits h d) ↔ legal h := by
    constructor
    · rintro ⟨d,hp,pos,one⟩
      have eq : ∀ i,b i-h=neighbor d i := by intro i; linarith [one i]
      refine ⟨hp,fun i => eq i ▸ (test d pos i).1,?_⟩; intro i; simp_rw [eq]; exact (test d pos i).2
    · rintro ⟨hp,pos,bd⟩; refine ⟨fun i => b i-h,hp,pos,?_⟩; intro i
      have le:=bd i; dsimp [neighbor]; rw [min_eq_left (by linarith)]; ring
  refine ⟨neighborFit,?_⟩; intro h
  have centered (A : Finset I) : h+(∑ i ∈ A,(b i-h))=(∑ i ∈ A,b i)-(A.card-1:ℚ)*h := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]; ring
  have a : 0<(S.card-1:ℚ) := sub_pos.mpr (by exact_mod_cast (by omega : 1<S.card))
  have ru : 2≤U.card := right
  have u : 0<(U.card-1:ℚ) := sub_pos.mpr (by exact_mod_cast (by omega : 1<U.card))
  let value:=h+min (∑ i ∈ S,(b i-h)) (∑ i ∈ U,(b i-h))
  have key : value=c ↔ h=f := by
    dsimp [value,f]; rw [add_min,centered,centered];
    constructor
    · intro m
      have ls:=m ▸ min_le_left ((∑ i ∈ S,b i)-(S.card-1:ℚ)*h) ((∑ i ∈ U,b i)-(U.card-1:ℚ)*h)
      have rs:=m ▸ min_le_right ((∑ i ∈ S,b i)-(S.card-1:ℚ)*h) ((∑ i ∈ U,b i)-(U.card-1:ℚ)*h)
      have hl : h≤((∑ i ∈ S,b i)-c)/(S.card-1:ℚ) := (le_div_iff₀ a).mpr (by linarith)
      have hr : h≤((∑ i ∈ U,b i)-c)/(U.card-1:ℚ) := (le_div_iff₀ u).mpr (by linarith)
      rcases min_cases ((∑ i ∈ S,b i)-(S.card-1:ℚ)*h) ((∑ i ∈ U,b i)-(U.card-1:ℚ)*h)
        with ⟨e,_⟩|⟨e,_⟩
      · rw [e] at m; rw [←(eq_div_iff a.ne').mpr (by linarith : h*(S.card-1:ℚ)=(∑ i ∈ S,b i)-c)]
        exact (min_eq_left hr).symm
      · rw [e] at m; rw [←(eq_div_iff u.ne').mpr (by linarith : h*(U.card-1:ℚ)=(∑ i ∈ U,b i)-c)]
        exact (min_eq_right hl).symm
    · intro e; have hl : h≤((∑ i ∈ S,b i)-c)/(S.card-1:ℚ) := e ▸ min_le_left _ _
      have hr : h≤((∑ i ∈ U,b i)-c)/(U.card-1:ℚ) := e ▸ min_le_right _ _
      have l:=(le_div_iff₀ a).mp hl; have r:=(le_div_iff₀ u).mp hr
      rcases min_cases (((∑ i ∈ S,b i)-c)/(S.card-1:ℚ)) (((∑ i ∈ U,b i)-c)/(U.card-1:ℚ))
        with ⟨v,_⟩|⟨v,_⟩
      · rw [v] at e; have :=(eq_div_iff a.ne').mp e
        rw [min_eq_left (by linarith)]; linarith
      · rw [v] at e; have :=(eq_div_iff u.ne').mp e
        rw [min_eq_right (by linarith)]; linarith
  have fee d (fit : fits h d) : chord h d S=value := by
    have z:=sides d (fun i => (fit.2.1 i).le) S
    have eq : neighbor d=(fun i => b i-h) := by funext i; linarith [fit.2.2 i]
    rw [eq] at z; simp only [chord,zero_add] at z; exact congrArg (h+·) z
  constructor
  · rintro ⟨d,fit,m⟩; exact ⟨key.mp ((fee d fit).symm.trans m),(neighborFit h).mp ⟨d,fit⟩⟩
  · rintro ⟨e,good⟩; obtain ⟨d,fit⟩:=(neighborFit h).mpr good
    exact ⟨d,fit,(fee d fit).trans (key.mpr e)⟩

/-- **The only invisible physical change is lengthening a half-circumference link.**
Start with any positive rational link table on a finite named ring for which no
link exceeds the sum of the other links. Another positive physical table has
the same adjacent distances exactly when it is the given table, or it agrees
away from one link already equal to the whole complementary cost and makes
that link at least as expensive. Every such change leaves *all* chord readings
unchanged at any fixed setup fee, not just the one used for calibration.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed cells. The complete physical link fiber is local. Proved here. -/
theorem physical {I : Type*} [Fintype I] [DecidableEq I] (e d : I → ℚ)
    (pos : ∀ i, 0 < e i ∧ 0 < d i) (normal : ∀ i, 2 * e i ≤ ∑ j, e j) :
    (neighbor d=e ↔ d=e ∨ ∃ j, (∑ i ∈ univ.erase j,e i)=e j ∧ e j≤d j ∧ ∀ i, i≠j → d i=e i) ∧
      (neighbor d=e → ∀ h S, chord h d S=chord h e S) := by
  have rest (a : I → ℚ) j : (∑ i ∈ univ.erase j,a i)=(∑ i,a i)-a j := by
    have m:=sum_erase_add univ a (mem_univ j); linarith
  have own : neighbor e=e := by
    funext i; exact min_eq_left (by have :=normal i; linarith)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro same; by_cases eq : d=e; · exact Or.inl eq
    obtain ⟨j,neq⟩:=Function.ne_iff.mp eq
    have atJ:=congrFun same j
    have large : (∑ i,d i)-d j<d j := by
      by_contra! small; rw [neighbor,min_eq_left small] at atJ; exact neq atJ
    rw [neighbor,min_eq_right large.le] at atJ
    have unchanged i (ne : i≠j) : d i=e i := by
      have low:=single_le_sum (f:=d) (fun a _ => (pos a).2.le) (mem_erase.mpr ⟨ne,mem_univ i⟩)
      rw [rest] at low; have ok : d i≤(∑ k,d k)-d i := by linarith
      simpa only [neighbor,min_eq_left ok] using congrFun same i
    refine Or.inr ⟨j,?_,by linarith,unchanged⟩
    calc _ = ∑ i ∈ univ.erase j,d i :=
               sum_congr rfl (fun i m => (unchanged i (mem_erase.mp m).1).symm)
         _ = e j := (rest d j).trans atJ
  · rintro (rfl|⟨j,half,up,unchanged⟩); · exact own
    have tail : (∑ i ∈ univ.erase j,d i)=e j := by
      rw [←half]; exact sum_congr rfl (fun i m => unchanged i (mem_erase.mp m).1)
    rw [rest] at tail
    funext i; by_cases eq : i=j
    · subst i; rw [neighbor,tail,min_eq_right up]
    · have bound:=normal i; have all:=rest e j; rw [half] at all
      have l : d i≤(∑ k,d k)-d i := by rw [unchanged i eq]; linarith
      exact (min_eq_left l).trans (unchanged i eq)
  · intro eq h S; have k:=sides d (fun i => (pos i).2.le) S
    rw [eq] at k; simp only [chord,zero_add] at k; exact congrArg (h+·) k

end SeekChord
