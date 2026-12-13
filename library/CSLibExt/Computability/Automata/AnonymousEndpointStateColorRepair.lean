/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

/-! # Color ambiguities of unordered transition cameras -/

@[expose] public section
namespace StateDye
open Finset

/-- **An endpoint camera loses the order of its two verdict colors.**
A loop or two identically colored endpoints still gives a legitimate reading. The readings
$(a,b)$ and $(c,d)$ agree when they are equal up to order, which is Mathlib's `Sym2.Rel`.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
state transitions. The comparison of camera readings is local. Defined here. -/
abbrev same {C : Type*} (a b c d : C) := Sym2.Rel C (a,b) (c,d)

/-- **Any competing coloring has a two-color rival that spoils no additional camera.**
A rival at a specified changed state can retain only the exchanges between the
old and new colors of that state. Its damaged cameras are precisely those with
one changed endpoint and those with two changed endpoints of the same original
color. Consequently unequal colors *inside* an exchange set cost nothing,
whereas identically colored internal transitions are charged once, not twice.
The exact weighted budget test works for arbitrary finite partial transition panels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
named transitions. The support-preserving witness and price are local. Proved here. -/
theorem localize {I C J : Type*} [DecidableEq C] [Fintype J] (l r : J → I) (w : I → C)
    (fee : J → Nat) (target : I) :
    let bad := fun (v : I → C) j => ¬same (w (l j)) (w (r j)) (v (l j)) (v (r j))
    let cost := fun (b : J → Bool) => ∑ j,if b j then fee j else 0
    let defect := fun (m : I → Bool) j => m (l j)≠m (r j) ∨
      (m (l j)=true ∧ m (r j)=true ∧ w (l j)=w (r j))
    (∀ v : I → C,v target≠w target → ∃ m : I → Bool,m target=true ∧
      (∀ i,m i=true → w i=w target ∨ w i=v target) ∧ ∀ j,defect m j → bad v j) ∧
      ∀ B,(∃ v : I → C,v target≠w target ∧
          cost (fun j => @decide (bad v j) (Classical.propDecidable _))≤B) ↔
        ∃ c : C,c≠w target ∧ ∃ m : I → Bool,m target=true ∧
          (∀ i,m i=true → w i=w target ∨ w i=c) ∧ cost (fun j => decide (defect m j))≤B := by
  intro bad cost defect
  have reduce (v : I → C) (ne : v target≠w target) : ∃ m : I → Bool,m target=true ∧
      (∀ i,m i=true → w i=w target ∨ w i=v target) ∧ ∀ j,defect m j → bad v j := by
    let mark := fun i => (w i=w target ∧ v i=v target) ∨ (w i=v target ∧ v i=w target)
    refine ⟨fun i => decide (mark i),by simp [mark],?_,?_⟩
    · intro i m; simpa [mark] using (show w i=w target ∨ w i=v target from by
        have h:=of_decide_eq_true m; dsimp [mark] at h; tauto)
    · intro j d h; dsimp [defect,mark] at d; simp only [same,Sym2.rel_iff] at h;
      rcases h with h|h <;> grind
  refine ⟨reduce,?_⟩; intro B; constructor
  · rintro ⟨v,ne,cap⟩; obtain ⟨m,hit,colors,witness⟩:=reduce v ne
    refine ⟨_,ne,m,hit,colors,le_trans ?_ cap⟩; apply sum_le_sum; intro j _
    dsimp; split_ifs <;> grind
  · rintro ⟨c,ne,m,marked,colors,cap⟩
    let v := fun i => if m i then (if w i=w target then c else w target) else w i
    have identity j : bad v j ↔ defect m j := by
      simp only [bad,defect,same,Sym2.rel_iff,v]; have p:=colors (l j); have q:=colors (r j)
      cases a : m (l j) <;> cases b : m (r j) <;> simp [a,b] at * <;> split_ifs <;> grind
    exact ⟨v,by simpa [v,marked] using ne,by classical simpa only [identity] using cap⟩

/-- **The smallest minimum-price exchange regions for different states are laminar.**
Fix a finite camera panel, the two colors of an exchange and any permitted pool of states of those
colors. For each prescribed changed state take an inclusion-minimal cheapest
exchange set containing it. Such sets exist, and any two are nested or disjoint. A
monochromatic internal edge is charged once, just like a cut edge, while a bichromatic
internal edge is free. Thus overlapping cheapest repairs do not require crossing minimal regions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies colored states and transitions. The simultaneous exchange-region theorem is local.
Proved here. -/
theorem regions {I C J : Type*} [DecidableEq I] [DecidableEq C] [Fintype J]
    (l r : J → I) (w : I → C) (fee : J → Nat) (A : Finset I) :
    let row := fun (S : Finset I) j => if (l j ∈ S ∨ r j ∈ S) ∧
      (l j ∉ S ∨ r j ∉ S ∨ w (l j)=w (r j)) then fee j else 0
    let cost := fun S => ∑ j,row S j
    let good := fun i (S : Finset I) => i ∈ S ∧ S⊆A
    let least := fun i S => good i S ∧ (∀ T,good i T → cost S≤cost T) ∧
      ∀ T,good i T → T⊆S → cost T=cost S → S⊆T
    (∀ i ∈ A,∃ S,least i S) ∧ ∀ i j X Y,least i X → least j Y → X⊆Y ∨ Y⊆X ∨ Disjoint X Y := by
  classical
  intro row cost good least
  have bounds (X Y : Finset I) : cost (X ∩ Y)+cost (X ∪ Y)≤cost X+cost Y ∧
      cost (X \ Y)+cost (Y \ X)≤cost X+cost Y := by
    have bit (a b c d e : Bool) (v : Nat) :
        let F := fun (x y : Bool) => if (x || y) && (!x || !y || e) then v else 0
        F (a && c) (b && d)+F (a || c) (b || d)≤F a b+F c d ∧
          F (a && !c) (b && !d)+F (c && !a) (d && !b)≤F a b+F c d := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
    have each j := bit (decide (l j ∈ X)) (decide (r j ∈ X)) (decide (l j ∈ Y))
      (decide (r j ∈ Y)) (decide (w (l j)=w (r j))) (fee j)
    dsimp only [cost]; rw [←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
    constructor <;> apply sum_le_sum <;> intro j _
    · simpa [row,imp_iff_not_or,or_assoc] using (each j).1
    · simpa [row,imp_iff_not_or,or_assoc] using (each j).2
  constructor
  · intro i im; let P:=A.powerset.filter (fun S => i ∈ S)
    have mem S : S ∈ P ↔ good i S := by simp [P,good,and_comm]
    obtain ⟨S,sm,best⟩:=exists_min_image P cost ⟨A,(mem A).2 ⟨im,Subset.rfl⟩⟩
    let Q:=P.filter (fun T => cost T=cost S)
    obtain ⟨T,tm,small⟩:=exists_min_image Q Finset.card ⟨S,mem_filter.mpr ⟨sm,rfl⟩⟩
    have t:=mem_filter.mp tm
    refine ⟨T,(mem T).1 t.1,fun U ok => t.2 ▸ best U ((mem U).2 ok),?_⟩
    intro U ok sub eq; have cu:=small U (mem_filter.mpr ⟨(mem U).2 ok,eq.trans t.2⟩)
    exact (eq_of_subset_of_card_le sub cu).ge
  · intro i j X Y lx ly; have h:=bounds X Y
    obtain ⟨⟨ix,xa⟩,ox,mx⟩:=lx; obtain ⟨⟨jy,ya⟩,oy,my⟩:=ly
    by_cases iy : i ∈ Y
    · have u:=oy (X ∪ Y) ⟨mem_union_right _ jy,union_subset xa ya⟩
      have ok : good i (X ∩ Y) := ⟨mem_inter.mpr ⟨ix,iy⟩,inter_subset_left.trans xa⟩
      have inside:=mx _ ok inter_subset_left (by have := ox _ ok; omega)
      exact Or.inl (inside.trans inter_subset_right)
    by_cases jx : j ∈ X
    · have u:=ox (X ∪ Y) ⟨mem_union_left _ ix,union_subset xa ya⟩
      have ok : good j (X ∩ Y) := ⟨mem_inter.mpr ⟨jx,jy⟩,inter_subset_right.trans ya⟩
      have inside:=my _ ok inter_subset_right (by have := oy _ ok; omega)
      exact Or.inr (Or.inl (inside.trans inter_subset_left))
    have xg : good i (X \ Y) := ⟨mem_sdiff.mpr ⟨ix,iy⟩,sdiff_subset.trans xa⟩
    have yg : good j (Y \ X) := ⟨mem_sdiff.mpr ⟨jy,jx⟩,sdiff_subset.trans ya⟩
    have q:=oy _ yg; have s:=ox _ xg; have sub:=mx _ xg sdiff_subset (by omega)
    exact Or.inr (Or.inr (disjoint_left.mpr (fun _ m => (mem_sdiff.mp (sub m)).2)))

end StateDye
