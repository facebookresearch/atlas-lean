/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Alphabet-size response of a word's adjacent comparison signature -/

@[expose] public section
namespace OrderPattern
open Finset

/-- **A word realizes a comparison pattern when its successive letters have the prescribed orders.**
A starting letter is given separately. An empty pattern describes one letter,
not the empty word. Equality is a valid observation, distinct from both inequalities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
adjacent indexed positions. The comparison record is local. Defined here. -/
def Fits {A : Type*} [LinearOrder A] (a : A) : List Ordering → List A → Prop
  | [],[] => True | c::cs,b::v => compare a b=c ∧ Fits b cs v | _,_ => False

/-- **The inventory with fixed first letter adds the possible next letters of the required order.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered positions. The finite-palette count is local. Defined here. -/
def ways (q : Nat) : List Ordering → Fin q → Nat
  | [],_ => 1 | c::cs,a => ∑ b : Fin q,if compare a b=c then ways q cs b else 0

/-- **The feasible suffixes branch by their first letter and retain the prescribed comparisons.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite words. Defined here. -/
def words (q : Nat) : List Ordering → Fin q → Finset (List (Fin q))
  | [],_ => {[]} | c::cs,a => univ.biUnion (fun b =>
      if compare a b=c then (words q cs b).image (b::·) else ∅)

/-- **The packed-pattern census counts the words using every letter of the specified alphabet.**
No alphabet levels are skipped. The empty alphabet contributes no nonempty word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite words. Defined here. -/
noncomputable def packed (q : Nat) (cs : List Ordering) : Nat := by
  classical
  let all' := univ.biUnion (fun a : Fin q => (words q cs a).image (a::·))
  exact (all'.filter (fun w => w.toFinset=univ)).card

/-- **The full alphabet-size response is the binomial transform of the packed-pattern counts.**
To use exactly $j$ ranks in a $q$-letter ordered alphabet, choose a $j$-element
subalphabet and lift a surjective pattern word in increasing rank order. This gives
a bijection even with adjacent equalities. Conversely the response at sizes through
$j$ determines the packed counts through $j$, since each diagonal coefficient is one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite word positions. Both enumerations are local. Proved here. -/
theorem response (cs : List Ordering) :
    let total := fun q => ∑ a : Fin q,ways q cs a
    (∀ q,total q=∑ j ∈ range (q+1),q.choose j*packed j cs) ∧
      ∀ ds : List Ordering,∀ n,(∀ q ≤ n,total q=∑ a : Fin q,ways q ds a) ↔
        ∀ j ≤ n,packed j cs=packed j ds := by
  classical
  intro total
  let catalog (q : Nat) (v : List Ordering) :=
    univ.biUnion (fun a : Fin q => (words q v a).image (a::·))
  have part (q : Nat) (s : Finset (Fin q)) (f : Fin q → Finset (List (Fin q))) :
      (s.biUnion (fun a => (f a).image (a::·))).card=∑ a ∈ s,(f a).card := by
    rw [card_biUnion]; · simp [card_image_of_injective _ List.cons_injective]
    intro a _ b _ ne; apply disjoint_left.mpr; intro w wm wn; obtain ⟨l,_,rfl⟩ := mem_image.mp wm
    obtain ⟨r,_,e⟩ := mem_image.mp wn; exact ne (List.cons.inj e).1.symm
  have spec (q) (v : List Ordering) (a : Fin q) (w) : w ∈ words q v a ↔ Fits a v w := by
    induction v generalizing a w with
    | nil => cases w <;> simp [words,Fits]
    | cons c v ih => cases w with
      | nil =>
        change ([] ∈ _ ↔ False); apply iff_false_intro; intro m
        obtain ⟨a,_,h⟩ := mem_biUnion.mp m; split_ifs at h <;> simp at h
      | cons b w => simp only [words,mem_biUnion,mem_univ,true_and,Fits]; constructor
                    · rintro ⟨i,m⟩; split_ifs at m with e
                      · obtain ⟨l,lm,eq⟩ := mem_image.mp m; obtain ⟨rfl,rfl⟩ := List.cons.inj eq
                        exact ⟨e,(ih ..).1 lm⟩
                      · simp at m
                    · rintro ⟨e,m⟩; exact ⟨b,by simp [e,(ih ..).2 m]⟩
  have num (q v a) : (words q v a).card=ways q v a := by
    induction v generalizing a with
    | nil => simp [words,ways]
    | cons c v ih =>
      rw [words,ways]; let S := univ.filter (fun b : Fin q => compare a b=c)
      have eq : (univ.biUnion (fun b : Fin q => if compare a b=c then
          (words q v b).image (b::·) else ∅))=S.biUnion (fun b => (words q v b).image (b::·)) := by
        ext w; simp [S,mem_biUnion]; grind
      rw [eq,part,sum_filter]; simp [ih]
  have cat (q v) (w : List (Fin q)) : w ∈ catalog q v ↔ ∃ a l,w=a::l ∧ Fits a v l := by
    simp only [catalog,mem_biUnion,mem_univ,true_and,mem_image,spec]; grind
  have transform (v : List Ordering) (q) : (∑ a : Fin q,ways q v a)=
      ∑ j ∈ range (q+1),q.choose j*packed j v := by
    have sizes : (catalog q v).card=∑ a : Fin q,ways q v a := by rw [part]; simp [num]
    rw [←sizes,card_eq_sum_card_fiberwise (s:=catalog q v) (t:=univ.powerset) (f:=List.toFinset)
      (fun _ _ => mem_powerset.mpr (subset_univ _))]
    have one (S : Finset (Fin q)) :
        ((catalog q v).filter (fun w => w.toFinset=S)).card=packed S.card v := by
      let f := S.orderIsoOfFin rfl
      let up (a : Fin S.card) : Fin q := (f a).val
      have lt (a b) : up a < up b ↔ a < b := f.lt_iff_lt
      have lift (a b) : compare (up a) (up b)=compare a b := by
        rcases lt_trichotomy a b with h|rfl|h
        · rw [compare_lt_iff_lt.mpr ((lt ..).2 h),compare_lt_iff_lt.mpr h]
        · simp
        · rw [compare_gt_iff_gt.mpr ((lt ..).2 h),compare_gt_iff_gt.mpr h]
      have fits (a) (l : List (Fin S.card)) : Fits (up a) v (l.map up) ↔ Fits a v l := by
        clear sizes; induction v generalizing a l with
        | nil => cases l <;> simp [Fits]
        | cons c v ih => cases l <;> simp [Fits,lift,ih]
      let W := (catalog S.card v).filter (fun l => l.toFinset=univ)
      change _=W.card; symm; apply card_bij (fun l _ => l.map up)
      · intro l lm; obtain ⟨m,onto⟩ := mem_filter.mp lm; obtain ⟨a,t,rfl,e⟩ := (cat ..).1 m
        refine mem_filter.mpr ⟨(cat ..).2 ⟨up a,t.map up,rfl,(fits ..).2 e⟩,?_⟩
        ext i; simp only [List.mem_toFinset,List.mem_map]; constructor
        · rintro ⟨b,_,rfl⟩; exact (f b).property
        · intro im; let b := f.symm ⟨i,im⟩; refine ⟨b,?_,by simp [up,b]⟩
          apply List.mem_toFinset.mp; rw [onto]; exact mem_univ _
      · intro a _ b _ h; exact List.map_injective_iff.mpr (Subtype.val_injective.comp f.injective) h
      · intro L m; obtain ⟨lm,eq⟩ := mem_filter.mp m
        let restricted := L.attach.map (fun i =>
          (⟨i.val,by rw [←eq]; exact List.mem_toFinset.mpr i.property⟩ : ↥S))
        let l := restricted.map f.symm
        have back : l.map up=L := by simp [l,restricted,up,List.map_map,Function.comp_def]
        refine ⟨l,mem_filter.mpr ⟨?_,?_⟩,back⟩
        · obtain ⟨a,t,e,fit⟩ := (cat ..).1 lm; cases z : l with
          | nil => simp [z,e] at back
          | cons b u => rw [z,List.map_cons,e,List.cons.injEq] at back
                        exact (cat ..).2 ⟨b,u,rfl,(fits ..).1 (by rw [back.1,back.2]; exact fit)⟩
        · ext j; simp only [mem_univ,iff_true,List.mem_toFinset]
          have jm : up j ∈ L := List.mem_toFinset.mp (eq ▸ (f j).property)
          rw [←back,List.mem_map] at jm; obtain ⟨b,m,e⟩ := jm
          have same := (Subtype.val_injective.comp f.injective) e; exact same ▸ m
    simp_rw [one]; rw [←sum_fiberwise_of_maps_to (s:=(univ : Finset (Fin q)).powerset)
      (t:=range (q+1)) (g:=Finset.card) (fun S _ => mem_range.mpr (by
        have bound := card_le_univ S; simpa using Nat.lt_succ_of_le bound))]
    apply sum_congr rfl; intro j _
    have eq : univ.powerset.filter (fun S : Finset (Fin q) => S.card=j)=univ.powersetCard j := by
      ext; simp
    rw [eq]; calc _ = ∑ _ ∈ (univ : Finset (Fin q)).powersetCard j,packed j v :=
                       sum_congr rfl (fun S sm => by rw [(mem_powersetCard.mp sm).2])
                  _ = _ := by simp [card_powersetCard]
  refine ⟨transform cs,?_⟩; intro ds n; constructor
  · intro h j lim; induction j using Nat.strong_induction_on with | ind j rec =>
      have e := h j lim; dsimp [total] at e; rw [transform cs,transform ds] at e
      rw [sum_range_succ,sum_range_succ] at e
      have same := sum_congr (s₁:=range j) rfl (fun i im => congrArg (j.choose i*·)
        (rec _ (mem_range.mp im) (by have bound := mem_range.mp im; omega)))
      simp only [Nat.choose_self,one_mul] at e; omega
  · intro h q lim; dsimp only [total]; rw [transform cs,transform ds]
    apply sum_congr rfl; intro j jm
    rw [h j (by have := mem_range.mp jm; omega)]

end OrderPattern
