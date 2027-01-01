/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.TheoryOfComputation.ChomskySchutzenberger
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Rotate
import Mathlib.Tactic

/-! # Cyclic starts for a checked bracket word -/

@[expose] public section
namespace DyckOrbit
open Cslib.ChomskySchutzenbergerWanted Finset

/-- **Height counts opening brackets positively and closing brackets negatively.**
It ignores the type of each bracket, so height zero alone does not certify a match.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, parenthesis grammars and the first balanced prefix, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes balanced parentheses. Defined here. -/
def height {k : Nat} (w : List (Fin k × Bool)) : Int :=
  (w.map (fun a => if a.2 then (1:Int) else -1)).sum

/-- **The good cuts are start positions whose cyclic reading is a typed Dyck word.**
Different positions are counted separately even if they yield the same reading.
There is no start position on the empty circle.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, parenthesis grammars and the first balanced prefix, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the one-type grammar. Defined here. -/
noncomputable def cuts {k : Nat} (w : List (Fin k × Bool)) : Finset Nat := by
  classical exact (range w.length).filter (fun i => IsDyckWord (w.rotate i))

private theorem addH {k} (u v : List (Fin k × Bool)) : height (u++v)=height u+height v := by
  simp [height]
private theorem total {k} {w : List (Fin k × Bool)} (h : IsDyckWord w) : height w=0 := by
  induction h with
  | nil => rfl
  | append _ _ il ir => simp [addH,il,ir]
  | wrap _ ih => simpa [height,List.sum_append] using ih

private theorem splitGood {k} {w : List (Fin k × Bool)} (h : IsDyckWord w) (u v) (eq : w = u ++ v) :
    0≤height u ∧ (height u=0 → IsDyckWord u ∧ IsDyckWord v) := by
  induction h generalizing u v with
  | nil => obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
           exact ⟨le_rfl,fun _ => ⟨.nil,.nil⟩⟩
  | @append a b ha hb il ir =>
    rcases List.append_eq_append_iff.mp eq with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
    · have ⟨nn,z⟩ := ir s v rfl; rw [addH,total ha,zero_add]
      exact ⟨nn,fun e => ⟨.append ha (z e).1,(z e).2⟩⟩
    · have ⟨nn,z⟩ := il u s rfl; exact ⟨nn,fun e => ⟨(z e).1,.append (z e).2 hb⟩⟩
  | @wrap t a ha ih =>
    cases u with
    | nil => simp only [List.nil_append] at eq; exact ⟨le_rfl,fun _ => ⟨.nil,eq ▸ .wrap ha⟩⟩
    | cons c u =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      change a++[(t,false)]=u++v at e
      cases v using List.reverseRecOn with
      | nil => rw [List.append_nil] at e; subst u
               exact ⟨le_of_eq (total (IsDyckWord.wrap (i:=t) ha)).symm,fun _ => ⟨.wrap ha,.nil⟩⟩
      | append_singleton v b =>
        rw [←List.append_assoc] at e
        have len : a.length=(u++v).length := by
          have z := congrArg List.length e; simp at z ⊢; omega
        have h₁ := congrArg (List.take a.length) e
        rw [List.take_left,len,List.take_left] at h₁
        have nn := (ih u v h₁).1
        have inc : height ((t,true)::u)=1+height u := by simp [height]
        rw [inc]; exact ⟨by omega,by omega⟩

private theorem shift {k} {a b c d : List (Fin k × Bool)} (join : a ++ b = c ++ d)
    (good : IsDyckWord (b ++ a)) : height a≤height c ∧ (height a=height c → IsDyckWord (d++c)) := by
  have z := total good; rw [addH] at z
  rcases List.append_eq_append_iff.mp join with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
  · have ⟨nn,cut⟩ := splitGood good s (d++a) (List.append_assoc ..)
    rw [addH]; refine ⟨by omega,?_⟩; intro eq; obtain ⟨hs,hr⟩ := cut (by omega)
    simpa [List.append_assoc] using IsDyckWord.append hr hs
  · have ⟨nn,cut⟩ := splitGood good (b++c) s (List.append_assoc ..).symm
    rw [addH] at nn z ⊢; refine ⟨by omega,?_⟩; intro eq
    obtain ⟨hl,hr⟩ := cut (by rw [addH]; omega)
    simpa [List.append_assoc] using IsDyckWord.append hr hl

/-- **One type check at a minimum-height cut classifies all rotations.**
For a nonempty circular bracket row choose any least prefix height among the start
positions, not counting the repeated terminal position. If that cyclic reading is
well-typed then precisely the cuts at the same minimum are good. Otherwise all fail,
even if untyped balancing succeeds. A nonzero total height always gives zero good
cuts. The empty row has zero positions by convention.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.4, parenthesis grammars and the first balanced prefix, pp. 8–9,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the decomposition of balanced parentheses. Proved here. -/
theorem minimumCuts {k : Nat} (w : List (Fin k × Bool)) :
    letI := Classical.propDecidable
    let H := fun i => height (w.take i)
    (height w≠0 → cuts w=∅) ∧ (w=[] → cuts w=∅) ∧
    ∀ m ∈ range w.length,(∀ i ∈ range w.length,H m≤H i) →
      (∀ i ∈ range w.length,i ∈ cuts w ↔ IsDyckWord (w.rotate m) ∧ H i=H m) ∧
      (cuts w).card=if IsDyckWord (w.rotate m) then
        ((range w.length).filter (fun i => H i=H m)).card else 0 := by
  classical
  intro H
  have turn (i j) (ii : i < w.length) (jj : j < w.length) (g : IsDyckWord (w.rotate i)) :
      H i≤H j ∧ (H i=H j → IsDyckWord (w.rotate j)) := by
    rw [List.rotate_eq_drop_append_take ii.le] at g; rw [List.rotate_eq_drop_append_take jj.le]
    exact shift ((List.take_append_drop i w).trans (List.take_append_drop j w).symm) g
  refine ⟨?_,by rintro rfl; simp [cuts],?_⟩
  · intro nz; apply eq_empty_iff_forall_notMem.mpr; intro i im; obtain ⟨ii,g⟩ := mem_filter.mp im
    have le := (mem_range.mp ii).le; rw [List.rotate_eq_drop_append_take le] at g
    have h := total g; rw [addH] at h; apply nz; rw [←List.take_append_drop i w,addH]; omega
  · intro m mm low
    have crit (i) (im : i ∈ range w.length) : i ∈ cuts w ↔ IsDyckWord (w.rotate m) ∧ H i=H m := by
      rw [show i ∈ cuts w ↔ IsDyckWord (w.rotate i) by simp [cuts,im]]; constructor
      · intro g; have t := turn i m (mem_range.mp im) (mem_range.mp mm) g
        have eq := le_antisymm t.1 (low _ im); exact ⟨t.2 eq,eq⟩
      · rintro ⟨g,e⟩; exact (turn m i (mem_range.mp mm) (mem_range.mp im) g).2 e.symm
    refine ⟨crit,?_⟩; split_ifs with test
    · congr 1; ext i; by_cases im : i ∈ range w.length
      · simp [crit i im,im,test]
      · simp [cuts,im]
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr; intro i h
      exact test ((crit i (mem_filter.mp h).1).1 h).1

end DyckOrbit
