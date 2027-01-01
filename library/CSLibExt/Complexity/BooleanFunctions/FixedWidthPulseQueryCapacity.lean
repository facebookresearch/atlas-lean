/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.InformationTheory.IntervalBurstConfusion
import Mathlib.Tactic

/-! # Point probes for the unknown start of a fixed-width pulse -/

@[expose] public section
namespace PulseSearch
open Finset

/-- **A pulse read at an address is positive exactly when the address lies inside it.**
The unknown start is nonnegative and the pulse occupies $[\mathrm{start},\mathrm{start}+L)$,
empty when $L=0$. All physical positions may be queried, even beyond the last possible start.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives input queries. The
fixed-width reply uses `IntervalBurstConfusion.Window`. -/
abbrev on (L start probe : Nat) :=
  MathlibExt.InformationTheory.IntervalBurstConfusion.Window start L probe
instance (L i p : Nat) : Decidable (on L i p) := inferInstanceAs (Decidable (_ ∧ _))

/-- **A depth budget solves a start set when a probe can solve both residual sets.**
The depth counts probes along one root-to-leaf path, not the number of probes in
an entire nonadaptive bank. Empty and already determined sets need no information.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies decision trees. This
search predicate is local. Defined here. -/
def solves (L : Nat) : Nat → Finset Nat → Prop
  | 0,S => S.card≤1
  | d+1,S => ∃ p,solves L d (S.filter (fun s => on L s p)) ∧
      solves L d (S.filter (fun s => ¬on L s p))

/-- **A positive branch is bounded by both width and remaining depth.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines query depth. The
capacity sequence is local. Defined here. -/
def cap (L : Nat) : Nat → Nat
  | 0 => 1 | d+1 => cap L d+min L (2^d)

/-- **The fixed-width pulse capacity is exact on any interval of possible starts.**
On an arbitrary finite candidate set, successful adaptive localization requires
cardinality at most the stated capacity. On consecutive starts the bound suffices
regardless of their offset. In particular the binary growth of a positive branch
stops once it reaches the physical width. Width zero is included.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives bit queries. The
fixed-width adaptive capacity is local. Proved here. -/
theorem capacity (L d : Nat) :
    (∀ S,solves L d S → S.card≤cap L d) ∧
      ∀ a m,solves L d (Ico a (a+m)) ↔ m≤cap L d := by
  have binary h S (ok : solves L h S) : S.card≤2^h := by
    induction h generalizing S with
    | zero => exact ok
    | succ h ih => obtain ⟨p,yes,no⟩ := ok
                   have e := card_filter_add_card_filter_not (s:=S) (fun i => on L i p)
                   rw [pow_succ]; have := ih _ yes; have := ih _ no; omega
  have upper h S (ok : solves L h S) : S.card≤cap L h := by
    induction h generalizing S with
    | zero => exact ok
    | succ h ih =>
      obtain ⟨p,yes,no⟩ := ok; have small : (S.filter (fun s => on L s p)).card≤L := by
        have sub : S.filter (fun s => on L s p) ⊆ Ico (p+1-L) (p+1) := by
          intro s m; obtain ⟨_,lo,hi⟩ := mem_filter.mp m; apply mem_Ico.mpr; omega
        have e := card_le_card sub; rw [Nat.card_Ico] at e; omega
      have tot := card_filter_add_card_filter_not (s:=S) (fun s => on L s p)
      have a := ih _ no; have b := binary _ _ yes; rw [cap]; omega
  have enough h : min L (2^h)≤cap L h := by
    induction h with
    | zero => simp [cap]
    | succ h ih => rw [pow_succ,cap]; omega
  have build h a m (fit : m≤cap L h) : solves L h (Ico a (a+m)) := by
    induction h generalizing a m with
    | zero => simpa [solves,cap] using fit
    | succ h ih =>
      by_cases trivial : m≤cap L h
      · let p := a+m+L; have none : ∀ s ∈ Ico a (a+m),¬on L s p := by
          intro s sm; obtain ⟨lo,hi⟩ := mem_Ico.mp sm; dsimp [on,MathlibExt.InformationTheory.IntervalBurstConfusion.Window,p]; omega
        refine ⟨p,?_,?_⟩
        · have eq : (Ico a (a+m)).filter (fun s => on L s p)=Ico a (a+0) := by ext s; simp; grind
          rw [eq]; exact ih a 0 (by omega)
        · have eq : (Ico a (a+m)).filter (fun s => ¬on L s p)=Ico a (a+m) := filter_true_of_mem none
          rw [eq]; exact ih _ _ trivial
      · let b := m-cap L h; have lo : 0<b := by dsimp [b]; omega
        have room : b≤min L (2^h) := by dsimp [b]; rw [cap] at fit; omega
        have bm : b≤m := Nat.sub_le ..
        let p := a+b-1
        have pos : (Ico a (a+m)).filter (fun s => on L s p)=Ico a (a+b) := by
          apply Finset.ext; intro s; rw [mem_filter,mem_Ico,mem_Ico]; dsimp [on,MathlibExt.InformationTheory.IntervalBurstConfusion.Window,p]; omega
        have neg : (Ico a (a+m)).filter (fun s => ¬on L s p)=Ico (a+b) (a+b+(m-b)) := by
          apply Finset.ext; intro s; rw [mem_filter,mem_Ico,mem_Ico]; dsimp [on,MathlibExt.InformationTheory.IntervalBurstConfusion.Window,p]; omega
        exact ⟨p,pos ▸ ih a b (room.trans (enough h)),neg ▸ ih (a+b) (m-b) (by dsimp [b]; omega)⟩
  exact ⟨upper d,fun a m => ⟨fun h => by simpa using upper _ _ h,build _ _ _⟩⟩

end PulseSearch
