/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open BooleanCube

/-- **Complementary ballots detect neutrality of three unanimous comparison rules.**
Record each voter's preferences along a directed triangle by three bits. A triple is a
strict ranking exactly if the bits are not all equal. Each comparison uses its own rule
on the column of votes, and each rule returns a unanimous vote unchanged. If valid votes
always give a valid outcome, the three rules coincide and reversing all votes reverses
the answer. In fact these two conclusions are equivalent to validity just on probes with
one constant column and the other two complementary, in cyclic order.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.51(a), p. 65, which asks why universal existence of a
Condorcet winner forces the three unanimous pairwise rules to agree. The equivalence for the
smaller family of complementary-ballot probes and the self-duality conclusion are proved here. -/
theorem unanimous_triangle_tests {n : ℕ} (F G H : BoolCube n → Bool)
    (uF : ∀ b, F (fun _ => b) = b) (uG : ∀ b, G (fun _ => b) = b)
    (uH : ∀ b, H (fun _ => b) = b) :
    let good := fun a b c : Bool => ¬(a = b ∧ b = c)
    let opp := fun (x : BoolCube n) i => !(x i)
    let test := ∀ x b, good (F x) (G (opp x)) (H (fun _ => b)) ∧
      good (F (fun _ => b)) (G x) (H (opp x)) ∧ good (F (opp x)) (G (fun _ => b)) (H x)
    let neutral := F = G ∧ G = H ∧ ∀ x, F (opp x) = !F x
    (test ↔ neutral) ∧ ((∀ x y z, (∀ i, good (x i) (y i) (z i)) → good (F x) (G y) (H z)) →
      neutral) := by
  intro good opp test neutral
  have force : test → neutral := by
    intro check
    have flip (a b : Bool) (h : a≠b) : b= !a := by cases a <;> cases b <;> simp_all
    have fg x : G (opp x) = !F x := by
      have m := (check x (F x)).1; rw [uH] at m
      exact flip _ _ fun h => m ⟨h,h.symm⟩
    have gh x : H (opp x) = !G x := by
      have m := (check x (G x)).2.1; rw [uF] at m
      exact flip _ _ fun h => m ⟨rfl,h⟩
    have hf x : F (opp x) = !H x := by
      have m := (check x (H x)).2.2; rw [uG] at m
      exact flip _ _ fun h => m ⟨h.symm,rfl⟩
    have inv x : opp (opp x)=x := by funext i; simp [opp]
    have FH : F=H := by
      funext x; have h := gh (opp x); simpa only [inv,fg,Bool.not_not] using h.symm
    have GF : G=F := by
      funext x; have h := hf (opp x); simpa only [inv,gh,Bool.not_not] using h.symm
    exact ⟨GF.symm,GF.trans FH,fun x => (hf x).trans (congrArg Bool.not (congrFun FH.symm x))⟩
  refine ⟨⟨force,?_⟩,?_⟩
  · rintro ⟨rfl,rfl,h⟩ x b; rw [h,uF]; cases F x <;> cases b <;> decide
  · intro all; apply force; intro x b
    have p (a b : Bool) : good a (!a) b ∧ good b a (!a) ∧ good (!a) b a := by
      cases a <;> cases b <;> decide
    exact ⟨all _ _ _ (fun i => (p (x i) b).1),all _ _ _ (fun i => (p (x i) b).2.1),
      all _ _ _ (fun i => (p (x i) b).2.2)⟩

end MathlibExt.Complexity
