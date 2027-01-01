/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Time-indexed address windows for a head that must move -/

@[expose] public section
namespace HeadWindow
open Finset

/-- **A head path starts at zero and changes address by exactly one at every tick.**
A repeated address at consecutive ticks is not a legal wait.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes left and right unit head movements. Defined here. -/
def Walk {n : Nat} (x : Fin (n + 1) → Int) := x 0 = 0 ∧
  ∀ i : Fin n,x i.succ=x i.castSucc+1 ∨ x i.succ=x i.castSucc-1

/-- **Timed address windows have a pairwise feasibility test and, if feasible, a pointwise least
path.** Both ends of the time-zero window must be zero. Convert each address interval, that at
time zero included, into a lower and an upper count of right moves by rounding inward at that
time's parity. A path exists exactly when for all times $s$ and $t$, zero included, the lower
count at $s$ is at most the upper count at $t$ plus $\max(s-t,0)$. If a path exists, the displayed
maximum gives the smallest one at every tick, including when there are no moves.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, unit tape-head moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the tape-head motions. Proved here. -/
theorem envelope {n : Nat} (lo hi : Fin (n + 1) → Int) (l0 : lo 0 = 0) (h0 : hi 0 = 0) :
    let L := fun t : Fin (n + 1) => (lo t+t.val+1)/2
    let U := fun t : Fin (n + 1) => (hi t+t.val)/2
    let wait := fun (s t : Fin (n + 1)) => ((s.val-t.val : Nat) : Int)
    let R := fun t => univ.sup' univ_nonempty (fun s => L s-wait s t)
    let pos := fun t : Fin (n + 1) => 2*R t-t.val
    let fits := fun x => Walk x ∧ ∀ t,lo t≤x t ∧ x t≤hi t
    ((∃ x,fits x) ↔ ∀ s t,L s≤U t+wait s t) ∧
    ((∃ x,fits x) → fits pos ∧ ∀ x,fits x → ∀ t,pos t≤x t) := by
  intro L U wait R pos fits
  have rights (x : Fin (n + 1) → Int) (w : Walk x) : ∃ c : Fin (n + 1) → Int,
      (∀ t,x t=2*c t-t.val) ∧ ∀ s t,c s≤c t+wait s t := by
    let c (t : Fin (n + 1)) := (x t+t.val)/2
    have e (t) : x t=2*c t-t.val := by
      induction t using Fin.induction with
      | zero => simp [c,w.1]
      | succ i ih => have nxt := w.2 i; dsimp [c] at ih ⊢; omega
    have rise (i : Fin n) : c i.castSucc≤c i.succ ∧ c i.succ≤c i.castSucc+1 := by
      have f := e i.castSucc; have g := e i.succ; have h := w.2 i
      simp only [Fin.val_succ,Fin.val_castSucc] at f g; omega
    have forward (i j : Fin (n + 1)) (ij : i≤j) : c i≤c j ∧ c j≤c i+(j.val-i.val : Nat) := by
      induction j using Fin.induction with
      | zero => have iz : i=0 := Fin.le_zero_iff.mp ij; subst i; simp
      | succ j ih => by_cases eq : i=j.succ
                     · subst i; simp
                     · have le : i≤j.castSucc := by
                         change i.val≤j.val+1 at ij
                         have ne : i.val≠j.val+1 := fun e => eq (Fin.ext e)
                         change i.val≤j.val; omega
                       obtain ⟨a,b⟩ := ih le; have h := rise j; simp only [Fin.val_castSucc] at b
                       change i.val≤j.val at le; simp only [Fin.val_succ]; omega
    refine ⟨c,e,fun s t => ?_⟩; rcases le_total s t with h|h
    · have z := (forward s t h).1; dsimp only [wait]; omega
    · exact (forward t s h).2
  have below (x : Fin (n + 1) → Int) (ok : fits x) :
      (∀ t,R t≤(x t+t.val)/2) ∧ ∀ s t,L s≤U t+wait s t := by
    obtain ⟨c,e,rate⟩ := rights x ok.1
    have b (t) : L t≤c t ∧ c t≤U t := by have bounds := ok.2 t; have eq := e t; dsimp [L,U]; omega
    constructor
    · intro t; apply sup'_le; intro s _; have bs := (b s).1
      have rt := rate s t; have eq := e t; omega
    · intro s t; have bs := (b s).1; have bt := (b t).2; have st := rate s t; omega
  have make (pair : ∀ s t,L s≤U t+wait s t) : fits pos := by
    have low (t) : L t≤R t := by
      have z := le_sup' (fun s => L s-wait s t) (mem_univ t); change L t-wait t t≤R t at z
      simpa only [wait,Nat.sub_self,Nat.cast_zero,sub_zero] using z
    have high (t) : R t≤U t := by apply sup'_le; intro s _; have := pair s t; omega
    have zero := low 0; have top := high 0; dsimp [L,U] at zero top; simp [l0,h0] at zero top
    refine ⟨⟨by dsimp [pos]; simp; omega,?_⟩,fun t => ?_⟩
    · intro i; have mono : R i.castSucc≤R i.succ := by
        apply sup'_le; intro s _; have b := le_sup' (fun z => L z-wait z i.succ) (mem_univ s)
        change _≤R i.succ at b; simp only [wait,Fin.val_castSucc,Fin.val_succ] at b ⊢; omega
      have one : R i.succ≤R i.castSucc+1 := by
        apply sup'_le; intro s _; have b := le_sup' (fun z => L z-wait z i.castSucc) (mem_univ s)
        change _≤R i.castSucc at b; simp only [wait,Fin.val_castSucc,Fin.val_succ] at b ⊢; omega
      dsimp only [pos,Fin.val_succ,Fin.val_castSucc]; omega
    · have a := low t; have b := high t; dsimp only [pos,L,U] at a b ⊢; omega
  refine ⟨⟨fun ⟨x,h⟩ => (below x h).2,fun h => ⟨pos,make h⟩⟩,?_⟩
  rintro ⟨x,h⟩; refine ⟨make ((below x h).2),?_⟩; intro y ok t; have := (below y ok).1 t
  dsimp only [pos]; omega

end HeadWindow
