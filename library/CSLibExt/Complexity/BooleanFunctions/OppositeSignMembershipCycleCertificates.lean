/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-! # Priced membership reports that can hide a sign-changing assignment -/

@[expose] public section
namespace SignAudit
open Equiv Equiv.Perm Finset

/-- **A cell report has different prices for hiding a match and falsely claiming a match.**
A finite collection of named probes specifies rows and columns of one permutation.
A true cell answered negatively incurs its miss price; a false cell answered
positively incurs its spurious-match price. Correct replies cost nothing.
Prices are natural numbers and the same cell may have multiple named probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, adaptive input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean input
queries. The assignment-specific report prices are local. Defined here. -/
def bill {I Q : Type*} [DecidableEq I] [Fintype Q] (row col : Q → I)
    (miss extra : Q → ℕ) (f : Perm I) (r : Q → Bool) :=
  ∑ q, if f (row q) = col q then (if r q then 0 else miss q) else (if r q then extra q else 0)

private theorem oneFactor {I : Type*} [Fintype I] [DecidableEq I] (p : Perm I)
    (change : sign p ≠ 1) : ∃ c : Perm I, c.IsCycle ∧ sign c ≠ 1 ∧ ∀ i, c i ≠ i → c i = p i := by
  classical
  obtain ⟨⟨l, prod, cyc, dis⟩, _⟩ := Trunc.exists_rep p.truncCycleFactors
  have unit (s : List (Perm I)) (each : ∀ c ∈ s, sign c = 1) : sign s.prod = 1 := by
    induction s with
    | nil => simp
    | cons a s ih => simp [List.prod_cons, each a (by simp), ih (fun c hc => each c (by simp [hc]))]
  by_contra! no
  apply change; rw [←prod]; apply unit
  intro c hc; by_contra ne
  obtain ⟨i, moved, diff⟩:=no c (cyc _ hc) ne
  have eq := (mem_list_cycles_iff cyc dis).mp hc
  exact diff ((eq.2 i moved).trans (congrArg (fun f : Perm I => f i) prod))

/-- **One admissible cycle suffices to witness ambiguity of the permutation sign.**
Fix a reference permutation on a finite roster and a board specifying all
permitted cells. The rival must respect the board, as must the reference.
Each of the finite named membership probes has separate natural prices for
false negatives and false positives. A common report must be affordable
under both truths, with separate inclusive budgets. An opposite-sign rival
and common report exist exactly when one sign-changing cycle of rows yields
such a rival. A single sign-changing cycle has even support size; it need
not be a transposition. Other rows can retain their reference assignments.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, adaptive input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies decision-tree input
queries. The single-cycle report obstruction is local. Proved here. -/
theorem certificate {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q]
    (row col : Q → I) (miss extra : Q → ℕ) (board : I → I → Prop) (f : Perm I)
    (allowed : ∀ i, board i (f i)) (B D : ℕ) :
    (∃ g : Perm I, (∀ i, board i (g i)) ∧ sign g ≠ sign f ∧ ∃ r : Q → Bool,
      bill row col miss extra f r ≤ B ∧ bill row col miss extra g r ≤ D) ↔
    ∃ c : Perm I, c.IsCycle ∧ sign c ≠ 1 ∧ (∀ i, board i (f (c i))) ∧ ∃ r : Q → Bool,
      bill row col miss extra f r ≤ B ∧ bill row col miss extra (f*c) r ≤ D := by
  classical
  constructor
  · rintro ⟨g, good, opposite, r, ref, rival⟩
    let p := f⁻¹*g
    have split : f*p=g := by dsimp [p]; group
    have diff : sign p ≠ 1 := by intro e; apply opposite; rw [←split,map_mul,e,mul_one]
    obtain ⟨c,cyc,neg,fromP⟩ := oneFactor p diff
    have same i (ne : c i ≠ i) : f (c i)=g i := by
      rw [fromP i ne]; exact congrArg (fun v : Perm I => v i) split
    have valid i : board i (f (c i)) := by
      by_cases eq : c i=i
      · simpa [eq] using allowed i
      · rw [same i eq]; exact good i
    let reply := fun q => if c (row q)=row q then decide (f (row q)=col q) else r q
    refine ⟨c,cyc,neg,valid,reply,le_trans ?_ ref,le_trans ?_ rival⟩
    · apply sum_le_sum; intro q _; by_cases eq : c (row q)=row q
      · by_cases hit : f (row q)=col q <;> simp [reply,eq,hit]
      · simp [reply,eq]
    · apply sum_le_sum; intro q _; by_cases eq : c (row q)=row q
      · by_cases hit : f (row q)=col q <;> simp [reply,eq,hit,Perm.mul_apply]
      · simp [reply,eq,Perm.mul_apply,same _ eq]
  · rintro ⟨c,_,neg,good,r,a,b⟩; refine ⟨f*c,good,?_,r,a,b⟩
    intro eq; apply neg; rw [map_mul] at eq
    exact mul_left_cancel (eq.trans (mul_one (sign f)).symm)

private theorem rigid {I : Type*} [Fintype I] [DecidableEq I] (p : Perm I) (cyc : p.IsCycle)
    (full : p.supportFinset = univ) (g : Perm I) (allowed : ∀ i, g i = i ∨ g i = p i)
    (neg : sign g ≠ 1) : g=p := by
  obtain ⟨c,hc,_,part⟩:=oneFactor g neg
  have mem : c ∈ p.cycleFactorsFinset := mem_cycleFactorsFinset_iff.mpr ⟨hc,fun i hi => by
    have move:=mem_supportFinset_iff.mp hi; have eq:=part i move
    exact eq.trans ((allowed i).resolve_left (fun fixed => move (eq.trans fixed)))⟩
  rw [cyc.cycleFactorsFinset_eq_singleton,mem_singleton] at mem
  subst c; ext i; exact (part i (mem_supportFinset_iff.mp (full ▸ mem_univ i))).symm

/-- **An opposite-sign membership rival may have to change arbitrarily many rows.**
On a roster of $2k+2$ rows, permit just the identity cell and the cyclic
successor in each row. The full rotation changes sign and is legal. Every
legal opposite-sign rival to the identity equals that rotation, so no
proper subset of the rows witnesses the ambiguity, even with zero query
costs. This holds for every natural $k$, including zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, adaptive input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies Boolean input
queries. The unbounded support examples are local. Proved here. -/
theorem large (k : ℕ) :
    let p := finRotate (2*k+2)
    sign p ≠ 1 ∧ (∀ i, p i ≠ i) ∧
      ∀ g : Perm (Fin (2*k+2)), (∀ i, g i=i ∨ g i=p i) → sign g ≠ 1 → g=p := by
  intro p; have cycle : p.IsCycle := isCycle_finRotate_of_le (by omega)
  have full : p.supportFinset=univ := support_finRotate_of_le (by omega)
  refine ⟨?_,fun i => mem_supportFinset_iff.mp (full ▸ mem_univ i),rigid p cycle full⟩
  rw [cycle.sign,full,card_univ,Fintype.card_fin,show 2*k+2=2*(k+1) by omega,pow_mul]
  simp

end SignAudit
