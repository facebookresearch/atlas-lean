/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Relation
public import CSLibExt.ComputerScience.ThresholdAtomGadget

@[expose] public section

namespace WantedExt.ComputerScience.ThresholdAtomCoverabilityWanted

open scoped BigOperators
open Cslib.ComputerScience.ThresholdAtomGadget

/-- **Coverability in a threshold-automaton atom gadget.** For $X\in\mathbb N^n$ and
$Y\in\mathbb N^m$, the atom $A(X,Y)$ holds if and only if parameters can be chosen
with $t=Y$ and $z>0$ so that a finite run puts a process at $c_A$. Initially all $z$
processes are at $a_A$ and $v_A=0$. A process moving from $a_A$ to $b_A$ may increment
$v_A$ by one or leave it unchanged. A process moving from $b_A$ to $c_A$ leaves $v_A$
unchanged and requires both $v_A=X_jd_A$ and $v_A=t_k$ for a divisibility atom, or
both $v_A=f(X,t)$ and $v_A\bowtie g(X,t)$ for a comparison atom. These are the only
moves, and the chosen parameters stay fixed throughout the run.

Source: A. R. Balasubramanian, “Coefficient Synthesis for Threshold Automata,” ATVA
(2022), doi:10.1007/978-3-031-19135-0_9; extended version arXiv:2304.08917v3,
§3.2.1, Figures 3–4 and Lemma 3.7. -/
theorem_wanted atom_holds_iff_coverable {n m : ℕ} (A : Atom n m)
    (X : Fin n → ℕ) (Y : Fin m → ℕ) :
    let evalAt (f : AffineForm n m) (t : Fin m → ℕ) : ℕ :=
      f.constTerm + (∑ j, f.xCoeff j * X j) + (∑ k, f.yCoeff k * t k)
    let test (op : Cslib.Probability.Cmp) (u w : ℕ) : Prop :=
      match op with
      | .lt => u < w
      | .le => u ≤ w
      | .eq => u = w
      | .ge => u ≥ w
      | .gt => u > w
    -- The first three coordinates count processes; the fourth is the shared counter.
    let fire (G : ℕ → Prop) (src dst : ℕ × ℕ × ℕ × ℕ) : Prop :=
      let (a, b, c, v) := src
      (0 < a ∧
        (dst = (a - 1, b + 1, c, v + 1) ∨ dst = (a - 1, b + 1, c, v))) ∨
        (0 < b ∧ G v ∧ dst = (a, b - 1, c + 1, v))
    let covers (z : ℕ) (G : ℕ → Prop) : Prop :=
      ∃ a b c v : ℕ,
        Relation.ReflTransGen (fire G) (z, 0, 0, 0) (a, b, c, v) ∧ 0 < c
    (match A with
     | .divides j k => X j ∣ Y k
     | .cmp f op g => test op (evalAt f Y) (evalAt g Y)) ↔
      ∃ (t : Fin m → ℕ) (z : ℕ), t = Y ∧ 0 < z ∧
        (match A with
         | .divides j k => ∃ d : ℕ, covers z (fun v => v = X j * d ∧ v = t k)
         | .cmp f op g => covers z (fun v => v = evalAt f t ∧ test op v (evalAt g t)))

end WantedExt.ComputerScience.ThresholdAtomCoverabilityWanted
