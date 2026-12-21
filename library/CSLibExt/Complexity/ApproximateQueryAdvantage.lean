/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import CSLibExt.Complexity.BooleanFunctions.OSSS

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

open BooleanCube
private def clean {n} : DecisionTree (Fin n) → Prop
  | .leaf _ => True
  | .node i l r => clean l ∧ clean r ∧ ∀ x, i ∉ l.queried x ∧ i ∉ r.queried x
private lemma skip {n} (T : DecisionTree (Fin n)) (i : Fin n) (x : BoolCube n)
    (free : i ∉ T.queried x) :
    T.eval (flipCoord x i)=T.eval x ∧ T.queried (flipCoord x i)=T.queried x := by
  induction T with
  | leaf _ => exact ⟨rfl,rfl⟩
  | node j l r L R =>
    have ne : j ≠ i := by intro eq; subst j; simp [queried] at free
    cases b : x j <;> simp only [queried,b,Bool.false_eq_true,↓reduceIte,mem_insert,not_or] at free
    · simpa [eval,queried,ne,b] using And.intro (R free.2).1 (congrArg (insert j) (R free.2).2)
    · simpa [eval,queried,ne,b] using And.intro (L free.2).1 (congrArg (insert j) (L free.2).2)
private def loss (b c : Bool) : ℝ := if b=c then 0 else 1
private lemma triangle (a b c : Bool) : loss a c ≤ loss a b+loss b c := by
  cases a <;> cases b <;> cases c <;> norm_num [loss]
private noncomputable def err {n} (T : DecisionTree (Fin n)) (f : BoolCube n → Bool) :=
  𝔼 x,loss (T.eval x) (f x)
private noncomputable def infl {n} (f : BoolCube n → Bool) (i : Fin n) :=
  𝔼 x,loss (f (flipCoord x i)) (f x)
private noncomputable def charge {n} (T : DecisionTree (Fin n)) (f : BoolCube n → Bool)
    (x : BoolCube n) :=
  ∑ i ∈ T.queried x,infl f i
private lemma node_err {n} (l r : DecisionTree (Fin n)) (i : Fin n) (f : BoolCube n → Bool)
    (free : ∀ x, i ∉ l.queried x ∧ i ∉ r.queried x) :
    err l f+err r f ≤ 2*err (.node i l r) f + infl f i := by
  let T := DecisionTree.node i l r
  have eq x : loss (l.eval x) (f x)+loss (r.eval x) (f x) =
      loss (T.eval x) (f x)+loss (T.eval (flipCoord x i)) (f x) := by
    cases b : x i <;> simp [T,eval,b,(skip l i x (free x).1).1,(skip r i x (free x).2).1,add_comm]
  have le x := triangle (T.eval (flipCoord x i)) (f (flipCoord x i)) (f x)
  have avg := expect_le_expect (s := univ) (fun x _ => le x)
  rw [expect_add_distrib,expect_comp_flipCoord (fun x => loss (T.eval x) (f x))] at avg
  dsimp only [err]; rw [← expect_add_distrib]; simp_rw [eq,expect_add_distrib]
  dsimp only [T,infl] at *; linarith
private lemma node_charge {n} (l r : DecisionTree (Fin n)) (i : Fin n) (f : BoolCube n → Bool)
    (free : ∀ x, i ∉ l.queried x ∧ i ∉ r.queried x) :
    2*(𝔼 x,charge (.node i l r) f x) = 2*infl f i + (𝔼 x,charge l f x)+(𝔼 x,charge r f x) := by
  let T := DecisionTree.node i l r
  have e (x : BoolCube n) : charge T f x+charge T f (flipCoord x i) =
      2*infl f i+charge l f x+charge r f x := by
    cases b : x i <;> simp [T,charge,queried,b,(skip l i x (free x).1).2,
      (skip r i x (free x).2).2,free,sum_insert] <;> ring
  have avg := expect_congr (s := univ) rfl fun x _ => e x
  simp only [expect_add_distrib,expect_comp_flipCoord,Fintype.expect_const] at avg
  change 2*(𝔼 x,charge T f x) = _; linarith

/-- **A query tree's advantage over the best constant predictor.**
Take a deterministic tree on $n$ independent fair bits that never asks for a bit again below
its first query on that path. Its Boolean target $f$ need not agree with the tree output.
Let $b$ be the smaller of the two target-label probabilities and $e$ the tree's error rate.
Then $2(b-e)$ is at most the expected sum, over distinct positions read on the run, of the
probabilities that flipping those positions changes $f$ on a fresh uniform input.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 8.46(a–c), p. 243, asks for an approximate-tree inequality related
to OSSS and the decision-tree process on pp. 232–235. The stated best-constant advantage bound
for the deterministic read-once-path uniform binary case is proved here. -/
theorem approximate_query_advantage {n} (T : DecisionTree (Fin n)) (f : BoolCube n → Bool) :
    let once := T.rec (fun _ => True) (fun i l r L R =>
      L ∧ R ∧ ∀ x, i ∉ l.queried x ∧ i ∉ r.queried x)
    let miss := fun (a b : Bool) => if a=b then (0:ℝ) else 1
    once → 2*(min (𝔼 x,miss true (f x)) (𝔼 x,miss false (f x)) - 𝔼 x, miss (T.eval x) (f x)) ≤
      𝔼 x, ∑ i ∈ T.queried x, (𝔼 y, miss (f (flipCoord y i)) (f y)) := by
  intro once miss ok
  have norm (t : DecisionTree (Fin n)) :
      (t.rec (fun _ => True) (fun i l r L R =>
      L ∧ R ∧ ∀ x, i ∉ l.queried x ∧ i ∉ r.queried x)) = clean t := by
    induction t <;> simp_all [clean]
  rw [show once=clean T from norm _] at ok
  let base := min (𝔼 x,loss true (f x)) (𝔼 x,loss false (f x))
  change 2*(base-err T f) ≤ 𝔼 x,charge T f x
  clear once miss norm
  induction T with
  | leaf b => cases b <;> simp [err,eval,charge,queried,base,min_def] <;> split_ifs <;> linarith
  | node i l r L R =>
    rcases ok with ⟨cl,cr,free⟩
    linarith only [L cl,R cr,node_err l r i f free,node_charge l r i f free]

end StatMech.OSSS.DecisionTree
