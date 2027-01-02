/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import CSLibExt.Complexity.BooleanFunctions.OSSS
import Mathlib.Tactic

/-! # Offline mixtures for finite randomized query trees -/

@[expose] public section
namespace CoinTree

open StatMech.OSSS (DecisionTree)

/-- **A query tree with internal, input-independent coin choices.**
An additional node chooses its first child with probability $p$; the stored rational lies
in the unit interval. Coin operations do not count as input probes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.2, discussion before Definition 11.13, p. 215,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This models the internal randomness
before compilation into a distribution. -/
inductive Random (I : Type*) where
  | leaf (b : Bool) | ask (i : I) (lo hi : Random I)
  | coin (p : ℚ) (nonneg : 0 ≤ p) (bounded : p ≤ 1) (lo hi : Random I)

/-- **Read the realized answer and probe count through a payoff.**
For a deterministic `DecisionTree`, a node `node i t f` reads input bit `i`, adds one to the
count and continues in `t` if the bit is `true` and in `f` otherwise; at a leaf the payoff is
applied to the leaf's answer and the current count. Only the branch selected by the input
contributes to that input's cost.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.2, discussion before Definition 11.13, p. 215,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This scores one deterministic query
tree as in the expected-cost definition. -/
def observe {I : Type*} (x : I → Bool) (pay : Bool → Nat → ℚ) : DecisionTree I → Nat → ℚ
  | .leaf b,k => pay b k
  | .node i t f,k => if x i then observe x pay t (k+1) else observe x pay f (k+1)

/-- **Expected payoff of the internal-coin execution.**
The payoff can examine both the final bit and the accumulated query count. A random branch
uses the specified convex combination; a query increments the counter only on that path.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.2, discussion before Definition 11.13, p. 215,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Using arbitrary payoffs refines the
fixed-input expected cost in the source. -/
def value {I : Type*} (x : I → Bool) (pay : Bool → Nat → ℚ) : Random I → Nat → ℚ
  | .leaf b,k => pay b k
  | .ask i a b,k => if x i then value x pay b (k+1) else value x pay a (k+1)
  | .coin p _ _ a b,k => p*value x pay a k+(1-p)*value x pay b k

private def scale {A : Type*} (p : ℚ) (l : List (ℚ × A)) := l.map fun (w,a) => (p*w,a)

/-- **Pre-sample a complete deterministic query tree.**
The output is a weighted list of `DecisionTree`s. At a coin node concatenate the two scaled
mixtures. At a query node `ask i lo hi` use the Cartesian product of the two child mixtures,
emitting `node i r l` with weight `u * v` for each `(u, l)` compiled from `lo` and `(v, r)`
compiled from `hi` (the `true` child comes first), so that both branches have already been
selected before any input is known. Identical trees may appear several times and their weights add.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.2, discussion before Definition 11.13, p. 215,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the explicit finite
construction for the distribution-on-trees model. -/
@[no_expose] def compile {I : Type*} : Random I → List (ℚ × DecisionTree I)
  | .leaf b => [(1,.leaf b)]
  | .coin p _ _ a b => scale p (compile a) ++ scale (1-p) (compile b)
  | .ask i a b => (compile a).flatMap fun (u,l) => (compile b).map fun (v,r) => (u*v,.node i r l)

/-- **Sum a payoff against a finite weighted list.**
Repeated outcomes contribute their separate weights.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.2, discussion before Definition 11.13, p. 215,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This operation evaluates the offline
distribution. -/
def avg {A : Type*} (l : List (ℚ × A)) (f : A → ℚ) := (l.map fun (w,a) => w*f a).sum
private theorem constant {A : Type*} (l : List (ℚ × A)) (c : ℚ) :
    avg l (fun _ => c) = (l.map Prod.fst).sum*c := by
    induction l with | nil => simp [avg] | cons a l ih => simpa [avg,add_mul] using ih
private theorem app {A : Type*} (l r : List (ℚ × A)) (f : A → ℚ) :
    avg (l++r) f = avg l f+avg r f := by
  simp [avg]

private theorem scaled {A : Type*} (p : ℚ) (l : List (ℚ × A)) (f : A → ℚ) :
    avg (scale p l) f = p*avg l f := by
  induction l with
  | nil => simp [scale,avg]
  | cons a l ih => simpa [scale,avg,mul_add,mul_assoc] using ih
private theorem cross {A B C : Type*} (l : List (ℚ × A)) (r : List (ℚ × B))
    (g : A → B → C) (f : C → ℚ) :
    avg (l.flatMap fun (u,a) => r.map fun (v,b) => (u*v,g a b)) f =
      avg l (fun a => avg r (fun b => f (g a b))) := by
  have inner (u : ℚ) (a : A) (z : List (ℚ × B)) :
      avg (z.map fun (v,b) => (u*v,g a b)) f = u*avg z (fun b => f (g a b)) := by
    induction z with
    | nil => simp [avg]
    | cons h z ih => simpa [avg,mul_add,mul_assoc] using ih
  induction l with
  | nil => simp [avg]
  | cons a l ih =>
    rw [List.flatMap_cons,app,ih]; cases a with | mk u a =>
      change avg _ f + _ = u * _ + _
      rw [inner]; rfl

/-- **Compilation preserves the full answer and query-count distribution on every input.**
The emitted weights sum to one and are nonnegative. Averaging any rational payoff on the
answer and final probe count of the deterministic trees agrees with online evaluation,
including for nonzero starting counts. Indicator payoffs recover each joint probability.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §11.2, discussion before Definition 11.13, p. 215,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the model equivalence.
This identity also records exact costs. -/
theorem mixture {I : Type*} (t : Random I) :
    (∀ w d, (w,d) ∈ compile t → 0 ≤ w) ∧ ((compile t).map Prod.fst).sum=1 ∧
    ∀ x pay k, avg (compile t) (fun d => observe x pay d k) = value x pay t k := by
  induction t with
  | leaf b => simp [compile,avg,observe,value]
  | coin p hp hq a b ia ib =>
    constructor
    · intro w d h; simp only [compile,List.mem_append,scale,List.mem_map] at h
      rcases h with ⟨⟨u,l⟩,m,e⟩|⟨⟨u,l⟩,m,e⟩ <;> cases e
      · exact mul_nonneg hp (ia.1 _ _ m)
      · exact mul_nonneg (sub_nonneg.mpr hq) (ib.1 _ _ m)
    constructor
    · have v := app (scale p (compile a)) (scale (1-p) (compile b)) (fun _ => 1)
      rw [scaled,scaled] at v
      simpa [compile,constant,ia.2.1,ib.2.1] using v
    · intro x pay k; rw [compile,app,scaled,scaled,ia.2.2,ib.2.2,value]
  | ask i a b ia ib =>
    constructor
    · intro w d h; simp only [compile,List.mem_flatMap,List.mem_map] at h
      obtain ⟨⟨u,l⟩,hl,⟨v,r⟩,hr,e⟩ := h; cases e; exact mul_nonneg (ia.1 _ _ hl) (ib.1 _ _ hr)
    constructor
    · have v := cross (compile a) (compile b) (fun l r => DecisionTree.node i r l) (fun _ => 1)
      simp_rw [constant] at v; simpa [compile,ia.2.1,ib.2.1] using v
    · intro x pay k; rw [compile,cross (g := fun l r => DecisionTree.node i r l)]; cases e : x i <;>
        simp [observe,value,e,constant,ia.2.1,ib.2.1,ia.2.2,ib.2.2]

end CoinTree
