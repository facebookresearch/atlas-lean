/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity.ThreeXor

open Finset
open scoped BigOperators

private abbrev Eqn (V : Type*) := (Fin 3 ↪ V) × Bool
/-- **Evaluating an exact three-variable parity equation.** Read the three distinct positions
specified by an embedding and compare the sum of their bits modulo two to the prescribed bit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, §7.3, Definition 7.24, p. 185, describes constraint scopes with distinct
variables; Example 7.32, p. 188, treats three-variable parity equations. The embedding-based
evaluator is defined here. -/
def threeXorHolds {V : Type*} (v : V → Bool) (e : (Fin 3 ↪ V) × Bool) :=
  decide (xor (xor (v (e.1 0)) (v (e.1 1))) (v (e.1 2)) = e.2)
private def liftEq {V : Type*} (e : Eqn V) : Eqn (V ⊕ Fin 3) :=
  (e.1.trans ⟨Sum.inl,Sum.inl_injective⟩,e.2)
private def fresh (V : Type*) (b : Bool) : Eqn (V ⊕ Fin 3) := (⟨Sum.inr,Sum.inr_injective⟩,b)
private lemma copies {I : Type*} (l : List I) (a : I → Bool) (c : ℕ) :
    ((List.replicate c l).flatten).countP a = c * l.countP a ∧
    ((List.replicate c l).flatten).length = c * l.length := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]

/-- **Padding a ternary parity instance for a fixed threshold.** Let $l$ be a list of $m$
equations on three distinct Boolean variables of $V$, each with a right-hand bit, and let
$k,s,t$ be natural numbers. The padded instance on $V$ together with three new variables is
the concatenation, in this order, of: $st$ copies of $l$, each equation read on the old
variables with the same right-hand bit; $s(s+t)m+t(s+2t)k$ copies of the equation on the three
new variables with right-hand side `false`; and $t(s+2t)k$ copies of that equation with
right-hand side `true`.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 7.34, p. 189, states hardness of the fixed-threshold Max-E3-Lin
approximation problem. This padding is defined here. -/
def thresholdPadding {V : Type*} (l : List ((Fin 3 ↪ V) × Bool)) (k s t : ℕ) :
    List ((Fin 3 ↪ (V ⊕ Fin 3)) × Bool) :=
  (List.replicate (s*t) (l.map fun e => (e.1.trans ⟨Sum.inl, Sum.inl_injective⟩, e.2))).flatten ++
    List.replicate (s*(s+t)*l.length + t*(s+2*t)*k) (⟨Sum.inr, Sum.inr_injective⟩, false) ++
    List.replicate (t*(s+2*t)*k) (⟨Sum.inr, Sum.inr_injective⟩, true)

/-- **A fixed threshold for ternary parity equations.** An instance is a list of equations
on three distinct Boolean variables, with either right-hand side. Fix positive integers
$s,t$; the target satisfaction fraction is $(s+t)/(s+2t)$. These fractions range over all
rationals strictly between one half and one. For any instance with $m$ equations and a
requested count $k\le m$, the padded instance `thresholdPadding` on the old variables and
three new ones has at most $[st+s(s+t)+2t(s+2t)]m$ equations. Some assignment satisfies at
least the fraction $(s+t)/(s+2t)$ of its equations precisely when some original assignment
satisfies at least $k$ equations. Constraints are counted with multiplicity, and a fraction
threshold is compared by cross multiplication.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 7.34, p. 189, states hardness of the fixed-threshold Max-E3-Lin
approximation problem. The finite padding equivalence and counts are proved here. To obtain
$a/b$ in $(1/2,1)$ with positive integer numerator and denominator, take $s=2a-b$ and $t=b-a$.
No hardness or encoding runtime theorem is claimed. -/
theorem fixed_threshold_three_xor {V : Type*} (l : List ((Fin 3 ↪ V) × Bool))
    (k s t : ℕ) (hk : k ≤ l.length) (hs : 0 < s) (ht : 0 < t) :
    (thresholdPadding l k s t).length ≤ (s*t+s*(s+t)+2*t*(s+2*t))*l.length ∧
      ((∃ v : V → Bool, k ≤ l.countP (threeXorHolds v)) ↔ ∃ w : (V ⊕ Fin 3) → Bool,
        (s+t)*(thresholdPadding l k s t).length ≤
          (s+2*t)*(thresholdPadding l k s t).countP (threeXorHolds w)) := by
  let c := s*t; let g := s*(s+t)*l.length; let pairs := t*(s+2*t)*k
  let old := (List.replicate c (l.map liftEq)).flatten
  let out := old ++ List.replicate (g+pairs) (fresh V false) ++ List.replicate pairs (fresh V true)
  have hout : thresholdPadding l k s t = out := rfl
  rw [hout]
  have len : out.length = c*l.length + g + 2*pairs := by
    simp only [out,old,List.length_append,List.length_replicate,(copies _ (fun _ => true) c).2,
      List.length_map]; omega
  have base (w : V ⊕ Fin 3 → Bool) : old.countP (threeXorHolds w) =
      c*l.countP (threeXorHolds (w ∘ Sum.inl)) := by
    rw [(copies (l.map liftEq) (threeXorHolds w) c).1,List.countP_map]; rfl
  have count (w : V ⊕ Fin 3 → Bool) : out.countP (threeXorHolds w) =
      c*l.countP (threeXorHolds (w ∘ Sum.inl)) + pairs +
        (if threeXorHolds w (fresh V false) then g else 0) := by
    have inv : threeXorHolds w (fresh V true) = !threeXorHolds w (fresh V false) := by
      exact (by decide : ∀ a : Bool, decide (a = true) = !decide (a = false)) _
    simp only [out,List.countP_append,List.countP_replicate,base,inv]; split <;> simp_all; omega
  have compare (h : ℕ) : (s+t)*(c*l.length+g+2*pairs) ≤ (s+2*t)*(c*h+pairs+g) ↔ k ≤ h := by
    have identity : (s+t)*(c*l.length+g+2*pairs) = (s+2*t)*(pairs+g)+(s+2*t)*c*k := by
      dsimp [c,g,pairs]; ring
    rw [identity,show (s+2*t)*(c*h+pairs+g) = (s+2*t)*(pairs+g)+(s+2*t)*c*h by ring,
      Nat.add_le_add_iff_left]
    exact Nat.mul_le_mul_left_iff (by dsimp [c]; positivity)
  refine ⟨?_,?_⟩
  · rw [len]; dsimp [c,g,pairs]; nlinarith [Nat.mul_le_mul_left (2*t*(s+2*t)) hk]
  · constructor
    · rintro ⟨v,hv⟩; let w : V ⊕ Fin 3 → Bool := Sum.elim v (fun _ => false)
      refine ⟨w,?_⟩; rw [len,count]
      have yes : threeXorHolds w (fresh V false) = true := rfl
      simp only [yes,ite_true]; exact (compare _).mpr hv
    · rintro ⟨w,hw⟩; change _ ≤ (s+2*t)*out.countP (threeXorHolds w) at hw; rw [len,count] at hw
      refine ⟨w ∘ Sum.inl,(compare _).mp (hw.trans (Nat.mul_le_mul_left _ ?_))⟩
      split <;> omega

end MathlibExt.Complexity.ThreeXor
