/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Computability.PartrecCode
public import Mathlib.Order.RelClasses
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

namespace WantedExt.TheoryOfComputation.ComputableWellOrderIndicesWanted

open Nat.Partrec.Code

/-- **Indices of computable well-orders.** The pair $(W, \|\cdot\|)$ where $W$ is the set of
indices $e$ of binary partial computable functions $\varphi_e$ such that $\varphi_e$ is total,
$i \le_e j$ implies both $i \le_e i$ and $j \le_e j$, and $\le_e$ is a non-strict
well-ordering of the field $D_e = \{i : i \le_e i\}$, where $i \le_e j$ means
$\varphi_e(i, j) = 0$. The well-order condition is stated through the strict part of $\le_e$
on $D_e$. The field may be empty or finite. For $e \in W$, $\|e\|$ is the order type of
$(D_e, \le_e)$. Indices of partial functions and of ill-founded orders are not in $W$.

Source: Y. N. Moschovakis, *Hyperarithmetical Sets*, author's 9 November 2016 version
(https://www.math.ucla.edu/~ynm/papers/hyp.pdf), §3E and App 9. -/
def_wanted computableWellOrderIndices : { p : Set ℕ × (ℕ → Ordinal) //
  (∀ e, e ∈ p.1 ↔
    (∀ i j, (eval (ofNatCode e) (Nat.pair i j)).Dom) ∧
    (∀ i j, 0 ∈ eval (ofNatCode e) (Nat.pair i j) →
      (0 ∈ eval (ofNatCode e) (Nat.pair i i)) ∧
      (0 ∈ eval (ofNatCode e) (Nat.pair j j))) ∧
    IsWellOrder { x // 0 ∈ eval (ofNatCode e) (Nat.pair x x) }
      (fun a b => 0 ∈ eval (ofNatCode e) (Nat.pair a.val b.val) ∧ a.val ≠ b.val)) ∧
  ∀ e (he : e ∈ p.1),
    ∃ wo : IsWellOrder { x // 0 ∈ eval (ofNatCode e) (Nat.pair x x) }
      (fun a b => 0 ∈ eval (ofNatCode e) (Nat.pair a.val b.val) ∧ a.val ≠ b.val),
    p.2 e = @Ordinal.type _ _ wo }

end WantedExt.TheoryOfComputation.ComputableWellOrderIndicesWanted
