/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Sipser
public import Mathlib.Data.Fintype.Pi

/-!
# Average-case depth hierarchy for constant-depth circuits
-/

@[expose] public section

namespace Cslib.Complexity

open Circuits Classes

/-- **Average-case depth hierarchy.** There are absolute constants $c,\varepsilon>0$.
For bottom fan-in $m$ and depth $d$, let $n$ be the product of the balanced Sipser fan-ins.
Suppose $2\le d\le c\sqrt{\log_2 n}/\log_2\log_2 n$. An unbounded fan-in AND/OR circuit
on the $n$ bits and their negations, with at most $2^{n^{1/(6(d-1))}}$ gates, agrees with
the read-once monotone Sipser formula on at most $(1/2+n^{-\varepsilon/d})2^n$ inputs if
any of the following holds:

* its depth is at most $d-1$;
* its depth is $d$ and each bottom gate (level $d-1$ from the output) has fan-in at most
  $\log_2 n/(10(d-1))$;
* its depth is $d$ and it alternates with the opposite pattern: AND at the root for even $d$,
  OR for odd $d$, and the gate type switches at each step towards the inputs.

Literals cost no gates or depth. Depth counts the gates on a longest path from the output,
including a nullary AND or OR if present. A gate can occur at more than one level; each
level condition ranges over all paths from the output. The bound counts assignments to
the $n$ bits, not to the $2n$ literal wires independently.
For $n=0,1,2$ the depth range is empty (real log at zero and division by zero return zero).

Source: ATLAS, *Average-case depth hierarchy for constant-depth circuits*, “Theorem” and
“Circuits”, crediting [B. Rossman, R. A. Servedio and L.-Y. Tan, *An Average-Case Depth
Hierarchy Theorem for Boolean Circuits* (FOCS 2015, arXiv:1504.03398v1, §1 main theorem,
§1.2 first and second main lower bounds, §5.2 circuit conventions, §6 equations (1)–(4)
and §7.1 parameters)][rossman2015average] (not read; unverified). -/
public theorem_wanted average_case_depth_hierarchy :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ m d : ℕ, 2 ≤ d →
      let ws := Sipser.fanIns m d
      let n := ws.prod
      (d : ℝ) ≤ c * Real.sqrt (Real.logb 2 n) / Real.logb 2 (Real.logb 2 n) →
      ∀ C : Circuit acSignature (n + n) 1,
        (∀ j : Fin C.size, match (C.program.lines j).op with
          | .and _ | .or _ => True
          | _ => False) →
        (C.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / (6 * ((d : ℝ) - 1)))) →
        (C.depth ≤ d - 1 ∨ C.depth = d ∧
          ((∀ j, C.GateAtLevel (d - 1) j →
            (acSignature.Arity (C.program.lines j).op : ℝ) ≤ Real.logb 2 n / (10 * ((d : ℝ) - 1))) ∨
          (∀ k j, C.GateAtLevel k j → match (C.program.lines j).op with
            | .and _ => (d - k) % 2 = 0
            | .or _ => (d - k) % 2 = 1
            | _ => False))) →
        ((Finset.univ.filter fun x : Fin n → Bool =>
          C.eval acInterpretation (Fin.addCases x (fun i => !x i)) 0 = Sipser.eval ws x).card : ℝ) ≤
          (1 / 2 + (n : ℝ) ^ (-ε / d)) * 2 ^ n

end Cslib.Complexity
