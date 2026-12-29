/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ACGateBridge
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# The balanced Sipser function

A list of fan-ins specifies all the branching in a regular read-once formula. Its product
is the number of inputs. The gate levels of a competing circuit are counted from the output,
whereas `Circuit.depth` counts gates along a longest path from the output.
-/

@[expose] public section

namespace Cslib.Circuits

/-- Gate `j` occurs at level `k` if some path of `k` argument edges from the sole output
ends at `j`. The output gate is at level zero. A shared gate can occur at several levels
unless the circuit is layered. -/
def Circuit.GateAtLevel {σ : Signature} {n : ℕ} (C : Circuit σ n 1) (k : ℕ) (j : Fin C.size) :
    Prop :=
  Relation.RelatesInSteps (fun u v : Wire n C.size =>
    ∃ i : Fin C.size, u = .gate i ∧ ∃ a, (C.program.lines i).wires a = v)
    (C.outputs 0) (.gate j) k

end Cslib.Circuits

namespace Cslib.Complexity.Sipser

open Classes

/-- **Balanced Sipser fan-ins**, ordered from root to inputs. For depth $d=r+2$, put
$w=\lfloor m2^m/\log_2 e\rfloor$, $p=2^{-m}$, $q=2^{-m/2}$ and
$\lambda=(\log_2 w)^{3/2}/w^{5/4}$. Start at $t_{d-1}=(p-\lambda)/q$ and apply
$t\mapsto ((1-t)^{qw}-\lambda)/q$ exactly $r$ times to obtain $t_1$. The first fan-in
is the least natural number $a$ with $(1-t_1)^{qa}\le 1/2$; it is followed by $r$ copies
of $w$ and finally $m$. An empty set of candidates gives zero by convention, hence zero
inputs. Depths zero and one give the empty list and the singleton $[m]$, respectively.

Source: ATLAS, *Average-case depth hierarchy for constant-depth circuits*, “Balanced Sipser
function”, crediting [B. Rossman, R. A. Servedio and L.-Y. Tan, *An Average-Case Depth
Hierarchy Theorem for Boolean Circuits* (FOCS 2015, arXiv:1504.03398v1, §6, equations (1)–(4),
and §7.1)][rossman2015average] (not read; unverified). -/
noncomputable def fanIns (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => [m]
  | r + 2 =>
    let w := ⌊(m : ℝ) * 2 ^ m / Real.logb 2 (Real.exp 1)⌋₊
    let p := (2 : ℝ) ^ (-(m : ℝ))
    let q := (2 : ℝ) ^ (-(m : ℝ) / 2)
    let lam := Real.logb 2 w ^ (3 / 2 : ℝ) / (w : ℝ) ^ (5 / 4 : ℝ)
    let step := fun t : ℝ => ((1 - t) ^ (q * w) - lam) / q
    let t₁ := step^[r] ((p - lam) / q)
    let w₀ := sInf {a : ℕ | (1 - t₁) ^ (q * a) ≤ 1 / 2}
    w₀ :: (List.replicate r w ++ [m])

/-- **Read-once alternating formula** with fan-ins `ws` from top to bottom. An empty list
reads one bit. At each gate the input bits split into consecutive disjoint blocks, one for
each child, via the bijection `finProdFinEquiv`. The gate is AND for odd remaining depth
and OR for even remaining depth, so the bottom gates are AND. Empty AND and OR evaluate to
true and false respectively. Taking `ws = fanIns m d` gives the balanced Sipser function.

Source: ATLAS, *Average-case depth hierarchy for constant-depth circuits*, “Balanced Sipser
function”, crediting [B. Rossman, R. A. Servedio and L.-Y. Tan, *An Average-Case Depth
Hierarchy Theorem for Boolean Circuits* (FOCS 2015, arXiv:1504.03398v1, §6,
equations (1)–(4))][rossman2015average] (not read; unverified). -/
def eval : (ws : List ℕ) → (Fin ws.prod → Bool) → Bool
  | [], x => x ⟨0, by simp⟩
  | w :: ws, x =>
    let children : Fin w → Bool := fun i =>
      eval ws fun j => x ((finProdFinEquiv (i, j)).cast List.prod_cons.symm)
    if ws.length % 2 = 0 then acInterpretation (.and w) children
    else acInterpretation (.or w) children

end Cslib.Complexity.Sipser
