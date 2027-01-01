/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Notation

/-!
# The cycle models with alternating agents

For a positive even integer $n$, the epistemic model $C_n$ has the $5n$ worlds $a_1, \dots, a_{5n}$,
two agents $A$ and $B$ and two atoms $p$ and $q$. For $1 \le k \le 5n/2$, agent $A$ links
$a_{2k-1}$ with $a_{2k}$ and agent $B$ links $a_{2k}$ with $a_{2k+1}$, with indices read modulo
$5n$, and both relate each world to itself; $p$ fails exactly at $a_1$ and $a_{2n+1}$ and $q$
holds exactly at $a_{4n+1}$.

## Main definitions

* `Cslib.Epistemic.cycleModel`: the model $C_n$.

## Implementation notes

The world $a_i$ is the element of `Fin (5 * n)` with value $i - 1$; agents and atoms are `Fin 2`.
`cycleModel n hn he` takes the hypotheses $n > 0$ and $n$ even; the construction uses only $n > 0$.

Related: `Cslib.Epistemic.muddy`.

## References

* [A. Baltag, L. S. Moss and S. Solecki, *Logics for Epistemic Actions: Completeness,
  Decidability, Expressivity* (Section 3.2, pp. 111–112)][baltag2023logics] (not read; unverified)
-/

@[expose] public section

namespace Cslib
namespace Epistemic

/-- **The cycle models with alternating agents.** Let $A$ and $B$ be two distinct agents and $p$
and $q$ two distinct atoms. For a positive even integer $n$, the epistemic model $C_n$ over the
atoms $p$, $q$ and the agents $A$, $B$ has the $5n$ worlds $a_1, \dots, a_{5n}$, with indices read
modulo $5n$, so that $a_{5n+1} = a_1$. Its accessibility relation $R_A$ relates each world to
itself and, for $1 \le k \le 5n/2$, the worlds $a_{2k-1}$ and $a_{2k}$ to each other; its
accessibility relation $R_B$ relates each world to itself and, for $1 \le k \le 5n/2$, the worlds
$a_{2k}$ and $a_{2k+1}$ to each other. The atom $p$ is true at every world except $a_1$ and
$a_{2n+1}$, and the atom $q$ is true only at $a_{4n+1}$.

Source: [A. Baltag, L. S. Moss and S. Solecki, *Logics for Epistemic Actions: Completeness,
Decidability, Expressivity* (Section 3.2, pp. 111–112)][baltag2023logics] (not read; unverified). -/
def cycleModel (n : ℕ) (hn : 0 < n) (_he : Even n) : Model (Fin (5 * n)) (Fin 2) (Fin 2) where
  rel i w v :=
    if i = 0 then
      w = v ∨ ∃ k, 1 ≤ k ∧ k ≤ 5 * n / 2 ∧
        ((w.val = 2 * k - 2 ∧ v.val = 2 * k - 1) ∨ (w.val = 2 * k - 1 ∧ v.val = 2 * k - 2))
    else
      w = v ∨ ∃ k, 1 ≤ k ∧ k ≤ 5 * n / 2 ∧
        ((w.val = 2 * k - 1 ∧ v.val = 2 * k % (5 * n)) ∨
          (w.val = 2 * k % (5 * n) ∧ v.val = 2 * k - 1))
  valuation w a := if a = 0 then w.val ≠ 0 ∧ w.val ≠ 2 * n else w.val = 4 * n
  nonempty_world := ⟨⟨0, by omega⟩⟩

end Epistemic
end Cslib
