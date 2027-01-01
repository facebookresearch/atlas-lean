/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Part
public import MathlibExt.Computability.ThreeCounterMachine

public section

namespace WantedExt.Logic.DeterministicThreeCounterMachinesWanted

/-- **Deterministic three-counter machines.** Let a finite program on a finite state set
$Q$ have at most one instruction at each state, with $q_F$ the unique state having none.
Every nonfinal configuration has a unique successor. The runs and the computed partial
function $f:\mathbb{N}\rightharpoonup\mathbb{N}$ are uniquely determined as follows.
The configuration at time $k$ in the run from $s$ is $t$ exactly when $k$ successive
instruction steps take $s$ to $t$. On input $x$, the run starts at
$\langle q_S,x,0,0\rangle$, and $f(x)=y$ exactly when it reaches $q_F$ with $y$ in
register $\mathsf{a}$. The value $f(x)$ is undefined exactly when this run can perform
$k$ steps for every $k\in\mathbb{N}$.

Source: S. L. Kuznetsov, “Commutative action logic”, arXiv:2102.11639v1, §3.1, pp. 8–9. -/
theorem_wanted existsUnique_run_and_output
    {Q : Type*} [Finite Q] (qS qF : Q) (program : Finset (Q × Instruction Q))
    (hdet : ∀ (p : Q) (i j : Instruction Q),
      (p, i) ∈ program → (p, j) ∈ program → i = j)
    (hfinal : ∀ p : Q, (¬ ∃ i : Instruction Q, (p, i) ∈ program) ↔ p = qF) :
    let C := Q × (Fin 3 → ℕ)
    let step : C → C → Prop := fun s t =>
      ∃ i : Instruction Q, (s.1, i) ∈ program ∧
        t = (match i with
          | .inc r q =>
            (q, fun j => if j = r then s.2 r + 1 else s.2 j)
          | .jzdec r q₀ q₁ =>
            if s.2 r = 0 then (q₀, s.2)
            else (q₁, fun j => if j = r then s.2 r - 1 else s.2 j))
    let start : ℕ → C := fun x => (qS, fun r => if r = 0 then x else 0)
    (∀ s : C, s.1 ≠ qF → ∃! t : C, step s t) ∧
      ∃! σ : (C → ℕ → Option C) × (ℕ → Part ℕ),
        let run := σ.1
        let f := σ.2
        (∀ (s : C) (k : ℕ) (t : C), run s k = some t ↔
          ∃ γ : ℕ → C, γ 0 = s ∧ γ k = t ∧
            ∀ j : ℕ, j < k → step (γ j) (γ (j + 1))) ∧
        (∀ x y : ℕ, y ∈ f x ↔
          ∃ (k : ℕ) (v : Fin 3 → ℕ),
            run (start x) k = some (qF, v) ∧ v 0 = y) ∧
        (∀ x : ℕ, (¬ (f x).Dom) ↔
          ∀ k : ℕ, ∃ t : C, run (start x) k = some t)

end WantedExt.Logic.DeterministicThreeCounterMachinesWanted
