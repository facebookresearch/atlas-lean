/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Basic

public section

namespace WantedExt.ComputerScience.QueueMachineWanted

universe u v

/-- **Queue machine.** A queue machine $M=(Q,\Sigma,\Gamma,\triangleleft,s,\delta)$ has
a finite state set $Q$, a finite queue alphabet $\Gamma$, an input alphabet
$\Sigma\subseteq\Gamma$, a marker $\triangleleft\in\Gamma\setminus\Sigma$, an initial
state $s\in Q$, and a total transition function $\delta:Q\times\Gamma\to Q\times\Gamma^*$.
Here $A^*$ consists of the finite words on $A$, including the empty word $\varepsilon$,
and juxtaposition denotes concatenation.
The finiteness assumptions on $Q$ and $\Gamma$ restrict the machines considered; the
construction does not use them.

Configurations are pairs in $Q\times\Gamma^*$. The initial configuration on input
$\gamma\in\Sigma^*$ is $(s,\gamma\triangleleft)$. There is no step from
$(q,\varepsilon)$. For $a\in\Gamma$ and $\alpha\in\Gamma^*$, if
$\delta(q,a)=(q',\beta)$, the unique successor of $(q,a\alpha)$ is $(q',\alpha\beta)$.

Source: Francesco Dagnino, Paola Giannini and Mariangiola Dezani-Ciancaglini,
“Deconfined Global Types for Asynchronous Sessions”, Logical Methods in Computer Science
19(1), article 3 (2023), Definition 5.1, p. 3:28. -/
def_wanted queueMachine
    (Q : Type u) (Γ : Type v) [_hQ : Finite Q] [_hΓ : Finite Γ]
    (inputAlphabet : Set Γ) (marker : Γ) (_hmarker : marker ∉ inputAlphabet)
    (s : Q) (δ : Q × Γ → Q × List Γ) :
    let InputWord := List {a : Γ // a ∈ inputAlphabet}
    let Config := Q × List Γ
    { M : (Set Γ × Γ × Q × (Q × Γ → Q × List Γ)) ×
          (InputWord → Config) × (Config → Config → Prop) //
      let (description, initialConfig, stepRel) := M
      description = (inputAlphabet, marker, s, δ) ∧
      (∀ γ : InputWord, initialConfig γ = (s, List.map Subtype.val γ ++ [marker])) ∧
      (∀ (q : Q) (target : Config), ¬ stepRel (q, []) target) ∧
      (∀ (q : Q) (a : Γ) (α : List Γ) (target : Config),
        stepRel (q, a :: α) target ↔ target = ((δ (q, a)).1, α ++ (δ (q, a)).2)) }

end WantedExt.ComputerScience.QueueMachineWanted
