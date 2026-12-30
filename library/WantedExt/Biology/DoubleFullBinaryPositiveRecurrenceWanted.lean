/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import MathlibExt.Dynamics.PolynomialNetworks.LinkageClass

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork

open StochasticCRNRegeneration StochasticCRNNonExplosion

open scoped Classical in
/-- **Positive recurrence of double-full binary reaction networks.** The roadmap claims the
following for a finite reaction network with strictly positive rate constants. Every complex
has total count at most two and every species $s$ has its double $2s$ among the complexes.
Say a complex descends if it has a directed reaction path to a complex of count zero or one.
Suppose either all doubles descend, or there is a nonempty proper selection of linkage classes
(connected components ignoring arrow directions) such that:

* Each selected class is weakly reversible (each reaction has a return path) and consists
  entirely of complexes of count two. Two species occurring in that class, possibly the same
  species twice, have a sum which is a complex of the network and descends. The sum need not
  belong to the selected class.
* Every double outside the selected classes descends.

Use the stochastic mass-action chain on nonnegative molecule counts: each reaction fires at
its rate constant times the product of the falling factorials for its reactant counts (zero
for insufficient molecules), consuming the reactants and adding the products. Let $C$ consist
of the states from which every state reachable by positive-probability steps can reach back,
that is, the union of closed irreducible components. Each state in $C$ is positive recurrent:
it is absorbing or has finite mean time to return after leaving. From any state the mean time
to enter $C$ is finite. Both times use elapsed time at jump epochs, not the number of steps;
a missing hit costs infinity, and entry from inside costs zero. Self-steps, including the
rate-one padding at zero total rate, do not count as departures. With no species the sole
state is absorbing.

Source: ATLAS roadmap, *Positive recurrence of double-full binary reaction networks*
(Setting, Statement and Extension paragraphs), which attributes these claims to
[D. F. Anderson and J. Kim, *Some Network Conditions for Positive Recurrence of
Stochastically Modeled Reaction Networks* (arXiv:1710.11263,
Theorems 2.2 and 5.4)][andersonKimDoubleFull] (not read; unverified). -/
theorem_wanted doubleFullBinary_positiveRecurrent {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (hκ : ∀ r, 0 < κ r) :
    let unit : S → S → ℕ := fun s t => if t = s then 1 else 0
    let double := fun s => unit s + unit s
    let size := fun y : S → ℕ => ∑ s, y s
    let descends := fun y => ∃ z, Relation.ReflTransGen N.Reacts y z ∧ size z ≤ 1
    let occurs := fun (L : N.linkageGraph.ConnectedComponent) (s : S) =>
      ∃ y ∈ L.supp, 0 < y.val s
    let extension := ∃ A : Set N.linkageGraph.ConnectedComponent,
      A.Nonempty ∧ A ≠ Set.univ ∧
      (∀ L ∈ A, (N.linkageClassNetwork L).IsWeaklyReversible ∧
        (∀ y ∈ L.supp, size y.val = 2) ∧
        ∃ s t, occurs L s ∧ occurs L t ∧ unit s + unit t ∈ N.complexes ∧
          descends (unit s + unit t)) ∧
      ∀ s, (∃ L ∈ A, ∃ y ∈ L.supp, y.val = double s) ∨ descends (double s)
    (∀ y ∈ N.complexes, size y ≤ 2) → (∀ s, double s ∈ N.complexes) →
    ((∀ s, descends (double s)) ∨ extension) →
    let M := massAction N κ fun r => (hκ r).le
    let reaches := Relation.ReflTransGen (fun x y => 0 < M.jumpPMF x y)
    let closed := fun x => ∀ y, reaches x y → reaches y x
    (∀ x, closed x → (∀ y, 0 < M.jumpPMF x y → y = x) ∨
      (∫⁻ ω, ⨅ (n : ℕ) (_ : ctmcJumpChain x ω n = x ∧
          ∃ j < n, ctmcJumpChain x ω j ≠ x), ENNReal.ofReal (M.jumpTime x ω n)
        ∂M.inputMeasure) < ∞) ∧
    ∀ x, (∫⁻ ω, ⨅ (n : ℕ) (_ : closed (ctmcJumpChain x ω n)),
      ENNReal.ofReal (M.jumpTime x ω n) ∂M.inputMeasure) < ∞

-- With no species, even the initial epoch must count towards entry, not towards return.
example (N : ReactionNetwork (Fin 0) (Fin 0)) (κ : Fin 0 → ℝ) (hκ : ∀ r, 0 < κ r) :
    (doubleFullBinary_positiveRecurrent N κ hκ).Stmt := by
  dsimp only [ProofWanted.Stmt]
  intro _ _ _
  constructor
  · exact fun _ _ => Or.inl fun _ _ => Subsingleton.elim _ _
  · intro x
    refine lt_of_le_of_lt (b := 0) ?_ ENNReal.zero_lt_top
    rw [← lintegral_zero (μ := (massAction N κ fun r => (hκ r).le).inputMeasure)]
    apply lintegral_mono
    intro ω
    refine iInf_le_of_le 0 (iInf_le_of_le ?_ ?_)
    · intro y _
      exact (Subsingleton.elim y (ctmcJumpChain x ω 0)) ▸ Relation.ReflTransGen.refl
    · simp [StochasticCRN.jumpTime, JumpHold.jumpTime]

end MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork
