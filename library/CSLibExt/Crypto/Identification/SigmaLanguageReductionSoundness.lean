/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Identification.SigmaLanguageReduction.Basic
import CSLibExt.Crypto.Framework.Averaging

/-!
# Language reductions transfer soundness of Sigma protocols

Forward preservation of valid statement–witness pairs transfers completeness and, for finite
nonempty uniform honest prover coins, perfect special honest-verifier zero knowledge. Reflection
of witness existence transfers any statistical soundness bound for a finite nonempty uniform
challenge. In particular, source special soundness gives the derived protocol the bound
`1 / Fintype.card Ch`. There is no runtime requirement or extraction claim for the derived
protocol.

## References

* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
  January 2023, §20.2, p. 829 (conditions (i) and (ii) and property transfer), and
  Theorem 20.1, Eq. (20.1), and Remark 20.1, p. 824 (statistical soundness bound).
  We use the CSLibExt notion of special HVZK: distributional equality for valid pairs at each
  fixed challenge, with no efficiency or simulator-acceptance requirement on false statements.
-/

public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Cslib.Crypto.Framework Cslib.Probability.PMF

variable {X W X' W' K Cm Ch Z : Type*}

/-- **Special soundness from an assigned witness.** If a statement without its assigned witness
has at most one accepting challenge for each commitment, extracting the assigned witness from
any two accepting transcripts with distinct challenges satisfies special soundness. -/
theorem specialSound_of_unique_challenge (P : SigmaProtocol X W K Cm Ch Z) (witness : X → W)
    (hUnique : ∀ x a e z e' z', ¬ P.Rel x (witness x) →
      P.verify x a e z = true → P.verify x a e' z' = true → e = e') :
    P.SpecialSound (fun x _ _ _ _ _ => witness x) := by
  intro x a e z e' z' hne h h'
  by_contra hn
  exact hne (hUnique x a e z e' z' hn h h')

section PlanGame

variable [Fintype Ch] [Nonempty Ch]

/-- **The prover-plan experiment.** Sample a commitment and a response plan from `μ`, then sample
an independent uniform challenge from the finite nonempty type `Ch`. The outcome records whether
the verifier accepts the selected response for `x`. -/
noncomputable def planGame (P : SigmaProtocol X W K Cm Ch Z) (x : X)
    (μ : PMF (Cm × (Ch → Z))) : PMF Bool :=
  μ.bind fun s => (uniformOfFintype Ch).map fun e => P.verify x s.1 e (s.2 e)

/-- **Soundness of the prover-plan experiment.** For a specially sound protocol and a statement
with no witness, an arbitrary distribution of plans succeeds with probability at most `1 / |Ch|`
against a uniform challenge from the finite nonempty challenge type. -/
theorem winProb_planGame_le (P : SigmaProtocol X W K Cm Ch Z)
    {ext : X → Cm → Ch → Z → Ch → Z → W} (hP : P.SpecialSound ext)
    {x : X} (hx : ∀ w, ¬ P.Rel x w) (μ : PMF (Cm × (Ch → Z))) :
    winProb (P.planGame x μ) ≤ 1 / Fintype.card Ch := by
  rw [planGame]
  refine (winProb_bind_le μ _ (fun _ => PMF.pure false)
    (ε := 1 / (Fintype.card Ch : ℝ)) (by positivity) ?_).trans_eq ?_
  · intro s _
    simp only [winProb_pure, Bool.false_eq_true, ite_false, zero_add]
    have hGame : P.cheatGame x (fun _ : PUnit.{1} => s.1) (fun _ => s.2) =
        (uniformOfFintype Ch).map (fun e => P.verify x s.1 e (s.2 e)) := by
      rw [cheatGame, ← uniformOfFintype_map_equiv (Equiv.punitProd.{0} Ch), PMF.map_comp]
      rfl
    rw [← hGame]
    exact P.winProb_cheatGame_le hP hx _ _
  · simp

/-- **Prover plans under a language reduction.** With the same plan distribution and finite
nonempty uniform challenge type, the derived experiment on `x` equals the source experiment on
`g x`. No witness-preservation or reflection hypothesis is needed for this identity. -/
theorem derive_planGame (P : SigmaProtocol X' W' K Cm Ch Z)
    (R : X → W → Prop) (g : X → X') (f : X → W → W') (x : X)
    (μ : PMF (Cm × (Ch → Z))) :
    (P.derive R g f).planGame x μ = P.planGame (g x) μ := by
  simp only [planGame, derive_verify]

end PlanGame

/-- **Language reductions transfer soundness of Sigma protocols.** For the protocol `Q` derived
from `P` by using `g : X → X'` and `f : X → W → W'` to map statements and witnesses to `P`:

* If every `R`-witness maps to a valid witness for `P`, completeness transfers. With finite
  nonempty uniform prover coins, perfect special HVZK also transfers, by running the source
  simulator on `g x` at the given challenge for each valid pair.
* If existence of a `P`-witness for `g x` implies existence of an `R`-witness for `x`, every real
  statistical soundness bound `ε` for `P` on false statements transfers to `Q`. For a finite
  nonempty challenge type `Ch`, the game samples an arbitrary distribution of commitment and
  response plans, then independently samples a uniform challenge to look up the response. A plan
  contains one commitment and a response for each possible challenge; sampling the prover's coins
  in advance represents randomized provers without a runtime bound.
* Under the same reflection and challenge hypotheses, if `P` is specially sound with `ext`,
  `Q` has statistical soundness error at most `1 / Fintype.card Ch`. No witness map back is
  required, and no knowledge-soundness conclusion is asserted.

Boneh and Shoup, §20.2, p. 829, and Theorem 20.1, Eq. (20.1), p. 824. -/
theorem derive_language_properties (P : SigmaProtocol X' W' K Cm Ch Z)
    (R : X → W → Prop) (g : X → X') (f : X → W → W') :
    let Q := P.derive R g f
    ((∀ x w, R x w → P.Rel (g x) (f x w)) →
      (P.Complete → Q.Complete) ∧
      (∀ [Fintype K] [Nonempty K] (sim : X' → Ch → PMF (Cm × Z)),
        P.SpecialHVZK sim → Q.SpecialHVZK (fun x e => sim (g x) e))) ∧
    ((∀ x, (∃ w', P.Rel (g x) w') → ∃ w, R x w) →
      ∀ [Fintype Ch] [Nonempty Ch],
        (∀ ε : ℝ, (∀ x', (¬ ∃ w', P.Rel x' w') →
          ∀ μ, winProb (P.planGame x' μ) ≤ ε) →
          ∀ x, (¬ ∃ w, R x w) → ∀ μ, winProb (Q.planGame x μ) ≤ ε) ∧
        (∀ ext, P.SpecialSound ext →
          ∀ x, (¬ ∃ w, R x w) → ∀ μ, winProb (Q.planGame x μ) ≤ 1 / Fintype.card Ch)) := by
  dsimp only
  constructor
  · intro hf
    refine ⟨P.derive_complete R g f hf, ?_⟩
    intro _ _ sim hSim
    exact P.derive_specialHVZK R g f hf hSim
  · intro reflect _ _
    have hFalse (x : X) (hx : ¬ ∃ w, R x w) : ∀ w', ¬ P.Rel (g x) w' :=
      fun w' hw' => hx (reflect x ⟨w', hw'⟩)
    constructor
    · intro ε hε x hx μ
      rw [derive_planGame]
      exact hε (g x) (not_exists.mpr (hFalse x hx)) μ
    · intro ext hExt x hx μ
      rw [derive_planGame]
      exact P.winProb_planGame_le hExt (hFalse x hx) μ

end Cslib.Crypto.Identification.SigmaProtocol
