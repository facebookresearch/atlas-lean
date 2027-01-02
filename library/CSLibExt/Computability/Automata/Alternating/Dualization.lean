/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Alternating.FiniteWord

/-!
# Dualization of alternating automata on finite words

The dual of a positive Boolean formula exchanges conjunction with disjunction and `true` with
`false`. Dualizing every transition of an alternating automaton on finite words and complementing
its set of final states gives an automaton on the same states that accepts exactly the words the
original automaton rejects.

## Main results

* `Cslib.Automata.PositiveFormula.dual`: the dual of a positive Boolean formula.
* `Cslib.Automata.AlternatingFinite.language_dual`: the dual automaton accepts the complement of
  the language.
-/

public section

namespace Cslib.Automata

namespace PositiveFormula

variable {Q : Type*}

/-- **Dual of a positive Boolean formula.** The dual $\bar\theta$ of a positive Boolean formula
$\theta$ over a set of variables exchanges $\wedge$ with $\vee$ and $\mathrm{true}$ with
$\mathrm{false}$, and keeps every variable: $\bar q = q$, $\overline{\mathrm{true}} =
\mathrm{false}$, $\overline{\mathrm{false}} = \mathrm{true}$, $\overline{\theta_1 \wedge \theta_2}
= \bar\theta_1 \vee \bar\theta_2$ and $\overline{\theta_1 \vee \theta_2} = \bar\theta_1 \wedge
\bar\theta_2$. It is introduced here for the complementation of alternating automata in
`Cslib.Automata.AlternatingFinite.language_dual`.

Source: M. Y. Vardi, *An automata-theoretic approach to linear temporal logic*, Logics for
Concurrency: Structure versus Automata, Lecture Notes in Computer Science 1043 (1996) (§2.5,
numbered as in the author's posted version) (not read; unverified). -/
def dual : PositiveFormula Q → PositiveFormula Q
  | .var q => .var q
  | .const b => .const (!b)
  | .and f g => .or f.dual g.dual
  | .or f g => .and f.dual g.dual

end PositiveFormula

end Cslib.Automata

end

namespace Cslib.Automata

-- The dual of a formula holds on the complement of a set exactly when the formula fails on it.
private theorem satisfies_dual_compl {Q : Type*} (f : PositiveFormula Q) (s : Set Q) :
    f.dual.Satisfies sᶜ ↔ ¬ f.Satisfies s := by
  induction f with
  | var q => exact Iff.rfl
  | const b => cases b <;> simp [PositiveFormula.dual, PositiveFormula.Satisfies]
  | and f g ihf ihg =>
    simp only [PositiveFormula.dual, PositiveFormula.Satisfies, ihf, ihg, not_and_or]
  | or f g ihf ihg =>
    simp only [PositiveFormula.dual, PositiveFormula.Satisfies, ihf, ihg, not_or]

namespace AlternatingFinite

variable {Q α : Type*} [Fintype Q] [Fintype α] [Nonempty α]

-- For each suffix, the states with an accepting run in the dual automaton are the states without
-- one in `A`.
private theorem backward_dual (A : AlternatingFinite Q α) (w : List α) :
    ({ start := A.start, final := A.finalᶜ, step := fun q a => (A.step q a).dual } :
      AlternatingFinite Q α).backward w = (A.backward w)ᶜ := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    ext q
    change (A.step q a).dual.Satisfies (backward _ w) ↔ ¬ (A.step q a).Satisfies (A.backward w)
    rw [ih]
    exact satisfies_dual_compl _ _

/-- **Dualization complements the language of an alternating automaton.** Let
$\mathcal A = (\Sigma, S, s_0, \rho, F)$ be an alternating automaton on finite words, and let
$\bar{\mathcal A} = (\Sigma, S, s_0, \bar\rho, S \setminus F)$, where
$\bar\rho(s, a) = \overline{\rho(s, a)}$ is the dual of the positive Boolean formula
$\rho(s, a)$, exchanging $\wedge$ with $\vee$ and $\mathrm{true}$ with $\mathrm{false}$. Then
$\bar{\mathcal A}$, an automaton on the same states, accepts exactly $\Sigma^* \setminus
L(\mathcal A)$. The proof evaluates both automata backwards with
`Cslib.Automata.AlternatingFinite.mem_language_iff`.

Source: M. Y. Vardi, *An automata-theoretic approach to linear temporal logic*, Logics for
Concurrency: Structure versus Automata, Lecture Notes in Computer Science 1043 (1996) (§2.5,
Proposition 17, numbered as in the author's posted version) (not read; unverified). -/
public theorem language_dual (A : AlternatingFinite Q α) :
    ({ start := A.start, final := A.finalᶜ, step := fun q a => (A.step q a).dual } :
      AlternatingFinite Q α).language = A.languageᶜ := by
  ext w
  change w ∈ language _ ↔ w ∉ A.language
  rw [mem_language_iff, mem_language_iff, backward_dual]
  exact Iff.rfl

end AlternatingFinite

end Cslib.Automata
