/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.NonperiodicIndependentSize

/-!
# Dropping the nonperiodic solution requirement

An independent system of constant-free word equations that admits a nonperiodic solution is
in particular an independent system. The family of systems measured by the primed size is
therefore contained in the family measured by the unrestricted size, for finite and for
infinite systems. The size limit of a family is monotone in its finite sizes and in the
existence of an infinite member, so the primed size is at most the unrestricted one.

## Main results

* `Cslib.AutomatedReasoning.ConstantFreeWordEquations.nonperiodicIndependentSize_le_independentSize`
  states that whenever `nonperiodicIndependentSize A n` is defined, that is, equal to `some m`,
  its value `m` is at most `independentSize A (Fin n) false`.

Source: [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
(§2, p. 3 and §4, pp. 4–5, first inequality)][karhumakiSaarela2015chains].
-/

public section

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

/-- The size limit grows with the set of finite sizes and with the condition that an
infinite example exists. -/
private lemma sizeLimit_mono {s t : Set ℕ} {P Q : Prop} (hst : s ⊆ t) (hPQ : P → Q) :
    sizeLimit s P ≤ sizeLimit t Q := by
  by_cases hQ : Q
  · rw [(sizeLimit_eq_top_iff t Q).2 hQ]
    exact le_top
  · simp only [sizeLimit, hQ, mt hPQ hQ, ite_false, WithTop.coe_le_coe]
    exact iSup_le fun k => le_iSup_of_le (⟨k.val, hst k.property⟩ : t) le_rfl

/-- Requiring a nonperiodic solution does not increase the size bound, over any alphabet and
any type of unknowns. -/
private lemma independentSize_true_le_false (α V : Type*) :
    independentSize α V true ≤ independentSize α V false :=
  sizeLimit_mono (fun _ ⟨S, hS, hn⟩ => ⟨S, ⟨hS.1, nofun⟩, hn⟩)
    (fun ⟨S, hS, hinf⟩ => ⟨S, ⟨hS.1, nofun⟩, hinf⟩)

/-- **Dropping the nonperiodic solution requirement.** Whenever the primed size is defined
(at least two letters in the alphabet $A$ and at least two unknowns), it is at most the
unrestricted size: $\mathrm{IS}'(n) \le \mathrm{IS}(n)$. Both sizes count equations in an
independent system of constant-free word equations over $n$ unknowns. Only the primed
size requires a solution whose images are not all powers of one word. Finite sizes precede
unbounded finite sizes, which in turn precede the existence of an infinite system.

Source: [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
(§2, p. 3 and §4, pp. 4–5, first inequality)][karhumakiSaarela2015chains]. -/
theorem nonperiodicIndependentSize_le_independentSize {A : Type*} {n : ℕ} {m : SizeLimit}
    (hm : nonperiodicIndependentSize A n = some m) : m ≤ independentSize A (Fin n) false := by
  rw [nonperiodicIndependentSize_def] at hm
  split_ifs at hm
  obtain rfl := Option.some.inj hm
  exact independentSize_true_le_false A (Fin n)

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
