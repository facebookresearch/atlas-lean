/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Structure
public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Resolution

/-!
# Theorem 1.7 from Propositions 2.1 and 2.2

Following M. Hauke-Treuer, S. Vazquez and A. Walker (*Proving the Duffin–Schaeffer conjecture
without GCD graphs*, arXiv:2404.15123v2, Section 2), Theorem 1.7 follows from Proposition 2.1
(structure of a minimal counterexample) and Proposition 2.2 (resolution of such a structure) by
strong induction on the number of primes $|\mathcal{P}_{\psi,\theta}|$.

## Main results

* `pairMeasureBound_of_structure`: Propositions 2.1 and 2.2 imply Theorem 1.7.
* `pairMeasureBound`: Theorem 1.7 (`PairMeasureBound`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

/-- **Theorem 1.7 from Propositions 2.1 and 2.2** (Hauke-Treuer–Vazquez–Walker, Section 2). If
`MinimalCounterexampleStructure` and `NoStructuredNearCounterexample` hold, then so does
`PairMeasureBound`, by strong induction on the number of primes $|\mathcal{P}_{\psi,\theta}|$ with
$p_0 = \max(p_1, p_2)$. -/
theorem pairMeasureBound_of_structure (h21 : MinimalCounterexampleStructure)
    (h22 : NoStructuredNearCounterexample) :
    PairMeasureBound := by
  obtain ⟨p2, hp2⟩ := h21
  obtain ⟨p1, hp1⟩ := h22
  refine ⟨max p1 p2, ?_⟩
  suffices H : ∀ n, ∀ (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ) (E : Finset (ℕ × ℕ)),
      (primesOf V W).card = n → Admissible ψ θ V W t C E →
        BoundHolds 1000 (max p1 p2) ψ θ V W t C E by
    intro ψ θ V W t C E hA
    exact H _ ψ θ V W t C E rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ψ θ V W t C E hn hA
    by_contra hnot
    have hsm : SmallerHold 1000 (max p1 p2) V W t := by
      intro ψ' θ' V' W' C' E' hA' hlt
      exact ih _ (hn ▸ hlt) ψ' θ' V' W' t C' E' rfl hA'
    obtain ⟨E', hE', h1, h2, h3⟩ :=
      hp2 _ (le_max_right _ _) ψ θ V W t C E hA hsm hnot
    exact hp1 _ (le_max_left _ _) ψ θ V W t C E hA E' hE' h2 h3 h1

/-- **Theorem 1.7** (Hauke-Treuer–Vazquez–Walker, with $f = g = \varphi$ and $\varepsilon = 1/4$).
There is $p_0$ such that every admissible instance satisfies
$\mu(\mathcal{E}) \le 1000^{P}(\mu(V)\mu(W)e^{-Ct})^{3/4}$. -/
theorem pairMeasureBound : PairMeasureBound :=
  pairMeasureBound_of_structure minimalCounterexampleStructure noStructuredNearCounterexample

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
