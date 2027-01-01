/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Segerberg
public import Mathlib.Order.Zorn

/-!
# Lindenbaum's lemma for Segerberg's calculus

A set of formulas of propositional dynamic logic is Segerberg-consistent when no negated
conjunction of finitely many of its members is derivable in Segerberg's calculus. Every
Segerberg-consistent set is contained in an inclusion-maximal Segerberg-consistent set.

## Main definitions

* `Cslib.PDL.SegerbergConsistent`: Segerberg-consistency of a set of formulas.

## Main results

* `Cslib.PDL.segerbergConsistent_iff`: the definition unfolded.
* `Cslib.PDL.SegerbergConsistent.exists_maximal`: Lindenbaum's lemma.
-/

public section

namespace Cslib.PDL

variable {Atom Label : Type*}

/-- **Segerberg-consistent set of PDL formulas.** A set $\Gamma$ of formulas of propositional
dynamic logic is Segerberg-consistent if, for every finite subset of $\Gamma$, the negation
$(\varphi_1 \land \cdots \land \varphi_n) \to \bot$ of its conjunction is not derivable in
Segerberg's calculus (`Cslib.PDL.SegerbergDerivable`). The empty conjunction is $\top$.

A finite subset is given here as a list $\varphi_1, \dots, \varphi_n$ of members of $\Gamma$, in
any order and with repetitions allowed; its conjunction is
$\varphi_1 \land (\varphi_2 \land (\cdots \land (\varphi_n \land \top)))$ built with
`Cslib.PDL.Formula.conj`, and $\top$ is written $\bot \to \bot$. This encoding is introduced
here.

Source: as defined on the repository page
`graph/roadmap/Logic/modal-logic/propositional-dynamic-logic/segerberg-lindenbaum.md`, which
credits, without naming an author, Cornell CS 6861, Handout B, *Propositional Dynamic Logic*,
April 6, 2024 (§2, p. 5 (consistency of sets of formulas)) (not read; unverified), and
[D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic* (§7.1, Lemma 7.1(ii),
p. 204)][harel2000dynamic] (not read; unverified). -/
def SegerbergConsistent (Γ : Set (Formula Atom Label)) : Prop :=
  ∀ l : List (Formula Atom Label), (∀ φ ∈ l, φ ∈ Γ) →
    ¬SegerbergDerivable (.imp (l.foldr Formula.conj (.imp .bot .bot)) .bot)

/-- **Segerberg-consistency unfolded.** A set $\Gamma$ of formulas of propositional dynamic logic
is Segerberg-consistent (`Cslib.PDL.SegerbergConsistent`) if and only if, for every list
$\varphi_1, \dots, \varphi_n$ of members of $\Gamma$, the formula
$(\varphi_1 \land (\varphi_2 \land (\cdots \land (\varphi_n \land \top)))) \to \bot$, with $\top$
written $\bot \to \bot$, is not derivable in Segerberg's calculus
(`Cslib.PDL.SegerbergDerivable`).

Source: as defined on the repository page
`graph/roadmap/Logic/modal-logic/propositional-dynamic-logic/segerberg-lindenbaum.md`, which
credits, without naming an author, Cornell CS 6861, Handout B, *Propositional Dynamic Logic*,
April 6, 2024 (§2, p. 5 (consistency of sets of formulas)) (not read; unverified), and
[D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic* (§7.1, Lemma 7.1(ii),
p. 204)][harel2000dynamic] (not read; unverified). -/
theorem segerbergConsistent_iff {Γ : Set (Formula Atom Label)} :
    SegerbergConsistent Γ ↔ ∀ l : List (Formula Atom Label), (∀ φ ∈ l, φ ∈ Γ) →
      ¬SegerbergDerivable (.imp (l.foldr Formula.conj (.imp .bot .bot)) .bot) := by
  unfold SegerbergConsistent
  rfl

/-- **Lindenbaum's lemma for the Segerberg system.** Let $\Gamma$ be a Segerberg-consistent set
of formulas of propositional dynamic logic (`Cslib.PDL.SegerbergConsistent`). Then $\Gamma$ is
contained in a Segerberg-consistent set $\Delta$ that is inclusion-maximal among
Segerberg-consistent sets: every Segerberg-consistent set containing $\Delta$ equals $\Delta$.

Source: as stated on the repository page
`graph/roadmap/Logic/modal-logic/propositional-dynamic-logic/segerberg-lindenbaum.md`, which
credits, without naming an author, Cornell CS 6861, Handout B, *Propositional Dynamic Logic*,
April 6, 2024 (§2, p. 5 (consistency of sets of formulas)) (not read; unverified), and
[D. Harel, D. Kozen and J. Tiuryn, *Dynamic Logic* (§7.1, Lemma 7.1(ii),
p. 204)][harel2000dynamic] (not read; unverified). -/
theorem SegerbergConsistent.exists_maximal {Γ : Set (Formula Atom Label)}
    (hΓ : SegerbergConsistent Γ) :
    ∃ Δ, Γ ⊆ Δ ∧ SegerbergConsistent Δ ∧
      ∀ Δ', Δ ⊆ Δ' → SegerbergConsistent Δ' → Δ' = Δ := by
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty {Δ | SegerbergConsistent Δ}
    (fun c hcS hc hne ↦ ⟨⋃₀ c, fun l hl ↦ by
      obtain ⟨s, hs, hls⟩ := hc.directedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
        l.finite_toSet fun φ hφ ↦ hl φ hφ
      exact hcS hs l fun φ hφ ↦ hls hφ, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩) Γ hΓ
  exact ⟨Δ, hΓΔ, hmax.1, fun Δ' hΔΔ' hΔ' ↦ hmax.eq_of_superset hΔ' hΔΔ'⟩

end Cslib.PDL
