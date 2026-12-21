/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Unique recovery of a symbolic mass-action network

`massAction_unique_reconstruction` characterizes realizable symbolic coefficients,
constructs their canonical network, and identifies every admissible realization with it.
-/

@[expose] public section

namespace WantedExt.Biology.MassActionUniquenessWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped BigOperators

/-- Canonical coefficients of an ODE linear in parameter symbols: the key `(p, a)`
represents `k_p x^a`, and its value is the integer coefficient vector across species.
Finite support combines repeated terms and omits identically zero coefficient vectors. -/
abbrev SymbolicODE (S P : Type*) := (P × (S → ℕ)) →₀ (S → ℤ)

/-- The symbolic mass-action coefficients of a labelled network: the entry at `(p, a)` is
the sum of the integer displacements `b_r - a` over the reactions `r` with parameter `p` and
reactants `a` (products `b_r`). -/
noncomputable def massActionCoefficients {S P ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) (label : ρ → P) : SymbolicODE S P := by
  classical
  exact ∑ r, Finsupp.single (label r, N.src r)
    (fun s => (N.prod r s : ℤ) - N.src r s)

/-- Conditions 2 and 3 of the source: no reaction has equal reactants and products, and two
reactions with the same reactants have different parameter symbols. -/
def Admissible {S P ρ : Type*} (N : ReactionNetwork S ρ) (label : ρ → P) : Prop :=
  (∀ r, N.src r ≠ N.prod r) ∧ Function.Injective (fun r => (label r, N.src r))

/-- The network with one reaction for each key `(p, a)` of a nonzero coefficient vector `c`:
its reactants are `a` and its product coordinates are `max (a_s + c_s) 0`. -/
def reconstructedNetwork {S P : Type*} (C : SymbolicODE S P) :
    ReactionNetwork S ↥C.support where
  src j := j.val.2
  prod j s := ((j.val.2 s : ℤ) + C j.val s).toNat

/-- The parameter symbol of a reconstructed reaction: the reaction for key `(p, a)` carries
parameter `p`. -/
def reconstructedLabel {S P : Type*} (C : SymbolicODE S P) : ↥C.support → P :=
  fun j => j.val.1

section Helpers

variable {S P ρ : Type*} [Fintype ρ]

private lemma coefficient_at (N : ReactionNetwork S ρ) (label : ρ → P)
    (hinj : Function.Injective (fun r => (label r, N.src r))) (r : ρ) :
    massActionCoefficients N label (label r, N.src r) =
      fun s => (N.prod r s : ℤ) - N.src r s := by
  classical
  unfold massActionCoefficients
  rw [Finset.sum_apply']
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hbr
    exact Finsupp.single_eq_of_ne' (fun h => hbr (hinj h))
  · simp

omit [Fintype ρ] in
private lemma displacement_ne_zero (N : ReactionNetwork S ρ) (r : ρ)
    (h : N.src r ≠ N.prod r) :
    (fun s => (N.prod r s : ℤ) - N.src r s) ≠ 0 := by
  intro hz
  apply h
  funext s
  have hs := congrFun hz s
  simp only [Pi.zero_apply] at hs
  omega

private lemma key_mem_support (N : ReactionNetwork S ρ) (label : ρ → P)
    (h : Admissible N label) (r : ρ) :
    (label r, N.src r) ∈ (massActionCoefficients N label).support := by
  rw [Finsupp.mem_support_iff, coefficient_at N label h.2 r]
  exact displacement_ne_zero N r (h.1 r)

private lemma support_has_reaction (N : ReactionNetwork S ρ) (label : ρ → P)
    (j : P × (S → ℕ)) (hj : j ∈ (massActionCoefficients N label).support) :
    ∃ r, (label r, N.src r) = j := by
  classical
  by_contra hn
  have hz : massActionCoefficients N label j = 0 := by
    unfold massActionCoefficients
    rw [Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro r _
    exact Finsupp.single_eq_of_ne' (fun h => hn ⟨r, h⟩)
  exact (Finsupp.mem_support_iff.mp hj) hz

private lemma realization_nonnegative (N : ReactionNetwork S ρ) (label : ρ → P)
    (h : Admissible N label) :
    ∀ j ∈ (massActionCoefficients N label).support, ∀ s,
      0 ≤ (j.2 s : ℤ) + massActionCoefficients N label j s := by
  intro j hj s
  obtain ⟨r, rfl⟩ := support_has_reaction N label j hj
  rw [coefficient_at N label h.2 r]
  dsimp
  omega

private lemma canonical_products (C : SymbolicODE S P)
    (h : ∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s)
    (j : ↥C.support) (s : S) :
    ((reconstructedNetwork C).prod j s : ℤ) = (j.val.2 s : ℤ) + C j.val s := by
  exact Int.toNat_of_nonneg (h j.val j.property s)

private lemma canonical_realization (C : SymbolicODE S P)
    (h : ∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s) :
    Admissible (reconstructedNetwork C) (reconstructedLabel C) ∧
      massActionCoefficients (reconstructedNetwork C) (reconstructedLabel C) = C := by
  classical
  constructor
  · constructor
    · intro j heq
      apply Finsupp.mem_support_iff.mp j.property
      funext s
      have hp := canonical_products C h j s
      have hs := congrFun heq s
      change j.val.2 s = (reconstructedNetwork C).prod j s at hs
      simp only [Pi.zero_apply]
      rw [← hs] at hp
      omega
    · intro i j hij
      apply Subtype.ext
      exact hij
  · unfold massActionCoefficients
    have hd (j : ↥C.support) :
        (fun s => ((reconstructedNetwork C).prod j s : ℤ) -
          (reconstructedNetwork C).src j s) = C j.val := by
      funext s
      rw [canonical_products C h j s]
      change (j.val.2 s : ℤ) + C j.val s - j.val.2 s = C j.val s
      omega
    simp_rw [hd]
    change (∑ j : ↥C.support, Finsupp.single j.val (C j.val)) = C
    rw [Finset.sum_coe_sort C.support (fun j => Finsupp.single j (C j))]
    exact Finsupp.sum_single C

private lemma realization_equiv (C : SymbolicODE S P)
    (N : ReactionNetwork S ρ) (label : ρ → P)
    (h : Admissible N label) (hc : massActionCoefficients N label = C) :
    ∃ e : ρ ≃ ↥C.support, ∀ r,
      (e r).val = (label r, N.src r) ∧
      N.prod r = (reconstructedNetwork C).prod (e r) := by
  classical
  let f : ρ → ↥C.support := fun r =>
    ⟨(label r, N.src r), hc ▸ key_mem_support N label h r⟩
  have hf : Function.Bijective f := by
    constructor
    · intro r t hrt
      exact h.2 (congrArg Subtype.val hrt)
    · intro j
      have hj : j.val ∈ (massActionCoefficients N label).support := hc ▸ j.property
      obtain ⟨r, hr⟩ := support_has_reaction N label j.val hj
      exact ⟨r, Subtype.ext hr⟩
  refine ⟨Equiv.ofBijective f hf, fun r => ⟨rfl, ?_⟩⟩
  funext s
  change N.prod r s = ((N.src r s : ℤ) + C (label r, N.src r) s).toNat
  rw [← hc, coefficient_at N label h.2 r]
  dsimp
  have he : (N.src r s : ℤ) + ((N.prod r s : ℤ) - N.src r s) = N.prod r s := by
    omega
  rw [he, Int.toNat_natCast]

private lemma finite_realization (C : SymbolicODE S P)
    (h : ∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s) :
    ∃ (m : ℕ) (N : ReactionNetwork S (Fin m)) (label : Fin m → P),
      Admissible N label ∧ massActionCoefficients N label = C := by
  classical
  let e := (Fintype.equivFin ↥C.support).symm
  let N : ReactionNetwork S (Fin (Fintype.card ↥C.support)) :=
    ⟨fun r => (reconstructedNetwork C).src (e r),
      fun r => (reconstructedNetwork C).prod (e r)⟩
  let label := fun r => reconstructedLabel C (e r)
  obtain ⟨ha, hc⟩ := canonical_realization C h
  refine ⟨_, N, label, ⟨?_, ?_⟩, ?_⟩
  · intro r
    exact ha.1 (e r)
  · intro r t hrt
    exact e.injective (ha.2 hrt)
  · change (∑ r, Finsupp.single (reconstructedLabel C (e r),
      (reconstructedNetwork C).src (e r))
      (fun s => ((reconstructedNetwork C).prod (e r) s : ℤ) -
        (reconstructedNetwork C).src (e r) s)) = C
    rw [e.sum_comp (fun j => Finsupp.single (reconstructedLabel C j,
      (reconstructedNetwork C).src j)
      (fun s => ((reconstructedNetwork C).prod j s : ℤ) -
        (reconstructedNetwork C).src j s))]
    exact hc

end Helpers

set_option linter.unusedFintypeInType false in
/-- **Uniqueness and constructive recovery of a mass-action network.** For finite species
and a finite alphabet of symbolic parameters, an integer-coefficient ODE linear in those
parameters has a realization satisfying Conditions 1–3 exactly when every reconstructed
product coordinate is nonnegative. In that case, its canonical network has exactly one
reaction per distinct nonzero `(parameter, reactant monomial)` coefficient vector, with
products `b_s = a_s + c_s`. Every admissible realization is equivalent to this canonical
network by a bijection preserving the parameter, reactants, and products; hence any two
realizations differ only by reaction indexing. Equality of `SymbolicODE` compares collected
coefficients, accounting for elementary algebraic rewriting, rather than specializing
parameter symbols to numerical rates. A negative reconstructed coordinate excludes a
realization by the existence equivalence. Empty networks and empty alphabets are allowed.

Source: S. Soliman and M. Heiner, "A unique transformation from ordinary differential
equations to reaction networks", PLoS ONE 5 (2010), e14284, Methods, Conditions 1–3,
Lemmas 1–2, Theorem 1 and Example 4, https://doi.org/10.1371/journal.pone.0014284. -/
public theorem massAction_unique_reconstruction {S P : Type*}
    [Fintype S] [Fintype P] (C : SymbolicODE S P) :
    ((∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s) ↔
      ∃ (m : ℕ) (N : ReactionNetwork S (Fin m)) (label : Fin m → P),
        Admissible N label ∧ massActionCoefficients N label = C) ∧
    ((∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s) →
      Admissible (reconstructedNetwork C) (reconstructedLabel C) ∧
      massActionCoefficients (reconstructedNetwork C) (reconstructedLabel C) = C ∧
      ∀ (j : ↥C.support) s,
        ((reconstructedNetwork C).prod j s : ℤ) = (j.val.2 s : ℤ) + C j.val s) ∧
    (∀ (ρ : Type*) [Fintype ρ] (N : ReactionNetwork S ρ) (label : ρ → P),
      Admissible N label → massActionCoefficients N label = C →
      ∃ e : ρ ≃ ↥C.support, ∀ r,
        (e r).val = (label r, N.src r) ∧
        N.prod r = (reconstructedNetwork C).prod (e r))
     := by
  constructor
  · constructor
    · exact finite_realization C
    · rintro ⟨m, N, label, ha, hc⟩
      rw [← hc]
      exact realization_nonnegative N label ha
  · constructor
    · intro h
      obtain ⟨ha, hc⟩ := canonical_realization C h
      exact ⟨ha, hc, canonical_products C h⟩
    · intro ρ _ N label ha hc
      exact realization_equiv C N label ha hc

end WantedExt.Biology.MassActionUniquenessWanted
