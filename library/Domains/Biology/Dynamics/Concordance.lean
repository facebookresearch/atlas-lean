/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith

/-!
# Concordance and injectivity under weakly monotonic kinetics

The stoichiometric subspace, the coefficient map, concordance, kinetics, weak
monotonicity, the species formation rate, and injectivity for a reaction network
with nonnegative real complexes. The main theorem is that a network is concordant
if and only if every weakly monotonic kinetics on it is injective, together with
the corollaries that a discordant network admits a non-injective weakly monotonic
kinetics and that, for a concordant network and any weakly monotonic kinetics,
two stoichiometrically compatible equilibria at least one of which is strictly
positive coincide.

Reaction endpoints are nonnegative real vectors, and kinetic rates need no
continuity or differentiability assumptions.

Source: Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks",
Mathematical Biosciences 240 (2012), 92–113,
https://doi.org/10.1016/j.mbs.2012.05.004; numbering in arXiv:1109.2923,
Definitions 3.2, 3.8, 4.1, 4.3, 4.5, Propositions 4.8–4.9 and Theorem 4.11.
-/

@[expose] public section

namespace WantedExt.Biology.ConcordanceWanted

open scoped NNReal

/-- The stoichiometric subspace: the real span of the reaction vectors `prod r - src r`, for
nonnegative real complexes (Shinar–Feinberg, Definition 3.6). -/
def stoichiometricSubspace {Species Reaction : Type*}
    (src prod : Reaction → Species → ℝ≥0) : Submodule ℝ (Species → ℝ) :=
  Submodule.span ℝ (Set.range fun r s => (prod r s : ℝ) - (src r s : ℝ))

/-- The coefficient map `L α = ∑ r, α r • (prod r - src r)` for reactant complexes `src r`,
product complexes `prod r` and reaction coefficients `α`, valued in the ambient species space
(Shinar–Feinberg, equation (10)). -/
noncomputable def coefficientMap {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0) (α : Reaction → ℝ) : Species → ℝ :=
  fun s => ∑ r, α r * ((prod r s : ℝ) - (src r s : ℝ))

/-- The network is concordant: there are no `α` with `L α = 0` and nonzero `σ` in the
stoichiometric subspace such that (i) for every reaction `r` with `α r ≠ 0`, some reactant
species `s` of `r` has `sgn σ s = sgn α r`, and (ii) for every reaction `r` with `α r = 0`,
either `σ` vanishes on the reactant species of `r` or it takes both strict signs there
(Shinar–Feinberg, Definition 4.1). -/
def IsConcordant {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0) : Prop :=
  ¬ ∃ (α : Reaction → ℝ) (σ : Species → ℝ),
    coefficientMap src prod α = 0 ∧ σ ∈ stoichiometricSubspace src prod ∧ σ ≠ 0 ∧
    (∀ r, α r ≠ 0 → ∃ s ∈ Function.support (src r),
      Real.sign (σ s) = Real.sign (α r)) ∧
    (∀ r, α r = 0 →
      (∀ s ∈ Function.support (src r), σ s = 0) ∨
      ∃ s ∈ Function.support (src r), ∃ t ∈ Function.support (src r),
        Real.sign (σ s) = -Real.sign (σ t) ∧ Real.sign (σ s) ≠ 0)

/-- A kinetics: for every reaction `r` and composition `c`, the nonnegative rate `K r c` is
positive exactly when every reactant species of `r` is present in `c` (Shinar–Feinberg,
Definition 3.8). -/
def IsKinetics {Species Reaction : Type*} (src : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) : Prop :=
  ∀ r c, 0 < K r c ↔ Function.support (src r) ⊆ Function.support c

/-- `K` is a weakly monotonic kinetics: it is a kinetics, and for every reaction `r` and
compositions `c`, `c'` that contain every reactant species of `r`, `K r c' > K r c` forces
`c' s > c s` for some reactant species `s` of `r`, and `K r c' = K r c` forces either
`c' s = c s` for every reactant species `s` of `r` or `c' s > c s` and `c' t < c t` for two
reactant species `s`, `t` of `r` (Shinar–Feinberg, Definition 4.5). -/
def IsWeaklyMonotonic {Species Reaction : Type*} (src : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) : Prop :=
  IsKinetics src K ∧
    ∀ (c c' : Species → ℝ≥0) (r : Reaction),
      Function.support (src r) ⊆ Function.support c →
      Function.support (src r) ⊆ Function.support c' →
      (K r c < K r c' → ∃ s ∈ Function.support (src r), c s < c' s) ∧
      (K r c' = K r c →
        (∀ s ∈ Function.support (src r), c' s = c s) ∨
        ∃ s ∈ Function.support (src r), ∃ t ∈ Function.support (src r),
          c s < c' s ∧ c' t < c t)

/-- The species formation rate `f(c) = ∑ r, K r c • (prod r - src r)`, the reaction vectors
weighted by the kinetic rates (Shinar–Feinberg, Definition 3.13). -/
noncomputable def speciesFormationRate {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) (c : Species → ℝ≥0) : Species → ℝ :=
  coefficientMap src prod (fun r => (K r c : ℝ))

/-- The kinetics `K` is injective: its species formation rate `f` satisfies `f(c') ≠ f(c)` for
distinct stoichiometrically compatible nonnegative compositions `c`, `c'` (that is, `c' - c`
lies in the stoichiometric subspace), at least one of which is strictly positive
(Shinar–Feinberg, Definition 4.3). -/
def IsInjective {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) : Prop :=
  ∀ c c' : Species → ℝ≥0, c' ≠ c →
    (fun s => (c' s : ℝ) - (c s : ℝ)) ∈ stoichiometricSubspace src prod →
    ((∀ s, 0 < c s) ∨ (∀ s, 0 < c' s)) →
    speciesFormationRate src prod K c' ≠ speciesFormationRate src prod K c

private theorem pos_of_sign_eq_one {x : ℝ} (h : Real.sign x = 1) : 0 < x := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg] at h
    linarith
  · rw [Real.sign_zero] at h
    linarith
  · exact hpos

private theorem neg_of_sign_eq_neg_one {x : ℝ} (h : Real.sign x = -1) : x < 0 := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · exact hneg
  · rw [Real.sign_zero] at h
    linarith
  · rw [Real.sign_of_pos hpos] at h
    linarith

private theorem mixed_of_sign {x y : ℝ} (h : Real.sign x = -Real.sign y)
    (hne : Real.sign x ≠ 0) : (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y) := by
  have hx : x ≠ 0 := fun he => hne (by rw [he, Real.sign_zero])
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · right
    refine ⟨hneg, pos_of_sign_eq_one ?_⟩
    rw [Real.sign_of_neg hneg] at h
    linarith
  · left
    refine ⟨hpos, neg_of_sign_eq_neg_one ?_⟩
    rw [Real.sign_of_pos hpos] at h
    linarith

private theorem coefficientMap_sub {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0) (a b : Reaction → ℝ) :
    coefficientMap src prod (fun r => a r - b r) =
      coefficientMap src prod a - coefficientMap src prod b := by
  funext s
  simp only [coefficientMap, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

private theorem injective_of_concordant_of_pos {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (hCon : IsConcordant src prod) (K : Reaction → (Species → ℝ≥0) → ℝ≥0)
    (hWM : IsWeaklyMonotonic src K) (c c' : Species → ℝ≥0) (hne : c' ≠ c)
    (hcompat : (fun s => (c' s : ℝ) - (c s : ℝ)) ∈ stoichiometricSubspace src prod)
    (hpos : ∀ s, 0 < c' s) :
    speciesFormationRate src prod K c' ≠ speciesFormationRate src prod K c := by
  by_contra hcon
  have hEq : speciesFormationRate src prod K c' = speciesFormationRate src prod K c := hcon
  have hEq2 : coefficientMap src prod (fun r => (K r c' : ℝ)) =
      coefficientMap src prod (fun r => (K r c : ℝ)) := hEq
  have hsupp' : ∀ r, Function.support (src r) ⊆ Function.support c' := by
    intro r s _
    rw [Function.mem_support]
    exact (hpos s).ne'
  refine hCon ⟨fun r => (K r c' : ℝ) - (K r c : ℝ),
    fun s => (c' s : ℝ) - (c s : ℝ), ?_, hcompat, ?_, ?_, ?_⟩
  · calc coefficientMap src prod (fun r => (K r c' : ℝ) - (K r c : ℝ))
        = coefficientMap src prod (fun r => (K r c' : ℝ)) -
            coefficientMap src prod (fun r => (K r c : ℝ)) :=
          coefficientMap_sub src prod _ _
      _ = 0 := by rw [hEq2, sub_self]
  · obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    intro hzero
    have hs0 := congrFun hzero s
    simp only [Pi.zero_apply] at hs0
    have hce : (c' s : ℝ) = (c s : ℝ) := sub_eq_zero.mp hs0
    exact hs (NNReal.coe_injective hce)
  · intro r hr
    have hr' : (K r c' : ℝ) - (K r c : ℝ) ≠ 0 := hr
    have hKne : K r c' ≠ K r c := fun he => hr' (by simp [he])
    have hKne' : K r c ≠ K r c' := Ne.symm hKne
    rcases lt_or_gt_of_ne hKne' with hlt | hgt
    · by_cases hsupp : Function.support (src r) ⊆ Function.support c
      · obtain ⟨hinc, -⟩ := hWM.2 c c' r hsupp (hsupp' r)
        obtain ⟨s, hs, hclt⟩ := hinc hlt
        refine ⟨s, hs, ?_⟩
        change Real.sign ((c' s : ℝ) - (c s : ℝ)) = Real.sign ((K r c' : ℝ) - (K r c : ℝ))
        have hσ : 0 < (c' s : ℝ) - (c s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hclt)
        have hα : 0 < (K r c' : ℝ) - (K r c : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt)
        rw [Real.sign_of_pos hσ, Real.sign_of_pos hα]
      · obtain ⟨s, hs, hns⟩ := Set.not_subset.mp hsupp
        rw [Function.mem_support] at hns
        have hc0 : c s = 0 := not_not.mp hns
        have hKc0 : K r c = 0 := by
          have hnpos : ¬ 0 < K r c := fun hlt' => hsupp ((hWM.1 r c).mp hlt')
          exact le_antisymm (le_of_not_gt hnpos) zero_le
        have hKc'pos : 0 < K r c' := (hWM.1 r c').mpr (hsupp' r)
        refine ⟨s, hs, ?_⟩
        change Real.sign ((c' s : ℝ) - (c s : ℝ)) = Real.sign ((K r c' : ℝ) - (K r c : ℝ))
        have hσ : 0 < (c' s : ℝ) - (c s : ℝ) := by
          have hc0r : (c s : ℝ) = 0 := by exact_mod_cast hc0
          have hposr : 0 < (c' s : ℝ) := NNReal.coe_lt_coe.mpr (hpos s)
          linarith
        have hα : 0 < (K r c' : ℝ) - (K r c : ℝ) := by
          have hKc0r : (K r c : ℝ) = 0 := by exact_mod_cast hKc0
          have hKc'posr : 0 < (K r c' : ℝ) := NNReal.coe_lt_coe.mpr hKc'pos
          linarith
        rw [Real.sign_of_pos hσ, Real.sign_of_pos hα]
    · by_cases hsupp : Function.support (src r) ⊆ Function.support c
      · obtain ⟨hinc, -⟩ := hWM.2 c' c r (hsupp' r) hsupp
        obtain ⟨s, hs, hcgt⟩ := hinc hgt
        refine ⟨s, hs, ?_⟩
        change Real.sign ((c' s : ℝ) - (c s : ℝ)) = Real.sign ((K r c' : ℝ) - (K r c : ℝ))
        have hσ : (c' s : ℝ) - (c s : ℝ) < 0 := sub_neg.mpr (NNReal.coe_lt_coe.mpr hcgt)
        have hα : (K r c' : ℝ) - (K r c : ℝ) < 0 := sub_neg.mpr (NNReal.coe_lt_coe.mpr hgt)
        rw [Real.sign_of_neg hσ, Real.sign_of_neg hα]
      · have hKc0 : K r c = 0 := by
          have hnpos : ¬ 0 < K r c := fun hlt' => hsupp ((hWM.1 r c).mp hlt')
          exact le_antisymm (le_of_not_gt hnpos) zero_le
        have hKc'pos : 0 < K r c' := (hWM.1 r c').mpr (hsupp' r)
        rw [hKc0] at hgt
        have hcontra := lt_trans hgt hKc'pos
        simp at hcontra
  · intro r hr
    have hr' : (K r c' : ℝ) - (K r c : ℝ) = 0 := hr
    have hKeq : K r c' = K r c := NNReal.coe_injective (sub_eq_zero.mp hr')
    by_cases hsupp : Function.support (src r) ⊆ Function.support c
    · obtain ⟨-, heq⟩ := hWM.2 c c' r hsupp (hsupp' r)
      rcases heq hKeq with hall | ⟨s, hs, t, ht, hlt1, hlt2⟩
      · left
        intro s hs
        change (c' s : ℝ) - (c s : ℝ) = 0
        have hcc : c' s = c s := hall s hs
        have hccr : (c' s : ℝ) = (c s : ℝ) := by exact_mod_cast hcc
        linarith
      · right
        refine ⟨s, hs, t, ht, ?_, ?_⟩
        · change Real.sign ((c' s : ℝ) - (c s : ℝ)) = -Real.sign ((c' t : ℝ) - (c t : ℝ))
          have hs' : 0 < (c' s : ℝ) - (c s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt1)
          have ht' : (c' t : ℝ) - (c t : ℝ) < 0 := sub_neg.mpr (NNReal.coe_lt_coe.mpr hlt2)
          rw [Real.sign_of_pos hs', Real.sign_of_neg ht', neg_neg]
        · change Real.sign ((c' s : ℝ) - (c s : ℝ)) ≠ 0
          have hs' : 0 < (c' s : ℝ) - (c s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt1)
          rw [Real.sign_of_pos hs']
          simp
    · have hKc0 : K r c = 0 := by
        have hnpos : ¬ 0 < K r c := fun hlt' => hsupp ((hWM.1 r c).mp hlt')
        exact le_antisymm (le_of_not_gt hnpos) zero_le
      have hKc'pos : 0 < K r c' := (hWM.1 r c').mpr (hsupp' r)
      rw [hKc0] at hKeq
      rw [hKeq] at hKc'pos
      simp at hKc'pos

private theorem injective_of_concordant {Species Reaction : Type*} [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0) (hCon : IsConcordant src prod)
    (K : Reaction → (Species → ℝ≥0) → ℝ≥0) (hWM : IsWeaklyMonotonic src K) :
    IsInjective src prod K := by
  intro c c' hne hcompat hpos
  rcases hpos with hposc | hposc'
  · have hcompat' : (fun s => (c s : ℝ) - (c' s : ℝ)) ∈ stoichiometricSubspace src prod := by
      have heq : (fun s => (c s : ℝ) - (c' s : ℝ)) = -(fun s => (c' s : ℝ) - (c s : ℝ)) := by
        funext s
        simp only [Pi.neg_apply]
        ring
      rw [heq]
      exact Submodule.neg_mem _ hcompat
    have h := injective_of_concordant_of_pos src prod hCon K hWM c' c (Ne.symm hne) hcompat' hposc
    exact Ne.symm h
  · exact injective_of_concordant_of_pos src prod hCon K hWM c c' hne hcompat hposc'

private theorem exists_weights_of_real {Species : Type*} [Fintype Species]
    (S : Finset Species) (m : Species → ℝ) (σ : Species → ℝ) (α : ℝ)
    (hpos : ∀ s ∈ S, 0 < m s) (hzero : ∀ s ∉ S, m s = 0)
    (hsum : ∑ s, m s * σ s = α) :
    ∃ w : Species → ℝ≥0, (∀ s ∈ S, 0 < w s) ∧ (∀ s ∉ S, w s = 0) ∧
      (∑ s, (w s : ℝ) * σ s = α) := by
  have hm : ∀ s, 0 ≤ m s := by
    intro s
    by_cases hs : s ∈ S
    · exact le_of_lt (hpos s hs)
    · rw [hzero s hs]
  set w : Species → ℝ≥0 := fun s => ⟨m s, hm s⟩
  have hcoe : ∀ s, (w s : ℝ) = m s := fun s => rfl
  refine ⟨w, ?_, ?_, ?_⟩
  · intro s hs
    have h2 : 0 < (w s : ℝ) := by
      rw [hcoe]
      exact hpos s hs
    exact NNReal.coe_pos.mp h2
  · intro s hs
    apply NNReal.eq
    rw [hcoe]
    exact hzero s hs
  · simpa [hcoe] using hsum

open scoped Classical in
private theorem exists_weights_single {Species : Type*} [Fintype Species]
    (S : Finset Species) (σ : Species → ℝ) (sstar : Species) (hsstar : sstar ∈ S)
    (α ε : ℝ) (hε : 0 < ε)
    (hq : 0 < (α - ε * (∑ s ∈ S.erase sstar, σ s)) / σ sstar) :
    ∃ w : Species → ℝ≥0, (∀ s ∈ S, 0 < w s) ∧ (∀ s ∉ S, w s = 0) ∧
      (∑ s, (w s : ℝ) * σ s = α) := by
  set T : ℝ := ∑ s ∈ S.erase sstar, σ s with hT
  have hσne : σ sstar ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hq
    simp at hq
  set m : Species → ℝ := fun s => if s = sstar then (α - ε * T) / σ sstar
    else if s ∈ S then ε else 0 with hm
  have hmstar : m sstar = (α - ε * T) / σ sstar := by simp [hm]
  have hmpos : ∀ s ∈ S, 0 < m s := by
    intro s hs
    by_cases heq : s = sstar
    · rw [heq, hmstar]
      exact hq
    · have hms : m s = ε := by simp [hm, heq, hs]
      rw [hms]
      exact hε
  have hmzero : ∀ s ∉ S, m s = 0 := by
    intro s hs
    have hne : s ≠ sstar := fun he => hs (he.symm ▸ hsstar)
    simp [hm, hne, hs]
  have hstar : m sstar * σ sstar = α - ε * T := by
    rw [hmstar, div_mul_cancel₀ _ hσne]
  have herase : ∑ s ∈ S.erase sstar, m s * σ s = ε * T := by
    have harg : ∀ s ∈ S.erase sstar, m s * σ s = ε * σ s := by
      intro s hs
      rw [Finset.mem_erase] at hs
      have hms : m s = ε := by simp [hm, hs.1, hs.2]
      rw [hms]
    calc ∑ s ∈ S.erase sstar, m s * σ s = ∑ s ∈ S.erase sstar, ε * σ s :=
          Finset.sum_congr rfl harg
      _ = ε * T := by rw [hT]; exact (Finset.mul_sum _ _ _).symm
  have hsplit : m sstar * σ sstar + ∑ s ∈ S.erase sstar, m s * σ s =
      ∑ s ∈ S, m s * σ s :=
    Finset.add_sum_erase S (fun s => m s * σ s) hsstar
  have hsub : ∑ s ∈ S, m s * σ s = ∑ s, m s * σ s := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro s _ hsS
    rw [hmzero s hsS, zero_mul]
  have hsum : ∑ s, m s * σ s = α := by
    rw [← hsub, ← hsplit, hstar, herase]
    ring
  exact exists_weights_of_real S m σ α hmpos hmzero hsum

open scoped Classical in
private theorem exists_weights_mixed {Species : Type*} [Fintype Species]
    (S : Finset Species) (σ : Species → ℝ) (p q : Species) (hpS : p ∈ S) (hqS : q ∈ S)
    (hpos : 0 < σ p) (hneg : σ q < 0) :
    ∃ w : Species → ℝ≥0, (∀ s ∈ S, 0 < w s) ∧ (∀ s ∉ S, w s = 0) ∧
      (∑ s, (w s : ℝ) * σ s = 0) := by
  have hpq : p ≠ q := by
    intro he
    rw [he] at hpos
    linarith
  have hqerase : q ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hqS⟩
  set U : ℝ := ∑ s ∈ (S.erase p).erase q, σ s with hU
  set b : ℝ := -σ q with hb
  have hbpos : 0 < b := by
    rw [hb]
    exact neg_pos.mpr hneg
  have hbne : b ≠ 0 := hbpos.ne'
  set mq : ℝ := (|U| + 1) / b with hmq
  have hmqpos : 0 < mq := by
    rw [hmq]
    apply div_pos _ hbpos
    have hU0 : (0 : ℝ) ≤ |U| := abs_nonneg U
    linarith
  have hmqmul : mq * b = |U| + 1 := by
    rw [hmq]
    exact div_mul_cancel₀ _ hbne
  have hnum : 0 < mq * b - U := by
    have hle : U ≤ |U| := le_abs_self U
    linarith
  set mp : ℝ := (mq * b - U) / σ p with hmp
  have hmppos : 0 < mp := by
    rw [hmp]
    exact div_pos hnum hpos
  set m : Species → ℝ := fun s => if s = p then mp else if s = q then mq
    else if s ∈ S then 1 else 0 with hm
  have hmp_eq : m p = mp := by simp [hm]
  have hmq_eq : m q = mq := by simp [hm, Ne.symm hpq]
  have hmpos : ∀ s ∈ S, 0 < m s := by
    intro s hs
    by_cases heqp : s = p
    · rw [heqp, hmp_eq]
      exact hmppos
    · by_cases heqq : s = q
      · rw [heqq, hmq_eq]
        exact hmqpos
      · have hms : m s = 1 := by simp [hm, heqp, heqq, hs]
        rw [hms]
        exact zero_lt_one
  have hmzero : ∀ s ∉ S, m s = 0 := by
    intro s hs
    have hnep : s ≠ p := fun he => hs (he.symm ▸ hpS)
    have hneq : s ≠ q := fun he => hs (he.symm ▸ hqS)
    simp [hm, hnep, hneq, hs]
  have hpstar : m p * σ p = mq * b - U := by
    rw [hmp_eq, hmp, div_mul_cancel₀ _ hpos.ne']
  have hqstar : m q * σ q = -(mq * b) := by
    rw [hmq_eq]
    have hqb : σ q = -b := by rw [hb, neg_neg]
    rw [hqb]
    ring
  have hrest : ∑ s ∈ (S.erase p).erase q, m s * σ s = U := by
    have harg : ∀ s ∈ (S.erase p).erase q, m s * σ s = 1 * σ s := by
      intro s hs
      rw [Finset.mem_erase] at hs
      obtain ⟨hne1, hs1⟩ := hs
      rw [Finset.mem_erase] at hs1
      obtain ⟨hne2, hs2⟩ := hs1
      have hms : m s = 1 := by simp [hm, hne2, hne1, hs2]
      rw [hms]
    calc ∑ s ∈ (S.erase p).erase q, m s * σ s = ∑ s ∈ (S.erase p).erase q, 1 * σ s :=
          Finset.sum_congr rfl harg
      _ = U := by
          rw [hU]
          apply Finset.sum_congr rfl
          intro s _
          exact one_mul _
  have hsplit1 : m p * σ p + ∑ s ∈ S.erase p, m s * σ s = ∑ s ∈ S, m s * σ s :=
    Finset.add_sum_erase S (fun s => m s * σ s) hpS
  have hsplit2 : m q * σ q + ∑ s ∈ (S.erase p).erase q, m s * σ s =
      ∑ s ∈ S.erase p, m s * σ s :=
    Finset.add_sum_erase (S.erase p) (fun s => m s * σ s) hqerase
  have hsub : ∑ s ∈ S, m s * σ s = ∑ s, m s * σ s := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro s _ hsS
    rw [hmzero s hsS, zero_mul]
  have hsum : ∑ s, m s * σ s = 0 := by
    rw [← hsub, ← hsplit1, ← hsplit2, hpstar, hqstar, hrest]
    ring
  exact exists_weights_of_real S m σ 0 hmpos hmzero hsum

open scoped Classical in
private theorem exists_weights_zero {Species : Type*} [Fintype Species]
    (S : Finset Species) (σ : Species → ℝ) (α : ℝ) (hα : α = 0)
    (hall : ∀ s ∈ S, σ s = 0) :
    ∃ w : Species → ℝ≥0, (∀ s ∈ S, 0 < w s) ∧ (∀ s ∉ S, w s = 0) ∧
      (∑ s, (w s : ℝ) * σ s = α) := by
  set m : Species → ℝ := fun s => if s ∈ S then 1 else 0 with hm
  have hm1 : ∀ s ∈ S, m s = 1 := fun s hs => by simp [hm, hs]
  have hm0 : ∀ s ∉ S, m s = 0 := fun s hs => by simp [hm, hs]
  have hsum : ∑ s, m s * σ s = α := by
    have hterms : ∀ s, m s * σ s = 0 := by
      intro s
      by_cases hs : s ∈ S
      · rw [hm1 s hs, hall s hs, mul_zero]
      · rw [hm0 s hs, zero_mul]
    rw [hα]
    have hcongr : (∑ s, m s * σ s) = ∑ s, 0 := Finset.sum_congr rfl (fun s _ => hterms s)
    rw [hcongr, Finset.sum_const_zero]
  exact exists_weights_of_real S m σ α
    (fun s hs => by rw [hm1 s hs]; exact zero_lt_one) hm0 hsum

open scoped Classical in
private theorem exists_reaction_weights {Species Reaction : Type*} [Fintype Species]
    (src : Reaction → Species → ℝ≥0) (σ : Species → ℝ) (α : Reaction → ℝ)
    (h1 : ∀ r, α r ≠ 0 → ∃ s ∈ Function.support (src r),
      Real.sign (σ s) = Real.sign (α r))
    (h2 : ∀ r, α r = 0 →
      (∀ s ∈ Function.support (src r), σ s = 0) ∨
      ∃ s ∈ Function.support (src r), ∃ t ∈ Function.support (src r),
        Real.sign (σ s) = -Real.sign (σ t) ∧ Real.sign (σ s) ≠ 0)
    (r : Reaction) :
    ∃ w : Species → ℝ≥0, (∀ s ∈ Function.support (src r), 0 < w s) ∧
      (∀ s ∉ Function.support (src r), w s = 0) ∧
      (∑ s, (w s : ℝ) * σ s = α r) := by
  set S : Finset Species := Finset.univ.filter (fun s => s ∈ Function.support (src r))
    with hS
  have hmem : ∀ s, s ∈ S ↔ s ∈ Function.support (src r) := by
    intro s
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hα : α r = 0
  · rcases h2 r hα with hall | ⟨s, hs, t, ht, hsign, hne⟩
    · obtain ⟨w, hwpos, hwzero, hsum⟩ :=
        exists_weights_zero S σ (α r) hα (fun s hs => hall s ((hmem s).mp hs))
      exact ⟨w, fun s hs => hwpos s ((hmem s).mpr hs),
        fun s hs => hwzero s (fun h => hs ((hmem s).mp h)), hsum⟩
    · rcases mixed_of_sign hsign hne with ⟨hspos, htneg⟩ | ⟨hsneg, htpos⟩
      · obtain ⟨w, hwpos, hwzero, hsum⟩ :=
          exists_weights_mixed S σ s t ((hmem s).mpr hs) ((hmem t).mpr ht) hspos htneg
        refine ⟨w, fun s hs => hwpos s ((hmem s).mpr hs),
          fun s hs => hwzero s (fun h => hs ((hmem s).mp h)), ?_⟩
        rw [hsum, hα]
      · obtain ⟨w, hwpos, hwzero, hsum⟩ :=
          exists_weights_mixed S σ t s ((hmem t).mpr ht) ((hmem s).mpr hs) htpos hsneg
        refine ⟨w, fun s hs => hwpos s ((hmem s).mpr hs),
          fun s hs => hwzero s (fun h => hs ((hmem s).mp h)), ?_⟩
        rw [hsum, hα]
  · obtain ⟨sstar, hstar, hsign⟩ := h1 r hα
    set T : ℝ := ∑ s ∈ S.erase sstar, σ s with hT
    set ε : ℝ := |α r| / (2 * (|T| + 1)) with hεdef
    have hD0 : (0 : ℝ) < 2 * (|T| + 1) := by
      have hT0 : (0 : ℝ) ≤ |T| := abs_nonneg T
      linarith
    have hTabs : |T| < 2 * (|T| + 1) := by
      have hT0 : (0 : ℝ) ≤ |T| := abs_nonneg T
      linarith
    have hαabs : (0 : ℝ) < |α r| := abs_pos.mpr hα
    have hε : 0 < ε := by
      rw [hεdef]
      exact div_pos hαabs hD0
    have hmul : |α r| * |T| < |α r| * (2 * (|T| + 1)) :=
      mul_lt_mul_of_pos_left hTabs hαabs
    have habs : ε * |T| < |α r| := by
      rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ hD0]
      exact hmul
    have hεT : |ε * T| = ε * |T| := by
      rw [abs_mul, abs_of_pos hε]
    have hmem_star : sstar ∈ S := (hmem sstar).mpr hstar
    rcases lt_trichotomy (α r) 0 with hneg | hzero | hpos
    · have hsignσ : Real.sign (σ sstar) = -1 := by
        rw [hsign, Real.sign_of_neg hneg]
      have hσneg : σ sstar < 0 := neg_of_sign_eq_neg_one hsignσ
      have hq : 0 < (α r - ε * T) / σ sstar := by
        apply div_pos_of_neg_of_neg _ hσneg
        have h2 : |ε * T| < -α r := by
          have h3 : -α r = |α r| := (abs_of_neg hneg).symm
          rw [h3, hεT]
          exact habs
        have h1 : -|ε * T| ≤ ε * T := neg_abs_le _
        linarith
      obtain ⟨w, hwpos, hwzero, hsum⟩ :=
        exists_weights_single S σ sstar hmem_star (α r) ε hε hq
      exact ⟨w, fun s hs => hwpos s ((hmem s).mpr hs),
        fun s hs => hwzero s (fun h => hs ((hmem s).mp h)), hsum⟩
    · exact absurd hzero hα
    · have hsignσ : Real.sign (σ sstar) = 1 := by
        rw [hsign, Real.sign_of_pos hpos]
      have hσpos : 0 < σ sstar := pos_of_sign_eq_one hsignσ
      have hq : 0 < (α r - ε * T) / σ sstar := by
        apply div_pos _ hσpos
        have h2 : |ε * T| < α r := by
          have h3 : α r = |α r| := (abs_of_pos hpos).symm
          rw [h3, hεT]
          exact habs
        have h1 : ε * T ≤ |ε * T| := le_abs_self _
        linarith
      obtain ⟨w, hwpos, hwzero, hsum⟩ :=
        exists_weights_single S σ sstar hmem_star (α r) ε hε hq
      exact ⟨w, fun s hs => hwpos s ((hmem s).mpr hs),
        fun s hs => hwzero s (fun h => hs ((hmem s).mp h)), hsum⟩

open scoped Classical in
private theorem exists_noninjective_of_discordant {Species Reaction : Type*}
    [Finite Species] [Fintype Reaction] (src prod : Reaction → Species → ℝ≥0)
    (hDis : ¬ IsConcordant src prod) :
    ∃ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
      IsWeaklyMonotonic src K ∧ ¬ IsInjective src prod K := by
  let _fint : Fintype Species := Fintype.ofFinite Species
  rw [IsConcordant, not_not] at hDis
  obtain ⟨α, σ, hL, hσS, hσne, h1, h2⟩ := hDis
  have key : ∀ r, ∃ w : Species → ℝ≥0, (∀ s ∈ Function.support (src r), 0 < w s) ∧
      (∀ s ∉ Function.support (src r), w s = 0) ∧
      (∑ s, (w s : ℝ) * σ s = α r) :=
    fun r => exists_reaction_weights src σ α h1 h2 r
  choose w hwpos hwzero hsum using key
  set c0 : Species → ℝ≥0 := fun s => ⟨max (-σ s) 0 + 1, by
    have h : (0 : ℝ) ≤ max (-σ s) 0 := le_max_right _ _
    linarith⟩
  set c1 : Species → ℝ≥0 := fun s => ⟨max (-σ s) 0 + 1 + σ s, by
    by_cases hs : σ s < 0
    · have hmax : max (-σ s) 0 = -σ s := max_eq_left (le_of_lt (neg_pos.mpr hs))
      rw [hmax]
      linarith
    · have h0 : (0 : ℝ) ≤ σ s := le_of_not_gt hs
      have hmax : max (-σ s) 0 = 0 := max_eq_right (by linarith)
      rw [hmax]
      linarith⟩
  have hcoe0 : ∀ s, (c0 s : ℝ) = max (-σ s) 0 + 1 := fun s => rfl
  have hcoe1 : ∀ s, (c1 s : ℝ) = max (-σ s) 0 + 1 + σ s := fun s => rfl
  have hpos0 : ∀ s, 0 < c0 s := by
    intro s
    have h2 : (0 : ℝ) < (c0 s : ℝ) := by
      rw [hcoe0]
      have h : (0 : ℝ) ≤ max (-σ s) 0 := le_max_right _ _
      linarith
    exact NNReal.coe_pos.mpr h2
  have hpos1 : ∀ s, 0 < c1 s := by
    intro s
    have h2 : (0 : ℝ) < (c1 s : ℝ) := by
      rw [hcoe1]
      by_cases hs : σ s < 0
      · have hmax : max (-σ s) 0 = -σ s := max_eq_left (le_of_lt (neg_pos.mpr hs))
        rw [hmax]
        linarith
      · have h0 : (0 : ℝ) ≤ σ s := le_of_not_gt hs
        have hmax : max (-σ s) 0 = 0 := max_eq_right (by linarith)
        rw [hmax]
        linarith
    exact NNReal.coe_pos.mpr h2
  have hdiff : ∀ s, (c1 s : ℝ) - (c0 s : ℝ) = σ s := by
    intro s
    rw [hcoe0, hcoe1]
    ring
  have hne01 : c1 ≠ c0 := by
    intro heq
    apply hσne
    funext s
    have hdiff_s := hdiff s
    rw [congrFun heq s] at hdiff_s
    simp only [sub_self] at hdiff_s
    rw [Pi.zero_apply]
    exact hdiff_s.symm
  have hcompat01 : (fun s => (c1 s : ℝ) - (c0 s : ℝ)) ∈ stoichiometricSubspace src prod := by
    have heq : (fun s => (c1 s : ℝ) - (c0 s : ℝ)) = σ := funext hdiff
    rw [heq]
    exact hσS
  have hsupp0 : ∀ r, Function.support (src r) ⊆ Function.support c0 := by
    intro r s _
    rw [Function.mem_support]
    exact (hpos0 s).ne'
  have hsupp1 : ∀ r, Function.support (src r) ⊆ Function.support c1 := by
    intro r s _
    rw [Function.mem_support]
    exact (hpos1 s).ne'
  set K : Reaction → (Species → ℝ≥0) → ℝ≥0 :=
    fun r c => if Function.support (src r) ⊆ Function.support c
      then 1 + ∑ s, w r s * c s else 0 with hK
  have hKsupp : ∀ r c, Function.support (src r) ⊆ Function.support c →
      K r c = 1 + ∑ s, w r s * c s := by
    intro r c h
    rw [hK]
    exact ite_eq_left h
  have hKnsupp : ∀ r c, ¬ Function.support (src r) ⊆ Function.support c →
      K r c = 0 := by
    intro r c h
    rw [hK]
    exact ite_eq_right h
  have hkin : IsKinetics src K := by
    intro r c
    by_cases h : Function.support (src r) ⊆ Function.support c
    · rw [hKsupp r c h]
      have hnn : (0 : ℝ≥0) ≤ ∑ s, w r s * c s :=
        Finset.sum_nonneg (fun s _ => zero_le)
      have hpos : (0 : ℝ≥0) < 1 + ∑ s, w r s * c s :=
        add_pos_of_pos_of_nonneg zero_lt_one hnn
      simp [h, hpos]
    · rw [hKnsupp r c h]
      simp [h]
  have hmono : ∀ (c c' : Species → ℝ≥0) (r : Reaction),
      Function.support (src r) ⊆ Function.support c →
      Function.support (src r) ⊆ Function.support c' →
      (K r c < K r c' → ∃ s ∈ Function.support (src r), c s < c' s) ∧
      (K r c' = K r c →
        (∀ s ∈ Function.support (src r), c' s = c s) ∨
        ∃ s ∈ Function.support (src r), ∃ t ∈ Function.support (src r),
          c s < c' s ∧ c' t < c t) := by
    intro c c' r hc hc'
    rw [hKsupp r c hc, hKsupp r c' hc']
    constructor
    · intro hlt
      have hlt' : ∑ s, w r s * c s < ∑ s, w r s * c' s :=
        (add_lt_add_iff_left 1).mp hlt
      by_contra hcon
      have hle : ∀ s ∈ Function.support (src r), c' s ≤ c s := by
        intro s hs
        by_contra hlt2
        exact hcon ⟨s, hs, lt_of_not_ge hlt2⟩
      have hsumle : ∑ s, w r s * c' s ≤ ∑ s, w r s * c s := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : s ∈ Function.support (src r)
        · exact mul_le_mul_of_nonneg_left (hle s hs) zero_le
        · rw [hwzero r s hs]
          simp
      exact absurd hlt' (not_lt_of_ge hsumle)
    · intro heq
      have heq' : ∑ s, w r s * c' s = ∑ s, w r s * c s :=
        add_left_cancel_iff.mp heq
      by_cases hall : ∀ s ∈ Function.support (src r), c' s = c s
      · exact Or.inl hall
      · right
        have hex : ∃ s ∈ Function.support (src r), c' s ≠ c s := by
          by_contra hcon2
          apply hall
          intro s hs
          by_contra hne2
          exact hcon2 ⟨s, hs, hne2⟩
        obtain ⟨s0, hs0, hne0⟩ := hex
        rcases lt_or_gt_of_ne hne0 with hlt0 | hgt0
        · have hexS : ∃ s ∈ Function.support (src r), c s < c' s := by
            by_contra hcon3
            have hle : ∀ s ∈ Function.support (src r), c' s ≤ c s := by
              intro s hs
              by_contra hlt2
              exact hcon3 ⟨s, hs, lt_of_not_ge hlt2⟩
            have hle_terms : ∀ s ∈ Finset.univ, w r s * c' s ≤ w r s * c s := by
              intro s _
              by_cases hs : s ∈ Function.support (src r)
              · exact mul_le_mul_of_nonneg_left (hle s hs) zero_le
              · rw [hwzero r s hs]
                simp
            have hlt_term : ∃ s ∈ Finset.univ, w r s * c' s < w r s * c s :=
              ⟨s0, Finset.mem_univ s0,
                mul_lt_mul_of_pos_left hlt0 (hwpos r s0 hs0)⟩
            have hlt_sum := Finset.sum_lt_sum hle_terms hlt_term
            rw [heq'] at hlt_sum
            simp at hlt_sum
          obtain ⟨s, hs, hltS⟩ := hexS
          exact ⟨s, hs, s0, hs0, hltS, hlt0⟩
        · have hexT : ∃ t ∈ Function.support (src r), c' t < c t := by
            by_contra hcon3
            have hle : ∀ t ∈ Function.support (src r), c t ≤ c' t := by
              intro t ht
              by_contra hlt2
              exact hcon3 ⟨t, ht, lt_of_not_ge hlt2⟩
            have hle_terms : ∀ s ∈ Finset.univ, w r s * c s ≤ w r s * c' s := by
              intro s _
              by_cases hs : s ∈ Function.support (src r)
              · exact mul_le_mul_of_nonneg_left (hle s hs) zero_le
              · rw [hwzero r s hs]
                simp
            have hlt_term : ∃ s ∈ Finset.univ, w r s * c s < w r s * c' s :=
              ⟨s0, Finset.mem_univ s0,
                mul_lt_mul_of_pos_left hgt0 (hwpos r s0 hs0)⟩
            have hlt_sum := Finset.sum_lt_sum hle_terms hlt_term
            rw [← heq'] at hlt_sum
            simp at hlt_sum
          obtain ⟨t, ht, hltT⟩ := hexT
          exact ⟨s0, hs0, t, ht, hgt0, hltT⟩
  have hKcoe : ∀ r c, Function.support (src r) ⊆ Function.support c →
      (K r c : ℝ) = 1 + ∑ s, (w r s : ℝ) * (c s : ℝ) := by
    intro r c h
    rw [hKsupp r c h, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sum]
    refine congrArg (1 + ·) (Finset.sum_congr rfl (fun s _ => NNReal.coe_mul _ _))
  have hnoninj : ¬ IsInjective src prod K := by
    intro hinj
    have hcontra := hinj c0 c1 hne01 hcompat01 (Or.inr hpos1)
    apply hcontra
    have hdiffK : ∀ r, (K r c1 : ℝ) - (K r c0 : ℝ) = α r := by
      intro r
      rw [hKcoe r c1 (hsupp1 r), hKcoe r c0 (hsupp0 r)]
      have hsumEq : (∑ s, (w r s : ℝ) * (c1 s : ℝ)) - (∑ s, (w r s : ℝ) * (c0 s : ℝ))
          = ∑ s, (w r s : ℝ) * σ s := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        rw [← mul_sub, hdiff s]
      have h2 := hsum r
      linarith
    have hcalc : speciesFormationRate src prod K c1 - speciesFormationRate src prod K c0 = 0 := by
      have hsub : coefficientMap src prod (fun r => (K r c1 : ℝ) - (K r c0 : ℝ)) =
          coefficientMap src prod (fun r => (K r c1 : ℝ)) -
            coefficientMap src prod (fun r => (K r c0 : ℝ)) :=
        coefficientMap_sub src prod _ _
      have harg : (fun r => (K r c1 : ℝ) - (K r c0 : ℝ)) = α := funext hdiffK
      have hL' : coefficientMap src prod (fun r => (K r c1 : ℝ) - (K r c0 : ℝ)) = 0 := by
        rw [harg]
        exact hL
      rw [hsub] at hL'
      exact hL'
    exact sub_eq_zero.mp hcalc
  exact ⟨K, ⟨hkin, hmono⟩, hnoninj⟩

-- The `[Fintype Species]` hypothesis is retained for compatibility with the pinned statement.
set_option linter.unusedFintypeInType false in
/-- A reaction network is concordant if and only if every weakly monotonic kinetics
on it is injective. In particular, a discordant network admits a weakly monotonic
kinetics that is not injective. For a concordant network and any weakly monotonic kinetics,
two stoichiometrically compatible equilibria with at least one strictly positive must
coincide.

Species and reactions are finite, reaction endpoints are distinct, and distinct
reaction indices have distinct ordered endpoints, as in the source's Definition 3.2.
The complex set is the union of the ranges of `src` and `prod`, so it is finite and
each complex participates in a reaction. Coefficients are nonnegative reals; the
kinetics has no continuity or differentiability requirement.

Source: Guy Shinar and Martin Feinberg, "Concordant chemical reaction networks",
Mathematical Biosciences 240 (2012), 92–113,
https://doi.org/10.1016/j.mbs.2012.05.004; numbering in arXiv:1109.2923,
Definitions 3.2, 3.8, 4.1, 4.3, 4.5, Propositions 4.8–4.9 and Theorem 4.11. -/
public theorem isConcordant_iff_forall_isInjective
    (Species Reaction : Type*) [Fintype Species] [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)
    (hDistinct : ∀ r, src r ≠ prod r)
    (hReactions : Function.Injective fun r => (src r, prod r)) :
    (IsConcordant src prod ↔
      ∀ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K → IsInjective src prod K) ∧
    (¬ IsConcordant src prod →
      ∃ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K ∧ ¬ IsInjective src prod K) ∧
    (IsConcordant src prod →
      ∀ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K →
        ∀ c c' : Species → ℝ≥0,
          (fun s => (c' s : ℝ) - (c s : ℝ)) ∈ stoichiometricSubspace src prod →
          ((∀ s, 0 < c s) ∨ (∀ s, 0 < c' s)) →
          speciesFormationRate src prod K c = 0 →
          speciesFormationRate src prod K c' = 0 → c' = c) := by
  -- The network well-formedness hypotheses are part of the pinned statement;
  -- the argument below does not need them.
  have _hD := hDistinct
  have _hR := hReactions
  have hA : IsConcordant src prod ↔
      ∀ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K → IsInjective src prod K := by
    constructor
    · intro hCon K hWM
      exact injective_of_concordant src prod hCon K hWM
    · intro hall
      by_contra hDis
      obtain ⟨K, hWM, hnoninj⟩ := exists_noninjective_of_discordant src prod hDis
      exact hnoninj (hall K hWM)
  refine ⟨hA, ?_, ?_⟩
  · intro hDis
    by_contra hcon
    have hall : ∀ K : Reaction → (Species → ℝ≥0) → ℝ≥0,
        IsWeaklyMonotonic src K → IsInjective src prod K := by
      intro K hWM
      by_contra hni
      exact hcon ⟨K, hWM, hni⟩
    exact hDis (hA.mpr hall)
  · intro hCon K hWM c c' hcompat hpos hfc hfc'
    by_contra hne
    have hinj := (hA.mp hCon) K hWM c c' hne hcompat hpos
    rw [hfc, hfc'] at hinj
    simp at hinj

end WantedExt.Biology.ConcordanceWanted
