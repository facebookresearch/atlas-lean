/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Tactic.Ring

/-!
# Mixed-inhibition mechanism

* `WantedExt.Biology.MixedInhibitionWanted.massActionField_mixedNetwork` computes the
  seven components of the mass-action field, verifies the reaction exclusions, and
  gives the Michaelis and dissociation constants.
-/

@[expose] public section

namespace WantedExt.Biology.MixedInhibitionWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant substrateRate)

/-- The seven species: substrate `S`, inhibitor `I`, free enzyme `E`,
enzyme–substrate complex `ES`, dead-end enzyme–inhibitor complex `EI`, dead-end
ternary complex `ESI`, product `P`. -/
inductive Species
  | S | I | E | ES | EI | ESI | P
  deriving DecidableEq, Repr

instance : Fintype Species where
  elems := {Species.S, Species.I, Species.E, Species.ES, Species.EI, Species.ESI, Species.P}
  complete := by
    intro x
    cases x <;> simp

/-- The seven reactions: `E + S → ES` (`bindS`), `ES → E + S` (`unbindS`),
`ES → E + P` (`catalyze`), `E + I → EI` (`bindI`), `EI → E + I` (`unbindI`),
`ES + I → ESI` (`bindESI`), `ESI → ES + I` (`unbindESI`). -/
inductive Reaction
  | bindS | unbindS | catalyze | bindI | unbindI | bindESI | unbindESI
  deriving DecidableEq, Repr

instance : Fintype Reaction where
  elems := {Reaction.bindS, Reaction.unbindS, Reaction.catalyze, Reaction.bindI,
    Reaction.unbindI, Reaction.bindESI, Reaction.unbindESI}
  complete := by
    intro x
    cases x <;> simp

/-- Source complexes of the seven reactions: `E + S`, `ES`, `ES`, `E + I`, `EI`,
`ES + I`, `ESI`, in reaction order. -/
def mixedSrc : Reaction → Species → ℕ
  | .bindS, s => if s = .E ∨ s = .S then 1 else 0
  | .unbindS, s => if s = .ES then 1 else 0
  | .catalyze, s => if s = .ES then 1 else 0
  | .bindI, s => if s = .E ∨ s = .I then 1 else 0
  | .unbindI, s => if s = .EI then 1 else 0
  | .bindESI, s => if s = .ES ∨ s = .I then 1 else 0
  | .unbindESI, s => if s = .ESI then 1 else 0

/-- Product complexes of the seven reactions: `ES`, `E + S`, `E + P`, `EI`, `E + I`,
`ESI`, `ES + I`, in reaction order. -/
def mixedProd : Reaction → Species → ℕ
  | .bindS, s => if s = .ES then 1 else 0
  | .unbindS, s => if s = .E ∨ s = .S then 1 else 0
  | .catalyze, s => if s = .E ∨ s = .P then 1 else 0
  | .bindI, s => if s = .EI then 1 else 0
  | .unbindI, s => if s = .E ∨ s = .I then 1 else 0
  | .bindESI, s => if s = .ESI then 1 else 0
  | .unbindESI, s => if s = .ES ∨ s = .I then 1 else 0

/-- The restricted mixed-inhibition reaction network on the seven species, with the seven
reactions `E + S → ES`, `ES → E + S`, `ES → E + P`, `E + I → EI`, `EI → E + I`,
`ES + I → ESI`, `ESI → ES + I`. Exactly these seven: no step `EI + S ⇌ ESI` and no
product-forming step from `ESI` (see `massActionField_mixedNetwork`). -/
def mixedNetwork : ReactionNetwork Species Reaction :=
  ⟨mixedSrc, mixedProd⟩

/-- Rate constants `k₁, k₋₁, k₂, k₃, k₋₃, k₄, k₋₄` (`k₁`, `kb`, `k₂`, `k₃`, `kb₃`, `k₄`,
`kb₄` in Lean) for the seven reactions, in reaction order. -/
def mixedRates (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ) : Reaction → ℝ
  | .bindS => k₁
  | .unbindS => kb
  | .catalyze => k₂
  | .bindI => k₃
  | .unbindI => kb₃
  | .bindESI => k₄
  | .unbindESI => kb₄

/-- Inhibitor rate `i' = -k₃ e i + kb₃ y - k₄ c i + kb₄ z`. Concentration arguments in
species order. -/
def inhibitorRate (k₃ kb₃ k₄ kb₄ i e c y z : ℝ) : ℝ :=
  -k₃ * e * i + kb₃ * y - k₄ * c * i + kb₄ * z

/-- Enzyme–substrate complex rate `c' = k₁ e s - (kb + k₂) c - k₄ c i + kb₄ z`.
Concentration arguments in species order. -/
def esComplexRate (k₁ kb k₂ k₄ kb₄ s i e c z : ℝ) : ℝ :=
  k₁ * e * s - (kb + k₂) * c - k₄ * c * i + kb₄ * z

/-- Enzyme–inhibitor complex rate `y' = k₃ e i - kb₃ y`. Concentration arguments in
species order. -/
def eiComplexRate (k₃ kb₃ i e y : ℝ) : ℝ :=
  k₃ * e * i - kb₃ * y

/-- Ternary complex rate `z' = k₄ c i - kb₄ z`. Concentration arguments in species
order. -/
def esiComplexRate (k₄ kb₄ i c z : ℝ) : ℝ :=
  k₄ * c * i - kb₄ * z

/-- Free-enzyme rate `e' = -c' - y' - z'`, from the complex rates above. Concentration
arguments in species order. -/
def enzymeRate (k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i e c y z : ℝ) : ℝ :=
  -(esComplexRate k₁ kb k₂ k₄ kb₄ s i e c z) - eiComplexRate k₃ kb₃ i e y -
    esiComplexRate k₄ kb₄ i c z

/-- A solution of the mixed-inhibition mass-action system on `[0, ∞)`:
`s' = -k₁ e s + kb c`, `i' = -k₃ e i + kb₃ y - k₄ c i + kb₄ z`, `p' = k₂ c`,
`c' = k₁ e s - (kb + k₂) c - k₄ c i + kb₄ z`, `y' = k₃ e i - kb₃ y`,
`z' = k₄ c i - kb₄ z`, `e' = -c' - y' - z'`. Concentrations in species order. -/
structure IsSolution (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ) (s i e c y z p : ℝ → ℝ) : Prop where
  hasDerivAt_substrate : ∀ t, 0 ≤ t → HasDerivAt s (substrateRate k₁ kb (s t) (c t) (e t)) t
  hasDerivAt_inhibitor : ∀ t, 0 ≤ t →
    HasDerivAt i (inhibitorRate k₃ kb₃ k₄ kb₄ (i t) (e t) (c t) (y t) (z t)) t
  hasDerivAt_enzyme : ∀ t, 0 ≤ t →
    HasDerivAt e
      (enzymeRate k₁ kb k₂ k₃ kb₃ k₄ kb₄ (s t) (i t) (e t) (c t) (y t) (z t)) t
  hasDerivAt_complex : ∀ t, 0 ≤ t →
    HasDerivAt c (esComplexRate k₁ kb k₂ k₄ kb₄ (s t) (i t) (e t) (c t) (z t)) t
  hasDerivAt_eiComplex : ∀ t, 0 ≤ t →
    HasDerivAt y (eiComplexRate k₃ kb₃ (i t) (e t) (y t)) t
  hasDerivAt_esiComplex : ∀ t, 0 ≤ t →
    HasDerivAt z (esiComplexRate k₄ kb₄ (i t) (c t) (z t)) t
  hasDerivAt_product : ∀ t, 0 ≤ t → HasDerivAt p (k₂ * c t) t

/-- Dissociation constant `K_EI = kb₃ / k₃` of `EI` into `E + I`. -/
noncomputable def dissocEI (k₃ kb₃ : ℝ) : ℝ :=
  kb₃ / k₃

/-- Dissociation constant `K_ESI = kb₄ / k₄` of `ESI` into `ES + I`. -/
noncomputable def dissocESI (k₄ kb₄ : ℝ) : ℝ :=
  kb₄ / k₄

/-- The complex `EI + S` (one `EI` and one `S`): the excluded binding step. -/
def cxEIplusS : Species → ℕ :=
  fun q => if q = Species.EI ∨ q = Species.S then 1 else 0

/-- The complex `ESI` (one `ESI`). -/
def cxESI : Species → ℕ :=
  fun q => if q = Species.ESI then 1 else 0

/-- The complex `EI` (one `EI`). -/
def cxEI : Species → ℕ :=
  fun q => if q = Species.EI then 1 else 0

section Helpers

private lemma no_react_EIplusS_ESI : ¬ mixedNetwork.Reacts cxEIplusS cxESI := by
  rintro ⟨r, hsrc, _⟩
  have hEI := congrFun hsrc Species.EI
  have hS := congrFun hsrc Species.S
  cases r <;> simp [mixedNetwork, mixedSrc, cxEIplusS] at hEI hS

private lemma no_react_ESI_EIplusS : ¬ mixedNetwork.Reacts cxESI cxEIplusS := by
  rintro ⟨r, _, hprod⟩
  have hEI := congrFun hprod Species.EI
  have hS := congrFun hprod Species.S
  cases r <;> simp [mixedNetwork, mixedProd, cxEIplusS] at hEI hS

private lemma prod_P_eq_zero_of_src_ES_eq_zero (r : Reaction)
    (h : mixedNetwork.src r Species.ES = 0) : mixedNetwork.prod r Species.P = 0 := by
  cases r <;> first | rfl | simp [mixedNetwork, mixedSrc] at h

end Helpers

/-- **Mixed-inhibition mass-action field.** With real rate constants `k₁, kb, k₂, k₃, kb₃,
k₄, kb₄` (`kb = k₋₁`, `kb₃ = k₋₃`, `kb₄ = k₋₄`), in the model `k₁, k₂, k₃, kb₃, k₄,
kb₄ > 0` and `kb ≥ 0`, the mass-action vector field of `mixedNetwork` is exactly the
system `s' = -k₁ e s + kb c`, `i' = -k₃ e i + kb₃ y - k₄ c i + kb₄ z`, `p' = k₂ c`,
`c' = k₁ e s - (kb + k₂) c - k₄ c i + kb₄ z`, `y' = k₃ e i - kb₃ y`,
`z' = k₄ c i - kb₄ z`, `e' = -c' - y' - z'`. Moreover the restricted mechanism has no
step `EI + S ⇌ ESI` in either direction, and neither inhibitor complex makes product:
no reaction from `ESI` or from `EI` produces `P`. The mechanism's Michaelis constant is
`michaelisConstant k₁ kb k₂ = (kb + k₂) / k₁`; its inhibitor dissociation constants are
`dissocEI k₃ kb₃ = kb₃ / k₃` and `dissocESI k₄ kb₄ = kb₄ / k₄`.

Sources: A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms
and mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition
and Medicinal Chemistry 38(1) (2023) 2245168, Introduction and Results Cases I and IV,
https://doi.org/10.1080/14756366.2023.2245168; J. Eilertsen, S. Schnell and S. Walcher,
Bulletin of Mathematical Biology 85 (2023) article 48,
https://doi.org/10.1007/s11538-023-01150-7 (the uncompetitive special case; locators from
arXiv:2211.10836v2, Section 6.2, Eqs. (64) and (65),
https://arxiv.org/abs/2211.10836v2). -/
public theorem massActionField_mixedNetwork (k₁ kb k₂ k₃ kb₃ k₄ kb₄ : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃)
    (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb)
    (x : Species → ℝ) :
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.S =
      substrateRate k₁ kb (x Species.S) (x Species.ES) (x Species.E) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.I =
      inhibitorRate k₃ kb₃ k₄ kb₄ (x Species.I) (x Species.E) (x Species.ES)
        (x Species.EI) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.E =
      enzymeRate k₁ kb k₂ k₃ kb₃ k₄ kb₄ (x Species.S) (x Species.I) (x Species.E)
        (x Species.ES) (x Species.EI) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.ES =
      esComplexRate k₁ kb k₂ k₄ kb₄ (x Species.S) (x Species.I) (x Species.E)
        (x Species.ES) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.EI =
      eiComplexRate k₃ kb₃ (x Species.I) (x Species.E) (x Species.EI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.ESI =
      esiComplexRate k₄ kb₄ (x Species.I) (x Species.ES) (x Species.ESI) ∧
    (mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) x) Species.P =
      k₂ * x Species.ES ∧
    ¬ mixedNetwork.Reacts cxEIplusS cxESI ∧
    ¬ mixedNetwork.Reacts cxESI cxEIplusS ∧
    (∀ r, mixedNetwork.src r = cxESI → mixedNetwork.prod r Species.P = 0) ∧
    (∀ r, mixedNetwork.src r = cxEI → mixedNetwork.prod r Species.P = 0) ∧
    michaelisConstant k₁ kb k₂ = (kb + k₂) / k₁ ∧
    dissocEI k₃ kb₃ = kb₃ / k₃ ∧
    dissocESI k₄ kb₄ = kb₄ / k₄
    := by
  have _ := hk₁
  have _ := hk₂
  have _ := hk₃
  have _ := hkb₃
  have _ := hk₄
  have _ := hkb₄
  have _ := hkb
  have no_prod_ESI (r : Reaction) (h : mixedNetwork.src r = cxESI) :
      mixedNetwork.prod r Species.P = 0 :=
    prod_P_eq_zero_of_src_ES_eq_zero r (congrFun h Species.ES)
  have no_prod_EI (r : Reaction) (h : mixedNetwork.src r = cxEI) :
      mixedNetwork.prod r Species.P = 0 :=
    prod_P_eq_zero_of_src_ES_eq_zero r (congrFun h Species.ES)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, no_react_EIplusS_ESI, no_react_ESI_EIplusS,
    no_prod_ESI, no_prod_EI, rfl, rfl, rfl⟩ <;>
    simp [ReactionNetwork.massActionField, mixedNetwork, mixedSrc, mixedProd, mixedRates,
      Finset.univ, Fintype.elems, substrateRate, inhibitorRate, enzymeRate, esComplexRate,
      eiComplexRate, esiComplexRate] <;> ring

end WantedExt.Biology.MixedInhibitionWanted
