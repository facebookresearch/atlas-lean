/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Kolmogorov.Solomonoff.Universal
public import CSLibExt.Computability.Kolmogorov.Solomonoff.Mixture
public import CSLibExt.Computability.Kolmogorov.Solomonoff.Diagonal

/-!
# Solomonoff's prior and the measure mixture

The reference machine is an argument throughout. Its finite output observations give
the prior under independent fair input. Keeping only infinite continuations gives the
unnormalized mixture. Each value and conditional probability comes with the laws below.

The numbering of an alphabet specifies how the symbols are presented to computable
functions. Every finite alphabet admits such a numbering by transporting the one on
a finite ordinal using `Primcodable.ofEquiv` and `Fintype.equivFin`.
-/

@[expose] public section

namespace Cslib.Solomonoff

open Decidability Filter Topology

/-- Two functions on finite words and their conditional versions, with the observed
prefix as the first argument of each conditional. -/
structure Values (X : Type) where
  /-- Prior on finite output prefixes. -/
  M : List X → ℝ
  /-- Mixture restricted to infinite outputs. -/
  Mbar : List X → ℝ
  /-- Conditional prior. -/
  cond : List X → List X → ℝ
  /-- Conditional mixture. -/
  condBar : List X → List X → ℝ

variable {X : Type} [Fintype X] [Primcodable X] (U : Machine X)

/-- Laws for the prior and mixture of a specified machine over a finite numbered
alphabet. They include the prefix-free probability series, semimeasure and failure of
the measure law, the limit of extension sums, positive denominators and both ratios.
The prior's strict lower cut is Σ₁, Δ₂ and recognizable by a multi-stack machine.
Its strict upper cut is unrecognizable. -/
def Laws (v : Values X) : Prop :=
  (∀ x, v.M x = prior U x ∧ v.Mbar x = mixture U x) ∧
  (∀ x, (minimal U x).Pairwise (fun p q => ¬ p <+: q)) ∧
  (∀ x, v.M x = ∑' p : minimal U x, ((2 : ℝ)⁻¹) ^ p.val.length) ∧
  Semi v.M ∧ ¬ Mass v.M ∧
  (∀ x, Tendsto (fun n : ℕ => ∑ y : Fin n → X, v.M (x ++ List.ofFn y)) atTop (𝓝 (v.Mbar x))) ∧
  (∀ x, 0 < v.Mbar x ∧ v.Mbar x ≤ v.M x) ∧
  (∀ x y, v.cond x y = v.M (x ++ y) / v.M x ∧ v.condBar x y = v.Mbar (x ++ y) / v.Mbar x) ∧
  IsSigma 1 (strictCut v.M) ∧ IsDelta 2 (strictCut v.M) ∧
  TM2Recognizable (strictCut v.M) ∧ ¬ TM2Recognizable (upperCut v.M)

/-- Prefix probabilities, infinite continuation probabilities and the corresponding
ratios for a fixed machine. The divisions use the total division operation on reals. -/
noncomputable def values : Values X :=
  ⟨prior U, mixture U, fun x y => prior U (x ++ y) / prior U x,
    fun x y => mixture U (x ++ y) / mixture U x⟩

variable [Nontrivial X]

/-- Every universal monotone machine on a finite numbered alphabet with at least two
letters satisfies the probability and computability laws for its prior and mixture. -/
theorem laws (hu : Universal U) : Laws U (values U) :=
  ⟨fun _ => ⟨rfl, rfl⟩, minimal_pairwise U, prior_eq_tsum U, prior_semi U,
    prior_not_mass U hu, tendsto_prior_sum U,
    fun x => ⟨mixture_pos U hu x, mixture_le_prior U x⟩, fun _ _ => ⟨rfl, rfl⟩,
    prior_sigma U, sigma_pi_subset_delta_succ (Or.inl (prior_sigma U)),
    tm2Recognizable_iff_rePred.mpr (sigma_one_eq_re.mp (prior_sigma U)),
    not_recognizable_upperCut U hu⟩

/-- **Solomonoff's prior and the measure mixture.** Fix a universal monotone machine on
a finite numbered output alphabet with at least two symbols. The prior is the probability
of each output prefix under independent fair input bits. It sums the dyadic weights of
minimal programs and is a semimeasure that fails the measure law. The mixture restricts
to infinite output and equals the limit of the sums over all length-`n` continuations.
Both functions are strictly positive, so conditioning on a prefix uses their ordinary
ratios. The prior is lower semicomputable and limit computable. Its upper cut is
unrecognizable, which rules out uniform real computability by `upperCut_recognizable`.

Source: J. Leike and M. Hutter, *On the computability of Solomonoff induction and
knowledge-seeking*, ALT 2015, LNCS 9355, pp. 364–378, arXiv:1507.04124v1 (2015),
§2.2, Definition 1, the beginning of §3 including Eq. (2), Theorem 3(i) for lower
semicomputability of the prior, and the paragraph following its proof for
noncomputability (not read; unverified). -/
noncomputable def solomonoffPrior {X : Type} [Fintype X] [Primcodable X] [Nontrivial X]
    (U : Machine X) (hu : Universal U) : {v : Values X // Laws U v} :=
  ⟨values U, laws U hu⟩

end Cslib.Solomonoff
