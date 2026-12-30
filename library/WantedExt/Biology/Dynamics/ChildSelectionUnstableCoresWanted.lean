/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ChildSelectionUnstableCores

/-!
# Instability from Child-Selection matrices, and the D-unstable core conjecture

A statement-only request: a reaction network with a parameter-rich family of rate functions admits
instability as soon as one of its Child-Selection matrices is Hurwitz-unstable, as
[Vassena and Stadler][vassena2023unstable] state it for parameter-rich kinetic models; and their
conjecture that a consistent network with nonnegative coefficients none of whose Child-Selection
triples is a D-unstable core does not admit instability. The notions, and the elementary
properties of unstable cores, are in `Domains.Biology.Dynamics.ChildSelectionUnstableCores`.

## References

* [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
  reaction networks*][vassena2023unstable]
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.ChildSelectionUnstableCoresWanted

open MathlibExt.Biology.Dynamics (RealExponentNetwork)
open Domains.Biology.Dynamics.ChildSelectionUnstableCores

/-- **Instability from a Child-Selection matrix.** Let a reaction network with real coefficients
carry a parameter-rich family of rate functions. If the Child-Selection matrix
$S[\boldsymbol\kappa]$ of some Child-Selection triple $\boldsymbol\kappa$ is Hurwitz-unstable, then
the network admits instability.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Corollary 13, p. 10)][vassena2023unstable], stated there for networks with
nonnegative coefficients (§2, p. 4) and a parameter-rich kinetic model; consistency is the
standing assumption of §2 (p. 5). The source does not prove it for rate functions that are not
kinetic models, for coefficients of either sign or for networks that are not consistent. Its
argument uses only parameter richness, a relabelling of the species and the continuity of
eigenvalues: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in
chemical reaction networks* (Observation 4, p. 6; the proof of Lemma 45 and Corollary 46,
Supplementary Material, p. 25; the remark before Corollary 13, p. 10)][vassena2023unstable]. -/
public theorem_wanted admitsInstability_of_isHurwitzUnstable_matrix {M E : Type*} [Fintype M]
    [Fintype E] [DecidableEq M] {N : RealExponentNetwork M E} {P : Type*}
    {r : P → (M → ℝ) → E → ℝ} (hrich : IsParameterRich N r) (κ : ChildSelection N)
    (hκ : κ.matrix.IsHurwitzUnstable) : AdmitsInstability N r

/-- **The D-unstable core conjecture.** For every consistent reaction network with nonnegative
coefficients none of whose Child-Selection triples is a D-unstable core, the Jacobian $SR$ is
Hurwitz-unstable for no matrix $R$ with the reactivity pattern of the network, and the network
admits instability for no kinetic model.

Source: [N. Vassena and P. F. Stadler, *Unstable Cores are the source of instability in chemical
reaction networks* (Conjecture 17 and the sentence before it, p. 10)][vassena2023unstable], posed
there as an open question (arXiv:2308.11486v3, 5 March 2024); consistency is the standing
assumption of §2 (p. 5). -/
public theorem_wanted dUnstableCoreConjecture_holds (M E : Type) [Fintype M] [Fintype E]
    [DecidableEq M] (N : RealExponentNetwork M E)
    (hcoef : ∀ j m, 0 ≤ N.src j m ∧ 0 ≤ N.prod j m) (hN : IsConsistent N)
    (hcore : ∀ κ : ChildSelection N, ¬ κ.IsDUnstableCore) :
    (∀ R : Matrix E M ℝ, IsReactivityPattern N R →
        ¬ (stoichiometricMatrix N * R).IsHurwitzUnstable) ∧
      ∀ (P : Type) (r : P → (M → ℝ) → E → ℝ), IsKineticModel N r → ¬ AdmitsInstability N r

end WantedExt.Biology.Dynamics.ChildSelectionUnstableCoresWanted
