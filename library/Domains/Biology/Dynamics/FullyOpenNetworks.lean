/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.LinearAlgebra.Pi

/-!
# Fully open reaction networks

We use the indexed mass-action field, but compare networks by their directed pairs of complexes:
parallel copies of the same arrow do not change which reactions can be retained under deletion.
Inflow alone supplies each coordinate vector to the stoichiometric subspace.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.FullyOpenNetworks

open MathlibExt.Biology.Dynamics.ComplexBalanced

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- A flow is the creation or removal of one molecule of a single species. -/
def IsFlowReaction [DecidableEq S] (a b : S → ℕ) : Prop :=
  ∃ i : S, (a = 0 ∧ b = Pi.single i 1) ∨ (a = Pi.single i 1 ∧ b = 0)

/-- Every species has both an inflow and an outflow. -/
def IsFullyOpen [DecidableEq S] : Prop :=
  ∀ i : S, N.Reacts 0 (Pi.single i 1) ∧ N.Reacts (Pi.single i 1) 0

/-- A fully open network on finitely many species has full stoichiometric subspace. -/
theorem stoichiometricSubspace_eq_top [Finite S] [DecidableEq S] (h : IsFullyOpen N) :
    N.stoichiometricSubspace = ⊤ := by
  let _ := Fintype.ofFinite S
  apply top_unique
  intro x _
  rw [← LinearMap.sum_single_apply (fun _ : S => ℝ) x]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨r, hsrc, hprod⟩ := (h i).1
  have hi : (Pi.single i 1 : S → ℝ) ∈ N.stoichiometricSubspace := by
    apply Submodule.subset_span
    refine ⟨r, ?_⟩
    ext j
    simp [hsrc, hprod, Pi.single_apply]
  simpa [← Pi.single_smul, smul_eq_mul] using N.stoichiometricSubspace.smul_mem (x i) hi

/-- The non-flow arrows are precisely `a → b` and, if `rev` is true, `b → a`.
This predicate does not itself require the flows to be present. -/
def HasOneNonFlow [DecidableEq S] (a b : S → ℕ) (rev : Bool) : Prop :=
  a ≠ b ∧ ¬ IsFlowReaction a b ∧ ∀ c d, ¬ IsFlowReaction c d →
    (N.Reacts c d ↔ (c = a ∧ d = b) ∨ (rev = true ∧ c = b ∧ d = a))

/-- Two distinct positive zeros of the mass-action field for one choice of positive rates.
With `nd = true` both derivatives must be bijective. This is the full-dimensional convention:
for fully open networks there is only one compatibility class in the nonnegative orthant. -/
def AdmitsMultistationarity [Fintype S] [Fintype ρ] (nd : Bool) : Prop :=
  ∃ (k : ρ → ℝ) (x y : S → ℝ), (∀ r, 0 < k r) ∧ x ≠ y ∧
    (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    N.massActionField k x = 0 ∧ N.massActionField k y = 0 ∧
    (nd = true → Function.Bijective (fderiv ℝ (N.massActionField k) x) ∧
      Function.Bijective (fderiv ℝ (N.massActionField k) y))

/-- `M` embeds in `N` by retaining some species and some reactions. A single injection identifies
all retained species; every arrow of `M` is nontrivial and comes from restricting an arrow of `N`
to those species. Arrows not needed in `M` may be discarded. -/
def IsEmbeddedNetwork {T σ : Type*} (M : ReactionNetwork T σ) : Prop :=
  ∃ e : T ↪ S, ∀ j, M.src j ≠ M.prod j ∧
    ∃ r, N.src r ∘ e = M.src j ∧ N.prod r ∘ e = M.prod j

/-- Minimality among fully open multistationary networks for the embedding order. The comparison
ranges over all finite species and reaction sets up to relabelling. If `M` embeds in `N` and
meets the same conditions, `N` must also embed in `M`. The flag `nd`
selects whether to require nondegenerate multistationarity throughout. -/
def IsCFSTRAtom [Fintype S] [Fintype ρ] [DecidableEq S] (nd : Bool) : Prop :=
  IsFullyOpen N ∧ AdmitsMultistationarity N nd ∧
    ∀ (n m : ℕ) (M : ReactionNetwork (Fin n) (Fin m)),
      IsFullyOpen M → AdmitsMultistationarity M nd → IsEmbeddedNetwork N M → IsEmbeddedNetwork M N

/-- The two directed shapes on the entire species set: `p X → q X` with `1 < p < q`,
or `X + Y → p X + q Y` with both product coefficients greater than one. -/
def IsAtomForm (a b : S → ℕ) : Prop :=
  (∃ i, (∀ j, j = i) ∧ 1 < a i ∧ a i < b i) ∨
    ∃ i j, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧ a i = 1 ∧ a j = 1 ∧ 1 < b i ∧ 1 < b j

/-- A fully open network with one irreversible arrow of one of the two specified forms embeds
in `N`. The embedding can discard the reverse of a retained reaction. -/
def HasEmbeddedAtom : Prop :=
  ∃ (n m : ℕ) (M : ReactionNetwork (Fin n) (Fin m)) (a b : Fin n → ℕ),
    IsEmbeddedNetwork N M ∧ IsFullyOpen M ∧ HasOneNonFlow M a b false ∧ IsAtomForm a b

end Domains.Biology.Dynamics.FullyOpenNetworks
