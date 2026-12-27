/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.FeinbergDecomposition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Embedded networks and multiple nondegenerate steady states

For a chemical reaction network `G` (`ReactionNetwork`, with complexes as vectors of
stoichiometric coefficients), a subnetwork keeps a subset of the reactions, and an embedded
network keeps a subset `R` of the reactions and a subset `T` of the species: every species
outside `T` is deleted from the complexes of the reactions of `R`, and the reactions that become
trivial, or repeat another one, are discarded. A network admits multiple nondegenerate positive
steady states when, for some positive mass-action rate constants, two distinct positive steady
states lie in one stoichiometric compatibility class and the Jacobian of the mass-action vector
field is nonsingular on the stoichiometric subspace at each of them. The same notions are
defined for a parametrized family of kinetics, a rate function for every reaction and every
positive parameter, of which mass action is one.

## Main definitions

* `embeddedReactions`, `embeddedNetwork`, `InvolvesAll`: the embedded network on the species `T`
  defined by the reactions `R`, and the requirement that the reactions of `R` involve every
  species of `T`.
* `IsNondegenerateSteadyState`, `jacobian`, `IsExponentiallyStable`.
* `AdmitsNondegenerateSteadyStates`, `AdmitsStableSteadyStates`: at least `m` distinct such
  positive steady states in one compatibility class, for some positive rate constants.
* `IsRateFunction`, `IsKineticsFamily`, `kineticsField`, `massActionKinetics`: rate functions
  of reactions, parametrized families of kinetics, the vector field of a network under such a
  family, and mass-action kinetics as such an assignment.
* `IsNondegenerateKineticSteadyState`, `kineticJacobian`, `IsExponentiallyStableKinetic`,
  `AdmitsNondegenerateKineticSteadyStates`, `AdmitsStableKineticSteadyStates`: the steady-state
  notions above for a parametrized family of kinetics.
* `IsFlowTypeSubnetwork`: a mass-action flow-type subnetwork for one species.
* `IsCFSTR`, `IsFullyOpen`: networks with all outflow reactions, and also all inflow reactions.

## Main results

* `kineticsField_massActionKinetics`: under mass-action kinetics the vector field is the
  mass-action vector field.
* `stoichiometricSubspace_subnetwork_le`: a subnetwork has a smaller stoichiometric subspace.
* `stoichiometricSubspace_subnetwork_eq_of_reverse`: making irreversible reactions reversible
  does not change the stoichiometric subspace.
* `stoichiometricSubspace_embeddedNetwork`: the stoichiometric subspace of an embedded network is
  the projection of the span of the reaction vectors of `R` onto the coordinates of `T`.
* `involvesAll_of_stoichiometricSubspace_eq_top`: a full-dimensional embedded network involves
  all its species.
* `stoichiometricSubspace_eq_top_of_isCFSTR`: a CFSTR has the whole space as stoichiometric
  subspace.
* `isFlowTypeSubnetwork_pair`, `isFlowTypeSubnetwork_of_isFullyOpen`: an inflow and an outflow
  reaction of a species form a flow-type subnetwork, so in a fully open CFSTR every species has
  one.

## References

* B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
  arXiv:1108.5238v2, 2012, Sections 2–4 (not read; unverified).
-/

public section

namespace Domains.Biology.Dynamics.EmbeddedNetworks

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.FeinbergDecompositionWanted (subnetwork)
open Filter Topology
open scoped ContDiff

variable {S ρ : Type*}

/-! ### Embedded networks -/

/-- **Reactions of an embedded network.** For a reaction network $G$, a finite set $T$ of
species and a finite set $R$ of reactions, the reactions $R|_T$: every reaction of $R$ with the
species outside $T$ deleted from its source and product complexes, each listed once, and with the
trivial ones (source equal to product) discarded. A reaction is the pair of its source and
product complexes on $T$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.2 (not read; unverified). -/
def embeddedReactions (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ) :
    Finset ((T → ℕ) × (T → ℕ)) :=
  (R.image fun r => ((fun s : T => G.src r s), (fun s : T => G.prod r s))).filter
    fun p => p.1 ≠ p.2

-- Membership in `embeddedReactions`.
theorem mem_embeddedReactions (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ)
    (p : (T → ℕ) × (T → ℕ)) :
    p ∈ embeddedReactions G T R ↔
      (∃ r ∈ R, ((fun s : T => G.src r s), (fun s : T => G.prod r s)) = p) ∧ p.1 ≠ p.2 := by
  simp only [embeddedReactions, Finset.mem_filter, Finset.mem_image]

/-- **Embedded network.** The embedded network of a reaction network $G$ defined by a finite set
$T$ of species and a finite set $R$ of reactions: the network on the species of $T$ whose
reactions are those of $R$ with the species outside $T$ deleted from the complexes, the trivial
and repeated ones being discarded (`embeddedReactions`).

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.2 (not read; unverified). -/
def embeddedNetwork (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ) :
    ReactionNetwork T (embeddedReactions G T R) where
  src p := p.1.1
  prod p := p.1.2

-- The source and product complexes of `embeddedNetwork`.
@[simp] theorem embeddedNetwork_src (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ)
    (p : embeddedReactions G T R) : (embeddedNetwork G T R).src p = p.1.1 := by
  unfold embeddedNetwork
  rfl

@[simp] theorem embeddedNetwork_prod (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ)
    (p : embeddedReactions G T R) : (embeddedNetwork G T R).prod p = p.1.2 := by
  unfold embeddedNetwork
  rfl

/-- **Reactions involving given species.** The reactions of $R$ involve all species of $T$:
every species of $T$ occurs, with a nonzero coefficient, in the source or the product complex
of some reaction of $R$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.2 (not read; unverified). -/
def InvolvesAll (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ) : Prop :=
  ∀ s ∈ T, ∃ r ∈ R, G.src r s ≠ 0 ∨ G.prod r s ≠ 0

-- `InvolvesAll`, unfolded.
theorem involvesAll_iff (G : ReactionNetwork S ρ) (T : Finset S) (R : Finset ρ) :
    InvolvesAll G T R ↔ ∀ s ∈ T, ∃ r ∈ R, G.src r s ≠ 0 ∨ G.prod r s ≠ 0 :=
  Iff.rfl

/-! ### Nondegenerate and exponentially stable steady states -/

/-- **Nondegenerate steady state.** For a reaction network $N$ with rate constants $\kappa$, a
concentration vector $x$ is a nondegenerate steady state of the mass-action system when the
mass-action vector field $f$ vanishes at $x$ and its Jacobian $df(x)$ is nonsingular on the
stoichiometric subspace $S_N$: $f(x) = 0$ and $df(x)$ maps $S_N$ onto itself.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.7, with Eq. (7) for mass action (not read; unverified), which
writes the condition as $\operatorname{Im} df(x) = S_N$; their Lemma 3.2, used in the proof of
Theorem 3.1 (not read; unverified), imposes it on the derivative of a map defined on the relative
interior of a compatibility class. -/
def IsNondegenerateSteadyState [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) : Prop :=
  N.massActionField κ x = 0 ∧
    N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ) =
      N.stoichiometricSubspace

-- `IsNondegenerateSteadyState`, unfolded.
theorem isNondegenerateSteadyState_iff [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) (x : S → ℝ) :
    IsNondegenerateSteadyState N κ x ↔ N.massActionField κ x = 0 ∧
      N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ) =
        N.stoichiometricSubspace :=
  Iff.rfl

/-- **Jacobian matrix of the mass-action system.** For a reaction network with rate constants
$\kappa$, the matrix $df(x)$ of the derivative at $x$ of the mass-action vector field $f$, whose
$(i, j)$ entry is $\partial f_i / \partial x_j(x)$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.7 (not read; unverified). -/
noncomputable def jacobian [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) (x : S → ℝ) : Matrix S S ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (N.massActionField κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ)

-- `jacobian`, unfolded.
theorem jacobian_def [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) (x : S → ℝ) :
    jacobian N κ x =
      LinearMap.toMatrix' (fderiv ℝ (N.massActionField κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ) := by
  rw [jacobian]

/-- **Exponentially stable steady state.** For a reaction network $N$ with rate constants
$\kappa$, a concentration vector $x$ is an exponentially stable steady state of the mass-action
system when it is a nondegenerate steady state and the Jacobian $df(x)$ has, over the complex
numbers and counted with multiplicity, exactly $\sigma = \dim S_N$ nonzero eigenvalues, each
with negative real part: the root $0$ of its characteristic polynomial has multiplicity
$|S| - \sigma$, where $|S|$ is the number of species, and every other root has negative real
part.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.7 (not read; unverified). -/
def IsExponentiallyStable [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) (x : S → ℝ) : Prop :=
  IsNondegenerateSteadyState N κ x ∧
    Polynomial.rootMultiplicity 0 ((jacobian N κ x).charpoly.map (algebraMap ℝ ℂ)) =
      Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
    ∀ z ∈ Polynomial.roots ((jacobian N κ x).charpoly.map (algebraMap ℝ ℂ)), z ≠ 0 →
      z.re < 0

-- `IsExponentiallyStable`, unfolded.
theorem isExponentiallyStable_iff [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (x : S → ℝ) :
    IsExponentiallyStable N κ x ↔ IsNondegenerateSteadyState N κ x ∧
      Polynomial.rootMultiplicity 0 ((jacobian N κ x).charpoly.map (algebraMap ℝ ℂ)) =
        Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
      ∀ z ∈ Polynomial.roots ((jacobian N κ x).charpoly.map (algebraMap ℝ ℂ)), z ≠ 0 →
        z.re < 0 :=
  Iff.rfl

/-- **Many nondegenerate positive steady states.** A reaction network $N$ admits at least $m$
nondegenerate positive mass-action steady states when, for some positive rate constants, some
stoichiometric compatibility class contains $m$ distinct positive concentration vectors that
are nondegenerate steady states. For $m = 2$: the network admits multiple nondegenerate positive
steady states.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.9 and the paragraph after it, with Definition 2.7
(not read; unverified). -/
def AdmitsNondegenerateSteadyStates [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (m : ℕ) : Prop :=
  ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
    ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
      IsNondegenerateSteadyState N κ x

-- `AdmitsNondegenerateSteadyStates`, unfolded.
theorem admitsNondegenerateSteadyStates_iff [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (m : ℕ) :
    AdmitsNondegenerateSteadyStates N m ↔
      ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
        ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
          IsNondegenerateSteadyState N κ x :=
  Iff.rfl

/-- **Many exponentially stable positive steady states.** A reaction network $N$ admits at least
$m$ exponentially stable positive mass-action steady states when, for some positive rate
constants, some stoichiometric compatibility class contains $m$ distinct positive concentration
vectors that are exponentially stable steady states.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definitions 2.7 and 2.9 (not read; unverified). -/
def AdmitsStableSteadyStates [Fintype S] [DecidableEq S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (m : ℕ) : Prop :=
  ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
    ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
      IsExponentiallyStable N κ x

-- `AdmitsStableSteadyStates`, unfolded.
theorem admitsStableSteadyStates_iff [Fintype S] [DecidableEq S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (m : ℕ) :
    AdmitsStableSteadyStates N m ↔
      ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
        ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
          IsExponentiallyStable N κ x :=
  Iff.rfl

/-! ### Parametrized families of kinetics -/

/-- **Rate function of a reaction.** Let $y$ be the source complex of a reaction on the species
$S$, with coefficient $y_i$ for the species $X_i$. A real function $R$ of the concentration vector
is a rate function for the reaction when, for concentration vectors $x$ in the nonnegative orthant
$\mathbb R_{\ge 0}^S$:

1. $R(x)$ depends on $x_i$ only if $y_i \ne 0$;
2. for every $i$ with $y_i \ne 0$, the partial derivative $\partial R / \partial x_i(x)$, taken
   within the orthant, is nonnegative, and it is zero only if some coordinate of $x$ is zero;
3. $R(x) = 0$ when $x_i = 0$ for some $i$ with $y_i \ne 0$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Assumption 2.6, items 1–3 (not read; unverified). -/
def IsRateFunction [DecidableEq S] (y : S → ℕ) (R : (S → ℝ) → ℝ) : Prop :=
  (∀ x x' : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ x' s) → (∀ s, y s ≠ 0 → x s = x' s) →
      R x = R x') ∧
    (∀ x : S → ℝ, (∀ s, 0 ≤ x s) → ∀ i, y i ≠ 0 →
      0 ≤ fderivWithin ℝ R {x | ∀ s, 0 ≤ x s} x (Pi.single i 1) ∧
        (fderivWithin ℝ R {x | ∀ s, 0 ≤ x s} x (Pi.single i 1) = 0 → ∃ s, x s = 0)) ∧
    ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → (∃ i, y i ≠ 0 ∧ x i = 0) → R x = 0

-- `IsRateFunction`, unfolded.
theorem isRateFunction_iff [DecidableEq S] (y : S → ℕ) (R : (S → ℝ) → ℝ) :
    IsRateFunction y R ↔
      (∀ x x' : S → ℝ, (∀ s, 0 ≤ x s) → (∀ s, 0 ≤ x' s) → (∀ s, y s ≠ 0 → x s = x' s) →
          R x = R x') ∧
        (∀ x : S → ℝ, (∀ s, 0 ≤ x s) → ∀ i, y i ≠ 0 →
          0 ≤ fderivWithin ℝ R {x | ∀ s, 0 ≤ x s} x (Pi.single i 1) ∧
            (fderivWithin ℝ R {x | ∀ s, 0 ≤ x s} x (Pi.single i 1) = 0 → ∃ s, x s = 0)) ∧
        ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → (∃ i, y i ≠ 0 ∧ x i = 0) → R x = 0 :=
  Iff.rfl

/-- **Parametrized family of kinetics.** A parametrized family of kinetics on the species $S$
assigns to every possible reaction $y \to y'$ (complexes on $S$), every parameter $\kappa \ge 0$
and every concentration vector $x \in \mathbb R_{\ge 0}^S$ a rate $R^\kappa_{y \to y'}(x)$ such
that:

* $(\kappa, x) \mapsto R^\kappa_{y \to y'}(x)$ is smooth on $\mathbb R_{\ge 0} \times
  \mathbb R_{\ge 0}^S$;
* for $\kappa > 0$, $R^\kappa_{y \to y'}$ is a rate function for the reaction (`IsRateFunction`);
* for $\kappa = 0$, $R^\kappa_{y \to y'}$ is zero;
* if $1 \le y_i < z_i$ for reactions $y \to y'$ and $z \to z'$, then for all parameters
  $\kappa, \kappa' > 0$, $R^{\kappa'}_{z \to z'}(x) / R^\kappa_{y \to y'}(x) \to 0$ as $x_i \to 0$
  from above, with the other coordinates of $x$ fixed and positive.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.9, part 1, with Assumption 2.6 (not read; unverified); item 4
of Assumption 2.6 (not read; unverified) compares two reactions of one system. -/
def IsKineticsFamily [Fintype S] [DecidableEq S] (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) :
    Prop :=
  (∀ y y', ContDiffOn ℝ ∞ (fun p : ℝ × (S → ℝ) => K y y' p.1 p.2)
      (Set.Ici 0 ×ˢ {x | ∀ s, 0 ≤ x s})) ∧
    (∀ y y' κ, 0 < κ → IsRateFunction y (K y y' κ)) ∧
    (∀ y y' (x : S → ℝ), (∀ s, 0 ≤ x s) → K y y' 0 x = 0) ∧
    ∀ (y y' z z' : S → ℕ) (κ κ' : ℝ), 0 < κ → 0 < κ' → ∀ i, 1 ≤ y i → y i < z i →
      ∀ x : S → ℝ, (∀ s, s ≠ i → 0 < x s) →
        Tendsto (fun t => K z z' κ' (Function.update x i t) / K y y' κ (Function.update x i t))
          (𝓝[>] 0) (𝓝 0)

-- `IsKineticsFamily`, unfolded.
theorem isKineticsFamily_iff [Fintype S] [DecidableEq S]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) :
    IsKineticsFamily K ↔
      (∀ y y', ContDiffOn ℝ ∞ (fun p : ℝ × (S → ℝ) => K y y' p.1 p.2)
          (Set.Ici 0 ×ˢ {x | ∀ s, 0 ≤ x s})) ∧
        (∀ y y' κ, 0 < κ → IsRateFunction y (K y y' κ)) ∧
        (∀ y y' (x : S → ℝ), (∀ s, 0 ≤ x s) → K y y' 0 x = 0) ∧
        ∀ (y y' z z' : S → ℕ) (κ κ' : ℝ), 0 < κ → 0 < κ' → ∀ i, 1 ≤ y i → y i < z i →
          ∀ x : S → ℝ, (∀ s, s ≠ i → 0 < x s) →
            Tendsto
              (fun t => K z z' κ' (Function.update x i t) / K y y' κ (Function.update x i t))
              (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- **Vector field under a family of kinetics.** For a reaction network $N$, an assignment $K$
of rates $R^\kappa_{y \to y'}(x)$ to reactions, parameters and concentration vectors, and a
parameter $\kappa_r$ for every reaction $r$, the vector field
$x \mapsto \sum_r R^{\kappa_r}_{y_r \to y'_r}(x)\,(y'_r - y_r)$, where $y_r \to y'_r$ is the
reaction $r$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Eq. (4) and Definition 2.9, part 2 (not read; unverified). -/
noncomputable def kineticsField [Fintype ρ] (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ)
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (x : S → ℝ) : S → ℝ :=
  fun s => ∑ r, K (N.src r) (N.prod r) (κ r) x * ((N.prod r s : ℝ) - N.src r s)

-- `kineticsField` at a species.
theorem kineticsField_apply [Fintype ρ] (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ)
    (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (x : S → ℝ) (s : S) :
    kineticsField K N κ x s =
      ∑ r, K (N.src r) (N.prod r) (κ r) x * ((N.prod r s : ℝ) - N.src r s) := by
  simp only [kineticsField]

/-- **Mass-action kinetics.** The assignment of the rate $\kappa \prod_s x_s^{y_s}$ to the
reaction $y \to y'$ with parameter $\kappa$ at the concentration vector $x$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Eq. (6) and the paragraph after Definition 2.9 (not read; unverified). -/
noncomputable def massActionKinetics [Fintype S] (y _y' : S → ℕ) (κ : ℝ) (x : S → ℝ) : ℝ :=
  κ * ∏ s, x s ^ y s

-- `massActionKinetics`, unfolded.
theorem massActionKinetics_apply [Fintype S] (y y' : S → ℕ) (κ : ℝ) (x : S → ℝ) :
    massActionKinetics y y' κ x = κ * ∏ s, x s ^ y s := by
  rw [massActionKinetics]

/-- **Mass-action kinetics gives the mass-action vector field.** For every reaction network and
all rate constants, the vector field under mass-action kinetics is the mass-action vector field.

Source: derived here. -/
theorem kineticsField_massActionKinetics [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ)
    (κ : ρ → ℝ) : kineticsField massActionKinetics N κ = N.massActionField κ := by
  funext x s
  simp [kineticsField, massActionKinetics, ReactionNetwork.massActionField]

/-- **Nondegenerate steady state under a family of kinetics.** For a reaction network $N$, an
assignment $K$ of rates and parameters $\kappa$, a concentration vector $x$ is a nondegenerate
steady state when the vector field $f$ under $K$ (`kineticsField`) vanishes at $x$ and its
derivative $df(x)$ maps the stoichiometric subspace $S_N$ onto itself.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.7 (not read; unverified), which writes the condition as
$\operatorname{Im} df(x) = S_N$. -/
def IsNondegenerateKineticSteadyState [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) : Prop :=
  kineticsField K N κ x = 0 ∧
    N.stoichiometricSubspace.map (fderiv ℝ (kineticsField K N κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ) =
      N.stoichiometricSubspace

-- `IsNondegenerateKineticSteadyState`, unfolded.
theorem isNondegenerateKineticSteadyState_iff [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) :
    IsNondegenerateKineticSteadyState K N κ x ↔ kineticsField K N κ x = 0 ∧
      N.stoichiometricSubspace.map (fderiv ℝ (kineticsField K N κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ) =
        N.stoichiometricSubspace :=
  Iff.rfl

/-- **Jacobian matrix under a family of kinetics.** For a reaction network, an assignment $K$ of
rates and parameters $\kappa$, the matrix of the derivative at $x$ of the vector field under $K$
(`kineticsField`).

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.7 (not read; unverified). -/
noncomputable def kineticJacobian [Fintype S] [DecidableEq S] [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) : Matrix S S ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (kineticsField K N κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ)

-- `kineticJacobian`, unfolded.
theorem kineticJacobian_def [Fintype S] [DecidableEq S] [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) :
    kineticJacobian K N κ x =
      LinearMap.toMatrix' (fderiv ℝ (kineticsField K N κ) x : (S → ℝ) →ₗ[ℝ] S → ℝ) := by
  rw [kineticJacobian]

/-- **Exponentially stable steady state under a family of kinetics.** For a reaction network $N$,
an assignment $K$ of rates and parameters $\kappa$, a concentration vector $x$ is an
exponentially stable steady state when it is a nondegenerate steady state under $K$ and the
Jacobian matrix under $K$ has, over the complex numbers and counted with multiplicity, exactly
$\sigma = \dim S_N$ nonzero eigenvalues, each with negative real part: the root $0$ of its
characteristic polynomial has multiplicity $|S| - \sigma$, where $|S|$ is the number of species,
and every other root has negative real part.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.7 (not read; unverified). -/
def IsExponentiallyStableKinetic [Fintype S] [DecidableEq S] [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) : Prop :=
  IsNondegenerateKineticSteadyState K N κ x ∧
    Polynomial.rootMultiplicity 0 ((kineticJacobian K N κ x).charpoly.map (algebraMap ℝ ℂ)) =
      Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
    ∀ z ∈ Polynomial.roots ((kineticJacobian K N κ x).charpoly.map (algebraMap ℝ ℂ)), z ≠ 0 →
      z.re < 0

-- `IsExponentiallyStableKinetic`, unfolded.
theorem isExponentiallyStableKinetic_iff [Fintype S] [DecidableEq S] [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (x : S → ℝ) :
    IsExponentiallyStableKinetic K N κ x ↔ IsNondegenerateKineticSteadyState K N κ x ∧
      Polynomial.rootMultiplicity 0 ((kineticJacobian K N κ x).charpoly.map (algebraMap ℝ ℂ)) =
        Fintype.card S - Module.finrank ℝ N.stoichiometricSubspace ∧
      ∀ z ∈ Polynomial.roots ((kineticJacobian K N κ x).charpoly.map (algebraMap ℝ ℂ)), z ≠ 0 →
        z.re < 0 :=
  Iff.rfl

/-- **Many nondegenerate positive steady states under a family of kinetics.** A reaction network
$N$ admits at least $m$ nondegenerate positive steady states under an assignment $K$ of rates
when, for some positive parameters $\kappa_r$, some stoichiometric compatibility class contains
$m$ distinct positive concentration vectors that are nondegenerate steady states under $K$. For
$m = 2$: the network admits multiple nondegenerate positive $K$ steady states.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.9, part 2, with Definition 2.7 (not read; unverified). -/
def AdmitsNondegenerateKineticSteadyStates [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (m : ℕ) : Prop :=
  ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
    ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
      IsNondegenerateKineticSteadyState K N κ x

-- `AdmitsNondegenerateKineticSteadyStates`, unfolded.
theorem admitsNondegenerateKineticSteadyStates_iff [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (m : ℕ) :
    AdmitsNondegenerateKineticSteadyStates K N m ↔
      ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
        ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
          IsNondegenerateKineticSteadyState K N κ x :=
  Iff.rfl

/-- **Many exponentially stable positive steady states under a family of kinetics.** A reaction
network $N$ admits at least $m$ exponentially stable positive steady states under an assignment
$K$ of rates when, for some positive parameters $\kappa_r$, some stoichiometric compatibility
class contains $m$ distinct positive concentration vectors that are exponentially stable steady
states under $K$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definitions 2.7 and 2.9 (not read; unverified). -/
def AdmitsStableKineticSteadyStates [Fintype S] [DecidableEq S] [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (m : ℕ) : Prop :=
  ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
    ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
      IsExponentiallyStableKinetic K N κ x

-- `AdmitsStableKineticSteadyStates`, unfolded.
theorem admitsStableKineticSteadyStates_iff [Fintype S] [DecidableEq S] [Fintype ρ]
    (K : (S → ℕ) → (S → ℕ) → ℝ → (S → ℝ) → ℝ) (N : ReactionNetwork S ρ) (m : ℕ) :
    AdmitsStableKineticSteadyStates K N m ↔
      ∃ κ : ρ → ℝ, (∀ r, 0 < κ r) ∧ ∃ (c₀ : S → ℝ) (E : Finset (S → ℝ)), m ≤ E.card ∧
        ∀ x ∈ E, x ∈ N.stoichiometricCompatibilityClass c₀ ∧ (∀ s, 0 < x s) ∧
          IsExponentiallyStableKinetic K N κ x :=
  Iff.rfl

/-! ### Flow-type subnetworks and CFSTRs -/

/-- **Mass-action flow-type subnetwork.** A finite set $R'$ of reactions of a network $G$ is a
mass-action flow-type subnetwork for the species $X_s$ when it is nonempty, its reactions
involve only $X_s$, and for some positive rate constants $\kappa$ the one-species mass-action
system $\dot x_s = g(x_s) = \sum_{r \in R'} \kappa_r x_s^{y_r} (y'_r - y_r)$ (with $y_r$, $y'_r$
the coefficients of $X_s$ in the source and product of $r$) has the nondegenerate steady state
$x_s = 1$: $g(1) = 0$ and $g'(1) \neq 0$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 4.1 (not read; unverified). -/
def IsFlowTypeSubnetwork (G : ReactionNetwork S ρ) (s : S) (R' : Finset ρ) : Prop :=
  R'.Nonempty ∧ (∀ r ∈ R', ∀ t, t ≠ s → G.src r t = 0 ∧ G.prod r t = 0) ∧
    ∃ κ : ρ → ℝ, (∀ r ∈ R', 0 < κ r) ∧
      ∑ r ∈ R', κ r * ((G.prod r s : ℝ) - G.src r s) = 0 ∧
      ∑ r ∈ R', κ r * G.src r s * ((G.prod r s : ℝ) - G.src r s) ≠ 0

-- `IsFlowTypeSubnetwork`, unfolded.
theorem isFlowTypeSubnetwork_iff (G : ReactionNetwork S ρ) (s : S) (R' : Finset ρ) :
    IsFlowTypeSubnetwork G s R' ↔
      R'.Nonempty ∧ (∀ r ∈ R', ∀ t, t ≠ s → G.src r t = 0 ∧ G.prod r t = 0) ∧
        ∃ κ : ρ → ℝ, (∀ r ∈ R', 0 < κ r) ∧
          ∑ r ∈ R', κ r * ((G.prod r s : ℝ) - G.src r s) = 0 ∧
          ∑ r ∈ R', κ r * G.src r s * ((G.prod r s : ℝ) - G.src r s) ≠ 0 :=
  Iff.rfl

/-- **CFSTR.** A reaction network is a continuous-flow stirred-tank reactor (CFSTR) when it
contains every outflow reaction $X_s \to 0$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.4 (not read; unverified). -/
def IsCFSTR [DecidableEq S] (N : ReactionNetwork S ρ) : Prop :=
  ∀ s, ∃ r, N.src r = Pi.single s 1 ∧ N.prod r = 0

-- `IsCFSTR`, unfolded.
theorem isCFSTR_iff [DecidableEq S] (N : ReactionNetwork S ρ) :
    IsCFSTR N ↔ ∀ s, ∃ r, N.src r = Pi.single s 1 ∧ N.prod r = 0 :=
  Iff.rfl

/-- **Fully open CFSTR.** A CFSTR is fully open when it also contains every inflow reaction
$0 \to X_s$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Definition 2.4 (not read; unverified). -/
def IsFullyOpen [DecidableEq S] (N : ReactionNetwork S ρ) : Prop :=
  IsCFSTR N ∧ ∀ s, ∃ r, N.src r = 0 ∧ N.prod r = Pi.single s 1

-- `IsFullyOpen`, unfolded.
theorem isFullyOpen_iff [DecidableEq S] (N : ReactionNetwork S ρ) :
    IsFullyOpen N ↔ IsCFSTR N ∧ ∀ s, ∃ r, N.src r = 0 ∧ N.prod r = Pi.single s 1 :=
  Iff.rfl

/-! ### Stoichiometric subspaces -/

/-- **Subnetworks have smaller stoichiometric subspaces.** For a reaction network $G$ and a
block $i$ of a map $\mathrm{block}$ on its reactions, the stoichiometric subspace of the
subnetwork with the reactions of the block is contained in that of $G$. Here the subnetwork keeps
all species of $G$, so both subspaces lie in the same space.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Section 3, the paragraph before Theorem 3.1 (not read; unverified). -/
theorem stoichiometricSubspace_subnetwork_le {ι : Type*} (G : ReactionNetwork S ρ)
    (block : ρ → ι) (i : ι) :
    (subnetwork G block i).stoichiometricSubspace ≤ G.stoichiometricSubspace := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r, rfl⟩
  exact Submodule.subset_span ⟨r.1, rfl⟩

/-- **Making reactions reversible keeps the stoichiometric subspace.** Let $N$ be the
subnetwork of a reaction network $G$ formed by the reactions of a block, and suppose every other
reaction of $G$ is the reverse of a reaction of $N$ (its source is that reaction's product and
its product is that reaction's source). Then $N$ and $G$ have the same stoichiometric subspace.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Section 3, the paragraph before Corollary 3.5 (not read; unverified). -/
theorem stoichiometricSubspace_subnetwork_eq_of_reverse {ι : Type*} (G : ReactionNetwork S ρ)
    (block : ρ → ι) (i : ι)
    (hrev : ∀ r, block r ≠ i → ∃ r', block r' = i ∧ G.src r = G.prod r' ∧ G.prod r = G.src r') :
    (subnetwork G block i).stoichiometricSubspace = G.stoichiometricSubspace := by
  refine le_antisymm (stoichiometricSubspace_subnetwork_le G block i) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨r, rfl⟩
  by_cases hr : block r = i
  · exact Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩
  · change (fun s => (G.prod r s : ℝ) - G.src r s) ∈ _
    obtain ⟨r', hr', hsrc, hprod⟩ := hrev r hr
    have hmem : (fun s => ((subnetwork G block i).prod ⟨r', hr'⟩ s : ℝ) -
        (subnetwork G block i).src ⟨r', hr'⟩ s) ∈
        (subnetwork G block i).stoichiometricSubspace :=
      Submodule.subset_span ⟨⟨r', hr'⟩, rfl⟩
    have heq : (fun s => (G.prod r s : ℝ) - G.src r s) =
        -(fun s => ((subnetwork G block i).prod ⟨r', hr'⟩ s : ℝ) -
          (subnetwork G block i).src ⟨r', hr'⟩ s) := by
      ext s
      simp only [subnetwork, hsrc, hprod, Pi.neg_apply, neg_sub]
    rw [heq]
    exact Submodule.neg_mem _ hmem

/-- **Stoichiometric subspace of an embedded network.** For a reaction network $G$, a finite set
$T$ of species and a finite set $R$ of reactions, the stoichiometric subspace of the embedded
network is the image of the span of the reaction vectors $y'_r - y_r$, $r \in R$, under the
projection $\mathbb{R}^{\mathscr S} \to \mathbb{R}^T$ that keeps the coordinates of $T$.

Source: derived here. -/
theorem stoichiometricSubspace_embeddedNetwork (G : ReactionNetwork S ρ)
    (T : Finset S) (R : Finset ρ) :
    (embeddedNetwork G T R).stoichiometricSubspace =
      (Submodule.span ℝ ((fun r s => (G.prod r s : ℝ) - G.src r s) '' (R : Set ρ))).map
        (LinearMap.funLeft ℝ ℝ (Subtype.val : T → S)) := by
  rw [Submodule.map_span, ← Set.image_comp]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    unfold embeddedReactions at hp
    obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact Submodule.subset_span ⟨r, hr, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, hr, rfl⟩
    by_cases htriv : (fun s : T => G.src r s) = (fun s : T => G.prod r s)
    · have hzero : (LinearMap.funLeft ℝ ℝ (Subtype.val : T → S))
          (fun s => (G.prod r s : ℝ) - G.src r s) = 0 := by
        ext s
        have := congrFun htriv s
        simp [LinearMap.funLeft_apply, this]
      simp only [Function.comp_apply, hzero]
      exact Submodule.zero_mem _
    · have hmem : ((fun s : T => G.src r s), (fun s : T => G.prod r s)) ∈
          embeddedReactions G T R := by
        unfold embeddedReactions
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, htriv⟩
      exact Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩

/-- **Full-dimensional embedded networks involve all their species.** If the embedded network
of a reaction network $G$ defined by a finite set $T$ of species and a finite set $R$ of
reactions has the whole space $\mathbb{R}^T$ as stoichiometric subspace, then the reactions of
$R$ involve every species of $T$.

Source: derived here. -/
theorem involvesAll_of_stoichiometricSubspace_eq_top (G : ReactionNetwork S ρ) (T : Finset S)
    (R : Finset ρ) (h : (embeddedNetwork G T R).stoichiometricSubspace = ⊤) :
    InvolvesAll G T R := by
  classical
  intro s hs
  by_contra hnot
  push Not at hnot
  -- Every reaction vector of the embedded network vanishes at `s`, but `Pi.single s 1` does not.
  have hle : (embeddedNetwork G T R).stoichiometricSubspace ≤
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ) ⟨s, hs⟩) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    unfold embeddedReactions at hp
    obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2⟩ := hnot r hr
    simp [embeddedNetwork, h1, h2]
  have hmem := hle (h ▸ Submodule.mem_top : (Pi.single ⟨s, hs⟩ 1 : T → ℝ) ∈ _)
  simp at hmem

/-- **A CFSTR spans the whole space.** If a reaction network on finitely many species contains
every outflow reaction $X_s \to 0$, its stoichiometric subspace is $\mathbb{R}^{\mathscr S}$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, Section 2.2, after Definition 2.7 (not read; unverified). -/
theorem stoichiometricSubspace_eq_top_of_isCFSTR [Finite S] [DecidableEq S]
    (N : ReactionNetwork S ρ) (hN : IsCFSTR N) : N.stoichiometricSubspace = ⊤ := by
  cases nonempty_fintype S
  have hbasis : ∀ s, (Pi.single s 1 : S → ℝ) ∈ N.stoichiometricSubspace := by
    intro s
    obtain ⟨r, hsrc, hprod⟩ := hN s
    have hmem : (fun t => (N.prod r t : ℝ) - N.src r t) ∈ N.stoichiometricSubspace :=
      Submodule.subset_span ⟨r, rfl⟩
    have heq : (Pi.single s 1 : S → ℝ) = -(fun t => (N.prod r t : ℝ) - N.src r t) := by
      ext t
      by_cases ht : t = s
      · subst ht
        simp [hsrc, hprod]
      · simp [hsrc, hprod, Pi.single_apply, ht]
    rw [heq]
    exact Submodule.neg_mem _ hmem
  refine eq_top_iff.mpr fun v _ => ?_
  rw [pi_eq_sum_univ v]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  have hfun : (fun j => if s = j then (1 : ℝ) else 0) = Pi.single s 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [hfun]
  exact hbasis s

/-- **Flow reactions form a flow-type subnetwork.** Let $X_s$ be a species of a reaction network
$G$, and let $r_{\rm in}$ be an inflow reaction $0 \to X_s$ and $r_{\rm out}$ an outflow reaction
$X_s \to 0$ of $G$. Then $\{r_{\rm in}, r_{\rm out}\}$ is a mass-action flow-type subnetwork
for $X_s$.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, proof of Corollary 4.6 (not read; unverified). -/
theorem isFlowTypeSubnetwork_pair [DecidableEq S] [DecidableEq ρ] (G : ReactionNetwork S ρ)
    {s : S} {rin rout : ρ} (hsrc_in : G.src rin = 0) (hprod_in : G.prod rin = Pi.single s 1)
    (hsrc_out : G.src rout = Pi.single s 1) (hprod_out : G.prod rout = 0) :
    IsFlowTypeSubnetwork G s {rin, rout} := by
  have hne : rin ≠ rout := by
    intro h
    have := congrFun (hsrc_in.symm.trans (h ▸ hsrc_out)) s
    simp at this
  -- With both rate constants equal to `1`, the one-species field is `g(x) = 1 - x`: it vanishes
  -- at `x = 1`, and `g'(1) = -1`.
  refine ⟨⟨rin, Finset.mem_insert_self _ _⟩, ?_, fun _ => 1, fun _ _ => one_pos, ?_, ?_⟩
  · intro r hr t ht
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simp [hsrc_in, hprod_in, ht]
    · rw [Finset.mem_singleton.mp hr]
      simp [hsrc_out, hprod_out, ht]
  · rw [Finset.sum_pair hne]
    simp [hsrc_in, hprod_in, hsrc_out, hprod_out]
  · rw [Finset.sum_pair hne]
    simp [hsrc_in, hprod_in, hsrc_out, hprod_out]

/-- **Flow-type subnetworks of a fully open CFSTR.** In a fully open CFSTR every species has a
mass-action flow-type subnetwork.

Source: B. Joshi and A. Shiu, *Atoms of multistationarity in chemical reaction networks*,
arXiv:1108.5238v2, 2012, proof of Corollary 4.6 (not read; unverified). -/
theorem isFlowTypeSubnetwork_of_isFullyOpen [DecidableEq S]
    (G : ReactionNetwork S ρ) (hG : IsFullyOpen G) (s : S) :
    ∃ R' : Finset ρ, IsFlowTypeSubnetwork G s R' := by
  classical
  obtain ⟨rout, hsrc_out, hprod_out⟩ := hG.1 s
  obtain ⟨rin, hsrc_in, hprod_in⟩ := hG.2 s
  exact ⟨_, isFlowTypeSubnetwork_pair G hsrc_in hprod_in hsrc_out hprod_out⟩

end Domains.Biology.Dynamics.EmbeddedNetworks
