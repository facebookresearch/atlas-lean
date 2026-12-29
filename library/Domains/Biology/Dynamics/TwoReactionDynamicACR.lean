/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TwoReactionInvariantLines
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Dynamic and weak robustness on specified basins

The positive domain is followed up to its maximal forward endpoint. This
covers both trajectories with infinite lifetime and limits when a trajectory
reaches the boundary in finite time. The named basins are sufficient sets
of initial states, not claims about the exact maximal attraction basin.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.2, 2.6–2.7 and 2.13.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.TwoReactionACR

/-- The time domain of a solution, with `none` denoting infinite forward lifetime.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.6. -/
def timeDomain : Option ℝ → Set ℝ
  | none => Ici 0
  | some T => Ico 0 T

/-- The endpoint filter from within the open positive-trajectory interval.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.6–2.7. -/
def endFilter : Option ℝ → Filter ℝ
  | none => atTop
  | some T => 𝓝[<] T

/-- A solution of the positive-domain mass-action problem, starting at `x`.
The one-sided derivative at time zero does not constrain ambient values
outside the solution interval.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.6–2.7. -/
structure Solves (r s : Reaction) (k l : ℝ) (x : State) (T : Option ℝ) (u : ℝ → State) : Prop where
  time_pos : ∀ b, T = some b → 0 < b
  initial : u 0 = x
  positive : ∀ t ∈ timeDomain T, Positive (u t)
  equation : ∀ t ∈ timeDomain T, HasDerivWithinAt u (field r s k l (u t)) (timeDomain T) t

/-- There is no strict positive-domain extension of the forward solution.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.6–2.7. -/
def MaximalSolution (r s : Reaction) (k l : ℝ) (x : State) (T : Option ℝ) (u : ℝ → State) : Prop :=
  Solves r s k l x T u ∧ ∀ B v, Solves r s k l x B v → timeDomain T ⊆ timeDomain B →
    EqOn u v (timeDomain T) → timeDomain B ⊆ timeDomain T

/-- At a positive initial condition, the maximal solution is unique on its
actual time domain. Two ambient function extensions count as the same
solution if they agree on that domain.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.6–2.7. -/
def HasUniqueMaximal (r s : Reaction) (k l : ℝ) (x : State) : Prop :=
  ∃ T u, MaximalSolution r s k l x T u ∧ ∀ B v, MaximalSolution r s k l x B v →
    T = B ∧ EqOn u v (timeDomain T)

/-- The positive compatibility basin for the stated linear subspace and
line. A boundary intersection by itself does not count as compatibility.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.1 and 2.13(ii). -/
def compatibleBasin (L : Submodule ℝ State) (i : Species) (a : ℝ) : Set State :=
  {x | Positive x ∧ ∃ z, Positive z ∧ coordinate i z = a ∧ x - z ∈ L}

/-- The positive-domain basin on which every maximal solution tends to the
same positive concentration in the chosen species. The component of the
field must not vanish identically.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.2 and 2.6. -/
def DynamicOn (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) (U : Set State) : Prop :=
  0 < a ∧ (∃ x, Positive x ∧ coordinate i (field r s k l x) ≠ 0) ∧
  ∀ x ∈ U, HasUniqueMaximal r s k l x ∧
    ∀ T u, MaximalSolution r s k l x T u → Tendsto (fun t => coordinate i (u t)) (endFilter T) (𝓝 a)

/-- Weak attraction on a specified initial domain: the limiting
concentration is no farther away, and is strictly closer when starting
away from the line. Equality with the robustness value is not required.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.7 and 2.13. -/
def WeakOn (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) (U : Set State) : Prop :=
  0 < a ∧ ∀ x ∈ U, HasUniqueMaximal r s k l x ∧
    ∀ T u, MaximalSolution r s k l x T u → ∃ b : ℝ,
      Tendsto (fun t => coordinate i (u t)) (endFilter T) (𝓝 b) ∧
      |b - a| ≤ |coordinate i x - a| ∧ (coordinate i x ≠ a → |b - a| < |coordinate i x - a|)

/-- Weak attraction over all positive initial conditions.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.7 and 2.13(i). -/
def GloballyWeak (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  WeakOn r s k l i a {x | Positive x}

/-- Weak dynamic ACR over the full kinetic space, with an active component
as for full-space dynamic ACR.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definitions 2.2,
2.7 and 2.13(ii). -/
def WeakSpaceAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  (∃ x, Positive x ∧ coordinate i (field r s k l x) ≠ 0) ∧
    WeakOn r s k l i a (compatibleBasin (kinetic r s k l) i a)

/-- Full-space dynamic ACR uses the kinetic compatibility basin.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.13(ii). -/
def FullSpaceAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  DynamicOn r s k l i a (compatibleBasin (kinetic r s k l) i a)

/-- Subspace dynamic ACR uses a subspace of the kinetic space containing
some direction that moves the robustness coordinate.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.13(ii). -/
def SubspaceAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  ∃ L : Submodule ℝ State, L ≤ kinetic r s k l ∧
    (∃ v ∈ L, coordinate i v ≠ 0) ∧ DynamicOn r s k l i a (compatibleBasin L i a)

/-- The cylinder basin restricts only the chosen species, not the other one.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.13(iv). -/
def CylinderAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  ∃ δ > (0 : ℝ), DynamicOn r s k l i a {x | Positive x ∧ |coordinate i x - a| < δ}

/-- Full basin dynamic ACR converges from every positive initial state.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.13(i). -/
def FullBasinAt (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  DynamicOn r s k l i a {x | Positive x}

/-- Wide basin means the selected coordinates of incompatible positive
initial states are bounded above. The empty incompatible set is allowed.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.7. -/
def WideCompatibility (r s : Reaction) (k l : ℝ) (i : Species) (a : ℝ) : Prop :=
  ∃ M : ℝ, ∀ x, Positive x → x ∉ compatibleBasin (kinetic r s k l) i a → coordinate i x ≤ M

/-- A reaction vector points toward the other source when its dot product
with `second source − first source` is strictly positive.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorems 3.6 and 5.1(b). -/
def Inward (r s : Reaction) : Prop :=
  0 < -((vector r).1 * (difference r s).1 + (vector r).2 * (difference r s).2)

/-- Neither coordinate vanishes identically on the positive state space.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 5.1(d–e). -/
def BothActive (r s : Reaction) (k l : ℝ) : Prop :=
  ∀ i : Species, ∃ x, Positive x ∧ coordinate i (field r s k l x) ≠ 0

/-- The two nonzero reaction vectors span a line, whether they are parallel
or antiparallel. This is the rank-one assumption of the dynamic classification.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorems 3.6–3.7. -/
def RankOne (r s : Reaction) : Prop := vector r ≠ (0, 0) ∧ vector s ≠ (0, 0) ∧
  determinant r s = 0

end Domains.Biology.Dynamics.TwoReactionACR
