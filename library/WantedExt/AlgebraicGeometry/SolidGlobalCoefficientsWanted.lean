/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Condensed.GlobalSolidCoefficientLimits
public import MathlibExt.AlgebraicGeometry.SolidGlobalCoefficientsCompactTestContinuity

/-!
# Actual local and global solid coefficient construction requests

The coefficients are actual untilt plus rings. Local maps retain their
native derived extension, analytic/adic units and all homogeneous DG
classes. Global values and affine/hypercover comparisons use the fixed
native categorical limits. Hyperdescent and affine identification are
outputs of construction requests.

Strict DG pullbacks cannot be requested between arbitrary, independently chosen compact
dictionaries (for instance a source dictionary containing a literal zero object and a target
dictionary padded by a contractible complex admit no strictly unital functor). The requests below
therefore choose the dictionaries together with the pullbacks: `localSolidPullback` chooses the
target model with its pullback, and `globalSolidCoefficients` chooses its local diagram, which later
constructions use through its first component. The descent and affine statements concern the limit
of that chosen diagram; its identification with the geometric pullbacks is only arrowwise (see
`GlobalSolidCoefficientLimits.LocalDiagram`), and a homotopy-coherent identification is not
requested here.

Source: Anschuetz--Mann, arXiv:2403.01951v2, Theorems 1.1 and 4.7,
Definitions 2.3--2.4 and 4.2.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.SolidGlobalCoefficients

open _root_.CategoryTheory
open MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
open MathlibExt.AlgebraicGeometry.PerfectoidSliceSites
open MathlibExt.AlgebraicGeometry.AffineUntiltingGeometry
open MathlibExt.Condensed.LocalSolidCoefficientModels
open MathlibExt.Condensed.GlobalSolidCoefficientLimits

/-- For a prime $p$ and an affine perfectoid space $P$ with its tilt model (`AffineUntilting`):
local solid coefficients on $P$ (`LocalModel`), the modified solid almost data built from the
plus ring of $P$, a pseudouniformizer, analytic reflection, adic completion, a compact
dictionary and almost localization. -/
public def_wanted localSolidCoefficients (p : ℕ) [Fact p.Prime] (P : AffineUntilting p) :
    LocalModel p P

/-- For a prime $p$, a map $f : P ⟶ Q$ of affine perfectoid spaces (`AffineUntilting`) and local
solid coefficients $M_Q$ on $Q$ (`LocalModel`): local solid coefficients $M_P$ on $P$ together
with a pullback model from $M_Q$ to $M_P$ along $f$ (`PullbackModel`), that is, the change of
coefficients along the plus-ring map of $f$, compatible with the derived geometric extension on
the objects and cohomology classes of the compact dictionaries, with its module adjunction. -/
public def_wanted localSolidPullback (p : ℕ) [Fact p.Prime]
    {P Q : AffineUntilting p} (f : P ⟶ Q) (MQ : LocalModel p Q) :
    Σ MP : LocalModel p P, PullbackModel p f MP MQ

/-- For a prime $p$: a local coefficient diagram $G$ over the good affine perfectoid spaces
(`LocalDiagram`: local solid coefficients, pullbacks along all maps and an assembled diagram of
simplicial sets, chosen jointly), together with a global model $M$ of its limits (`GlobalModel`:
a functor on v-sheaves identified with the categorical limits of the diagram over their affine
tests) that is affine-normalized (`IsAffineNormalized`: on each good affine it is identified with
the local coefficients by categorical equivalences) and satisfies v-hyperdescent
(`IsHypercomplete`). -/
public def_wanted globalSolidCoefficients (p : ℕ) [Fact p.Prime] :
    Σ G : LocalDiagram p,
      {M : GlobalModel p G // IsAffineNormalized p M ∧ IsHypercomplete p M}

/-- For a prime $p$, a local coefficient diagram $G$ (`LocalDiagram`) and a perfectoid v-stack $F$
(`PerfdVStack`): a model (`DiagramModel`: an injectively fibrant replacement with a monomorphic
augmentation that is an objectwise categorical equivalence) of the diagram of $G$ over the chart
site of $F$ (`stackDiagram`). -/
public def_wanted stackCoefficientLimit (p : ℕ) [Fact p.Prime]
    (G : LocalDiagram p) (F : MathlibExt.AlgebraicGeometry.PerfectoidVStackSites.PerfdVStack p) :
    MathlibExt.CategoryTheory.CategoricalCoefficientLimits.DiagramModel.{2, 1, 1}
      (stackDiagram p G F)

end WantedExt.AlgebraicGeometry.SolidGlobalCoefficients
