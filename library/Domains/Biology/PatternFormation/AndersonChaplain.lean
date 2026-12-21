/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.AndersonChaplainWanted

/-- The Euclidean spatial domain of the continuum model. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A scalar concentration or density, with space followed by nondimensional time. -/
abbrev Field (d : ℕ) := Space d → ℝ → ℝ

/-- Divergence of a differentiable vector field, as the trace of its Fréchet derivative. -/
noncomputable def spatialDivergence (d : ℕ) (v : Space d → Space d) (x : Space d) : ℝ :=
  LinearMap.trace ℝ (Space d) (fderiv ℝ v x).toLinearMap

-- The admissibility proofs constrain the model inputs but do not enter the solution predicate.
set_option linter.unusedVariables false in
/-- The nondimensional Anderson–Chaplain chemotaxis–haptotaxis model of angiogenesis.
The missing data is the solution predicate specified by the displayed equivalence, rather
than a claim that solutions exist. The fields `n`, `c`, and `f` are endothelial tip-cell
density, tumour angiogenic factor (TAF), and extracellular fibronectin, respectively.
All seven kinetic and transport parameters are positive.

A triple of fields (n, c, f) satisfies the model when, for t > 0 at every point of Ω, ∂n/∂t = DΔn −
∇·(χ(c) n∇c) − ∇·(ρ n∇f), ∂f/∂t = βn − γnf and ∂c/∂t = −ηnc, with χ(c) = χ/(1 + αc); when the
no-flux condition ν · (D∇n − χ(c) n∇c − ρ n∇f) = 0 holds on the boundary for t > 0; and when the
initial conditions n(·, 0) = n₀, c(·, 0) = c₀ and f(·, 0) = f₀ hold on the closure of Ω. The spatial
dimension d is 1 or 2; Ω is a nonempty bounded open set, the parent vessel and the tumour are points
of its boundary, and the initial profiles are nonnegative on its closure.

The cell equation combines random motility, chemotaxis up TAF gradients with sensitivity
`χ / (1 + α * c)`, and haptotaxis up fibronectin gradients. Fibronectin is produced at rate
`β * n` and bound or degraded at rate `γ * n * f`; TAF is consumed at rate `η * n * c`.
TAF has no diffusion term: an initially established TAF profile is assumed, and diffusion
during migration is neglected. This is a modelling assumption about the equations.

This classical formulation uses nonnegative fields with spatial `C²` extensions at the
closure of the bounded open domain. Temporal derivatives are required at positive times.
Each field is continuous in time at zero from the right on the closure, so the prescribed
initial profiles are attained by the positive-time evolution.
Boundary normal data consists of unit vectors nonpositive on every inward tangent
direction of the closed domain. At a smooth boundary these are the usual outward unit
normals; at a corner this allows a choice from the outward normal cone. The existence
of the supplied normal data is an explicit geometric assumption.

For the qualitative initial profiles, `hc₀` places a TAF maximum at the tumour and `hn₀`
places a cell-density maximum at the parent vessel. The strict contrasts `hn₀peak` and
`hc₀peak` require cell density to be greater at the parent vessel than at the tumour,
and TAF concentration to be greater at the tumour than at the parent vessel. These
exclude uniform cell and TAF profiles without assigning a quantitative concentration
width. The uniform branch of `hf₀` specializes "roughly uniform" to an exactly constant
profile; its other branch places a fibronectin maximum at the parent vessel. No numerical
tolerance or exact support is imposed.

Sources: A. R. A. Anderson and M. A. J. Chaplain, "Continuous and discrete mathematical
models of tumor-induced angiogenesis", Bulletin of Mathematical Biology 60 (1998),
https://doi.org/10.1006/bulm.1998.0042; J. A. Flegg, S. N. Menon, H. M. Byrne et al.,
"A current perspective on wound healing and tumour-induced angiogenesis", Bulletin of
Mathematical Biology (2020), §3, https://doi.org/10.1007/s11538-020-00696-0. -/
noncomputable def andersonChaplainModel
    (d : ℕ) (hd : d = 1 ∨ d = 2)
    (Ω : Set (Space d)) (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hΩnonempty : Ω.Nonempty)
    (parent tumour : Space d) (hparent : parent ∈ frontier Ω)
    (htumour : tumour ∈ frontier Ω) (hseparated : parent ≠ tumour)
    (ν : Space d → Space d)
    (hν : ∀ x ∈ frontier Ω, ‖ν x‖ = 1 ∧
      ∀ v ∈ posTangentConeAt (closure Ω) x, inner ℝ (ν x) v ≤ 0)
    (D χ α ρ β γ η : ℝ)
    (hD : 0 < D) (hχ : 0 < χ) (hα : 0 < α) (hρ : 0 < ρ)
    (hβ : 0 < β) (hγ : 0 < γ) (hη : 0 < η)
    (n₀ c₀ f₀ : Space d → ℝ)
    (hinitialNonneg : ∀ x ∈ closure Ω, 0 ≤ n₀ x ∧ 0 ≤ c₀ x ∧ 0 ≤ f₀ x)
    (hn₀ : IsMaxOn n₀ (closure Ω) parent)
    (hn₀peak : n₀ tumour < n₀ parent)
    (hc₀ : IsMaxOn c₀ (closure Ω) tumour)
    (hc₀peak : c₀ parent < c₀ tumour)
    (hf₀ : (∃ a : ℝ, Set.EqOn f₀ (fun _ => a) (closure Ω)) ∨
      IsMaxOn f₀ (closure Ω) parent) :
    { satisfies : Field d → Field d → Field d → Prop //
      ∀ n c f,
        let chemotacticFlux := fun (t : ℝ) (x : Space d) =>
          ((χ / (1 + α * c x t)) * n x t) • gradient (fun y => c y t) x
        let haptotacticFlux := fun (t : ℝ) (x : Space d) =>
          (ρ * n x t) • gradient (fun y => f y t) x
        let cellFlux := fun (t : ℝ) (x : Space d) =>
          D • gradient (fun y => n y t) x - chemotacticFlux t x - haptotacticFlux t x
        satisfies n c f ↔
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure Ω,
            0 ≤ n x t ∧ 0 ≤ c x t ∧ 0 ≤ f x t) ∧
          (∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure Ω,
            ContDiffAt ℝ 2 (fun y => n y t) x ∧
            ContDiffAt ℝ 2 (fun y => c y t) x ∧
            ContDiffAt ℝ 2 (fun y => f y t) x) ∧
          (∀ x ∈ closure Ω,
            ContinuousWithinAt (fun s => n x s) (Set.Ici 0) 0 ∧
            ContinuousWithinAt (fun s => c x s) (Set.Ici 0) 0 ∧
            ContinuousWithinAt (fun s => f x s) (Set.Ici 0) 0) ∧
          (∀ t : ℝ, 0 < t → ∀ x ∈ Ω,
            HasDerivAt (fun s => n x s)
              (D * Laplacian.laplacian (fun y => n y t) x -
                spatialDivergence d (chemotacticFlux t) x -
                spatialDivergence d (haptotacticFlux t) x) t ∧
            HasDerivAt (fun s => f x s) (β * n x t - γ * n x t * f x t) t ∧
            HasDerivAt (fun s => c x s) (-η * n x t * c x t) t) ∧
          (∀ t : ℝ, 0 < t → ∀ x ∈ frontier Ω, inner ℝ (ν x) (cellFlux t x) = 0) ∧
          Set.EqOn (fun x => n x 0) n₀ (closure Ω) ∧
          Set.EqOn (fun x => c x 0) c₀ (closure Ω) ∧
          Set.EqOn (fun x => f x 0) f₀ (closure Ω) } :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.AndersonChaplainWanted
