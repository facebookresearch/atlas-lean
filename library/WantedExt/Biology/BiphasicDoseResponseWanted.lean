/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.ThomasRule
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import MathlibExt.LinearAlgebra.Matrix.MMatrix

/-!
# Signed paths and biphasic dose response

We use the additive input model of the ATLAS page «Graphical necessary conditions for
biphasic dose response». The input coordinate is named `i` rather than fixing a numbering.
The length-zero path lets the same statement cover measurement at the input and elsewhere.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.BiphasicDoseResponse

open WantedExt.Biology.Biophysics.ThomasRuleWanted (jacobian HasPositiveCircuit)
open Set Filter
open scoped Topology

variable {n : ℕ}

/-- In the signed graph of a matrix `A`, a simple path from `i` to `j` with vertex set `S`
and nonzero weight `w`. Each step from `a` to `b` contributes a factor `A b a`; a path of
length zero has weight one. -/
def HasPath (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (S : Set (Fin n)) (w : ℝ) : Prop :=
  ∃ (k : ℕ) (v : Fin (k + 1) → Fin n), Function.Injective v ∧ v 0 = i ∧ v (Fin.last k) = j ∧
    S = range v ∧ w ≠ 0 ∧ w = ∏ r : Fin k, A (v r.succ) (v r.castSucc)

/-- A simple negative circuit of length at least two on a route from `i` to `j` in the graph
with edge `a → b` for `A b a ≠ 0`. Reachability allows zero steps, so either endpoint may
lie on the circuit. A negative diagonal entry represents decay, not a feedback circuit. -/
def HasRelevantNegativeLoop (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  let reaches := Relation.ReflTransGen (fun a b => A b a ≠ 0)
  ∃ (k : ℕ) (v : Fin (k + 2) → Fin n), Function.Injective v ∧
    (∏ r, A (v (r + 1)) (v r)) < 0 ∧ reaches i (v 0) ∧ reaches (v 0) j

/-- Given an equilibrium branch `x` for `ẋ = f(x) + eᵢ g(u)` on the input set `I`, require
that each `x u` have a Hurwitz Jacobian (all eigenvalues have negative real part) and attract
the whole state space `X`: from every initial state in `X` there is a forward solution in `X`
converging to `x u`. This is used with a continuously differentiable field, so solutions are
unique. -/
def StableBranch (X : Set (Fin n → ℝ)) (I : Set ℝ) (i : Fin n)
    (f : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ u ∈ I, (jacobian f (x u)).IsHurwitz ∧ ∀ z ∈ X, ∃ γ : ℝ → Fin n → ℝ,
    γ 0 = z ∧ MapsTo γ (Ici 0) X ∧
    IsIntegralCurveOn γ (fun _ y => f y + Pi.single i (g u)) (Ici 0) ∧
    Tendsto γ atTop (𝓝 (x u))

-- In one dimension the input still reaches itself, but decay alone is not feedback.
example (a : ℝ) :
    HasPath (fun _ _ : Fin 1 => a) 0 0 {0} 1 ∧
      ¬ HasRelevantNegativeLoop (fun _ _ : Fin 1 => a) 0 0 := by
  constructor
  · refine ⟨0, id, Function.injective_id, rfl, rfl, ?_, one_ne_zero, ?_⟩
    · ext i
      simp [Subsingleton.elim i 0]
    · simp
  · rintro ⟨k, v, hv, _⟩
    exact zero_ne_one (hv (Subsingleton.elim (v 0) (v 1)))

open Classical in
/-- Graphical necessary conditions for biphasic dose response. The ATLAS page attributes the
following claims to Yu and Sontag. On an open input interval `I` containing `u₀`, let `x` be
a differentiable equilibrium branch in `X ⊆ ℝⁿ` of
`ẋ = f(x) + eᵢ g(u)` with invertible Jacobians. The field `f` is C¹ at each state in `X`;
its Jacobian entries have fixed signs (including zero), with negative diagonal. The input
function is differentiable with derivative of fixed nonzero sign. Use the Jacobian signs at
`x u₀` for the graph, with column the tail and row the head of an edge.

* Without a path from `i` to `j`, the response `xⱼ` is constant. With a path, unless two
  simple paths have opposite signs or some simple path avoids a positive circuit, the
  response derivative neither vanishes nor takes both signs on `I`.
* If the equilibria are Hurwitz and globally attracting in `X` throughout `I`, the response
  is nondecreasing or nonincreasing unless there are opposite paths or a negative feedback
  circuit reachable from `i` and leading to `j`. A derivative taking both signs then requires
  opposite paths or both circuit conditions. Feedback circuits exclude diagonal decay.

For `j = i` the only simple path is the trivial path, so opposite paths are impossible and
the positive circuit must avoid `i`.

Source: [P. Y. Yu and E. D. Sontag, *A necessary condition for nonmonotonic dose response,
with an application to a kinetic proofreading model*, IEEE CDC 2024 (Theorems 3.5, 3.6,
3.10 and Corollary 3.11)][yu2024nonmonotonic] (not read; unverified). -/
theorem_wanted graphicalNecessaryConditions (X : Set (Fin n → ℝ)) (I : Set ℝ)
    (i j : Fin n) (f : (Fin n → ℝ) → Fin n → ℝ) (g : ℝ → ℝ) (x : ℝ → Fin n → ℝ)
    (u₀ : ℝ) (hu₀ : u₀ ∈ I) (hopen : IsOpen I) (hinterval : OrdConnected I)
    (hf : ∀ z ∈ X, ContDiffAt ℝ 1 f z)
    (hsign : ∀ z ∈ X, ∀ a b, Real.sign (jacobian f z a b) = Real.sign (jacobian f (x u₀) a b))
    (hdiag : ∀ z ∈ X, ∀ a, jacobian f z a a < 0)
    (hg : ∀ u ∈ I, DifferentiableAt ℝ g u ∧ 0 < deriv g u * deriv g u₀)
    (hx : ∀ u ∈ I, x u ∈ X ∧ DifferentiableAt ℝ x u ∧
      f (x u) + Pi.single i (g u) = 0 ∧ (jacobian f (x u)).det ≠ 0) :
    let A := (jacobian f (x u₀)).map Real.sign
    let path := HasPath A i j
    let connected := ∃ S w, path S w
    let incoherent := ∃ S T w v, path S w ∧ path T v ∧ w * v < 0
    let disjointPositive := ∃ S w, path S w ∧
      HasPositiveCircuit (fun a b => if b ∈ S then 0 else A a b)
    let negative := HasRelevantNegativeLoop A i j
    let y := fun u => x u j
    let quasiAdaptive := ∃ u ∈ I, deriv y u = 0
    let biphasic := (∃ u ∈ I, 0 < deriv y u) ∧ (∃ v ∈ I, deriv y v < 0)
    (¬ connected → ∀ u ∈ I, y u = y u₀) ∧
    (connected → ¬ incoherent → ¬ disjointPositive → ¬ quasiAdaptive ∧ ¬ biphasic) ∧
    (StableBranch X I i f g x →
      (¬ incoherent → ¬ negative → MonotoneOn y I ∨ AntitoneOn y I) ∧
      (biphasic → incoherent ∨ (disjointPositive ∧ negative)))

end WantedExt.Biology.BiphasicDoseResponse
