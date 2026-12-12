/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.Basic

/-!
# Hexagonal spring network for airway–parenchyma interdependence

A finite initial planar mesh and its equilibrated contraction history. Hexagonal
cells describe alveolar cross-sections; the central polygonal cavity is the airway.
-/

@[expose] public section

namespace WantedExt.Biology.HexagonalSpringNetworkWanted

open MeasureTheory
open scoped BigOperators

/-- The physical plane, with its Euclidean metric and area measure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The next index of a cyclic polygon. -/
def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The union of the straight sides of a polygon. -/
def polygonTrace {n : ℕ} (p : Fin n → Plane) : Set Plane :=
  ⋃ i, segment ℝ (p i) (p (next i))

/-- A bounded, open, connected polygon interior with the specified boundary. -/
def IsPolygonInterior {n : ℕ} (p : Fin n → Plane) (U : Set Plane) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ frontier U = polygonTrace p

/-- The centred square of side length `L`. -/
def square (L : ℝ) : Set Plane := {p | ∀ j, |p j| ≤ L / 2}

/-- Area enclosed by a polygonal airway wall. -/
noncomputable def area (U : Set Plane) : ℝ := volume.real U

/-- The area centroid of the airway cavity. -/
noncomputable def centroid (U : Set Plane) : Plane :=
  (area U)⁻¹ • ∫ p in U, p

/-- Mesh, spring, and history data, including the mesh before excision and equilibrium.
Only retained nodes and springs participate in the mechanical history. -/
structure NetworkData where
  nodeCount : ℕ
  springCount : ℕ
  cellCount : ℕ
  wallCount : ℕ
  steps : ℕ
  L : ℝ
  D : ℝ
  targetReduction : ℝ
  endpoint : Fin springCount → Fin nodeCount × Fin nodeCount
  cell : Fin cellCount → Fin 6 → Fin nodeCount
  cellInterior : Fin cellCount → Set Plane
  wall : Fin wallCount → Fin nodeCount
  retainedNodes : Finset (Fin nodeCount)
  retainedSprings : Finset (Fin springCount)
  initialPosition : Fin nodeCount → Plane
  initialCavity : Set Plane
  position : ℕ → Fin nodeCount → Plane
  cavity : ℕ → Set Plane
  restLength : ℕ → Fin springCount → ℝ
  wallK : ℝ
  parenchymaK : ℝ
  wallB : ℝ
  parenchymaB : ℝ
  force : Fin springCount → ℝ → ℝ
  normalizedDisplacement : Fin nodeCount → ℝ
  normalizedDistance : Fin nodeCount → ℝ

/-- A spring joins two nodes, independently of its endpoint ordering. -/
def Joins (m : NetworkData) (e : Fin m.springCount) (u v : Fin m.nodeCount) : Prop :=
  m.endpoint e = (u, v) ∨ m.endpoint e = (v, u)

/-- Springs in the cyclic airway wall. -/
def IsWallSpring (m : NetworkData) (e : Fin m.springCount) : Prop :=
  ∃ i, Joins m e (m.wall i) (m.wall (next i))

/-- The linear stiffness constant of the spring's material class. -/
noncomputable def k (m : NetworkData) (e : Fin m.springCount) : ℝ := by
  classical
  exact if IsWallSpring m e then m.wallK else m.parenchymaK

/-- The nonlinear stiffness coefficient of the spring's material class. -/
noncomputable def b (m : NetworkData) (e : Fin m.springCount) : ℝ := by
  classical
  exact if IsWallSpring m e then m.wallB else m.parenchymaB

/-- The geometric segment occupied by a spring in a specified configuration. -/
def springSegment (m : NetworkData) (p : Fin m.nodeCount → Plane)
    (e : Fin m.springCount) : Set Plane :=
  segment ℝ (p (m.endpoint e).1) (p (m.endpoint e).2)

/-- The force exerted on the first endpoint by an axial spring at a pin joint. -/
noncomputable def springForce (m : NetworkData) (s : ℕ) (e : Fin m.springCount) : Plane :=
  let d := m.position s (m.endpoint e).2 - m.position s (m.endpoint e).1
  (m.force e (‖d‖ - m.restLength s e) / ‖d‖) • d

/-- Sum of spring forces on a retained node; no bending moments are transmitted. -/
noncomputable def netForce (m : NetworkData) (s : ℕ) (v : Fin m.nodeCount) : Plane :=
  ∑ e ∈ m.retainedSprings,
    if (m.endpoint e).1 = v then springForce m s e
    else if (m.endpoint e).2 = v then -springForce m s e else 0

/-- A node on the outer square boundary in the initial mesh. -/
def IsOuterNode (m : NetworkData) (v : Fin m.nodeCount) : Prop :=
  ∃ j : Fin 2, |m.initialPosition v j| = m.L / 2

/-- Displacement magnitude of a material node from baseline to final contraction. -/
noncomputable def displacement (m : NetworkData) (v : Fin m.nodeCount) : ℝ :=
  dist (m.position m.steps v) (m.position 0 v)

/-- Average displacement magnitude of the airway-wall nodes, denoted `Δr_max`. -/
noncomputable def meanWallDisplacement (m : NetworkData) : ℝ :=
  (∑ i : Fin m.wallCount, displacement m (m.wall i)) / m.wallCount

/-- **Hexagonal spring network model of airway–parenchyma interdependence.**
Request a finite square mesh of pin-jointed springs with hexagonal alveolar
cells, excise a central polygonal airway, and supply a prestressed baseline and
a finite contraction history in static equilibrium. `nonlinear = false` uses
`dF/dx = k`; `nonlinear = true` uses `dF/dx = k + 2b|x|`. There is one constant
pair `(wallK, wallB)` for airway-wall springs and one `(parenchymaK, parenchymaB)`
for all other springs, selected by `IsWallSpring`. Zero-load means `F(0) = 0`.

`initialPosition` carries the mesh before equilibrium, and `initialCavity`
specifies its excision. Initial spring lengths exceed baseline zero-load lengths;
`position 0` is the resulting static equilibrium. Outer nodes remain at their
initial positions throughout. Finite nodes, springs, cells and contraction steps
represent the source's computational network. Bounded connected polygon interiors
specify the alveoli and airway without requiring regular hexagons or exact circles.
`D` is the equilibrated baseline wall's diameter.

Positive `ε` and `δ` are caller-selected inputs, not returned mesh data: each
baseline wall node has radial deviation at most `ε * D` from radius `D / 2`, and
each wall-spring shortening is at most `δ`. The source gives no numerical cutoff.
The request is parametrized by every supplied positive pair of controls.
Area and centroid use planar area; displacement uses node displacement magnitude.
Fixed boundary nodes may carry reactions, while all other retained nodes have
zero net spring force. The target is a fractional reduction of airway area.

This typed missing-data request does not prove equilibrium existence, uniqueness,
convergence of relaxation, or a comparison with other tissue models.

Source: B. Ma and J. H. T. Bates, "Continuum vs. spring network models of
airway-parenchymal interdependence", Journal of Applied Physiology 113(1)
(2012), 124–129, Methods, "Computational modeling", Equations 1–2;
https://doi.org/10.1152/japplphysiol.01578.2011. -/
def_wanted hexagonal_spring_network_model (nonlinear : Bool)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    {m : NetworkData //
      0 < m.L ∧ 0 < m.D ∧ m.D < m.L ∧
      0 < m.targetReduction ∧ m.targetReduction < 1 ∧ 0 < m.steps ∧
      3 ≤ m.wallCount ∧ 0 < m.cellCount ∧
      Function.Injective m.initialPosition ∧ Function.Injective m.wall ∧
      (∀ v, m.initialPosition v ∈ square m.L) ∧
      (∀ e, (m.endpoint e).1 ≠ (m.endpoint e).2) ∧
      (∀ e f, Joins m f (m.endpoint e).1 (m.endpoint e).2 → e = f) ∧
      (∀ v, ∃ e, (m.endpoint e).1 = v ∨ (m.endpoint e).2 = v) ∧
      (∀ v, ¬ IsOuterNode m v →
        ((Finset.univ : Finset (Fin m.springCount)).filter
          (fun e => (m.endpoint e).1 = v ∨ (m.endpoint e).2 = v)).card = 3) ∧
      (∀ e f, e ≠ f →
        springSegment m m.initialPosition e ∩ springSegment m m.initialPosition f ⊆
          {m.initialPosition (m.endpoint e).1, m.initialPosition (m.endpoint e).2} ∩
          {m.initialPosition (m.endpoint f).1, m.initialPosition (m.endpoint f).2}) ∧
      (∀ c, Function.Injective (m.cell c) ∧
        IsPolygonInterior (fun i => m.initialPosition (m.cell c i)) (m.cellInterior c) ∧
        ∀ i, ∃ e, Joins m e (m.cell c i) (m.cell c (next i))) ∧
      (∀ e, ∃ c i, Joins m e (m.cell c i) (m.cell c (next i))) ∧
      (∀ c d, c ≠ d → Disjoint (m.cellInterior c) (m.cellInterior d)) ∧
      (⋃ c, closure (m.cellInterior c)) = square m.L ∧
      IsPolygonInterior (fun i => m.initialPosition (m.wall i)) m.initialCavity ∧
      closure m.initialCavity ⊆ interior (square m.L) ∧
      centroid m.initialCavity = 0 ∧
      (∀ v, v ∈ m.retainedNodes ↔ m.initialPosition v ∉ m.initialCavity) ∧
      (∀ e, e ∈ m.retainedSprings ↔
        Disjoint (springSegment m m.initialPosition e) m.initialCavity) ∧
      (∀ i, m.wall i ∈ m.retainedNodes ∧
        ∃ e ∈ m.retainedSprings, Joins m e (m.wall i) (m.wall (next i))) ∧
      closure (m.cavity 0) ⊆ interior (square m.L) ∧
      (∃ v ∈ m.retainedNodes, v ∉ Set.range m.wall ∧ ¬ IsOuterNode m v) ∧
      centroid (m.cavity 0) = 0 ∧
      m.D = Metric.diam (polygonTrace (fun i => m.position 0 (m.wall i))) ∧
      (∀ i, |dist (m.position 0 (m.wall i)) (0 : Plane) - m.D / 2| ≤ ε * m.D) ∧
      (∀ s, s ≤ m.steps →
        IsPolygonInterior (fun i => m.position s (m.wall i)) (m.cavity s) ∧
        0 < area (m.cavity s) ∧
        Function.Injective (fun v : m.retainedNodes => m.position s v)) ∧
      (∀ v ∈ m.retainedNodes, IsOuterNode m v →
        ∀ s, s ≤ m.steps → m.position s v = m.initialPosition v) ∧
      0 < m.wallK ∧ 0 < m.parenchymaK ∧ 0 ≤ m.wallB ∧ 0 ≤ m.parenchymaB ∧
      (∀ e ∈ m.retainedSprings,
        0 ≤ m.restLength 0 e ∧
        m.restLength 0 e < dist (m.initialPosition (m.endpoint e).1)
          (m.initialPosition (m.endpoint e).2) ∧
        m.force e 0 = 0 ∧
        ∀ x : ℝ, HasDerivAt (m.force e)
          (if nonlinear then k m e + 2 * b m e * |x| else k m e) x) ∧
      (∀ s, s ≤ m.steps → ∀ v ∈ m.retainedNodes,
        ¬ IsOuterNode m v → netForce m s v = 0) ∧
      (∀ s, s < m.steps → ∀ e ∈ m.retainedSprings,
        0 ≤ m.restLength (s + 1) e ∧
        (IsWallSpring m e →
          0 < m.restLength s e - m.restLength (s + 1) e ∧
          m.restLength s e - m.restLength (s + 1) e ≤ δ) ∧
        (¬ IsWallSpring m e → m.restLength (s + 1) e = m.restLength s e)) ∧
      area (m.cavity m.steps) = (1 - m.targetReduction) * area (m.cavity 0) ∧
      (∀ s, s < m.steps →
        (1 - m.targetReduction) * area (m.cavity 0) < area (m.cavity s)) ∧
      meanWallDisplacement m ≠ 0 ∧
      (∀ v ∈ m.retainedNodes, v ∉ Set.range m.wall →
        m.normalizedDisplacement v = displacement m v / meanWallDisplacement m ∧
        m.normalizedDistance v = dist (m.position m.steps v)
          (centroid (m.cavity m.steps)) / m.D)}

end WantedExt.Biology.HexagonalSpringNetworkWanted
