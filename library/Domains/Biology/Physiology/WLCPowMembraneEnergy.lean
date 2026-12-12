/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# WLC–POW red-cell membrane energy

The four energy components and the spring equilibrium-length predicate of the WLC–POW
triangulated red blood cell membrane model.
-/

@[expose] public section

namespace WantedExt.Biology.WLCPowMembraneEnergyWanted

open Set MeasureTheory

/-- Indexed vertices, triangles, springs, incident triangles, and the enclosed region. -/
structure Membrane (nv ns nt : ℕ) where
  position : Fin nv → EuclideanSpace ℝ (Fin 3)
  triangle : Fin nt → Fin 3 → Fin nv
  edge : Fin ns → Fin 2 → Fin nv
  adjacent : Fin ns → Fin 2 → Fin nt
  inside : Set (EuclideanSpace ℝ (Fin 3))

noncomputable def Membrane.triangleVertices {nv ns nt : ℕ} (M : Membrane nv ns nt)
    (t : Fin nt) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.image (fun k => M.position (M.triangle t k))

noncomputable def Membrane.edgeVertices {nv ns nt : ℕ} (M : Membrane nv ns nt)
    (i : Fin ns) : Finset (EuclideanSpace ℝ (Fin 3)) :=
  Finset.univ.image (fun k => M.position (M.edge i k))

/-- The oriented normal `(x₁ - x₀) × (x₂ - x₀)` of a triangle, for its vertices in their listed
order; it is not normalized. -/
noncomputable def Membrane.normal {nv ns nt : ℕ} (M : Membrane nv ns nt)
    (t : Fin nt) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct
    (WithLp.ofLp (M.position (M.triangle t 1) - M.position (M.triangle t 0)))
    (WithLp.ofLp (M.position (M.triangle t 2) - M.position (M.triangle t 0))))

/-- Nondegenerate embedded triangulation of a closed surface. Local Euclidean charts exclude
singular vertices. The bounded open region has precisely this surface as boundary; triangle
orientations point out of that region, fixing the normal-angle convention. Every edge of the
triangulation is listed exactly once, with its two incident triangles, and the region is
nonempty. -/
structure Membrane.Valid {nv ns nt : ℕ} (M : Membrane nv ns nt) : Prop where
  vertices_distinct : Function.Injective M.position
  triangle_distinct : ∀ t, Function.Injective (M.triangle t)
  edge_distinct : ∀ i, Function.Injective (M.edge i)
  triangles_once : Function.Injective M.triangleVertices
  edges_once : Function.Injective M.edgeVertices
  complex : ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
    K.vertices = Set.range M.position ∧ K.facets = Set.range M.triangleVertices ∧
      {s ∈ K.faces | s.card = 2} = Set.range M.edgeVertices ∧
      K.space = frontier M.inside
  closed_surface : ∀ y ∈ frontier M.inside,
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ y ∈ U ∧
      ∃ W : Set (EuclideanSpace ℝ (Fin 2)), IsOpen W ∧
        Nonempty (↥(frontier M.inside ∩ U) ≃ₜ ↥W)
  two_incident : ∀ i, Function.Injective (M.adjacent i) ∧
    ∀ t, M.edgeVertices i ⊆ M.triangleVertices t ↔ ∃ k, M.adjacent i k = t
  inside_open : IsOpen M.inside
  inside_bounded : Bornology.IsBounded M.inside
  inside_nonempty : M.inside.Nonempty
  normal_nonzero : ∀ t, M.normal t ≠ 0
  outward : ∀ t,
    let c := (1 / 3 : ℝ) • (M.position (M.triangle t 0) +
      M.position (M.triangle t 1) + M.position (M.triangle t 2))
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Set.Ioo 0 ε,
      c + s • M.normal t ∉ closure M.inside ∧ c - s • M.normal t ∈ M.inside

noncomputable def Membrane.length {nv ns nt : ℕ} (M : Membrane nv ns nt)
    (i : Fin ns) : ℝ :=
  dist (M.position (M.edge i 0)) (M.position (M.edge i 1))

noncomputable def Membrane.triangleArea {nv ns nt : ℕ} (M : Membrane nv ns nt)
    (t : Fin nt) : ℝ := ‖M.normal t‖ / 2

noncomputable def Membrane.area {nv ns nt : ℕ} (M : Membrane nv ns nt) : ℝ :=
  ∑ t, M.triangleArea t

noncomputable def Membrane.enclosedVolume {nv ns nt : ℕ} (M : Membrane nv ns nt) : ℝ :=
  volume.real M.inside

/-- Unoriented angle, in `[0, π]`, between the normals of the two triangles incident to the edge
(outward normals for a valid membrane). -/
noncomputable def Membrane.angle {nv ns nt : ℕ} (M : Membrane nv ns nt)
    (i : Fin ns) : ℝ :=
  InnerProductGeometry.angle (M.normal (M.adjacent i 0)) (M.normal (M.adjacent i 1))

structure Springs (ns : ℕ) where
  lm : Fin ns → ℝ
  p : Fin ns → ℝ
  kp : Fin ns → ℝ

/-- Positive spring parameters and normalized current extensions in `(0, 1)`. -/
def Springs.Valid {nv ns nt : ℕ} (S : Springs ns) (M : Membrane nv ns nt) : Prop :=
  ∀ i, 0 < S.lm i ∧ 0 < S.p i ∧ 0 < S.kp i ∧
    0 < M.length i / S.lm i ∧ M.length i / S.lm i < 1

/-- The homogeneous model has the same positive parameters on every spring. -/
def Springs.Uniform {ns : ℕ} (S : Springs ns) : Prop :=
  ∃ lm p kp : ℝ, 0 < lm ∧ 0 < p ∧ 0 < kp ∧
    ∀ i, S.lm i = lm ∧ S.p i = p ∧ S.kp i = kp

/-- The reference lengths `l0ᵢ` are the edge lengths of an initial valid triangulation with the
same edges and triangles, and the maximum extensions are `lmᵢ = l0ᵢ * x0` for a common
`x0 > 1`. -/
def Springs.StressFree {nv ns nt : ℕ} (S : Springs ns) (M : Membrane nv ns nt) : Prop :=
  ∃ initial : Membrane nv ns nt, initial.Valid ∧
    initial.edge = M.edge ∧ initial.triangle = M.triangle ∧
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ i, 0 < initial.length i ∧ S.lm i = initial.length i * x0

structure Parameters where
  kBT : ℝ
  n : ℝ
  kb : ℝ
  theta0 : ℝ
  ka : ℝ
  kd : ℝ
  kv : ℝ
  totalArea0 : ℝ
  triangleArea0 : ℝ
  totalVolume0 : ℝ

/-- Admissible model constants: `kBT > 0`; a real power `n > 0` with `n ≠ 1`; `kb`, `ka`, `kd`,
`kv` ≥ 0; and positive targets `totalArea0`, `triangleArea0` and `totalVolume0`; `theta0` is
unrestricted. -/
def Parameters.Valid (P : Parameters) : Prop :=
  0 < P.kBT ∧ 0 < P.n ∧ P.n ≠ 1 ∧ 0 ≤ P.kb ∧ 0 ≤ P.ka ∧ 0 ≤ P.kd ∧ 0 ≤ P.kv ∧
    0 < P.totalArea0 ∧ 0 < P.triangleArea0 ∧ 0 < P.totalVolume0

noncomputable def wlcEnergy (kBT lm p l : ℝ) : ℝ :=
  let x := l / lm
  kBT * lm * (3 * x ^ 2 - 2 * x ^ 3) / (4 * p * (1 - x))

noncomputable def powEnergy (kp n l : ℝ) : ℝ :=
  kp / ((n - 1) * Real.rpow l (n - 1))

/-- An equilibrium length lies in the admissible interval and balances the attractive and
repulsive forces, the negatives of the respective energy derivatives. No existence or
uniqueness assertion is included in this definition. -/
def IsEquilibrium (kBT lm p kp n l0 : ℝ) : Prop :=
  0 < l0 ∧ l0 < lm ∧ ∃ f : ℝ,
    HasDerivAt (wlcEnergy kBT lm p) f l0 ∧ HasDerivAt (powEnergy kp n) (-f) l0

structure Energy where
  inPlane : ℝ
  bending : ℝ
  area : ℝ
  volume : ℝ

attribute [nolint docBlame] Membrane.position Membrane.triangle Membrane.edge
  Membrane.adjacent Membrane.inside Membrane.triangleVertices Membrane.edgeVertices
  Membrane.length Membrane.triangleArea Membrane.area Membrane.enclosedVolume
  Springs Springs.lm Springs.p Springs.kp
  Parameters Parameters.kBT Parameters.n Parameters.kb Parameters.theta0 Parameters.ka
  Parameters.kd Parameters.kv Parameters.totalArea0 Parameters.triangleArea0
  Parameters.totalVolume0 wlcEnergy powEnergy
  Energy Energy.inPlane Energy.bending Energy.area Energy.volume

/-- Total potential energy `V = V_in-plane + V_bending + V_area + V_volume`, the sum of the four
energy components; the volume term is the volume-constraint energy, not the enclosed geometric
volume. -/
def Energy.total (E : Energy) : ℝ := E.inPlane + E.bending + E.area + E.volume

/-- **WLC–POW red-cell membrane potential energy.** For a finite nondegenerate closed embedded
triangulated membrane, positive `kBT`, real `n > 0` with `n ≠ 1`, positive spring parameters and
extensions `0 < lᵢ/lmᵢ < 1`, positive area/volume targets, and nonnegative bending and penalty
coefficients, for springs that are uniform (`Springs.Uniform`) or stress-free for the membrane
(`Springs.StressFree`), construct the four energy components (in-plane, bending, area and volume)
and the equilibrium-length predicate for each spring.
The first projection contains the components; their sum is `Energy.total`. The second
projection holds exactly at admissible lengths where the WLC and POW forces balance.

`Springs.Uniform` gives the common-parameter model. `Springs.StressFree` gives the refinement
with reference lengths equal to initial edge lengths, `lmᵢ = l0ᵢ * x0`, `x0 > 1`, and given
positive per-edge persistence lengths and POW constants. `IsEquilibrium` defines `l0` by
balance of the WLC and POW forces. Areas, enclosed volume, and adjacent-face angles are derived
from the geometry, with outward normals specifying the bending-angle convention. The local
Euclidean condition requires that the closed surface have no singular vertices; the enclosed
region is nonempty, open, and bounded.

Source: D. A. Fedosov, B. Caswell and G. E. Karniadakis, "A multiscale red blood cell model with
accurate mechanics, rheology, and dynamics", Biophysical Journal 98(10) (2010), 2215–2225,
https://doi.org/10.1016/j.bpj.2010.02.002, Model framework, equations (1)–(5) and the stress-free
model paragraph. -/
@[nolint unusedArguments]
public noncomputable def membraneEnergy {nv ns nt : ℕ} (M : Membrane nv ns nt) (hM : M.Valid)
    (P : Parameters) (hP : P.Valid) (S : Springs ns) (hS : S.Valid M)
    (hModel : S.Uniform ∨ S.StressFree M) :
    {result : Energy × (Fin ns → ℝ → Prop) //
      let E := result.1
      E.inPlane = ∑ i, (wlcEnergy P.kBT (S.lm i) (S.p i) (M.length i) +
        powEnergy (S.kp i) P.n (M.length i)) ∧
      E.bending = ∑ i, P.kb * (1 - Real.cos (M.angle i - P.theta0)) ∧
      E.area = P.ka * (M.area - P.totalArea0) ^ 2 / (2 * P.totalArea0) +
        ∑ t, P.kd * (M.triangleArea t - P.triangleArea0) ^ 2 / (2 * P.triangleArea0) ∧
      E.volume = P.kv * (M.enclosedVolume - P.totalVolume0) ^ 2 / (2 * P.totalVolume0) ∧
      ∀ i l0, result.2 i l0 ↔ IsEquilibrium P.kBT (S.lm i) (S.p i) (S.kp i) P.n l0} :=
  ⟨(⟨∑ i, (wlcEnergy P.kBT (S.lm i) (S.p i) (M.length i) +
        powEnergy (S.kp i) P.n (M.length i)),
      ∑ i, P.kb * (1 - Real.cos (M.angle i - P.theta0)),
      P.ka * (M.area - P.totalArea0) ^ 2 / (2 * P.totalArea0) +
        ∑ t, P.kd * (M.triangleArea t - P.triangleArea0) ^ 2 / (2 * P.triangleArea0),
      P.kv * (M.enclosedVolume - P.totalVolume0) ^ 2 / (2 * P.totalVolume0)⟩,
    fun i l0 => IsEquilibrium P.kBT (S.lm i) (S.p i) (S.kp i) P.n l0),
    rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl⟩

end WantedExt.Biology.WLCPowMembraneEnergyWanted
