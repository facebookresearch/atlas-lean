/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Physiology.AirwayContraction

/-!
# A prestressed hexagonal mesh with one step of contraction

The declaration retains the original request and its source credit below. The
construction is derived here. The credit for the model in Ma and Bates (2012),
Methods, computational modeling, Equations 1–2 (not read; unverified), does not
attribute this existence proof to that work.

The formal model makes the radial tolerance and step bound explicit for every
positive `ε` and `δ`. It requires a simple, noncrossing mesh covering the square,
with three incident springs at every vertex off the outer boundary. It does not
prescribe the area fraction, require multiple steps, or require a nonempty set
of excised springs. Here the central cell is the airway: no vertex or spring lies
in its open interior. All 18 other cells remain. The wall has positive nonlinear
coefficient in the nonlinear run, while the parenchymal coefficient is zero.
-/

@[expose] public section

namespace WantedExt.Biology.HexagonalSpringNetworkWanted

namespace Mesh

/-- One step from parameter `0` to `t`, continued constantly thereafter. For `0 ≤ t ≤ 1 / 100`,
the baseline and final wall extensions are `h` and `h'`, respectively. -/
noncomputable def history (nl : Bool) (t h h' : ℝ) : NetworkData where
  nodeCount := 54
  springCount := 72
  cellCount := 19
  wallCount := 6
  steps := 1
  L := 252
  D := 12
  targetReduction := reduction t
  endpoint := ends
  cell := face
  cellInterior c := inside (corners c)
  wall := node 0
  retainedNodes := Finset.univ
  retainedSprings := Finset.univ
  initialPosition := start
  initialCavity := airway 0
  position s := pos (if s = 0 then 0 else t)
  cavity s := airway (if s = 0 then 0 else t)
  restLength s := if s = 0 then rest 0 h else rest t h'
  wallK := 26
  parenchymaK := 1
  wallB := 1
  parenchymaB := 0
  force := law nl
  normalizedDisplacement v := dist (pos t v) (pos 0 v) / (34 * t)
  normalizedDistance v := dist (pos t v) (centroid (airway t)) / 12

/-- For `t > 0`, the mean wall displacement in the one-step history is `34 * t`, regardless of
which force law and wall extensions are chosen. -/
theorem mean_motion (nl : Bool) (t h h' : ℝ) (ht : 0 < t) :
    meanWallDisplacement (history nl t h h') = 34 * t := by
  change (∑ i, dist (loop t i) (loop 0 i)) / (6 : ℕ) = 34 * t
  simp only [motion ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- No initial node position lies in the open baseline airway. -/
theorem retained (v : Fin 54) : start v ∉ airway 0 := by
  rw [airway_zero]
  obtain ⟨e, he⟩ := incident v
  apply Set.disjoint_left.mp (avoids e)
  rcases he with rfl | rfl
  · exact left_mem_segment ℝ _ _
  exact right_mem_segment ℝ _ _

/-- At extension `x`, each spring's force derivative is `k + 2 * b * |x|` in the nonlinear case
and `k` in the linear case, with `k` and `b` selected by the spring's material in the history. -/
theorem material (nl : Bool) (t h h' : ℝ) (e : Fin 72) (x : ℝ) :
    HasDerivAt (law nl e)
      (if nl then k (history nl t h h') e + 2 * b (history nl t h h') e * |x|
       else k (history nl t h h') e) x := by
  have hw : IsWallSpring (history nl t h h') e ↔ e.val < 6 := wall_iff e
  simp only [k, b, hw]
  convert law_deriv nl e x using 1
  cases nl <;> by_cases he : e.val < 6 <;> simp [history, coeff, he]

/-- If `t ≤ 1 / 100` and `pos t` is injective, the airway is a polygon interior of positive
area bounded by `loop t`, and positions remain injective on the full finset of nodes. -/
theorem step_spec {t : ℝ} (ht : t ≤ 1 / 100) (hinj : Function.Injective (pos t)) :
    IsPolygonInterior (loop t) (airway t) ∧ 0 < area (airway t) ∧
      Function.Injective (fun v : (Finset.univ : Finset (Fin 54)) => pos t v) :=
  ⟨(airway_spec ht).1, (airway_spec ht).2, hinj.comp Subtype.val_injective⟩

end Mesh

open Mesh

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
noncomputable def hexagonal_spring_network_model (nonlinear : Bool)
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
          (centroid (m.cavity m.steps)) / m.D)} := by
  let t := (exists_step hδ).choose
  have ht : 0 < t := (exists_step hδ).choose_spec.1
  have ht' : t ≤ 1 / 100 := (exists_step hδ).choose_spec.2.1
  let sol := wall_solution nonlinear ht ht'
  let w := sol.choose
  let w' := sol.choose_spec.choose
  refine ⟨history nonlinear t w w', ?_⟩
  obtain ⟨h₀, h₁, hlo, hhi⟩ := sol.choose_spec.choose_spec
  have hd : 52 * t ≤ δ := (exists_step hδ).choose_spec.2.2.1
  have hinj : Function.Injective (pos t) := (exists_step hδ).choose_spec.2.2.2
  obtain ⟨hr, hr', he, hs⟩ := area_loss ht ht'
  have hmean := mean_motion nonlinear t w w' ht
  have hz := airway_spec (t := 0) (by norm_num)
  refine ⟨show (0 : ℝ) < 252 by norm_num, show (0 : ℝ) < 12 by norm_num,
    show (12 : ℝ) < 252 by norm_num, hr, hr', Nat.succ_pos 0, show 3 ≤ 6 by decide,
    Nat.succ_pos 18,
    start_inj, node_inj 0, start_mem, no_loop, simple, incident, trivalent, noncrossing,
    fun c => ⟨face_inj c, (supported c).polygon, face_edges c⟩, edge_face, separate, cover,
    ?_, enclosed, centered, ?_, ?_, ?_, enclosed, ?_, centered, diameter.symm, ?_, ?_, ?_,
    show (0 : ℝ) < 26 by norm_num, show (0 : ℝ) < 1 by norm_num,
    show (0 : ℝ) ≤ 1 by norm_num, show (0 : ℝ) ≤ 0 by norm_num, ?_, ?_, ?_, he, ?_,
    hmean.trans_ne (by positivity), ?_⟩
  · have hp := hz.1
    unfold loop at hp
    rw [pos_zero] at hp
    exact hp
  · exact fun v => iff_of_true (Finset.mem_univ v) (retained v)
  · intro e
    apply iff_of_true (Finset.mem_univ _)
    change Disjoint _ (airway 0)
    rw [airway_zero]
    exact avoids e
  · intro i
    obtain ⟨e, he⟩ := face_edges 18 i
    exact ⟨Finset.mem_univ _, e, Finset.mem_univ _, he⟩
  · refine ⟨node 1 0, Finset.mem_univ _, ?_, ?_⟩
    · change node 1 0 ∉ Set.range (node 0)
      rw [Set.mem_range]
      decide
    change ¬ outer (node 1 0)
    rw [outer_iff]
    decide
  · intro i
    change Fin 6 at i
    change |dist (loop 0 i) 0 - 12 / 2| ≤ ε * 12
    rw [radial i]
    norm_num
    positivity
  · intro s hstep
    change s ≤ 1 at hstep
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hstep with rfl | rfl
    · exact step_spec (t := 0) (by norm_num) (by rw [pos_zero]; exact start_inj)
    exact step_spec ht' hinj
  · exact fun v _ hv s _ => fixed v hv _
  · intro e _
    obtain ⟨hrest, hlen⟩ := prestress h₀ e
    refine ⟨hrest, hlen, ?_, material nonlinear t w w' e⟩
    change law nonlinear e 0 = 0
    simp [law]
  · intro s hstep v _ hv
    change s ≤ 1 at hstep
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hstep with rfl | rfl
    · exact equilibrium le_rfl h₀ v hv
    exact equilibrium ht.le h₁ v hv
  · intro s hstep e _
    change s < 1 at hstep
    have : s = 0 := by omega
    subst s
    have hw : IsWallSpring (history nonlinear t w w') e ↔ e.val < 6 := wall_iff e
    rw [hw]
    exact shorten ht hd h₀ h₁ hlo hhi e
  · intro s hstep
    change s < 1 at hstep
    have : s = 0 := by omega
    subst s
    exact hs
  · intro v _ _
    rw [hmean]
    exact ⟨rfl, rfl⟩

end WantedExt.Biology.HexagonalSpringNetworkWanted
