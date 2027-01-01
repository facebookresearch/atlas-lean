/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.AnySegmentsIntersect
public import CSLibExt.Planning.MotionPlanning.VerticalDecompositionWalls

/-!
# Vertical decomposition: slices, face cells, and coverage

Vertical slices of free space and the trapezoidal cells of LaValle's
vertical decomposition (Planning Algorithms, Sec. 6.2.2), built from
the vertex walls. This module proves the slice foundations, packages
slab and strip regions between two edges as trapezoidal cells,
enumerates the maximal face strips in a duplicate-free list with
distinct face cells disjoint, proves coverage in general position:
every free-space point lies in a listed face cell or on a vertex
wall, and assembles the listed face cells and the vertex walls into
a trapezoidal decomposition of free space in general position.
A uniform linear bound on the assembled cell count closes the construction.
-/

@[expose] public section

namespace Cslib.Planning.MotionPlanning.VerticalDecomposition

open Set
open PolygonalWorkspace VerticalCells

/-- Vertical slice of free space at x-coordinate `x`. -/
def slice (W : Workspace) (x : ℝ) : Set ℝ :=
  {y | (!₂[x, y] : plane) ∈ W.freeSpace}

/-- Membership in a slice unfolds to membership in free space. -/
@[simp]
theorem mem_slice {W x y} :
    y ∈ slice W x ↔ (!₂[x, y] : plane) ∈ W.freeSpace :=
  Iff.rfl

private theorem mem_slice_of_mem_freeSpace {W : Workspace} {p : plane} (hp : p ∈ W.freeSpace) :
    p 1 ∈ slice W (p 0) := by
  rw [mem_slice, ← VerticalCells.mkPoint_eq_self p]
  exact hp

private theorem continuous_slice_line (x : ℝ) :
    Continuous fun y : ℝ => (!₂[x, y] : plane) :=
  (Isometry.of_dist_eq (fun s t => by rw [dist_mkPoint_left, Real.dist_eq])).continuous

/-- Slices of open free space are open, as preimages under a continuous map. -/
theorem isOpen_slice (W : Workspace) (x : ℝ) : IsOpen (slice W x) :=
  IsOpen.preimage (continuous_slice_line x) W.isOpen_freeSpace

/-- Y-coordinate of the line through edge `e` at x-coordinate `x`, via
`Cslib.Algorithms.Lean.Geometry.lineY` on the coordinate pairs. The
geometric reading needs `e.1 0 ≠ e.2 0`; for a vertical edge the formula
totalizes by division-by-zero and returns `e.1 1` at every `x`. -/
noncomputable def edgeY (e : plane × plane) (x : ℝ) : ℝ :=
  Cslib.Algorithms.Lean.Geometry.lineY (e.1 0, e.1 1) (e.2 0, e.2 1) x

/-- `edgeY` unfolds to the two-point interpolation formula. -/
theorem edgeY_eq (e : plane × plane) (x : ℝ) :
    edgeY e x = e.1 1 + (x - e.1 0) * (e.2 1 - e.1 1) / (e.2 0 - e.1 0) := rfl

private theorem lineY_swap {p q : ℝ × ℝ} (h : p.1 ≠ q.1) (x : ℝ) :
    Cslib.Algorithms.Lean.Geometry.lineY q p x
      = Cslib.Algorithms.Lean.Geometry.lineY p q x := by
  have h1 : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h2 : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr h
  unfold Cslib.Algorithms.Lean.Geometry.lineY
  field_simp
  ring

private theorem segment_mem_coord {a b p : plane} :
    p ∈ segment ℝ a b ↔
      (p 0, p 1) ∈ segment ℝ (a 0, a 1) (b 0, b 1) := by
  have hprod : ∀ θ : ℝ, ((1 - θ) • (a 0, a 1) + θ • (b 0, b 1) : ℝ × ℝ)
      = ((1 - θ) * a 0 + θ * b 0, (1 - θ) * a 1 + θ * b 1) := by
    intro θ
    simp [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hplane0 : ∀ θ : ℝ, ((1 - θ) • a + θ • b) 0
      = (1 - θ) * a 0 + θ * b 0 := by
    intro θ
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hplane1 : ∀ θ : ℝ, ((1 - θ) • a + θ • b) 1
      = (1 - θ) * a 1 + θ * b 1 := by
    intro θ
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [segment_eq_image, segment_eq_image]
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨θ, hθ, heq⟩
    refine ⟨θ, hθ, ?_⟩
    rw [hprod θ, Prod.mk.injEq]
    have hc0 := congrArg (fun q : plane => q 0) heq
    have hc1 := congrArg (fun q : plane => q 1) heq
    rw [hplane0 θ] at hc0
    rw [hplane1 θ] at hc1
    exact ⟨hc0, hc1⟩
  · rintro ⟨θ, hθ, heq⟩
    refine ⟨θ, hθ, ?_⟩
    have hpair : (1 - θ) * a 0 + θ * b 0 = p 0
        ∧ (1 - θ) * a 1 + θ * b 1 = p 1 := by
      rw [hprod θ, Prod.mk.injEq] at heq
      exact heq
    ext i
    fin_cases i
    · change ((1 - θ) • a + θ • b) 0 = p 0
      rw [hplane0 θ]
      exact hpair.1
    · change ((1 - θ) • a + θ • b) 1 = p 1
      rw [hplane1 θ]
      exact hpair.2

/-- A point lies on a non-vertical segment iff its line equation holds and its
x-coordinate lies between the endpoints. -/
theorem mem_segment_iff_edgeY {e : plane × plane}
    (hne : e.1 0 ≠ e.2 0) {p : plane} :
    p ∈ segment ℝ e.1 e.2 ↔
      p 1 = edgeY e (p 0) ∧
        (e.1 0 ≤ p 0 ∧ p 0 ≤ e.2 0 ∨
          e.2 0 ≤ p 0 ∧ p 0 ≤ e.1 0) := by
  rw [segment_mem_coord]
  by_cases hlt : e.1 0 < e.2 0
  · rw [Cslib.Algorithms.Lean.Geometry.mem_segment_iff_lineY hlt]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, Or.inl ⟨h1, h2⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ⟨h2, h3, h1⟩
      · exact ((not_le_of_gt hlt (le_trans h2 h3)).elim)
  · have hlt' : e.2 0 < e.1 0 :=
      lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
    rw [segment_symm,
      Cslib.Algorithms.Lean.Geometry.mem_segment_iff_lineY hlt']
    have hswap : Cslib.Algorithms.Lean.Geometry.lineY (e.2 0, e.2 1)
          (e.1 0, e.1 1) (p 0)
        = Cslib.Algorithms.Lean.Geometry.lineY (e.1 0, e.1 1)
          (e.2 0, e.2 1) (p 0) :=
      lineY_swap hne _
    rw [hswap]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h3, Or.inr ⟨h1, h2⟩⟩
    · rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
      · exact ((not_le_of_gt hlt' (le_trans h2 h3)).elim)
      · exact ⟨h2, h3, h1⟩

/-- A point lies on the boundary iff it lies in the closed segment of a
listed outer or hole edge. -/
theorem mem_boundary_iff_exists_edge {W : Workspace} {p : plane} :
    p ∈ boundary W ↔ ∃ e ∈ edges W, p ∈ segment ℝ e.1 e.2 :=
  Iff.rfl

private theorem segment_vertical_coord {e : plane × plane} {p : plane}
    (hvert : e.1 0 = e.2 0) (hmem : p ∈ segment ℝ e.1 e.2) :
    p 0 = e.1 0 := by
  rw [segment_eq_image] at hmem
  simp only [mem_image, mem_Icc] at hmem
  obtain ⟨θ, _, hθ⟩ := hmem
  have h0 : p 0 = (1 - θ) * e.1 0 + θ * e.2 0 := by
    have h := congrArg (fun q : plane => q 0) hθ
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
  rw [← hvert] at h0
  linear_combination h0

/-- Frontier points of a slice lie on non-vertical edges at `x`, when no edge
lies on the line at `x`. -/
theorem frontier_slice_subset (W : Workspace) (x : ℝ)
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) :
    frontier (slice W x) ⊆
      {y | ∃ e ∈ edges W,
        y = edgeY e x ∧
          (e.1 0 ≤ x ∧ x ≤ e.2 0 ∨ e.2 0 ≤ x ∧ x ≤ e.1 0)} := by
  intro y hy
  have hcont : Continuous fun y : ℝ => (!₂[x, y] : plane) :=
    continuous_slice_line x
  have hfront : (!₂[x, y] : plane) ∈ frontier W.freeSpace :=
    hcont.frontier_preimage_subset W.freeSpace hy
  have hbound := frontier_freeSpace_subset W hfront
  rw [mem_boundary_iff_exists_edge] at hbound
  obtain ⟨e, he_mem, hseg⟩ := hbound
  have hp0 : (!₂[x, y] : plane) 0 = x := rfl
  have hp1 : (!₂[x, y] : plane) 1 = y := rfl
  have hne : e.1 0 ≠ e.2 0 := by
    intro hcontra
    have hpvert := segment_vertical_coord hcontra hseg
    rw [hp0] at hpvert
    have hx_e := hx e he_mem
    rcases hx_e with h | h
    · exact h hpvert.symm
    · exact h (hcontra ▸ hpvert.symm)
  have hchar := (mem_segment_iff_edgeY hne).mp hseg
  rw [hp0, hp1] at hchar
  obtain ⟨hy_eq, hbounds⟩ := hchar
  exact ⟨e, he_mem, hy_eq, hbounds⟩

/-- When no workspace edge lies on the vertical line at `x`, the frontier of
the slice at `x` is covered by a finset of cardinality at most
`W.vertexCount` (the proof covers it by the edge heights at `x`). -/
theorem exists_finset_frontier_slice (W : Workspace) (x : ℝ)
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) :
    ∃ s : Finset ℝ,
      frontier (slice W x) ⊆ s ∧ s.card ≤ W.vertexCount := by
  classical
  refine ⟨((edges W).map (fun e => edgeY e x)).toFinset, ?_, ?_⟩
  · intro y hy
    have hsub := frontier_slice_subset W x hx hy
    obtain ⟨e, he_mem, hy_eq, _⟩ := hsub
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨e, he_mem, hy_eq.symm⟩)
  · calc ((edges W).map (fun e => edgeY e x)).toFinset.card
        ≤ ((edges W).map (fun e => edgeY e x)).length :=
          List.toFinset_card_le _
      _ = (edges W).length := List.length_map _
      _ = W.vertexCount := length_edges W

/-- Slice frontiers are finite away from edges on the line. -/
theorem finite_frontier_slice (W : Workspace) (x : ℝ)
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) :
    (frontier (slice W x)).Finite := by
  obtain ⟨s, hsub, _⟩ := exists_finset_frontier_slice W x hx
  exact s.finite_toSet.subset hsub

/-- Edges whose open x-range contains `x`. -/
noncomputable def crossingEdges (W : Workspace) (x : ℝ) :
    List (plane × plane) :=
  open Classical in (edges W).filter fun e =>
    decide ((e.1 0 < x ∧ x < e.2 0) ∨ (e.2 0 < x ∧ x < e.1 0))

/-- Membership in `crossingEdges` unfolds to the open-range condition. -/
theorem mem_crossingEdges {W : Workspace} {x : ℝ} {e : plane × plane} :
    e ∈ crossingEdges W x ↔
      e ∈ edges W ∧
        (e.1 0 < x ∧ x < e.2 0 ∨ e.2 0 < x ∧ x < e.1 0) := by
  simp only [crossingEdges, List.mem_filter, decide_eq_true_eq]

/-- The height of a non-vertical edge at the abscissa of one of its
endpoints is that endpoint's height. -/
private theorem edgeY_eq_snd_of_endpoint {e : plane × plane} {v : plane}
    (hnv : e.1 0 ≠ e.2 0) (hend : e.1 = v ∨ e.2 = v) :
    edgeY e (v 0) = v 1 := by
  rcases hend with h | h
  · have h1 : edgeY e (e.1 0) = e.1 1 :=
      Cslib.Algorithms.Lean.Geometry.lineY_left _ _
    rw [h] at h1
    exact h1
  · have hseg : e.2 ∈ segment ℝ e.1 e.2 := right_mem_segment ℝ _ _
    have hchar := (mem_segment_iff_edgeY hnv).mp hseg
    rw [h] at hchar
    exact hchar.1.symm

/-- A closed straddle with no endpoint on the line at `a` is a strict
straddle. -/
private theorem straddle_of_closed_range {e : plane × plane} {a : ℝ}
    (h : e.1 0 ≤ a ∧ a ≤ e.2 0 ∨ e.2 0 ≤ a ∧ a ≤ e.1 0)
    (hne1 : e.1 0 ≠ a) (hne2 : e.2 0 ≠ a) :
    e.1 0 < a ∧ a < e.2 0 ∨ e.2 0 < a ∧ a < e.1 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨lt_of_le_of_ne h1 hne1,
      lt_of_le_of_ne h2 (fun hh => hne2 hh.symm)⟩
  · exact Or.inr ⟨lt_of_le_of_ne h1 hne2,
      lt_of_le_of_ne h2 (fun hh => hne1 hh.symm)⟩

/-- In general position, a workspace edge with an endpoint on the vertical line
through a workspace vertex passes through that vertex there. -/
private theorem edgeY_eq_snd_of_gp {W : Workspace} (hGP : W.GeneralPosition)
    {e : plane × plane} (he : e ∈ edges W) {v : plane} (hv : v ∈ W.allVertices) {c : ℝ}
    (hvc : v 0 = c) (hend : e.1 0 = c ∨ e.2 0 = c) : edgeY e c = v 1 := by
  have hverts := mem_allVertices_of_mem_edges he
  subst hvc
  exact edgeY_eq_snd_of_endpoint (edge_x_ne_of_gp hGP he)
    (hend.imp (eq_of_x_eq_of_gp hGP hverts.1 hv) (eq_of_x_eq_of_gp hGP hverts.2 hv))

/-- Frontier points of a slice lie on crossing edges at `x`, when no vertex
lies on the line at `x`. -/
theorem frontier_slice_subset_crossing (W : Workspace) (x : ℝ)
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x) :
    frontier (slice W x) ⊆
      (fun e => edgeY e x) '' {e | e ∈ crossingEdges W x} := by
  have hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x :=
    fun e he => Or.inl (hv e.1 (mem_allVertices_of_mem_edges he).1)
  intro y hy
  obtain ⟨e, he_mem, hy_eq, hbounds⟩ := frontier_slice_subset W x hx hy
  have hcross : e ∈ crossingEdges W x := by
    rw [mem_crossingEdges]
    refine ⟨he_mem, ?_⟩
    have hmem := mem_allVertices_of_mem_edges he_mem
    exact straddle_of_closed_range hbounds (hv e.1 hmem.1) (hv e.2 hmem.2)
  exact ⟨e, hcross, hy_eq.symm⟩

/-- The affine map of the line through edge `e`. For a vertical edge there
is no such graph; the formula totalizes to the constant map `e.1 1`, as for
`edgeY`. -/
noncomputable def affineEdge (e : plane × plane) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := e.1 1 + (x - e.1 0) * ((e.2 1 - e.1 1) / (e.2 0 - e.1 0))
  linear := ((e.2 1 - e.1 1) / (e.2 0 - e.1 0)) • LinearMap.id
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    ring

/-- `affineEdge` agrees with `edgeY` at every `x`. -/
theorem affineEdge_apply (e : plane × plane) (x : ℝ) :
    affineEdge e x = edgeY e x := by
  change e.1 1 + (x - e.1 0) * ((e.2 1 - e.1 1) / (e.2 0 - e.1 0)) = edgeY e x
  rw [edgeY_eq]
  ring

private theorem continuous_affineEdge (e : plane × plane) :
    Continuous ⇑(affineEdge e) :=
  AffineMap.continuous_of_finiteDimensional _

private theorem continuous_edgeY (e : plane × plane) :
    Continuous fun x : ℝ => edgeY e x := by
  have hfun : (fun x : ℝ => edgeY e x) = ⇑(affineEdge e) :=
    funext fun x => (affineEdge_apply e x).symm
  rw [hfun]
  exact continuous_affineEdge e

/-- Trapezoid cell over `[a, b]` between the two edge lines. For a
non-vertical edge the boundary is its supporting line; for a vertical
edge it totalizes to the constant height of the first endpoint, as in
`affineEdge`. -/
noncomputable def slabTrap (a b : ℝ) (eBot eTop : plane × plane)
    (hab : a < b) (h1 : edgeY eBot a ≤ edgeY eTop a)
    (h2 : edgeY eBot b ≤ edgeY eTop b)
    (hnd : edgeY eBot a < edgeY eTop a ∨ edgeY eBot b < edgeY eTop b) :
    VTrap where
  x₁ := a
  x₂ := b
  bot := affineEdge eBot
  top := affineEdge eTop
  x₁_lt_x₂ := hab
  bot_le_top₁ := by simpa only [affineEdge_apply] using h1
  bot_le_top₂ := by simpa only [affineEdge_apply] using h2
  nondegenerate := by simpa only [affineEdge_apply] using hnd

/-- Membership in a slab cell unfolds to the edge-height bounds. -/
theorem mem_slabTrap_carrier {a b : ℝ} {eBot eTop : plane × plane}
    {hab : a < b} {h1 : edgeY eBot a ≤ edgeY eTop a}
    {h2 : edgeY eBot b ≤ edgeY eTop b}
    {hnd : edgeY eBot a < edgeY eTop a ∨ edgeY eBot b < edgeY eTop b}
    {p : plane} :
    p ∈ (slabTrap a b eBot eTop hab h1 h2 hnd).carrier ↔
      a < p 0 ∧ p 0 < b ∧ edgeY eBot (p 0) < p 1 ∧
        p 1 < edgeY eTop (p 0) := by
  simp only [slabTrap, VTrap.carrier, affineEdge_apply, Set.mem_ofPred_eq]

/-- A literal point between the two edge heights at an interior
abscissa lies in the slab strip carrier. -/
private theorem mem_slabTrap_carrier_mk {a b : ℝ}
    {e₁ e₂ : plane × plane}
    {hab : a < b} {h1 : edgeY e₁ a ≤ edgeY e₂ a}
    {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    {x y : ℝ} (hax : a < x) (hxb : x < b)
    (hlo : edgeY e₁ x < y) (hhi : y < edgeY e₂ x) :
    (!₂[x, y] : plane) ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier := by
  rw [mem_slabTrap_carrier]
  have hp0 : ((!₂[x, y] : plane)) 0 = x := rfl
  have hp1 : ((!₂[x, y] : plane)) 1 = y := rfl
  rw [hp0, hp1]
  exact ⟨hax, hxb, hlo, hhi⟩

private theorem edge_mem_outer_or_hole {W : Workspace} {e : plane × plane}
    (h : e ∈ edges W) :
    e ∈ cyclicEdges W.outer.vertices ∨
      ∃ H ∈ W.holes, e ∈ cyclicEdges H.vertices := by
  simp only [edges] at h
  rw [List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · rw [List.mem_flatten] at h
    obtain ⟨l, hl, hmem⟩ := h
    rw [List.mem_map] at hl
    obtain ⟨H, hH, heq⟩ := hl
    subst heq
    exact Or.inr ⟨H, hH, hmem⟩

private theorem exists_edgeOcc_of_mem {vs : List plane}
    {e : plane × plane} (h : e ∈ cyclicEdges vs) :
    ∃ i hi, edgeOcc vs i hi = e := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp h
  exact ⟨n.1, n.2, hn⟩

private theorem eq_of_mem_segment_samePoly {W : Workspace} {vs : List plane}
    (hsimple : PolySimple vs) {e₁ e₂ : plane × plane} {i₁ i₂ : ℕ}
    {hi₁ : i₁ < (cyclicEdges vs).length}
    {hi₂ : i₂ < (cyclicEdges vs).length}
    (he₁ : edgeOcc vs i₁ hi₁ = e₁) (he₂ : edgeOcc vs i₂ hi₂ = e₂)
    {p : plane} (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2)
    (hverts : e₁.1 ∈ W.allVertices ∧ e₁.2 ∈ W.allVertices)
    (hpv : p ∉ W.allVertices) : e₁ = e₂ := by
  by_cases hij : i₁ = i₂
  · subst hij
    rw [← he₁, ← he₂]
  · obtain ⟨-, -, -, hpair⟩ := hsimple
    have hconj := hpair i₁ i₂ hi₁ hi₂ hij
    rw [he₁, he₂] at hconj
    obtain ⟨hadj, hnadj⟩ := hconj
    have hfalse_of_adj :
        (∃ q ∈ (({e₁.1, e₁.2} ∩ {e₂.1, e₂.2} : Set plane)),
          segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 = {q}) →
        False := by
      rintro ⟨q, hqmem, hinter⟩
      have hmem : p ∈ segment ℝ e₁.1 e₁.2 ∩ segment ℝ e₂.1 e₂.2 :=
        (Set.mem_inter_iff _ _ _).mpr ⟨hp₁, hp₂⟩
      rw [hinter] at hmem
      have hqeq : p = q := Set.mem_singleton_iff.mp hmem
      have hq12 : q = e₁.1 ∨ q = e₁.2 := by
        have h1 : q ∈ ({e₁.1, e₁.2} : Set plane) :=
          ((Set.mem_inter_iff _ _ _).mp hqmem).1
        simpa using h1
      rcases hq12 with rfl | rfl
      · subst hqeq
        exact hpv hverts.1
      · subst hqeq
        exact hpv hverts.2
    have hfalse_of_disj :
        Disjoint (segment ℝ e₁.1 e₁.2) (segment ℝ e₂.1 e₂.2) →
        False :=
      fun hdisj => (Set.disjoint_left.mp hdisj) hp₁ hp₂
    have hnH := fun h => hfalse_of_adj (hadj h)
    exact (hfalse_of_disj (hnadj hnH)).elim

private theorem outer_hole_segment_false {W : Workspace} {H : Poly}
    (hH : H ∈ W.holes) {e₁ e₂ : plane × plane}
    (hc₁ : e₁ ∈ cyclicEdges W.outer.vertices)
    (hc₂ : e₂ ∈ cyclicEdges H.vertices) {p : plane}
    (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2) : False := by
  have hfront₁ : p ∈ frontier W.outer.region := by
    rw [W.outer.boundary_eq]
    exact ⟨e₁, hc₁, hp₁⟩
  have hfront₂ : p ∈ frontier H.region := by
    rw [H.boundary_eq]
    exact ⟨e₂, hc₂, hp₂⟩
  have hclos : p ∈ closure H.region := frontier_subset_closure hfront₂
  have hinter : p ∈ interior W.outer.region := W.hole_inside H hH hclos
  exact (Set.disjoint_left.mp disjoint_interior_frontier) hinter hfront₁

private theorem hole_eq_of_mem_boundarySet {W : Workspace} {H₁ H₂ : Poly}
    (hH₁ : H₁ ∈ W.holes) (hH₂ : H₂ ∈ W.holes) {p : plane}
    (hp₁ : p ∈ boundarySet H₁.vertices) (hp₂ : p ∈ boundarySet H₂.vertices) :
    H₁ = H₂ := by
  rw [← H₁.boundary_eq] at hp₁
  rw [← H₂.boundary_eq] at hp₂
  by_contra hne
  exact Set.disjoint_left.mp (W.holes_disjoint.forall hH₁ hH₂ hne)
    (frontier_subset_closure hp₁) (frontier_subset_closure hp₂)

private theorem eq_of_mem_segment_holes {W : Workspace} {H₁ H₂ : Poly}
    (hH₁ : H₁ ∈ W.holes) (hH₂ : H₂ ∈ W.holes) {e₁ e₂ : plane × plane}
    (hc₁ : e₁ ∈ cyclicEdges H₁.vertices) (hc₂ : e₂ ∈ cyclicEdges H₂.vertices)
    {p : plane} (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2)
    (hverts : e₁.1 ∈ W.allVertices ∧ e₁.2 ∈ W.allVertices)
    (hpv : p ∉ W.allVertices) : e₁ = e₂ := by
  have heq := hole_eq_of_mem_boundarySet hH₁ hH₂ (p := p) ⟨e₁, hc₁, hp₁⟩ ⟨e₂, hc₂, hp₂⟩
  subst H₂
  obtain ⟨i₁, hi₁, he₁⟩ := exists_edgeOcc_of_mem hc₁
  obtain ⟨i₂, hi₂, he₂⟩ := exists_edgeOcc_of_mem hc₂
  exact eq_of_mem_segment_samePoly H₁.simple he₁ he₂ hp₁ hp₂ hverts hpv

/-- Two workspace edges whose closed segments meet outside the vertex set
coincide. -/
theorem eq_of_mem_segment_of_notMem_allVertices {W : Workspace}
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ edges W) (h₂ : e₂ ∈ edges W)
    {p : plane} (hp₁ : p ∈ segment ℝ e₁.1 e₁.2)
    (hp₂ : p ∈ segment ℝ e₂.1 e₂.2) (hpv : p ∉ W.allVertices) : e₁ = e₂ := by
  have hverts := mem_allVertices_of_mem_edges h₁
  rcases edge_mem_outer_or_hole h₁ with hc₁ | ⟨H₁, hH₁, hc₁⟩
  · rcases edge_mem_outer_or_hole h₂ with hc₂ | ⟨H₂, hH₂, hc₂⟩
    · obtain ⟨i₁, hi₁, he₁⟩ := exists_edgeOcc_of_mem hc₁
      obtain ⟨i₂, hi₂, he₂⟩ := exists_edgeOcc_of_mem hc₂
      exact eq_of_mem_segment_samePoly W.outer.simple he₁ he₂ hp₁ hp₂
        hverts hpv
    · exact (outer_hole_segment_false hH₂ hc₁ hc₂ hp₁ hp₂).elim
  · rcases edge_mem_outer_or_hole h₂ with hc₂ | ⟨H₂, hH₂, hc₂⟩
    · exact (outer_hole_segment_false hH₁ hc₂ hc₁ hp₂ hp₁).elim
    · exact eq_of_mem_segment_holes hH₁ hH₂ hc₁ hc₂ hp₁ hp₂ hverts hpv

private theorem mem_segment_of_straddle {e : plane × plane} {x : ℝ}
    (h : e.1 0 < x ∧ x < e.2 0 ∨ e.2 0 < x ∧ x < e.1 0)
    {p : plane} (hx : p 0 = x) (hy : p 1 = edgeY e x) : p ∈ segment ℝ e.1 e.2 := by
  have hne : e.1 0 ≠ e.2 0 := by
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact (hl.trans hr).ne
    · exact (hl.trans hr).ne'
  rw [mem_segment_iff_edgeY hne, hx]
  refine ⟨hy, ?_⟩
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact Or.inl ⟨hl.le, hr.le⟩
  · exact Or.inr ⟨hl.le, hr.le⟩

/-- Distinct edges crossing `x` have distinct `edgeY` heights at `x`, when
no workspace vertex has abscissa `x`. -/
theorem edgeY_ne_of_mem_crossingEdges {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x) {e₁ e₂ : plane × plane}
    (h₁ : e₁ ∈ crossingEdges W x) (h₂ : e₂ ∈ crossingEdges W x)
    (h₁₂ : e₁ ≠ e₂) : edgeY e₁ x ≠ edgeY e₂ x := by
  rw [mem_crossingEdges] at h₁ h₂
  obtain ⟨he₁, ho₁⟩ := h₁
  obtain ⟨he₂, ho₂⟩ := h₂
  intro hcontra
  have hp₁ : (!₂[x, edgeY e₁ x] : plane) ∈ segment ℝ e₁.1 e₁.2 :=
    mem_segment_of_straddle ho₁ rfl rfl
  have hp₂ : (!₂[x, edgeY e₁ x] : plane) ∈ segment ℝ e₂.1 e₂.2 :=
    mem_segment_of_straddle ho₂ rfl hcontra
  have hpv : (!₂[x, edgeY e₁ x] : plane) ∉ W.allVertices := by
    intro hmem
    exact hv _ hmem rfl
  exact h₁₂ (eq_of_mem_segment_of_notMem_allVertices he₁ he₂ hp₁ hp₂ hpv)

/-- Critical abscissas of a workspace: the sorted distinct vertex
x-coordinates. -/
noncomputable def critX (W : Workspace) : List ℝ :=
  open Classical in
    (W.allVertices.map fun v => v 0).dedup.insertionSort (· ≤ ·)

/-- Membership in `critX` unfolds to vertex abscissas. -/
theorem mem_critX {W : Workspace} {x : ℝ} :
    x ∈ critX W ↔ ∃ v ∈ W.allVertices, v 0 = x := by
  simp only [critX, List.mem_insertionSort, List.mem_dedup, List.mem_map]

/-- Critical abscissas are pairwise nondecreasing. -/
theorem sorted_critX (W : Workspace) : List.Pairwise (· ≤ ·) (critX W) := by
  unfold critX
  exact List.pairwise_insertionSort _ _

/-- Critical abscissas have no duplicates. -/
theorem nodup_critX (W : Workspace) : (critX W).Nodup := by
  unfold critX
  rw [List.Perm.nodup_iff (List.perm_insertionSort _ _)]
  exact List.nodup_dedup _

private theorem slab_lt_iff {a b : ℝ} {c : ℝ} {x₁ x₂ : ℝ}
    (ha₁ : a < x₁) (hx₁b : x₁ < b) (ha₂ : a < x₂) (hx₂b : x₂ < b)
    (hc : c ≤ a ∨ b ≤ c) :
    (c < x₁ ↔ c < x₂) ∧ (x₁ < c ↔ x₂ < c) := by
  rcases hc with hc | hc
  · constructor
    · exact iff_of_true (lt_of_le_of_lt hc ha₁) (lt_of_le_of_lt hc ha₂)
    · exact iff_of_false (not_lt_of_ge (le_trans hc (le_of_lt ha₁)))
        (not_lt_of_ge (le_trans hc (le_of_lt ha₂)))
  · constructor
    · exact iff_of_false (not_lt_of_ge (le_trans (le_of_lt hx₁b) hc))
        (not_lt_of_ge (le_trans (le_of_lt hx₂b) hc))
    · exact iff_of_true (lt_of_lt_of_le hx₁b hc) (lt_of_lt_of_le hx₂b hc)

/-- No vertex abscissa lies strictly inside a slab. -/
theorem vertex_x_ne_of_slab {W : Workspace} {a b x : ℝ}
    (hax : a < x) (hxb : x < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {v : plane} (hv : v ∈ W.allVertices) : v 0 ≠ x := by
  intro h
  have hsl := hslab v hv
  rw [h] at hsl
  rcases hsl with hsl | hsl <;> linarith

/-- Crossing edges are constant across a slab. -/
theorem crossingEdges_eq_of_slab {W : Workspace} {a b x₁ x₂ : ℝ}
    (ha₁ : a < x₁) (hx₁b : x₁ < b) (ha₂ : a < x₂) (hx₂b : x₂ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) :
    crossingEdges W x₁ = crossingEdges W x₂ := by
  simp only [crossingEdges]
  apply List.filter_congr
  intro e he
  have hverts := mem_allVertices_of_mem_edges he
  have hiff1 := slab_lt_iff ha₁ hx₁b ha₂ hx₂b (hslab e.1 hverts.1)
  have hiff2 := slab_lt_iff ha₁ hx₁b ha₂ hx₂b (hslab e.2 hverts.2)
  have hiff : ((e.1 0 < x₁ ∧ x₁ < e.2 0) ∨ (e.2 0 < x₁ ∧ x₁ < e.1 0)) ↔
      ((e.1 0 < x₂ ∧ x₂ < e.2 0) ∨ (e.2 0 < x₂ ∧ x₂ < e.1 0)) := by
    rw [hiff1.1, hiff2.2, hiff2.1, hiff1.2]
  by_cases h : ((e.1 0 < x₁ ∧ x₁ < e.2 0) ∨ (e.2 0 < x₁ ∧ x₁ < e.1 0))
  · simp only [decide_eq_true h, decide_eq_true (hiff.mp h)]
  · simp only [decide_eq_false h, decide_eq_false (fun hh => h (hiff.mpr hh))]

/-- If no vertex abscissa lies strictly between `a` and `b`, a workspace edge strictly
straddling a point of `[a, b]` crosses at every point of `(a, b)`. -/
private theorem mem_crossingEdges_of_straddle_of_slab {W : Workspace} {a b c x : ℝ}
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) (hc : c ∈ Icc a b) (hx : x ∈ Ioo a b)
    {e : plane × plane} (he : e ∈ edges W)
    (hstr : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) : e ∈ crossingEdges W x := by
  have hverts := mem_allVertices_of_mem_edges he
  have h1 := hslab e.1 hverts.1
  have h2 := hslab e.2 hverts.2
  obtain ⟨hac, hcb⟩ := hc
  obtain ⟨hax, hxb⟩ := hx
  exact mem_crossingEdges.mpr ⟨he, by grind⟩

/-- If no vertex abscissa lies strictly between `a` and `b`, an edge crossing at a point
of `(a, b)` has a closed x-range containing `[a, b]`. -/
private theorem closed_range_of_mem_crossingEdges_of_slab {W : Workspace} {a b c x : ℝ}
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) (hc : c ∈ Icc a b) (hx : x ∈ Ioo a b)
    {e : plane × plane} (he : e ∈ crossingEdges W x) :
    e.1 0 ≤ c ∧ c ≤ e.2 0 ∨ e.2 0 ≤ c ∧ c ≤ e.1 0 := by
  obtain ⟨he, hstr⟩ := mem_crossingEdges.mp he
  have hverts := mem_allVertices_of_mem_edges he
  have h1 := hslab e.1 hverts.1
  have h2 := hslab e.2 hverts.2
  obtain ⟨hac, hcb⟩ := hc
  obtain ⟨hax, hxb⟩ := hx
  grind

/-- Edge order is constant across a slab. -/
theorem edgeY_lt_of_slab {W : Workspace} {a b x₁ x₂ : ℝ}
    (ha₁ : a < x₁) (hx₁b : x₁ < b) (ha₂ : a < x₂) (hx₂b : x₂ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₁)
    (h₂ : e₂ ∈ crossingEdges W x₁) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₁ < edgeY e₂ x₁) : edgeY e₁ x₂ < edgeY e₂ x₂ := by
  have hcont : Continuous fun t : ℝ => edgeY e₂ t - edgeY e₁ t :=
    (continuous_edgeY e₂).sub (continuous_edgeY e₁)
  have hne : ∀ t : ℝ, a < t → t < b → edgeY e₁ t ≠ edgeY e₂ t := by
    intro t hat htb
    have heq : crossingEdges W x₁ = crossingEdges W t :=
      crossingEdges_eq_of_slab ha₁ hx₁b hat htb hslab
    have h₁t : e₁ ∈ crossingEdges W t := by
      rw [← heq]
      exact h₁
    have h₂t : e₂ ∈ crossingEdges W t := by
      rw [← heq]
      exact h₂
    have hv : ∀ v ∈ W.allVertices, v 0 ≠ t :=
      fun v hvmem => vertex_x_ne_of_slab hat htb hslab hvmem
    exact edgeY_ne_of_mem_crossingEdges hv h₁t h₂t h₁₂
  have hpos : 0 < edgeY e₂ x₁ - edgeY e₁ x₁ := sub_pos.mpr hlt
  by_contra hcon
  have hle : edgeY e₂ x₂ ≤ edgeY e₁ x₂ := le_of_not_gt hcon
  have hnonpos : edgeY e₂ x₂ - edgeY e₁ x₂ ≤ 0 := sub_nonpos.mpr hle
  have hne₂ : edgeY e₂ x₂ - edgeY e₁ x₂ ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (hne x₂ ha₂ hx₂b))
  have hneg : edgeY e₂ x₂ - edgeY e₁ x₂ < 0 :=
    lt_of_le_of_ne hnonpos hne₂
  have hmem0 : (0 : ℝ) ∈ Set.Icc (edgeY e₂ x₂ - edgeY e₁ x₂)
      (edgeY e₂ x₁ - edgeY e₁ x₁) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  rcases le_total x₁ x₂ with hle | hle
  · obtain ⟨t, htIcc, hteq⟩ :=
      intermediate_value_Icc' hle hcont.continuousOn hmem0
    have hat : a < t := lt_of_lt_of_le ha₁ htIcc.1
    have htb : t < b := lt_of_le_of_lt htIcc.2 hx₂b
    exact hne t hat htb (sub_eq_zero.mp hteq).symm
  · obtain ⟨t, htIcc, hteq⟩ :=
      intermediate_value_Icc hle hcont.continuousOn hmem0
    have hat : a < t := lt_of_lt_of_le ha₂ htIcc.1
    have htb : t < b := lt_of_le_of_lt htIcc.2 hx₁b
    exact hne t hat htb (sub_eq_zero.mp hteq).symm

/-- If no vertex abscissa lies strictly between `a` and `b`, the strict order of two
distinct edges crossing at `x₀` in `(a, b)` persists weakly on `[a, b]`. -/
private theorem edgeY_le_of_mem_Icc_of_slab {W : Workspace} {a b x₀ t : ℝ}
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) (hx₀ : x₀ ∈ Ioo a b)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (h₁₂ : e₁ ≠ e₂) (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) (ht : t ∈ Icc a b) :
    edgeY e₁ t ≤ edgeY e₂ t := by
  rw [← closure_Ioo (hx₀.1.trans hx₀.2).ne] at ht
  exact le_on_closure
    (fun s (hs : s ∈ Ioo a b) =>
      (edgeY_lt_of_slab hx₀.1 hx₀.2 hs.1 hs.2 hslab h₁ h₂ h₁₂ hlt).le)
    (continuous_edgeY e₁).continuousOn (continuous_edgeY e₂).continuousOn ht

/-- If no vertex abscissa lies strictly between `a` and `b`, a strict order somewhere on
`[a, b]` of two edges crossing at `x₀` in `(a, b)` holds at `x₀`. -/
private theorem edgeY_lt_of_lt_on_Icc_of_slab {W : Workspace} {a b x₀ t : ℝ}
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) (hx₀ : x₀ ∈ Ioo a b)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (ht : t ∈ Icc a b) (hlt : edgeY e₁ t < edgeY e₂ t) : edgeY e₁ x₀ < edgeY e₂ x₀ := by
  by_contra hcon
  have h₂₁ : e₂ ≠ e₁ := by
    rintro rfl
    exact hlt.false
  have hne := edgeY_ne_of_mem_crossingEdges
    (fun v hv => vertex_x_ne_of_slab hx₀.1 hx₀.2 hslab hv) h₂ h₁ h₂₁
  exact hlt.not_ge
    (edgeY_le_of_mem_Icc_of_slab hslab hx₀ h₂ h₁ h₂₁ ((not_lt.mp hcon).lt_of_ne hne) ht)

/-- Slices of bounded free space are bounded above. -/
theorem bddAbove_slice (W : Workspace) (x : ℝ) : BddAbove (slice W x) := by
  obtain ⟨R, hR⟩ := free_ycoord_bound W
  refine ⟨R, fun y hy => ?_⟩
  exact le_of_lt (hR _ (mem_slice.mp hy))

/-- Slices of bounded free space are bounded below. -/
theorem bddBelow_slice (W : Workspace) (x : ℝ) : BddBelow (slice W x) := by
  obtain ⟨R, hR⟩ := free_ycoord_lower W
  refine ⟨R, fun y hy => ?_⟩
  exact le_of_lt (hR _ (mem_slice.mp hy))

/-- Slice membership agrees at two heights that avoid the frontier and
have no frontier height strictly between them. -/
theorem mem_slice_iff_of_no_frontier_between {W : Workspace} {x y₁ y₂ : ℝ}
    (h₁ : y₁ ∉ frontier (slice W x)) (h₂ : y₂ ∉ frontier (slice W x))
    (hbetween : ∀ h ∈ frontier (slice W x),
      ¬ (y₁ < h ∧ h < y₂) ∧ ¬ (y₂ < h ∧ h < y₁)) :
    (y₁ ∈ slice W x ↔ y₂ ∈ slice W x) := by
  suffices hsymm : ∀ {a b : ℝ}, a ∉ frontier (slice W x) →
      b ∉ frontier (slice W x) →
      (∀ h ∈ frontier (slice W x), ¬ (a < h ∧ h < b) ∧ ¬ (b < h ∧ h < a)) →
      (a ∈ slice W x → b ∈ slice W x) from
    ⟨hsymm h₁ h₂ hbetween,
      hsymm h₂ h₁ (fun h hh => ⟨(hbetween h hh).2, (hbetween h hh).1⟩)⟩
  intro a b ha hb hbet hamem
  have hfront_of : ∀ t : ℝ, t ∈ closure (slice W x) → t ∉ slice W x →
      t ∈ frontier (slice W x) := by
    intro t hcl hns
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hcl, subset_closure hns⟩
  have hnone : ∀ t ∈ uIcc a b, t ∈ frontier (slice W x) → False := by
    intro t ht hft
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases eq_or_lt_of_le h1 with rfl | hlt1
      · exact ha hft
      · rcases eq_or_lt_of_le h2 with rfl | hlt2
        · exact hb hft
        · exact ((hbet t hft).1 ⟨hlt1, hlt2⟩).elim
    · rcases eq_or_lt_of_le h1 with rfl | hlt1
      · exact hb hft
      · rcases eq_or_lt_of_le h2 with rfl | hlt2
        · exact ha hft
        · exact ((hbet t hft).2 ⟨hlt1, hlt2⟩).elim
  have hcover : uIcc a b ⊆ slice W x ∪ (closure (slice W x))ᶜ := by
    intro t ht
    by_cases hts : t ∈ slice W x
    · exact Or.inl hts
    · exact Or.inr (fun hcl => hnone t ht (hfront_of t hcl hts))
  have hinter : slice W x ∩ (closure (slice W x))ᶜ ⊆ ∅ := by
    intro t ht
    exact ((ht.2 : t ∉ closure (slice W x)) (subset_closure ht.1)).elim
  have hs : IsPreconnected (uIcc a b) := isPreconnected_uIcc
  have hnu : (uIcc a b ∩ slice W x).Nonempty := ⟨a, left_mem_uIcc, hamem⟩
  by_contra hbmem
  have hbcl : b ∈ (closure (slice W x))ᶜ := fun hcl => hb (hfront_of b hcl hbmem)
  have hnv : (uIcc a b ∩ (closure (slice W x))ᶜ).Nonempty :=
    ⟨b, right_mem_uIcc, hbcl⟩
  obtain ⟨t, -, ht⟩ := hs (slice W x) (closure (slice W x))ᶜ
    (isOpen_slice W x) isClosed_closure.isOpen_compl hcover hnu hnv
  exact Set.notMem_empty t (hinter ht)

/-- Every slice height has a frontier height strictly below it. -/
theorem exists_frontier_lt_of_mem_slice {W : Workspace} {x y : ℝ}
    (hy : y ∈ slice W x) : ∃ h ∈ frontier (slice W x), h < y := by
  have hsub : slice W x ⊆ Ioi (sInf (slice W x)) := by
    rw [← interior_Ici]
    exact interior_maximal (fun t ht => csInf_le (bddBelow_slice W x) ht) (isOpen_slice W x)
  refine ⟨sInf (slice W x), ?_, hsub hy⟩
  rw [(isOpen_slice W x).frontier_eq]
  exact ⟨csInf_mem_closure ⟨y, hy⟩ (bddBelow_slice W x), fun h => (hsub h).false⟩

/-- Every slice height has a frontier height strictly above it. -/
theorem exists_frontier_gt_of_mem_slice {W : Workspace} {x y : ℝ}
    (hy : y ∈ slice W x) : ∃ h ∈ frontier (slice W x), y < h := by
  have hsub : slice W x ⊆ Iio (sSup (slice W x)) := by
    rw [← interior_Iic]
    exact interior_maximal (fun t ht => le_csSup (bddAbove_slice W x) ht) (isOpen_slice W x)
  refine ⟨sSup (slice W x), ?_, hsub hy⟩
  rw [(isOpen_slice W x).frontier_eq]
  exact ⟨csSup_mem_closure ⟨y, hy⟩ (bddAbove_slice W x), fun h => (hsub h).false⟩

/-- When no vertex lies on the line at `x`, every slice height has a
greatest crossing-edge height below it and a least crossing-edge height
above it. -/
theorem exists_consecutive_crossing_around {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x) {y : ℝ} (hy : y ∈ slice W x) :
    ∃ e₁ ∈ crossingEdges W x, ∃ e₂ ∈ crossingEdges W x,
      edgeY e₁ x < y ∧ y < edgeY e₂ x ∧
      (∀ e ∈ crossingEdges W x, edgeY e x < y → edgeY e x ≤ edgeY e₁ x) ∧
      (∀ e ∈ crossingEdges W x, y < edgeY e x → edgeY e₂ x ≤ edgeY e x) := by
  obtain ⟨_, hlo, hlo_lt⟩ := exists_frontier_lt_of_mem_slice hy
  obtain ⟨_, hhi, hhi_gt⟩ := exists_frontier_gt_of_mem_slice hy
  obtain ⟨e₀, he₀, rfl⟩ := frontier_slice_subset_crossing W x hv hlo
  obtain ⟨e₃, he₃, rfl⟩ := frontier_slice_subset_crossing W x hv hhi
  have hfin : {e | e ∈ crossingEdges W x}.Finite := List.finite_toSet _
  obtain ⟨e₁, ⟨he₁, hlt₁⟩, hmax⟩ := Set.exists_max_image
    ({e | e ∈ crossingEdges W x} ∩ {e | edgeY e x < y}) (fun e => edgeY e x)
    (hfin.inter_of_left _) ⟨e₀, he₀, hlo_lt⟩
  obtain ⟨e₂, ⟨he₂, hlt₂⟩, hmin⟩ := Set.exists_min_image
    ({e | e ∈ crossingEdges W x} ∩ {e | y < edgeY e x}) (fun e => edgeY e x)
    (hfin.inter_of_left _) ⟨e₃, he₃, hhi_gt⟩
  exact ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, fun e he h => hmax e ⟨he, h⟩,
    fun e he h => hmin e ⟨he, h⟩⟩

/-- Edge order at the left slab endpoint follows the interior order at `x₀`,
when `x₀` lies strictly inside the slab, no vertex abscissa lies strictly
inside, both edges cross at `x₀`, the edges differ, and the first edge is
strictly below the second at `x₀`. -/
theorem edgeY_le_edgeY_left_of_slab {W : Workspace} {a b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀)
    (h₂ : e₂ ∈ crossingEdges W x₀) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) : edgeY e₁ a ≤ edgeY e₂ a :=
  edgeY_le_of_mem_Icc_of_slab hslab ⟨ha₀, hx₀b⟩ h₁ h₂ h₁₂ hlt
    (left_mem_Icc.mpr (ha₀.trans hx₀b).le)

/-- Edge order at the right slab endpoint follows the interior order at `x₀`,
when `x₀` lies strictly inside the slab, no vertex abscissa lies strictly
inside, both edges cross at `x₀`, the edges differ, and the first edge is
strictly below the second at `x₀`. -/
theorem edgeY_le_edgeY_right_of_slab {W : Workspace} {a b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀)
    (h₂ : e₂ ∈ crossingEdges W x₀) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) : edgeY e₁ b ≤ edgeY e₂ b :=
  edgeY_le_of_mem_Icc_of_slab hslab ⟨ha₀, hx₀b⟩ h₁ h₂ h₁₂ hlt
    (right_mem_Icc.mpr (ha₀.trans hx₀b).le)

/-- Weak order at two distinct abscissas with strict order at a third
forces strict order at one of the two: the height difference is
affine, so equality at both would make it identically zero. -/
private theorem edgeY_nondegenerate_of_between {e₁ e₂ : plane × plane}
    {a b x : ℝ} (hab : a ≠ b)
    (hle_a : edgeY e₁ a ≤ edgeY e₂ a) (hle_b : edgeY e₁ b ≤ edgeY e₂ b)
    (hlt : edgeY e₁ x < edgeY e₂ x) :
    edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b := by
  by_contra hcon
  have hcon1 : edgeY e₂ a ≤ edgeY e₁ a :=
    not_lt.mp (fun h => hcon (Or.inl h))
  have hcon2 : edgeY e₂ b ≤ edgeY e₁ b :=
    not_lt.mp (fun h => hcon (Or.inr h))
  have hea : edgeY e₁ a = edgeY e₂ a := le_antisymm hle_a hcon1
  have heb : edgeY e₁ b = edgeY e₂ b := le_antisymm hle_b hcon2
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have heqOn : Set.EqOn ⇑(affineEdge e₁) ⇑(affineEdge e₂) {a, b} := by
    intro t ht
    rcases ht with rfl | rfl
    · rw [affineEdge_apply, affineEdge_apply]
      exact hea
    · rw [affineEdge_apply, affineEdge_apply]
      exact heb
  have hxmem : x ∈ affineSpan ℝ ({a, b} : Set ℝ) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(x - a) / (b - a), ?_⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, smul_eq_mul, vsub_eq_sub]
    field_simp
    ring
  have hx := AffineMap.eqOn_affineSpan heqOn hxmem
  rw [affineEdge_apply, affineEdge_apply] at hx
  exact (ne_of_lt hlt) hx

/-- At least one slab-endpoint order is strict under the interior-order
hypotheses: `x₀` strictly inside the slab, no vertex abscissa strictly
inside, both edges crossing at `x₀`, distinct edges, and strict order
at `x₀`. -/
theorem edgeY_nondegenerate_of_slab {W : Workspace} {a b x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x₀)
    (h₂ : e₂ ∈ crossingEdges W x₀) (h₁₂ : e₁ ≠ e₂)
    (hlt : edgeY e₁ x₀ < edgeY e₂ x₀) :
    edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b := by
  have hle_a :=
    edgeY_le_edgeY_left_of_slab ha₀ hx₀b hslab h₁ h₂ h₁₂ hlt
  have hle_b :=
    edgeY_le_edgeY_right_of_slab ha₀ hx₀b hslab h₁ h₂ h₁₂ hlt
  exact edgeY_nondegenerate_of_between (ne_of_lt (lt_trans ha₀ hx₀b))
    hle_a hle_b hlt

/-- A trapezoid meeting free space stays in it if it avoids the workspace boundary. -/
private theorem carrier_subset_freeSpace_of_avoids_boundary {W : Workspace} {T : VTrap}
    (hmem : ∃ p ∈ T.carrier, p ∈ W.freeSpace)
    (havoid : ∀ q ∈ T.carrier, q ∉ boundary W) : T.carrier ⊆ W.freeSpace := by
  obtain ⟨p, hp, hfree⟩ := hmem
  apply T.convex_carrier.isPreconnected.subset_of_closure_inter_subset W.isOpen_freeSpace
    ⟨p, hp, hfree⟩
  rintro q ⟨hcl, hq⟩
  by_contra hn
  apply havoid q hq
  apply frontier_freeSpace_subset W
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hcl, subset_closure hn⟩

/-- In a vertex-free slab, no boundary point lies strictly between edges that
are consecutive at one sample. -/
private theorem notMem_boundary_between_of_slab {W : Workspace} {a b x : ℝ}
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) (hx : x ∈ Ioo a b)
    {e₁ e₂ : plane × plane} (h₁ : e₁ ∈ crossingEdges W x) (h₂ : e₂ ∈ crossingEdges W x)
    (hconsec : ∀ e ∈ crossingEdges W x, ¬ (edgeY e₁ x < edgeY e x ∧ edgeY e x < edgeY e₂ x))
    {q : plane} (hq : q 0 ∈ Ioo a b) (hy : q 1 ∈ Ioo (edgeY e₁ (q 0)) (edgeY e₂ (q 0))) :
    q ∉ boundary W := by
  intro hbound
  obtain ⟨e, he, hseg⟩ := mem_boundary_iff_exists_edge.mp hbound
  have hverts := mem_allVertices_of_mem_edges he
  have hne₁ := vertex_x_ne_of_slab hq.1 hq.2 hslab hverts.1
  have hne₂ := vertex_x_ne_of_slab hq.1 hq.2 hslab hverts.2
  have hne : e.1 0 ≠ e.2 0 := fun h => hne₁ (segment_vertical_coord h hseg).symm
  obtain ⟨hqy, hrange⟩ := (mem_segment_iff_edgeY hne).mp hseg
  have heq : e ∈ crossingEdges W (q 0) :=
    mem_crossingEdges.mpr ⟨he, straddle_of_closed_range hrange hne₁ hne₂⟩
  have hcross := crossingEdges_eq_of_slab hq.1 hq.2 hx.1 hx.2 hslab
  have h₁q : e₁ ∈ crossingEdges W (q 0) := hcross.symm ▸ h₁
  have h₂q : e₂ ∈ crossingEdges W (q 0) := hcross.symm ▸ h₂
  rw [hqy] at hy
  have h₁e : e₁ ≠ e := fun h => hy.1.ne (congrArg (fun f => edgeY f (q 0)) h)
  have he₂ : e ≠ e₂ := fun h => hy.2.ne (congrArg (fun f => edgeY f (q 0)) h)
  exact hconsec e (hcross ▸ heq)
    ⟨edgeY_lt_of_slab hq.1 hq.2 hx.1 hx.2 hslab h₁q heq h₁e hy.1,
      edgeY_lt_of_slab hq.1 hq.2 hx.1 hx.2 hslab heq h₂q he₂ hy.2⟩

/-- A slab strip between consecutive crossing edges that meets free space is
contained in free space, when `a < b`, no vertex abscissa lies strictly
inside, `x₀` lies strictly inside, both edges cross at `x₀`, and no crossing
edge lies strictly between them at `x₀`. -/
theorem slabTrap_carrier_subset_of_slab {W : Workspace} {a b : ℝ}
    (hab : a < b) (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} {x₀ : ℝ} (ha₀ : a < x₀) (hx₀b : x₀ < b)
    (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (hconsec : ∀ e ∈ crossingEdges W x₀,
      ¬ (edgeY e₁ x₀ < edgeY e x₀ ∧ edgeY e x₀ < edgeY e₂ x₀))
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    (hmem : ∃ p ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier,
      p ∈ W.freeSpace) :
    (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace := by
  apply carrier_subset_freeSpace_of_avoids_boundary hmem
  intro q hq
  obtain ⟨haq, hqb, hlo, hhi⟩ := mem_slabTrap_carrier.mp hq
  exact notMem_boundary_between_of_slab hslab ⟨ha₀, hx₀b⟩ h₁ h₂ hconsec (q := q)
    ⟨haq, hqb⟩ ⟨hlo, hhi⟩

/-- A free point `p` with no vertex on its vertical line lies strictly between two edges
crossing at `p 0`, with no crossing edge strictly between them there. -/
private theorem exists_consecutive_edges_of_mem_freeSpace {W : Workspace} {p : plane}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ p 0) (hp : p ∈ W.freeSpace) :
    ∃ e₁ ∈ crossingEdges W (p 0), ∃ e₂ ∈ crossingEdges W (p 0),
      edgeY e₁ (p 0) < p 1 ∧ p 1 < edgeY e₂ (p 0) ∧ ∀ e ∈ crossingEdges W (p 0),
        ¬ (edgeY e₁ (p 0) < edgeY e (p 0) ∧ edgeY e (p 0) < edgeY e₂ (p 0)) := by
  obtain ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hmax, hmin⟩ :=
    exists_consecutive_crossing_around hv (mem_slice_of_mem_freeSpace hp)
  refine ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, fun e he hbet => ?_⟩
  rcases lt_trichotomy (edgeY e (p 0)) (p 1) with hcmp | hcmp | hcmp
  · exact (hmax e he hcmp).not_gt hbet.1
  · obtain ⟨he, hstr⟩ := mem_crossingEdges.mp he
    exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
      (mem_boundary_iff_exists_edge.mpr
        ⟨e, he, mem_segment_of_straddle hstr rfl hcmp.symm⟩) hp
  · exact (hmin e he hcmp).not_gt hbet.2

/-- Every free-space point strictly inside a slab lies in a slab strip
between consecutive crossing edges that is contained in free space, when
`a < b`, no vertex abscissa lies strictly inside, and the point's abscissa
lies strictly inside. -/
theorem exists_slabTrap_mem_of_slab {W : Workspace} {a b : ℝ} (hab : a < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0) {p : plane}
    (ha : a < p 0) (hb : p 0 < b) (hp : p ∈ W.freeSpace) :
    ∃ e₁ ∈ crossingEdges W (p 0), ∃ e₂ ∈ crossingEdges W (p 0),
      ∃ (h1 : edgeY e₁ a ≤ edgeY e₂ a) (h2 : edgeY e₁ b ≤ edgeY e₂ b)
        (hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b),
        p ∈ (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ∧
        (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace := by
  obtain ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hconsec⟩ :=
    exists_consecutive_edges_of_mem_freeSpace
      (fun v hv => vertex_x_ne_of_slab ha hb hslab hv) hp
  have hlt := hlt₁.trans hlt₂
  have h₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact hlt.false
  have hmem_car : p ∈ (slabTrap a b e₁ e₂ hab
      (edgeY_le_edgeY_left_of_slab ha hb hslab he₁ he₂ h₁₂ hlt)
      (edgeY_le_edgeY_right_of_slab ha hb hslab he₁ he₂ h₁₂ hlt)
      (edgeY_nondegenerate_of_slab ha hb hslab he₁ he₂ h₁₂ hlt)).carrier :=
    mem_slabTrap_carrier.mpr ⟨ha, hb, hlt₁, hlt₂⟩
  exact ⟨e₁, he₁, e₂, he₂, _, _, _, hmem_car,
    slabTrap_carrier_subset_of_slab hab hslab ha hb he₁ he₂ hconsec ⟨p, hmem_car, hp⟩⟩

/-- Left-slab restriction of a merge slab hypothesis: with `c < b`,
vertex abscissas are at most `a` or at least `c`. -/
private theorem hslab_left_of_merge {W : Workspace} {a c b : ℝ}
    (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0) :
    ∀ v ∈ W.allVertices, v 0 ≤ a ∨ c ≤ v 0 := by
  intro v hv
  rcases hslab v hv with h | h | h
  · exact Or.inl h
  · exact Or.inr (le_of_eq h.symm)
  · exact Or.inr (le_trans (le_of_lt hcb) h)

/-- Right-slab restriction of a merge slab hypothesis: with `a < c`,
vertex abscissas are at most `c` or at least `b`. -/
private theorem hslab_right_of_merge {W : Workspace} {a c b : ℝ}
    (hac : a < c)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0) :
    ∀ v ∈ W.allVertices, v 0 ≤ c ∨ b ≤ v 0 := by
  intro v hv
  rcases hslab v hv with h | h | h
  · exact Or.inl (le_trans h (le_of_lt hac))
  · exact Or.inl (le_of_eq h)
  · exact Or.inr h

/-- No vertex abscissa equals a point strictly inside `(a, b)` and off
the critical line, under a merge slab hypothesis. -/
private theorem vertex_x_ne_of_merge {W : Workspace} {a c b x : ℝ}
    (hax : a < x) (hxb : x < b) (hxc : x ≠ c)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {v : plane} (hv : v ∈ W.allVertices) : v 0 ≠ x := by
  intro h
  rcases hslab v hv with hle | heq | hge
  · rw [h] at hle
    exact not_le_of_gt hax hle
  · exact hxc (heq.symm.trans h).symm
  · rw [h] at hge
    exact not_le_of_gt hxb hge

/-- An edge crossing at samples on both sides of `c` strictly straddles
`c`. -/
private theorem straddle_c_of_mem_crossingEdges_both {W : Workspace}
    {c x₀ x₁ : ℝ} (hx₀c : x₀ < c) (hc₁ : c < x₁)
    {e : plane × plane} (h₀ : e ∈ crossingEdges W x₀)
    (h₁ : e ∈ crossingEdges W x₁) :
    e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0 := by
  have h₀ := (mem_crossingEdges.mp h₀).2
  have h₁ := (mem_crossingEdges.mp h₁).2
  grind

private theorem eq_endpoint_of_mem_segment_samePoly {vs : List plane}
    (hsimple : PolySimple vs) {e' e : plane × plane} {i' i : ℕ}
    {hi' : i' < (cyclicEdges vs).length}
    {hi : i < (cyclicEdges vs).length}
    (he' : edgeOcc vs i' hi' = e') (heq : edgeOcc vs i hi = e)
    {v : plane} (hfirst : e'.1 = v)
    (hmem' : v ∈ segment ℝ e'.1 e'.2)
    (hmem : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  by_cases hij : i' = i
  · subst hij
    have hee : e' = e := by rw [← he', ← heq]
    have hv : v = e.1 := by rw [← hfirst, hee]
    exact Or.inl hv
  · obtain ⟨-, -, -, hpair⟩ := hsimple
    have hconj := hpair i' i hi' hi hij
    rw [he', heq] at hconj
    obtain ⟨hadj, hnadj⟩ := hconj
    have hAB : (∃ q ∈ (({e'.1, e'.2} ∩ {e.1, e.2} : Set plane)),
        segment ℝ e'.1 e'.2 ∩ segment ℝ e.1 e.2 = {q}) ∨
        Disjoint (segment ℝ e'.1 e'.2) (segment ℝ e.1 e.2) :=
      (Classical.em _).elim (fun h => Or.inl (hadj h))
        (fun h => Or.inr (hnadj h))
    rcases hAB with ⟨q, hqmem, hinter⟩ | hdisj
    · have hmemI : v ∈ segment ℝ e'.1 e'.2 ∩ segment ℝ e.1 e.2 :=
        (Set.mem_inter_iff _ _ _).mpr ⟨hmem', hmem⟩
      rw [hinter] at hmemI
      have hvq : v = q := Set.mem_singleton_iff.mp hmemI
      have hq2 : q ∈ ({e.1, e.2} : Set plane) :=
        ((Set.mem_inter_iff _ _ _).mp hqmem).2
      subst hvq
      simpa using hq2
    · exact ((Set.disjoint_left.mp hdisj) hmem' hmem).elim

private theorem endpoint_of_mem_segment_holes {W : Workspace}
    {H₁ H₂ : Poly} (hH₁ : H₁ ∈ W.holes) (hH₂ : H₂ ∈ W.holes)
    {e' e : plane × plane} (hc' : e' ∈ cyclicEdges H₁.vertices)
    (hc : e ∈ cyclicEdges H₂.vertices) {v : plane}
    (hfirst : e'.1 = v) (hmem' : v ∈ segment ℝ e'.1 e'.2)
    (hmem : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  have heq := hole_eq_of_mem_boundarySet hH₁ hH₂ (p := v) ⟨e', hc', hmem'⟩ ⟨e, hc, hmem⟩
  subst H₂
  obtain ⟨i', hi', he'⟩ := exists_edgeOcc_of_mem hc'
  obtain ⟨i, hi, he⟩ := exists_edgeOcc_of_mem hc
  exact eq_endpoint_of_mem_segment_samePoly H₁.simple he' he hfirst hmem' hmem

/-- A vertex lying on the closed segment of a workspace edge is an
endpoint of that edge. -/
private theorem vertex_mem_segment_eq_endpoint {W : Workspace}
    {e : plane × plane} (he : e ∈ edges W) {v : plane}
    (hv : v ∈ W.allVertices) (hmem : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  simp only [Workspace.allVertices] at hv
  rw [List.mem_append] at hv
  rcases hv with hvout | hvH
  · have hmap := map_fst_cyclicEdges W.outer.vertices
    have hvmem : v ∈ (cyclicEdges W.outer.vertices).map Prod.fst := by
      rw [hmap]
      exact hvout
    obtain ⟨e', he'mem, he'fst⟩ := List.mem_map.mp hvmem
    have hseg' : v ∈ segment ℝ e'.1 e'.2 := by
      rw [← he'fst]
      exact left_mem_segment ℝ _ _
    rcases edge_mem_outer_or_hole he with hcout | ⟨H₂, hH₂, hc₂⟩
    · obtain ⟨i', hi', he'⟩ := exists_edgeOcc_of_mem he'mem
      obtain ⟨i, hi, heq⟩ := exists_edgeOcc_of_mem hcout
      exact eq_endpoint_of_mem_segment_samePoly W.outer.simple he' heq
        he'fst hseg' hmem
    · exact (outer_hole_segment_false hH₂ he'mem hc₂ hseg' hmem).elim
  · rw [List.mem_flatten] at hvH
    obtain ⟨l, hl, hmemH⟩ := hvH
    rw [List.mem_map] at hl
    obtain ⟨H, hH, heqH⟩ := hl
    subst heqH
    have hmap := map_fst_cyclicEdges H.vertices
    have hvmem : v ∈ (cyclicEdges H.vertices).map Prod.fst := by
      rw [hmap]
      exact hmemH
    obtain ⟨e', he'mem, he'fst⟩ := List.mem_map.mp hvmem
    have hseg' : v ∈ segment ℝ e'.1 e'.2 := by
      rw [← he'fst]
      exact left_mem_segment ℝ _ _
    rcases edge_mem_outer_or_hole he with hcout | ⟨H₂, hH₂, hc₂⟩
    · exact (outer_hole_segment_false hH hcout he'mem hmem hseg').elim
    · exact endpoint_of_mem_segment_holes hH hH₂ he'mem hc₂ he'fst hseg'
        hmem

/-- A slab strip between two edges that merge across one critical
abscissa `c` is contained in free space, when the workspace is in
general position, `a < c < b`, every vertex abscissa is at most `a`,
exactly `c`, or at least `b`, the samples satisfy `a < x₀ < c < x₁ < b`,
both edges cross at both samples, no crossing edge lies strictly
between them at either sample, every vertex on the line at `c` lies
weakly outside the strip there, and the strip meets free space. -/
theorem slabTrap_carrier_subset_of_merge {W : Workspace}
    (hGP : W.GeneralPosition) {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} {x₀ x₁ : ℝ}
    (ha₀ : a < x₀) (hx₀c : x₀ < c) (hc₁ : c < x₁) (hx₁b : x₁ < b)
    (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (h₁' : e₁ ∈ crossingEdges W x₁) (h₂' : e₂ ∈ crossingEdges W x₁)
    (hconsec : ∀ e ∈ crossingEdges W x₀,
      ¬ (edgeY e₁ x₀ < edgeY e x₀ ∧ edgeY e x₀ < edgeY e₂ x₀))
    (hconsec' : ∀ e ∈ crossingEdges W x₁,
      ¬ (edgeY e₁ x₁ < edgeY e x₁ ∧ edgeY e x₁ < edgeY e₂ x₁))
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    (hmem : ∃ p ∈ (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier,
      p ∈ W.freeSpace) :
    (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier ⊆
      W.freeSpace := by
  have hleft := hslab_left_of_merge hcb hslab
  have hright := hslab_right_of_merge hac hslab
  have havoid : ∀ q ∈ (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier,
      q ∉ boundary W := by
    intro q hqcar
    obtain ⟨haq, hqb, hqlow, hqup⟩ := mem_slabTrap_carrier.mp hqcar
    by_cases hqc : q 0 = c
    · rw [hqc] at hqlow hqup
      intro hbound
      obtain ⟨e, he_mem, hseg⟩ := mem_boundary_iff_exists_edge.mp hbound
      have hverts := mem_allVertices_of_mem_edges he_mem
      obtain ⟨hq1, hrange⟩ :=
        (mem_segment_iff_edgeY (edge_x_ne_of_gp hGP he_mem)).mp hseg
      rw [hqc] at hq1 hrange
      rw [hq1] at hqlow hqup
      have hoff : ∀ v ∈ W.allVertices, v 0 = c → ¬ (e.1 0 = c ∨ e.2 0 = c) := by
        intro v hv hvc hend
        rw [edgeY_eq_snd_of_gp hGP he_mem hv hvc hend] at hqlow hqup
        exact (hcrit v hv hvc).elim hqlow.not_ge hqup.not_ge
      have hstrad := straddle_of_closed_range hrange
        (fun h => hoff e.1 hverts.1 h (Or.inl h)) (fun h => hoff e.2 hverts.2 h (Or.inr h))
      have hc : c ∈ Icc a c := right_mem_Icc.mpr hac.le
      have he₀ := mem_crossingEdges_of_straddle_of_slab hleft hc ⟨ha₀, hx₀c⟩ he_mem hstrad
      exact hconsec e he₀
        ⟨edgeY_lt_of_lt_on_Icc_of_slab hleft ⟨ha₀, hx₀c⟩ h₁ he₀ hc hqlow,
          edgeY_lt_of_lt_on_Icc_of_slab hleft ⟨ha₀, hx₀c⟩ he₀ h₂ hc hqup⟩
    · rcases lt_or_gt_of_ne hqc with hltc | hgtc
      · exact notMem_boundary_between_of_slab hleft ⟨ha₀, hx₀c⟩ h₁ h₂ hconsec (q := q)
          ⟨haq, hltc⟩ ⟨hqlow, hqup⟩
      · exact notMem_boundary_between_of_slab hright ⟨hc₁, hx₁b⟩ h₁' h₂' hconsec' (q := q)
          ⟨hgtc, hqb⟩ ⟨hqlow, hqup⟩
  exact carrier_subset_freeSpace_of_avoids_boundary hmem havoid

/-- A point on a wall shares its abscissa with a vertex in the closed wall. -/
private theorem exists_vertex_of_mem_wall_carrier {W : Workspace} {s : VSeg} {p : plane}
    (hs : s ∈ wallSet W) (hp : p ∈ s.carrier) :
    ∃ v ∈ W.allVertices, p 0 = v 0 ∧ s.y₁ ≤ v 1 ∧ v 1 ≤ s.y₂ := by
  obtain ⟨v, hv, hup | hdn⟩ := hs
  · refine ⟨v, hv, hp.1.trans hup.1, ?_⟩
    rw [← hup.2.1]
    exact ⟨le_rfl, s.y₁_lt_y₂.le⟩
  · refine ⟨v, hv, hp.1.trans hdn.1, ?_⟩
    rw [← hdn.2.1]
    exact ⟨s.y₁_lt_y₂.le, le_rfl⟩

/-- At a vertex abscissa a strictly straddling edge misses the vertex. -/
private theorem vertex_ne_edgeY_of_straddle {W : Workspace} {v : plane} {c : ℝ}
    (hv : v ∈ W.allVertices) (hvc : v 0 = c) {e : plane × plane} (he : e ∈ edges W)
    (h : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) : v 1 ≠ edgeY e c := by
  intro heq
  rcases vertex_mem_segment_eq_endpoint he hv (mem_segment_of_straddle h hvc heq) with hv₁ | hv₂
  · rw [hv₁] at hvc
    exact h.elim (fun hl => hl.1.ne hvc) (fun hr => hr.2.ne' hvc)
  · rw [hv₂] at hvc
    exact h.elim (fun hl => hl.2.ne' hvc) (fun hr => hr.1.ne hvc)

/-- Distinct workspace edges strictly straddling `c` have distinct heights at `c`. -/
private theorem edgeY_ne_of_straddle {W : Workspace} {c : ℝ} {f g : plane × plane}
    (hf : f ∈ edges W) (hg : g ∈ edges W) (hfg : f ≠ g)
    (hsf : f.1 0 < c ∧ c < f.2 0 ∨ f.2 0 < c ∧ c < f.1 0)
    (hsg : g.1 0 < c ∧ c < g.2 0 ∨ g.2 0 < c ∧ c < g.1 0) : edgeY f c ≠ edgeY g c := by
  intro heq
  exact hfg (eq_of_mem_segment_of_notMem_allVertices hf hg (p := !₂[c, edgeY f c])
    (mem_segment_of_straddle hsf rfl rfl) (mem_segment_of_straddle hsg rfl heq)
    fun hv => vertex_ne_edgeY_of_straddle hv rfl hf hsf rfl)

/-- A slab strip merging across one critical abscissa `c` is disjoint
from every vertex wall, when `a < c < b`, every vertex abscissa is at
most `a`, exactly `c`, or at least `b`, the samples satisfy `x₀ < c < x₁`,
both edges cross at both samples, and every vertex on the line at `c`
lies weakly outside the strip there. -/
theorem slabTrap_carrier_disjoint_wallSet_of_merge {W : Workspace}
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0)
    {e₁ e₂ : plane × plane} {x₀ x₁ : ℝ}
    (hx₀c : x₀ < c) (hc₁ : c < x₁)
    (h₁ : e₁ ∈ crossingEdges W x₀) (h₂ : e₂ ∈ crossingEdges W x₀)
    (h₁' : e₁ ∈ crossingEdges W x₁) (h₂' : e₂ ∈ crossingEdges W x₁)
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b} :
    ∀ s ∈ wallSet W, Disjoint
      (slabTrap a b e₁ e₂ (lt_trans hac hcb) h1 h2 hnd).carrier
      s.carrier := by
  have hstrad1 : e₁.1 0 < c ∧ c < e₁.2 0 ∨
      e₁.2 0 < c ∧ c < e₁.1 0 :=
    straddle_c_of_mem_crossingEdges_both hx₀c hc₁ h₁ h₁'
  have hstrad2 : e₂.1 0 < c ∧ c < e₂.2 0 ∨
      e₂.2 0 < c ∧ c < e₂.1 0 :=
    straddle_c_of_mem_crossingEdges_both hx₀c hc₁ h₂ h₂'
  have he1mem : e₁ ∈ edges W := (mem_crossingEdges.mp h₁).1
  have he2mem : e₂ ∈ edges W := (mem_crossingEdges.mp h₂).1
  intro s hs
  rw [Set.disjoint_left]
  intro p hpT hps
  obtain ⟨hap, hpb, hplow, hpup⟩ := mem_slabTrap_carrier.mp hpT
  obtain ⟨v, hv, hpv, hvlo, hvhi⟩ := exists_vertex_of_mem_wall_carrier hs hps
  have hp0c : p 0 = c := by
    by_contra hne
    exact vertex_x_ne_of_merge hap hpb hne hslab hv hpv.symm
  have hvc := hpv.symm.trans hp0c
  have hcs := hp0c.symm.trans hps.1
  rw [hp0c] at hplow hpup
  have hdisj := Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
  rcases hcrit v hv hvc with hlo | hhi
  · have hlt := lt_of_le_of_ne hlo (vertex_ne_edgeY_of_straddle hv hvc he1mem hstrad1)
    have hseg : (!₂[c, edgeY e₁ c] : plane) ∈ segment ℝ e₁.1 e₁.2 :=
      mem_segment_of_straddle hstrad1 rfl rfl
    exact hdisj (mem_boundary_iff_exists_edge.mpr ⟨e₁, he1mem, hseg⟩)
      (wallSet_carrier_subset hs ⟨hcs, hvlo.trans_lt hlt, hplow.trans hps.2.2⟩)
  · have hlt := lt_of_le_of_ne hhi (vertex_ne_edgeY_of_straddle hv hvc he2mem hstrad2).symm
    have hseg : (!₂[c, edgeY e₂ c] : plane) ∈ segment ℝ e₂.1 e₂.2 :=
      mem_segment_of_straddle hstrad2 rfl rfl
    exact hdisj (mem_boundary_iff_exists_edge.mpr ⟨e₂, he2mem, hseg⟩)
      (wallSet_carrier_subset hs ⟨hcs, hps.2.1.trans hpup, hlt.trans_le hvhi⟩)

/-- A free-space point directly above a vertex on the same vertical line,
with the whole open segment between them free, lies on some vertex wall. -/
theorem exists_mem_wallSet_carrier_of_above {W : Workspace} {p v : plane}
    (hv : v ∈ W.allVertices) (hx : p 0 = v 0) (hlt : v 1 < p 1)
    (hp : p ∈ W.freeSpace)
    (hseg : ∀ t : ℝ, v 1 < t → t < p 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace) :
    ∃ s ∈ wallSet W, p ∈ s.carrier := by
  have hUp : UpFree W v := by
    refine ⟨(p 1 - v 1) / 2, by linarith, fun y hy1 hy2 => ?_⟩
    have hy : y < p 1 := by linarith
    exact hseg y hy1 hy
  have htop : p 1 < upTop W v := by
    have hle : p 1 ≤ upTop W v :=
      le_csSup (upSet_bddAbove W v) ⟨hlt, hseg⟩
    rcases lt_or_eq_of_le hle with h | heq
    · exact h
    · exfalso
      have hend : (!₂[v 0, upTop W v] : plane) ∉ W.freeSpace :=
        (isUpExt_upExt hUp).2.2.2
      have hp_eq : p = (!₂[v 0, upTop W v] : plane) := by
        have hcoord := VerticalCells.mkPoint_eq_self p
        rw [hx, heq] at hcoord
        exact hcoord
      rw [hp_eq] at hp
      exact hend hp
  refine ⟨upExt W v hUp, ⟨v, hv, Or.inl (isUpExt_upExt hUp)⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change p 0 = v 0
    exact hx
  · change v 1 < p 1
    exact hlt
  · change p 1 < upTop W v
    exact htop

/-- A free-space point directly below a vertex on the same vertical line,
with the whole open segment between them free, lies on some vertex wall. -/
theorem exists_mem_wallSet_carrier_of_below {W : Workspace} {p v : plane}
    (hv : v ∈ W.allVertices) (hx : p 0 = v 0) (hlt : p 1 < v 1)
    (hp : p ∈ W.freeSpace)
    (hseg : ∀ t : ℝ, p 1 < t → t < v 1 →
      (!₂[v 0, t] : plane) ∈ W.freeSpace) :
    ∃ s ∈ wallSet W, p ∈ s.carrier := by
  have hDown : DownFree W v := by
    refine ⟨(v 1 - p 1) / 2, by linarith, fun y hy1 hy2 => ?_⟩
    have hy : p 1 < y := by linarith
    exact hseg y hy hy2
  have hbot : downBot W v < p 1 := by
    have hge : downBot W v ≤ p 1 :=
      csInf_le (downSet_bddBelow W v) ⟨hlt, hseg⟩
    rcases lt_or_eq_of_le hge with h | heq
    · exact h
    · exfalso
      have hend : (!₂[v 0, downBot W v] : plane) ∉ W.freeSpace :=
        (isDownExt_downExt hDown).2.2.2
      have hp_eq : p = (!₂[v 0, downBot W v] : plane) := by
        have hcoord := VerticalCells.mkPoint_eq_self p
        rw [hx, ← heq] at hcoord
        exact hcoord
      rw [hp_eq] at hp
      exact hend hp
  refine ⟨downExt W v hDown, ⟨v, hv, Or.inr (isDownExt_downExt hDown)⟩,
    ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change p 0 = v 0
    exact hx
  · change downBot W v < p 1
    exact hbot
  · change p 1 < v 1
    exact hlt

/-- Slab between consecutive critical abscissas: both endpoints are
critical, ordered, with no critical abscissa strictly between them. -/
def IsSlab (W : Workspace) (a b : ℝ) : Prop :=
  a ∈ critX W ∧ b ∈ critX W ∧ a < b ∧
    ∀ c ∈ critX W, ¬ (a < c ∧ c < b)

/-- Two edges are consecutive and free at `x`: both cross at `x`, they
differ, the first lies strictly below the second, no crossing edge lies
strictly between them, and some free height lies strictly between. -/
def ConsecFreeAt (W : Workspace) (e₁ e₂ : plane × plane) (x : ℝ) : Prop :=
  e₁ ∈ crossingEdges W x ∧ e₂ ∈ crossingEdges W x ∧
    e₁ ≠ e₂ ∧ edgeY e₁ x < edgeY e₂ x ∧
    (∀ e ∈ crossingEdges W x,
      ¬ (edgeY e₁ x < edgeY e x ∧ edgeY e x < edgeY e₂ x)) ∧
    ∃ y ∈ slice W x, edgeY e₁ x < y ∧ y < edgeY e₂ x

/-- Strip condition over `[a, b]`: the endpoints are critical and ordered,
the edges are consecutive and free at every non-critical interior point,
and every vertex on an interior critical line lies weakly outside. -/
def StripCond (W : Workspace) (e₁ e₂ : plane × plane) (a b : ℝ) : Prop :=
  a ∈ critX W ∧ b ∈ critX W ∧ a < b ∧
    (∀ x : ℝ, a < x → x < b → x ∉ critX W → ConsecFreeAt W e₁ e₂ x) ∧
    ∀ c ∈ critX W, a < c → c < b → ∀ v ∈ W.allVertices,
      v 0 = c → v 1 ≤ edgeY e₁ c ∨ edgeY e₂ c ≤ v 1

/-- A slab has no vertex abscissa strictly inside it. -/
theorem vertex_outside_of_isSlab {W : Workspace} {a b : ℝ} (h : IsSlab W a b) :
    ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0 := by
  obtain ⟨-, -, -, hnone⟩ := h
  intro v hv
  by_cases hle : v 0 ≤ a
  · exact Or.inl hle
  · by_cases hle' : b ≤ v 0
    · exact Or.inr hle'
    · have hlt1 : a < v 0 := lt_of_not_ge hle
      have hlt2 : v 0 < b := lt_of_not_ge hle'
      have hmem : v 0 ∈ critX W := mem_critX.mpr ⟨v, hv, rfl⟩
      exact (hnone _ hmem ⟨hlt1, hlt2⟩).elim

/-- The midpoint of a slab lies strictly inside it and is not critical. -/
private theorem midpoint_of_isSlab {W : Workspace} {a b : ℝ} (h : IsSlab W a b) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b ∧ (a + b) / 2 ∉ critX W := by
  have h1 := left_lt_add_div_two.mpr h.2.2.1
  have h2 := add_div_two_lt_right.mpr h.2.2.1
  exact ⟨h1, h2, fun hm => h.2.2.2 _ hm ⟨h1, h2⟩⟩

/-- Vertex abscissas against two adjacent slabs: at most the left end,
exactly the middle, or at least the right end. -/
private theorem vertex_outside_of_isSlab_pair {W : Workspace}
    {a c b : ℝ} (hL : IsSlab W a c) (hR : IsSlab W c b) :
    ∀ v ∈ W.allVertices, v 0 ≤ a ∨ v 0 = c ∨ b ≤ v 0 := by
  intro v hv
  rcases vertex_outside_of_isSlab hL v hv with h1 | h1
  · exact Or.inl h1
  · rcases vertex_outside_of_isSlab hR v hv with h2 | h2
    · exact Or.inr (Or.inl (le_antisymm h2 h1))
    · exact Or.inr (Or.inr h2)

/-- Some height strictly between the two edge heights at an interior
abscissa of a slab strip lies in the slice there, when the strip
carrier is contained in free space and the lower edge is strictly
below the upper edge there. -/
private theorem exists_height_mem_slice_of_carrier_subset {W : Workspace}
    {a b : ℝ} {e₁ e₂ : plane × plane} {x : ℝ}
    {hab : a < b} {h1 : edgeY e₁ a ≤ edgeY e₂ a}
    {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b}
    (hsub : (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace)
    (hax : a < x) (hxb : x < b) (hlt : edgeY e₁ x < edgeY e₂ x) :
    ∃ y ∈ slice W x, edgeY e₁ x < y ∧ y < edgeY e₂ x := by
  have hmid1 : edgeY e₁ x < (edgeY e₁ x + edgeY e₂ x) / 2 := by linarith
  have hmid2 : (edgeY e₁ x + edgeY e₂ x) / 2 < edgeY e₂ x := by linarith
  have hcar : ((!₂[x, (edgeY e₁ x + edgeY e₂ x) / 2] : plane)) ∈
      (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier :=
    mem_slabTrap_carrier_mk hax hxb hmid1 hmid2
  have hmemx : (edgeY e₁ x + edgeY e₂ x) / 2 ∈ slice W x :=
    mem_slice.mpr (hsub hcar)
  exact ⟨_, hmemx, hmid1, hmid2⟩

/-- Consecutiveness and freeness propagate across a slab: a witness at one
interior point gives the same at every interior point. -/
theorem consecFreeAt_of_isSlab {W : Workspace} {a b : ℝ}
    (hslab : IsSlab W a b) {e₁ e₂ : plane × plane} {x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b) (h : ConsecFreeAt W e₁ e₂ x₀)
    {x : ℝ} (hax : a < x) (hxb : x < b) :
    ConsecFreeAt W e₁ e₂ x := by
  obtain ⟨h₁₀, h₂₀, h₁₂, hlt₀, hconsec₀, y₀, hy₀mem, hy₀lo, hy₀hi⟩ := h
  have hslab' : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0 :=
    vertex_outside_of_isSlab hslab
  have heq : crossingEdges W x₀ = crossingEdges W x :=
    crossingEdges_eq_of_slab ha₀ hx₀b hax hxb hslab'
  have h₁ : e₁ ∈ crossingEdges W x := by
    rw [← heq]
    exact h₁₀
  have h₂ : e₂ ∈ crossingEdges W x := by
    rw [← heq]
    exact h₂₀
  have hlt : edgeY e₁ x < edgeY e₂ x :=
    edgeY_lt_of_slab ha₀ hx₀b hax hxb hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have hconsec : ∀ e ∈ crossingEdges W x,
      ¬ (edgeY e₁ x < edgeY e x ∧ edgeY e x < edgeY e₂ x) := by
    rintro e he ⟨hlow, hup⟩
    have hne1 : e₁ ≠ e := by
      rintro rfl
      exact hlow.false
    have hne2 : e ≠ e₂ := by
      rintro rfl
      exact hup.false
    exact hconsec₀ e (heq ▸ he)
      ⟨edgeY_lt_of_slab hax hxb ha₀ hx₀b hslab' h₁ he hne1 hlow,
        edgeY_lt_of_slab hax hxb ha₀ hx₀b hslab' he h₂ hne2 hup⟩
  obtain ⟨-, -, hab, -⟩ := hslab
  have h1 : edgeY e₁ a ≤ edgeY e₂ a :=
    edgeY_le_edgeY_left_of_slab ha₀ hx₀b hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have h2 : edgeY e₁ b ≤ edgeY e₂ b :=
    edgeY_le_edgeY_right_of_slab ha₀ hx₀b hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b :=
    edgeY_nondegenerate_of_slab ha₀ hx₀b hslab' h₁₀ h₂₀ h₁₂ hlt₀
  have hcar0 : (!₂[x₀, y₀] : plane) ∈
      (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier :=
    mem_slabTrap_carrier_mk ha₀ hx₀b hy₀lo hy₀hi
  have hfree0 : (!₂[x₀, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀mem
  have hsub : (slabTrap a b e₁ e₂ hab h1 h2 hnd).carrier ⊆ W.freeSpace :=
    slabTrap_carrier_subset_of_slab hab hslab' ha₀ hx₀b h₁₀ h₂₀ hconsec₀
      ⟨_, hcar0, hfree0⟩
  have hfree : ∃ y ∈ slice W x, edgeY e₁ x < y ∧ y < edgeY e₂ x :=
    exists_height_mem_slice_of_carrier_subset hsub hax hxb hlt
  exact ⟨h₁, h₂, h₁₂, hlt, hconsec, hfree⟩

/-- A slab with a consecutive-free witness at one interior point satisfies
the strip condition over the whole slab. -/
theorem stripCond_of_isSlab {W : Workspace} {a b : ℝ}
    (hslab : IsSlab W a b) {e₁ e₂ : plane × plane} {x₀ : ℝ}
    (ha₀ : a < x₀) (hx₀b : x₀ < b) (h : ConsecFreeAt W e₁ e₂ x₀) :
    StripCond W e₁ e₂ a b := by
  have hinter : ∀ x : ℝ, a < x → x < b → x ∉ critX W →
      ConsecFreeAt W e₁ e₂ x :=
    fun x hax hxb _ => consecFreeAt_of_isSlab hslab ha₀ hx₀b h hax hxb
  obtain ⟨ha, hb, hab, hnone⟩ := hslab
  refine ⟨ha, hb, hab, hinter, ?_⟩
  intro c hc hac hcb _ _ _
  exact (hnone c hc ⟨hac, hcb⟩).elim

/-- The strip condition extends right across a neighboring slab, given a
consecutive-free witness there and the vertex condition at `b`. -/
theorem stripCond_extend_right {W : Workspace} {e₁ e₂ : plane × plane}
    {a b b' : ℝ} (h : StripCond W e₁ e₂ a b) (hslab : IsSlab W b b')
    {x₁ : ℝ} (hb₁ : b < x₁) (hx₁b : x₁ < b')
    (hc : ConsecFreeAt W e₁ e₂ x₁)
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = b → v 1 ≤ edgeY e₁ b ∨ edgeY e₂ b ≤ v 1) :
    StripCond W e₁ e₂ a b' := by
  obtain ⟨ha, hb, hab, hinter, hbound⟩ := h
  obtain ⟨hb_mem, hb'_mem, hbb', hnone⟩ := hslab
  refine ⟨ha, hb'_mem, lt_trans hab hbb', ?_, ?_⟩
  · intro x hax hxb' hxnc
    rcases lt_trichotomy x b with hlt | heq | hgt
    · exact hinter x hax hlt hxnc
    · subst heq
      exact absurd hb hxnc
    · exact consecFreeAt_of_isSlab ⟨hb_mem, hb'_mem, hbb', hnone⟩ hb₁ hx₁b
        hc hgt hxb'
  · intro c hc hac hcb' v hvmem hvc
    rcases lt_trichotomy c b with hlt | heq | hgt
    · exact hbound c hc hac hlt v hvmem hvc
    · subst heq
      exact hcrit v hvmem hvc
    · exact (hnone c hc ⟨hgt, hcb'⟩).elim

/-- The strip condition extends left across a neighboring slab, given a
consecutive-free witness there and the vertex condition at `a`. -/
theorem stripCond_extend_left {W : Workspace} {e₁ e₂ : plane × plane}
    {a' a b : ℝ} (h : StripCond W e₁ e₂ a b) (hslab : IsSlab W a' a)
    {x₀ : ℝ} (ha₀ : a' < x₀) (hx₀a : x₀ < a)
    (hc : ConsecFreeAt W e₁ e₂ x₀)
    (hcrit : ∀ v ∈ W.allVertices,
      v 0 = a → v 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v 1) :
    StripCond W e₁ e₂ a' b := by
  obtain ⟨ha, hb, hab, hinter, hbound⟩ := h
  obtain ⟨ha'_mem, ha_mem, haa', hnone⟩ := hslab
  refine ⟨ha'_mem, hb, lt_trans haa' hab, ?_, ?_⟩
  · intro x hax' hxb hxnc
    rcases lt_trichotomy x a with hlt | heq | hgt
    · exact consecFreeAt_of_isSlab ⟨ha'_mem, ha_mem, haa', hnone⟩ ha₀ hx₀a
        hc hax' hlt
    · subst heq
      exact absurd ha hxnc
    · exact hinter x hgt hxb hxnc
  · intro c hc hac' hcb v hvmem hvc
    rcases lt_trichotomy c a with hlt | heq | hgt
    · exact (hnone c hc ⟨hac', hlt⟩).elim
    · subst heq
      exact hcrit v hvmem hvc
    · exact hbound c hc hgt hcb v hvmem hvc

/-- Among the critical abscissas satisfying `P` there is a least one, if there are any. -/
private theorem exists_min_critX (W : Workspace) (P : ℝ → Prop) (h : ∃ c ∈ critX W, P c) :
    ∃ c ∈ critX W, P c ∧ ∀ d ∈ critX W, P d → c ≤ d := by
  obtain ⟨c, ⟨hc, hPc⟩, hmin⟩ := Set.exists_min_image ({c | c ∈ critX W} ∩ {c | P c}) id
    ((List.finite_toSet _).inter_of_left _) h
  exact ⟨c, hc, hPc, fun d hd hPd => hmin d ⟨hd, hPd⟩⟩

/-- Among the critical abscissas satisfying `P` there is a greatest one, if there are any. -/
private theorem exists_max_critX (W : Workspace) (P : ℝ → Prop) (h : ∃ c ∈ critX W, P c) :
    ∃ c ∈ critX W, P c ∧ ∀ d ∈ critX W, P d → d ≤ c := by
  obtain ⟨c, ⟨hc, hPc⟩, hmax⟩ := Set.exists_max_image ({c | c ∈ critX W} ∩ {c | P c}) id
    ((List.finite_toSet _).inter_of_left _) h
  exact ⟨c, hc, hPc, fun d hd hPd => hmax d ⟨hd, hPd⟩⟩

/-- There is a slab starting at `a`: the least critical abscissa in
`(a, b]` has no critical abscissa strictly between `a` and it. -/
theorem exists_isSlab_right {W : Workspace} {a b : ℝ}
    (ha : a ∈ critX W) (hb : b ∈ critX W) (hab : a < b) :
    ∃ a₁, IsSlab W a a₁ ∧ a₁ ≤ b := by
  obtain ⟨c, hc, ⟨hac, hcb⟩, hmin⟩ :=
    exists_min_critX W (fun c => a < c ∧ c ≤ b) ⟨b, hb, hab, le_rfl⟩
  exact ⟨c, ⟨ha, hc, hac, fun d hd h =>
    (hmin d hd ⟨h.1, h.2.le.trans hcb⟩).not_gt h.2⟩, hcb⟩

/-- There is a slab ending at `b`: the greatest critical abscissa in
`[a, b)` has no critical abscissa strictly between it and `b`. -/
theorem exists_isSlab_left {W : Workspace} {a b : ℝ}
    (ha : a ∈ critX W) (hb : b ∈ critX W) (hab : a < b) :
    ∃ b₁, IsSlab W b₁ b ∧ a ≤ b₁ := by
  obtain ⟨c, hc, ⟨hac, hcb⟩, hmax⟩ :=
    exists_max_critX W (fun c => a ≤ c ∧ c < b) ⟨a, ha, le_rfl, hab⟩
  exact ⟨c, ⟨hc, hb, hcb, fun d hd h =>
    (hmax d hd ⟨hac.trans h.1.le, h.2⟩).not_gt h.1⟩, hac⟩

/-- A strip extending right from `a` has a maximal right endpoint: the
greatest critical abscissa whose strip condition from `a` holds. -/
theorem exists_max_stripCond_right {W : Workspace}
    {e₁ e₂ : plane × plane} {a : ℝ}
    (h : ∃ b, StripCond W e₁ e₂ a b) :
    ∃ b, StripCond W e₁ e₂ a b ∧
      ∀ b'', StripCond W e₁ e₂ a b'' → b'' ≤ b := by
  obtain ⟨b₀, hb₀⟩ := h
  obtain ⟨b, -, hb, hmax⟩ := exists_max_critX W (StripCond W e₁ e₂ a) ⟨b₀, hb₀.2.1, hb₀⟩
  exact ⟨b, hb, fun b'' hb'' => hmax b'' hb''.2.1 hb''⟩

/-- A strip extending left to `b` has a minimal left endpoint: the least
critical abscissa whose strip condition to `b` holds. -/
theorem exists_min_stripCond_left {W : Workspace}
    {e₁ e₂ : plane × plane} {b : ℝ}
    (h : ∃ a, StripCond W e₁ e₂ a b) :
    ∃ a, StripCond W e₁ e₂ a b ∧
      ∀ a'', StripCond W e₁ e₂ a'' b → a ≤ a'' := by
  obtain ⟨a₀, ha₀⟩ := h
  obtain ⟨a, -, ha, hmin⟩ :=
    exists_min_critX W (fun c => StripCond W e₁ e₂ c b) ⟨a₀, ha₀.1, ha₀⟩
  exact ⟨a, ha, fun a'' ha'' => hmin a'' ha''.1 ha''⟩

/-- The strip condition forces weak edge order at both endpoints and strict
order at one of them, sampled from the midpoint of an end slab. -/
theorem stripCond_endpoint_orders {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : StripCond W e₁ e₂ a b) :
    edgeY e₁ a ≤ edgeY e₂ a ∧ edgeY e₁ b ≤ edgeY e₂ b ∧
      (edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b) := by
  obtain ⟨ha, hb, hab, hinter, -⟩ := h
  obtain ⟨a₁, hslab_a, ha₁b⟩ := exists_isSlab_right ha hb hab
  obtain ⟨ham, hma₁, hm⟩ := midpoint_of_isSlab hslab_a
  obtain ⟨h₁m, h₂m, h₁₂m, hltm, -, -⟩ := hinter _ ham (hma₁.trans_le ha₁b) hm
  have hle_a := edgeY_le_edgeY_left_of_slab ham hma₁ (vertex_outside_of_isSlab hslab_a)
    h₁m h₂m h₁₂m hltm
  obtain ⟨b₁, hslab_b, hab₁⟩ := exists_isSlab_left ha hb hab
  obtain ⟨hbn, hnb, hn⟩ := midpoint_of_isSlab hslab_b
  obtain ⟨h₁n, h₂n, h₁₂n, hltn, -, -⟩ := hinter _ (hab₁.trans_lt hbn) hnb hn
  have hle_b := edgeY_le_edgeY_right_of_slab hbn hnb (vertex_outside_of_isSlab hslab_b)
    h₁n h₂n h₁₂n hltn
  exact ⟨hle_a, hle_b, edgeY_nondegenerate_of_between hab.ne hle_a hle_b hltm⟩

/-- A strip start at `a`: `a` is critical, some strip starts here, and no
consecutive-free witness merges in from a slab on the left. -/
def StartPair (W : Workspace) (e₁ e₂ : plane × plane) (a : ℝ) : Prop :=
  a ∈ critX W ∧ (∃ b, StripCond W e₁ e₂ a b) ∧
    ∀ a' : ℝ, IsSlab W a' a → ∀ x : ℝ, a' < x → x < a →
      ¬ (ConsecFreeAt W e₁ e₂ x ∧
        ∀ v ∈ W.allVertices,
          v 0 = a → v 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v 1)

/-- A maximal face strip: it starts at `a` and ends at the greatest right
endpoint satisfying the strip condition from `a`. -/
def IsFaceTrap (W : Workspace) (e₁ e₂ : plane × plane) (a b : ℝ) :
    Prop :=
  StartPair W e₁ e₂ a ∧ StripCond W e₁ e₂ a b ∧
    ∀ b'', StripCond W e₁ e₂ a b'' → b'' ≤ b

/-- A minimal left strip endpoint is a strip start: merging from the left
would extend the strip and contradict minimality. -/
theorem startPair_of_min {W : Workspace} {e₁ e₂ : plane × plane}
    {a b : ℝ} (h : StripCond W e₁ e₂ a b)
    (hmin : ∀ a'', StripCond W e₁ e₂ a'' b → a ≤ a'') :
    StartPair W e₁ e₂ a := by
  have ha : a ∈ critX W := h.1
  refine ⟨ha, ⟨b, h⟩, ?_⟩
  intro a' hslab x hx₁ hx₂ hmerge
  obtain ⟨hc, hcrit⟩ := hmerge
  have hmerged : StripCond W e₁ e₂ a' b :=
    stripCond_extend_left h hslab hx₁ hx₂ hc hcrit
  have hle : a ≤ a' := hmin a' hmerged
  have hlt : a' < a := hslab.2.2.1
  exact (not_le_of_gt hlt) hle

/-- The right endpoint of a maximal face strip is unique. -/
theorem isFaceTrap_unique_right {W : Workspace}
    {e₁ e₂ : plane × plane} {a b b' : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁ e₂ a b') :
    b = b' := by
  have hle : b' ≤ b := h.2.2 b' h'.2.1
  have hge : b ≤ b' := h'.2.2 b h.2.1
  exact le_antisymm hge hle

/-- Every strip start extends to a maximal face strip on the right. -/
theorem exists_isFaceTrap_of_startPair {W : Workspace}
    {e₁ e₂ : plane × plane} {a : ℝ}
    (h : StartPair W e₁ e₂ a) :
    ∃ b, IsFaceTrap W e₁ e₂ a b := by
  obtain ⟨b, hb, hmax⟩ := exists_max_stripCond_right h.2.1
  exact ⟨b, h, hb, hmax⟩

/-- A consecutive-free witness inside a slab lies in a maximal face strip
covering the slab: minimize the left end, then maximize the right end. -/
theorem consecFreeAt_exists_isFaceTrap {W : Workspace} {a b : ℝ}
    (hslab : IsSlab W a b) {e₁ e₂ : plane × plane} {x : ℝ}
    (hax : a < x) (hxb : x < b) (h : ConsecFreeAt W e₁ e₂ x) :
    ∃ a₀ b₀, IsFaceTrap W e₁ e₂ a₀ b₀ ∧ a₀ ≤ a ∧ b ≤ b₀ := by
  have hsc : StripCond W e₁ e₂ a b :=
    stripCond_of_isSlab hslab hax hxb h
  obtain ⟨a₀, ha₀sc, ha₀min⟩ := exists_min_stripCond_left ⟨a, hsc⟩
  have hstart : StartPair W e₁ e₂ a₀ := startPair_of_min ha₀sc ha₀min
  obtain ⟨b₀, hb₀sc, hb₀max⟩ := exists_max_stripCond_right ⟨b, ha₀sc⟩
  exact ⟨a₀, b₀, ⟨hstart, hb₀sc, hb₀max⟩, ha₀min a hsc, hb₀max b ha₀sc⟩

/-- A non-critical point strictly between two critical abscissas lies in a
slab: maximize the critical points below it and minimize those above. -/
theorem exists_isSlab_around {W : Workspace} {a b x : ℝ}
    (ha : a ∈ critX W) (hb : b ∈ critX W)
    (hax : a < x) (hxb : x < b) (hx : x ∉ critX W) :
    ∃ a' b', IsSlab W a' b' ∧ a ≤ a' ∧ a' < x ∧ x < b' ∧ b' ≤ b := by
  obtain ⟨a', ha', hax', hmax⟩ := exists_max_critX W (· < x) ⟨a, ha, hax⟩
  obtain ⟨b', hb', hxb', hmin⟩ := exists_min_critX W (x < ·) ⟨b, hb, hxb⟩
  refine ⟨a', b', ⟨ha', hb', hax'.trans hxb', fun c hc h => ?_⟩,
    hmax a ha hax, hax', hxb', hmin b hb hxb⟩
  rcases lt_trichotomy c x with hlt | rfl | hgt
  · exact (hmax c hc hlt).not_gt h.1
  · exact hx hc
  · exact (hmin c hc hgt).not_gt h.2

/-- Around an interior critical abscissa, restrict a strip to the two adjacent
slabs and take a consecutive-free sample in each. -/
private theorem exists_merge_of_stripCond {W : Workspace} {e₁ e₂ : plane × plane}
    {a b c : ℝ} (h : StripCond W e₁ e₂ a b) (hc : c ∈ critX W) (hac : a < c) (hcb : c < b) :
    ∃ d e x₀ x₁, IsSlab W d c ∧ IsSlab W c e ∧ x₀ ∈ Ioo d c ∧ x₁ ∈ Ioo c e ∧
      ConsecFreeAt W e₁ e₂ x₀ ∧ ConsecFreeAt W e₁ e₂ x₁ ∧ StripCond W e₁ e₂ d e := by
  obtain ⟨ha, hb, -, hinter, hbound⟩ := h
  obtain ⟨d, hL, had⟩ := exists_isSlab_left ha hc hac
  obtain ⟨e, hR, heb⟩ := exists_isSlab_right hc hb hcb
  obtain ⟨hdx, hxc, hxn⟩ := midpoint_of_isSlab hL
  obtain ⟨hcy, hye, hyn⟩ := midpoint_of_isSlab hR
  have hx := hinter _ (had.trans_lt hdx) (hxc.trans hcb) hxn
  have hy := hinter _ (hac.trans hcy) (hye.trans_le heb) hyn
  exact ⟨d, e, _, _, hL, hR, ⟨hdx, hxc⟩, ⟨hcy, hye⟩, hx, hy,
    stripCond_extend_right (stripCond_of_isSlab hL hdx hxc hx) hR hcy hye hy (hbound c hc hac hcb)⟩

/-- In general position, a strip cell over `[a, b]` lies in free space:
off the critical lines use the surrounding slab, and on an interior
critical line merge the two adjacent slabs at their midpoints. -/
theorem slabTrap_carrier_subset_of_stripCond {W : Workspace}
    (hGP : W.GeneralPosition) {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : StripCond W e₁ e₂ a b)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b} :
    (slabTrap a b e₁ e₂ h.2.2.1 h1 h2 hnd).carrier ⊆ W.freeSpace := by
  intro p hp
  rw [mem_slabTrap_carrier] at hp
  obtain ⟨hax, hxb, hplow, hpup⟩ := hp
  by_cases hxc : p 0 ∈ critX W
  · obtain ⟨d, e, x₀, x₁, hslabL, hslabR, ⟨hdx₀, hx₀c⟩, ⟨hcx₁, hx₁e⟩, hc₀, hc₁, hscM⟩ :=
      exists_merge_of_stripCond h hxc hax hxb
    have hdc := hslabL.2.2.1
    have hce := hslabR.2.2.1
    obtain ⟨h₁, h₂, -, -, hconsec, y₀, hy₀mem, hy₀lo, hy₀hi⟩ := hc₀
    obtain ⟨h₁', h₂', -, -, hconsec', -⟩ := hc₁
    have hslabM : ∀ v ∈ W.allVertices, v 0 ≤ d ∨ v 0 = p 0 ∨ e ≤ v 0 :=
      vertex_outside_of_isSlab_pair hslabL hslabR
    obtain ⟨h1', h2', hnd'⟩ := stripCond_endpoint_orders hscM
    have hcar0 : (!₂[x₀, y₀] : plane) ∈
        (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier :=
      mem_slabTrap_carrier_mk hdx₀ (lt_trans hx₀c hce) hy₀lo hy₀hi
    have hfree0 : (!₂[x₀, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀mem
    have hmem : ∃ q ∈ (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier,
        q ∈ W.freeSpace := ⟨_, hcar0, hfree0⟩
    have hsub : (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier ⊆
        W.freeSpace :=
      slabTrap_carrier_subset_of_merge hGP hdc hce hslabM
        hdx₀ hx₀c hcx₁ hx₁e h₁ h₂ h₁' h₂' hconsec hconsec'
        (h.2.2.2.2 _ hxc hax hxb) hmem
    apply hsub
    rw [mem_slabTrap_carrier]
    exact ⟨hdc, hce, hplow, hpup⟩
  · obtain ⟨a', b', hslab, -, hax', hxb', -⟩ :=
      exists_isSlab_around h.1 h.2.1 hax hxb hxc
    have hc : ConsecFreeAt W e₁ e₂ (p 0) := h.2.2.2.1 _ hax hxb hxc
    have hsc : StripCond W e₁ e₂ a' b' :=
      stripCond_of_isSlab hslab hax' hxb' hc
    obtain ⟨h₁, h₂, -, -, hconsec, y₀, hy₀mem, hy₀lo, hy₀hi⟩ := hc
    obtain ⟨h1', h2', hnd'⟩ := stripCond_endpoint_orders hsc
    have hcar0 : (!₂[p 0, y₀] : plane) ∈
        (slabTrap a' b' e₁ e₂ hslab.2.2.1 h1' h2' hnd').carrier :=
      mem_slabTrap_carrier_mk hax' hxb' hy₀lo hy₀hi
    have hfree0 : (!₂[p 0, y₀] : plane) ∈ W.freeSpace := mem_slice.mp hy₀mem
    have hmem : ∃ q ∈ (slabTrap a' b' e₁ e₂ hslab.2.2.1 h1' h2' hnd').carrier,
        q ∈ W.freeSpace := ⟨_, hcar0, hfree0⟩
    have hsub : (slabTrap a' b' e₁ e₂ hslab.2.2.1 h1' h2' hnd').carrier ⊆
        W.freeSpace :=
      slabTrap_carrier_subset_of_slab hslab.2.2.1 (vertex_outside_of_isSlab hslab)
        hax' hxb' h₁ h₂ hconsec hmem
    apply hsub
    rw [mem_slabTrap_carrier]
    exact ⟨hax', hxb', hplow, hpup⟩

/-- A strip cell over `[a, b]` meets no vertex wall: a common point lies on
a wall vertex critical line, so merge the two adjacent slabs there. -/
theorem slabTrap_carrier_disjoint_wallSet_of_stripCond
    {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : StripCond W e₁ e₂ a b)
    {h1 : edgeY e₁ a ≤ edgeY e₂ a} {h2 : edgeY e₁ b ≤ edgeY e₂ b}
    {hnd : edgeY e₁ a < edgeY e₂ a ∨ edgeY e₁ b < edgeY e₂ b} :
    ∀ s ∈ wallSet W, Disjoint
      (slabTrap a b e₁ e₂ h.2.2.1 h1 h2 hnd).carrier s.carrier := by
  intro s hs
  rw [Set.disjoint_left]
  intro p hpT hps
  obtain ⟨hax, hxb, hplow, hpup⟩ := mem_slabTrap_carrier.mp hpT
  obtain ⟨v, hv, hpv, -⟩ := exists_vertex_of_mem_wall_carrier hs hps
  have hxc : p 0 ∈ critX W := mem_critX.mpr ⟨v, hv, hpv.symm⟩
  obtain ⟨d, e, x₀, x₁, hslabL, hslabR, ⟨-, hx₀c⟩, ⟨hcx₁, -⟩, hc₀, hc₁, hscM⟩ :=
    exists_merge_of_stripCond h hxc hax hxb
  have hdc := hslabL.2.2.1
  have hce := hslabR.2.2.1
  obtain ⟨h₁, h₂, -, -, -, -⟩ := hc₀
  obtain ⟨h₁', h₂', -, -, -, -⟩ := hc₁
  have hslabM : ∀ v ∈ W.allVertices, v 0 ≤ d ∨ v 0 = p 0 ∨ e ≤ v 0 :=
    vertex_outside_of_isSlab_pair hslabL hslabR
  obtain ⟨h1', h2', hnd'⟩ := stripCond_endpoint_orders hscM
  have hdisj : ∀ s ∈ wallSet W, Disjoint
      (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier
      s.carrier :=
    slabTrap_carrier_disjoint_wallSet_of_merge hdc hce hslabM
      hx₀c hcx₁ h₁ h₂ h₁' h₂' (h.2.2.2.2 _ hxc hax hxb)
  have hpcar : p ∈ (slabTrap d e e₁ e₂ (lt_trans hdc hce) h1' h2' hnd').carrier := by
    rw [mem_slabTrap_carrier]
    exact ⟨hdc, hce, hplow, hpup⟩
  exact Set.disjoint_left.mp (hdisj s hs) hpcar hps

private theorem edges_of_isFaceTrap {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) : e₁ ∈ edges W ∧ e₂ ∈ edges W := by
  obtain ⟨-, ⟨ha, hb, hab, hinter, -⟩, -⟩ := h
  obtain ⟨a₁, hslab, ha₁b⟩ := exists_isSlab_right ha hb hab
  obtain ⟨ham, hma₁, hm⟩ := midpoint_of_isSlab hslab
  obtain ⟨hm₁, hm₂, -⟩ := hinter _ ham (hma₁.trans_le ha₁b) hm
  exact ⟨(mem_crossingEdges.mp hm₁).1, (mem_crossingEdges.mp hm₂).1⟩

/-- Trapezoidal cell of a maximal face strip: the slab cell between the two
edges over `[a, b]`, with endpoint orders from the strip condition. -/
noncomputable def faceTrapOf (W : Workspace) (e₁ e₂ : plane × plane)
    (a b : ℝ) (h : IsFaceTrap W e₁ e₂ a b) : VTrap :=
  slabTrap a b e₁ e₂ h.2.1.2.2.1
    (stripCond_endpoint_orders h.2.1).1
    (stripCond_endpoint_orders h.2.1).2.1
    (stripCond_endpoint_orders h.2.1).2.2

/-- Edge and abscissa quadruples carrying maximal face strips: both edges
in `edges W`, both abscissas in `critX W`, satisfying `IsFaceTrap`. -/
noncomputable def faceQuadruples (W : Workspace) :
    Finset ((plane × plane) × (plane × plane) × ℝ × ℝ) :=
  open Classical in
    ((edges W).toFinset ×ˢ (edges W).toFinset ×ˢ
      (critX W).toFinset ×ˢ (critX W).toFinset).filter
      fun q => IsFaceTrap W q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Membership in `faceQuadruples` unfolds to the edge, abscissa and
`IsFaceTrap` conditions. -/
theorem mem_faceQuadruples {W : Workspace}
    {q : (plane × plane) × (plane × plane) × ℝ × ℝ} :
    q ∈ faceQuadruples W ↔
      q.1 ∈ edges W ∧ q.2.1 ∈ edges W ∧ q.2.2.1 ∈ critX W ∧
        q.2.2.2 ∈ critX W ∧ IsFaceTrap W q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp only [faceQuadruples, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, and_assoc]

/-- List of trapezoidal cells of all maximal face strips. -/
noncomputable def faceTrapList (W : Workspace) : List VTrap :=
  (faceQuadruples W).attach.toList.map fun q =>
    faceTrapOf W q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2
      (mem_faceQuadruples.mp q.2).2.2.2.2

/-- Membership in a face cell unfolds to the slab bounds. -/
theorem mem_faceTrapOf_carrier {W : Workspace} {e₁ e₂ : plane × plane}
    {a b : ℝ} (h : IsFaceTrap W e₁ e₂ a b) {p : plane} :
    p ∈ (faceTrapOf W e₁ e₂ a b h).carrier ↔
      a < p 0 ∧ p 0 < b ∧ edgeY e₁ (p 0) < p 1 ∧ p 1 < edgeY e₂ (p 0) := by
  simp only [faceTrapOf, mem_slabTrap_carrier]

/-- Membership in `faceTrapList` unfolds to being a face cell of some
`IsFaceTrap` witness. -/
theorem mem_faceTrapList {W : Workspace} {T : VTrap} :
    T ∈ faceTrapList W ↔
      ∃ (e₁ e₂ : plane × plane) (a b : ℝ) (h : IsFaceTrap W e₁ e₂ a b),
        T = faceTrapOf W e₁ e₂ a b h := by
  simp only [faceTrapList, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨q, -, rfl⟩
    exact ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2,
      (mem_faceQuadruples.mp q.2).2.2.2.2, rfl⟩
  · rintro ⟨e₁, e₂, a, b, h, rfl⟩
    obtain ⟨he₁, he₂⟩ := edges_of_isFaceTrap h
    have hmem : (e₁, e₂, a, b) ∈ faceQuadruples W :=
      mem_faceQuadruples.mpr ⟨he₁, he₂, h.2.1.1, h.2.1.2.1, h⟩
    exact ⟨⟨(e₁, e₂, a, b), hmem⟩, Finset.mem_attach _ _, rfl⟩

/-- Two consecutive-free edge pairs at a vertex-free abscissa `x` with a
common height strictly between each pair coincide. -/
theorem consecFreeAt_pair_unique {W : Workspace} {x y : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x)
    {e₁ e₂ e₁' e₂' : plane × plane}
    (h : ConsecFreeAt W e₁ e₂ x) (h' : ConsecFreeAt W e₁' e₂' x)
    (h1 : edgeY e₁ x < y) (h2 : y < edgeY e₂ x)
    (h1' : edgeY e₁' x < y) (h2' : y < edgeY e₂' x) :
    e₁ = e₁' ∧ e₂ = e₂' := by
  obtain ⟨hm₁, hm₂, -, -, hconsec, -⟩ := h
  obtain ⟨hm₁', hm₂', -, -, hconsec', -⟩ := h'
  have hlow : e₁ = e₁' := by
    rcases lt_trichotomy (edgeY e₁ x) (edgeY e₁' x) with hcmp | hcmp | hcmp
    · exact (hconsec e₁' hm₁' ⟨hcmp, lt_trans h1' h2⟩).elim
    · by_contra hne12
      exact edgeY_ne_of_mem_crossingEdges hv hm₁ hm₁' hne12 hcmp
    · exact (hconsec' e₁ hm₁ ⟨hcmp, lt_trans h1 h2'⟩).elim
  have hhigh : e₂ = e₂' := by
    rcases lt_trichotomy (edgeY e₂ x) (edgeY e₂' x) with hcmp | hcmp | hcmp
    · exact (hconsec' e₂ hm₂ ⟨lt_trans h1' h2, hcmp⟩).elim
    · by_contra hne12
      exact edgeY_ne_of_mem_crossingEdges hv hm₂ hm₂' hne12 hcmp
    · exact (hconsec e₂' hm₂' ⟨lt_trans h1 h2', hcmp⟩).elim
  exact ⟨hlow, hhigh⟩

/-- If the strip condition holds over `[a, b]` and over `[a', b']`, the critical abscissa `c`
lies in `[a, b)` and in `[a', b')`, and a common height at `c` lies strictly between the
edges of each pair, then the two pairs have the same edges. -/
private theorem edges_eq_of_stripCond {W : Workspace} {e₁ e₂ e₁' e₂' : plane × plane}
    {a b a' b' c y : ℝ} (h : StripCond W e₁ e₂ a b) (h' : StripCond W e₁' e₂' a' b')
    (hc : c ∈ critX W) (hac : a ≤ c) (hcb : c < b) (hac' : a' ≤ c) (hcb' : c < b')
    (hlo : edgeY e₁ c < y) (hhi : y < edgeY e₂ c)
    (hlo' : edgeY e₁' c < y) (hhi' : y < edgeY e₂' c) : e₁ = e₁' ∧ e₂ = e₂' := by
  obtain ⟨d, hs, hdb⟩ := exists_isSlab_right hc h.2.1 hcb
  obtain ⟨hcm, hmd, hm⟩ := midpoint_of_isSlab hs
  have hdb' : d ≤ b' := le_of_not_gt fun hlt => hs.2.2.2 b' h'.2.1 ⟨hcb', hlt⟩
  have hf := h.2.2.2.1 _ (hac.trans_lt hcm) (hmd.trans_le hdb) hm
  have hf' := h'.2.2.2.1 _ (hac'.trans_lt hcm) (hmd.trans_le hdb') hm
  have hout := vertex_outside_of_isSlab hs
  have hcs : c ∈ Icc c d := left_mem_Icc.mpr hs.2.2.1.le
  have h₁ := edgeY_lt_of_lt_on_Icc_of_slab hout ⟨hcm, hmd⟩ hf.1 hf'.2.1 hcs (hlo.trans hhi')
  have h₂ := edgeY_lt_of_lt_on_Icc_of_slab hout ⟨hcm, hmd⟩ hf'.1 hf.2.1 hcs (hlo'.trans hhi)
  obtain ⟨y', hl, hu⟩ := exists_between
    (max_lt (lt_min hf.2.2.2.1 h₁) (lt_min h₂ hf'.2.2.2.1))
  rw [max_lt_iff] at hl
  rw [lt_min_iff] at hu
  exact consecFreeAt_pair_unique (fun v hv => vertex_x_ne_of_slab hcm hmd hout hv)
    hf hf' hl.1 hu.1 hl.2 hu.2

/-- For two maximal face strips with the same edges, one that starts before the right end
of the other starts no later than the other. -/
private theorem left_le_of_isFaceTrap {W : Workspace} {e₁ e₂ : plane × plane}
    {a b a' b' : ℝ} (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁ e₂ a' b')
    (ha'b : a' < b) : a' ≤ a := by
  by_contra hcon
  have hlt := not_le.mp hcon
  obtain ⟨-, ⟨ha, -, -, hinter, hbound⟩, -⟩ := h
  obtain ⟨d, hs, had⟩ := exists_isSlab_left ha h'.1.1 hlt
  obtain ⟨h1, h2, h3⟩ := midpoint_of_isSlab hs
  exact h'.1.2.2 d hs _ h1 h2
    ⟨hinter _ (had.trans_lt h1) (h2.trans ha'b) h3, hbound a' h'.1.1 hlt ha'b⟩

/-- Two face cells sharing a carrier point arise from the same edge pair
and abscissa bounds. -/
theorem eq_of_mem_faceTrap_carriers {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    {e₁' e₂' : plane × plane} {a' b' : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁' e₂' a' b')
    {p : plane}
    (hp : p ∈ (faceTrapOf W e₁ e₂ a b h).carrier)
    (hp' : p ∈ (faceTrapOf W e₁' e₂' a' b' h').carrier) :
    e₁ = e₁' ∧ e₂ = e₂' ∧ a = a' ∧ b = b' := by
  rw [mem_faceTrapOf_carrier] at hp hp'
  obtain ⟨hax, hxb, hlo, hhi⟩ := hp
  obtain ⟨hax', hxb', hlo', hhi'⟩ := hp'
  have hpair : e₁ = e₁' ∧ e₂ = e₂' := by
    by_cases hxc : p 0 ∈ critX W
    · exact edges_eq_of_stripCond h.2.1 h'.2.1 hxc hax.le hxb hax'.le hxb' hlo hhi hlo' hhi'
    · exact consecFreeAt_pair_unique (fun v hv heq => hxc (mem_critX.mpr ⟨v, hv, heq⟩))
        (h.2.1.2.2.2.1 _ hax hxb hxc) (h'.2.1.2.2.2.1 _ hax' hxb' hxc) hlo hhi hlo' hhi'
  obtain ⟨rfl, rfl⟩ := hpair
  obtain rfl : a = a' := le_antisymm (left_le_of_isFaceTrap h' h (hax.trans hxb'))
    (left_le_of_isFaceTrap h h' (hax'.trans hxb))
  exact ⟨rfl, rfl, rfl, isFaceTrap_unique_right h h'⟩

/-- Distinct face parameters give disjoint face cells. -/
theorem faceTrapOf_carrier_disjoint {W : Workspace}
    {e₁ e₂ : plane × plane} {a b : ℝ}
    {e₁' e₂' : plane × plane} {a' b' : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁' e₂' a' b')
    (hne : (e₁, e₂, a, b) ≠ (e₁', e₂', a', b')) :
    Disjoint (faceTrapOf W e₁ e₂ a b h).carrier
      (faceTrapOf W e₁' e₂' a' b' h').carrier := by
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨he1, he2, ha, hb⟩ :=
    eq_of_mem_faceTrap_carriers h h' hp hp'
  apply hne
  rw [he1, he2, ha, hb]

/-- The list of face cells has no duplicates. -/
theorem faceTrapList_nodup {W : Workspace} :
    (faceTrapList W).Nodup := by
  unfold faceTrapList
  apply List.Nodup.map _ (Finset.nodup_toList _)
  intro a b hab
  obtain ⟨qa, hqa⟩ := a
  obtain ⟨qb, hqb⟩ := b
  dsimp only at hab
  obtain ⟨-, -, -, -, ha_trap⟩ := mem_faceQuadruples.mp hqa
  obtain ⟨-, -, -, -, hb_trap⟩ := mem_faceQuadruples.mp hqb
  obtain ⟨p, hp⟩ := VTrap.carrier_nonempty _
  have hcar : (faceTrapOf W qa.1 qa.2.1 qa.2.2.1 qa.2.2.2 ha_trap).carrier =
      (faceTrapOf W qb.1 qb.2.1 qb.2.2.1 qb.2.2.2 hb_trap).carrier :=
    congrArg VTrap.carrier hab
  have hp' : p ∈
      (faceTrapOf W qb.1 qb.2.1 qb.2.2.1 qb.2.2.2 hb_trap).carrier := by
    rw [← hcar]
    exact hp
  obtain ⟨he1, he2, ha_eq, hb_eq⟩ :=
    eq_of_mem_faceTrap_carriers ha_trap hb_trap hp hp'
  have hqq : qa = qb :=
    Prod.ext he1 (Prod.ext he2 (Prod.ext ha_eq hb_eq))
  exact Subtype.ext hqq

/-- Every listed face cell is disjoint from every vertex wall. -/
theorem faceTrapList_disjoint_wallSet {W : Workspace}
    {T : VTrap} (hT : T ∈ faceTrapList W) {s : VSeg}
    (hs : s ∈ wallSet W) : Disjoint T.carrier s.carrier := by
  rw [mem_faceTrapList] at hT
  obtain ⟨e₁, e₂, a, b, hface, rfl⟩ := hT
  exact slabTrap_carrier_disjoint_wallSet_of_stripCond hface.2.1 s hs

/-- A free-space point off critical lines sits strictly between two
crossing edges that are consecutive and free at its abscissa. -/
theorem consecFreeAt_of_mem_freeSpace {W : Workspace} {p : plane}
    (hp : p ∈ W.freeSpace) (hx : p 0 ∉ critX W) :
    ∃ e₁ e₂, ConsecFreeAt W e₁ e₂ (p 0) ∧
      edgeY e₁ (p 0) < p 1 ∧ p 1 < edgeY e₂ (p 0) := by
  obtain ⟨e₁, he₁, e₂, he₂, hlt₁, hlt₂, hconsec⟩ :=
    exists_consecutive_edges_of_mem_freeSpace
      (fun v hv h => hx (mem_critX.mpr ⟨v, hv, h⟩)) hp
  have hlt := hlt₁.trans hlt₂
  have h₁₂ : e₁ ≠ e₂ := by
    rintro rfl
    exact hlt.false
  exact ⟨e₁, e₂, ⟨he₁, he₂, h₁₂, hlt, hconsec,
    p 1, mem_slice_of_mem_freeSpace hp, hlt₁, hlt₂⟩, hlt₁, hlt₂⟩

/-- A workspace edge strictly straddling `x` puts critical abscissas on both sides of `x`. -/
private theorem exists_critX_around_of_straddle {W : Workspace} {e : plane × plane} {x : ℝ}
    (he : e ∈ edges W) (hstr : e.1 0 < x ∧ x < e.2 0 ∨ e.2 0 < x ∧ x < e.1 0) :
    ∃ a ∈ critX W, ∃ b ∈ critX W, a < x ∧ x < b := by
  have hverts := mem_allVertices_of_mem_edges he
  have h1 : e.1 0 ∈ critX W := mem_critX.mpr ⟨e.1, hverts.1, rfl⟩
  have h2 : e.2 0 ∈ critX W := mem_critX.mpr ⟨e.2, hverts.2, rfl⟩
  exact hstr.elim (fun h => ⟨_, h1, _, h2, h⟩) (fun h => ⟨_, h2, _, h1, h⟩)

/-- A free-space point off critical lines lies in the carrier of some listed
face cell. -/
theorem mem_faceTrapList_carrier_of_notMem_critX {W : Workspace}
    {p : plane} (hp : p ∈ W.freeSpace) (hx : p 0 ∉ critX W) :
    ∃ T ∈ faceTrapList W, p ∈ T.carrier := by
  obtain ⟨e₁, e₂, hconsec, hlt₁, hlt₂⟩ :=
    consecFreeAt_of_mem_freeSpace hp hx
  have he₁ : e₁ ∈ crossingEdges W (p 0) := hconsec.1
  obtain ⟨he₁mem, hcross⟩ := mem_crossingEdges.mp he₁
  obtain ⟨a, ha, b, hb, hax, hxb⟩ := exists_critX_around_of_straddle he₁mem hcross
  obtain ⟨a', b', hslab, -, ha'x, hxb', -⟩ :=
    exists_isSlab_around ha hb hax hxb hx
  obtain ⟨a₀, b₀, hface, ha₀a, hbb₀⟩ :=
    consecFreeAt_exists_isFaceTrap hslab ha'x hxb' hconsec
  refine ⟨faceTrapOf W e₁ e₂ a₀ b₀ hface,
    mem_faceTrapList.mpr ⟨e₁, e₂, a₀, b₀, hface, rfl⟩, ?_⟩
  rw [mem_faceTrapOf_carrier hface]
  exact ⟨lt_of_le_of_lt ha₀a ha'x, lt_of_lt_of_le hxb' hbb₀, hlt₁, hlt₂⟩

/-- No height of a slice lies on its frontier. -/
private theorem notMem_frontier_slice {W : Workspace} {x y : ℝ} (hy : y ∈ slice W x) :
    y ∉ frontier (slice W x) := fun h =>
  Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (isOpen_slice W x)) h hy

/-- When no edge lies on the vertical line at `x`, every slice height
has a greatest frontier height strictly below it, and the open interval
between them lies in the slice. -/
theorem exists_max_frontier_lt {W : Workspace} {x y : ℝ}
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) (hy : y ∈ slice W x) :
    ∃ z ∈ frontier (slice W x), z < y ∧
      (∀ t ∈ frontier (slice W x), t < y → t ≤ z) ∧
      ∀ t, z < t → t < y → t ∈ slice W x := by
  obtain ⟨h₀, hh₀, hlt₀⟩ := exists_frontier_lt_of_mem_slice hy
  obtain ⟨z, ⟨hz, hzy⟩, hmax⟩ := Set.exists_max_image (frontier (slice W x) ∩ Iio y) id
    ((finite_frontier_slice W x hx).inter_of_left _) ⟨h₀, hh₀, hlt₀⟩
  refine ⟨z, hz, hzy, fun t ht hty => hmax t ⟨ht, hty⟩, fun t hzt hty => ?_⟩
  exact (mem_slice_iff_of_no_frontier_between
    (fun ht => (hmax t ⟨ht, hty⟩).not_gt hzt) (notMem_frontier_slice hy)
    fun h hh => ⟨fun hb => (hmax h ⟨hh, hb.2⟩).not_gt (hzt.trans hb.1),
      fun hb => (hb.1.trans hb.2).not_gt hty⟩).mpr hy

/-- When no edge lies on the vertical line at `x`, every slice height
has a least frontier height strictly above it, and the open interval
between them lies in the slice. -/
theorem exists_min_frontier_gt {W : Workspace} {x y : ℝ}
    (hx : ∀ e ∈ edges W, e.1 0 ≠ x ∨ e.2 0 ≠ x) (hy : y ∈ slice W x) :
    ∃ z ∈ frontier (slice W x), y < z ∧
      (∀ t ∈ frontier (slice W x), y < t → z ≤ t) ∧
      ∀ t, y < t → t < z → t ∈ slice W x := by
  obtain ⟨h₀, hh₀, hgt₀⟩ := exists_frontier_gt_of_mem_slice hy
  obtain ⟨z, ⟨hz, hyz⟩, hmin⟩ := Set.exists_min_image (frontier (slice W x) ∩ Ioi y) id
    ((finite_frontier_slice W x hx).inter_of_left _) ⟨h₀, hh₀, hgt₀⟩
  refine ⟨z, hz, hyz, fun t ht hyt => hmin t ⟨ht, hyt⟩, fun t hyt htz => ?_⟩
  exact (mem_slice_iff_of_no_frontier_between (notMem_frontier_slice hy)
    (fun ht => (hmin t ⟨ht, hyt⟩).not_gt htz)
    fun h hh => ⟨fun hb => (hmin h ⟨hh, hb.1⟩).not_gt (hb.2.trans htz),
      fun hb => (hb.1.trans hb.2).not_gt hyt⟩).mp hy

/-- A height outside a slice but approximable from inside lies on the
slice frontier. -/
theorem mem_frontier_slice_of_notMem {W : Workspace} {c h : ℝ}
    (hh : h ∉ slice W c)
    (hseq : ∀ ε : ℝ, 0 < ε → ∃ s ∈ slice W c, |s - h| < ε) :
    h ∈ frontier (slice W c) := by
  rw [frontier_eq_closure_inter_closure]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s, hs_mem, hs_lt⟩ := hseq ε hε
    refine ⟨s, hs_mem, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    exact hs_lt
  · exact subset_closure hh

/-- In general position, no workspace edge has both endpoints on the vertical line at `c`. -/
private theorem endpoint_ne_or_ne_of_gp {W : Workspace} (hGP : W.GeneralPosition) (c : ℝ) :
    ∀ e ∈ edges W, e.1 0 ≠ c ∨ e.2 0 ≠ c := fun _ he =>
  not_and_or.mp fun h => edge_x_ne_of_gp hGP he (h.1.trans h.2.symm)

/-- A frontier height off the vertex on a general-position critical line
lies on a strictly straddling edge. -/
theorem exists_straddle_of_mem_frontier {W : Workspace}
    (hGP : W.GeneralPosition) {c z : ℝ}
    (hz : z ∈ frontier (slice W c)) {v : plane}
    (hv : v ∈ W.allVertices) (hvc : v 0 = c) (hzne : z ≠ v 1) :
    ∃ e ∈ edges W, edgeY e c = z ∧
      (e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) := by
  obtain ⟨e, he, hz_eq, hbounds⟩ :=
    frontier_slice_subset W c (endpoint_ne_or_ne_of_gp hGP c) hz
  have hoff : ¬ (e.1 0 = c ∨ e.2 0 = c) := fun hend =>
    hzne (hz_eq.trans (edgeY_eq_snd_of_gp hGP he hv hvc hend))
  exact ⟨e, he, hz_eq.symm, straddle_of_closed_range hbounds
    (fun h => hoff (Or.inl h)) (fun h => hoff (Or.inr h))⟩

/-- Near `p 0`, every strict comparison between the height of an edge and `p 1` persists. -/
private theorem eventually_edgeY_comparisons (W : Workspace) (p : plane) :
    ∀ᶠ x in nhds (p 0), ∀ e ∈ edges W,
      (edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧ (p 1 < edgeY e (p 0) → p 1 < edgeY e x) := by
  classical
  have hcont : ∀ e : plane × plane,
      ContinuousAt (fun x : ℝ => edgeY e x) (p 0) := by
    intro e
    exact (continuous_edgeY e).continuousAt
  have hev : ∀ e ∈ (edges W).toFinset, ∀ᶠ x in nhds (p 0),
      (edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧
        (p 1 < edgeY e (p 0) → p 1 < edgeY e x) := by
    intro e _
    by_cases hlo : edgeY e (p 0) < p 1
    · filter_upwards
        [Filter.Tendsto.eventually_lt_const hlo (hcont e)] with x hx
      exact ⟨fun _ => hx, fun hcon => absurd hcon (not_lt_of_gt hlo)⟩
    · by_cases hhi : p 1 < edgeY e (p 0)
      · filter_upwards
          [Filter.Tendsto.eventually_const_lt hhi (hcont e)] with x hx
        exact ⟨fun hcon => absurd hcon hlo, fun _ => hx⟩
      · exact Filter.Eventually.of_forall fun x =>
          ⟨fun hcon => absurd hcon hlo, fun hcon => absurd hcon hhi⟩
  filter_upwards [(Finset.eventually_all _).mpr hev] with x hx e he
  exact hx e (List.mem_toFinset.mpr he)

/-- Nearby horizontal samples stay free and preserve both strict height comparisons. -/
private theorem eventually_free_sample {W : Workspace} {p : plane} (hp : p ∈ W.freeSpace) :
    ∀ᶠ x in nhds (p 0), (!₂[x, p 1] : plane) ∈ W.freeSpace ∧
      (∀ e ∈ edges W, edgeY e (p 0) < p 1 → edgeY e x < p 1) ∧
      ∀ e ∈ edges W, p 1 < edgeY e (p 0) → p 1 < edgeY e x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp W.isOpen_freeSpace p hp
  filter_upwards [Metric.ball_mem_nhds (p 0) hδ, eventually_edgeY_comparisons W p] with x hx he
  refine ⟨hball ?_, fun e h => (he e h).1, fun e h => (he e h).2⟩
  rw [Metric.mem_ball', dist_mkPoint]
  rwa [Metric.mem_ball', Real.dist_eq] at hx

/-- A free-space point has a nearby free sample to the right preserving
all strict edge-height comparisons. -/
theorem exists_sample_right {W : Workspace} {p : plane}
    (hp : p ∈ W.freeSpace) {eR : ℝ} (hR : p 0 < eR) :
    ∃ x₁ : ℝ, p 0 < x₁ ∧ x₁ < eR ∧ (!₂[x₁, p 1] : plane) ∈ W.freeSpace ∧
      (∀ e ∈ edges W, edgeY e (p 0) < p 1 → edgeY e x₁ < p 1) ∧
      ∀ e ∈ edges W, p 1 < edgeY e (p 0) → p 1 < edgeY e x₁ := by
  obtain ⟨x, hx, hsample⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hR)).and
    ((eventually_free_sample hp).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x, hx.1, hx.2, hsample⟩

/-- A free-space point has a nearby free sample to the left preserving
all strict edge-height comparisons. -/
theorem exists_sample_left {W : Workspace} {p : plane}
    (hp : p ∈ W.freeSpace) {d : ℝ} (hd : d < p 0) :
    ∃ x₀ : ℝ, d < x₀ ∧ x₀ < p 0 ∧ (!₂[x₀, p 1] : plane) ∈ W.freeSpace ∧
      (∀ e ∈ edges W, edgeY e (p 0) < p 1 → edgeY e x₀ < p 1) ∧
      ∀ e ∈ edges W, p 1 < edgeY e (p 0) → p 1 < edgeY e x₀ := by
  obtain ⟨x, hx, hsample⟩ := ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT hd)).and
    ((eventually_free_sample hp).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨x, hx.1, hx.2, hsample⟩

/-- A straddling edge at a slab's left end crosses at every interior
sample. -/
theorem mem_crossingEdges_of_straddle_right {W : Workspace} {c eR x₁ : ℝ}
    (hslab : IsSlab W c eR) (hc : c < x₁) (hxR : x₁ < eR)
    {e : plane × plane} (he : e ∈ edges W)
    (hstr : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) :
    e ∈ crossingEdges W x₁ :=
  mem_crossingEdges_of_straddle_of_slab (vertex_outside_of_isSlab hslab)
    (left_mem_Icc.mpr (hc.trans hxR).le) ⟨hc, hxR⟩ he hstr

/-- A straddling edge at a slab's right end crosses at every interior
sample. -/
theorem mem_crossingEdges_of_straddle_left {W : Workspace} {d c x₀ : ℝ}
    (hslab : IsSlab W d c) (hd : d < x₀) (hxc : x₀ < c)
    {e : plane × plane} (he : e ∈ edges W)
    (hstr : e.1 0 < c ∧ c < e.2 0 ∨ e.2 0 < c ∧ c < e.1 0) :
    e ∈ crossingEdges W x₀ :=
  mem_crossingEdges_of_straddle_of_slab (vertex_outside_of_isSlab hslab)
    (right_mem_Icc.mpr (hd.trans hxc).le) ⟨hd, hxc⟩ he hstr

/-- A crossing edge's closed x-range covers each slab endpoint. -/
theorem closed_range_of_mem_crossingEdges {W : Workspace} {a b x c : ℝ}
    (hslab : IsSlab W a b) (hax : a < x) (hxb : x < b)
    (hc : c = a ∨ c = b) {e : plane × plane}
    (he : e ∈ crossingEdges W x) :
    e.1 0 ≤ c ∧ c ≤ e.2 0 ∨ e.2 0 ≤ c ∧ c ≤ e.1 0 := by
  refine closed_range_of_mem_crossingEdges_of_slab (vertex_outside_of_isSlab hslab)
    ?_ ⟨hax, hxb⟩ he
  rcases hc with rfl | rfl
  · exact left_mem_Icc.mpr (hax.trans hxb).le
  · exact right_mem_Icc.mpr (hax.trans hxb).le

/-- In general position, take a free point `p` on the vertical line through a vertex `v`,
and workspace edges `e₀` and `e₀'` strictly straddling that line. Suppose the heights on
the line strictly between `e₀` and `p` and strictly between `p` and `e₀'` are free, and `v`
lies strictly below `e₀` or strictly above `e₀'`. If a slab has `p 0` in its closed range
and `x` strictly inside, and the point at `x` with the height of `p` is free, strictly above
`e₀` and strictly below `e₀'`, then these edges are consecutive and free at `x`. -/
private theorem consecFreeAt_extremal {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hv : v ∈ W.allVertices)
    (hvc : v 0 = p 0) (hp1 : p 1 ∈ slice W (p 0)) {e₀ e₀' : plane × plane}
    (hzint : ∀ t, edgeY e₀ (p 0) < t → t < p 1 → t ∈ slice W (p 0))
    (hz'int : ∀ t, p 1 < t → t < edgeY e₀' (p 0) → t ∈ slice W (p 0))
    (he₀ : e₀ ∈ edges W)
    (hstr₀ : e₀.1 0 < p 0 ∧ p 0 < e₀.2 0 ∨ e₀.2 0 < p 0 ∧ p 0 < e₀.1 0)
    (he₀' : e₀' ∈ edges W)
    (hstr₀' : e₀'.1 0 < p 0 ∧ p 0 < e₀'.2 0 ∨ e₀'.2 0 < p 0 ∧ p 0 < e₀'.1 0)
    (hvside : v 1 < edgeY e₀ (p 0) ∨ edgeY e₀' (p 0) < v 1)
    {a b x : ℝ} (hslab : IsSlab W a b) (hx : x ∈ Ioo a b)
    (hc : p 0 ∈ Icc a b) (hfree : p 1 ∈ slice W x)
    (hsign₀ : edgeY e₀ x < p 1) (hsign₀' : p 1 < edgeY e₀' x) :
    ConsecFreeAt W e₀ e₀' x := by
  have hout := vertex_outside_of_isSlab hslab
  have h₀ := mem_crossingEdges_of_straddle_of_slab hout hc hx he₀ hstr₀
  have h₀' := mem_crossingEdges_of_straddle_of_slab hout hc hx he₀' hstr₀'
  have hlt := hsign₀.trans hsign₀'
  refine ⟨h₀, h₀', ?_, hlt, ?_, p 1, hfree, hsign₀, hsign₀'⟩
  · rintro rfl
    exact hlt.false
  rintro e he ⟨hlow, hup⟩
  have he_mem := (mem_crossingEdges.mp he).1
  have hne₀ : e₀ ≠ e := by
    rintro rfl
    exact hlow.false
  have hne₀' : e ≠ e₀' := by
    rintro rfl
    exact hup.false
  have hle := edgeY_le_of_mem_Icc_of_slab hout hx h₀ he hne₀ hlow hc
  have hle' := edgeY_le_of_mem_Icc_of_slab hout hx he h₀' hne₀' hup hc
  have hoff : ¬ (e.1 0 = p 0 ∨ e.2 0 = p 0) := by
    intro hend
    rw [edgeY_eq_snd_of_gp hGP he_mem hv hvc hend] at hle hle'
    exact hvside.elim hle.not_gt hle'.not_gt
  have hstr := straddle_of_closed_range
    (closed_range_of_mem_crossingEdges_of_slab hout hc hx he)
    (fun h => hoff (Or.inl h)) (fun h => hoff (Or.inr h))
  have hnmem : edgeY e (p 0) ∉ slice W (p 0) :=
    Set.disjoint_left.mp (disjoint_boundary_freeSpace W)
      (mem_boundary_iff_exists_edge.mpr ⟨e, he_mem, mem_segment_of_straddle hstr rfl rfl⟩)
  rcases lt_trichotomy (edgeY e (p 0)) (p 1) with hcmp | hcmp | hcmp
  · exact hnmem (hzint _ (hle.lt_of_ne (edgeY_ne_of_straddle he₀ he_mem hne₀ hstr₀ hstr)) hcmp)
  · exact hnmem (hcmp ▸ hp1)
  · exact hnmem (hz'int _ hcmp
      (hle'.lt_of_ne (edgeY_ne_of_straddle he_mem he₀' hne₀' hstr hstr₀')))

private theorem mem_faceTrapList_carrier_or_wallSet_of_side
    {W : Workspace} (hGP : W.GeneralPosition) {p v : plane}
    (hp : p ∈ W.freeSpace) (hv : v ∈ W.allVertices) (hvc : v 0 = p 0)
    (hlt : v 1 < p 1 ∨ p 1 < v 1) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  have hx := endpoint_ne_or_ne_of_gp hGP (p 0)
  have hp1mem := mem_slice_of_mem_freeSpace hp
  obtain ⟨z, hz_mem, hzp, -, hzint⟩ := exists_max_frontier_lt hx hp1mem
  obtain ⟨z', hz'_mem, hz'p, -, hz'int⟩ := exists_min_frontier_gt hx hp1mem
  by_cases hvside : v 1 < z ∨ z' < v 1
  · have hzz' := hzp.trans hz'p
    obtain ⟨e₀, he₀, rfl, hstr₀⟩ := exists_straddle_of_mem_frontier hGP hz_mem hv hvc
      (hvside.elim ne_of_gt fun h => (hzz'.trans h).ne)
    obtain ⟨e₀', he₀', rfl, hstr₀'⟩ := exists_straddle_of_mem_frontier hGP hz'_mem hv hvc
      (hvside.elim (fun h => (h.trans hzz').ne') ne_of_lt)
    have hp0crit : p 0 ∈ critX W := mem_critX.mpr ⟨v, hv, hvc⟩
    obtain ⟨d, hd, r, hr, hdp, hpr⟩ := exists_critX_around_of_straddle he₀ hstr₀
    obtain ⟨a₁, hslabR, -⟩ := exists_isSlab_right hp0crit hr hpr
    obtain ⟨x₁, hp0x₁, hx₁a₁, hfree1, hlo1, hhi1⟩ := exists_sample_right hp hslabR.2.2.1
    have hextremal := fun {a b x : ℝ} => consecFreeAt_extremal (a := a) (b := b) (x := x)
      hGP hv hvc hp1mem hzint hz'int he₀ hstr₀ he₀' hstr₀' hvside
    obtain ⟨a₀, b₀, hface, ha₀lo, hb₀hi⟩ :=
      consecFreeAt_exists_isFaceTrap hslabR hp0x₁ hx₁a₁ (hextremal hslabR ⟨hp0x₁, hx₁a₁⟩
        (left_mem_Icc.mpr hslabR.2.2.1.le) hfree1 (hlo1 e₀ he₀ hzp) (hhi1 e₀' he₀' hz'p))
    rcases ha₀lo.eq_or_lt with rfl | ha₀lt
    · obtain ⟨b₁, hslabL, -⟩ := exists_isSlab_left hd hp0crit hdp
      obtain ⟨x₀, hb₁x₀, hx₀p0, hfree0, hlo0, hhi0⟩ := exists_sample_left hp hslabL.2.2.1
      refine (hface.1.2.2 b₁ hslabL x₀ hb₁x₀ hx₀p0 ⟨hextremal hslabL ⟨hb₁x₀, hx₀p0⟩
        (right_mem_Icc.mpr hslabL.2.2.1.le) hfree0 (hlo0 e₀ he₀ hzp) (hhi0 e₀' he₀' hz'p),
        fun v' hv' hv'0 => ?_⟩).elim
      rw [eq_of_x_eq_of_gp hGP hv' hv (hv'0.trans hvc.symm)]
      exact hvside.imp le_of_lt le_of_lt
    · exact Or.inl ⟨faceTrapOf W e₀ e₀' a₀ b₀ hface,
        mem_faceTrapList.mpr ⟨e₀, e₀', a₀, b₀, hface, rfl⟩,
        (mem_faceTrapOf_carrier hface).mpr
          ⟨ha₀lt, hslabR.2.2.1.trans_le hb₀hi, hzp, hz'p⟩⟩
  · obtain ⟨hzv, hzv'⟩ := not_or.mp hvside
    refine Or.inr (hlt.elim
      (fun h => exists_mem_wallSet_carrier_of_above hv hvc.symm h hp fun t hvt htp => ?_)
      (fun h => exists_mem_wallSet_carrier_of_below hv hvc.symm h hp fun t htp htv => ?_))
    · rw [hvc]
      exact hzint t ((not_lt.mp hzv).trans_lt hvt) htp
    · rw [hvc]
      exact hz'int t htp (htv.trans_le (not_lt.mp hzv'))

/-- In general position, a free-space point strictly above a vertex on
its critical line lies in the carrier of some listed face cell or on
some vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet_of_above {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hp : p ∈ W.freeSpace)
    (hv : v ∈ W.allVertices) (hvc : v 0 = p 0) (hlt : v 1 < p 1) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  exact mem_faceTrapList_carrier_or_wallSet_of_side hGP hp hv hvc (Or.inl hlt)

/-- In general position, a free-space point strictly below a vertex on
its critical line lies in the carrier of some listed face cell or on
some vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet_of_below {W : Workspace}
    (hGP : W.GeneralPosition) {p v : plane} (hp : p ∈ W.freeSpace)
    (hv : v ∈ W.allVertices) (hvc : v 0 = p 0) (hlt : p 1 < v 1) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  exact mem_faceTrapList_carrier_or_wallSet_of_side hGP hp hv hvc (Or.inr hlt)

/-- In general position, a free-space point on a critical line lies in
the carrier of some listed face cell or on some vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet_of_mem_critX {W : Workspace}
    (hGP : W.GeneralPosition) {p : plane} (hp : p ∈ W.freeSpace)
    (hc : p 0 ∈ critX W) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  obtain ⟨v, hv, hvc⟩ := mem_critX.mp hc
  have hne : p 1 ≠ v 1 := by
    intro heq
    have hpcoord := VerticalCells.mkPoint_eq_self p
    have hvcoord := VerticalCells.mkPoint_eq_self v
    rw [heq, ← hvc] at hpcoord
    have hpv : p = v := hpcoord.trans hvcoord.symm
    have hbound : p ∈ boundary W := by
      rw [hpv]
      exact mem_boundary_of_mem_allVertices hv
    exact Set.disjoint_left.mp (disjoint_boundary_freeSpace W) hbound hp
  rcases lt_trichotomy (p 1) (v 1) with hlt | heq | hgt
  · exact mem_faceTrapList_carrier_or_wallSet_of_below hGP hp hv hvc hlt
  · exact absurd heq hne
  · exact mem_faceTrapList_carrier_or_wallSet_of_above hGP hp hv hvc hgt

/-- In general position, every free-space point lies in a listed face
cell or on a vertex wall. -/
theorem mem_faceTrapList_carrier_or_wallSet {W : Workspace}
    (hGP : W.GeneralPosition) {p : plane} (hp : p ∈ W.freeSpace) :
    (∃ T ∈ faceTrapList W, p ∈ T.carrier) ∨
      ∃ s ∈ wallSet W, p ∈ s.carrier := by
  by_cases hc : p 0 ∈ critX W
  · exact mem_faceTrapList_carrier_or_wallSet_of_mem_critX hGP hp hc
  · exact Or.inl (mem_faceTrapList_carrier_of_notMem_critX hp hc)

/-- In general position, a face cell lies in free space. -/
theorem faceTrapOf_carrier_subset {W : Workspace}
    (hGP : W.GeneralPosition) {e₁ e₂ : plane × plane} {a b : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) :
    (faceTrapOf W e₁ e₂ a b h).carrier ⊆ W.freeSpace := by
  simp only [faceTrapOf]
  exact slabTrap_carrier_subset_of_stripCond hGP h.2.1

/-- The vertical decomposition of a general-position workspace: the
listed face cells together with the vertex walls. -/
noncomputable def verticalTrapDecomp (W : Workspace)
    (hGP : W.GeneralPosition) : TrapDecomp W.freeSpace where
  m := (faceTrapList W).length
  k := (wallList W).length
  trap := fun i => (faceTrapList W).get i
  wall := fun j => (wallList W).get j
  pairwise_disjoint := by
    intro a b hne
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change Disjoint ((faceTrapList W).get i).carrier
          ((faceTrapList W).get j).carrier
        have hij : i ≠ j := by
          rintro rfl
          exact hne rfl
        have hi := List.get_mem (faceTrapList W) i
        have hj := List.get_mem (faceTrapList W) j
        rw [mem_faceTrapList] at hi hj
        obtain ⟨e₁, e₂, a, b, h, heq₁⟩ := hi
        obtain ⟨e₁', e₂', a', b', h', heq₂⟩ := hj
        rw [heq₁, heq₂]
        refine faceTrapOf_carrier_disjoint h h' ?_
        rintro heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        have hcell : (faceTrapList W).get i = (faceTrapList W).get j := by
          rw [heq₁, heq₂]
        have hinj := (List.Nodup.get_inj_iff faceTrapList_nodup).mp hcell
        exact hij hinj
      | inr j =>
        change Disjoint ((faceTrapList W).get i).carrier
          ((wallList W).get j).carrier
        have hi : (faceTrapList W).get i ∈ faceTrapList W :=
          List.get_mem (faceTrapList W) i
        have hs : (wallList W).get j ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) j)
        exact faceTrapList_disjoint_wallSet hi hs
    | inr i =>
      cases b with
      | inl j =>
        change Disjoint ((wallList W).get i).carrier
          ((faceTrapList W).get j).carrier
        have hi : (faceTrapList W).get j ∈ faceTrapList W :=
          List.get_mem (faceTrapList W) j
        have hs : (wallList W).get i ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) i)
        exact (faceTrapList_disjoint_wallSet hi hs).symm
      | inr j =>
        change Disjoint ((wallList W).get i).carrier
          ((wallList W).get j).carrier
        have hij : i ≠ j := by
          rintro rfl
          exact hne rfl
        have hi : (wallList W).get i ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) i)
        have hj : (wallList W).get j ∈ wallSet W :=
          mem_wallList_iff.mp (List.get_mem (wallList W) j)
        have hst : (wallList W).get i ≠ (wallList W).get j := by
          rintro heq
          exact hij ((List.Nodup.get_inj_iff (wallList_nodup hGP)).mp heq)
        exact wallSet_disjoint hi hj hst
  iUnion_eq := by
    apply Set.ext
    intro p
    constructor
    · intro hp
      rw [Set.mem_union] at hp
      rcases hp with hp | hp
      · rw [Set.mem_iUnion] at hp
        obtain ⟨i, hpi⟩ := hp
        have hsub : ((faceTrapList W).get i).carrier ⊆ W.freeSpace := by
          have hi := List.get_mem (faceTrapList W) i
          rw [mem_faceTrapList] at hi
          obtain ⟨e₁, e₂, a, b, h, heq⟩ := hi
          rw [heq]
          exact faceTrapOf_carrier_subset hGP h
        exact hsub hpi
      · rw [Set.mem_iUnion] at hp
        obtain ⟨j, hpj⟩ := hp
        have hsub : ((wallList W).get j).carrier ⊆ W.freeSpace :=
          wallSet_carrier_subset (mem_wallList_iff.mp
            (List.get_mem (wallList W) j))
        exact hsub hpj
    · intro hp
      rcases mem_faceTrapList_carrier_or_wallSet hGP hp with
        ⟨T, hTmem, hpT⟩ | ⟨s, hs, hps⟩
      · obtain ⟨n, hn⟩ := List.mem_iff_get.mp hTmem
        rw [← hn] at hpT
        simp only [Set.mem_union, Set.mem_iUnion]
        exact Or.inl ⟨n, hpT⟩
      · have hsL : s ∈ wallList W := mem_wallList_iff.mpr hs
        obtain ⟨n, hn⟩ := List.mem_iff_get.mp hsL
        rw [← hn] at hps
        simp only [Set.mem_union, Set.mem_iUnion]
        exact Or.inr ⟨n, hps⟩

/-- There are at most `W.vertexCount` critical abscissas. -/
theorem length_critX_le (W : Workspace) :
    (critX W).length ≤ W.vertexCount := by
  rw [← length_allVertices]
  simp only [critX, List.length_insertionSort]
  calc ((W.allVertices.map fun v => v 0).dedup).length
        ≤ (W.allVertices.map fun v => v 0).length :=
          List.Sublist.length_le (List.dedup_sublist _)
      _ = W.allVertices.length := List.length_map _

/-- Each critical abscissa comes from a unique vertex in general position. -/
theorem existsUnique_vertex_of_mem_critX {W : Workspace}
    (hGP : W.GeneralPosition) {a : ℝ} (ha : a ∈ critX W) :
    ∃! v, v ∈ W.allVertices ∧ v 0 = a := by
  obtain ⟨v, hv, hxa⟩ := mem_critX.mp ha
  refine ⟨v, ⟨hv, hxa⟩, ?_⟩
  intro w hw
  obtain ⟨hwmem, hxw⟩ := hw
  exact eq_of_x_eq_of_gp hGP hwmem hv (hxw.trans hxa.symm)

/-- The face cell list has one entry per face quadruple. -/
theorem length_faceTrapList (W : Workspace) :
    (faceTrapList W).length = (faceQuadruples W).card := by
  simp only [faceTrapList, List.length_map, Finset.length_toList,
    Finset.card_attach]

/-- Let `c` lie in `[a, b]` and in `[a', b']`, with no vertex abscissa strictly inside
either interval. For two edges strictly straddling `c` and crossing at `x` in `(a, b)` and
at `x'` in `(a', b')`, a strict order at `x` also holds at `x'`. -/
private theorem edgeY_lt_of_adjacent_slab {W : Workspace} {a b a' b' c x x' : ℝ}
    (hslab : ∀ v ∈ W.allVertices, v 0 ≤ a ∨ b ≤ v 0)
    (hslab' : ∀ v ∈ W.allVertices, v 0 ≤ a' ∨ b' ≤ v 0)
    (hc : c ∈ Icc a b) (hc' : c ∈ Icc a' b') (hx : x ∈ Ioo a b) (hx' : x' ∈ Ioo a' b')
    {f g : plane × plane} (hf : f ∈ crossingEdges W x) (hg : g ∈ crossingEdges W x)
    (hf' : f ∈ crossingEdges W x') (hg' : g ∈ crossingEdges W x')
    (hsf : f.1 0 < c ∧ c < f.2 0 ∨ f.2 0 < c ∧ c < f.1 0)
    (hsg : g.1 0 < c ∧ c < g.2 0 ∨ g.2 0 < c ∧ c < g.1 0)
    (hlt : edgeY f x < edgeY g x) : edgeY f x' < edgeY g x' := by
  have hfg : f ≠ g := by
    rintro rfl
    exact hlt.false
  exact edgeY_lt_of_lt_on_Icc_of_slab hslab' hx' hf' hg' hc'
    ((edgeY_le_of_mem_Icc_of_slab hslab hx hf hg hfg hlt hc).lt_of_ne
      (edgeY_ne_of_straddle (mem_crossingEdges.mp hf).1 (mem_crossingEdges.mp hg).1
        hfg hsf hsg))

/-- In general position, at a strip start with a slab ending at `a`,
a vertex on the critical line either lies strictly between the two
strip edges there or coincides with one of their endpoints. -/
theorem startPair_straddle_or_incident {W : Workspace}
    (hGP : W.GeneralPosition) {e₁ e₂ : plane × plane} {a' a : ℝ}
    {v : plane} (h : StartPair W e₁ e₂ a) (hslab : IsSlab W a' a)
    (hv : v ∈ W.allVertices) (hvx : v 0 = a) :
    (edgeY e₁ a < v 1 ∧ v 1 < edgeY e₂ a) ∨
      v = e₁.1 ∨ v = e₁.2 ∨ v = e₂.1 ∨ v = e₂.2 := by
  obtain ⟨ha, ⟨b, hstrip⟩, hnomerge⟩ := h
  obtain ⟨a₁, hslabR, ha₁b⟩ := exists_isSlab_right ha hstrip.2.1 hstrip.2.2.1
  have ha'a : a' < a := hslab.2.2.1
  have haa₁ : a < a₁ := hslabR.2.2.1
  obtain ⟨ha'₀, hx₀a, -⟩ := midpoint_of_isSlab hslab
  obtain ⟨hax₁, hx₁a₁, hx₁nc⟩ := midpoint_of_isSlab hslabR
  obtain ⟨he₁₁, he₂₁, h₁₂, hltR, hconsecR, yR, hyRmem, hyRlo, hyRhi⟩ :=
    hstrip.2.2.2.1 _ hax₁ (hx₁a₁.trans_le ha₁b) hx₁nc
  have hslabL' := vertex_outside_of_isSlab hslab
  have hslabR' := vertex_outside_of_isSlab hslabR
  have haL : a ∈ Icc a' a := right_mem_Icc.mpr ha'a.le
  have haR : a ∈ Icc a a₁ := left_mem_Icc.mpr haa₁.le
  have he₁_edges : e₁ ∈ edges W := (mem_crossingEdges.mp he₁₁).1
  have he₂_edges : e₂ ∈ edges W := (mem_crossingEdges.mp he₂₁).1
  have hverts₁ := mem_allVertices_of_mem_edges he₁_edges
  have hverts₂ := mem_allVertices_of_mem_edges he₂_edges
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hstrad, hne1, hne2, hne3, hne4⟩ := hcon
  have hoff : ∀ w ∈ W.allVertices, v ≠ w → w 0 ≠ a := fun w hw hne h =>
    hne (eq_of_x_eq_of_gp hGP hv hw (hvx.trans h.symm))
  have hcrit : ∀ v' ∈ W.allVertices, v' 0 = a →
      v' 1 ≤ edgeY e₁ a ∨ edgeY e₂ a ≤ v' 1 := by
    intro v' hv' hx'
    rw [eq_of_x_eq_of_gp hGP hv' hv (hx'.trans hvx.symm)]
    by_contra hout
    simp only [not_or, not_le] at hout
    exact hstrad hout
  have hstr₁ := straddle_of_closed_range
    (closed_range_of_mem_crossingEdges_of_slab hslabR' haR ⟨hax₁, hx₁a₁⟩ he₁₁)
    (hoff _ hverts₁.1 hne1) (hoff _ hverts₁.2 hne2)
  have hstr₂ := straddle_of_closed_range
    (closed_range_of_mem_crossingEdges_of_slab hslabR' haR ⟨hax₁, hx₁a₁⟩ he₂₁)
    (hoff _ hverts₂.1 hne3) (hoff _ hverts₂.2 hne4)
  have he₁₀ : e₁ ∈ crossingEdges W ((a' + a) / 2) :=
    mem_crossingEdges_of_straddle_left hslab ha'₀ hx₀a he₁_edges hstr₁
  have he₂₀ : e₂ ∈ crossingEdges W ((a' + a) / 2) :=
    mem_crossingEdges_of_straddle_left hslab ha'₀ hx₀a he₂_edges hstr₂
  have hltL : edgeY e₁ ((a' + a) / 2) < edgeY e₂ ((a' + a) / 2) :=
    edgeY_lt_of_adjacent_slab hslabR' hslabL' haR haL ⟨hax₁, hx₁a₁⟩ ⟨ha'₀, hx₀a⟩
      he₁₁ he₂₁ he₁₀ he₂₀ hstr₁ hstr₂ hltR
  have hconsecL : ∀ e ∈ crossingEdges W ((a' + a) / 2),
      ¬ (edgeY e₁ ((a' + a) / 2) < edgeY e ((a' + a) / 2) ∧
        edgeY e ((a' + a) / 2) < edgeY e₂ ((a' + a) / 2)) := by
    rintro e he ⟨hlow, hup⟩
    have he_edges : e ∈ edges W := (mem_crossingEdges.mp he).1
    by_cases hend : e.1 0 = a ∨ e.2 0 = a
    · have hne_e1 : e₁ ≠ e := by
        rintro rfl
        exact hlow.false
      have hne_e2 : e ≠ e₂ := by
        rintro rfl
        exact hup.false
      have hle1 := edgeY_le_edgeY_right_of_slab ha'₀ hx₀a hslabL' he₁₀ he hne_e1 hlow
      have hle2 := edgeY_le_edgeY_right_of_slab ha'₀ hx₀a hslabL' he he₂₀ hne_e2 hup
      rw [edgeY_eq_snd_of_gp hGP he_edges hv hvx hend] at hle1 hle2
      exact hstrad
        ⟨hle1.lt_of_ne (vertex_ne_edgeY_of_straddle hv hvx he₁_edges hstr₁).symm,
          hle2.lt_of_ne (vertex_ne_edgeY_of_straddle hv hvx he₂_edges hstr₂)⟩
    · have hstr_e := straddle_of_closed_range
        (closed_range_of_mem_crossingEdges_of_slab hslabL' haL ⟨ha'₀, hx₀a⟩ he)
        (fun h => hend (Or.inl h)) (fun h => hend (Or.inr h))
      have he₁ : e ∈ crossingEdges W ((a + a₁) / 2) :=
        mem_crossingEdges_of_straddle_right hslabR hax₁ hx₁a₁ he_edges hstr_e
      exact hconsecR e he₁
        ⟨edgeY_lt_of_adjacent_slab hslabL' hslabR' haL haR ⟨ha'₀, hx₀a⟩ ⟨hax₁, hx₁a₁⟩
            he₁₀ he he₁₁ he₁ hstr₁ hstr_e hlow,
          edgeY_lt_of_adjacent_slab hslabL' hslabR' haL haR ⟨ha'₀, hx₀a⟩ ⟨hax₁, hx₁a₁⟩
            he he₂₀ he₁ he₂₁ hstr_e hstr₂ hup⟩
  have hslabM : ∀ v ∈ W.allVertices, v 0 ≤ a' ∨ v 0 = a ∨ a₁ ≤ v 0 :=
    vertex_outside_of_isSlab_pair hslab hslabR
  have h1ord : edgeY e₁ a' ≤ edgeY e₂ a' :=
    edgeY_le_edgeY_left_of_slab ha'₀ hx₀a hslabL' he₁₀ he₂₀ h₁₂ hltL
  have h2ord : edgeY e₁ a₁ ≤ edgeY e₂ a₁ :=
    edgeY_le_edgeY_right_of_slab hax₁ hx₁a₁ hslabR' he₁₁ he₂₁ h₁₂ hltR
  have hnd : edgeY e₁ a' < edgeY e₂ a' ∨ edgeY e₁ a₁ < edgeY e₂ a₁ :=
    edgeY_nondegenerate_of_between (lt_trans ha'a haa₁).ne h1ord h2ord
      hltL
  have hcarR : (!₂[(a + a₁) / 2, yR] : plane) ∈
      (slabTrap a' a₁ e₁ e₂ (lt_trans ha'a haa₁) h1ord h2ord hnd).carrier :=
    mem_slabTrap_carrier_mk (lt_trans ha'a hax₁) hx₁a₁ hyRlo hyRhi
  have hfreeR : (!₂[(a + a₁) / 2, yR] : plane) ∈ W.freeSpace :=
    mem_slice.mp hyRmem
  have hmem : ∃ q ∈ (slabTrap a' a₁ e₁ e₂ (lt_trans ha'a haa₁) h1ord h2ord
      hnd).carrier, q ∈ W.freeSpace := ⟨_, hcarR, hfreeR⟩
  have hsub : (slabTrap a' a₁ e₁ e₂ (lt_trans ha'a haa₁) h1ord h2ord
      hnd).carrier ⊆ W.freeSpace :=
    slabTrap_carrier_subset_of_merge hGP ha'a haa₁ hslabM ha'₀ hx₀a hax₁
      hx₁a₁ he₁₀ he₂₀ he₁₁ he₂₁ hconsecL hconsecR hcrit hmem
  have hfreeL : ∃ y ∈ slice W ((a' + a) / 2),
      edgeY e₁ ((a' + a) / 2) < y ∧ y < edgeY e₂ ((a' + a) / 2) :=
    exists_height_mem_slice_of_carrier_subset hsub ha'₀ (lt_trans hx₀a haa₁)
      hltL
  have hcL : ConsecFreeAt W e₁ e₂ ((a' + a) / 2) :=
    ⟨he₁₀, he₂₀, h₁₂, hltL, hconsecL, hfreeL⟩
  exact hnomerge a' hslab ((a' + a) / 2) ha'₀ hx₀a ⟨hcL, hcrit⟩

/-- Two consecutive-free pairs sharing the lower edge at a vertex-free
abscissa share the upper edge. -/
theorem consecFreeAt_upper_unique {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x)
    {f e₂ e₂' : plane × plane}
    (h : ConsecFreeAt W f e₂ x) (h' : ConsecFreeAt W f e₂' x) :
    e₂ = e₂' := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min h.2.2.2.1 h'.2.2.2.1)
  exact (consecFreeAt_pair_unique hv h h' hy1
    (lt_of_lt_of_le hy2 (min_le_left _ _)) hy1
    (lt_of_lt_of_le hy2 (min_le_right _ _))).2

/-- Two consecutive-free pairs sharing the upper edge at a vertex-free
abscissa share the lower edge. -/
theorem consecFreeAt_lower_unique {W : Workspace} {x : ℝ}
    (hv : ∀ v ∈ W.allVertices, v 0 ≠ x)
    {e₁ e₁' g : plane × plane}
    (h : ConsecFreeAt W e₁ g x) (h' : ConsecFreeAt W e₁' g x) :
    e₁ = e₁' := by
  obtain ⟨y, hy1, hy2⟩ := exists_between (max_lt h.2.2.2.1 h'.2.2.2.1)
  exact (consecFreeAt_pair_unique hv h h'
    (lt_of_le_of_lt (le_max_left _ _) hy1) hy2
    (lt_of_le_of_lt (le_max_right _ _) hy1) hy2).1

/-- Two maximal face strips from the same left abscissa straddling a
common height at that abscissa share both edges. -/
theorem eq_of_isFaceTrap_straddle {W : Workspace}
    {e₁ e₂ e₁' e₂' : plane × plane} {a b b' : ℝ} {y : ℝ}
    (h : IsFaceTrap W e₁ e₂ a b) (h' : IsFaceTrap W e₁' e₂' a b')
    (hlo : edgeY e₁ a < y) (hhi : y < edgeY e₂ a)
    (hlo' : edgeY e₁' a < y) (hhi' : y < edgeY e₂' a) :
    e₁ = e₁' ∧ e₂ = e₂' :=
  edges_eq_of_stripCond h.2.1 h'.2.1 h.1.1 le_rfl h.2.1.2.2.1 le_rfl h'.2.1.2.2.1
    hlo hhi hlo' hhi'

/-- Edge pairs that start a strip at `a`: both edges from `edges W` with
`StartPair` holding there. -/
noncomputable def startPairsAt (W : Workspace) (a : ℝ) :
    Finset ((plane × plane) × (plane × plane)) :=
  open Classical in
    ((edges W).toFinset ×ˢ (edges W).toFinset).filter
      fun p => StartPair W p.1 p.2 a

/-- Membership in `startPairsAt` unfolds to the edge and `StartPair`
conditions. -/
theorem mem_startPairsAt {W : Workspace} {a : ℝ}
    {p : (plane × plane) × (plane × plane)} :
    p ∈ startPairsAt W a ↔
      p.1 ∈ edges W ∧ p.2 ∈ edges W ∧ StartPair W p.1 p.2 a := by
  simp only [startPairsAt, Finset.mem_filter, Finset.mem_product,
    List.mem_toFinset, and_assoc]

/-- A start pair at the left end of a slab is consecutive and free at the
slab midpoint. -/
private theorem consecFreeAt_of_mem_startPairsAt {W : Workspace}
    {a a₁ : ℝ} (hslab : IsSlab W a a₁)
    {p : (plane × plane) × (plane × plane)} (hp : p ∈ startPairsAt W a) :
    ConsecFreeAt W p.1 p.2 ((a + a₁) / 2) := by
  obtain ⟨-, -, hstart⟩ := mem_startPairsAt.mp hp
  obtain ⟨b, hsc⟩ := hstart.2.1
  obtain ⟨-, hb, hab, hinter, -⟩ := hsc
  have ha₁b : a₁ ≤ b := le_of_not_gt fun hlt => hslab.2.2.2 b hb ⟨hab, hlt⟩
  obtain ⟨ham, hma₁, hm⟩ := midpoint_of_isSlab hslab
  exact hinter _ ham (hma₁.trans_le ha₁b) hm

/-- Face quadruples starting at `a` inject into the start pairs at `a` by
dropping the right endpoint. -/
theorem card_filter_faceQuadruples_le_startPairsAt (W : Workspace)
    (a : ℝ) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤
      (startPairsAt W a).card := by
  have hget : ∀ q ∈ ((faceQuadruples W).filter (fun q => q.2.2.1 = a)),
      q.1 ∈ edges W ∧ q.2.1 ∈ edges W ∧ q.2.2.1 = a ∧
        IsFaceTrap W q.1 q.2.1 a q.2.2.2 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqmem, hqa⟩ := hq
    obtain ⟨he₁, he₂, -, -, hface⟩ := mem_faceQuadruples.mp hqmem
    exact ⟨he₁, he₂, hqa, by rw [← hqa]; exact hface⟩
  have hmaps : Set.MapsTo
      (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => (q.1, q.2.1))
      ↑((faceQuadruples W).filter (fun q => q.2.2.1 = a))
      ↑(startPairsAt W a) := by
    intro q hq
    obtain ⟨he₁, he₂, -, hface⟩ := hget q (Finset.mem_coe.mp hq)
    rw [Finset.mem_coe, mem_startPairsAt]
    exact ⟨he₁, he₂, hface.1⟩
  have hinj : Set.InjOn
      (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => (q.1, q.2.1))
      ↑((faceQuadruples W).filter (fun q => q.2.2.1 = a)) := by
    intro q hq q' hq' heq
    obtain ⟨-, -, hqa, h1⟩ := hget q (Finset.mem_coe.mp hq)
    obtain ⟨-, -, hqa', hface'⟩ := hget q' (Finset.mem_coe.mp hq')
    rw [Prod.mk.injEq] at heq
    obtain ⟨heq₁, heq₂⟩ := heq
    have h2 : IsFaceTrap W q.1 q.2.1 a q'.2.2.2 := by
      rw [heq₁, heq₂]
      exact hface'
    have huniq : q.2.2.2 = q'.2.2.2 := isFaceTrap_unique_right h1 h2
    have hleft : q.2.2.1 = q'.2.2.1 := by rw [hqa, hqa']
    exact Prod.ext heq₁ (Prod.ext heq₂ (Prod.ext hleft huniq))
  exact Finset.card_le_card_of_injOn
    (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => (q.1, q.2.1))
    hmaps hinj

/-- Start pairs at the left end of a slab are determined by their lower
edge: at the midpoint sample the upper partner is unique. -/
private theorem injOn_fst_startPairsAt {W : Workspace} {a a₁ : ℝ}
    (hslab : IsSlab W a a₁) :
    Set.InjOn (fun p : (plane × plane) × (plane × plane) => p.1)
      ↑(startPairsAt W a) := by
  obtain ⟨ham, hma₁, -⟩ := midpoint_of_isSlab hslab
  have hv : ∀ v ∈ W.allVertices, v 0 ≠ (a + a₁) / 2 :=
    fun v hvmem => vertex_x_ne_of_slab ham hma₁
      (vertex_outside_of_isSlab hslab) hvmem
  intro p hp p' hp' heq
  have hc : ConsecFreeAt W p.1 p.2 ((a + a₁) / 2) :=
    consecFreeAt_of_mem_startPairsAt hslab hp
  have hc' : ConsecFreeAt W p'.1 p'.2 ((a + a₁) / 2) :=
    consecFreeAt_of_mem_startPairsAt hslab hp'
  have heq1 : p.1 = p'.1 := heq
  have hc'' : ConsecFreeAt W p.1 p'.2 ((a + a₁) / 2) := by
    rw [heq1]
    exact hc'
  have heq2 : p.2 = p'.2 := consecFreeAt_upper_unique hv hc hc''
  exact Prod.ext heq1 heq2

/-- Start pairs at the left end of a slab inject into the crossing edges at
the slab midpoint by taking the lower edge, so there are at most
`W.vertexCount` of them. -/
theorem card_startPairsAt_le_vertexCount {W : Workspace} {a a₁ : ℝ}
    (hslab : IsSlab W a a₁) :
    (startPairsAt W a).card ≤ W.vertexCount := by
  have hmaps : Set.MapsTo
      (fun p : (plane × plane) × (plane × plane) => p.1)
      ↑(startPairsAt W a)
      ↑((crossingEdges W ((a + a₁) / 2)).toFinset) := by
    intro p hp
    have hc : ConsecFreeAt W p.1 p.2 ((a + a₁) / 2) :=
      consecFreeAt_of_mem_startPairsAt hslab hp
    rw [Finset.mem_coe, List.mem_toFinset]
    exact hc.1
  calc (startPairsAt W a).card
      ≤ ((crossingEdges W ((a + a₁) / 2)).toFinset).card :=
        Finset.card_le_card_of_injOn
          (fun p : (plane × plane) × (plane × plane) => p.1) hmaps
          (injOn_fst_startPairsAt hslab)
    _ ≤ (crossingEdges W ((a + a₁) / 2)).length :=
        List.toFinset_card_le _
    _ ≤ (edges W).length := List.length_filter_le _ _
    _ = W.vertexCount := length_edges W

/-- The fiber of face quadruples over the left end of a slab is bounded by
the vertex count. -/
theorem card_filter_faceQuadruples_le_vertexCount {W : Workspace}
    {a a₁ : ℝ} (hslab : IsSlab W a a₁) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤
      W.vertexCount := by
  exact le_trans (card_filter_faceQuadruples_le_startPairsAt W a)
    (card_startPairsAt_le_vertexCount hslab)

/-- In a general-position workspace (distinct vertex abscissas), at most
five edge pairs start a strip at a critical abscissa with a slab on the left. -/
theorem card_startPairsAt_le_five {W : Workspace}
    (hGP : W.GeneralPosition) {a' a : ℝ}
    (hslabL : IsSlab W a' a) :
    (startPairsAt W a).card ≤ 5 := by
  obtain ⟨v, ⟨hvmem, hvx⟩, _⟩ :=
    existsUnique_vertex_of_mem_critX hGP hslabL.2.1
  rcases (startPairsAt W a).eq_empty_or_nonempty with hempty | hnonempty
  · rw [hempty]; simp
  obtain ⟨p₀, hp₀⟩ := hnonempty
  obtain ⟨-, -, hstart₀⟩ := mem_startPairsAt.mp hp₀
  obtain ⟨b₀, hb₀sc⟩ := hstart₀.2.1
  obtain ⟨a₁, hslabR, -⟩ :=
    exists_isSlab_right hslabL.2.1 hb₀sc.2.1 hb₀sc.2.2.1
  obtain ⟨ham, hma₁, -⟩ := midpoint_of_isSlab hslabR
  have hv : ∀ w ∈ W.allVertices, w 0 ≠ (a + a₁) / 2 :=
    fun w hwm => vertex_x_ne_of_slab ham hma₁
      (vertex_outside_of_isSlab hslabR) hwm
  have hmem_inc : ∀ e ∈ edges W, v = e.1 ∨ v = e.2 →
      e ∈ ((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset := by
    intro e he hinc
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    rcases hinc with h | h
    · exact ⟨he, Or.inl h.symm⟩
    · exact ⟨he, Or.inr h.symm⟩
  have hinc_card :
      (((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset).card ≤ 2 :=
    (List.toFinset_card_le _).trans (length_filter_incident_edges_le hGP v)
  set S₀ := (startPairsAt W a).filter
    (fun p => edgeY p.1 a < v 1 ∧ v 1 < edgeY p.2 a)
  set S₁ := (startPairsAt W a).filter
    (fun p => v = p.1.1 ∨ v = p.1.2)
  set S₂ := (startPairsAt W a).filter
    (fun p => v = p.2.1 ∨ v = p.2.2)
  have hsub : startPairsAt W a ⊆ S₀ ∪ S₁ ∪ S₂ := by
    intro p hp
    obtain ⟨-, -, hstart⟩ := mem_startPairsAt.mp hp
    rcases startPair_straddle_or_incident hGP hstart hslabL hvmem hvx with
      h | h | h | h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hp, h⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inl h⟩))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inr h⟩))))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inl h⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hp, Or.inr h⟩))
  have h0 : S₀.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp p' hp'
    obtain ⟨hpmem, hlo, hhi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpmem', hlo', hhi'⟩ := Finset.mem_filter.mp hp'
    obtain ⟨-, -, hstart⟩ := mem_startPairsAt.mp hpmem
    obtain ⟨-, -, hstart'⟩ := mem_startPairsAt.mp hpmem'
    obtain ⟨b, hb⟩ := exists_isFaceTrap_of_startPair hstart
    obtain ⟨b', hb'⟩ := exists_isFaceTrap_of_startPair hstart'
    obtain ⟨he1, he2⟩ :=
      eq_of_isFaceTrap_straddle hb hb' hlo hhi hlo' hhi'
    exact Prod.ext he1 he2
  have h1 : S₁.card ≤ 2 := by
    have hmaps : Set.MapsTo
        (fun p : (plane × plane) × (plane × plane) => p.1) ↑S₁
        ↑(((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset) := by
      intro p hp
      obtain ⟨hpmem, hinc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨he1, -, -⟩ := mem_startPairsAt.mp hpmem
      exact Finset.mem_coe.mpr (hmem_inc p.1 he1 hinc)
    have hinj : Set.InjOn
        (fun p : (plane × plane) × (plane × plane) => p.1) ↑S₁ :=
      (injOn_fst_startPairsAt hslabR).mono
        (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    calc S₁.card
        ≤ (((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 2 := hinc_card
  have h2 : S₂.card ≤ 2 := by
    have hmaps : Set.MapsTo
        (fun p : (plane × plane) × (plane × plane) => p.2) ↑S₂
        ↑(((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset) := by
      intro p hp
      obtain ⟨hpmem, hinc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨-, he2, -⟩ := mem_startPairsAt.mp hpmem
      exact Finset.mem_coe.mpr (hmem_inc p.2 he2 hinc)
    have hinj : Set.InjOn
        (fun p : (plane × plane) × (plane × plane) => p.2) ↑S₂ := by
      intro p hp p' hp' heq
      have hpmem := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
      have hpmem' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).1
      have hc := consecFreeAt_of_mem_startPairsAt hslabR hpmem
      have hc' := consecFreeAt_of_mem_startPairsAt hslabR hpmem'
      have heq2 : p.2 = p'.2 := heq
      have hc'' : ConsecFreeAt W p'.1 p.2 ((a + a₁) / 2) := by
        rw [heq2]
        exact hc'
      have heq1 : p.1 = p'.1 := consecFreeAt_lower_unique hv hc hc''
      exact Prod.ext heq1 heq2
    calc S₂.card
        ≤ (((edges W).filter (fun e => e.1 = v ∨ e.2 = v)).toFinset).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ ≤ 2 := hinc_card
  calc (startPairsAt W a).card
      ≤ (S₀ ∪ S₁ ∪ S₂).card := Finset.card_le_card hsub
    _ ≤ S₀.card + S₁.card + S₂.card := by
        have h01 := Finset.card_union_le S₀ S₁
        have h012 := Finset.card_union_le (S₀ ∪ S₁) S₂
        omega
    _ ≤ 5 := by omega

/-- In a general-position workspace (distinct vertex abscissas), at most
five face quadruples start at a critical abscissa with a slab on the left. -/
theorem card_filter_faceQuadruples_le_five {W : Workspace}
    (hGP : W.GeneralPosition) {a' a : ℝ}
    (hslabL : IsSlab W a' a) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤ 5 := by
  exact le_trans (card_filter_faceQuadruples_le_startPairsAt W a)
    (card_startPairsAt_le_five hGP hslabL)

/-- The face quadruple count is the sum of the fiber counts over the critical
abscissas, since every quadruple starts at a critical abscissa. -/
private theorem card_faceQuadruples_eq_sum_fiber (W : Workspace) :
    (faceQuadruples W).card =
      ∑ a ∈ (critX W).toFinset,
        ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card := by
  have hmaps : Set.MapsTo
      (fun q : (plane × plane) × (plane × plane) × ℝ × ℝ => q.2.2.1)
      ↑(faceQuadruples W) ↑((critX W).toFinset) := by
    intro q hq
    have hmem := (mem_faceQuadruples.mp hq).2.2.1
    exact List.mem_toFinset.mpr hmem
  exact Finset.card_eq_sum_card_fiberwise hmaps

/-- The fiber over any abscissa is bounded by the vertex count: on a
nonempty fiber the right slab comes from a member quadruple strip end. -/
private theorem card_fiber_le_vertexCount (W : Workspace) {a₀ : ℝ} :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a₀)).card ≤
      W.vertexCount := by
  by_cases hnonempty :
      ((faceQuadruples W).filter (fun q => q.2.2.1 = a₀)).Nonempty
  · obtain ⟨q, hq⟩ := hnonempty
    rw [Finset.mem_filter] at hq
    obtain ⟨hqmem, hqa⟩ := hq
    obtain ⟨-, -, -, -, hface⟩ := mem_faceQuadruples.mp hqmem
    rw [hqa] at hface
    obtain ⟨ha₀, hb', hlt, -, -⟩ := hface.2.1
    obtain ⟨a₁, hslab, -⟩ := exists_isSlab_right ha₀ hb' hlt
    exact card_filter_faceQuadruples_le_vertexCount hslab
  · rw [Finset.not_nonempty_iff_eq_empty.mp hnonempty]
    exact Nat.zero_le _

/-- In a general-position workspace, a fiber over a non-least critical
abscissa has at most five quadruples: a smaller critical abscissa
supplies the left slab. -/
private theorem card_fiber_le_five (W : Workspace)
    (hGP : W.GeneralPosition) {a₀ a : ℝ} (ha₀ : a₀ ∈ critX W)
    (ha : a ∈ critX W) (hlt : a₀ < a) :
    ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card ≤ 5 := by
  obtain ⟨a', hslab, -⟩ := exists_isSlab_left ha₀ ha hlt
  exact card_filter_faceQuadruples_le_five hGP hslab

/-- In a general-position workspace, the face quadruple count is at most
six times the vertex count: the least fiber uses the vertex bound, the
rest use five each, and critical abscissas number at most the vertices. -/
private theorem card_faceQuadruples_le (W : Workspace)
    (hGP : W.GeneralPosition) :
    (faceQuadruples W).card ≤ W.vertexCount + 5 * W.vertexCount := by
  rw [card_faceQuadruples_eq_sum_fiber W]
  by_cases hC : ((critX W).toFinset).Nonempty
  · obtain ⟨a₀, ha₀S, hmin⟩ := Finset.exists_min_image _ id hC
    have ha₀ : a₀ ∈ critX W := List.mem_toFinset.mp ha₀S
    have hsplit : ((faceQuadruples W).filter (fun q => q.2.2.1 = a₀)).card +
          ∑ x ∈ ((critX W).toFinset).erase a₀,
            ((faceQuadruples W).filter (fun q => q.2.2.1 = x)).card =
          ∑ a ∈ (critX W).toFinset,
            ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card :=
      Finset.add_sum_erase _
        (fun a => ((faceQuadruples W).filter (fun q => q.2.2.1 = a)).card)
        ha₀S
    have hle0 := card_fiber_le_vertexCount (a₀ := a₀) W
    have hrest : ∑ x ∈ ((critX W).toFinset).erase a₀,
          ((faceQuadruples W).filter (fun q => q.2.2.1 = x)).card ≤
          5 * W.vertexCount := by
      have hsum : ∑ x ∈ ((critX W).toFinset).erase a₀,
              ((faceQuadruples W).filter (fun q => q.2.2.1 = x)).card ≤
              (((critX W).toFinset).erase a₀).card * 5 := by
        apply Finset.sum_le_card_nsmul
        intro x hx
        rw [Finset.mem_erase] at hx
        have hxmem : x ∈ critX W := List.mem_toFinset.mp hx.2
        have hle : a₀ ≤ x := hmin x hx.2
        have hne : a₀ ≠ x := fun h => hx.1 h.symm
        have hlt : a₀ < x := lt_of_le_of_ne hle hne
        exact card_fiber_le_five W hGP ha₀ hxmem hlt
      have hcard : (((critX W).toFinset).erase a₀).card ≤ W.vertexCount :=
        Finset.card_erase_le.trans
          ((List.toFinset_card_le _).trans (length_critX_le W))
      omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simp

/-- The assembled decomposition of a general-position workspace has at
most eight cells per vertex. -/
theorem verticalTrapDecomp_card_le {W : Workspace}
    (hGP : W.GeneralPosition) :
    (verticalTrapDecomp W hGP).m + (verticalTrapDecomp W hGP).k ≤
      8 * W.vertexCount := by
  have hm : (verticalTrapDecomp W hGP).m = (faceTrapList W).length := rfl
  have hk : (verticalTrapDecomp W hGP).k = (wallList W).length := rfl
  rw [hm, length_faceTrapList W]
  have hfaces := card_faceQuadruples_le W hGP
  have hwalls := length_wallList_le W
  omega

/-- For general-position workspaces, the assembled cell count is bounded
by a uniform linear function of the vertex count. -/
theorem exists_uniform_card_le :
    ∃ K C : ℕ, ∀ (W : Workspace) (hGP : W.GeneralPosition),
      (verticalTrapDecomp W hGP).m + (verticalTrapDecomp W hGP).k ≤
        K * W.vertexCount + C :=
  ⟨8, 0, fun _ hGP => verticalTrapDecomp_card_le hGP⟩

end Cslib.Planning.MotionPlanning.VerticalDecomposition
