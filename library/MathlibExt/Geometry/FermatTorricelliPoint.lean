/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.FermatTorricelli
public import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FinCases

/-!
# The first isogonic center

At an interior Fermat point the three unit vertex directions sum to zero. If the vertices
on two of the rays are at distances `b` and `c`, the outward equilateral apex on their
side is at distance `b + c` along the negative of the third ray. This gives concurrence
without choosing coordinates or an orientation of the plane.
-/

@[expose] public section

namespace MathlibExt.Geometry.FermatTorricelliPointWanted

open EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private lemma radial_dist_sq (F : P) {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = -1 / 2) (a b : ℝ) :
    dist (a • u +ᵥ F) (b • v +ᵥ F) ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  rw [dist_eq_norm_vsub V, vadd_vsub_vadd_cancel_right, ← real_inner_self_eq_norm_sq]
  have hvu : ⟪v, u⟫ = -1 / 2 := by rwa [real_inner_comm]
  simp only [inner_sub_left, inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, hu, hv, huv, hvu]
  ring

private lemma unit_balance {u v w : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u, v⟫ = -1 / 2) (hvw : ⟪v, w⟫ = -1 / 2) (hwu : ⟪w, u⟫ = -1 / 2) :
    u + v + w = 0 := by
  have hvu : ⟪v, u⟫ = -1 / 2 := by rwa [real_inner_comm]
  have hwv : ⟪w, v⟫ = -1 / 2 := by rwa [real_inner_comm]
  have huw : ⟪u, w⟫ = -1 / 2 := by rwa [real_inner_comm]
  have h : ⟪u + v + w, u + v + w⟫ = 0 := by
    simp only [inner_add_left, inner_add_right]
    norm_num [real_inner_self_eq_norm_sq, hu, hv, hw, huv, hvu, hvw, hwv, hwu, huw]
  exact inner_self_eq_zero.mp h

/-- Strict betweenness of scalar parameters transports along the affine line through `F`. -/
private lemma radial_sbtw (F : P) {u : V} (hu : u ≠ 0) {a b c : ℝ}
    (hba : b < a) (hcb : c < b) : Sbtw ℝ (a • u +ᵥ F) (b • u +ᵥ F) (c • u +ᵥ F) := by
  have hne : F ≠ u +ᵥ F := fun h ↦ hu (by
    simpa only [vadd_vsub, vsub_self] using congrArg (fun p : P ↦ p -ᵥ F) h.symm)
  rw [← AffineMap.lineMap_vadd_apply, ← AffineMap.lineMap_vadd_apply,
    ← AffineMap.lineMap_vadd_apply, (AffineMap.lineMap_injective ℝ hne).sbtw_map_iff]
  exact (Sbtw.of_lt_of_lt hcb hba).symm

/-- In unit-ray coordinates, the line to the new equilateral apex crosses the opposite side
at parameter `-b*c/(b+c)` and contains the origin. -/
private lemma radial_apex (F : P) {u v w : V} {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : ⟪u, v⟫ = -1 / 2) (hvw : ⟪v, w⟫ = -1 / 2) (hwu : ⟪w, u⟫ = -1 / 2)
    (hn : a • u +ᵥ F ∉ line[ℝ, b • v +ᵥ F, c • w +ᵥ F]) :
    ∃ D : P, dist D (b • v +ᵥ F) = dist (b • v +ᵥ F) (c • w +ᵥ F) ∧
      dist D (c • w +ᵥ F) = dist (b • v +ᵥ F) (c • w +ᵥ F) ∧
      (line[ℝ, b • v +ᵥ F, c • w +ᵥ F]).SOppSide (a • u +ᵥ F) D ∧
      F ∈ line[ℝ, a • u +ᵥ F, D] := by
  refine ⟨(-(b + c)) • u +ᵥ F, ?_, ?_, ?_⟩
  · have h₁ := radial_dist_sq F hu hv huv (-(b + c)) b
    have h₂ := radial_dist_sq F hv hw hvw b c
    nlinarith [dist_nonneg (x := -(b + c) • u +ᵥ F) (y := b • v +ᵥ F),
      dist_nonneg (x := b • v +ᵥ F) (y := c • w +ᵥ F)]
  · have h₁ := radial_dist_sq F hu hw ((real_inner_comm _ _).trans hwu) (-(b + c)) c
    have h₂ := radial_dist_sq F hv hw hvw b c
    nlinarith [dist_nonneg (x := -(b + c) • u +ᵥ F) (y := c • w +ᵥ F),
      dist_nonneg (x := b • v +ᵥ F) (y := c • w +ᵥ F)]
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hbc := add_pos hb hc
  let d := b * c / (b + c)
  have hd : 0 < d := div_pos (mul_pos hb hc) hbc
  have hd' : d < b + c := by
    apply (div_lt_iff₀ hbc).2
    nlinarith [mul_pos hb hc, sq_nonneg b, sq_nonneg c]
  have hp : (-d) • u +ᵥ F ∈ line[ℝ, b • v +ᵥ F, c • w +ᵥ F] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨b / (b + c), ?_⟩
    have he : (1 - b / (b + c)) * b = d := by dsimp [d]; field_simp; ring
    have he' : b / (b + c) * c = d := by dsimp [d]; ring
    have hsum : v + w = -u := eq_neg_of_add_eq_zero_left (by
      rw [add_comm (v + w), ← add_assoc, unit_balance hu hv hw huv hvw hwu])
    rw [← AffineMap.lineMap_vadd, AffineMap.lineMap_apply_module, smul_smul, smul_smul,
      he, he', ← smul_add, hsum, smul_neg, neg_smul]
  refine ⟨(radial_sbtw F hu₀ (by linarith : -d < a) (neg_lt_neg hd')).sOppSide_of_notMem_of_mem
    hn hp, ?_⟩
  simpa only [zero_smul, zero_vadd] using
    (radial_sbtw F hu₀ ha (neg_lt_zero.mpr hbc)).wbtw.mem_affineSpan

private lemma cyclic_vertex_lt (s : Affine.Triangle ℝ P) (i : Fin 3)
    (hi : 2 * Real.pi / 3 ≤ ∠ (s.points (i + 1)) (s.points i) (s.points (i + 2))) :
    ∀ X, X ≠ s.points i → s.vertexDistanceSum (s.points i) < s.vertexDistanceSum X := by
  let e : Fin 3 ↪ Fin 3 := ⟨fun j ↦ i + j, fun _ _ ↦ add_left_cancel⟩
  let t : Affine.Triangle ℝ P := ⟨s.points ∘ e, s.independent.comp_embedding e⟩
  have hfirst : t.points 0 = s.points i := congrArg s.points (add_zero i)
  have he (X : P) : t.vertexDistanceSum X = s.vertexDistanceSum X := by
    let d (j : Fin 3) := dist X (s.points j)
    change d (i + 0) + d (i + 1) + d (i + 2) = d 0 + d 1 + d 2
    fin_cases i
    · rfl
    · change d 1 + d 2 + d 0 = d 0 + d 1 + d 2
      ac_rfl
    · change d 2 + d 0 + d 1 = d 0 + d 1 + d 2
      ac_rfl
  have ht := t.vertexDistanceSum_first_lt_iff_angle_ge_two_pi_over_three.mpr (by
    change 2 * Real.pi / 3 ≤ ∠ (s.points (i + 1)) (s.points (i + 0)) (s.points (i + 2))
    simpa only [add_zero] using hi)
  simpa only [he, hfirst] using ht

private lemma exists_outward_apices (s : Affine.Triangle ℝ P) (F : P)
    (hang : ∀ i : Fin 3, ∠ (s.points i) F (s.points (i + 1)) = 2 * Real.pi / 3) :
    ∃ apex : Fin 3 → P,
      (∀ i, dist (apex i) (s.points (i + 1)) = dist (s.points (i + 1)) (s.points (i + 2)) ∧
        dist (apex i) (s.points (i + 2)) = dist (s.points (i + 1)) (s.points (i + 2)) ∧
        (line[ℝ, s.points (i + 1), s.points (i + 2)]).SOppSide (s.points i) (apex i)) ∧
      (∀ X, (∀ i, X ∈ line[ℝ, s.points i, apex i]) ↔ X = F) := by
  let u (i : Fin 3) := NormedSpace.normalize (s.points i -ᵥ F : V)
  let r (i : Fin 3) := ‖(s.points i -ᵥ F : V)‖
  have hr (i) : 0 < r i := by
    apply norm_pos_iff.mpr
    apply vsub_ne_zero.mpr
    intro h
    have he := hang i
    rw [h] at he
    simp only [EuclideanGeometry.angle, vsub_self, InnerProductGeometry.angle_zero_left] at he
    linarith [Real.pi_pos]
  have hu (i) : ‖u i‖ = 1 := NormedSpace.norm_normalize (norm_pos_iff.mp (hr i))
  have huv (i) : ⟪u i, u (i + 1)⟫ = -1 / 2 := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (hu i) (hu (i + 1))]
    simp only [u, InnerProductGeometry.angle_normalize_left,
      InnerProductGeometry.angle_normalize_right]
    change Real.cos (∠ (s.points i) F (s.points (i + 1))) = _
    rw [hang i, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hp (i) : r i • u i +ᵥ F = s.points i := by
    rw [show r i • u i = (s.points i -ᵥ F : V) from NormedSpace.norm_smul_normalize _, vsub_vadd]
  have hnc {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
    (affineIndependent_iff_not_collinear_of_ne (k := ℝ) (p := s.points) hij hik hjk).mp
      s.independent
  have oneApex (i : Fin 3) : ∃ D : P,
      dist D (s.points (i + 1)) = dist (s.points (i + 1)) (s.points (i + 2)) ∧
      dist D (s.points (i + 2)) = dist (s.points (i + 1)) (s.points (i + 2)) ∧
      (line[ℝ, s.points (i + 1), s.points (i + 2)]).SOppSide (s.points i) D ∧
      F ∈ line[ℝ, s.points i, D] := by
    have hstep : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i := by decide
    have hdiff : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
    have hn : s.points i ∉ line[ℝ, s.points (i + 1), s.points (i + 2)] := fun h ↦
      hnc (hdiff i).1 (hdiff i).2.1 (hdiff i).2.2 (collinear_triple_of_mem_affineSpan_pair h
        (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..))
    simpa only [hp] using radial_apex F (hr i) (hr (i + 1)) (hr (i + 2)) (hu i) (hu (i + 1))
      (hu (i + 2)) (huv i) (by simpa only [(hstep i).1] using huv (i + 1))
      (by simpa only [(hstep i).2] using huv (i + 2)) (by simpa only [hp] using hn)
  choose apex h₁ h₂ hside hF using oneApex
  refine ⟨apex, fun i ↦ ⟨h₁ i, h₂ i, hside i⟩, fun X ↦ ⟨fun hX ↦ ?_, fun h ↦ h ▸ hF⟩⟩
  by_contra hne
  have hall (i) : s.points i ∈ line[ℝ, X, F] := by
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (hX i) (hF i) hne]
    exact left_mem_affineSpan_pair ..
  exact hnc (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)
    (collinear_triple_of_mem_affineSpan_pair (hall 0) (hall 1) (hall 2))

/-- **The Fermat–Torricelli point.** For a nondegenerate triangle in a real Euclidean affine
plane, if every vertex angle is below `2 * Real.pi / 3`, the sum of distances to the vertices
has a unique global minimizer. It lies in the triangle's interior, subtends three angles of
`2 * Real.pi / 3`, and is the first isogonic center: the unique common point of the lines from
each vertex to the outward equilateral apex on the opposite side. Outward means strictly on
the opposite side of that side's affine line from the remaining vertex.

If a vertex angle is at least `2 * Real.pi / 3`, that vertex strictly minimizes the sum of
distances among all other points, including when the angle equals the threshold. At most one
vertex angle reaches the threshold, and these cases exhaust all triangles.

The indices of `v = ![A, B, C]` are in `Fin 3`, so addition cycles through the vertices.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §§352 and 355, pp. 218–222,
https://archive.org/details/bwb_P9-AFM-481; Boris S. Mordukhovich and Nguyen Mau Nam,
*The Fermat–Torricelli problem and Weiszfeld's algorithm in the light of convex analysis*,
Journal of Applied and Numerical Optimization 1 (2019), 205–215, Propositions 2.3 and 2.6
and Example 2.2, https://doi.org/10.23952/jano.1.2019.3.02; Wikipedia, *Fermat point*,
https://en.wikipedia.org/w/index.php?title=Fermat_point&oldid=1362724695. -/
theorem fermatTorricelliPoint_wanted
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (hdim : Module.finrank ℝ V = 2) (A B C : P)
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    let v : Fin 3 → P := ![A, B, C]
    let f : P → ℝ := (⟨v, hABC⟩ : Affine.Triangle ℝ P).vertexDistanceSum
    let θ : ℝ := 2 * Real.pi / 3
    let α : Fin 3 → ℝ := fun i => ∠ (v (i + 1)) (v i) (v (i + 2))
    ((∀ i, α i < θ) → ∃ F : P,
      IsMinOn f Set.univ F ∧
      (∀ X, IsMinOn f Set.univ X → X = F) ∧
      F ∈ (⟨v, hABC⟩ : Affine.Triangle ℝ P).interior ∧
      (∀ i, ∠ (v i) F (v (i + 1)) = θ) ∧
      ∃ apex : Fin 3 → P,
        (∀ i,
          dist (apex i) (v (i + 1)) = dist (v (i + 1)) (v (i + 2)) ∧
          dist (apex i) (v (i + 2)) = dist (v (i + 1)) (v (i + 2)) ∧
          (affineSpan ℝ {v (i + 1), v (i + 2)}).SOppSide (v i) (apex i)) ∧
        (∀ X, (∀ i, X ∈ affineSpan ℝ {v i, apex i}) ↔ X = F)) ∧
    (∀ i, θ ≤ α i → ∀ X, X ≠ v i → f (v i) < f X) ∧
    (∀ i j, θ ≤ α i → θ ≤ α j → i = j) ∧
    ((∀ i, α i < θ) ∨ ∃ i, θ ≤ α i) := by
  let _ : Fact (Module.finrank ℝ V = 2) := ⟨hdim⟩
  let s : Affine.Triangle ℝ P := ⟨![A, B, C], hABC⟩
  dsimp only
  refine ⟨?_, cyclic_vertex_lt s, ?_, ?_⟩
  · intro h
    obtain ⟨F, ⟨hmin, hint, h₀, h₁, h₂⟩, _⟩ :=
      s.existsUnique_fermatTorricelli_of_angles_lt (h 0) (h 1) (h 2)
    obtain ⟨M, _, hM⟩ := s.existsUnique_vertexDistanceSum_minimizer
    have hang (i : Fin 3) : ∠ (s.points i) F (s.points (i + 1)) = 2 * Real.pi / 3 := by
      fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
    refine ⟨F, fun X _ ↦ hmin X, ?_, hint, hang, exists_outward_apices s F hang⟩
    intro X hX
    exact (hM X (fun Y ↦ hX (Set.mem_univ Y))).trans (hM F hmin).symm
  · intro i j hi hj
    by_contra hne
    have hne' := s.independent.injective.ne hne
    exact (cyclic_vertex_lt s i hi _ hne'.symm).not_gt (cyclic_vertex_lt s j hj _ hne')
  · by_cases h : ∀ i : Fin 3, ∠ (s.points (i + 1)) (s.points i) (s.points (i + 2)) < 2 * Real.pi / 3
    · exact Or.inl h
    · push Not at h
      exact Or.inr h

end MathlibExt.Geometry.FermatTorricelliPointWanted
