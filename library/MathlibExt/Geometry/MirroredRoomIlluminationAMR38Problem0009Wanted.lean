/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Mirrored polygonal rooms not lit from every point (Geometry Junkyard)

D. Eppstein, The Geometry Junkyard: Open Problems, mirrored room illumination: the old open problem
of, given a polygon in which all sides are perfect mirrors, and a point source of light, whether the
entire polygon will be lit up (the answer is no if smooth curves are allowed).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

namespace MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted

/-!
Source: D. Eppstein, The Geometry Junkyard: Open Problems, item 'Mirrored room illumination'.
UnsolvedMath record UM-03900009 (`AMR-038-0009`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The item links C. Piatko's summary (comp.theory, 6 March 1990,
https://ics.uci.edu/~eppstein/junkyard/mirror.html) of the two precise problems as J. O'Rourke,
Art Gallery Theorems and Algorithms (1987), pp. 265-266, states them: for a polygon whose edges are
perfect mirrors, is there always at least one interior point from which it is completely
illuminable by a point light, and is it always illuminable from each of its points, assuming that
a light ray is absorbed if it hits a vertex? Only the second question is stated here (Tokarsky
answered it); the first is open and is the legacy entry
`OpenConjectures/Combinatorics/IsEveryPolygonalRoomInThePlaneIlluminableFromSomePoint`.

`WantedExt` cannot import `OpenConjectures` (`lakefile.toml` and `scripts/checks/check_health.sh` allow
only `MathlibExt`, `CSLibExt` and `PhyslibExt`), and the repository's polygonal-room and light-path
definitions exist only in the legacy (non-`module`) entry
`OpenConjectures/Combinatorics/IsEveryPolygonalRoomInThePlaneIlluminableFromSomePoint` (Straus's
open 'from some point' question). The definitions below (`Plane`, `cyclicSucc`, `wallSegment`,
`PolygonalRoom`, `lineThrough`, `IsWallTangentAt`, `unitDirection`, `reflectInLine`, the path index
helpers, `LightPath`, `Illuminates`) are copies with the same names and bodies, as
`MathlibExt.Analysis.SeveralComplexVariablesShared` repeats OpenConjectures definitions; the legacy
file's lemma `cyclicSucc_ne_self` is not copied (statements only). A room is a simple polygon's open
interior; a light path has straight legs in the open interior and reflects specularly at points
where the wall is locally straight, so light reaching a corner is absorbed, the usual convention.
Source and target range over the open floor, where Tokarsky's points lie; the room is lit up from
the source when every floor point is illuminated.
-/

/-!
### The room and the refutation

`everyPointIlluminatesEveryPoint_refuted` exhibits a rectilinear room. Its floor is the interior
of the union of the 19 closed unit squares whose lower left corners are listed in `cellSet`; the
boundary is one simple polygon with 36 unit walls and 34 corners (`room`, built from the squares
by `PolygonalRoom`'s fields), and the two floor points are `(0, 0)` and `(4, 0)`, where four
squares meet. The proof is an unfolding argument, in the following steps.

* The room has three properties (`Hyp`, shown for `room` in `hyp_room`). A locally straight wall
  point lies on a horizontal or a vertical line with an integer coordinate (`tangent`). An integer
  point `(a, b)` with `a` or `b` odd is not on the open floor (`not_inside`) and is not a locally
  straight wall point (`no_tangent`): it is outside the room or a corner of the polygon.
* Reflecting a light path in axis-parallel integer walls keeps the path on one straight line
  whose copies of the points have the form `±x + 2m` in each coordinate (`unfolds`). A path from
  `(pa, pb)` with `pa` and `pb` even that ends at `(qa, qb)` with `qa` and `qb` even is
  therefore, after unfolding, a straight segment with `s * c₀ = 2a` and `s * c₁ = 2b` for integers
  `a`, `b` (`no_path_aux`).
* Dividing `(a, b)` by the gcd `g` gives a primitive vector `(a', b')`, not both even
  (`primitive_part`). The point at distance `s / (2 g)` along the unfolded segment is an integer
  point with an odd coordinate, strictly between the two ends. It lies either in the interior of
  a leg, which is on the open floor, or at a reflection point, which is a locally straight wall
  point; each contradicts the previous steps (`lattice_hit`).

The corners of the polygon are where light is absorbed, because `LightPath` only reflects at
locally straight wall points. No `native_decide` and no custom axioms are used: the finite checks
(connectedness of the squares by a breadth-first search, the walls and corners of the room) are
`decide` on lists of integers.
-/

noncomputable section


/-- The Euclidean plane in which the polygonal room lies. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The next index in a finite cyclic ordering. -/
def cyclicSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The closed side beginning at vertex `i` of a cyclic vertex list. -/
def wallSegment {n : ℕ} (v : Fin n → Plane) (i : Fin n) : Set Plane :=
  segment ℝ (v i) (v (cyclicSucc i))

/-- A bounded, connected, regular open planar region whose frontier is one
simple finite polygonal cycle. The closure is the physical room, while
`inside` is the open floor area. Redundant collinear subdivision vertices are
allowed and do not affect the geometric definitions below. -/
structure PolygonalRoom where
  /-- The number of sides (equivalently, of listed vertices) of the boundary polygon. -/
  sideCount : ℕ
  atLeastThree : 3 ≤ sideCount
  /-- The vertices of the boundary polygon, in cyclic order. -/
  vertex : Fin sideCount → Plane
  vertex_injective : Function.Injective vertex
  /-- The open floor area of the room, whose frontier is the boundary polygon. -/
  inside : Set Plane
  inside_isOpen : IsOpen inside
  inside_nonempty : inside.Nonempty
  inside_preconnected : IsPreconnected inside
  inside_bounded : Bornology.IsBounded inside
  regular_inside : interior (closure inside) = inside
  frontier_eq_walls :
    frontier inside = {p | ∃ i : Fin sideCount, p ∈ wallSegment vertex i}
  walls_meet_only_at_shared_endpoints :
    ∀ i j : Fin sideCount, i ≠ j →
      wallSegment vertex i ∩ wallSegment vertex j ⊆
        ({vertex i, vertex (cyclicSucc i)} : Set Plane) ∩
          ({vertex j, vertex (cyclicSucc j)} : Set Plane)

/-- The physical room, including its mirrored walls. -/
def PolygonalRoom.closedRoom (R : PolygonalRoom) : Set Plane :=
  closure R.inside

/-- The affine line through `p` in the nonzero direction `direction`. -/
def lineThrough (p direction : Plane) : Set Plane :=
  {q | ∃ t : ℝ, q = p + t • direction}

/-- `direction` is a tangent to a geometrically smooth point of the mirrored
boundary. This is stated using the local frontier itself, rather than a chosen
side in a polygonal presentation, so subdividing a straight wall does not
change which reflections are admitted. -/
def IsWallTangentAt (R : PolygonalRoom) (p direction : Plane) : Prop :=
  direction ≠ 0 ∧ p ∈ frontier R.inside ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : Plane, dist q p < ε →
      (q ∈ frontier R.inside ↔ q ∈ lineThrough p direction)

/-- The unit direction from `a` to `b`; light paths only use this when
`a ≠ b`. -/
def unitDirection (a b : Plane) : Plane :=
  (‖b - a‖)⁻¹ • (b - a)

/-- Orthogonal reflection of `velocity` in the line spanned by the nonzero
vector `wallDirection`. -/
def reflectInLine (wallDirection velocity : Plane) : Plane :=
  (2 * (inner ℝ velocity wallDirection / inner ℝ wallDirection wallDirection)) •
      wallDirection - velocity

/-- The first point index in a path having `n` reflection points. -/
def pathFirst (n : ℕ) : Fin (n + 2) := ⟨0, by omega⟩

/-- The final point index in a path having `n` reflection points. -/
def pathLast (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- The initial endpoint index of a leg of a finite light path. -/
def legStart {n : ℕ} (i : Fin (n + 1)) : Fin (n + 2) :=
  ⟨i.val, by omega⟩

/-- The terminal endpoint index of a leg of a finite light path. -/
def legFinish {n : ℕ} (i : Fin (n + 1)) : Fin (n + 2) :=
  ⟨i.val + 1, by omega⟩

/-- The point immediately before reflection number `i`. -/
def beforeReflection {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  ⟨i.val, by omega⟩

/-- Reflection point number `i`. -/
def atReflection {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  ⟨i.val + 1, by omega⟩

/-- The point immediately after reflection number `i`. -/
def afterReflection {n : ℕ} (i : Fin n) : Fin (n + 2) :=
  ⟨i.val + 2, by omega⟩

/-- A finite optical path from `source` to `target`. Its open straight legs
stay in the room's interior, every intermediate point is a locally straight
point of the mirrored frontier, and each change of direction is the specular
reflection in that local tangent line. -/
structure LightPath (R : PolygonalRoom) (source target : Plane) where
  /-- The number of reflection points of the path. -/
  reflectionCount : ℕ
  /-- The points of the path in order: the source, the reflection points, and the target. -/
  point : Fin (reflectionCount + 2) → Plane
  /-- For each reflection, a direction of the wall's tangent line at the reflection point. -/
  reflectionTangent : Fin reflectionCount → Plane
  starts_at_source : point (pathFirst reflectionCount) = source
  ends_at_target : point (pathLast reflectionCount) = target
  leg_nondegenerate :
    ∀ i : Fin (reflectionCount + 1),
      point (legStart i) ≠ point (legFinish i)
  open_legs_inside :
    ∀ i : Fin (reflectionCount + 1),
      openSegment ℝ (point (legStart i)) (point (legFinish i)) ⊆ R.inside
  reflections_on_smooth_walls :
    ∀ i : Fin reflectionCount,
      IsWallTangentAt R (point (atReflection i)) (reflectionTangent i)
  specular_law :
    ∀ i : Fin reflectionCount,
      unitDirection (point (atReflection i)) (point (afterReflection i)) =
        reflectInLine (reflectionTangent i)
          (unitDirection (point (beforeReflection i)) (point (atReflection i)))

/-- A target is illuminated when it is the source itself or is joined to the
source by a finite light path with any finite number of reflections. -/
def Illuminates (R : PolygonalRoom) (source target : Plane) : Prop :=
  source = target ∨ Nonempty (LightPath R source target)

/-- The illumination question as posed (Geometry Junkyard, mirrored room illumination): in every
polygonal room with perfectly mirrored walls, a point light source at any point of the open floor
lights up every point of the floor. -/
def everyPointIlluminatesEveryPoint : Prop :=
  ∀ R : PolygonalRoom, ∀ source ∈ R.inside, ∀ target ∈ R.inside, Illuminates R source target


/-! ### Coordinates -/

private def mk (a b : ℝ) : Plane := !₂[a, b]

@[simp] private lemma mk_zero (a b : ℝ) : (mk a b) 0 = a := rfl
@[simp] private lemma mk_one (a b : ℝ) : (mk a b) 1 = b := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private lemma norm_sq' (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]
  simp [Fin.sum_univ_two]

private lemma inner_coord (v w : Plane) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma reflect_h (d v : Plane) (h1 : d 1 = 0) (h0 : d 0 ≠ 0) :
    reflectInLine d v = mk (v 0) (-(v 1)) := by
  unfold reflectInLine
  rw [inner_coord, inner_coord]
  apply plane_ext
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mk_zero, h1]
    field_simp
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mk_one, h1]
    ring

private lemma reflect_v (d v : Plane) (h0 : d 0 = 0) (h1 : d 1 ≠ 0) :
    reflectInLine d v = mk (-(v 0)) (v 1) := by
  unfold reflectInLine
  rw [inner_coord, inner_coord]
  apply plane_ext
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mk_zero, h0]
    ring
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mk_one, h0]
    field_simp
    ring

private lemma unitDirection_coord0 (a b : Plane) : unitDirection a b 0 =
    (‖b - a‖)⁻¹ * (b 0 - a 0) := by
  simp [unitDirection]

private lemma unitDirection_coord1 (a b : Plane) : unitDirection a b 1 =
    (‖b - a‖)⁻¹ * (b 1 - a 1) := by
  simp [unitDirection]


/-! ### The blocking argument -/

/-- What the room has to provide for the unfolding argument. -/
private structure Hyp (R : PolygonalRoom) : Prop where
  tangent : ∀ p d, IsWallTangentAt R p d →
    (d 1 = 0 ∧ ∃ k : ℤ, p 1 = k) ∨ (d 0 = 0 ∧ ∃ k : ℤ, p 0 = k)
  not_inside : ∀ a b : ℤ, ¬ (Even a ∧ Even b) → mk a b ∉ R.inside
  no_tangent : ∀ a b : ℤ, ¬ (Even a ∧ Even b) → ∀ d, ¬ IsWallTangentAt R (mk a b) d

private lemma half_step (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (pa qa : ℤ) (hpa : Even pa) (hqa : Even qa)
    (m : ℤ) (x : ℝ) (h : (qa : ℝ) = σ * (pa + x) + 2 * m) : ∃ a : ℤ, x = 2 * a := by
  obtain ⟨p', hp'⟩ := hpa
  obtain ⟨q', hq'⟩ := hqa
  have hp'' : (pa : ℝ) = p' + p' := by exact_mod_cast hp'
  have hq'' : (qa : ℝ) = q' + q' := by exact_mod_cast hq'
  rcases hσ with rfl | rfl
  · refine ⟨q' - m - p', ?_⟩
    push_cast
    linarith
  · refine ⟨m - q' - p', ?_⟩
    push_cast
    linarith

private lemma lattice_param (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (pa a' m : ℤ) (hpa : Even pa) :
    ∃ Y : ℤ, σ * (pa + a') + 2 * m = (Y : ℝ) ∧ (Even Y ↔ Even a') := by
  obtain ⟨p', hp'⟩ := hpa
  rcases hσ with rfl | rfl
  · refine ⟨pa + a' + 2 * m, by push_cast; ring, ?_⟩
    simp only [Int.even_iff] at *
    omega
  · refine ⟨-(pa + a') + 2 * m, by push_cast; ring, ?_⟩
    simp only [Int.even_iff] at *
    omega

private lemma exists_seg (s : ℕ → ℝ) (n : ℕ) (t : ℝ) (h0 : s 0 ≤ t) (hn : t < s (n + 1)) :
    ∃ j ≤ n, s j ≤ t ∧ t < s (j + 1) := by
  classical
  have hP : s (Nat.findGreatest (fun i => s i ≤ t) (n + 1)) ≤ t :=
    Nat.findGreatest_spec (P := fun i => s i ≤ t) (m := 0) (Nat.zero_le _) h0
  have hle : Nat.findGreatest (fun i => s i ≤ t) (n + 1) ≤ n + 1 := Nat.findGreatest_le _
  have hjn : Nat.findGreatest (fun i => s i ≤ t) (n + 1) ≤ n := by
    by_contra h
    have e : Nat.findGreatest (fun i => s i ≤ t) (n + 1) = n + 1 := by omega
    rw [e] at hP
    linarith
  refine ⟨Nat.findGreatest (fun i => s i ≤ t) (n + 1), hjn, hP, ?_⟩
  by_contra h
  push Not at h
  exact Nat.findGreatest_is_greatest (P := fun i => s i ≤ t) (n := n + 1)
    (k := Nat.findGreatest (fun i => s i ≤ t) (n + 1) + 1) (by omega) (by omega) h


/-- The unfolded straight line: every vertex of the path lies on the reflected copy of it. -/
private def Unfolds (pt : ℕ → Plane) (s : ℕ → ℝ) (c0 c1 : ℝ) (pa pb : ℤ) (n : ℕ) : Prop :=
  ∀ j, j ≤ n + 1 → ∃ (σx σy : ℝ) (mx my : ℤ), (σx = 1 ∨ σx = -1) ∧
      (σy = 1 ∨ σy = -1) ∧
      pt j 0 = σx * (pa + s j * c0) + 2 * mx ∧ pt j 1 = σy * (pb + s j * c1) + 2 * my ∧
      (j ≤ n → pt (j + 1) 0 = σx * (pa + s (j + 1) * c0) + 2 * mx ∧
               pt (j + 1) 1 = σy * (pb + s (j + 1) * c1) + 2 * my)

private lemma unfolds (R : PolygonalRoom) (H : Hyp R) (n : ℕ) (pt tan : ℕ → Plane) (pa pb : ℤ)
    (h0 : pt 0 = mk pa pb)
    (htan : ∀ i < n, IsWallTangentAt R (pt (i + 1)) (tan i))
    (hspec : ∀ i < n, unitDirection (pt (i + 1)) (pt (i + 2)) =
        reflectInLine (tan i) (unitDirection (pt i) (pt (i + 1))))
    (ℓ s : ℕ → ℝ) (c0 c1 : ℝ) (hℓ : ∀ i, ℓ i = ‖pt (i + 1) - pt i‖)
    (hℓpos : ∀ i ≤ n, 0 < ℓ i) (hs0 : s 0 = 0) (hsucc : ∀ j, s (j + 1) = s j + ℓ j)
    (hc01 : pt 1 0 = pt 0 0 + ℓ 0 * c0) (hc11 : pt 1 1 = pt 0 1 + ℓ 0 * c1) :
    Unfolds pt s c0 c1 pa pb n := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_⟩
    · simp [h0, hs0]
    · simp [h0, hs0]
    · intro _
      have e0 : (pt 0) 0 = pa := by simp [h0]
      have e1 : (pt 0) 1 = pb := by simp [h0]
      rw [hsucc 0, hs0]
      constructor
      · rw [hc01, e0]; push_cast; ring
      · rw [hc11, e1]; push_cast; ring
  | succ j ih =>
    intro hj
    obtain ⟨σx, σy, mx, my, hσx, hσy, hx, hy, hnext⟩ := ih (by omega)
    have hjn : j ≤ n := by omega
    obtain ⟨hx1, hy1⟩ := hnext hjn
    by_cases hlast : j + 1 ≤ n
    · have hℓj : 0 < ℓ j := hℓpos j hjn
      have hℓj1 : 0 < ℓ (j + 1) := hℓpos (j + 1) hlast
      have hσx2 : σx ^ 2 = 1 := by rcases hσx with rfl | rfl <;> norm_num
      have hσy2 : σy ^ 2 = 1 := by rcases hσy with rfl | rfl <;> norm_num
      -- incoming direction
      have hd0 : (ℓ j)⁻¹ * (pt (j + 1) 0 - pt j 0) = σx * c0 := by
        rw [hx1, hx, hsucc j]; field_simp; ring
      have hd1 : (ℓ j)⁻¹ * (pt (j + 1) 1 - pt j 1) = σy * c1 := by
        rw [hy1, hy, hsucc j]; field_simp; ring
      have hin : unitDirection (pt j) (pt (j + 1)) = mk (σx * c0) (σy * c1) := by
        apply plane_ext
        · rw [unitDirection_coord0, ← hℓ]; simpa using hd0
        · rw [unitDirection_coord1, ← hℓ]; simpa using hd1
      have hsp := hspec j hlast
      rw [hin] at hsp
      have htj := htan j hlast
      have hdne : tan j ≠ 0 := htj.1
      rcases H.tangent _ _ htj with ⟨hh1, k, hk⟩ | ⟨hh0, k, hk⟩
      · -- horizontal wall
        have hh0 : tan j 0 ≠ 0 := by
          intro h
          apply hdne
          exact plane_ext (by simpa using h) (by simpa using hh1)
        rw [reflect_h _ _ hh1 hh0] at hsp
        have e0 := congrArg (fun v : Plane => v 0) hsp
        have e1 := congrArg (fun v : Plane => v 1) hsp
        simp only [unitDirection_coord0, unitDirection_coord1, mk_zero, mk_one] at e0 e1
        rw [← hℓ] at e0 e1
        have f0 : pt (j + 1 + 1) 0 = pt (j + 1) 0 + ℓ (j + 1) * (σx * c0) := by
          have : pt (j + 2) 0 - pt (j + 1) 0 = ℓ (j + 1) * (σx * c0) := by
            rw [← e0]; field_simp
          linarith
        have f1 : pt (j + 1 + 1) 1 = pt (j + 1) 1 + ℓ (j + 1) * (-(σy * c1)) := by
          have : pt (j + 2) 1 - pt (j + 1) 1 = ℓ (j + 1) * (-(σy * c1)) := by
            rw [← e1]; field_simp
          linarith
        refine ⟨σx, -σy, mx, k - my, hσx, ?_, hx1, ?_, fun _ => ⟨?_, ?_⟩⟩
        · rcases hσy with rfl | rfl <;> simp
        · push_cast; linarith
        · rw [f0, hsucc (j + 1)]; linarith
        · rw [f1, hsucc (j + 1)]; push_cast; linarith
      · -- vertical wall
        have hh1 : tan j 1 ≠ 0 := by
          intro h
          apply hdne
          exact plane_ext (by simpa using hh0) (by simpa using h)
        rw [reflect_v _ _ hh0 hh1] at hsp
        have e0 := congrArg (fun v : Plane => v 0) hsp
        have e1 := congrArg (fun v : Plane => v 1) hsp
        simp only [unitDirection_coord0, unitDirection_coord1, mk_zero, mk_one] at e0 e1
        rw [← hℓ] at e0 e1
        have f0 : pt (j + 1 + 1) 0 = pt (j + 1) 0 + ℓ (j + 1) * (-(σx * c0)) := by
          have : pt (j + 2) 0 - pt (j + 1) 0 = ℓ (j + 1) * (-(σx * c0)) := by
            rw [← e0]; field_simp
          linarith
        have f1 : pt (j + 1 + 1) 1 = pt (j + 1) 1 + ℓ (j + 1) * (σy * c1) := by
          have : pt (j + 2) 1 - pt (j + 1) 1 = ℓ (j + 1) * (σy * c1) := by
            rw [← e1]; field_simp
          linarith
        refine ⟨-σx, σy, k - mx, my, ?_, hσy, ?_, hy1, fun _ => ⟨?_, ?_⟩⟩
        · rcases hσx with rfl | rfl <;> simp
        · push_cast; linarith
        · rw [f0, hsucc (j + 1)]; push_cast; linarith
        · rw [f1, hsucc (j + 1)]; linarith
    · exact ⟨σx, σy, mx, my, hσx, hσy, hx1, hy1, fun h => absurd h hlast⟩

private lemma primitive_part (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ (g : ℕ) (a' b' : ℤ), 0 < g ∧ a = g * a' ∧ b = g * b' ∧ ¬ (Even a' ∧ Even b') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd a b := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; exact Int.gcd_pos_iff.mpr hab
  have hdiva : (g : ℤ) ∣ a := by rw [hg]; exact Int.gcd_dvd_left a b
  have hdivb : (g : ℤ) ∣ b := by rw [hg]; exact Int.gcd_dvd_right a b
  obtain ⟨a', ha'⟩ : ∃ a' : ℤ, a = g * a' := hdiva
  obtain ⟨b', hb'⟩ : ∃ b' : ℤ, b = g * b' := hdivb
  have hcop : Int.gcd a' b' = 1 := by
    have h := Int.gcd_mul_left (g : ℤ) a' b'
    rw [← ha', ← hb', ← hg, Int.natAbs_natCast] at h
    exact Nat.eq_of_mul_eq_mul_left hgpos (by rw [mul_one]; exact h.symm)
  have hnot : ¬ (Even a' ∧ Even b') := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx2 : a' = 2 * x := by omega
    have hy2 : b' = 2 * y := by omega
    have h : Int.gcd (2 * x) (2 * y) = 1 := by rw [← hx2, ← hy2]; exact hcop
    rw [Int.gcd_mul_left] at h
    have h2 : Int.natAbs 2 = 2 := rfl
    rw [h2] at h
    omega
  exact ⟨g, a', b', hgpos, ha', hb', hnot⟩

private lemma lattice_hit (R : PolygonalRoom) (H : Hyp R) (n : ℕ) (pt tan : ℕ → Plane) (pa pb : ℤ)
    (hpa : Even pa) (hpb : Even pb) (h0 : pt 0 = mk pa pb)
    (hseg : ∀ i ≤ n, openSegment ℝ (pt i) (pt (i + 1)) ⊆ R.inside)
    (htan : ∀ i < n, IsWallTangentAt R (pt (i + 1)) (tan i))
    (ℓ s : ℕ → ℝ) (c0 c1 : ℝ) (hℓpos : ∀ i ≤ n, 0 < ℓ i) (hs0 : s 0 = 0)
    (hsucc : ∀ j, s (j + 1) = s j + ℓ j) (hSpos : 0 < s (n + 1))
    (claim : Unfolds pt s c0 c1 pa pb n) (a b : ℤ) (ha : s (n + 1) * c0 = 2 * a)
    (hb : s (n + 1) * c1 = 2 * b) (hab : a ≠ 0 ∨ b ≠ 0) : False := by
  classical
  obtain ⟨g, a', b', hgpos, ha', hb', hnot⟩ := primitive_part a b hab
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgpos
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = s (n + 1) / (2 * (g : ℝ)) := ⟨_, rfl⟩
  have hgR : (0 : ℝ) < (g : ℝ) := by linarith
  have htpos : 0 < t := by rw [ht]; positivity
  have htlt : t < s (n + 1) := by
    rw [ht, div_lt_iff₀ (by positivity)]
    nlinarith
  have htc0 : t * c0 = a' := by
    have h1 : s (n + 1) * c0 = 2 * (g : ℝ) * a' := by
      rw [ha]; rw [ha']; push_cast; ring
    rw [ht]
    field_simp
    linarith
  have htc1 : t * c1 = b' := by
    have h1 : s (n + 1) * c1 = 2 * (g : ℝ) * b' := by
      rw [hb]; rw [hb']; push_cast; ring
    rw [ht]
    field_simp
    linarith
  obtain ⟨j, hjn, hjP, hjt⟩ := exists_seg s n t (by rw [hs0]; exact htpos.le) htlt
  obtain ⟨σx', σy', mx', my', hσx', hσy', hx, hy, hnext⟩ := claim j (by omega)
  obtain ⟨hx1, hy1⟩ := hnext hjn
  obtain ⟨Ya, hYa, hYapar⟩ := lattice_param σx' hσx' pa a' mx' hpa
  obtain ⟨Yb, hYb, hYbpar⟩ := lattice_param σy' hσy' pb b' my' hpb
  have hYnot : ¬ (Even Ya ∧ Even Yb) := fun ⟨h1, h2⟩ => hnot ⟨hYapar.mp h1, hYbpar.mp h2⟩
  have hℓj : 0 < ℓ j := hℓpos j hjn
  have hYa' : (Ya : ℝ) = σx' * (pa + t * c0) + 2 * mx' := by rw [← hYa, htc0]
  have hYb' : (Yb : ℝ) = σy' * (pb + t * c1) + 2 * my' := by rw [← hYb, htc1]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (t - s j) / ℓ j := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (by linarith) hℓj.le
  have hθ1 : θ < 1 := by
    rw [hθ, div_lt_one hℓj]
    have := hsucc j
    linarith
  have hθℓ : θ * ℓ j = t - s j := by rw [hθ]; field_simp
  have hYpt0 : (1 - θ) * pt j 0 + θ * pt (j + 1) 0 = Ya := by
    rw [hYa', hx, hx1, hsucc j]
    linear_combination (σx' * c0) * hθℓ
  have hYpt1 : (1 - θ) * pt j 1 + θ * pt (j + 1) 1 = Yb := by
    rw [hYb', hy, hy1, hsucc j]
    linear_combination (σy' * c1) * hθℓ
  rcases eq_or_lt_of_le hθ0 with hθz | hθpos
  · -- the point is the start of leg `j`
    have hptj : pt j = mk Ya Yb := by
      apply plane_ext
      · simpa [← hθz] using hYpt0
      · simpa [← hθz] using hYpt1
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      rw [h0] at hptj
      have e1 : pa = Ya := by
        have := congrArg (fun v : Plane => v 0) hptj
        simp only [mk_zero] at this
        exact_mod_cast this
      have e2 : pb = Yb := by
        have := congrArg (fun v : Plane => v 1) hptj
        simp only [mk_one] at this
        exact_mod_cast this
      exact hYnot ⟨e1 ▸ hpa, e2 ▸ hpb⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have := htan i (by omega)
      rw [hptj] at this
      exact H.no_tangent Ya Yb hYnot _ this
  · -- the point is inside leg `j`
    have hmem : mk Ya Yb ∈ openSegment ℝ (pt j) (pt (j + 1)) := by
      refine ⟨1 - θ, θ, by linarith, hθpos, by ring, ?_⟩
      apply plane_ext
      · simpa using hYpt0
      · simpa using hYpt1
    exact H.not_inside Ya Yb hYnot (hseg j hjn hmem)

private theorem no_path_aux (R : PolygonalRoom) (H : Hyp R) (n : ℕ) (pt tan : ℕ → Plane)
    (pa pb qa qb : ℤ) (hpa : Even pa) (hpb : Even pb) (hqa : Even qa) (hqb : Even qb)
    (h0 : pt 0 = mk pa pb) (hn : pt (n + 1) = mk qa qb)
    (hne : ∀ i ≤ n, pt i ≠ pt (i + 1))
    (hseg : ∀ i ≤ n, openSegment ℝ (pt i) (pt (i + 1)) ⊆ R.inside)
    (htan : ∀ i < n, IsWallTangentAt R (pt (i + 1)) (tan i))
    (hspec : ∀ i < n, unitDirection (pt (i + 1)) (pt (i + 2)) =
        reflectInLine (tan i) (unitDirection (pt i) (pt (i + 1)))) : False := by
  classical
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ i, ℓ i = ‖pt (i + 1) - pt i‖ := ⟨_, fun _ => rfl⟩
  have hℓpos : ∀ i ≤ n, 0 < ℓ i := fun i hi => by
    rw [hℓ]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (hne i hi).symm)
  obtain ⟨s, hs0, hsucc⟩ : ∃ s : ℕ → ℝ, s 0 = 0 ∧ ∀ j, s (j + 1) = s j + ℓ j :=
    ⟨fun j => ∑ i ∈ Finset.range j, ℓ i, by simp, fun j => Finset.sum_range_succ _ _⟩
  have hℓ0 : 0 < ℓ 0 := hℓpos 0 (Nat.zero_le _)
  -- the initial direction
  obtain ⟨c0, c1, hc0, hc1⟩ : ∃ c0 c1 : ℝ, c0 = (ℓ 0)⁻¹ * (pt 1 0 - pt 0 0) ∧
      c1 = (ℓ 0)⁻¹ * (pt 1 1 - pt 0 1) := ⟨_, _, rfl, rfl⟩
  have hc01 : pt 1 0 = pt 0 0 + ℓ 0 * c0 := by rw [hc0]; field_simp; ring
  have hc11 : pt 1 1 = pt 0 1 + ℓ 0 * c1 := by rw [hc1]; field_simp; ring
  have hcc : c0 ^ 2 + c1 ^ 2 = 1 := by
    have h := norm_sq' (pt 1 - pt 0)
    have h' : ℓ 0 ^ 2 = (pt 1 0 - pt 0 0) ^ 2 + (pt 1 1 - pt 0 1) ^ 2 := by
      have := hℓ 0
      simp only [zero_add] at this
      rw [this]; simpa using h
    have e0 : pt 1 0 - pt 0 0 = ℓ 0 * c0 := by linarith
    have e1 : pt 1 1 - pt 0 1 = ℓ 0 * c1 := by linarith
    rw [e0, e1] at h'
    have : ℓ 0 ^ 2 * (c0 ^ 2 + c1 ^ 2) = ℓ 0 ^ 2 * 1 := by nlinarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hℓ0.ne') this
  have claim : Unfolds pt s c0 c1 pa pb n :=
    unfolds R H n pt tan pa pb h0 htan hspec ℓ s c0 c1 hℓ hℓpos hs0 hsucc hc01 hc11
  -- the end of the unfolded segment
  have hsnn : ∀ j, j ≤ n + 1 → 0 ≤ s j := by
    intro j
    induction j with
    | zero => intro _; simp [hs0]
    | succ j ih =>
      intro hj
      rw [hsucc j]
      have := ih (by omega)
      have := (hℓpos j (by omega)).le
      linarith
  have hSpos : 0 < s (n + 1) := by
    rw [hsucc n]
    have := hsnn n (by omega)
    have := hℓpos n le_rfl
    linarith
  obtain ⟨σx, σy, mx, my, hσx, hσy, hqx, hqy, -⟩ := claim (n + 1) le_rfl
  rw [hn] at hqx hqy
  simp only [mk_zero, mk_one] at hqx hqy
  obtain ⟨a, ha⟩ := half_step σx hσx pa qa hpa hqa mx _ hqx
  obtain ⟨b, hb⟩ := half_step σy hσy pb qb hpb hqb my _ hqy
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨rfl, rfl⟩ := hcon
    have h1 : s (n + 1) * c0 = 0 := by rw [ha]; simp
    have h2 : s (n + 1) * c1 = 0 := by rw [hb]; simp
    have : (s (n + 1)) ^ 2 = 0 := by
      have : (s (n + 1) * c0) ^ 2 + (s (n + 1) * c1) ^ 2 = s (n + 1) ^ 2 := by
        have : (s (n + 1) * c0) ^ 2 + (s (n + 1) * c1) ^ 2 =
            s (n + 1) ^ 2 * (c0 ^ 2 + c1 ^ 2) := by ring
        rw [this, hcc]; ring
      rw [← this, h1, h2]; norm_num
    exact hSpos.ne' (pow_eq_zero_iff (two_ne_zero) |>.mp this)
  exact lattice_hit R H n pt tan pa pb hpa hpb h0 hseg htan ℓ s c0 c1 hℓpos hs0 hsucc hSpos claim
    a b ha hb hab


/-! ### The room: unit cells -/

private lemma cont_coord (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (EuclideanSpace.proj i).continuous

/-- The cells of the room, by lower left corner. -/
private def cellSet : Finset (ℤ × ℤ) :=
  {(-2, -3), (-2, -2), (-2, 0), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 0), (1, 0),
    (1, 1), (2, 0), (3, -1), (3, 0), (3, 1), (4, -2), (4, -1), (4, 0), (5, -1)}

/-- The closed unit cell with lower left corner `c`. -/
private def cell (c : ℤ × ℤ) : Set Plane :=
  {p | (c.1 : ℝ) ≤ p 0 ∧ p 0 ≤ c.1 + 1 ∧ (c.2 : ℝ) ≤ p 1 ∧ p 1 ≤ c.2 + 1}

/-- The open unit cell with lower left corner `c`. -/
private def openCell (c : ℤ × ℤ) : Set Plane :=
  {p | (c.1 : ℝ) < p 0 ∧ p 0 < c.1 + 1 ∧ (c.2 : ℝ) < p 1 ∧ p 1 < c.2 + 1}

/-- The closed room. -/
private def K : Set Plane := ⋃ c ∈ cellSet, cell c

/-- The open floor. -/
private def U : Set Plane := interior K

private lemma isClosed_cell (c : ℤ × ℤ) : IsClosed (cell c) := by
  unfold cell
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_const (cont_coord 0)).inter
    ((isClosed_le (cont_coord 0) continuous_const).inter
      ((isClosed_le continuous_const (cont_coord 1)).inter
        (isClosed_le (cont_coord 1) continuous_const)))

private lemma isClosed_K : IsClosed K := by
  unfold K
  exact (cellSet.finite_toSet).isClosed_biUnion (fun c _ => isClosed_cell c)

private lemma mem_interior_of_box (S : Set Plane) (a b c d : ℝ) (p : Plane)
    (hp0 : a < p 0 ∧ p 0 < b) (hp1 : c < p 1 ∧ p 1 < d)
    (h : ∀ q : Plane, a < q 0 → q 0 < b → c < q 1 → q 1 < d → q ∈ S) : p ∈ interior S := by
  rw [mem_interior]
  refine ⟨{q | a < q 0 ∧ q 0 < b ∧ c < q 1 ∧ q 1 < d},
    fun q hq => h q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2, ?_, ⟨hp0.1, hp0.2, hp1.1, hp1.2⟩⟩
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_const (cont_coord 0)).inter
    ((isOpen_lt (cont_coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (cont_coord 1)).inter
        (isOpen_lt (cont_coord 1) continuous_const)))

private lemma openCell_subset_cell (c : ℤ × ℤ) : openCell c ⊆ cell c :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

private lemma isOpen_openCell (c : ℤ × ℤ) : IsOpen (openCell c) := by
  unfold openCell
  simp only [Set.ofPred_and]
  exact (isOpen_lt continuous_const (cont_coord 0)).inter
    ((isOpen_lt (cont_coord 0) continuous_const).inter
      ((isOpen_lt continuous_const (cont_coord 1)).inter
        (isOpen_lt (cont_coord 1) continuous_const)))

private lemma openCell_inter_cell {q : Plane} {c c' : ℤ × ℤ} (h : q ∈ openCell c) (h' : q ∈
    cell c') :
    c' = c := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨g0, g1, g2, g3⟩ := h'
  have a1 : c'.1 < c.1 + 1 := by exact_mod_cast (show (c'.1 : ℝ) < c.1 + 1 by linarith)
  have a2 : c.1 < c'.1 + 1 := by exact_mod_cast (show (c.1 : ℝ) < c'.1 + 1 by linarith)
  have a3 : c'.2 < c.2 + 1 := by exact_mod_cast (show (c'.2 : ℝ) < c.2 + 1 by linarith)
  have a4 : c.2 < c'.2 + 1 := by exact_mod_cast (show (c.2 : ℝ) < c'.2 + 1 by linarith)
  exact Prod.ext (by omega) (by omega)

private lemma cell_subset_closure_openCell (c : ℤ × ℤ) : cell c ⊆ closure (openCell c) := by
  intro p hp
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (r / 2) (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min (by linarith) (by norm_num)
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; exact min_le_right _ _
  have hε2 : ε ≤ r / 2 := by rw [hε]; exact min_le_left _ _
  refine ⟨mk ((1 - ε) * p 0 + ε * (c.1 + 1 / 2)) ((1 - ε) * p 1 + ε * (c.2 + 1 / 2)), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mk_zero, mk_one] <;> nlinarith
  · rw [EuclideanSpace.dist_eq]
    have ex0 : p 0 - ((1 - ε) * p 0 + ε * (c.1 + 1 / 2)) = ε * (p 0 - c.1 - 1 / 2) := by ring
    have ex1 : p 1 - ((1 - ε) * p 1 + ε * (c.2 + 1 / 2)) = ε * (p 1 - c.2 - 1 / 2) := by ring
    have q0 : (p 0 - c.1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have q1 : (p 1 - c.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hs : (∑ i : Fin 2, dist (p i) ((mk ((1 - ε) * p 0 + ε * (c.1 + 1 / 2))
        ((1 - ε) * p 1 + ε * (c.2 + 1 / 2))) i) ^ 2) < r ^ 2 := by
      simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, mk_zero, mk_one]
      rw [ex0, ex1, mul_pow, mul_pow]
      have e2 : ε ^ 2 ≤ (r / 2) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left q0 (sq_nonneg ε),
        mul_le_mul_of_nonneg_left q1 (sq_nonneg ε)]
    calc Real.sqrt _ < Real.sqrt (r ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hs
      _ = r := Real.sqrt_sq hr.le

private lemma cell_subset_closure_U (c : ℤ × ℤ) (hc : c ∈ cellSet) : cell c ⊆ closure U := by
  have h1 : openCell c ⊆ U := by
    apply interior_maximal
    · intro q hq
      exact Set.mem_biUnion hc (openCell_subset_cell c hq)
    · exact isOpen_openCell c
  exact (cell_subset_closure_openCell c).trans (closure_mono h1)

private lemma closure_U : closure U = K := by
  apply Set.Subset.antisymm
  · calc closure U ⊆ closure K := closure_mono interior_subset
      _ = K := isClosed_K.closure_eq
  · intro p hp
    obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.mp hp
    exact cell_subset_closure_U c hc hpc

private lemma regular_U : interior (closure U) = U := by
  rw [closure_U]; rfl

private lemma mem_cellSet_bounds : ∀ c ∈ cellSet, -2 ≤ c.1 ∧ c.1 ≤ 5 ∧ -3 ≤ c.2 ∧ c.2 ≤
    1 := by decide

private lemma bounded_U : Bornology.IsBounded U := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨100, fun x hx => ?_⟩
  have hxK : x ∈ K := interior_subset hx
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hxK
  obtain ⟨h0, h1, h2, h3⟩ := hxc
  obtain ⟨a1, a2, a3, a4⟩ := mem_cellSet_bounds c hc
  have b1 : (-2 : ℝ) ≤ c.1 := by exact_mod_cast a1
  have b2 : (c.1 : ℝ) ≤ 5 := by exact_mod_cast a2
  have b3 : (-3 : ℝ) ≤ c.2 := by exact_mod_cast a3
  have b4 : (c.2 : ℝ) ≤ 1 := by exact_mod_cast a4
  have hn := norm_sq' x
  have q0 : x 0 ^ 2 ≤ 36 := by nlinarith
  have q1 : x 1 ^ 2 ≤ 9 := by nlinarith
  have : ‖x‖ ^ 2 ≤ 100 ^ 2 := by nlinarith
  nlinarith [norm_nonneg x]


/-! ### Membership in the open floor -/

private lemma box0 (x : ℝ) : ∃ lo hi : ℝ, lo < x ∧ x < hi ∧
    ∀ y : ℝ, lo < y → y < hi → ((⌊y⌋ : ℤ) : ℝ) ≤ x ∧ x ≤ (⌊y⌋ : ℝ) + 1 := by
  refine ⟨(⌈x⌉ : ℝ) - 1, (⌊x⌋ : ℝ) + 1, ?_, Int.lt_floor_add_one x, ?_⟩
  · have := Int.ceil_lt_add_one x
    linarith
  · intro y hlo hhi
    have h1 : ⌈x⌉ - 1 ≤ ⌊y⌋ := by
      rw [Int.le_floor]
      push_cast
      exact hlo.le
    have h2 : ⌊y⌋ ≤ ⌊x⌋ := by
      have : ⌊y⌋ < ⌊x⌋ + 1 := by
        have := Int.floor_le y
        have h3 : ((⌊y⌋ : ℤ) : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      omega
    have h1' : ((⌈x⌉ : ℤ) : ℝ) - 1 ≤ ((⌊y⌋ : ℤ) : ℝ) := by exact_mod_cast h1
    have h2' : ((⌊y⌋ : ℤ) : ℝ) ≤ ((⌊x⌋ : ℤ) : ℝ) := by exact_mod_cast h2
    constructor
    · linarith [Int.floor_le x]
    · linarith [Int.le_ceil x]

private lemma mem_cell_floor (q : Plane) : q ∈ cell (⌊q 0⌋, ⌊q 1⌋) :=
  ⟨Int.floor_le _, (Int.lt_floor_add_one _).le, Int.floor_le _, (Int.lt_floor_add_one _).le⟩

private lemma mem_U_iff (p : Plane) : p ∈ U ↔ ∀ c, p ∈ cell c → c ∈ cellSet := by
  constructor
  · intro hp c hc
    have hcl : p ∈ closure (openCell c) := cell_subset_closure_openCell c hc
    rw [mem_closure_iff] at hcl
    obtain ⟨q, hq1, hq2⟩ := hcl (interior K) isOpen_interior hp
    have hqK : q ∈ K := interior_subset hq1
    obtain ⟨c', hc', hqc'⟩ := Set.mem_iUnion₂.mp hqK
    have := openCell_inter_cell hq2 hqc'
    rw [← this]
    exact hc'
  · intro h
    obtain ⟨lo0, hi0, hl0, hh0, hb0⟩ := box0 (p 0)
    obtain ⟨lo1, hi1, hl1, hh1, hb1⟩ := box0 (p 1)
    apply mem_interior_of_box K lo0 hi0 lo1 hi1 p ⟨hl0, hh0⟩ ⟨hl1, hh1⟩
    intro q h0 h0' h1 h1'
    have hqc := mem_cell_floor q
    have hpc : p ∈ cell (⌊q 0⌋, ⌊q 1⌋) := by
      obtain ⟨a1, a2⟩ := hb0 (q 0) h0 h0'
      obtain ⟨b1, b2⟩ := hb1 (q 1) h1 h1'
      exact ⟨a1, a2, b1, b2⟩
    exact Set.mem_biUnion (h _ hpc) hqc

private lemma mk_mem_U_iff (a b : ℤ) : mk a b ∈ U ↔
    (a - 1, b - 1) ∈ cellSet ∧ (a, b - 1) ∈ cellSet ∧ (a - 1, b) ∈ cellSet ∧ (a, b) ∈ cellSet := by
  rw [mem_U_iff]
  constructor
  · intro h
    refine ⟨h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩ <;>
      simp only [cell, Set.mem_ofPred_eq, mk_zero, mk_one] <;>
      push_cast <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩ c hc
    obtain ⟨c0, c1, c2, c3⟩ := hc
    simp only [mk_zero, mk_one] at c0 c1 c2 c3
    have e0 : c.1 ≤ a := by exact_mod_cast c0
    have e1 : (a : ℤ) ≤ c.1 + 1 := by exact_mod_cast c1
    have e2 : c.2 ≤ b := by exact_mod_cast c2
    have e3 : (b : ℤ) ≤ c.2 + 1 := by exact_mod_cast c3
    have hc1 : c.1 = a - 1 ∨ c.1 = a := by omega
    have hc2 : c.2 = b - 1 ∨ c.2 = b := by omega
    rcases c with ⟨x, y⟩
    simp only at hc1 hc2
    rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl <;> assumption


/-! ### The wall polygon: 36 unit walls -/

/-- The 36 vertices of the room, in cyclic order. -/
private def Vl : List (ℤ × ℤ) :=
  [(-2, -3), (-1, -3), (-1, -2), (0, -2), (0, -1), (1, -1), (1, 0), (2, 0), (3, 0), (3, -1),
    (4, -1), (4, -2), (5, -2), (5, -1), (6, -1), (6, 0), (5, 0), (5, 1), (4, 1), (4, 2), (3, 2),
    (3, 1), (2, 1), (2, 2), (1, 2), (1, 1), (0, 1), (0, 2), (-1, 2), (-1, 1), (-2, 1), (-2, 0),
    (-1, 0), (-1, -1), (-2, -1), (-2, -2)]

private def V (i : Fin 36) : ℤ × ℤ := Vl.getD i.val (0, 0)

private def vtx (i : Fin 36) : Plane := mk (V i).1 (V i).2

/-- A unit edge between lattice points: `(true, a, b)` is the horizontal edge from `(a, b)` to
`(a + 1, b)`, `(false, a, b)` the vertical one from `(a, b)` to `(a, b + 1)`. -/
private abbrev Edge := Bool × ℤ × ℤ

private def nrm (u w : ℤ × ℤ) : Edge :=
  if u.2 = w.2 then (true, min u.1 w.1, u.2) else (false, u.1, min u.2 w.2)

private def edgeSet : Edge → Set Plane
  | (true, a, b) => {p | p 1 = b ∧ (a : ℝ) ≤ p 0 ∧ p 0 ≤ a + 1}
  | (false, a, b) => {p | p 0 = a ∧ (b : ℝ) ≤ p 1 ∧ p 1 ≤ b + 1}

private def endpoints : Edge → Finset (ℤ × ℤ)
  | (true, a, b) => {(a, b), (a + 1, b)}
  | (false, a, b) => {(a, b), (a, b + 1)}

private abbrev unitStep (u w : ℤ × ℤ) : Prop :=
  (u.2 = w.2 ∧ (w.1 = u.1 + 1 ∨ w.1 = u.1 - 1)) ∨ (u.1 = w.1 ∧ (w.2 = u.2 + 1 ∨ w.2 = u.2 - 1))

private def wallE (i : Fin 36) : Edge := nrm (V i) (V (cyclicSucc i))

private def BE : Finset Edge := Finset.univ.image wallE

private lemma mem_h_edge (p : Plane) (a b : ℤ) :
    p ∈ edgeSet (true, a, b) ↔ p 1 = b ∧ (a : ℝ) ≤ p 0 ∧ p 0 ≤ a + 1 := Iff.rfl

private lemma mem_v_edge (p : Plane) (a b : ℤ) :
    p ∈ edgeSet (false, a, b) ↔ p 0 = a ∧ (b : ℝ) ≤ p 1 ∧ p 1 ≤ b + 1 := Iff.rfl

/-! Finite facts about the polygon, checked by the kernel. -/

private lemma F_unit : ∀ i : Fin 36, unitStep (V i) (V (cyclicSucc i)) := by decide +kernel

private lemma F_up : ∀ c ∈ cellSet, (c.1, c.2 + 1) ∉ cellSet → ((true, c.1, c.2 + 1) : Edge) ∈
    BE := by
  decide +kernel

private lemma F_down : ∀ c ∈ cellSet, (c.1, c.2 - 1) ∉ cellSet → ((true, c.1, c.2) : Edge) ∈
    BE := by
  decide +kernel

private lemma F_right : ∀ c ∈ cellSet, (c.1 + 1, c.2) ∉ cellSet →
    ((false, c.1 + 1, c.2) : Edge) ∈ BE := by
  decide +kernel

private lemma F_left : ∀ c ∈ cellSet, (c.1 - 1, c.2) ∉ cellSet → ((false, c.1, c.2) : Edge) ∈
    BE := by
  decide +kernel

/-- Every boundary edge has a cell of the room on one side and a cell outside on the other. -/
private lemma F_bnd : ∀ e ∈ BE,
    (e.1 = true → (((e.2.1, e.2.2) ∈ cellSet ∧ (e.2.1, e.2.2 - 1) ∉ cellSet) ∨
      ((e.2.1, e.2.2) ∉ cellSet ∧ (e.2.1, e.2.2 - 1) ∈ cellSet))) ∧
    (e.1 = false → (((e.2.1, e.2.2) ∈ cellSet ∧ (e.2.1 - 1, e.2.2) ∉ cellSet) ∨
      ((e.2.1, e.2.2) ∉ cellSet ∧ (e.2.1 - 1, e.2.2) ∈ cellSet))) := by decide +kernel

private lemma F_corner : ∀ k : Fin 36, ((V k).1 % 2 = 0 → (V k).2 % 2 = 0 → False) →
    (∃ e ∈ BE, e.1 = true ∧ V k ∈ endpoints e) ∧ (∃ e ∈ BE, e.1 = false ∧ V k ∈ endpoints e) := by
  decide +kernel

private lemma F_distinct : ∀ i j : Fin 36, i ≠ j → wallE i ≠ wallE j := by decide +kernel

private lemma F_endpoints : ∀ i : Fin 36, endpoints (wallE i) = {V i, V (cyclicSucc i)} := by
  decide +kernel

private lemma F_inj : ∀ i j : Fin 36, V i = V j → i = j := by decide +kernel

private lemma F_inside : ∀ a ∈ Finset.Icc (-1 : ℤ) 6, ∀ b ∈ Finset.Icc (-2 : ℤ) 2,
    ((a - 1, b - 1) ∈ cellSet ∧ (a, b - 1) ∈ cellSet ∧ (a - 1, b) ∈ cellSet ∧
      (a, b) ∈ cellSet) → (a % 2 = 0 ∧ b % 2 = 0) := by decide +kernel

private lemma F_src0 : (0 - 1, 0 - 1) ∈ cellSet ∧ ((0 : ℤ), 0 - 1) ∈ cellSet ∧ (0 - 1, (0 : ℤ)) ∈
    cellSet ∧
    ((0 : ℤ), (0 : ℤ)) ∈ cellSet := by decide +kernel

private lemma F_src4 : (4 - 1, 0 - 1) ∈ cellSet ∧ ((4 : ℤ), 0 - 1) ∈ cellSet ∧ (4 - 1, (0 : ℤ)) ∈
    cellSet ∧
    ((4 : ℤ), (0 : ℤ)) ∈ cellSet := by decide +kernel

/-! ### Segments and edges -/

private lemma mem_segment_mk (u w : ℤ × ℤ) (p : Plane) :
    p ∈ segment ℝ (mk u.1 u.2) (mk w.1 w.2) ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      p 0 = u.1 + t * (w.1 - u.1) ∧ p 1 = u.2 + t * (w.2 - u.2) := by
  constructor
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    have hs' : s = 1 - t := by linarith
    subst hs'
    refine ⟨t, ht, by linarith, ?_, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk_zero, mk_one] <;> ring
  · rintro ⟨t, ht0, ht1, h0, h1⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk_zero, h0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk_one, h1]; ring

private lemma segment_eq_edgeSet (u w : ℤ × ℤ) (h : unitStep u w) :
    segment ℝ (mk u.1 u.2) (mk w.1 w.2) = edgeSet (nrm u w) := by
  ext p
  rw [mem_segment_mk]
  rcases h with ⟨hb, hw | hw⟩ | ⟨ha, hw | hw⟩
  · have hm : min u.1 w.1 = u.1 := by omega
    have hbR : (w.2 : ℝ) = u.2 := by exact_mod_cast hb.symm
    have hwR : (w.1 : ℝ) = u.1 + 1 := by exact_mod_cast hw
    simp only [nrm, ite_eq_left hb, hm, mem_h_edge]
    constructor
    · rintro ⟨t, ht0, ht1, h0, h1⟩
      refine ⟨by rw [h1, hbR]; ring, by rw [h0, hwR]; linarith, by rw [h0, hwR]; linarith⟩
    · rintro ⟨h1, h0, h0'⟩
      exact ⟨p 0 - u.1, by linarith, by linarith, by rw [hwR]; ring, by rw [h1, hbR]; ring⟩
  · have hm : min u.1 w.1 = w.1 := by omega
    have hbR : (w.2 : ℝ) = u.2 := by exact_mod_cast hb.symm
    have hwR : (w.1 : ℝ) = u.1 - 1 := by exact_mod_cast hw
    simp only [nrm, ite_eq_left hb, hm, mem_h_edge]
    constructor
    · rintro ⟨t, ht0, ht1, h0, h1⟩
      refine ⟨by rw [h1, hbR]; ring, by rw [h0, hwR]; linarith, by rw [h0, hwR]; linarith⟩
    · rintro ⟨h1, h0, h0'⟩
      exact ⟨u.1 - p 0, by linarith, by linarith, by rw [hwR]; ring, by rw [h1, hbR]; ring⟩
  · have hne : ¬ u.2 = w.2 := by omega
    have hm : min u.2 w.2 = u.2 := by omega
    have haR : (w.1 : ℝ) = u.1 := by exact_mod_cast ha.symm
    have hwR : (w.2 : ℝ) = u.2 + 1 := by exact_mod_cast hw
    simp only [nrm, ite_eq_right hne, hm, mem_v_edge]
    constructor
    · rintro ⟨t, ht0, ht1, h0, h1⟩
      refine ⟨by rw [h0, haR]; ring, by rw [h1, hwR]; linarith, by rw [h1, hwR]; linarith⟩
    · rintro ⟨h0, h1, h1'⟩
      exact ⟨p 1 - u.2, by linarith, by linarith, by rw [h0, haR]; ring, by rw [hwR]; ring⟩
  · have hne : ¬ u.2 = w.2 := by omega
    have hm : min u.2 w.2 = w.2 := by omega
    have haR : (w.1 : ℝ) = u.1 := by exact_mod_cast ha.symm
    have hwR : (w.2 : ℝ) = u.2 - 1 := by exact_mod_cast hw
    simp only [nrm, ite_eq_right hne, hm, mem_v_edge]
    constructor
    · rintro ⟨t, ht0, ht1, h0, h1⟩
      refine ⟨by rw [h0, haR]; ring, by rw [h1, hwR]; linarith, by rw [h1, hwR]; linarith⟩
    · rintro ⟨h0, h1, h1'⟩
      exact ⟨u.2 - p 1, by linarith, by linarith, by rw [h0, haR]; ring, by rw [hwR]; ring⟩

private lemma wallSegment_eq (i : Fin 36) : wallSegment vtx i = edgeSet (wallE i) :=
  segment_eq_edgeSet (V i) (V (cyclicSucc i)) (F_unit i)

private lemma mem_BE {e : Edge} : e ∈ BE ↔ ∃ i, wallE i = e := by
  unfold BE
  simp [Finset.mem_image]

/-! ### Boundary edges lie on the frontier -/

private lemma mem_cell' (p : Plane) (x y : ℤ) :
    p ∈ cell (x, y) ↔ (x : ℝ) ≤ p 0 ∧ p 0 ≤ x + 1 ∧ (y : ℝ) ≤ p 1 ∧ p 1 ≤ y + 1 := Iff.rfl

private lemma edge_sub_frontier {e : Edge} (he : e ∈ BE) {p : Plane} (hp : p ∈ edgeSet e) :
    p ∈ closure U ∧ p ∉ U := by
  obtain ⟨t, a, b⟩ := e
  have hb := F_bnd _ he
  cases t
  · obtain ⟨_, hv⟩ := hb
    obtain ⟨h0, h1, h2⟩ := (mem_v_edge p a b).mp hp
    have hc1 : p ∈ cell (a, b) := (mem_cell' p a b).mpr ⟨by linarith, by linarith, h1, h2⟩
    have hc2 : p ∈ cell (a - 1, b) :=
      (mem_cell' p (a - 1) b).mpr ⟨by push_cast; linarith, by push_cast; linarith, h1, h2⟩
    rcases hv rfl with ⟨hin, hout⟩ | ⟨hout, hin⟩
    · exact ⟨cell_subset_closure_U _ hin hc1, fun hU => hout ((mem_U_iff p).mp hU _ hc2)⟩
    · exact ⟨cell_subset_closure_U _ hin hc2, fun hU => hout ((mem_U_iff p).mp hU _ hc1)⟩
  · obtain ⟨hh, _⟩ := hb
    obtain ⟨h1, h0, h2⟩ := (mem_h_edge p a b).mp hp
    have hc1 : p ∈ cell (a, b) := (mem_cell' p a b).mpr ⟨h0, h2, by linarith, by linarith⟩
    have hc2 : p ∈ cell (a, b - 1) :=
      (mem_cell' p a (b - 1)).mpr ⟨h0, h2, by push_cast; linarith, by push_cast; linarith⟩
    rcases hh rfl with ⟨hin, hout⟩ | ⟨hout, hin⟩
    · exact ⟨cell_subset_closure_U _ hin hc1, fun hU => hout ((mem_U_iff p).mp hU _ hc2)⟩
    · exact ⟨cell_subset_closure_U _ hin hc2, fun hU => hout ((mem_U_iff p).mp hU _ hc1)⟩

/-! ### Every frontier point lies on a boundary edge -/

private lemma pair_edge (p : Plane) (c d : ℤ × ℤ) (hc : c ∈ cellSet) (hd : d ∉ cellSet)
    (hpc : p ∈ cell c) (hpd : p ∈ cell d) (h : d.1 = c.1 ∨ d.2 = c.2) :
    ∃ e ∈ BE, p ∈ edgeSet e := by
  obtain ⟨c0, c1, c2, c3⟩ := hpc
  obtain ⟨d0, d1, d2, d3⟩ := hpd
  have i1 : c.1 ≤ d.1 + 1 := by exact_mod_cast (show (c.1 : ℝ) ≤ d.1 + 1 by linarith)
  have i2 : d.1 ≤ c.1 + 1 := by exact_mod_cast (show (d.1 : ℝ) ≤ c.1 + 1 by linarith)
  have i3 : c.2 ≤ d.2 + 1 := by exact_mod_cast (show (c.2 : ℝ) ≤ d.2 + 1 by linarith)
  have i4 : d.2 ≤ c.2 + 1 := by exact_mod_cast (show (d.2 : ℝ) ≤ c.2 + 1 by linarith)
  have hdc : ¬ (d.1 = c.1 ∧ d.2 = c.2) := fun ⟨a, b⟩ => hd (by
    have : d = c := Prod.ext a b
    rw [this]; exact hc)
  have hcases : (d.1 = c.1 ∧ d.2 = c.2 + 1) ∨ (d.1 = c.1 ∧ d.2 = c.2 - 1) ∨
      (d.2 = c.2 ∧ d.1 = c.1 + 1) ∨ (d.2 = c.2 ∧ d.1 = c.1 - 1) := by omega
  rcases hcases with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have hd' : (c.1, c.2 + 1) ∉ cellSet := by
      have : d = (c.1, c.2 + 1) := Prod.ext a1 a2
      rwa [this] at hd
    have r : (d.2 : ℝ) = c.2 + 1 := by exact_mod_cast a2
    refine ⟨_, F_up c hc hd', ?_⟩
    rw [mem_h_edge]
    push_cast
    exact ⟨by linarith, c0, c1⟩
  · have hd' : (c.1, c.2 - 1) ∉ cellSet := by
      have : d = (c.1, c.2 - 1) := Prod.ext a1 a2
      rwa [this] at hd
    have r : (d.2 : ℝ) = c.2 - 1 := by exact_mod_cast a2
    refine ⟨_, F_down c hc hd', ?_⟩
    rw [mem_h_edge]
    exact ⟨by linarith, c0, c1⟩
  · have hd' : (c.1 + 1, c.2) ∉ cellSet := by
      have : d = (c.1 + 1, c.2) := Prod.ext a2 a1
      rwa [this] at hd
    have r : (d.1 : ℝ) = c.1 + 1 := by exact_mod_cast a2
    refine ⟨_, F_right c hc hd', ?_⟩
    rw [mem_v_edge]
    push_cast
    exact ⟨by linarith, c2, c3⟩
  · have hd' : (c.1 - 1, c.2) ∉ cellSet := by
      have : d = (c.1 - 1, c.2) := Prod.ext a2 a1
      rwa [this] at hd
    have r : (d.1 : ℝ) = c.1 - 1 := by exact_mod_cast a2
    refine ⟨_, F_left c hc hd', ?_⟩
    rw [mem_v_edge]
    exact ⟨by linarith, c2, c3⟩

private lemma adj_edge (p : Plane) (c d : ℤ × ℤ) (hc : c ∈ cellSet) (hd : d ∉ cellSet)
    (hpc : p ∈ cell c) (hpd : p ∈ cell d) : ∃ e ∈ BE, p ∈ edgeSet e := by
  -- the cell `m` shares its first coordinate with `d` and its second with `c`
  have hpm : p ∈ cell (d.1, c.2) := by
    obtain ⟨_, _, c2, c3⟩ := hpc
    obtain ⟨d0, d1, _, _⟩ := hpd
    exact ⟨d0, d1, c2, c3⟩
  by_cases hm : (d.1, c.2) ∈ cellSet
  · exact pair_edge p (d.1, c.2) d hm hd hpm hpd (Or.inl rfl)
  · exact pair_edge p c (d.1, c.2) hc hm hpc hpm (Or.inr rfl)

private lemma frontier_U (p : Plane) : p ∈ frontier U ↔ p ∈ K ∧ p ∉ U := by
  have h : interior U = U := isOpen_interior.interior_eq
  simp only [frontier, closure_U, h, Set.mem_sdiff]

private lemma mem_K_iff (p : Plane) : p ∈ K ↔ ∃ c ∈ cellSet, p ∈ cell c := by
  unfold K
  simp

private lemma frontier_eq_walls' : frontier U = {p | ∃ i : Fin 36, p ∈ wallSegment vtx i} := by
  ext p
  rw [frontier_U]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hK, hU⟩
    obtain ⟨c, hc, hpc⟩ := (mem_K_iff p).mp hK
    rw [mem_U_iff] at hU
    push Not at hU
    obtain ⟨d, hpd, hd⟩ := hU
    obtain ⟨e, heBE, hpe⟩ := adj_edge p c d hc hd hpc hpd
    obtain ⟨i, rfl⟩ := mem_BE.mp heBE
    exact ⟨i, by rw [wallSegment_eq]; exact hpe⟩
  · rintro ⟨i, hi⟩
    rw [wallSegment_eq] at hi
    have := edge_sub_frontier (mem_BE.mpr ⟨i, rfl⟩) hi
    exact ⟨by rw [← closure_U]; exact this.1, this.2⟩

/-! ### Distinct walls meet only at shared lattice endpoints -/

private lemma edge_inter {e e' : Edge} (hne : e ≠ e') {p : Plane} (h : p ∈ edgeSet e)
    (h' : p ∈ edgeSet e') :
    ∃ m n : ℤ, p = mk m n ∧ (m, n) ∈ endpoints e ∧ (m, n) ∈ endpoints e' := by
  obtain ⟨t, a, b⟩ := e
  obtain ⟨t', a', b'⟩ := e'
  cases t <;> cases t'
  · -- vertical, vertical
    obtain ⟨h0, h1, h2⟩ := (mem_v_edge p a b).mp h
    obtain ⟨g0, g1, g2⟩ := (mem_v_edge p a' b').mp h'
    have haa : a = a' := by exact_mod_cast (show (a : ℝ) = a' from h0.symm.trans g0)
    subst haa
    have j1 : b' ≤ b + 1 := by exact_mod_cast (show (b' : ℝ) ≤ b + 1 by linarith)
    have j2 : b ≤ b' + 1 := by exact_mod_cast (show (b : ℝ) ≤ b' + 1 by linarith)
    have hbb : b ≠ b' := fun hh => hne (by rw [hh])
    rcases (by omega : b' = b + 1 ∨ b' = b - 1) with hh | hh
    · have hR : (b' : ℝ) = b + 1 := by exact_mod_cast hh
      refine ⟨a, b + 1, plane_ext (by simpa using h0) (by simp; linarith), ?_, ?_⟩
      · simp [endpoints]
      · simp [endpoints, hh]
    · have hR : (b' : ℝ) = b - 1 := by exact_mod_cast hh
      refine ⟨a, b, plane_ext (by simpa using h0) (by simp; linarith), ?_, ?_⟩
      · simp [endpoints]
      · simp [endpoints, hh]
  · -- vertical, horizontal
    obtain ⟨h0, h1, h2⟩ := (mem_v_edge p a b).mp h
    obtain ⟨g1, g0, g2⟩ := (mem_h_edge p a' b').mp h'
    have j1 : a' ≤ a := by exact_mod_cast (show (a' : ℝ) ≤ a by linarith)
    have j2 : a ≤ a' + 1 := by exact_mod_cast (show (a : ℝ) ≤ a' + 1 by linarith)
    have j3 : b ≤ b' := by exact_mod_cast (show (b : ℝ) ≤ b' by linarith)
    have j4 : b' ≤ b + 1 := by exact_mod_cast (show (b' : ℝ) ≤ b + 1 by linarith)
    refine ⟨a, b', plane_ext (by simpa using h0) (by simpa using g1), ?_, ?_⟩
    · simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
      omega
    · simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        and_true]
      omega
  · -- horizontal, vertical
    obtain ⟨h1, h0, h2⟩ := (mem_h_edge p a b).mp h
    obtain ⟨g0, g1, g2⟩ := (mem_v_edge p a' b').mp h'
    have j1 : a ≤ a' := by exact_mod_cast (show (a : ℝ) ≤ a' by linarith)
    have j2 : a' ≤ a + 1 := by exact_mod_cast (show (a' : ℝ) ≤ a + 1 by linarith)
    have j3 : b' ≤ b := by exact_mod_cast (show (b' : ℝ) ≤ b by linarith)
    have j4 : b ≤ b' + 1 := by exact_mod_cast (show (b : ℝ) ≤ b' + 1 by linarith)
    refine ⟨a', b, plane_ext (by simpa using g0) (by simpa using h1), ?_, ?_⟩
    · simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
      omega
    · simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
      omega
  · -- horizontal, horizontal
    obtain ⟨h1, h0, h2⟩ := (mem_h_edge p a b).mp h
    obtain ⟨g1, g0, g2⟩ := (mem_h_edge p a' b').mp h'
    have hbb : b = b' := by exact_mod_cast (show (b : ℝ) = b' from h1.symm.trans g1)
    subst hbb
    have j1 : a' ≤ a + 1 := by exact_mod_cast (show (a' : ℝ) ≤ a + 1 by linarith)
    have j2 : a ≤ a' + 1 := by exact_mod_cast (show (a : ℝ) ≤ a' + 1 by linarith)
    have haa : a ≠ a' := fun hh => hne (by rw [hh])
    rcases (by omega : a' = a + 1 ∨ a' = a - 1) with hh | hh
    · have hR : (a' : ℝ) = a + 1 := by exact_mod_cast hh
      refine ⟨a + 1, b, plane_ext (by simp; linarith) (by simpa using h1), ?_, ?_⟩
      · simp [endpoints]
      · simp [endpoints, hh]
    · have hR : (a' : ℝ) = a - 1 := by exact_mod_cast hh
      refine ⟨a, b, plane_ext (by simp; linarith) (by simpa using h1), ?_, ?_⟩
      · simp [endpoints]
      · simp [endpoints, hh]

private lemma walls_meet' : ∀ i j : Fin 36, i ≠ j →
    wallSegment vtx i ∩ wallSegment vtx j ⊆
      ({vtx i, vtx (cyclicSucc i)} : Set Plane) ∩ ({vtx j, vtx (cyclicSucc j)} : Set Plane) := by
  intro i j hij p ⟨hpi, hpj⟩
  rw [wallSegment_eq] at hpi hpj
  obtain ⟨m, n, rfl, hmi, hmj⟩ := edge_inter (F_distinct i j hij) hpi hpj
  rw [F_endpoints] at hmi hmj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmi hmj
  have key : ∀ k : Fin 36, (m, n) = V k → mk (m : ℝ) (n : ℝ) = vtx k := by
    intro k hk
    simp only [vtx, ← hk]
  constructor
  · rcases hmi with h | h
    · left; exact key _ h
    · right; exact key _ h
  · rcases hmj with h | h
    · left; exact key _ h
    · right; exact key _ h


/-! ### The floor is connected -/

private lemma convex_cell (c : ℤ × ℤ) : Convex ℝ (cell c) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2, hx3⟩ := hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := hy
  have e : b = 1 - a := by linarith
  subst e
  have k0 : (a • x + (1 - a) • y) 0 = a * x 0 + (1 - a) * y 0 := by simp
  have k1 : (a • x + (1 - a) • y) 1 = a * x 1 + (1 - a) * y 1 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [k0]; nlinarith [mul_nonneg ha (sub_nonneg.2 hx0), mul_nonneg hb (sub_nonneg.2 hy0)]
  · rw [k0]; nlinarith [mul_nonneg ha (sub_nonneg.2 hx1), mul_nonneg hb (sub_nonneg.2 hy1)]
  · rw [k1]; nlinarith [mul_nonneg ha (sub_nonneg.2 hx2), mul_nonneg hb (sub_nonneg.2 hy2)]
  · rw [k1]; nlinarith [mul_nonneg ha (sub_nonneg.2 hx3), mul_nonneg hb (sub_nonneg.2 hy3)]

/-- The part of the floor lying in the closed cell `c`. -/
private def sc (c : ℤ × ℤ) : Set Plane := U ∩ cell c

private lemma cell_subset_K (c : ℤ × ℤ) (hc : c ∈ cellSet) : cell c ⊆ K :=
  fun _ h => Set.mem_biUnion (Finset.mem_coe.mpr hc) h

private lemma preconn_sc (c : ℤ × ℤ) (hc : c ∈ cellSet) : IsPreconnected (sc c) := by
  have h1 : openCell c ⊆ interior (cell c) :=
    interior_maximal (openCell_subset_cell c) (isOpen_openCell c)
  have hconv : IsPreconnected (interior (cell c)) := (convex_cell c).interior.isPreconnected
  apply hconv.subset_closure
  · intro q hq
    exact ⟨interior_mono (cell_subset_K c hc) hq, interior_subset hq⟩
  · intro q hq
    exact closure_mono h1 (cell_subset_closure_openCell c hq.2)

private lemma U_eq_union : U = ⋃ c ∈ (cellSet : Set (ℤ × ℤ)), sc c := by
  ext p
  constructor
  · intro hp
    have hK : p ∈ K := interior_subset hp
    obtain ⟨c, hc, hpc⟩ := (mem_K_iff p).mp hK
    exact Set.mem_biUnion (Finset.mem_coe.mpr hc) ⟨hp, hpc⟩
  · intro hp
    obtain ⟨c, _, hpc⟩ := Set.mem_iUnion₂.mp hp
    exact hpc.1

private lemma int_le_of_lt_succ {a b : ℤ} (h : (a : ℝ) < b + 1) : a ≤ b := by
  have : a < b + 1 := by exact_mod_cast h
  omega

private lemma mid_h_mem (x y : ℤ) (h1 : (x, y) ∈ cellSet) (h2 : (x, y + 1) ∈ cellSet) :
    mk (x + 1 / 2) (y + 1) ∈ U := by
  rw [mem_U_iff]
  rintro ⟨e1, e2⟩ ⟨c0, c1, c2, c3⟩
  simp only [mk_zero, mk_one] at c0 c1 c2 c3
  have i1 : e1 ≤ x := int_le_of_lt_succ (by linarith)
  have i2 : x ≤ e1 := int_le_of_lt_succ (by linarith)
  have i3 : e2 ≤ y + 1 := by exact_mod_cast (show (e2 : ℝ) ≤ y + 1 by linarith)
  have i4 : y ≤ e2 := int_le_of_lt_succ (by linarith)
  have hx : e1 = x := by omega
  rcases (by omega : e2 = y ∨ e2 = y + 1) with h | h
  · rw [hx, h]; exact h1
  · rw [hx, h]; exact h2

private lemma mid_v_mem (x y : ℤ) (h1 : (x, y) ∈ cellSet) (h2 : (x + 1, y) ∈ cellSet) :
    mk (x + 1) (y + 1 / 2) ∈ U := by
  rw [mem_U_iff]
  rintro ⟨e1, e2⟩ ⟨c0, c1, c2, c3⟩
  simp only [mk_zero, mk_one] at c0 c1 c2 c3
  have i1 : e1 ≤ x + 1 := by exact_mod_cast (show (e1 : ℝ) ≤ x + 1 by linarith)
  have i2 : x ≤ e1 := int_le_of_lt_succ (by linarith)
  have i3 : e2 ≤ y := int_le_of_lt_succ (by linarith)
  have i4 : y ≤ e2 := int_le_of_lt_succ (by linarith)
  have hy : e2 = y := by omega
  rcases (by omega : e1 = x ∨ e1 = x + 1) with h | h
  · rw [hy, h]; exact h1
  · rw [hy, h]; exact h2

private lemma sc_adj_h (x y : ℤ) (h1 : (x, y) ∈ cellSet) (h2 : (x, y + 1) ∈ cellSet) :
    (sc (x, y) ∩ sc (x, y + 1)).Nonempty := by
  refine ⟨mk (x + 1 / 2) (y + 1), ⟨mid_h_mem x y h1 h2, ?_⟩, ⟨mid_h_mem x y h1 h2, ?_⟩⟩
  · rw [mem_cell']
    simp only [mk_zero, mk_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [mem_cell']
    simp only [mk_zero, mk_one]
    refine ⟨by linarith, by linarith, by push_cast; linarith, by push_cast; linarith⟩

private lemma sc_adj_v (x y : ℤ) (h1 : (x, y) ∈ cellSet) (h2 : (x + 1, y) ∈ cellSet) :
    (sc (x, y) ∩ sc (x + 1, y)).Nonempty := by
  refine ⟨mk (x + 1) (y + 1 / 2), ⟨mid_v_mem x y h1 h2, ?_⟩, ⟨mid_v_mem x y h1 h2, ?_⟩⟩
  · rw [mem_cell']
    simp only [mk_zero, mk_one]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rw [mem_cell']
    simp only [mk_zero, mk_one]
    refine ⟨by push_cast; linarith, by push_cast; linarith, by linarith, by linarith⟩

private abbrev nadj (c d : ℤ × ℤ) : Prop :=
  (c.1 = d.1 ∧ (d.2 = c.2 + 1 ∨ c.2 = d.2 + 1)) ∨ (c.2 = d.2 ∧ (d.1 = c.1 + 1 ∨ c.1 = d.1 + 1))

private lemma sc_inter (c d : ℤ × ℤ) (hc : c ∈ cellSet) (hd : d ∈ cellSet) (h : nadj c d) :
    (sc c ∩ sc d).Nonempty := by
  rcases c with ⟨x, y⟩
  rcases d with ⟨x', y'⟩
  simp only [nadj] at h
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact sc_adj_h x y hc hd
  · rw [Set.inter_comm]; exact sc_adj_h x y' hd hc
  · exact sc_adj_v x y hc hd
  · rw [Set.inter_comm]; exact sc_adj_v x' y hd hc

private def stepF (F : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  F ∪ cellSet.filter (fun c => ∃ d ∈ F, nadj c d)

private lemma bfs : stepF^[20] ({(0, 0)} : Finset (ℤ × ℤ)) = cellSet := by decide +kernel

/-- Adjacent cells of the room have intersecting floor parts. -/
private def Q (c d : ℤ × ℤ) : Prop := (sc c ∩ sc d).Nonempty ∧ c ∈ cellSet ∧ d ∈ cellSet

private lemma Q_symm (a b : ℤ × ℤ) : Q a b →
    Q b a := fun ⟨h, ha, hb⟩ => ⟨by rwa [Set.inter_comm], hb, ha⟩

private lemma rtg_symm {α : Type} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

private lemma rtg_mono_tok {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen p a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

private lemma reach_step (F : Finset (ℤ × ℤ))
    (hF : ∀ x ∈ F, x ∈ cellSet ∧ Relation.ReflTransGen Q (0, 0) x) :
    ∀ x ∈ stepF F, x ∈ cellSet ∧ Relation.ReflTransGen Q (0, 0) x := by
  intro x hx
  unfold stepF at hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hF x h
  · obtain ⟨hxS, d, hd, hn⟩ := Finset.mem_filter.mp h
    obtain ⟨hdS, hdr⟩ := hF d hd
    refine ⟨hxS, hdr.tail ?_⟩
    exact Q_symm _ _ ⟨sc_inter x d hxS hdS hn, hxS, hdS⟩

private lemma reach_all : ∀ x ∈ cellSet, Relation.ReflTransGen Q (0, 0) x := by
  have key : ∀ k : ℕ, ∀ x ∈ stepF^[k] ({(0, 0)} : Finset (ℤ × ℤ)),
      x ∈ cellSet ∧ Relation.ReflTransGen Q (0, 0) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hx' : x = (0, 0) := Finset.mem_singleton.mp hx
      subst hx'
      exact ⟨by decide, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact reach_step _ ih
  intro x hx
  exact (key 20 x (by rw [bfs]; exact hx)).2

private lemma preconn_U : IsPreconnected U := by
  rw [U_eq_union]
  apply IsPreconnected.biUnion_of_reflTransGen (t := (cellSet : Set (ℤ × ℤ))) (s := sc)
  · intro i hi
    exact preconn_sc i (Finset.mem_coe.mp hi)
  · intro i hi j hj
    have h1 := rtg_symm Q_symm (reach_all i (Finset.mem_coe.mp hi))
    have h2 := reach_all j (Finset.mem_coe.mp hj)
    exact rtg_mono_tok (fun a b h => ⟨h.1, Finset.mem_coe.mpr h.2.1⟩) (h1.trans h2)

/-! ### The room -/

private lemma src0 : mk ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ∈ U := (mk_mem_U_iff 0 0).mpr F_src0

private lemma src4 : mk ((4 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ∈ U := (mk_mem_U_iff 4 0).mpr F_src4

private lemma vtx_injective : Function.Injective vtx := by
  intro i j h
  apply F_inj
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [vtx, mk_zero, mk_one] at h0 h1
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

private def room : PolygonalRoom where
  sideCount := 36
  atLeastThree := by norm_num
  vertex := vtx
  vertex_injective := vtx_injective
  inside := U
  inside_isOpen := isOpen_interior
  inside_nonempty := ⟨_, src0⟩
  inside_preconnected := preconn_U
  inside_bounded := bounded_U
  regular_inside := regular_U
  frontier_eq_walls := frontier_eq_walls'
  walls_meet_only_at_shared_endpoints := walls_meet'


/-! ### What the room provides: tangents, and the dark lattice points -/

private lemma dist_sq (q p : Plane) : dist q p ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq']
  simp only [PiLp.sub_apply]

private lemma dist_lt_of_sq (x ε s : ℝ) (hε : 0 < ε) (hx : 0 ≤ x) (h : x ^ 2 = s ^ 2)
    (h1 : -(ε / 2) ≤ s) (h2 : s ≤ ε / 2) : x < ε := by
  by_contra hc
  have hc' := not_lt.mp hc
  have a1 : ε * ε ≤ x * x := mul_le_mul hc' hc' hε.le hx
  nlinarith [mul_pos hε hε, mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ ε / 2 + s)]

/-- Small steps along a horizontal edge stay on the edge. -/
private lemma shift_h (a b : ℤ) (p : Plane) (hp : p ∈ edgeSet (true, a, b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, s ≠ 0 ∧ -(ε / 2) ≤ s ∧ s ≤ ε / 2 ∧ mk (p 0 + s) (p 1) ∈ edgeSet (true, a, b) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (ε / 2) (1 / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := by rw [hδ]; exact min_le_left _ _
  by_cases hc : p 0 ≤ a + 1 / 2
  · refine ⟨δ, hδ0.ne', by linarith, hδ2, ?_⟩
    rw [mem_h_edge]
    simp only [mk_zero, mk_one]
    exact ⟨h1, by linarith, by linarith⟩
  · have hc' := not_le.mp hc
    refine ⟨-δ, neg_ne_zero.mpr hδ0.ne', by linarith, by linarith, ?_⟩
    rw [mem_h_edge]
    simp only [mk_zero, mk_one]
    exact ⟨h1, by linarith, by linarith⟩

/-- Small steps along a vertical edge stay on the edge. -/
private lemma shift_v (a b : ℤ) (p : Plane) (hp : p ∈ edgeSet (false, a, b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, s ≠ 0 ∧ -(ε / 2) ≤ s ∧ s ≤ ε / 2 ∧ mk (p 0) (p 1 + s) ∈ edgeSet (false, a, b) := by
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (ε / 2) (1 / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_right _ _
  have hδ2 : δ ≤ ε / 2 := by rw [hδ]; exact min_le_left _ _
  by_cases hc : p 1 ≤ b + 1 / 2
  · refine ⟨δ, hδ0.ne', by linarith, hδ2, ?_⟩
    rw [mem_v_edge]
    simp only [mk_zero, mk_one]
    exact ⟨h1, by linarith, by linarith⟩
  · have hc' := not_le.mp hc
    refine ⟨-δ, neg_ne_zero.mpr hδ0.ne', by linarith, by linarith, ?_⟩
    rw [mem_v_edge]
    simp only [mk_zero, mk_one]
    exact ⟨h1, by linarith, by linarith⟩

private lemma edge_frontier {e : Edge} (he : e ∈ BE) {p : Plane} (hp : p ∈ edgeSet e) :
    p ∈ frontier room.inside := by
  have hU : IsOpen U := isOpen_interior
  have h := edge_sub_frontier he hp
  change p ∈ frontier U
  rw [hU.frontier_eq]
  exact h

/-- At a point of a horizontal boundary edge a wall tangent is horizontal. -/
private lemma tang_h {p d : Plane} (hT : IsWallTangentAt room p d) {a b : ℤ}
    (he : ((true, a, b) : Edge) ∈ BE) (hp : p ∈ edgeSet (true, a, b)) : d 1 = 0 := by
  obtain ⟨_, _, ε, hε, hfr⟩ := hT
  obtain ⟨s, hs0, hs1, hs2, hq⟩ := shift_h a b p hp ε hε
  have hdist : dist (mk (p 0 + s) (p 1)) p < ε := by
    refine dist_lt_of_sq _ ε s hε dist_nonneg ?_ hs1 hs2
    rw [dist_sq]
    simp only [mk_zero, mk_one]
    ring
  obtain ⟨t, ht⟩ := (hfr _ hdist).mp (edge_frontier he hq)
  have e0 := congrArg (fun v : Plane => v 0) ht
  have e1 := congrArg (fun v : Plane => v 1) ht
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk_zero, mk_one] at e0 e1
  have h1 : t * d 1 = 0 := by linarith
  have ht0 : t ≠ 0 := by
    intro h0
    apply hs0
    rw [h0] at e0
    linarith
  exact (mul_eq_zero.mp h1).resolve_left ht0

/-- At a point of a vertical boundary edge a wall tangent is vertical. -/
private lemma tang_v {p d : Plane} (hT : IsWallTangentAt room p d) {a b : ℤ}
    (he : ((false, a, b) : Edge) ∈ BE) (hp : p ∈ edgeSet (false, a, b)) : d 0 = 0 := by
  obtain ⟨_, _, ε, hε, hfr⟩ := hT
  obtain ⟨s, hs0, hs1, hs2, hq⟩ := shift_v a b p hp ε hε
  have hdist : dist (mk (p 0) (p 1 + s)) p < ε := by
    refine dist_lt_of_sq _ ε s hε dist_nonneg ?_ hs1 hs2
    rw [dist_sq]
    simp only [mk_zero, mk_one]
    ring
  obtain ⟨t, ht⟩ := (hfr _ hdist).mp (edge_frontier he hq)
  have e0 := congrArg (fun v : Plane => v 0) ht
  have e1 := congrArg (fun v : Plane => v 1) ht
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mk_zero, mk_one] at e0 e1
  have h1 : t * d 0 = 0 := by linarith
  have ht0 : t ≠ 0 := by
    intro h0
    apply hs0
    rw [h0] at e1
    linarith
  exact (mul_eq_zero.mp h1).resolve_left ht0

private lemma wall_edge {p : Plane} (hp : p ∈ frontier U) : ∃ e ∈ BE, p ∈ edgeSet e := by
  rw [frontier_eq_walls'] at hp
  obtain ⟨i, hi⟩ := hp
  rw [wallSegment_eq] at hi
  exact ⟨wallE i, mem_BE.mpr ⟨i, rfl⟩, hi⟩

private lemma tangent_U (p d : Plane) (h : IsWallTangentAt room p d) :
    (d 1 = 0 ∧ ∃ k : ℤ, p 1 = k) ∨ (d 0 = 0 ∧ ∃ k : ℤ, p 0 = k) := by
  obtain ⟨e, he, hpe⟩ := wall_edge (show p ∈ frontier U from h.2.1)
  obtain ⟨β, a, b⟩ := e
  cases β
  · right
    exact ⟨tang_v h he hpe, a, hpe.1⟩
  · left
    exact ⟨tang_h h he hpe, b, hpe.1⟩

private lemma lattice_endpoint (e : Edge) (a b : ℤ) (h : mk (a : ℝ) (b : ℝ) ∈ edgeSet e) :
    (a, b) ∈ endpoints e := by
  obtain ⟨β, a', b'⟩ := e
  cases β
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [mk_zero, mk_one] at h1 h2 h3
    have i1 : a = a' := by exact_mod_cast h1
    have i2 : b' ≤ b := by exact_mod_cast h2
    have i3 : b ≤ b' + 1 := by
      exact_mod_cast (show (b : ℝ) ≤ ((b' + 1 : ℤ) : ℝ) by push_cast; exact h3)
    simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [mk_zero, mk_one] at h1 h2 h3
    have i1 : b = b' := by exact_mod_cast h1
    have i2 : a' ≤ a := by exact_mod_cast h2
    have i3 : a ≤ a' + 1 := by
      exact_mod_cast (show (a : ℝ) ≤ ((a' + 1 : ℤ) : ℝ) by push_cast; exact h3)
    simp only [endpoints, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

private lemma endpoint_mem_edge (e : Edge) (u : ℤ × ℤ) (h : u ∈ endpoints e) :
    mk (u.1 : ℝ) (u.2 : ℝ) ∈ edgeSet e := by
  obtain ⟨β, a, b⟩ := e
  cases β
  · simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · rw [mem_v_edge]
      simp only [mk_zero, mk_one]
      exact ⟨trivial, le_refl _, by linarith⟩
    · rw [mem_v_edge]
      simp only [mk_zero, mk_one]
      push_cast
      exact ⟨trivial, by linarith, le_refl _⟩
  · simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · rw [mem_h_edge]
      simp only [mk_zero, mk_one]
      exact ⟨trivial, le_refl _, by linarith⟩
    · rw [mem_h_edge]
      simp only [mk_zero, mk_one]
      push_cast
      exact ⟨trivial, by linarith, le_refl _⟩

private lemma not_inside_U (a b : ℤ) (hab : ¬ (Even a ∧ Even b)) : mk (a : ℝ) (b : ℝ) ∉ U := by
  intro h
  rw [mk_mem_U_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have b1 : -2 ≤ a - 1 := (mem_cellSet_bounds _ h1).1
  have b2 : a - 1 ≤ 5 := (mem_cellSet_bounds _ h1).2.1
  have b3 : -3 ≤ b - 1 := (mem_cellSet_bounds _ h1).2.2.1
  have b4 : b - 1 ≤ 1 := (mem_cellSet_bounds _ h1).2.2.2
  have hin := F_inside a (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    b (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨h1, h2, h3, h4⟩
  exact hab ⟨Int.even_iff.mpr hin.1, Int.even_iff.mpr hin.2⟩

private lemma no_tangent_U (a b : ℤ) (hab : ¬ (Even a ∧ Even b)) (d : Plane) :
    ¬ IsWallTangentAt room (mk (a : ℝ) (b : ℝ)) d := by
  intro hT
  obtain ⟨e, he, hpe⟩ := wall_edge (show mk (a : ℝ) (b : ℝ) ∈ frontier U from hT.2.1)
  have hend : (a, b) ∈ endpoints e := lattice_endpoint e a b hpe
  obtain ⟨i, hi⟩ := mem_BE.mp he
  rw [← hi, F_endpoints] at hend
  obtain ⟨k, hk⟩ : ∃ k : Fin 36, V k = (a, b) := by
    rcases Finset.mem_insert.mp hend with h | h
    · exact ⟨i, h.symm⟩
    · exact ⟨cyclicSucc i, (Finset.mem_singleton.mp h).symm⟩
  have hk1 : (V k).1 = a := by rw [hk]
  have hk2 : (V k).2 = b := by rw [hk]
  obtain ⟨⟨e1, he1, hh1, hm1⟩, ⟨e2, he2, hh2, hm2⟩⟩ := F_corner k (by
    intro h1 h2
    rw [hk1] at h1
    rw [hk2] at h2
    exact hab ⟨Int.even_iff.mpr h1, Int.even_iff.mpr h2⟩)
  have hp1 := endpoint_mem_edge e1 (V k) hm1
  have hp2 := endpoint_mem_edge e2 (V k) hm2
  rw [hk1, hk2] at hp1 hp2
  obtain ⟨β1, a1, b1⟩ := e1
  obtain ⟨β2, a2, b2⟩ := e2
  simp only at hh1 hh2
  subst hh1
  subst hh2
  have d1 := tang_h hT he1 hp1
  have d0 := tang_v hT he2 hp2
  apply hT.1
  apply plane_ext
  · simpa using d0
  · simpa using d1

private theorem hyp_room : Hyp room where
  tangent := tangent_U
  not_inside := not_inside_U
  no_tangent := no_tangent_U


/-! ### No light path between the two dark points -/

private theorem no_path (R : PolygonalRoom) (H : Hyp R) (pa pb qa qb : ℤ) (hpa : Even pa)
    (hpb : Even pb) (hqa : Even qa) (hqb : Even qb)
    (P : LightPath R (mk (pa : ℝ) (pb : ℝ)) (mk (qa : ℝ) (qb : ℝ))) : False := by
  classical
  let pt : ℕ → Plane := fun i =>
    if h : i < P.reflectionCount + 2 then P.point ⟨i, h⟩ else mk (pa : ℝ) (pb : ℝ)
  let tan : ℕ → Plane := fun i =>
    if h : i < P.reflectionCount then P.reflectionTangent ⟨i, h⟩ else 0
  have hpt : ∀ i (h : i < P.reflectionCount + 2), pt i = P.point ⟨i, h⟩ :=
    fun i h => dite_eq_left h
  have htn : ∀ i (h : i < P.reflectionCount), tan i = P.reflectionTangent ⟨i, h⟩ :=
    fun i h => dite_eq_left h
  refine no_path_aux R H P.reflectionCount pt tan pa pb qa qb hpa hpb hqa hqb ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hpt 0 (by omega)]
    exact P.starts_at_source
  · rw [hpt (P.reflectionCount + 1) (by omega)]
    exact P.ends_at_target
  · intro i hi
    rw [hpt i (by omega), hpt (i + 1) (by omega)]
    exact P.leg_nondegenerate ⟨i, by omega⟩
  · intro i hi
    rw [hpt i (by omega), hpt (i + 1) (by omega)]
    exact P.open_legs_inside ⟨i, by omega⟩
  · intro i hi
    rw [hpt (i + 1) (by omega), htn i hi]
    exact P.reflections_on_smooth_walls ⟨i, hi⟩
  · intro i hi
    rw [hpt i (by omega), hpt (i + 1) (by omega), hpt (i + 2) (by omega), htn i hi]
    exact P.specular_law ⟨i, hi⟩

/-- Not every point of every polygonal room illuminates every other point: in the room whose open
floor is the interior of the union of the 19 closed unit squares with lower left corners
`(-2, -3)`, `(-2, -2)`, `(-2, 0)`, `(-1, -2)`, `(-1, -1)`, `(-1, 0)`, `(-1, 1)`, `(0, -1)`,
`(0, 0)`, `(1, 0)`, `(1, 1)`, `(2, 0)`, `(3, -1)`, `(3, 0)`, `(3, 1)`, `(4, -2)`, `(4, -1)`,
`(4, 0)`, `(5, -1)` (a rectilinear polygon whose boundary has 36 unit walls and 34 corners), no
light path with any finite number of reflections joins the floor point `(0, 0)` to the floor point
`(4, 0)`, and the two points are distinct, so `(0, 0)` does not illuminate `(4, 0)`. As in
`LightPath`, light is reflected only at locally straight wall points and is absorbed at the
corners of the polygon. This is a room checked directly in Lean by unfolding the light path to a
straight line; it is not claimed to be Tokarsky's own room. Source: D. Eppstein, The Geometry
Junkyard: Open Problems, item 'Mirrored room illumination'; the existence of polygonal rooms with
two points that do not illuminate each other is due to G. W. Tokarsky, Polygonal rooms not
illuminable from every point, Amer. Math. Monthly 102 (1995), no. 10, 867-879, DOI
10.1080/00029890.1995.12004679, and to M. Boshernitzan, as recalled by S. Lelièvre, T. Monteil and
B. Weiss, Everything is illuminated, Geom. Topol. 20 (2016), arXiv:1407.2975,
https://arxiv.org/abs/1407.2975. -/
theorem everyPointIlluminatesEveryPoint_refuted : ¬ everyPointIlluminatesEveryPoint := by
  intro h
  have key := h room (mk ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ)) src0 (mk ((4 : ℤ) : ℝ) ((0 : ℤ) : ℝ)) src4
  rcases key with heq | hne
  · have := congrArg (fun v : Plane => v 0) heq
    simp only [mk_zero] at this
    norm_num at this
  · obtain ⟨P⟩ := hne
    exact no_path room hyp_room 0 0 4 0 ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ ⟨2, by norm_num⟩
      ⟨0, by norm_num⟩ P

end

end MathlibExt.Geometry.MirroredRoomIlluminationAMR38Problem0009Wanted
