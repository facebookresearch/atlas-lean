/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.TriangleChamberFan
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace

/-! # Euclidean charts on the finite chamber quotient -/

public noncomputable section
open Set Function Topology Convexity
open scoped unitInterval
namespace TriangleSurface
namespace Chambers

variable {D : Type*} (C : Chambers D) (p : Equiv.Perm (Fin 3)) {a : D} (q : (C.ends p).Tour a)
local notation "Disc" => Metric.closedBall (0 : ℂ) 1
local notation "Param" => Σ _ : Fin q.length × Bool, I × I

private def phase (i : Fin q.length) (b : Bool) (t : I) : Circle :=
  AddCircle.homeomorphCircle (by exact_mod_cast q.pos.ne' : (q.length : ℝ) ≠ 0) (Angle.coord i b t)

private def polar (x : Param) : Disc := ⟨(x.2.1.val : ℂ) * C.phase p q x.1.1 x.1.2 x.2.2, by
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg x.2.1.2.1]; exact x.2.1.2.2⟩

private lemma polar_norm (x : Param) : ‖(C.polar p q x : ℂ)‖ = x.2.1.val := by
  simp [polar, abs_of_nonneg x.2.1.2.1]

private lemma polar_onto : Surjective (C.polar p q) := by
  intro z
  let r : I := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.2⟩
  by_cases hz : z.val = 0
  · exact ⟨⟨(⟨0, q.pos⟩, false), 0, 0⟩, Subtype.ext (by simp [polar, hz])⟩
  have nz : (‖z.val‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  let v : Circle := ⟨z.val / (‖z.val‖ : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr; simp [hz]⟩
  let homeo := AddCircle.homeomorphCircle (by exact_mod_cast q.pos.ne' : (q.length : ℝ) ≠ 0)
  obtain ⟨i, b, t, eq⟩ := Angle.onto q.pos (homeo.symm v)
  refine ⟨⟨(i, b), r, t⟩, Subtype.ext ?_⟩
  change (‖z.val‖ : ℂ) * (homeo (Angle.coord i b t) : Circle) = z.val
  rw [eq, homeo.apply_symm_apply]; change _ * (z.val / _) = _; field_simp

private lemma polar_q : IsQuotientMap (C.polar p q) := by
  apply IsQuotientMap.of_surjective_continuous (C.polar_onto p q)
  apply continuous_sigma; intro k; apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_subtype_val.comp ((AddCircle.homeomorphCircle _).continuous.comp
      (Angle.continuous_coord k.1 k.2))).comp continuous_snd)

private def sectorPoint (x : Param) := C.fanPoint p q x.1.1 x.1.2 x.2.1 x.2.2

private lemma kernel (x y : Param) : C.sectorPoint p q x = C.sectorPoint p q y ↔
    C.polar p q x = C.polar p q y := by
  obtain ⟨⟨i, b⟩, r, t⟩ := x; obtain ⟨⟨j, c⟩, s, u⟩ := y
  rw [sectorPoint, sectorPoint, fan_fibers]; constructor
  · rintro ⟨rfl, rfl | eq⟩
    · apply Subtype.ext; simp [polar]
    · apply Subtype.ext; simp only [polar, phase, eq]
  · intro h
    have rs : r = s := Subtype.ext ((C.polar_norm p q _).symm.trans
      ((congrArg (fun v : Disc ↦ ‖v.val‖) h).trans (C.polar_norm p q _)))
    subst s; refine ⟨rfl, ?_⟩; by_cases z : r = 0
    · exact Or.inl z
    · apply Or.inr
      have nonzero : (q.length : ℝ) ≠ 0 := by exact_mod_cast q.pos.ne'
      apply (AddCircle.homeomorphCircle nonzero).injective
      apply Subtype.ext
      apply mul_left_cancel₀ (a := (r.val : ℂ)) (by exact_mod_cast unitInterval.coe_ne_zero.mpr z)
      exact congrArg Subtype.val h

def discMap : C(Disc, C.Space) := by
  let g := C.sectorPoint p q ∘ surjInv (C.polar_onto p q)
  have val (x : Param) : g (C.polar p q x) = C.sectorPoint p q x :=
    (C.kernel p q _ _).mpr (surjInv_eq ..)
  refine ⟨g, (C.polar_q p q).continuous_iff.mpr ?_⟩
  rw [show g ∘ C.polar p q = C.sectorPoint p q from funext val]
  apply continuous_sigma; intro k
  exact (C.point (C.row p q k.1 k.2)).continuous.comp (cap_continuous p)

private lemma disc_val (x : Param) : C.discMap p q (C.polar p q x) = C.sectorPoint p q x := by
  change C.sectorPoint p q (surjInv (C.polar_onto p q) (C.polar p q x)) = _
  exact (C.kernel p q _ _).mpr (surjInv_eq (C.polar_onto p q) _)

private lemma disc_emb [Finite D] : IsEmbedding (C.discMap p q) := by
  apply IsClosedEmbedding.toIsEmbedding; apply (C.discMap p q).continuous.isClosedEmbedding
  intro x y h; obtain ⟨x, rfl⟩ := C.polar_onto p q x; obtain ⟨y, rfl⟩ := C.polar_onto p q y
  rw [disc_val, disc_val] at h; exact (C.kernel p q _ _).mp h

private def inner : Metric.ball (0 : ℂ) 1 → Disc := Set.inclusion Metric.ball_subset_closedBall

private lemma openImage :
    Set.range (C.discMap p q ∘ inner) = {x | 1 / 4 < C.test {p 0} a x} := by
  classical
  ext x; constructor
  · rintro ⟨z, rfl⟩; obtain ⟨⟨⟨i, b⟩, r, t⟩, eq⟩ := C.polar_onto p q (inner z)
    have hn := C.polar_norm p q ⟨(i, b), r, t⟩; rw [eq] at hn
    have lt : r.val < 1 := by rw [←hn]; exact mem_ball_zero_iff.mp z.2
    change 1 / 4 < C.test {p 0} a (C.discMap p q (inner z)); rw [←eq, disc_val]
    change 1 / 4 < C.test {p 0} a (C.point (C.row p q i b) (capWeights p r t))
    rw [test_point]; have path := (C.in_rows p q _).mpr ⟨i, b, rfl⟩
    simpa [path, cap_apply] using (show 1 / 4 < 1 - 3 / 4 * r.val by linarith)
  · obtain ⟨d, w, rfl⟩ := C.reps x
    change 1 / 4 < C.test {p 0} a (C.point d w) → _
    rw [test_point]; simp only [Finset.mem_singleton, Finset.prod_singleton]
    split_ifs with h
    · intro hw; obtain ⟨i, b, rfl⟩ := (C.in_rows p q _).mp h
      obtain ⟨r, t, rfl⟩ := cap_onto p w hw.le
      rw [cap_apply] at hw; change 1 / 4 < 1 - 3 / 4 * r.val at hw
      let v : Param := ⟨(i, b), r, t⟩
      refine ⟨⟨(C.polar p q v).val, mem_ball_zero_iff.mpr ?_⟩, C.disc_val p q v⟩
      rw [polar_norm]; change r.val < 1; linarith
    · norm_num

private def planeToStar :=
  C.discMap p q ∘ inner ∘ (Homeomorph.unitBall : ℂ ≃ₜ Metric.ball (0 : ℂ) 1)

private lemma star_emb [Finite D] : IsOpenEmbedding (C.planeToStar p q) := by
  have incl : IsEmbedding inner := IsEmbedding.inclusion Metric.ball_subset_closedBall
  have emb := (C.disc_emb p q).comp (incl.comp (Homeomorph.unitBall (E:=ℂ)).isEmbedding)
  refine ⟨emb, ?_⟩
  change IsOpen (Set.range ((C.discMap p q ∘ inner) ∘ (Homeomorph.unitBall (E:=ℂ))))
  rw [Set.range_comp, (Homeomorph.unitBall (E:=ℂ)).surjective.range_eq, Set.image_univ, openImage]
  exact isOpen_lt continuous_const (C.test _ _).continuous

def chart [Finite D] : OpenPartialHomeomorph C.Space ℂ :=
  ((C.star_emb p q).toOpenPartialHomeomorph _).symm

lemma chart_source [Finite D] : (C.chart p q).source = {x | 1 / 4 < C.test {p 0} a x} := by
  unfold chart
  rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
  change Set.range ((C.discMap p q ∘ inner) ∘ (Homeomorph.unitBall (E:=ℂ))) = _
  rw [Set.range_comp, (Homeomorph.unitBall (E:=ℂ)).surjective.range_eq, Set.image_univ, openImage]

lemma chart_cover [Finite D] (x : C.Space) :
    ∃ e : OpenPartialHomeomorph C.Space ℂ, x ∈ e.source := by
  classical
  obtain ⟨d, w, rfl⟩ := C.reps x
  have hi : ∃ i, 1 / 4 < w.weights i := by
    by_contra! hn; have s := w.total_of_fintype; rw [Fin.sum_univ_three] at s
    linarith [hn 0, hn 1, hn 2]
  obtain ⟨i, hi⟩ := hi; let p := Equiv.swap (0 : Fin 3) i
  let q := (C.ends p).tour d
  refine ⟨C.chart p q, ?_⟩; rw [chart_source]; change 1 / 4 < C.test {p 0} d (C.point d w)
  rw [test_point]; have h : C.Walk (fun i ↦ i ∉ ({p 0} : Finset _)) d d := .refl _
  rw [ite_eq_left h, Finset.prod_singleton]; simpa [p] using hi

-- The marked sectors traverse the boundary of this disk once. Keeping the radius in the
-- formula makes the center case explicit and avoids choosing an argument at the origin.
lemma disk_sector (i : Fin q.length) (b : Bool) (r t : I) :
    ∃ z : Metric.closedBall (0 : ℂ) 1,
      z.val = (r.val : ℂ) * ((AddCircle.homeomorphCircle
        (by exact_mod_cast q.pos.ne' : (q.length : ℝ) ≠ 0) (Angle.coord i b t) : Circle) : ℂ) ∧
      C.discMap p q z = C.point (C.row p q i b) (capWeights p r t) :=
  ⟨C.polar p q ⟨(i, b), r, t⟩, rfl, C.disc_val p q _⟩

lemma disc_embedding [Finite D] : IsClosedEmbedding (C.discMap p q) :=
  (C.discMap p q).continuous.isClosedEmbedding (C.disc_emb p q).injective

-- At the link radius the angular seam is the only identification.
def linkPoint (z : Circle) :=
  C.discMap p q ⟨z.val, mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩

private lemma linkEmbedding [Finite D] : IsEmbedding (C.linkPoint p q) := by
  let f (z : Circle) : Disc := ⟨z.val, mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  have ef := cf.isClosedEmbedding (show Injective f from fun _ _ eq ↦
    Subtype.ext (congrArg (fun z : Disc ↦ z.val) eq))
  exact (C.disc_emb p q).comp ef.toIsEmbedding

lemma link_range : Set.range (C.linkPoint p q) = {x | C.test {p 0} a x = 1 / 4} := by
  classical
  ext x; constructor
  · rintro ⟨z, rfl⟩
    let u : Disc := ⟨z.val, mem_closedBall_zero_iff.mpr (Circle.norm_coe z).le⟩
    obtain ⟨⟨⟨i, b⟩, r, t⟩, eq⟩ := C.polar_onto p q u
    have hn := C.polar_norm p q ⟨(i, b), r, t⟩; rw [eq] at hn
    have hr : r.val = 1 := hn.symm.trans (Circle.norm_coe z)
    change C.test {p 0} a (C.discMap p q u) = 1 / 4; rw [←eq, disc_val]
    change C.test {p 0} a (C.point (C.row p q i b) (capWeights p r t)) = _
    rw [test_point]; have path := (C.in_rows p q _).mpr ⟨i, b, rfl⟩
    simp [path, cap_apply, hr]; norm_num
  · obtain ⟨d, w, rfl⟩ := C.reps x; change C.test {p 0} a (C.point d w) = 1 / 4 → _
    rw [test_point]; simp only [Finset.mem_singleton, Finset.prod_singleton]
    split_ifs with h
    · intro hw; obtain ⟨i, b, rfl⟩ := (C.in_rows p q _).mp h
      obtain ⟨r, t, rfl⟩ := cap_onto p w hw.ge
      rw [cap_apply] at hw; change 1 - 3 / 4 * r.val = 1 / 4 at hw
      let v : Param := ⟨(i, b), r, t⟩
      have hn : ‖(C.polar p q v).val‖ = 1 :=
        (C.polar_norm p q v).trans (by change r.val = 1; linarith)
      exact ⟨⟨(C.polar p q v).val, mem_sphere_zero_iff_norm.mpr hn⟩, C.disc_val p q v⟩
    · norm_num

/-- **The link at the marked vertex of a finite chamber surface is a circle.**

Fix a finite chamber structure, a permutation $p$ of the three colors, a chamber $a$ and a
tour $q$ of length $n$ from $a$ (its first row starts at $a$) for the crossings of the sides
opposite $p(2)$ and $p(1)$. Let $L$ be the set of points $x$ of the chamber quotient, with
the subspace topology, such that `test {p 0} a x = 1 / 4`: $x$ is represented in a chamber
reachable from $a$ without crossing a side opposite $p(0)$, with weight $1/4$ at $p(0)$.
Then `linkCircle` is the homeomorphism from the unit circle onto $L$ that sends
$\exp(2\pi i\theta/n)$, for $k < n$ and $t \in [0, 1]$, to the point of the $k$-th chamber of
the first row with weights $1/4$, $3(1-t)/4$, $3t/4$ at $p(0)$, $p(1)$, $p(2)$ when
$\theta = k + t/2$, and to the point of the $k$-th chamber of the second row with the same
weights when $\theta = k + 1 - t/2$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 10(a), printed p. 131. -/
def linkCircle [Finite D] : Circle ≃ₜ {x : C.Space // C.test {p 0} a x = 1 / 4} :=
  (C.linkEmbedding p q).toHomeomorph.trans (Homeomorph.setCongr (C.link_range p q))

end Chambers
end TriangleSurface
