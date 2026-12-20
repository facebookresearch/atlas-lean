/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SemiSimplicialObject.SingleTetrahedronFaces
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Tactic

/-! # Two angular coordinates on the tetrahedron with paired faces -/
public noncomputable section

open Function Set Metric Topology ContinuousMap Convexity
namespace SingleTetrahedron
local notation "I" => unitInterval
local notation "Par" k:arg => StdSimplex ℝ (Fin (k + 1))
local notation "skip" j:arg => Fin.succAboveOrderEmb j
local notation "Cube" => I × I × I
local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "S" => Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1
local notation "T" => AddCircle (1 : ℝ)
private def mk {n : ℕ} (p : Fin (n + 1) → ℝ) (h : ∀ i, 0 ≤ p i) (s : ∑ i, p i = 1) :
    Par n where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg := fun i ↦ h i
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; exact s

private def weights4 (t u v : I) : Fin 4 → ℝ :=
  ![(1 - t.val) * (1 - u.val), (1 - t.val) * u.val, t.val * (1 - v.val),
    t.val * v.val]

/-- **The tetrahedron point with mass and edge parameters.**

For $t, u, v$ in the unit interval, `fill t u v` is the point of the standard 3-simplex
with barycentric weights $((1-t)(1-u),\ (1-t)u,\ t(1-v),\ tv)$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def fill (t u v : I) : Par 3 :=
  mk (weights4 t u v)
    (by
      intro i; fin_cases i
      · exact mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr u.2.2)
      · exact mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1
      · exact mul_nonneg t.2.1 (sub_nonneg.mpr v.2.2)
      · exact mul_nonneg t.2.1 v.2.1)
    (by rw [Fin.sum_univ_four]; simp [weights4]; ring)

lemma fill_weights (t u v : I) (i : Fin 4) :
    (fill t u v).weights i =
      ![(1 - t.val) * (1 - u.val), (1 - t.val) * u.val, t.val * (1 - v.val),
          t.val * v.val]
        i :=
  by unfold fill mk weights4; rfl

private def box : C(Cube, Par 3) :=
  ⟨fun p ↦ fill p.1 p.2.1 p.2.2, by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
    apply continuous_pi; intro i
    change Continuous (fun p : Cube ↦ (fill p.1 p.2.1 p.2.2).weights i)
    simp_rw [fill_weights]; fin_cases i <;> fun_prop⟩

private lemma divide (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ u : I, (a + b) * (1 - u.val) = a ∧ (a + b) * u.val = b := by
  by_cases e : a + b = 0
  · refine ⟨0, ?_, ?_⟩ <;> simp [e] <;> linarith
  · have h : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm e)
    let u : I := ⟨b / (a + b), div_nonneg hb h.le, (div_le_one h).mpr (by linarith)⟩
    have v : (a + b) * u.val = b := by change (a + b) * (b / (a + b)) = b; field_simp
    refine ⟨u, ?_, v⟩; rw [mul_sub, mul_one, v]; ring

private lemma box_onto : Surjective box := by
  intro w; have s := w.total_of_fintype; rw [Fin.sum_univ_four] at s
  let t : I :=
    ⟨w.weights 2 + w.weights 3, add_nonneg (w.weights_nonneg _) (w.weights_nonneg _),
      by linarith [w.weights_nonneg 0, w.weights_nonneg 1]⟩
  have h : 1 - t.val = w.weights 0 + w.weights 1 := by
    change 1 - (w.weights 2 + w.weights 3) = _; linarith
  obtain ⟨u, au, bu⟩ := divide _ _ (w.weights_nonneg 0) (w.weights_nonneg 1)
  obtain ⟨v, av, bv⟩ := divide _ _ (w.weights_nonneg 2) (w.weights_nonneg 3)
  refine ⟨(t, u, v), ?_⟩; apply StdSimplex.ext; ext i
  change (fill t u v).weights i = _; rw [fill_weights, h]; fin_cases i <;> assumption

-- A compact surjection lets us descend the continuous formula on the parameter cube.
private lemma boxQ : IsQuotientMap box := by
  let _ : T2Space (Par 3) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).t2Space
  exact IsQuotientMap.of_surjective_continuous box_onto box.continuous

private def triA (t v : I) : Par 2 :=
  mk ![1 - t.val, t.val * (1 - v.val), t.val * v.val]
    (by
      intro i; fin_cases i
      · exact sub_nonneg.mpr t.2.2
      · exact mul_nonneg t.2.1 (sub_nonneg.mpr v.2.2)
      · exact mul_nonneg t.2.1 v.2.1)
    (by rw [Fin.sum_univ_three]; simp; ring)

private def triB (t u : I) : Par 2 :=
  mk ![(1 - t.val) * (1 - u.val), (1 - t.val) * u.val, t.val]
    (by
      intro i; fin_cases i
      · exact mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr u.2.2)
      · exact mul_nonneg (sub_nonneg.mpr t.2.2) u.2.1
      · exact t.2.1)
    (by rw [Fin.sum_univ_three]; simp; ring)

private lemma trianglesA (w : Par 2) : ∃ t v, triA t v = w := by
  have s := w.total_of_fintype; rw [Fin.sum_univ_three] at s
  let t : I :=
    ⟨w.weights 1 + w.weights 2, add_nonneg (w.weights_nonneg _) (w.weights_nonneg _),
      by linarith [w.weights_nonneg 0]⟩
  obtain ⟨v, h, k⟩ := divide _ _ (w.weights_nonneg 1) (w.weights_nonneg 2)
  refine ⟨t, v, ?_⟩; apply StdSimplex.ext; ext i; fin_cases i
  · change 1 - (w.weights 1 + w.weights 2) = w.weights 0; linarith
  · exact h
  · exact k

private lemma trianglesB (w : Par 2) : ∃ t u, triB t u = w := by
  have s := w.total_of_fintype; rw [Fin.sum_univ_three] at s
  let t : I := ⟨w.weights 2, w.weights_nonneg _, w.weights_apply_le_one _⟩
  have h : 1 - t.val = w.weights 0 + w.weights 1 := by
    change 1 - w.weights 2 = _
    linarith
  obtain ⟨u, a, b⟩ := divide _ _ (w.weights_nonneg 0) (w.weights_nonneg 1)
  refine ⟨t, u, ?_⟩; apply StdSimplex.ext; ext i; fin_cases i
  · change (1 - t.val) * (1 - u.val) = _; rw [h]; exact a
  · change (1 - t.val) * u.val = _; rw [h]; exact b
  · rfl

private lemma isFace (i : Fin 4) (w : Par 2) (x : Par 3) (h : x.weights i = 0)
    (r : ∀ j : Fin 3, x.weights (i.succAbove j) = w.weights j) :
    w.map (skip i) = x := by
  apply StdSimplex.ext; ext j; by_cases e : j = i
  · subst j; rw [h]; apply Finsupp.mapDomain_of_notMem_range
    exact fun ⟨v, eq⟩ ↦ i.succAbove_ne v eq
  · obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq e; rw [r]
    exact Finsupp.mapDomain_apply_of_injective (skip i).injective _ v

private lemma leftEnds (t v : I) :
    (triA t v).map (skip (0 : Fin 4)) = fill t 1 v ∧
      (triA t v).map (skip (1 : Fin 4)) = fill t 0 v := by
  constructor <;> apply isFace
  · rw [fill_weights]; simp
  · intro j; fin_cases j <;> rw [fill_weights] <;> norm_num [Fin.succAbove, triA, mk]
  · rw [fill_weights]; simp
  · intro j; fin_cases j <;> rw [fill_weights] <;> norm_num [Fin.succAbove, triA, mk]

private lemma rightEnds (t u : I) :
    (triB t u).map (skip (2 : Fin 4)) = fill t u 1 ∧
      (triB t u).map (skip (3 : Fin 4)) = fill t u 0 := by
  constructor <;> apply isFace
  · rw [fill_weights]; simp
  · intro j; fin_cases j <;> rw [fill_weights] <;> norm_num [Fin.succAbove, triB, mk]
  · rw [fill_weights]; simp
  · intro j; fin_cases j <;> rw [fill_weights] <;> norm_num [Fin.succAbove, triB, mk]

lemma end_seams (t u : I) :
    point (fill t 1 u) = point (fill t 0 u) ∧
      point (fill t u 1) = point (fill t u 0) := by
  constructor
  · rw [← (leftEnds t u).1, ← (leftEnds t u).2]; exact (face_pairs _).1
  · rw [← (rightEnds t u).1, ← (rightEnds t u).2]; exact (face_pairs _).2

private def angle : C(I, Circle) :=
  ⟨fun s ↦ AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (s.val : T),
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).continuous.comp
      ((AddCircle.continuous_mk' _).comp continuous_subtype_val)⟩

private lemma angle_ends : angle 0 = angle 1 := by
  apply (congrArg (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)))
  exact (AddCircle.coe_zero (1 : ℝ)).trans (AddCircle.coe_period 1).symm

private lemma angle_onto : Surjective angle := by
  intro z
  let H := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨b, h, e⟩ := AddCircle.eq_coe_Ico (H.symm z)
  exact ⟨⟨b, h.1, h.2.le⟩, (congrArg H e).trans (H.apply_symm_apply z)⟩

private def wrap (x : I) : I :=
  if x = 1 then 0 else x

private lemma wrap_val (x : I) : (wrap x).val ∈ Ico (0 : ℝ) (0 + 1) := by
  unfold wrap; split_ifs with e
  · norm_num
  · exact
      ⟨x.property.1, by
        rw [zero_add]
        exact lt_of_le_of_ne x.property.2 (fun h ↦ e (Subtype.ext h))⟩

private lemma wrap_phase (x : I) : angle (wrap x) = angle x := by
  unfold wrap
  split_ifs with h
  · subst x; exact angle_ends
  · rfl

private lemma same_turn (x y : I) (h : angle x = angle y) : wrap x = wrap y := by
  apply Subtype.ext
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (wrap_val x) (wrap_val y)).mp
  exact
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
      ((wrap_phase x).trans (h.trans (wrap_phase y).symm))

private def spoke (a : ℝ) (u : I) : ℂ :=
  Real.sqrt a • (angle u).val

private lemma spoke_norm (a : ℝ) (u : I) : ‖spoke a u‖ = Real.sqrt a := by
  rw [spoke, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma spoke_eq (a : ℝ) (ha : 0 ≤ a) (u v : I) :
    spoke a u = spoke a v ↔ a = 0 ∨ angle u = angle v := by
  constructor
  · intro eq; by_cases h : a = 0
    · exact .inl h
    · right; apply Subtype.ext
      exact (smul_right_injective ℂ
        (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne ha (Ne.symm h)))) eq
  · rintro (rfl | e)
    · simp [spoke]
    · simp [spoke, e]

private lemma reaches (z : ℂ) : ∃ u : I, spoke (‖z‖ ^ 2) u = z := by
  by_cases h : z = 0
  · subst z; exact ⟨0, by simp [spoke]⟩
  · let p : Circle :=
      ⟨NormedSpace.normalize z,
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩
    obtain ⟨u, hu⟩ := angle_onto p; refine ⟨u, ?_⟩
    rw [spoke, hu, Real.sqrt_sq (norm_nonneg z)]
    exact NormedSpace.norm_smul_normalize z

private def xy (a b : ℂ) : V :=
  WithLp.toLp 2 ![a, b]

private def pair (t u v : I) : V :=
  xy (spoke (1 - t.val) u) (spoke t.val v)

private lemma pair_unit (t u v : I) : ‖pair t u v‖ = 1 := by
  have e := EuclideanSpace.norm_sq_eq (pair t u v); rw [Fin.sum_univ_two] at e
  change ‖pair t u v‖ ^ 2 = ‖spoke (1 - t.val) u‖ ^ 2 + ‖spoke t.val v‖ ^ 2 at e
  rw [spoke_norm, spoke_norm, Real.sq_sqrt (sub_nonneg.mpr t.property.2),
    Real.sq_sqrt t.property.1] at e
  nlinarith [norm_nonneg (pair t u v)]

private def target : C(Cube, S) :=
  ⟨fun p ↦ ⟨pair p.1 p.2.1 p.2.2, mem_sphere_zero_iff_norm.mpr (pair_unit ..)⟩,
    by
    apply Continuous.subtype_mk; apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro i; fin_cases i
    · change Continuous (fun p : Cube ↦ Real.sqrt (1 - p.1.val) • (angle p.2.1).val)
      fun_prop
    · change Continuous (fun p : Cube ↦ Real.sqrt p.1.val • (angle p.2.2).val)
      fun_prop⟩

private lemma target_surj : Surjective target := by
  intro y; have e := EuclideanSpace.norm_sq_eq y.val
  rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp y.property, one_pow] at e
  let t : I := ⟨‖y.val 1‖ ^ 2, sq_nonneg _, by linarith [sq_nonneg ‖y.val 0‖]⟩
  have a : 1 - t.val = ‖y.val 0‖ ^ 2 := by change 1 - ‖y.val 1‖ ^ 2 = _; linarith
  obtain ⟨u, eu⟩ := reaches (y.val 0); obtain ⟨v, ev⟩ := reaches (y.val 1)
  refine ⟨(t, u, v), Subtype.ext ?_⟩; ext i; fin_cases i
  · change spoke (1 - t.val) u = y.val 0; rw [a, eu]
  · exact ev

private lemma target_fiber (t u v s i j : I) :
    target (t, u, v) = target (s, i, j) ↔
      t = s ∧ (t = 1 ∨ angle u = angle i) ∧ (t = 0 ∨ angle v = angle j) := by
  constructor
  · intro h; have a := congrArg (fun p : S ↦ p.val 0) h
    have b := congrArg (fun p : S ↦ p.val 1) h
    change spoke (1 - t.val) u = spoke (1 - s.val) i at a
    change spoke t.val v = spoke s.val j at b
    have z := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) b
    change ‖spoke t.val v‖ ^ 2 = ‖spoke s.val j‖ ^ 2 at z
    rw [spoke_norm, spoke_norm, Real.sq_sqrt t.property.1,
      Real.sq_sqrt s.property.1] at z
    have ts : t = s := Subtype.ext z; subst s
    refine ⟨rfl, ?_, ?_⟩
    · exact
        ((spoke_eq _ (sub_nonneg.mpr t.property.2) u i).mp a).imp
          (fun k ↦ Subtype.ext (by change t.val = 1; linarith)) id
    · exact ((spoke_eq _ t.property.1 v j).mp b).imp (fun h ↦ Subtype.ext h) id
  · rintro ⟨rfl, a, b⟩; apply Subtype.ext; ext k; fin_cases k
    · change spoke (1 - t.val) u = spoke (1 - t.val) i
      apply (spoke_eq _ (sub_nonneg.mpr t.property.2) _ _).mpr
      exact a.imp (fun h ↦ by simp [h]) id
    · change spoke t.val v = spoke t.val j; apply (spoke_eq _ t.property.1 _ _).mpr
      exact b.imp (fun h ↦ congrArg Subtype.val h) id

private lemma fill_fiber (t u v s i j : I) :
    fill t u v = fill s i j ↔ t = s ∧ (t = 1 ∨ u = i) ∧ (t = 0 ∨ v = j) := by
  constructor
  · intro h
    have all (k : Fin 4) : (fill t u v).weights k = (fill s i j).weights k :=
      congrArg (fun w : Par 3 ↦ w.weights k) h
    have a := all 1; have b := all 2; have c := all 3
    simp only [fill_weights] at a b c
    change (1 - t.val) * u.val = (1 - s.val) * i.val at a
    change t.val * (1 - v.val) = s.val * (1 - j.val) at b
    change t.val * v.val = s.val * j.val at c
    have ts : t = s := Subtype.ext (by nlinarith); subst s
    refine ⟨rfl, ?_, ?_⟩
    · rcases mul_eq_mul_left_iff.mp a with h | h
      · exact .inr (Subtype.ext h)
      · exact .inl (Subtype.ext (by change t.val = 1; linarith))
    · rcases mul_eq_mul_left_iff.mp c with h | h
      · exact .inr (Subtype.ext h)
      · exact .inl (Subtype.ext h)
  · rintro ⟨rfl, a, b⟩; apply StdSimplex.ext; ext k; rw [fill_weights, fill_weights]
    rcases a with rfl | rfl <;> rcases b with h | rfl <;> fin_cases k <;> simp_all

private lemma factors : FactorsThrough target box := by
  rintro ⟨t, u, v⟩ ⟨s, i, j⟩ h
  obtain ⟨e, a, b⟩ := (fill_fiber ..).mp h; apply (target_fiber ..).mpr
  exact ⟨e, a.imp id (congrArg angle), b.imp id (congrArg angle)⟩

private def onTet : C(Par 3, S) :=
  boxQ.lift target factors

private lemma on_fill (t u v : I) : onTet (fill t u v) = target (t, u, v) :=
  DFunLike.congr_fun (boxQ.lift_comp target factors) (t, u, v)

private lemma respects {a b : Par 3} (g : Gluing a b) : onTet a = onTet b := by
  cases g with
  | first w =>
    obtain ⟨t, v, rfl⟩ := trianglesA w
    rw [(leftEnds t v).1, (leftEnds t v).2, on_fill, on_fill]
    exact (target_fiber ..).mpr ⟨rfl, .inr angle_ends.symm, .inr rfl⟩
  | last w =>
    obtain ⟨t, u, rfl⟩ := trianglesB w
    rw [(rightEnds t u).1, (rightEnds t u).2, on_fill, on_fill]
    exact (target_fiber ..).mpr ⟨rfl, .inr rfl, .inr angle_ends.symm⟩

private def sphereMap : C(Space, S) :=
  ⟨Quot.lift onTet (fun _ _ h ↦ respects h), continuous_quot_lift _ onTet.continuous⟩

private lemma sphere_eval (t u v : I) :
    sphereMap (point (fill t u v)) = target (t, u, v) := by
  change onTet _ = _
  exact on_fill ..

private lemma angA (t u v : I) : point (fill t (wrap u) v) = point (fill t u v) := by
  unfold wrap; split_ifs with h
  · subst u; exact (end_seams t v).1.symm
  · rfl

private lemma angB (t u v : I) : point (fill t u (wrap v)) = point (fill t u v) := by
  unfold wrap; split_ifs with h
  · subst v; exact (end_seams t u).2.symm
  · rfl

-- At positive radius only an endpoint wrap is invisible. At zero radius the entire
-- angular coordinate was already lost when the cube parametrized the tetrahedron.
private lemma quotient_fiber (t u v s i j : I)
    (h : target (t, u, v) = target (s, i, j)) :
    point (fill t u v) = point (fill s i j) := by
  obtain ⟨rfl, a, b⟩ := (target_fiber ..).mp h; trans point (fill t i v)
  · rcases a with h | h
    · exact congrArg point ((fill_fiber ..).mpr ⟨rfl, .inl h, .inr rfl⟩)
    · rw [← angA t u v, ← angA t i v, same_turn u i h]
  · rcases b with h | h
    · exact congrArg point ((fill_fiber ..).mpr ⟨rfl, .inr rfl, .inl h⟩)
    · rw [← angB t i v, ← angB t i j, same_turn v j h]

private lemma sphere_bij : Bijective sphereMap := by
  constructor
  · intro x y; obtain ⟨a, rfl⟩ := point_onto x; obtain ⟨b, rfl⟩ := point_onto y
    obtain ⟨⟨t, u, v⟩, rfl⟩ := box_onto a; obtain ⟨⟨s, i, j⟩, rfl⟩ := box_onto b
    change sphereMap (point (fill t u v)) = sphereMap (point (fill s i j)) → _
    rw [sphere_eval, sphere_eval]; intro h; exact quotient_fiber t u v s i j h
  · intro y; obtain ⟨⟨t, u, v⟩, rfl⟩ := target_surj y
    exact ⟨point (fill t u v), sphere_eval ..⟩

/-- **The glued tetrahedron is homeomorphic to the unit sphere in complex two-space.**

`sphereHomeo` is a homeomorphism from `Space` to the unit sphere of the Euclidean space
$\mathbb C^2$; it sends the class of `fill t u v` to
$(\sqrt{1-t}\,e^{2\pi i u},\ \sqrt t\,e^{2\pi i v})$ (`sphere_coordinates`).

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def sphereHomeo : Space ≃ₜ S :=
  (Equiv.ofBijective sphereMap sphere_bij).toHomeomorphOfContinuousClosed
    sphereMap.continuous sphereMap.continuous.isClosedMap

/-- **The one-tetrahedron sphere has two angular coordinates and one mass coordinate.**

Let $t$ be the total barycentric weight on edge $23$, and let $u,v$ parametrize edges
$01,23$. Under the quotient homeomorphism, the point with these parameters maps to
$(\sqrt{1-t}\,e^{2\pi i u},\sqrt t\,e^{2\pi i v})$ on the unit sphere in complex
two-space with its Euclidean norm. The formula includes $t=0$ and $t=1$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
lemma sphere_coordinates (t u v : I) :
    (sphereHomeo (point (fill t u v))).val =
      WithLp.toLp 2
        ![Real.sqrt (1 - t.val) •
            ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (u.val : T)) :
              ℂ),
          Real.sqrt t.val •
            ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0) (v.val : T)) :
              ℂ)] :=
  congrArg Subtype.val (sphere_eval t u v)

/-- **The mass and the visible angles determine a point of the paired tetrahedron.**

Two parameter triples give the same point in the quotient exactly when their masses agree,
the first angles agree modulo one unless the mass is one, and the second angles agree modulo
one unless the mass is zero. Thus a full turn in an angle has no effect; otherwise an angle
is lost only when the corresponding radius vanishes.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
lemma angular_fibers (t u v s i j : I) :
    point (fill t u v) = point (fill s i j) ↔
      t = s ∧
        (t = 1 ∨ (u.val : T) = (i.val : T)) ∧ (t = 0 ∨ (v.val : T) = (j.val : T)) := by
  rw [← sphereHomeo.injective.eq_iff]
  change sphereMap (point (fill t u v)) = sphereMap (point (fill s i j)) ↔ _
  rw [sphere_eval, sphere_eval, target_fiber]
  simp only [angle, ContinuousMap.coe_mk,
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective.eq_iff]

lemma tetrahedron_parameters : ∀ w : Par 3, ∃ t u v, fill t u v = w := by
  intro w
  obtain ⟨⟨t, u, v⟩, e⟩ := box_onto w; exact ⟨t, u, v, e⟩

/-- **The realization is homeomorphic to the unit sphere in complex two-space.**

`realized_sphere` is the composite of `realizationHomeo` and `sphereHomeo`, a
homeomorphism from `Realization` to the unit sphere of the Euclidean space $\mathbb C^2$.

Source: Derived here for the construction posed as an exercise in A. Hatcher,
*Algebraic Topology*, online edition, §2.1, Exercise 7, printed p. 131. -/
def realized_sphere : Realization ≃ₜ S :=
  realizationHomeo.trans sphereHomeo

lemma chart_sphere {k : ℕ} (c : Cell k) (w : Par k) :
    realized_sphere (piece c w) = sphereHomeo (chart c w) :=
  congrArg sphereHomeo (realization_piece c w)

private def realAxes : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := by
  have dim : Module.finrank ℝ V = 4 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact ((stdOrthonormalBasis ℝ V).reindex (finCongr dim)).repr

private def realSphere : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun p := ⟨realAxes p.val, mem_sphere_zero_iff_norm.mpr
    ((realAxes.norm_map _).trans (mem_sphere_zero_iff_norm.mp p.property))⟩
  invFun p := ⟨realAxes.symm p.val, mem_sphere_zero_iff_norm.mpr
    ((realAxes.symm.norm_map _).trans (mem_sphere_zero_iff_norm.mp p.property))⟩
  left_inv p := Subtype.ext (realAxes.symm_apply_apply p.val)
  right_inv p := Subtype.ext (realAxes.apply_symm_apply p.val)
  continuous_toFun := (realAxes.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (realAxes.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- **A single tetrahedron with two ordered face pairings realizes the three-sphere.**

Identify $023$ with $123$ and $012$ with $013$ by matching vertices in increasing order.
The geometric realization of the resulting delta complex is homeomorphic to the round unit
sphere in real four-dimensional Euclidean space.

Source: Posed as an exercise in A. Hatcher,
[Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.1, Exercise 7, printed p. 131. -/
def real_sphere_realization : Realization ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  realized_sphere.trans realSphere

end SingleTetrahedron
