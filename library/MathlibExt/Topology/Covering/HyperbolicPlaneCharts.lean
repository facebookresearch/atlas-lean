/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.HyperbolicPlaneAction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Four cylinder charts for the hyperbolic dilation quotient

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.3, Exercise 25, p. 81 (printed page).
-/

public noncomputable section

open Set Function Topology

namespace HyperbolicPlaneAction

private def swapPlane : Plane ≃ₜ Plane :=
  (Homeomorph.prodComm ℝ ℝ).subtype fun _ => Prod.swap_injective.ne_iff' (by rfl) |>.symm

private def negPlane : Plane ≃ₜ Plane := (Homeomorph.neg (ℝ × ℝ)).subtype fun _ => neg_ne_zero.symm

private lemma val_swapPlane (z : Plane) : (swapPlane z).val = z.val.swap := rfl
private lemma val_negPlane (z : Plane) : (negPlane z).val = -z.val := rfl

private def frame (v n : Bool) : Plane ≃ₜ Plane :=
  (if v then swapPlane else Homeomorph.refl _).trans (if n then negPlane else Homeomorph.refl _)

private lemma frame_move (v n : Bool) (s : ℝ) (z : Plane) :
    frame v n (move s z) = move (if v then -s else s) (frame v n z) := by
  cases v <;> cases n <;> apply Subtype.ext <;> apply Prod.ext <;>
    simp [frame, move, val_swapPlane, val_negPlane]

private lemma frame_sq (v n : Bool) (z : Plane) : frame v n (frame v n z) = z := by
  cases v <;> cases n <;> apply Subtype.ext <;> simp [frame, val_swapPlane, val_negPlane]

private abbrev Pos := {z : Plane // 0 < z.val.1}
private def logChart : (ℝ × ℝ) ≃ₜ Pos where
  toFun p := ⟨⟨(Real.exp p.1, Real.exp (-p.1) * p.2),
    fun h => (Real.exp_ne_zero _) (congrArg Prod.fst h)⟩, Real.exp_pos _⟩
  invFun z := (Real.log z.val.val.1, z.val.val.1 * z.val.val.2)
  left_inv p := by
    apply Prod.ext
    · exact Real.log_exp _
    · change Real.exp _ * (Real.exp _ * _) = _
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  right_inv z := by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact Real.exp_log z.property
    · change Real.exp (-Real.log _) * (_ * _) = _
      rw [Real.exp_neg, Real.exp_log z.property, ← mul_assoc,
        inv_mul_cancel₀ z.property.ne', one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).log
        (fun z => z.property.ne'))
    · fun_prop

private abbrev raw (v n : Bool) (p : ℝ × ℝ) : Plane := frame v n (logChart p).val
private lemma raw_open (v n : Bool) : IsOpenMap (raw v n) :=
  (frame v n).isOpenMap.comp ((isOpen_lt continuous_const
    (continuous_fst.comp continuous_subtype_val)).isOpenMap_subtype_val.comp logChart.isOpenMap)

private lemma raw_shift (v n : Bool) (k : ℤ) (p : ℝ × ℝ) :
    raw v n (p.1 + k * period, p.2) = move ((if v then -k else k : ℤ) : ℝ) (raw v n p) := by
  have h : (logChart (p.1 + k * period, p.2)).val = move k (logChart p).val := by
    apply Subtype.ext; apply Prod.ext
    · change Real.exp (_ + _) = _ * Real.exp _; rw [Real.exp_add, mul_comm]
    · change Real.exp (-(_ + _)) * _ = _ * (Real.exp _ * _)
      simp [neg_add_rev, Real.exp_add, neg_mul, mul_assoc]
  unfold raw; rw [h, frame_move]; cases v <;> simp

private abbrev Cyl := AddCircle period × ℝ
private def wrap : C(ℝ × ℝ, Cyl) :=
  ⟨Prod.map ((↑) : ℝ → AddCircle period) id, QuotientAddGroup.continuous_mk.prodMap continuous_id⟩
private lemma wrap_quot : IsOpenQuotientMap wrap :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

private def downstairs (v n : Bool) : C(ℝ × ℝ, Space) :=
  ⟨project ∘ raw v n, quotientCovering.continuous.comp ((frame v n).continuous.comp
    (continuous_subtype_val.comp logChart.continuous))⟩

private lemma downstairs_eq (v n : Bool) (p q : ℝ × ℝ) :
    downstairs v n p = downstairs v n q ↔ wrap p = wrap q := by
  constructor
  · intro h; obtain ⟨k, hk⟩ := (project_eq_iff ..).mp h
    let j : ℤ := if v then -k else k
    have ej : (if v then -j else j) = k := by cases v <;> simp [j]
    have he := raw_shift v n j q
    rw [ej] at he
    have eq : (q.1 + j * period, q.2) = p :=
      logChart.injective (Subtype.ext ((frame v n).injective (he.trans hk)))
    rw [← eq]; refine Prod.ext ?_ rfl
    change ((q.1 + (j : ℝ) * period : ℝ) : AddCircle period) = _
    rw [AddCircle.coe_add]; apply add_eq_left.mpr
    exact (AddCircle.coe_eq_zero_iff period).mpr ⟨j, by simp⟩
  · intro h
    have hx : (p.1 : AddCircle period) = q.1 := congrArg Prod.fst h
    have hy := congrArg (fun z : Cyl => z.2) h
    change p.2 = q.2 at hy
    have hh : ((p.1 - q.1 : ℝ) : AddCircle period) = 0 := by rw [AddCircle.coe_sub, hx, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff period).mp hh
    have hx' : q.1 + k * period = p.1 := by rw [zsmul_eq_mul] at hk; linarith
    have eq : p = (q.1 + k * period, q.2) := Prod.ext hx'.symm hy
    change project (raw v n p) = project (raw v n q)
    rw [eq, raw_shift, project_move]

/-- **Cylinder coordinates for each signed half-plane in the dilation quotient.**
For each choice of axis and sign there is a map from $(\mathbb R/(\log 2)\mathbb Z)\times
\mathbb R$ to the orbit space. On the positive horizontal half-plane it sends $(t,u)$ to
the orbit of $(e^t,u e^{-t})$ using any representative of $t$. The other three maps are
obtained by exchanging the coordinates or negating both.

Source: The four cylinder subspaces are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. The log-period and product coordinates are derived here. -/
def cylinder (v n : Bool) : C(AddCircle period × ℝ, Space) :=
  wrap_quot.isQuotientMap.lift (downstairs v n) (fun _ _ h => (downstairs_eq v n _ _).mpr h)

private lemma cylinder_wrap (v n : Bool) (p : ℝ × ℝ) : cylinder v n (wrap p) = downstairs v n p :=
  ContinuousMap.congr_fun (wrap_quot.isQuotientMap.lift_comp (downstairs v n)
    (fun _ _ h => (downstairs_eq v n _ _).mpr h)) p

lemma cylinder_horizontal_pos (t u : ℝ) :
    cylinder false false ((t : AddCircle period), u) =
      project ⟨(Real.exp t, Real.exp (-t) * u),
        fun h => (Real.exp_ne_zero t) (congrArg Prod.fst h)⟩ :=
  cylinder_wrap false false (t, u)

lemma cylinder_vertical_pos (t u : ℝ) :
    cylinder true false ((t : AddCircle period), u) =
      project ⟨(Real.exp (-t) * u, Real.exp t),
        fun h => (Real.exp_ne_zero t) (congrArg Prod.snd h)⟩ :=
  cylinder_wrap true false (t, u)

/-- **Transition between the two positive dilation cylinders.**
On their overlap the two positive half-plane charts have the same product coordinate
$u>0$. If the horizontal log coordinate is $t$ modulo $\log 2$, the vertical one is
$\log u-t$ modulo $\log 2$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, for the cylinder decomposition posed
there. This overlap formula in the chosen coordinates is derived here. -/
lemma cylinder_overlap (t u : ℝ) (h : 0 < u) :
    cylinder false false ((t : AddCircle period), u) =
      cylinder true false (((Real.log u - t : ℝ) : AddCircle period), u) := by
  rw [cylinder_horizontal_pos, cylinder_vertical_pos]
  apply congrArg project; apply Subtype.ext; apply Prod.ext
  · change Real.exp t = Real.exp (-(Real.log u - t)) * u
    rw [neg_sub, Real.exp_sub, Real.exp_log h, div_mul_cancel₀ _ h.ne']
  · change Real.exp (-t) * u = Real.exp (Real.log u - t)
    rw [Real.exp_neg, Real.exp_sub, Real.exp_log h, div_eq_inv_mul]

/-- **Each signed half-plane cylinder embeds openly in the quotient.**
The four cylinder parametrizations are open embeddings: each gives the usual cylinder
topology on its open image in the orbit space.

Source: The cylinder subspaces are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. Openness and the specified parametrizations are derived here. -/
theorem isOpenEmbedding_cylinder (v n : Bool) : IsOpenEmbedding (cylinder v n) := by
  refine .of_continuous_injective_isOpenMap (cylinder v n).continuous ?_ ?_
  · intro x y h; obtain ⟨p, rfl⟩ := wrap_quot.surjective x
    obtain ⟨q, rfl⟩ := wrap_quot.surjective y
    rw [cylinder_wrap, cylinder_wrap] at h; exact (downstairs_eq ..).mp h
  · apply IsOpenMap.of_comp wrap.continuous wrap_quot.surjective
    change IsOpenMap (fun p => cylinder v n (wrap p))
    simp_rw [cylinder_wrap]; exact quotientCovering.isOpenQuotientMap.isOpenMap.comp (raw_open v n)

/-- **Which dilation orbits lie in a given open cylinder.**
An orbit belongs to the chosen cylinder exactly when the chosen coordinate is positive
or negative according to the sign of that chart. Thus the two horizontal charts exclude
the vertical axis and the two vertical charts exclude the horizontal axis.

Source: The four cylinder subspaces are posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. This representative-level criterion is derived here. -/
theorem mem_cylinder_iff (v n : Bool) (z : Plane) :
    project z ∈ range (cylinder v n) ↔ (if n then coord v z < 0 else 0 < coord v z) := by
  have crit (y : Plane) :
      0 < (frame v n y).val.1 ↔ (if n then coord v y < 0 else 0 < coord v y) := by
    cases v <;> cases n <;> simp [frame, val_swapPlane, val_negPlane, coord]
  rw [← crit]; constructor
  · rintro ⟨x, hx⟩; obtain ⟨p, rfl⟩ := wrap_quot.surjective x; rw [cylinder_wrap] at hx
    obtain ⟨k, hk⟩ := (project_eq_iff ..).mp hx.symm
    rw [← hk, frame_move]; change 0 < Real.exp _ * (frame v n (raw v n p)).val.1
    unfold raw; rw [frame_sq]; exact mul_pos (Real.exp_pos _) (logChart p).property
  · intro hz
    let y : Pos := ⟨frame v n z, hz⟩
    refine ⟨wrap (logChart.symm y), ?_⟩
    rw [cylinder_wrap]; change project (frame v n (logChart (logChart.symm y)).val) = project z
    rw [logChart.apply_symm_apply]; exact congrArg project (frame_sq v n z)

/-- **The four open cylinders cover the dilation orbit space.**
The orbit space of $(x,y)\mapsto(2x,y/2)$ on the punctured plane is the union of the four
open cylinder images indexed by the choice of coordinate axis and its sign.

Source: This description is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. -/
theorem cylinders_cover (q : Space) : ∃ v n, q ∈ range (cylinder v n) := by
  obtain ⟨z, rfl⟩ := quotientCovering.surjective q
  by_cases hx : z.val.1 = 0
  · have hy : z.val.2 ≠ 0 := fun h => z.property (Prod.ext hx h)
    rcases lt_or_gt_of_ne hy with h|h
    · exact ⟨true, true, (mem_cylinder_iff ..).mpr h⟩
    · exact ⟨true, false, (mem_cylinder_iff ..).mpr h⟩
  · rcases lt_or_gt_of_ne hx with h|h
    · exact ⟨false, true, (mem_cylinder_iff ..).mpr h⟩
    · exact ⟨false, false, (mem_cylinder_iff ..).mpr h⟩

/-- **Each signed orbit chart is a circle times a line.**
Each of the four open images in the hyperbolic dilation quotient is homeomorphic to the
product of the unit circle and the real line.

Source: This cylinder description is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§1.3, Exercise 25, p. 81. -/
def chartHomeomorph (v n : Bool) : range (cylinder v n) ≃ₜ Circle × ℝ :=
  (isOpenEmbedding_cylinder v n).isEmbedding.toHomeomorph.symm.trans
    ((AddCircle.homeomorphCircle period_pos.ne').prodCongr (Homeomorph.refl _))

/-- **The dilation quotient has closed points.**
Every orbit is a closed point of the orbit space of the punctured plane. Thus the space
satisfies the first separation axiom, even though it is not Hausdorff.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.3, Exercise 25, p. 81, poses the non-Hausdorffness and the
four-cylinder description. Closedness of every point is derived here. -/
theorem t1Space : T1Space Space := by
  have : Fact (0 < period) := ⟨period_pos⟩
  apply t1Space_iff_exists_open.mpr
  intro x y h
  obtain ⟨v, n, a, ha⟩ := cylinders_cover x
  let c := cylinder v n
  have hc := isOpenEmbedding_cylinder v n
  by_cases hy : y ∈ range c
  · obtain ⟨b, rfl⟩ := hy
    refine ⟨c '' ({b}ᶜ : Set Cyl), hc.isOpenMap _ isOpen_compl_singleton, ⟨a, ?_, ha⟩, ?_⟩
    · intro e; exact h (ha.symm.trans (congrArg c e))
    · rintro ⟨d, hd, he⟩; exact hd (hc.injective he)
  · exact ⟨range c, hc.isOpen_range, ⟨a, ha⟩, hy⟩

end HyperbolicPlaneAction
