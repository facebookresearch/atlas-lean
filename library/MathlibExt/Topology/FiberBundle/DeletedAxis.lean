/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.FiberBundle.Trivialization
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A plane with part of its vertical axis deleted

For the first projection to be a fiber bundle, its exceptional fiber must be a nonempty
open interval, possibly unbounded. Conversely the projection is then globally trivial. The
trivialization admits a parameter version over the zero set of a continuous function.

## References

A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 30, printed p. 392.
-/

public noncomputable section
open Set Function Topology Bundle
namespace AxisProjection
variable {B : Type*} [TopologicalSpace B]

/-- **A line family with a restricted exceptional fiber.** Given real heights $J$ and a
real function $d$ on a space $B$, retain $(b,y)$ precisely when $d(b)\ne0$ or $y\in J$.
The retained part of $B\times\mathbb R$ has its subspace topology. For $B=\mathbb R$
and $d(x)=x$, this removes the complement of $J$ from the vertical axis.

Source: The plane case is the setting of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.2, Exercise 30, p. 392. The parameter-space definition is given here. -/
abbrev Total (d : B → ℝ) (J : Set ℝ) := {p : B × ℝ // d p.1 = 0 → p.2 ∈ J}

@[expose] def proj (d : B → ℝ) (J : Set ℝ) (z : Total d J) : B := z.val.1

private lemma full_range {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f)
    {r : ℝ} (hr : 0 < r) : Surjective (fun t : ℝ ↦ f t + r * t) := by
  intro y
  let a := min 0 ((y - f 0) / r)
  let b := max 0 ((y - f 0) / r)
  have ha : r * a ≤ y - f 0 := by
    rw [mul_comm, ← le_div_iff₀ hr]; exact min_le_right ..
  have hb : y - f 0 ≤ r * b := by
    rw [mul_comm, ← div_le_iff₀ hr]; exact le_max_right ..
  exact intermediate_value_univ a b (hf.add (continuous_const.mul continuous_id))
    ⟨by change f a + r * a ≤ y; linarith [hm.monotone (show a ≤ 0 from min_le_left ..)],
     by change y ≤ f b + r * b; linarith [hm.monotone (show 0 ≤ b from le_max_left ..)]⟩

-- Continuity of the inverse is joint in b and the height. Strict inequalities
-- for the unknown inverse are equivalent to inequalities for evaluations at constants.
private lemma c_inv {J : Set ℝ} {d : B → ℝ} {F : B → ℝ → ℝ}
    (hF : ∀ a, Continuous (fun b ↦ F b a)) (hm : ∀ b, StrictMono (F b))
    {g : Total d J → ℝ} (hg : ∀ z, F z.val.1 (g z) = z.val.2) : Continuous g := by
  apply OrderTopology.continuous_iff.mpr
  intro a; constructor
  · have eq : {z : Total d J | a < g z} = {z | F z.val.1 a < z.val.2} := by
      ext z; change a < g z ↔ F z.val.1 a < z.val.2
      rw [← hg z, (hm _).lt_iff_lt]
    change IsOpen {z : Total d J | a < g z}
    rw [eq]; exact isOpen_lt ((hF a).comp (continuous_fst.comp continuous_subtype_val))
      (continuous_snd.comp continuous_subtype_val)
  · have eq : {z : Total d J | g z < a} = {z | z.val.2 < F z.val.1 a} := by
      ext z; change g z < a ↔ z.val.2 < F z.val.1 a
      rw [← hg z, (hm _).lt_iff_lt]
    change IsOpen {z : Total d J | g z < a}
    rw [eq]; exact isOpen_lt (continuous_snd.comp continuous_subtype_val)
      ((hF a).comp (continuous_fst.comp continuous_subtype_val))

/-- **A global product chart through the exceptional fibers.** Let $d:B\to\mathbb R$
be continuous and let $f:\mathbb R\to\mathbb R$ be continuous and strictly increasing
with image $J$. The map $(b, t)\mapsto(b,f(t)+|d(b)|t)$ is a homeomorphism onto the
subspace where the allowed heights are $J$ over the zero set of $d$ and unrestricted
elsewhere. Its inverse is continuous even where $d$ vanishes.

Source: This parametrized trivialization is derived here for the plane projection
posed in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 30, p. 392. -/
def stretch (d : C(B, ℝ)) (f : C(ℝ, ℝ)) (hm : StrictMono f) :
    B × ℝ ≃ₜ Total d (range f) := by
  let F (b : B) (t : ℝ) := f t + |d b| * t
  have inc (b : B) : StrictMono (F b) := fun x y h ↦
    add_lt_add_of_lt_of_le (hm h) (mul_le_mul_of_nonneg_left h.le (abs_nonneg _))
  have cover (z : Total d (range f)) : ∃ t, F z.val.1 t = z.val.2 := by
    by_cases h : d z.val.1 = 0
    · obtain ⟨t, ht⟩ := z.property h; exact ⟨t, by simpa [F, h] using ht⟩
    · exact full_range f.continuous hm (abs_pos.mpr h) _
  let g (z : Total d (range f)) := (cover z).choose
  have hg (z : Total d (range f)) : F z.val.1 (g z) = z.val.2 := (cover z).choose_spec
  refine { toFun := fun p ↦ ⟨(p.1, F p.1 p.2), fun h ↦ ⟨p.2, by simp [F, h]⟩⟩
           invFun := fun z ↦ (z.val.1, g z)
           left_inv := fun p ↦ Prod.ext rfl ((inc p.1).injective (hg _))
           right_inv := fun z ↦ Subtype.ext (Prod.ext rfl (hg z))
           continuous_toFun := ?_
           continuous_invFun := ?_ }
  · apply Continuous.subtype_mk; apply Continuous.prodMk continuous_fst
    exact (f.continuous.comp continuous_snd).add
      ((d.continuous.abs.comp continuous_fst).mul continuous_snd)
  · exact (continuous_fst.comp continuous_subtype_val).prodMk
      (c_inv (fun a ↦ continuous_const.add (d.continuous.abs.mul continuous_const)) inc hg)

theorem stretch_apply (d : C(B, ℝ)) (f : C(ℝ, ℝ)) (hm : StrictMono f) (b : B) (t : ℝ) :
    (stretch d f hm (b, t)).val = (b, f t + |d b| * t) := by unfold stretch; rfl


private lemma shapes {J : Set ℝ} (ho : IsOpen J) (hc : IsConnected J) :
    J = univ ∨ (∃ a, J = Ioi a) ∨ (∃ b, J = Iio b) ∨ ∃ a b, a < b ∧ J = Ioo a b := by
  have bounded {a b : ℝ} (he : J = Ioo a b) : ∃ a b, a < b ∧ J = Ioo a b :=
    ⟨a, b, nonempty_Ioo.mp (he ▸ hc.nonempty), he⟩
  have h := hc.isPreconnected.mem_intervals
  rcases h with (h | h | h | h | h | h | h | h | h | h)
  · exact .inr (.inr (.inr (bounded (ho.interior_eq.symm.trans
      ((congrArg interior h).trans interior_Icc)))))
  · exact .inr (.inr (.inr (bounded (ho.interior_eq.symm.trans
      ((congrArg interior h).trans interior_Ico)))))
  · exact .inr (.inr (.inr (bounded (ho.interior_eq.symm.trans
      ((congrArg interior h).trans interior_Ioc)))))
  · exact .inr (.inr (.inr (bounded h)))
  · exact .inr (.inl ⟨_, ho.interior_eq.symm.trans ((congrArg interior h).trans interior_Ici)⟩)
  · exact .inr (.inl ⟨_, h⟩)
  · exact .inr (.inr (.inl ⟨_, ho.interior_eq.symm.trans
      ((congrArg interior h).trans interior_Iic)⟩))
  · exact .inr (.inr (.inl ⟨_, h⟩))
  · exact .inl h
  · exact (hc.nonempty.ne_empty h).elim

private lemma seed {J : Set ℝ} (ho : IsOpen J) (hc : IsConnected J) :
    ∃ f : C(ℝ, ℝ), StrictMono f ∧ range f = J := by
  rcases shapes ho hc with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact ⟨.id ℝ, strictMono_id, range_id⟩
  · let f : C(ℝ, ℝ) := ⟨fun t ↦ a + Real.exp t, continuous_const.add Real.continuous_exp⟩
    refine ⟨f, fun _ _ h ↦ add_lt_add_right (Real.exp_lt_exp.mpr h) a, ?_⟩
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact lt_add_of_pos_right a (Real.exp_pos x)
    · intro h; obtain ⟨t, ht⟩ := Real.expOrderIso.surjective ⟨y - a, sub_pos.mpr h⟩
      have eq : Real.exp t = y - a := congrArg Subtype.val ht
      exact ⟨t, by change a + Real.exp t = y; linarith⟩
  · let f : C(ℝ, ℝ) := ⟨fun t ↦ b - Real.exp (-t), continuous_const.sub
      (Real.continuous_exp.comp continuous_neg)⟩
    refine ⟨f, fun _ _ h ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) b, ?_⟩
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact sub_lt_self b (Real.exp_pos _)
    · intro h; obtain ⟨t, ht⟩ := Real.expOrderIso.surjective ⟨b - y, sub_pos.mpr h⟩
      have eq : Real.exp t = b - y := congrArg Subtype.val ht
      exact ⟨-t, by change b - Real.exp (- -t) = y; rw [neg_neg]; linarith⟩
  · let e := orderIsoIooNegOneOne ℝ
    let L : ℝ ≃o ℝ := (OrderIso.mulLeft₀ ((b - a) / 2) (by linarith)).trans
      (OrderIso.addLeft ((a + b) / 2))
    let k : ℝ → ℝ := fun t ↦ (e t).val
    have hk : range k = Ioo (-1 : ℝ) 1 := by
      ext y; exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e t).property, fun hy ↦
        ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩⟩
    refine ⟨⟨L ∘ k, L.continuous.comp (continuous_subtype_val.comp e.continuous)⟩,
      L.strictMono.comp (fun _ _ h ↦ e.strictMono h), ?_⟩
    change range (L ∘ k) = Ioo a b; rw [range_comp, hk, L.image_Ioo]
    congr 1 <;> change (a + b) / 2 + (b - a) / 2 * _ = _ <;> ring

private lemma line_image {J : Set ℝ} (h : ℝ ≃ₜ J) : IsOpen J ∧ IsConnected J := by
  let f : ℝ → ℝ := fun t ↦ (h t).val
  have cf : Continuous f := continuous_subtype_val.comp h.continuous
  have inj : Injective f := Subtype.val_injective.comp h.injective
  have eq : range f = J := by
    ext y; exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (h t).property, fun hy ↦
      ⟨h.symm ⟨y, hy⟩, congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)⟩⟩
  rw [← eq]; refine ⟨?_, range_nonempty f, isPreconnected_range cf⟩
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨t, rfl⟩
  rcases cf.strictMono_of_inj inj with m | m
  · exact Filter.mem_of_superset (Ioo_mem_nhds (m (show t - 1 < t by linarith))
      (m (show t < t + 1 by linarith))) (Ioo_subset_Icc_self.trans (intermediate_value_univ _ _ cf))
  · exact Filter.mem_of_superset (Ioo_mem_nhds (m (show t < t + 1 by linarith))
      (m (show t - 1 < t by linarith))) (Ioo_subset_Icc_self.trans (intermediate_value_univ _ _ cf))


private def exceptional {d : B → ℝ} (J : Set ℝ) {b : B} (hb : d b = 0) :
    (proj d J ⁻¹' {b}) ≃ₜ J where
  toFun z := ⟨z.val.val.2, z.val.property ((congrArg d z.property).trans hb)⟩
  invFun y := ⟨⟨(b, y.val), fun _ ↦ y.property⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop
private def ordinary {d : B → ℝ} (J : Set ℝ) {b : B} (hb : d b ≠ 0) :
    (proj d J ⁻¹' {b}) ≃ₜ ℝ where
  toFun z := z.val.val.2
  invFun y := ⟨⟨(b, y), fun h ↦ (hb h).elim⟩, rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext z.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

/-- **Global triviality with interval fibers on a zero set.** Let $d:B\to\mathbb R$ be
continuous. If the allowed heights on its zero set form a nonempty connected open
subset $J$ of the real line, the projection of the retained subspace is globally
isomorphic over $B$ to $B\times\mathbb R\to B$. No separation or local contractibility
of the parameter space is required.

Source: This parameter-space form is derived here from the classification problem posed
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 30, p. 392. -/
theorem global_of_interval (d : C(B, ℝ)) {J : Set ℝ} (ho : IsOpen J) (hc : IsConnected J) :
    IsHomeomorphicTrivialFiberBundle ℝ (proj d J) := by
  obtain ⟨f, hm, rfl⟩ := seed ho hc
  refine ⟨(stretch d f hm).symm, fun z ↦ ?_⟩
  obtain ⟨⟨b,t⟩, rfl⟩ := (stretch d f hm).surjective z
  rw [Homeomorph.symm_apply_apply]; exact (congrArg Prod.fst (stretch_apply d f hm b t)).symm

private def chartOfGlobal {F : Type*} [TopologicalSpace F] {Z : Type*} [TopologicalSpace Z]
    {p : Z → B} (h : IsHomeomorphicTrivialFiberBundle F p) : Trivialization F p where
  toOpenPartialHomeomorph := h.choose.toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := by simp
  proj_toFun z _ := h.choose_spec z

/-- **What one chart near an exceptional fiber forces.** Suppose $d(b)=0$ and every
neighborhood of $b$ meets the nonzero locus of $d$. If a bundle chart with model fiber
$F$ contains $b$, then $F$ is homeomorphic to the real line, and the retained heights
$J$ form a nonempty connected open subset of the line. In particular, allowing an
unspecified fiber cannot remove the obstruction.

Source: Derived here for the problem posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.2, Exercise 30, p. 392. -/
theorem chart_forces_interval {d : B → ℝ} {J : Set ℝ} {F : Type*} [TopologicalSpace F]
    (e : Trivialization F (proj d J)) {b : B} (hb : b ∈ e.baseSet) (hz : d b = 0)
    (hl : b ∈ closure {a | d a ≠ 0}) : Nonempty (ℝ ≃ₜ F) ∧ IsOpen J ∧ IsConnected J := by
  obtain ⟨a, ha, hne⟩ := mem_closure_iff.mp hl _ e.open_baseSet hb
  let r := (ordinary J hne).symm.trans (e.preimageSingletonHomeomorph ha)
  exact ⟨⟨r⟩, line_image ((r.trans (e.preimageSingletonHomeomorph hb).symm).trans
    (exceptional J hz))⟩

/-- **Classification of plane projections after deleting heights on an axis.** Delete
$\{0\}\times(\mathbb R\setminus J)$ from the plane and project to the first coordinate.
For a topological space $F$, this is a fiber bundle with fiber $F$ if and only if
$F$ is homeomorphic to the line and $J$ is a nonempty open interval, allowing either
or both endpoints to be infinite.

Source: The classification is posed as Exercise 30 in §4.2, p. 392, of A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition. The explicit accounting for the model fiber is derived here. -/
theorem plane_bundle_iff (J : Set ℝ) (F : Type*) [TopologicalSpace F] :
    (∀ b : ℝ, ∃ e : Trivialization F (proj id J), b ∈ e.baseSet) ↔
      Nonempty (ℝ ≃ₜ F) ∧ IsOpen J ∧ IsConnected J := by
  constructor
  · intro h; obtain ⟨e, he⟩ := h 0
    exact chart_forces_interval e he rfl ((dense_compl_singleton (0 : ℝ)) 0)
  · rintro ⟨⟨k⟩, ho, hc⟩ b
    let h := global_of_interval (.id ℝ) ho hc
    exact ⟨(chartOfGlobal h).transFiberHomeomorph k, mem_univ b⟩

/-- **Global triviality of the punctured-axis projection.** After removing all points
$(0,y)$ with $y\notin J$, the remaining subspace of the plane is homeomorphic over the
first coordinate to the full plane if and only if $J$ is open, connected and nonempty.

Source: The global product criterion is derived here for the bundle question posed in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 30, p. 392. -/
theorem plane_global_iff (J : Set ℝ) : IsHomeomorphicTrivialFiberBundle ℝ (proj id J) ↔
    IsOpen J ∧ IsConnected J := by
  refine ⟨fun h ↦ ((plane_bundle_iff J ℝ).mp (fun b ↦ ⟨chartOfGlobal h, mem_univ b⟩)).2,
    fun ⟨ho, hc⟩ ↦ global_of_interval (.id ℝ) ho hc⟩


/-- **Exactly which heights may remain on the vertical axis.** A real-line bundle
chart at the origin exists exactly when the retained set of heights is the whole line,
an open upper ray, an open lower ray, or a bounded open interval with distinct
endpoints. Thus a half-open or closed interval does not qualify, nor does the empty set.

Source: The plane classification is posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.2, Exercise 30, p. 392. The single-chart criterion is derived here. -/
theorem chart_at_origin_iff (J : Set ℝ) :
    (∃ e : Trivialization ℝ (proj id J), 0 ∈ e.baseSet) ↔
      J = univ ∨ (∃ a, J = Ioi a) ∨ (∃ b, J = Iio b) ∨ ∃ a b, a < b ∧ J = Ioo a b := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨_, ho, hc⟩ := chart_forces_interval e h rfl ((dense_compl_singleton (0 : ℝ)) 0)
    exact shapes ho hc
  · intro hs
    have h : IsOpen J ∧ IsConnected J := by
      rcases hs with rfl | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨a, b, hab, rfl⟩
      exacts [⟨isOpen_univ, univ_nonempty, isPreconnected_univ⟩, ⟨isOpen_Ioi, isConnected_Ioi⟩,
        ⟨isOpen_Iio, isConnected_Iio⟩, ⟨isOpen_Ioo, isConnected_Ioo hab⟩]
    exact (plane_bundle_iff J ℝ).mpr ⟨⟨Homeomorph.refl ℝ⟩, h⟩ 0

-- Control the correction to a retracted height by a weight between zero and one.
private def weight (s t : ℝ) := min 1 (|t| / |s|)
private lemma weight_bounds (s t : ℝ) : 0 ≤ weight s t ∧ weight s t ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (abs_nonneg _) (abs_nonneg _)), min_le_left ..⟩
private def moveHeight (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (p : Total d J × B) : ℝ :=
  (r p.1.val.2).val + weight (d p.1.val.1) (d p.2) * (p.1.val.2 - (r p.1.val.2).val)
private lemma c_move (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (hr : ∀ y : J, r y.val = y) :
    Continuous (moveHeight d r) := by
  let orig (p : Total d J × B) := d p.1.val.1
  let y (p : Total d J × B) := p.1.val.2
  let v (p : Total d J × B) := (r (y p)).val
  have co : Continuous orig := by unfold orig; fun_prop
  have cy : Continuous y := by unfold y; fun_prop
  have cv : Continuous v := continuous_subtype_val.comp (r.continuous.comp cy)
  apply cv.add; apply continuous_iff_continuousAt.mpr; intro p
  by_cases h : orig p = 0
  · have eq : v p = y p := congrArg Subtype.val (hr ⟨y p, p.1.property h⟩)
    have he : Filter.Tendsto (fun u ↦ ‖y u - v u‖) (𝓝 p) (𝓝 0) := by
      have he := (cy.sub cv).norm.continuousAt (x := p)
      change Filter.Tendsto (fun u ↦ ‖y u - v u‖) (𝓝 p) (𝓝 ‖y p - v p‖) at he
      simpa only [eq, sub_self, norm_zero] using he
    change Filter.Tendsto (fun u ↦ weight (orig u) (d u.2) * (y u - v u)) (𝓝 p)
      (𝓝 (weight (orig p) (d p.2) * (y p - v p)))
    rw [show weight (orig p) (d p.2) * (y p - v p) = 0 by rw [eq, sub_self, mul_zero]]
    apply squeeze_zero_norm (a := fun u ↦ ‖y u - v u‖) _ he
    intro u; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_bounds ..).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight_bounds ..).2
  · exact (continuousAt_const.min (((d.continuous.comp continuous_snd).abs.continuousAt).div
      co.abs.continuousAt (abs_ne_zero.mpr h))).mul (cy.sub cv).continuousAt

/-- **Moving a lift when the retained heights form a retract.** Suppose $J$ is a
retract of the line and $d:B\to\mathbb R$ is continuous. A point $z$ of the restricted
family can be moved continuously to a point over any prescribed $b\in B$, in a manner
jointly continuous in $(z,b)$ and leaving $z$ unchanged at its original base point.
No interval-openness assumption is needed.

Source: This lifting construction is derived here for the deletion problem posed in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §4.2, Exercise 30, p. 392. -/
def move (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (hr : ∀ y : J, r y.val = y) :
    C(Total d J × B, Total d J) := ⟨fun p ↦ ⟨(p.2, moveHeight d r p), fun h ↦ by
      change d p.2 = 0 at h; simp [moveHeight, weight, h]⟩,
    (continuous_snd.prodMk (c_move d r hr)).subtype_mk _⟩

theorem move_proj (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (hr : ∀ y : J, r y.val = y)
    (z : Total d J) (b : B) : proj d J (move d r hr (z, b)) = b := by unfold move; rfl

theorem move_height (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (hr : ∀ y : J, r y.val = y)
    (z : Total d J) (b : B) : (move d r hr (z, b)).val.2 = (r z.val.2).val +
      min 1 (|d b| / |d z.val.1|) * (z.val.2 - (r z.val.2).val) := by unfold move; rfl

theorem move_self (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (hr : ∀ y : J, r y.val = y)
    (z : Total d J) : move d r hr (z, proj d J z) = z := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · exact move_proj d r hr z (proj d J z)
  change (r z.val.2).val + weight (d z.val.1) (d z.val.1) * (z.val.2 - (r z.val.2).val) = _
  by_cases h : d z.val.1 = 0
  · rw [show (r z.val.2).val = z.val.2 from congrArg Subtype.val (hr ⟨_, z.2 h⟩)]; ring
  · simp [weight, div_self (abs_ne_zero.mpr h)]

/-- **Regular homotopy lifting for a retracted exceptional fiber.** If the retained
heights are a retract of the line, any continuous base homotopy with a specified initial
lift has a continuous lift with that initial value, for every parameter space. At every
time when a base track returns to its initial point, the lifted track returns to its
initial point too. This applies even when the projection fails to be a fiber bundle.

Source: This distinction between lifting and local triviality is derived here for the
plane deletion question posed in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §4.2, Exercise 30, p. 392. -/
theorem regular_lift (d : C(B, ℝ)) {J : Set ℝ} (r : C(ℝ, J)) (hr : ∀ y : J, r y.val = y)
    {X : Type*} [TopologicalSpace X] (g : C(X, Total d J)) (H : C(unitInterval × X, B))
    (h₀ : ∀ x, H (0, x) = proj d J (g x)) : ∃ L : C(unitInterval × X, Total d J),
      (∀ p, proj d J (L p) = H p) ∧ (∀ x, L (0, x) = g x) ∧
      ∀ t x, H (t, x) = H (0, x) → L (t, x) = g x := by
  refine ⟨(move d r hr).comp ((g.comp .snd).prodMk H),
    fun p ↦ move_proj d r hr (g p.2) (H p), ?_, ?_⟩
  · intro x; change move d r hr (g x, H (0, x)) = _; rw [h₀, move_self]
  · intro t x h; change move d r hr (g x, H (t, x)) = _; rw [h, h₀, move_self]

end AxisProjection
