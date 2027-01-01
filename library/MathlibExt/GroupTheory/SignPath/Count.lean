/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignPath.Weights
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Counting the automorphisms of the signed group

Fixing the diagonal subgroup pointwise leaves a scalar on each vertex and the same
scalar on both plane coordinates. Over the field of three elements all these scalars
are signs. Thus every automorphism is inner, and the only kernel coordinate is the
determinant on the plane.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SignPath

variable {α : MulAut G}

private lemma vertex_scales (h : Normalizes α id) :
    ∃ c : I → Fˣ, ∀ i, (α (lift (T i))).v = point i (c i) := by
  obtain ⟨p, c, _, hc, hm, ht⟩ := h.vertices
  refine ⟨fun i ↦ Units.mk0 (c i) (hc i), fun i ↦ ?_⟩
  have he : i = p i := Option.some.inj ((hm i).input (fun _ ↦ rfl))
  rw [ht, ← he]
  rfl

-- The third distinct kernel, at vertex 3, forces equality of the two plane scalars.
private lemma equal_scales {a b : F} (hx : (α (lift X)).v = plane a 0)
    (hy : (α (lift Y)).v = plane 0 b) {c : Fˣ} (ht : (α (lift (T 3))).v = point 3 c) :
    a = b := by
  have diff (x y : F) : plane x 0 + -plane 0 y = plane x (-y) := by
    ext <;> simp [plane]
  have hc : Commute (lift X * (lift Y)⁻¹) (lift (T 3)) := by
    rw [commute_iff (by simp [lift]) rfl]
    simp only [mul_v, inv_v, lift, inv_one, act_one, X, Y, diff, T]
    rw [plane_test _ _ _ one_ne_zero]
    rfl
  have e := hc.map α
  rw [map_mul, map_inv, commute_iff (by simp [image_sign]) (image_sign α _)] at e
  simp only [mul_v, inv_v, image_sign, inv_one, act_one, hx, hy, ht, diff] at e
  rw [plane_test _ _ _ c.ne_zero] at e
  exact sub_eq_zero.mp (by simpa [form, sub_eq_add_neg] using e)

private lemma plane_scale (h : Normalizes α id) (c : I → Fˣ)
    (ht : ∀ i, (α (lift (T i))).v = point i (c i)) :
    ∃ r : Fˣ, (α (lift X)).v = plane r 0 ∧ (α (lift Y)).v = plane 0 r := by
  obtain ⟨a, b, hx⟩ := h.plane_image 1 0
  obtain ⟨u, v, hy⟩ := h.plane_image 0 1
  have hb : b = 0 := by
    have e := (image_cross α X (T 2)).mpr ((plane_test _ _ _ one_ne_zero).mpr rfl)
    rw [X, hx, ht, plane_test _ _ _ (c 2).ne_zero] at e
    exact e
  have hu : u = 0 := by
    have e := (image_cross α Y (T 0)).mpr ((plane_test _ _ _ one_ne_zero).mpr rfl)
    rw [Y, hy, ht, plane_test _ _ _ (c 0).ne_zero] at e
    exact e
  subst b u
  have he := equal_scales hx hy (ht 3)
  subst v
  have ha : a ≠ 0 := by
    intro hz
    apply cross_XY
    apply (image_cross α X Y).mp
    rw [X, hx, hz]
    exact zero_cross _
  exact ⟨Units.mk0 a ha, hx, hy⟩

private lemma diagonal_inner (h : Normalizes α id) : ∃ d, α = MulAut.conj (diag d) := by
  obtain ⟨c, ht⟩ := vertex_scales h
  obtain ⟨r, hx, hy⟩ := plane_scale h c ht
  let d : D := fun i ↦ i.elim r c
  have agree (v : V) (he : (α (lift v)).v = act d v) :
      α (lift v) = MulAut.conj (diag d) (lift v) := by
    rw [pure_image h, he, conj_diag]
    simp [lift]
  refine ⟨d, MulEquiv.ext fun x ↦ generators
    (α.toMonoidHom.eqLocus (MulAut.conj (diag d)).toMonoidHom) ?_ ?_ ?_ ?_ x⟩
  · intro e
    change α (diag e) = MulAut.conj (diag d) (diag e)
    rw [h e, conj_diag]
    simp [diag]
  · apply agree
    rw [hx]
    ext <;> simp [act, X, plane, d]
  · apply agree
    rw [hy]
    ext <;> simp [act, Y, plane, d]
  · intro i
    apply agree
    rw [ht]
    ext <;> simp [act, T, point, d, Pi.single_apply]
    split <;> simp_all

/-- Every automorphism of the signed group is inner. -/
lemma all_inner : Function.Surjective (MulAut.conj : G →* MulAut G) := by
  intro α
  obtain ⟨g, σ, h⟩ := normalize α
  obtain ⟨d, hd⟩ := diagonal_inner h.fixed
  refine ⟨g⁻¹ * diag d, ?_⟩
  rw [map_mul, map_inv, ← hd, inv_mul_cancel_left]

private abbrev K := (MulAut.conj : G →* MulAut G).ker

-- An element acting trivially by conjugation must commute with each pure lift.
private lemma kernel_sign {x : G} (hx : x ∈ K) : x.s = 1 := by
  have ha (v : V) : act x.s v = v := by
    have e : MulAut.conj x = 1 := hx
    have he : x * lift v = lift v * x := by
      rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, e]; rfl
    have hv := congrArg G.v he
    simp only [mul_v, lift, act_one, add_comm v x.v] at hv
    exact add_left_cancel hv
  funext i
  apply Units.ext
  cases i with
  | none => simpa [act, X, plane] using congrArg Prod.fst (ha X)
  | some j =>
    simpa [act, T, point] using congrArg (fun v : V ↦ v.2.2 j) (ha (T j))

private lemma kernel_form {x : G} (hx : x ∈ K) : x = central (x.w.1, 0, 0) := by
  have fixed (d : D) : (⟨x.s, act d x.v, twist d x.w⟩ : G) = x := by
    have e : MulAut.conj x = 1 := hx
    rw [← conj_diag, MulAut.conj_apply, mul_inv_eq_iff_eq_mul, eq_comm,
      ← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, e]; rfl
  have hz : ∀ a : F, -a = a → a = 0 := by decide
  refine G.ext (kernel_sign hx) ?_ (Prod.ext rfl (Prod.ext ?_ ?_))
  · have e : -x.v = x.v := by
      have he := congrArg G.v (fixed (fun _ ↦ -1))
      have en : act (fun _ ↦ -1) x.v = -x.v := by ext <;> simp [act]
      exact en.symm.trans he
    exact Prod.ext (hz _ (congrArg Prod.fst e)) (Prod.ext
      (hz _ (congrArg (fun v : V ↦ v.2.1) e))
      (funext fun i ↦ hz _ (congrArg (fun v : V ↦ v.2.2 i) e)))
  · funext i
    apply hz
    have he := fixed (fun k ↦ if k = none then -1 else 1)
    simpa [twist] using congrArg (fun g : G ↦ g.w.2.1 i) he
  · funext j
    apply hz
    have hne : j.succ ≠ j.castSucc := by decide +revert
    have he := fixed (fun k ↦ if k = some j.castSucc then -1 else 1)
    simpa [twist, hne] using congrArg (fun g : G ↦ g.w.2.2 j) he

private lemma kernel_card : Nat.card K = 3 := by
  have hz (z : F) : central (z, 0, 0) ∈ K := by
    apply MonoidHom.mem_ker.mpr
    apply MulEquiv.ext
    intro x
    rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
    have he : twist x.s (z, 0, 0) = (z, 0, 0) := by ext <;> simp [twist]
    apply G.ext <;> simp [central, he, add_comm]
  let e : K ≃ F :=
    { toFun := fun x ↦ x.val.w.1
      invFun := fun z ↦ ⟨central (z, 0, 0), hz z⟩
      left_inv := fun x ↦ Subtype.ext (kernel_form x.property).symm
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (Nat.card_zmod 3)

/-- The signed group has exactly `2 ^ 5 * 3 ^ 13` automorphisms. -/
lemma card_aut : Nat.card (MulAut G) = 2 ^ 5 * 3 ^ 13 := by
  have e := K.card_eq_card_quotient_mul_card_subgroup
  have he : Nat.card (G ⧸ K) = Nat.card (MulAut G) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ all_inner).toEquiv
  rw [he, kernel_card, card_group] at e
  exact Nat.mul_right_cancel (by decide : 0 < 3) e.symm

/-- The signed group `G` is noncyclic. -/
lemma not_cyclic : ¬ IsCyclic G := by
  intro h
  let _ := IsCyclic.commGroup (α := G)
  exact cross_XY ((lifts_commute X Y).mp (mul_comm _ _))

end MathlibExt.GroupTheory.SignPath
