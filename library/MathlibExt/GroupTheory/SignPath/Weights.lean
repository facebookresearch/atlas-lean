/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignPath.Normalizer
import Mathlib.Tactic.Ring

/-!
# Recovering the five sign characters

A nonzero coordinate of an image determines how its character transforms. Two
noncommuting plane generators cannot both map into one vertex space. This singles
out the plane before we use the incidence relations of the path.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SignPath

variable {α : MulAut G} {σ : D → D} {i j k : Option I} {v : V}

/-- The `j`th output sign reads the `i`th input sign. -/
def Matches (σ : D → D) (i j : Option I) : Prop := ∀ d, σ d j = d i

private lemma separate (h : ∀ d : D, d i = d j) : i = j := by
  by_contra hij
  have he := congrArg Units.val (h (fun k ↦ if i = k then -1 else 1))
  simp [hij, show (-1 : F) ≠ 1 by decide] at he

/-- If output sign `k` of `σ d` equals both `d i` and `d j` for every sign assignment `d`,
then `i = j`. -/
lemma Matches.input (ha : Matches σ i k) (hb : Matches σ j k) : i = j :=
  separate fun d ↦ (ha d).symm.trans (hb d)

private lemma Matches.output (ha : Matches σ k i) (hb : Matches σ k j)
    (hs : Function.Surjective σ) : i = j := by
  apply separate
  intro e
  obtain ⟨d, rfl⟩ := hs e
  exact (ha d).trans (hb d).symm

private def Weight (σ : D → D) (i : Option I) (v : V) : Prop :=
  ∀ d, act (σ d) v = (d i : F) • v

private lemma image_weight (h : Normalizes α σ) (hv : ∀ d : D, act d v = (d i : F) • v) :
    Weight σ i (α (lift v)).v := by
  intro d
  have e := congrArg G.v (h.action d v)
  rw [conj_diag, hv] at e
  rcases sign_cases (d i) with hd | hd
  · simpa [hd] using e.symm
  · have neg (u : V) : (-1 : F) • u = -u := by ext <;> simp [smul_eq_mul]
    simpa [hd, neg, ← lift_inv, image_sign] using e.symm

private lemma plane_weight (h : Normalizes α σ) (a b : F) :
    Weight σ none (α (lift (plane a b))).v := by
  apply image_weight h
  intro d
  ext <;> simp [act, plane]

private lemma vertex_weight (h : Normalizes α σ) (j : I) :
    Weight σ (some j) (α (lift (T j))).v := by
  apply image_weight h
  intro d
  ext <;> simp [T, act, point, Pi.single_apply]
  split <;> simp_all

private lemma Weight.fst (h : Weight σ i v) (hv : v.1 ≠ 0) : Matches σ i none :=
  fun d ↦ Units.ext (mul_right_cancel₀ hv (congrArg Prod.fst (h d)))

private lemma Weight.snd (h : Weight σ i v) (hv : v.2.1 ≠ 0) : Matches σ i none :=
  fun d ↦ Units.ext (mul_right_cancel₀ hv (congrArg (fun x : V ↦ x.2.1) (h d)))

private lemma Weight.vertex (h : Weight σ i v) (j : I) (hv : v.2.2 j ≠ 0) :
    Matches σ i (some j) :=
  fun d ↦ Units.ext (mul_right_cancel₀ hv (congrArg (fun x : V ↦ x.2.2 j) (h d)))

private lemma Weight.on_vertex (h : Weight σ i v) (hs : Function.Surjective σ) (j : I)
    (hj : Matches σ i (some j)) : v = point j (v.2.2 j) := by
  have hn : ¬ Matches σ i none := fun h' ↦ by cases h'.output hj hs
  apply Prod.ext (by exact not_not.mp (hn ∘ h.fst))
  apply Prod.ext (by exact not_not.mp (hn ∘ h.snd))
  funext k
  by_cases hk : k = j
  · simp [point, hk]
  · simp only [point, Pi.single_eq_of_ne hk]
    by_contra hne
    exact hk (Option.some.inj ((h.vertex k hne).output hj hs))

/-- The alternating product of the two plane basis vectors `X` and `Y` is nonzero. -/
lemma cross_XY : cross X Y ≠ 0 := by
  intro h
  have e := congrArg Prod.fst h
  simp [cross, X, Y, plane] at e

private lemma same_vertex (i : I) (x y : F) : cross (point i x) (point i y) = 0 := by
  ext <;> simp [cross, point, form, Pi.single_apply]
  split_ifs <;> ring

/-- If an automorphism sends each `diag d` to `diag (σ d)`, then `σ d` and `d` agree
at the plane coordinate for every `d`. -/
lemma Normalizes.plane_sign (h : Normalizes α σ) : Matches σ none none := by
  have hx := plane_weight h 1 0
  have hy := plane_weight h 0 1
  have hn := mt (image_cross α X Y).mp cross_XY
  by_contra hne
  have e : (α (lift X)).v = 0 := by
    apply Prod.ext (not_not.mp (hne ∘ hx.fst))
    apply Prod.ext (not_not.mp (hne ∘ hx.snd))
    funext j
    by_contra hj
    have hm := hx.vertex j hj
    apply hn
    rw [show (α (lift X)).v = _ from hx.on_vertex h.onto j hm,
      show (α (lift Y)).v = _ from hy.on_vertex h.onto j hm, same_vertex]
  exact hn (by rw [e, zero_cross])

/-- If `α` sends each `diag d` to `diag (σ d)`, the `V` coordinate of the image under `α`
of any lifted plane vector is again a plane vector. -/
lemma Normalizes.plane_image (h : Normalizes α σ) (a b : F) :
    ∃ c d, (α (lift (plane a b))).v = plane c d := by
  refine ⟨_, _, Prod.ext rfl (Prod.ext rfl ?_)⟩
  funext j
  by_contra hj
  cases h.plane_sign.output ((plane_weight h a b).vertex j hj) h.onto

private lemma vertex_nonzero (α : MulAut G) (j : I) : (α (lift (T j))).v ≠ 0 := by
  intro e
  have hc := (image_cross α (plane 1 1) (T j)).mp (by rw [e, cross_zero])
  rw [T, plane_point] at hc
  have he := congrArg (fun w : W ↦ w.2.1 j) hc
  apply (show ∀ i, form i 1 1 ≠ 0 by decide) j
  simpa using he

private lemma Normalizes.vertex_image (h : Normalizes α σ) (j : I) :
    ∃ k : I, Matches σ (some j) (some k) ∧
      ∃ c : F, c ≠ 0 ∧ (α (lift (T j))).v = point k c := by
  have hw := vertex_weight h j
  have hn : ¬ Matches σ (some j) none := fun e ↦ by cases e.input h.plane_sign
  have hk : ∃ k, (α (lift (T j))).v.2.2 k ≠ 0 := by
    by_contra! hall
    exact vertex_nonzero α j (Prod.ext (not_not.mp (hn ∘ hw.fst))
      (Prod.ext (not_not.mp (hn ∘ hw.snd)) (funext hall)))
  obtain ⟨k, he⟩ := hk
  have hm := hw.vertex k he
  exact ⟨k, hm, _, he, hw.on_vertex h.onto k hm⟩

/-- A normalized automorphism permutes the four vertex directions, with nonzero coefficients. -/
lemma Normalizes.vertices (h : Normalizes α σ) :
    ∃ (p : I → I) (c : I → F), Function.Injective p ∧ (∀ i, c i ≠ 0) ∧
      (∀ i, Matches σ (some i) (some (p i))) ∧ ∀ i, (α (lift (T i))).v = point (p i) (c i) := by
  choose p hp hv using h.vertex_image
  choose c hc he using hv
  refine ⟨p, c, ?_, hc, hp, he⟩
  intro i j hij
  exact Option.some.inj ((hp i).input (hij.symm ▸ hp j))

private lemma adjacent (i j : I) (x y : F) (h : cross (point i x) (point j y) ≠ 0) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_contra hn
  apply h
  apply Prod.ext
  · simp [cross, point]
  refine Prod.ext (by ext; simp [cross, point, form]) ?_
  funext l
  have h1 : l.castSucc = i → l.succ ≠ j := by
    rintro rfl rfl
    exact hn (Or.inl rfl)
  have h2 : l.castSucc = j → l.succ ≠ i := by
    rintro rfl rfl
    exact hn (Or.inr rfl)
  simp only [point, cross, Pi.single_apply]
  split_ifs <;> simp_all

-- The only two equal kernels are at the first two vertices.
private lemma repeated (i j : I) (a b : F) (hne : i ≠ j) (hv : a ≠ 0 ∨ b ≠ 0)
    (hi : form i a b = 0) (hj : form j a b = 0) : i.val < 2 ∧ j.val < 2 := by
  decide +revert

private lemma path (a b c d : I) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (ha : a.val < 2) (hb : b.val < 2)
    (h : b.val + 1 = c.val ∨ c.val + 1 = b.val) : a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by
  decide +revert

/-- For `c ≠ 0`, the alternating product of `plane a b` with `point j c` vanishes
exactly when the linear form at vertex `j` vanishes on `(a, b)`. -/
lemma plane_test (a b : F) (j : I) {c : F} (hc : c ≠ 0) :
    cross (plane a b) (point j c) = 0 ↔ form j a b = 0 := by
  rw [plane_point]
  simp [Prod.mk_eq_zero, hc]

/-- The repeated form rules out reversing the path, so the automorphism fixes every sign. -/
lemma Normalizes.fixed (h : Normalizes α σ) : Normalizes α id := by
  obtain ⟨p, c, hp, hc, hm, ht⟩ := h.vertices
  obtain ⟨a, b, hy⟩ := h.plane_image 0 1
  have hv : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! he
    apply cross_XY
    apply (image_cross α X Y).mp
    rw [Y, hy, he.1, he.2]
    exact cross_zero _
  have kernel (i : I) (hi : form i 0 1 = 0) : form (p i) a b = 0 := by
    apply (plane_test _ _ _ (hc i)).mp
    rw [← hy, ← ht, image_cross, T, plane_test _ _ _ one_ne_zero]
    exact hi
  obtain ⟨ha, hb⟩ := repeated (p 0) (p 1) a b (hp.ne (by decide)) hv
    (kernel 0 rfl) (kernel 1 rfl)
  have hedge : cross (T 1) (T 2) ≠ 0 := by
    intro e
    have he := congrArg (fun w : W ↦ w.2.2 1) e
    exact (by decide : (1 : F) ≠ 0) he
  have himg := mt (image_cross α (T 1) (T 2)).mp hedge
  rw [ht, ht] at himg
  obtain ⟨e0, e1, e2, e3⟩ := path (p 0) (p 1) (p 2) (p 3) (hp.ne (by decide))
    (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
    (hp.ne (by decide)) ha hb (adjacent _ _ _ _ himg)
  have ep : ∀ i, p i = i := by
    simp only [Fin.forall_fin_succ]
    exact ⟨e0, e1, e2, e3, fun i ↦ i.elim0⟩
  intro d
  rw [h d]
  congr 1
  funext i
  cases i with
  | none => exact h.plane_sign d
  | some j => simpa only [ep, id_eq] using hm j d

/-- Inversion on the first layer and trivial action on the second preclude a central correction. -/
lemma pure_image (h : Normalizes α id) (v : V) : α (lift v) = lift (α (lift v)).v := by
  let m : D := fun _ ↦ -1
  have hm : act m v = -v := by ext <;> simp [act, m]
  have hw (w : W) : twist m w = w := by ext <;> simp [twist, m]
  have e := congrArg G.w (h.action m v)
  rw [hm, ← lift_inv, map_inv, inv_w, image_sign, inv_one, twist_one, conj_diag] at e
  change -(α (lift v)).w = twist m (α (lift v)).w at e
  rw [hw] at e
  refine G.ext (image_sign α v) rfl ?_
  have hz (w : W) (he : -w = w) : w = 0 := by
    have hz' : ∀ x : F, -x = x → x = 0 := by decide
    obtain ⟨a, b, c⟩ := w
    exact Prod.ext (hz' a (congrArg Prod.fst he)) (Prod.ext
      (funext fun i ↦ hz' (b i) (congrArg (fun r : W ↦ r.2.1 i) he))
      (funext fun j ↦ hz' (c j) (congrArg (fun r : W ↦ r.2.2 j) he)))
  exact hz _ e

end MathlibExt.GroupTheory.SignPath
