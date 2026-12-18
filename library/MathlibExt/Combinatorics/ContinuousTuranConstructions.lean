/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Constructions for continuous Turán numbers

Tools shared by the bounds on continuous Turán numbers of stacked plus signs and of grids:
the coordinate map `((x, y), z) ↦ (x, y, z)` preserves Lebesgue measure; a relation on a
finite type without `t × t` grids gives a set of grid cells of the same size without
`t × t` grids; and over a field `F` of characteristic different from 2, Brown's graph on `F³`,
which joins `a` and `b` when `b - a` lies on the sphere `brownQ = r` of a nonsquare radius `r`,
is `K_{3,3}`-free.
-/

namespace MetaMathlibExt.ContinuousTuran

@[expose] public section

open MeasureTheory Set

/-- The coordinate map `((x, y), z) ↦ (x, y, z)` preserves Lebesgue measure. -/
theorem measurePreserving_vec3 :
    MeasurePreserving (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) volume volume := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact measurable_fst.fst
    · exact measurable_fst.snd
    · exact measurable_snd
  refine ⟨hm, ?_⟩
  rw [volume_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun q : (ℝ × ℝ) × ℝ => ![q.1.1, q.1.2, q.2]) ⁻¹' univ.pi s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
    ext q
    simp [Fin.forall_fin_succ, and_assoc]
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
    Fin.prod_univ_three]

/-- A relation on a finite type without `t × t` grids gives a set of cells of the same size,
inside `{0, …, |V| - 1}²`, without `t × t` grids. -/
theorem exists_cells {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R] {t : ℕ}
    (hR : ∀ A B : Finset V, A.card = t → B.card = t → ¬ ∀ a ∈ A, ∀ b ∈ B, R a b) :
    ∃ E : Finset (ℕ × ℕ), (∀ e ∈ E, e.1 < Fintype.card V ∧ e.2 < Fintype.card V) ∧
      E.card = (Finset.univ.filter fun ab : V × V => R ab.1 ab.2).card ∧
      ∀ I J : Finset ℕ, I.card = t → J.card = t → ¬ I ×ˢ J ⊆ E := by
  classical
  let enc : V → ℕ := fun a => (Fintype.equivFin V a : ℕ)
  have henc : Function.Injective enc := fun a b h => (Fintype.equivFin V).injective (Fin.ext h)
  let encp : V × V → ℕ × ℕ := fun ab => (enc ab.1, enc ab.2)
  have hencp : Function.Injective encp := fun x y h =>
    Prod.ext (henc (congrArg Prod.fst h)) (henc (congrArg Prod.snd h))
  refine ⟨(Finset.univ.filter fun ab : V × V => R ab.1 ab.2).image encp, ?_,
    Finset.card_image_of_injective _ hencp, ?_⟩
  · intro e he
    obtain ⟨ab, -, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(Fintype.equivFin V ab.1).2, (Fintype.equivFin V ab.2).2⟩
  · intro I J hI hJ hIJ
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact hR ∅ ∅ rfl rfl (by simp)
    have hrange : ∀ {I J : Finset ℕ}, J.card = t → (∀ i ∈ I, ∀ j ∈ J, (i, j) ∈ (Finset.univ.filter
        fun ab : V × V => R ab.1 ab.2).image encp) → (Finset.univ.filter fun a => enc a ∈ I).image
        enc = I := by
      intro I J hJ hIJ
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hi
        obtain ⟨j, hj⟩ : J.Nonempty := by rw [← Finset.card_pos, hJ]; exact ht
        obtain ⟨ab, -, hab⟩ := Finset.mem_image.1 (hIJ i hi j hj)
        have hab1 : enc ab.1 = i := congrArg Prod.fst hab
        exact ⟨ab.1, by rw [hab1]; exact hi, hab1⟩
    have hIJ' : ∀ i ∈ I, ∀ j ∈ J, (i, j) ∈ (Finset.univ.filter
        fun ab : V × V => R ab.1 ab.2).image encp := fun i hi j hj =>
      hIJ (Finset.mem_product.2 ⟨hi, hj⟩)
    have hJI' : ∀ j ∈ J, ∀ i ∈ I, (i, j) ∈ (Finset.univ.filter
        fun ab : V × V => R ab.1 ab.2).image encp := fun j hj i hi => hIJ' i hi j hj
    have hA := hrange hJ hIJ'
    have hB : (Finset.univ.filter fun b => enc b ∈ J).image enc = J := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact hb
      · intro hj
        obtain ⟨i, hi⟩ : I.Nonempty := by rw [← Finset.card_pos, hI]; exact ht
        obtain ⟨ab, -, hab⟩ := Finset.mem_image.1 (hJI' j hj i hi)
        have hab2 : enc ab.2 = j := congrArg Prod.snd hab
        exact ⟨ab.2, by rw [hab2]; exact hj, hab2⟩
    refine hR (Finset.univ.filter fun a => enc a ∈ I) (Finset.univ.filter fun b => enc b ∈ J)
      (by rw [← Finset.card_image_of_injective _ henc, hA, hI])
      (by rw [← Finset.card_image_of_injective _ henc, hB, hJ]) ?_
    intro a ha b hb
    obtain ⟨ab, hab, heq⟩ := Finset.mem_image.1
      (hIJ' _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 hb).2)
    have : ab = (a, b) := hencp heq
    subst this
    exact (Finset.mem_filter.1 hab).2

section Brown

variable {F : Type*} [Field F]

/-- The quadratic form `w₀ w₁ + w₂²` on `F³`, whose level sets are the spheres of Brown's
graph. By `brown_free`, that graph is `K_{3,3}`-free when `2 ≠ 0` in `F` and the level `r` is a
nonsquare. -/
def brownQ (w : Fin 3 → F) : F := w 0 * w 1 + w 2 ^ 2

/-- The polar form of `brownQ`. -/
private def brownB (u w : Fin 3 → F) : F := u 0 * w 1 + u 1 * w 0 + 2 * (u 2 * w 2)

/-- The linear map with `brownB u w = brownM u ⬝ᵥ w`. -/
private def brownM (w : Fin 3 → F) : Fin 3 → F := ![w 1, w 0, 2 * w 2]

/-- `brownQ (u - w) = brownQ u + brownQ w - brownB u w`. -/
private theorem brownQ_sub (u w : Fin 3 → F) :
    brownQ (u - w) = brownQ u + brownQ w - brownB u w := by
  simp only [brownQ, brownB, Pi.sub_apply]
  ring

/-- `brownQ (v - l • A) = brownQ v + l ^ 2 * brownQ A - l * brownB v A`. -/
private theorem brownQ_sub_smul (v A : Fin 3 → F) (l : F) :
    brownQ (v - l • A) = brownQ v + l ^ 2 * brownQ A - l * brownB v A := by
  simp only [brownQ, brownB, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `brownQ (-w) = brownQ w`. -/
theorem brownQ_neg (w : Fin 3 → F) : brownQ (-w) = brownQ w := by
  simp only [brownQ, Pi.neg_apply]
  ring

/-- `brownB u w` is the dot product of `brownM u` and `w`. -/
private theorem brownB_eq_dotProduct (u w : Fin 3 → F) : brownB u w = brownM u ⬝ᵥ w := by
  simp only [brownB, brownM, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `brownB (b' - b) (a' - a)` is
`brownQ (b - a') + brownQ (b' - a) - brownQ (b - a) - brownQ (b' - a')`. -/
private theorem brownB_sub_sub (a a' b b' : Fin 3 → F) :
    brownB (b' - b) (a' - a) =
      brownQ (b - a') + brownQ (b' - a) - brownQ (b - a) - brownQ (b' - a') := by
  simp only [brownB, brownQ, Pi.sub_apply]
  ring

/-- On the plane orthogonal to a nonzero isotropic vector, `brownQ` takes only square values. -/
private theorem isSquare_brownQ {u w : Fin 3 → F} (hw : w ≠ 0) (hQ : brownQ w = 0)
    (hB : brownB u w = 0) : IsSquare (brownQ u) := by
  simp only [brownQ, brownB] at hQ hB ⊢
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · exfalso
      apply hw
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · simp only [h0, h1, zero_mul, zero_add, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true] at hQ
        exact hQ
    · refine ⟨(u 1 * w 2 - u 2 * w 1) / w 1, ?_⟩
      field_simp
      linear_combination (-(u 1) ^ 2) * hQ + (u 1 * w 1) * hB
  · refine ⟨(u 0 * w 2 - u 2 * w 0) / w 0, ?_⟩
    field_simp
    linear_combination (-(u 0) ^ 2) * hQ + (u 0 * w 0) * hB

/-- Three collinear points `v, v - A, v - l A` cannot all lie on the sphere `brownQ = r` with
`r` a nonsquare: such a sphere contains no line. -/
private theorem brown_collinear {r : F} (hr : ¬ IsSquare r) {v A : Fin 3 → F} {l : F}
    (hA : A ≠ 0) (hl0 : l ≠ 0) (hl1 : l ≠ 1) (h1 : brownQ v = r) (h2 : brownQ (v - A) = r)
    (h3 : brownQ (v - l • A) = r) : False := by
  rw [brownQ_sub] at h2
  rw [brownQ_sub_smul] at h3
  have hQA : brownQ A = brownB v A := by linear_combination h2 - h1
  have hQA0 : brownQ A = 0 := by
    have : l * (l - 1) * brownQ A = 0 := by linear_combination h3 - h1 - l * hQA
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hl0
      · exact absurd (sub_eq_zero.1 h) hl1
    · exact h
  exact hr (h1 ▸ isSquare_brownQ hA hQA0 (hQA ▸ hQA0))

/-- If `X × Y = 0` with `X ≠ 0`, then `Y` is a multiple of `X`. -/
private theorem exists_smul_of_cross_eq_zero {X Y : Fin 3 → F} (hX : X ≠ 0)
    (h : crossProduct X Y = 0) : ∃ l : F, Y = l • X := by
  rw [cross_apply] at h
  have h0 : X 1 * Y 2 - X 2 * Y 1 = 0 := by simpa using congrFun h 0
  have h1 : X 2 * Y 0 - X 0 * Y 2 = 0 := by simpa using congrFun h 1
  have h2 : X 0 * Y 1 - X 1 * Y 0 = 0 := by simpa using congrFun h 2
  by_cases hx0 : X 0 = 0
  · by_cases hx1 : X 1 = 0
    · have hx2 : X 2 ≠ 0 := fun hx2 => hX (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])
      refine ⟨Y 2 / X 2, ?_⟩
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Pi.smul_apply, smul_eq_mul] <;> field_simp
      · simp only [hx0, zero_mul, sub_zero, mul_eq_zero, hx2, false_or] at h1
        simp [h1, hx0]
      · simp only [hx1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hx2, false_or] at h0
        simp [h0, hx1]
    · refine ⟨Y 1 / X 1, ?_⟩
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Pi.smul_apply, smul_eq_mul] <;> field_simp
      · simp only [hx0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hx1, false_or] at h2
        simp [h2, hx0]
      · linear_combination h0
  · refine ⟨Y 0 / X 0, ?_⟩
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Pi.smul_apply, smul_eq_mul] <;> field_simp
    · linear_combination h2
    · linear_combination -h1

/-- **Brown's construction.** Distinct points `a₁, a₂, a₃` and `b₁, b₂, b₃` of `F³` (with
`2 ≠ 0` in `F`) cannot satisfy `brownQ (b_j - a_i) = r` for all `i, j` when `r` is a
nonsquare. -/
theorem brown_free (h2 : (2 : F) ≠ 0) {r : F} (hr : ¬ IsSquare r) :
    ∀ A B : Finset (Fin 3 → F), A.card = 3 → B.card = 3 →
      ¬ ∀ a ∈ A, ∀ b ∈ B, brownQ (b - a) = r := by
  classical
  intro A B hA hB h
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, rfl⟩ := Finset.card_eq_three.1 hA
  obtain ⟨b1, b2, b3, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.1 hB
  have h11 := h a1 (by simp) b1 (by simp)
  have h12 := h a1 (by simp) b2 (by simp)
  have h13 := h a1 (by simp) b3 (by simp)
  have h21 := h a2 (by simp) b1 (by simp)
  have h22 := h a2 (by simp) b2 (by simp)
  have h23 := h a2 (by simp) b3 (by simp)
  have h31 := h a3 (by simp) b1 (by simp)
  have h32 := h a3 (by simp) b2 (by simp)
  have h33 := h a3 (by simp) b3 (by simp)
  have hor : ∀ {a a' b b' : Fin 3 → F}, brownQ (b - a) = r → brownQ (b - a') = r →
      brownQ (b' - a) = r → brownQ (b' - a') = r → brownB (b' - b) (a' - a) = 0 := by
    intro a a' b b' e1 e2 e3 e4
    rw [brownB_sub_sub, e1, e2, e3, e4]
    ring
  have hA2 : a2 - a1 ≠ 0 := sub_ne_zero.2 (Ne.symm ha12)
  have hA3 : a3 - a1 ≠ 0 := sub_ne_zero.2 (Ne.symm ha13)
  have hB2 : b2 - b1 ≠ 0 := sub_ne_zero.2 (Ne.symm hb12)
  by_cases hC : crossProduct (a2 - a1) (a3 - a1) = 0
  · obtain ⟨l, hl⟩ := exists_smul_of_cross_eq_zero hA2 hC
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hA3 (by simpa using hl)
    have hl1 : l ≠ 1 := by
      rintro rfl
      exact ha23 (by simpa using hl.symm)
    refine brown_collinear hr hA2 hl0 hl1 h11 ?_ ?_
    · rw [show b1 - a1 - (a2 - a1) = b1 - a2 by abel]
      exact h21
    · rw [← hl, show b1 - a1 - (a3 - a1) = b1 - a3 by abel]
      exact h31
  · have hX : ∀ {b' : Fin 3 → F}, brownB (b' - b1) (a2 - a1) = 0 →
        brownB (b' - b1) (a3 - a1) = 0 →
        crossProduct (crossProduct (a2 - a1) (a3 - a1)) (brownM (b' - b1)) = 0 := by
      intro b' e2 e3
      rw [brownB_eq_dotProduct] at e2 e3
      rw [← cross_anticomm, cross_cross_eq_smul_sub_smul', dotProduct_comm (a2 - a1), e2, e3]
      simp
    obtain ⟨μ2, hμ2⟩ := exists_smul_of_cross_eq_zero hC
      (hX (hor h11 h21 h12 h22) (hor h11 h31 h12 h32))
    obtain ⟨μ3, hμ3⟩ := exists_smul_of_cross_eq_zero hC
      (hX (hor h11 h21 h13 h23) (hor h11 h31 h13 h33))
    have hM : ∀ w : Fin 3 → F, brownM w = 0 → w = 0 := by
      intro w hw
      have e0 := congrFun hw 0
      have e1 := congrFun hw 1
      have e2 := congrFun hw 2
      simp only [brownM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, mul_eq_zero, h2, false_or] at e0 e1 e2
      ext i
      fin_cases i
      · exact e1
      · exact e0
      · exact e2
    have hμ2' : μ2 ≠ 0 := by
      rintro rfl
      exact hB2 (hM _ (by simpa using hμ2))
    set l := μ3 / μ2 with hl_def
    have hl : b3 - b1 = l • (b2 - b1) := by
      have : brownM (b3 - b1 - l • (b2 - b1)) = 0 := by
        have hlin : brownM (b3 - b1 - l • (b2 - b1)) =
            brownM (b3 - b1) - l • brownM (b2 - b1) := by
          ext i
          fin_cases i
          · simp [brownM]
          · simp [brownM]
          · simp [brownM]
            ring
        rw [hlin, hμ2, hμ3, smul_smul, hl_def, div_mul_cancel₀ _ hμ2', sub_self]
      exact sub_eq_zero.1 (hM _ this)
    have hl0 : l ≠ 0 := by
      rintro h0
      rw [h0, zero_smul, sub_eq_zero] at hl
      exact hb13 hl.symm
    have hl1 : l ≠ 1 := by
      rintro h1
      rw [h1, one_smul, sub_left_inj] at hl
      exact hb23 hl.symm
    refine brown_collinear hr hB2 hl0 hl1 (v := a1 - b1) ?_ ?_ ?_
    · rw [← brownQ_neg, neg_sub]
      exact h11
    · rw [show a1 - b1 - (b2 - b1) = -(b2 - a1) by abel, brownQ_neg]
      exact h12
    · rw [← hl, show a1 - b1 - (b3 - b1) = -(b3 - a1) by abel, brownQ_neg]
      exact h13

end Brown

/-- Over a finite field `F` with `q` elements, for every `r : F` at least `q³ (q - 1) q`
ordered pairs `(a, b)` of points of `F³` satisfy `brownQ (b - a) = r`: from every `a`,
the points `a + (x, (r - z²) / x, z)` with `x ≠ 0` do. -/
theorem le_card_brown {F : Type*} [Field F] [Fintype F] [DecidableEq F] (r : F) :
    Fintype.card F ^ 3 * ((Fintype.card F - 1) * Fintype.card F) ≤
      (Finset.univ.filter fun ab : (Fin 3 → F) × (Fin 3 → F) =>
        brownQ (ab.2 - ab.1) = r).card := by
  let φ : (Fin 3 → F) × F × F → (Fin 3 → F) × (Fin 3 → F) :=
    fun axz => (axz.1, axz.1 + ![axz.2.1, (r - axz.2.2 ^ 2) / axz.2.1, axz.2.2])
  have hφ : Function.Injective φ := by
    rintro ⟨a, x, z⟩ ⟨a', x', z'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, add_right_inj] at h0 h2
    rw [h0, h2]
  let D : Finset ((Fin 3 → F) × F × F) :=
    Finset.univ ×ˢ ((Finset.univ.filter fun x : F => x ≠ 0) ×ˢ Finset.univ)
  have hD : D.card = Fintype.card F ^ 3 * ((Fintype.card F - 1) * Fintype.card F) := by
    simp only [D, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  calc _ = D.card := hD.symm
    _ = (D.image φ).card := (Finset.card_image_of_injective _ hφ).symm
    _ ≤ _ := Finset.card_le_card fun ab hab => by
        obtain ⟨⟨a, x, z⟩, hxz, rfl⟩ := Finset.mem_image.1 hab
        have hx : x ≠ 0 := (Finset.mem_filter.1 (Finset.mem_product.1
          (Finset.mem_product.1 hxz).2).1).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, add_sub_cancel_left]
        simp only [brownQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        field_simp
        ring

end

end MetaMathlibExt.ContinuousTuran
