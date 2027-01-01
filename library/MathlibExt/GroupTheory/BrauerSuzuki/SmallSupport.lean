/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Two signed triples of irreducibles

Three moments can distinguish a point mass from a measure supported on two other
points. Here the points are character ratios at an involution. Combined with the
norm estimates, this forces each expansion to consist of precisely three signs.
-/

noncomputable section
namespace BrauerSuzuki

open Finset BurnsidePaqb

variable {G : Type} [Group G] [Fintype G] {t : G} {f : G → ℂ}

/-- Apply a complex linear functional with rational values `v` on irreducible characters
to a class function on a finite group with integral coefficients `z`. A rational value `u`
on the class function is the corresponding sum of coefficients times `v`. -/
public theorem apply_expansion (A : (G → ℂ) →ₗ[ℂ] ℂ) (v : Irr G → ℚ)
    (hv : ∀ i, (v i : ℂ) = A (Irr.charFun G i)) (hf : IsClassFun G f)
    (z : Irr G → ℤ) (hz : ∀ i, coord i f = (z i : ℂ)) (u : ℚ) (hu : A f = (u : ℂ)) :
    ∑ i, (z i : ℚ) * v i = u := by
  have hx : f = ∑ i, coord i f • Irr.charFun G i := classfun_expand G hf
  apply Rat.cast_injective (α := ℂ)
  rw [← hu, hx, map_sum, Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, hz, Rat.cast_mul, Rat.cast_intCast, hv]

private lemma separate (m : Moments G t) (z : Irr G → ℤ) (b c : ℚ) (hb : b ≠ 0)
    (hd : ∑ i, (z i : ℚ) * m.d i = b) (hs : ∑ i, (z i : ℚ) * m.s i = b * c)
    (hw : ∑ i, (z i : ℚ) * m.w i = b * c ^ 2)
    (a a' : ℚ) (ha : a ≠ c) (ha' : a' ≠ c) :
    ∃ i, z i ≠ 0 ∧ m.s i / m.d i ≠ a ∧ m.s i / m.d i ≠ a' := by
  by_contra! hn
  have he : ∑ i, (z i : ℚ) * m.w i - (a + a') * ∑ i, (z i : ℚ) * m.s i +
      a * a' * ∑ i, (z i : ℚ) * m.d i = 0 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    by_cases hi : z i = 0
    · simp [hi]
    have he : (m.s i - a * m.d i) * (m.s i - a' * m.d i) = 0 := by
      by_cases h : m.s i / m.d i = a
      · rw [(div_eq_iff (m.ne i)).mp h, sub_self, zero_mul]
      · rw [(div_eq_iff (m.ne i)).mp (hn i hi h), sub_self, mul_zero]
    apply mul_left_cancel₀ (m.ne i)
    linear_combination (z i : ℚ) * he + (z i : ℚ) * m.square i
  rw [hw, hs, hd] at he
  exact (mul_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr ha)) (sub_ne_zero.mpr ha'))
    (by linear_combination he)

/-- A signed triple for a finite group with moments `m` has exactly three nonzero integer
coefficients, each a sign, at irreducibles with pairwise distinct trace-to-degree ratios. -/
public structure Triple (m : Moments G t) (z : Irr G → ℤ) : Prop where
  card : (univ.filter (fun i => z i ≠ 0)).card = 3
  sign : ∀ i, z i ≠ 0 → z i = 1 ∨ z i = -1
  ratios : ∀ i j, z i ≠ 0 → z j ≠ 0 → i ≠ j → m.s i / m.d i ≠ m.s j / m.d j

private lemma make_triple (m : Moments G t) (z : Irr G → ℤ) (b c : ℚ) (hb : b ≠ 0)
    (hd : ∑ i, (z i : ℚ) * m.d i = b) (hs : ∑ i, (z i : ℚ) * m.s i = b * c)
    (hw : ∑ i, (z i : ℚ) * m.w i = b * c ^ 2)
    (hc : ∀ i, z i ≠ 0 → m.s i / m.d i ≠ c) (hn : ∑ i, z i ^ 2 ≤ 3) :
    Triple m z ∧ ∑ i, z i ^ 2 = 3 := by
  classical
  let S := univ.filter (fun i => z i ≠ 0)
  let r (i : Irr G) := m.s i / m.d i
  have hm (i : Irr G) : i ∈ S ↔ z i ≠ 0 := by simp [S]
  have hsep := separate m z b c hb hd hs hw
  obtain ⟨i, hi, _, _⟩ := hsep (c + 1) (c + 1) (by linarith) (by linarith)
  obtain ⟨j, hj, hji, _⟩ := hsep (r i) (r i) (hc i hi) (hc i hi)
  obtain ⟨k, hk, hki, hkj⟩ := hsep (r i) (r j) (hc i hi) (hc j hj)
  have hl : 3 ≤ (S.image r).card := two_lt_card.mpr
    ⟨r i, mem_image_of_mem _ ((hm i).mpr hi), r j, mem_image_of_mem _ ((hm j).mpr hj),
      r k, mem_image_of_mem _ ((hm k).mpr hk), Ne.symm hji, Ne.symm hki, Ne.symm hkj⟩
  have hle (i) (hi : i ∈ S) : 1 ≤ z i ^ 2 := by
    rcases lt_or_gt_of_ne ((hm i).mp hi) with h | h <;> nlinarith
  have heq : ∑ i ∈ S, z i ^ 2 = ∑ i, z i ^ 2 := by
    apply sum_subset (subset_univ S)
    intro i _ hi
    simp [not_ne_iff.mp (mt (hm i).mpr hi)]
  have hcard := sum_le_sum hle
  rw [heq, sum_const, nsmul_eq_mul, mul_one] at hcard
  have hle' : (S.image r).card ≤ S.card := card_image_le
  have hs' : S.card = 3 := by omega
  have hz : ∑ i, z i ^ 2 = 3 := by omega
  have hinj : Set.InjOn r S := card_image_iff.mp (by omega)
  refine ⟨⟨hs', ?_, fun i j hi hj hij h => hij (hinj ((hm i).mpr hi) ((hm j).mpr hj) h)⟩, hz⟩
  intro u hu
  have hu' := (sum_eq_sum_iff_of_le hle).mp (by rw [heq, hz, sum_const, hs']; norm_num)
    u ((hm u).mpr hu)
  have hh : (z u - 1) * (z u + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hh with hh | hh <;> omega

/-- Integral values of `coord` on `f`, `3 - f²`, and the products of `f` with irreducible
characters of a finite group. For a class function `f`, these are the coefficients in the
ordinary character basis. -/
public structure Coefficients (f : G → ℂ) where
  x : Irr G → ℤ
  p : Irr G → ℤ
  M : Irr G → Irr G → ℤ
  hx : ∀ i, coord i f = (x i : ℂ)
  hp : ∀ i, coord i (aux f) = (p i : ℂ)
  hm : ∀ i j, coord j (f * Irr.charFun G i) = (M i j : ℂ)

/-- The integral tensor coefficients of a trace satisfying `TraceData` give integral
coefficients also for the trace itself and for `3 - f²`. -/
public theorem TraceData.coefficients (h : TraceData t f) : Nonempty (Coefficients f) := by
  classical
  choose M hm using h.integral
  let x := M (Irr.triv G)
  have hx (i : Irr G) : coord i f = (x i : ℂ) := by
    have ht : Irr.charFun G (Irr.triv G) = 1 := funext (Irr.charFun_triv G)
    simpa only [ht, mul_one] using hm (Irr.triv G) i
  have hf : f = ∑ i, (x i : ℂ) • Irr.charFun G i := by
    calc
      _ = ∑ i, coord i f • Irr.charFun G i := classfun_expand G h.central
      _ = _ := by simp_rw [hx]
  let p (j) := (if Irr.triv G = j then 3 else 0) - ∑ i, x i * M i j
  refine ⟨⟨x, p, M, hx, ?_, hm⟩⟩
  intro j
  rw [aux, map_sub, map_smul, smul_eq_mul, coord_one]
  have hff : f * f = ∑ i, (x i : ℂ) • (f * Irr.charFun G i) := by
    conv_lhs => rhs; rw [hf]
    simp only [mul_sum, mul_smul_comm]
  rw [hff]
  simp only [map_sum, map_smul, smul_eq_mul, hm, p, Int.cast_sub,
    Int.cast_sum, Int.cast_mul]
  split <;> norm_num

/-- A function which is constant, with value `c`, on the products of `t` with its
conjugates has average `c` there. -/
public theorem pair_const (t : G) (f : G → ℂ) (c : ℂ) (h : ∀ g, f (g * t * g⁻¹ * t) = c) :
    pairMoment t f = c := by
  change (Nat.card G : ℂ)⁻¹ * ∑ g, f (g * t * g⁻¹ * t) = c
  simp only [h, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    inv_mul_cancel_left₀ (NeZero.ne _)]

/-- Given `h : TraceData t f`, `m : Moments G t`, and `a : Coefficients f`, both `a.x` and
`a.p` are signed triples for `m`. The auxiliary function has mean zero and `f` takes only
the values `2`, `-2` and `0`. -/
public theorem TraceData.triples (h : TraceData t f) (m : Moments G t) (a : Coefficients f) :
    Triple m a.x ∧ Triple m a.p ∧ coord (Irr.triv G) (aux f) = 0 ∧
    ∀ g, f g = 2 ∨ f g = -2 ∨ f g = 0 := by
  have hx := apply_expansion (LinearMap.proj 1) m.d m.degree h.central a.x a.hx 2
    (by simp [h.one])
  have hs := apply_expansion (LinearMap.proj t) m.s m.trace h.central a.x a.hx (2 * -1)
    (by simp [h.at_t])
  have hw := apply_expansion (pairMoment t) m.w m.pair h.central a.x a.hx (2 * (-1) ^ 2)
    (by rw [pair_const _ _ _ h.product]; norm_num)
  obtain ⟨tx, hnx⟩ := make_triple m a.x 2 (-1) (by norm_num) hx hs hw
    (fun i _ he => m.neg i (by simpa using (div_eq_iff (m.ne i)).mp he)) (h.norm_le a.x a.hx)
  have h0 := h.aux_mean a.x a.hx hnx
  have hc : IsClassFun G (aux f) := fun g y => by simp [aux, h.central g y]
  have hp := apply_expansion (LinearMap.proj 1) m.d m.degree hc a.p a.hp (-1)
    (by norm_num [aux, h.one])
  have hu := apply_expansion (LinearMap.proj t) m.s m.trace hc a.p a.hp (-1 * 1)
    (by norm_num [aux, h.at_t])
  have hv := apply_expansion (pairMoment t) m.w m.pair hc a.p a.hp (-1 * 1 ^ 2)
    (pair_const _ _ _ (fun g => by norm_num [aux, h.product]))
  have hl := h.aux_norm a.x a.p a.hx a.hp hnx
  have hne (i) (hi : a.p i ≠ 0) : m.s i / m.d i ≠ 1 := by
    have hi' : i ≠ Irr.triv G := by
      rintro rfl
      rw [a.hp, Int.cast_eq_zero] at h0
      exact hi h0
    exact fun he => m.distinct i hi' ((div_eq_one_iff_eq (m.ne i)).mp he).symm
  obtain ⟨tp, hnp⟩ := make_triple m a.p (-1) 1 (by norm_num) hp hu hv hne hl.1
  exact ⟨tx, tp, h0, hl.2 hnp⟩

end BrauerSuzuki
