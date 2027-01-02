/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.BoundedCancellation
public import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Bounded relative twisting in a free group

An element `w` of a free group of finite rank is called filling here (`FreeGroup.IsFilling`) if, for
every injective endomorphism `φ`, the images of the free generators have, after a conjugation, total
length at most the cyclic length of `φ w`. For a cyclically reduced filling element `w`, coordinate
differences along the axis of `w`, measured in translation lengths, change under every injective
endomorphism by an amount which is bounded in terms of the length of `w` only
(`FreeGroup.abs_axisCoord_map_sub_le`).

Every positive element is an initial segment of a positive filling element
(`FreeGroup.isFilling_fillingWord`).
-/

namespace FreeGroup

variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

/-- **Total length of the images of the free generators.** For a homomorphism $\varphi$ from the
free group on a finite set $X$ to a free group, the sum $\sum_{x \in X} |\varphi(x)|$, where
$|\cdot|$ is the length of reduced words. -/
@[expose]
public def imageLength (φ : FreeGroup α →* FreeGroup β) : ℕ := ∑ i, norm (φ (of i))

omit [DecidableEq α] in
private theorem norm_of_le_imageLength (φ : FreeGroup α →* FreeGroup β) (i : α) :
    norm (φ (of i)) ≤ imageLength φ :=
  Finset.single_le_sum (f := fun i => norm (φ (of i))) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

private theorem norm_map_le (φ : FreeGroup α →* FreeGroup β) (x : FreeGroup α) :
    norm (φ x) ≤ norm x * imageLength φ := by
  have key : ∀ L : List (α × Bool), norm (φ (mk L)) ≤ L.length * imageLength φ := by
    intro L
    induction L with
    | nil => simp [← one_eq_mk]
    | cons a L ih =>
      rw [← List.singleton_append, ← mul_mk, _root_.map_mul]
      refine (norm_mul_le _ _).trans ?_
      have h1 : norm (φ (mk [a])) ≤ imageLength φ := by
        obtain ⟨i, b⟩ := a
        cases b
        · have : (mk [(i, false)] : FreeGroup α) = (of i)⁻¹ := rfl
          rw [this, _root_.map_inv, norm_inv_eq]
          exact norm_of_le_imageLength φ i
        · exact norm_of_le_imageLength φ i
      rw [List.length_append, List.length_singleton, add_mul, one_mul]
      omega
  have := key x.toWord
  rwa [mk_toWord] at this

/-- Bounded cancellation at a point of a geodesic. -/
private theorem bounded_cancellation {φ : FreeGroup α →* FreeGroup β} (hφ : Function.Injective φ)
    {p c q : FreeGroup α} (h : (norm (p⁻¹ * q) : ℤ) = norm (p⁻¹ * c) + norm (c⁻¹ * q)) :
    (norm ((φ p)⁻¹ * φ c) : ℤ) + norm ((φ c)⁻¹ * φ q) ≤
      norm ((φ p)⁻¹ * φ q) + 2 * imageLength φ := by
  have h1 : p⁻¹ * c * (c⁻¹ * q) = p⁻¹ * q := by group
  have h2 := norm_add_norm_le_of_injective φ hφ (u := p⁻¹ * c) (v := c⁻¹ * q)
    (by rw [h1]; exact_mod_cast h)
  rw [h1] at h2
  simp only [_root_.map_mul, _root_.map_inv] at h2
  exact_mod_cast h2

omit [Fintype α] in
private theorem norm_pow_of_cyclicLength {w : FreeGroup α} (hw : cyclicLength w = norm w) (k : ℕ) :
    (norm (w ^ k) : ℤ) = k * norm w := by
  cases k with
  | zero => simp
  | succ k => rw [norm_pow_succ, hw]; push_cast; ring

private theorem axisCoord_map_aux {φ : FreeGroup α →* FreeGroup β} (hφ : Function.Injective φ)
    {w a : FreeGroup α} (hw : cyclicLength w = norm w)
    (hsize : (imageLength φ : ℤ) ≤ cyclicLength (φ w))
    (ha : ¬ Commute a w) (h0 : endProduct a w⁻¹ = 0) :
    |axisCoord (φ w) (φ a) * norm w - axisCoord w a * cyclicLength (φ w)| ≤
      2 * (norm w + 2) * norm w * cyclicLength (φ w) := by
  have hw1 : w ≠ 1 := by rintro rfl; exact ha (Commute.one_right a)
  have ha' : ¬ Commute a w⁻¹ := fun h => ha (Commute.inv_right_iff.1 h)
  have hφa : ¬ Commute (φ a) (φ w) := by
    intro h
    apply ha
    have : φ (a * w) = φ (w * a) := by
      rw [_root_.map_mul, _root_.map_mul]
      exact h.eq
    exact hφ this
  have hφa' : ¬ Commute (φ a) (φ w)⁻¹ := fun h => hφa (Commute.inv_right_iff.1 h)
  have hφw : φ w ≠ 1 := by
    intro h
    exact hw1 (hφ (h.trans (_root_.map_one φ).symm))
  obtain ⟨N₁, h1⟩ := hasEndProduct_endProduct ha
  obtain ⟨N₂, h2⟩ := hasEndProduct_endProduct ha'
  obtain ⟨N₃, h3⟩ := hasEndProduct_endProduct hφa
  obtain ⟨N₄, h4⟩ := hasEndProduct_endProduct hφa'
  have hL : 1 ≤ (norm w : ℤ) := by rw [← hw]; exact one_le_cyclicLength hw1
  -- the projection point has distance `t` from the identity
  obtain ⟨t, ht⟩ : ∃ t : ℤ, endProduct a w = 2 * t := by
    rw [← h1 N₁ le_rfl N₁ le_rfl]
    refine ⟨(doubledGromov (a ^ N₁) (w ^ N₁)) / 2, ?_⟩
    have := doubledGromov_even (a ^ N₁) (w ^ N₁)
    omega
  have ht0 : 0 ≤ t := by
    have := (hasEndProduct_endProduct ha).nonneg
    omega
  -- `t = j * ‖w‖ + r`
  set j : ℕ := (t / norm w).toNat with hj
  have hj1 : (j : ℤ) = t / norm w := Int.toNat_of_nonneg (Int.ediv_nonneg ht0 (by omega))
  have hr1 : (j : ℤ) * norm w ≤ t := by rw [hj1]; exact Int.ediv_mul_le _ (by omega)
  have hr2 : t < (j : ℤ) * norm w + norm w := by
    rw [hj1]
    have := Int.lt_ediv_add_one_mul_self t (by omega : (0 : ℤ) < norm w)
    linarith
  set k : ℕ := N₁ + N₂ + N₃ + N₄ + t.toNat + j + 1 with hk
  have hkt : t ≤ norm (w ^ k) := by
    have := le_norm_pow hw1 k
    omega
  obtain ⟨c, hc, hcw⟩ := exists_prefix (w ^ k) ht0 hkt
  set p := a ^ k with hp
  have e1 : doubledGromov p (w ^ k) = 2 * t := by rw [← ht]; exact h1 k (by omega) k (by omega)
  have e2 : doubledGromov p (w⁻¹ ^ k) = 0 := by rw [← h0]; exact h2 k (by omega) k (by omega)
  have e3 : doubledGromov (w ^ k) (w⁻¹ ^ k) = 0 := by
    rw [doubledGromov_pow_inv w (by omega) (by omega), hw, sub_self]
  have e4 : doubledGromov p c = 2 * t := by
    have := doubledGromov_ultra p (w ^ k) c
    have := doubledGromov_comm c (w ^ k)
    have := doubledGromov_le_right p c
    omega
  have e5 : doubledGromov c (w⁻¹ ^ k) = 0 := by
    have := doubledGromov_ultra (w ^ k) c (w⁻¹ ^ k)
    have := doubledGromov_comm c (w ^ k)
    have := doubledGromov_le_left c (w⁻¹ ^ k)
    have := doubledGromov_nonneg c (w⁻¹ ^ k)
    omega
  have hnk : (norm (w⁻¹ ^ k) : ℤ) = norm (w ^ k) := by rw [inv_pow, norm_inv_eq]
  have b1 := bounded_cancellation hφ (p := p) (c := c) (q := w ^ k) (by
    rw [norm_inv_mul_eq, norm_inv_mul_eq, norm_inv_mul_eq, e1, e4, hcw, hc]; ring)
  have b2 := bounded_cancellation hφ (p := p) (c := c) (q := w⁻¹ ^ k) (by
    rw [norm_inv_mul_eq, norm_inv_mul_eq, norm_inv_mul_eq, e2, e4, e5, hc]; ring)
  have b3 := norm_mul_le ((φ p)⁻¹ * φ c) ((φ c)⁻¹ * φ (w ^ k))
  have b4 := norm_mul_le ((φ p)⁻¹ * φ c) ((φ c)⁻¹ * φ (w⁻¹ ^ k))
  rw [show (φ p)⁻¹ * φ c * ((φ c)⁻¹ * φ (w ^ k)) = (φ p)⁻¹ * φ (w ^ k) by group] at b3
  rw [show (φ p)⁻¹ * φ c * ((φ c)⁻¹ * φ (w⁻¹ ^ k)) = (φ p)⁻¹ * φ (w⁻¹ ^ k) by group] at b4
  -- the coordinate of the image
  have a1 : axisCoord (φ w) (φ a) =
      norm ((φ p)⁻¹ * φ (w⁻¹ ^ k)) - norm ((φ p)⁻¹ * φ (w ^ k)) := by
    have f1 := h3 k (by omega) k (by omega)
    have f2 := h4 k (by omega) k (by omega)
    rw [axisCoord_eq, ← f1, ← f2, hp]
    simp only [doubledGromov, _root_.map_pow, _root_.map_inv, inv_pow, norm_inv_eq]
    ring
  -- write `c = w ^ j * c₀` with `c₀` short
  set c₀ := (w ^ j)⁻¹ * c with hc₀
  have hc₀' : c = w ^ j * c₀ := by rw [hc₀]; group
  have hnc₀ : (norm c₀ : ℤ) ≤ norm w := by
    have g1 : doubledGromov (w ^ j) (w ^ k) = 2 * (j * norm w) := by
      have : (w ^ j)⁻¹ * w ^ k = w ^ (k - j) := by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add]
        congr 1
        omega
      rw [doubledGromov, this, norm_pow_of_cyclicLength hw, norm_pow_of_cyclicLength hw,
        norm_pow_of_cyclicLength hw, Nat.cast_sub (by omega)]
      ring
    have g2 := doubledGromov_ultra (w ^ j) (w ^ k) c
    have g3 := doubledGromov_comm c (w ^ k)
    have g4 := norm_inv_mul_eq (w ^ j) c
    rw [norm_pow_of_cyclicLength hw, hc] at g4
    rw [hc₀]
    omega
  have hφc₀ : (norm (φ c₀) : ℤ) ≤ norm w * imageLength φ := by
    have h5 := norm_map_le φ c₀
    have h6 : norm c₀ * imageLength φ ≤ norm w * imageLength φ :=
      Nat.mul_le_mul_right _ (by exact_mod_cast hnc₀)
    exact_mod_cast h5.trans h6
  have hdist : ∀ x : FreeGroup β, (norm (φ c₀)⁻¹ : ℤ) = norm (φ c₀) ∧
      (norm x : ℤ) - norm (φ c₀) ≤ norm ((φ c₀)⁻¹ * x) ∧
      (norm ((φ c₀)⁻¹ * x) : ℤ) ≤ norm x + norm (φ c₀) := by
    intro x
    have h5 := norm_mul_le (φ c₀)⁻¹ x
    have h6 := norm_mul_le (φ c₀) ((φ c₀)⁻¹ * x)
    rw [mul_inv_cancel_left] at h6
    rw [norm_inv_eq] at h5
    refine ⟨by rw [norm_inv_eq], ?_, ?_⟩ <;> omega
  have s1 : (φ c)⁻¹ * φ (w ^ k) = (φ c₀)⁻¹ * φ w ^ (k - j) := by
    rw [hc₀', _root_.map_mul, _root_.map_pow, _root_.map_pow, mul_inv_rev, mul_assoc]
    congr 1
    rw [inv_mul_eq_iff_eq_mul, ← pow_add]
    congr 1
    omega
  have s2 : (φ c)⁻¹ * φ (w⁻¹ ^ k) = (φ c₀)⁻¹ * (φ w ^ (k + j))⁻¹ := by
    rw [hc₀', _root_.map_mul, _root_.map_pow, _root_.map_pow, _root_.map_inv, mul_inv_rev,
      mul_assoc]
    congr 1
    rw [inv_pow, ← mul_inv_rev, ← pow_add]
  obtain ⟨-, d1, d2⟩ := hdist (φ w ^ (k - j))
  obtain ⟨-, d3, d4⟩ := hdist (φ w ^ (k + j))⁻¹
  rw [← s1] at d1 d2
  rw [← s2] at d3 d4
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, k - j = k₁ + 1 := ⟨k - j - 1, by omega⟩
  have n1 := norm_pow_succ (φ w) k₁
  have n2 := norm_pow_succ (φ w) (k₁ + 2 * j)
  rw [← hk₁] at n1
  rw [show k₁ + 2 * j + 1 = k + j by omega] at n2
  rw [norm_inv_eq] at d3 d4
  push_cast at n2
  have a2 : axisCoord w a = 2 * t := by rw [axisCoord_eq, h0, ht, sub_zero]
  have hℓ : 1 ≤ cyclicLength (φ w) := one_le_cyclicLength hφw
  -- collect the estimates
  have m1 : |axisCoord (φ w) (φ a) - 2 * j * cyclicLength (φ w)| ≤
      2 * imageLength φ + 2 * (norm w * imageLength φ) := by
    rw [a1, abs_le]
    have : (k₁ + 2 * j : ℤ) * cyclicLength (φ w) =
      k₁ * cyclicLength (φ w) + 2 * j * cyclicLength (φ w) := by ring
    constructor <;> omega
  have m2 : (2 : ℤ) * imageLength φ + 2 * (norm w * imageLength φ) ≤
      2 * (1 + norm w) * cyclicLength (φ w) := by
    have := mul_le_mul_of_nonneg_left hsize (by positivity : (0 : ℤ) ≤ 2 * (1 + norm w))
    linarith
  have m3 := abs_le.1 (m1.trans m2)
  have hL0 : (0 : ℤ) ≤ norm w := by omega
  have hℓ0 : 0 ≤ cyclicLength (φ w) := by omega
  have p1 := mul_le_mul_of_nonneg_right m3.1 hL0
  have p2 := mul_le_mul_of_nonneg_right m3.2 hL0
  have p3 := mul_le_mul_of_nonneg_right hr1 hℓ0
  have p4 := mul_le_mul_of_nonneg_right hr2.le hℓ0
  rw [a2, abs_le]
  constructor <;> linarith

/-- **Bounded relative twisting**, for a homomorphism which is normalised by a conjugation. -/
private theorem axisCoord_map {φ : FreeGroup α →* FreeGroup β} (hφ : Function.Injective φ)
    {w a : FreeGroup α} (hw : cyclicLength w = norm w)
    (hsize : (imageLength φ : ℤ) ≤ cyclicLength (φ w)) (ha : ¬ Commute a w) :
    |axisCoord (φ w) (φ a) * norm w - axisCoord w a * cyclicLength (φ w)| ≤
      2 * (norm w + 2) * norm w * cyclicLength (φ w) := by
  have ha' : ¬ Commute a w⁻¹ := fun h => ha (Commute.inv_right_iff.1 h)
  have E1 := hasEndProduct_endProduct ha
  have E2 := hasEndProduct_endProduct ha'
  have h1 := E1.symm.ultra E2 hasEndProduct_inv
  rw [hw, sub_self] at h1
  have h2 := E1.nonneg
  have h3 := E2.nonneg
  by_cases h0 : endProduct a w⁻¹ = 0
  · exact axisCoord_map_aux hφ hw hsize ha h0
  · have h4 : endProduct a w = 0 := by omega
    have h5 := axisCoord_map_aux hφ (w := w⁻¹) (a := a) (by rw [cyclicLength_inv, norm_inv_eq, hw])
      (by rwa [_root_.map_inv, cyclicLength_inv]) ha' (by rwa [inv_inv])
    rw [_root_.map_inv, cyclicLength_inv, norm_inv_eq, axisCoord_inv, axisCoord_inv] at h5
    rwa [show -axisCoord (φ w) (φ a) * norm w - -axisCoord w a * cyclicLength (φ w) =
      -(axisCoord (φ w) (φ a) * norm w - axisCoord w a * cyclicLength (φ w)) by ring, abs_neg] at h5

/-- **Filling elements of a free group.** An element $w$ of the free group $F$ on a finite set $X$
is called filling here if for every injective endomorphism $\varphi$ of $F$ there is $u \in F$ with
$\sum_{x \in X} |u\varphi(x)u^{-1}| \le |\varphi(w)^2| - |\varphi(w)|$, where $|\cdot|$ is the
length of reduced words. -/
@[expose]
public def IsFilling (w : FreeGroup α) : Prop :=
  ∀ φ : FreeGroup α →* FreeGroup α, Function.Injective φ →
    ∃ u : FreeGroup α, (imageLength ((MulAut.conj u).toMonoidHom.comp φ) : ℤ) ≤ cyclicLength (φ w)

/-- **Bounded relative twisting in a free group.** For elements $a$ and $y$ of a free group which do
not commute, let $e(a,y)$ be the integer which $|a^i| + |y^j| - |a^{-i}y^j|$ equals for all large
$i$ and $j$, where $|\cdot|$ is the length of reduced words, and let
$c_y(a) = e(a,y) - e(a,y^{-1})$, the coordinate of $a$ along the axis of $y$. Let
$\ell(y) = |y^2| - |y|$.

Let $w$ be an element of the free group $F$ on a finite set $X$ such that $\ell(w) = |w|$, and such
that for every injective endomorphism $\varphi$ of $F$ there is $u \in F$ with
$\sum_{x \in X} |u\varphi(x)u^{-1}| \le \ell(\varphi(w))$. If $\varphi$ is an injective endomorphism
of $F$, and $a$ and $b$ are elements of $F$ which do not commute with $w$, then

$$\left|\frac{c_{\varphi(w)}(\varphi(a)) - c_{\varphi(w)}(\varphi(b))}{2\,\ell(\varphi(w))} -
\frac{c_w(a) - c_w(b)}{2\,|w|}\right| \le 2(|w| + 2).$$ -/
public theorem abs_axisCoord_map_sub_le {w : FreeGroup α} (hfill : IsFilling w)
    (hw : cyclicLength w = norm w) {φ : FreeGroup α →* FreeGroup α} (hφ : Function.Injective φ)
    {a b : FreeGroup α} (ha : ¬ Commute a w) (hb : ¬ Commute b w) :
    |((axisCoord (φ w) (φ a) : ℝ) - axisCoord (φ w) (φ b)) / (2 * cyclicLength (φ w)) -
      ((axisCoord w a : ℝ) - axisCoord w b) / (2 * norm w)| ≤ 2 * (norm w + 2) := by
  obtain ⟨u, hu⟩ := hfill φ hφ
  set ψ := (MulAut.conj u).toMonoidHom.comp φ with hψ
  have hψinj : Function.Injective ψ := (MulAut.conj u).injective.comp hφ
  have hψa : ∀ x, ψ x = u * φ x * u⁻¹ := fun x => rfl
  have hcyc : cyclicLength (ψ w) = cyclicLength (φ w) := by rw [hψa, cyclicLength_conj]
  have hw1 : w ≠ 1 := by rintro rfl; exact ha (Commute.one_right a)
  have hφw : φ w ≠ 1 := fun h => hw1 (hφ (h.trans (_root_.map_one φ).symm))
  have hmap : ∀ {x}, ¬ Commute x w → ¬ Commute (φ x) (φ w) := by
    intro x hx h
    apply hx
    have : φ (x * w) = φ (w * x) := by
      rw [_root_.map_mul, _root_.map_mul]
      exact h.eq
    exact hφ this
  have h1 := axisCoord_map hψinj hw (by rwa [hcyc]) ha
  have h2 := axisCoord_map hψinj hw (by rwa [hcyc]) hb
  have h3 : axisCoord (ψ w) (ψ a) - axisCoord (ψ w) (ψ b) =
      axisCoord (φ w) (φ a) - axisCoord (φ w) (φ b) :=
    axisCoord_conj_sub (hmap ha) (hmap hb) u
  rw [hcyc] at h1 h2
  have hL : (0 : ℝ) < norm w := by
    have := one_le_cyclicLength hw1
    rw [hw] at this
    exact_mod_cast this
  have hc : (0 : ℝ) < cyclicLength (φ w) := by
    have := one_le_cyclicLength hφw
    exact_mod_cast this
  have h1' : |(axisCoord (ψ w) (ψ a) : ℝ) * norm w - axisCoord w a * cyclicLength (φ w)| ≤
      2 * (norm w + 2) * norm w * cyclicLength (φ w) := by exact_mod_cast h1
  have h2' : |(axisCoord (ψ w) (ψ b) : ℝ) * norm w - axisCoord w b * cyclicLength (φ w)| ≤
      2 * (norm w + 2) * norm w * cyclicLength (φ w) := by exact_mod_cast h2
  have h3' : (axisCoord (ψ w) (ψ a) : ℝ) - axisCoord (ψ w) (ψ b) =
      axisCoord (φ w) (φ a) - axisCoord (φ w) (φ b) := by
    exact_mod_cast h3
  rw [← h3']
  have e : ((axisCoord (ψ w) (ψ a) : ℝ) - axisCoord (ψ w) (ψ b)) / (2 * cyclicLength (φ w)) -
      ((axisCoord w a : ℝ) - axisCoord w b) / (2 * norm w) =
      (((axisCoord (ψ w) (ψ a) : ℝ) * norm w - axisCoord w a * cyclicLength (φ w)) -
        ((axisCoord (ψ w) (ψ b) : ℝ) * norm w - axisCoord w b * cyclicLength (φ w))) /
          (2 * cyclicLength (φ w) * norm w) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * cyclicLength (φ w) * norm w),
    div_le_iff₀ (by positivity)]
  have q1 := abs_le.1 h1'
  have q2 := abs_le.1 h2'
  rw [abs_le]
  constructor <;> linarith

/-! ### Filling elements -/

omit [DecidableEq α] in
/-- If no conjugation shortens the total length of a tuple, then each entry is at most as long as
the cyclic length of the entry itself or of its product with some other entry. -/
private theorem exists_long {a : α → FreeGroup β}
    (hmin : ∀ s : FreeGroup β, ∑ j, norm (a j) ≤ ∑ j, norm (s⁻¹ * a j * s)) (i : α) :
    (norm (a i) : ℤ) ≤ cyclicLength (a i) ∨ ∃ j, (norm (a i) : ℤ) ≤ cyclicLength (a i * a j) := by
  by_cases hcyc : cyclicLength (a i) = norm (a i)
  · exact Or.inl hcyc.ge
  right
  have hle := cyclicLength_le_norm (a i)
  have h1 : a i ≠ 1 := by
    intro h
    apply hcyc
    rw [h]
    simp [cyclicLength]
  have hc := one_le_cyclicLength h1
  have e1 := doubledGromov_pow_inv (a i) (i := 1) (j := 1) le_rfl le_rfl
  rw [pow_one, pow_one] at e1
  have e2 := doubledGromov_even (a i) (a i)⁻¹
  -- the first letter of `a i`, which is also the first letter of its inverse
  obtain ⟨s, hs, hsa⟩ := exists_prefix (a i) (t := 1) (by omega) (by omega)
  have hsa' : doubledGromov s (a i)⁻¹ = 2 := by
    have := doubledGromov_ultra s (a i) (a i)⁻¹
    have := doubledGromov_le_left s (a i)⁻¹
    omega
  -- conjugating by `s` shortens `a i`
  have hshort : norm (s⁻¹ * a i * s) < norm (a i) := by
    have f1 := norm_inv_mul_eq s (a i)
    have f2 := norm_inv_mul_eq ((a i)⁻¹ * s) s
    have f3 : doubledGromov (a i)⁻¹ ((a i)⁻¹ * s) = norm (a i) + norm (s⁻¹ * a i) - norm s := by
      rw [doubledGromov, norm_inv_eq, show ((a i)⁻¹)⁻¹ * ((a i)⁻¹ * s) = s by group,
        ← norm_inv_eq (x := (a i)⁻¹ * s)]
      congr 4
      group
    have f4 := doubledGromov_ultra ((a i)⁻¹ * s) (a i)⁻¹ s
    have f5 := doubledGromov_comm (a i)⁻¹ ((a i)⁻¹ * s)
    have f6 := doubledGromov_comm s (a i)⁻¹
    have f7 : norm ((a i)⁻¹ * s) = norm (s⁻¹ * a i) := by
      rw [← norm_inv_eq]
      congr 1
      group
    rw [show ((a i)⁻¹ * s)⁻¹ * s = s⁻¹ * a i * s by group] at f2
    omega
  -- so it lengthens some other entry
  obtain ⟨j, hj⟩ : ∃ j, norm (a j) < norm (s⁻¹ * a j * s) := by
    by_contra! hcon
    exact absurd (hmin s) (not_le.2 (Finset.sum_lt_sum (fun j _ => hcon j)
      ⟨i, Finset.mem_univ i, hshort⟩))
  have g1 : doubledGromov s (a j) = 0 := by
    have f1 := norm_inv_mul_eq s (a j)
    have f2 := norm_mul_le (s⁻¹ * a j) s
    have f3 := doubledGromov_even s (a j)
    have f4 := doubledGromov_nonneg s (a j)
    omega
  have g2 : doubledGromov s (a j)⁻¹ = 0 := by
    have f1 := norm_inv_mul_eq (a j)⁻¹ s
    have f2 := norm_mul_le s⁻¹ (a j * s)
    have f3 := doubledGromov_even s (a j)⁻¹
    have f4 := doubledGromov_nonneg s (a j)⁻¹
    have f5 := doubledGromov_comm s (a j)⁻¹
    rw [inv_inv, norm_inv_eq] at f1
    rw [norm_inv_eq, ← mul_assoc] at f2
    omega
  -- the product `a i * a j` is cyclically reduced as written
  have k1 : doubledGromov (a i)⁻¹ (a j) = 0 := by
    have f1 := doubledGromov_ultra s (a i)⁻¹ (a j)
    have f2 := doubledGromov_nonneg (a i)⁻¹ (a j)
    omega
  have k2 : doubledGromov (a j)⁻¹ (a i) = 0 := by
    have f1 := doubledGromov_ultra s (a i) (a j)⁻¹
    have f2 := doubledGromov_nonneg (a j)⁻¹ (a i)
    have f3 := doubledGromov_comm (a i) (a j)⁻¹
    omega
  have l1 : (norm (a i * a j) : ℤ) = norm (a i) + norm (a j) := by
    have := norm_inv_mul_eq (a i)⁻¹ (a j)
    rw [inv_inv, norm_inv_eq] at this
    omega
  have hj1 : a j ≠ 1 := by
    intro h
    rw [h] at hj
    simp at hj
  have hj2 : 1 ≤ norm (a j) := by
    have := one_le_cyclicLength hj1
    have := cyclicLength_le_norm (a j)
    omega
  have k3 : doubledGromov (a i * a j) (a i) = 2 * norm (a i) := by
    rw [doubledGromov_comm, doubledGromov, inv_mul_cancel_left, l1]
    ring
  have k4 : doubledGromov (a j)⁻¹ (a i * a j)⁻¹ = 2 * norm (a j) := by
    rw [doubledGromov, norm_inv_eq, norm_inv_eq,
      show ((a j)⁻¹)⁻¹ * (a i * a j)⁻¹ = (a i)⁻¹ by group, norm_inv_eq, l1]
    ring
  have k5 : doubledGromov (a i * a j)⁻¹ (a i * a j) = 0 := by
    have f1 := doubledGromov_ultra (a j)⁻¹ (a i * a j)⁻¹ (a i)
    have f2 := doubledGromov_ultra (a i * a j)⁻¹ (a i * a j) (a i)
    have f3 := doubledGromov_nonneg (a i * a j)⁻¹ (a i * a j)
    omega
  refine ⟨j, ?_⟩
  have l2 := norm_inv_mul_eq (a i * a j)⁻¹ (a i * a j)
  rw [inv_inv, ← pow_two, norm_inv_eq, k5] at l2
  simp only [cyclicLength]
  omega

/-- **Positive elements of a free group.** The submonoid of the free group on a set $X$ generated by
the elements of $X$. -/
@[expose]
public def positiveWords (α : Type*) : Submonoid (FreeGroup α) :=
  Submonoid.closure (Set.range of)

omit [Fintype α] [DecidableEq α] in
public theorem of_mem_positiveWords (i : α) : of i ∈ positiveWords α :=
  Submonoid.subset_closure ⟨i, rfl⟩

omit [Fintype α] [DecidableEq α] in
private theorem exists_word_of_mem_positiveWords {x : FreeGroup α} (hx : x ∈ positiveWords α) :
    ∃ L : List α, x = mk (L.map fun i => (i, true)) := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨[i], rfl⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨L, rfl⟩ := hx
    obtain ⟨M, rfl⟩ := hy
    exact ⟨L ++ M, by simp⟩

omit [Fintype α] [DecidableEq α] in
private theorem isReduced_positive (L : List α) : IsReduced (L.map fun i => (i, true)) := by
  induction L with
  | nil => exact IsReduced.nil
  | cons i L ih =>
    cases L with
    | nil => exact IsReduced.singleton
    | cons j L => exact List.isChain_cons_cons.2 ⟨fun _ => rfl, ih⟩

omit [Fintype α] in
public theorem norm_mul_of_mem_positiveWords {x y : FreeGroup α} (hx : x ∈ positiveWords α)
    (hy : y ∈ positiveWords α) : norm (x * y) = norm x + norm y := by
  obtain ⟨L, rfl⟩ := exists_word_of_mem_positiveWords hx
  obtain ⟨M, rfl⟩ := exists_word_of_mem_positiveWords hy
  rw [mul_mk, ← List.map_append]
  simp only [norm, toWord_mk, (isReduced_positive _).reduce_eq]
  simp

omit [Fintype α] in
public theorem cyclicLength_of_mem_positiveWords {x : FreeGroup α} (hx : x ∈ positiveWords α) :
    cyclicLength x = norm x := by
  rw [cyclicLength, pow_two, norm_mul_of_mem_positiveWords hx hx]
  push_cast
  ring

omit [DecidableEq α] in
/-- A long power inside a positive element forces the cyclic length of its image to be large. -/
private theorem le_cyclicLength_map {φ : FreeGroup α →* FreeGroup β} (hφ : Function.Injective φ)
    {u z v : FreeGroup α} (hu : u ∈ positiveWords α) (hz : z ∈ positiveWords α)
    (hv : v ∈ positiveWords α) (K : ℕ) :
    (K : ℤ) * cyclicLength (φ z) - 6 * imageLength φ ≤ cyclicLength (φ (u * z ^ K * v)) := by
  classical
  set w := u * z ^ K * v with hw
  have hzK : z ^ K ∈ positiveWords α := pow_mem hz K
  have hwp : w ∈ positiveWords α := mul_mem (mul_mem hu hzK) hv
  have bc : ∀ {x y : FreeGroup α}, x ∈ positiveWords α → y ∈ positiveWords α →
      (norm (φ x) : ℤ) + norm (φ y) ≤ norm (φ (x * y)) + 2 * imageLength φ := by
    intro x y hx hy
    exact_mod_cast norm_add_norm_le_of_injective φ hφ (norm_mul_of_mem_positiveWords hx hy)
  have key : ∀ m : ℕ, (m : ℤ) * (norm (φ (z ^ K)) - 6 * imageLength φ) ≤ norm (φ (w ^ m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hwm : w ^ m ∈ positiveWords α := pow_mem hwp m
      have b1 := bc hu (mul_mem hzK (mul_mem hv hwm))
      have b2 := bc hzK (mul_mem hv hwm)
      have b3 := bc hv hwm
      rw [show u * (z ^ K * (v * w ^ m)) = w ^ (m + 1) by rw [pow_succ', hw]; group] at b1
      push_cast
      have : ((m : ℤ) + 1) * (norm (φ (z ^ K)) - 6 * imageLength φ) =
        m * (norm (φ (z ^ K)) - 6 * imageLength φ) +
          (norm (φ (z ^ K)) - 6 * imageLength φ) := by ring
      omega
  have h1 : (norm (φ (z ^ K)) : ℤ) - 6 * imageLength φ ≤ cyclicLength (φ w) := by
    by_contra! hcon
    have h2 := key (norm (φ w) + 1)
    rw [_root_.map_pow φ w, norm_pow_succ] at h2
    have h3 := cyclicLength_nonneg (φ w)
    have h4 : ((norm (φ w) + 1 : ℕ) : ℤ) * (cyclicLength (φ w) + 1) ≤
        ((norm (φ w) + 1 : ℕ) : ℤ) * (norm (φ (z ^ K)) - 6 * imageLength φ) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    push_cast at h2 h4
    nlinarith
  refine le_trans ?_ h1
  cases K with
  | zero => simp
  | succ K =>
    have h2 := norm_pow_succ (φ z) K
    have h3 := cyclicLength_le_norm (φ z)
    rw [_root_.map_pow, h2]
    push_cast
    linarith

/-- A positive element which contains high powers of all products of at most two free generators
is filling. -/
private theorem isFilling_of_powers {w : FreeGroup α} {K : ℕ} (hK : 7 * Fintype.card α ≤ K)
    (h1 : ∀ i, ∃ u ∈ positiveWords α, ∃ v ∈ positiveWords α, w = u * of i ^ K * v)
    (h2 : ∀ i j, ∃ u ∈ positiveWords α, ∃ v ∈ positiveWords α, w = u * (of i * of j) ^ K * v) :
    IsFilling w := by
  intro φ hφ
  obtain ⟨u, hu⟩ : ∃ u : FreeGroup α, ∀ u' : FreeGroup α,
      imageLength ((MulAut.conj u).toMonoidHom.comp φ) ≤
        imageLength ((MulAut.conj u').toMonoidHom.comp φ) := by
    have hne : (Set.range fun u : FreeGroup α =>
      imageLength ((MulAut.conj u).toMonoidHom.comp φ)).Nonempty := ⟨_, 1, rfl⟩
    obtain ⟨u, hu⟩ := Nat.sInf_mem hne
    exact ⟨u, fun u' => by
      change imageLength ((MulAut.conj u).toMonoidHom.comp φ) = _ at hu
      rw [hu]
      exact Nat.sInf_le ⟨u', rfl⟩⟩
  refine ⟨u, ?_⟩
  set ψ := (MulAut.conj u).toMonoidHom.comp φ with hψ
  have hψinj : Function.Injective ψ := (MulAut.conj u).injective.comp hφ
  have hψa : ∀ x, ψ x = u * φ x * u⁻¹ := fun x => rfl
  have hcyc : cyclicLength (φ w) = cyclicLength (ψ w) := by rw [hψa, cyclicLength_conj]
  rw [hcyc]
  have hmin : ∀ s : FreeGroup α, ∑ j, norm (ψ (of j)) ≤ ∑ j, norm (s⁻¹ * ψ (of j) * s) := by
    intro s
    refine (hu (s⁻¹ * u)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      MulAut.conj_apply, hψa]
    group
  rcases isEmpty_or_nonempty α with hα | hα
  · have : imageLength ψ = 0 := by simp [imageLength]
    rw [this]
    exact cyclicLength_nonneg _
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => norm (ψ (of i)))
    Finset.univ_nonempty
  have hsize : (imageLength ψ : ℤ) ≤ Fintype.card α * norm (ψ (of i)) := by
    have : imageLength ψ ≤ Fintype.card α * norm (ψ (of i)) := by
      refine (Finset.sum_le_card_nsmul _ _ _ hi).trans (le_of_eq ?_)
      simp
    exact_mod_cast this
  -- a short positive element with long image
  obtain ⟨z, hz, hzi, u', hu', v', hv', hw⟩ : ∃ z ∈ positiveWords α,
      (norm (ψ (of i)) : ℤ) ≤ cyclicLength (ψ z) ∧
        ∃ u' ∈ positiveWords α, ∃ v' ∈ positiveWords α, w = u' * z ^ K * v' := by
    rcases exists_long hmin i with h | ⟨j, h⟩
    · exact ⟨of i, of_mem_positiveWords i, h, h1 i⟩
    · rw [← _root_.map_mul] at h
      exact ⟨of i * of j, mul_mem (of_mem_positiveWords i) (of_mem_positiveWords j), h, h2 i j⟩
  have h3 := le_cyclicLength_map hψinj hu' hz hv' K
  rw [← hw] at h3
  have hK' : (7 * Fintype.card α : ℤ) ≤ K := by exact_mod_cast hK
  have h4 := mul_le_mul_of_nonneg_right hK' (cyclicLength_nonneg (ψ z))
  have h5 : (Fintype.card α : ℤ) * norm (ψ (of i)) ≤ Fintype.card α * cyclicLength (ψ z) :=
    mul_le_mul_of_nonneg_left hzi (by positivity)
  linarith

/-- The products of at most two free generators. -/
private noncomputable def shortWords (α : Type*) [Fintype α] : List (FreeGroup α) :=
  (Finset.univ : Finset α).toList.map of ++
    (Finset.univ : Finset (α × α)).toList.map fun p => of p.1 * of p.2

/-- **A word containing high powers.** For an element $w_0$ of the free group on a finite set $X$
and a natural number $K$, the product of $w_0$, followed by the powers $x^K$ for $x \in X$ and the
powers $(xy)^K$ for $x, y \in X$, taken in a fixed order. -/
public noncomputable def fillingWord (w₀ : FreeGroup α) (K : ℕ) : FreeGroup α :=
  w₀ * ((shortWords α).map (· ^ K)).prod

omit [DecidableEq α] in
private theorem shortWords_positive {x : FreeGroup α} (hx : x ∈ shortWords α) :
    x ∈ positiveWords α := by
  simp only [shortWords, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨i, -, rfl⟩ | ⟨p, -, rfl⟩
  · exact of_mem_positiveWords i
  · exact mul_mem (of_mem_positiveWords _) (of_mem_positiveWords _)

omit [DecidableEq α] in
public theorem fillingWord_mem_positiveWords {w₀ : FreeGroup α} (hw₀ : w₀ ∈ positiveWords α)
    (K : ℕ) : fillingWord w₀ K ∈ positiveWords α := by
  refine mul_mem hw₀ (list_prod_mem fun x hx => ?_)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact pow_mem (shortWords_positive hy) K

omit [DecidableEq α] in
private theorem exists_split {w₀ z : FreeGroup α} (hw₀ : w₀ ∈ positiveWords α) (K : ℕ)
    (hz : z ∈ shortWords α) :
    ∃ u ∈ positiveWords α, ∃ v ∈ positiveWords α, fillingWord w₀ K = u * z ^ K * v := by
  obtain ⟨L, M, hLM⟩ := List.append_of_mem hz
  have hprod : ∀ N : List (FreeGroup α), (∀ x ∈ N, x ∈ shortWords α) →
      (N.map (· ^ K)).prod ∈ positiveWords α := by
    intro N hN
    refine list_prod_mem fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact pow_mem (shortWords_positive (hN y hy)) K
  refine ⟨w₀ * (L.map (· ^ K)).prod, mul_mem hw₀ (hprod L fun x hx => by rw [hLM]; simp [hx]),
    (M.map (· ^ K)).prod, hprod M fun x hx => by rw [hLM]; simp [hx], ?_⟩
  rw [fillingWord, hLM]
  simp [mul_assoc]

/-- **Positive words containing high powers are filling.** Let $F$ be the free group on a set $X$
with $n$ elements, let $w_0$ be a product of elements of $X$ and let $K \ge 7n$. Let $w$ be the
product of $w_0$, followed by the powers $x^K$ for $x \in X$ and the powers $(xy)^K$ for
$x, y \in X$, taken in a fixed order. Then $w$ is filling: for every injective endomorphism
$\varphi$ of $F$ there is $u \in F$ with
$\sum_{x \in X} |u\varphi(x)u^{-1}| \le |\varphi(w)^2| - |\varphi(w)|$, where $|\cdot|$ is the
length of reduced words. -/
public theorem isFilling_fillingWord {w₀ : FreeGroup α} (hw₀ : w₀ ∈ positiveWords α) {K : ℕ}
    (hK : 7 * Fintype.card α ≤ K) : IsFilling (fillingWord w₀ K) := by
  refine isFilling_of_powers hK (fun i => exists_split hw₀ K ?_) fun i j => exists_split hw₀ K ?_
  · simp [shortWords]
  · simp [shortWords]

omit [DecidableEq α] in
public theorem map_fillingWord {G : Type*} [Group G] (f : FreeGroup α →* G) (w₀ : FreeGroup α)
    {K : ℕ} (hK : ∀ g : G, g ^ K = 1) : f (fillingWord w₀ K) = f w₀ := by
  rw [fillingWord, _root_.map_mul, _root_.map_list_prod, List.map_map]
  have : ((shortWords α).map (f ∘ (· ^ K))).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    simp [hK]
  rw [this, mul_one]

end FreeGroup
