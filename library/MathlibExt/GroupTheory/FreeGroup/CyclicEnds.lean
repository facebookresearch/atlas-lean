/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Int
import MathlibExt.GroupTheory.FreeGroupHyperbolic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Gromov products and ends of cyclic subgroups of a free group

Lengths are those of reduced words, `FreeGroup.norm`, so that distances are those of the Cayley tree
of the free generators.

* `FreeGroup.doubledGromov`: twice the Gromov product at the identity. It is an even integer and it
  satisfies the ultrametric inequality.
* `FreeGroup.cyclicLength`: the growth rate of the lengths of the powers of an element. It is a
  conjugacy invariant.
* `FreeGroup.endProduct`: the doubled Gromov product of high powers of two elements which do not
  commute.
* `FreeGroup.axisCoord`: twice the position, along the axis of an element, of the point at which the
  powers of another element leave this axis.

The main results compare the axes of elements which do not commute:
`FreeGroup.abs_axisCoord_sub_axisCoord_inv_le` bounds the projection of one axis to another,
`FreeGroup.axisCoord_eq_or_eq` is the Behrstock inequality, and `FreeGroup.norm_le_of_far` bounds
the length of an element on whose axis two other axes have distant projections.
-/

namespace FreeGroup

open MathlibExt.GroupTheory

variable {α : Type*} [DecidableEq α]

/-- **Doubled Gromov product in a free group.** For elements $x$ and $y$ of a free group, the
integer $|x| + |y| - |x^{-1}y|$, where $|\cdot|$ is the length of reduced words. It is twice the
Gromov product of $x$ and $y$ at the identity for the word metric of the free generators. -/
@[expose]
public def doubledGromov (x y : FreeGroup α) : ℤ := (norm x : ℤ) + norm y - norm (x⁻¹ * y)

/-- **Cyclic length in a free group.** For an element $u$ of a free group, the integer
$|u^2| - |u|$, where $|\cdot|$ is the length of reduced words. -/
@[expose]
public def cyclicLength (u : FreeGroup α) : ℤ := (norm (u ^ 2) : ℤ) - norm u

public theorem doubledGromov_comm (x y : FreeGroup α) : doubledGromov x y = doubledGromov y x := by
  have : norm (x⁻¹ * y) = norm (y⁻¹ * x) := by rw [← norm_inv_eq]; simp
  simp only [doubledGromov, this]
  ring

public theorem doubledGromov_ultra (x y z : FreeGroup α) :
    min (doubledGromov x y) (doubledGromov y z) ≤ doubledGromov x z := by
  let S : Group.Generators (FreeGroup α) α := ⟨of, closure_range_of α⟩
  have hS (w : List (α × Bool)) : S.wordProd w = mk w := lift_of_apply _
  have hlen (x : FreeGroup α) : S.wordLength x = norm x :=
    eq_of_forall_ge_iff fun n => (S.wordLength_le_iff x).trans
      ⟨fun ⟨w, hw, h⟩ => by rw [← h, hS]; exact norm_mk_le.trans hw,
        fun h => ⟨x.toWord, h, by rw [hS, mk_toWord]⟩⟩
  let _ := S.normedGroup
  have hdist (x y : FreeGroup α) : dist x y = (norm (x⁻¹ * y) : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    exact congrArg Nat.cast (hlen _)
  have hprod (x y : FreeGroup α) :
      2 * Metric.gromovProduct 1 x y = (doubledGromov x y : ℝ) := by
    rw [Metric.gromovProduct_eq, hdist, hdist, hdist, doubledGromov]
    push_cast
    simp
    ring
  have h := (HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero α).2 1 x y z
  have h' : min (doubledGromov x y : ℝ) (doubledGromov y z) ≤ doubledGromov x z := by
    rw [← hprod, ← hprod, ← hprod]
    rcases min_choice (Metric.gromovProduct 1 x y) (Metric.gromovProduct 1 y z) with hm | hm <;>
      rw [hm] at h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  exact_mod_cast h'

public theorem doubledGromov_nonneg (x y : FreeGroup α) : 0 ≤ doubledGromov x y := by
  have h := norm_mul_le x⁻¹ y
  rw [norm_inv_eq] at h
  simp only [doubledGromov]
  omega

public theorem doubledGromov_even (x y : FreeGroup α) : 2 ∣ doubledGromov x y := by
  -- the parity of the length is a homomorphism
  let p : FreeGroup α →* Multiplicative (ZMod 2) := lift fun _ => Multiplicative.ofAdd 1
  have hp : ∀ x, Multiplicative.toAdd (p x) = (norm x : ZMod 2) := by
    have key : ∀ L : List (α × Bool), Multiplicative.toAdd (p (mk L)) = (L.length : ZMod 2) := by
      intro L
      induction L with
      | nil => simp [← one_eq_mk]
      | cons a L ih =>
        have ha : Multiplicative.toAdd (p (mk [a])) = 1 := by
          obtain ⟨i, b⟩ := a
          cases b <;> simp [p]
        rw [← List.singleton_append, ← mul_mk, _root_.map_mul, toAdd_mul, ih, ha]
        push_cast [List.length_append, List.length_singleton]
        ring
    intro x
    have := key x.toWord
    rwa [mk_toWord] at this
  have h2 : ∀ a b : ZMod 2, a + b - (-a + b) = 0 := by decide
  have h : ((doubledGromov x y : ℤ) : ZMod 2) = 0 := by
    rw [doubledGromov]
    push_cast
    rw [← hp, ← hp, ← hp, _root_.map_mul, _root_.map_inv, toAdd_mul, toAdd_inv]
    exact h2 _ _
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h

public theorem doubledGromov_le_left (x y : FreeGroup α) : doubledGromov x y ≤ 2 * norm x := by
  have h := norm_mul_le x (x⁻¹ * y)
  rw [mul_inv_cancel_left] at h
  simp only [doubledGromov]
  omega

public theorem doubledGromov_le_right (x y : FreeGroup α) : doubledGromov x y ≤ 2 * norm y := by
  rw [doubledGromov_comm]
  exact doubledGromov_le_left y x

public theorem doubledGromov_self (x : FreeGroup α) : doubledGromov x x = 2 * norm x := by
  simp [doubledGromov, two_mul]

public theorem norm_inv_mul_eq (x y : FreeGroup α) :
    (norm (x⁻¹ * y) : ℤ) = norm x + norm y - doubledGromov x y := by
  simp only [doubledGromov]
  ring

private theorem eq_of_le_doubledGromov {a b : FreeGroup α} (h : norm a = norm b)
    (h' : 2 * (norm a : ℤ) ≤ doubledGromov a b) : a = b := by
  have h1 : norm (a⁻¹ * b) = 0 := by
    simp only [doubledGromov] at h'
    omega
  exact (inv_mul_eq_one.1 (norm_eq_zero.1 h1))

-- Every element has a prefix of each smaller length.
public theorem exists_prefix (x : FreeGroup α) {t : ℤ} (h0 : 0 ≤ t) (ht : t ≤ norm x) :
    ∃ z : FreeGroup α, (norm z : ℤ) = t ∧ doubledGromov z x = 2 * t := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hn : n ≤ x.toWord.length := by
    simp only [norm] at ht
    exact_mod_cast ht
  have hred : IsReduced (x.toWord.take n) :=
    isReduced_toWord.infix (List.take_prefix n x.toWord).isInfix
  have hred' : IsReduced (x.toWord.drop n) :=
    isReduced_toWord.infix (List.drop_suffix n x.toWord).isInfix
  have h1 : norm (mk (x.toWord.take n)) = n := by
    rw [norm, toWord_mk, hred.reduce_eq, List.length_take]
    omega
  have h2 : (mk (x.toWord.take n))⁻¹ * x = mk (x.toWord.drop n) := by
    rw [inv_mul_eq_iff_eq_mul, mul_mk, List.take_append_drop, mk_toWord]
  refine ⟨mk (x.toWord.take n), by exact_mod_cast h1, ?_⟩
  rw [doubledGromov, h2, h1]
  have h3 : norm (mk (x.toWord.drop n)) = x.toWord.length - n := by
    rw [norm, toWord_mk, hred'.reduce_eq, List.length_drop]
  rw [h3]
  simp only [norm]
  omega

/-! ### Powers -/

private theorem norm_pow_eq (u : FreeGroup α) : ∃ c r : ℕ, ∀ k : ℕ,
    norm (u ^ (k + 1)) = 2 * c + (k + 1) * r ∧ (r = 0 → u = 1) := by
  refine ⟨(reduceCyclically.conjugator u.toWord).length, (reduceCyclically u.toWord).length,
    fun k => ⟨?_, fun h => ?_⟩⟩
  · rw [norm, toWord_pow, reduceCyclically.reduce_flatten_replicate_succ isReduced_toWord]
    simp [invRev_length]
    ring
  · have h1 := reduceCyclically.conj_conjugator_reduceCyclically u.toWord
    rw [List.length_eq_zero_iff.1 h, List.append_nil] at h1
    rw [← mk_toWord (x := u), ← h1, ← mul_mk, ← inv_mk, mul_inv_cancel]

/-- **Lengths of powers in a free group.** Let $|\cdot|$ be the length of reduced words in a free
group and let $\ell(u) = |u^2| - |u|$. For every element $u$ and every natural number $k$,
$|u^{k+1}| = |u| + k\,\ell(u)$. -/
public theorem norm_pow_succ (u : FreeGroup α) (k : ℕ) :
    (norm (u ^ (k + 1)) : ℤ) = norm u + k * cyclicLength u := by
  obtain ⟨c, r, h⟩ := norm_pow_eq u
  have h0 := (h 0).1
  have h1 := (h 1).1
  rw [zero_add, pow_one] at h0
  rw [cyclicLength, (h k).1, h0, show u ^ 2 = u ^ (1 + 1) from rfl, h1]
  push_cast
  ring

public theorem one_le_cyclicLength {u : FreeGroup α} (hu : u ≠ 1) : 1 ≤ cyclicLength u := by
  obtain ⟨c, r, h⟩ := norm_pow_eq u
  have h0 := (h 0).1
  have h1 := (h 1).1
  rw [zero_add, pow_one] at h0
  rw [cyclicLength, h0, show u ^ 2 = u ^ (1 + 1) from rfl, h1]
  have : r ≠ 0 := fun hr => hu ((h 0).2 hr)
  omega

public theorem cyclicLength_nonneg (u : FreeGroup α) : 0 ≤ cyclicLength u := by
  by_cases hu : u = 1
  · simp [cyclicLength, hu]
  · exact zero_le_one.trans (one_le_cyclicLength hu)

public theorem cyclicLength_le_norm (u : FreeGroup α) : cyclicLength u ≤ norm u := by
  have := norm_mul_le u u
  rw [← pow_two] at this
  simp only [cyclicLength]
  omega

public theorem cyclicLength_inv (u : FreeGroup α) : cyclicLength u⁻¹ = cyclicLength u := by
  simp only [cyclicLength, inv_pow, norm_inv_eq]

/-- **Conjugacy invariance of the cyclic length.** Let $|\cdot|$ be the length of reduced words in a
free group and let $\ell(u) = |u^2| - |u|$. Then $\ell(gug^{-1}) = \ell(u)$ for all elements $g$ and
$u$. -/
public theorem cyclicLength_conj (g u : FreeGroup α) :
    cyclicLength (g * u * g⁻¹) = cyclicLength u := by
  have key : ∀ k : ℕ, |((norm (g * u * g⁻¹) : ℤ) + k * cyclicLength (g * u * g⁻¹)) -
      (norm u + k * cyclicLength u)| ≤ 2 * norm g := by
    intro k
    rw [← norm_pow_succ, ← norm_pow_succ, conj_pow]
    have h1 := norm_mul_le (g * u ^ (k + 1)) g⁻¹
    have h2 := norm_mul_le g (u ^ (k + 1))
    have h3 := norm_mul_le (g⁻¹ * (g * u ^ (k + 1) * g⁻¹)) g
    have h4 := norm_mul_le g⁻¹ (g * u ^ (k + 1) * g⁻¹)
    rw [show g⁻¹ * (g * u ^ (k + 1) * g⁻¹) * g = u ^ (k + 1) by group] at h3
    rw [norm_inv_eq] at h1 h4
    rw [abs_le]
    omega
  by_contra hne
  set d : ℤ := cyclicLength (g * u * g⁻¹) - cyclicLength u with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 hne
  set C : ℤ := (norm (g * u * g⁻¹) : ℤ) - norm u with hC
  have h1 : ∀ k : ℕ, |C + k * d| ≤ 2 * norm g := by
    intro k
    have := key k
    rwa [show ((norm (g * u * g⁻¹) : ℤ) + k * cyclicLength (g * u * g⁻¹)) -
      (norm u + k * cyclicLength u) =
      C + k * d by rw [hC, hd]; ring] at this
  have h2 := h1 (|C| + 2 * norm g + 1).toNat
  have h3 : (((|C| + 2 * norm g + 1).toNat : ℕ) : ℤ) = |C| + 2 * norm g + 1 :=
    Int.toNat_of_nonneg (by positivity)
  rw [h3] at h2
  have h4 : |C| + 2 * norm g + 1 ≤ |(|C| + 2 * norm g + 1) * d| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ |C| + 2 * norm g + 1)]
    have : 1 ≤ |d| := Int.one_le_abs hd0
    nlinarith [abs_nonneg C]
  have h5 := abs_sub_abs_le_abs_sub ((|C| + 2 * norm g + 1) * d) (-C)
  rw [abs_neg, sub_neg_eq_add, add_comm _ C] at h5
  linarith

private theorem doubledGromov_pow_succ (u : FreeGroup α) (i : ℕ) :
    doubledGromov (u ^ (i + 1)) (u ^ (i + 1 + 1)) =
      2 * norm (u ^ (i + 1)) - norm u + cyclicLength u := by
  have h1 : (u ^ (i + 1))⁻¹ * u ^ (i + 1 + 1) = u := by group
  have h2 := norm_pow_succ u (i + 1)
  have h3 := norm_pow_succ u i
  rw [doubledGromov, h1, h2, h3]
  push_cast
  ring

public theorem le_doubledGromov_pow {u : FreeGroup α} (hu : u ≠ 1) {N i j : ℕ} (hN : 1 ≤ N)
    (hi : N ≤ i) (hj : N ≤ j) : (N : ℤ) ≤ doubledGromov (u ^ i) (u ^ j) := by
  wlog hij : i ≤ j generalizing i j
  · rw [doubledGromov_comm]
    exact this hj hi (by omega)
  have hc := one_le_cyclicLength hu
  have hle := cyclicLength_le_norm u
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have h1 := norm_pow_succ u a
  have h4 : (a : ℤ) ≤ a * cyclicLength u := by nlinarith
  rcases hij.eq_or_lt with rfl | hlt
  · rw [doubledGromov_self, h1]
    omega
  · obtain ⟨b, rfl⟩ : ∃ b, j = a + 1 + (b + 1) := ⟨j - a - 2, by omega⟩
    have h2 := norm_pow_succ u (a + 1 + b)
    have h3 := norm_pow_succ u b
    rw [doubledGromov, show (u ^ (a + 1))⁻¹ * u ^ (a + 1 + (b + 1)) = u ^ (b + 1) by
      rw [pow_add]; group, show a + 1 + (b + 1) = a + 1 + b + 1 from rfl, h1, h2, h3]
    push_cast
    nlinarith

public theorem doubledGromov_pow_inv (u : FreeGroup α) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    doubledGromov (u ^ i) (u⁻¹ ^ j) = norm u - cyclicLength u := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  have h1 := norm_pow_succ u a
  have h2 := norm_pow_succ u b
  have h3 := norm_pow_succ u (a + b + 1)
  have h4 : norm ((u ^ (a + 1))⁻¹ * u⁻¹ ^ (b + 1)) = norm (u ^ (a + b + 1 + 1)) := by
    rw [← norm_inv_eq, show ((u ^ (a + 1))⁻¹ * u⁻¹ ^ (b + 1))⁻¹ = u ^ (a + b + 1 + 1) by
      rw [mul_inv_rev, inv_pow, inv_inv, inv_inv, ← pow_add]
      congr 1
      omega]
  rw [doubledGromov, h4, inv_pow, norm_inv_eq, h1, h2, h3]
  push_cast
  ring

/-- Multiplying a long prefix of a power of `u` by `u` moves it by the cyclic length. -/
private theorem prefix_step {u z : FreeGroup α} {i : ℕ} (hi : 1 ≤ i)
    (hz : doubledGromov z (u ^ i) = 2 * norm z) (ht : norm u - cyclicLength u ≤ 2 * (norm z : ℤ)) :
    (norm (u * z) : ℤ) = norm z + cyclicLength u ∧
      doubledGromov (u * z) (u ^ (i + 1)) = 2 * norm (u * z) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  have h1 := norm_pow_succ u a
  have h2 := norm_pow_succ u (a + 1)
  have h3 := norm_inv_mul_eq z (u ^ (a + 1))
  have e1 : doubledGromov (u * z) (u ^ (a + 1 + 1)) =
      norm (u * z) + norm (u ^ (a + 1 + 1)) - norm (z⁻¹ * u ^ (a + 1)) := by
    rw [doubledGromov, show (u * z)⁻¹ * u ^ (a + 1 + 1) = z⁻¹ * u ^ (a + 1) by
      rw [pow_succ' u (a + 1)]; group]
  have e2 : doubledGromov u (u * z) = norm u + norm (u * z) - norm z := by
    rw [doubledGromov, inv_mul_cancel_left]
  have e3 : doubledGromov u (u ^ (a + 1 + 1)) =
      norm u + norm (u ^ (a + 1 + 1)) - norm (u ^ (a + 1)) := by
    rw [doubledGromov, show u⁻¹ * u ^ (a + 1 + 1) = u ^ (a + 1) by rw [pow_succ' u (a + 1)]; group]
  have l1 := doubledGromov_le_left (u * z) (u ^ (a + 1 + 1))
  have l2 := doubledGromov_ultra u (u * z) (u ^ (a + 1 + 1))
  push_cast at h2
  have h4 : (norm (u * z) : ℤ) = norm z + cyclicLength u := by
    rw [e1, e2, e3] at l2
    rw [e1] at l1
    have : ((a : ℤ) + 1) * cyclicLength u = a * cyclicLength u + cyclicLength u := by ring
    omega
  refine ⟨h4, ?_⟩
  rw [e1]
  have : ((a : ℤ) + 1) * cyclicLength u = a * cyclicLength u + cyclicLength u := by ring
  omega

private theorem commute_of_prefix {u v z : FreeGroup α} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hzu : doubledGromov z (u ^ i) = 2 * norm z) (hzv : doubledGromov z (v ^ j) = 2 * norm z)
    (htu : norm u - cyclicLength u ≤ 2 * (norm z : ℤ))
    (htv : norm v - cyclicLength v ≤ 2 * (norm z : ℤ))
    (h2 : 2 * (norm z + cyclicLength u + cyclicLength v) ≤ doubledGromov (u ^ (i + 1)) (v ^ j))
    (h3 : 2 * (norm z + cyclicLength u + cyclicLength v) ≤ doubledGromov (u ^ i) (v ^ (j + 1)))
    (h4 : 2 * (norm z + cyclicLength u + cyclicLength v) ≤
      doubledGromov (u ^ (i + 1)) (v ^ (j + 1))) : Commute u v := by
  have cu := cyclicLength_nonneg u
  have cv := cyclicLength_nonneg v
  obtain ⟨a1, a2⟩ := prefix_step hi hzu htu
  obtain ⟨b1, b2⟩ := prefix_step hj hzv htv
  have a3 : doubledGromov (u * z) (v ^ j) = 2 * norm (u * z) := by
    have := doubledGromov_ultra (u * z) (u ^ (i + 1)) (v ^ j)
    have := doubledGromov_le_left (u * z) (v ^ j)
    omega
  have b3 : doubledGromov (v * z) (u ^ i) = 2 * norm (v * z) := by
    have := doubledGromov_ultra (v * z) (v ^ (j + 1)) (u ^ i)
    have := doubledGromov_le_left (v * z) (u ^ i)
    have := doubledGromov_comm (u ^ i) (v ^ (j + 1))
    omega
  obtain ⟨a4, a5⟩ := prefix_step hj a3 (by omega)
  obtain ⟨b4, b5⟩ := prefix_step hi b3 (by omega)
  have h5 : v * (u * z) = u * (v * z) := by
    refine eq_of_le_doubledGromov (by omega) ?_
    have e1 := doubledGromov_ultra (v * (u * z)) (v ^ (j + 1)) (u ^ (i + 1))
    have e2 := doubledGromov_ultra (v * (u * z)) (u ^ (i + 1)) (u * (v * z))
    have e3 := doubledGromov_comm (u ^ (i + 1)) (v ^ (j + 1))
    have e4 := doubledGromov_comm (u ^ (i + 1)) (u * (v * z))
    omega
  have h6 : u * v = v * u := by
    have := congrArg (· * z⁻¹) h5
    simpa [mul_assoc] using this.symm
  exact h6

/-- The powers of two elements which do not commute separate. -/
private theorem doubledGromov_pow_lt {u v : FreeGroup α} (h : ¬ Commute u v) {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) : doubledGromov (u ^ i) (v ^ j) < 5 * (norm u + norm v) := by
  by_contra hcon
  push Not at hcon
  apply h
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  have cu := cyclicLength_nonneg u
  have cv := cyclicLength_nonneg v
  have lu := cyclicLength_le_norm u
  have lv := cyclicLength_le_norm v
  have g1 := doubledGromov_le_left (u ^ (a + 1)) (v ^ (b + 1))
  have g2 := doubledGromov_le_right (u ^ (a + 1)) (v ^ (b + 1))
  obtain ⟨z, hz, hz'⟩ := exists_prefix (u ^ (a + 1)) (t := norm u + norm v) (by omega) (by omega)
  have s1 := doubledGromov_pow_succ u a
  have s2 := doubledGromov_pow_succ v b
  have hzv : doubledGromov z (v ^ (b + 1)) = 2 * norm z := by
    have := doubledGromov_ultra z (u ^ (a + 1)) (v ^ (b + 1))
    have := doubledGromov_le_left z (v ^ (b + 1))
    omega
  have k1 := doubledGromov_ultra (u ^ (a + 1 + 1)) (u ^ (a + 1)) (v ^ (b + 1))
  have k2 := doubledGromov_ultra (u ^ (a + 1)) (v ^ (b + 1)) (v ^ (b + 1 + 1))
  have k3 := doubledGromov_ultra (u ^ (a + 1 + 1)) (v ^ (b + 1)) (v ^ (b + 1 + 1))
  have k4 := doubledGromov_comm (u ^ (a + 1)) (u ^ (a + 1 + 1))
  exact commute_of_prefix (i := a + 1) (j := b + 1) (by omega) (by omega) (by omega) hzv
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Ends -/

/-- **Eventual Gromov product of powers.** For elements $u$ and $v$ of a free group and an integer
$c$, the statement that there is a natural number $N$ with $|u^i| + |v^j| - |u^{-i}v^j| = c$ for all
$i, j \ge N$, where $|\cdot|$ is the length of reduced words. -/
@[expose]
public def HasEndProduct (u v : FreeGroup α) (c : ℤ) : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, doubledGromov (u ^ i) (v ^ j) = c

public theorem exists_hasEndProduct {u v : FreeGroup α} (h : ¬ Commute u v) :
    ∃ c, HasEndProduct u v c := by
  have hu : u ≠ 1 := by rintro rfl; exact h (Commute.one_left v)
  have hv : v ≠ 1 := by rintro rfl; exact h (Commute.one_right u)
  set N : ℕ := 5 * (norm u + norm v) + 1 with hN
  refine ⟨doubledGromov (u ^ N) (v ^ N), N, fun i hi j hj => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have key : ∀ i ≥ N, ∀ j ≥ N, ∀ i' ≥ N, ∀ j' ≥ N,
      doubledGromov (u ^ i) (v ^ j) ≤ doubledGromov (u ^ i') (v ^ j') := by
    intro i hi j hj i' hi' j' hj'
    have h1 := doubledGromov_pow_lt h (hN1.trans hi) (hN1.trans hj)
    have h2 := le_doubledGromov_pow hu hN1 hi' hi
    have h3 := le_doubledGromov_pow hv hN1 hj hj'
    have h4 := doubledGromov_ultra (u ^ i') (u ^ i) (v ^ j)
    have h5 := doubledGromov_ultra (u ^ i') (v ^ j) (v ^ j')
    push_cast [hN] at h2 h3
    omega
  exact le_antisymm (key i hi j hj N le_rfl N le_rfl) (key N le_rfl N le_rfl i hi j hj)

/-- **Gromov product of two ends.** For elements $u$ and $v$ of a free group, the integer which
$|u^i| + |v^j| - |u^{-i}v^j|$ equals for all large $i$ and $j$, where $|\cdot|$ is the length of
reduced words. Such an integer exists if $u$ and $v$ do not commute; the value is $0$ if there is
none. -/
public noncomputable def endProduct (u v : FreeGroup α) : ℤ :=
  open Classical in if h : ∃ c, HasEndProduct u v c then h.choose else 0

public theorem HasEndProduct.endProduct_eq {u v : FreeGroup α} {c : ℤ} (h : HasEndProduct u v c) :
    endProduct u v = c := by
  have h' : ∃ c, HasEndProduct u v c := ⟨c, h⟩
  rw [endProduct, dite_eq_left h']
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h'.choose_spec
  rw [← hM (max N M) (le_max_right _ _) (max N M) (le_max_right _ _),
    hN (max N M) (le_max_left _ _) (max N M) (le_max_left _ _)]

public theorem hasEndProduct_endProduct {u v : FreeGroup α} (h : ¬ Commute u v) :
    HasEndProduct u v (endProduct u v) := by
  obtain ⟨c, hc⟩ := exists_hasEndProduct h
  rwa [hc.endProduct_eq]

public theorem hasEndProduct_inv {u : FreeGroup α} :
    HasEndProduct u u⁻¹ (norm u - cyclicLength u) :=
  ⟨1, fun _ hi _ hj => doubledGromov_pow_inv u hi hj⟩

public theorem HasEndProduct.symm {u v : FreeGroup α} {c : ℤ} (h : HasEndProduct u v c) :
    HasEndProduct v u c := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun i hi j hj => by rw [doubledGromov_comm]; exact hN j hj i hi⟩

public theorem HasEndProduct.ultra {u v w : FreeGroup α} {a b c : ℤ} (h1 : HasEndProduct u v a)
    (h2 : HasEndProduct v w b) (h3 : HasEndProduct u w c) : min a b ≤ c := by
  obtain ⟨N₁, h1⟩ := h1
  obtain ⟨N₂, h2⟩ := h2
  obtain ⟨N₃, h3⟩ := h3
  set N := max N₁ (max N₂ N₃)
  have e1 := h1 N (by omega) N (by omega)
  have e2 := h2 N (by omega) N (by omega)
  have e3 := h3 N (by omega) N (by omega)
  rw [← e1, ← e2, ← e3]
  exact doubledGromov_ultra _ _ _

public theorem HasEndProduct.nonneg {u v : FreeGroup α} {c : ℤ} (h : HasEndProduct u v c) :
    0 ≤ c := by
  obtain ⟨N, h⟩ := h
  rw [← h N le_rfl N le_rfl]
  exact doubledGromov_nonneg _ _

public theorem le_norm_pow {u : FreeGroup α} (hu : u ≠ 1) (k : ℕ) : (k : ℤ) ≤ norm (u ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := one_le_cyclicLength hu
    have h2 := cyclicLength_le_norm u
    rw [norm_pow_succ]
    push_cast
    nlinarith

/-- Two points close to two far away points have the same Gromov product. -/
private theorem doubledGromov_far {x x' y y' : FreeGroup α}
    (hx : doubledGromov x y < doubledGromov x x') (hy : doubledGromov x y < doubledGromov y y') :
    doubledGromov x' y' = doubledGromov x y := by
  have h1 := doubledGromov_ultra x' x y
  have h2 := doubledGromov_ultra x' y y'
  have h3 := doubledGromov_ultra x x' y
  have h4 := doubledGromov_ultra x y' y
  have h5 := doubledGromov_ultra x x' y'
  have h6 := doubledGromov_comm x x'
  have h7 := doubledGromov_comm y y'
  omega

/-- Right multiplication by a fixed element does not change Gromov products of high powers. -/
private theorem doubledGromov_pow_mul {u v : FreeGroup α} (hu : u ≠ 1) (hv : v ≠ 1)
    (g : FreeGroup α) {c : ℤ} (h : HasEndProduct u v c) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, doubledGromov (u ^ i * g) (v ^ j * g) = c := by
  obtain ⟨N, h⟩ := h
  have hc : 0 ≤ c := by rw [← h N le_rfl N le_rfl]; exact doubledGromov_nonneg _ _
  refine ⟨max N (c.toNat + 2 * norm g + 1), fun i hi j hj => ?_⟩
  have h1 := h i (by omega) j (by omega)
  have key : ∀ (w : FreeGroup α), w ≠ 1 → ∀ k ≥ max N (c.toNat + 2 * norm g + 1),
      c < doubledGromov (w ^ k) (w ^ k * g) := by
    intro w hw k hk
    have h2 := le_norm_pow hw k
    have h3 := norm_mul_le (w ^ k * g) g⁻¹
    rw [mul_inv_cancel_right, norm_inv_eq] at h3
    rw [doubledGromov, inv_mul_cancel_left]
    omega
  rw [doubledGromov_far (by rw [h1]; exact key u hu i hi) (by rw [h1]; exact key v hv j hj), h1]

omit [DecidableEq α] in
private theorem ne_one_of_not_commute {u v : FreeGroup α} (h : ¬ Commute u v) :
    u ≠ 1 ∧ v ≠ 1 := by
  constructor
  · rintro rfl
    exact h (Commute.one_left v)
  · rintro rfl
    exact h (Commute.one_right u)

/-! ### The coordinate of an end along an axis -/

/-- **Coordinate of an end along an axis.** For elements $y$ and $a$ of a free group, the integer
$c_y(a) = e(a, y) - e(a, y^{-1})$, where $e(u, v)$ is the integer which
$|u^i| + |v^j| - |u^{-i}v^j|$ equals for all large $i$ and $j$, or $0$ if there is none, and
$|\cdot|$ is the length of reduced words. -/
public noncomputable def axisCoord (y a : FreeGroup α) : ℤ := endProduct a y - endProduct a y⁻¹

public theorem axisCoord_eq (y a : FreeGroup α) :
    axisCoord y a = endProduct a y - endProduct a y⁻¹ := by rw [axisCoord]

public theorem axisCoord_inv (y a : FreeGroup α) : axisCoord y⁻¹ a = -axisCoord y a := by
  simp [axisCoord]

omit [DecidableEq α] in
private theorem not_commute_conj {u v : FreeGroup α} (g : FreeGroup α) (h : ¬ Commute u v) :
    ¬ Commute (g * u * g⁻¹) (g * v * g⁻¹) := by
  intro h'
  apply h
  have h2 : u * v = v * u := by
    have := congrArg (fun z => g⁻¹ * z * g) h'.eq
    simpa [mul_assoc] using this
  exact h2

public theorem axisCoord_conj_sub {y a b : FreeGroup α} (ha : ¬ Commute a y) (hb : ¬ Commute b y)
    (g : FreeGroup α) :
    axisCoord (g * y * g⁻¹) (g * a * g⁻¹) - axisCoord (g * y * g⁻¹) (g * b * g⁻¹) =
      axisCoord y a - axisCoord y b := by
  have hy := (ne_one_of_not_commute ha).2
  have ha1 := (ne_one_of_not_commute ha).1
  have hb1 := (ne_one_of_not_commute hb).1
  have hy' : y⁻¹ ≠ 1 := inv_ne_one.2 hy
  have ha' : ¬ Commute a y⁻¹ := fun h => ha (Commute.inv_right_iff.1 h)
  have hb' : ¬ Commute b y⁻¹ := fun h => hb (Commute.inv_right_iff.1 h)
  have hconj : ∀ z k, g * z ^ k * g⁻¹ = (g * z * g⁻¹) ^ k := fun z k => (conj_pow).symm
  have hinv : (g * y * g⁻¹)⁻¹ = g * y⁻¹ * g⁻¹ := by group
  obtain ⟨N₁, h1⟩ := doubledGromov_pow_mul ha1 hy g⁻¹ (hasEndProduct_endProduct ha)
  obtain ⟨N₂, h2⟩ := doubledGromov_pow_mul ha1 hy' g⁻¹ (hasEndProduct_endProduct ha')
  obtain ⟨N₃, h3⟩ := doubledGromov_pow_mul hb1 hy g⁻¹ (hasEndProduct_endProduct hb)
  obtain ⟨N₄, h4⟩ := doubledGromov_pow_mul hb1 hy' g⁻¹ (hasEndProduct_endProduct hb')
  obtain ⟨M₁, e1⟩ := hasEndProduct_endProduct (not_commute_conj g ha)
  obtain ⟨M₂, e2⟩ := hasEndProduct_endProduct (not_commute_conj g ha')
  obtain ⟨M₃, e3⟩ := hasEndProduct_endProduct (not_commute_conj g hb)
  obtain ⟨M₄, e4⟩ := hasEndProduct_endProduct (not_commute_conj g hb')
  set k := N₁ + N₂ + N₃ + N₄ + M₁ + M₂ + M₃ + M₄
  specialize h1 k (by omega) k (by omega)
  specialize h2 k (by omega) k (by omega)
  specialize h3 k (by omega) k (by omega)
  specialize h4 k (by omega) k (by omega)
  specialize e1 k (by omega) k (by omega)
  specialize e2 k (by omega) k (by omega)
  specialize e3 k (by omega) k (by omega)
  specialize e4 k (by omega) k (by omega)
  rw [axisCoord, axisCoord, axisCoord, axisCoord, hinv, ← h1, ← h2, ← h3, ← h4, ← e1, ← e2,
    ← e3, ← e4]
  simp only [← hconj, doubledGromov]
  have key : ∀ z w : FreeGroup α, (g * z * g⁻¹)⁻¹ * (g * w * g⁻¹) =
      (z * g⁻¹)⁻¹ * (w * g⁻¹) := fun z w => by group
  simp only [key]
  ring

/-- **Translation along an axis in a free group.** For elements $a$ and $y$ of a free group which do
not commute, let $e(a,y)$ be the integer which $|a^i| + |y^j| - |a^{-i}y^j|$ equals for all large
$i$ and $j$, where $|\cdot|$ is the length of reduced words, and let
$c_y(a) = e(a,y) - e(a,y^{-1})$, the coordinate of $a$ along the axis of $y$. Let
$\ell(y) = |y^2| - |y|$. Then $c_y(y^m a y^{-m}) = c_y(a) + 2m\,\ell(y)$ for every natural number
$m$. -/
public theorem axisCoord_pow_conj {y a : FreeGroup α} (ha : ¬ Commute a y) (m : ℕ) :
    axisCoord y (y ^ m * a * (y ^ m)⁻¹) = axisCoord y a + 2 * m * cyclicLength y := by
  have hy := (ne_one_of_not_commute ha).2
  have ha1 := (ne_one_of_not_commute ha).1
  have ha' : ¬ Commute a y⁻¹ := fun h => ha (Commute.inv_right_iff.1 h)
  have hc : ∀ z, ¬ Commute a z → Commute (y ^ m) z → ¬ Commute (y ^ m * a * (y ^ m)⁻¹) z := by
    intro z hz hyz h
    refine not_commute_conj (y ^ m) hz ?_
    rwa [hyz.eq, mul_inv_cancel_right]
  have c1 : Commute (y ^ m) y := (Commute.refl y).pow_left m
  have c2 : Commute (y ^ m) y⁻¹ := Commute.inv_right c1
  obtain ⟨N₁, h1⟩ := hasEndProduct_endProduct ha
  obtain ⟨N₂, h2⟩ := hasEndProduct_endProduct ha'
  obtain ⟨M₁, e1⟩ := hasEndProduct_endProduct (hc y ha c1)
  obtain ⟨M₂, e2⟩ := hasEndProduct_endProduct (hc y⁻¹ ha' c2)
  set c : ℤ := endProduct (y ^ m * a * (y ^ m)⁻¹) y with hcdef
  set c' : ℤ := endProduct (y ^ m * a * (y ^ m)⁻¹) y⁻¹ with hcdef'
  have hc0 : 0 ≤ c := HasEndProduct.nonneg ⟨M₁, e1⟩
  have hc0' : 0 ≤ c' := HasEndProduct.nonneg ⟨M₂, e2⟩
  set k := N₁ + N₂ + M₁ + M₂ + 1 + c.toNat + c'.toNat + 4 * norm (y ^ m)
  -- far away points: replace `y ^ m * a ^ k * y ^ (-m)` by `y ^ m * a ^ k`
  have far : c + c' < doubledGromov ((y ^ m * a * (y ^ m)⁻¹) ^ k) (y ^ m * a ^ k) := by
    rw [conj_pow]
    have h3 := le_norm_pow ha1 k
    have h4 := norm_mul_le (y ^ m)⁻¹ (y ^ m * a ^ k)
    rw [inv_mul_cancel_left, norm_inv_eq] at h4
    have h5 := norm_mul_le (y ^ m * a ^ k * (y ^ m)⁻¹) (y ^ m)
    rw [inv_mul_cancel_right] at h5
    have h6 : (y ^ m * a ^ k * (y ^ m)⁻¹)⁻¹ * (y ^ m * a ^ k) = y ^ m := by group
    rw [doubledGromov, h6]
    omega
  have hself : ∀ z : FreeGroup α, z ≠ 1 → c + c' < doubledGromov (z ^ (k + m)) (z ^ (k + m)) := by
    intro z hz
    have := le_norm_pow hz (k + m)
    rw [doubledGromov_self]
    push_cast at this
    omega
  have p1 := e1 k (by omega) (k + m) (by omega)
  have p2 := e2 k (by omega) (k + m) (by omega)
  have q1 := doubledGromov_far (x := (y ^ m * a * (y ^ m)⁻¹) ^ k) (x' := y ^ m * a ^ k)
    (y := y ^ (k + m)) (y' := y ^ (k + m)) (by rw [p1]; omega)
    (by rw [p1]; have := hself y hy; omega)
  have q2 := doubledGromov_far (x := (y ^ m * a * (y ^ m)⁻¹) ^ k) (x' := y ^ m * a ^ k)
    (y := y⁻¹ ^ (k + m)) (y' := y⁻¹ ^ (k + m)) (by rw [p2]; omega)
    (by rw [p2]; have := hself _ (inv_ne_one.2 hy); omega)
  rw [p1] at q1
  rw [p2] at q2
  have r1 := h1 k (by omega) k (by omega)
  have r2 := h2 k (by omega) (k + 2 * m) (by omega)
  have s1 : (y ^ m * a ^ k)⁻¹ * y ^ (k + m) = (a ^ k)⁻¹ * y ^ k := by
    rw [add_comm, pow_add]; group
  have s2 : (y ^ m * a ^ k)⁻¹ * y⁻¹ ^ (k + m) = (a ^ k)⁻¹ * y⁻¹ ^ (k + 2 * m) := by
    rw [mul_inv_rev, mul_assoc]
    congr 1
    rw [← inv_pow, ← pow_add]
    congr 1
    omega
  rw [doubledGromov, s1, norm_inv_mul_eq, r1] at q1
  rw [doubledGromov, s2, norm_inv_mul_eq, r2] at q2
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have t1 := norm_pow_succ y k'
  have t2 := norm_pow_succ y⁻¹ (k' + 2 * m)
  have t3 := norm_pow_succ y (k' + m)
  have t4 := norm_pow_succ y⁻¹ (k' + m)
  rw [show k' + 2 * m + 1 = k + 2 * m by omega] at t2
  rw [show k' + m + 1 = k + m by omega] at t3 t4
  rw [← hk'] at t1
  rw [cyclicLength_inv, norm_inv_eq] at t2 t4
  push_cast at t2 t3 t4
  rw [axisCoord, axisCoord, ← hcdef, ← hcdef']
  linarith

/-- Change of base point for the Gromov product of two ends. -/
private theorem HasEndProduct.conj {u v : FreeGroup α} (hu : u ≠ 1) (hv : v ≠ 1) {c p q : ℤ}
    (h : HasEndProduct u v c) (g : FreeGroup α) (hp : ∃ N : ℕ, ∀ i ≥ N, doubledGromov g (u ^ i) = p)
    (hq : ∃ N : ℕ, ∀ i ≥ N, doubledGromov g (v ^ i) = q) :
    HasEndProduct (g⁻¹ * u * g) (g⁻¹ * v * g) (2 * norm g + c - p - q) := by
  obtain ⟨N₀, h0⟩ := h
  obtain ⟨N₁, h1⟩ := hp
  obtain ⟨N₂, h2⟩ := hq
  have h3 : HasEndProduct (g⁻¹ * u * g) (g⁻¹ * v * g) (2 * norm g + c - p - q) := by
    have key : ∀ (w : FreeGroup α), w ≠ 1 → ∀ k : ℕ,
        k - 2 * norm g ≤ doubledGromov (g⁻¹ * w ^ k) (g⁻¹ * w ^ k * g) := by
      intro w hw k
      have e1 := le_norm_pow hw k
      have e2 := norm_mul_le g (g⁻¹ * w ^ k)
      have e3 := norm_mul_le (g⁻¹ * w ^ k * g) g⁻¹
      rw [mul_inv_cancel_left] at e2
      rw [mul_inv_cancel_right, norm_inv_eq] at e3
      rw [doubledGromov, inv_mul_cancel_left]
      have e4 := norm_inv_eq (x := g)
      omega
    set c₁ : ℤ := 2 * norm g + c - p - q with hc₁
    refine ⟨N₀ + N₁ + N₂ + c₁.toNat + 2 * norm g + 1, fun i hi j hj => ?_⟩
    have e1 : doubledGromov (g⁻¹ * u ^ i) (g⁻¹ * v ^ j) = c₁ := by
      rw [doubledGromov, show (g⁻¹ * u ^ i)⁻¹ * (g⁻¹ * v ^ j) = (u ^ i)⁻¹ * v ^ j by group,
        norm_inv_mul_eq g, norm_inv_mul_eq g, norm_inv_mul_eq, h0 i (by omega) j (by omega),
        h1 i (by omega), h2 j (by omega), hc₁]
      ring
    have hcp : ∀ w k, (g⁻¹ * w * g) ^ k = g⁻¹ * w ^ k * g := by
      intro w k
      have := conj_pow (a := g⁻¹) (b := w) (i := k)
      simpa using this
    rw [hcp, hcp]
    rw [doubledGromov_far (x := g⁻¹ * u ^ i) (y := g⁻¹ * v ^ j), e1]
    · rw [e1]
      have := key u hu i
      omega
    · rw [e1]
      have := key v hv j
      omega
  exact h3

/-- A point can be moved to the branch point of three ends. -/
private theorem exists_base {a b c : FreeGroup α} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    {x y z : ℤ} (hab : HasEndProduct a b x) (hbc : HasEndProduct b c y)
    (hac : HasEndProduct a c z) :
    ∃ g : FreeGroup α, HasEndProduct (g⁻¹ * a * g) (g⁻¹ * b * g) 0 ∧
      HasEndProduct (g⁻¹ * b * g) (g⁻¹ * c * g) 0 ∧
      HasEndProduct (g⁻¹ * a * g) (g⁻¹ * c * g) 0 := by
  -- first assume that the pair `a, b` stays together longest
  have key : ∀ {a b c : FreeGroup α}, a ≠ 1 → b ≠ 1 → c ≠ 1 → ∀ {x y z : ℤ}, HasEndProduct a b x →
      HasEndProduct b c y → HasEndProduct a c z → y ≤ x → z ≤ x → ∃ g : FreeGroup α,
        HasEndProduct (g⁻¹ * a * g) (g⁻¹ * b * g) 0 ∧ HasEndProduct (g⁻¹ * b * g) (g⁻¹ * c * g) 0 ∧
          HasEndProduct (g⁻¹ * a * g) (g⁻¹ * c * g) 0 := by
    intro a b c ha hb hc x y z hab hbc hac hy hz
    have u1 := hab.ultra hbc hac
    have u2 := hab.symm.ultra hac hbc
    have hyz : y = z := by omega
    subst hyz
    have hy0 := hbc.nonneg
    obtain ⟨N₁, h1⟩ := id hab
    obtain ⟨N₂, h2⟩ := id hbc
    obtain ⟨N₃, h3⟩ := id hac
    set N := N₁ + N₂ + N₃ + x.toNat + 1 with hN
    have e1 := h1 N (by omega) N (by omega)
    have heven : ∃ t : ℤ, x = 2 * t := by
      rw [← e1]
      exact doubledGromov_even _ _
    obtain ⟨t, rfl⟩ := heven
    have hle := doubledGromov_le_left (a ^ N) (b ^ N)
    obtain ⟨g, hg, hga⟩ := exists_prefix (a ^ N) (t := t) (by omega) (by omega)
    have ga : ∃ M : ℕ, ∀ i ≥ M, doubledGromov g (a ^ i) = 2 * t := by
      refine ⟨N, fun i hi => ?_⟩
      have := le_doubledGromov_pow ha (N := N) (by omega) le_rfl hi
      have := doubledGromov_ultra g (a ^ N) (a ^ i)
      have := doubledGromov_le_left g (a ^ i)
      omega
    obtain ⟨M, hM⟩ := id ga
    have gb : ∃ M : ℕ, ∀ i ≥ M, doubledGromov g (b ^ i) = 2 * t := by
      refine ⟨M + N, fun i hi => ?_⟩
      have := hM i (by omega)
      have := h1 i (by omega) i (by omega)
      have := doubledGromov_ultra g (a ^ i) (b ^ i)
      have := doubledGromov_le_left g (b ^ i)
      omega
    have gc : ∃ M : ℕ, ∀ i ≥ M, doubledGromov g (c ^ i) = y := by
      refine ⟨M + N, fun i hi => ?_⟩
      have := hM i (by omega)
      have := h3 i (by omega) i (by omega)
      have := doubledGromov_ultra g (a ^ i) (c ^ i)
      have := doubledGromov_ultra (a ^ i) g (c ^ i)
      have := doubledGromov_comm g (a ^ i)
      have := doubledGromov_le_left g (c ^ i)
      omega
    refine ⟨g, ?_, ?_, ?_⟩
    · convert hab.conj ha hb g ga gb using 1
      omega
    · convert hbc.conj hb hc g gb gc using 1
      omega
    · convert hac.conj ha hc g ga gc using 1
      omega
  have u1 := hab.ultra hbc hac
  have u2 := hab.symm.ultra hac hbc
  have u3 := hac.ultra hbc.symm hab
  by_cases h1 : y ≤ x ∧ z ≤ x
  · exact key ha hb hc hab hbc hac h1.1 h1.2
  by_cases h2 : x ≤ y ∧ z ≤ y
  · obtain ⟨g, g1, g2, g3⟩ := key hb hc ha hbc hac.symm hab.symm h2.2 h2.1
    exact ⟨g, g3.symm, g1, g2.symm⟩
  · obtain ⟨g, g1, g2, g3⟩ := key ha hc hb hac hbc.symm hab (by omega) (by omega)
    exact ⟨g, g3, g2.symm, g1⟩

private theorem axisCoord_overlap_aux {u v : FreeGroup α} (h : ¬ Commute u v) :
    axisCoord u v - axisCoord u v⁻¹ ≤ 2 * (cyclicLength u + cyclicLength v) := by
  by_contra! hcon
  obtain ⟨hu, hv⟩ := ne_one_of_not_commute h
  have hu' : u⁻¹ ≠ 1 := inv_ne_one.2 hu
  have hv' : v⁻¹ ≠ 1 := inv_ne_one.2 hv
  have n1 : ¬ Commute v u := fun h' => h h'.symm
  have n2 : ¬ Commute v⁻¹ u := fun h' => h (Commute.inv_left_iff.1 h').symm
  have n3 : ¬ Commute v⁻¹ u⁻¹ := fun h' => n2 (Commute.inv_right_iff.1 h')
  obtain ⟨g, g1, g2, g3⟩ := exists_base hu hu' hv' hasEndProduct_inv
    (hasEndProduct_endProduct n3).symm (hasEndProduct_endProduct n2).symm
  -- replace `u` and `v` by their conjugates
  have e1 := axisCoord_conj_sub n1 n2 g⁻¹
  have e2 := cyclicLength_conj g⁻¹ u
  have e3 := cyclicLength_conj g⁻¹ v
  have e4 := not_commute_conj g⁻¹ h
  rw [inv_inv] at e1 e2 e3 e4
  set u' := g⁻¹ * u * g with hu'def
  set v' := g⁻¹ * v * g with hv'def
  have i1 : g⁻¹ * u⁻¹ * g = u'⁻¹ := by rw [hu'def]; group
  have i2 : g⁻¹ * v⁻¹ * g = v'⁻¹ := by rw [hv'def]; group
  rw [i1] at g1 g2
  rw [i2] at g2 g3 e1
  rw [← e1, ← e2, ← e3] at hcon
  clear_value u' v'
  have n1' : ¬ Commute v' u' := fun h' => e4 h'.symm
  have n2' : ¬ Commute v' u'⁻¹ := fun h' => n1' (Commute.inv_right_iff.1 h')
  have E1 := hasEndProduct_endProduct n1'
  have E2 := hasEndProduct_endProduct n2'
  have hu0 : (norm u' : ℤ) - cyclicLength u' = 0 := by
    rw [← hasEndProduct_inv.endProduct_eq, g1.endProduct_eq]
  have cu := cyclicLength_nonneg u'
  have cv := cyclicLength_nonneg v'
  have a1 := g2.symm.endProduct_eq
  have a2 := g3.symm.endProduct_eq
  rw [axisCoord, axisCoord, a1, a2] at hcon
  have b1 := E1.symm.ultra E2 g1
  have b2 := E1.nonneg
  have b3 := E2.nonneg
  have b4 := (hasEndProduct_inv (u := v')).ultra g3.symm E1
  have b5 := E1.ultra g3 (hasEndProduct_inv (u := v'))
  have b6 := E1.symm.ultra (hasEndProduct_inv (u := v')) g3
  have b7 := (hasEndProduct_inv (u := v')).nonneg
  have hv0 : (norm v' : ℤ) - cyclicLength v' = 0 := by omega
  obtain ⟨N, hN⟩ := E1.symm
  refine e4 (commute_of_prefix (z := 1) (i := N + 1) (j := N + 1) (by omega) (by omega) ?_ ?_
    ?_ ?_ ?_ ?_ ?_)
  · simp [doubledGromov]
  · simp [doubledGromov]
  · simp [hu0]
  · simp [hv0]
  all_goals
    rw [hN _ (by omega) _ (by omega)]
    simp only [norm_one, Nat.cast_zero, zero_add]
    omega

/-- **Overlap of axes in a free group.** For elements $a$ and $y$ of a free group which do not
commute, let $e(a,y)$ be the integer which $|a^i| + |y^j| - |a^{-i}y^j|$ equals for all large $i$
and $j$, where $|\cdot|$ is the length of reduced words, and let $c_y(a) = e(a,y) - e(a,y^{-1})$,
the coordinate of $a$ along the axis of $y$. Let $\ell(y) = |y^2| - |y|$. If $u$ and $v$ do not
commute, then $|c_u(v) - c_u(v^{-1})| \le 2(\ell(u) + \ell(v))$. -/
public theorem abs_axisCoord_sub_axisCoord_inv_le {u v : FreeGroup α} (h : ¬ Commute u v) :
    |axisCoord u v - axisCoord u v⁻¹| ≤ 2 * (cyclicLength u + cyclicLength v) := by
  have h1 := axisCoord_overlap_aux h
  have h2 := axisCoord_overlap_aux (u := u) (v := v⁻¹) fun h' => h (Commute.inv_right_iff.1 h')
  rw [inv_inv, cyclicLength_inv] at h2
  rw [abs_le]
  omega

private theorem HasEndProduct.triangle {u v w : FreeGroup α} {a b c : ℤ} (h1 : HasEndProduct u v a)
    (h2 : HasEndProduct v w b) (h3 : HasEndProduct u w c) :
    min a b ≤ c ∧ min a c ≤ b ∧ min c b ≤ a :=
  ⟨h1.ultra h2 h3, h1.symm.ultra h3 h2, h3.ultra h2.symm h1⟩

/-- The four point condition for ends. -/
private theorem HasEndProduct.four {a b c d : FreeGroup α} {ab ac ad bc bd cd : ℤ}
    (h1 : HasEndProduct a b ab) (h2 : HasEndProduct a c ac) (h3 : HasEndProduct a d ad)
    (h4 : HasEndProduct b c bc)
    (h5 : HasEndProduct b d bd) (h6 : HasEndProduct c d cd) (h : ac + bd < ad + bc) :
    ab + cd = ac + bd := by
  have t1 := h1.triangle h4 h2
  have t2 := h1.triangle h5 h3
  have t3 := h2.triangle h6 h3
  have t4 := h4.triangle h6 h5
  omega

/-- **Behrstock inequality for axes in a free group.** For elements $a$ and $y$ of a free group
which do not commute, let $e(a,y)$ be the integer which $|a^i| + |y^j| - |a^{-i}y^j|$ equals for all
large $i$ and $j$, where $|\cdot|$ is the length of reduced words, and let
$c_y(a) = e(a,y) - e(a,y^{-1})$, the coordinate of $a$ along the axis of $y$. Let $u$, $v$ and $s$
be elements no two of which commute. If $|c_u(v) - c_u(v^{-1})| < |c_u(v) - c_u(s)|$, then
$c_v(s) = c_v(u)$ or $c_v(s) = c_v(u^{-1})$. -/
public theorem axisCoord_eq_or_eq {u v s : FreeGroup α} (huv : ¬ Commute u v) (hus : ¬ Commute u s)
    (hvs : ¬ Commute v s)
    (h : |axisCoord u v - axisCoord u v⁻¹| < |axisCoord u v - axisCoord u s|) :
    axisCoord v s = axisCoord v u ∨ axisCoord v s = axisCoord v u⁻¹ := by
  have ci : ∀ {a b : FreeGroup α}, ¬ Commute a b → ¬ Commute a b⁻¹ :=
    fun h h' => h (Commute.inv_right_iff.1 h')
  have cs : ∀ {a b : FreeGroup α}, ¬ Commute a b → ¬ Commute b a := fun h h' => h h'.symm
  have E1 := hasEndProduct_endProduct huv
  have E2 := hasEndProduct_endProduct (ci huv)
  have E3 := hasEndProduct_endProduct (cs (ci (cs huv)))
  have E4 := hasEndProduct_endProduct (ci (cs (ci (cs huv))))
  have E5 := hasEndProduct_endProduct hus
  have E6 := hasEndProduct_endProduct (cs (ci (cs hus)))
  have E7 := hasEndProduct_endProduct hvs
  have E8 := hasEndProduct_endProduct (cs (ci (cs hvs)))
  have A := hasEndProduct_inv (u := u)
  simp only [axisCoord, E1.symm.endProduct_eq, E2.symm.endProduct_eq, E3.symm.endProduct_eq,
    E4.symm.endProduct_eq, E5.symm.endProduct_eq, E6.symm.endProduct_eq, E7.symm.endProduct_eq,
    E8.symm.endProduct_eq] at h ⊢
  rcases lt_or_ge (endProduct u v - endProduct u⁻¹ v) (endProduct u s - endProduct u⁻¹ s)
    with hlt | hge
  · rw [abs_of_neg (sub_neg.2 hlt)] at h
    have h' := abs_lt.1 h
    have f1 := A.four E1 E5 E3 E6 E7 (by omega)
    have f2 := A.four E2 E5 E4 E6 E8 (by omega)
    omega
  · rw [abs_of_nonneg (sub_nonneg.2 hge)] at h
    have h' := abs_lt.1 h
    have f1 := A.four E5 E1 E6 E3 E7.symm (by omega)
    have f2 := A.four E5 E2 E6 E4 E8.symm (by omega)
    omega

/-- **Distant projections bound the length.** For elements $a$ and $y$ of a free group which do not
commute, let $e(a,y)$ be the integer which $|a^i| + |y^j| - |a^{-i}y^j|$ equals for all large $i$
and $j$, where $|\cdot|$ is the length of reduced words, and let $c_y(a) = e(a,y) - e(a,y^{-1})$,
the coordinate of $a$ along the axis of $y$. Let $\ell(y) = |y^2| - |y|$. Let $y$ be an element
which commutes with neither $x$ nor $z$, and let $K$ be an integer with
$|c_y(x) - c_y(x^{-1})| \le K$ and $|c_y(z) - c_y(z^{-1})| \le K$. If
$|c_y(x) - c_y(z)| \ge 2K + 4\,\ell(y)$, then $|y| \le |x| + |z|$. -/
public theorem norm_le_of_far {x y z : FreeGroup α} (hx : ¬ Commute y x) (hz : ¬ Commute y z)
    {K : ℤ} (h1 : |axisCoord y x - axisCoord y x⁻¹| ≤ K)
    (h2 : |axisCoord y z - axisCoord y z⁻¹| ≤ K)
    (h : 2 * K + 4 * cyclicLength y ≤ |axisCoord y x - axisCoord y z|) :
    (norm y : ℤ) ≤ norm x + norm z := by
  have hy : y ≠ 1 := (ne_one_of_not_commute hx).1
  have cy := one_le_cyclicLength hy
  have aux : ∀ x : FreeGroup α, ¬ Commute y x →
      (2 * cyclicLength y ≤ axisCoord y x ∧ 2 * cyclicLength y ≤ axisCoord y x⁻¹) ∨
        (axisCoord y x ≤ -(2 * cyclicLength y) ∧ axisCoord y x⁻¹ ≤ -(2 * cyclicLength y)) →
          (norm y : ℤ) ≤ norm x := by
    intro x hx hh
    have ci : ∀ {a b : FreeGroup α}, ¬ Commute a b → ¬ Commute a b⁻¹ :=
      fun h h' => h (Commute.inv_right_iff.1 h')
    have cs : ∀ {a b : FreeGroup α}, ¬ Commute a b → ¬ Commute b a := fun h h' => h h'.symm
    have E1 := hasEndProduct_endProduct (cs hx)
    have E2 := hasEndProduct_endProduct (ci (cs hx))
    have E3 := hasEndProduct_endProduct (cs (ci hx))
    have E4 := hasEndProduct_endProduct (ci (cs (ci hx)))
    have t1 := E1.triangle hasEndProduct_inv E2
    have t2 := E3.triangle hasEndProduct_inv E4
    have t3 := (hasEndProduct_inv (u := x)).triangle E3 E1
    have t4 := (hasEndProduct_inv (u := x)).triangle E4 E2
    have cx := cyclicLength_nonneg x
    simp only [axisCoord] at hh
    omega
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have hK : 0 ≤ K := (abs_nonneg _).trans h1
  rcases le_or_gt (axisCoord y x) (axisCoord y z) with hle | hgt
  · rw [abs_of_nonpos (by omega)] at h
    by_cases h3 : K + 2 * cyclicLength y ≤ axisCoord y z
    · have := aux z hz (Or.inl ⟨by omega, by omega⟩)
      omega
    · have := aux x hx (Or.inr ⟨by omega, by omega⟩)
      omega
  · rw [abs_of_pos (by omega)] at h
    by_cases h3 : K + 2 * cyclicLength y ≤ axisCoord y x
    · have := aux x hx (Or.inl ⟨by omega, by omega⟩)
      omega
    · have := aux z hz (Or.inr ⟨by omega, by omega⟩)
      omega

end FreeGroup
