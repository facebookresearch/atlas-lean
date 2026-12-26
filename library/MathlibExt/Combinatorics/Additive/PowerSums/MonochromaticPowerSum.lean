/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
import MathlibExt.Combinatorics.Additive.PowerSums.ColorMixing
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monochromatic pairs whose sum is a perfect power

Use a large color class in the lower half of a cyclic group. The progression is chosen
only after bounding the denominators of all large polynomial phase sums. Weight each
sample by the size of the following gap, so its mass matches the corresponding uniform
interval. Character orthogonality then counts more pairs than the diagonal can supply.
Taking `k = 2` gives the square-sum statement `monochromaticSquareSum_holds`.
-/

open Finset MathlibExt.Combinatorics.Additive.PowerSums

namespace MathlibExt.Combinatorics.MonochromaticSquareSumErdosProblem439Wanted

@[expose] public section

/-- **Erdős Problem 439 for $k$-th powers.** The statement that for every integer $k \ge 2$ and
every colouring of the positive integers with finitely many colours there are distinct positive
integers $x$ and $y$ of the same colour such that $x + y = z^k$ for some natural number $z$. -/
def monochromaticPowerSum : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ r : ℕ, ∀ c : ℕ → Fin r,
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧ c x = c y ∧ ∃ z : ℕ, x + y = z ^ k

private theorem large_class {L r : ℕ} [NeZero L] (hr : 0 < r) (hL : 8 * r ^ 2 < L)
    (c : ℕ → Fin r) :
    ∃ s : Finset (ZMod L), (∀ x ∈ s, 2 * x.val < L) ∧ (∀ x ∈ s, ∀ y ∈ s, c x.val = c y.val) ∧
      L + (1 / (8 * (r : ℝ))) * L * s.card < (s.card : ℝ) ^ 2 := by
  let n := (L + 1) / 2
  obtain ⟨a, _, ha⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := range n) (t := univ) (f := c) (fun _ _ => mem_univ _) (n := (n - 1) / r)
    (by rw [card_univ, Fintype.card_fin, card_range];
        have := Nat.mul_div_le (n - 1) r
        have : 0 < n := by unfold n; omega
        omega)
  let u := (range n).filter fun j => c j = a
  let s : Finset (ZMod L) := u.image Nat.cast
  have he (i : ℕ) (hi : i ∈ u) : (i : ZMod L).val = i := by
    have h := mem_range.mp (mem_filter.mp hi).1
    exact ZMod.val_natCast_of_lt (by unfold n at h; omega)
  have hcard : s.card = u.card := card_image_of_injOn (by
    intro i hi j hj hij
    exact (he i hi).symm.trans ((congrArg ZMod.val hij).trans (he j hj)))
  have hmem (x : ZMod L) (hx : x ∈ s) : x.val ∈ u := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rwa [he _ hi]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x hx
    have h := mem_range.mp (mem_filter.mp (hmem x hx)).1
    unfold n at h; omega
  · intro x hx y hy
    exact (mem_filter.mp (hmem x hx)).2.trans (mem_filter.mp (hmem y hy)).2.symm
  · have hh : n - 1 < r * u.card := by
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul hr]
      exact ha
    have h1 : L ≤ 2 * r * s.card := by
      rw [hcard, mul_assoc]; unfold n at hh; omega
    have h₂ : (L : ℝ) ≤ 2 * r * (s.card : ℝ) := by exact_mod_cast h1
    have h₃ : 8 * (r : ℝ) ^ 2 < L := by exact_mod_cast hL
    have h₄ : (L : ℝ) < (s.card : ℝ) ^ 2 / 2 := by
      have hp : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hq : 0 < (s.card : ℝ) := by
        by_contra! he
        exact (not_lt_of_ge (h₂.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he))) hp
      have hb := pow_le_pow_left₀ hp.le h₂ 2
      have hc := mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hq)
      apply lt_of_mul_lt_mul_left _ hp.le
      nlinarith
    have h₅ : 1 / (8 * (r : ℝ)) * L * s.card ≤ (s.card : ℝ) ^ 2 / 4 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg s.card)]
    linarith [sq_nonneg (s.card : ℝ)]

private theorem lift_pair {k D x y n : ℕ} (hk : 2 ≤ k) (hd : 0 < D) (hne : x ≠ y)
    (hs : x + y = prog k D n) :
    let f := fun v => 2 ^ (k - 1) + 2 ^ k * k ^ 2 * D * v
    0 < f x ∧ 0 < f y ∧ f x ≠ f y ∧ f x + f y = (2 + 2 * k * D * n) ^ k := by
  intro f
  have hkp : 0 < k := by omega
  have hpos : 0 < 2 ^ k * k ^ 2 * D := by positivity
  refine ⟨by unfold f; positivity, by unfold f; positivity, ?_, ?_⟩
  · exact fun h => hne (Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel h))
  · unfold f
    rw [add_add_add_comm, ← mul_add, hs, show 2 + 2 * k * D * n = 2 * (1 + k * D * n) by ring,
      mul_pow, ← rescale hk, show 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k by
        rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]]
    ring

/--
**Erdős Problem 439 for $k$-th powers is true.** For every integer $k \ge 2$ and every colouring
of the positive integers with finitely many colours there are distinct positive integers $x$ and
$y$ of the same colour such that $x + y = z^k$ for some natural number $z$.

Khalfalah and Szemerédi proved the corresponding statement for $x + y = f(z)$ for every
nonconstant polynomial $f$ with integer coefficients such that $f(z)$ is even for some integer
$z$; the polynomial $f(z) = z^k$ qualifies, since $f(2) = 2^k$.

Source: T. F. Bloom, Erdős Problems, Problem #439,
https://www.erdosproblems.com/439 (status PROVED); resolution: A. Khalfalah and E. Szemerédi, On the
number of monochromatic solutions of x + y = z², Combin. Probab. Comput. (2006), 213-227, main
theorem (a conjecture of Erdős, Roth, Sárközy and Sós): for every nonconstant f ∈ ℤ[z] with 2 ∣ f(z)
for some z ∈ ℤ, every finite colouring of the integers has x ≠ y of the same colour with x + y =
f(z) (abstract; erdosproblems.com/439), https://doi.org/10.1017/S0963548305007169.
-/
public theorem monochromaticPowerSum_holds : monochromaticPowerSum := by
  intro k hk r c
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (c 0).isLt
  obtain ⟨D, hd, hm⟩ := mixing hk (by positivity : 0 < 1 / (8 * (r : ℝ)))
  obtain ⟨N, hn, hu⟩ := hm (8 * r ^ 2)
  let L := prog k D N
  have hL : 8 * r ^ 2 < L := hn.trans_le ((prog_inc k D).id_le N)
  have : NeZero L := ⟨by omega⟩
  let f := fun v : ℕ => 2 ^ (k - 1) + 2 ^ k * k ^ 2 * D * v
  obtain ⟨s, hs, hc, hcard⟩ := large_class hr hL (c ∘ f)
  obtain ⟨x, hx, y, hy, hxy, j, _, hj⟩ :=
    find_pair (L := L) (η := 1 / (8 * (r : ℝ))) k D N rfl (by positivity) hu s hs hcard
  obtain ⟨hp, hq, hne, he⟩ := lift_pair hk hd ((ZMod.val_injective L).ne hxy) hj
  exact ⟨f x.val, f y.val, hp, hq, hne, hc x hx y hy, _, he⟩

end

end MathlibExt.Combinatorics.MonochromaticSquareSumErdosProblem439Wanted
