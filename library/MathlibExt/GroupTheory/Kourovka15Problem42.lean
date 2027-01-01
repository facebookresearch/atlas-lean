/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import MathlibExt.GroupTheory.SpecificGroups.ThompsonGroupF
public import Batteries.Util.ProofWanted
import Mathlib.Analysis.InnerProductSpace.l2Space
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Cantor
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Generators

/-!
# The group algebra of Thompson's group `F` over `ℚ` fails the Ore condition

`SatisfiesOreCondition` is the condition that any two elements `a, b` of a semiring have a
relation `a * u = b * v` in which `u` and `v` are not both zero, and `conjecture` states it for the
group algebras of Thompson's group `F` over all fields. The theorem `conjecture_refuted` disproves
`conjecture`: the condition already fails over `ℚ`.

The proof has two independent halves.

* *Finite subsets of `F` expand.* There are a finite set `S` in `F` and a constant `c > 0` such that
  every nonempty finite subset `A` of `F` has a translate `A * h`, with `h` in `S`, that has at
  least `c * |A|` elements outside `A`. This is the argument of Kim and Lodha, carried out for
  averages over finite sets instead of invariant means. It codes finite sets of binary sequences by
  vectors in the unit ball of `ℓ²`, using a Lipschitz self-map of the ball that moves every point
  by at least a fixed distance. That map is built explicitly from the shift on `ℓ²`, with
  coordinates weighted by the norm of the tail that follows them.
* *Expansion contradicts the Ore condition.* Taking a sufficiently large power of `S ∪ {1}` gives
  a matrix over `ℚ[F]` with one more column than rows and trivial kernel.
  If `ℚ[F]` satisfied the Ore condition, then, as it has no zero divisors, column elimination would
  produce a nonzero kernel vector.

The group `F` acts on binary sequences by its two generators. The action is faithful and preserves
the lexicographic order, so `F` has a left-invariant linear order and `ℚ[F]` has no zero divisors.

## Main results

* `MathlibExt.GroupTheory.Kourovka15Problem42Wanted.conjecture_refuted`: it is not true that the
  group algebra of Thompson's group `F` satisfies the Ore condition over every field.

## Attribution and references

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-15.42`), CC BY 4.0; Kourovka Notebook (Khukhro–Mazurov eds.), Problem 15.42 (V. S. Guba).

* S.-h. Kim and Y. Lodha, *A note on the proof of nonamenability of F*, arXiv:2610.18360 (2026),
  <https://arxiv.org/abs/2610.18360>
* L. Bartholdi and D. Kielak, *Amenability of groups is characterized by Myhill's Theorem*,
  arXiv:1605.09133, <https://arxiv.org/abs/1605.09133>
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka15Problem42Wanted

open CannonFloydParry (ThompsonGroupF)

/-- The Ore condition in the form of Kourovka 15.42: for any `a, b` there are `u, v`, not both
zero, with `a * u = b * v`. -/
def SatisfiesOreCondition (R : Type*) [Semiring R] : Prop :=
  ∀ a b : R, ∃ u v : R, a * u = b * v ∧ (u ≠ 0 ∨ v ≠ 0)

/-- Kourovka 15.42: for every field `k`, the group algebra `k[F]` of R. Thompson's group `F`
satisfies the Ore condition. (A negative answer would show that `F` is not amenable; by the
editors' 2026 comment the problem is equivalent to the amenability of `F`, Kourovka 12.20.) -/
def conjecture : Prop :=
  ∀ (k : Type) [Field k], SatisfiesOreCondition (MonoidAlgebra k ThompsonGroupF)

open ThompsonGroupHowsonKourovka19Problem40Wanted (thompsonRelators)
open scoped Pointwise

/-! ### A Lipschitz self-map of the Hilbert ball that moves every point -/

/-- The real Hilbert space `ℓ²(ℕ)`. -/
private abbrev H := lp (fun _ : ℕ => ℝ) 2

private theorem summable_sq (x : H) : Summable fun n => x n ^ 2 := by
  have := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)
  simpa using this

private theorem norm_sq_eq (x : H) : ‖x‖ ^ 2 = ∑' n, x n ^ 2 := by
  have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using this

/-- The vector of `ℓ²` with the given square-summable coordinates. -/
private def mk (v : ℕ → ℝ) (h : Summable fun n => v n ^ 2) : H :=
  ⟨v, memℓp_gen (by simpa using h)⟩

@[simp]
private theorem mk_apply (v : ℕ → ℝ) (h) (n : ℕ) : mk v h n = v n := rfl

private theorem sum_le (x : H) (s : Finset ℕ) : ∑ n ∈ s, x n ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq]
  exact (summable_sq x).sum_le_tsum s fun _ _ => sq_nonneg _

private theorem abs_coord_le (x : H) (n : ℕ) : |x n| ≤ ‖x‖ := by
  simpa using lp.norm_apply_le_norm (p := 2) two_ne_zero x n

/-- The vector `x` without its first `n` coordinates. -/
private def drop (n : ℕ) (x : H) : H :=
  mk (fun k => x (k + n)) ((summable_nat_add_iff n).mpr (summable_sq x))

private theorem sum_add_drop (n : ℕ) (x : H) :
    ∑ k ∈ Finset.range n, x k ^ 2 + ‖drop n x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_eq x, norm_sq_eq]
  exact (summable_sq x).sum_add_tsum_nat_add n

private theorem drop_sub (n : ℕ) (x y : H) : drop n x - drop n y = drop n (x - y) := by
  ext k; simp [drop]

private theorem norm_drop_le (n : ℕ) (x : H) : ‖drop n x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← sum_add_drop n x]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem drop_drop (n : ℕ) (x : H) : drop 1 (drop n x) = drop (n + 1) x := by
  ext k; simp [drop, add_assoc, add_comm n 1]

private theorem drop_antitone (x : H) : Antitone fun n => ‖drop n x‖ :=
  antitone_nat_of_succ_le fun n => by rw [← drop_drop]; exact norm_drop_le _ _

/-- The tails of a vector of `ℓ²` tend to zero. -/
private theorem exists_drop_lt (x : H) {r : ℝ} (hr : 0 < r) : ∃ n, ‖drop n x‖ < r := by
  have h := (summable_sq x).hasSum.tendsto_sum_nat
  rw [← norm_sq_eq] at h
  obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds (sub_lt_self _ (pow_pos hr 2)))).exists
  exact ⟨n, lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith [sum_add_drop n x])⟩

/-- The weight of a coordinate, as a function of the norm `t` of the tail after it: it is `0` for
`t ≥ 2 / 3`, at least `3` for `t ≤ 1 / 3`, and at most `6` for `t ≥ 0`. -/
private noncomputable def weight (t : ℝ) : ℝ := max 0 (6 - 9 * t)

private theorem weight_nonneg (t : ℝ) : 0 ≤ weight t := le_max_left _ _
private theorem weight_le {t : ℝ} (ht : 0 ≤ t) : weight t ≤ 6 := max_le (by norm_num) (by linarith)
private theorem weight_eq_zero {t : ℝ} (ht : 2 / 3 ≤ t) : weight t = 0 := max_eq_left (by linarith)
private theorem three_le_weight {t : ℝ} (ht : t ≤ 1 / 3) : 3 ≤ weight t :=
  le_max_of_le_right (by linarith)
private theorem abs_weight_sub_le (s t : ℝ) : |weight s - weight t| ≤ 9 * |s - t| := by
  rw [weight, weight, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans_eq ?_
  rw [show 6 - 9 * s - (6 - 9 * t) = -(9 * (s - t)) by ring, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 9)]

/-- The coordinates of `push x`: first `1 / 2`, then the weighted coordinates of `x`. -/
private noncomputable def pushFun (x : H) : ℕ → ℝ
  | 0 => 1 / 2
  | n + 1 => x n * weight ‖drop (n + 1) x‖

private theorem summable_push (x : H) : Summable fun n => pushFun x n ^ 2 := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((summable_sq x).mul_right (6 ^ 2))
  change (x n * _) ^ 2 ≤ _
  rw [mul_pow]
  gcongr
  · exact weight_nonneg _
  · exact weight_le (norm_nonneg _)

/-- The vector `x`, with coordinates weighted by `weight` and shifted by one place, preceded by the
coordinate `1 / 2`. -/
private noncomputable def push (x : H) : H := mk (pushFun x) (summable_push x)

private theorem push_zero (x : H) : push x 0 = 1 / 2 := rfl
private theorem push_succ (x : H) (n : ℕ) : push x (n + 1) = x n * weight ‖drop (n + 1) x‖ := rfl

private theorem norm_sq_succ (x : H) : ‖x‖ ^ 2 = x 0 ^ 2 + ∑' n, x (n + 1) ^ 2 := by
  rw [norm_sq_eq]; exact (summable_sq x).tsum_eq_zero_add

private theorem push_lipschitz {x y : H} (hy : ‖y‖ ≤ 1) : ‖push x - push y‖ ≤ 16 * ‖x - y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_succ, lp.coeFn_sub, Pi.sub_apply, push_zero, push_zero, sub_self,
    zero_pow two_ne_zero, zero_add]
  have hterm (n : ℕ) : (push x - push y) (n + 1) ^ 2 ≤
      72 * (x - y) n ^ 2 + 162 * ‖x - y‖ ^ 2 * y n ^ 2 := by
    have h1 : |x n - y n| * weight ‖drop (n + 1) x‖ ≤ |x n - y n| * 6 :=
      mul_le_mul_of_nonneg_left (weight_le (norm_nonneg _)) (abs_nonneg _)
    have h2 : |weight ‖drop (n + 1) x‖ - weight ‖drop (n + 1) y‖| ≤ 9 * ‖x - y‖ := by
      refine (abs_weight_sub_le _ _).trans ?_
      gcongr
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [drop_sub]; exact norm_drop_le _ _
    have h3 : |(push x - push y) (n + 1)| ≤ 6 * |x n - y n| + 9 * ‖x - y‖ * |y n| := by
      rw [lp.coeFn_sub, Pi.sub_apply, push_succ, push_succ]
      calc _ = |(x n - y n) * weight ‖drop (n + 1) x‖ +
            y n * (weight ‖drop (n + 1) x‖ - weight ‖drop (n + 1) y‖)| := by congr 1; ring
        _ ≤ |x n - y n| * weight ‖drop (n + 1) x‖ +
            |y n| * |weight ‖drop (n + 1) x‖ - weight ‖drop (n + 1) y‖| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (weight_nonneg _)]
        _ ≤ |x n - y n| * 6 + |y n| * (9 * ‖x - y‖) := by gcongr
        _ = _ := by ring
    calc _ = |(push x - push y) (n + 1)| ^ 2 := (sq_abs _).symm
      _ ≤ (6 * |x n - y n| + 9 * ‖x - y‖ * |y n|) ^ 2 := by gcongr
      _ ≤ 2 * (6 * |x n - y n|) ^ 2 + 2 * (9 * ‖x - y‖ * |y n|) ^ 2 := by
        nlinarith [sq_nonneg (6 * |x n - y n| - 9 * ‖x - y‖ * |y n|)]
      _ = _ := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs, lp.coeFn_sub, Pi.sub_apply]; ring
  have hs1 := (summable_sq (x - y)).mul_left 72
  have hs2 := (summable_sq y).mul_left (162 * ‖x - y‖ ^ 2)
  calc _ ≤ ∑' n, (72 * (x - y) n ^ 2 + 162 * ‖x - y‖ ^ 2 * y n ^ 2) :=
        ((summable_nat_add_iff 1).mpr (summable_sq (push x - push y))).tsum_le_tsum hterm
          (hs1.add hs2)
    _ = 72 * ‖x - y‖ ^ 2 + 162 * ‖x - y‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left, ← norm_sq_eq, ← norm_sq_eq]
    _ ≤ 72 * ‖x - y‖ ^ 2 + 162 * ‖x - y‖ ^ 2 * 1 := by
      gcongr; exact pow_le_one₀ (norm_nonneg _) hy
    _ ≤ (16 * ‖x - y‖) ^ 2 := by nlinarith [sq_nonneg ‖x - y‖]

/-- The map `push` lengthens every vector with `‖x‖ ^ 2 ≤ 26 / 36`. -/
private theorem norm_push_sq_ge {x : H} (hx : ‖x‖ ^ 2 ≤ 26 / 36) :
    ‖x‖ ^ 2 + 1 / 36 ≤ ‖push x‖ ^ 2 := by
  classical
  let n := Nat.find (p := fun n => ‖drop (n + 1) x‖ ≤ 1 / 3) (by
    obtain ⟨n, hn⟩ := exists_drop_lt x (r := 1 / 3) (by norm_num)
    exact ⟨n, (drop_antitone x n.le_succ).trans hn.le⟩)
  have hn : ‖drop (n + 1) x‖ ≤ 1 / 3 := Nat.find_spec (p := fun n => ‖drop (n + 1) x‖ ≤ 1 / 3) _
  have hge : min (‖x‖ ^ 2) (1 / 9) ≤ ‖drop n x‖ ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · refine (min_le_left _ _).trans ?_
      rw [h0, ← sum_add_drop 0 x]; simp
    · refine (min_le_right _ _).trans ?_
      have := Nat.find_min (p := fun n => ‖drop (n + 1) x‖ ≤ 1 / 3) _ (Nat.sub_lt h0 one_pos)
      rw [show n - 1 + 1 = n by omega, not_le] at this
      nlinarith
  have hdrop : 9 * ‖drop n x‖ ^ 2 ≤ ‖drop (n + 1) (push x)‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, ← tsum_mul_left]
    refine ((summable_sq _).mul_left 9).tsum_le_tsum (fun k => ?_) (summable_sq _)
    change 9 * x (k + n) ^ 2 ≤ (x (k + n) * weight ‖drop (k + n + 1) x‖) ^ 2
    have : 3 ≤ weight ‖drop (k + n + 1) x‖ :=
      three_le_weight ((drop_antitone x (by omega)).trans hn)
    rw [mul_pow]
    nlinarith [sq_nonneg (x (k + n)), mul_self_le_mul_self (by norm_num) this]
  have h0 : (1 / 2 : ℝ) ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), push x k ^ 2 :=
    Finset.single_le_sum (f := fun k => push x k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr n.succ_pos)
  have := sum_add_drop (n + 1) (push x)
  rcases le_total (‖x‖ ^ 2) (1 / 9) with h | h
  · rw [min_eq_left h] at hge
    nlinarith [sq_nonneg ‖x‖]
  · rw [min_eq_right h] at hge
    nlinarith

/-- The radial retraction of `ℓ²` onto its unit ball. -/
private noncomputable def clamp (y : H) : H := (max 1 ‖y‖)⁻¹ • y

private theorem norm_clamp_le (y : H) : ‖clamp y‖ ≤ 1 := by
  rw [clamp, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
    inv_mul_le_one₀ (by positivity)]
  exact le_max_right _ _

private theorem clamp_lipschitz (x y : H) : ‖clamp x - clamp y‖ ≤ 2 * ‖x - y‖ := by
  have hx : (1 : ℝ) ≤ max 1 ‖x‖ := le_max_left _ _
  have hy : (1 : ℝ) ≤ max 1 ‖y‖ := le_max_left _ _
  have hm : |max 1 ‖y‖ - max 1 ‖x‖| ≤ ‖x - y‖ := by
    rw [max_comm 1, max_comm 1]
    refine (abs_max_sub_max_le_abs _ _ 1).trans ?_
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
  have e : clamp x - clamp y = (max 1 ‖x‖)⁻¹ • (x - y) +
      ((max 1 ‖x‖)⁻¹ * (max 1 ‖y‖ - max 1 ‖x‖)) • clamp y := by
    rw [clamp, clamp, smul_smul, smul_sub, sub_add, ← sub_smul]
    congr 2
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans hx),
    Real.norm_eq_abs]
  have hi : (max 1 ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hi0 : 0 ≤ (max 1 ‖x‖)⁻¹ := by positivity
  calc _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ * 1 := by
        gcongr
        exact norm_clamp_le y
    _ = _ := by ring

/-- The map `x ↦ clamp (push x)` moves every point of the unit ball by at least `1 / 72`. A vector
with `‖x‖ ^ 2 ≤ 26 / 36` becomes longer. If a longer vector moved by less than that, all its tails
would have norm at least `2 / 3`: as long as the tail after some first coordinates is that long, the
only nonzero one among the matching coordinates of `push x` is `1 / 2`. -/
private theorem displacement {x : H} (hx : ‖x‖ ≤ 1) : 1 / 72 ≤ ‖clamp (push x) - x‖ := by
  by_contra! hlt
  rcases le_or_gt (‖x‖ ^ 2) (26 / 36) with h | h
  · have h1 := norm_push_sq_ge h
    have h2 : ‖x‖ ^ 2 + 1 / 36 ≤ ‖clamp (push x)‖ ^ 2 := by
      rcases le_total ‖push x‖ 1 with h3 | h3
      · rwa [clamp, max_eq_left h3, inv_one, one_smul]
      · have : ‖clamp (push x)‖ = 1 := by
          rw [clamp, max_eq_right h3, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (by positivity)]
        rw [this]; linarith
    have h3 := norm_sub_norm_le (clamp (push x)) x
    have h4 := norm_clamp_le (push x)
    nlinarith [norm_nonneg x, norm_nonneg (clamp (push x))]
  · have hstuck (n : ℕ) : 2 / 3 ≤ ‖drop n x‖ := by
      induction n with
      | zero =>
        have h0 := sum_add_drop 0 x
        simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h0
        nlinarith [norm_nonneg (drop 0 x)]
      | succ n ih =>
        set z := clamp (push x) with hz
        have hc0 : 0 ≤ (max 1 ‖push x‖)⁻¹ := by positivity
        have hc1 : (max 1 ‖push x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
        have hz0 : z 0 = (max 1 ‖push x‖)⁻¹ * (1 / 2) := rfl
        have hzs (k : ℕ) (hk : k < n) : z (k + 1) = 0 := by
          change _ * (x k * weight ‖drop (k + 1) x‖) = 0
          rw [weight_eq_zero (ih.trans (drop_antitone x hk)), mul_zero, mul_zero]
        have hsum : ∑ k ∈ Finset.range (n + 1), x k ^ 2 ≤ 1 / 4 + 1 / 36 := by
          have hd := sum_le (z - x) (Finset.range (n + 1))
          have hd0 := abs_coord_le (z - x) 0
          rw [Finset.sum_range_succ'] at hd ⊢
          have hx' : ∑ k ∈ Finset.range n, x (k + 1) ^ 2 =
              ∑ k ∈ Finset.range n, (z - x) (k + 1) ^ 2 :=
            Finset.sum_congr rfl fun k hk => by
              rw [lp.coeFn_sub, Pi.sub_apply, hzs k (Finset.mem_range.mp hk)]; ring
          rw [hx']
          rw [lp.coeFn_sub, Pi.sub_apply] at hd0
          have e0 : (z - x) 0 = z 0 - x 0 := rfl
          rw [e0] at hd
          have hz1 : z 0 ≤ 1 / 2 := by rw [hz0]; linarith
          have hz2 : 0 ≤ z 0 := by rw [hz0]; positivity
          have := abs_le.mp hd0
          nlinarith [norm_nonneg (z - x)]
        have := sum_add_drop (n + 1) x
        nlinarith [norm_nonneg (drop (n + 1) x)]
    obtain ⟨n, hn⟩ := exists_drop_lt x (r := 2 / 3) (by norm_num)
    exact (hstuck n).not_gt hn

/-- There is a self-map of the unit ball of `ℓ²` that moves every point by at least some `δ > 0`
and whose Lipschitz constant has square at most `3 / 2`. -/
private theorem exists_map : ∃ (f : H → H) (δ : ℝ), 0 < δ ∧
    (∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1 ∧ δ ≤ ‖f x - x‖) ∧
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖f x - f y‖ ^ 2 ≤ 3 / 2 * ‖x - y‖ ^ 2 := by
  refine ⟨fun x => (199 / 200 : ℝ) • x + (1 / 200 : ℝ) • clamp (push x), 1 / 14400, by norm_num,
    fun x hx => ⟨?_, ?_⟩, fun x y _ hy => ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
    linarith [norm_clamp_le (push x)]
  · have e : (199 / 200 : ℝ) • x + (1 / 200 : ℝ) • clamp (push x) - x =
        (1 / 200 : ℝ) • (clamp (push x) - x) := by module
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [displacement hx]
  · have e : (199 / 200 : ℝ) • x + (1 / 200 : ℝ) • clamp (push x) -
        ((199 / 200 : ℝ) • y + (1 / 200 : ℝ) • clamp (push y)) =
        (199 / 200 : ℝ) • (x - y) + (1 / 200 : ℝ) • (clamp (push x) - clamp (push y)) := by module
    have h : ‖(199 / 200 : ℝ) • x + (1 / 200 : ℝ) • clamp (push x) -
        ((199 / 200 : ℝ) • y + (1 / 200 : ℝ) • clamp (push y))‖ ≤ 231 / 200 * ‖x - y‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (by norm_num)]
      linarith [clamp_lipschitz (push x) (push y), push_lipschitz (x := x) hy]
    calc _ ≤ (231 / 200 * ‖x - y‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ‖x - y‖]

/-! ### Finite sets coded by vectors, and expansion of finite subsets of a group -/

section
variable {X : Type*} (s : Bool → X → X) (hs : ∀ b, Function.Injective (s b))

/-- The preimage of the finite set `P` under the branch map `s b`. -/
private noncomputable def part (b : Bool) (P : Finset X) : Finset X := P.preimage (s b) (hs b).injOn

private theorem mem_part {b : Bool} {P : Finset X} {x : X} : x ∈ part s hs b P ↔ s b x ∈ P :=
  Finset.mem_preimage

variable (hd : ∀ x y, s false x ≠ s true y)
include hd in
private theorem card_part_lt {P : Finset X} (h : ∀ b, (part s hs b P).Nonempty) (b : Bool) :
    (part s hs b P).card < P.card := by
  classical
  obtain ⟨x, hx⟩ := h !b
  rw [mem_part] at hx
  rw [← Finset.card_image_of_injective _ (hs b)]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun he => ?_⟩)
  · exact Finset.image_subset_iff.mpr fun y hy => (mem_part s hs).mp hy
  · rw [← he, Finset.mem_image] at hx
    obtain ⟨y, -, hy⟩ := hx
    cases b
    · exact hd _ _ hy
    · exact hd _ _ hy.symm

open scoped Classical in
/-- The code of a finite set `P`: the value of `f` at the midpoint of the codes of the two parts
of `P` if both are nonempty, and `0` otherwise. -/
private noncomputable def code (hd : ∀ x y, s false x ≠ s true y) (f : H → H) (P : Finset X) : H :=
  if _h : ∀ b, (part s hs b P).Nonempty then
    f ((1 / 2 : ℝ) • (code hd f (part s hs false P) + code hd f (part s hs true P)))
  else 0
termination_by P.card
decreasing_by all_goals exact card_part_lt s hs hd _h _

private theorem norm_half_add_le {a b : H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_add_le a b]

private theorem norm_code_le {f : H → H} (hf : ∀ x, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) (P : Finset X) :
    ‖code s hs hd f P‖ ≤ 1 := by
  induction hn : P.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    subst hn
    rw [code]
    split_ifs with h
    · exact hf _ (norm_half_add_le (ih _ (card_part_lt s hs hd h _) _ rfl)
        (ih _ (card_part_lt s hs hd h _) _ rfl))
    · simp

/-- The composite of the branch maps along a list of bits. -/
private def iter : List Bool → X → X
  | [], x => x
  | b :: l, x => s b (iter l x)

include hs in
private theorem iter_injective : ∀ l, Function.Injective (iter s l)
  | [] => Function.injective_id
  | b :: l => (hs b).comp (iter_injective l)

/-- The squared distance between two midpoints, in terms of the six distances of the endpoints. -/
private theorem half_sub_half_sq (a b c d : H) :
    ‖(1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (c + d)‖ ^ 2 =
      1 / 4 * (‖a - c‖ ^ 2 + ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 + ‖b - d‖ ^ 2 - ‖a - b‖ ^ 2 -
        ‖c - d‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d, real_inner_comm b c,
    real_inner_comm b d, real_inner_comm c d]
  ring

private theorem sq_chain (y a b z : H) :
    ‖y - z‖ ^ 2 ≤ 4 * ‖a - y‖ ^ 2 + ‖a - b‖ ^ 2 + 2 * ‖(1 / 2 : ℝ) • (a + b) - z‖ ^ 2 := by
  have h1 : ‖y - z‖ ≤ ‖a - y‖ + 1 / 2 * ‖a - b‖ + ‖(1 / 2 : ℝ) • (a + b) - z‖ := by
    have e : y - z = -(a - y) + (1 / 2 : ℝ) • (a - b) + ((1 / 2 : ℝ) • (a + b) - z) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a - y‖ - 1 / 2 * ‖a - b‖),
    sq_nonneg (‖a - y‖ + 1 / 2 * ‖a - b‖ - ‖(1 / 2 : ℝ) • (a + b) - z‖)]

/-- Translating the summation set `A` by `h` changes the sum of a function with values in `[0, 4]`
by at most four times the number of elements of `A * h` outside `A`. -/
private theorem abs_sum_mul_right_sub_le {G : Type*} [Group G] [DecidableEq G] (ψ : G → ℝ)
    (h0 : ∀ g, 0 ≤ ψ g) (h4 : ∀ g, ψ g ≤ 4) (A : Finset G) (h : G) :
    |∑ g ∈ A, ψ (g * h) - ∑ g ∈ A, ψ g| ≤ 4 * ((A.image (· * h) \ A).card : ℝ) := by
  have hi : Function.Injective fun g : G => g * h := mul_left_injective h
  have e : ∑ g ∈ A, ψ (g * h) = ∑ g ∈ A.image (· * h), ψ g :=
    (Finset.sum_image hi.injOn).symm
  have hc : (A \ A.image (· * h)).card = (A.image (· * h) \ A).card :=
    Finset.card_sdiff_comm (Finset.card_image_of_injective _ hi).symm
  have hb (B : Finset G) : 0 ≤ ∑ g ∈ B, ψ g ∧ ∑ g ∈ B, ψ g ≤ 4 * (B.card : ℝ) :=
    ⟨Finset.sum_nonneg fun g _ => h0 g, by
      simpa [mul_comm] using Finset.sum_le_card_nsmul B ψ 4 fun g _ => h4 g⟩
  rw [e, ← Finset.sum_sdiff_sub_sum_sdiff, abs_le]
  have h1 := hb (A.image (· * h) \ A)
  have h2 := hb (A \ A.image (· * h))
  rw [hc] at h2
  constructor <;> linarith

include hs hd in
/-- Let `G` act on a nonempty type `X`, and let `s` be two injections of `X` with disjoint ranges.
If seven elements of `G` carry the pair of branches of `s` to the listed pairs of iterated branches,
then there are a finite `S` in `G` and `c > 0` such that every nonempty finite `A` has, for some `h`
in `S`, at least `c * |A|` elements of `A * h` outside `A`. -/
private theorem exists_moved [Nonempty X] {G : Type*} [Group G] [DecidableEq G]
    (ρ : G →* Equiv.Perm X)
    (hw : ∀ p ∈ [([false, false], [true]), ([false, false], [false, true]),
      ([false, false], [true, false]), ([false, false], [true, true]),
      ([false, true], [true, false]), ([false, true], [true, true]),
      ([true, false], [true, true])],
      ∃ h : G, ∀ x, ρ h (s false x) = iter s p.1 x ∧ ρ h (s true x) = iter s p.2 x) :
    ∃ (S : Finset G) (c : ℝ), 0 < c ∧ ∀ A : Finset G, A.Nonempty →
      ∃ h ∈ S, c * A.card ≤ ((A.image (· * h) \ A).card : ℝ) := by
  classical
  obtain ⟨f, δ, hδ, hf, hlip⟩ := exists_map
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
  obtain ⟨⟨h₀, H₀⟩, ⟨h₁, H₁⟩, ⟨h₂, H₂⟩, ⟨h₃, H₃⟩, ⟨h₄, H₄⟩, ⟨h₅, H₅⟩, ⟨h₆, H₆⟩⟩ := hw
  refine ⟨{h₀, h₁, h₂, h₃, h₄, h₅, h₆}, δ ^ 2 / 300, by positivity, fun A hA => ?_⟩
  by_contra! hcon
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let E : Finset X := A.biUnion fun g =>
    Finset.univ.image fun p : Bool × Bool => ρ g (s p.1 (s p.2 x₀))
  let K (l : List Bool) (g : G) : Finset X :=
    E.preimage (fun x => ρ g (iter s l x)) ((ρ g).injective.comp (iter_injective s hs l)).injOn
  have hK {l : List Bool} {g : G} {x : X} : x ∈ K l g ↔ ρ g (iter s l x) ∈ E := Finset.mem_preimage
  let y (l : List Bool) (g : G) : H := code s hs hd f (K l g)
  have hy (l g) : ‖y l g‖ ≤ 1 := norm_code_le s hs hd (fun x hx => (hf x hx).1) _
  let ψ (g : G) : ℝ := ‖y [false] g - y [true] g‖ ^ 2
  have h0 (g) : 0 ≤ ψ g := sq_nonneg _
  have h4 (g) : ψ g ≤ 4 := by
    have := (norm_sub_le (y [false] g) (y [true] g)).trans (add_le_add (hy _ g) (hy _ g))
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq (by norm_num)
  have hshift {h : G} {l m : List Bool}
      (hh : ∀ x, ρ h (s false x) = iter s l x ∧ ρ h (s true x) = iter s m x) (g : G) :
      ψ (g * h) = ‖y l g - y m g‖ ^ 2 := by
    have e1 : K [false] (g * h) = K l g := by
      ext x; rw [hK, hK, map_mul, Equiv.Perm.mul_apply, ← (hh x).1]; rfl
    have e2 : K [true] (g * h) = K m g := by
      ext x; rw [hK, hK, map_mul, Equiv.Perm.mul_apply, ← (hh x).2]; rfl
    simp only [ψ, y, e1, e2]
  have hrec (g) (hg : g ∈ A) (i : Bool) :
      y [i] g = f ((1 / 2 : ℝ) • (y [i, false] g + y [i, true] g)) := by
    have hp (j : Bool) : part s hs j (K [i] g) = K [i, j] g := by
      ext x; rw [mem_part, hK, hK]; rfl
    have hne : ∀ j, (part s hs j (K [i] g)).Nonempty := fun j => by
      refine ⟨x₀, ?_⟩
      rw [hp, hK]
      exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩⟩
    change code s hs hd f (K [i] g) = _
    rw [code, dite_eq_left hne, hp, hp]
  have hz (i g) : ‖(1 / 2 : ℝ) • (y [i, false] g + y [i, true] g)‖ ≤ 1 :=
    norm_half_add_le (hy _ _) (hy _ _)
  have ha (g) (hg : g ∈ A) : ψ g ≤ 3 / 8 * (ψ (g * h₂) + ψ (g * h₃) + ψ (g * h₄) + ψ (g * h₅) -
      ψ (g * h₁) - ψ (g * h₆)) := by
    have := hlip _ _ (hz false g) (hz true g)
    rw [← hrec g hg, ← hrec g hg, half_sub_half_sq] at this
    rw [hshift H₁, hshift H₂, hshift H₃, hshift H₄, hshift H₅, hshift H₆]
    linarith
  have hb (g) (hg : g ∈ A) : δ ^ 2 ≤ 4 * ψ (g * h₀) + ψ (g * h₁) + 1 / 2 * (ψ (g * h₂) +
      ψ (g * h₃) + ψ (g * h₄) + ψ (g * h₅) - ψ (g * h₁) - ψ (g * h₆)) := by
    have h1 := (hf _ (hz true g)).2
    rw [← hrec g hg] at h1
    have h2 := sq_chain (y [true] g) (y [false, false] g) (y [false, true] g)
      ((1 / 2 : ℝ) • (y [true, false] g + y [true, true] g))
    rw [half_sub_half_sq] at h2
    rw [hshift H₀, hshift H₁, hshift H₂, hshift H₃, hshift H₄, hshift H₅, hshift H₆]
    have h3 := pow_le_pow_left₀ hδ.le h1 2
    linarith
  have hA' := Finset.sum_le_sum ha
  have hB' := Finset.sum_le_sum hb
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hA' hB'
  have hs' (h) (hh : h ∈ ({h₀, h₁, h₂, h₃, h₄, h₅, h₆} : Finset G)) :=
    abs_le.mp ((abs_sum_mul_right_sub_le ψ h0 h4 A h).trans
      (mul_le_mul_of_nonneg_left (hcon h hh).le (by norm_num)))
  have k₀ := hs' h₀ (by simp)
  have k₁ := hs' h₁ (by simp)
  have k₂ := hs' h₂ (by simp)
  have k₃ := hs' h₃ (by simp)
  have k₄ := hs' h₄ (by simp)
  have k₅ := hs' h₅ (by simp)
  have k₆ := hs' h₆ (by simp)
  have hpos : 0 < (A.card : ℝ) * δ ^ 2 := by have := hA.card_pos; positivity
  have he : δ ^ 2 / 300 * (A.card : ℝ) = (A.card : ℝ) * δ ^ 2 / 300 := by ring
  rw [he] at k₀ k₁ k₂ k₃ k₄ k₅ k₆
  linarith [k₀.1, k₀.2, k₁.1, k₁.2, k₂.1, k₂.2, k₃.1, k₃.2, k₄.1, k₄.2, k₅.1, k₅.2, k₆.1, k₆.2]
end

/-- Let `c > 0`. If every nonempty finite set gains a proportion `c` of new elements under right
multiplication by some `h` in `S`, then right multiplication by the `k`-th power of `S ∪ {1}`
multiplies the size of a nonempty finite set by at least `(1 + c) ^ k`. -/
private theorem exists_growth {G : Type*} [Group G] [DecidableEq G] {S : Finset G} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ A : Finset G, A.Nonempty → ∃ h ∈ S, c * A.card ≤ ((A.image (· * h) \ A).card : ℝ))
    (A : Finset G) (hA : A.Nonempty) (k : ℕ) :
    (1 + c) ^ k * A.card ≤ ((A * insert 1 S ^ k).card : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set B := A * insert 1 S ^ k with hB
    have hBne : B.Nonempty := hA.mul (Finset.Nonempty.pow (Finset.insert_nonempty _ _))
    obtain ⟨t, ht, hle⟩ := h B hBne
    have hsub : B ∪ B.image (· * t) ⊆ A * insert 1 S ^ (k + 1) := by
      rw [pow_succ, ← mul_assoc, ← hB]
      refine Finset.union_subset (fun g hg => ?_) (Finset.image_subset_iff.mpr fun g hg => ?_)
      · simpa using Finset.mul_mem_mul hg (Finset.mem_insert_self 1 S)
      · exact Finset.mul_mem_mul hg (Finset.mem_insert_of_mem ht)
    have h1 : (B.card : ℝ) + ((B.image (· * t) \ B).card : ℝ) ≤
        ((A * insert 1 S ^ (k + 1)).card : ℝ) := by
      rw [← Nat.cast_add, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_self_eq_union]
      exact_mod_cast Finset.card_le_card hsub
    calc _ = (1 + c) * ((1 + c) ^ k * A.card) := by ring
      _ ≤ (1 + c) * (B.card : ℝ) := by gcongr
      _ ≤ _ := by linarith

/-! ### Expansion against the Ore condition -/

section Ore

open Polynomial (X C)

/-- Over a nontrivial ring without zero divisors that satisfies the Ore condition, a matrix with one
more column than rows kills a nonzero vector. -/
private theorem exists_kernel {R : Type*} [Ring R] [NoZeroDivisors R] [Nontrivial R]
    (ore : ∀ a b : R, ∃ u v : R, a * u = b * v ∧ (u ≠ 0 ∨ v ≠ 0)) :
    ∀ (n : ℕ) (M : Fin n → Fin (n + 1) → R), ∃ x : Fin (n + 1) → R, x ≠ 0 ∧
      ∀ i, ∑ j, M i j * x j = 0 := by
  intro n
  induction n with
  | zero => exact fun M => ⟨1, one_ne_zero, fun i => i.elim0⟩
  | succ n ih =>
    intro M
    obtain ⟨p, hp⟩ : ∃ p, ∀ i : Fin (n + 1), ∃ u v : R,
        M 0 p * u = M 0 (p.succAbove i) * v ∧ v ≠ 0 := by
      by_cases h : ∃ p, M 0 p ≠ 0
      · obtain ⟨p, hp⟩ := h
        refine ⟨p, fun i => ?_⟩
        obtain ⟨u, v, huv, hne⟩ := ore (M 0 p) (M 0 (p.succAbove i))
        refine ⟨u, v, huv, fun hv => ?_⟩
        rw [hv, mul_zero, mul_eq_zero] at huv
        exact hne.elim (fun hu => hu (huv.resolve_left hp)) (fun h => h hv)
      · push Not at h
        exact ⟨0, fun i => ⟨0, 1, by simp [h], one_ne_zero⟩⟩
    choose u v huv hv using hp
    obtain ⟨y, hy, hker⟩ := ih fun i j => M i.succ (p.succAbove j) * v j - M i.succ p * u j
    have key (i : Fin (n + 1)) (x : Fin (n + 1 + 1) → R)
        (hx : x = p.insertNth (-∑ j, u j * y j) fun j => v j * y j) :
        ∑ j, M i j * x j = ∑ j, (M i (p.succAbove j) * v j - M i p * u j) * y j := by
      subst hx
      rw [Fin.sum_univ_succAbove _ p]
      simp [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      abel
    refine ⟨p.insertNth (-∑ j, u j * y j) fun j => v j * y j, fun h0 => hy ?_, fun i => ?_⟩
    · funext j
      have := congrFun h0 (p.succAbove j)
      simpa [hv j] using this
    · rw [key i _ rfl]
      refine Fin.cases ?_ (fun i => hker i) i
      exact Finset.sum_eq_zero fun j _ => by rw [← huv j, sub_self, zero_mul]

universe u
open scoped Classical in
/-- For a finite index type with at most `2 ^ m` elements there are a finite nonempty type `Y` and a
subset of `Y` for each index such that, for every set `I` of indices and every `j` in `I`, a
proportion at least `1 / (8 * (m + 3) * |I|)` of `Y` lies in the subset of `j` and in that of no
other index in `I`. -/
private theorem exists_scale_sets (ι : Type u) [Fintype ι] (m : ℕ) (hm : Fintype.card ι ≤ 2 ^ m) :
    ∃ (Y : Type u) (_ : Fintype Y) (Z : ι → Y → Prop), Nonempty Y ∧ ∀ (I : Finset ι), ∀ j ∈ I,
      ∃ U : Finset Y, (∀ y ∈ U, Z j y ∧ ∀ i ∈ I, i ≠ j → ¬ Z i y) ∧
        (Fintype.card Y : ℝ) ≤ 8 * (m + 3) * I.card * U.card := by
  refine ⟨Fin (m + 3) × (ι → Fin (2 ^ (m + 3))), inferInstance,
    fun j y => (y.2 j : ℕ) < 2 ^ (m + 3 - (y.1 : ℕ)), inferInstance, fun I j hj =>
      ⟨Finset.univ.filter fun y => (y.2 j : ℕ) < 2 ^ (m + 3 - (y.1 : ℕ)) ∧
        ∀ i ∈ I, i ≠ j → ¬ (y.2 i : ℕ) < 2 ^ (m + 3 - (y.1 : ℕ)),
        fun y hy => (Finset.mem_filter.mp hy).2, ?_⟩⟩
  set d := I.card with hd
  have hd0 : d ≠ 0 := Finset.card_ne_zero_of_mem hj
  have hdm : d ≤ 2 ^ m := (Finset.card_le_univ I).trans hm
  set a := Nat.log 2 d with ha
  have ha1 : 2 ^ a ≤ d := Nat.pow_log_le_self 2 hd0
  have ha2 : d < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) d
  have ham : a ≤ m := (Nat.pow_le_pow_iff_right (by norm_num)).mp (ha1.trans hdm)
  set q := 2 ^ (m + 3 - (a + 2)) with hq
  set N := 2 ^ (m + 3) with hN
  have hpq : 2 ^ (a + 2) * q = N := by rw [hq, hN, ← pow_add]; congr 1; omega
  have hqN : q ≤ N := by rw [← hpq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  let F (i : ι) : Finset (Fin N) :=
    if i = j then Finset.univ.filter fun v => (v : ℕ) < q
    else if i ∈ I then Finset.univ.filter fun v => ¬ (v : ℕ) < q else Finset.univ
  have hlt : (Finset.univ.filter fun v : Fin N => (v : ℕ) < q).card = q := by
    rw [Fin.card_filter_val_lt, min_eq_right hqN]
  have hge : (Finset.univ.filter fun v : Fin N => ¬ (v : ℕ) < q).card = N - q := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun v => (v : ℕ) < q)
    rw [hlt, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hsub : ({(⟨a + 2, by omega⟩ : Fin (m + 3))} ×ˢ Fintype.piFinset F) ⊆
      Finset.univ.filter fun y : Fin (m + 3) × (ι → Fin N) =>
        (y.2 j : ℕ) < 2 ^ (m + 3 - (y.1 : ℕ)) ∧
          ∀ i ∈ I, i ≠ j → ¬ (y.2 i : ℕ) < 2 ^ (m + 3 - (y.1 : ℕ)) := by
    rintro ⟨l, v⟩ hy
    simp only [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset] at hy
    obtain ⟨rfl, hv⟩ := hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun i hi hij => ?_⟩
    · have := hv j
      simp only [F, ↓reduceIte, Finset.mem_filter] at this
      exact this.2
    · have := hv i
      simp only [F, hij, hi, ↓reduceIte, Finset.mem_filter] at this
      exact this.2
  have hprod : (Fintype.piFinset F).card = q * (N - q) ^ (d - 1) * N ^ (Iᶜ).card := by
    rw [Fintype.card_piFinset, ← Finset.prod_mul_prod_compl I, ← Finset.mul_prod_erase I _ hj]
    congr 1
    · congr 1
      · simp only [F, ↓reduceIte, hlt]
      · rw [Finset.prod_congr rfl (g := fun _ => N - q), Finset.prod_const,
          Finset.card_erase_of_mem hj]
        intro i hi
        simp only [F, Finset.ne_of_mem_erase hi, Finset.mem_of_mem_erase hi, ↓reduceIte, hge]
    · rw [Finset.prod_congr rfl (g := fun _ => N), Finset.prod_const]
      intro i hi
      have hiI := Finset.mem_compl.mp hi
      have hij : i ≠ j := fun h => hiI (h ▸ hj)
      simp [F, hij, hiI]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_singleton, one_mul, hprod] at hcard
  have hY : Fintype.card (Fin (m + 3) × (ι → Fin N)) = (m + 3) * (N ^ d * N ^ (Iᶜ).card) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      Finset.card_add_card_compl]
  have hbern : (N : ℝ) ^ (d - 1) ≤ 2 * ((N - q : ℕ) : ℝ) ^ (d - 1) := by
    have hNq : ((N - q : ℕ) : ℝ) = N * (1 + -(1 / 2 ^ (a + 2))) := by
      rw [Nat.cast_sub hqN, ← hpq]; push_cast; field_simp; ring
    have hb := one_add_mul_le_pow (a := -(1 / 2 ^ (a + 2) : ℝ)) (by
      have : (1 : ℝ) / 2 ^ (a + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      linarith) (d - 1)
    have hd1 : ((d - 1 : ℕ) : ℝ) ≤ 2 ^ (a + 1) := by
      exact_mod_cast (Nat.sub_le d 1).trans ha2.le
    have hhalf : ((d - 1 : ℕ) : ℝ) * (1 / 2 ^ (a + 2)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      calc _ ≤ (2 : ℝ) ^ (a + 1) := hd1
        _ = _ := by ring
    rw [hNq, mul_pow]
    have : (0 : ℝ) ≤ (N : ℝ) ^ (d - 1) := by positivity
    nlinarith
  have hNd : (N : ℝ) ^ d ≤ 8 * d * (q * ((N - q : ℕ) : ℝ) ^ (d - 1)) := by
    have h1 : (N : ℝ) ≤ 4 * d * q := by
      rw [← hpq]; push_cast
      have : (2 : ℝ) ^ a ≤ d := by exact_mod_cast ha1
      rw [show (2 : ℝ) ^ (a + 2) = 4 * 2 ^ a by ring]
      gcongr
    calc (N : ℝ) ^ d = N * N ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ (4 * d * q) * (2 * ((N - q : ℕ) : ℝ) ^ (d - 1)) := by gcongr
      _ = _ := by ring
  have hcard' : (q : ℝ) * ((N - q : ℕ) : ℝ) ^ (d - 1) * N ^ (Iᶜ).card ≤ _ :=
    (by push_cast; exact le_rfl : _ ≤ ((q * (N - q) ^ (d - 1) * N ^ (Iᶜ).card : ℕ) : ℝ)).trans
      (Nat.cast_le.mpr hcard)
  rw [hY]
  push_cast
  calc ((m : ℝ) + 3) * ((N : ℝ) ^ d * (N : ℝ) ^ (Iᶜ).card)
      ≤ (m + 3) * (8 * d * (q * ((N - q : ℕ) : ℝ) ^ (d - 1)) * (N : ℝ) ^ (Iᶜ).card) := by gcongr
    _ = 8 * (m + 3) * d * (q * ((N - q : ℕ) : ℝ) ^ (d - 1) * N ^ (Iᶜ).card) := by ring
    _ ≤ _ := by gcongr

section
variable {G : Type*} [Group G] [DecidableEq G]

open scoped Classical in
/-- Let `Z` assign to each element of `T` a subset of the finite nonempty type `Y` with the property
in `exists_scale_sets`. If `T * B` has more than `8 * (m + 3) * |B|` elements, then some `g` in `B`
has more than `|Y|` pairs `(s, y)` such that `y` lies in the subset of `s` and in that of no other
`t` in `T` with `t⁻¹ * (s * g)` in `B`. -/
private theorem exists_many_private (T : Finset G) (m : ℕ) {Y : Type*} [Fintype Y] [Nonempty Y]
    (Z : T → Y → Prop) (hZ : ∀ (I : Finset T), ∀ j ∈ I, ∃ U : Finset Y,
      (∀ y ∈ U, Z j y ∧ ∀ i ∈ I, i ≠ j → ¬ Z i y) ∧
        (Fintype.card Y : ℝ) ≤ 8 * (m + 3) * I.card * U.card)
    (B : Finset G) (hB : (8 * (m + 3) * B.card : ℝ) < (T * B).card) :
    ∃ g ∈ B, ∃ U : Finset (T × Y), Fintype.card Y < U.card ∧ ∀ p ∈ U, Z p.1 p.2 ∧
      ∀ t : T, (t : G)⁻¹ * (p.1 * g) ∈ B → t ≠ p.1 → ¬ Z t p.2 := by
  by_contra! hcon
  let I (h : G) : Finset T := Finset.univ.filter fun t => (t : G)⁻¹ * h ∈ B
  let u (s : T) (g : G) : Finset Y :=
    Finset.univ.filter fun y => Z s y ∧ ∀ i ∈ I (s * g), i ≠ s → ¬ Z i y
  have hu (g : G) : (Finset.univ.filter fun p : T × Y => Z p.1 p.2 ∧
      ∀ t : T, (t : G)⁻¹ * (p.1 * g) ∈ B → t ≠ p.1 → ¬ Z t p.2).card = ∑ s, (u s g).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_filter]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem {s : T} {g : G} (hg : g ∈ B) : s ∈ I (s * g) := by simp [I, hg]
  have hlow (s : T) (g : G) (hg : g ∈ B) :
      (Fintype.card Y : ℝ) * (1 / (I (s * g)).card) ≤ 8 * (m + 3) * (u s g).card := by
    have hpos : (0 : ℝ) < (I (s * g)).card := by exact_mod_cast Finset.card_pos.mpr ⟨s, hmem hg⟩
    rw [mul_one_div, div_le_iff₀ hpos]
    obtain ⟨U, hU, hle⟩ := hZ _ s (hmem hg)
    have hUu : U ⊆ u s g := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU y hy⟩
    calc (Fintype.card Y : ℝ) ≤ 8 * (m + 3) * (I (s * g)).card * U.card := hle
      _ ≤ 8 * (m + 3) * (I (s * g)).card * (u s g).card := by gcongr
      _ = _ := by ring
  have hone : ∑ p ∈ (Finset.univ : Finset T) ×ˢ B, (1 / ((I (p.1 * p.2)).card : ℝ)) =
      (T * B).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := T * B) (g := fun p : T × G => (p.1 : G) * p.2)
      fun p hp => Finset.mul_mem_mul p.1.2 (Finset.mem_product.mp hp).2, Finset.card_eq_sum_ones,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hc : ((Finset.univ ×ˢ B).filter fun p : T × G => (p.1 : G) * p.2 = h).card =
        (I h).card := by
      refine Finset.card_nbij' (fun p => p.1) (fun t => (t, (t : G)⁻¹ * h)) ?_ ?_ ?_ ?_
      · rintro ⟨t, g⟩ hp
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hp
        simp [I, ← hp.2, hp.1]
      · intro t ht
        simpa [I] using ht
      · rintro ⟨t, g⟩ hp
        simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq] at hp
        simp [← hp.2]
      · intro t _
        rfl
    have hpos : ((I h).card : ℝ) ≠ 0 := by
      obtain ⟨t, ht, g, hg, rfl⟩ := Finset.mem_mul.mp hh
      exact_mod_cast Finset.card_ne_zero_of_mem (hmem (s := ⟨t, ht⟩) hg)
    rw [Finset.sum_congr rfl (g := fun _ => 1 / ((I h).card : ℝ)) fun p hp => by
      rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, hc, nsmul_eq_mul, mul_one_div,
      div_self hpos, Nat.cast_one]
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card Y : ℝ) * (T * B).card ≤ 8 * (m + 3) * (B.card * Fintype.card Y) := by
    calc _ = ∑ p ∈ (Finset.univ : Finset T) ×ˢ B,
          (Fintype.card Y : ℝ) * (1 / ((I (p.1 * p.2)).card : ℝ)) := by
          rw [← hone, Finset.mul_sum]
      _ ≤ ∑ p ∈ (Finset.univ : Finset T) ×ˢ B, 8 * ((m : ℝ) + 3) * (u p.1 p.2).card :=
        Finset.sum_le_sum fun p hp => hlow p.1 p.2 (Finset.mem_product.mp hp).2
      _ = 8 * (m + 3) * ∑ g ∈ B, ∑ s, ((u s g).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_product_right]
      _ ≤ 8 * (m + 3) * ∑ g ∈ B, (Fintype.card Y : ℝ) := by
        gcongr with g hg
        have : ∑ s, (u s g).card ≤ Fintype.card Y := by
          rw [← hu]
          by_contra! hlt
          obtain ⟨p, hp, hp'⟩ := hcon g hg _ hlt
          have hp2 := (Finset.mem_filter.mp hp).2
          obtain ⟨t, ht, hne, hZt⟩ := hp' hp2.1
          exact hp2.2 t ht hne hZt
        exact_mod_cast this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 := mul_lt_mul_of_pos_left hB hY
  linarith

end

section
variable {G : Type*} [Group G] [DecidableEq G]

omit [DecidableEq G] in
open scoped Classical in
/-- One row of the matrix equation in `not_ore`, read as a relation between values of the
polynomials whose coefficients are those of the vector `x` at the points of the group. -/
private theorem sum_eval_eq_zero (T : Finset G) (Z : T → Prop) (lam : T → ℚ) {n : ℕ}
    (x : Fin n → MonoidAlgebra ℚ G)
    (hx : ∑ j : Fin n, (∑ s : T,
      if Z s then MonoidAlgebra.single (s : G) (lam s ^ (j : ℕ)) else 0) * x j = 0) (h : G) :
    ∑ s : T, (if Z s then
      (∑ j : Fin n, C ((x j).coeff ((s : G)⁻¹ * h)) * X ^ (j : ℕ)).eval (lam s) else 0) = 0 := by
  have hterm (s : T) : (if Z s then
      (∑ j : Fin n, C ((x j).coeff ((s : G)⁻¹ * h)) * X ^ (j : ℕ)).eval (lam s) else 0) =
      ∑ j : Fin n, ((if Z s then MonoidAlgebra.single (s : G) (lam s ^ (j : ℕ)) else 0) *
        x j).coeff h := by
    split_ifs with hs
    · rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        MonoidAlgebra.coeff_single_mul_apply, mul_comm]
    · simp
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_comm]
  have := congrArg (fun z => MonoidAlgebra.coeffAddEquiv z h) hx
  simpa [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] using this

/-- If left multiplication by a finite set `T` expands every nonempty finite set by a factor larger
than `8 * (m + 3)`, where `|T| ≤ 2 ^ m`, then the group algebra over `ℚ` of a group with unique
products does not satisfy the Ore condition. -/
private theorem not_ore [UniqueProds G] (T : Finset G) (m : ℕ) (hm : T.card ≤ 2 ^ m)
    (hT : ∀ B : Finset G, B.Nonempty → (8 * (m + 3) * B.card : ℝ) < (T * B).card) :
    ¬ ∀ a b : MonoidAlgebra ℚ G, ∃ u v, a * u = b * v ∧ (u ≠ 0 ∨ v ≠ 0) := by
  classical
  intro ore
  obtain ⟨Y, _, Z, _, hZ⟩ := exists_scale_sets T m (by simpa using hm)
  obtain ⟨lam, hlam⟩ : ∃ lam : T × Y → ℚ, Function.Injective lam :=
    ⟨fun p => (Fintype.equivFin (T × Y) p : ℕ), fun p q h =>
      (Fintype.equivFin (T × Y)).injective (Fin.val_injective (Nat.cast_injective h))⟩
  obtain ⟨e⟩ : Nonempty (Y ≃ Fin (Fintype.card Y)) := ⟨Fintype.equivFin Y⟩
  obtain ⟨x, hx0, hx⟩ := exists_kernel ore (Fintype.card Y) fun i j =>
    ∑ s : T, if Z s (e.symm i) then
      MonoidAlgebra.single (s : G) (lam (s, e.symm i) ^ (j : ℕ)) else 0
  let P (g : G) : Polynomial ℚ := ∑ j, C ((x j).coeff g) * X ^ (j : ℕ)
  let B : Finset G := Finset.univ.biUnion fun j => (x j).coeff.support
  have hPB {g : G} (hg : g ∉ B) : P g = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have : (x j).coeff g = 0 := by
      by_contra h
      exact hg (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩)
    rw [this, map_zero, zero_mul]
  have hBne : B.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr
      fun h => hj (MonoidAlgebra.coeff_eq_zero.mp h)
    exact ⟨g, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hg⟩⟩
  have hrow (y : Y) (h : G) :
      ∑ s : T, (if Z s y then (P ((s : G)⁻¹ * h)).eval (lam (s, y)) else 0) = 0 := by
    have := hx (e y)
    simp only [Equiv.symm_apply_apply] at this
    exact sum_eval_eq_zero T (fun s => Z s y) (fun s => lam (s, y)) x this h
  obtain ⟨g, hg, U, hcard, hU⟩ := exists_many_private T m Z hZ B (hT B hBne)
  have hP : P g = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P g)
      (U.image lam) ?_ ?_
    · rintro _ hr
      obtain ⟨⟨s, y⟩, hp, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hs, hpriv⟩ := hU _ hp
      have := hrow y (s * g)
      rw [Finset.sum_eq_single s, ite_eq_left hs, inv_mul_cancel_left] at this
      · exact this
      · intro t _ hts
        split_ifs with ht
        · rw [hPB fun hmem => hpriv t hmem hts ht, Polynomial.eval_zero]
        · rfl
      · exact fun h => (h (Finset.mem_univ s)).elim
    · rw [Finset.card_image_of_injective _ hlam]
      refine lt_of_le_of_lt ?_ hcard
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hg
  refine Finsupp.mem_support_iff.mp hj ?_
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff (j : ℕ)) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Fin.val_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Polynomial.coeff_zero] at hc
  exact hc
end

end Ore

/-! ### The action on binary sequences -/

open ThompsonV (Cantor)
open ThompsonV.Cantor (cons tail)

private abbrev BinSeq := Cantor

private theorem exists_cons (w : BinSeq) : ∃ b v, w = cons b v :=
  ⟨w 0, tail w, (ThompsonV.Cantor.cons_tail w).symm⟩

attribute [local simp] ThompsonV.Cantor.cons_inj

/-- The generator `x₀` acts by `ThompsonV.x0⁻¹` on the Cantor space. -/
private def rot : Equiv.Perm BinSeq := ThompsonV.x0⁻¹

/-- The permutation that applies `σ` after a first bit `1` (reusing `ThompsonV.iota [true]`). -/
private noncomputable def lift (σ : Equiv.Perm BinSeq) : Equiv.Perm BinSeq :=
  ThompsonV.iota [true] σ

private theorem rot_0 (v : BinSeq) :
    rot (cons false v) = cons false (cons false v) := by
  rw [rot]; exact ThompsonV.x0_inv_f v

private theorem rot_10 (v : BinSeq) :
    rot (cons true (cons false v)) = cons false (cons true v) := by
  rw [rot]; exact ThompsonV.x0_inv_tf v

private theorem rot_11 (v : BinSeq) :
    rot (cons true (cons true v)) = cons true v := by
  rw [rot]; exact ThompsonV.x0_inv_tt v

private theorem rot_symm_00 (v : BinSeq) :
    rot⁻¹ (cons false (cons false v)) = cons false v := by simp [rot]

private theorem rot_symm_01 (v : BinSeq) :
    rot⁻¹ (cons false (cons true v)) = cons true (cons false v) := by simp [rot]

private theorem rot_symm_1 (v : BinSeq) :
    rot⁻¹ (cons true v) = cons true (cons true v) := by simp [rot]

private theorem lift_0 (σ : Equiv.Perm BinSeq) (v : BinSeq) :
    lift σ (cons false v) = cons false v := by
  rw [lift]; exact ThompsonV.iota_t_f σ v

private theorem lift_1 (σ : Equiv.Perm BinSeq) (v : BinSeq) :
    lift σ (cons true v) = cons true (σ v) := by
  rw [lift]; exact ThompsonV.iota_t_t σ v

private theorem lift_symm_0 (σ : Equiv.Perm BinSeq) (v : BinSeq) :
    (lift σ)⁻¹ (cons false v) = cons false v := by
  rw [lift, ThompsonV.iota_t_inv]; exact ThompsonV.iota_t_f σ⁻¹ v

private theorem lift_symm_1 (σ : Equiv.Perm BinSeq) (v : BinSeq) :
    (lift σ)⁻¹ (cons true v) = cons true (σ⁻¹ v) := by
  rw [lift, ThompsonV.iota_t_inv]; exact ThompsonV.iota_t_t σ⁻¹ v

private theorem conj_lift_lift (σ : Equiv.Perm BinSeq) :
    rot⁻¹ * lift σ * rot = lift (lift σ) := by
  ext1 w
  simp only [Equiv.Perm.mul_apply]
  obtain ⟨_ | _, v, rfl⟩ := exists_cons w
  · rw [rot_0, lift_0, lift_0, rot_symm_00]
  · obtain ⟨_ | _, u, rfl⟩ := exists_cons v
    · rw [rot_10, lift_0, rot_symm_01, lift_1, lift_0]
    · rw [rot_11, lift_1, rot_symm_1, lift_1, lift_1]

private theorem commute_rot (σ : Equiv.Perm BinSeq) :
    Commute (rot * (lift rot)⁻¹) (lift (lift σ)) := by
  ext1 w
  simp only [Equiv.Perm.mul_apply]
  obtain ⟨_ | _, v, rfl⟩ := exists_cons w
  · rfl
  · obtain ⟨_ | _, u, rfl⟩ := exists_cons v
    · obtain ⟨_ | _, t, rfl⟩ := exists_cons u <;> rfl
    · rfl

/-- The first generator of Thompson's group. -/
private abbrev X₀ : ThompsonGroupF := PresentedGroup.of 0
/-- The second generator of Thompson's group. -/
private abbrev X₁ : ThompsonGroupF := PresentedGroup.of 1

/-- The action of Thompson's group on binary sequences. -/
private noncomputable def act : ThompsonGroupF →* Equiv.Perm BinSeq :=
  PresentedGroup.toGroup (f := ![rot, lift rot]) (by
    have h1 := (commute_rot rot).commutator_eq
    have h2 := (commute_rot (lift rot)).commutator_eq
    rw [commutatorElement_def, ← conj_lift_lift] at h1
    rw [commutatorElement_def, ← conj_lift_lift, ← conj_lift_lift] at h2
    rintro r (rfl | rfl)
    · simpa using h1
    · simpa [pow_two, mul_assoc] using h2)

private theorem act_X₀ : act X₀ = rot := by simp [act]
private theorem act_X₁ : act X₁ = lift rot := by simp [act]

/-- The two branch maps, which put the prefixes `001` and `10` in front of a sequence. -/
private def cone : Bool → BinSeq → BinSeq
  | false, w => cons false (cons false (cons true w))
  | true, w => cons true (cons false w)

/-- The generators `x₀, x₁, x₂, …` of the infinite presentation of Thompson's group. -/
private def gen : ℕ → ThompsonGroupF
  | 0 => X₀
  | n + 1 => X₀⁻¹ ^ n * X₁ * X₀ ^ n

private theorem gen_succ_succ (n : ℕ) : gen (n + 2) = X₀⁻¹ * gen (n + 1) * X₀ := by
  simp only [gen, pow_succ' X₀⁻¹, pow_succ X₀, mul_assoc]

/-- The permutation by which the generator with index `n` acts. -/
private noncomputable def level : ℕ → Equiv.Perm BinSeq
  | 0 => rot
  | n + 1 => lift (level n)

private theorem act_gen : ∀ n, act (gen n) = level n
  | 0 => act_X₀
  | 1 => by simp [gen, level, act_X₁]
  | n + 2 => by
    rw [gen_succ_succ, map_mul, map_mul, map_inv, act_X₀, act_gen (n + 1)]
    exact conj_lift_lift _

private theorem gen_one : gen 1 = X₁ := by simp [gen]

private theorem commute_gen_two : Commute (X₀ * X₁⁻¹) (gen 2) := by
  have h : (1 : ThompsonGroupF) = _ := (PresentedGroup.one_of_mem (rels := thompsonRelators)
    (Set.mem_insert _ _)).symm
  rw [← commutatorElement_eq_one_iff_commute, h]
  simp [commutatorElement_def, gen, X₀, X₁, PresentedGroup.of, mul_assoc]

private theorem commute_gen_three : Commute (X₀ * X₁⁻¹) (gen 3) := by
  have h : (1 : ThompsonGroupF) = _ := (PresentedGroup.one_of_mem (rels := thompsonRelators)
    (Set.mem_insert_of_mem _ rfl)).symm
  rw [← commutatorElement_eq_one_iff_commute, h]
  simp [commutatorElement_def, gen, X₀, X₁, PresentedGroup.of, mul_assoc]

/-- If `x₀ x₁⁻¹` commutes with the generator with index `n + 2`, then `x₁` conjugates it to the
generator with index `n + 3`, as `x₀` does. -/
private theorem gen_mul_one {n : ℕ} (h : Commute (X₀ * X₁⁻¹) (gen (n + 2))) :
    gen (n + 2) * gen 1 = gen 1 * gen (n + 3) := by
  rw [gen_one, gen_succ_succ (n + 1)]
  calc gen (n + 2) * X₁ = X₁ * X₀⁻¹ * (X₀ * X₁⁻¹ * gen (n + 2)) * X₁ := by group
    _ = X₁ * (X₀⁻¹ * gen (n + 2) * X₀) := by rw [h.eq]; group

private theorem gen_shift {a b c : ℕ} (h : gen (a + 1) * gen (b + 1) = gen (b + 1) * gen (c + 1)) :
    gen (a + 2) * gen (b + 2) = gen (b + 2) * gen (c + 2) := by
  simp only [gen_succ_succ]
  calc _ = X₀⁻¹ * (gen (a + 1) * gen (b + 1)) * X₀ := by group
    _ = _ := by rw [h]; group

private theorem gen_step (n : ℕ) : gen (n + 2) * gen (n + 1) = gen (n + 1) * gen (n + 3) := by
  induction n with
  | zero => exact gen_mul_one commute_gen_two
  | succ n ih => exact gen_shift ih

private theorem commute_gen (n : ℕ) :
    Commute (X₀ * X₁⁻¹) (gen (n + 2)) ∧ Commute (X₀ * X₁⁻¹) (gen (n + 3)) := by
  induction n with
  | zero => exact ⟨commute_gen_two, commute_gen_three⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have : gen (n + 4) = (gen (n + 2))⁻¹ * gen (n + 3) * gen (n + 2) := by
      rw [mul_assoc, gen_step (n + 1), inv_mul_cancel_left]
    rw [this]
    exact (ih.1.inv_right.mul_right ih.2).mul_right ih.1

/-- The relations of the infinite presentation: `x_n x_k = x_k x_{n+1}` for `k < n`. -/
private theorem gen_rel {k n : ℕ} (h : k < n) : gen n * gen k = gen k * gen (n + 1) := by
  obtain _ | k := k
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [Nat.succ_eq_add_one, gen_succ_succ]
    change gen (m + 1) * X₀ = X₀ * (X₀⁻¹ * gen (m + 1) * X₀)
    group
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    clear h
    induction k with
    | zero =>
      have := gen_mul_one (commute_gen m).1
      convert this using 3 <;> omega
    | succ k ih =>
      have := gen_shift (a := k + 1 + m) (b := k) (c := k + 1 + m + 1) ih
      convert this using 3 <;> omega

/-- The positive word with the given indices. -/
private def pw (l : List ℕ) : ThompsonGroupF := (l.map gen).prod

private theorem pw_cons (n : ℕ) (l : List ℕ) : pw (n :: l) = gen n * pw l := by simp [pw]

private theorem inv_gen_mul_pw (l : List ℕ) : ∀ k, ∃ p q, (gen k)⁻¹ * pw l = pw p * (pw q)⁻¹ := by
  induction l with
  | nil => exact fun k => ⟨[], [k], by simp [pw]⟩
  | cons n l ih =>
    intro k
    rcases lt_trichotomy k n with h | rfl | h
    · obtain ⟨p, q, hpq⟩ := ih k
      refine ⟨(n + 1) :: p, q, ?_⟩
      rw [pw_cons, pw_cons, mul_assoc, ← hpq, inv_mul_eq_iff_eq_mul]
      simp only [← mul_assoc]
      rw [← gen_rel h]; simp
    · exact ⟨l, [], by simp [pw]⟩
    · obtain ⟨p, q, hpq⟩ := ih (k + 1)
      refine ⟨n :: p, q, ?_⟩
      rw [pw_cons, pw_cons, mul_assoc, ← hpq, inv_mul_eq_iff_eq_mul]
      simp only [← mul_assoc]
      rw [gen_rel h]; simp

/-- Every element of Thompson's group is a quotient of two positive words. -/
private theorem exists_pw (g : ThompsonGroupF) : ∃ p q, g = pw p * (pw q)⁻¹ := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := thompsonRelators))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  have hr : ∀ x ∈ Set.range (PresentedGroup.of (rels := thompsonRelators)), ∃ k, x = gen k := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, gen_one.symm⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], [], by simp [pw]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨k, rfl⟩ := hr x hx
    obtain ⟨p, q, rfl⟩ := ih
    exact ⟨k :: p, q, by rw [pw_cons, mul_assoc]⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨k, rfl⟩ := hr x hx
    obtain ⟨p, q, rfl⟩ := ih
    obtain ⟨p', q', h⟩ := inv_gen_mul_pw p k
    refine ⟨p', q ++ q', ?_⟩
    rw [← mul_assoc, h]
    simp [pw, mul_assoc]

/-- A nonempty positive word can be rewritten to start with its smallest index. -/
private theorem pw_min : ∀ l : List ℕ, l ≠ [] →
    ∃ i l', pw l = gen i * pw l' ∧ l'.length + 1 = l.length ∧ ∀ j ∈ l', i ≤ j
  | [], h => (h rfl).elim
  | [n], _ => ⟨n, [], by simp [pw], rfl, by simp⟩
  | n :: m :: l, _ => by
    obtain ⟨i, l', h, hlen, hle⟩ := pw_min (m :: l) (by simp)
    rcases le_or_gt n i with hn | hn
    · refine ⟨n, i :: l', by rw [pw_cons, h, pw_cons], by simpa using hlen, ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hn, fun j hj => hn.trans (hle j hj)⟩
    · refine ⟨i, (n + 1) :: l', ?_, by simpa using hlen, ?_⟩
      · rw [pw_cons, h, pw_cons, ← mul_assoc, gen_rel hn, mul_assoc]
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, hle⟩

private theorem cons_lt {a b : Bool} {v w : BinSeq} :
    toLex (cons a v) < toLex (cons b w) ↔ a < b ∨ a = b ∧ toLex v < toLex w := by
  constructor
  · rintro ⟨_ | i, h, hi⟩
    · exact Or.inl hi
    · exact Or.inr ⟨h 0 i.succ_pos, i, fun j hj => h (j + 1) (Nat.succ_lt_succ hj), hi⟩
  · rintro (h | ⟨rfl, i, h, hi⟩)
    · exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim, h⟩
    · exact ⟨i + 1, fun j hj => by
        cases j with
        | zero => rfl
        | succ j => exact h j (Nat.lt_of_succ_lt_succ hj), hi⟩

private theorem cons_le {a : Bool} {v w : BinSeq} :
    toLex (cons a v) ≤ toLex (cons a w) ↔ toLex v ≤ toLex w := by
  refine not_lt.symm.trans ((not_congr (cons_lt.trans ?_)).trans not_lt)
  simp only [lt_self_iff_false, true_and, false_or]
  exact Iff.rfl

private theorem cons_false_le (u : BinSeq) : toLex (cons false u) ≤ toLex u := by
  refine not_lt.mp ?_
  rintro ⟨i, h, hi⟩
  have hu : ∀ j ≤ i, cons false u j = false := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun hj => (h j hj).trans (ih (Nat.le_of_succ_le hj))
  have h2 : u i < cons false u i := hi
  rw [hu i le_rfl] at h2
  exact absurd h2 (by cases u i <;> decide)

private theorem le_cons_true (u : BinSeq) : toLex u ≤ toLex (cons true u) := by
  refine not_lt.mp ?_
  rintro ⟨i, h, hi⟩
  have hu : ∀ j ≤ i, cons true u j = true := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun hj => (h j hj).symm.trans (ih (Nat.le_of_succ_le hj))
  have h2 : cons true u i < u i := hi
  rw [hu i le_rfl] at h2
  exact absurd h2 (by cases u i <;> decide)

/-- The permutation `σ` is strictly increasing for the lexicographic order. -/
private def Mono (σ : Equiv.Perm BinSeq) : Prop :=
  ∀ u v, toLex u < toLex v → toLex (σ u) < toLex (σ v)

private theorem mono_rot : Mono rot := by
  intro u v h
  obtain ⟨a, u, rfl⟩ := exists_cons u
  obtain ⟨b, v, rfl⟩ := exists_cons v
  obtain ⟨c, u, rfl⟩ := exists_cons u
  obtain ⟨d, v, rfl⟩ := exists_cons v
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [rot_0, rot_10, rot_11, cons_lt]

private theorem mono_lift {σ : Equiv.Perm BinSeq} (hσ : Mono σ) : Mono (lift σ) := by
  intro u v h
  obtain ⟨a, u, rfl⟩ := exists_cons u
  obtain ⟨b, v, rfl⟩ := exists_cons v
  rcases cons_lt.mp h with h' | ⟨rfl, h'⟩
  · obtain ⟨rfl, rfl⟩ := Bool.lt_iff.mp h'
    exact cons_lt.mpr (Or.inl h')
  · cases a
    · exact cons_lt.mpr (Or.inr ⟨rfl, h'⟩)
    · exact cons_lt.mpr (Or.inr ⟨rfl, hσ _ _ h'⟩)

private theorem mono_act (g : ThompsonGroupF) : Mono (act g) := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := thompsonRelators))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · change Mono (act X₀); rw [act_X₀]; exact mono_rot
    · change Mono (act X₁); rw [act_X₁]; exact mono_lift mono_rot
  | one => intro u v h; simpa using h
  | mul x y _ _ hx hy =>
    intro u v h
    rw [map_mul]
    exact hx _ _ (hy _ _ h)
  | inv x _ hx =>
    intro u v h
    by_contra hcon
    have key : ∀ w, act x (act x⁻¹ w) = w := fun w => by simp
    rcases (not_lt.mp hcon).lt_or_eq with h' | h'
    · have := hx _ _ h'
      rw [key, key] at this
      exact lt_asymm h this
    · have := congrArg (fun z => toLex (act x (ofLex z))) h'
      simp only [ofLex_toLex, key] at this
      exact h.ne this.symm

/-- The sequence `1 ⋯ 1 0 1 1 1 ⋯` with `n` ones before the zero. The generator with index `n` moves
it, and the generators with larger index fix it. -/
private def pt : ℕ → BinSeq
  | 0 => cons false fun _ => true
  | n + 1 => cons true (pt n)

private theorem level_le : ∀ (n : ℕ) (w : BinSeq), toLex (level n w) ≤ toLex w
  | 0, w => by
    obtain ⟨a, u, rfl⟩ := exists_cons w
    cases a
    · change toLex (cons false (cons false u)) ≤ _
      exact cons_le.mpr (cons_false_le u)
    · obtain ⟨b, v, rfl⟩ := exists_cons u
      cases b
      · exact (cons_lt.mpr (Or.inl (by decide))).le
      · change toLex (cons true v) ≤ _
        exact cons_le.mpr (le_cons_true v)
  | n + 1, w => by
    obtain ⟨a, u, rfl⟩ := exists_cons w
    cases a
    · exact le_rfl
    · exact cons_le.mpr (level_le n u)

private theorem level_pt_lt : ∀ n, toLex (level n (pt n)) < toLex (pt n)
  | 0 => by
    refine cons_lt.mpr (Or.inr ⟨rfl, ?_⟩)
    exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim, by decide⟩
  | n + 1 => cons_lt.mpr (Or.inr ⟨rfl, level_pt_lt n⟩)

private theorem level_pt_eq : ∀ {m n : ℕ}, n < m → level m (pt n) = pt n
  | _ + 1, 0, _ => rfl
  | _ + 1, _ + 1, h => congrArg (cons true) (level_pt_eq (Nat.lt_of_succ_lt_succ h))

private theorem act_pw_le (l : List ℕ) (w : BinSeq) : toLex (act (pw l) w) ≤ toLex w := by
  induction l with
  | nil => simp [pw]
  | cons n l ih =>
    rw [pw_cons, map_mul, act_gen]
    exact (level_le n _).trans ih

private theorem act_pw_eq {l : List ℕ} {n : ℕ} (h : ∀ j ∈ l, n < j) : act (pw l) (pt n) = pt n := by
  induction l with
  | nil => simp [pw]
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [pw_cons, map_mul, act_gen, Equiv.Perm.mul_apply, ih h.2, level_pt_eq h.1]

private theorem act_gen_mul_pw_lt (i : ℕ) (l : List ℕ) :
    toLex (act (gen i * pw l) (pt i)) < toLex (pt i) := by
  rw [map_mul, act_gen, Equiv.Perm.mul_apply]
  rcases (act_pw_le l (pt i)).lt_or_eq with h | h
  · exact (level_le i _).trans_lt h
  · rw [show act (pw l) (pt i) = pt i from h]
    exact level_pt_lt i

/-- Positive words that act in the same way are equal. -/
private theorem pw_eq_of_act : ∀ (n : ℕ) (l m : List ℕ), l.length ≤ n → act (pw l) = act (pw m) →
    pw l = pw m := by
  have one_ne : ∀ l, l ≠ [] → act (pw l) ≠ 1 := fun l hl h => by
    obtain ⟨i, l', hl', -⟩ := pw_min l hl
    have := act_gen_mul_pw_lt i l'
    rw [← hl', h] at this
    exact lt_irrefl _ this
  have index_le : ∀ i j l' m', (∀ k ∈ m', j ≤ k) → act (gen i * pw l') = act (gen j * pw m') →
      j ≤ i := fun i j l' m' hm h => by
    by_contra hij
    have h1 := act_gen_mul_pw_lt i l'
    rw [h, ← pw_cons, act_pw_eq] at h1
    · exact lt_irrefl _ h1
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, fun k hk => by have := hm k hk; omega⟩
  intro n
  induction n with
  | zero =>
    intro l m hl h
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    by_contra hne
    exact one_ne m (by rintro rfl; exact hne rfl) (by rw [← h]; simp [pw])
  | succ n ih =>
    intro l m hl h
    by_cases hl0 : l = []
    · subst hl0
      by_contra hne
      exact one_ne m (by rintro rfl; exact hne rfl) (by rw [← h]; simp [pw])
    by_cases hm0 : m = []
    · subst hm0
      exact (one_ne l hl0 (by rw [h]; simp [pw])).elim
    obtain ⟨i, l', h1, hlen, hi⟩ := pw_min l hl0
    obtain ⟨j, m', h2, -, hj⟩ := pw_min m hm0
    rw [h1, h2] at h ⊢
    obtain rfl := le_antisymm (index_le j i m' l' hi h.symm) (index_le i j l' m' hj h)
    rw [ih l' m' (by omega) (by simpa using h)]

/-- Thompson's group acts faithfully on binary sequences. -/
private theorem act_injective : Function.Injective act := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨p, q, rfl⟩ := exists_pw g
  rw [map_mul, map_inv, mul_inv_eq_one] at hg
  rw [pw_eq_of_act _ p q le_rfl hg, mul_inv_cancel]

/-- Thompson's group has unique products, since it has a left-invariant linear order. -/
private theorem uniqueProds : UniqueProds ThompsonGroupF := by
  obtain ⟨ι, i, hi⟩ : ∃ (ι : Type) (i : ι → BinSeq), Function.Surjective i :=
    ⟨BinSeq, id, Function.surjective_id⟩
  obtain ⟨_, _⟩ := exists_wellFoundedLT (α := ι)
  let e : ThompsonGroupF → Lex (ι → Lex BinSeq) := fun g => toLex fun j => toLex (act g (i j))
  have he : Function.Injective e := fun g h hgh => act_injective <| Equiv.ext fun w => by
    obtain ⟨j, rfl⟩ := hi w
    exact congrFun (congrArg ofLex hgh) j
  let _ : LinearOrder ThompsonGroupF := LinearOrder.lift' e he
  have : MulLeftStrictMono ThompsonGroupF := ⟨fun g a b h => by
    obtain ⟨j, h1, h2⟩ := (h : e a < e b)
    refine (⟨j, fun k hk => ?_, ?_⟩ : e (g * a) < e (g * b))
    · have h3 : act a (i k) = act b (i k) := h1 k hk
      change toLex (act (g * a) _) = toLex (act (g * b) _)
      simp only [map_mul, Equiv.Perm.mul_apply, h3]
    · have h3 : toLex (act a (i j)) < toLex (act b (i j)) := h2
      change toLex (act (g * a) _) < toLex (act (g * b) _)
      simp only [map_mul, Equiv.Perm.mul_apply]
      exact mono_act g _ _ h3⟩
  infer_instance

/-! ### The conclusion -/

private theorem cone_injective : ∀ b, Function.Injective (cone b)
  | false => fun v w h => by simpa [cone] using h
  | true => fun v w h => by simpa [cone] using h

section Words

private theorem word_eq (h : ThompsonGroupF) (u v : List Bool)
    (h1 : ∀ x, act h (cone false x) = iter cone u x)
    (h2 : ∀ x, act h (cone true x) = iter cone v x) :
    ∃ g : ThompsonGroupF, ∀ x, act g (cone false x) = iter cone u x ∧
      act g (cone true x) = iter cone v x :=
  ⟨h, fun x => ⟨h1 x, h2 x⟩⟩

private theorem act_mul_apply (g h : ThompsonGroupF) (w : BinSeq) :
    act (g * h) w = act g (act h w) := by
  rw [map_mul, Equiv.Perm.mul_apply]

private theorem act_inv_X₀ (w : BinSeq) : act X₀⁻¹ w = rot⁻¹ w := by
  rw [map_inv, act_X₀]

private theorem act_inv_X₁ (w : BinSeq) : act X₁⁻¹ w = (lift rot)⁻¹ w := by
  rw [map_inv, act_X₁]

private theorem act_X₀_apply (w : BinSeq) : act X₀ w = rot w := by rw [act_X₀]

private theorem act_X₁_apply (w : BinSeq) : act X₁ w = lift rot w := by rw [act_X₁]

local macro "eval_word" : tactic => `(tactic| (
  dsimp only [iter, cone]
  repeat
    first
      | rw [act_mul_apply]
      | rw [act_X₀_apply]
      | rw [act_X₁_apply]
      | rw [act_inv_X₀]
      | rw [act_inv_X₁]
      | rw [rot_0]
      | rw [rot_10]
      | rw [rot_11]
      | rw [rot_symm_00]
      | rw [rot_symm_01]
      | rw [rot_symm_1]
      | rw [lift_0]
      | rw [lift_1]
      | rw [lift_symm_0]
      | rw [lift_symm_1]))

private theorem word1 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [false, false] x ∧
    act h (cone true x) = iter cone [true] x :=
  word_eq (X₀ * X₀ * X₁ * X₁ * X₁ * X₀⁻¹ * X₀⁻¹ * X₁⁻¹ * X₁⁻¹ * X₀⁻¹) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

private theorem word2 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [false, false] x ∧
    act h (cone true x) = iter cone [false, true] x :=
  word_eq (X₀ * X₀ * X₁ * X₁ * X₁ * X₀⁻¹ * X₀⁻¹ * X₀⁻¹ * X₁) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

private theorem word3 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [false, false] x ∧
    act h (cone true x) = iter cone [true, false] x :=
  word_eq (X₁ * X₁ * X₁ * X₀ * X₀ * X₁ * X₁ * X₁ * X₀⁻¹ * X₀⁻¹ * X₁⁻¹ * X₁⁻¹ * X₁⁻¹ * X₀⁻¹) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

private theorem word4 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [false, false] x ∧
    act h (cone true x) = iter cone [true, true] x :=
  word_eq (X₁ * X₀ * X₀ * X₁ * X₁ * X₁ * X₀⁻¹ * X₀⁻¹ * X₁⁻¹ * X₁⁻¹ * X₁⁻¹ * X₀⁻¹ * X₁) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

private theorem word5 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [false, true] x ∧
    act h (cone true x) = iter cone [true, false] x :=
  word_eq (X₁ * X₁ * X₁ * X₀ * X₀ * X₁ * X₀⁻¹ * X₁ * X₀⁻¹ * X₁⁻¹ * X₁⁻¹ * X₀⁻¹) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

private theorem word6 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [false, true] x ∧
    act h (cone true x) = iter cone [true, true] x :=
  word_eq (X₁ * X₀ * X₀ * X₁ * X₀⁻¹ * X₁ * X₀⁻¹ * X₁⁻¹ * X₁⁻¹ * X₀⁻¹ * X₁) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

private theorem word7 : ∃ h : ThompsonGroupF, ∀ x,
    act h (cone false x) = iter cone [true, false] x ∧
    act h (cone true x) = iter cone [true, true] x :=
  word_eq (X₁ * X₁ * X₁ * X₀⁻¹ * X₀⁻¹ * X₀⁻¹ * X₁) _ _
    (fun _ => by eval_word) (fun _ => by eval_word)

end Words

/-- Seven elements of Thompson's group that carry the pair of branches of `cone` to the pairs of
iterated branches needed in `exists_moved`. -/
private theorem words : ∀ p ∈ [([false, false], [true]), ([false, false], [false, true]),
      ([false, false], [true, false]), ([false, false], [true, true]),
      ([false, true], [true, false]), ([false, true], [true, true]),
      ([true, false], [true, true])],
    ∃ h : ThompsonGroupF, ∀ x, act h (cone false x) = iter cone p.1 x ∧
      act h (cone true x) = iter cone p.2 x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨word1, word2, word3, word4, word5, word6, word7⟩

/-- The group algebra of Thompson's group over `ℚ` does not satisfy the Ore condition. -/
private theorem not_satisfies_ore : ¬ ∀ a b : MonoidAlgebra ℚ ThompsonGroupF,
    ∃ u v, a * u = b * v ∧ (u ≠ 0 ∨ v ≠ 0) := by
  classical
  have := uniqueProds
  obtain ⟨S, c, hc, hS⟩ := exists_moved cone cone_injective (fun x y => by simp [cone]) act words
  set T := insert 1 S with hT
  set r := T.card with hr
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 8 * ((r * k : ℕ) + 3 : ℝ) < (1 + c) ^ k := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (lt_add_of_pos_right 1 hc)).const_mul
      (8 * (r : ℝ))
    have h2 := (tendsto_pow_const_div_const_pow_of_one_lt 0 (lt_add_of_pos_right 1 hc)).const_mul 24
    have h3 := h1.add h2
    rw [mul_zero, mul_zero, add_zero] at h3
    obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds one_pos)).exists
    refine ⟨k, ?_⟩
    have hpos : 0 < (1 + c) ^ k := by positivity
    rw [pow_one, pow_zero, mul_div_assoc', mul_div_assoc', ← add_div, div_lt_one hpos] at hk
    push_cast
    linarith
  refine not_ore (T ^ k)⁻¹ (r * k) ?_ fun B hB => ?_
  · rw [Finset.card_inv]
    calc (T ^ k).card ≤ r ^ k := Finset.card_pow_le
      _ ≤ (2 ^ r) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
      _ = 2 ^ (r * k) := (pow_mul _ _ _).symm
  · have h := exists_growth hc hS B⁻¹ hB.inv k
    rw [Finset.card_inv, ← hT] at h
    have e : ((T ^ k)⁻¹ * B).card = (B⁻¹ * T ^ k).card := by
      rw [← Finset.card_inv, mul_inv_rev, inv_inv]
    rw [e]
    refine lt_of_lt_of_le ?_ h
    have : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    gcongr

/-- **The group ring of Thompson's group F does not satisfy the Ore condition (claim).**
For some field $k$, the group algebra $k[F]$ of R. Thompson's group $F$ does not satisfy
`SatisfiesOreCondition`. This is the negation of `conjecture` (Kourovka Notebook, Problem 15.42).

Sources:
- E. I. Khukhro and V. D. Mazurov (eds.), *Unsolved Problems in Group Theory. The Kourovka
  Notebook*, arXiv:1401.0300, Problem 15.42.
- S.-h. Kim and Y. Lodha, *A note on the proof of nonamenability of F*, arXiv:2610.18360 (2026),
  <https://arxiv.org/abs/2610.18360> (Theorem 0.1, unrefereed: they state that $F$ is nonamenable,
  citing a preprint by OpenAI, 23 September 2026, unrefereed).
-/
public theorem conjecture_refuted : ¬ conjecture := fun h => not_satisfies_ore (h ℚ)

end MathlibExt.GroupTheory.Kourovka15Problem42Wanted
