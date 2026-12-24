/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd
import MathlibExt.RingTheory.PowerSeries.LagrangeBurmannCoefficient
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coefficient formula for saturated regular simple stacks

We work in `ℚ⟦x⟧⟦z⟧`, with `x` marking positions and `z` marking pairs. Write `d = m - 1`.
A stack counted by `S` is either empty, starts with a free position, or starts with a pair.
In the last case the inside is a saturated stack of length at least `d`, counted by `T`;
the suffix is arbitrary saturated. Thus a paired block has series `W = z x² T`.

Let `E r` restrict exterior free positions to the first `r` positions. After an initial free
position the remainder belongs to `E d`; within `E (r + 1)` for `r < d`, an initial free
position leaves `E r`, and an initial pair leaves a suffix in `E 0`. Eliminating these
auxiliary series gives a single equation for `W`, to which we apply Lagrange–Bürmann.
-/

noncomputable section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountOneOfOdd
open PowerSeries Finset

private abbrev Series := PowerSeries (PowerSeries ℚ)
private abbrev ClassPred := ℕ → Finset (ℕ × ℕ) → Prop
private def x : Series := C X
private def series (d : ℕ) (P : ClassPred) : Series :=
  mk fun k => mk fun n => ((stackSet d P n k).card : ℚ)

private def inside (d : ℕ) : Series :=
  mk fun k => mk fun n => if d ≤ n then (saturatedCount (d + 1) n k : ℚ) else 0

private def block (d : ℕ) : Series := X * (x ^ 2 * inside d)

private theorem coeff_block (d n k : ℕ) (P : ClassPred) :
    coeff (n + 1) (coeff k (block d * series d P)) =
      ∑ j ∈ Ico (d + 1) (n + 1), ∑ a ∈ range k,
        ((stackSet d (NoAdd d) (j - 1) a).card : ℚ) *
          (stackSet d P (n + 1 - j - 1) (k - 1 - a)).card := by
  rw [block, mul_assoc, mul_assoc, x, ← map_pow]
  cases k with
  | zero => simp [coeff_zero_X_mul]
  | succ k =>
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ n =>
      rw [ite_eq_left (by omega), show n + 1 + 1 - 2 = n by omega, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, Finset.sum_comm (s := Ico _ _)]
      refine sum_congr rfl fun a _ => ?_
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [inside, series, coeff_mk, ite_mul, zero_mul, ← sum_filter,
        card_stackSet_noAdd, Nat.add_sub_cancel]
      refine sum_bij' (fun i _ => i + 1) (fun j _ => j - 1) ?_ ?_ ?_ ?_ ?_
      · simp only [mem_filter, mem_range, mem_Ico]; intros; omega
      · simp only [mem_filter, mem_range, mem_Ico]; intros; omega
      · intros; omega
      · simp only [mem_Ico]; intros; omega
      · intro i hi
        rw [Nat.add_sub_cancel, show n + 1 + 1 - (i + 1) - 1 = n - i by omega]

private theorem split_series (d : ℕ) (P Q R : ClassPred) (h0 : P 0 ∅)
    (hf : ∀ n A, P (n + 1) (A.image (up 1)) ↔ Q n A)
    (hp : ∀ j t N A B, N = j + 1 + t → d + 1 ≤ j → IsStack d (j - 1) A →
      (P N (glue j A B) ↔ NoAdd d (j - 1) A ∧ R t B)) :
    series d P = 1 + x * series d Q + block d * series d R := by
  classical
  apply PowerSeries.ext
  intro k
  apply PowerSeries.ext
  intro n
  rw [map_add, map_add, map_add, map_add, x, coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, block, mul_assoc, mul_assoc, x, ← map_pow]
    cases k with
    | zero => simp [series, coeff_one, card_stacks_zero_zero d P h0, coeff_zero_X_mul]
    | succ k =>
      rw [coeff_succ_X_mul, coeff_C_mul, coeff_X_pow_mul']
      have hem : stackSet d P 0 (k + 1) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro A hA
        obtain ⟨ha, -, hc⟩ := mem_stacks.mp hA
        obtain ⟨p, h⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
        exact Nat.not_lt_zero _ (ha.1 p h).2
      simp [series, coeff_one, hem]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_block, coeff_one, apply_ite (coeff (n + 1)), coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, map_zero, ite_self, zero_add, series, coeff_mk]
    rw [card_stacks_eq, card_free d P Q hf,
      sum_congr rfl fun j hj => card_pair d P (NoAdd d) R hp _ _ j
        (mem_Ico.mp hj).1 (mem_Ico.mp hj).2]
    push_cast
    rfl

private def bounded (d r : ℕ) : ClassPred := fun n A => NoAdd d n A ∧ ExtZ r n A

private theorem bounded_split (d r : ℕ) (hr : r ≤ d) :
    series d (bounded d r) = 1 + x * (if r = 0 then 0 else series d (bounded d (r - 1))) +
      block d * series d (bounded d 0) := by
  let Q : ClassPred := fun n A => r ≠ 0 ∧ bounded d (r - 1) n A
  have hQ : (if r = 0 then 0 else series d (bounded d (r - 1))) = series d Q := by
    split_ifs with h
    · have hem (n k : ℕ) : stackSet d Q n k = ∅ := by
        ext A
        simp [mem_stacks, Q, h]
      apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
      simp [series, hem]
    · simp [Q, h]
  rw [hQ]
  apply split_series
  · simp [bounded, NoAdd, ExtZ]
  · intro n A
    cases r with
    | zero =>
      have h : ¬ ExtZ 0 (n + 1) (A.image (up 1)) :=
        fun he => he 0 (by omega) (by omega) (ext_up_zero A)
      simp [bounded, Q, h]
    | succ r =>
      simp only [Q, bounded, noAdd_up, extZ_up, Nat.add_sub_cancel, ne_eq, Nat.succ_ne_zero,
        not_false_eq_true, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun v hv hvd => h.2 v hv (by omega)⟩, h.2⟩⟩
  · intro j t N A B hN hj hA
    unfold bounded
    rw [noAdd_glue hN hA, extZ_glue (by omega) hN hA]
    simp [NoExt, ExtZ, and_assoc]

private theorem bounded_geom (d r : ℕ) (hr : r ≤ d) :
    (1 - x) * series d (bounded d r) = (1 - x ^ (r + 1)) * series d (bounded d 0) := by
  induction r with
  | zero => rw [pow_one]
  | succ r ih =>
    have hz := bounded_split d 0 (Nat.zero_le d)
    simp only [↓reduceIte, mul_zero, add_zero] at hz
    rw [bounded_split d (r + 1) hr, ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ _ (r + 1)]
    linear_combination x * ih (by omega) - (1 - x) * hz

private theorem all_split (d : ℕ) :
    series d (NoAdd d) = 1 + x * series d (bounded d d) + block d * series d (NoAdd d) :=
  split_series d _ _ _ (by simp [NoAdd]) (fun _ A => noAdd_up A)
    (fun _ _ _ _ _ hN _ hA => noAdd_glue hN hA)

private theorem inside_eq (d : ℕ) : inside d = series d (NoAdd d) - ∑ i ∈ range d, x ^ i := by
  apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
  simp only [inside, series, coeff_mk, map_sub, map_sum, card_stackSet_noAdd, x, ← map_pow,
    coeff_C]
  by_cases hk : k = 0
  · subst k
    simp only [↓reduceIte, coeff_X_pow, sum_ite_eq, mem_range]
    by_cases hn : d ≤ n
    · simp [hn, Nat.not_lt.mpr hn]
    · simp [hn, Nat.lt_of_not_ge hn, saturatedCount_zero_of_le (show n ≤ d + 1 by omega)]
  · simp only [ite_eq_right hk, map_zero, sum_const_zero, sub_zero]
    split_ifs with h
    · rfl
    · cases k with
      | zero => contradiction
      | succ k => rw [saturatedCount_succ_of_le (by omega), Nat.cast_zero]

/-! ### The functional equation and its bivariate coefficients -/

private def numer (d : ℕ) (w : Series) : Series :=
  w - w ^ 2 + x * w + x ^ d * (1 - w) ^ 2 - x ^ (d + 2)

private theorem inside_equation (d : ℕ) :
    (1 - x) * (1 - block d) ^ 2 * inside d = numer d (block d) := by
  have hz := bounded_split d 0 (Nat.zero_le d)
  simp only [↓reduceIte, mul_zero, add_zero] at hz
  rw [inside_eq, numer]
  linear_combination (1 - x) * (1 - block d) * all_split d +
    x * (1 - block d) * bounded_geom d d le_rfl + x * (1 - x ^ (d + 1)) * hz -
    (1 - block d) ^ 2 * mul_neg_geom_sum x d

private abbrev Bi := MvPowerSeries (Fin 2) ℚ

private def idx (n k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 k

private theorem idx_proj (e : Fin 2 →₀ ℕ) : idx (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [idx]

private theorem idx_eq (n k : ℕ) (e : Fin 2 →₀ ℕ) : idx n k = e ↔ n = e 0 ∧ k = e 1 := by
  constructor
  · rintro rfl
    simp [idx]
  · rintro ⟨rfl, rfl⟩
    exact idx_proj e

private def nestFn (f : Bi) : Series :=
  mk fun k => mk fun n => MvPowerSeries.coeff (idx n k) f

private theorem nest_mul (f g : Bi) : nestFn (f * g) = nestFn f * nestFn g := by
  apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
  rw [coeff_mul, map_sum]
  simp only [nestFn, coeff_mk, MvPowerSeries.coeff_mul, coeff_mul]
  rw [← sum_product']
  refine sum_bij' (fun p _ => ((p.1 1, p.2 1), (p.1 0, p.2 0)))
    (fun p _ => (idx p.2.1 p.1.1, idx p.2.2 p.1.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    rw [mem_antidiagonal] at h
    have he := (idx_eq n k (a + b)).mp h.symm
    simp only [mem_product, mem_antidiagonal]
    exact ⟨he.2.symm, he.1.symm⟩
  · rintro ⟨⟨a, b⟩, c, e⟩ h
    simp only [mem_product, mem_antidiagonal] at h
    rw [mem_antidiagonal, eq_comm, idx_eq]
    simp [idx, h.1, h.2]
  · intro p _; simp only [idx_proj]
  · intro p _; simp [idx]
  · intro p _; simp only [idx_proj]

private theorem nest_C (q : ℚ) : nestFn (MvPowerSeries.C q) = C (C q) := by
  apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
  simp only [nestFn, coeff_mk, MvPowerSeries.coeff_C, idx_eq, Finsupp.zero_apply, coeff_C]
  split_ifs <;> simp_all [coeff_C]

private def nest : Bi →+* Series where
  toFun := nestFn
  map_one' := by simpa using nest_C 1
  map_zero' := by simpa using nest_C 0
  map_add' f g := by
    apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
    simp [nestFn]
  map_mul' := nest_mul

private theorem nest_fst : nest (MvPowerSeries.X 0) = x := by
  change nestFn (MvPowerSeries.X 0) = x
  apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
  simp only [nestFn, coeff_mk, MvPowerSeries.coeff_X, idx_eq, x, coeff_C]
  split_ifs <;> simp_all [coeff_X]

private theorem nest_snd : nest (MvPowerSeries.X 1) = X := by
  change nestFn (MvPowerSeries.X 1) = X
  apply PowerSeries.ext; intro k; apply PowerSeries.ext; intro n
  simp only [nestFn, coeff_mk, MvPowerSeries.coeff_X, idx_eq, coeff_X]
  split_ifs <;> simp_all [coeff_one]

private def phi (d : ℕ) := nest (stackSeries (d + 1) 0)

private theorem stack_mul (d k : ℕ) :
    ((k + 1 : ℕ) : Series) * nest (stackSeries (d + 1) k) *
      ((1 - x) * (1 - X) ^ 2) ^ (k + 1) = numer d X ^ (k + 1) := by
  let D : Bi := MvPowerSeries.C (k + 1 : ℚ) * (1 - MvPowerSeries.X 0) ^ (k + 1) *
    (1 - MvPowerSeries.X 1) ^ (2 * (k + 1))
  have hD : MvPowerSeries.constantCoeff D ≠ 0 := by
    simpa [D] using (show (k : ℚ) + 1 ≠ 0 by positivity)
  have h : stackSeries (d + 1) k * D = stackNumerator (d + 1) ^ (k + 1) := by
    change _ * D⁻¹ * D = _
    rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ hD, mul_one]
  have h' := congrArg nest h
  simp only [D, stackNumerator, Nat.add_sub_cancel, map_mul, map_pow, map_sub, map_add, map_one,
    map_natCast, nest_fst, nest_snd, pow_mul] at h'
  rw [mul_pow, Nat.cast_add, Nat.cast_one, mul_comm (↑k + 1 : Series), mul_assoc,
    ← mul_assoc (↑k + 1 : Series)]
  exact h'

private theorem denominator_ne : (1 - x) * (1 - (X : Series)) ^ 2 ≠ 0 := by
  intro h
  have := congrArg (fun a : Series => constantCoeff (constantCoeff a)) h
  simp [x] at this

private theorem phi_equation (d : ℕ) :
    phi d * ((1 - x) * (1 - X) ^ 2) = numer d X := by
  simpa [phi] using stack_mul d 0

private theorem phi_pow (d k : ℕ) :
    phi d ^ (k + 1) = ((k + 1 : ℕ) : Series) * nest (stackSeries (d + 1) k) := by
  apply mul_right_cancel₀ (pow_ne_zero (k + 1) denominator_ne)
  rw [← mul_pow, phi_equation, stack_mul]

/-! ### Lagrange inversion for the series of paired blocks -/

private theorem block_hasSubst (d : ℕ) : HasSubst (block d) :=
  HasSubst.of_constantCoeff_zero' (by simp [block])

private theorem block_fixed (d : ℕ) : block d = X * subst (block d) (x ^ 2 * phi d) := by
  have hs := block_hasSubst d
  have hx : subst (block d) x = x := subst_C _
  have h1 : subst (block d) (1 : Series) = 1 := by
    rw [← map_one (C (R := PowerSeries ℚ)), subst_C, map_one, map_one]
  have h := congrArg (fun f : Series => subst (block d) f) (phi_equation d)
  simp only [numer, subst_mul hs, subst_sub hs, subst_pow hs, subst_add hs, h1, hx,
    subst_X hs] at h
  have hne : (1 - x) * (1 - block d) ^ 2 ≠ 0 := by
    intro he
    have := congrArg (fun a : Series => constantCoeff (constantCoeff a)) he
    simp [x, block] at this
  have hi : subst (block d) (phi d) = inside d := by
    apply mul_right_cancel₀ hne
    rw [mul_comm (inside d), inside_equation]
    exact h
  rw [subst_mul hs, subst_pow hs, hx, hi]
  rfl

private theorem inside_coeff (d k : ℕ) :
    coeff k (inside d) = X ^ (2 * k) * coeff k (nest (stackSeries (d + 1) k)) := by
  have h := fps_lagrange_burmann_coeff' (block d) (x ^ 2 * phi d) X (block_fixed d)
    (k + 1) (Nat.succ_pos k)
  rw [subst_X (block_hasSubst d), derivative_X, one_mul, Nat.add_sub_cancel, block,
    coeff_succ_X_mul, mul_pow, phi_pow, x, ← pow_mul, ← map_pow, ← map_pow, coeff_C_mul,
    coeff_C_mul, coeff_natCast_mul, Nat.mul_succ, pow_add] at h
  have hn : ((k + 1 : ℕ) : PowerSeries ℚ) ≠ 0 := by
    intro he
    have hq := congrArg constantCoeff he
    rw [map_natCast, map_zero] at hq
    exact (Nat.cast_ne_zero.mpr k.succ_ne_zero) hq
  apply mul_left_cancel₀ hn
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℚ)))
  linear_combination h

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

namespace WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks PowerSeries

/-- **Enumeration of saturated regular simple stacks by a coefficient formula.** For natural numbers
`m`, `n` and `k` with $m \ge 1$ and $n \ge m - 1$, the number $R_s(n, k; m)$ of saturated
$m$-regular simple stacks on $[n]$ with $k$ arcs is the coefficient of $x^{n-2k} y^k$ in

$$\frac{\bigl(y - y^2 + xy + x^{m-1}(1-y)^2 - x^{m+1}\bigr)^{k+1}}
{(k+1)(1-x)^{k+1}(1-y)^{2(k+1)}},$$

which is $0$ when $2k > n$.

Source: Q. Guo, Y. Jin, L. H. Sun and M. Weng, *A semi-bijective algorithm for saturated extended
2-regular simple stacks*, arXiv:2112.13087 (2021), Theorem 2, equation (3.2). -/
public theorem saturatedCount_eq_saturatedFormula (m n k : ℕ) (hm : 1 ≤ m)
    (hn : m ≤ n + 1) :
    (saturatedCount m n k : ℚ) = saturatedFormula m n k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have h := congrArg (coeff n) (inside_coeff d k)
  rw [inside, coeff_mk, coeff_mk, ite_eq_left (by omega), coeff_X_pow_mul'] at h
  rw [h, saturatedFormula]
  split_ifs
  · change coeff _ (coeff k (nestFn (stackSeries (d + 1) k))) = _
    rw [nestFn, coeff_mk, coeff_mk]
    rfl
  · rfl

end WantedExt.Biology.ComputationalBiology.SaturatedRegularSimpleStacksWanted
