/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Signed counts of partitions into distinct parts

For a predicate `P` on the parts, the sum of `(-1) ^ (number of parts)` over the partitions
of `n` into distinct parts that satisfy `P` is the `n`-th coefficient of the product of
`1 - q ^ a` over the `a` that satisfy `P`. `sum_neg_one_pow_card_of_tendsto` reads these
signed counts off an identity that gives the limit of the truncated products as a series
`∑ j, s j * q ^ e j` on the punctured unit disc: the truncated products converge to the
generating function of the signed counts by dominated convergence, and two power series
that agree on the punctured unit disc have equal coefficients.
-/

open Filter Topology
open scoped Polynomial PowerSeries PowerSeries.WithPiTopology

namespace MetaMathlibExt.SignedDistinctParts

@[expose] public section

section Bridge

variable (P : ℕ → Prop) [DecidablePred P]

/-- `indicatorSucc P i` is `1` when `P (i + 1)` holds and `0` otherwise, so that
`∏ i ∈ Finset.range N, (1 - indicatorSucc P i * q ^ (i + 1))` is the product of `1 - q ^ a` over
the `a ≤ N` that satisfy `P`. -/
def indicatorSucc (i : ℕ) : ℤ := if P (i + 1) then 1 else 0

private lemma indicatorSucc_nonneg (i : ℕ) : 0 ≤ indicatorSucc P i := by
  unfold indicatorSucc; split_ifs <;> omega

private lemma indicatorSucc_le_one (i : ℕ) : indicatorSucc P i ≤ 1 := by
  unfold indicatorSucc; split_ifs <;> omega

/-- The factor `1 - indicatorSucc P i * X ^ (i + 1)` of `negProd P N`. -/
private noncomputable def negFac (i : ℕ) : ℤ[X] :=
  1 + Polynomial.C (-indicatorSucc P i) * Polynomial.X ^ (i + 1)

/-- The factor `1 + indicatorSucc P i * X ^ (i + 1)` of `posProd P N`. -/
private noncomputable def posFac (i : ℕ) : ℤ[X] :=
  1 + Polynomial.C (indicatorSucc P i) * Polynomial.X ^ (i + 1)

/-- The polynomial `∏ i ∈ Finset.range N, (1 - indicatorSucc P i * X ^ (i + 1))`. -/
private noncomputable def negProd (N : ℕ) : ℤ[X] := ∏ i ∈ Finset.range N, negFac P i

/-- The polynomial `∏ i ∈ Finset.range N, (1 + indicatorSucc P i * X ^ (i + 1))`, whose
coefficients bound those of `negProd P N` in absolute value. -/
private noncomputable def posProd (N : ℕ) : ℤ[X] := ∏ i ∈ Finset.range N, posFac P i

private lemma coeff_mul_one_add (p : ℤ[X]) (c : ℤ) (a n : ℕ) :
    (p * (1 + Polynomial.C c * Polynomial.X ^ a)).coeff n =
      p.coeff n + c * (if a ≤ n then p.coeff (n - a) else 0) := by
  rw [mul_add, mul_one, ← mul_assoc, mul_comm p (Polynomial.C c), mul_assoc, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']

private lemma posProd_succ_coeff (N n : ℕ) :
    (posProd P (N + 1)).coeff n = (posProd P N).coeff n +
      indicatorSucc P N * (if N + 1 ≤ n then (posProd P N).coeff (n - (N + 1)) else 0) := by
  rw [posProd, Finset.prod_range_succ]
  exact coeff_mul_one_add _ _ _ _

private lemma negProd_succ_coeff (N n : ℕ) :
    (negProd P (N + 1)).coeff n = (negProd P N).coeff n +
      (-indicatorSucc P N) * (if N + 1 ≤ n then (negProd P N).coeff (n - (N + 1)) else 0) := by
  rw [negProd, Finset.prod_range_succ]
  exact coeff_mul_one_add _ _ _ _

/-- If every coefficient of `posProd P N` is nonnegative, then so is the term
`indicatorSucc P N * (if N + 1 ≤ n then (posProd P N).coeff (n - (N + 1)) else 0)` that
`posProd_succ_coeff` adds to the `n`-th coefficient. -/
private lemma shift_term_nonneg (N n : ℕ) (h : ∀ m, 0 ≤ (posProd P N).coeff m) :
    0 ≤ indicatorSucc P N * (if N + 1 ≤ n then (posProd P N).coeff (n - (N + 1)) else 0) := by
  refine mul_nonneg (indicatorSucc_nonneg P N) ?_
  split_ifs
  · exact h _
  · exact le_rfl

private lemma posProd_coeff_nonneg (N n : ℕ) : 0 ≤ (posProd P N).coeff n := by
  induction N generalizing n with
  | zero => simp [posProd, Polynomial.coeff_one]; split_ifs <;> omega
  | succ N ih =>
    rw [posProd_succ_coeff]
    exact add_nonneg (ih n) (shift_term_nonneg P N n ih)

private lemma abs_negProd_coeff_le (N n : ℕ) :
    |(negProd P N).coeff n| ≤ (posProd P N).coeff n := by
  induction N generalizing n with
  | zero => simp [negProd, posProd, Polynomial.coeff_one]; split_ifs <;> simp
  | succ N ih =>
    rw [posProd_succ_coeff, negProd_succ_coeff]
    refine (abs_add_le _ _).trans ?_
    have h1 := ih n
    have h3 : |(-indicatorSucc P N) *
          (if N + 1 ≤ n then (negProd P N).coeff (n - (N + 1)) else 0)| ≤
        indicatorSucc P N * (if N + 1 ≤ n then (posProd P N).coeff (n - (N + 1)) else 0) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (indicatorSucc_nonneg P N)]
      refine mul_le_mul_of_nonneg_left ?_ (indicatorSucc_nonneg P N)
      split_ifs
      · exact ih _
      · simp
    omega

private lemma posProd_coeff_mono (N n : ℕ) :
    (posProd P N).coeff n ≤ (posProd P (N + 1)).coeff n := by
  rw [posProd_succ_coeff]
  exact le_add_of_nonneg_right (shift_term_nonneg P N n (posProd_coeff_nonneg P N))

/-- For any `c : ℕ → ℤ` and `n ≤ N`, the `n`-th coefficient of
`∏ i ∈ range N, (1 + C (c i) * X ^ (i + 1))` equals that of the same product over `range n`:
the factors with `i ≥ n` only affect coefficients of degree greater than `n`. -/
private lemma coeff_prod_one_add_stable (c : ℕ → ℤ) {n N : ℕ} (h : n ≤ N) :
    (∏ i ∈ Finset.range N, (1 + Polynomial.C (c i) * Polynomial.X ^ (i + 1))).coeff n =
      (∏ i ∈ Finset.range n, (1 + Polynomial.C (c i) * Polynomial.X ^ (i + 1))).coeff n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have hn : ¬ (N + 1 ≤ n) := by omega
    rw [Finset.prod_range_succ, coeff_mul_one_add, ih]
    simp [hn]

private lemma posProd_coeff_stable {n N : ℕ} (h : n ≤ N) :
    (posProd P N).coeff n = (posProd P n).coeff n :=
  coeff_prod_one_add_stable (fun i => indicatorSucc P i) h

private lemma negProd_coeff_stable {n N : ℕ} (h : n ≤ N) :
    (negProd P N).coeff n = (negProd P n).coeff n :=
  coeff_prod_one_add_stable (fun i => -indicatorSucc P i) h

/-- The uniform bound on the coefficients of the partial products. -/
private noncomputable def bnd (n : ℕ) : ℤ := (posProd P n).coeff n

private lemma abs_negProd_coeff_le_bnd (N n : ℕ) : |(negProd P N).coeff n| ≤ bnd P n := by
  refine (abs_negProd_coeff_le P N n).trans ?_
  have hmono : Monotone fun M => (posProd P M).coeff n :=
    monotone_nat_of_le_succ fun M => posProd_coeff_mono P M n
  calc (posProd P N).coeff n ≤ (posProd P (max N n)).coeff n := hmono (le_max_left _ _)
    _ = bnd P n := posProd_coeff_stable P (le_max_right _ _)


/-! ### Analytic side -/

private lemma hasSum_eval₂ (p : ℤ[X]) (q : ℂ) :
    HasSum (fun n : ℕ => (p.coeff n : ℂ) * q ^ n) (p.eval₂ (Int.castRingHom ℂ) q) := by
  rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℂ) (Nat.lt_succ_self p.natDegree)]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
    simpa [Finset.mem_range] using hn)
  simp [this]

private lemma eval₂_negFac (A : Type*) [CommRing A] (x : A) (i : ℕ) :
    (negFac P i).eval₂ (Int.castRingHom A) x = 1 - (indicatorSucc P i : A) * x ^ (i + 1) := by
  rw [negFac, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp [sub_eq_add_neg]

private lemma eval₂_posFac (A : Type*) [CommRing A] (x : A) (i : ℕ) :
    (posFac P i).eval₂ (Int.castRingHom A) x = 1 + (indicatorSucc P i : A) * x ^ (i + 1) := by
  rw [posFac, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  simp

private lemma eval₂_negProd (N : ℕ) (q : ℂ) :
    (negProd P N).eval₂ (Int.castRingHom ℂ) q =
      ∏ i ∈ Finset.range N, (1 - (indicatorSucc P i : ℂ) * q ^ (i + 1)) := by
  rw [negProd, Polynomial.eval₂_finsetProd]
  exact Finset.prod_congr rfl fun i _ => eval₂_negFac P ℂ q i

private lemma summable_bnd_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n : ℕ => (bnd P n : ℝ) * x ^ n := by
  have hgeo : Summable fun i : ℕ => x ^ (i + 1) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one h0 h1).mul_right x
  refine summable_of_sum_range_le (c := Real.exp (∑' i : ℕ, x ^ (i + 1)))
    (fun n => mul_nonneg (by exact_mod_cast posProd_coeff_nonneg P n n) (pow_nonneg h0 n))
    fun M => ?_
  -- partial sum is bounded by the value of a polynomial
  have hstab : ∀ n ∈ Finset.range M, (bnd P n : ℝ) * x ^ n =
      ((posProd P M).coeff n : ℝ) * x ^ n := by
    intro n hn
    rw [bnd, posProd_coeff_stable P (Finset.mem_range.mp hn).le]
  rw [Finset.sum_congr rfl hstab]
  set p := posProd P M
  have hK : ∑ n ∈ Finset.range M, ((p.coeff n : ℤ) : ℝ) * x ^ n ≤
      ∑ n ∈ Finset.range (max M (p.natDegree + 1)),
        ((p.coeff n : ℤ) : ℝ) * x ^ n :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (le_max_left _ _)) fun n _ _ =>
        mul_nonneg (by exact_mod_cast posProd_coeff_nonneg P M n) (pow_nonneg h0 n)
  refine hK.trans ?_
  have hev : ∑ n ∈ Finset.range (max M (p.natDegree + 1)), ((p.coeff n : ℤ) : ℝ) * x ^ n =
      p.eval₂ (Int.castRingHom ℝ) x := by
    rw [Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℝ)
      (n := max M (p.natDegree + 1))
      (lt_of_lt_of_le (Nat.lt_succ_self p.natDegree) (le_max_right _ _))]
    simp
  have hprod : p.eval₂ (Int.castRingHom ℝ) x =
      ∏ i ∈ Finset.range M, (posFac P i).eval₂ (Int.castRingHom ℝ) x :=
    Polynomial.eval₂_finsetProd (Int.castRingHom ℝ) (Finset.range M) (posFac P) x
  rw [hev, hprod]
  calc ∏ i ∈ Finset.range M, (posFac P i).eval₂ (Int.castRingHom ℝ) x
      ≤ ∏ i ∈ Finset.range M, Real.exp (x ^ (i + 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
        · have h2 : (0 : ℝ) ≤ (indicatorSucc P i : ℝ) := by exact_mod_cast indicatorSucc_nonneg P i
          rw [eval₂_posFac]
          positivity
        · have h2 : ((indicatorSucc P i : ℤ) : ℝ) ≤ 1 := by exact_mod_cast indicatorSucc_le_one P i
          have h3 : 0 ≤ x ^ (i + 1) := pow_nonneg h0 _
          rw [eval₂_posFac]
          calc 1 + (indicatorSucc P i : ℝ) * x ^ (i + 1) ≤ 1 + x ^ (i + 1) := by nlinarith
            _ ≤ Real.exp (x ^ (i + 1)) := by linarith [Real.add_one_le_exp (x ^ (i + 1))]
    _ = Real.exp (∑ i ∈ Finset.range M, x ^ (i + 1)) := by rw [Real.exp_sum]
    _ ≤ Real.exp (∑' i : ℕ, x ^ (i + 1)) :=
        Real.exp_le_exp.mpr (hgeo.sum_le_tsum _ fun i _ => pow_nonneg h0 _)

open Complex in
/-- For `‖q‖ < 1`, the series `∑ n, (negProd P n).coeff n * q ^ n` is summable and the
products `∏ i ∈ Finset.range N, (1 - indicatorSucc P i * q ^ (i + 1))` tend to its sum. -/
private theorem tendsto_prod_negProd {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((negProd P n).coeff n : ℂ) * q ^ n) ∧
    Tendsto (fun N : ℕ => ∏ i ∈ Finset.range N, (1 - (indicatorSucc P i : ℂ) * q ^ (i + 1))) atTop
      (𝓝 (∑' n : ℕ, ((negProd P n).coeff n : ℂ) * q ^ n)) := by
  have hb : Summable fun n : ℕ => (bnd P n : ℝ) * ‖q‖ ^ n :=
    summable_bnd_mul P (norm_nonneg q) hq
  have hbound : ∀ N n : ℕ, ‖((negProd P N).coeff n : ℂ) * q ^ n‖ ≤ (bnd P n : ℝ) * ‖q‖ ^ n := by
    intro N n
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
    exact_mod_cast abs_negProd_coeff_le_bnd P N n
  refine ⟨hb.of_norm_bounded fun n => ?_, ?_⟩
  · simpa using hbound n n
  · have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun N n => ((negProd P N).coeff n : ℂ) * q ^ n)
      (g := fun n => ((negProd P n).coeff n : ℂ) * q ^ n) hb
      (fun n => tendsto_atTop_of_eventually_const (i₀ := n) fun N hN => by
        rw [negProd_coeff_stable P hN])
      (Eventually.of_forall hbound)
    refine key.congr fun N => ?_
    rw [(hasSum_eval₂ (negProd P N) q).tsum_eq, eval₂_negProd]


/-! ### The generating function -/

open Nat.Partition

/-- `sgn i c` is `-1` when `P i` holds and `c = 1`, and `0` otherwise: the coefficient
function of `Nat.Partition.genFun` for partitions into distinct parts satisfying `P`,
each counted with sign `(-1) ^ (number of parts)`. -/
private def sgn (i c : ℕ) : ℤ := if P i ∧ c = 1 then -1 else 0

private theorem prod_sgn {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod (sgn P) =
      if p.parts.Nodup ∧ ∀ a ∈ p.parts, P a then (-1) ^ p.parts.card else 0 := by
  rw [Finsupp.prod]
  split_ifs with h
  · obtain ⟨hn, hP⟩ := h
    rw [Finset.prod_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp [Multiset.toFinset_card_of_nodup hn]
    · intro i hi
      have hi' : i ∈ p.parts := by simpa using hi
      have hc : p.parts.count i = 1 := by
        have := Multiset.nodup_iff_count_le_one.1 hn i
        have h2 : 0 < p.parts.count i := Multiset.count_pos.2 hi'
        omega
      simp [sgn, hc, hP i hi']
  · rw [not_and_or] at h
    rcases h with h | h
    · rw [Multiset.nodup_iff_count_le_one] at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      refine Finset.prod_eq_zero (i := i) ?_ ?_
      · simpa [Multiset.count_pos] using (by omega : 0 < p.parts.count i)
      · simp [sgn]
        omega
    · push Not at h
      obtain ⟨i, hi, hPi⟩ := h
      refine Finset.prod_eq_zero (i := i) (by simpa using hi) ?_
      simp [sgn, hPi]

private theorem coeff_genFun_sgn (n : ℕ) :
    (genFun (sgn P) : ℤ⟦X⟧).coeff n =
      ∑ p ∈ (distincts n).filter (fun p => ∀ a ∈ p.parts, P a), (-1 : ℤ) ^ p.parts.card := by
  rw [coeff_genFun]
  simp_rw [prod_sgn]
  rw [← Finset.sum_filter]
  simp only [distincts, Finset.filter_filter]

private theorem term_sgn (i : ℕ) :
    (1 : ℤ⟦X⟧) + ∑' j : ℕ, sgn P (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) =
      ((negFac P i : ℤ[X]) : ℤ⟦X⟧) := by
  rw [tsum_eq_single 0 fun j hj => by simp [sgn, hj]]
  by_cases h : P (i + 1)
  · simp [sgn, negFac, indicatorSucc, h]
  · simp [sgn, negFac, indicatorSucc, h]

/-- The coefficients of the generating function of `sgn P` are the stable coefficients
`(negProd P n).coeff n` of the partial products. -/
private theorem coeff_genFun_eq_negProd (n : ℕ) :
    (genFun (sgn P) : ℤ⟦X⟧).coeff n = (negProd P n).coeff n := by
  have h := (hasProd_genFun (sgn P)).tendsto_prod_nat
  have h2 : ∀ N, ∏ i ∈ Finset.range N,
      ((1 : ℤ⟦X⟧) + ∑' j : ℕ, sgn P (i + 1) (j + 1) •
        (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = ((negProd P N : ℤ[X]) : ℤ⟦X⟧) := by
    intro N
    simp_rw [term_sgn, negProd]
    have := map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) (negFac P)
      (Finset.range N)
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using this.symm
  have h' : Tendsto (fun N => ((negProd P N : ℤ[X]) : ℤ⟦X⟧)) atTop (𝓝 (genFun (sgn P))) :=
    h.congr h2
  have h3 := (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).1 h' n
  refine tendsto_nhds_unique h3 (tendsto_atTop_of_eventually_const (i₀ := n) fun N hN => ?_)
  rw [Polynomial.coeff_coe, negProd_coeff_stable P hN]

end Bridge

open UpperHalfPlane Function in
/-- An integer sequence whose power series has sum `0` at every `q ≠ 0` with `‖q‖ < 1` is
zero. -/
private lemma eq_zero_of_hasSum_zero (c : ℕ → ℤ)
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → HasSum (fun n => (c n : ℂ) * q ^ n) 0) (n : ℕ) :
    c n = 0 := by
  have hzero : cuspFunction 1 (0 : ℍ → ℂ) = 0 := by
    simp [cuspFunction, Pi.zero_comp, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := hzero ▸ analyticAt_const
  let c' (m : ℕ) : ℂ := (c m : ℂ)
  have hh := hasFPowerSeriesOnBall_cuspFunction (c := c') one_pos han (fun τ ↦ by
    simpa [c', smul_eq_mul] using
      h _ (Periodic.qParam_ne_zero _) (Periodic.norm_qParam_lt_one one_pos τ.im_pos))
  rw [hzero] at hh
  have hz := hh.hasFPowerSeriesAt.eq_zero_of_eventually (Filter.EventuallyEq.refl _ _)
  have hc := (FormalMultilinearSeries.ofScalars_eq_zero (E := ℂ) (c := c') n).mp
    (congrFun hz n)
  simpa [c'] using hc

open Classical in
/-- **Signed counts of partitions into distinct parts from a product identity.** Let `P` be
a predicate on the positive integers, `m > 0`, `e : ℤ → ℕ` injective and `s : ℤ → ℤ`.
Suppose that for every `q ≠ 0` with `‖q‖ < 1` the series `∑ j, s j * q ^ e j` is summable
and the products `∏ i ∈ Finset.range (m * N), (1 - indicatorSucc P i * q ^ (i + 1))` tend to its
sum as `N → ∞`. Then the sum of `(-1) ^ (number of parts)` over the partitions of `n` into
distinct parts that satisfy `P` is `s j` when `e j = n`, and `0` when `n` is not a value of
`e`. -/
theorem sum_neg_one_pow_card_of_tendsto (P : ℕ → Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (e : ℤ → ℕ) (he : Function.Injective e) (s : ℤ → ℤ)
    (hjtp : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      Summable (fun j : ℤ => (s j : ℂ) * q ^ e j) ∧
      Tendsto (fun N : ℕ => ∏ i ∈ Finset.range (m * N), (1 - (indicatorSucc P i : ℂ) * q ^ (i + 1)))
        atTop (𝓝 (∑' j : ℤ, (s j : ℂ) * q ^ e j))) (n : ℕ) :
    (∀ j : ℤ, e j = n →
      ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts, P a),
        (-1 : ℤ) ^ p.parts.card = s j) ∧
    ((∀ j : ℤ, e j ≠ n) →
      ∑ p ∈ (Nat.Partition.distincts n).filter (fun p => ∀ a ∈ p.parts, P a),
        (-1 : ℤ) ^ p.parts.card = 0) := by
  let g : ℕ → ℤ := fun k => if h : ∃ j, e j = k then s h.choose else 0
  have hg : ∀ j, g (e j) = s j := fun j => by
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    have hc := he h.choose_spec
    simp only [g, h, dite_true]
    rw [hc]
  have hg0 : ∀ k, (∀ j, e j ≠ k) → g k = 0 := fun k hk => by
    have h : ¬ ∃ j, e j = k := by push Not; exact hk
    simp [g, h]
  have key : ∀ k, (∑ p ∈ (Nat.Partition.distincts k).filter (fun p => ∀ a ∈ p.parts, P a),
      (-1 : ℤ) ^ p.parts.card) = g k := by
    intro k
    refine (sub_eq_zero.mp ?_)
    refine eq_zero_of_hasSum_zero (fun k => (∑ p ∈ (Nat.Partition.distincts k).filter
      (fun p => ∀ a ∈ p.parts, P a), (-1 : ℤ) ^ p.parts.card) - g k) ?_ k
    intro q hq0 hq1
    obtain ⟨hs, hT⟩ := tendsto_prod_negProd P hq1
    obtain ⟨hsum, hlim⟩ := hjtp q hq0 hq1
    have hT' := hT.comp (tendsto_id.const_mul_atTop' hm)
    have hL : ∑' n : ℕ, ((negProd P n).coeff n : ℂ) * q ^ n = ∑' j : ℤ, (s j : ℂ) * q ^ e j :=
      tendsto_nhds_unique hT' hlim
    have h1 : HasSum (fun n : ℕ => ((negProd P n).coeff n : ℂ) * q ^ n)
        (∑' j : ℤ, (s j : ℂ) * q ^ e j) := hL ▸ hs.hasSum
    have h2 : HasSum (fun k : ℕ => (g k : ℂ) * q ^ k) (∑' j : ℤ, (s j : ℂ) * q ^ e j) := by
      rw [← he.hasSum_iff]
      · simpa [Function.comp_def, hg] using hsum.hasSum
      · intro k hk
        have : g k = 0 := hg0 k fun j hj => hk ⟨j, hj⟩
        simp [this]
    have h3 := h1.sub h2
    rw [sub_self] at h3
    refine h3.congr_fun fun k => ?_
    rw [← coeff_genFun_eq_negProd, coeff_genFun_sgn]
    push_cast
    ring
  refine ⟨fun j hj => ?_, fun hn => ?_⟩
  · rw [key, ← hj, hg]
  · rw [key, hg0 n hn]

/-- For `a < b < c < M`, the product over `x < M` of `g x` at `x ∈ {a, b, c}` and of `1`
elsewhere is `g a * g b * g c`. -/
lemma prod_range_ite_three {M a b c : ℕ} (hab : a < b) (hbc : b < c) (hcM : c < M) (g : ℕ → ℂ) :
    ∏ x ∈ Finset.range M, (if x = a ∨ x = b ∨ x = c then g x else 1) = g a * g b * g c := by
  rw [← Finset.prod_filter]
  have : (Finset.range M).filter (fun x => x = a ∨ x = b ∨ x = c) = {a, b, c} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [this, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
    Finset.prod_singleton, mul_assoc]

/-- `(-1 : ℂ) ^ n` is the image in `ℂ` of the integer `(-1) ^ n.natAbs`. -/
lemma neg_one_zpow_eq_intCast_neg_one_pow_natAbs (n : ℤ) :
    (-1 : ℂ) ^ n = (((-1 : ℤ) ^ n.natAbs : ℤ) : ℂ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp
  · simp [zpow_neg, ← inv_pow]

end

end MetaMathlibExt.SignedDistinctParts
