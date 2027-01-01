/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.CellRegroup
public import MathlibExt.NumberTheory.StarkHeegner.EpsteinProduct
import Mathlib.Analysis.PSeries

/-!
# The continuous extension from the absolutely convergent lattice series

Reflection in the origin accounts for the factor of two. The horizontal axis has weight one
in the positive direction, and each positive row counts once.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Real
open scoped Topology

private lemma axis_bound (c k n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    ‖upperTerm c k t n 0‖ ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hw : |(jacobiSym ((n : ℤ) ^ 2) k : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy ((n : ℤ) ^ 2) k with e | e | e <;> norm_num [e]
  delta upperTerm
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Int.cast_pow, Int.cast_natCast]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
  apply (mul_le_of_le_one_left (Real.rpow_nonneg (sq_nonneg _) _) hw).trans
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (by linarith only [ht.1] : -t ≠ 0)]
  rw [← Real.rpow_neg_one]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h1) (by linarith only [ht.1])

private lemma one_row (c k n : ℕ) (hc : 0 < c) :
    Summable fun x : ℤ ↦ upperTerm c k 1 x (n + 1) := by
  have hsum := ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide)).mul_left 2
  apply hsum.of_norm_bounded_eventually
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with x hx
  let y : ℤ := n + 1
  let Q := x ^ 2 + x*y + c*y ^ 2
  have hq : x ^ 2 ≤ 2 * Q := by
    dsimp only [Q]
    nlinarith [sq_nonneg (x + y), mul_nonneg (by omega : (0:ℤ) ≤ 2*c-1) (sq_nonneg y)]
  have hpos : 0 < Q := by nlinarith only [hq, sq_pos_of_ne_zero hx]
  have hw : |(jacobiSym Q k : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy Q k with e | e | e <;> norm_num [e]
  change ‖(jacobiSym Q k : ℝ) * (Q : ℝ) ^ (-(1 : ℝ))‖ ≤ _
  have hqr : 0 < (Q : ℝ) := by exact_mod_cast hpos
  rw [Real.norm_eq_abs, abs_mul, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr hqr)]
  apply (mul_le_of_le_one_left (inv_nonneg.mpr hqr.le) hw).trans
  rw [← one_div, mul_one_div, div_le_div_iff₀ hqr (sq_pos_of_ne_zero (by exact_mod_cast hx))]
  simpa only [one_mul] using (show (x : ℝ) ^ 2 ≤ 2 * (Q : ℝ) by exact_mod_cast hq)

private lemma int_even_sum (f : ℤ → ℝ) (hf : Summable f) (he : ∀ x, f (-x) = f x) :
    (∑' x : ℤ, f x) = f 0 + 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
  have hn : Summable fun n : ℕ ↦ f n := hf.comp_injective Int.ofNat_injective
  have hneg : Summable fun n : ℕ ↦ f (-(n : ℤ)) := by simpa only [he] using hn
  rw [Summable.tsum_of_nat_of_neg hn hneg]
  simp_rw [he]
  rw [hn.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_add_one]
  ring

private noncomputable def boundarySum (c k : ℕ) (t : ℝ) :=
  (∑' n : ℕ, upperTerm c k t n 0) + ∑' z, epsteinCell c k z t

private theorem boundary_continuous {c k m : ℕ} (hm : m = 7 ∨ m = 11) (he : k = 3 * m)
    (hc : 0 < c) (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1) :
    ContinuousOn (boundarySum c k) (Set.Icc 1 2) := by
  have haxis : ContinuousOn (fun t ↦ ∑' n : ℕ, upperTerm c k t n 0) (Set.Icc 1 2) := by
    apply continuousOn_tsum _ ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))
      (axis_bound c k)
    intro n
    delta upperTerm
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, Int.cast_pow, Int.cast_natCast]
    rcases eq_or_ne n 0 with rfl | hn
    · apply continuousOn_const.congr (f := fun _ : ℝ ↦ (0 : ℝ))
      intro t ht
      simp [Real.zero_rpow (by linarith only [ht.1] : -t ≠ 0)]
    · fun_prop (disch := positivity)
  exact haxis.add (cell_sum_continuous hm he hc h3 hm').2

private lemma value_one {c k m : ℕ} [NeZero k] (hm : m = 7 ∨ m = 11) (he : k = 3 * m)
    (hc : 0 < c) (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1) :
    Tendsto (principalEpsteinBlock c k) atTop (𝓝 (boundarySum c k 1)) := by
  have hrows := tendsto_row_blocks (one_row c k · hc)
    ((cell_sum_continuous hm he hc h3 hm').1 1 (by constructor <;> norm_num))
  apply (hrows.const_add (∑' n : ℕ, upperTerm c k 1 n 0)).congr
  intro N
  delta principalEpsteinBlock
  congr 1
  · apply tsum_congr
    intro n
    delta upperTerm
    simp [Real.rpow_neg_one, div_eq_mul_inv]
  · apply Finset.sum_congr rfl
    intro n hn
    delta twistedRow
    apply tsum_congr
    intro x
    delta upperTerm
    simp [Real.rpow_neg_one, div_eq_mul_inv]

private lemma full_lattice {c k : ℕ} (hc : 1 < c) (hk : k = 21 ∨ k = 33)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) {t : ℝ} (ht : 1 < t) :
    HasSum (fun z : ℤ × ℤ ↦ upperTerm c k t z.1 z.2)
      (2 * (LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) t *
        LSeries (fun n ↦ (kroneckerSym ((k : ℤ) * (1 - 4 * (c : ℤ))) n : ℂ)) t).re) := by
  have h := principal_twisted_epstein_product hc hk hf hone (s := (t : ℂ)) ht
  apply ((Complex.hasSum_re h).mul_left 2).congr_fun
  intro z
  let Q := z.1 ^ 2 + z.1 * z.2 + c * z.2 ^ 2
  change (jacobiSym Q k : ℝ) * (Q : ℝ) ^ (-t) =
    2 * (if Q = 0 then (0 : ℂ) else (jacobiSym Q k : ℂ) / 2 / (Q : ℂ) ^ (t : ℂ)).re
  have hnon : 0 ≤ Q := by
    dsimp only [Q]
    nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2,
      mul_nonneg (by omega : 0 ≤ 4 * (c : ℤ) - 1) (sq_nonneg z.2)]
  rcases eq_or_ne Q 0 with e | e
  · simp [e, Real.zero_rpow (by linarith : -t ≠ 0)]
  rw [ite_eq_right e]
  have he : (Q : ℂ) ^ (t : ℂ) = (((Q : ℝ) ^ t : ℝ) : ℂ) :=
    (Complex.ofReal_cpow (by exact_mod_cast hnon) t).symm
  rw [he, Real.rpow_neg (by exact_mod_cast hnon)]
  have hcast : (jacobiSym Q k : ℂ) / 2 / (((Q : ℝ) ^ t : ℝ) : ℂ) =
      (((jacobiSym Q k : ℝ) / 2 / (Q : ℝ) ^ t : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  ring

private lemma value_above {m k c : ℕ} [NeZero k] (hm : m = 7 ∨ m = 11) (he : k = 3 * m)
    (hc : 1 < c) (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) {t : ℝ} (ht : 1 < t) (ht2 : t ≤ 2) :
    boundarySum c k t = (LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) t *
      LSeries (fun n ↦ (kroneckerSym ((k : ℤ) * (1 - 4 * (c : ℤ))) n : ℂ)) t).re := by
  let f (y x : ℤ) := upperTerm c k t x y
  let R (y : ℤ) := ∑' x, f y x
  have hk' : k = 21 ∨ k = 33 := by omega
  have h := full_lattice hc hk' hf hone ht
  have hsum : Summable (fun z : ℤ × ℤ ↦ f z.1 z.2) := h.summable.prod_symm
  have hr : Summable R := hsum.prod
  have hpar (x y : ℤ) : f (-y) (-x) = f y x := by
    dsimp only [f, upperTerm]
    simp
  have hEven (y : ℤ) : R (-y) = R y := by
    dsimp only [R]
    rw [← (Equiv.neg ℤ).tsum_eq (f (-y))]
    simp only [Equiv.neg_apply, hpar]
  have haxis (x : ℤ) : f 0 (-x) = f 0 x := by simpa only [neg_zero] using hpar x 0
  have hzero : f 0 0 = 0 := by
    dsimp only [f]
    delta upperTerm
    simp [Real.zero_rpow (by linarith : -t ≠ 0)]
  have hn : Summable fun n : ℕ ↦ f 0 n := (hsum.prod_factor 0).comp_injective Int.ofNat_injective
  have hR0 : R 0 = 2 * ∑' n : ℕ, f 0 n := by
    change (∑' x : ℤ, f 0 x) = _
    rw [int_even_sum _ (hsum.prod_factor 0) haxis, hn.tsum_eq_zero_add]
    simp [hzero]
  have hRn : Summable fun n : ℕ ↦ R ((n : ℤ) + 1) :=
    hr.comp_injective (fun x y h ↦ Nat.cast_injective (add_right_cancel h))
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hN : Tendsto (fun N : ℕ ↦ k * N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hkpos) tendsto_id
  have hcells := tendsto_row_blocks (fun n ↦ hsum.prod_factor (n + 1))
    ((cell_sum_continuous hm he (by omega) h3 hm').1 t ⟨ht.le, ht2⟩)
  have hval := tendsto_nhds_unique hcells (hRn.hasSum.tendsto_sum_nat.comp hN)
  have heq := (Equiv.prodComm ℤ ℤ).tsum_eq (fun z : ℤ × ℤ ↦ upperTerm c k t z.1 z.2)
  change (∑' z : ℤ × ℤ, f z.1 z.2) = _ at heq
  rw [hsum.tsum_prod, h.tsum_eq] at heq
  change (∑' y : ℤ, R y) = _ at heq
  rw [int_even_sum R hr hEven, hR0, ← hval] at heq
  change (∑' n : ℕ, f 0 n) + _ = _
  linarith only [heq]

/-- **Boundary identification for the twisted principal form.** For fundamental $D=1-4c<-4$
with $h(D)=1$, let $k=3m$ with $m=7$ or $11$ and $(D,k)=1$. As $N\to\infty$, the difference
between the complete horizontal blocks at exponent one and the real part of
$L(t_N,\chi_k)L(t_N,\chi_{kD})$ tends to zero, where $t_N=1+1/(N+1)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§6, (17.29))][openmaths2026classnumbersi]. -/
public theorem boundary_agreement {m k c : ℕ} (hm : m = 7 ∨ m = 11) (he : k = 3 * m)
    (hc : 1 < c) (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1)
    (hf : IsFundamentalDiscriminant (1 - 4 * (c : ℤ)))
    (hone : gaussClassNumber (1 - 4 * (c : ℤ)) = 1) :
    let t := fun N : ℕ ↦ (1 : ℝ) + 1 / (N + 1)
    Tendsto (fun N ↦ principalEpsteinBlock c k N -
      (LSeries (fun n : ℕ ↦ (jacobiSym (n : ℤ) k : ℂ)) (t N) *
        LSeries (fun n ↦ (kroneckerSym ((k : ℤ) * (1 - 4 * (c : ℤ))) n : ℂ)) (t N)).re)
      atTop (𝓝 0) := by
  intro t
  have hk : NeZero k := ⟨by omega⟩
  have hT (N : ℕ) : 1 < t N ∧ t N ≤ 2 := by
    dsimp only [t]
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
    have hdiv : (1 : ℝ) / (N + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith only [hdiv]
  have ht : Tendsto t atTop (𝓝[Set.Icc 1 2] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun N ↦ ⟨(hT N).1.le, (hT N).2⟩⟩
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have hcont := boundary_continuous hm he (by omega) h3 hm' 1 (by norm_num : (1 : ℝ) ∈ Set.Icc 1 2)
  have hlim := (value_one hm he (by omega) h3 hm').sub (hcont.tendsto.comp ht)
  rw [sub_self] at hlim
  apply hlim.congr
  intro N
  change _ - boundarySum c k (t N) = _
  rw [value_above hm he hc h3 hm' hf hone (hT N).1 (hT N).2]

end MetaMathlibExt.StarkHeegner
