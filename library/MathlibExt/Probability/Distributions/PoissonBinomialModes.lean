/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.PoissonBinomial
-- Reuse the product polynomial `pbPoly` and its coefficient bridge `coeff_pbPoly`.
import all MathlibExt.Probability.Distributions.PoissonBinomial
import Mathlib.Tactic

/-!
# Sharp bounds on the modes of Poisson-binomial counts

We work on a slice of the probability cube of fixed mean. A linear reward of the count is
maximized at a profile with at most one distinct interior probability besides zeros and ones.
This reduces mode comparisons to shifted ordinary binomial laws.
-/

noncomputable section
open Finset Polynomial Set
namespace ProbabilityTheory
namespace BernoulliModes

variable {n : ℕ}
private abbrev poly (p : Fin n → ℝ) := pbPoly p
private abbrev factor (t : ℝ) : ℝ[X] := C t * X + C (1 - t)
private abbrev total (p : Fin n → ℝ) : ℝ := ∑ i, p i
private abbrev box (p : Fin n → ℝ) := ∀ i, p i ∈ Set.Icc 0 1

private lemma expectation (L : ℝ[X] →ₗ[ℝ] ℝ) (p : Fin n → ℝ) : L (poly p) =
    ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (∏ i ∈ s, p i) * (∏ i ∈ univ \ s, (1 - p i)) * L (X ^ s.card) := by
  unfold poly pbPoly
  rw [prod_add, map_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib, prod_const, ← map_prod, ← map_prod]
  have eq : C (∏ i ∈ s, p i) * X ^ s.card * C (∏ i ∈ univ \ s, (1 - p i)) =
      ((∏ i ∈ s, p i) * ∏ i ∈ univ \ s, (1 - p i)) • (X ^ s.card : ℝ[X]) := by
        rw [smul_eq_C_mul, map_mul]
        ring
  rw [eq, map_smul, smul_eq_mul]

private lemma extremizer (L : ℝ[X] →ₗ[ℝ] ℝ) (p : Fin n → ℝ) (hp : box p) :
    ∃ q : Fin n → ℝ, box q ∧ total q = total p ∧
      (∀ v : Fin n → ℝ, box v → total v = total p → L (poly v) ≤ L (poly q)) ∧
      ∀ i j, q i ∈ Set.Ioo 0 1 → q j ∈ Set.Ioo 0 1 → q i = q j := by
  classical
  let K : Set (Fin n → ℝ) := Set.Icc 0 1 ∩ {q | total q = total p}
  have inK {q : Fin n → ℝ} : q ∈ K ↔ box q ∧ total q = total p := by
    change ((0 ≤ q ∧ q ≤ 1) ∧ _) ↔ _
    simp only [box, Set.mem_Icc]
    constructor <;> rintro ⟨h, e⟩
    · exact ⟨fun i ↦ ⟨h.1 i, h.2 i⟩, e⟩
    · exact ⟨⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, e⟩
  have compactK : IsCompact K := by
    have hsum : Continuous (fun q : Fin n → ℝ ↦ ∑ i, q i) := by fun_prop
    exact isCompact_Icc.inter_right (isClosed_eq hsum continuous_const)
  have cont : Continuous (fun q : Fin n → ℝ ↦ L (poly q)) := by
    simp_rw [expectation]
    fun_prop
  obtain ⟨b, hb, bmax⟩ := compactK.exists_isMaxOn ⟨p, inK.2 ⟨hp, rfl⟩⟩ cont.continuousOn
  -- Among all maximizers minimize the sum of squares. Unequal interior parameters can
  -- move in both directions at fixed sum, so the reward must be constant in their product.
  let E := K ∩ {q | L (poly q) = L (poly b)}
  have he : IsCompact E := compactK.inter_right (isClosed_eq cont continuous_const)
  obtain ⟨q, hq, qmin⟩ := he.exists_isMinOn ⟨b, hb, rfl⟩ (f := fun q ↦ ∑ i, (q i) ^ 2) (by fun_prop)
  have hq' := inK.1 hq.1
  have eobj : L (poly q) = L (poly b) := hq.2
  refine ⟨q, hq'.1, hq'.2, fun v hv heq ↦ (bmax (inK.2 ⟨hv, heq⟩)).trans_eq eobj.symm, ?_⟩
  suffices strict : ∀ i j, q i ∈ Set.Ioo 0 1 → q j ∈ Set.Ioo 0 1 → ¬q i < q j by
    intro i j hi hj
    exact le_antisymm (le_of_not_gt (strict j i hj hi)) (le_of_not_gt (strict i j hi hj))
  intro i j hi hj hlt
  have ne : i ≠ j := by
    rintro rfl
    exact hlt.false
  let U := (univ.erase i).erase j
  let upd (x y : ℝ) (k : Fin n) := if k = i then x else if k = j then y else q k
  have splitSum (f : Fin n → ℝ) : ∑ k, f k = f i + f j + ∑ k ∈ U, f k := by
    have a := sum_erase_add univ f (mem_univ i)
    have b := sum_erase_add (univ.erase i) f (show j ∈ univ.erase i by simp [ne.symm])
    dsimp [U]
    linarith
  have splitProd (f : Fin n → ℝ[X]) : ∏ k, f k = f i * f j * ∏ k ∈ U, f k := by
    have a := prod_erase_mul univ f (mem_univ i)
    have b := prod_erase_mul (univ.erase i) f (show j ∈ univ.erase i by simp [ne.symm])
    rw [← a, ← b]
    dsimp [U]
    ring
  have sums (f : ℝ → ℝ) (x y : ℝ) : ∑ k, f (upd x y k) = f x + f y + ∑ k ∈ U, f (q k) := by
    rw [splitSum]
    simp only [upd, ite_true, ite_eq_right ne.symm]
    congr 1
    apply sum_congr rfl
    intro k hk
    simp [(mem_erase.1 hk).1, (mem_erase.1 (mem_erase.1 hk).2).1]
  have orig : upd (q i) (q j) = q := by
    funext k
    by_cases a : k = i <;> by_cases b : k = j <;> simp [upd, a, b, ne.symm]
  let T := ∏ k ∈ U, factor (q k)
  have polyUpd (x y : ℝ) : poly (upd x y) = factor x * factor y * T := by
    change (∏ k, factor (upd x y k)) = _
    rw [splitProd]
    simp only [upd, ite_true, ite_eq_right ne.symm]
    congr 1
    apply prod_congr rfl
    intro k hk
    simp [(mem_erase.1 hk).1, (mem_erase.1 (mem_erase.1 hk).2).1]
  let s := q i + q j
  let B := L ((1 + C s * (X - 1)) * T)
  let A := L ((X - 1) ^ 2 * T)
  have score (x y : ℝ) (hxy : x + y = s) : L (poly (upd x y)) = B + (x * y) * A := by
    rw [polyUpd]
    have eq : factor x * factor y * T = (1 + C s * (X - 1)) * T + (x * y) • ((X - 1) ^ 2 * T) := by
      simp only [factor, map_sub, map_one, smul_eq_C_mul, map_mul, ← hxy, map_add]
      ring
    rw [eq, map_add, map_smul, smul_eq_mul]
  have valid (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
      (hxy : x + y = s) : upd x y ∈ K := by
    apply inK.2
    constructor
    · intro k
      dsimp [upd]
      split_ifs <;> first | exact hx | exact hy | exact hq'.1 k
    · change ∑ k, id (upd x y k) = _
      rw [sums, ← hq'.2]
      change _ = ∑ k, q k
      rw [splitSum q]
      exact congrArg (· + ∑ k ∈ U, q k) hxy
  have bound (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
      (hxy : x + y = s) : (x * y) * A ≤ (q i * q j) * A := by
    have h := (bmax (valid x y hx hy hxy)).trans_eq eobj.symm
    change L (poly (upd x y)) ≤ L (poly q) at h
    rw [← orig, score _ _ rfl] at h
    rw [score _ _ hxy] at h
    linarith
  let u := s / 2
  have mid : u ∈ Set.Icc 0 1 :=
    ⟨by dsimp [u, s]; linarith [hi.1, hj.1], by dsimp [u, s]; linarith [hi.2, hj.2]⟩
  have hu : u + u = s := by
    dsimp [u]
    ring
  have high := bound u u mid mid hu
  have sp : q i * q j < u * u := by
    dsimp [u, s]
    nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]
  let e := min (q i) (1 - q j)
  have ep : 0 < e := lt_min hi.1 (sub_pos.2 hj.2)
  have el : e ≤ q i := min_le_left ..
  have er : e ≤ 1 - q j := min_le_right ..
  have low := bound (q i - e) (q j + e) ⟨by linarith, by linarith [hi.2]⟩
    ⟨by linarith [hj.1], by linarith⟩ (by dsimp [s]; ring)
  have sm : (q i - e) * (q j + e) < q i * q j := by
    nlinarith [mul_pos ep (sub_pos.2 hlt), sq_nonneg e]
  have az : A = 0 := by
    rcases lt_trichotomy A 0 with h | h | h
    · exact False.elim ((mul_lt_mul_of_neg_right sm h).not_ge low)
    · exact h
    · exact False.elim ((mul_lt_mul_of_pos_right sp h).not_ge high)
  have em : upd u u ∈ E := by
    refine ⟨valid _ _ mid mid hu, ?_⟩
    change L (poly (upd u u)) = L (poly b)
    rw [score _ _ hu, ← eobj, ← orig, score _ _ rfl, az]
    ring
  have little := qmin em
  change (∑ k, (q k) ^ 2) ≤ ∑ k, (upd u u k) ^ 2 at little
  rw [splitSum (fun k ↦ (q k) ^ 2), sums (fun t ↦ t ^ 2)] at little
  dsimp [u, s] at little
  nlinarith [sq_pos_of_pos (sub_pos.2 hlt)]

private lemma shifted (L : ℝ[X] →ₗ[ℝ] ℝ) (p : Fin n → ℝ) (hp : box p) :
    ∃ a r : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) 1, a + r ≤ n ∧ (a : ℝ) + r * t = total p ∧
      ∀ v : Fin n → ℝ, box v → total v = total p → L (poly v) ≤ L (X ^ a * factor t ^ r) := by
  classical
  obtain ⟨q, hq, eq, hle, one⟩ := extremizer L p hp
  let A := univ.filter fun i ↦ q i = 1
  let B := univ.filter fun i ↦ q i ∈ Set.Ioo 0 1
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.2
    intro i hi hb
    have e := (mem_filter.1 hi).2
    have h := (mem_filter.1 hb).2.2
    linarith
  obtain ⟨t, ht, qt⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, ∀ i ∈ B, q i = t := by
    by_cases H : B.Nonempty
    · obtain ⟨j, hj⟩ := H
      exact ⟨q j, (mem_filter.1 hj).2, fun i hi ↦ one i j (mem_filter.1 hi).2 (mem_filter.1 hj).2⟩
    · exact ⟨1 / 2, by constructor <;> norm_num, fun i hi ↦ (H ⟨i, hi⟩).elim⟩
  have zero (i) (hA : i ∉ A) (hB : i ∉ B) : q i = 0 := by
    simp only [A, B, mem_filter, Finset.mem_univ, true_and, Set.mem_Ioo] at hA hB
    have H := hq i
    rcases H with ⟨hl, hr⟩
    by_contra hn
    exact hB ⟨lt_of_le_of_ne hl (Ne.symm hn), lt_of_le_of_ne hr hA⟩
  have par i : q i = (if i ∈ A then 1 else 0) + (if i ∈ B then t else 0) := by
    by_cases a : i ∈ A
    · simp [a, Finset.disjoint_left.1 dis a, (mem_filter.1 a).2]
    · by_cases b : i ∈ B <;> simp [a, b, qt, zero]
  have fac i : factor (q i) = (if i ∈ A then X else 1) * (if i ∈ B then factor t else 1) := by
    by_cases a : i ∈ A
    · rw [(mem_filter.1 a).2]
      simp [a, Finset.disjoint_left.1 dis a, factor]
    · by_cases b : i ∈ B
      · rw [qt i b]
        simp [a, b]
      · rw [zero i a b]
        simp [a, b, factor]
  refine ⟨A.card, B.card, t, ht, ?_, ?_, ?_⟩
  · have h := (A ∪ B).card_le_univ
    rw [card_union_of_disjoint dis] at h
    simpa using h
  · rw [← eq]
    change _ = ∑ i, q i
    conv_rhs => arg 2; ext i; rw [par]
    simp [sum_add_distrib, nsmul_eq_mul]
  · intro v hv heq
    apply (hle v hv heq).trans_eq
    congr 1
    change ∏ i, factor (q i) = _
    simp_rw [fac]
    rw [prod_mul_distrib]
    simp

private abbrev bin (r : ℕ) (t : ℝ) (k : ℕ) := (r.choose k : ℝ) * t ^ k * (1 - t) ^ (r - k)

private lemma coeff_bin (r : ℕ) (t : ℝ) (k : ℕ) : (factor t ^ r).coeff k = bin r t k := by
  have e := coeff_pbPoly (fun _ : Fin r ↦ t) k
  simpa [pbPoly, factor, poissonBinomialPMF_const, bin] using e

private lemma coeff_shift (a r : ℕ) (t : ℝ) (k : ℕ) : (X ^ a * factor t ^ r).coeff k =
    if a ≤ k then bin r t (k - a) else 0 := by rw [Polynomial.coeff_X_pow_mul', coeff_bin]

/-- **Shifted-binomial reduction at fixed mean.** For any real reward on the number of
successes in $n$ independent Bernoulli trials, there is a count $a+B$, with $B$ binomial
on $r$ trials, that maximizes the expected reward over all profiles with the same mean.
The other trials give $a$ guaranteed successes and $n-a-r$ guaranteed failures.
Applying this to the negative reward
also gives the minimizing reduction.

Source: Mattner, [Theorem 1.1, (7)–(8), pp. 2–3](https://arxiv.org/pdf/2204.06040v1#page=3), for
any real reward. With one fixed moment this is Hoeffding (1956), Corollary 2.1, p. 717, as
identified by Mattner. Mattner traces the threshold-indicator case to Chebyshev (1846), p. 260,
second theorem, whose method applies more generally. Here, among all maximizing profiles, the
proof minimizes the sum of squared probabilities. -/
public theorem exists_shifted_binomial_ge (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1)
    (f : ℕ → ℝ) :
    ∃ a r : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) 1, a + r ≤ n ∧ (a : ℝ) + r * t = ∑ i, p i ∧
      ∀ v : Fin n → ℝ, (∀ i, v i ∈ Set.Icc 0 1) → ∑ i, v i = ∑ i, p i →
      ∑ j ∈ range (n + 1), f j * poissonBinomialPMF v j ≤
        ∑ j ∈ range (n + 1), f j *
          (if a ≤ j then
            (r.choose (j - a) : ℝ) * t ^ (j - a) * (1 - t) ^ (r - (j - a)) else 0) := by
  let L := ∑ j ∈ range (n + 1), f j • lcoeff ℝ j
  obtain ⟨a, r, t, ht, hn, hμ, h⟩ := shifted L p hp
  refine ⟨a, r, t, ht, hn, hμ, ?_⟩
  intro v hv heq
  simpa [L, LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul,
    poly, coeff_pbPoly, coeff_shift, bin] using h v hv heq

private lemma bin_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {i r : ℕ} (h : i ≤ r) : 0 < bin r t i :=
  mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos h) (pow_pos ht.1 _))
    (pow_pos (sub_pos.2 ht.2) _)

private lemma bin_down {r j : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (hj : j < r)
    (hs : (r + 1 : ℝ) * t < j + 1) : bin r t (j + 1) < bin r t j := by
  have hc : (r.choose (j + 1) : ℝ) * (j + 1) = (r.choose j : ℝ) * (r - j) := by
    rw [← Nat.cast_sub hj.le]
    exact_mod_cast Nat.choose_succ_right_eq r j
  let U := t ^ j * (1 - t) ^ (r - (j + 1))
  have hU : 0 < U := mul_pos (pow_pos ht.1 _) (pow_pos (sub_pos.2 ht.2) _)
  have hC : 0 < (r.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have h : (r.choose (j + 1) : ℝ) * t < (r.choose j : ℝ) * (1 - t) := by
    apply lt_of_mul_lt_mul_right (a := (j : ℝ) + 1) _ (by positivity)
    calc _ = ((r.choose (j + 1) : ℝ) * (j + 1)) * t := by ring
         _ = _ := by rw [hc]
         _ < _ := by nlinarith [mul_pos hC (sub_pos.2 hs)]
  have two : r - j = r - (j + 1) + 1 := by omega
  have E : bin r t (j + 1) = ((r.choose (j + 1) : ℝ) * t) * U := by
    dsimp [bin, U]
    rw [pow_succ]
    ring
  have E' : bin r t j = ((r.choose j : ℝ) * (1 - t)) * U := by
    dsimp [bin, U]
    rw [two, pow_succ]
    ring
  rw [E, E']
  exact mul_lt_mul_of_pos_right h hU

private lemma lower (p : Fin n → ℝ) (hp : box p) {m : ℕ}
    (hm : ∀ k, poissonBinomialPMF p k ≤ poissonBinomialPMF p m) :
    (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * total p := by
  classical
  by_contra! bad
  let μ := total p
  have hμ : 0 ≤ μ := sum_nonneg (fun i _ ↦ (hp i).1)
  have mpos : 0 < m := by
    by_contra! z
    have := Nat.eq_zero_of_le_zero z
    simp_all [μ]
    linarith
  have mR : (0 : ℝ) < m := by exact_mod_cast mpos
  have lt : μ < m := by
    by_contra! le
    change ((m : ℝ) + 1) * μ < (m : ℝ) ^ 2 at bad
    nlinarith [mul_nonneg mR.le (sub_nonneg.2 le)]
  -- This fixed competitor works for every shifted binomial of this mean, including
  -- those whose support does not contain the proposed mode.
  let j := min ⌈μ⌉₊ (m - 1)
  have jm : j < m := lt_of_le_of_lt (min_le_right ..) (by omega)
  let L := lcoeff ℝ m - lcoeff ℝ j
  obtain ⟨a, r, t, ht, _, hμ', maxi⟩ := shifted L p hp
  have e : (a : ℝ) + r * t = μ := hμ'
  have haμ : (a : ℝ) ≤ μ := by nlinarith [mul_nonneg (Nat.cast_nonneg r) ht.1.le]
  have am : a < m := by exact_mod_cast haμ.trans_lt lt
  have ac : a ≤ ⌈μ⌉₊ := by exact_mod_cast haμ.trans (Nat.le_ceil μ)
  have aj : a ≤ j := le_min ac (by omega)
  have jr : j ≤ a + r := by
    apply (min_le_left ..).trans (Nat.ceil_le.2 ?_)
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg r) (sub_nonneg.2 ht.2.le)]
  have cmp : bin r t (j - a) ≤ bin r t (m - a) := by
    have hh : 0 ≤ L (poly p) := by
      simpa [L, lcoeff_apply, poly, coeff_pbPoly] using sub_nonneg.2 (hm j)
    have hz := hh.trans (maxi p hp rfl)
    simpa [L, lcoeff_apply, coeff_shift, am.le, aj] using hz
  have posj := bin_pos ht (show j - a ≤ r by omega)
  by_cases mr : m ≤ a + r
  · have upper : μ + t < m := by
      have hmr : (m : ℝ) ≤ a + r := by exact_mod_cast mr
      have hprod : (m : ℝ) * t ≤ μ := by
        nlinarith [mul_nonneg (sub_nonneg.2 hmr) ht.1.le,
           mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.2 ht.2.le)]
      change ((m : ℝ) + 1) * μ < (m : ℝ) ^ 2 at bad
      by_contra! no
      nlinarith [mul_nonneg mR.le (sub_nonneg.2 no)]
    have bound : μ + t < (j : ℝ) + 1 := by
      dsimp [j]
      rw [Nat.cast_min]
      by_cases hh : ⌈μ⌉₊ ≤ m - 1
      · rw [min_eq_left (by exact_mod_cast hh)]
        linarith [Nat.le_ceil μ, ht.2]
      · rw [min_eq_right (by exact_mod_cast le_of_not_ge hh), Nat.cast_sub (by omega : 1 ≤ m)]
        norm_num
        exact upper
    have desc : ∀ k, j - a ≤ k → k < m - a → bin r t (k + 1) < bin r t k := by
      intro k hk hkm
      apply bin_down ht (by omega)
      have hkr : ((j - a : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_sub aj] at hkr
      linarith
    have chain (b : ℕ) (hjb : j - a ≤ b) (hb : b ≤ m - a) : bin r t b ≤ bin r t (j - a) := by
      induction b, hjb using Nat.le_induction with
      | base => rfl
      | succ b hjb ih => exact (desc b hjb (by omega)).le.trans (ih (by omega))
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show m - a ≠ 0 by omega)
    have dec := (desc l (by omega) (by omega)).trans_le (chain l (by omega) (by omega))
    rw [hl] at cmp
    exact dec.not_ge cmp
  · have zz := Nat.choose_eq_zero_of_lt (by omega : r < m - a)
    simp [bin, zz] at cmp
    linarith

private lemma reflect_mass (p : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    poissonBinomialPMF (fun i ↦ 1 - p i) (n - k) = poissonBinomialPMF p k := by
  classical
  unfold poissonBinomialPMF
  apply Finset.sum_nbij' (fun A ↦ Aᶜ) (fun A ↦ Aᶜ)
  · intro A hA
    have hc := (mem_powersetCard.1 hA).2
    apply mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [card_compl, Fintype.card_fin, hc]
    omega
  · intro A hA
    have hc := (mem_powersetCard.1 hA).2
    apply mem_powersetCard.2 ⟨subset_univ _, ?_⟩
    rw [card_compl, Fintype.card_fin, hc]
  · simp
  · simp
  · intro A _
    simp [← Finset.compl_eq_univ_sdiff, mul_comm]

/-- **Sharp finite-sample mean bounds at a mode.** If $m$ is any most likely count among
$n$ independent Bernoulli trials with success probabilities $p_i$, then

$$
m-\frac{m}{m+1}\ \le\ \sum_i p_i\ \le\ m+\frac{n-m}{n-m+1}.
$$

The statement applies to each tied mode and includes deterministic successes and failures.

Source: Darroch (1964), Theorem 4, and Samuels (1965), via Tang and Tang, [Example 2.2(2),
equation (2.2), p. 3](https://arxiv.org/pdf/1908.10024#page=3), and Gnedin, [§5.1, pp.
17–19](https://arxiv.org/pdf/2408.06477v1#page=17), for the finite Poisson-binomial mean–mode
bounds. Gnedin, [§5.1, (18)–(19), pp. 18–19](https://arxiv.org/pdf/2408.06477v1#page=19),
describes the extreme mean levels for an adjacent tie. His pair is $k-1,k$; writing the lower
mode as $k$ gives the pair $k,k+1$ here. The tie interval describes existence. For $n=1$ its
sole mean $1/2$ forces the tie; for $n=2$ at mean $1/2$ both tied and untied profiles exist.
-/
public theorem mean_bounds_of_mode (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {m : ℕ}
    (hm : ∀ k, poissonBinomialPMF p k ≤ poissonBinomialPMF p m) :
    (m : ℝ) - m / (m + 1) ≤ ∑ i, p i ∧ ∑ i, p i ≤ m + (n - m : ℕ) / ((n - m : ℕ) + 1) := by
  have pos : 0 < poissonBinomialPMF p m := by
    by_contra! h
    have hsum := sum_poissonBinomialPMF p
    have z : ∀ k, poissonBinomialPMF p k = 0 := fun k ↦
       le_antisymm ((hm k).trans h) (poissonBinomialPMF_nonneg hp k)
    simp [z] at hsum
  have mn : m ≤ n := by
    by_contra! h
    rw [poissonBinomialPMF_eq_zero_of_lt p h] at pos
    exact lt_irrefl _ pos
  have hL := lower p hp hm
  let q i := 1 - p i
  have hq : box q := fun i ↦ ⟨sub_nonneg.2 (hp i).2, sub_le_self _ (hp i).1⟩
  have hMq (k : ℕ) : poissonBinomialPMF q k ≤ poissonBinomialPMF q (n - m) := by
    rw [reflect_mass p mn]
    by_cases kn : k ≤ n
    · have H := reflect_mass p (show n - k ≤ n by omega)
      rw [show n - (n - k) = k by omega] at H
      exact H.trans_le (hm _)
    · rw [poissonBinomialPMF_eq_zero_of_lt q (Nat.lt_of_not_ge kn)]
      exact pos.le
  have hR := lower q hq hMq
  have E : total q = n - total p := by simp [total, q, sum_sub_distrib]
  rw [E] at hR
  constructor
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    apply (le_div_iff₀ (by positivity)).2
    dsimp [total] at hL
    nlinarith
  · rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ (by positivity)).2
    rw [Nat.cast_sub mn] at *
    dsimp [total] at *
    nlinarith

private lemma peak_bin {r : ℕ} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (h : (r : ℝ) * (1 - t) ≤ t) (k : ℕ) :
    bin r t k ≤ bin r t r := by
  have t0 := ht.1
  have q0 := sub_nonneg.2 ht.2
  simp only [bin, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  by_cases hk : k ≤ r
  · have cn : r.choose k ≤ r ^ (r - k) := by
      rw [← Nat.choose_symm hk]
      exact Nat.choose_le_pow r (r - k)
    have ch : (r.choose k : ℝ) ≤ (r : ℝ) ^ (r - k) := by exact_mod_cast cn
    calc _ ≤ (r : ℝ) ^ (r - k) * t ^ k * (1 - t) ^ (r - k) := by gcongr
         _ = ((r : ℝ) * (1 - t)) ^ (r - k) * t ^ k := by
           rw [mul_pow]
           ring
         _ ≤ t ^ (r - k) * t ^ k := by gcongr
         _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp [pow_nonneg ht.1]

private lemma padded {m : ℕ} (hm : m ≤ n) {x : ℝ} (lo : (m : ℝ) ^ 2 ≤ (m + 1) * x) (hi : x ≤ m) :
    ∃ p : Fin n → ℝ, box p ∧ total p = x ∧
      ∀ k, poissonBinomialPMF p k ≤ poissonBinomialPMF p m := by
  classical
  obtain ⟨S, _, hs⟩ :=
    Finset.exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hm)
  let t := x / m
  have xx : 0 ≤ x := by
    by_contra! hx
    nlinarith [mul_neg_of_pos_of_neg (show 0 < (m : ℝ) + 1 by positivity) hx, sq_nonneg (m : ℝ)]
  have ht : t ∈ Set.Icc 0 1 := by
    refine ⟨div_nonneg xx (Nat.cast_nonneg _), ?_⟩
    by_cases z : m = 0
    · simp [t, z]
    · apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero z)).2
      linarith
  have mult : (m : ℝ) * t = x := by
    by_cases z : m = 0
    · have hzero : x = 0 := le_antisymm (by simpa [z] using hi) xx
      simp [hzero, t]
    · dsimp [t]
      field_simp
  have good : (m : ℝ) * (1 - t) ≤ t := by
    by_cases z : m = 0
    · simpa [z] using ht.1
    · have pos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
      apply le_of_mul_le_mul_left (a := (m : ℝ)) _ pos
      nlinarith [congrArg ((m : ℝ)*·) mult]
  let p (i : Fin n) := if i ∈ S then t else 0
  refine ⟨p, fun i ↦ by dsimp [p]; split <;> first | exact ht | exact ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · simpa [total, p, hs, nsmul_eq_mul] using mult
  · have form : poly p = factor t ^ m := by
      change (∏ i, factor (p i)) = _
      have piece i : factor (p i) = if i ∈ S then factor t else 1 := by
        by_cases h : i ∈ S <;> simp [p, h, factor]
      simp_rw [piece]
      simp [hs]
    intro k
    rw [← coeff_pbPoly, ← coeff_pbPoly, show pbPoly p = _ from form, coeff_bin, coeff_bin]
    exact peak_bin ht good k

/-- **Which means permit a given mode?** For $0\le m\le n$, the means of all profiles of
$n$ independent Bernoulli trials having $m$ as a mode fill the entire closed interval
$[m-m/(m+1),\,m+(n-m)/(n-m+1)]$. The tie interval describes existence. For $n=1$ its sole mean
$1/2$ forces the tie; for $n=2$ at mean $1/2$ both tied and untied profiles exist.

Source: Darroch (1964), Theorem 4, and Samuels (1965), via Tang and Tang, [Example 2.2(2),
equation (2.2), p. 3](https://arxiv.org/pdf/1908.10024#page=3), and Gnedin, [§5.1, pp.
17–19](https://arxiv.org/pdf/2408.06477v1#page=17), for the finite Poisson-binomial mean–mode
bounds. Gnedin, [§5.1, (18)–(19), pp. 18–19](https://arxiv.org/pdf/2408.06477v1#page=19),
describes the extreme mean levels for an adjacent tie. His pair is $k-1,k$; writing the lower
mode as $k$ gives the pair $k,k+1$ here. The tie interval describes existence. For $n=1$ its
sole mean $1/2$ forces the tie; for $n=2$ at mean $1/2$ both tied and untied profiles exist.
-/
public theorem exists_mode_iff {m : ℕ} (hm : m ≤ n) (x : ℝ) :
    (∃ p : Fin n → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧ ∑ i, p i = x ∧
      ∀ k, poissonBinomialPMF p k ≤ poissonBinomialPMF p m) ↔
    x ∈ Set.Icc ((m : ℝ) - m / (m + 1)) (m + (n - m : ℕ) / ((n - m : ℕ) + 1)) := by
  constructor
  · rintro ⟨p, hp, rfl, h⟩
    exact mean_bounds_of_mode p hp h
  · rintro ⟨hl, hr⟩
    by_cases mid : x ≤ m
    · apply padded hm _ mid
      have e : (m : ℝ) - x ≤ m / (m + 1) := by linarith
      have h := (le_div_iff₀ (by positivity)).1 e
      nlinarith
    · have sub : ((n - m : ℕ) : ℝ) = n - m := Nat.cast_sub hm
      have e : x - m ≤ (n - m : ℕ) / ((n - m : ℕ) + 1) := by linarith
      have h := (le_div_iff₀ (by positivity)).1 e
      obtain ⟨q, hq, eq, hmode⟩ := padded (n := n) (Nat.sub_le n m) (x := (n : ℝ) - x)
        (by rw [sub] at *; nlinarith) (by rw [sub]; linarith [lt_of_not_ge mid])
      refine ⟨fun i ↦ 1 - q i, fun i ↦ ⟨sub_nonneg.2 (hq i).2, sub_le_self _ (hq i).1⟩, ?_, ?_⟩
      · simp [sum_sub_distrib, total] at eq ⊢
        linarith
      · intro k
        have Z := reflect_mass q (Nat.sub_le n m)
        rw [Nat.sub_sub_self hm] at Z
        rw [Z]
        by_cases kn : k ≤ n
        · have H := reflect_mass q (Nat.sub_le n k)
          rw [Nat.sub_sub_self kn] at H
          exact H.trans_le (hmode _)
        · rw [poissonBinomialPMF_eq_zero_of_lt _ (lt_of_not_ge kn)]
          exact poissonBinomialPMF_nonneg hq _

/-- **Darroch's strict unit bound.** Every mode $m$ of a finite independent Bernoulli sum
satisfies $|m-\sum_i p_i|<1$, whether or not the mode is unique.

Source: Darroch (1964), Theorem 4, and Samuels (1965), via Tang and Tang, [Example 2.2(2),
equation (2.2), p. 3](https://arxiv.org/pdf/1908.10024#page=3), and Gnedin, [§5.1, pp.
17–19](https://arxiv.org/pdf/2408.06477v1#page=17), for the finite Poisson-binomial mean–mode
bounds. The finite law is meant, not a sum with an additional Poisson component. -/
public theorem abs_mode_sub_mean_lt_one (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {m : ℕ}
    (h : ∀ k, poissonBinomialPMF p k ≤ poissonBinomialPMF p m) : |(m : ℝ)-∑ i, p i| < 1 := by
  obtain ⟨a, b⟩ := mean_bounds_of_mode p hp h
  have lt (k : ℕ) : (k : ℝ) / (k + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  rw [abs_lt]
  constructor <;> linarith [lt m, lt (n - m)]


private lemma some_mode (p : Fin n → ℝ) (hp : box p) :
    ∃ z, ∀ k, poissonBinomialPMF p k ≤ poissonBinomialPMF p z := by
  obtain ⟨z, _, top⟩ := (range (n + 1)).exists_max_image (poissonBinomialPMF p) (by simp)
  refine ⟨z, fun k ↦ ?_⟩
  by_cases h : k ∈ range (n + 1)
  · exact top k h
  · rw [poissonBinomialPMF_eq_zero_of_lt _ (by simpa using h)]
    exact poissonBinomialPMF_nonneg hp _


/-- **An integer mean is the unique mode.** For a finite sum of independent Bernoulli trials,
if the success probabilities sum to $m\in\mathbb{N}$, the mass at $m$ exceeds the mass at
every other count.

Source: Darroch (1964), Theorem 4, and Samuels (1965), via Tang and Tang, [Example 2.2(2),
equation (2.2), p. 3](https://arxiv.org/pdf/1908.10024#page=3), and Gnedin, [§5.1, pp.
17–19](https://arxiv.org/pdf/2408.06477v1#page=17), for the finite Poisson-binomial mean–mode
bounds. This finite integer-mean conclusion does not include shifted Poisson laws. -/
public theorem unique_mode_of_integer_mean (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) {m : ℕ}
    (hm : ∑ i, p i = m) {j : ℕ} (hj : j ≠ m) : poissonBinomialPMF p j < poissonBinomialPMF p m := by
  obtain ⟨z, best⟩ := some_mode p hp
  have only (k : ℕ) (h : ∀ l, poissonBinomialPMF p l ≤ poissonBinomialPMF p k) : k = m := by
    have A := abs_mode_sub_mean_lt_one p hp h
    rw [hm, abs_lt] at A
    have a : k < m + 1 := by exact_mod_cast (show (k : ℝ) < (m : ℝ) + 1 by linarith [A.2])
    have b : m < k + 1 := by exact_mod_cast (show (m : ℝ) < (k : ℝ) + 1 by linarith [A.1])
    omega
  have eq := only z best
  apply lt_of_le_of_ne (eq ▸ best j)
  intro h
  exact hj (only j (fun k ↦ (eq ▸ best k).trans_eq h.symm))

/-- **Exact interval of means admitting twin modes.** For $0\le k<n$, there is a profile of $n$
Bernoulli probabilities with mean $x$ and with both $k$ and $k+1$ as modes exactly when

$$
k+\frac{1}{k+2}\le x\le k+\frac{n-k}{n-k+1}.
$$

Both bounds are inclusive. The tie interval describes existence. For $n=1$ its sole mean $1/2$
forces the tie; for $n=2$ at mean $1/2$ both tied and untied profiles exist.

Source: Darroch (1964), Theorem 4, and Samuels (1965), via Tang and Tang, [Example 2.2(2),
equation (2.2), p. 3](https://arxiv.org/pdf/1908.10024#page=3), and Gnedin, [§5.1, pp.
17–19](https://arxiv.org/pdf/2408.06477v1#page=17), for the finite Poisson-binomial mean–mode
bounds. Gnedin, [§5.1, (18)–(19), pp. 18–19](https://arxiv.org/pdf/2408.06477v1#page=19),
describes the extreme mean levels for an adjacent tie. His pair is $k-1,k$; writing the lower
mode as $k$ gives the pair $k,k+1$ here. The tie interval describes existence. For $n=1$ its
sole mean $1/2$ forces the tie; for $n=2$ at mean $1/2$ both tied and untied profiles exist.
-/
public theorem exists_tied_modes_iff {k : ℕ} (hk : k < n) (x : ℝ) :
    (∃ p : Fin n → ℝ, (∀ i, p i ∈ Set.Icc 0 1) ∧ ∑ i, p i = x ∧
      (∀ j, poissonBinomialPMF p j ≤ poissonBinomialPMF p k) ∧
      poissonBinomialPMF p k = poissonBinomialPMF p (k + 1)) ↔
    x ∈ Set.Icc ((k : ℝ) + 1 / (k + 2)) (k + (n - k : ℕ) / ((n - k : ℕ) + 1)) := by
  have alg : ((k : ℝ) + 1) - ((k : ℝ) + 1) / (k + 1 + 1) = k + 1 / (k + 2) := by
    field_simp
    ring
  constructor
  · rintro ⟨p, hp, rfl, h, eq⟩
    refine ⟨?_, (mean_bounds_of_mode p hp h).2⟩
    simpa only [Nat.cast_add, Nat.cast_one, alg] using
      (mean_bounds_of_mode p hp (fun j ↦ (h j).trans_eq eq)).1
  · rintro ⟨hl, hr⟩
    have kx : (k : ℝ) < x := lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hl
    have xk : x < (k : ℝ) + 1 := by
      apply lt_of_le_of_lt hr
      gcongr
      apply (div_lt_one (by positivity)).2
      linarith
    obtain ⟨p, hp, pm, pk⟩ := (exists_mode_iff hk.le x).2
      ⟨by linarith [show 0 ≤ (k : ℝ) / (k + 1) by positivity], hr⟩
    obtain ⟨q, hq, qm, qk⟩ := (exists_mode_iff (Nat.succ_le_of_lt hk) x).2
      ⟨by simpa [alg] using hl, by
        push_cast
        linarith [show (0 : ℝ) ≤ (n - (k + 1) : ℕ) / ((n - (k + 1) : ℕ) + 1) by positivity]⟩
    let w (t : ℝ) (i : Fin n) := (1 - t) * p i + t * q i
    let f t := poissonBinomialPMF (w t) (k + 1) - poissonBinomialPMF (w t) k
    have ct : Continuous f := by
      dsimp [f, w, poissonBinomialPMF]
      fun_prop
    have f0 : f 0 ≤ 0 := by simpa [f, w] using sub_nonpos.2 (pk (k + 1))
    have f1 : 0 ≤ f 1 := by simpa [f, w] using sub_nonneg.2 (qk k)
    obtain ⟨t, ht, eq⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) ct.continuousOn ⟨f0, f1⟩
    have hw : box (w t) := by
      intro i
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hp i).1) (mul_nonneg ht.1 (hq i).1)
      · dsimp [w]
        nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (hp i).2),
          mul_nonneg ht.1 (sub_nonneg.2 (hq i).2)]
    have sm : ∑ i, w t i = x := by
      simp [w, sum_add_distrib, ← mul_sum, pm, qm]
      ring
    have tie : poissonBinomialPMF (w t) k = poissonBinomialPMF (w t) (k + 1) :=
      (sub_eq_zero.1 eq).symm
    obtain ⟨z, zmax⟩ := some_mode (w t) hw
    have d := abs_mode_sub_mean_lt_one (w t) hw zmax
    rw [sm, abs_lt] at d
    have a : z < k + 2 := by exact_mod_cast (show (z : ℝ) < k + 2 by linarith [d.2])
    have b : k < z + 1 := by exact_mod_cast (show (k : ℝ) < z + 1 by linarith [d.1])
    refine ⟨w t, hw, sm, ?_, tie⟩
    rcases (show z = k ∨ z = k + 1 by omega) with rfl | rfl
    · exact zmax
    · exact fun j ↦ (zmax j).trans_eq tie.symm

open MeasureTheory in
/-- **Modes of independent Bernoulli random variables.** On a probability space let the
measurable, mutually independent counts $X_i$ be Bernoulli with parameters $p_i$. Every
maximizer $m$ of the probability of $\sum_i X_i=m$ satisfies

$$
m-\frac{m}{m+1}\le \sum_i p_i\le m+\frac{n-m}{n-m+1}.
$$

Source: Darroch (1964), Theorem 4, and Samuels (1965), via Tang and Tang, [Example 2.2(2),
equation (2.2), p. 3](https://arxiv.org/pdf/1908.10024#page=3), and Gnedin, [§5.1, pp.
17–19](https://arxiv.org/pdf/2408.06477v1#page=17), for the finite Poisson-binomial mean–mode
bounds. The independent-variable statement follows by identifying the count mass function. -/
public theorem mean_bounds_of_independent_mode {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin n → Ω → ℕ} {p : Fin n → ℝ}
    (hX : ∀ i, IsBernoulliRV (X i) μ (p i)) (hi : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    {m : ℕ} (hm : ∀ k : ℕ, μ.real {ω | ∑ i, X i ω = k} ≤ μ.real {ω | ∑ i, X i ω = m}) :
    (m : ℝ) - m / (m + 1) ≤ ∑ i, p i ∧ ∑ i, p i ≤ m + (n - m : ℕ) / ((n - m : ℕ) + 1) := by
  have mass (k : ℕ) : μ.real {ω | ∑ i, X i ω = k} = poissonBinomialPMF p k :=
    bernoulli_sum_pmf hX hi hmeas k
  exact mean_bounds_of_mode p (fun i ↦ ⟨(hX i).nonneg, (hX i).le_one⟩)
    (fun k ↦ by simpa only [← mass] using hm k)

end BernoulliModes
end ProbabilityTheory
