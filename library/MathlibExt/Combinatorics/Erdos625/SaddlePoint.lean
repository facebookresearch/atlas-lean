/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.BoundedMoment
public import MathlibExt.Combinatorics.Sequences.LogConcaveProducts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Polynomial Finset Real
open MathlibExt.Combinatorics.Sequences.Unimodal
open MathlibExt.Combinatorics.Sequences.UnimodalProductsWanted (logConcave_mul)

private abbrev good (P : ℝ[X]) := (∀ i, 0 ≤ P.coeff i) ∧
  IsLogConcave P.coeff P.natDegree ∧ NoInternalZeros P.coeff P.natDegree

-- Ratios of successive nonzero coefficients decrease along the support.
private theorem ratio_cross {P : ℝ[X]} (hP : good P) {i j : ℕ} (hij : i ≤ j) :
    P.coeff i * P.coeff (j + 1) ≤ P.coeff (i + 1) * P.coeff j := by
  induction j, hij using Nat.le_induction with
  | base => exact (mul_comm ..).le
  | succ j hij ih =>
    by_cases hi : P.coeff i = 0
    · simpa only [hi, zero_mul] using mul_nonneg (hP.1 (i + 1)) (hP.1 (j + 1))
    by_cases hk : P.coeff (j + 2) = 0
    · rw [hk, mul_zero]; exact mul_nonneg (hP.1 _) (hP.1 _)
    have hd := le_natDegree_of_ne_zero hk
    have hj : 0 < P.coeff j := by
      obtain rfl | hlt := hij.eq_or_lt
      · exact lt_of_le_of_ne (hP.1 _) (Ne.symm hi)
      · exact lt_of_le_of_ne (hP.1 _) (hP.2.2 i j (j + 2) hlt (by omega) hd hi hk).symm
    apply le_of_mul_le_mul_right _ hj
    calc
      _ = P.coeff i * (P.coeff j * P.coeff (j + 2)) := by ring
      _ ≤ P.coeff i * P.coeff (j + 1) ^ 2 := mul_le_mul_of_nonneg_left (hP.2.1 j hd) (hP.1 i)
      _ = (P.coeff i * P.coeff (j + 1)) * P.coeff (j + 1) := by ring
      _ ≤ (P.coeff (i + 1) * P.coeff j) * P.coeff (j + 1) :=
        mul_le_mul_of_nonneg_right ih (hP.1 _)
      _ = _ := by ring

private theorem climb {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i ≤ f (i + 1)) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (ih fun i hi hi' => h i hi (by omega)).trans (h b hb (by omega))

-- Tilting by a ratio makes two adjacent coefficients equal, and maximal.
private theorem supporting_tilt {P : ℝ[X]} (hP : good P) {n : ℕ}
    (h0 : 0 < P.coeff n) (h1 : 0 < P.coeff (n + 1)) :
    ∃ z : ℝ, 0 < z ∧ ∀ j, P.coeff j * z ^ j ≤ P.coeff (n + 1) * z ^ (n + 1) := by
  let z := P.coeff n / P.coeff (n + 1)
  have hz : 0 < z := div_pos h0 h1
  let f (i : ℕ) := P.coeff i * z ^ i
  have up (i : ℕ) (hi : i ≤ n) : f i ≤ f (i + 1) := by
    have he := ratio_cross hP hi
    have h : P.coeff i ≤ P.coeff (i + 1) * z := by
      dsimp [z]; rw [← mul_div_assoc, le_div_iff₀ h1]; exact he
    simpa only [f, pow_succ, mul_right_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_right h (pow_nonneg hz.le i)
  have down (i : ℕ) (hi : n ≤ i) : f (i + 1) ≤ f i := by
    have he := ratio_cross hP hi
    have h : P.coeff (i + 1) * z ≤ P.coeff i := by
      dsimp [z]; rw [← mul_div_assoc, div_le_iff₀ h1]; linarith only [he]
    simpa only [f, pow_succ, mul_right_comm, mul_assoc, mul_comm] using
      mul_le_mul_of_nonneg_right h (pow_nonneg hz.le i)
  refine ⟨z, hz, fun j => ?_⟩
  rcases le_total j (n + 1) with hj | hj
  · exact climb hj (fun i _ hi => up i (by omega))
  · exact (antitoneOn_nat_Ici_of_succ_le down (show n ≤ n + 1 by omega) (by omega : n ≤ j) hj)

/-- **A polynomial coefficient at a supporting tilt.** Suppose a real polynomial $P$ of degree
$d$ has nonnegative coefficients $a_i$. Suppose $a_i a_{i+2}\le a_{i+1}^2$ whenever $i+2\le d$,
and that there is no zero coefficient between two positive coefficients. If $a_i,a_{i+1}>0$ for
a nonnegative integer $i$, then for some real $z>0$,
$P(z)\le(d+1)a_{i+1}z^{i+1}$.

Source: [ATLAS contributors, *ATLAS mathematics library*
(Products of log-concave polynomials)][atlasFiniteGraphProbability], for the coefficient conditions.
The tilt uses adjacent coefficients. -/
public theorem exists_tilt_eval_le {P : ℝ[X]} (hnn : ∀ i, 0 ≤ P.coeff i)
    (hlc : IsLogConcave P.coeff P.natDegree) (hnz : NoInternalZeros P.coeff P.natDegree)
    {i : ℕ} (hi : 0 < P.coeff i) (hj : 0 < P.coeff (i + 1)) :
    ∃ z : ℝ, 0 < z ∧ P.eval z ≤ (P.natDegree + 1 : ℕ) * (P.coeff (i + 1) * z ^ (i + 1)) := by
  obtain ⟨z, hz, h⟩ := supporting_tilt ⟨hnn, hlc, hnz⟩ hi hj
  refine ⟨z, hz, ?_⟩
  rw [eval_eq_sum_range]
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_le_sum (s := range (P.natDegree + 1)) (fun j _ => h j)

private noncomputable abbrev mass (u : ℕ) : ℝ := ((u.factorial : ℝ) * 2 ^ u.choose 2)⁻¹
private noncomputable abbrev step (u : ℕ) : ℝ := ((u : ℝ) + 1) * 2 ^ u

private theorem coeff_block (t j : ℕ) : (blockPolynomial t).coeff j =
    if j ∈ Icc 1 t then mass j else 0 := by
  rw [blockPolynomial, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']

private theorem step_mass (u : ℕ) : mass (u + 1) * step u = mass u := by
  unfold mass step
  rw [Nat.factorial_succ, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
  push_cast
  field_simp

private theorem mass_lc (u : ℕ) : mass u * mass (u + 2) ≤ mass (u + 1) ^ 2 := by
  have hstep : step u ≤ step (u + 1) := by
    unfold step
    gcongr <;> simp
  have hmono := mul_le_mul_of_nonneg_left hstep (show 0 ≤ mass (u + 2) by positivity)
  rw [step_mass (u + 1)] at hmono
  calc
    _ = mass (u + 1) * (mass (u + 2) * step u) := by rw [← step_mass u]; ring
    _ ≤ _ := by rw [sq]; gcongr

private theorem good_block (t : ℕ) : good (blockPolynomial t) := by
  have nn j : 0 ≤ (blockPolynomial t).coeff j := by rw [coeff_block]; split <;> positivity
  refine ⟨nn, ?_, ?_⟩
  · intro j _
    by_cases h0 : j ∈ Icc 1 t <;> by_cases h2 : j + 2 ∈ Icc 1 t
    · have h1 : j + 1 ∈ Icc 1 t := mem_Icc.mpr ⟨by omega, by have ht := (mem_Icc.mp h2).2; omega⟩
      simpa only [coeff_block, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2] using mass_lc j
    all_goals simp only [coeff_block, h0, h2, ite_true, ite_false, mul_zero, zero_mul, sq_nonneg]
  · intro i j k hij hjk _ _ hk
    have hk' : k ∈ Icc 1 t := by_contra fun h => hk (by simp [coeff_block, h])
    have hj : j ∈ Icc 1 t := mem_Icc.mpr ⟨by omega, hjk.le.trans (mem_Icc.mp hk').2⟩
    rw [coeff_block, ite_eq_left hj]
    positivity

private theorem good_power (t k : ℕ) : good (blockPolynomial t ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨fun i => by rw [coeff_one]; split <;> norm_num,
      fun i hi => ?_, fun i j k hij hjk hk => ?_⟩
    · simp at hi
    · simp at hk; omega
  | succ k ih =>
    rw [pow_succ]
    exact logConcave_mul ih.1 (good_block t).1 ih.2.1 (good_block t).2.1 ih.2.2 (good_block t).2.2

private theorem degree_block_le (t : ℕ) : (blockPolynomial t).natDegree ≤ t := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_block, ite_eq_right (fun h => hi.not_ge (mem_Icc.mp h).2)]

private theorem coeff_power_pos {t : ℕ} (ht : 1 ≤ t) (k n : ℕ) (hlo : k ≤ n) (hhi : n ≤ k * t) :
    0 < (blockPolynomial t ^ k).coeff n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hhi
    simp [hn]
  | succ k ih =>
    rw [Nat.succ_mul] at hhi
    let u := max 1 (n - k * t)
    have hkt : k ≤ k * t := Nat.le_mul_of_pos_right k ht
    have hu : u ∈ Icc 1 t := mem_Icc.mpr ⟨le_max_left _ _, max_le ht (by omega)⟩
    have hnr : k ≤ n - u ∧ n - u ≤ k * t ∧ u ≤ n := by dsimp [u]; omega
    have hb : 0 < (blockPolynomial t).coeff u := by rw [coeff_block, ite_eq_left hu]; positivity
    rw [pow_succ, coeff_mul]
    apply (mul_pos (ih (n - u) hnr.1 hnr.2.1) hb).trans_le
    exact single_le_sum (f := fun ij : ℕ × ℕ => (blockPolynomial t ^ k).coeff ij.1 *
      (blockPolynomial t).coeff ij.2)
      (fun ij _ => mul_nonneg ((good_power t k).1 _) ((good_block t).1 _))
      (show (n - u, u) ∈ antidiagonal n from mem_antidiagonal.mpr (Nat.sub_add_cancel hnr.2.2))

/-- **Exponential-tilt surrogate for the bounded first moment.** For nonnegative integers $n,k,t$,
let $F_t(X)=\sum_{u=1}^t X^u/(u!2^{\binom u2})$. The surrogate is the infimum over real $v$ of
$\log((n!/k!) F_t(e^v)^k e^{-nv})$. The real logarithm is assigned zero at zero, and an
unbounded-below infimum is assigned zero; the interior coefficient estimate avoids those cases.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public noncomputable def saddleLog (n k t : ℕ) : ℝ :=
  ⨅ v : ℝ, log ((n.factorial / (k.factorial : ℝ)) * (blockPolynomial t).eval (exp v) ^ k /
    exp v ^ n)

/-- **Finite error bound for the saddle-point first moment.** Let $n,k,t$ be nonnegative integers
with $k<n\le kt$. Write $E$ for the expected number of unordered proper partitions into exactly
$k$ classes of size at most $t$ in the uniformly random labeled graph on $n$ vertices. For
$F_t(X)=\sum_{u=1}^t X^u/(u!2^{\binom u2})$ put
$L=\inf_{z>0}\log((n!/k!)F_t(z)^k/z^n)$. Then $\log E\le L\le\log E+\log(kt+1)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The coefficient and tilt estimates for the bounded-coloring polynomial are derived here.
The finite error bound follows here from log-concavity of the tilted coefficients. -/
public theorem log_expected_le_saddleLog_le {n k t : ℕ} (hk : k < n) (ht : n ≤ k * t) :
    log (expected n k t) ≤ saddleLog n k t ∧
      saddleLog n k t ≤ log (expected n k t) + log ((k * t + 1 : ℕ) : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let n := r + 1
  let P := blockPolynomial t ^ k
  let A := (n.factorial : ℝ) / k.factorial
  have hA : 0 < A := by dsimp [A]; positivity
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr fun he => by simp [he] at ht
  have hp : good P := good_power t k
  have h0 : 0 < P.coeff r := coeff_power_pos ht1 k r (by omega) (by omega)
  have h1 : 0 < P.coeff n := coeff_power_pos ht1 k n hk.le ht
  have hE : expected n k t = A * P.coeff n := by
    have he := expected_mul_factorial n k t
    dsimp [A, P]
    field_simp
    linarith only [he]
  have hdeg : P.natDegree ≤ k * t := by
    rw [show P.natDegree = k * (blockPolynomial t).natDegree from natDegree_pow _ _]
    exact Nat.mul_le_mul_left _ (degree_block_le t)
  let g (v : ℝ) := log (A * P.eval (exp v) / exp v ^ n)
  have hlo (v : ℝ) : log (expected n k t) ≤ g v := by
    have hterm : P.coeff n * exp v ^ n ≤ P.eval (exp v) := by
      rw [eval_eq_sum_range]
      exact single_le_sum (fun i _ => mul_nonneg (hp.1 i) (pow_nonneg (exp_pos _).le i))
        (mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero h1.ne')))
    rw [hE]
    apply log_le_log (mul_pos hA h1)
    apply (le_div_iff₀ (pow_pos (exp_pos _) n)).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm hA.le
  change log (expected n k t) ≤ saddleLog n k t ∧ saddleLog n k t ≤ _
  have heq : saddleLog n k t = ⨅ v, g v := by simp only [saddleLog, g, A, P, eval_pow]
  rw [heq]
  refine ⟨le_ciInf hlo, ?_⟩
  obtain ⟨z, hz, hmax⟩ := exists_tilt_eval_le hp.1 hp.2.1 hp.2.2 h0 h1
  refine (ciInf_le ⟨_, Set.forall_mem_range.mpr hlo⟩ (log z)).trans ?_
  unfold g
  rw [exp_log hz, hE, ← log_mul (mul_pos hA h1).ne' (by positivity)]
  apply log_le_log
  · apply div_pos (mul_pos hA _) (pow_pos hz n)
    rw [eval_eq_sum_range]
    exact (mul_pos h1 (pow_pos hz n)).trans_le
      (single_le_sum (fun i _ => mul_nonneg (hp.1 i) (pow_nonneg hz.le i))
        (mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero h1.ne'))))
  · apply (div_le_iff₀ (pow_pos hz n)).mpr
    have hd' : (P.natDegree + 1 : ℕ) ≤ k * t + 1 := by omega
    have hb := hmax.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd')
      (mul_pos h1 (pow_pos hz n)).le)
    change P.eval z ≤ _ * (P.coeff n * z ^ n) at hb
    calc
      _ ≤ A * ((k * t + 1 : ℕ) * (P.coeff n * z ^ n)) := mul_le_mul_of_nonneg_left hb hA.le
      _ = _ := by ring

/-- **Evaluation upper bound for the bounded first moment.** For nonnegative integers $n,k,t$
and any real $z>0$, the expected number of unordered proper colorings into $k$ nonempty classes
of size at most $t$ satisfies $E_{n,k,t}\le(n!/k!)F_t(z)^k/z^n$, where
$F_t(z)=\sum_{u=1}^t z^u/(u!2^{\binom u2})$. This bound includes infeasible class counts.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The coefficient and tilt estimates for the bounded-coloring polynomial are derived here. -/
public theorem expected_le_tilt (n k t : ℕ) {z : ℝ} (hz : 0 < z) :
    expected n k t ≤ (n.factorial / (k.factorial : ℝ)) *
      (blockPolynomial t).eval z ^ k / z ^ n := by
  let P := blockPolynomial t ^ k
  have he : expected n k t = (n.factorial / (k.factorial : ℝ)) * P.coeff n := by
    have h := expected_mul_factorial n k t
    dsimp only [P]; field_simp; linarith only [h]
  have hterm : P.coeff n * z ^ n ≤ P.eval z := by
    rw [eval_eq_sum_range]
    have hnn (i : ℕ) : 0 ≤ P.coeff i * z ^ i :=
      mul_nonneg ((good_power t k).1 _) (pow_nonneg hz.le i)
    by_cases h : n ≤ P.natDegree
    · exact single_le_sum (fun i _ => hnn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h), zero_mul]
      exact sum_nonneg (fun i _ => hnn i)
  rw [he, le_div_iff₀ (pow_pos hz n), mul_assoc]
  simpa only [P, eval_pow] using mul_le_mul_of_nonneg_left hterm
    (by positivity : (0 : ℝ) ≤ n.factorial / (k.factorial : ℝ))

/-- **Feasibility of a positive bounded-coloring mean.** If the expected number of unordered
proper colorings with $k$ nonempty classes of size at most $t$ on $n$ vertices is positive, then
$n\le kt$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The coefficient and tilt estimates for the bounded-coloring polynomial are derived here. -/
public theorem expected_pos_feasible {n k t : ℕ} (h : 0 < expected n k t) : n ≤ k * t := by
  have he := expected_mul_factorial n k t
  have hp : (blockPolynomial t ^ k).coeff n ≠ 0 := by
    intro hh
    rw [hh, mul_zero] at he
    exact (mul_pos (by positivity : 0 < (k.factorial : ℝ)) h).ne' he
  exact (le_natDegree_of_ne_zero hp).trans (by
    rw [natDegree_pow]; exact Nat.mul_le_mul_left _ (degree_block_le t))

/-- **Strict positivity in the feasible range.** For integers $t\ge1$ and $k\le n\le kt$, the
expected number of proper unordered $t$-bounded $k$-colorings of a uniformly random graph on $n$
labeled vertices is strictly positive.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The coefficient and tilt estimates for the bounded-coloring polynomial are derived here. -/
public theorem expected_pos_of_feasible {n k t : ℕ} (ht : 1 ≤ t) (hl : k ≤ n) (hu : n ≤ k * t) :
    0 < expected n k t := by
  have hp := mul_pos (by positivity : 0 < (n.factorial : ℝ)) (coeff_power_pos ht k n hl hu)
  rw [← expected_mul_factorial] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end SimpleGraph.BoundedColoring
