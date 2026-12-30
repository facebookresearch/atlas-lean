/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Vinogradov mean value theorem

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.NumberTheory.VinogradovMeanValue` —
vinogradov_mean_value (manifest `manifests/problems/vinogradov_mean_value.toml`, rev 1, submitter
Junyan Xu, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: converted each `@[eval_problem]` theorem
into a Batteries `theorem_wanted` (data/instance holes into
`def_wanted`), replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, inlined any `LeanEval` helper modules,
and placed the declarations in the `MathlibExt.NumberTheory.VinogradovMeanValueWanted` namespace.
Mathematical
statements are unchanged. Source: J. Bourgain, C. Demeter, and L. Guth,
`Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three`,
Ann. of Math. 184 (2) 2016, 633–682; T. D. Wooley,
`Nested efficient congruencing and relatives of Vinogradov's mean value theorem`, Proc. London Math.
Soc. 118 (4) 2019, 942–1016.
-/

module

public import MathlibExt.NumberTheory.VinogradovMeanValue.Phases
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-!
# From finite decoupling to the Vinogradov mean value count

The definition `J` retains the attribution above. Orthogonality counts solutions modulo a
prime power, including every integral solution. We use the critical moment of this finite
sum to bound all the even moments.
-/

open Finset VinogradovMeanValue
open scoped BigOperators

namespace MathlibExt.NumberTheory.VinogradovMeanValueWanted.NumberTheory.VinogradovMeanValue

@[expose] public section

-- Keep the full name of the original count.
set_option linter.dupNamespace false in
/-- **The Vinogradov mean value count.** For natural numbers $s$, $k$ and $X$, $J_{s,k}(X)$ is the
number of pairs of tuples $(x_1, \dots, x_s)$ and $(y_1, \dots, y_s)$ of integers in
$\{1, \dots, X\}$ such that $x_1^j + \dots + x_s^j = y_1^j + \dots + y_s^j$ for every natural
number $j \le k$, regarded as a real number. -/
def J (s k X : ℕ) : ℝ :=
  Finset.card {(x, y) : (Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X) |
    ∀ j ≤ k, ∑ i, (x i).1 ^ j = ∑ i, (y i).1 ^ j}

end

namespace MomentCount

/-- Apply `MetaMathlibExt.sum_stdAddChar_dot` to each pair of tuples in the expanded moment. -/
private lemma moment_eq {ι : Type} [Fintype ι] {N r : ℕ} [NeZero N] (s : ℕ)
    (v : ι → Fin r → ZMod N) :
    (𝔼 w, ‖∑ i, ZMod.stdAddChar (v i ⬝ᵥ w)‖ ^ (2 * s)) =
      (#{xy : (Fin s → ι) × (Fin s → ι) |
        (∑ i, v (xy.1 i)) = ∑ i, v (xy.2 i)} : ℝ) := by
  let V (x : Fin s → ι) := ∑ i, v (x i)
  have hp (w : Fin r → ZMod N) :
      (∑ i, ZMod.stdAddChar (v i ⬝ᵥ w)) ^ s = ∑ x, ZMod.stdAddChar (V x ⬝ᵥ w) := by
    rw [Fintype.sum_pow]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [show V x = ∑ i, v (x i) from rfl, sum_dotProduct]
    exact (congrArg Additive.toMul (map_sum ZMod.stdAddChar.toAddMonoidHom
      (fun i ↦ v (x i) ⬝ᵥ w) univ)).symm
  have he (w : Fin r → ZMod N) :
      (↑(‖∑ i, ZMod.stdAddChar (v i ⬝ᵥ w)‖ ^ (2 * s)) : ℂ) =
        ∑ xy : (Fin s → ι) × (Fin s → ι), ZMod.stdAddChar ((V xy.1 - V xy.2) ⬝ᵥ w) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', mul_pow,
      ← map_pow, hp, map_sum, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [sub_dotProduct]
    exact MetaMathlibExt.stdAddChar_mul_star _ _
  apply Complex.ofReal_injective
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [he]
  rw [sum_comm, sum_div, natCast_card_filter]
  refine sum_congr rfl fun xy _ ↦ ?_
  simp only [dotProduct]
  rw [MetaMathlibExt.sum_stdAddChar_dot, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  simp only [sub_eq_zero, V]
  split <;> simp [NeZero.ne N]

/-- For injective labels, the sum of the squares of the block norms just counts the labels. -/
private lemma singleton_blocks {ι Ω κ : Type} [Fintype ι] [Fintype Ω] [Nonempty Ω]
    [Fintype κ] [DecidableEq κ] (g : ι → κ) (hg : Function.Injective g)
    (f : ι → Ω → ℂ) (hf : ∀ i w, ‖f i w‖ = 1) {P : ℕ} (hP : 0 < P) :
    (∑ c : κ, (𝔼 w, ‖∑ i with g i = c, f i w‖ ^ P) ^ (2 / (P : ℝ))) =
      (Fintype.card ι : ℝ) := by
  classical
  calc
    _ = ∑ c : κ, ∑ i with g i = c, (1 : ℝ) := by
      refine sum_congr rfl fun c _ ↦ ?_
      by_cases h : ∃ i, g i = c
      · obtain ⟨i, rfl⟩ := h
        have he : univ.filter (fun j ↦ g j = g i) = {i} := by ext; simp [hg.eq_iff]
        simp [he, hf]
      · have he : univ.filter (fun i ↦ g i = c) = ∅ :=
          filter_eq_empty_iff.mpr fun i _ hi ↦ h ⟨i, hi⟩
        simp [he, zero_pow hP.ne', Real.zero_rpow (show 2 / (P : ℝ) ≠ 0 by positivity)]
    _ = _ := by rw [sum_fiberwise]; simp

/-- Below the critical exponent, split at `‖F‖² = X`. Above it, bound the excess powers
by the pointwise bound. This also handles the zeroth moment. -/
private lemma moment_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (s d : ℕ) {X c : ℝ}
    (hX : 0 < X) (hc : 0 ≤ c) (F : Ω → ℂ) (hF : ∀ w, ‖F w‖ ≤ X)
    (h : (𝔼 w, ‖F w‖ ^ (2 * d)) ≤ c * X ^ d) :
    (𝔼 w, ‖F w‖ ^ (2 * s)) ≤ (1 + c) * (X ^ s + X ^ ((2 * s : ℝ) - d)) := by
  rcases le_total s d with hsd | hds
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hsd
    apply le_of_mul_le_mul_right _ (pow_pos hX a)
    calc
      _ ≤ 𝔼 w, (X ^ (s + a) + ‖F w‖ ^ (2 * (s + a))) := by
        rw [expect_mul]
        refine expect_le_expect fun w _ ↦ ?_
        simp only [pow_mul, pow_add]
        rcases le_total (‖F w‖ ^ 2) X with hw | hw
        · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
      _ ≤ X ^ (s + a) + c * X ^ (s + a) := by
        rw [expect_add_distrib, Fintype.expect_const]
        exact add_le_add_right h _
      _ = (1 + c) * X ^ s * X ^ a := by rw [pow_add]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hds
    calc
      _ ≤ (𝔼 w, ‖F w‖ ^ (2 * d)) * X ^ (2 * a) := by
        rw [expect_mul]
        refine expect_le_expect fun w _ ↦ ?_
        rw [mul_add, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF w) _) (by positivity)
      _ ≤ c * X ^ d * X ^ (2 * a) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = c * X ^ ((2 * (↑(d + a) : ℝ)) - d) := by
        rw [mul_assoc, ← pow_add, ← Real.rpow_natCast]
        congr 2
        push_cast
        ring
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_left zero_le_one
        · exact le_add_of_nonneg_left (by positivity)

-- The reduction lives beside `J` in its original namespace.
set_option linter.dupNamespace false in
/-- Suppose that for each prime `p`, degree `1 ≤ k < p`, and `u > 0`, the displayed
`k(k+1)`-th moment decoupling bound holds for every system on a finite nonempty sample
space at every depth, with `C > 0` depending only on `p, k, u`. Then for all natural
`s, k` and real `ε > 0`, `J s k X` is `O(X^(s + ε) + X^(2s - k(k+1)/2 + ε))` as `X → ∞`. -/
public theorem of_decoupling
    (D : ∀ (p k : ℕ) [Fact p.Prime], 1 ≤ k → k < p → ∀ u : ℝ, 0 < u →
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) {ι Ω : Type} [Fintype Ω] [Nonempty Ω]
        (t : ι → ℤ) (f : ι → Ω → ℂ) (A : Finset ι), _root_.VinogradovMeanValue.System p k n t f A →
          let P := k * (k + 1)
          (𝔼 w, ‖∑ i ∈ A, f i w‖ ^ P) ≤ C * (p : ℝ) ^ ((P : ℝ) * u * n) *
            (∑ c : ZMod (p ^ n), (𝔼 w, ‖∑ i ∈ A with (t i : ZMod (p ^ n)) = c, f i w‖ ^ P) ^
              (2 / (P : ℝ))) ^ (P / 2))
    (s k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    J s k =O[Filter.atTop]
      fun X ↦ (X ^ (s + ε) + X ^ ((2 * s : ℝ) - k * (k + 1) / 2 + ε) : ℝ) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · refine Asymptotics.IsBigO.of_bound 1 ((Filter.eventually_ge_atTop 1).mono fun X hX ↦ ?_)
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    rw [Real.norm_of_nonneg (by unfold J; positivity), Real.norm_of_nonneg (by positivity), one_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      J s 0 X ≤ (↑(Fintype.card ((Fin s → Icc 1 X) × (Fin s → Icc 1 X))) : ℝ) := by
        rw [← card_univ]
        exact Nat.cast_le.mpr (card_filter_le _ _)
      _ = (X : ℝ) ^ (2 * (s : ℝ)) := by
        simp [Nat.card_Icc, two_mul, Real.rpow_add (show (0 : ℝ) < X by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX' (by simpa using hε.le)
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes (k + 1)
  have : Fact p.Prime := ⟨hp⟩
  let P := k * (k + 1)
  have hP : 0 < P := Nat.mul_pos hk (Nat.succ_pos _)
  obtain ⟨C, hC, hD⟩ := D p k hk hkp (ε / P) (by positivity)
  refine Asymptotics.IsBigO.of_bound (1 + C * (p : ℝ) ^ ε)
    ((Filter.eventually_ge_atTop 1).mono fun X hX ↦ ?_)
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0 : ℝ) < X := zero_lt_one.trans_le hX'
  rw [Real.norm_of_nonneg (by unfold J; positivity), Real.norm_of_nonneg (by positivity)]
  -- This depth separates the labels, but costs at most one extra factor of `p ^ ε`.
  let n := Nat.log p X + 1
  have hn : X < p ^ n := Nat.lt_pow_succ_log_self hp.one_lt X
  have hscale : (p : ℝ) ^ ((P : ℝ) * (ε / P) * n) ≤ (p : ℝ) ^ ε * (X : ℝ) ^ ε := by
    rw [mul_div_cancel₀ ε (by positivity), mul_comm ε, Real.rpow_natCast_mul (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hε.le
    exact_mod_cast (show p ^ n ≤ p * X by
      rw [show n = Nat.log p X + 1 from rfl, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p (by omega)))
  let I := ↥(Icc 1 X)
  let Ω := Fin (k + 1) → ZMod (p ^ (k * n))
  let t (i : I) : ℤ := i.val
  let v (i : I) (j : Fin (k + 1)) := (i.val : ZMod (p ^ (k * n))) ^ j.val
  let f (i : I) (w : Ω) := ZMod.stdAddChar (v i ⬝ᵥ w)
  have hf (i : I) (w : Ω) : ‖f i w‖ = 1 := AddChar.norm_apply _ _
  have hcard : Fintype.card I = X := by simp [I, Nat.card_Icc]
  have hinj : Function.Injective (fun i : I ↦ (t i : ZMod (p ^ n))) := by
    intro i j hij
    simp only [t, Int.cast_natCast] at hij
    apply Subtype.ext
    simpa only [ZMod.val_natCast_of_lt ((mem_Icc.mp i.property).2.trans_lt hn),
      ZMod.val_natCast_of_lt ((mem_Icc.mp j.property).2.trans_lt hn)] using congrArg ZMod.val hij
  -- Shifting one coordinate realizes the corresponding monomial.
  have hsys : _root_.VinogradovMeanValue.System p k n t f univ := by
    refine system_of_monomials fun j _ hj ↦ ?_
    let e : Ω := Pi.single ⟨j, Nat.lt_succ_of_le hj⟩ 1
    refine ⟨Polynomial.X ^ j, ⟨Equiv.addLeft e, 1, norm_one, fun i _ w ↦ ?_⟩, by simp⟩
    change ZMod.stdAddChar (v i ⬝ᵥ (e + w)) = _
    rw [dotProduct_add, AddChar.map_add_eq_mul, one_mul, Polynomial.eval_pow, Polynomial.eval_X]
    simp [e, dotProduct_single, phase, t, v, f]
  let F (w : Ω) := ∑ i, f i w
  have hF (w : Ω) : ‖F w‖ ≤ X := by
    refine (norm_sum_le univ (fun i ↦ f i w)).trans ?_
    simp [hf, hcard]
  have hcrit : (𝔼 w, ‖F w‖ ^ (2 * (P / 2))) ≤
      C * (p : ℝ) ^ ε * (X : ℝ) ^ ε * (X : ℝ) ^ (P / 2) := by
    have h := hD n t f univ hsys
    dsimp only at h
    rw [singleton_blocks _ hinj f hf hP, hcard] at h
    rw [Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)]
    refine h.trans ?_
    rw [mul_assoc C ((p : ℝ) ^ ε)]
    gcongr
  -- Every equality over the naturals remains true after reduction modulo the prime power.
  have hJ : J s k X ≤ 𝔼 w, ‖F w‖ ^ (2 * s) := by
    refine le_trans ?_ (moment_eq s v).symm.le
    refine Nat.cast_le.mpr (card_le_card fun xy hxy ↦ ?_)
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    funext j
    have hj := (mem_filter.mp hxy).2 j.val (Nat.le_of_lt_succ j.isLt)
    rw [Finset.sum_apply, Finset.sum_apply]
    simpa only [v, Nat.cast_pow, Nat.cast_sum] using
      congrArg (Nat.cast : ℕ → ZMod (p ^ (k * n))) hj
  refine hJ.trans ((moment_le s (P / 2) hX₀ (by positivity) F hF hcrit).trans ?_)
  have hd : ((P / 2 : ℕ) : ℝ) = (k : ℝ) * (k + 1) / 2 := by
    simp [P, Nat.cast_div_charZero (Nat.two_dvd_mul_add_one k)]
  rw [hd, Real.rpow_add hX₀, Real.rpow_add hX₀, Real.rpow_natCast]
  calc
    _ ≤ ((X : ℝ) ^ ε + C * (p : ℝ) ^ ε * (X : ℝ) ^ ε) *
        ((X : ℝ) ^ s + (X : ℝ) ^ ((2 * s : ℝ) - k * (k + 1) / 2)) := by
      gcongr
      exact Real.one_le_rpow hX' hε.le
    _ = _ := by ring

end MomentCount

end MathlibExt.NumberTheory.VinogradovMeanValueWanted.NumberTheory.VinogradovMeanValue
