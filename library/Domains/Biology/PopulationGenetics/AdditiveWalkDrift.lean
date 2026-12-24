/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AdaptiveWalkDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Drift on additive landscapes

For additive fitness on the Boolean cube we compute the effect of flipping one site.
For unit weights we give the exact drift. Under logarithmically strong selection we
bound the drift from below and the expected time to reach a neighbourhood of the
all-ones string or the string itself from above.
-/

public section

open Finset Real Matrix
open BooleanCube (flipCoord flipCoord_apply_self flipCoord_apply_of_ne)

namespace Domains.Biology.PopulationGenetics.AdaptiveWalkDrift

variable {n N : ℕ} {β c : ℝ}

/-- **Additive landscape.** For a bit string $x$ of length $n$ and real site weights $w_i$,
fitness is $\sum_{i:x_i=1} w_i$. The empty sum is zero. The definition allows arbitrary
weights, including the positive weights of the additive model.

Source: introduced here for the ATLAS page *Logarithmic selection threshold for adaptation
on additive landscapes* (Model). -/
noncomputable def additiveLandscape (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, if x i then w i else 0

/-- **Fitness change at one site.** On the additive landscape with real weights $w_i$,
flipping site $i$ of a bit string $x$ changes fitness by $-w_i$ if $x_i=1$ and by $w_i$
if $x_i=0$.

Source: derived here. -/
theorem additiveLandscape_flip_sub (w : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) :
    additiveLandscape w (flipCoord x i) - additiveLandscape w x =
      if x i then -w i else w i := by
  rw [additiveLandscape, additiveLandscape, ← sum_sub_distrib, sum_eq_single i]
  · rw [flipCoord_apply_self]
    cases x i <;> simp
  · intro j _ hji
    rw [flipCoord_apply_of_ne x hji, sub_self]
  · simp

/-- **Equal effects.** The additive fitness of a bit string $x$ with all site weights one
is the number of ones in $x$, including zero for the empty string.

Source: derived here for the ATLAS page *Logarithmic selection threshold for adaptation
on additive landscapes* (Model). -/
theorem additiveLandscape_one (x : Fin n → Bool) :
    additiveLandscape 1 x = ((univ.filter fun i => x i = true).card : ℝ) := by
  simp only [additiveLandscape, Pi.one_apply, sum_boole]

private theorem equalEffects_le (x : Fin n → Bool) : additiveLandscape 1 x ≤ n := by
  rw [additiveLandscape_one]
  exact_mod_cast (card_filter_le univ (fun i => x i = true)).trans_eq
    (card_univ.trans (Fintype.card_fin n))

/-- **Drift for unit weights.** Let $N$ be a positive population size and $\beta$ any real
selection strength. For a bit string $x$ of length $n$ with $k$ ones, the expected fitness
gain per weak-mutation trial with unit weights is

$$p_{\mathrm{fix}}(1)\left(\frac{n-k}{n}-\frac{k}{n}e^{-2(N-1)\beta}\right),$$

where $p_{\mathrm{fix}}$ is Kimura's fixation probability at $N,\beta$. For $n=0$ the
chain stays put and division by zero gives zero.

Source: derived here for the ATLAS page *Logarithmic selection threshold for adaptation
on additive landscapes* (Drift). -/
theorem drift_equalEffects (hN : N ≠ 0) (β : ℝ) (x : Fin n → Bool) :
    drift N β (additiveLandscape 1) x = pFix N β 1 *
      ((n - additiveLandscape 1 x) / n - additiveLandscape 1 x / n * exp (-(2 * (N - 1) * β))) := by
  rw [drift_eq]
  have hsite (i : Fin n) :
      let d := additiveLandscape 1 (flipCoord x i) - additiveLandscape 1 x
      pFix N β d * d = pFix N β 1 - (if x i then (1 : ℝ) else 0) *
        (pFix N β 1 + pFix N β (-1)) := by
    dsimp only
    rw [additiveLandscape_flip_sub, Pi.one_apply]
    cases x i <;> simp
  simp_rw [hsite]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul,
    pFix_neg hN, mul_one]
  simp only [additiveLandscape, Pi.one_apply]
  ring

/-- **Lower bound on the drift for unit weights.** Let $n,N$ be positive integers, $c>1$
and $\beta$ a real selection strength with $2(N-1)\beta\ge\log(cn)$. At a bit string $x$
with $z$ zeros among its $n$ sites, the expected gain in the number of ones per
weak-mutation trial is at least $p_{\mathrm{fix}}(1)(cz-1)/(cn)$, with Kimura fixation
probability at population size $N$ and selection strength $\beta$.

Source: derived here for the ATLAS page *Logarithmic selection threshold for adaptation
on additive landscapes* (Expansion). -/
theorem drift_equalEffects_ge_of_log_le (hn : 0 < n) (hN : N ≠ 0) (hc : 1 < c)
    (hsel : log (c * n) ≤ 2 * (N - 1) * β) (x : Fin n → Bool) :
    pFix N β 1 * ((c * (n - additiveLandscape 1 x) - 1) / (c * n)) ≤
      drift N β (additiveLandscape 1) x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc' : 0 < c := zero_lt_one.trans hc
  have hcn := mul_pos hc' hn'
  have he : exp (-(2 * (N - 1) * β)) ≤ 1 / (c * n) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ hcn ((log_le_iff_le_exp hcn).mp hsel)
  have hback := mul_le_mul_of_nonneg_right ((div_le_one hn').mpr (equalEffects_le x))
    (exp_pos (-(2 * (N - 1) * β))).le
  rw [drift_equalEffects hN]
  apply mul_le_mul_of_nonneg_left _ (pFix_pos hN β 1).le
  calc
    _ = (n - additiveLandscape 1 x) / n - 1 / (c * n) := by field_simp
    _ ≤ _ := sub_le_sub_left (hback.trans (by simpa using he)) _

/-! ## Expected time to approach the all-ones string -/

-- Measure the number of zeros on a logarithmic scale above the target set.
private noncomputable def walkPotential (c a z : ℝ) : ℝ :=
  if a ≤ z then c * a / (c * a - 1) + (log (c * z - 1) - log (c * a - 1)) else 0

variable {a z t : ℝ}

private theorem walkPotential_nonneg (hc : 0 < c) (hca : 0 < c * a - 1) (z : ℝ) :
    0 ≤ walkPotential c a z := by
  unfold walkPotential
  split_ifs with hz
  · exact add_nonneg (div_nonneg (by linarith) hca.le)
      (sub_nonneg.mpr (log_le_log hca (by gcongr)))
  · exact le_rfl

-- At any z outside the target, the tangent dominates the potential even on the target.
private theorem walkPotential_le_tangent (hc : 0 < c) (hca : 0 < c * a - 1) (hz : a ≤ z)
    (ht : 0 ≤ t) :
    walkPotential c a t ≤ walkPotential c a z + c / (c * z - 1) * (t - z) := by
  have hle : c * a - 1 ≤ c * z - 1 := by gcongr
  have hcz := hca.trans_le hle
  rw [walkPotential, walkPotential, ite_eq_left hz]
  split_ifs with hat
  · have hct : 0 < c * t - 1 := hca.trans_le (by gcongr)
    have hlog := log_le_sub_one_of_pos (div_pos hct hcz)
    rw [log_div hct.ne' hcz.ne', show (c * t - 1) / (c * z - 1) - 1 =
      c / (c * z - 1) * (t - z) by field_simp; ring] at hlog
    linarith
  · have hbound : c / (c * z - 1) * z ≤ c * a / (c * a - 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hcz hca]
      linarith
    linarith [log_le_log hca hle, mul_nonneg (div_pos hc hcz).le ht]

/-- **Expected time to fewer than $a$ zeros.** Let $N$ be a positive population size,
$n$ the number of sites, $1\le a\le n$ a real cutoff, $c>1$, and $\beta$ a real selection
strength satisfying $2(N-1)\beta\ge\log(cn)$. From any bit string, the expected number of
weak-mutation trials with unit weights until fewer than $a$ sites are zero is at most

$$\frac{1}{p_{\mathrm{fix}}(1)}\left(\frac{can}{ca-1}+n\log\frac{cn-1}{ca-1}\right),$$

where $p_{\mathrm{fix}}$ is Kimura's fixation probability at $N,\beta$. A start with fewer
than $a$ zeros has hitting time zero.

Source: derived here for the ATLAS page *Logarithmic selection threshold for adaptation
on additive landscapes* (Sufficiency). -/
theorem expectedHittingTime_equalEffects_lt_cutoff (hN : N ≠ 0) (hc : 1 < c)
    (ha : 1 ≤ a) (han : a ≤ n) (hsel : log (c * n) ≤ 2 * (N - 1) * β) (x : Fin n → Bool) :
    expectedHittingTime (weakMutationMatrix N β (additiveLandscape 1))
      {y | (n : ℝ) - additiveLandscape 1 y < a} x ≤
      ENNReal.ofReal ((c * a * n / (c * a - 1) + n * log ((c * n - 1) / (c * a - 1))) /
        pFix N β 1) := by
  have hc' := zero_lt_one.trans hc
  have hn : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one (ha.trans han)
  have hca : 0 < c * a - 1 := by nlinarith
  have hcn : 0 < c * n - 1 := hca.trans_le (by gcongr)
  have hp := pFix_pos hN β 1
  let f := additiveLandscape (n := n) 1
  let P := weakMutationMatrix N β f
  let g := fun y => walkPotential c a (n - f y)
  have hP := weakMutationMatrix_mem_rowStochastic hN β f
  have hnonneg : ∀ y u, 0 ≤ P y u := fun _ _ => nonneg_of_mem_rowStochastic hP
  have hstep (y : Fin n → Bool) (hy : ¬ (n : ℝ) - f y < a) :
      ∑ u, P y u * g u ≤ g y - pFix N β 1 / n := by
    have hz := le_of_not_gt hy
    have hcz : 0 < c * (n - f y) - 1 := hca.trans_le (by gcongr)
    let s := c / (c * (n - f y) - 1)
    have hs : 0 < s := div_pos hc' hcz
    have hd : pFix N β 1 / n ≤ s * drift N β f y := by
      calc
        _ = s * (pFix N β 1 * ((c * (n - f y) - 1) / (c * n))) := by
          dsimp only [s]
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (drift_equalEffects_ge_of_log_le (Nat.cast_pos.mp hn) hN hc hsel y) hs.le
    have hrow : ∑ u, P y u = 1 := (mem_rowStochastic_iff_sum.mp hP).2 y
    calc
      _ ≤ ∑ u, P y u * (g y + s * (f y - f u)) := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hnonneg y u)
        have ht := walkPotential_le_tangent hc' hca hz (sub_nonneg.mpr (equalEffects_le u))
        rwa [sub_sub_sub_cancel_left] at ht
      _ = g y - s * drift N β f y := by
        change _ = g y - s * (∑ u, P y u * f u - f y)
        simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
          mul_left_comm (P y _) s, ← mul_sum, hrow]
        ring
      _ ≤ _ := sub_le_sub_left hd _
  refine (expectedHittingTime_le_of_drift hnonneg (g := g)
    (fun _ => walkPotential_nonneg hc' hca _) (div_pos hp hn) hstep x).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hfx : 0 ≤ f x := by
    dsimp only [f]
    rw [additiveLandscape_one]
    positivity
  have hg : g x ≤ walkPotential c a n := by
    refine (walkPotential_le_tangent hc' hca han (sub_nonneg.mpr (equalEffects_le x))).trans ?_
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (div_pos hc' hcn).le
      (by change (n : ℝ) - f x - n ≤ 0; linarith))
  refine (div_le_div_of_nonneg_right hg (div_pos hp hn).le).trans_eq ?_
  rw [walkPotential, ite_eq_left han, log_div hcn.ne' hca.ne']
  field_simp

/-- **Expected time to the peak for unit weights.** Let $n,N$ be positive integers, $c>1$
and $\beta$ a real selection strength with $2(N-1)\beta\ge\log(cn)$. From any initial bit
string of length $n$, the expected number of weak-mutation trials to reach the all-ones
string with unit weights is at most

$$\frac{1}{p_{\mathrm{fix}}(1)}\left(\frac{cn}{c-1}+n\log\frac{cn-1}{c-1}\right),$$

where $p_{\mathrm{fix}}$ is Kimura's fixation probability at population size $N$ and
selection strength $\beta$.

Source: derived here for the ATLAS page *Logarithmic selection threshold for adaptation
on additive landscapes* (Sufficiency). -/
theorem expectedHittingTime_equalEffects_le (hn : 0 < n) (hN : N ≠ 0) (hc : 1 < c)
    (hsel : log (c * n) ≤ 2 * (N - 1) * β) (x : Fin n → Bool) :
    expectedHittingTime (weakMutationMatrix N β (additiveLandscape 1)) {y | ∀ i, y i = true} x ≤
      ENNReal.ofReal ((c * n / (c - 1) + n * log ((c * n - 1) / (c - 1))) / pFix N β 1) := by
  have htarget : {y : Fin n → Bool | (n : ℝ) - additiveLandscape 1 y < 1} =
      {y | ∀ i, y i = true} := by
    ext y
    simp only [Set.mem_ofPred_eq, additiveLandscape_one, sub_lt_iff_lt_add]
    have hcard := card_filter_eq_iff (s := (univ : Finset (Fin n))) (p := fun i => y i = true)
    have hle := card_filter_le univ (fun i => y i = true)
    simp only [card_univ, Fintype.card_fin, mem_univ, forall_const] at hcard hle
    rw [← hcard]
    norm_cast
    omega
  have h := expectedHittingTime_equalEffects_lt_cutoff hN hc (a := 1) le_rfl
    (by exact_mod_cast hn) hsel x
  simpa only [htarget, mul_one] using h

end Domains.Biology.PopulationGenetics.AdaptiveWalkDrift
