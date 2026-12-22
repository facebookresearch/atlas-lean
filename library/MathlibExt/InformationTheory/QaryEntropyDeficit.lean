/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.HammingBallVolume
import MathlibExt.InformationTheory.Pinsker

/-!
# Quadratic deficit of normalized q-ary entropy

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Proposition 3.3.7, p. 66, gives a quadratic deficit for
sufficiently small positive displacements to the left of the entropy maximum. The bound on the
whole probability interval with coefficient $2/\ln q$ is proved here using binary Pinsker.
-/

namespace InformationTheory

open Real Set

private lemma weighted_log_ratio (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    x * log (x / y) = x * log x - x * log y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hy, mul_sub]

/-- **Quadratic bound on normalized entropy.** For an integer $q ≥ 2$ and $0 ≤ p ≤ 1$,
$H_q(p) ≤ 1 - (2/\log q)(p-(1-1/q))^2$, where $H_q$ uses base-$q$ logarithms.
This gives an explicit coefficient on the whole probability interval.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3.2, Proposition 3.3.7 and (3.31), p. 66. For sufficiently small
$ε>0$ at $p=1-1/q-ε$, the proof gives deficit at least $q^2 ε^2/(4(q-1)\ln q)$. The bound
here uses $2/\ln q$ for every $p∈[0,1]$, with entropy normalized in base $q$. -/
public theorem normalized_qaryEntropy_le_one_sub_quadratic {q : ℕ} (hq : 2 ≤ q) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) :
    qaryEntropy q p / log q ≤ 1 - (2 / log q) * (p - (1 - 1 / (q : ℝ))) ^ 2 := by
  have hq₁ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq₀ : 0 < (q : ℝ) := zero_lt_one.trans hq₁
  let z := 1 - 1 / (q : ℝ)
  have hz₀ : 0 < z := sub_pos.mpr ((div_lt_one hq₀).mpr hq₁)
  have hz₁ : z < 1 := sub_lt_self _ (one_div_pos.mpr hq₀)
  have hlogz : log z = log ((q : ℝ) - 1) - log q := by
    rw [show z = ((q : ℝ) - 1) / q by dsimp [z]; field_simp, log_div (sub_pos.mpr hq₁).ne' hq₀.ne']
  have hlogc : log (1 - z) = -log q := by simp [z, one_div]
  have h := MathlibExt.InformationTheory.Pinsker.binary_pinsker_of_mem_Icc hp.1 hp.2 hz₀ hz₁
  rw [weighted_log_ratio p hz₀.ne', weighted_log_ratio (1 - p) (sub_pos.mpr hz₁).ne',
    hlogz, hlogc] at h
  change qaryEntropy q p / log q ≤ 1 - (2 / log q) * (p - z) ^ 2
  rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq, div_le_iff₀ (log_pos hq₁)]
  have hc : 2 / log q * log q = 2 := div_mul_cancel₀ _ (log_pos hq₁).ne'
  linarith only [h, congrArg (fun c : ℝ ↦ c * (p - z) ^ 2) hc]

/-- **Quadratic deficit near the maximum of q-ary entropy.** For each integer $q ≥ 2$
there exist $c>0$ and $δ>0$ such that every $0<ε<δ$ satisfies
$H_q(1-1/q-ε) ≤ 1-cε^2$, with entropy measured in base $q$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §3.3, Proposition 3.3.7, p. 66. -/
public theorem exists_normalized_qaryEntropy_quadratic_deficit {q : ℕ} (hq : 2 ≤ q) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) δ,
      qaryEntropy q (1 - 1 / (q : ℝ) - ε) / log q ≤ 1 - c * ε ^ 2 := by
  have hq₁ : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  let z := 1 - 1 / (q : ℝ)
  have hz : 0 < z := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hq₁)).mpr hq₁)
  refine ⟨2 / log q, div_pos two_pos (log_pos hq₁), z, hz, fun ε hε ↦ ?_⟩
  have hz₁ : z ≤ 1 := sub_le_self _ (by positivity)
  have h := normalized_qaryEntropy_le_one_sub_quadratic hq
    (show z - ε ∈ Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr hε.2.le, (sub_le_self _ hε.1.le).trans hz₁⟩)
  change qaryEntropy q (z - ε) / log q ≤ 1 - (2 / log q) * ε ^ 2
  simpa only [show z - ε - (1 - 1 / (q : ℝ)) = -ε by dsimp [z]; ring, neg_sq] using h

end InformationTheory
