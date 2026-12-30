/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.TwistCharacters
public import MathlibExt.NumberTheory.StarkHeegner.HarmonicZero
public import MathlibExt.NumberTheory.StarkHeegner.HorizontalAxis

/-!
# The principal Epstein sum in complete horizontal blocks

The order of summation matters at exponent one. The horizontal axis is taken with half weight;
then entire rows at positive heights are added in blocks of one character period.
-/

namespace MetaMathlibExt.StarkHeegner

open Filter Real
open scoped Topology

/-- **Principal twisted Epstein block.** For $Q(x,y)=x^2+xy+cy^2$ and conductor $k$, take the
sum over $x\ge1$ on the horizontal axis and add the complete rows of $(Q(x,y)/k)/Q(x,y)$
for $1\le y\le kN$. Individual rows are evaluated before taking any limit in $N$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§3, (17.11))][openmaths2026classnumbersi]. -/
@[expose] public noncomputable def principalEpsteinBlock (c k N : ℕ) : ℝ :=
  (∑' x : ℕ, (jacobiSym ((x : ℤ) ^ 2) k : ℝ) / (x : ℝ) ^ 2) +
    ∑ i ∈ Finset.range (k * N), twistedRow c k (i + 1)

/-- **Limit and error of complete Epstein blocks.** Let $m=7$ or $11$, $k=3m$,
$s=\sqrt{4c-1}>0$ and $r=e^{-\pi s/k}$. If $3,m$ do not divide $4c-1$, the principal twisted
Epstein blocks converge. Their limit differs from $(\pi^2/6)\prod_{p\mid k}(1-p^{-2})$ by at
most $4\pi r/(s(1-r)^2)$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§6, (17.29)–(17.31))][openmaths2026classnumbersi]. -/
public theorem principal_epstein_block_bound {m c : ℕ} (hm : m = 7 ∨ m = 11)
    (h3 : 4 * c % 3 ≠ 1) (hm' : 4 * c % m ≠ 1) {s : ℝ} (hs : 0 < s) (hd : s ^ 2 = 4 * c - 1) :
    let k := 3 * m
    let r := exp (-π * s / k)
    ∃ F : ℝ, Tendsto (principalEpsteinBlock c k) atTop (𝓝 F) ∧
      |F - (∏ p ∈ k.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) * (π ^ 2 / 6)| ≤
        (4 * π / s) * r / (1 - r) ^ 2 := by
  intro k r
  have hmp : 0 < m := by rcases hm with rfl | rfl <;> decide
  have hk : 0 < k := Nat.mul_pos (by decide) hmp
  have hk0 : NeZero k := ⟨hk.ne'⟩
  let err := fun i : ℕ ↦ twistedRow c k (i + 1) -
    2 * π * rowCharacterSum c k (i + 1) / ((k : ℝ) * s * (i + 1))
  obtain ⟨he, hb⟩ : Summable err ∧ |∑' i, err i| ≤ (4 * π / s) * r / (1 - r) ^ 2 :=
    epstein_nonconstant_bound c k hs hd
  let C := 2 * π / (k * s)
  have hsum (i : ℕ) : (rowCharacterSum c k (i + 1) : ℝ) =
      (1 : ℝ) - (if 3 ∣ i + 1 then 3 else 0) - (if m ∣ i + 1 then (m : ℝ) else 0) +
        (if k ∣ i + 1 then (3 * m : ℝ) else 0) := by
    rw [row_character_sum_two_primes hm h3 hm']
    push_cast
    rfl
  have hzero : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (k * N),
      2 * π * rowCharacterSum c k (i + 1) / ((k : ℝ) * s * (i + 1))) atTop (𝓝 0) := by
    have hz := (harmonic_zero_mode 3 m (by decide) hmp).const_mul C
    rw [mul_zero] at hz
    apply hz.congr
    intro N
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsum]
    dsimp only [C, k]
    simp only [div_eq_mul_inv, mul_inv_rev]
    push_cast
    ring
  have hkn : Tendsto (fun N : ℕ ↦ k * N) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
  have hlim := (he.hasSum.tendsto_sum_nat.comp hkn).add hzero
  rw [add_zero] at hlim
  have hrows : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (k * N), twistedRow c k (i + 1))
      atTop (𝓝 (∑' i, err i)) := by
    apply hlim.congr
    intro N
    change (∑ i ∈ Finset.range (k * N), err i) + _ = _
    rw [← Finset.sum_add_distrib]
    simp [err]
  let A := (∏ p ∈ k.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) * (π ^ 2 / 6)
  refine ⟨A + ∑' i, err i, ?_, ?_⟩
  · apply (hrows.const_add A).congr
    intro N
    unfold principalEpsteinBlock
    rw [epstein_horizontal_axis]
  · simpa only [A, add_sub_cancel_left] using hb

end MetaMathlibExt.StarkHeegner
