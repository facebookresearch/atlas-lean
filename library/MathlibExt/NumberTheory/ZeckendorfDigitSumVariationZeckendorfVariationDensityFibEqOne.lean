/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

/-!
# Fibonacci shifts of the Zeckendorf digit sum

`zeckendorf_variation_density_fib_eq_one` transfers the variation densities for addition
of one to addition of any Fibonacci number of index at least two.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Nat (fib zeckendorf)
open Filter
open scoped Topology

private def delta (l n : ℕ) : ℤ :=
  (zeckendorf (n + fib l)).length - ((zeckendorf n).length : ℤ)

private def hit (d x : ℤ) : ℤ := if x = d then 1 else 0

private def tally (l N : ℕ) (d : ℤ) : ℤ :=
  ∑ n ∈ Finset.range N, hit d (delta l n)

private def inside (l k : ℕ) (d : ℤ) : ℤ :=
  tally l (fib k - fib l) d

private def mainTerm (k : ℕ) (d : ℤ) : ℤ :=
  fib k * hit d 1 + ((fib (k + 1) : ℤ) - fib k) * hit d 0

private lemma fibStep (k : ℕ) : fib (k + 2) = fib (k + 1) + fib k :=
  Nat.fib_add_two.trans (Nat.add_comm _ _)

private lemma fibThree (k : ℕ) : fib (k + 3) = fib (k + 2) + fib (k + 1) :=
  fibStep (k + 1)

private lemma len {k v : ℕ} (hv : v < fib k) :
    (zeckendorf (fib (k + 1) + v)).length = (zeckendorf v).length + 1 := by
  have hp : 0 < fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hg : Nat.greatestFib (fib (k + 1) + v) = k + 1 := by
    apply le_antisymm _ (Nat.le_greatestFib.mpr (by omega))
    apply Nat.lt_add_one_iff.mp
    apply Nat.greatestFib_lt.mpr
    rw [fibStep]
    omega
  rw [Nat.zeckendorf_of_pos (by omega), hg, Nat.add_sub_cancel_left, List.length_cons]

private lemma sumHit (N : ℕ) (f : ℕ → ℤ) (d x : ℤ) (h : ∀ n < N, f n = x) :
    (∑ n ∈ Finset.range N, hit d (f n)) = N * hit d x := by
  rw [Finset.sum_congr rfl (g := fun _ => hit d x)
    (fun n hn => congrArg (hit d) (h n (Finset.mem_range.mp hn)))]
  simp

private lemma low (k n : ℕ) (hn : n < fib k) : delta (k + 1) n = 1 := by
  rw [delta, Nat.add_comm, len hn]
  omega

private lemma middle (k n : ℕ) (hn : n < fib k) :
    delta (k + 2) (fib (k + 1) + n) = 0 := by
  have h := Nat.fib_mono (show k ≤ k + 2 by omega)
  rw [delta, show fib (k + 1) + n + fib (k + 2) = fib (k + 3) + n by
    have := fibThree k
    omega, len (k := k + 2) (by omega), len hn]
  omega

private lemma upper (k n : ℕ) (hn : n < fib (k + 1)) :
    delta (k + 2) (fib (k + 2) + n) = delta k n := by
  have := fibStep k
  have := fibThree k
  rw [delta, delta, show fib (k + 2) + n + fib (k + 2) = fib (k + 3) + (n + fib k)
    by omega, len (k := k + 2) (by omega), len hn]
  omega

private lemma initial (l : ℕ) (d : ℤ) :
    tally l (fib (l + 1)) d = mainTerm l d := by
  induction l using Nat.twoStepInduction with
  | zero => simp [tally, mainTerm, delta]
  | one =>
    have h : delta 1 0 = 1 := by
      change delta 2 0 = 1
      exact low 1 0 (by simp)
    simp [tally, mainTerm, h]
  | more k ih _ =>
    change tally (k + 2) (fib (k + 3)) d = _
    have hh : (∑ n ∈ Finset.range (fib (k + 1)),
        hit d (delta (k + 2) (fib (k + 2) + n))) = tally k (fib (k + 1)) d :=
      Finset.sum_congr rfl fun n hn => congrArg (hit d) (upper k n (Finset.mem_range.mp hn))
    rw [tally, fibThree k, Finset.sum_range_add, hh, ih]
    have hs : (∑ n ∈ Finset.range (fib (k + 2)), hit d (delta (k + 2) n)) =
        fib (k + 1) * hit d 1 + (fib k : ℤ) * hit d 0 := by
      rw [fibStep k, Finset.sum_range_add, sumHit _ _ _ 1 (low (k + 1)),
        sumHit _ _ _ 0 (middle k)]
    rw [hs]
    change _ = mainTerm (k + 2) d
    unfold mainTerm
    rw [show k + 2 + 1 = k + 3 from rfl, fibThree, fibStep k]
    push_cast
    ring

private lemma second (l : ℕ) (d : ℤ) :
    tally l (fib (l + 2)) d = mainTerm l d + fib l * hit d 0 := by
  rw [← initial, tally, fibStep, Finset.sum_range_add, sumHit (fib l) _ _ 0]
  · rfl
  intro n hn
  have h := Nat.fib_mono (show l ≤ l + 1 by omega)
  rw [delta, show fib (l + 1) + n + fib l = fib (l + 2) + n by rw [fibStep]; omega,
    len (k := l + 1) (by omega), len hn]
  omega

private lemma splitDelta {l k n : ℕ} (hl : l ≤ k) (hn : n < fib (k + 1)) :
    delta l (fib (k + 2) + n) =
      if n < fib (k + 1) - fib l then delta l n else delta l n - 1 := by
  have hr := Nat.fib_mono hl
  have h2 := fibStep k
  have h3 := fibThree k
  split
  · rw [delta, Nat.add_assoc, len (k := k + 1) (by omega), len hn, delta]
    omega
  · let w := n + fib l - fib (k + 1)
    have hw : w < fib k := by dsimp [w]; omega
    have he : n + fib l = fib (k + 1) + w := by dsimp [w]; omega
    rw [delta, delta, show fib (k + 2) + n + fib l = fib (k + 3) + w by omega,
      len (k := k + 2) (by omega), len hn, he, len hw]
    omega

private lemma tallyPrefix {l k N : ℕ} (hl : l ≤ k) (hN : N ≤ fib (k + 1) - fib l) (d : ℤ) :
    tally l (fib (k + 2) + N) d = tally l (fib (k + 2)) d + tally l N d := by
  unfold tally
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have := Finset.mem_range.mp hn
  rw [splitDelta hl (by omega), ite_eq_left (by omega)]

private lemma insideStep {l k : ℕ} (hl : l ≤ k) (d : ℤ) :
    inside l (k + 3) d = tally l (fib (k + 2)) d + inside l (k + 1) d := by
  have := Nat.fib_mono (show l ≤ k + 1 by omega)
  unfold inside
  rw [fibThree k, Nat.add_sub_assoc this, tallyPrefix hl le_rfl]

-- In the last F_l positions the leading carry decreases the variation by one.
private lemma boundary {l k : ℕ} (hl : l ≤ k) (d : ℤ) :
    tally l (fib (k + 3)) d = inside l (k + 3) d +
      tally l (fib (k + 1)) (d + 1) - inside l (k + 1) (d + 1) := by
  have hr := Nat.fib_mono (show l ≤ k + 1 by omega)
  have h := fibThree k
  have tail (m : ℕ) (hm : fib l ≤ fib m) (e : ℤ) :
      tally l (fib m) e = inside l m e +
        ∑ n ∈ Finset.range (fib l), hit e (delta l (fib m - fib l + n)) := by
    unfold inside tally
    exact (congrArg (fun N => ∑ n ∈ Finset.range N, hit e (delta l n))
      (Nat.sub_add_cancel hm).symm).trans (Finset.sum_range_add _ _ _)
  rw [tail (k + 3) (by omega), tail (k + 1) hr, add_sub_assoc, add_sub_cancel_left]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  have := Finset.mem_range.mp hn
  rw [show fib (k + 3) - fib l + n = fib (k + 2) + (fib (k + 1) - fib l + n) by omega,
    splitDelta hl (by omega), ite_eq_right (by omega)]
  unfold hit
  split_ifs <;> omega

private lemma termStep (k : ℕ) (d : ℤ) :
    mainTerm (k + 2) d = mainTerm (k + 1) d + mainTerm k d := by
  unfold mainTerm
  rw [fibThree k, fibStep k]
  push_cast
  ring

private lemma insideAdd {l k : ℕ} (hk : l ≤ k) (d : ℤ) :
    inside l (k + 2) d = tally l (fib (k + 1)) d + inside l k d := by
  rcases hk.eq_or_lt with rfl | h
  · simp [inside, fibStep l, tally]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact insideStep (show l ≤ j by omega) d

private lemma insideShift {l k : ℕ} (hl : 2 ≤ l) (hk : l ≤ k) (d : ℤ) :
    inside l (k + 2) d = mainTerm k d + inside l k (d + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.add_zero, inside, fibStep l, Nat.add_sub_cancel, Nat.sub_self, initial]
    simp [tally]
  | one =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_comm 2 j]
    have hi (e : ℤ) : inside (j + 2) (j + 3) e = fib (j + 1) * hit e 1 := by
      rw [inside, fibThree, Nat.add_sub_cancel_left, tally, sumHit _ _ _ 1 (low (j + 1))]
    rw [insideStep le_rfl, second, hi, hi]
    unfold mainTerm
    rw [fibStep (j + 2), fibThree j]
    push_cast
    have he : hit (d + 1) 1 = hit d 0 := by unfold hit; split_ifs <;> omega
    rw [he]
    ring
  | more n ih ih' =>
    let m := l + n
    have hm : l ≤ m := Nat.le_add_right _ _
    change inside l (m + 2 + 2) d = mainTerm (m + 2) d + inside l (m + 2) (d + 1)
    rw [insideStep (show l ≤ m + 1 by omega), boundary hm, termStep,
      insideAdd hm (d + 1)]
    change inside l (m + 2) d = mainTerm m d + inside l m (d + 1) at ih
    change inside l (m + 3) d = mainTerm (m + 1) d + inside l (m + 1) (d + 1) at ih'
    rw [ih, ih']
    ring

private lemma tallyShift {l k : ℕ} (hl : 2 ≤ l) (hk : l < k) (d : ℤ) :
    tally l (fib (k + 2)) d = mainTerm k d + tally l (fib k) (d + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [boundary (show l ≤ j by omega), insideShift hl hk.le]
  ring

private lemma above (l : ℕ) (hl : 2 ≤ l) (k : ℕ) (hk : l < k) (d : ℤ) (hd : 1 < d) :
    tally l (fib k) d = 0 := by
  have hz (m : ℕ) : mainTerm m d = 0 := by
    simp [mainTerm, hit, show (1 : ℤ) ≠ d by omega, show (0 : ℤ) ≠ d by omega]
  by_cases h : k = l + 1
  · rw [h, initial, hz]
  by_cases h' : k = l + 2
  · rw [h', second, hz]
    simp [hit, show (0 : ℤ) ≠ d by omega]
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [hm, tallyShift hl (by omega), hz, above l hl m (by omega) (d + 1) (by omega), zero_add]
termination_by k

private lemma agree (l : ℕ) (hl : 2 ≤ l) (d : ℤ) :
    ∃ K : ℕ, ∀ k ≥ K, tally l (fib k) d = tally 2 (fib k) d := by
  by_cases h : 1 < d
  · exact ⟨l + 1, fun k hk => by rw [above l hl k (by omega) d h,
      above 2 le_rfl k (by omega) d h]⟩
  obtain ⟨K, hK⟩ := agree l hl (d + 1)
  refine ⟨K + l + 3, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [tallyShift hl (by omega), tallyShift (l := 2) le_rfl (by omega), hK m (by omega)]
termination_by (2 - d).toNat
decreasing_by omega

private lemma growth (l : ℕ) (d : ℤ) {a b : ℕ} (h : a ≤ b) :
    tally l a d ≤ tally l b d ∧ tally l b d ≤ tally l a d + (b - (a : ℤ)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold tally
  rw [Finset.sum_range_add, Nat.cast_add, add_sub_cancel_left]
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by unfold hit; split <;> omega)
  · apply add_le_add_right
    calc
      _ ≤ ∑ _n ∈ Finset.range c, (1 : ℤ) :=
        Finset.sum_le_sum fun _ _ => by unfold hit; split <;> omega
      _ = _ := by simp

-- Strip the largest Fibonacci summand unless the cutoff is already within F_l
-- of the next Fibonacci number. In that case compare directly with that endpoint.
private lemma bounded (l : ℕ) (hl : 2 ≤ l) (d : ℤ) :
    ∃ B : ℕ, ∀ N : ℕ, |tally l N d - tally 2 N d| ≤ (B : ℤ) := by
  obtain ⟨K, hK⟩ := agree l hl d
  refine ⟨fib (K + l + 2), fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rw [abs_le]
    by_cases small : N < fib (K + l + 2)
    · have h₁ := growth l d (Nat.zero_le N)
      have h₂ := growth 2 d (Nat.zero_le N)
      have hz (i : ℕ) : tally i 0 d = 0 := by simp [tally]
      rw [hz] at h₁ h₂
      omega
    have hg := Nat.le_greatestFib.mpr (le_of_not_gt small)
    have ha := Nat.fib_greatestFib_le N
    have hb := Nat.lt_fib_greatestFib_add_one N
    obtain ⟨k, hk⟩ : ∃ k, Nat.greatestFib N = k + 2 := ⟨Nat.greatestFib N - 2, by omega⟩
    rw [hk] at hg ha hb
    change N < fib (k + 3) at hb
    have hf := fibThree k
    by_cases edge : fib (k + 3) ≤ N + fib l
    · have h₁ := growth l d hb.le
      have h₂ := growth 2 d hb.le
      have := hK (k + 3) (by omega)
      have := Nat.fib_mono (show l ≤ K + l + 2 by omega)
      omega
    have hp : 0 < fib (k + 2) := Nat.fib_pos.mpr (by omega)
    have hr := Nat.fib_mono hl
    have hi := abs_le.mp (ih (N - fib (k + 2)) (by omega))
    rw [← Nat.add_sub_of_le ha, tallyPrefix (show l ≤ k by omega) (by omega),
      tallyPrefix (show 2 ≤ k by omega) (by omega), hK (k + 2) (by omega)]
    omega

private lemma density (l : ℕ) (d : ℤ) (a : ℝ) :
    Set.HasDensity {n : ℕ | delta l n = d} a ↔
      Tendsto (fun N : ℕ => (tally l N d : ℝ) / N) atTop (𝓝 a) := by
  have hc (N : ℕ) : (({n : ℕ | delta l n = d} ∩ Set.Iio N).ncard : ℝ) =
      (tally l N d : ℝ) := by
    have he : {n : ℕ | delta l n = d} ∩ Set.Iio N =
        ↑((Finset.range N).filter fun n => delta l n = d) := by
      ext n
      simp [and_comm]
    rw [he, Set.ncard_coe_finset, tally]
    simp only [hit, Finset.sum_boole, Int.cast_natCast]
  rw [Set.hasDensity_nat_iff]
  simp only [hc]

end Helpers

/-- **Fibonacci shifts have the same Zeckendorf variation densities as shift one.** For
$n \in \mathbb{N}$ let $s(n)$ be the number of terms in the Zeckendorf representation of $n$, and
let $F_\ell$ be the $\ell$-th Fibonacci number ($F_1 = F_2 = 1$). Let $\ell \ge 2$ and let
$\mu : \mathbb{Z} \to \mathbb{R}$ be such that for every $d \in \mathbb{Z}$ the set
$\{n \in \mathbb{N} : s(n + 1) - s(n) = d\}$ has natural density $\mu(d)$. Then for every
$d \in \mathbb{Z}$ the set $\{n \in \mathbb{N} : s(n + F_\ell) - s(n) = d\}$ also has natural
density $\mu(d)$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Theorem 3 (`jis-2024-24.3.2-thm-3`, for `ℓ ≥ 3`) and its restatement in
Section 6 (`jis-2024-24.3.2-thm-unnumbered-1`, for `ℓ ≥ 2`). -/
public theorem zeckendorf_variation_density_fib_eq_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (μ : ℤ → ℝ)
    (hμ : ∀ d : ℤ, Set.HasDensity
        {n : ℕ | ((Nat.zeckendorf (n + 1)).length : ℤ) - (Nat.zeckendorf n).length = d}
        (μ d))
    (d : ℤ) :
    Set.HasDensity
        {n : ℕ | ((Nat.zeckendorf (n + Nat.fib ℓ)).length : ℤ) - (Nat.zeckendorf n).length = d}
        (μ d)
    := by
  apply (density ℓ d (μ d)).mpr
  have h := (density 2 d (μ d)).mp (hμ d)
  obtain ⟨B, hB⟩ := bounded ℓ hℓ d
  have hz : Filter.Tendsto (fun N : ℕ => (B : ℝ) / N) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo := h.sub hz
  have hhi := h.add hz
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
  · intro N
    dsimp only
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hb := (abs_le.mp (hB N)).1
    exact_mod_cast (show tally 2 N d - (B : ℤ) ≤ tally ℓ N d by omega)
  · intro N
    dsimp only
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    have hb := (abs_le.mp (hB N)).2
    exact_mod_cast (show tally ℓ N d ≤ tally 2 N d + (B : ℤ) by omega)

end

end MetaMathlibExt
