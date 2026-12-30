/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.CoefficientCount
public import Domains.Biology.Phylogenetics.FewReticulation.ThreeCoreCensus

/-!
# Vertex-labelled normal networks with one, two or three reticulations

For each real `z` with `2 * z ^ 2 < 1`, the exponential generating functions of
vertex-labelled normal networks with one, two or three reticulations converge to the
closed forms of Fuchs, Gittenberger and Mansouri, Eq. (5) and Theorem 2.

## References

* [M. Fuchs, B. Gittenberger and M. Mansouri, *Counting phylogenetic networks with few
  reticulation vertices: exact enumeration and corrections* (Eq. (5), Theorem 2,
  §§3 and 5)][fuchs2021fewreticulations]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalCombination

open PowerSeries NormalForestCensus NormalFamilySeries NormalSeries NormalKernel NormalHistogram
open NormalLabelledCensus NormalCensus NormalReduction

private theorem unnormalized (k a : ℕ) (ws : List ℕ) :
    (∑ b ∈ Finset.range ws.length, C (ws[b]?.getD 0 : ℝ) * core k (a+b)) =
      C ((k.factorial : ℝ) * 2^k) * total k a ws := by
  have nz : (k.factorial : ℝ) * 2^k ≠ 0 := by positivity
  induction ws generalizing a with
  | nil => simp [total]
  | cons m ws ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.add_zero,total]
    have same : (fun b : ℕ => C (ws[b]?.getD 0 : ℝ) * core k (a+(b+1))) =
        (fun b : ℕ => C (ws[b]?.getD 0 : ℝ) * core k (a+1+b)) := by
      funext b; rw [show a+(b+1) = a+1+b by omega]
    rw [same]
    rw [ih, mul_add, ← mul_assoc, ← map_mul]
    have cancel : (k.factorial : ℝ) * 2^k * (m / ((k.factorial : ℝ)*2^k)) = m := by field_simp
    rw [cancel,add_comm]

private theorem halve (m b : ℕ) :
    ((m * 2^b : ℕ) : PowerSeries ℝ) * C (1/2 : ℝ)^b = C (m : ℝ) := by
  have cast : ((m * 2^b : ℕ) : PowerSeries ℝ) = C ((m * 2^b : ℕ) : ℝ) := (map_natCast C _).symm
  rw [cast, ← map_pow, ← map_mul]
  congr 1
  push_cast
  rw [mul_assoc, ←mul_pow]
  norm_num

/-- Exact coefficient identity once the normalized histogram is known at every split count. -/
theorem decorations_of_census {k : ℕ} (hk : 0 < k) (ws : List ℕ)
    (hist : ∀ b, count k b = (0 :: ws)[b]?.getD 0 * 2 ^ b) : Decorations k ws := by
  classical
  let w := 0 :: ws
  have covered (f : Forest k) (hf : f ∈ allCores k) : forks f ∈ Finset.range w.length := by
    apply Finset.mem_range.mpr
    by_contra! outside
    have zero := hist (forks f)
    have absent : (0 :: ws)[forks f]? = none := List.getElem?_eq_none outside
    rw [absent] at zero
    simp only [Option.getD_none,zero_mul] at zero
    rw [count_filter,Finset.card_eq_zero] at zero
    exact Finset.notMem_empty f (zero ▸ Finset.mem_filter.mpr ⟨hf,rfl⟩)
  have seriesEq : ∑ f ∈ allCores k, series (ensemble f) =
      C ((k.factorial : ℝ) * 2^k) * total k 1 ws := by
    calc ∑ f ∈ allCores k, series (ensemble f) =
          ∑ f ∈ allCores k, C (1/2 : ℝ)^(forks f) * core k (forks f) :=
            Finset.sum_congr rfl fun f hf => series_ensemble hk (mem_allCores.mp hf)
      _ = ∑ b ∈ Finset.range w.length, ∑ _ ∈ (allCores k).filter (fun f => forks f = b),
            C (1/2 : ℝ)^b * core k b :=
          (Finset.sum_fiberwise_of_maps_to' covered (fun b => C (1/2 : ℝ)^b * core k b)).symm
      _ = ∑ b ∈ Finset.range w.length, C (w[b]?.getD 0 : ℝ) * core k (0+b) := by
        apply Finset.sum_congr rfl
        intro b _
        have fibre : ((allCores k).filter (fun f => forks f = b)).card = count k b :=
          (count_filter k b).symm
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, fibre, hist, halve, Nat.zero_add]
      _ = _ := by
        simpa only [w, total, Nat.cast_zero, zero_div, map_zero, zero_mul, zero_add] using
          unnormalized k 0 w
  apply (decorations_iff_payload hk).mpr
  intro n
  rw [coefficient_formula,seriesEq,coeff_C_mul]
  ring

/-- The one-reticulation decoration identity. -/
theorem one : Decorations 1 [1] :=
  decorations_of_census (by decide) _ fun b => by
    simpa only [NormalCoreTable.table_one] using count_one b

/-- The two-reticulation decoration identity. -/
theorem two : Decorations 2 [16, 42, 15] :=
  decorations_of_census (by decide) _ fun b => by
    simpa only [NormalCoreTable.table_two] using count_two b

/-- Each ordered three-reticulation core occurs in its split-count fibre with precisely
one binary orientation choice at every essential fork. -/
theorem count_three (b : ℕ) : count 3 b = (NormalCoreTable.table 3)[b]?.getD 0 * 2 ^ b := by
  apply table_of_certificate
  · rw [cores_three_card]; decide
  · rw [NormalCoreTable.table_three]; simp [planeDigits]
  · rw [cores_three_digits, NormalCoreTable.table_three]; rfl

/-- The three-reticulation decoration identity, using the independently counted core fibres. -/
theorem three : Decorations 3 [768, 5016, 8682, 5049, 945] :=
  decorations_of_census (by decide) _ fun b => by
    simpa only [NormalCoreTable.table_three] using count_three b

end Domains.Biology.Phylogenetics.FewReticulation.NormalCombination

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Domains.Biology.Phylogenetics.FewReticulation

/-- **Generating functions of normal networks with one, two or three reticulations** (Fuchs,
Gittenberger and Mansouri, Eq. (5) with Theorem 2). For $k = 1, 2, 3$ and every real $z$ with
$2z^2 < 1$, the exponential generating function $N_k(z) = \sum_n N_{k,n} z^n/n!$ of the
vertex-labelled normal networks with $k$ reticulation vertices has the same shape as for
tree-child networks, with $\tilde a_1^{[N]}(z) = 2 - 3z$ and $\tilde b_1^{[N]}(z) = 2 - z$;
$\tilde a_2^{[N]}(z) = 11z^4 - 66z^3 + 50z^2 - 8z$ and
$\tilde b_2^{[N]}(z) = -28z^3 + 42z^2 - 8z$;
$\tilde a_3^{[N]}(z) = 877z^6 - 3065z^5 + 2392z^4 - 628z^3 + 64z^2$ and
$\tilde b_3^{[N]}(z) = 110z^6 - 1455z^5 + 1860z^4 - 564z^3 + 64z^2$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (5) and Theorem 2, whose polynomials for $k = 2, 3$ correct those of the earlier
asymptotic study. -/
theorem hasSum_normalGeneratingFunction (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * ((2 - 3 * z ^ 2) - (2 - z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledNormalCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((11 * (z ^ 2) ^ 4 - 66 * (z ^ 2) ^ 3 + 50 * (z ^ 2) ^ 2 - 8 * z ^ 2) -
          (-28 * (z ^ 2) ^ 3 + 42 * (z ^ 2) ^ 2 - 8 * z ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledNormalCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((877 * (z ^ 2) ^ 6 - 3065 * (z ^ 2) ^ 5 + 2392 * (z ^ 2) ^ 4 - 628 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) -
          (110 * (z ^ 2) ^ 6 - 1455 * (z ^ 2) ^ 5 + 1860 * (z ^ 2) ^ 4 - 564 * (z ^ 2) ^ 3 +
            64 * (z ^ 2) ^ 2) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2)) := by
  exact ⟨NormalReduction.transfer NormalCombination.one (NormalKernel.one z hz),
    NormalReduction.transfer NormalCombination.two (NormalKernel.two z hz),
    NormalReduction.transfer NormalCombination.three (NormalKernel.three z hz)⟩

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
