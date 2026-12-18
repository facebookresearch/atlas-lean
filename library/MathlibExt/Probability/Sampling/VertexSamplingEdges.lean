/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.VertexSampling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance of the edge-total estimator

A finite simple undirected graph on `U` is represented by its edge family
`E ⊆ U.powersetCard 2`, so an edge is an unordered pair of distinct vertices.
In the square of the observed edge count, *ordered* pairs of edges have endpoint
union of size 2, 3, or 4. Mixing the fixed-size layers, with the **square** of
their expansion factor, gives three different coefficients. In particular even
vertex-disjoint edges share the estimator's random denominator.

Reference: Tran, Choi and Zhang, Nature Communications 4, 2241 (2013),
https://doi.org/10.1038/ncomms3241. The exact variance is the decomposition in the proof of
Theorem 2 of its Supplementary Methods, just before (S11). The mean-square bounds are a
non-asymptotic counterpart of the variance expansion displayed before the paper's Theorem 2,
not that theorem, which concerns random-graph models.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace MathlibExt.Probability.Sampling.VertexSampling

variable {α : Type*} [DecidableEq α]

/-- Indicator weight of an undirected edge family. -/
noncomputable def edgeWeight (E : Finset (Finset α)) (D : Finset α) : ℝ := if D ∈ E then 1 else 0

/-- Number of ordered pairs of edges spanning three vertices. For a simple graph,
this counts both orientations of each path of length two, including paths in triangles. -/
def orderedWedges (E : Finset (Finset α)) : ℕ :=
  ∑ e ∈ E, (E.filter fun f => (e ∪ f).card = 3).card

/-- Second-moment coefficient for an ordered pair of edges whose endpoints span `d` vertices.
Each sample containing those endpoints receives its own layer's squared scale and its
individual Bernoulli mass. The coefficient is zero if `d > n`. -/
noncomputable def edgeKernel (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  ∑ r ∈ range (n + 1), p ^ r * (1 - p) ^ (n - r) * scale n 2 r ^ 2 * extensions n r d

private theorem count_edges {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2)
    (S : Finset α) : count 2 (edgeWeight E) S = ∑ e ∈ E, if e ⊆ S then (1 : ℝ) else 0 := by
  have hf : ((S.powersetCard 2).filter fun e => e ∈ E) = E.filter (· ⊆ S) := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, (mem_powersetCard.mp (hE h.1)).2⟩, h.1⟩⟩
  unfold count edgeWeight
  rw [← sum_filter, hf, sum_filter]

private theorem edge_total {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2) :
    count 2 (edgeWeight E) U = (E.card : ℝ) := by
  rw [count_edges hE, sum_congr rfl (fun e he => ite_eq_left (mem_powersetCard.mp (hE he)).1)]
  simp

private theorem layer_square {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2)
    (r : ℕ) : (∑ S ∈ U.powersetCard r, count 2 (edgeWeight E) S ^ 2) =
      ∑ e ∈ E, ∑ f ∈ E, (extensions U.card r (e ∪ f).card : ℝ) := by
  have hs (S : Finset α) : count 2 (edgeWeight E) S ^ 2 =
      ∑ e ∈ E, ∑ f ∈ E, if e ∪ f ⊆ S then (1 : ℝ) else 0 := by
    rw [count_edges hE, pow_two, sum_mul_sum]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro f _
    by_cases he : e ⊆ S <;> by_cases hf : f ⊆ S <;> simp [union_subset_iff, he, hf]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  exact (sum_layer_containing (union_subset (mem_powersetCard.mp (hE he)).1
    (mem_powersetCard.mp (hE hf)).1) r 1).trans (mul_one _)

private theorem edge_second_moment {U : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ U.powersetCard 2) (p : ℝ) :
    expectation U p (fun S => estimate U.card 2 (edgeWeight E) S ^ 2) =
      ∑ e ∈ E, ∑ f ∈ E, edgeKernel U.card p (e ∪ f).card := by
  have layer (r : ℕ) : (∑ S ∈ U.powersetCard r, estimate U.card 2 (edgeWeight E) S ^ 2) =
      scale U.card 2 r ^ 2 * ∑ e ∈ E, ∑ f ∈ E, (extensions U.card r (e ∪ f).card : ℝ) := by
    have term (S : Finset α) (hS : S ∈ U.powersetCard r) :
        estimate U.card 2 (edgeWeight E) S ^ 2 =
          scale U.card 2 r ^ 2 * count 2 (edgeWeight E) S ^ 2 := by
      rw [estimate, (mem_powersetCard.mp hS).2, mul_pow]
    rw [sum_congr rfl term, ← mul_sum, layer_square hE]
  unfold expectation
  simp_rw [layer, ← mul_assoc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold edgeKernel
  rw [sum_comm]

/-- Classify ordered pairs without assuming that a 3- or 4-vertex configuration exists. -/
private theorem pair_classes {U : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ U.powersetCard 2) (g : ℕ → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, g (e ∪ f).card) =
      E.card * g 2 + orderedWedges E * g 3 +
        ((E.card : ℝ) ^ 2 - E.card - orderedWedges E) * g 4 := by
  have hsize (e : Finset α) (he : e ∈ E) := (mem_powersetCard.mp (hE he)).2
  have term (e f : Finset α) (he : e ∈ E) (hf : f ∈ E) :
      g (e ∪ f).card = g 4 + (if f = e then g 2 - g 4 else 0) +
        (if (e ∪ f).card = 3 then g 3 - g 4 else 0) := by
    by_cases hd : f = e
    · subst f
      simp [hsize e he]
    by_cases h3 : (e ∪ f).card = 3
    · simp [hd, h3]
    have hu : (e ∪ f).card ≤ 4 := by
      calc (e ∪ f).card ≤ e.card + f.card := card_union_le e f
        _ = 4 := by rw [hsize e he, hsize f hf]
    have hl : ¬ (e ∪ f).card ≤ 2 := by
      intro h2
      have heq : e = e ∪ f := eq_of_subset_of_card_le subset_union_left ((hsize e he).symm ▸ h2)
      have hfq : f = e ∪ f := eq_of_subset_of_card_le subset_union_right ((hsize f hf).symm ▸ h2)
      exact hd (hfq.trans heq.symm)
    have h4 : (e ∪ f).card = 4 := by omega
    simp [hd, h4]
  have row (e : Finset α) (he : e ∈ E) :
      (∑ f ∈ E, g (e ∪ f).card) = E.card * g 4 + (g 2 - g 4) +
        ((E.filter fun f => (e ∪ f).card = 3).card : ℝ) * (g 3 - g 4) := by
    rw [sum_congr rfl (fun f hf => term e f he hf)]
    simp only [sum_add_distrib]
    have hc : (∑ f ∈ E, if (e ∪ f).card = 3 then g 3 - g 4 else 0) =
        ((E.filter fun f => (e ∪ f).card = 3).card : ℝ) * (g 3 - g 4) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp [hc, he, nsmul_eq_mul]
  rw [sum_congr rfl row, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  simp only [orderedWedges, Nat.cast_sum]
  ring

/-- **Design variance of the ratio edge-total estimator**, as second moment minus squared mean. For
`0 ≤ p ≤ 1`, write `n` for the number of vertices, `L` for the number of edges and `W` for the
number of ordered three-vertex paths. The coefficients of the second moment multiply `L` diagonal,
`W` shared-endpoint and `L² - L - W` disjoint ordered pairs. The last term subtracts the square of
the actual mean, not `L²`. No division by `L`, `n-2` or `n-3` is involved. -/
theorem edge_variance {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2)
    (p : ℝ) :
    let X := estimate U.card 2 (edgeWeight E)
    let L : ℝ := E.card
    let W : ℝ := orderedWedges E
    expectation U p (fun S => X S ^ 2) - (expectation U p X) ^ 2 =
      L * edgeKernel U.card p 2 + W * edgeKernel U.card p 3 +
        (L ^ 2 - L - W) * edgeKernel U.card p 4 - (L * binomTail U.card 2 p) ^ 2 := by
  dsimp only
  rw [edge_second_moment hE, pair_classes hE, expectation_estimate, edge_total hE]

end MathlibExt.Probability.Sampling.VertexSampling

/-! ### Mean-square consistency along deterministic graph sequences

We bound the second moment on the sample-size layers themselves. A disjoint pair contributes
at most its layer's binomial mass after rescaling. For a repeated or adjacent edge, shifting
both the number of trials and the sample size up by two bounds the sum over *all* layers,
including the small samples for which the scale is large.
-/

namespace MathlibExt.Probability.Sampling.VertexSampling

open Filter
open scoped Topology

private lemma choose_flags (n r d : ℕ) (h : d ≤ r) :
    (n.choose r : ℝ) * r.choose d = (n.choose d : ℝ) * (n - d).choose (r - d) := by
  exact_mod_cast (Nat.choose_mul h :
    n.choose r * r.choose d = n.choose d * (n - d).choose (r - d))

private lemma choose_two (j : ℕ) : ((j + 2).choose 2 : ℝ) = (j + 2 : ℝ) * (j + 1) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

private lemma two_shift {r : ℕ} (hr : 2 ≤ r) :
    (r.choose 2 : ℝ) ≤ (r + 2).choose 2 ∧ ((r + 2).choose 2 : ℝ) ≤ 6 * r.choose 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  rw [choose_two (j + 2), choose_two j]
  push_cast
  constructor <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

private lemma scale_extensions (n r : ℕ) (hr : 2 ≤ r) :
    scale n 2 r * extensions n r 2 = (n.choose r : ℝ) := by
  have hb : (r.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  simp only [scale, extensions, ite_eq_left hr]
  field_simp [hb]
  nlinarith only [choose_flags n r 2 hr]

-- A diagonal contribution can be charged to a binomial mass at (n+2,r+2).
private lemma diagonal_shift {n r : ℕ} (hn : 2 ≤ n) :
    scale n 2 r ^ 2 * extensions n r 2 ≤ 6 * ((n + 2).choose (r + 2) : ℝ) := by
  by_cases hr : 2 ≤ r
  · have hb : 0 < (r.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hr
    have h := choose_flags (n + 2) (r + 2) 2 (by omega)
    simp only [Nat.add_sub_cancel] at h
    rw [pow_two, mul_assoc, scale_extensions n r hr, scale, ite_eq_left hr,
      div_mul_eq_mul_div, div_le_iff₀ hb]
    calc (n.choose 2 : ℝ) * n.choose r ≤ ((n + 2).choose 2 : ℝ) * n.choose r :=
          mul_le_mul_of_nonneg_right (two_shift hn).1 (Nat.cast_nonneg _)
      _ = ((n + 2).choose (r + 2) : ℝ) * (r + 2).choose 2 := h.symm
      _ ≤ ((n + 2).choose (r + 2) : ℝ) * (6 * r.choose 2) :=
          mul_le_mul_of_nonneg_left (two_shift hr).2 (Nat.cast_nonneg _)
      _ = _ := by ring
  · calc scale n 2 r ^ 2 * extensions n r 2 = 0 := by simp [scale, hr]
         _ ≤ _ := by positivity

private lemma wedge_extensions {n r : ℕ} (hrn : r ≤ n) :
    extensions n r 3 ≤ extensions n r 2 := by
  by_cases hr : 3 ≤ r
  · have hn : 3 ≤ n := hr.trans hrn
    simp only [extensions, ite_eq_left hr, ite_eq_left (by omega : 2 ≤ r)]
    rw [show n - 2 = (n - 3) + 1 by omega, show r - 2 = (r - 3) + 1 by omega,
      Nat.choose_succ_succ]
    omega
  · simp [extensions, hr]

private lemma scale_remove_pair {n r : ℕ} (hr : 4 ≤ r) (hrn : r ≤ n) :
    scale n 2 r ≤ scale (n - 2) 2 (r - 2) := by
  have h₂ : 2 ≤ r := by omega
  have h₂' : 2 ≤ r - 2 := by omega
  have ha : 0 < (r.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos h₂
  have hb : 0 < ((r - 2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos h₂'
  simp only [scale, ite_eq_left h₂, ite_eq_left h₂']
  rw [div_le_div_iff₀ ha hb]
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 4 := ⟨r - 4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = (a + b) + 4 := ⟨n - (a + 4), by omega⟩
  rw [show a + 4 - 2 = a + 2 by omega, show a + b + 4 - 2 = a + b + 2 by omega,
    choose_two (a + b + 2), choose_two a, choose_two (a + b), choose_two (a + 2)]
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

-- Disjointness is used on a fixed-size layer; no independent-denominator assumption.
private lemma disjoint_layer {n r : ℕ} (hrn : r ≤ n) :
    scale n 2 r ^ 2 * extensions n r 4 ≤ (n.choose r : ℝ) := by
  by_cases hr : 4 ≤ r
  · have h₂ : 2 ≤ r := by omega
    have h₂' : 2 ≤ r - 2 := by omega
    have he : scale (n - 2) 2 (r - 2) * extensions n r 4 = (extensions n r 2 : ℝ) := by
      simpa only [extensions, ite_eq_left h₂', ite_eq_left hr, ite_eq_left h₂, Nat.sub_sub] using
        scale_extensions (n - 2) (r - 2) h₂'
    have hs : 0 ≤ scale n 2 r := by rw [scale, ite_eq_left h₂]; positivity
    rw [pow_two, mul_assoc, ← scale_extensions n r h₂]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (scale_remove_pair hr hrn)
      (Nat.cast_nonneg (extensions n r 4))).trans_eq he) hs
  · simp [extensions, hr]

private noncomputable def atom (p : ℝ) (n r : ℕ) : ℝ := p ^ r * (1 - p) ^ (n - r)

private lemma atom_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (n r : ℕ) : 0 ≤ atom p n r :=
  mul_nonneg (pow_nonneg h₀ _) (pow_nonneg (sub_nonneg.mpr h₁) _)

private lemma total_mass (p : ℝ) (n : ℕ) :
    ∑ r ∈ range (n + 1), atom p n r * n.choose r = 1 := by
  have h := binomTail_zero n p
  have hi : Icc 0 n = range (n + 1) := by ext r; simp
  rw [binomTail, hi] at h
  calc (∑ r ∈ range (n + 1), atom p n r * n.choose r) =
        ∑ r ∈ range (n + 1), (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) :=
      sum_congr rfl fun _ _ => by unfold atom; ring
    _ = 1 := h

private lemma sum_shift_le (n : ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) :
    (∑ r ∈ range (n + 1), f (r + 2)) ≤ ∑ r ∈ range (n + 2 + 1), f r := by
  let s := (range (n + 1)).image (fun r => r + 2)
  have hs : s ⊆ range (n + 2 + 1) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    have := mem_range.mp hr
    exact mem_range.mpr (by omega)
  calc (∑ r ∈ range (n + 1), f (r + 2)) = ∑ r ∈ s, f r := by
          unfold s
          rw [sum_image]
          intro a _ b _ hab
          change a + 2 = b + 2 at hab
          exact Nat.add_right_cancel hab
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun r _ _ => hf r)

private lemma kernel_sum (p : ℝ) (n d : ℕ) : edgeKernel n p d =
    ∑ r ∈ range (n + 1), atom p n r * (scale n 2 r ^ 2 * extensions n r d) := by
  unfold edgeKernel atom
  exact sum_congr rfl fun _ _ => by ring

private lemma kernel_bounds {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    edgeKernel n p 2 ≤ 6 / p ^ 2 ∧ edgeKernel n p 3 ≤ 6 / p ^ 2 ∧
      0 ≤ edgeKernel n p 4 ∧ edgeKernel n p 4 ≤ 1 := by
  have ha := atom_nonneg hp.le hp'
  have hk : edgeKernel n p 2 ≤ 6 / p ^ 2 := by
    rw [le_div_iff₀ (pow_pos hp 2), kernel_sum, sum_mul]
    have shift (r : ℕ) : atom p n r * p ^ 2 = atom p (n + 2) (r + 2) := by
      simp only [atom, pow_add, Nat.add_sub_add_right]
      ring
    calc _ ≤ ∑ r ∈ range (n + 1),
          6 * (atom p (n + 2) (r + 2) * (n + 2).choose (r + 2)) := by
            apply sum_le_sum
            intro r _
            calc atom p n r * (scale n 2 r ^ 2 * extensions n r 2) * p ^ 2 =
                atom p (n + 2) (r + 2) * (scale n 2 r ^ 2 * extensions n r 2) := by
                  rw [← shift r]
                  ring
              _ ≤ atom p (n + 2) (r + 2) * (6 * ((n + 2).choose (r + 2) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (diagonal_shift hn) (ha _ _)
              _ = _ := by ring
      _ ≤ 6 * ∑ r ∈ range (n + 2 + 1), atom p (n + 2) r * (n + 2).choose r := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left
              (sum_shift_le n (fun r => atom p (n + 2) r * (n + 2).choose r)
                (fun r => mul_nonneg (ha _ _) (Nat.cast_nonneg _))) (by norm_num)
      _ = 6 := by rw [total_mass, mul_one]
  refine ⟨hk, le_trans ?_ hk, ?_, ?_⟩
  · simp only [kernel_sum]
    refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (ha n r)
    exact_mod_cast wedge_extensions (n := n) (r := r) (Nat.le_of_lt_succ (mem_range.mp hr))
  · rw [kernel_sum]
    exact sum_nonneg fun r _ => mul_nonneg (ha n r) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  · rw [kernel_sum, ← total_mass p n]
    exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
      (disjoint_layer (Nat.le_of_lt_succ (mem_range.mp hr))) (ha n r)

private lemma expand_mse {α : Type*} (U : Finset α) (p : ℝ) (X : Finset α → ℝ)
    {L : ℝ} (hL : 0 < L) : expectation U p (fun S => (X S / L - 1) ^ 2) =
      1 / L ^ 2 * expectation U p (fun S => X S ^ 2) - 2 / L * expectation U p X + 1 := by
  let a (S : Finset α) := atom p U.card S.card
  calc _ = ∑ S ∈ U.powerset,
        (1 / L ^ 2 * (a S * X S ^ 2) - 2 / L * (a S * X S) + a S) := by
          rw [expectation_eq_sum_powerset]
          apply sum_congr rfl
          intro S _
          change a S * (X S / L - 1) ^ 2 = _
          field_simp [hL.ne']
          ring
    _ = 1 / L ^ 2 * expectation U p (fun S => X S ^ 2) - 2 / L * expectation U p X +
          expectation U p (fun _ => 1) := by
          simp only [expectation_eq_sum_powerset, a, atom, sum_add_distrib, sum_sub_distrib,
            mul_sum, mul_one]
    _ = _ := by rw [expectation_one]

/-- **Finite relative mean-square error for the ratio edge estimator.** On `n` vertices, let
`L > 0` be the number of edges and `W` the number of ordered pairs sharing one endpoint.
For independent retention with fixed probability `0 < p ≤ 1`, the mean squared difference
between the estimated edge fraction and one is at most
`(6 / p²) (1/L + W/L²) + 8 (1-p/2)^n`. The estimator is zero on samples smaller than two.
The bound includes the census `p = 1`; no relative error is asserted for the edgeless graph. -/
theorem relative_edge_mse_le {α : Type*} [DecidableEq α] {U : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ U.powersetCard 2) (hL : 0 < E.card)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    expectation U p (fun S => (estimate U.card 2 (edgeWeight E) S / E.card - 1) ^ 2) ≤
      6 / p ^ 2 * ((1 : ℝ) / E.card + (orderedWedges E : ℝ) / (E.card : ℝ) ^ 2) +
        8 * (1 - p / 2) ^ U.card := by
  let L : ℝ := E.card
  let W : ℝ := orderedWedges E
  let X := estimate U.card 2 (edgeWeight E)
  let t := binomTail U.card 2 p
  have hpos : 0 < L := by
    change 0 < (E.card : ℝ)
    exact_mod_cast hL
  have hw : 0 ≤ W := Nat.cast_nonneg _
  have hn : 2 ≤ U.card := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp hL
    obtain ⟨heU, he2⟩ := Finset.mem_powersetCard.mp (hE he)
    exact he2 ▸ Finset.card_le_card heU
  obtain ⟨h₂, h₃, h₄₀, h₄⟩ := kernel_bounds hp hp' hn
  have hm : expectation U p X = L * t := by
    change expectation U p (estimate U.card 2 (edgeWeight E)) = _
    rw [expectation_estimate, edge_total hE]
  have hoff : (L ^ 2 - L - W) * edgeKernel U.card p 4 ≤ L ^ 2 := calc
    _ ≤ L ^ 2 * edgeKernel U.card p 4 := mul_le_mul_of_nonneg_right (by linarith) h₄₀
    _ ≤ L ^ 2 * 1 := mul_le_mul_of_nonneg_left h₄ (sq_nonneg L)
    _ = _ := mul_one _
  have hsecond : expectation U p (fun S => X S ^ 2) ≤
      L * (6 / p ^ 2) + W * (6 / p ^ 2) + L ^ 2 := by
    change expectation U p (fun S => estimate U.card 2 (edgeWeight E) S ^ 2) ≤ _
    rw [edge_second_moment hE, pair_classes hE]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ hpos.le)
      (mul_le_mul_of_nonneg_left h₃ hw)) hoff
  have hcount : 0 < count 2 (edgeWeight E) U := by rw [edge_total hE]; exact hpos
  have hd := (relative_deficit_bounds U 2 (edgeWeight E) hcount hp hp').2
  rw [expectation_estimate, edge_total hE, mul_div_cancel_left₀ _ hpos.ne'] at hd
  have htail : 1 - t ≤ 4 * (1 - p / 2) ^ U.card := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hd
  change expectation U p (fun S => (X S / L - 1) ^ 2) ≤
    6 / p ^ 2 * (1 / L + W / L ^ 2) + 8 * (1 - p / 2) ^ U.card
  rw [expand_mse U p X hpos, hm]
  calc _ ≤ 1 / L ^ 2 * (L * (6 / p ^ 2) + W * (6 / p ^ 2) + L ^ 2) - 2 / L * (L * t) + 1 := by
          linarith only [mul_le_mul_of_nonneg_left hsecond (by positivity : 0 ≤ 1 / L ^ 2)]
    _ = 6 / p ^ 2 * (1 / L + W / L ^ 2) + 2 * (1 - t) := by
          field_simp [hpos.ne', hp.ne']
          ring
    _ ≤ _ := by linarith only [htail]

/-- **Relative mean-square consistency of vertex-sampled edge totals.** Consider a deterministic
sequence of finite simple graphs with edge counts `L` tending to infinity. If the number of
ordered wedges is `o(L²)`, then at any fixed retention probability `0 < p ≤ 1`, the normalized
estimator `X/L` satisfies `E[(X/L - 1)²] → 0`. No distribution on graphs is assumed. Since
`L → ∞`, initial edgeless graphs do not affect the limit; the estimator still uses zero on each
deficient sample. -/
theorem tendsto_relative_edge_mse {α : ℕ → Type*} [∀ i, DecidableEq (α i)]
    (U : (i : ℕ) → Finset (α i)) (E : (i : ℕ) → Finset (Finset (α i)))
    (hE : ∀ i, E i ⊆ (U i).powersetCard 2) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hL : Tendsto (fun i => (E i).card) atTop atTop)
    (hW : Tendsto (fun i => (orderedWedges (E i) : ℝ) / ((E i).card : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun i => expectation (U i) p (fun S =>
      (estimate (U i).card 2 (edgeWeight (E i)) S / (E i).card - 1) ^ 2)) atTop (𝓝 0) := by
  have hn : Tendsto (fun i => (U i).card) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun b => ?_
    filter_upwards [Filter.tendsto_atTop.1 hL (b ^ 2)] with i hi
    have hEU : (E i).card ≤ (U i).card ^ 2 := by
      have h := Finset.card_le_card (hE i)
      rw [Finset.card_powersetCard] at h
      exact h.trans (Nat.choose_le_pow _ _)
    exact (Nat.pow_le_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 (hi.trans hEU)
  have hi : Tendsto (fun i => (1 : ℝ) / (E i).card) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hL)
    refine h.congr' (Filter.Eventually.of_forall fun i => ?_)
    simp only [Function.comp_apply, one_div]
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - p / 2)
    (by linarith : 1 - p / 2 < 1)).comp hn
  have hb : Tendsto (fun i => 6 / p ^ 2 * ((1 : ℝ) / (E i).card +
      (orderedWedges (E i) : ℝ) / ((E i).card : ℝ) ^ 2) + 8 * (1 - p / 2) ^ (U i).card)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero, mul_zero] using
      (((hi.add hW).const_mul (6 / p ^ 2)).add (hg.const_mul 8))
  refine squeeze_zero' ?_ ?_ hb
  · apply Filter.Eventually.of_forall
    intro i
    rw [expectation_eq_sum_powerset]
    exact sum_nonneg fun S _ => mul_nonneg (atom_nonneg hp.le hp' (U i).card S.card) (sq_nonneg _)
  · filter_upwards [hL.eventually (eventually_ge_atTop 1)] with i hLi
    exact relative_edge_mse_le (hE i) hLi hp hp'

end MathlibExt.Probability.Sampling.VertexSampling
