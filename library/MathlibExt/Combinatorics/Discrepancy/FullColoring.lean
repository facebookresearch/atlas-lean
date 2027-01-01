/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Discrepancy.PartialColoring

/-!
# Full colorings with small weighted discrepancy

Iterating the partial coloring lemma, as in the proof of Corollary 4.2 of Balister, Bollobás,
Morris, Sahasrabudhe and Tiba (*Flat Littlewood polynomials exist*), gives a full coloring of a
finite set `S`: if $|u_{j,i}| \le M_j$ and $\sum_j e^{-c_j^2/4096} \le |S|/96$, some
$x \in \{-1, 1\}^S$ has $|\sum_{i \in S} x_i u_{j,i}| \le (c_j + 2112)\sqrt{|S|} M_j$.
The hereditary form replaces $|S|$ by any $N \ge |S|$ in both the hypothesis and the bound,
with the constant $2176$ in place of $2112$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Discrepancy

open Real Finset

/-- **Shifting the threshold.** For $L \ge 0$,
$e^{-(\sqrt{c^2 + 4096 L})^2/4096} = e^{-c^2/4096} e^{-L}$. -/
private theorem exp_neg_sqrt_sq_shift (c : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    exp (-(√(c ^ 2 + 4096 * L)) ^ 2 / 4096) = exp (-c ^ 2 / 4096) * exp (-L) := by
  rw [sq_sqrt (by positivity), ← exp_add]
  ring_nf

/-- **Square root of a sum.** For $c, L \ge 0$, $\sqrt{c^2 + 4096 L} \le c + 64\sqrt L$. -/
private theorem sqrt_sq_add_le {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    √(c ^ 2 + 4096 * L) ≤ c + 64 * √L := by
  rw [sqrt_le_left (by positivity)]
  nlinarith [sq_sqrt hL, sqrt_nonneg L, mul_nonneg hc (sqrt_nonneg L)]

/-- **Logarithmic loss is bounded.** For $0 < w' \le w$,
$\sqrt{\log(w/w')}\sqrt{w'} \le \sqrt w$. -/
private theorem sqrt_log_mul_le {w w' : ℝ} (h0 : 0 < w') (h1 : w' ≤ w) :
    √(log (w / w')) * √w' ≤ √w := by
  rw [← sqrt_mul' _ h0.le]
  exact sqrt_le_sqrt ((le_div_iff₀ h0).mp (log_le_self (div_nonneg (h0.le.trans h1) h0.le)))

/-- For real $0 < w \le N$ and finitely many real $c_j \ge 0$ with
$\sum_j e^{-c_j^2/4096} \le N/96$, there are real $d_j \ge 0$ with
$\sum_j e^{-d_j^2/4096} \le w/96$ and $d_j\sqrt w \le c_j\sqrt w + 64\sqrt N$ for every $j$. -/
private theorem rescale_thresholds {ι : Type*} [Fintype ι] {w N : ℝ} (hw : 0 < w) (hwN : w ≤ N)
    {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j) (hsum : ∑ j, exp (-c j ^ 2 / 4096) ≤ N / 96) :
    ∃ d : ι → ℝ, (∀ j, 0 ≤ d j) ∧ ∑ j, exp (-d j ^ 2 / 4096) ≤ w / 96 ∧
      ∀ j, d j * √w ≤ c j * √w + 64 * √N := by
  have hN := hw.trans_le hwN
  let L := log (N / w)
  have hL : 0 ≤ L := log_nonneg ((one_le_div hw).mpr hwN)
  refine ⟨fun j => √(c j ^ 2 + 4096 * L), fun j => sqrt_nonneg _, ?_, fun j => ?_⟩
  · have hscale : exp (-L) = w / N := by rw [exp_neg, exp_log (div_pos hN hw), inv_div]
    simp only [exp_neg_sqrt_sq_shift _ hL, hscale, ← sum_mul]
    exact (mul_le_mul_of_nonneg_right hsum (div_nonneg hw.le hN.le)).trans_eq (by field_simp)
  · linarith only [mul_le_mul_of_nonneg_right (sqrt_sq_add_le (hc j) hL) (sqrt_nonneg w),
      sqrt_log_mul_le hw hwN]

/-- **Full coloring lemma.** Let $S$ be a finite set, and for finitely many indices $j$ let
$u_{j,i}$ be reals with $|u_{j,i}| \le M_j$ for all $i$, where $M_j > 0$. Let $c_j \ge 0$ satisfy
$\sum_j e^{-c_j^2/4096} \le |S|/96$. Then some real $x$ with $x_i = \pm 1$ for $i \in S$ has
$|\sum_{i \in S} x_i u_{j,i}| \le (c_j + 2112)\sqrt{|S|} M_j$ for every $j$. -/
theorem full_coloring {β ι : Type*} [Fintype ι] (u : ι → β → ℝ)
    (M : ι → ℝ) (hM : ∀ j, 0 < M j) (hu : ∀ j i, |u j i| ≤ M j) (S : Finset β) (c : ι → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hsum : ∑ j, exp (-c j ^ 2 / 4096) ≤ #S / 96) :
    ∃ x : β → ℝ, (∀ i ∈ S, x i = 1 ∨ x i = -1) ∧
      ∀ j, |∑ i ∈ S, x i * u j i| ≤ (c j + 2112) * √(#S : ℝ) * M j := by
  classical
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
  have hpcsum : ∑ j, exp (-(max (c j / 32) 2) ^ 2 / 4) ≤ #S / 96 := by
    refine le_trans (sum_le_sum fun j _ => exp_le_exp.mpr ?_) hsum
    have h1 := le_max_left (c j / 32) 2
    have h0 : 0 ≤ c j / 32 := by linarith [hc j]
    nlinarith [mul_le_mul h1 h1 h0 (h0.trans h1)]
  obtain ⟨y, hy, hcard, hyb⟩ := partial_coloring S u M (fun j => max (c j / 32) 2) hM
    (fun j i _ => hu j i) (fun j => le_max_right _ _) hpcsum
  have hmax : ∀ j, max (c j / 32) 2 ≤ c j / 32 + 2 := fun j =>
    max_le_add_of_nonneg (div_nonneg (hc j) (by norm_num)) (by norm_num)
  let R := {i ∈ S | y i = 0}
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · refine ⟨y, fun i hi => (hy i).resolve_left (filter_eq_empty_iff.mp hRe hi),
      fun j => (hyb j).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) (hM j).le
    linarith [hmax j, hc j]
  have hR0 : (0 : ℝ) < #R := by exact_mod_cast hRne.card_pos
  have hR15 : (#R : ℝ) ≤ 15 / 16 * #S := by
    have hsplit : (#R : ℝ) + #{i ∈ S | y i ≠ 0} = #S := by
      exact_mod_cast card_filter_add_card_filter_not (s := S) (fun i => y i = 0)
    linarith only [hsplit, hcard]
  have hRlt : R ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h => ?_⟩
    rw [← h] at hR15
    linarith only [hR0, hR15]
  obtain ⟨d, hd, hdsum, hcost⟩ := rescale_thresholds hR0 (by linarith) hc hsum
  obtain ⟨z, hz, hzb⟩ := ih R hRlt d hd hdsum
  -- Add the recursive coloring only on the zero entries of the partial coloring.
  refine ⟨fun i => y i + if y i = 0 then z i else 0, fun i hi => ?_, fun j => ?_⟩
  · by_cases h : y i = 0
    · simpa [h] using hz i (mem_filter.mpr ⟨hi, h⟩)
    · simpa [h] using (hy i).resolve_left h
  conv_lhs => simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter]
  refine (abs_add_le _ _).trans ((add_le_add (hyb j) (hzb j)).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hM j).le
  have hsR : √(#R : ℝ) ≤ 31 / 32 * √(#S : ℝ) := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
    linarith
  linarith only [hcost j, mul_le_mul_of_nonneg_right (hmax j) (sqrt_nonneg (#S : ℝ)),
    mul_le_mul_of_nonneg_left hsR (show 0 ≤ c j + 2112 by linarith [hc j])]

/-- **Hereditary full coloring lemma.** Let $S$ be a finite set, and for finitely many indices
$j$ let $u_{j,i}$ be reals with $|u_{j,i}| \le M_j$ for all $i$, where $M_j > 0$. Let $N$ be a real
number with $N \ge |S|$, and let $c_j \ge 0$ satisfy $\sum_j e^{-c_j^2/4096} \le N/96$. Then some
real $x$ with $x_i = \pm 1$ for $i \in S$ has
$|\sum_{i \in S} x_i u_{j,i}| \le (c_j + 2176)\sqrt N M_j$ for every $j$. -/
theorem hereditary_coloring {β ι : Type*} [Fintype ι] (u : ι → β → ℝ)
    (M : ι → ℝ) (hM : ∀ j, 0 < M j) (hu : ∀ j i, |u j i| ≤ M j) (S : Finset β) {N : ℝ}
    (hSN : (#S : ℝ) ≤ N) (c : ι → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hsum : ∑ j, exp (-c j ^ 2 / 4096) ≤ N / 96) :
    ∃ x : β → ℝ, (∀ i ∈ S, x i = 1 ∨ x i = -1) ∧
      ∀ j, |∑ i ∈ S, x i * u j i| ≤ (c j + 2176) * √N * M j := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨fun _ => 1, fun i hi => absurd hi (notMem_empty i), fun j => ?_⟩
    rw [sum_empty, abs_zero]
    exact mul_nonneg (mul_nonneg (by linarith [hc j]) (sqrt_nonneg _)) (hM j).le
  have hw : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  obtain ⟨d, hd, hdsum, hcost⟩ := rescale_thresholds hw hSN hc hsum
  obtain ⟨x, hx, hxb⟩ := full_coloring u M hM hu S d hd hdsum
  refine ⟨x, hx, fun j => (hxb j).trans (mul_le_mul_of_nonneg_right ?_ (hM j).le)⟩
  linarith only [hcost j, mul_le_mul_of_nonneg_left (sqrt_le_sqrt hSN)
    (show 0 ≤ c j + 2112 by linarith [hc j])]

end MathlibExt.Combinatorics.Discrepancy
