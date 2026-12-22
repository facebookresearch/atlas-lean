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
  have hL0 : 0 ≤ log (w / w') := log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hL1 : log (w / w') ≤ w / w' - 1 := log_le_sub_one_of_pos (div_pos (by linarith) h0)
  rw [← sqrt_mul hL0]
  apply sqrt_le_sqrt
  have h2 : log (w / w') * w' ≤ (w / w' - 1) * w' := mul_le_mul_of_nonneg_right hL1 h0.le
  rw [sub_mul, div_mul_cancel₀ _ h0.ne', one_mul] at h2
  linarith

/-- **Full coloring lemma.** Let $S$ be a finite set, and for finitely many indices $j$ let
$u_{j,i}$ be reals with $|u_{j,i}| \le M_j$ for all $i$, where $M_j > 0$. Let $c_j \ge 0$ satisfy
$\sum_j e^{-c_j^2/4096} \le |S|/96$. Then some real $x$ with $x_i = \pm 1$ for $i \in S$ has
$|\sum_{i \in S} x_i u_{j,i}| \le (c_j + 2112)\sqrt{|S|} M_j$ for every $j$. -/
theorem full_coloring {β ι : Type*} [Fintype ι] (u : ι → β → ℝ)
    (M : ι → ℝ) (hM : ∀ j, 0 < M j) (hu : ∀ j i, |u j i| ≤ M j) (S : Finset β) (c : ι → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hsum : ∑ j, exp (-c j ^ 2 / 4096) ≤ #S / 96) :
    ∃ x : β → ℝ, (∀ i ∈ S, x i = 1 ∨ x i = -1) ∧
      ∀ j, |∑ i ∈ S, x i * u j i| ≤ (c j + 2112) * √(#S : ℝ) * M j := by
  suffices h : ∀ w : ℕ, ∀ S : Finset β, #S = w → ∀ c : ι → ℝ, (∀ j, 0 ≤ c j) →
      ∑ j, exp (-c j ^ 2 / 4096) ≤ #S / 96 → ∃ x : β → ℝ, (∀ i ∈ S, x i = 1 ∨ x i = -1) ∧
        ∀ j, |∑ i ∈ S, x i * u j i| ≤ (c j + 2112) * √(#S : ℝ) * M j from
    h _ S rfl c hc hsum
  classical
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro S hSw c hc hsum
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨fun _ => 1, fun i hi => absurd hi (notMem_empty i), fun j => by simp⟩
  have hw : (0 : ℝ) < #S := by exact_mod_cast hSne.card_pos
  have hpcsum : ∑ j, exp (-(max (c j / 32) 2) ^ 2 / 4) ≤ #S / 96 := by
    refine le_trans (sum_le_sum fun j _ => exp_le_exp.mpr ?_) hsum
    have h1 := le_max_left (c j / 32) 2
    have h0 : 0 ≤ c j / 32 := by linarith [hc j]
    nlinarith [mul_le_mul h1 h1 h0 (h0.trans h1)]
  obtain ⟨y, hy, hcard, hyb⟩ := partial_coloring S u M (fun j => max (c j / 32) 2) hM
    (fun j i _ => hu j i) (fun j => le_max_right _ _) hpcsum
  have hsplit : (#{i ∈ S | y i = 0} : ℝ) + #{i ∈ S | ¬ y i = 0} = #S := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun i => y i = 0)
  have hcard' : (#S : ℝ) / 16 ≤ #{i ∈ S | ¬ y i = 0} := hcard
  have hR15 : (#{i ∈ S | y i = 0} : ℝ) ≤ 15 / 16 * #S := by linarith
  have hmax : ∀ j, max (c j / 32) 2 ≤ c j / 32 + 2 := fun j =>
    max_le (by linarith) (by linarith [hc j])
  have hyR : ∀ i ∈ S, i ∉ {i ∈ S | y i = 0} → y i = 1 ∨ y i = -1 := by
    intro i hi hiR
    have hne : y i ≠ 0 := fun h => hiR (mem_filter.mpr ⟨hi, h⟩)
    rcases hy i with h | h | h
    · exact absurd h hne
    · exact Or.inl h
    · exact Or.inr h
  rcases ({i ∈ S | y i = 0} : Finset β).eq_empty_or_nonempty with hRe | hRne
  · refine ⟨y, fun i hi => hyR i hi (hRe ▸ notMem_empty i), fun j => (hyb j).trans ?_⟩
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)) (hM j).le
    linarith [hmax j, hc j]
  have hR0 : (0 : ℝ) < #{i ∈ S | y i = 0} := by exact_mod_cast hRne.card_pos
  have hRS : (#{i ∈ S | y i = 0} : ℝ) ≤ #S := by linarith
  have hRlt : #{i ∈ S | y i = 0} < w := by
    have h1 : (#{i ∈ S | y i = 0} : ℝ) < #S := by linarith
    rw [← hSw]
    exact_mod_cast h1
  obtain ⟨L, hL⟩ : ∃ L, L = log ((#S : ℝ) / #{i ∈ S | y i = 0}) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact log_nonneg (by rw [le_div_iff₀ hR0]; linarith)
  have hasum : ∑ j, exp (-(√(c j ^ 2 + 4096 * L)) ^ 2 / 4096) ≤ #{i ∈ S | y i = 0} / 96 := by
    have e : ∀ j, exp (-(√(c j ^ 2 + 4096 * L)) ^ 2 / 4096) =
        exp (-c j ^ 2 / 4096) * (#{i ∈ S | y i = 0} / #S) := by
      intro j
      rw [exp_neg_sqrt_sq_shift (c j) hL0, hL, exp_neg, exp_log (by positivity), inv_div]
    simp only [e, ← sum_mul]
    calc (∑ j, exp (-c j ^ 2 / 4096)) * (#{i ∈ S | y i = 0} / #S)
        ≤ #S / 96 * (#{i ∈ S | y i = 0} / #S) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #{i ∈ S | y i = 0} / 96 := by field_simp
  obtain ⟨z, hz, hzb⟩ := ih _ hRlt {i ∈ S | y i = 0} rfl (fun j => √(c j ^ 2 + 4096 * L))
    (fun j => sqrt_nonneg _) hasum
  refine ⟨fun i => if i ∈ {i ∈ S | y i = 0} then z i else y i, fun i hi => ?_, fun j => ?_⟩
  · beta_reduce
    split_ifs with h
    · exact hz i h
    · exact hyR i hi h
  beta_reduce
  have e1 : ∑ i ∈ S with y i = 0, (if i ∈ {i ∈ S | y i = 0} then z i else y i) * u j i +
      ∑ i ∈ S with ¬ y i = 0, (if i ∈ {i ∈ S | y i = 0} then z i else y i) * u j i =
      ∑ i ∈ S, (if i ∈ {i ∈ S | y i = 0} then z i else y i) * u j i :=
    sum_filter_add_sum_filter_not _ _ _
  have e2 : ∑ i ∈ S with y i = 0, y i * u j i + ∑ i ∈ S with ¬ y i = 0, y i * u j i =
      ∑ i ∈ S, y i * u j i := sum_filter_add_sum_filter_not _ _ _
  have h1 : ∑ i ∈ S with y i = 0, (if i ∈ {i ∈ S | y i = 0} then z i else y i) * u j i =
      ∑ i ∈ S with y i = 0, z i * u j i :=
    sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
  have h2 : ∑ i ∈ S with ¬ y i = 0, (if i ∈ {i ∈ S | y i = 0} then z i else y i) * u j i =
      ∑ i ∈ S with ¬ y i = 0, y i * u j i := by
    refine sum_congr rfl fun i hi => ?_
    have hiR : i ∉ ({i ∈ S | y i = 0} : Finset β) := fun hiR =>
      (mem_filter.mp hi).2 (mem_filter.mp hiR).2
    simp only [hiR, ↓reduceIte]
  have h3 : ∑ i ∈ S with y i = 0, y i * u j i = 0 :=
    sum_eq_zero fun i hi => by rw [(mem_filter.mp hi).2, zero_mul]
  have hsum_eq : ∑ i ∈ S, (if i ∈ {i ∈ S | y i = 0} then z i else y i) * u j i =
      ∑ i ∈ S, y i * u j i + ∑ i ∈ S with y i = 0, z i * u j i := by
    linarith
  rw [hsum_eq]
  have hj := abs_add_le (∑ i ∈ S, y i * u j i) (∑ i ∈ S with y i = 0, z i * u j i)
  have hyj := hyb j
  have hzj : |∑ i ∈ S with y i = 0, z i * u j i| ≤
      (√(c j ^ 2 + 4096 * L) + 2112) * √(#{i ∈ S | y i = 0} : ℝ) * M j := hzb j
  have hsR : √(#{i ∈ S | y i = 0} : ℝ) ≤ 31 / 32 * √(#S : ℝ) := by
    have h4 : (#{i ∈ S | y i = 0} : ℝ) ≤ (31 / 32) ^ 2 * #S := by nlinarith
    calc √(#{i ∈ S | y i = 0} : ℝ) ≤ √((31 / 32) ^ 2 * #S) := sqrt_le_sqrt h4
      _ = 31 / 32 * √(#S : ℝ) := by rw [sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have ha := sqrt_sq_add_le (hc j) hL0
  have hLR : √L * √(#{i ∈ S | y i = 0} : ℝ) ≤ √(#S : ℝ) := by
    rw [hL]
    exact sqrt_log_mul_le hR0 hRS
  have key : max (c j / 32) 2 * √(#S : ℝ) +
      (√(c j ^ 2 + 4096 * L) + 2112) * √(#{i ∈ S | y i = 0} : ℝ) ≤
      (c j + 2112) * √(#S : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right ha (sqrt_nonneg (#{i ∈ S | y i = 0} : ℝ)),
      mul_le_mul_of_nonneg_left hsR (hc j),
      mul_le_mul_of_nonneg_right (hmax j) (sqrt_nonneg (#S : ℝ))]
  have key2 := mul_le_mul_of_nonneg_right key (hM j).le
  nlinarith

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
  have hN : 0 < N := by linarith
  obtain ⟨L, hL⟩ : ∃ L, L = log (N / #S) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact log_nonneg (by rw [le_div_iff₀ hw]; linarith)
  have hasum : ∑ j, exp (-(√(c j ^ 2 + 4096 * L)) ^ 2 / 4096) ≤ #S / 96 := by
    have e : ∀ j, exp (-(√(c j ^ 2 + 4096 * L)) ^ 2 / 4096) =
        exp (-c j ^ 2 / 4096) * (#S / N) := by
      intro j
      rw [exp_neg_sqrt_sq_shift (c j) hL0, hL, exp_neg, exp_log (by positivity), inv_div]
    simp only [e, ← sum_mul]
    calc (∑ j, exp (-c j ^ 2 / 4096)) * (#S / N) ≤ N / 96 * (#S / N) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #S / 96 := by field_simp
  obtain ⟨x, hx, hxb⟩ := full_coloring u M hM hu S (fun j => √(c j ^ 2 + 4096 * L))
    (fun j => sqrt_nonneg _) hasum
  refine ⟨x, hx, fun j => ?_⟩
  have hxj : |∑ i ∈ S, x i * u j i| ≤ (√(c j ^ 2 + 4096 * L) + 2112) * √(#S : ℝ) * M j :=
    hxb j
  have ha := sqrt_sq_add_le (hc j) hL0
  have hLS : √L * √(#S : ℝ) ≤ √N := by
    rw [hL]
    exact sqrt_log_mul_le hw hSN
  have hSN' : √(#S : ℝ) ≤ √N := sqrt_le_sqrt hSN
  have key : (√(c j ^ 2 + 4096 * L) + 2112) * √(#S : ℝ) ≤ (c j + 2176) * √N := by
    nlinarith [mul_le_mul_of_nonneg_right ha (sqrt_nonneg (#S : ℝ)),
      mul_le_mul_of_nonneg_left hSN' (hc j)]
  have key2 := mul_le_mul_of_nonneg_right key (hM j).le
  linarith

end MathlibExt.Combinatorics.Discrepancy
