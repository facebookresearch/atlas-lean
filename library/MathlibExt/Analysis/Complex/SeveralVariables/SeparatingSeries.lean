/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import MathlibExt.Analysis.SeveralComplexVariablesShared
public import Mathlib.Topology.UniformSpace.UniformConvergence
import MathlibExt.Analysis.Complex.SeveralVariables.LocallyUniformLimit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A separating series along a hull-fixed compact exhaustion

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.6, proof of Theorem 2.6.3,
  (iii) to (i))][lebl2026scv].
-/

open Filter Topology
open scoped ENNReal
open MathlibExt.Analysis.SeveralComplexVariablesShared

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ} {U C : Set (Fin n → ℂ)}

-- Normalize a hull separator at the exterior point, then take a high power. This works
-- even if the separator vanishes identically on the compact set.
private theorem exists_peak (hC : IsCompact C) (hne : C.Nonempty) (hCU : C ⊆ U)
    (hull : {z ∈ U | ∀ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h U →
      ‖h z‖ ≤ sSup ((fun w ↦ ‖h w‖) '' C)} = C)
    {x : Fin n → ℂ} (hx : x ∈ U) (hxC : x ∉ C) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      (∀ z ∈ C, ‖g z‖ ≤ ε) ∧ ‖g x‖ = b := by
  have hn : ¬ ∀ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h U →
      ‖h x‖ ≤ sSup ((fun w ↦ ‖h w‖) '' C) := fun hall ↦ hxC (hull ▸ ⟨hx, hall⟩)
  push Not at hn
  obtain ⟨h, hh, hlt⟩ := hn
  let M := sSup ((fun w ↦ ‖h w‖) '' C)
  have hM (z) (hz : z ∈ C) : ‖h z‖ ≤ M :=
    le_csSup (hC.image_of_continuousOn (hh.continuousOn.mono hCU).norm).bddAbove ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ := hne
  have hpos : 0 < ‖h x‖ := (norm_nonneg _).trans_lt ((hM w hw).trans_lt hlt)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hb) ((div_lt_one hpos).2 hlt)
  refine ⟨fun z ↦ (b : ℂ) * (h z / h x) ^ m,
    ?_, fun z hz ↦ ?_, ?_⟩
  · simpa only [div_eq_mul_inv, Pi.pow_apply] using
      ((hh.mul_const (h x)⁻¹).pow m).const_mul (b : ℂ)
  · rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
    calc b * (‖h z‖ / ‖h x‖) ^ m ≤ b * (M / ‖h x‖) ^ m := by gcongr; exact hM z hz
      _ ≤ ε := by linarith [(lt_div_iff₀ hb).1 hm]
  · simp [div_self (norm_pos_iff.mp hpos), Complex.norm_real, abs_of_pos hb, Real.norm_eq_abs]

variable {K : ℕ → Set (Fin n → ℂ)} {p : ℕ → Fin n → ℂ}

-- The recursion only needs to remember the current partial sum as a function on the domain.
private theorem exists_terms (peak : ∀ j ≥ 2, ∀ b : ℝ, 0 < b →
    ∃ g : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ g U ∧
      (∀ z ∈ K (j - 1), ‖g z‖ ≤ (2⁻¹ : ℝ) ^ j) ∧ ‖g (p j)‖ = b) :
    ∃ f : ℕ → (Fin n → ℂ) → ℂ, (∀ j, DifferentiableOn ℂ (f j) U) ∧ f 1 = 1 ∧
      ∀ j ≥ 2, (∀ z ∈ K (j - 1), ‖f j z‖ ≤ (2⁻¹ : ℝ) ^ j) ∧
        (j : ℝ) + ‖∑ k ∈ Finset.Ico 1 j, f k (p j)‖ ≤ ‖f j (p j)‖ := by
  have step (j : ℕ) (s : (Fin n → ℂ) → ℂ) : ∃ g : (Fin n → ℂ) → ℂ,
      DifferentiableOn ℂ g U ∧ (j = 1 → g = 1) ∧ (2 ≤ j →
        (∀ z ∈ K (j - 1), ‖g z‖ ≤ (2⁻¹ : ℝ) ^ j) ∧ (j : ℝ) + ‖s (p j)‖ ≤ ‖g (p j)‖) := by
    by_cases hj : 2 ≤ j
    · have hpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      obtain ⟨g, hg, hsmall, hlarge⟩ := peak j hj _
        (add_pos_of_pos_of_nonneg hpos (norm_nonneg (s (p j))))
      exact ⟨g, hg, by omega, fun _ ↦ ⟨hsmall, hlarge.ge⟩⟩
    · exact ⟨1, differentiableOn_const 1, fun _ ↦ rfl, fun h ↦ (hj h).elim⟩
  choose next hhol hone hstep using step
  let S : ℕ → (Fin n → ℂ) → ℂ := Nat.rec 0 fun m s ↦ s + next (m + 1) s
  let f (j : ℕ) := next j (S (j - 1))
  have hsum (m : ℕ) (z) : ∑ k ∈ Finset.Icc 1 m, f k z = S m z := by
    induction m with
    | zero => simp [S]
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; rfl
  refine ⟨f, fun j ↦ hhol j _, hone 1 _ rfl, fun j hj ↦ ?_⟩
  obtain ⟨hsmall, hlarge⟩ := hstep j (S (j - 1)) hj
  refine ⟨hsmall, ?_⟩
  rwa [show Finset.Ico 1 j = Finset.Icc 1 (j - 1) by
    rw [← Finset.Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega)], hsum]

-- Index the infinite sum from one, so the arbitrary zeroth term never enters the limit.
private theorem uniform_on_stage {X : Type*} {f : ℕ → X → ℂ} {C : Set X} {j : ℕ}
    (htail : ∀ k > j, ∀ z ∈ C, ‖f k z‖ ≤ (2⁻¹ : ℝ) ^ k) :
    TendstoUniformlyOn (fun m z ↦ ∑ k ∈ Finset.Icc 1 m, f k z)
      (fun z ↦ ∑' k, f (k + 1) z) atTop C := by
  have h := tendstoUniformlyOn_tsum_nat_eventually (f := fun k ↦ f (k + 1))
    (s := C) summable_geometric_two (by
      filter_upwards [eventually_ge_atTop j] with k hk z hz
      simpa only [one_div] using (htail (k + 1) (by omega) z hz).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)))
  apply h.congr (Eventually.of_forall fun m z _ ↦ ?_)
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

-- At the marked point the j-th partial sum has norm at least j; the remaining geometric
-- tail can change its value by at most one.
private theorem norm_limit_ge {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {v : ℂ}
    (hlarge : (j : ℝ) + ‖∑ k ∈ Finset.Ico 1 j, a k‖ ≤ ‖a j‖)
    (htail : ∀ k > j, ‖a k‖ ≤ (2⁻¹ : ℝ) ^ k)
    (hlim : Tendsto (fun m ↦ ∑ k ∈ Finset.Icc 1 m, a k) atTop (𝓝 v)) :
    (j : ℝ) - 1 ≤ ‖v‖ := by
  let S (m : ℕ) := ∑ k ∈ Finset.Icc 1 m, a k
  have hSj : (j : ℝ) ≤ ‖S j‖ := by
    dsimp only [S]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hj, add_comm]
    linarith [norm_sub_le_norm_add (a j) (∑ k ∈ Finset.Ico 1 j, a k)]
  have hdiff (k : ℕ) : dist (S (k + j)) (S (k + 1 + j)) ≤ 2⁻¹ * (2⁻¹ : ℝ) ^ k := by
    dsimp only [S]
    rw [show k + 1 + j = k + j + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    simp only [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    calc ‖a (k + j + 1)‖ ≤ (2⁻¹ : ℝ) ^ (k + j + 1) := htail _ (by omega)
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_succ, mul_comm]
  have hd : ‖S j - v‖ ≤ 1 := by
    simpa only [zero_add, dist_eq_norm, show (2⁻¹ : ℝ) / (1 - 2⁻¹) = 1 by norm_num] using
      dist_le_of_le_geometric_of_tendsto₀ _ _ (f := fun k ↦ S (k + j)) (by norm_num) hdiff
        (hlim.comp (tendsto_add_atTop_nat j))
  linarith [norm_sub_norm_le (S j) v]

-- The proper-domain and boundary-limit hypotheses belong to the stated application.
-- Once the hull-fixed exhaustion and marked points are given, the estimates do not need them.
set_option linter.unusedVariables false in
/-- **A separating series along a hull-fixed compact exhaustion.** Let $U \subsetneq \mathbb{C}^n$
be a holomorphically convex domain: a nonempty connected open set such that the holomorphic hull
relative to $U$ of every compact subset of $U$ is compact, where the hull of $K \subseteq U$
consists of those $z \in U$ with $|h(z)| \le \sup_K |h|$ for every holomorphic $h$ on $U$. Suppose
$K_1 \subsetneq K_2 \subsetneq \cdots$ are nonempty compact subsets of $U$, each equal to its hull
relative to $U$, and every compact subset of $U$ is contained in some $K_j$. Fix $p_1 \in K_1$ and
$p_j \in K_j \setminus K_{j-1}$ for $j \ge 2$, with $p_j \to p \in \partial U$. Then there are
holomorphic functions $f_j$ on $U$, $j \ge 1$, with $f_1 = 1$, such that for every $j \ge 2$

$$\sup_{K_{j-1}} |f_j| \le 2^{-j}, \qquad |f_j(p_j)| \ge j + \Big|\sum_{k<j} f_k(p_j)\Big|,$$

and the partial sums $\sum_{k=1}^m f_k$ converge uniformly on every compact subset of $U$ to a
holomorphic function $f$ on $U$ with $|f(p_j)| \ge j - 1$ for every $j \ge 1$; in particular
$|f(p_j)| \to \infty$. The supremum of $|f_j|$ over $K_{j-1}$ is taken in $[0, \infty]$. The
sequences are indexed by the natural numbers, and their terms at $0$ are neither constrained nor
used.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§2.6, proof of Theorem 2.6.3,
implication (iii) to (i), p. 101; Definition 2.6.1, p. 98; Exercise 2.6.14,
p. 102)][lebl2026scv]. -/
@[nolint unusedArguments]
public theorem exists_separating_series_of_hull_exhaustion {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsPseudoconvexDomain n U) (hU_ne : U ≠ Set.univ)
    (K : ℕ → Set (Fin n → ℂ)) (hK_nonempty : ∀ j ≥ 1, (K j).Nonempty)
    (hK_compact : ∀ j ≥ 1, IsCompact (K j)) (hK_sub : ∀ j ≥ 1, K j ⊆ U)
    (hK_hull : ∀ j ≥ 1, {z ∈ U | ∀ h : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ h U →
      ‖h z‖ ≤ sSup ((fun w ↦ ‖h w‖) '' K j)} = K j)
    (hK_strict : ∀ j ≥ 1, K j ⊂ K (j + 1))
    (hK_exhaust : ∀ L ⊆ U, IsCompact L → ∃ j ≥ 1, L ⊆ K j)
    (p : ℕ → Fin n → ℂ) (hp_one : p 1 ∈ K 1) (hp : ∀ j ≥ 2, p j ∈ K j \ K (j - 1))
    (q : Fin n → ℂ) (hq : q ∈ frontier U) (hpq : Tendsto p atTop (𝓝 q)) :
    ∃ f : ℕ → (Fin n → ℂ) → ℂ, (∀ j ≥ 1, DifferentiableOn ℂ (f j) U) ∧ f 1 = 1 ∧
      (∀ j : ℕ, 2 ≤ j → supNormOn (f j) (K (j - 1)) ≤ (2⁻¹ : ℝ≥0∞) ^ j ∧
        (j : ℝ) + ‖∑ k ∈ Finset.Ico 1 j, f k (p j)‖ ≤ ‖f j (p j)‖) ∧
      ∃ F : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ F U ∧
        (∀ L ⊆ U, IsCompact L →
          TendstoUniformlyOn (fun m z ↦ ∑ k ∈ Finset.Icc 1 m, f k z) F atTop L) ∧
        (∀ j : ℕ, 1 ≤ j → (j : ℝ) - 1 ≤ ‖F (p j)‖) ∧ Tendsto (fun j ↦ ‖F (p j)‖) atTop atTop := by
  obtain ⟨f, hf, hone, hstep⟩ := exists_terms (U := U) (K := K) (p := p) fun j hj b hb ↦
    exists_peak (hK_compact (j - 1) (by omega)) (hK_nonempty _ (by omega)) (hK_sub _ (by omega))
      (hK_hull _ (by omega)) (hK_sub j (by omega) (hp j hj).1) (hp j hj).2 hb (by positivity)
  refine ⟨f, fun j _ ↦ hf j, hone, fun j hj ↦ ⟨?_, (hstep j hj).2⟩, ?_⟩
  · apply iSup_le
    intro z
    simpa only [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal ((hstep j hj).1 z z.property)
  let F (z : Fin n → ℂ) := ∑' k, f (k + 1) z
  have hmono := monotoneOn_nat_Ici_of_le_succ fun j hj ↦ (hK_strict j hj).subset
  have htail (j) (hj : 1 ≤ j) (k) (hk : j < k) (z) (hz : z ∈ K j) :
      ‖f k z‖ ≤ (2⁻¹ : ℝ) ^ k :=
    (hstep k (by omega)).1 z (hmono hj (show 1 ≤ k - 1 by omega) (by omega) hz)
  have hconv (L) (hLU : L ⊆ U) (hLc : IsCompact L) :
      TendstoUniformlyOn (fun m z ↦ ∑ k ∈ Finset.Icc 1 m, f k z) F atTop L := by
    obtain ⟨j, hj, hLj⟩ := hK_exhaust L hLU hLc
    exact (uniform_on_stage (htail j hj)).mono hLj
  have hbound (j : ℕ) (hj : 1 ≤ j) : (j : ℝ) - 1 ≤ ‖F (p j)‖ := by
    have hpK : p j ∈ K j := by rcases hj.eq_or_lt with rfl | h; exacts [hp_one, (hp j h).1]
    apply norm_limit_ge hj _ (fun k hk ↦ htail j hj k hk _ hpK)
      ((hconv _ (hK_sub j hj) (hK_compact j hj)).tendsto_at hpK)
    rcases hj.eq_or_lt with rfl | h
    · simp [hone]
    · exact (hstep j h).2
  refine ⟨F, differentiableOn_of_tendstoLocallyUniformlyOn
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).2 hconv)
    (.of_forall fun m ↦ DifferentiableOn.fun_sum fun k _ ↦ hf k) hU.2.1, hconv, hbound, ?_⟩
  apply tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hbound)
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop

end MathlibExt.SeveralComplexVariables
