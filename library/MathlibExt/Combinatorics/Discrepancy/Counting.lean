/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Counting tools for the partial coloring lemma

Elementary counting estimates on the colorings of a finite set `S`, encoded as the subsets
`T ⊆ S` on which the coloring is $+1$:

* a Chernoff bound for signed sums, proved by expanding the moment generating function as a
  product of hyperbolic cosines;
* a family of weights on `ℤ` whose finite sums are at most `1`, and the same for products of them;
* a pigeonhole principle that turns an upper bound on an average of `-log q` into a large fiber
  (a counting replacement for the entropy argument of Beck and Spencer);
* the size of a Hamming ball in the cube.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Discrepancy

open Real Finset
open scoped symmDiff

variable {β : Type*} [DecidableEq β]

/-- **Signed sum.** For finite sets $T$ and $S$ and real numbers $u_i$, the sum
$\sum_{i \in S \cap T} u_i - \sum_{i \in S \setminus T} u_i$, that is $\sum_{i \in S} \pm u_i$
for the coloring of $S$ that is $+1$ on $T$ and $-1$ on $S \setminus T$.

Source: defined here. -/
def signSum (S T : Finset β) (u : β → ℝ) : ℝ :=
  ∑ i ∈ S, if i ∈ T then u i else -u i

/-- **Moment generating function of a signed sum.** Summed over all colorings of $S$,
$\sum_{T \subseteq S} e^{t \sum_{i \in S} \pm u_i} = \prod_{i \in S} (e^{t u_i} + e^{-t u_i})$. -/
private theorem sum_exp_signSum (S : Finset β) (u : β → ℝ) (t : ℝ) :
    ∑ T ∈ S.powerset, exp (t * signSum S T u) =
      ∏ i ∈ S, (exp (t * u i) + exp (-(t * u i))) := by
  rw [prod_add]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  rw [signSum, mul_sum, exp_sum]
  have h1 : ∀ i ∈ S, exp (t * if i ∈ T then u i else -u i) =
      if i ∈ T then exp (t * u i) else exp (-(t * u i)) := by
    intro i _
    split_ifs <;> simp [mul_neg]
  rw [prod_congr rfl h1, prod_ite, filter_mem_eq_inter, inter_eq_right.mpr hT,
    filter_notMem_eq_sdiff]

/-- **Chernoff bound on the cube.** If $|u_i| \le M$ on $S$, then
$\sum_{T \subseteq S} e^{t \sum_{i \in S} \pm u_i} \le 2^{|S|} e^{|S| t^2 M^2 / 2}$. -/
private theorem sum_exp_signSum_le (S : Finset β) (u : β → ℝ) (t M : ℝ) (hu : ∀ i ∈ S, |u i| ≤ M) :
    ∑ T ∈ S.powerset, exp (t * signSum S T u) ≤ 2 ^ #S * exp (#S * (t ^ 2 * M ^ 2 / 2)) := by
  have hrhs : (2 : ℝ) ^ #S * exp (#S * (t ^ 2 * M ^ 2 / 2)) =
      ∏ _i ∈ S, (2 * exp (t ^ 2 * M ^ 2 / 2)) := by
    rw [prod_const, mul_pow, exp_nat_mul]
  rw [sum_exp_signSum, hrhs]
  refine prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  have hc : exp (t * u i) + exp (-(t * u i)) = 2 * cosh (t * u i) := by
    rw [cosh_eq]; ring
  rw [hc]
  refine mul_le_mul_of_nonneg_left ((cosh_le_exp_half_sq _).trans ?_) (by norm_num)
  refine exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hu i hi) 2

/-- **Two-sided Chernoff bound on the cube.** Let $S$ be a finite set, let $|u_i| \le M$ for
$i \in S$ and let $t$ be real. Then
$\sum_{T \subseteq S} e^{t |\sum_{i \in S} \pm u_i|} \le 2 \cdot 2^{|S|} e^{|S| t^2 M^2/2}$,
where the sign of $u_i$ is $+$ for $i \in T$ and $-$ for $i \in S \setminus T$. -/
theorem sum_exp_abs_signSum_le (S : Finset β) (u : β → ℝ) (t M : ℝ)
    (hu : ∀ i ∈ S, |u i| ≤ M) :
    ∑ T ∈ S.powerset, exp (t * |signSum S T u|) ≤
      2 * (2 ^ #S * exp (#S * (t ^ 2 * M ^ 2 / 2))) := by
  have h1 := sum_exp_signSum_le S u t M hu
  have h2 := sum_exp_signSum_le S u (-t) M hu
  rw [neg_sq] at h2
  calc ∑ T ∈ S.powerset, exp (t * |signSum S T u|)
      ≤ ∑ T ∈ S.powerset, (exp (t * signSum S T u) + exp (-t * signSum S T u)) := by
        refine sum_le_sum fun T _ => ?_
        rcases abs_cases (signSum S T u) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
          simp only [mul_neg, neg_mul] <;>
          linarith [exp_pos (t * signSum S T u), exp_pos (-(t * signSum S T u))]
    _ = ∑ T ∈ S.powerset, exp (t * signSum S T u) +
          ∑ T ∈ S.powerset, exp (-t * signSum S T u) := sum_add_distrib
    _ ≤ _ := by linarith

/-- **Integer weights.** The weight $q_\rho(k) = (1 - \rho)[k = 0] + \frac{\rho}{3} 2^{-|k|}$ on
the integers.

Source: defined here. -/
noncomputable def intWeight (ρ : ℝ) (k : ℤ) : ℝ :=
  (if k = 0 then 1 - ρ else 0) + ρ / 3 * (1 / 2) ^ k.natAbs

/-- **Two-sided geometric series.** $\sum_{k \in \mathbb{Z}} 2^{-|k|} = 3$. -/
private theorem hasSum_half_pow_natAbs : HasSum (fun k : ℤ => ((1 : ℝ) / 2) ^ k.natAbs) 3 := by
  have h1 : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ (n : ℤ).natAbs) 2 := by
    simpa using hasSum_geometric_two
  have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by
    omega
  have h2 : HasSum (fun n : ℕ => ((1 : ℝ) / 2) ^ (-((n : ℤ) + 1)).natAbs) 1 := by
    convert hasSum_geometric_two.mul_left (1 / 2) using 1
    · funext n
      rw [e n, pow_succ]
      ring
    · norm_num
  have h := HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ((1 : ℝ) / 2) ^ k.natAbs) h1 h2
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact h

/-- **Positivity of the integer weights.** If $0 < \rho \le 1$ then $q_\rho(k) > 0$ for every
integer $k$, where $q_\rho(k) = (1 - \rho)[k = 0] + \frac{\rho}{3} 2^{-|k|}$. -/
theorem intWeight_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) (k : ℤ) : 0 < intWeight ρ k := by
  have ha : 0 ≤ (if k = 0 then 1 - ρ else 0) := by split_ifs <;> linarith
  have hb : 0 < ρ / 3 * ((1 : ℝ) / 2) ^ k.natAbs := by positivity
  rw [intWeight]
  linarith

/-- **Finite sums of the integer weights.** If $0 \le \rho \le 1$ then
$\sum_{k \in K} q_\rho(k) \le 1$ for every finite set $K$ of integers, where
$q_\rho(k) = (1 - \rho)[k = 0] + \frac{\rho}{3} 2^{-|k|}$. -/
theorem sum_intWeight_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (K : Finset ℤ) :
    ∑ k ∈ K, intWeight ρ k ≤ 1 := by
  simp only [intWeight, sum_add_distrib, ← mul_sum]
  have hA : ∑ k ∈ K, (if k = 0 then 1 - ρ else 0) ≤ 1 - ρ := by
    rw [sum_ite_eq']
    split_ifs <;> linarith
  have hB : ∑ k ∈ K, ((1 : ℝ) / 2) ^ k.natAbs ≤ 3 :=
    sum_le_hasSum K (fun _ _ => by positivity) hasSum_half_pow_natAbs
  nlinarith [mul_le_mul_of_nonneg_left hB h0]

/-- **Finite sums of product weights.** Let finitely many functions $q_j$ from the integers to
the nonnegative reals each have all finite sums at most $1$. Then
$\sum_{k \in K} \prod_j q_j(k_j) \le 1$ for every finite set $K$ of integer vectors $k$. -/
theorem sum_prod_le_one {ι : Type*} [Fintype ι] (q : ι → ℤ → ℝ) (hq0 : ∀ j k, 0 ≤ q j k)
    (hq1 : ∀ j (K : Finset ℤ), ∑ k ∈ K, q j k ≤ 1) (K : Finset (ι → ℤ)) :
    ∑ k ∈ K, ∏ j, q j (k j) ≤ 1 := by
  classical
  calc ∑ k ∈ K, ∏ j, q j (k j)
      ≤ ∑ k ∈ Fintype.piFinset (fun j => K.image (fun k => k j)), ∏ j, q j (k j) := by
        refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ =>
          prod_nonneg fun j _ => hq0 j _
        rw [Fintype.mem_piFinset]
        exact fun j => mem_image_of_mem _ hk
    _ = ∏ j, ∑ t ∈ K.image (fun k => k j), q j t := (prod_univ_sum _ _).symm
    _ ≤ 1 := prod_le_one₀ (fun j _ => sum_nonneg fun _ _ => hq0 j _) fun j _ => hq1 j _

/-- **Large fiber from an average of logarithms.** Let $f$ map a nonempty finite set $\Omega$ to a
set carrying real weights $q$, with $q(f(a)) > 0$ for $a \in \Omega$ and with sum at most $1$ over
the image of $f$. Then some $a_0 \in \Omega$ has $|\{a \in \Omega : f(a) = f(a_0)\}| \ge |\Omega|
\exp\big(\frac{1}{|\Omega|}\sum_{a \in \Omega} \log q(f(a))\big)$. -/
theorem exists_large_fiber {α γ : Type*} [DecidableEq γ] (Ω : Finset α) (hΩ : Ω.Nonempty)
    (f : α → γ) (q : γ → ℝ) (hq0 : ∀ a ∈ Ω, 0 < q (f a)) (hq1 : ∑ b ∈ Ω.image f, q b ≤ 1) :
    ∃ a₀ ∈ Ω, (#Ω : ℝ) * exp ((∑ a ∈ Ω, log (q (f a))) / #Ω) ≤ #{a ∈ Ω | f a = f a₀} := by
  obtain ⟨a₀, ha₀, hmax⟩ := exists_max_image Ω (fun a => #{a' ∈ Ω | f a' = f a}) hΩ
  refine ⟨a₀, ha₀, ?_⟩
  have hN : (0 : ℝ) < #Ω := by exact_mod_cast hΩ.card_pos
  have hF0 : 0 < #{a' ∈ Ω | f a' = f a₀} := card_pos.mpr ⟨a₀, mem_filter.mpr ⟨ha₀, rfl⟩⟩
  have hF : (0 : ℝ) < #{a' ∈ Ω | f a' = f a₀} := by exact_mod_cast hF0
  have hsum : ∑ a ∈ Ω, q (f a) ≤ #{a' ∈ Ω | f a' = f a₀} := by
    rw [sum_comp]
    calc ∑ b ∈ Ω.image f, #{a ∈ Ω | f a = b} • q b
        ≤ ∑ b ∈ Ω.image f, (#{a' ∈ Ω | f a' = f a₀} : ℝ) * q b := by
          refine sum_le_sum fun b hb => ?_
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax a ha) (hq0 a ha).le
      _ = (#{a' ∈ Ω | f a' = f a₀} : ℝ) * ∑ b ∈ Ω.image f, q b := (mul_sum _ _ _).symm
      _ ≤ (#{a' ∈ Ω | f a' = f a₀} : ℝ) * 1 := mul_le_mul_of_nonneg_left hq1 hF.le
      _ = _ := mul_one _
  have hJ : ∑ a ∈ Ω, (1 / (#Ω : ℝ)) • log (q (f a)) ≤
      log (∑ a ∈ Ω, (1 / (#Ω : ℝ)) • q (f a)) :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul, mul_one_div_cancel hN.ne'])
      (fun a ha => Set.mem_Ioi.mpr (hq0 a ha))
  simp only [smul_eq_mul, ← mul_sum] at hJ
  have hpos : 0 < 1 / (#Ω : ℝ) * ∑ a ∈ Ω, q (f a) :=
    mul_pos (by positivity) (sum_pos (fun a ha => hq0 a ha) hΩ)
  have h2 : log (1 / (#Ω : ℝ) * ∑ a ∈ Ω, q (f a)) ≤
      log ((#{a' ∈ Ω | f a' = f a₀} : ℝ) / #Ω) := by
    apply log_le_log hpos
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum hN.le
  have h3 : (∑ a ∈ Ω, log (q (f a))) / #Ω ≤ log ((#{a' ∈ Ω | f a' = f a₀} : ℝ) / #Ω) := by
    have e : (∑ a ∈ Ω, log (q (f a))) / #Ω = 1 / (#Ω : ℝ) * ∑ a ∈ Ω, log (q (f a)) := by
      rw [one_div, div_eq_inv_mul]
    rw [e]
    linarith
  have h4 := exp_le_exp.mpr h3
  rw [exp_log (by positivity), le_div_iff₀ hN] at h4
  linarith

/-- **Hamming balls.** For finite $T_0 \subseteq S$ and real $r$, at most $2^r (3/2)^{|S|}$ subsets
$T \subseteq S$ have $|T \mathbin{\Delta} T_0| < r$. -/
theorem card_symmDiff_lt_le (S T₀ : Finset β) (hT₀ : T₀ ⊆ S) (r : ℝ) :
    (#{T ∈ S.powerset | (#(T ∆ T₀) : ℝ) < r} : ℝ) ≤ exp (log 2 * r) * (3 / 2) ^ #S := by
  have h1 : #{T ∈ S.powerset | (#(T ∆ T₀) : ℝ) < r} ≤ #{D ∈ S.powerset | (#D : ℝ) < r} := by
    refine card_le_card_of_injOn (fun T => T ∆ T₀) (fun T hT => ?_) ?_
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_powerset] at hT ⊢
      exact ⟨symmDiff_subset_union.trans (union_subset hT.1 hT₀), hT.2⟩
    · intro T₁ _ T₂ _ h
      exact symmDiff_left_injective T₀ h
  have h2 : (#{D ∈ S.powerset | (#D : ℝ) < r} : ℝ) ≤
      ∑ D ∈ S.powerset, exp (log 2 * r) * ((1 / 2 : ℝ) ^ #D * 1 ^ (#S - #D)) := by
    rw [natCast_card_filter]
    refine sum_le_sum fun D _ => ?_
    split_ifs with h
    · rw [one_pow, mul_one]
      have e : (1 / 2 : ℝ) ^ #D = exp (-(log 2 * #D)) := by
        rw [← rpow_natCast, rpow_def_of_pos (by norm_num), one_div, log_inv]
        ring_nf
      rw [e, ← exp_add]
      have := mul_lt_mul_of_pos_left h (log_pos one_lt_two)
      exact one_le_exp (by linarith)
    · positivity
  rw [← mul_sum, sum_pow_mul_eq_add_pow, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h2
  calc (#{T ∈ S.powerset | (#(T ∆ T₀) : ℝ) < r} : ℝ)
      ≤ #{D ∈ S.powerset | (#D : ℝ) < r} := by exact_mod_cast h1
    _ ≤ _ := h2

end MathlibExt.Combinatorics.Discrepancy
