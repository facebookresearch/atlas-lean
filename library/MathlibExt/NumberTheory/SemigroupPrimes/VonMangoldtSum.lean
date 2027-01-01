/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import MathlibExt.NumberTheory.SemigroupPrimes.TriangleLimit

/-!
# The von Mangoldt sum over the `ℓ`-numerical semigroup of two generators

Fix a natural number `ℓ`. For coprime natural numbers `1 < c < d`, sum the von Mangoldt
function over the numbers `n = ℓcd + cx₀ + dy₀` with `ℓcd < n ≤ (ℓ+1)cd - c - d` and
natural `x₀ ≤ d`, `y₀ ≤ c`. As `c` tends to infinity, uniformly over larger coprime `d`,
this sum is asymptotic to `(cd - c - d) / 2`.

The result is Proposition 1 of Yuchen Ding and Takao Komatsu, *On a Conjecture of Ramírez
Alfonsín and Skałba, III*, INTEGERS 25 (2025), Article A51 (arXiv `2311.03997`).
This formalisation makes no claim of independence or priority.
-/

open ArithmeticFunction

namespace MetaMathlibExt

namespace SemigroupPrimes.Generators

open Chebyshev Filter Finset Topology

variable (g : Generators) (ℓ : ℕ)

/-- For coprime generators `1 < c < d`, the numbers `n = ℓcd + cx₀ + dy₀` with natural `x₀ ≤ d` and
`y₀ ≤ c` that exceed `ℓcd` and are at most `cutoff ℓ`. -/
private def translate : Finset ℕ :=
  (Ioc (ℓ * g.c * g.d) (g.cutoff ℓ)).filter
    (fun n => ∃ x₀ ≤ g.d, ∃ y₀ ≤ g.c, n = ℓ * g.c * g.d + g.c * x₀ + g.d * y₀)

private theorem selected_eq : g.selected ℓ = (g.translate ℓ).filter Nat.Prime := by
  simp only [translate, filter_filter, and_comm (b := Nat.Prime _)]
  -- The two sets have the same number of elements, so one inclusion is enough.
  refine eq_of_subset_of_card_le (fun n hn => ?_)
    (card_primes_ellNumericalSemigroup_eq g.small g.lt g.cop ℓ).ge
  have hl := g.selected_lower ℓ hn
  rw [area, ← mul_assoc] at hl
  obtain ⟨hr, hp, hk⟩ := mem_filter.mp hn
  have hu : n ≤ (ℓ + 1) * g.c * g.d - g.c - g.d := Nat.lt_succ_iff.mp (mem_range.mp hr)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hk
  obtain ⟨x, _, y, hy, h⟩ := exists_eq_of_ncard_twoGeneratorReps g.c_pos g.d_pos g.cop n _ hm
  have h' : n = ℓ * g.c * g.d + g.c * (m * g.d + x) + g.d * y := by
    zify
    rw [h]
    push_cast
    ring
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast hl, hu⟩, hp, _, ?_, y, hy.le, h'⟩
  refine Nat.le_of_mul_le_mul_left ?_ g.c_pos
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hu
  omega

private theorem sum_sub_mass_mem : (∑ n ∈ g.translate ℓ, Λ n) - mass (g.selected ℓ) ∈
    Set.Icc 0 (psi (g.cutoff ℓ) - theta (g.cutoff ℓ)) := by
  have h : mass (g.selected ℓ) = ∑ n ∈ (g.translate ℓ).filter Nat.Prime, Λ n := by
    rw [← selected_eq]
    exact sum_congr rfl fun p hp =>
      (vonMangoldt_apply_prime ((g.mem_selected ℓ).mp hp).1).symm
  rw [h, ← sum_filter_add_sum_filter_not (g.translate ℓ) Nat.Prime, add_sub_cancel_left,
    psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine ⟨sum_nonneg fun _ _ => vonMangoldt_nonneg, sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ ?_) fun _ _ _ => vonMangoldt_nonneg⟩
  exact (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))

private theorem vonMangoldt_limit : Tendsto (fun g : Generators =>
    (∑ n ∈ g.translate ℓ, Λ n) / g.area) large (𝓝 (1 / 2 : ℝ)) := by
  have hb : (fun g : Generators => (g.cutoff ℓ : ℝ)) =O[large] area :=
    Asymptotics.isBigO_of_div_tendsto_nhds
      (.of_forall fun g hg => (g.area_pos.ne' hg).elim) _ (tendsto_cutoff_ratio ℓ)
  have h := ((isLittleO_psi_sub_theta_id.comp_tendsto
    (tendsto_cutoff ℓ)).trans_isBigO hb).tendsto_div_nhds_zero
  have h' := squeeze_zero
    (fun g => div_nonneg (g.sum_sub_mass_mem ℓ).1 g.area_pos.le)
    (fun g => div_le_div_of_nonneg_right (g.sum_sub_mass_mem ℓ).2 g.area_pos.le) h
  simpa only [← add_div, sub_add_cancel, zero_add] using h'.add (triangle_limit ℓ)

end SemigroupPrimes.Generators

/-- **Weighted count of primes in the $\ell$-numerical semigroup.** For every natural number
$\ell$ and every $\varepsilon > 0$ there is a natural number $C$ such that the following holds
for all coprime natural numbers $c$ and $d$ with $C \le c < d$. For a natural number $k$ put
$g_k(c, d) = (k + 1)cd - c - d$, so that $g_0(c, d) = cd - c - d$, and let $\psi_{\ell,c,d}$ be
the sum of the von Mangoldt function $\Lambda(n)$ over the natural numbers $n$ with
$\ell cd < n \le g_\ell(c, d)$ of the form $n = \ell cd + cx_0 + dy_0$ for some natural numbers
$x_0 \le d$ and $y_0 \le c$. Then
$$
\left|\psi_{\ell,c,d} - \frac{g_0(c, d)}{2}\right| < \varepsilon \, \frac{g_0(c, d)}{2}.
$$
That is, $\psi_{\ell,c,d} \sim g_0(c, d)/2$ as $c \to \infty$, uniformly over coprime $d > c$.

Source: Yuchen Ding and Takao Komatsu, *On a Conjecture of Ramírez Alfonsín and
Skałba, III*, INTEGERS 25 (2025), Article A51, Proposition 1
(`integers-2025-A51-prop-1`), with `g_ℓ(c, d)` from equation (1). -/
public theorem vonMangoldt_sum_ellNumericalSemigroup_asymptotic (ℓ : ℕ) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ C : ℕ, ∀ c d : ℕ, C ≤ c → c < d → c.Coprime d →
      |(∑ n ∈ (Finset.Ioc (ℓ * c * d) ((ℓ + 1) * c * d - c - d)).filter
          (fun n => ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀), Λ n) -
        ((c * d - c - d : ℕ) : ℝ) / 2| < ε * (((c * d - c - d : ℕ) : ℝ) / 2) := by
  have h1 := SemigroupPrimes.Generators.vonMangoldt_limit ℓ
  have h2 := (SemigroupPrimes.Generators.tendsto_cutoff_ratio 0).div_const 2
  rw [Nat.cast_zero, zero_add] at h2
  obtain ⟨C, hC⟩ := SemigroupPrimes.Generators.uniform <|
    (h1.sub h2).abs.eventually_lt (h2.const_mul ε) (by
      rw [sub_self, abs_zero]
      positivity)
  refine ⟨max C 2, fun c d hc hcd hcop => ?_⟩
  let g : SemigroupPrimes.Generators := ⟨c, d, (le_max_right _ _).trans hc, hcd, hcop⟩
  have h := hC g ((le_max_left _ _).trans hc)
  have h0 : g.cutoff 0 = c * d - c - d := by
    rw [SemigroupPrimes.Generators.cutoff, zero_add, one_mul]
  rw [div_right_comm, ← sub_div, abs_div, abs_of_pos g.area_pos, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right g.area_pos, h0] at h
  exact h

end MetaMathlibExt
