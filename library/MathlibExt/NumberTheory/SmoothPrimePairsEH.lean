/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothPrimePairsEH.Conclusion
public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Tactic

/-!
# Prime pairs with 5-smooth difference

With shifts `0,30,…,150`, two primes at the same base point suffice. If there were
at most one, sending each translated prime back to its base point would be injective,
contradicting the strict weighted inequality.
-/

namespace MetaMathlibExt

open Finset Real Filter SmoothPrimePairsEH
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime)

namespace SmoothPrimePairsEH

variable {N W v m n : ℕ}

private theorem gap (i j : Fin 6) (h : j < i) (n : ℕ) :
    n + shift j < n + shift i ∧ n + shift i - (n + shift j) ∈ Nat.smoothNumbers 6 := by
  unfold shift
  refine ⟨by omega, Nat.mem_smoothNumbers'.mpr ?_⟩
  intro p hp hd
  rw [show n + 30 * i.val - (n + 30 * j.val) = 30 * (i.val - j.val) by omega] at hd
  rcases hp.dvd_mul.mp hd with h30 | hgap
  · rw [show 30 = 2 * 3 * 5 by decide] at h30
    rcases hp.dvd_mul.mp h30 with h6 | h5
    · rcases hp.dvd_mul.mp h6 with h2 | h3
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by decide) h2) (by decide)
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by decide) h3) (by decide)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by decide) h5) (by decide)
  · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hgap) (by omega)

private theorem same_weight (W v : ℕ) (i : Fin 6) (hn : shift i ≤ m) (hp : m.Prime)
    (hX : radius N < N) (hm : N ≤ m) :
    weight W v (radius N) (univ.erase i) (shift i) m =
      weight W v (radius N) univ 0 (m - shift i) := by
  have he (a p : ℕ) : m ≡ a + shift i [MOD p] ↔ m - shift i ≡ a [MOD p] := by
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel' (shift i) (by rwa [Nat.sub_add_cancel hn])
    · intro h
      simpa only [Nat.sub_add_cancel hn] using h.add_right (shift i)
  rw [weight, weight, Nat.add_zero]
  congr 1
  · exact if_congr (he v W) rfl rfl
  congr 1
  unfold amplitude
  apply sum_congr rfl
  intro d hd
  congr 1
  apply prod_congr rfl
  intro p hpd
  have hd' := (mem_reduced.mp (mem_filter.mp hd).1).2.1
  have hlt : p < m := Nat.cast_lt (α := ℝ) |>.mp <| lt_of_le_of_lt
    (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hpd)) (hd'.trans_lt
      (hX.trans_le (Nat.cast_le.mpr hm)))
  have hnd : ¬p ∣ m := fun h => Nat.not_prime_of_dvd_of_lt h
    (Nat.prime_of_mem_primeFactors hpd).two_le hlt hp
  have hh (j : Fin 6) : m + shift j ≡ shift i [MOD p] ↔
      m - shift i + shift j ≡ 0 [MOD p] := by
    rw [show m + shift j = m - shift i + shift j + shift i by omega,
      Nat.add_modEq_right_iff, Nat.modEq_zero_iff_dvd]
  congr 1
  unfold hit
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, mem_univ _, (hh j).mp hj⟩
  · rintro ⟨j, hj, h⟩
    have h' := (hh j).mpr h
    refine ⟨j, mem_erase.mpr ⟨?_, hj⟩, h'⟩
    intro hji
    subst j
    exact hnd (Nat.add_modEq_right_iff.mp h')

private theorem at_most_one (W v : ℕ) (hN : 150 ≤ N) (hX : radius N < N)
    (h : ∀ n ∈ Icc (N - 150) (2 * N), ∀ i j : Fin 6,
      (n + shift i).Prime → (n + shift j).Prime → i = j) :
    (∑ i : Fin 6, ∑ m ∈ Icc N (2 * N) with m.Prime,
      vonMangoldt m * weight W v (radius N) (univ.erase i) (shift i) m) ≤
      log (2 * N) * ∑ n ∈ Icc (N - 150) (2 * N), weight W v (radius N) univ 0 n := by
  let T := (Icc N (2 * N)).filter Nat.Prime
  let A := (univ : Finset (Fin 6)) ×ˢ T
  let f (z : Fin 6 × ℕ) := z.2 - shift z.1
  have hf (z) (hz : z ∈ A) : f z ∈ Icc (N - 150) (2 * N) ∧ f z + shift z.1 = z.2 := by
    obtain ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp (mem_product.mp hz).2).1
    dsimp only [f, shift]
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hi : Set.InjOn f ↑A := by
    intro y hy z hz he
    obtain ⟨hu, hy'⟩ := hf y hy
    have hz' := (hf z hz).2
    rw [← he] at hz'
    have heq := h (f y) hu y.1 z.1 (by rw [hy']; exact (mem_filter.mp (mem_product.mp hy).2).2)
      (by rw [hz']; exact (mem_filter.mp (mem_product.mp hz).2).2)
    exact Prod.ext heq (by rw [← hy', ← hz', heq])
  have hn0 (a : ℕ) : 0 ≤ weight W v (radius N) univ 0 a :=
    mul_nonneg (by unfold residue; split <;> norm_num) (sq_nonneg _)
  have hlog : 0 ≤ log (2 * N) := log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  rw [Finset.mul_sum]
  apply le_trans (b := ∑ z ∈ A, vonMangoldt z.2 *
    weight W v (radius N) (univ.erase z.1) (shift z.1) z.2) (by unfold A; rw [sum_product])
  refine sum_le_sum_of_injOn f hi ?_ ?_ (fun _ _ _ => mul_nonneg hlog (hn0 _))
  · intro n hn
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
    exact (hf z hz).1
  · intro z hz
    obtain ⟨hm, hp⟩ := mem_filter.mp (mem_product.mp hz).2
    obtain ⟨hm, hle⟩ := mem_Icc.mp hm
    rw [same_weight W v z.1 (by unfold shift; omega) hp hX hm, vonMangoldt_apply_prime hp]
    exact mul_le_mul_of_nonneg_right (log_le_log (by exact_mod_cast hp.pos)
      (by exact_mod_cast hle)) (hn0 _)

private theorem unbounded (H : Presieve W v)
    (h : WantedExt.NumberTheory.Polymath8b.ElliottHalberstam)
    (B : ℕ) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ p - q ∈ Nat.smoothNumbers 6 ∧ B < q := by
  obtain ⟨N, hN, hn⟩ := ((positive H h).and (eventually_gt_atTop (B + 150))).exists
  have hx : radius N < N := rpow_lt_self_of_one_lt
    (by exact_mod_cast (show 1 < N by omega)) (by norm_num)
  have hh := mt (at_most_one W v (by omega : 150 ≤ N) hx) (not_le.mpr hN)
  push Not at hh
  obtain ⟨n, hn', i, j, hi, hj, hne⟩ := hh
  have hb := (mem_Icc.mp hn').1
  rcases lt_or_gt_of_ne hne with hij | hji
  · obtain ⟨hlt, hs⟩ := gap j i hij n
    exact ⟨_, _, hj, hi, hlt, hs, by omega⟩
  · obtain ⟨hlt, hs⟩ := gap i j hji n
    exact ⟨_, _, hi, hj, hlt, hs, by omega⟩

end SmoothPrimePairsEH

/-- **Prime pairs with $5$-smooth difference under Elliott–Halberstam.** If the
Elliott–Halberstam conjecture holds, then there are infinitely many pairs of primes $p > q$ such
that every prime factor of $p - q$ is at most $5$.

Source: Carol Wu, *On Smooth Gaps between Primes Using the Maynard-Tao Sieve*,
INTEGERS 25 (2025), Article A44, Theorem 4 (`integers-2025-A44-thm-4`). -/
public theorem infinite_prime_pairs_smooth_5_gap_of_elliottHalberstam :
    WantedExt.NumberTheory.Polymath8b.ElliottHalberstam →
    {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.2 < pq.1 ∧
      pq.1 - pq.2 ∈ Nat.smoothNumbers 6}.Infinite := by
  intro h hfin
  obtain ⟨W, v, H⟩ := exists_presieve
  obtain ⟨B, hB⟩ := (hfin.image Prod.snd).bddAbove
  obtain ⟨p, q, hp, hq, hlt, hs, hb⟩ := unbounded H h B
  exact hb.not_ge (hB (Set.mem_image_of_mem Prod.snd
    (show (p, q) ∈ {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.2 < pq.1 ∧
      pq.1 - pq.2 ∈ Nat.smoothNumbers 6} from ⟨hp, hq, hlt, hs⟩)))

end MetaMathlibExt
