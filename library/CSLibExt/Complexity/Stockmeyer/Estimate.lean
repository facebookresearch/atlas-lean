/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AffineHashGF2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The approximate-counting estimator and its error probability

For a set $S$ of bit vectors of length $m$, an affine hash $(A, b)$ and a threshold $T$, the
estimator reads the capped bucket sizes $t_k = \min(c_k, T + 1)$, where $c_k$ is the number of
elements of $S$ whose first $k$ hash bits vanish, takes the least level $k \le m$ with
$t_k \le T$ and outputs $t_k \cdot 2^k$ (and $0$ if there is no such level). With
$T = 100 n^2$, the estimate lies within a factor $1 + 1/n$ of $|S|$ for at least two thirds of the
hashes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.Stockmeyer

open MetaMathlibExt.AffineHashGF2

/-- **Level chosen by the approximate-counting estimator.** For a threshold $T$, a top level $m$
and capped counts $t : \mathbb{N} \to \mathbb{N}$, the pair $(k, t_k)$ for the least $k \le m$ with
$t_k \le T$, and $(0, 0)$ if there is none. -/
def pick (T m : ℕ) (t : ℕ → ℕ) : ℕ × ℕ :=
  (((List.range (m + 1)).map fun k => (k, t k)).find? fun q => decide (q.2 ≤ T)).getD (0, 0)

/-- **The approximate-counting estimate.** For a threshold $T$, a top level $m$ and capped counts
$t$, the number $t_k \cdot 2^k$, where $(k, t_k)$ is the chosen level and its count. -/
def estimateOf (T m : ℕ) (t : ℕ → ℕ) : ℕ := (pick T m t).2 * 2 ^ (pick T m t).1

-- The first entry of the mapped range whose count is at most `T` comes no later than any
-- given entry with that property.
private theorem find?_spec (T : ℕ) (t : ℕ → ℕ) :
    ∀ m k, k ≤ m → t k ≤ T → ∃ j ≤ k,
      ((List.range (m + 1)).map fun k => (k, t k)).find? (fun q => decide (q.2 ≤ T)) =
        some (j, t j) ∧ t j ≤ T := by
  intro m
  induction m with
  | zero =>
    intro k hk ht
    obtain rfl : k = 0 := by omega
    exact ⟨0, le_rfl, by simp [List.range_succ, ht], ht⟩
  | succ m ih =>
    intro k hk ht
    rw [List.range_succ, List.map_append, List.find?_append]
    by_cases hkm : k ≤ m
    · obtain ⟨j, hj, hfind, htj⟩ := ih k hkm ht
      exact ⟨j, hj, by rw [hfind]; rfl, htj⟩
    · obtain rfl : k = m + 1 := by omega
      cases hfind :
          ((List.range (m + 1)).map fun k => (k, t k)).find? (fun q => decide (q.2 ≤ T)) with
      | none => exact ⟨m + 1, le_rfl, by simp [ht], ht⟩
      | some q =>
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
        have hp := List.find?_some hfind
        have ha' := List.mem_range.mp ha
        exact ⟨a, by omega, rfl, by simpa using hp⟩

-- If some level up to `m` has count at most `T`, the chosen level is no later and has count at
-- most `T`.
private theorem pick_spec {T m k : ℕ} (t : ℕ → ℕ) (hk : k ≤ m) (ht : t k ≤ T) :
    ∃ j ≤ k, pick T m t = (j, t j) ∧ t j ≤ T := by
  obtain ⟨j, hj, hfind, htj⟩ := find?_spec T t m k hk ht
  exact ⟨j, hj, by rw [pick, hfind]; rfl, htj⟩

-- The bucket at level zero is the whole set.
private theorem bucket_zero {m : ℕ} (S : Finset (Fin m → Bool)) (A : Fin m → Fin m → Bool)
    (b : Fin m → Bool) : bucket S A b 0 = S := by
  simp [bucket]

private theorem sum_range_two_pow (K : ℕ) : ∑ k ∈ Finset.range K, (2 : ℚ) ^ k = 2 ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem div_bound {x f p e M : ℚ} (hf : 0 < f) (hp : 0 < p) (he : 0 < e)
    (h : x * (e * (f / p)) ^ 2 ≤ M * (f / p)) : x ≤ M / e ^ 2 / f * p := by
  have hu : 0 < f / p := div_pos hf hp
  have h1 : x * (e ^ 2 * (f / p)) ≤ M := by
    have h' : x * (e ^ 2 * (f / p)) * (f / p) ≤ M * (f / p) := by
      calc x * (e ^ 2 * (f / p)) * (f / p) = x * (e * (f / p)) ^ 2 := by ring
        _ ≤ M * (f / p) := h
    exact le_of_mul_le_mul_right h' hu
  have hfp : f / p * p = f := div_mul_cancel₀ f hp.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hf, div_mul_eq_mul_div, le_div_iff₀ (pow_pos he 2)]
  calc x * f * e ^ 2 = x * (e ^ 2 * (f / p)) * p := by
        rw [mul_assoc x (e ^ 2 * (f / p)) p, mul_assoc (e ^ 2) (f / p) p, hfp]
        ring
    _ ≤ M * p := mul_le_mul_of_nonneg_right h1 hp.le

-- If every count up to level `k0` is within a factor $1 \pm 1/(2n)$ of its mean, and the mean
-- at `k0` is at most `T / 2`, the estimate is within a factor $1 + 1/n$ of `f`.
private theorem estimate_good {T m k0 n f : ℕ} (c : ℕ → ℕ) (hn : 1 ≤ n) (hk0 : k0 ≤ m)
    (hf : 2 * f ≤ T * 2 ^ k0)
    (hc : ∀ k ≤ k0, |(c k : ℚ) - f / 2 ^ k| < 1 / (2 * n) * (f / 2 ^ k)) :
    (f : ℚ) / (1 + 1 / n) ≤ estimateOf T m (fun k => min (c k) (T + 1)) ∧
      (estimateOf T m (fun k => min (c k) (T + 1)) : ℚ) ≤ f * (1 + 1 / n) := by
  have hnq : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℚ) < n := by linarith
  have hf0 : (0 : ℚ) ≤ f := Nat.cast_nonneg _
  have hε : 1 / (2 * (n : ℚ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hck0 : c k0 ≤ T := by
    have h1 := (abs_lt.mp (hc k0 le_rfl)).2
    have h2 : (f : ℚ) / 2 ^ k0 ≤ T / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 * f : ℚ) ≤ T * 2 ^ k0 := by exact_mod_cast hf
      linarith
    have h4 : 1 / (2 * (n : ℚ)) * (f / 2 ^ k0) ≤ 1 / 2 * (f / 2 ^ k0) :=
      mul_le_mul_of_nonneg_right hε (by positivity)
    have hT0 : (0 : ℚ) ≤ T := Nat.cast_nonneg _
    have h3 : (c k0 : ℚ) < T + 1 := by linarith
    have : c k0 < T + 1 := by exact_mod_cast h3
    omega
  obtain ⟨j, hj, hpick, htj⟩ :=
    pick_spec (T := T) (m := m) (fun k => min (c k) (T + 1)) hk0
      (show min (c k0) (T + 1) ≤ T by rw [min_eq_left (by omega)]; exact hck0)
  have hcj : c j ≤ T := by
    rcases min_le_iff.mp htj with h | h
    · exact h
    · omega
  have hE : estimateOf T m (fun k => min (c k) (T + 1)) = c j * 2 ^ j := by
    simp only [estimateOf, hpick, min_eq_left (show c j ≤ T + 1 by omega)]
  rw [hE]
  push_cast
  have h := hc j (by omega)
  have hpow : (0 : ℚ) < 2 ^ j := by positivity
  rw [show (c j : ℚ) - f / 2 ^ j = (c j * 2 ^ j - f) / 2 ^ j by field_simp,
    show 1 / (2 * (n : ℚ)) * (f / 2 ^ j) = 1 / (2 * n) * f / 2 ^ j by ring, abs_div,
    abs_of_pos hpow, div_lt_div_iff_of_pos_right hpow] at h
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  have hεn : 1 / (2 * (n : ℚ)) * f ≤ f * (1 / n) := by
    rw [mul_comm (1 / (2 * (n : ℚ)))]
    refine mul_le_mul_of_nonneg_left ?_ hf0
    apply one_div_le_one_div_of_le hnpos
    linarith
  have ha0 : (0 : ℚ) ≤ 1 / n := by positivity
  have ha1 : (1 : ℚ) / n ≤ 1 := by rw [div_le_one₀ hnpos]; exact hnq
  have hkey : (f : ℚ) / (1 + 1 / n) ≤ f - 1 / (2 * n) * f := by
    rw [div_le_iff₀ (by positivity), show 1 / (2 * (n : ℚ)) = 1 / n / 2 by ring]
    nlinarith [mul_nonneg hf0 (mul_nonneg ha0 (sub_nonneg.2 ha1))]
  constructor
  · linarith
  · linarith

-- The final count: with $100 n^2 2^K < 4 f$, three times the sum of the bounds
-- $2^M \cdot 4 n^2 2^k / f$ over $k \le K$ is at most $2^M$.
private theorem sum_bound {K M n f : ℕ} (g : ℕ → ℕ) (hf : 0 < f)
    (hK : 100 * n ^ 2 * 2 ^ K < 4 * f)
    (hg : ∀ k ∈ Finset.range (K + 1), (g k : ℚ) ≤ 2 ^ M * (4 * n ^ 2) / f * 2 ^ k) :
    3 * ∑ k ∈ Finset.range (K + 1), g k ≤ 2 ^ M := by
  have hfq : (0 : ℚ) < f := by exact_mod_cast hf
  have hKq : (100 * n ^ 2 * 2 ^ K : ℚ) < 4 * f := by exact_mod_cast hK
  have hX : (0 : ℚ) ≤ n ^ 2 * 2 ^ K := by positivity
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  calc 3 * ∑ k ∈ Finset.range (K + 1), (g k : ℚ)
      ≤ 3 * ∑ k ∈ Finset.range (K + 1), (2 ^ M * (4 * n ^ 2) / f * 2 ^ k : ℚ) := by
        gcongr with k hk
        exact hg k hk
    _ = 3 * (2 ^ M * (4 * n ^ 2) / f * (2 ^ (K + 1) - 1)) := by
        rw [← Finset.mul_sum, sum_range_two_pow]
    _ ≤ 3 * (2 ^ M * (4 * n ^ 2) / f * 2 ^ (K + 1)) := by
        gcongr
        linarith
    _ = 2 ^ M * (24 * (n ^ 2 * 2 ^ K) / f) := by ring
    _ ≤ 2 ^ M := by
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one₀ hfq]
        linarith

/-- **Error probability of the approximate-counting estimate.** Let $S$ be a set of bit vectors of
length $m$, let $n \ge 1$ and put $T = 100 n^2$. For at most a third of the affine hashes
$(A, b)$, the estimate computed from the capped bucket sizes $\min(c_k, T + 1)$ fails to satisfy
$|S|/(1 + 1/n) \le E \le |S| \cdot (1 + 1/n)$. -/
theorem three_mul_card_bad_le {m : ℕ} (S : Finset (Fin m → Bool)) {n : ℕ} (hn : 1 ≤ n) :
    3 * (Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
      ¬ ((S.card : ℚ) / (1 + 1 / (n : ℚ)) ≤ (estimateOf (100 * n ^ 2) m
            (fun k => min (bucket S Ab.1 Ab.2 k).card (100 * n ^ 2 + 1)) : ℚ) ∧
        (estimateOf (100 * n ^ 2) m
            (fun k => min (bucket S Ab.1 Ab.2 k).card (100 * n ^ 2 + 1)) : ℚ) ≤
          (S.card : ℚ) * (1 + 1 / (n : ℚ)))).card ≤ 2 ^ (m * m + m) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 100 * n ^ 2 := ⟨_, rfl⟩
  rw [← hT]
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  have h2T : 2 ≤ T := by omega
  by_cases hsmall : 2 * S.card ≤ T
  · -- Small sets: the estimate is exact.
    have hfT : S.card ≤ T := by omega
    refine le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card (t := ∅) ?_)) (by simp)
    intro Ab hAb
    rw [Finset.mem_filter] at hAb
    exfalso
    apply hAb.2
    have h0 := bucket_zero S Ab.1 Ab.2
    obtain ⟨j, hj, hpick, -⟩ :=
      pick_spec (T := T) (m := m) (fun k => min (bucket S Ab.1 Ab.2 k).card (T + 1))
        (Nat.zero_le m) (by simp only [h0, min_eq_left (show S.card ≤ T + 1 by omega)]; exact hfT)
    obtain rfl : j = 0 := by omega
    have hE : estimateOf T m (fun k => min (bucket S Ab.1 Ab.2 k).card (T + 1)) = S.card := by
      simp [estimateOf, hpick, h0, min_eq_left (show S.card ≤ T + 1 by omega)]
    rw [hE]
    have h1 : (1 : ℚ) ≤ 1 + 1 / n := by
      have : (0 : ℚ) ≤ 1 / n := by positivity
      linarith
    exact ⟨div_le_self (Nat.cast_nonneg _) h1, le_mul_of_one_le_right (Nat.cast_nonneg _) h1⟩
  · -- Large sets: a union bound over the levels up to the first one with mean at most `T / 2`.
    rw [not_le] at hsmall
    have hfpos : 0 < S.card := by omega
    have hfq : (0 : ℚ) < S.card := by exact_mod_cast hfpos
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hεpos : (0 : ℚ) < 1 / (2 * n) := div_pos one_pos (by linarith)
    have hcard : S.card ≤ 2 ^ m := by
      simpa [Fintype.card_fun] using S.card_le_univ
    have hm : 2 * S.card ≤ T * 2 ^ m := by
      have : 2 * 2 ^ m ≤ T * 2 ^ m := Nat.mul_le_mul_right _ h2T
      omega
    have hex : ∃ k, 2 * S.card ≤ T * 2 ^ k := ⟨m, hm⟩
    obtain ⟨k0, hk0, hk0min⟩ : ∃ k0, 2 * S.card ≤ T * 2 ^ k0 ∧
        ∀ k < k0, ¬ 2 * S.card ≤ T * 2 ^ k :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
    have hk0m : k0 ≤ m := by
      by_contra h
      exact hk0min m (by omega) hm
    have hk0pos : 0 < k0 := by
      by_contra h
      obtain rfl : k0 = 0 := by omega
      rw [pow_zero, mul_one] at hk0
      omega
    have hk0lt : 100 * n ^ 2 * 2 ^ k0 < 4 * S.card := by
      have h1 := hk0min (k0 - 1) (by omega)
      have h2 : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [← hT, h2, mul_left_comm]
      omega
    refine le_trans (Nat.mul_le_mul_left 3 (Finset.card_le_card
      (t := (Finset.range (k0 + 1)).biUnion fun k =>
        Finset.univ.filter fun Ab : (Fin m → Fin m → Bool) × (Fin m → Bool) =>
          1 / (2 * (n : ℚ)) * ((S.card : ℚ) / 2 ^ k) ≤
            |((bucket S Ab.1 Ab.2 k).card : ℚ) - (S.card : ℚ) / 2 ^ k|) ?_)) ?_
    · intro Ab hAb
      rw [Finset.mem_filter] at hAb
      by_contra hnot
      apply hAb.2
      refine estimate_good (fun k => (bucket S Ab.1 Ab.2 k).card) hn hk0m hk0 ?_
      intro k hk
      by_contra hk'
      exact hnot (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hk'⟩⟩)
    refine le_trans (Nat.mul_le_mul_left 3 Finset.card_biUnion_le) ?_
    refine sum_bound _ hfpos hk0lt ?_
    intro k hk
    have hkm : k ≤ m := by
      have := Finset.mem_range.mp hk
      omega
    have hu : (0 : ℚ) < S.card / 2 ^ k := div_pos hfq (by positivity)
    have h := div_bound hfq (by positivity) hεpos (card_bad_bucket_le S hkm (mul_pos hεpos hu))
    have he2 : (1 / (2 * (n : ℚ))) ^ 2 = 1 / (4 * n ^ 2) := by
      rw [div_pow, one_pow, mul_pow]
      norm_num
    rwa [he2, div_div_eq_mul_div, div_one] at h

end MetaMathlibExt.Complexity.Stockmeyer
