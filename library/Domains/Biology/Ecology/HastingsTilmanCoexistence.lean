/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HastingsTilman
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coexistence in the Hastings–Tilman competition–colonization model

In the Hastings–Tilman model, the occupancies at an equilibrium with all species present are
determined one after the other, from the strongest competitor to the weakest. This gives the
inequalities under which `n` ranked species coexist, and the colonization rate above which a second
species coexists with a stronger one.

## Main results

* `Domains.Biology.Ecology.HastingsTilman.hierarchical_coexistence`: the recursion for the
  equilibrium with all species present, the inequalities under which its solution is positive, and
  the coexistence threshold of two species.

## Implementation notes

* Species are indexed by `Fin n`, as in the model: index `i` is the species $i + 1$ of the
  docstrings, and an empty sum is `0`, so the first step of the recursion is its case `k = 0`.
-/

public section

namespace Domains.Biology.Ecology.HastingsTilman

open Finset WantedExt.Biology.HastingsTilmanWanted

section Recursion

variable {n : ℕ} {c m : Fin n → ℝ}

/-- The solution of the recursion, computed from the strongest species down. -/
private noncomputable def candidate (c m : Fin n → ℝ) (k : Fin n) : ℝ :=
  1 - m k / c k - ∑ j : Iio k, candidate c m j.1 * (1 + c j.1 / c k)
termination_by k
decreasing_by exact Fin.lt_def.1 (mem_Iio.1 j.2)

private theorem candidate_eq (c m : Fin n → ℝ) (k : Fin n) :
    candidate c m k = 1 - m k / c k - ∑ j ∈ Iio k, candidate c m j * (1 + c j / c k) := by
  rw [candidate, sum_coe_sort (Iio k) fun j => candidate c m j * (1 + c j / c k)]

private theorem recursion_iff_eq_candidate (r : Fin n → ℝ) :
    (∀ k, r k = 1 - m k / c k - ∑ j ∈ Iio k, r j * (1 + c j / c k)) ↔ r = candidate c m := by
  refine ⟨fun h => funext fun k => ?_, fun h k => h ▸ candidate_eq c m k⟩
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [h k, candidate_eq c m k]
    congr 1
    exact sum_congr rfl fun j hj => by rw [ih j (mem_Iio.1 hj)]

/-- The recursion at `k`, multiplied by `c k`. -/
private theorem recursion_iff (hc : ∀ i, 0 < c i) (r : Fin n → ℝ) (k : Fin n) :
    r k = 1 - m k / c k - ∑ j ∈ Iio k, r j * (1 + c j / c k) ↔
      c k * r k = c k * (1 - ∑ j ∈ Iio k, r j) - (m k + ∑ j ∈ Iio k, c j * r j) := by
  have hk := (hc k).ne'
  have h : ∑ j ∈ Iio k, r j * (1 + c j / c k) =
      ∑ j ∈ Iio k, r j + (∑ j ∈ Iio k, c j * r j) / c k := by
    rw [sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h, ← mul_right_inj' hk]
  field_simp
  constructor <;> intro e <;> linarith

private theorem field_apply {hn : 1 ≤ n} {hc : ∀ i, 0 < c i} {hm : ∀ i, 0 < m i}
    (p : Occupancy n) (k : Fin n) :
    (hastingsTilman n hn c m hc hm).val p k =
      p.val k * (c k * (1 - ∑ j ∈ Iio k, p.val j) - (m k + ∑ j ∈ Iio k, c j * p.val j)
        - c k * p.val k) := by
  rw [(hastingsTilman n hn c m hc hm).2, ← sum_Iio_add_eq_sum_Iic]
  ring

private theorem field_eq_zero_iff {hn : 1 ≤ n} {hc : ∀ i, 0 < c i} {hm : ∀ i, 0 < m i}
    {p : Occupancy n} (hp : ∀ k, 0 < p.val k) :
    (hastingsTilman n hn c m hc hm).val p = 0 ↔ p.val = candidate c m := by
  rw [← recursion_iff_eq_candidate, funext_iff]
  refine forall_congr' fun k => ?_
  rw [recursion_iff hc, field_apply, Pi.zero_apply, mul_eq_zero, or_iff_right (hp k).ne',
    sub_eq_zero, eq_comm]

private theorem candidate_pos_iff (hc : ∀ i, 0 < c i) (k : Fin n) :
    0 < candidate c m k ↔
      m k + ∑ j ∈ Iio k, c j * candidate c m j < c k * (1 - ∑ j ∈ Iio k, candidate c m j) := by
  rw [← mul_pos_iff_of_pos_left (hc k), (recursion_iff hc _ k).1 (candidate_eq c m k), sub_pos]

private theorem forall_candidate_pos_iff (hn : 1 ≤ n) (hc : ∀ i, 0 < c i) :
    (∀ k, 0 < candidate c m k) ↔ m ⟨0, hn⟩ < c ⟨0, hn⟩ ∧ ∀ k, ⟨0, hn⟩ < k →
      m k + ∑ j ∈ Iio k, c j * candidate c m j < c k * (1 - ∑ j ∈ Iio k, candidate c m j) := by
  have h0 : 0 < candidate c m ⟨0, hn⟩ ↔ m ⟨0, hn⟩ < c ⟨0, hn⟩ := by
    have h : Iio (⟨0, hn⟩ : Fin n) = ∅ := by ext j; simp [Fin.lt_def]
    simp [candidate_pos_iff hc, h]
  refine ⟨fun h => ⟨h0.1 (h _), fun k _ => (candidate_pos_iff hc k).1 (h k)⟩, fun h k => ?_⟩
  rcases (show (⟨0, hn⟩ : Fin n) ≤ k from Nat.zero_le _).eq_or_lt with rfl | hk
  · exact h0.2 h.1
  · exact (candidate_pos_iff hc k).2 (h.2 k hk)

private theorem sum_candidate_lt_one (hn : 1 ≤ n) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i)
    (h : ∀ k, 0 < candidate c m k) : ∑ k, candidate c m k < 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := (recursion_iff hc _ (Fin.last n)).1 (candidate_eq c m (Fin.last n))
  have hs := sum_Iio_add_eq_sum_Iic (f := candidate c m) (Fin.last n)
  rw [← Fin.top_eq_last, Iic_top, Fin.top_eq_last] at hs
  have h0 : 0 < m (Fin.last n) + ∑ j ∈ Iio (Fin.last n), c j * candidate c m j :=
    add_pos_of_pos_of_nonneg (hm _) (sum_nonneg fun j _ => (mul_pos (hc j) (h j)).le)
  rw [← hs]
  nlinarith [hc (Fin.last n)]

/-- A positive equilibrium exists, and is then unique, exactly when the candidate is positive. -/
private theorem existsUnique_iff {hn : 1 ≤ n} {hc : ∀ i, 0 < c i} {hm : ∀ i, 0 < m i} :
    (∃! p : Occupancy n, (∀ k, 0 < p.val k) ∧ (hastingsTilman n hn c m hc hm).val p = 0) ↔
      ∀ k, 0 < candidate c m k := by
  refine ⟨fun ⟨p, ⟨hp, he⟩, _⟩ => (field_eq_zero_iff hp).1 he ▸ hp, fun h => ?_⟩
  have h1 := sum_candidate_lt_one hn hc hm h
  have hle k : candidate c m k ≤ ∑ j, candidate c m j :=
    single_le_sum (fun j _ => (h j).le) (mem_univ k)
  exact ⟨⟨candidate c m, fun k => ⟨(h k).le, (hle k).trans h1.le⟩, h1.le⟩,
    ⟨h, (field_eq_zero_iff h).2 rfl⟩, fun p hp => Subtype.ext ((field_eq_zero_iff hp.1).1 hp.2)⟩

end Recursion

/-- **Hierarchical coexistence and the two-species competition–colonization threshold.** Consider
the Hastings–Tilman metacommunity `hastingsTilman` of $n \ge 1$ species, ranked from the strongest
competitor to the weakest, with colonization rates $c_i > 0$ and extinction rates $m_i > 0$. An
*equilibrium* is a point of the simplex $\Delta = \{p \in [0, 1]^n : \sum_i p_i \le 1\}$ at which
the vector field of the model vanishes, and it is *positive* if $p_k > 0$ for every $k$.

1. **Recursive positive equilibrium.** The dynamics of species $i$ depend only on
   $p_1, \dots, p_i$. The recursion

   $$p_1^* = 1 - \frac{m_1}{c_1}, \qquad p_k^* = 1 - \frac{m_k}{c_k}
     - \sum_{j=1}^{k-1} p_j^* \left(1 + \frac{c_j}{c_k}\right) \qquad (k = 2, \dots, n)$$

   has exactly one solution $p^* = (p_1^*, \dots, p_n^*) \in \mathbb{R}^n$, and it is the unique
   candidate for a positive equilibrium: a point $p \in \Delta$ with $p_k > 0$ for all $k$ is an
   equilibrium if and only if $p = p^*$. It satisfies $p_k^* > 0$ for all $k$ if and only if
   $c_1 > m_1$ and each subsequent species satisfies the invasion inequality

   $$c_k \left(1 - \sum_{j=1}^{k-1} p_j^*\right) > m_k + \sum_{j=1}^{k-1} c_j p_j^*
     \qquad (k = 2, \dots, n).$$

   In that case $\sum_{k=1}^n p_k^* < 1$, so $p^*$ is an interior point of $\Delta$.

2. **Two-species trade-off threshold ($n = 2$).** Suppose that $c_1 > m_1$. The invasion inequality
   of species $2$ holds if and only if

   $$c_2 > \frac{c_1 (c_1 + m_2 - m_1)}{m_1},$$

   and there is a unique positive equilibrium if and only if the same inequality holds. Every
   positive equilibrium is $(p_1^*, p_2^*)$. For equal mortality $m_1 = m_2 = m$ the threshold
   simplifies to $c_2 > c_1^2 / m$, and $p_2^* = m / c_1 - c_1 / c_2$, which is positive when the
   threshold holds.

Source: D. Tilman, "Competition and Biodiversity in Spatially Structured Habitats", *Ecology* 75(1)
(1994), 2–16, Eqs. (4.2)–(4.3) and (7), https://doi.org/10.2307/1939377. -/
theorem hierarchical_coexistence :
    (∀ (n : ℕ) (hn : 1 ≤ n) (c m : Fin n → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i),
      let F := (hastingsTilman n hn c m hc hm).val
      (∀ (p p' : Occupancy n) (k : Fin n), (∀ j ≤ k, p.val j = p'.val j) → F p k = F p' k) ∧
      ∃ q : Fin n → ℝ,
        (∀ r : Fin n → ℝ,
          (∀ k, r k = 1 - m k / c k - ∑ j ∈ Iio k, r j * (1 + c j / c k)) ↔ r = q) ∧
        (∀ p : Occupancy n, (∀ k, 0 < p.val k) → (F p = 0 ↔ p.val = q)) ∧
        ((∀ k, 0 < q k) ↔ m ⟨0, hn⟩ < c ⟨0, hn⟩ ∧ ∀ k, ⟨0, hn⟩ < k →
          m k + ∑ j ∈ Iio k, c j * q j < c k * (1 - ∑ j ∈ Iio k, q j)) ∧
        ((∀ k, 0 < q k) → ∑ k, q k < 1)) ∧
    ∀ (c m : Fin 2 → ℝ) (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i), m 0 < c 0 →
      let F := (hastingsTilman 2 one_le_two c m hc hm).val
      let p₁ := 1 - m 0 / c 0
      let p₂ := 1 - m 1 / c 1 - p₁ * (1 + c 0 / c 1)
      let θ := c 0 * (c 0 + m 1 - m 0) / m 0
      (m 1 + c 0 * p₁ < c 1 * (1 - p₁) ↔ θ < c 1) ∧
      ((∃! p : Occupancy 2, (∀ k, 0 < p.val k) ∧ F p = 0) ↔ θ < c 1) ∧
      (∀ p : Occupancy 2, (∀ k, 0 < p.val k) → F p = 0 → p.val 0 = p₁ ∧ p.val 1 = p₂) ∧
      (m 0 = m 1 → θ = c 0 ^ 2 / m 0 ∧ p₂ = m 0 / c 0 - c 0 / c 1 ∧
        (c 0 ^ 2 / m 0 < c 1 → 0 < m 0 / c 0 - c 0 / c 1)) := by
  refine ⟨fun n hn c m hc hm => ⟨fun p p' k h => ?_, candidate c m, recursion_iff_eq_candidate,
    fun p => field_eq_zero_iff, forall_candidate_pos_iff hn hc, sum_candidate_lt_one hn hc hm⟩,
    fun c m hc hm h0 => ?_⟩
  · have h1 : ∑ j ∈ Iio k, p.val j = ∑ j ∈ Iio k, p'.val j :=
      sum_congr rfl fun j hj => h j (mem_Iio.1 hj).le
    have h2 : ∑ j ∈ Iio k, c j * p.val j = ∑ j ∈ Iio k, c j * p'.val j :=
      sum_congr rfl fun j hj => by rw [h j (mem_Iio.1 hj).le]
    simp only [field_apply, h1, h2, h k le_rfl]
  have hc0 := (hc 0).ne'
  have hc1 := (hc 1).ne'
  have hI : Iio (1 : Fin 2) = {0} := by decide
  have e0 : candidate c m 0 = 1 - m 0 / c 0 := by
    rw [candidate_eq, show Iio (0 : Fin 2) = ∅ by decide, sum_empty, sub_zero]
  have e1 : candidate c m 1 = 1 - m 1 / c 1 - (1 - m 0 / c 0) * (1 + c 0 / c 1) := by
    rw [candidate_eq, hI, sum_singleton, e0]
  have hθ : m 1 + c 0 * (1 - m 0 / c 0) < c 1 * (1 - (1 - m 0 / c 0)) ↔
      c 0 * (c 0 + m 1 - m 0) / m 0 < c 1 := by
    have h1 : m 1 + c 0 * (1 - m 0 / c 0) = c 0 + m 1 - m 0 := by
      field_simp
      ring
    have h2 : c 1 * (1 - (1 - m 0 / c 0)) = c 1 * m 0 / c 0 := by ring
    rw [h1, h2, lt_div_iff₀ (hc 0), div_lt_iff₀ (hm 0), mul_comm]
  have hpos : (∀ k, 0 < candidate c m k) ↔ c 0 * (c 0 + m 1 - m 0) / m 0 < c 1 := by
    rw [Fin.forall_fin_two, candidate_pos_iff hc 1, hI, sum_singleton, sum_singleton, e0, hθ,
      and_iff_right (sub_pos.2 ((div_lt_one (hc 0)).2 h0))]
  refine ⟨hθ, existsUnique_iff.trans hpos, fun p hp he => ?_, fun h => ?_⟩
  · rw [(field_eq_zero_iff hp).1 he]
    exact ⟨e0, e1⟩
  have e2 : c 0 * (c 0 + m 1 - m 0) / m 0 = c 0 ^ 2 / m 0 := by
    rw [h]
    ring
  have e3 : 1 - m 1 / c 1 - (1 - m 0 / c 0) * (1 + c 0 / c 1) = m 0 / c 0 - c 0 / c 1 := by
    rw [h]
    field_simp
    ring
  exact ⟨e2, e3, fun hlt => e3 ▸ e1 ▸ hpos.2 (e2 ▸ hlt) 1⟩

end Domains.Biology.Ecology.HastingsTilman
