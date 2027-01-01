/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR
public import Domains.Biology.Epidemiology.ConfigurationModelSIR.LargeOutbreak.LowerBound
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The half-edges of a degree sequence and the limits of the degree counts

The counts of the general modules for the half-edges of a degree sequence, and the limits, after
division by `n`, of the counts that enter the numerical conditions.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset Filter Topology
open LargeOutbreak

/-! ### The half-edges of a degree sequence -/

section HalfEdges

variable {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3)

/-- The number of half-edges at the vertex `i` is its degree `d i`. -/
theorem freeDeg_fst_univ (i : Fin n) :
    freeDeg (Sigma.fst : HalfEdge d → Fin n) univ i = d i := by
  rw [freeDeg, card_filter, Fintype.sum_sigma]
  simp [apply_ite Finset.card]

/-- The number of half-edges is the total degree. -/
theorem card_halfEdge : Fintype.card (HalfEdge d) = ∑ i, d i := by simp

/-- For the half-edges of a degree sequence, the number of susceptible vertices with `k` half-edges
is the number `numSDeg` of susceptible vertices of degree `k`. -/
theorem suscDeg_fst (k : ℕ) : suscDeg (Sigma.fst : HalfEdge d → Fin n) k x₀ = numSDeg d x₀ k := by
  simp [suscDeg, numSDeg, freeDeg_fst_univ]

/-- The total degree of the initially infective vertices and of the initially susceptible ones of
degree above `M`. -/
def highDegreeSum (M : ℕ) : ℕ := ∑ i with i ∉ lowSet (Sigma.fst : HalfEdge d → Fin n) x₀ M, d i

private theorem highDegreeSum_add (M : ℕ) : highDegreeSum d x₀ M +
    ∑ k ∈ range (M + 1), k * numSDeg d x₀ k = degreeSum d x₀ 1 + degreeSum d x₀ 0 := by
  have h1 : univ.filter (fun i => i ∉ lowSet (Sigma.fst : HalfEdge d → Fin n) x₀ M) =
      univ.filter (fun i => x₀ i = 1) ∪ univ.filter fun i => x₀ i = 0 ∧ M < d i := by
    ext i
    simp only [lowSet, freeDeg_fst_univ, mem_filter, mem_univ, true_and, mem_union, not_or, not_and,
      not_le]
    have h2 : x₀ i = 0 ∨ x₀ i = 1 ∨ x₀ i = 2 := by
      generalize x₀ i = c
      fin_cases c
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases h2 with h2 | h2 | h2 <;> simp [h2]
  have h2 : ∑ i with x₀ i = 0 ∧ d i ≤ M, d i = ∑ k ∈ range (M + 1), k * numSDeg d x₀ k := by
    rw [← sum_fiberwise_of_maps_to (t := range (M + 1)) (g := d)
      (fun i hi => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hi).2.2))]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const, smul_eq_mul, mul_comm, numSDeg,
      filter_filter]
    congr 2
    refine filter_congr fun i _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rw [h.2]; exact Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [highDegreeSum, h1, sum_union, ← h2, add_assoc, degreeSum, degreeSum]
  · congr 1
    rw [add_comm, ← sum_filter_add_sum_filter_not (univ.filter fun i => x₀ i = 0)
      (fun i => d i ≤ M), filter_filter, filter_filter]
    simp only [not_le]
  · rw [disjoint_left]
    intro i hi hi'
    have h3 := (mem_filter.1 hi').2.1
    rw [(mem_filter.1 hi).2] at h3
    exact absurd h3 (by decide)

/-- The number of initially susceptible vertices of degree above `M` is at most `highDegreeSum`. -/
theorem card_high_le (M : ℕ) : #{i | x₀ i = 0 ∧ M < d i} ≤ highDegreeSum d x₀ M := by
  rw [highDegreeSum, card_eq_sum_ones]
  refine le_trans (sum_le_sum (g := d) fun i hi => ?_) (sum_le_sum_of_subset fun i hi => ?_)
  · have := (mem_filter.1 hi).2.2; omega
  · have h1 := (mem_filter.1 hi).2
    simp only [lowSet, freeDeg_fst_univ, mem_filter, mem_univ, true_and, not_or, not_and, not_le]
    exact ⟨by rw [h1.1]; decide, fun _ => h1.2⟩

/-- If the pairs of a matching `σ` of the half-edges of a degree sequence form no loop and no
multiple edge (`SimplePairing`), then the multigraph of `σ` is simple (`IsSimple`). -/
theorem isSimple_of_simplePairing {n : ℕ} {d : Fin n → ℕ} {σ : Matching d}
    (h : SimplePairing (Sigma.fst : HalfEdge d → Fin n) σ) : IsSimple σ := by
  constructor
  · intro i
    rw [mult, card_eq_zero, filter_eq_empty_iff]
    rintro a - ⟨h1, h2⟩
    exact h.1 a (h1.trans h2.symm)
  · intro i j
    rw [mult, card_le_one]
    intro a ha b hb
    have ha' := (mem_filter.1 ha).2
    have hb' := (mem_filter.1 hb).2
    by_contra hab
    exact h.2 a b hab (ha'.1.trans hb'.1.symm) (ha'.2.trans hb'.2.symm)

/-- If the total degree is even, then the half-edges have a perfect matching. -/
theorem nonempty_matching {n : ℕ} {d : Fin n → ℕ} (hd : Even (∑ i, d i)) :
    Nonempty (Matching d) := by
  obtain ⟨m, hm⟩ := hd
  have h1 : Fintype.card (HalfEdge d) = Fintype.card (Fin m × Bool) := by
    rw [card_halfEdge, hm]; simp [mul_two]
  obtain ⟨e⟩ := Fintype.card_eq.1 h1
  have hinv : Function.Involutive fun q : Fin m × Bool => (q.1, !q.2) := fun q => by simp
  refine ⟨⟨(e.trans hinv.toPerm).trans e.symm, fun h => ⟨?_, ?_⟩⟩⟩
  · intro h2
    have h3 := congrArg e h2
    simp [Prod.ext_iff] at h3
  · simp

end HalfEdges

/-! ### The limits of the degree counts -/

section Limits

variable {d : (n : ℕ) → Fin n → ℕ} {x₀ : (n : ℕ) → Fin n → Fin 3} {p : ℕ → ℝ}
  {αS αI αR lam μ μS μI μR ρ : ℝ}

/-- Under the degree conditions `Conditions`, for all large `n` the number of initially susceptible
vertices is not `0`. -/
theorem Conditions.count_ne_zero (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    ∀ᶠ n : ℕ in atTop, (count 0 (x₀ n) : ℝ) ≠ 0 := by
  filter_upwards [hcond.d1S.eventually_const_lt hcond.αS_pos] with n hn h
  rw [h, zero_div] at hn
  exact lt_irrefl _ hn

/-- Under the degree conditions `Conditions`, the number of initially susceptible vertices of degree
`k`, divided by `n`, tends to `α_S p_k`. -/
theorem Conditions.tendsto_numSDeg (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) (k : ℕ) :
    Tendsto (fun n : ℕ => (numSDeg (d n) (x₀ n) k : ℝ) / n) atTop (𝓝 (αS * p k)) := by
  refine ((hcond.d1S.mul (hcond.d2 k))).congr' ?_
  filter_upwards [hcond.count_ne_zero] with n hn
  field_simp

/-- Under the degree conditions `Conditions`, the total degree of the initially susceptible
vertices, divided by `n`, tends to `α_S λ`. -/
theorem Conditions.tendsto_degreeSum_zero
    (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 0 : ℝ) / n) atTop (𝓝 (αS * lam)) := by
  refine ((hcond.d1S.mul hcond.d3)).congr' ?_
  filter_upwards [hcond.count_ne_zero] with n hn
  field_simp

/-- Under the degree conditions `Conditions`, the limit `μ_R` is nonnegative. -/
theorem Conditions.μR_nonneg (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) : 0 ≤ μR :=
  ge_of_tendsto' hcond.d4R fun n => by positivity

/-- The total degree is the sum of the total degrees of the initially susceptible, infective and
recovered vertices. -/
theorem sum_degree_eq {n : ℕ} (d : Fin n → ℕ) (x₀ : Fin n → Fin 3) :
    ∑ i, d i = degreeSum d x₀ 0 + degreeSum d x₀ 1 + degreeSum d x₀ 2 := by
  unfold degreeSum
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  generalize x₀ i = c
  fin_cases c <;> simp

/-- Under the degree conditions `Conditions` with `μ_I = 0`, the limit `μ` of the total degree
divided by `n` is `α_S λ + μ_R`. -/
theorem Conditions.μ_eq (hcond : Conditions d x₀ p αS αI αR lam μ μS 0 μR ρ) :
    μ = αS * lam + μR := by
  have h1 : Tendsto (fun n : ℕ => (∑ i, d n i : ℝ) / n) atTop (𝓝 (αS * lam + 0 + μR)) := by
    refine ((hcond.tendsto_degreeSum_zero.add hcond.d4I).add hcond.d4R).congr fun n => ?_
    rw [← add_div, ← add_div]
    congr 1
    exact_mod_cast (sum_degree_eq (d n) (x₀ n)).symm
  have h2 := tendsto_nhds_unique hcond.d4 h1
  rw [h2]; ring

/-- Under the degree conditions `Conditions` with `μ_I = 0`, `highDegreeSum` divided by `n` tends to
`α_S (λ - ∑_{k ≤ M} k p_k)`. -/
theorem Conditions.tendsto_highDegreeSum (hcond : Conditions d x₀ p αS αI αR lam μ μS 0 μR ρ)
    (M : ℕ) : Tendsto (fun n : ℕ => (highDegreeSum (d n) (x₀ n) M : ℝ) / n) atTop
      (𝓝 (αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k))) := by
  have h1 : Tendsto (fun n : ℕ => (degreeSum (d n) (x₀ n) 1 : ℝ) / n +
      (degreeSum (d n) (x₀ n) 0 : ℝ) / n -
        ∑ k ∈ range (M + 1), (k : ℝ) * ((numSDeg (d n) (x₀ n) k : ℝ) / n)) atTop
      (𝓝 (0 + αS * lam - ∑ k ∈ range (M + 1), (k : ℝ) * (αS * p k))) :=
    (hcond.d4I.add hcond.tendsto_degreeSum_zero).sub
      (tendsto_finsetSum _ fun k _ => (hcond.tendsto_numSDeg k).const_mul _)
  have h2 : 0 + αS * lam - ∑ k ∈ range (M + 1), (k : ℝ) * (αS * p k) =
      αS * (lam - ∑ k ∈ range (M + 1), (k : ℝ) * p k) := by
    rw [mul_sub, mul_sum, zero_add]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [← h2]
  refine h1.congr fun n => ?_
  have h3 : (highDegreeSum (d n) (x₀ n) M : ℝ) +
      ∑ k ∈ range (M + 1), (k : ℝ) * numSDeg (d n) (x₀ n) k =
        degreeSum (d n) (x₀ n) 1 + degreeSum (d n) (x₀ n) 0 := by
    exact_mod_cast highDegreeSum_add (d n) (x₀ n) M
  rw [← add_div, ← h3, add_div, sum_div]
  simp only [mul_div_assoc, add_sub_cancel_right]

/-- Under the degree conditions `Conditions`, the number of half-edges, divided by `n`, tends to
`μ`. -/
theorem Conditions.tendsto_card (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (Fintype.card (HalfEdge (d n)) : ℝ) / n) atTop (𝓝 μ) := by
  refine hcond.d4.congr fun n => ?_
  rw [card_halfEdge]; push_cast; rfl

/-- Under the degree conditions `Conditions`, the number of half-edges tends to infinity. -/
theorem Conditions.tendsto_card_atTop (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ) :
    Tendsto (fun n : ℕ => (Fintype.card (HalfEdge (d n)) : ℝ)) atTop atTop := by
  have h1 := hcond.tendsto_card.pos_mul_atTop hcond.μ_pos tendsto_natCast_atTop_atTop
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- Under the degree conditions `Conditions`, the scaling factor `scale` with a fixed exponent `k`,
when all but a fixed number `K` of the half-edges are free, tends to `1`. -/
theorem Conditions.tendsto_scale (hcond : Conditions d x₀ p αS αI αR lam μ μS μI μR ρ)
    (k K : ℕ) : Tendsto (fun n : ℕ => scale (Fintype.card (HalfEdge (d n))) k
      (Fintype.card (HalfEdge (d n)) - K)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (((Fintype.card (HalfEdge (d n)) - K : ℕ) : ℝ)) /
      Fintype.card (HalfEdge (d n))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 - (K : ℝ) / Fintype.card (HalfEdge (d n))) atTop
        (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hcond.tendsto_card_atTop)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hcond.tendsto_card_atTop.eventually_ge_atTop (K + 1 : ℝ)] with n hn
    have h3 : K ≤ Fintype.card (HalfEdge (d n)) := by
      have : (K : ℝ) ≤ Fintype.card (HalfEdge (d n)) := by linarith
      exact_mod_cast this
    have h4 : (Fintype.card (HalfEdge (d n)) : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    rw [Nat.cast_sub h3]
    field_simp
  have h2 := (((Real.continuous_sqrt.tendsto 1).comp h1).inv₀ (by simp)).pow k
  simpa [scale] using h2

end Limits

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
