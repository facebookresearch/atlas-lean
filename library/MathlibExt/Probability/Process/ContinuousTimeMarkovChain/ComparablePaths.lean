/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Comparable directed paths and stationarity of a finite rate matrix

A maximum of a harmonic column propagates along every positive-rate path. When any two
states are comparable by reachability, applying this to a maximum and a minimum makes the
right nullspace the constants. Rank-nullity and normalization give uniqueness of the
stationary probability row, even in the presence of transient states.
-/

@[expose] public section

namespace ProbabilityTheory.IsRateMatrix

open Matrix Finset Relation Module

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}

private theorem max_propagates (hQ : IsRateMatrix Q) {v : ι → ℝ} (hv : Q *ᵥ v = 0)
    {a b : ι} (ha : ∀ k, v k ≤ v a) (hp : ReflTransGen (fun i j => 0 < Q i j) a b) :
    v b = v a := by
  induction hp with
  | refl => rfl
  | @tail c d _ hcd ih =>
    have hsum : ∑ k, Q c k * (v c - v k) = 0 := by
      have hz : ∑ k, Q c k * v k = 0 := congrFun hv c
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hQ.sum_row, zero_mul, hz, sub_zero]
    have hn (k : ι) : 0 ≤ Q c k * (v c - v k) := by
      by_cases h : c = k
      · simp [h]
      · exact mul_nonneg (hQ.nonneg_of_ne h) (sub_nonneg.mpr (ih ▸ ha k))
    have hd := (sum_eq_zero_iff_of_nonneg fun k _ => hn k).mp hsum d (mem_univ d)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hcd.ne')).symm.trans ih

/-- If `Q` is a real rate matrix on a nonempty finite type and any two states are comparable
by a path of positive rates, its rank is the number of states minus one. The path may have
length zero. No irreducibility or separate bound on the number of absorbing states is needed.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, Prop. 2.1; maximum-principle proof here. -/
theorem rank_of_comparable_paths [Nonempty ι] (hQ : IsRateMatrix Q)
    (hc : ∀ i j, ReflTransGen (fun a b => 0 < Q a b) i j ∨
      ReflTransGen (fun a b => 0 < Q a b) j i) : Q.rank = Fintype.card ι - 1 := by
  classical
  have hk : LinearMap.ker Q.mulVecLin = Submodule.span ℝ {(1 : ι → ℝ)} := by
    apply le_antisymm
    · intro v hv
      change Q *ᵥ v = 0 at hv
      obtain ⟨a, ha⟩ := Finite.exists_max v
      obtain ⟨b, hb⟩ := Finite.exists_min v
      have hab : v a = v b := by
        rcases hc a b with h | h
        · exact (hQ.max_propagates hv ha h).symm
        · have hn : Q *ᵥ (-v) = 0 := by rw [Matrix.mulVec_neg, hv, neg_zero]
          have he := hQ.max_propagates hn (a := b) (fun k => neg_le_neg (hb k)) h
          exact neg_injective he
      apply Submodule.mem_span_singleton.mpr
      refine ⟨v a, funext fun k => ?_⟩
      simpa using le_antisymm (hab ▸ hb k) (ha k)
    · apply Submodule.span_le.mpr
      rintro _ ⟨rfl⟩
      exact hQ.mulVec_one
  have hn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, hk,
    finrank_span_singleton (one_ne_zero : (1 : ι → ℝ) ≠ 0), finrank_pi] at hn
  omega

/-- Every real rate matrix on a nonempty finite type has a stationary probability row: its
entries are nonnegative, sum to one, and its product with the generator is zero.
Sources: the stationarity equation is Kirkilionis and Sbano, arXiv:0803.0635v3, Eq. (6);
existence is derived here by finite-chain uniformization. -/
theorem exists_stationary_probability [Nonempty ι] (hQ : IsRateMatrix Q) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p ᵥ* Q = 0 := by
  classical
  obtain ⟨c, hc, hadd⟩ := hQ.exists_add_smul_one_nonneg
  let d := c + 1
  have hd : 0 < d := by dsimp [d]; linarith
  let P := d⁻¹ • (Q + d • (1 : Matrix ι ι ℝ))
  have hP : P ∈ rowStochastic ℝ ι := by
    apply mem_rowStochastic.mpr
    constructor
    · intro i j
      change 0 ≤ d⁻¹ * (Q i j + d * (1 : Matrix ι ι ℝ) i j)
      apply mul_nonneg (inv_nonneg.mpr hd.le)
      by_cases hij : i = j
      · subst j
        have h := hadd i i
        simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h ⊢
        dsimp [d]
        linarith
      · simpa [one_apply_ne hij] using hQ.nonneg_of_ne hij
    · simp [P, smul_mulVec, add_mulVec, hQ.mulVec_one, smul_smul, hd.ne']
  obtain ⟨p, hp, hsum, hfix⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
  refine ⟨p, hp, hsum, funext fun i => ?_⟩
  have he := congrFun hfix i
  simp only [P, vecMul_smul, vecMul_add, vecMul_one, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul] at he
  change (p ᵥ* Q) i = 0
  field_simp [hd.ne'] at he
  linarith

/-- For a rate matrix on a nonempty finite state space, if every two states are joined in
at least one direction by positive-rate steps, there exists exactly one stationary probability
row. Zero stationary weights at transient states are allowed.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, Def. 2.8 and Prop. 2.1. -/
theorem existsUnique_stationary_of_comparable_paths [Nonempty ι] (hQ : IsRateMatrix Q)
    (hc : ∀ i j, ReflTransGen (fun a b => 0 < Q a b) i j ∨
      ReflTransGen (fun a b => 0 < Q a b) j i) :
    ∃! p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p ᵥ* Q = 0 := by
  classical
  obtain ⟨p, hp, hs, hz⟩ := hQ.exists_stationary_probability
  refine ⟨p, ⟨hp, hs, hz⟩, ?_⟩
  let L := Q.transpose.mulVecLin
  have dim : finrank ℝ (LinearMap.ker L) = 1 := by
    have hn := LinearMap.finrank_range_add_finrank_ker L
    change finrank ℝ Q.transpose.mulVecLin.range + finrank ℝ (LinearMap.ker L) =
      finrank ℝ (ι → ℝ) at hn
    rw [Matrix.finrank_range_mulVecLin, rank_transpose, hQ.rank_of_comparable_paths hc,
      finrank_pi] at hn
    have hi := Fintype.card_pos (α := ι)
    omega
  let u : LinearMap.ker L := ⟨p, by simpa [L, LinearMap.mem_ker, mulVec_transpose] using hz⟩
  have hu : u ≠ 0 := by
    intro he
    have h : p = 0 := congrArg Subtype.val he
    simp [h] at hs
  rintro q ⟨_, hq, hzq⟩
  let w : LinearMap.ker L := ⟨q, by simpa [L, LinearMap.mem_ker, mulVec_transpose] using hzq⟩
  obtain ⟨c, he⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℝ) u hu).mp dim w
  have h : c • p = q := congrArg Subtype.val he
  have ht := congrArg (fun r : ι → ℝ => ∑ i, r i) h
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hs, hq, mul_one] at ht
  simpa [ht] using h.symm

/-- For finitely many stationary probability rows `p l` of a finite real matrix `Q`, any
nonnegative mixing weights `w` summing to one yield another stationary probability row.
This implication uses no sign condition on `Q` itself. Individual weights may be zero.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, Def. 2.4 and the following properties;
the generalization to zero weights and arbitrary finite real matrices is derived here. -/
theorem stationary_probability_mixture {L : Type*} [Fintype L] {p : L → ι → ℝ} {w : L → ℝ}
    (hw : ∀ l, 0 ≤ w l) (hw₁ : ∑ l, w l = 1) (hp : ∀ l i, 0 ≤ p l i)
    (hp₁ : ∀ l, ∑ i, p l i = 1) (hs : ∀ l, p l ᵥ* Q = 0) :
    let q := ∑ l, w l • p l
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ q ᵥ* Q = 0 := by
  let q := ∑ l, w l • p l
  have hq (i : ι) : q i = ∑ l, w l * p l i := by
    simp [q, Finset.sum_apply]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · change 0 ≤ q i
    rw [hq]
    exact sum_nonneg fun l _ => mul_nonneg (hw l) (hp l i)
  · change ∑ i, q i = 1
    simp_rw [hq]
    rw [sum_comm]
    simpa only [← mul_sum, hp₁, mul_one] using hw₁
  · simp [sum_vecMul, smul_vecMul, hs]

end ProbabilityTheory.IsRateMatrix
