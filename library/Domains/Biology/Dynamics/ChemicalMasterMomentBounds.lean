/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Domains.Biology.Biophysics.ChemicalMasterMomentBoundsRationalMomentVecMemSpectrahedron

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Monotone semidefinite bounds for stationary chemical master equation moments

Polynomial support identifies the objective across truncation orders. Translation lowers
monomial differences by one degree, so moment equations restrict to smaller orders;
positive semidefinite matrices restrict through submatrices. The stationary rational-moment
vector is feasible and its objective equals the stationary average. Infima and suprema
therefore give nested bounds.

## Main results

* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.monotone_moment_bounds`

## Definitions

* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.lowerBound`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.upperBound`
* `WantedExt.Biology.ChemicalMasterMomentBoundsWanted.stationaryAvg`

## References

Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5, Corollary 6.
-/

@[expose] public section

namespace WantedExt.Biology.ChemicalMasterMomentBoundsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped BigOperators

/-- The SDP lower bound `L^{d'}_f = inf {f^T y : y ∈ E^{d'}}`, in `EReal`. -/
noncomputable def lowerBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sInf {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The SDP upper bound `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}`, in `EReal`. -/
noncomputable def upperBound {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s : ℕ) (f : MvPolynomial (Fin n) ℝ) (d : ℕ) : EReal :=
  sSup {v : EReal | ∃ y ∈ spectrahedron N b s d_b d_s d,
    v = (dotTrunc (fun β => polyCoeff f β) y d : EReal)}

/-- The stationary average `⟨f/s⟩_π = ∑ x, π x * (f x / s x)`. -/
noncomputable def stationaryAvg {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (f s : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑' x, π x * (polyEval f x / polyEval s x)

private theorem shifted_pow_degree {n : ℕ} (i : Fin n) (v : ℝ) (k : ℕ) :
    ((MvPolynomial.X i + MvPolynomial.C v) ^ k).totalDegree ≤ k := by
  have h : (MvPolynomial.X i + MvPolynomial.C v).totalDegree ≤ 1 := by
    simpa using MvPolynomial.totalDegree_add (MvPolynomial.X i) (MvPolynomial.C v)
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right k h)

private theorem shifted_pow_difference {n : ℕ} (i : Fin n) (v : ℝ) (k : ℕ)
    (hk : 0 < k) :
    (((MvPolynomial.X i + MvPolynomial.C v) ^ k - MvPolynomial.X i ^ k) :
      MvPolynomial (Fin n) ℝ).totalDegree < k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simp
    · have hd := ih (Nat.pos_of_ne_zero h)
      have hp := shifted_pow_degree i v k
      have he : (MvPolynomial.X i + MvPolynomial.C v) ^ (k + 1) -
          MvPolynomial.X i ^ (k + 1) =
          (MvPolynomial.X i + MvPolynomial.C v) ^ k * MvPolynomial.C v +
          ((MvPolynomial.X i + MvPolynomial.C v) ^ k - MvPolynomial.X i ^ k) *
            MvPolynomial.X i := by ring
      rw [he]
      have h₁ := MvPolynomial.totalDegree_mul
        ((MvPolynomial.X i + MvPolynomial.C v) ^ k) (MvPolynomial.C v)
      have h₂ := MvPolynomial.totalDegree_mul
        ((MvPolynomial.X i + MvPolynomial.C v) ^ k - MvPolynomial.X i ^ k)
        (MvPolynomial.X i)
      have h₃ := MvPolynomial.totalDegree_add
        ((MvPolynomial.X i + MvPolynomial.C v) ^ k * MvPolynomial.C v)
        (((MvPolynomial.X i + MvPolynomial.C v) ^ k - MvPolynomial.X i ^ k) *
          MvPolynomial.X i)
      simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X] at h₁ h₂
      omega

private theorem shifted_product_degree {n : ℕ} (t : Finset (Fin n))
    (α : Fin n → ℕ) (v : Fin n → ℝ) :
    (∏ i ∈ t, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ α i).totalDegree ≤
      ∑ i ∈ t, α i := by
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => shifted_pow_degree i (v i) (α i))

private theorem shifted_product_difference {n : ℕ} (t : Finset (Fin n))
    (α : Fin n → ℕ) (v : Fin n → ℝ) (hα : 0 < ∑ i ∈ t, α i) :
    ((∏ i ∈ t, (MvPolynomial.X i + MvPolynomial.C (v i)) ^ α i) -
      ∏ i ∈ t, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ α i).totalDegree <
        ∑ i ∈ t, α i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at hα
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi] at hα ⊢
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    by_cases ha : α i = 0
    · simp only [ha, pow_zero, one_mul, zero_add] at hα ⊢
      exact ih hα
    · by_cases ht : ∑ j ∈ t, α j = 0
      · have hz : ∀ j ∈ t, α j = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Nat.zero_le (α j))).mp ht
        have hp : (∏ j ∈ t, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ α j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          simp only [hz j hj, pow_zero]
        have hq : (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^ α j) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          simp only [hz j hj, pow_zero]
        rw [hp, hq, mul_one, mul_one, ht, add_zero]
        exact shifted_pow_difference i (v i) (α i) (Nat.pos_of_ne_zero ha)
      · have hd := ih (Nat.pos_of_ne_zero ht)
        have hp := shifted_product_degree t α v
        have hi' := shifted_pow_difference i (v i) (α i) (Nat.pos_of_ne_zero ha)
        have he :
            (MvPolynomial.X i + MvPolynomial.C (v i)) ^ α i *
                (∏ j ∈ t, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ α j) -
              MvPolynomial.X i ^ α i * (∏ j ∈ t, MvPolynomial.X j ^ α j) =
            ((MvPolynomial.X i + MvPolynomial.C (v i)) ^ α i -
                MvPolynomial.X i ^ α i) *
              (∏ j ∈ t, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ α j) +
            MvPolynomial.X i ^ α i *
              ((∏ j ∈ t, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ α j) -
                ∏ j ∈ t, MvPolynomial.X j ^ α j) := by ring
        rw [he]
        have h₁ := MvPolynomial.totalDegree_mul
          ((MvPolynomial.X i + MvPolynomial.C (v i)) ^ α i - MvPolynomial.X i ^ α i)
          (∏ j ∈ t, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ α j)
        have h₂ := MvPolynomial.totalDegree_mul (MvPolynomial.X i ^ α i)
          ((∏ j ∈ t, (MvPolynomial.X j + MvPolynomial.C (v j)) ^ α j) -
            ∏ j ∈ t, MvPolynomial.X j ^ α j)
        simp only [MvPolynomial.totalDegree_X_pow] at h₂
        apply lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
        exact max_lt (by omega) (by omega)

private theorem generator_degree {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (d_b d : ℕ)
    (hb : ∀ j, (b j).totalDegree ≤ d_b) (α : Fin n → ℕ)
    (hα : (∑ i, α i) + d_b ≤ d + 1) : (gPoly N b α).totalDegree ≤ d := by
  classical
  by_cases hz : ∑ i, α i = 0
  · have ha : ∀ i, α i = 0 := by simpa using
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (α i))).mp hz
    simp [gPoly, ha]
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    have hd := shifted_product_difference Finset.univ α (fun i => (stoichVec N j i : ℝ))
      (Nat.pos_of_ne_zero hz)
    have hm := MvPolynomial.totalDegree_mul (b j)
      ((∏ i, (MvPolynomial.X i + MvPolynomial.C (stoichVec N j i : ℝ)) ^ α i) -
        ∏ i, MvPolynomial.X i ^ α i)
    have hb' := hb j
    exact hm.trans (by omega)

private theorem support_degree {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (a : Fin n →₀ ℕ) (ha : a ∈ p.support) :
    (∑ i, (Finsupp.equivFunOnFinite a : Fin n → ℕ) i) ≤ p.totalDegree := by
  have he : a.sum (fun _ v => v) = ∑ i, (Finsupp.equivFunOnFinite a) i := by
    simpa using Finsupp.equivFunOnFinite_symm_sum (Finsupp.equivFunOnFinite a)
  rw [← he]
  exact MvPolynomial.le_totalDegree ha

private theorem dot_support {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (y : (Fin n → ℕ) → ℝ) (d : ℕ) (hp : p.totalDegree ≤ d) :
    dotTrunc (fun β => polyCoeff p β) y d =
      ∑ a ∈ p.support, p.coeff a * y (Finsupp.equivFunOnFinite a) := by
  classical
  let e := Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)
  let t := p.support.map e.toEmbedding
  have ht : t ⊆ multiIndices n d := by
    intro β hβ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hβ
    have hd := (support_degree p a ha).trans hp
    simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun i => Nat.lt_succ_of_le ((Finset.single_le_sum
      (fun j _ => Nat.zero_le ((e a) j)) (Finset.mem_univ i)).trans hd), hd⟩
  have he : ∑ β ∈ t, polyCoeff p β * y β = dotTrunc (fun β => polyCoeff p β) y d := by
    apply Finset.sum_subset ht
    intro β _ hβ
    have hz : polyCoeff p β = 0 := by
      by_contra hn
      apply hβ
      exact Finset.mem_map.mpr ⟨e.symm β, MvPolynomial.mem_support_iff.mpr hn,
        e.apply_symm_apply β⟩
    rw [hz, zero_mul]
  rw [← he]
  simp [t, Finset.sum_map, polyCoeff, e]

private theorem dot_order {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (y : (Fin n → ℕ) → ℝ) (d₁ d₂ : ℕ)
    (h₁ : p.totalDegree ≤ d₁) (h₂ : p.totalDegree ≤ d₂) :
    dotTrunc (fun β => polyCoeff p β) y d₁ =
      dotTrunc (fun β => polyCoeff p β) y d₂ := by
  rw [dot_support p y d₁ h₁, dot_support p y d₂ h₂]

private theorem spectrahedron_order {n m : ℕ} (N : ReactionNetwork (Fin n) (Fin m))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d₁ d₂ : ℕ) (hb : ∀ j, (b j).totalDegree ≤ d_b)
    (hs : s.totalDegree ≤ d₁) (hd : d₁ ≤ d₂) :
    spectrahedron N b s d_b d_s d₂ ⊆ spectrahedron N b s d_b d_s d₁ := by
  classical
  intro y hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    rw [dot_order (gPoly N b α) y d₁ d₂ (generator_degree N b d_b d₁ hb α hα)
      ((generator_degree N b d_b d₁ hb α hα).trans hd)]
    exact hy.1 α (hα.trans (Nat.succ_le_succ hd))
  · rw [dot_order s y d₁ d₂ hs (hs.trans hd)]
    exact hy.2.1
  · let e : ↥(momentMatrixIndices n d₁) → ↥(momentMatrixIndices n d₂) := fun a =>
      ⟨a.1, by
        have ha := a.2
        simp only [momentMatrixIndices, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_range] at ha ⊢
        exact ⟨fun i => (ha.1 i).trans_le (Nat.succ_le_succ hd), ha.2.trans hd⟩⟩
    exact hy.2.2.1.submatrix e
  · intro i
    let e : ↥(localMatrixIndices n d₁) → ↥(localMatrixIndices n d₂) := fun a =>
      ⟨a.1, by
        have ha := a.2
        simp only [localMatrixIndices, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_range] at ha ⊢
        exact ⟨fun j => (ha.1 j).trans_le (Nat.succ_le_succ hd), ha.2.trans hd⟩⟩
    exact (hy.2.2.2 i).submatrix e

private theorem objective_average {n : ℕ} (π : (Fin n → ℕ) → ℝ)
    (f s : MvPolynomial (Fin n) ℝ) (d : ℕ) (hf : f.totalDegree ≤ d)
    (hA : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d →
      Summable fun x => π x * (monomialEval x β / polyEval s x)) :
    dotTrunc (fun β => polyCoeff f β) (rationalMomentVec π s) d = stationaryAvg π f s := by
  classical
  rw [dot_support f (rationalMomentVec π s) d hf]
  have hsum (a : Fin n →₀ ℕ) (ha : a ∈ f.support) :
      Summable fun x => f.coeff a *
        (π x * (monomialEval x (Finsupp.equivFunOnFinite a) / polyEval s x)) :=
    (hA _ ((support_degree f a ha).trans hf)).mul_left _
  simp_rw [rationalMomentVec, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum]
  apply tsum_congr
  intro x
  change _ = π x * (MvPolynomial.eval₂ (RingHom.id ℝ) (fun i => (x i : ℝ)) f /
    polyEval s x)
  rw [MvPolynomial.eval₂_eq', Finset.sum_div, Finset.mul_sum]
  simp only [RingHom.id_apply, monomialEval]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finsupp.equivFunOnFinite_apply]
  ring

/-- **Monotone moment bounds for stationary solutions of the chemical master equation.**
Consider a stochastic reaction network `crn` with `n` species and `m` reactions,
whose propensities `a_j` are nonnegative and vanish unless the reactants of reaction `j` are present
(the fields of `StochasticCRN`), on a state space `S ⊆ ℕ^n` closed under firing a reaction with
nonzero propensity, the operative content of the source's conservative rate matrix. On `S` the
propensities are rational, `a_j = b_j / s`, with polynomials `b_j` of degree at most `d_b` and a
common denominator `s`, positive on `S`, of degree at most `d_s ≤ d`. Let `π` be a stationary
solution (`πQ = 0`, `IsStationarySolution`) with finite rational moments `z_β = ⟨x^β/s⟩` for
`|β| ≤ d + 1` (Assumption 1), and assume the source's degree claim `deg g_α = |α| + d_b - 1`,
in the form that `g_α` has no coefficient beyond degree `d` when `|α| + d_b ≤ d + 1`.
Let `f` be a polynomial of degree at most `d_f`, with `d_s ≤ d_f ≤ d`. With
`L^{d'}_f = inf {f^T y : y ∈ E^{d'}}` and `U^{d'}_f = sup {f^T y : y ∈ E^{d'}}` the semidefinite
programs over the spectrahedra `E^{d'}`, the bounds tighten monotonically around the true moment:
`L^{d_f}_f ≤ L^{d_f+1}_f ≤ ⋯ ≤ L^d_f ≤ ⟨f/s⟩ ≤ U^d_f ≤ ⋯ ≤ U^{d_f}_f` (Corollary 6). The bounds hold
for every stationary solution with these finite moments. The chain starts at `d_f` with
`d_s ≤ d_f`, the source's order convention.

Source: Juan Kuntz, Philipp Thomas, Guy-Bart Stan and Mauricio Barahona,
"Bounding the stationary distributions of the chemical master equation via
mathematical programming", The Journal of Chemical Physics 151 (2019), 034109,
https://doi.org/10.1063/1.5100670; numbering as in arXiv:1702.05468v4,
https://arxiv.org/abs/1702.05468v4: Assumption 1, Lemmas 3 and 5, Corollary 6. -/
public theorem monotone_moment_bounds {n m : ℕ}
    (crn : StochasticCRN (Fin n) (Fin m)) (S : Set (Fin n → ℕ))
    (b : Fin m → MvPolynomial (Fin n) ℝ) (s : MvPolynomial (Fin n) ℝ)
    (d_b d_s d : ℕ) (π : (Fin n → ℕ) → ℝ)
    (f : MvPolynomial (Fin n) ℝ) (d_f : ℕ)
    (hS : ∀ j x, x ∈ S → crn.propensity j x ≠ 0 → crn.network.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → crn.propensity j x = polyEval (b j) x / polyEval s x)
    (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ d_b)
    (hs_deg : s.totalDegree ≤ d_s)
    (hds_d : d_s ≤ d)
    (hstat : IsStationarySolution crn S π)
    (hA1 : ∀ β : Fin n → ℕ, (∑ i, β i) ≤ d + 1 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (hg_supp : ∀ α : Fin n → ℕ, (∑ i, α i) + d_b ≤ d + 1 →
      ∀ β : Fin n → ℕ, d < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0)
    (hf_deg : f.totalDegree ≤ d_f)
    (hdf_d : d_f ≤ d)
    (hds_df : d_s ≤ d_f) :
    (∀ d₁ d₂ : ℕ, d_f ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ d →
      lowerBound crn.network b s d_b d_s f d₁ ≤ lowerBound crn.network b s d_b d_s f d₂ ∧
      upperBound crn.network b s d_b d_s f d₂ ≤ upperBound crn.network b s d_b d_s f d₁) ∧
    ∀ d' : ℕ, d_f ≤ d' → d' ≤ d →
      lowerBound crn.network b s d_b d_s f d' ≤ (stationaryAvg π f s : EReal) ∧
      (stationaryAvg π f s : EReal) ≤ upperBound crn.network b s d_b d_s f d'
    := by
  classical
  have hz := rationalMomentVec_mem_spectrahedron crn S b s d_b d_s d π
    hS ha_rat hs_pos hb_deg hs_deg hds_d hstat hA1 hg_supp
  have havg := objective_average π f s d (hf_deg.trans hdf_d)
    (fun β hβ => hA1 β (hβ.trans (Nat.le_succ d)))
  have hfeas (k : ℕ) (hfk : d_f ≤ k) (hkd : k ≤ d) :
      rationalMomentVec π s ∈ spectrahedron crn.network b s d_b d_s k :=
    spectrahedron_order crn.network b s d_b d_s k d hb_deg
      (hs_deg.trans (hds_df.trans hfk)) hkd hz
  constructor
  · intro d₁ d₂ hf₁ h₁₂ _
    have hset : {v : EReal | ∃ y ∈ spectrahedron crn.network b s d_b d_s d₂,
        v = (dotTrunc (fun β => polyCoeff f β) y d₂ : EReal)} ⊆
        {v : EReal | ∃ y ∈ spectrahedron crn.network b s d_b d_s d₁,
        v = (dotTrunc (fun β => polyCoeff f β) y d₁ : EReal)} := by
      rintro v ⟨y, hy, hv⟩
      refine ⟨y, spectrahedron_order crn.network b s d_b d_s d₁ d₂ hb_deg
        (hs_deg.trans (hds_df.trans hf₁)) h₁₂ hy, ?_⟩
      rw [dot_order f y d₁ d₂ (hf_deg.trans hf₁) (hf_deg.trans (hf₁.trans h₁₂))]
      exact hv
    exact ⟨sInf_le_sInf hset, sSup_le_sSup hset⟩
  · intro k hfk hkd
    have hv : (stationaryAvg π f s : EReal) ∈
        {v : EReal | ∃ y ∈ spectrahedron crn.network b s d_b d_s k,
        v = (dotTrunc (fun β => polyCoeff f β) y k : EReal)} := by
      refine ⟨rationalMomentVec π s, hfeas k hfk hkd, ?_⟩
      rw [dot_order f (rationalMomentVec π s) k d (hf_deg.trans hfk)
        (hf_deg.trans hdf_d), havg]
    exact ⟨sInf_le hv, le_sSup hv⟩



end WantedExt.Biology.ChemicalMasterMomentBoundsWanted
