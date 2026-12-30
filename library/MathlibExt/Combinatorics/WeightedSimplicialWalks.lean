/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedSimplicialFaceLaws
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Walks between adjacent face ranks

The operators use the number of vertices in the smaller face. The walks use dimension:
a walk at level $k$ acts on functions of faces with $k+1$ vertices.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.PureWeightedComplex

open RationalSimplicialHomologyShared (facesOfCard)
open PureWeightedComplexOfRank (subfaces)

/-- For a finite family $K$ of finite subsets of $\mathbb N$ and a natural number $n$, the
up operator sends a real function on its $n$-element faces to the sum over such subfaces
of each $(n+1)$-element face, divided by $n+1$. On a simplicial complex this is uniform
vertex deletion. With $n=k+1$ this is $U_k$; with $n=0$ it evaluates at the empty face.

Source:
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- [T. Kaufman and I. Oppenheim, *High order random walks: beyond spectral gap*
  (APPROX-RANDOM 2018; Combinatorica 40 (2020), arXiv:1707.02799)][kaufman2020highorder]
  (not read; unverified).
- [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*
  (STOC 2020, arXiv:2001.02827)][alev2020higherorder] (not read; unverified). -/
def upOperator (K : Finset (Finset ℕ)) (n : ℕ) :
    (facesOfCard K n → ℝ) →ₗ[ℝ] (facesOfCard K (n + 1) → ℝ) where
  toFun f σ := (∑ τ ∈ subfaces σ n, f τ) / (n + 1 : ℝ)
  map_add' f g := by
    ext σ
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    ext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]

variable {K : Finset (Finset ℕ)} {d k n : ℕ} (X : PureWeightedComplex K d)

/-- On a pure weighted complex of dimension $d$, for $0 \le n \le d$, the down operator
averages a real function on $(n+1)$-vertex faces over those containing the given $n$-vertex
face. The weights are their induced probabilities $\Pi_n$, divided by their total mass on
these cofaces. This is $D_n$, including the unconditional vertex average at the empty face
for $n=0$.

Source:
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- [T. Kaufman and I. Oppenheim, *High order random walks: beyond spectral gap*
  (APPROX-RANDOM 2018; Combinatorica 40 (2020), arXiv:1707.02799)][kaufman2020highorder]
  (not read; unverified).
- [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*
  (STOC 2020, arXiv:2001.02827)][alev2020higherorder] (not read; unverified). -/
def downOperator (hn : n ≤ d) :
    (facesOfCard K (n + 1) → ℝ) →ₗ[ℝ] (facesOfCard K n → ℝ) where
  toFun g τ :=
    let p := X.faceLaw (Nat.succ_le_succ hn)
    let cofaces := Finset.univ.filter fun σ : facesOfCard K (n + 1) => τ.val ⊆ σ.val
    (∑ σ ∈ cofaces, (p σ).toReal * g σ) / ∑ σ ∈ cofaces, (p σ).toReal
  map_add' f g := by
    ext τ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c g := by
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c,
      ← Finset.mul_sum, mul_div_assoc]

/-- The down-up walk $N_k^\vee$ on a pure weighted complex of dimension $d$, for
$0 \le k \le d$. From a $k$-face delete a uniformly chosen vertex, then draw a $k$-face
from $\Pi_k$ conditional on containing the remaining face. At $k=0$ the intermediate
face is empty and the new vertex has law $\Pi_0$.

Source:
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- [T. Kaufman and I. Oppenheim, *High order random walks: beyond spectral gap*
  (APPROX-RANDOM 2018; Combinatorica 40 (2020), arXiv:1707.02799)][kaufman2020highorder]
  (not read; unverified).
- [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*
  (STOC 2020, arXiv:2001.02827)][alev2020higherorder] (not read; unverified). -/
def downUpWalk (hk : k ≤ d) : Module.End ℝ (facesOfCard K (k + 1) → ℝ) :=
  (upOperator K k).comp (X.downOperator hk)

/-- The up-down walk $N_k^\wedge$ on a pure weighted complex of dimension $d$, for
$0 \le k < d$. From a $k$-face draw a containing $(k+1)$-face according to the conditional
law of $\Pi_{k+1}$, then delete a uniformly chosen vertex, possibly the one just added.

Source:
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- [T. Kaufman and I. Oppenheim, *High order random walks: beyond spectral gap*
  (APPROX-RANDOM 2018; Combinatorica 40 (2020), arXiv:1707.02799)][kaufman2020highorder]
  (not read; unverified).
- [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*
  (STOC 2020, arXiv:2001.02827)][alev2020higherorder] (not read; unverified). -/
def upDownWalk (hk : k < d) : Module.End ℝ (facesOfCard K (k + 1) → ℝ) :=
  (X.downOperator hk).comp (upOperator K (k + 1))

include X in
private theorem intervalCard {r : ℕ} (ρ : facesOfCard K r) (s : Finset ℕ) (hs : s ⊆ ρ.val)
    (m : ℕ) (hm : s.card ≤ m) :
    (Finset.univ.filter fun σ : facesOfCard K m => s ⊆ σ.val ∧ σ.val ⊆ ρ.val).card =
      (r - s.card).choose (m - s.card) := by
  have hc := Finset.card_filter_powersetCard_subset s ρ.val m hs hm
  rw [(Finset.mem_filter.mp ρ.property).2] at hc
  rw [← hc]
  apply Finset.card_bij (fun σ _ => σ.val)
  · intro σ hσ
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨h₂, (Finset.mem_filter.mp σ.property).2⟩, h₁⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro σ hσ
    obtain ⟨hσ, h₁⟩ := Finset.mem_filter.mp hσ
    obtain ⟨h₂, hc⟩ := Finset.mem_powersetCard.mp hσ
    have hK := X.simplicial _ (Finset.mem_filter.mp ρ.property).1 σ h₂
    exact ⟨⟨σ, Finset.mem_filter.mpr ⟨hK, hc⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h₂⟩, rfl⟩

private theorem subfaces_eq (σ : facesOfCard K (n + 1)) :
    subfaces σ n = Finset.univ.filter fun τ : facesOfCard K n => τ.val ⊆ σ.val := by
  ext τ
  simp only [subfaces, Finset.mem_subtype, Finset.mem_powersetCard,
    (Finset.mem_filter.mp τ.property).2, and_true, Finset.mem_filter, Finset.mem_univ, true_and]

-- Sum first over top faces, counting intermediate faces between τ and each top face.
private theorem cofaceMass (hn : n ≤ d) (τ : facesOfCard K n) :
    (∑ σ : facesOfCard K (n + 1) with τ.val ⊆ σ.val,
      (X.faceLaw (Nat.succ_le_succ hn) σ).toReal) =
    (n + 1 : ℝ) * (X.faceLaw (Nat.le_succ_of_le hn) τ).toReal := by
  have hsum : (∑ σ : facesOfCard K (n + 1) with τ.val ⊆ σ.val,
      ∑ ρ : facesOfCard K (d + 1) with σ.val ⊆ ρ.val, (X.topLaw ρ).toReal) =
      ((d + 1 - n : ℕ) : ℝ) * ∑ ρ : facesOfCard K (d + 1) with τ.val ⊆ ρ.val,
        (X.topLaw ρ).toReal := by
    have step (σ : facesOfCard K (n + 1)) :
        (∑ ρ : facesOfCard K (d + 1) with σ.val ⊆ ρ.val, (X.topLaw ρ).toReal) =
        ∑ ρ : facesOfCard K (d + 1), if σ.val ⊆ ρ.val then (X.topLaw ρ).toReal else 0 :=
      Finset.sum_filter _ _
    simp_rw [step]
    rw [Finset.sum_comm, Finset.mul_sum,
      Finset.sum_filter (fun ρ : facesOfCard K (d + 1) => τ.val ⊆ ρ.val)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : τ.val.card = n := (Finset.mem_filter.mp τ.property).2
    split
    · next h =>
        rw [X.intervalCard ρ τ.val h (n + 1) (by rw [hc]; exact Nat.le_succ _),
          hc, Nat.add_sub_cancel_left, Nat.choose_one_right]
    · next h =>
        rw [Finset.filter_false_of_mem fun σ _ hs => h (hs.1.trans hs.2)]
        simp
  have h₁ : (0 : ℝ) < (d + 1).choose (n + 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.succ_le_succ hn))
  have h₀ : (0 : ℝ) < (d + 1).choose n := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_succ_of_le hn))
  have hchoose : ((d + 1).choose (n + 1) : ℝ) * (n + 1) =
      ((d + 1).choose n : ℝ) * ((d + 1 - n : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (d + 1) n
  simp_rw [X.faceLaw_toReal]
  rw [← Finset.sum_div, hsum, ← mul_div_assoc, div_eq_div_iff h₁.ne' h₀.ne']
  linear_combination -(∑ ρ : facesOfCard K (d + 1) with τ.val ⊆ ρ.val,
    (X.topLaw ρ).toReal) * hchoose

private def pairing (hn : n ≤ d + 1) (f g : facesOfCard K n → ℝ) : ℝ :=
  ∑ τ, (X.faceLaw hn τ).toReal * f τ * g τ

private theorem pairing_comm (hn : n ≤ d + 1) (f g : facesOfCard K n → ℝ) :
    X.pairing hn f g = X.pairing hn g f := by
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

private theorem adjoint (hn : n ≤ d) (f : facesOfCard K n → ℝ)
    (g : facesOfCard K (n + 1) → ℝ) :
    X.pairing (Nat.le_succ_of_le hn) (X.downOperator hn g) f =
      X.pairing (Nat.succ_le_succ hn) (upOperator K n f) g := by
  have scale (τ : facesOfCard K n) :
      (X.faceLaw (Nat.le_succ_of_le hn) τ).toReal * X.downOperator hn g τ =
        (∑ σ : facesOfCard K (n + 1) with τ.val ⊆ σ.val,
          (X.faceLaw (Nat.succ_le_succ hn) σ).toReal * g σ) / (n + 1 : ℝ) := by
    simp only [downOperator, LinearMap.coe_mk, AddHom.coe_mk, X.cofaceMass hn]
    rw [← div_div, mul_div_cancel₀ _ (X.faceLaw_toReal_pos _ τ).ne']
  unfold pairing
  simp_rw [scale, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [upOperator, LinearMap.coe_mk, AddHom.coe_mk, subfaces_eq, Finset.sum_filter,
    Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split <;> ring

private theorem markovSteps (hn : n ≤ d) :
    (Monotone (upOperator K n) ∧ upOperator K n 1 = 1) ∧
    (Monotone (X.downOperator hn) ∧ X.downOperator hn 1 = 1) := by
  have hp : (0 : ℝ) < n + 1 := by positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro f g h σ
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun τ _ => h τ) hp.le
  · ext σ
    have hc : (subfaces σ n).card = n + 1 := by
      rw [subfaces_eq]
      simpa only [Finset.empty_subset, true_and, Finset.card_empty, Nat.sub_zero,
        Nat.choose_succ_self_right] using
        X.intervalCard σ ∅ (Finset.empty_subset _) n (Nat.zero_le _)
    simp only [upOperator, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, Finset.sum_const,
      nsmul_eq_mul, mul_one, hc, Nat.cast_add, Nat.cast_one, div_self hp.ne']
  · intro f g h τ
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (h σ) ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  · ext τ
    simp only [downOperator, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, mul_one,
      X.cofaceMass hn, div_self (mul_pos hp (X.faceLaw_toReal_pos _ τ)).ne']

-- Rescale a nonzero eigenfunction so it is positive somewhere, then take its maximum.
private theorem eigenvalue_le_one {α : Type*} [Finite α] (T : Module.End ℝ (α → ℝ))
    (hT : Monotone T) (h₁ : T 1 = 1) (μ : ℝ) (hμ : T.HasEigenvalue μ) : μ ≤ 1 := by
  let _ := Fintype.ofFinite α
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hv.2
  let w := v x • v
  have hw : T w = μ • w := by
    dsimp only [w]
    rw [map_smul, hv.apply_eq_smul, smul_comm]
  obtain ⟨y, _, hy⟩ := Finset.univ.exists_max_image w ⟨x, Finset.mem_univ _⟩
  have pos : 0 < w y := lt_of_lt_of_le (by
    change 0 < v x * v x
    exact mul_self_pos.mpr hx) (hy x (Finset.mem_univ _))
  have bound : w ≤ w y • (1 : α → ℝ) := fun z => by
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using hy z (Finset.mem_univ _)
  have h := hT bound y
  rw [hw, map_smul, h₁] at h
  exact le_of_mul_le_mul_right (by simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul,
    mul_one, one_mul] using h) pos

/-- For a pure weighted complex of dimension $d$ and $0 \le k < d$, each of the down-up and
up-down walks on real functions of $k$-faces is self-adjoint for the inner product weighted by
$\Pi_k$. The constant-one function is an eigenvector of each walk with eigenvalue $1$, and no
real eigenvalue exceeds $1$. At $k=0$ the down-up walk deletes the sole vertex and draws from
$\Pi_0$. The proof is derived here in Lean. Background references for these walks:

Source:
- [T. Kaufman and D. Mass, *High dimensional random walks and colorful expansion*
  (ITCS 2017, arXiv:1604.02947)][kaufman2017colorful] (not read; unverified).
- [T. Kaufman and I. Oppenheim, *High order random walks: beyond spectral gap*
  (APPROX-RANDOM 2018; Combinatorica 40 (2020), arXiv:1707.02799)][kaufman2020highorder]
  (not read; unverified).
- [V. L. Alev and L. C. Lau, *Improved analysis of higher order random walks and applications*
  (STOC 2020, arXiv:2001.02827)][alev2020higherorder] (not read; unverified). -/
theorem faceWalks_selfAdjoint_topEigenvector (hk : k < d) :
    ∀ T : Module.End ℝ (facesOfCard K (k + 1) → ℝ),
      T = X.downUpWalk hk.le ∨ T = X.upDownWalk hk →
        (∀ f g, (∑ τ, (X.faceLaw (Nat.succ_le_succ hk.le) τ).toReal * T f τ * g τ) =
          ∑ τ, (X.faceLaw (Nat.succ_le_succ hk.le) τ).toReal * f τ * T g τ) ∧
        T.HasEigenvector 1 (fun _ => 1) ∧ ∀ μ, T.HasEigenvalue μ → μ ≤ 1 := by
  intro T hT
  have hm : Monotone T ∧ T 1 = 1 := by
    rcases hT with rfl | rfl
    · obtain ⟨⟨hu, hu₁⟩, hd, hd₁⟩ := X.markovSteps hk.le
      exact ⟨hu.comp hd, by rw [downUpWalk, LinearMap.comp_apply, hd₁, hu₁]⟩
    · obtain ⟨⟨hu, hu₁⟩, hd, hd₁⟩ := X.markovSteps (n := k + 1) hk
      exact ⟨hd.comp hu, by rw [upDownWalk, LinearMap.comp_apply, hu₁, hd₁]⟩
  refine ⟨?_, ?_, eigenvalue_le_one T hm.1 hm.2⟩
  · intro f g
    change X.pairing (Nat.succ_le_succ hk.le) (T f) g = X.pairing _ f (T g)
    rw [X.pairing_comm _ f]
    rcases hT with rfl | rfl
    · simp only [downUpWalk, LinearMap.comp_apply, ← X.adjoint hk.le]
      exact X.pairing_comm _ _ _
    · simp only [upDownWalk, LinearMap.comp_apply, X.adjoint (n := k + 1) hk]
      exact X.pairing_comm _ _ _
  · refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [one_smul]
      exact hm.2
    · obtain ⟨τ, _⟩ := (X.faceLaw (Nat.succ_le_succ hk.le)).support_nonempty
      exact fun h => one_ne_zero (congrFun h τ)

end MathlibExt.Combinatorics.PureWeightedComplex
