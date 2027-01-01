/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FordMoments.Insertion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The finite Ford law and its joint probability recursion

At a fixed size the distribution is a finite sum over all histories. We represent it by the
linear functional taking any real test to its expectation. This avoids choosing a probability
space for the sequence of random draws. The recursion is on trees, not on count pairs.

## References

* Gursharn Kaur, Kwok Pui Choi and Taoyang Wu, "Distributions of cherries and pitchforks for
  the Ford model", Theoretical Population Biology 149 (2023), 27–38,
  <https://doi.org/10.1016/j.tpb.2022.12.002>; numbering as in arXiv:2110.02850:
  Theorem 4.1, Proposition 4.2 (not read; unverified).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Phylogenetics.FordMoments

open MathlibExt.Biology.Phylogenetics.TreeCount
open FordAlphaModel

/-- Expectation under Ford growth by one edge insertion at a time. The first two trees are
fixed. At `n ≥ 2` every insertion on the current tree contributes its Ford weight divided by
`n - α`. The value at size zero is auxiliary. -/
def treeMean (α : ℝ) : ℕ → (PlaneTree ℕ → ℝ) →ₗ[ℝ] ℝ
  | 0 => 0
  | 1 => LinearMap.proj (.leaf 1)
  | 2 => LinearMap.proj initTree
  | k + 3 => (((k : ℝ) + 2) - α)⁻¹ •
      (treeMean α (k + 2)).comp (LinearMap.pi (insertSum α (k + 3)))

/-- Expectation of a function of `(Aₙ,Cₙ)`, in pitchfork, cherry order. -/
def mean (α : ℝ) (n : ℕ) : (ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ :=
  (treeMean α n).comp (LinearMap.pi fun t ↦
    (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ ↦ ℝ) (cherryCount t : ℝ)).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ ↦ ℝ → ℝ) (pitchforkCount t : ℝ)))

variable {α : ℝ} {n : ℕ}

/-- The total weight of the current tree is positive from the initial cherry onward. -/
theorem denominator_pos (hα : α ∈ Set.Icc (0 : ℝ) 1) (hn : 2 ≤ n) : 0 < (n : ℝ) - α := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith [hα.2]

private theorem tree_step (α : ℝ) (hn : 2 ≤ n) (g : PlaneTree ℕ → ℝ) :
    treeMean α (n + 1) g = (n - α)⁻¹ * treeMean α n (fun t ↦ insertSum α (n + 1) t g) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [treeMean]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rfl

private theorem tree_congr (α : ℝ) (hn : 2 ≤ n) {f g : PlaneTree ℕ → ℝ}
    (e : ∀ t : PlaneTree ℕ, t.leaves.card = n → f t = g t) : treeMean α n f = treeMean α n g := by
  induction n, hn using Nat.le_induction generalizing f g with
  | base => exact e initTree (by simp [initTree, PlaneTree.leaves])
  | succ n hn ih =>
    rw [tree_step α hn, tree_step α hn]
    congr 1
    apply ih
    intro t ht
    apply insertSum_congr_size
    intro s hs
    exact e s (by omega)

/-- In the Ford parameter range the expectation on `n ≥ 2` leaves is nonnegative on
nonnegative tests. -/
theorem mean_nonneg (hα : α ∈ Set.Icc (0 : ℝ) 1) (hn : 2 ≤ n) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a c, 0 ≤ f a c) : 0 ≤ mean α n f := by
  suffices ∀ g : PlaneTree ℕ → ℝ, (∀ t, 0 ≤ g t) → 0 ≤ treeMean α n g from
    this (fun t ↦ f (pitchforkCount t) (cherryCount t)) (fun _ ↦ hf _ _)
  induction n, hn using Nat.le_induction with
  | base => exact fun _ hg ↦ hg initTree
  | succ n hn ih =>
    intro g hg
    rw [tree_step α hn]
    exact mul_nonneg (inv_nonneg.mpr (denominator_pos hα hn).le)
      (ih _ fun t ↦ insertSum_nonneg α _ hα t g hg)

/-- Unnormalized one-step identity for an arbitrary test of the two counts. -/
theorem mean_step (hα : α ∈ Set.Icc (0 : ℝ) 1) (hn : 2 ≤ n) (f : ℝ → ℝ → ℝ) :
    (n - α) * mean α (n + 1) f = mean α n (fun a c ↦ fourTerms α n a c f) := by
  change (n - α) * treeMean α (n + 1) (fun s ↦ f (pitchforkCount s) (cherryCount s)) =
    treeMean α n (fun s ↦ fourTerms α n (pitchforkCount s) (cherryCount s) f)
  rw [tree_step α hn, mul_inv_cancel_left₀ (denominator_pos hα hn).ne']
  apply tree_congr α hn
  intro t ht
  rw [insertSum_counts, ht]

/-- Normalization of the finite Ford law on the count pair at size `n ≥ 2`. -/
theorem mean_one (hα : α ∈ Set.Icc (0 : ℝ) 1) (hn : 2 ≤ n) :
    mean α n (fun _ _ ↦ 1) = 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    apply mul_left_cancel₀ (denominator_pos hα hn).ne'
    rw [mean_step hα hn]
    have eq : (fun a c ↦ fourTerms α n a c (fun _ _ ↦ 1)) =
        (n - α) • (fun _ _ : ℝ ↦ (1 : ℝ)) := by
      funext a c
      simp only [fourTerms, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eq, map_smul, ih, smul_eq_mul]

/-- Indicator of a count pair. In particular, negative indices have zero weight on trees. -/
def point (a c x y : ℝ) : ℝ := if x = a ∧ y = c then 1 else 0

/-- Probability of `a` pitchforks and `c` cherries, defined also for indices outside the
support so the same recursion works on the boundary. -/
def joint (α : ℝ) (n : ℕ) (a c : ℝ) : ℝ := mean α n (point a c)

private theorem weight_point (a c : ℝ) (w : ℝ → ℝ → ℝ) :
    (fun x y ↦ w x y * point a c x y) = w a c • point a c := by
  funext x y
  simp only [point, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i h
    rw [h.1, h.2]
  · simp

private theorem incoming (α m a c : ℝ) : (fun x y ↦ fourTerms α m x y (point a c)) =
    (2 * a + α * (m - a - c - 1)) • point a c +
    ((1 - α) * (a + 1)) • point (a + 1) (c - 1) +
    ((2 - α) * (c - a + 1)) • point (a - 1) c +
    ((1 - α) * (m - a - 2 * c + 2)) • point a (c - 1) := by
  have down (x y : ℝ) : point a c (x - 1) (y + 1) = point (a + 1) (c - 1) x y := by
    simp only [point, sub_eq_iff_eq_add, eq_sub_iff_add_eq]
  have up (x y : ℝ) : point a c (x + 1) y = point (a - 1) c x y := by
    simp only [point, eq_sub_iff_add_eq]
  have right (x y : ℝ) : point a c x (y + 1) = point a (c - 1) x y := by
    simp only [point, eq_sub_iff_add_eq]
  simp only [fourTerms, down, up, right]
  have e₁ := weight_point a c (fun x y ↦ 2 * x + α * (m - x - y - 1))
  have e₂ := weight_point (a + 1) (c - 1) (fun x _ ↦ (1 - α) * x)
  have e₃ := weight_point (a - 1) c (fun x y ↦ (2 - α) * (y - x))
  have e₄ := weight_point a (c - 1) (fun x y ↦ (1 - α) * (m - x - 2 * y))
  rw [show c - (a - 1) = c - a + 1 by ring] at e₃
  rw [show m - a - 2 * (c - 1) = m - a - 2 * c + 2 by ring] at e₄
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  rfl

/-- The joint probability recursion, including its zero-mass boundary terms. It holds for
all real target coordinates, hence for all integer counts in the stated range. -/
theorem joint_step (hα : α ∈ Set.Icc (0 : ℝ) 1) (hn : 2 ≤ n) (a c : ℝ) :
    joint α (n + 1) a c =
      (2 * a + α * (n - a - c - 1)) / (n - α) * joint α n a c +
      (1 - α) * (a + 1) / (n - α) * joint α n (a + 1) (c - 1) +
      (2 - α) * (c - a + 1) / (n - α) * joint α n (a - 1) c +
      (1 - α) * (n - a - 2 * c + 2) / (n - α) * joint α n a (c - 1) := by
  unfold joint
  apply mul_left_cancel₀ (denominator_pos hα hn).ne'
  rw [mean_step hα hn, incoming]
  simp only [map_add, map_smul, smul_eq_mul]
  have h := denominator_pos hα hn
  field_simp

end Domains.Biology.Phylogenetics.FordMoments
