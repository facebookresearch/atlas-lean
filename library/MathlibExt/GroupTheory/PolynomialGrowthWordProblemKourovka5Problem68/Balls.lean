/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Word balls and normalized harmonic functions

We take the entire unit ball as the symmetric set of steps, including the identity.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

variable {G : Type} [Group G] {m : ℕ} (P : Group.Generators G (Fin m))

/-- The finite word ball centered at the identity. -/
def ball (r : ℕ) : Finset G :=
  (show {g : G | P.wordLength g ≤ r}.Finite from
    Set.finite_coe_iff.mp (P.finite_wordLength_le r)).toFinset

/-- Membership in the finite ball is the original word-length bound. -/
@[simp] lemma mem_ball {x : G} {r : ℕ} : x ∈ ball P r ↔ P.wordLength x ≤ r := by
  simp [ball]

/-- The cardinality of the finite word ball is the growth function. -/
lemma card_ball (r : ℕ) : (ball P r).card = P.growth r := by
  exact (Set.ncard_eq_toFinset_card {g | P.wordLength g ≤ r}
    (Set.finite_coe_iff.mp (P.finite_wordLength_le r))).symm

/-- Word balls increase with the radius. -/
lemma ball_mono : Monotone (ball P) := by
  intro a b hab x hx
  exact (mem_ball P).mpr (((mem_ball P).mp hx).trans hab)

/-- Every word ball has positive cardinality because it contains the identity. -/
lemma ball_pos (r : ℕ) : 0 < (ball P r).card := by
  rw [card_ball]
  exact P.growth_pos_of_finite P.finite_wordLength_le r

/-- Every signed generator is a step. -/
lemma letter_mem (i : Fin m) (b : Bool) : cond b (P.val i) (P.val i)⁻¹ ∈ ball P 1 := by
  simpa using P.wordLength_wordProd_le [(i, b)]

/-- A uniform bound on edge differences gives the corresponding bound along any word. -/
lemma along_word (u : G → ℝ) {M : ℝ}
    (h : ∀ x, ∀ s ∈ ball P 1, |u (x * s) - u x| ≤ M) (x y : G) :
    |u (x * y) - u x| ≤ P.wordLength y * M := by
  obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic y
  rw [hl.eq]
  clear hl
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    obtain ⟨i, b⟩ := a
    rw [P.wordProd_cons, ← mul_assoc, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (ih _) (h _ _ (letter_mem P i b)))

/-- The word length of a natural power is at most the exponent times the original length,
by `norm_pow_le_mul_norm` for `Group.Generators.normedGroup`. -/
lemma power_length (g : G) (i : ℕ) : P.wordLength (g ^ i) ≤ i * P.wordLength g := by
  let _ := P.normedGroup
  have h : (P.wordLength (g ^ i) : ℝ) ≤ i * (P.wordLength g : ℝ) :=
    norm_pow_le_mul_norm (a := g) (n := i)
  exact_mod_cast h

/-- Balls of an infinite group have unbounded cardinality. -/
lemma large_ball [Infinite G] (N : ℕ) : ∃ r, N < (ball P r).card := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq G (N + 1)
  refine ⟨s.sup P.wordLength, Nat.succ_le_iff.mp ?_⟩
  rw [Nat.succ_eq_add_one, ← hs]
  exact Finset.card_le_card fun x hx => (mem_ball P).mpr (Finset.le_sup hx)

/-- The sum of increments over the symmetric unit ball. -/
def laplace (u : G → ℝ) (x : G) : ℝ := ∑ s ∈ ball P 1, (u (x * s) - u x)

/-- Harmonic functions vanishing at the identity with bounded edge increments. -/
def harmonic : Submodule ℝ (G → ℝ) where
  carrier := {u | u 1 = 0 ∧ (∀ x, laplace P u x = 0) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ∀ s ∈ ball P 1, |u (x * s) - u x| ≤ M}
  zero_mem' := ⟨rfl, by simp [laplace], 0, le_rfl, by simp⟩
  add_mem' := by
    rintro u v ⟨hu, h, M, hM, hm⟩ ⟨hv, h', N, hN, hn⟩
    refine ⟨by simp [hu, hv], ?_, M + N, add_nonneg hM hN, ?_⟩
    · intro x
      simpa only [laplace, Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib, zero_add]
        using congrArg₂ (· + ·) (h x) (h' x)
    · intro x s hs
      simp only [Pi.add_apply, add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (hm x s hs) (hn x s hs))
  smul_mem' := by
    rintro c u ⟨hu, h, M, hM, hm⟩
    refine ⟨by simp [hu], ?_, |c| * M, by positivity, ?_⟩
    · intro x
      simp only [laplace, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
      exact mul_eq_zero_of_right c (h x)
    · intro x s hs
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hm _ _ hs) (abs_nonneg _)

/-- Square mass of a function on the radius `r` ball. -/
def mass (r : ℕ) (u : G → ℝ) : ℝ := ∑ x ∈ ball P r, u x ^ 2

/-- Restriction of a normalized harmonic function to a finite ball with the Euclidean norm. -/
def restrict (r : ℕ) : harmonic P →ₗ[ℝ] EuclideanSpace ℝ (ball P r) where
  toFun u := WithLp.toLp 2 fun x => u.val x.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The squared Euclidean norm of a restriction is its mass. -/
lemma restrict_sq (r : ℕ) (u : harmonic P) : ‖restrict P r u‖ ^ 2 = mass P r u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_coe_sort _ (fun x => u.val x ^ 2)

end MathlibExt.GroupTheory.PolynomialGrowth
