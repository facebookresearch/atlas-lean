/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Full circulant Hadamard matrices and cyclic difference sets

For a negative support $D$, translation by a nonzero shift $g$ gives a row inner product
$n-4|D|+4|D\cap(g+D)|$. Normalizing the common row sum to be positive selects the smaller
support. The correspondence is an order reduction, not a classification of possible orders.
-/

public section

open Finset

namespace Matrix

variable {n : ℕ} [NeZero n]

private abbrev signOf (D : Finset (ZMod n)) (x : ZMod n) : ℤ := if x ∈ D then -1 else 1

private lemma sum_signOf (D : Finset (ZMod n)) :
    ∑ x, signOf D x = (n : ℤ) - 2 * D.card := by
  have he (x : ZMod n) : signOf D x = 1 - 2 * (if x ∈ D then 1 else 0 : ℤ) := by
    by_cases h : x ∈ D <;> simp [signOf, h]
  simp [he, sum_sub_distrib, mul_comm]

private lemma gram_shift (D : Finset (ZMod n)) (i j : ZMod n) :
    (circulant (signOf D) * (circulant (signOf D))ᴴ) i j =
      (n : ℤ) - 4 * D.card + 4 * (D.filter fun x ↦ x - (i - j) ∈ D).card := by
  let g := i - j
  let s := signOf D
  let b (x : ZMod n) : ℤ := if x ∈ D then 1 else 0
  have hsum : ∑ x, b x = (D.card : ℤ) := by simp [b]
  have hshift : ∑ x, b (x - g) = (D.card : ℤ) := ((Equiv.subRight g).sum_comp b).trans hsum
  have hprod : ∑ x, b x * b (x - g) = ((D.filter fun x ↦ x - g ∈ D).card : ℤ) := by
    have hf (x) : b x * b (x - g) = (if x ∈ D.filter (fun y ↦ y - g ∈ D) then 1 else 0 : ℤ) := by
      by_cases h : x ∈ D <;> by_cases h' : x - g ∈ D <;> simp [b, h, h']
    simp only [hf, sum_boole, filter_mem_eq_inter, univ_inter]
  have hex (x : ZMod n) : s x * s (x - g) =
      1 - 2 * b x - 2 * b (x - g) + 4 * (b x * b (x - g)) := by
    by_cases h₁ : x ∈ D <;> by_cases h₂ : x - g ∈ D <;> norm_num [s, signOf, b, h₁, h₂]
  calc
    _ = ∑ x, s (i - x) * s ((i - x) - g) := by
      change (∑ x, s (i - x) * star (s (j - x))) = _
      rw [show (fun x ↦ s (i - x) * s (i - x - g)) = fun x ↦ s (i - x) * s (j - x) by
        funext x; rw [show i - x - g = j - x by dsimp [g]; abel]]
      simp
    _ = ∑ x, s x * s (x - g) := (Equiv.subLeft i).sum_comp (fun x ↦ s x * s (x - g))
    _ = _ := by
      simp_rw [hex]
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum, hshift, hprod, sum_const,
        card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      dsimp [g]; ring

/-- **Row orthogonality of a circulant sign matrix from its negative support.**
Let $D$ be a subset of $\mathbb Z/n\mathbb Z$ with $n\ge1$. Put $H_{ij}=-1$ if $i-j\in D$
and $H_{ij}=1$ otherwise. Then $H$ is Hadamard if and only if, for every nonzero $g$,
$4|D\cap(g+D)|+n=4|D|$. The intersection counts ordered differences $x-y=g$ with $x,y\in D$.

Source: K. H. Leung and B. Schmidt, *New Restrictions on Possible Orders of Circulant Hadamard
Matrices*, Designs, Codes and Cryptography 64 (2012), 143–151, §2, Lemma 2.1 and Result 2.2,
pp. 3–4 of the authors' copy (https://personal.ntu.edu.sg/bernhard/Publications/pub/chdm.pdf),
for the difference multiplicities and the Hadamard-to-difference-set implication. The stated
entrywise criterion for a prescribed support is derived here. -/
theorem isHadamard_circulant_sign_iff (D : Finset (ZMod n)) :
    (circulant (fun x : ZMod n ↦ if x ∈ D then (-1 : ℤ) else 1)).IsHadamard ↔
      ∀ g : ZMod n, g ≠ 0 → 4 * (D.filter fun x ↦ x - g ∈ D).card + n = 4 * D.card := by
  let H := circulant (signOf D)
  change H.IsHadamard ↔ _
  constructor
  · intro h g hg
    have h0 : (H * Hᴴ) g 0 = 0 := by rw [h.mul_conjTranspose]; simp [hg]
    rw [gram_shift] at h0
    simp only [sub_zero] at h0
    omega
  · intro hd
    apply IsHadamard.of_mul_conjTranspose
    · intro i j; apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
      change signOf D (i - j) = 1 ∨ _
      by_cases hij : i - j ∈ D <;> simp [H, signOf, hij]
    · ext i j
      rw [gram_shift]
      by_cases hij : i = j
      · subst j; simp
      · have h := hd (i - j) (sub_ne_zero.mpr hij)
        simp [hij]; omega
    · exact IsRegular.of_ne_zero (by simp [ZMod.card, NeZero.ne n])

private lemma normalized_support {v : ZMod n → ℤ} (hv : (circulant v).IsHadamard)
    (hn : 1 < n) (hpos : 0 ≤ ∑ x, v x) :
    ∃ (u : ℕ) (D : Finset (ZMod n)), 0 < u ∧ n = 4 * u ^ 2 ∧ D.card + u = 2 * u ^ 2 ∧
      ∀ g : ZMod n, g ≠ 0 → (D.filter fun x ↦ x - g ∈ D).card + u = u ^ 2 := by
  let D := univ.filter fun x ↦ v x = -1
  have he (x : ZMod n) : v x = signOf D x := by
    have hx := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hv.apply_mem x 0)
    simp only [circulant_apply, sub_zero] at hx
    rcases hx with h | h <;> simp [D, signOf, h]
  have hD : (circulant (signOf D)).IsHadamard := (funext he) ▸ hv
  have hc := (isHadamard_circulant_sign_iff D).mp hD
  let s := ∑ x, v x
  have hsum : s = (n : ℤ) - 2 * D.card := by simpa only [s, he] using sum_signOf D
  have hsq : (n : ℤ) = s * s := by
    have hnz : IsRegular (Fintype.card (ZMod n) : ℤ) := IsRegular.of_ne_zero (by simp [NeZero.ne n])
    have hh := hv.card_eq_star_mul_of_const_row_sum hnz (s := s)
      (fun i ↦ (Equiv.subLeft i).sum_comp v)
    simpa only [ZMod.card, star_trivial] using hh
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero
  have hc1 := hc 1 h1
  let u := s.toNat / 2
  have hu : s = 2 * (u : ℤ) := by dsimp [u]; change 0 ≤ s at hpos; omega
  have hn' : n = 4 * u ^ 2 := by
    exact_mod_cast (show (n : ℤ) = 4 * (u : ℤ) ^ 2 by rw [hsq, hu]; ring)
  refine ⟨u, D, ?_, hn', ?_, ?_⟩
  · by_contra! h
    have hz : u = 0 := by omega
    rw [hz] at hn'; norm_num at hn'; omega
  · omega
  · intro g hg; have hh := hc g hg; omega

private lemma int_exists_iff (hn : 1 < n) :
    (∃ v : ZMod n → ℤ, (circulant v).IsHadamard) ↔
      ∃ (u : ℕ) (D : Finset (ZMod n)), 0 < u ∧ n = 4 * u ^ 2 ∧ D.card + u = 2 * u ^ 2 ∧
        ∀ g : ZMod n, g ≠ 0 → (D.filter fun x ↦ x - g ∈ D).card + u = u ^ 2 := by
  constructor
  · rintro ⟨v, hv⟩
    by_cases h : 0 ≤ ∑ x, v x
    · exact normalized_support hv hn h
    · have hv' : (circulant (-v)).IsHadamard := by rw [circulant_neg]; exact hv.neg
      exact normalized_support hv' hn (by simp; omega)
  · rintro ⟨u, D, _, hu, hk, hD⟩
    refine ⟨signOf D, (isHadamard_circulant_sign_iff D).mpr ?_⟩
    intro g hg; have hh := hD g hg; omega

private lemma cast_circulant_iff (v : ZMod n → ℤ) (hs : ∀ x, v x = 1 ∨ v x = -1) :
    (circulant fun x ↦ (v x : ℝ)).IsHadamard ↔ (circulant v).IsHadamard := by
  have gram (i j : ZMod n) :
      (∑ k, (v (i - k) : ℝ) * v (j - k)) = ((∑ k, v (i - k) * v (j - k) : ℤ) : ℝ) := by
    push_cast; rfl
  have entry (i j : ZMod n) : v (i - j) ∈ unitary ℤ :=
    Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hs _)
  have entry' (i j : ZMod n) : (v (i - j) : ℝ) ∈ unitary ℝ := by
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mpr
    rcases hs (i - j) with h | h <;> simp [h]
  constructor
  · intro h
    apply IsHadamard.of_mul_conjTranspose entry _ (IsRegular.of_ne_zero (by simp [NeZero.ne n]))
    ext i j
    have he := congrArg (fun A : Matrix (ZMod n) (ZMod n) ℝ ↦ A i j) h.mul_conjTranspose
    simp only [Matrix.mul_apply, conjTranspose_apply, circulant_apply, star_trivial, gram,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ZMod.card] at he ⊢
    by_cases hij : i = j
    · simp only [ite_eq_left hij, mul_one] at he ⊢; exact_mod_cast he
    · simp only [ite_eq_right hij, mul_zero] at he ⊢; exact_mod_cast he
  · intro h
    apply IsHadamard.of_mul_conjTranspose (A := circulant (fun x ↦ (v x : ℝ))) entry' _
      (IsRegular.of_ne_zero (by simp [NeZero.ne n]))
    ext i j
    have he := congrArg (fun A : Matrix (ZMod n) (ZMod n) ℤ ↦ A i j) h.mul_conjTranspose
    simp only [Matrix.mul_apply, conjTranspose_apply, circulant_apply, star_trivial, gram,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ZMod.card] at he ⊢
    by_cases hij : i = j
    · simp only [ite_eq_left hij, mul_one] at he ⊢; exact_mod_cast he
    · simp only [ite_eq_right hij, mul_zero] at he ⊢; exact_mod_cast he

/-- **Circulant Hadamard matrices and cyclic Hadamard difference sets.**
For $n>1$, a real circulant Hadamard matrix of order $n$ exists exactly when
$n=4u^2$ for some positive integer $u$ and the cyclic group of order $n$ has a subset $D$ of
size $2u^2-u$ in which every nonzero residue has exactly $u^2-u$ representations as an ordered
difference of members of $D$.

Source: K. H. Leung and B. Schmidt, *New Restrictions on Possible Orders of Circulant Hadamard
Matrices*, Designs, Codes and Cryptography 64 (2012), 143–151, §1, Result 1.2 and §2,
Result 2.2, pp. 2, 4 of the authors' copy
(https://personal.ntu.edu.sg/bernhard/Publications/pub/chdm.pdf), for the necessary square
order and the forward implication. The converse construction is derived here. -/
theorem exists_isHadamard_circulant_iff_differenceSet (hn : 1 < n) :
    (∃ v : ZMod n → ℝ, (circulant v).IsHadamard) ↔
      ∃ (u : ℕ) (D : Finset (ZMod n)), 0 < u ∧ n = 4 * u ^ 2 ∧ D.card + u = 2 * u ^ 2 ∧
        ∀ g : ZMod n, g ≠ 0 → (D.filter fun x ↦ x - g ∈ D).card + u = u ^ 2 := by
  rw [← int_exists_iff hn]
  constructor
  · rintro ⟨v, hv⟩
    let w (x : ZMod n) : ℤ := if v x = -1 then -1 else 1
    have hs (x) : w x = 1 ∨ w x = -1 := by dsimp [w]; split <;> simp
    have hcast (x) : (w x : ℝ) = v x := by
      have h := Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hv.apply_mem x 0)
      simp only [circulant_apply, sub_zero] at h
      rcases h with h | h <;> norm_num [w, h]
    exact ⟨w, (cast_circulant_iff w hs).mp (by simpa only [hcast] using hv)⟩
  · rintro ⟨v, hv⟩
    refine ⟨_, (cast_circulant_iff v fun x ↦ ?_).mpr hv⟩
    simpa only [circulant_apply, sub_zero] using
      Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hv.apply_mem x 0)

end Matrix
