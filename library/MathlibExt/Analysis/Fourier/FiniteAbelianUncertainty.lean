/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.FiniteAbelianDFT
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Uncertainty principle on a finite abelian group

A function on a finite abelian group and its discrete Fourier transform
cannot both be concentrated on small sets. This is the Donoho–Stark
uncertainty principle: if `f : G → ℂ` is nonzero, then

  `|G| ≤ |supp f| * |supp f̂|`.

The proof is the classical one. Fourier inversion writes each value
`f x` as an average over the Fourier support, Cauchy–Schwarz bounds that
average by the `ℓ²` mass of `f̂`, and Plancherel identifies the `ℓ²` mass
of `f̂` with `|G|` times the `ℓ²` mass of `f`. We prove the principle in
the stronger "concentration" form: if `f̂` vanishes outside `B`, then the
`ℓ²` mass of `f` on any set `A` is at most `(|A| * |B| / |G|)` times the
total `ℓ²` mass of `f` (and dually, with the roles of `f` and `f̂`
exchanged). The Donoho–Stark bound and the nonvanishing corollary follow by
taking `A` and `B` to be the supports.

This is a companion to the Fourier material of
`v1/Atlas/IntroductionToFunctionalAnalysis` (the Fejér theorem, Fourier
series, the Riemann–Lebesgue lemma) and to the discrete Fourier transform
`dftFun` in `MathlibExt/Analysis/Fourier/FiniteAbelianDFT.lean`. It is not
one of the 72 v1 targets. The finite-group uncertainty principle is not in
the pinned Mathlib (which has character orthogonality and Pontryagin
duality, but no support-product bound) or in base MathlibExt.

Sources: D. Donoho and P. Stark, "Uncertainty principles and signal
recovery", *SIAM Journal on Applied Mathematics* 49 (1989), 906–931;
T. Tao, "An uncertainty principle for cyclic groups of prime order",
*Mathematical Research Letters* 12 (2005), 121–127 (for the prime-order
refinement, which is not proved here).

## Main declarations

* `sum_norm_sq_dftFun` : Plancherel in squared-norm form.
* `norm_sq_le_of_dftFun_eq_zero_of_notMem` : pointwise bound for `f x`
  in terms of the size of a set containing the Fourier support.
* `sum_norm_sq_le_of_dftFun_eq_zero_of_notMem` : concentration of `f`
  on `A` when `f̂` vanishes outside `B`.
* `sum_norm_sq_dftFun_le_of_eq_zero_of_notMem` : the dual concentration
  bound for `f̂` when `f` vanishes outside `A`.
* `card_le_mul_card_filter_support` : the Donoho–Stark bound
  `|G| ≤ |supp f| * |supp f̂|`.
* `eq_zero_of_card_mul_card_lt_card` : no nonzero `f` is supported in
  `A` with Fourier support in `B` when `|A| * |B| < |G|`.
-/

@[expose] public section

open scoped BigOperators
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted

namespace MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Characters of a finite abelian group have absolute value one.** Let $G$ be a finite abelian
group and let $\psi$ be an additive character of $G$ with values in $\mathbb{C}$, that is, a map
$\psi : G \to \mathbb{C}$ with $\psi(0) = 1$ and $\psi(a + b) = \psi(a)\psi(b)$. Then
$|\psi(x)| = 1$ for every $x \in G$. -/
@[deprecated AddChar.norm_apply +typeChanged (since := "2026-11-09")]
theorem norm_addChar_apply (ψ : AddChar G ℂ) (x : G) : ‖ψ x‖ = 1 := ψ.norm_apply x

/-- **Squared-norm Plancherel identity for the finite Fourier transform.** Let $G$ be a finite
abelian group and $f : G \to \mathbb{C}$, with discrete Fourier transform $\hat f$. Then
$\sum_{\psi} |\hat f(\psi)|^2 = |G| \sum_{x \in G} |f(x)|^2$, where $\psi$ runs over all
additive characters of $G$. -/
theorem sum_norm_sq_dftFun (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖dftFun f ψ‖ ^ 2
      = (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  have h := dft_plancherel f f
  have h1 : ∀ z : ℂ, star z * z = ((‖z‖ : ℂ)) ^ 2 := by
    intro z
    rw [RCLike.star_def, RCLike.conj_mul]
    norm_cast
  rw [Finset.sum_congr rfl (fun x _ => h1 (f x)),
    Finset.sum_congr rfl (fun ψ _ => h1 (dftFun f ψ))] at h
  have hN : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 : (∑ ψ : AddChar G ℂ, ((‖dftFun f ψ‖ : ℂ)) ^ 2) =
      (Fintype.card G : ℂ) * ∑ x : G, ((‖f x‖ : ℂ)) ^ 2 := by
    calc (∑ ψ : AddChar G ℂ, ((‖dftFun f ψ‖ : ℂ)) ^ 2)
        = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ *
            ∑ ψ : AddChar G ℂ, ((‖dftFun f ψ‖ : ℂ)) ^ 2) := by
          rw [mul_inv_cancel_left₀ hN]
      _ = (Fintype.card G : ℂ) * ∑ x : G, ((‖f x‖ : ℂ)) ^ 2 := by rw [← h]
  exact_mod_cast h2

/-- **Restricting a unimodular-weighted sum to the support.** Let $S$ be a finite subset of a
finite type $\iota$, let $w, v : \iota \to \mathbb{C}$ with $|w(i)| = 1$ for every $i$, and suppose
$v(i) = 0$ for every $i \notin S$. Then $|\sum_{i} w(i) v(i)| \le \sum_{i \in S} |v(i)|$. -/
private lemma norm_sum_mul_le_sum_norm_of_eq_zero {ι : Type*} [Fintype ι] (S : Finset ι)
    (w v : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, i ∉ S → v i = 0) :
    ‖∑ i, w i * v i‖ ≤ ∑ i ∈ S, ‖v i‖ := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hv i hi])]
  calc ‖∑ i ∈ S, w i * v i‖ ≤ ∑ i ∈ S, ‖w i * v i‖ := norm_sum_le _ _
    _ = ∑ i ∈ S, ‖v i‖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [norm_mul, hw i, one_mul]

/-- **Cauchy–Schwarz for a partial sum of norms.** Let $S$ be a finite subset of a finite type
$\iota$ and let $g : \iota \to \mathbb{C}$. Then
$(\sum_{i \in S} |g(i)|)^2 \le |S| \sum_{i} |g(i)|^2$, where the last sum runs over all of
$\iota$. -/
private lemma sq_sum_norm_le_card_mul_sum_norm_sq {ι : Type*} [Fintype ι] (S : Finset ι)
    (g : ι → ℂ) : (∑ i ∈ S, ‖g i‖) ^ 2 ≤ S.card * ∑ i, ‖g i‖ ^ 2 :=
  calc (∑ i ∈ S, ‖g i‖) ^ 2 ≤ S.card * ∑ i ∈ S, ‖g i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ S.card * ∑ i, ‖g i‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

/-- **Pointwise bound from a small Fourier support.** Let $G$ be a finite abelian group, let
$f : G \to \mathbb{C}$, and let $B$ be a set of additive characters of $G$ such that the discrete
Fourier transform $\hat f$ vanishes outside $B$. Then for every $x \in G$,
$|f(x)|^2 \le \frac{|B|}{|G|} \sum_{y \in G} |f(y)|^2$. -/
theorem norm_sq_le_of_dftFun_eq_zero_of_notMem {f : G → ℂ}
    {B : Finset (AddChar G ℂ)} (hB : ∀ ψ, ψ ∉ B → dftFun f ψ = 0) (x : G) :
    ‖f x‖ ^ 2 ≤ (B.card / Fintype.card G) * ∑ y : G, ‖f y‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set S : ℝ := ∑ ψ ∈ B, ‖dftFun f ψ‖ with hS
  have hnorm : ‖f x‖ ≤ (Fintype.card G : ℝ)⁻¹ * S := by
    rw [dft_inversion f x, norm_mul]
    have h1 : ‖(Fintype.card G : ℂ)⁻¹‖ = (Fintype.card G : ℝ)⁻¹ := by
      simp [norm_inv]
    rw [h1]
    gcongr
    exact norm_sum_mul_le_sum_norm_of_eq_zero B (fun ψ => star (ψ x)) (dftFun f)
      (fun ψ => by rw [norm_star, AddChar.norm_apply]) hB
  have hCS : S ^ 2 ≤ B.card * ((Fintype.card G : ℝ) * ∑ y : G, ‖f y‖ ^ 2) := by
    rw [← sum_norm_sq_dftFun]
    exact sq_sum_norm_le_card_mul_sum_norm_sq B (dftFun f)
  calc ‖f x‖ ^ 2 ≤ ((Fintype.card G : ℝ)⁻¹ * S) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (Fintype.card G : ℝ)⁻¹ ^ 2 * S ^ 2 := by ring
    _ ≤ (Fintype.card G : ℝ)⁻¹ ^ 2 * (B.card * ((Fintype.card G : ℝ) * ∑ y : G, ‖f y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _ = (B.card / Fintype.card G) * ∑ y : G, ‖f y‖ ^ 2 := by
        field_simp

/-- **Concentration bound for a function with small Fourier support.** Let $G$ be a finite abelian
group, let $f : G \to \mathbb{C}$, and let $B$ be a set of additive characters of $G$ such that
the discrete Fourier transform $\hat f$ vanishes outside $B$. Then for every $A \subseteq G$,
$\sum_{x \in A} |f(x)|^2 \le \frac{|A| \cdot |B|}{|G|} \sum_{x \in G} |f(x)|^2$. -/
theorem sum_norm_sq_le_of_dftFun_eq_zero_of_notMem {f : G → ℂ}
    {A : Finset G} {B : Finset (AddChar G ℂ)}
    (hB : ∀ ψ, ψ ∉ B → dftFun f ψ = 0) :
    ∑ x ∈ A, ‖f x‖ ^ 2 ≤ (A.card * B.card / Fintype.card G) * ∑ x : G, ‖f x‖ ^ 2 := by
  calc ∑ x ∈ A, ‖f x‖ ^ 2
      ≤ ∑ _x ∈ A, (B.card / Fintype.card G) * ∑ y : G, ‖f y‖ ^ 2 :=
        Finset.sum_le_sum (fun x _ => norm_sq_le_of_dftFun_eq_zero_of_notMem hB x)
    _ = A.card * ((B.card / Fintype.card G) * ∑ y : G, ‖f y‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (A.card * B.card / Fintype.card G) * ∑ x : G, ‖f x‖ ^ 2 := by
        field_simp

/-- **Concentration bound for the Fourier transform of a function with small support.** Let $G$
be a finite abelian group, let $A \subseteq G$, let $B$ be any set of additive characters of $G$,
and let $f : G \to \mathbb{C}$ vanish outside $A$, with discrete Fourier transform $\hat f$. Then
$\sum_{\psi \in B} |\hat f(\psi)|^2 \le \frac{|A| \cdot |B|}{|G|} \sum_{\psi} |\hat f(\psi)|^2$,
where the last sum runs over all additive characters $\psi$ of $G$. -/
theorem sum_norm_sq_dftFun_le_of_eq_zero_of_notMem {f : G → ℂ}
    {A : Finset G} {B : Finset (AddChar G ℂ)}
    (hA : ∀ x, x ∉ A → f x = 0) :
    ∑ ψ ∈ B, ‖dftFun f ψ‖ ^ 2
      ≤ (A.card * B.card / Fintype.card G) * ∑ ψ : AddChar G ℂ, ‖dftFun f ψ‖ ^ 2 := by
  have hN : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  set SA : ℝ := ∑ x ∈ A, ‖f x‖ with hSA
  have hpoint : ∀ ψ : AddChar G ℂ, ‖dftFun f ψ‖ ≤ SA := fun ψ =>
    norm_sum_mul_le_sum_norm_of_eq_zero A ψ f ψ.norm_apply hA
  have hCS : SA ^ 2 ≤ A.card * ∑ x : G, ‖f x‖ ^ 2 :=
    sq_sum_norm_le_card_mul_sum_norm_sq A f
  have hPlan : ∑ x : G, ‖f x‖ ^ 2
      = (Fintype.card G : ℝ)⁻¹ * ∑ ψ : AddChar G ℂ, ‖dftFun f ψ‖ ^ 2 := by
    rw [sum_norm_sq_dftFun]
    field_simp
  calc ∑ ψ ∈ B, ‖dftFun f ψ‖ ^ 2
      ≤ ∑ _ψ ∈ B, SA ^ 2 :=
        Finset.sum_le_sum (fun ψ _ => pow_le_pow_left₀ (norm_nonneg _) (hpoint ψ) 2)
    _ = B.card * SA ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ B.card * (A.card * ((Fintype.card G : ℝ)⁻¹ * ∑ ψ : AddChar G ℂ, ‖dftFun f ψ‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← hPlan]
        exact hCS
    _ = (A.card * B.card / Fintype.card G) * ∑ ψ : AddChar G ℂ, ‖dftFun f ψ‖ ^ 2 := by
        field_simp

/-- **Donoho–Stark uncertainty principle.** Let $G$ be a finite abelian group and let
$f : G \to \mathbb{C}$ be a nonzero function with discrete Fourier transform $\hat f$. Then
$|G| \le |\{x \in G : f(x) \neq 0\}| \cdot |\{\psi : \hat f(\psi) \neq 0\}|$, where $\psi$ ranges
over the additive characters of $G$. -/
theorem card_le_mul_card_filter_support {f : G → ℂ} (hf : f ≠ 0) :
    Fintype.card G ≤
      (Finset.univ.filter (fun x => f x ≠ 0)).card *
        (Finset.univ.filter (fun ψ => dftFun f ψ ≠ 0)).card := by
  set A : Finset G := Finset.univ.filter (fun x => f x ≠ 0) with hA
  set B : Finset (AddChar G ℂ) := Finset.univ.filter (fun ψ => dftFun f ψ ≠ 0) with hB
  have hBvan : ∀ ψ, ψ ∉ B → dftFun f ψ = 0 := by
    intro ψ hψ
    by_contra hne
    exact hψ (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hne⟩)
  have hsum : ∑ x ∈ A, ‖f x‖ ^ 2 = ∑ x : G, ‖f x‖ ^ 2 := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro x _ hx
    have : f x = 0 := by
      by_contra hne
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    simp [this]
  have hpos : 0 < ∑ x : G, ‖f x‖ ^ 2 := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
      by_contra h
      exact hf (funext fun x => by by_contra hx; exact h ⟨x, hx⟩)
    apply Finset.sum_pos' (fun x _ => sq_nonneg _)
    exact ⟨x₀, Finset.mem_univ x₀, pow_pos (norm_pos_iff.mpr hx₀) 2⟩
  have hconc := sum_norm_sq_le_of_dftFun_eq_zero_of_notMem (f := f) (A := A) (B := B) hBvan
  rw [hsum] at hconc
  have hN : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (1 : ℝ) ≤ (A.card * B.card / Fintype.card G) := by
    rwa [le_mul_iff_one_le_left hpos] at hconc
  have h2 : (Fintype.card G : ℝ) ≤ A.card * B.card := (one_le_div hN).mp h1
  exact_mod_cast h2

/-- **Functions with small support and small Fourier support vanish.** Let $G$ be a finite abelian
group, let $A \subseteq G$, and let $B$ be a set of additive characters of $G$ with
$|A| \cdot |B| < |G|$. If $f : G \to \mathbb{C}$ vanishes outside $A$ and its discrete Fourier
transform $\hat f$ vanishes outside $B$, then $f = 0$. -/
theorem eq_zero_of_card_mul_card_lt_card {f : G → ℂ}
    {A : Finset G} {B : Finset (AddChar G ℂ)}
    (hA : ∀ x, x ∉ A → f x = 0) (hB : ∀ ψ, ψ ∉ B → dftFun f ψ = 0)
    (h : A.card * B.card < Fintype.card G) : f = 0 := by
  by_contra hf
  have hcard := card_le_mul_card_filter_support hf
  have hsubA : (Finset.univ.filter (fun x => f x ≠ 0)).card ≤ A.card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hxA
    exact hx.2 (hA x hxA)
  have hsubB : (Finset.univ.filter (fun ψ => dftFun f ψ ≠ 0)).card ≤ B.card := by
    apply Finset.card_le_card
    intro ψ hψ
    rw [Finset.mem_filter] at hψ
    by_contra hψB
    exact hψ.2 (hB ψ hψB)
  have := mul_le_mul hsubA hsubB (Nat.zero_le _) (Nat.zero_le _)
  omega

end MathlibExt.Analysis.Fourier.FiniteAbelianUncertainty
