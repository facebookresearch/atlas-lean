/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.UniformDiscrepancy
public import MathlibExt.NumberTheory.PrimeClosure.FourierCut
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-!
# Comparing a window of prime weights with constant density

For a reduced progression modulo the primorial through `w ≥ 1` and `0 ≤ c ≤ 1` there is a
threshold `K` giving a cut norm bound of `4/w` for `N > 0` and `K ≤ a ≤ d ≤ N`. Each discrete
Fourier coefficient on `[a,d)` is an interval sum at a frequency in `[0,1]`.
-/

open Finset
open scoped FourierTransform
open MathlibExt.Analysis.Fourier.FiniteAbelianDFTWanted
open MathlibExt.Combinatorics.Additive.DenseModel

namespace MathlibExt.NumberTheory.PrimeClosure

variable {N : ℕ} [NeZero N]

/-- For `x : ZMod N`, take the weight at `x.val` if this index
belongs to the finite set `I`, and zero otherwise. -/
@[expose] public noncomputable def window (I : Finset ℕ) (f : ℕ → ℝ) (x : ZMod N) : ℝ :=
  if x.val ∈ I then f x.val else 0

/-- Use `Finset.sum_of_injOn` on `I ⊆ [0,N)` for positive `N`. A test in an
additive commutative monoid vanishing at weight zero contributes nothing
outside the image of `I`. -/
private theorem sum_restrict {M : Type} [AddCommMonoid M] {I : Finset ℕ}
    (hi : ∀ n ∈ I, n < N) (f : ℕ → ℝ) (g : ZMod N → ℝ → M) (hg : ∀ x, g x 0 = 0) :
    ∑ x : ZMod N, g x (window I f x) = ∑ n ∈ I, g n (f n) := by
  symm
  refine sum_of_injOn (fun n : ℕ => (n : ZMod N)) ?_ (fun _ _ => mem_univ _) ?_ ?_
  · exact fun a ha b hb h => by
      simpa only [ZMod.val_natCast_of_lt (hi _ ha), ZMod.val_natCast_of_lt (hi _ hb)] using
        congrArg ZMod.val h
  · intro x _ hx
    have h : x.val ∉ I := fun hh => hx ⟨x.val, hh, ZMod.natCast_zmod_val _⟩
    simp [window, h, hg]
  · intro n hn
    simp [window, ZMod.val_natCast_of_lt (hi n hn), hn]

/-- Summing a window against a test on the group gives the sum on
the representatives when `N > 0` and every member of `I` is below `N`. -/
public theorem sum_window_mul {I : Finset ℕ} (hi : ∀ n ∈ I, n < N) (f : ℕ → ℝ)
    (g : ZMod N → ℝ) :
    ∑ x : ZMod N, window I f x * g x = ∑ n ∈ I, f n * g n := by
  exact sum_restrict hi f (fun x y => y * g x) (by simp)

/-- For `N > 0` and `I ⊆ [0,N)`, the window sum modulo `N` equals the
sum over `I`. -/
public theorem sum_window {I : Finset ℕ} (hi : ∀ n ∈ I, n < N) (f : ℕ → ℝ) :
    ∑ x : ZMod N, window I f x = ∑ n ∈ I, f n := by
  simpa using sum_window_mul hi f (fun _ => 1)

private theorem frequency (ψ : AddChar (ZMod N) ℂ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ n : ℕ, ψ n = (𝐞 (θ * n) : ℂ) := by
  have h := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar N),
      by rw [AddChar.card_eq]⟩
  obtain ⟨t, rfl⟩ := h.surjective ψ
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine ⟨t.val / (N : ℝ), ⟨by positivity,
    (div_le_one hn).mpr (by exact_mod_cast (ZMod.val_lt t).le)⟩, fun n => ?_⟩
  have he := ZMod.stdAddChar_coe (N := N) ((t.val : ℤ) * n)
  push_cast at he
  rw [ZMod.natCast_zmod_val] at he
  rw [AddChar.mulShift_apply, he, Real.fourierChar_apply]
  push_cast
  congr 1
  ring

private theorem window_coeff {I : Finset ℕ} (hi : ∀ n ∈ I, n < N)
    (f g : ℕ → ℝ) (ψ : AddChar (ZMod N) ℂ) :
    dftFun (fun x => ((window I f x - window I g x : ℝ) : ℂ)) ψ =
      ∑ n ∈ I, ((f n - g n : ℝ) : ℂ) * ψ n := by
  have he (x : ZMod N) : window I f x - window I g x = window I (f - g) x := by
    unfold window
    split <;> simp
  simp only [he, dftFun, mul_comm (ψ _)]
  exact sum_restrict hi (f - g) (fun x y => (y : ℂ) * ψ x) (by simp)

/-- For a reduced progression modulo the primorial through `w ≥ 1` and a fixed scale
`0 ≤ c ≤ 1`, there is `K` such that for every `N > 0` and `K ≤ a ≤ d ≤ N` the parameter-one
cut norm of the difference between the scaled prime weight and constant density `c`, both
restricted to `[a,d)`, is at most `4/w`. -/
public theorem window_cut {w b : ℕ} (hw : 1 ≤ w) (hb : Reduced (primorial w) b)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ K : ℕ, ∀ (N : ℕ) [NeZero N] (a d : ℕ), K ≤ a → a ≤ d → d ≤ N →
      arithCutNorm 1 ((window (Ico a d) (fun n => c * primeWeight (primorial w) b n) :
        ZMod N → ℝ) - window (Ico a d) (fun _ => c)) ≤ 4 / (w : ℝ) := by
  obtain ⟨K, hk⟩ := interval_discrepancy hw hb
  refine ⟨K, ?_⟩
  intro N _ a d ha hd hn
  refine cut_of_fourier _ (by positivity) fun ψ => ?_
  obtain ⟨θ, ht, hψ⟩ := frequency ψ
  have hi (n : ℕ) (h : n ∈ Ico a d) : n < N := (mem_Ico.mp h).2.trans_le hn
  simp only [Pi.sub_apply, window_coeff hi, ZMod.card]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, hψ]
  rw [show (∑ n ∈ Ico a d,
      ((c : ℂ) * primeWeight (primorial w) b n - c) * (𝐞 (θ * n) : ℂ)) =
    (c : ℂ) * (∑ n ∈ Ico a d, ((primeWeight (primorial w) b n : ℂ) - 1) *
      (𝐞 (θ * n) : ℂ)) by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans
    ((hk a d ha hd θ ht).trans (by gcongr))

end MathlibExt.NumberTheory.PrimeClosure
