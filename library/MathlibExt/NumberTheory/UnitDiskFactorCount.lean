/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Counting factors by their roots on or outside the unit circle

## References

* M. Filaseta, [*Math 788F Practice Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracticeTest.pdf),
  problems 1 and 4, Lemma 1; [lecture on the practice problems](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracProbsReview.pdf), problem 1.
-/

namespace Polynomial

/-- **Count of roots outside the open unit disk.** Count complex roots of an integer polynomial
with norm at least one, including their multiplicities.

Source: posed as an exercise in M. Filaseta, [*Math 788F Practice Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracticeTest.pdf), problem 1. -/
public noncomputable def outerRootCount (f : ℤ[X]) : ℕ :=
  ((f.map (Int.castRingHom ℂ)).roots.filter (fun z ↦ 1 ≤ ‖z‖)).card

private theorem strictly_small_product (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, ‖z‖ < 1) : ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self ..)
    have hb : ‖s.prod‖ ≤ 1 := by
      rcases eq_or_ne s 0 with rfl | H
      · simp
      · exact (ih H fun w hw ↦ h w (Multiset.mem_cons_of_mem hw)).le
    simpa using (mul_le_mul_of_nonneg_left hb (norm_nonneg z)).trans_lt (by simpa using hz)

private theorem contributes (g : ℤ[X]) (hl : IsUnit g.leadingCoeff) (h0 : g.coeff 0 ≠ 0)
    (hu : ¬IsUnit g) : 0 < outerRootCount g := by
  let G := g.map (Int.castRingHom ℂ)
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hd : g.natDegree ≠ 0 := by
    intro e
    have E := eq_C_of_natDegree_eq_zero e
    rw [E, leadingCoeff_C] at hl
    exact hu (E ▸ hl.map C)
  have hDG : G.natDegree ≠ 0 := by rwa [natDegree_map_eq_of_injective hinj]
  have hG := IsAlgClosed.splits G
  by_contra! hn
  have hs : ∀ z ∈ G.roots, ‖z‖ < 1 := by
    intro z hz; by_contra! hh
    have H : 0 < outerRootCount g := Multiset.card_pos_iff_exists_mem.mpr
      ⟨z, Multiset.mem_filter.mpr ⟨hz, hh⟩⟩
    omega
  have hp := strictly_small_product G.roots (hG.roots_ne_zero hDG) hs
  have he := congrArg norm hG.coeff_zero_eq_leadingCoeff_mul_prod_roots
  simp only [G, coeff_map, leadingCoeff_map_of_injective hinj, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul, Int.coe_castRingHom, Complex.norm_intCast,← Int.cast_abs,
    Int.isUnit_iff_abs_eq.mp hl, Int.cast_one] at he
  have hbound : (1 : ℝ) ≤ |(g.coeff 0 : ℤ)| := by exact_mod_cast Int.one_le_abs h0
  dsimp [G] at hp; linarith

private theorem count_mul {g h : ℤ[X]} (hg : g.coeff 0 ≠ 0) (hh : h.coeff 0 ≠ 0) :
    outerRootCount (g * h) = outerRootCount g + outerRootCount h := by
  have nz (f : ℤ[X]) (hf : f.coeff 0 ≠ 0) : f.map (Int.castRingHom ℂ) ≠ 0 := by
    intro H; have e := congrArg (fun p : ℂ[X] ↦ p.coeff 0) H
    simp at e; contradiction
  simp only [outerRootCount, Polynomial.map_mul, roots_mul (mul_ne_zero (nz _ hg) (nz _ hh)),
    Multiset.filter_add, Multiset.card_add]

private theorem length_bound (fs : List ℤ[X]) (h₁ : IsUnit fs.prod.leadingCoeff)
    (h₀ : fs.prod.coeff 0 ≠ 0) (hs : ∀ f ∈ fs, ¬IsUnit f) :
    fs.length ≤ outerRootCount fs.prod := by
  induction fs with
  | nil => simp
  | cons g fs ih =>
    rw [List.prod_cons, leadingCoeff_mul, IsUnit.mul_iff] at h₁
    rw [List.prod_cons, mul_coeff_zero] at h₀
    have hg := left_ne_zero_of_mul h₀
    have hh := right_ne_zero_of_mul h₀
    have H := contributes g h₁.1 hg (hs _ (.head _))
    have J := ih h₁.2 hh fun f hf ↦ hs f (.tail _ hf)
    rw [List.length_cons, List.prod_cons, count_mul hg hh]; omega

/-- **Each nonunit factor contributes an outer root.** A monic integer polynomial with nonzero
constant term has at least as many complex roots on or outside the unit circle, counted with
multiplicity, as the number of factors in any factorization into nonunits.

Source: posed as an exercise in M. Filaseta, [*Math 788F Practice Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracticeTest.pdf),
problem 1 states the three-irreducible-factor case; the finite product of nonunits is
derived here. -/
public theorem length_le_outerRootCount (fs : List ℤ[X]) (hm : fs.prod.Monic)
    (hc : fs.prod.coeff 0 ≠ 0) (hs : ∀ f ∈ fs, ¬IsUnit f) : fs.length ≤ outerRootCount fs.prod :=
  length_bound fs (hm ▸ isUnit_one) hc hs

/-- **Single outer root criterion.** A monic integer polynomial with nonzero constant term and
exactly one complex root of norm at least one, counted with multiplicity, is irreducible.

Source: posed as an exercise in M. Filaseta, [*Math 788F Practice Test*](https://people.math.sc.edu/filaseta/gradcourses/Math788F/Math788FPracticeTest.pdf), problem 4, Lemma 1, stated there as a lemma; the proof here is derived. -/
public theorem irreducible_of_outerRootCount_one {f : ℤ[X]} (hm : f.Monic) (hc : f.coeff 0 ≠ 0)
    (hr : outerRootCount f = 1) : Irreducible f := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · intro h; rw [hm.isUnit_iff.mp h] at hr; simp [outerRootCount] at hr
  · intro g h H; by_contra! hu
    have e : [g, h].prod = f := by simpa using H.symm
    have h' := length_le_outerRootCount [g, h] (e ▸ hm) (e ▸ hc) (by simpa using hu)
    rw [e, hr] at h'; simp at h'

end Polynomial
