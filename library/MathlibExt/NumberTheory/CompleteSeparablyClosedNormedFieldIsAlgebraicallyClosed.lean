/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Perfectness from completeness and separable closedness

In characteristic $p$, perturb $X^p-a$ by a nonzero linear term tending to zero. Its
separable roots stay bounded. Their $p$-th powers tend to $a$, and Frobenius changes the
distance between two roots into precisely the $p$-th power of that distance. Completeness
then gives a root of the original polynomial, without extending the norm to another field.
-/

namespace MathlibExt.NumberTheory
open Filter Topology

private lemma root_surj (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsSepClosed K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (a : K) : ∃ x : K, x^p=a := by
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt_one K
  have cn (n : ℕ) : -(c^n) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero n (norm_pos_iff.mp hc))
  choose b hb using fun n ↦ IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C'
    p p (1 : K) (-(c^n)) (-a) (dvd_refl _) hp.out.two_le (cn n)
  have eq (n) : b n^p = c^n*b n+a := by linear_combination hb n
  have bound (n) : ‖b n‖ ≤ ‖a‖+2 := by
    by_contra! hh
    have hn : 1 ≤ ‖b n‖ := by linarith [norm_nonneg a]
    have sq := pow_le_pow_right₀ hn hp.out.two_le
    have add := norm_add_le (c^n*b n) a
    rw [← eq, norm_pow, norm_mul, norm_pow] at add
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc'.le (n := n)) (norm_nonneg (b n))
    have h2 : 0 < ‖b n‖-2 := by linarith [norm_nonneg a]
    nlinarith [mul_pos (by linarith : 0 < ‖b n‖) h2]
  have small : Tendsto (fun n ↦ c^n*b n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (show Tendsto (fun n : ℕ ↦ ‖c‖^n*(‖a‖+2)) atTop (𝓝 0) by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').mul_const (‖a‖+2))
    rw [norm_mul,norm_pow]; gcongr; exact bound n
  have conv : Tendsto (fun n ↦ b n^p) atTop (𝓝 a) := by
    simpa only [eq,zero_add] using small.add_const a
  have cau : CauchySeq b := by
    apply Metric.cauchySeq_iff.mpr; intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp conv.cauchySeq (ε^p) (pow_pos hε _)
    refine ⟨N,fun n hn m hm ↦ ?_⟩
    have h := hN n hn m hm; rw [dist_eq_norm,← sub_pow_char,norm_pow] at h
    rw [dist_eq_norm]; exact lt_of_not_ge fun H ↦ (not_lt_of_ge (pow_le_pow_left₀ hε.le H p)) h
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cau
  exact ⟨x,tendsto_nhds_unique (hx.pow p) conv⟩

/-- **A complete nontrivially normed separably closed field is algebraically closed.**

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Lemma 2.45, p. 81. The proof works inside the given field, including in positive characteristic.
<https://web.archive.org/web/20211114060904id_/http://alpha.math.uga.edu/~pete/8410FULL.pdf>. -/
public theorem complete_separably_closed_normed_field_is_algebraically_closed (K : Type*)
    [NontriviallyNormedField K] [CompleteSpace K] [IsSepClosed K] : IsAlgClosed K := by
  rcases CharP.exists K with ⟨p,hp⟩
  rcases CharP.char_is_prime_or_zero K p with h|rfl
  · let : Fact p.Prime := ⟨h⟩
    let := PerfectRing.ofSurjective K p (root_surj K p)
    let := PerfectRing.toPerfectField K p
    infer_instance
  · let := CharP.charP_to_charZero K
    infer_instance

end MathlibExt.NumberTheory
