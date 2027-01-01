/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Irreducibility from a dominant constant coefficient and one integer value
-/

open Polynomial

namespace MetaMathlibExt

private theorem norm_root_gt_of_dominant_constant {f : ℤ[X]} {r : ℤ}
    (h : ∑ i ∈ Finset.range f.natDegree, |f.coeff (i + 1)| * r ^ (i + 1) < |f.coeff 0|)
    {z : ℂ} (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) : (r : ℝ) < ‖z‖ := by
  rw [IsRoot, eval_map, eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one] at hz
  by_contra! hzr
  simp only [Int.coe_castRingHom] at hz
  have hle : |(f.coeff 0 : ℝ)| ≤
      ∑ i ∈ Finset.range f.natDegree, |(f.coeff (i + 1) : ℝ)| * (r : ℝ) ^ (i + 1) := by
    rw [← Complex.norm_intCast, ← norm_neg, neg_eq_of_add_eq_zero_left hz]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzr _) (abs_nonneg _)
  exact h.not_ge (by exact_mod_cast hle)

private theorem lt_abs_eval_of_roots_far {g : ℤ[X]} {m q : ℤ} (hq : q ≠ 0)
    (hg : g.natDegree ≠ 0)
    (hfar : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot z → |(q : ℝ)| < ‖(m : ℂ) - z‖) :
    |q| < |g.eval m| := by
  let G := g.map (Int.castRingHom ℂ)
  have hg0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hg)
  have hG : G ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hg0
  have hroots : G.roots ≠ 0 := (IsAlgClosed.splits G).roots_ne_zero (by
    rwa [show G.natDegree = g.natDegree from natDegree_map_eq_of_injective Int.cast_injective g])
  have hq1 : 1 ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hprod : |(q : ℝ)| < (G.roots.map fun z ↦ ‖(m : ℂ) - z‖).prod := by
    refine Multiset.prod_induction_nonempty (fun x : ℝ ↦ |(q : ℝ)| < x) ?_ (by simpa) ?_
    · exact fun a b ha hb ↦ ha.trans_le
        (le_mul_of_one_le_right ((abs_nonneg _).trans ha.le) (hq1.trans hb.le))
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      exact hfar z ((mem_roots hG).mp hz)
  have hlc : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) from
      leadingCoeff_map_of_injective Int.cast_injective g, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hg0)
  have he : |(q : ℝ)| < |((g.eval m : ℤ) : ℝ)| := by
    rw [← Complex.norm_intCast (g.eval m)]
    change |(q : ℝ)| < ‖Int.castRingHom ℂ (g.eval m)‖
    rw [← eval_map_apply, (IsAlgClosed.splits G).eval_eq_prod_roots, norm_mul,
      Multiset.norm_prod, Multiset.map_map]
    exact hprod.trans_le (le_mul_of_one_le_left ((abs_nonneg _).trans hprod.le) hlc)
  exact_mod_cast he

/-- Let $f(X)=\sum_{i=0}^n a_i X^i$ be an integer polynomial of degree $n\ge 1$ with
$a_0\ne 0$. Suppose $f(m)=pq$ for an integer $m$, a positive prime $p$ and a nonzero
integer $q$. If $\sum_{i=1}^n |a_i| (|m|+|q|)^i < |a_0|$, then $f$ is irreducible
in $\mathbb Q[X]$. No comparison between $|m|$ and $|q|$ is required.

Source: [A. I. Bonciocat and N. C. Bonciocat, *The Irreducibility of Polynomials That Have One
Large Coefficient and Take a Prime Value*
(Proposition 1.4, p. 513) (not read; unverified)][bonciocat2009irreducibility]. -/
public theorem irreducible_map_of_dominant_constant {f : ℤ[X]} (hn : 0 < f.natDegree)
    (h₀ : f.coeff 0 ≠ 0) {m q : ℤ} {p : ℕ} (hp : p.Prime) (hq : q ≠ 0)
    (he : f.eval m = p * q)
    (hdom : ∑ i ∈ Finset.range f.natDegree, |f.coeff (i + 1)| * (|m| + |q|) ^ (i + 1) <
      |f.coeff 0|) : Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hunit (g : ℤ[X]) (hg : g ∣ f.primPart) (hd : g.eval m ∣ q) : IsUnit g := by
    by_cases hdeg : g.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hdeg] at hg ⊢
      exact isUnit_C.mpr (f.isPrimitive_primPart _ hg)
    apply False.elim
    apply (Int.le_abs_of_dvd hq ((abs_dvd _ _).mpr hd)).not_gt
    refine lt_abs_eval_of_roots_far hq hdeg fun z hz ↦ ?_
    have hr := norm_root_gt_of_dominant_constant hdom
      (hz.dvd (Polynomial.map_dvd _ (hg.trans f.primPart_dvd)))
    rw [Int.cast_add, Int.cast_abs, Int.cast_abs, add_comm, ← Complex.norm_intCast m] at hr
    rw [norm_sub_rev]
    exact (lt_sub_iff_add_lt.mpr hr).trans_le (norm_sub_norm_le _ _)
  have hc : f.content ≠ 0 := ne_zero_of_dvd_ne_zero h₀ (f.content_dvd_coeff 0)
  have hu : IsUnit (C (f.content : ℚ)) := isUnit_C.mpr (.mk0 _ (Int.cast_ne_zero.mpr hc))
  rw [f.eq_C_content_mul_primPart, Polynomial.map_mul, map_C, Int.coe_castRingHom,
    irreducible_isUnit_mul hu, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      f.isPrimitive_primPart]
  refine ⟨not_isUnit_of_natDegree_pos _ (by rwa [natDegree_primPart]), ?_⟩
  intro g k hfac
  have hdvd : g.eval m * k.eval m ∣ (p : ℤ) * q := by
    rw [← he, ← eval_mul, ← hfac]
    exact map_dvd (evalRingHom m) f.primPart_dvd
  have hp' := Nat.prime_iff_prime_int.mp hp
  rcases hp'.left_dvd_or_dvd_right_of_dvd_mul ((dvd_mul_right _ _).trans hdvd) with hg | hg
  · exact Or.inr (hunit k (hfac ▸ dvd_mul_left _ _)
      ((mul_dvd_mul_iff_left hp'.ne_zero).mp ((mul_dvd_mul hg dvd_rfl).trans hdvd)))
  · exact Or.inl (hunit g (hfac ▸ dvd_mul_right _ _) hg)

end MetaMathlibExt
