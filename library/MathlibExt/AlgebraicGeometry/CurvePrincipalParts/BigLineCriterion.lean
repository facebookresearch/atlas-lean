/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePositivity
public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.LinePowerIndex

/-!
# Bigness and positive degree

The principal part computation gives the degree of each tensor power. A
positive degree yields a uniform rational lower bound on the dimension of
sections. For nonpositive degree every power has at most one independent
section.
-/

namespace WantedExt.AlgebraicGeometry.CurvePositivityWanted

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurvePositivity

universe u

open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

/-- Let $k$ be an algebraically closed field, $C$ a smooth proper integral curve over $k$ and $L$ a
line bundle on $C$. Then there are $c > 0$ and $N$ with $\dim_k H^0(C, L^{\otimes n}) \ge c n$ for
all $n \ge N$ (`IsBigOnCurve`) if and only if $\deg L > 0$. -/
public theorem big_iff (k : Type u) [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (L : C.left.Modules)
    (hL : IsLineBundle L) :
    IsBigOnCurve C.hom L hL ↔ 0 < degree C.hom L hL := by
  constructor
  · rintro ⟨c, hc, N, hN⟩
    by_contra! h
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
    let n := max N m
    have hl : 1 < c * n := by
      rw [mul_comm, ← div_lt_iff₀ hc]
      exact hm.trans_le (Nat.cast_le.mpr (le_max_right N m))
    have hd : degree C.hom (power L n) (hL.power n) ≤ 0 := by
      rw [power_degree C hL]
      exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) h
    have hu := sections_le_one (C := C) (hL.power n) hd
    exact (not_lt_of_ge (show (Module.finrank k (cohomology C.hom (power L n) 0) : ℚ) ≤ 1
      by exact_mod_cast hu)) (hl.trans_le (hN n (le_max_left _ _)))
  · intro h
    refine ⟨1 / 2, by norm_num, 2 * genus C.hom + 2, fun n hn => ?_⟩
    have hl := sections_lower C (hL.power n)
    rw [power_degree C hL] at hl
    have hm : (n : ℤ) ≤ n * degree C.hom L hL :=
      le_mul_of_one_le_right (Int.natCast_nonneg n) h
    have he : n ≤ 2 * Module.finrank k (cohomology C.hom (power L n) 0) := by omega
    have he' : (n : ℚ) ≤ 2 * (Module.finrank k (cohomology C.hom (power L n) 0) : ℚ) :=
      by exact_mod_cast he
    linarith

end WantedExt.AlgebraicGeometry.CurvePositivityWanted
