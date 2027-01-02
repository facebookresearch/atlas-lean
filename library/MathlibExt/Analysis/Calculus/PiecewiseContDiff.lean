/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Set.Piecewise
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Gluing smooth functions on adjacent closed intervals

At the common endpoint, matching one-sided derivatives give the derivative on the union.
Induction on the differentiability order applies the same gluing argument to the derivatives.
-/

public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.Calculus.PiecewiseContDiffWanted

section

variable {E : Type*}

private theorem piecewise_eqOn_right {a b c : ℝ} {f g : ℝ → E}
    (h : f b = g b) : EqOn ((Icc a b).piecewise f g) g (Icc b c) := by
  intro x hx
  by_cases hm : x ∈ Icc a b
  · obtain rfl : x = b := le_antisymm hm.2 hx.1
    exact (piecewise_eq_of_mem (Icc a x) f g hm).trans h
  · exact piecewise_eq_of_notMem (Icc a b) f g hm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem piecewise_deriv {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → E} (hf : DifferentiableOn ℝ f (Icc a b))
    (hg : DifferentiableOn ℝ g (Icc b c)) (hval : f b = g b)
    (hderiv : derivWithin f (Icc a b) b = derivWithin g (Icc b c) b) :
    DifferentiableOn ℝ ((Icc a b).piecewise f g) (Icc a c) ∧
      EqOn (derivWithin ((Icc a b).piecewise f g) (Icc a c))
        ((Icc a b).piecewise (derivWithin f (Icc a b)) (derivWithin g (Icc b c))) (Icc a c) := by
  -- A degenerate side is a point: the glued function and its derivative are the other side's.
  rcases eq_or_lt_of_le hab with rfl | hab
  · have pr : EqOn ((Icc a a).piecewise f g) g (Icc a c) := piecewise_eqOn_right hval
    have qr := piecewise_eqOn_right (a := a) (c := c) hderiv
    refine ⟨hg.congr pr, fun x hx => ?_⟩
    rw [derivWithin_congr pr (pr hx), qr hx]
  rcases eq_or_lt_of_le hbc with rfl | hbc
  · have pl : EqOn ((Icc a b).piecewise f g) f (Icc a b) := piecewise_eqOn _ _ _
    have ql : EqOn ((Icc a b).piecewise (derivWithin f (Icc a b)) (derivWithin g (Icc b b)))
        (derivWithin f (Icc a b)) (Icc a b) := piecewise_eqOn _ _ _
    refine ⟨hf.congr pl, fun x hx => ?_⟩
    rw [derivWithin_congr pl (pl hx), ql hx]
  let p := (Icc a b).piecewise f g
  let q := (Icc a b).piecewise (derivWithin f (Icc a b)) (derivWithin g (Icc b c))
  have pl : EqOn p f (Icc a b) := piecewise_eqOn _ _ _
  have pr : EqOn p g (Icc b c) := piecewise_eqOn_right hval
  have ql : EqOn q (derivWithin f (Icc a b)) (Icc a b) := piecewise_eqOn _ _ _
  have qr : EqOn q (derivWithin g (Icc b c)) (Icc b c) := piecewise_eqOn_right hderiv
  -- Away from the join, only one side matters locally. At the join, glue both derivatives.
  have hp (x : ℝ) (hx : x ∈ Icc a c) : HasDerivWithinAt p (q x) (Icc a c) x := by
    rcases lt_trichotomy x b with hxb | hxb | hbx
    · have hxl : x ∈ Icc a b := ⟨hx.1, hxb.le⟩
      rw [ql hxl]
      exact ((hf x hxl).hasDerivWithinAt.congr_of_mem pl hxl).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hxb, fun t ht ↦ ⟨ht.2.1, ht.1.le⟩⟩)
    · subst x
      have hbl : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      have hbr : b ∈ Icc b c := ⟨le_rfl, hbc.le⟩
      rw [← Icc_union_Icc_eq_Icc hab.le hbc.le, ql hbl]
      exact ((hf b hbl).hasDerivWithinAt.congr_of_mem pl hbl).union
        (((hg b hbr).hasDerivWithinAt.congr_of_mem pr hbr).congr_deriv hderiv.symm)
    · have hxr : x ∈ Icc b c := ⟨hbx.le, hx.2⟩
      rw [qr hxr]
      exact ((hg x hxr).hasDerivWithinAt.congr_of_mem pr hxr).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Ioi b, isOpen_Ioi, hbx, fun t ht ↦ ⟨ht.1.le, ht.2.2⟩⟩)
  exact ⟨fun x hx ↦ (hp x hx).differentiableWithinAt,
    fun x hx ↦ (hp x hx).derivWithin (uniqueDiffOn_Icc (hab.trans hbc) x hx)⟩

private theorem piecewise_nat {a b c : ℝ}
    (n : ℕ) {f g : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc b c))
    (hjets : ∀ k : ℕ, k ≤ n →
      iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k g (Icc b c) b) :
    ContDiffOn ℝ n ((Icc a b).piecewise f g) (Icc a c) := by
  -- Out of order, one side covers `Icc a c`; there the glued function is that side's.
  rcases lt_or_ge b a with hba | hab
  · have hval : f b = g b := by
      simpa only [iteratedDerivWithin_zero] using hjets 0 (Nat.zero_le n)
    exact (hg.mono (Icc_subset_Icc_left hba.le)).congr
      fun x hx => piecewise_eqOn_right (a := a) (c := c) hval (Icc_subset_Icc_left hba.le hx)
  rcases lt_or_ge c b with hcb | hbc
  · exact (hf.mono (Icc_subset_Icc_right hcb.le)).congr fun x hx =>
      piecewise_eq_of_mem _ f g (Icc_subset_Icc_right hcb.le hx)
  -- A singleton side contributes only the value at the common endpoint.
  rcases eq_or_lt_of_le hab with rfl | hab
  · have hval : f a = g a := by
      simpa only [iteratedDerivWithin_zero] using hjets 0 (Nat.zero_le n)
    exact hg.congr (piecewise_eqOn_right hval)
  rcases eq_or_lt_of_le hbc with rfl | hbc
  · exact hf.congr (piecewise_eqOn _ _ _)
  induction n generalizing f g with
  | zero =>
    have hval : f b = g b := by simpa only [iteratedDerivWithin_zero] using hjets 0 (le_refl 0)
    rw [Nat.cast_zero, contDiffOn_zero, ← Icc_union_Icc_eq_Icc hab.le hbc.le]
    exact (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).2
      ⟨hf.continuousOn.congr (piecewise_eqOn _ _ _),
        hg.continuousOn.congr (piecewise_eqOn_right hval)⟩
  | succ k ih =>
    have hval : f b = g b := by
      simpa only [iteratedDerivWithin_zero] using hjets 0 (Nat.zero_le (k + 1))
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by simp
    have hs : UniqueDiffOn ℝ (Icc a c) := uniqueDiffOn_Icc (hab.trans hbc)
    rw [hcast, contDiffOn_succ_iff_derivWithin hs]
    rw [hcast, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)] at hf
    rw [hcast, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hbc)] at hg
    have hderiv : derivWithin f (Icc a b) b = derivWithin g (Icc b c) b := by
      simpa only [iteratedDerivWithin_succ, iteratedDerivWithin_zero] using
        hjets (0 + 1) (Nat.succ_le_succ (Nat.zero_le k))
    obtain ⟨hpd, hpq⟩ := piecewise_deriv hab.le hbc.le hf.1 hg.1 hval hderiv
    refine ⟨hpd, by simp, ?_⟩
    apply (ih hf.2.2 hg.2.2 ?_).congr hpq
    intro j hj
    simpa only [iteratedDerivWithin_succ'] using hjets (j + 1) (Nat.succ_le_succ hj)

end

/-- **Gluing $C^n$ functions on adjacent closed intervals.** Let $E$ be a real normed space, let
$n \in \mathbb{N} \cup \{\infty\}$ and let $a, b, c$ be real numbers. Let
$f, g : \mathbb{R} \to E$ be such that $f$ is $C^n$ on $[a, b]$ and $g$ is $C^n$ on $[b, c]$, and
suppose that for every natural number $k \le n$ the $k$-th derivative of $f$ within $[a, b]$ and
the $k$-th derivative of $g$ within $[b, c]$ agree at $b$. Then the function equal to $f$ on
$[a, b]$ and to $g$ elsewhere is $C^n$ on $[a, c]$. No order on $a, b, c$ is needed: if $b < a$
the function is $g$ on $[a, c] \subseteq [b, c]$, and if $c < b$ it is $f$ on
$[a, c] \subseteq [a, b]$. The classical gluing statement, for $a \le b \le c$, is the special case.

Sources:
- Mathlib `docs/undergrad.yaml`, section "Single Variable Real Analysis /
  Differentiability", entry "piecewise $C^k$ functions" (linked there to the exposition below).
- https://en.wikipedia.org/wiki/Piecewise#Continuity_and_differentiability_of_piecewise_functions
-/
theorem contDiffOn_piecewise_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {a b c : ℝ}
    {f g : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc b c))
    (hjets : ∀ k : ℕ, (k : ℕ∞) ≤ n →
      iteratedDerivWithin k f (Icc a b) b =
        iteratedDerivWithin k g (Icc b c) b) :
    ContDiffOn ℝ n (Set.piecewise (Icc a b) f g) (Icc a c) := by
  refine contDiffOn_iff_forall_nat_le.2 fun k hk ↦
    piecewise_nat k (contDiffOn_iff_forall_nat_le.1 hf k hk)
      (contDiffOn_iff_forall_nat_le.1 hg k hk) fun j hj ↦ hjets j (le_trans ?_ hk)
  exact_mod_cast hj

end MathlibExt.Analysis.Calculus.PiecewiseContDiffWanted
