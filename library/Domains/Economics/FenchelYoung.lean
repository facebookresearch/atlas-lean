/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.FenchelMoreau
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Data.EReal.Basic

/-!
# Fenchel–Young inequality and its equality case

For a proper lower semicontinuous convex extended-real function on Euclidean space,
the Fenchel–Young gap is nonnegative at every point of the effective domain.
The proof uses the defining supremum of the Fenchel conjugate and finite-value arithmetic.

## Main results

* `Domains.Economics.FenchelYoung.fenchelYoung_inequality_eq_iff`:
  the gap is nonnegative on the effective domain and vanishes exactly at subgradients.

## References

A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, (3.4), (3.10) and (3.11), where the fact is
quoted from R. T. Rockafellar and R. J-B. Wets, *Variational Analysis*, 11.5.
-/

@[expose] public section

namespace Domains.Economics.FenchelYoung

open scoped InnerProductSpace
open MathlibExt.Analysis.Convex.FenchelMoreau

/-- **Fenchel–Young inequality and its equality case.** Let $f$ be a proper lower semicontinuous
convex function on $\mathbb{R}^n$ (here `EuclideanSpace ℝ (Fin n)`), valued in $[-\infty, \infty]$:
proper means $f$ never takes the value $-\infty$ (`hf_not_bot`) and is finite somewhere
(`hf_not_top`); convex means the real-threshold epigraph is convex (`hf_convex`). Write
$f^*(w) = \sup_u (w \cdot u - f(u))$ for the Fenchel conjugate (`fenchelConj` at `innerSL ℝ w`).
For every $v$ with $f(v) < \infty$ (`hv : f v ≠ ⊤`) and every $w$,
$f(v) + f^*(w) - v \cdot w \ge 0$, with equality if and only if $w$ is a subgradient of $f$
at $v$, that is, $f(u) \ge f(v) + w \cdot (u - v)$ for every $u$.

Source: A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium*, Mathematics of Operations Research 32(1):32–50, 2007,
https://doi.org/10.1287/moor.1060.0233, Section 3, (3.4), (3.10) and (3.11), where the fact is
quoted from R. T. Rockafellar and R. J-B. Wets, *Variational Analysis*, 11.5. -/
public theorem fenchelYoung_inequality_eq_iff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EReal)
    (hf_not_bot : ∀ x, f x ≠ ⊥)
    (hf_not_top : ∃ x, f x ≠ ⊤)
    (hf_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f)
    (v w : EuclideanSpace ℝ (Fin n)) (hv : f v ≠ ⊤) :
    (0 : EReal) ≤ f v + fenchelConj f (innerSL ℝ w) - ((⟪v, w⟫_ℝ : ℝ) : EReal) ∧
      (f v + fenchelConj f (innerSL ℝ w) - ((⟪v, w⟫_ℝ : ℝ) : EReal) = 0 ↔
        ∀ u, f v + (((⟪w, u - v⟫_ℝ : ℝ)) : EReal) ≤ f u)
    := by
  have _ := And.intro hf_not_top (And.intro hf_convex hf_lsc)
  lift f v to ℝ using ⟨hv, hf_not_bot v⟩ with a ha
  have hlower : ((⟪w, v⟫_ℝ - a : ℝ) : EReal) ≤ fenchelConj f (innerSL ℝ w) := by
    simpa only [innerSL_apply_apply, ← ha, ← EReal.coe_sub, fenchelConj] using
      le_iSup (fun u => (((innerSL ℝ w) u : ℝ) : EReal) - f u) v
  have hnonneg : (0 : EReal) ≤
      (a : EReal) + fenchelConj f (innerSL ℝ w) - (⟪v, w⟫_ℝ : ℝ) := by
    apply (EReal.sub_nonneg (.inr (EReal.coe_ne_top _))
      (.inr (EReal.coe_ne_bot _))).2
    rw [add_comm]
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot a))
      (.inl (EReal.coe_ne_top a))).1 (by simpa only [EReal.coe_sub, real_inner_comm] using hlower)
  refine ⟨hnonneg, ?_⟩
  have hzero : (a : EReal) + fenchelConj f (innerSL ℝ w) - (⟪v, w⟫_ℝ : ℝ) = 0 ↔
      fenchelConj f (innerSL ℝ w) ≤ ((⟪w, v⟫_ℝ - a : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot a))
      (.inl (EReal.coe_ne_top a)), add_comm, real_inner_comm w v]
    exact ⟨fun h => EReal.sub_nonpos.1 h.le,
      fun h => le_antisymm (EReal.sub_nonpos.2 h)
        (by simpa only [add_comm, real_inner_comm] using hnonneg)⟩
  rw [hzero, fenchelConj, iSup_le_iff]
  apply forall_congr'
  intro u
  rw [innerSL_apply_apply, EReal.sub_le_iff_le_add
    (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _)), add_comm,
    ← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub, ← EReal.coe_add, inner_sub_right]
  have hreal : ⟪w, u⟫_ℝ - (⟪w, v⟫_ℝ - a) = a + (⟪w, u⟫_ℝ - ⟪w, v⟫_ℝ) := by ring
  rw [hreal]

end Domains.Economics.FenchelYoung
