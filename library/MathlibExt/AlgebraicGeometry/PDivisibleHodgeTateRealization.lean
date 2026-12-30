/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import MathlibExt.AlgebraicGeometry.AlgebraicallyClosedPadicTests
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.OrderClosed

/-!
# `p`-adic completeness of the valuation ring

The ring `O_C` of norm-at-most-one elements of an algebraically closed
complete nonarchimedean extension `C` of `Q_p` is `p`-adically complete
and separated (`integers_adic_complete`).

Source: Scholze--Weinstein, arXiv:1211.6357v2, Sections 1--3 and 5.1;
Messing, The crystals associated to Barsotti--Tate groups, Chapter II.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization

open Filter
open scoped Topology
open MathlibExt.AlgebraicGeometry.AlgebraicallyClosedPadicTests

/-- The norm of `p` in `C` is the inverse of `p`, through `Q_p`. -/
private theorem norm_p_field (p : ℕ) [Fact p.Prime] (C : FieldTest p) :
    ‖(p : C.field)‖ = (p : ℝ)⁻¹ := by
  have h1 : (p : C.field) = algebraMap (Padic p) C.field (p : Padic p) := by simp
  rw [h1, C.norm_coefficients, Padic.norm_p]

/-- The `n`-th adic neighborhood is a norm ball. -/
private theorem smodEq_iff_norm (p : ℕ) [Fact p.Prime] (C : FieldTest p)
    (x y : integers p C) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {(p : integers p C)}) ^ n • ⊤ :
      Submodule (integers p C) (integers p C))] ↔
      ‖(x : C.field) - (y : C.field)‖ ≤ ‖(p : C.field) ^ n‖ := by
  have hUltra : IsUltrametricDist C.field :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm C.nonarchimedean
  let v := NormedField.valuation (K := C.field)
  have hv : v.Integers (integers p C) := Valuation.integer.integers v
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, hv.dvd_iff_le, map_sub, map_pow, map_natCast]
  rfl

/-- Powers of `‖p‖` tend to zero. -/
private theorem tendsto_inv_pow (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · exact inv_nonneg.mpr (Nat.cast_nonneg p)
  · apply inv_lt_one_of_one_lt₀
    exact_mod_cast (Fact.out : p.Prime).one_lt

/-- Hausdorff: an element in every `(p^n)` is zero. -/
private theorem haus_field (p : ℕ) [Fact p.Prime] (C : FieldTest p) :
    IsHausdorff (Ideal.span {(p : integers p C)}) (integers p C) := by
  rw [isHausdorff_iff]
  intro x hx
  have hbound : ∀ n : ℕ, ‖(x : C.field)‖ ≤ ((p : ℝ)⁻¹) ^ n := fun n => by
    simpa only [Subring.coe_zero, sub_zero, norm_pow, norm_p_field p C] using
      (smodEq_iff_norm p C x 0 n).mp (hx n)
  have h0 : ‖(x : C.field)‖ ≤ 0 :=
    ge_of_tendsto (tendsto_inv_pow p) (Eventually.of_forall hbound)
  rw [norm_le_zero_iff] at h0
  apply Subtype.ext
  simpa using h0

/-- Precomplete: every adic Cauchy sequence converges. -/
private theorem prec_field (p : ℕ) [Fact p.Prime] (C : FieldTest p) :
    IsPrecomplete (Ideal.span {(p : integers p C)}) (integers p C) := by
  rw [isPrecomplete_iff]
  intro f hf
  have hbound : ∀ m n : ℕ, m ≤ n →
      dist ((f m : integers p C) : C.field) ((f n : integers p C) : C.field) ≤
        ((p : ℝ)⁻¹) ^ m := by
    intro m n hmn
    have h1 := (smodEq_iff_norm p C (f m) (f n) m).mp (hf hmn)
    rw [dist_eq_norm]
    rwa [norm_pow, norm_p_field p C] at h1
  have hc : CauchySeq (fun n : ℕ => ((f n : integers p C) : C.field)) :=
    cauchySeq_of_le_tendsto_0' _ hbound (tendsto_inv_pow p)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hL1 : ‖L‖ ≤ 1 := by
    refine le_of_tendsto hL.norm (Eventually.of_forall fun n => (f n).property)
  refine ⟨⟨L, hL1⟩, fun n => ?_⟩
  rw [smodEq_iff_norm]
  have hseq : Tendsto
      (fun m : ℕ => ‖((f n : integers p C) : C.field) - ((f m : integers p C) : C.field)‖)
      atTop (𝓝 ‖((f n : integers p C) : C.field) - L‖) :=
    (tendsto_const_nhds.sub hL).norm
  refine le_of_tendsto hseq ?_
  rw [eventually_atTop]
  refine ⟨n, fun m hm => ?_⟩
  exact (smodEq_iff_norm p C (f n) (f m) n).mp (hf hm)

/-- $p$-adic completeness of the ring of integers: let $p$ be a prime and $C$ an algebraically
closed complete non-archimedean normed field extension of $\mathbb{Q}_p$ whose norm extends that of
$\mathbb{Q}_p$. Then $\mathcal{O}_C$, the elements of norm at most $1$, is $p$-adically complete and
separated. -/
public theorem integers_adic_complete
    (p : ℕ) [Fact p.Prime] (C : FieldTest p) :
    IsAdicComplete (Ideal.span {(p : integers p C)}) (integers p C) where
  haus' := (haus_field p C).haus'
  prec' := (prec_field p C).prec'

end WantedExt.AlgebraicGeometry.PDivisibleHodgeTateRealization
