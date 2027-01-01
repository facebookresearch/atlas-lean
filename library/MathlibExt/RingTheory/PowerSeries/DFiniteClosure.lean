/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.DFinite
public import MathlibExt.RingTheory.MvPowerSeries.CausalEquation
import MathlibExt.RingTheory.Derivation.IteratedLeibniz
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Order bounds for D-finite power series

Over a field of characteristic zero, D-finite series are closed under addition, Cauchy
multiplication, formal differentiation and formal integration with any constant term.
-/

open LaurentSeries Module Submodule
open scoped RatFunc Pointwise

namespace PowerSeries

variable {K : Type*} [Field K]

private theorem isDFiniteOfOrder_of_derivatives_mem {y : K⟦X⟧} {r : ℕ}
    (V : Submodule (RatFunc K) K⸨X⸩) [FiniteDimensional (RatFunc K) V]
    (hr : finrank (RatFunc K) V ≤ r)
    (h : ∀ m : ℕ, (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩) ∈ V) : IsDFiniteOfOrder y r := by
  have hle := span_le.mpr (Set.range_subset_iff.mpr h)
  have hy := (isDFinite_iff_finiteDimensional y).mpr (finiteDimensional_of_le hle)
  exact isDFiniteOfOrder_of_le (isLeast_finrank_span_iterate_derivative hy).1
    ((finrank_mono hle).trans hr)

/-- **Effective closure of D-finite power series.** Let $f,g$ be D-finite formal power series over
a field $K$ of characteristic zero, of orders $r_1,r_2$ respectively. The order is the dimension
over $K(x)$ of the span in $K((x))$ of all formal derivatives, including the series itself.
The sum $f+g$, Cauchy product $fg$ and derivative $f'$ are D-finite of orders at most
$r_1+r_2$, $r_1 r_2$ and $r_1$, respectively. For every $c\in K$, the formal integral
$F=c+\sum_{n\ge 0}([x^n]f)x^{n+1}/(n+1)$ satisfies $F'=f$ and is D-finite of order at most
$r_1+1$. Each bound gives a homogeneous differential equation of that order with polynomial
coefficients and nonzero leading coefficient.

Source: [R. P. Stanley, *Differentiably finite power series*
(Theorem 2.3)][stanley1980differentiably] (not read; unverified);
[R. P. Stanley, *Enumerative Combinatorics, Volume 2*
(§6.4, Theorem 6.4.9)][stanley1999enumerative2] (not read; unverified);
[M. Kauers and P. Paule, *The Concrete Tetrahedron* (Chapter 7, §7.3)][kauers2011concrete]
(not read; unverified). The order bounds in this formulation are derived here. -/
public theorem IsDFinite.closure [CharZero K] {f g : K⟦X⟧} {r₁ r₂ : ℕ}
    (hf : IsDFinite f) (hg : IsDFinite g)
    (hr₁ : finrank (RatFunc K) (span (RatFunc K)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] f : K⟦X⟧) : K⸨X⸩))) = r₁)
    (hr₂ : finrank (RatFunc K) (span (RatFunc K)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] g : K⟦X⟧) : K⸨X⸩))) = r₂) :
    IsDFiniteOfOrder (f + g) (r₁ + r₂) ∧
    IsDFiniteOfOrder (f * g) (r₁ * r₂) ∧
    IsDFiniteOfOrder (d⁄dX f) r₁ ∧
    ∀ c : K,
      let F : K⟦X⟧ := MvPowerSeries.pIntegral () f (C c)
      d⁄dX F = f ∧ IsDFiniteOfOrder F (r₁ + 1) := by
  let S (y : K⟦X⟧) := Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩)
  let V (y : K⟦X⟧) := span (RatFunc K) (S y)
  have mem (y : K⟦X⟧) (m : ℕ) : (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩) ∈ V y :=
    subset_span ⟨m, rfl⟩
  have : FiniteDimensional (RatFunc K) (V f) := (isDFinite_iff_finiteDimensional f).mp hf
  have : FiniteDimensional (RatFunc K) (V g) := (isDFinite_iff_finiteDimensional g).mp hg
  subst r₁ r₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine isDFiniteOfOrder_of_derivatives_mem (V f ⊔ V g)
      (finrank_add_le_finrank_add_finrank _ _) fun m => ?_
    rw [iterate_map_add, map_add]
    exact add_mem_sup (mem f m) (mem g m)
  · obtain ⟨a, -, ha, -⟩ := exists_fun_fin_finrank_span_eq (RatFunc K) (S f)
    obtain ⟨b, -, hb, -⟩ := exists_fun_fin_finrank_span_eq (RatFunc K) (S g)
    let p := fun i : Fin (finrank (RatFunc K) (V f)) × Fin (finrank (RatFunc K) (V g)) =>
      a i.1 * b i.2
    have hp : V f * V g = span (RatFunc K) (Set.range p) := by
      calc
        _ = span (RatFunc K) (Set.range a) * span (RatFunc K) (Set.range b) :=
          congrArg₂ (· * ·) ha.symm hb.symm
        _ = _ := by
          rw [span_mul_span]
          exact congrArg (span (RatFunc K)) (Set.image2_range (· * ·) a b)
    have : FiniteDimensional (RatFunc K) (V f * V g) := by
      rw [hp]
      exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
    refine isDFiniteOfOrder_of_derivatives_mem (V f * V g) ?_ fun m => ?_
    · rw [hp]
      exact (finrank_range_le_card p).trans (by simp [V, S])
    rw [Derivation.iterate_mul, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_nsmul, map_mul]
    exact nsmul_mem (mul_mem_mul (mem f i.1) (mem g i.2)) _
  · exact isDFiniteOfOrder_of_derivatives_mem (V f) le_rfl fun m => mem f (m + 1)
  · intro c F
    have hF : d⁄dX F = f := MvPowerSeries.pderiv_pIntegral () f (C c)
    refine ⟨hF, isDFiniteOfOrder_of_derivatives_mem (V f ⊔ span (RatFunc K) {(F : K⸨X⸩)}) ?_ ?_⟩
    · refine (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
      exact (finrank_span_le_card _).trans (by simp)
    rintro (_ | m)
    · exact mem_sup_right (subset_span (Set.mem_singleton _))
    rw [Function.iterate_succ_apply, hF]
    exact mem_sup_left (mem f m)

end PowerSeries
