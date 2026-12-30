/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

/-!
# The Dirichlet realization of a second-order differential expression

Let `a b c : C(Icc 0 1, ℂ)`. The expression `L u = a u'' + b u' + c u` acts on the functions
`u : C(Icc 0 1, ℂ)` that are twice continuously differentiable on `[0, 1]`, with derivatives
taken within `[0, 1]` (one-sided at the endpoints). Its homogeneous Dirichlet realization
`dirichletRealization a b c` is the partially defined linear operator in `C(Icc 0 1, ℂ)` whose
domain consists of these functions that vanish at `0` and at `1`, and which sends `u` to `L u`.

## Main definitions

* `MathlibExt.Analysis.ODE.dirichletRealization`: the realization, a partially defined linear
  map `C(Icc 0 1, ℂ) →ₗ.[ℂ] C(Icc 0 1, ℂ)`.

## Implementation notes

The derivatives of `u : C(Icc 0 1, ℂ)` are those of its extension `Set.IccExtend zero_le_one u`
to `ℝ`, which is constant outside `[0, 1]`, taken within `[0, 1]`. They depend only on the values
on `[0, 1]`. The theorems `mem_domain_dirichletRealization` and `dirichletRealization_apply`
compute the domain and the values from any function on `ℝ` that agrees with `u` there.

The definition puts no condition on the coefficient `a`. The source takes `a` positive
(§10.2, p. 250) or nowhere zero (at (10.19), p. 256); neither is needed to define the operator.

## References

* [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
  (§10.2–§10.3, pp. 249–256)][hunter2001applied]
-/

open Set

namespace MathlibExt.Analysis.ODE

/-- **Dirichlet realization of a second-order differential expression on the unit interval.**
Let $I = [0, 1]$ and let $C(I;\mathbb{C})$ be the complex vector space of continuous functions
$I \to \mathbb{C}$. Let $a, b, c \in C(I;\mathbb{C})$; no further condition is put on $a$,
which may vanish. Let $C^2(I;\mathbb{C})$ consist of the $u \in C(I;\mathbb{C})$ that are twice
continuously differentiable on $I$, with one-sided derivatives at $0$ and at $1$, and write $u'$
and $u''$ for these derivatives. For such $u$ put

$$(Lu)(x) = a(x)\,u''(x) + b(x)\,u'(x) + c(x)\,u(x), \qquad x \in I.$$

The homogeneous Dirichlet realization of $L$ in $C(I;\mathbb{C})$ is the linear operator $A_D$
with domain

$$D(A_D) = \{u \in C^2(I;\mathbb{C}) : u(0) = u(1) = 0\},$$

defined by $A_D u = Lu$ for $u \in D(A_D)$.

Source: introduced here, for the operator of [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
(§10.3, the domain displayed before (10.11), p. 253)][hunter2001applied], which is defined there
for the expression $au'' + bu' + cu$ of (10.4) with smooth enough coefficients and $a > 0$
(§10.2, pp. 249–250), and is used there with continuous coefficients and $a$ nowhere zero
(at (10.19), p. 256). -/
noncomputable def dirichletRealization (a b c : C(Icc (0 : ℝ) 1, ℂ)) :
    C(Icc (0 : ℝ) 1, ℂ) →ₗ.[ℂ] C(Icc (0 : ℝ) 1, ℂ) where
  domain :=
    { carrier := {u | ContDiffOn ℝ 2 (IccExtend zero_le_one u) (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0}
      add_mem' := fun hu hv =>
        ⟨ContDiffOn.add hu.1 hv.1, by simp [hu.2.1, hv.2.1], by simp [hu.2.2, hv.2.2]⟩
      zero_mem' := ⟨contDiffOn_const.congr fun _ _ => rfl, rfl, rfl⟩
      smul_mem' := fun r _ hu =>
        ⟨ContDiffOn.const_smul r hu.1, by simp [hu.2.1], by simp [hu.2.2]⟩ }
  toFun :=
    { toFun := fun u =>
        { toFun := fun x =>
            a x * iteratedDerivWithin 2 (IccExtend zero_le_one u) (Icc 0 1) (x : ℝ) +
              b x * derivWithin (IccExtend zero_le_one u) (Icc 0 1) (x : ℝ) +
                c x * (u : C(Icc (0 : ℝ) 1, ℂ)) x
          continuous_toFun := by
            have hu : ContDiffOn ℝ 2 (IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ)))
                (Icc 0 1) := u.2.1
            have h2 : Continuous fun x : Icc (0 : ℝ) 1 =>
                iteratedDerivWithin 2 (IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ)))
                  (Icc 0 1) (x : ℝ) :=
              (hu.continuousOn_iteratedDerivWithin (by norm_num)
                uniqueDiffOn_Icc_zero_one).domRestrict
            have h1 : Continuous fun x : Icc (0 : ℝ) 1 =>
                derivWithin (IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ))) (Icc 0 1) (x : ℝ) :=
              (hu.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by norm_num)).domRestrict
            exact ((a.continuous.mul h2).add (b.continuous.mul h1)).add
              (c.continuous.mul (u : C(Icc (0 : ℝ) 1, ℂ)).continuous) }
      map_add' := fun u v => by
        ext x
        have hx : (x : ℝ) ∈ Icc (0 : ℝ) 1 := x.2
        have hu : ContDiffOn ℝ 2 (IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ)))
            (Icc 0 1) := u.2.1
        have hv : ContDiffOn ℝ 2 (IccExtend zero_le_one (v : C(Icc (0 : ℝ) 1, ℂ)))
            (Icc 0 1) := v.2.1
        have key : IccExtend zero_le_one
            ⇑((u : C(Icc (0 : ℝ) 1, ℂ)) + (v : C(Icc (0 : ℝ) 1, ℂ))) =
              IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ)) +
                IccExtend zero_le_one (v : C(Icc (0 : ℝ) 1, ℂ)) := rfl
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Submodule.coe_add, key]
        rw [iteratedDerivWithin_add hx uniqueDiffOn_Icc_zero_one (hu x hx) (hv x hx),
          derivWithin_add (hu.differentiableOn two_ne_zero x hx)
            (hv.differentiableOn two_ne_zero x hx)]
        ring
      map_smul' := fun r u => by
        ext x
        have key : IccExtend zero_le_one ⇑(r • (u : C(Icc (0 : ℝ) 1, ℂ))) =
            r • IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ)) := rfl
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, Submodule.coe_smul, key,
          iteratedDerivWithin_const_smul_field, derivWithin_const_smul_field, RingHom.id_apply,
          smul_eq_mul]
        ring }

theorem mem_domain_dirichletRealization {a b c u : C(Icc (0 : ℝ) 1, ℂ)} {v : ℝ → ℂ}
    (hv : ∀ x : Icc (0 : ℝ) 1, v x = u x) :
    u ∈ (dirichletRealization a b c).domain ↔
      ContDiffOn ℝ 2 v (Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 :=
  and_congr_left' <| contDiffOn_congr fun x hx => by rw [IccExtend_of_mem _ _ hx, hv ⟨x, hx⟩]

theorem dirichletRealization_apply {a b c : C(Icc (0 : ℝ) 1, ℂ)}
    (u : (dirichletRealization a b c).domain) {v : ℝ → ℂ}
    (hv : ∀ x : Icc (0 : ℝ) 1, v x = (u : C(Icc (0 : ℝ) 1, ℂ)) x) (x : Icc (0 : ℝ) 1) :
    dirichletRealization a b c u x =
      a x * iteratedDerivWithin 2 v (Icc 0 1) x + b x * derivWithin v (Icc 0 1) x + c x * v x := by
  have h : EqOn (IccExtend zero_le_one (u : C(Icc (0 : ℝ) 1, ℂ))) v (Icc 0 1) := fun y hy => by
    rw [IccExtend_of_mem _ _ hy, hv ⟨y, hy⟩]
  rw [hv x, ← iteratedDerivWithin_congr h x.2, ← derivWithin_congr h (h x.2)]
  rfl

end MathlibExt.Analysis.ODE
