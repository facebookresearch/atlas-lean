/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Basic
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Total order of a holomorphic germ from its partial derivatives

For `f` analytic at `p ∈ ℂⁿ`, the order of `f` at `p`, the least total degree of a nonzero
homogeneous part of its Taylor expansion about `p`, equals `k` exactly when the partial derivatives
of `f` at `p` of total order below `k` vanish and one of total order `k` does not.

Mathlib's `MvPowerSeries.order_eq_nat` is a formal variant: the order of a multivariate power series
is `k` exactly when its coefficients of total degree below `k` vanish and one of degree `k` does
not. Mathlib's `analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero` is the one-variable variant for
analytic functions, stated with iterated derivatives at the point.

## Main statements

* `MathlibExt.SeveralComplexVariables.taylorHomogeneousPart_order_eq_iff`: for `f` analytic at
  `p`, the order of `f` at `p` is `k` if and only if the partial derivatives of total order below
  `k` vanish at `p` and one of total order `k` does not.

## Conventions

* `P_j` is `taylorHomogeneousPart (fun h => f (p + h)) j`.
* `ord_p f = k` is `(∀ i < k, P_i = 0) ∧ P_k ≠ 0`.
* `∂^α f(p)` with `|α| = m` is `iteratedFDeriv ℂ m f p (fun t => Pi.single (j t) 1)` for a
  `j : Fin m → Fin n` taking each value `i` exactly `α_i` times.
* "Holomorphic near `p`" is `AnalyticAt ℂ f p`.
-/

public section

open scoped ContDiff Nat

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ}

-- Two index tuples with the same multi-index differ by a permutation of their positions.
private theorem exists_perm_of_exponentOf_eq {k : ℕ} {j j' : Fin k → Fin n}
    (h : exponentOf j = exponentOf j') : ∃ σ : Equiv.Perm (Fin k), j = j' ∘ σ := by
  classical
  have hms : (Finset.univ.val.map j : Multiset (Fin n)) = Finset.univ.val.map j' := by
    ext i
    have := congrArg (fun e => e i) h
    simp only [exponentOf_apply] at this
    rw [Multiset.count_map, Multiset.count_map]
    have e1 : (Multiset.filter (fun a => i = j a) Finset.univ.val).card =
        (Finset.univ.filter fun t => j t = i).card := by
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun _ _ => eq_comm
    have e2 : (Multiset.filter (fun a => i = j' a) Finset.univ.val).card =
        (Finset.univ.filter fun t => j' t = i).card := by
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr fun _ _ => eq_comm
    rw [e1, e2, this]
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hms
  have hs : j ∘ Tuple.sort j = j' ∘ Tuple.sort j' := by
    apply List.ofFn_injective
    exact List.Perm.eq_of_sortedLE (Tuple.monotone_sort j).sortedLE_ofFn
      (Tuple.monotone_sort j').sortedLE_ofFn
      (((Equiv.Perm.ofFn_comp_perm _ _).trans hms).trans (Equiv.Perm.ofFn_comp_perm _ _).symm)
  refine ⟨(Tuple.sort j).symm.trans (Tuple.sort j'), funext fun x => ?_⟩
  have := congrFun hs ((Tuple.sort j).symm x)
  simpa using this

-- When the `k`-th derivative at `0` is symmetric, the homogeneous part of degree `k` vanishes
-- exactly when the `k`-th derivative vanishes on every tuple of standard basis vectors.
private theorem taylorHomogeneousPart_eq_zero_iff {F : (Fin n → ℂ) → ℂ} {k : ℕ}
    (hF : ∀ (v : Fin k → Fin n → ℂ) (σ : Equiv.Perm (Fin k)),
      iteratedFDeriv ℂ k F 0 (v ∘ σ) = iteratedFDeriv ℂ k F 0 v) :
    taylorHomogeneousPart F k = 0 ↔
      ∀ j : Fin k → Fin n, iteratedFDeriv ℂ k F 0 (fun t => Pi.single (j t) 1) = 0 := by
  classical
  constructor
  · intro hP j0
    have hc := congrArg (fun P : MvPolynomial (Fin n) ℂ => P.coeff (exponentOf j0)) hP
    simp only [taylorHomogeneousPart, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, smul_eq_mul, AddMonoidAlgebra.coeff_zero] at hc
    have hsum : ∀ j : Fin k → Fin n,
        (if exponentOf j0 = exponentOf j then
          iteratedFDeriv ℂ k F 0 (fun t => Pi.single (j t) 1) else 0) =
        if exponentOf j0 = exponentOf j then
          iteratedFDeriv ℂ k F 0 (fun t => Pi.single (j0 t) 1) else 0 := by
      intro j
      split_ifs with hj
      · obtain ⟨σ, rfl⟩ := exists_perm_of_exponentOf_eq hj.symm
        exact hF (fun t => Pi.single (j0 t) 1) σ
      · rfl
    rw [Finset.sum_congr rfl fun j _ => hsum j, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul] at hc
    have hcard : ((Finset.univ.filter fun j : Fin k → Fin n =>
        exponentOf j0 = exponentOf j).card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨j0, by simp⟩).ne'
    have hk : ((k)! : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Nat.factorial_pos k).ne')
    simpa [hk, hcard] using hc
  · intro h
    simp [taylorHomogeneousPart, h]

/-- **Total order of a holomorphic germ from its partial derivatives.** Let $f$ be holomorphic
near $p \in \mathbb{C}^n$, and write its Taylor expansion about $p$ as
$f(p + h) = \sum_{j \ge 0} P_j(h)$, where $P_j$ is homogeneous of total degree $j$. The order
$\operatorname{ord}_p f$ is the least $j$ for which $P_j$ is not the zero polynomial, or $\infty$
if the germ is zero. For $k \in \mathbb{N}_0$, the equality $\operatorname{ord}_p f = k$ holds
exactly when all holomorphic partial derivatives $\partial^\alpha f(p)$ with $|\alpha| < k$
vanish and at least one with $|\alpha| = k$ does not. Here
$|\alpha| = \alpha_1 + \cdots + \alpha_n$, and the derivative of order zero is $f(p)$.

In this statement $f$ is analytic at $p$, as a function holomorphic near $p$ is. The polynomial
$P_j$ is the homogeneous part of total degree $j$ of the Taylor expansion of $h \mapsto f(p + h)$
about $0$, and $\operatorname{ord}_p f = k$ is written as
$P_j = 0$ for every $j < k$ together with $P_k \ne 0$. The derivative $\partial^\alpha f(p)$ is
the $|\alpha|$-th iterated complex derivative of $f$ at $p$ applied to standard basis vectors
$e_{j_1}, \dots, e_{j_{|\alpha|}}$ in which each $e_i$ occurs $\alpha_i$ times; the order of
these vectors does not change the value.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§6.2, Definition 6.2.1 and the
paragraph immediately following it, printed p. 169; §1.2, Proposition 1.2.2,
p. 22) (not read; unverified)][lebl2026scv]. -/
theorem taylorHomogeneousPart_order_eq_iff {f : (Fin n → ℂ) → ℂ} {p : Fin n → ℂ}
    (hf : AnalyticAt ℂ f p) (k : ℕ) :
    ((∀ i < k, taylorHomogeneousPart (fun h => f (p + h)) i = 0) ∧
        taylorHomogeneousPart (fun h => f (p + h)) k ≠ 0) ↔
      (∀ m < k, ∀ j : Fin m → Fin n,
          iteratedFDeriv ℂ m f p (fun t => Pi.single (j t) 1) = 0) ∧
        ∃ j : Fin k → Fin n, iteratedFDeriv ℂ k f p (fun t => Pi.single (j t) 1) ≠ 0 := by
  have key : ∀ m : ℕ, taylorHomogeneousPart (fun h => f (p + h)) m = 0 ↔
      ∀ j : Fin m → Fin n, iteratedFDeriv ℂ m f p (fun t => Pi.single (j t) 1) = 0 := by
    intro m
    have hD : iteratedFDeriv ℂ m (fun h => f (p + h)) 0 = iteratedFDeriv ℂ m f p := by
      rw [iteratedFDeriv_comp_add_left, add_zero]
    -- Compare coefficients, using the symmetry of iterated derivatives of an analytic function.
    rw [taylorHomogeneousPart_eq_zero_iff fun v σ => by
      rw [hD]
      exact hf.contDiffAt.iteratedFDeriv_comp_perm v σ, hD]
  simp only [key, ne_eq, not_forall]

end MathlibExt.SeveralComplexVariables
