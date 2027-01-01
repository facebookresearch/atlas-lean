/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import MathlibExt.Probability.FiniteTransport
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The value of two independent copies of a Markov chain bounds differences of values

For a row-stochastic matrix $P$ on a finite set $S$, a discount $0 \le \gamma < 1$ and any real
reward $r$ on $S$, run two copies of the chain independently, each by $P$, and give the pair
$(x, y)$ the reward $|r(x) - r(y)|$. The value $U$ of the product chain is the unique solution
of

$$U(s, t) = |r(s) - r(t)| + \gamma \sum_{x, y} P(s, x) P(t, y)\, U(x, y).$$

It bounds the differences of the value $V$ of the chain with reward $r$:
$|V(s) - V(t)| \le U(s, t)$. It is nonnegative, symmetric and has the triangle inequality, but
$U(s, s)$ can be positive. Replacing the independent coupling of the two rows by a coupling of least
cost for $U$ on the right side of the equation gives a number at most $U(s, t)$. No transport
problem is solved to compute it: $U$ is the value of a Markov reward process on $S \times S$.

* `productChainValue`: the value $U$.
* `productChainValue_eq`: the equation of $U$ and its uniqueness.
* `abs_mrpValue_sub_le`: the bound on differences of values.
* `productChainValue_triangle`: nonnegativity, symmetry and the triangle inequality.
* `le_productChainValue`: the comparison with the cheapest coupling.

## References

* P. S. Castro, T. Kastner, P. Panangaden and M. Rowland, *MICo: Improved representations via
  sampling-based state similarity for Markov decision processes*, NeurIPS 2021.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.ProductChainValue

open Matrix MathlibExt.Probability.FiniteTransport Cslib.Algorithms.Lean.MarkovDecision.Simplex
open scoped Kronecker

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

-- The Kronecker product of a row-stochastic matrix with itself is row-stochastic.
private theorem kron_mem (hP : P ∈ rowStochastic ℝ S) : P ⊗ₖ P ∈ rowStochastic ℝ (S × S) := by
  -- each row is the product of two rows of `P`
  have hr : ∀ x : S × S, IsDist ((P ⊗ₖ P) x) := fun x =>
    MathlibExt.Probability.FiniteDist.isDist_product
      (p := P x.1) (q := P x.2)
      ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP x.1⟩
      ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP x.2⟩
  rw [mem_rowStochastic_iff_sum]
  exact ⟨fun x y => (hr x).1 y, fun x => (hr x).2⟩

/-- **Value of the product chain.** For a row-stochastic matrix $P$ on a finite set $S$,
$0 \le \gamma < 1$ and a real reward $r$ on $S$, the value $U(s, t)$ at $(s, t)$ of the Markov
reward process on $S \times S$ that moves the two coordinates independently, each by $P$, with
the reward $|r(x) - r(y)|$ at $(x, y)$ and the discount $\gamma$.

Source: P. S. Castro, T. Kastner, P. Panangaden and M. Rowland, *MICo: Improved representations
via sampling-based state similarity for Markov decision processes*, NeurIPS 2021, in substance. -/
noncomputable def productChainValue (P : Matrix S S ℝ) (hP : P ∈ rowStochastic ℝ S) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : S → ℝ) (s t : S) : ℝ :=
  mrpValue (P ⊗ₖ P) (by exact kron_mem hP) hγ0 hγ1 (fun x => |r x.1 - r x.2|) (s, t)

variable (hP : P ∈ rowStochastic ℝ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [DecidableEq S] in
-- A sum against a row of the Kronecker product is a double sum against two rows.
private theorem sum_kron (s t : S) (f : S × S → ℝ) :
    ∑ j, (P ⊗ₖ P) (s, t) j * f j = ∑ x, ∑ y, P s x * P t y * f (x, y) := by
  simp only [Fintype.sum_prod_type, kronecker_apply]

include hP in
-- Means against three independent rows `P s`, `P t`, `P u`: the means of functions of two of the
-- three draws, of a constant, and monotonicity.
private theorem sum_three (s t u : S) (f g h : S → S → ℝ) (k : ℝ)
    (hle : ∀ x y z, f x y ≤ g x z + h z y + k) :
    ∑ x, ∑ y, P s x * P t y * f x y ≤
      ∑ x, ∑ z, P s x * P u z * g x z + ∑ z, ∑ y, P u z * P t y * h z y + k := by
  have hr := sum_row_of_mem_rowStochastic hP
  have hn : ∀ a b, 0 ≤ P a b := fun _ _ => nonneg_of_mem_rowStochastic hP
  calc ∑ x, ∑ y, P s x * P t y * f x y
      = ∑ x, ∑ y, ∑ z, P s x * P t y * P u z * f x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hr, mul_one]
    _ ≤ ∑ x, ∑ y, ∑ z, P s x * P t y * P u z * (g x z + h z y + k) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hle x y z)
            (mul_nonneg (mul_nonneg (hn s x) (hn t y)) (hn u z))
    _ = ∑ x, ∑ z, P s x * P u z * g x z + ∑ z, ∑ y, P u z * P t y * h z y + k := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hr]
            ring
          · rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hr]
            ring
        · simp only [← Finset.sum_mul, ← Finset.mul_sum, hr, mul_one, one_mul]

/-- **For a row-stochastic matrix $P$, $0 \le \gamma < 1$ and any real reward $r$, the value of the
product chain is the unique solution of its equation.** On a finite set $S$, for all $s$, $t$,

$$U(s, t) = |r(s) - r(t)| + \gamma \sum_{x, y} P(s, x) P(t, y)\, U(x, y),$$

and every real function on $S \times S$ with the same equation equals $U$.

Source: P. S. Castro, T. Kastner, P. Panangaden and M. Rowland, *MICo: Improved representations
via sampling-based state similarity for Markov decision processes*, NeurIPS 2021, in substance. -/
theorem productChainValue_eq (r : S → ℝ) :
    (∀ s t, productChainValue P hP hγ0 hγ1 r s t =
      |r s - r t| + γ * ∑ x, ∑ y, P s x * P t y * productChainValue P hP hγ0 hγ1 r x y) ∧
    ∀ U : S → S → ℝ, (∀ s t, U s t = |r s - r t| + γ * ∑ x, ∑ y, P s x * P t y * U x y) →
      U = productChainValue P hP hγ0 hγ1 r := by
  refine ⟨fun s t => ?_, fun U hU => ?_⟩
  · rw [productChainValue, mrpValue_eq (kron_mem hP) hγ0 hγ1, sum_kron]
    rfl
  · have h := eq_mrpValue (kron_mem hP) hγ0 hγ1 (c := fun x : S × S => |r x.1 - r x.2|)
      (V := fun x : S × S => U x.1 x.2) fun x : S × S => by rw [sum_kron]; exact hU x.1 x.2
    funext s t
    exact congrFun h (s, t)

/-- **For a row-stochastic matrix $P$, $0 \le \gamma < 1$ and any real reward $r$, the value of the
product chain on a finite set bounds the differences of values.** On a finite set $S$, with $V$ the
value of the chain with transition matrix $P$, reward $r$ and discount $\gamma$,
$|V(s) - V(t)| \le U(s, t)$ for all $s$, $t$.

Source: P. S. Castro, T. Kastner, P. Panangaden and M. Rowland, *MICo: Improved representations
via sampling-based state similarity for Markov decision processes*, NeurIPS 2021, in substance. -/
theorem abs_mrpValue_sub_le (r : S → ℝ) (s t : S) :
    |mrpValue P hP hγ0 hγ1 r s - mrpValue P hP hγ0 hγ1 r t| ≤
      productChainValue P hP hγ0 hγ1 r s t := by
  set V := mrpValue P hP hγ0 hγ1 r
  have h := le_mrpValue (kron_mem hP) hγ0 hγ1 (c := fun x : S × S => |r x.1 - r x.2|)
    (V := fun x : S × S => |V x.1 - V x.2|) fun x : S × S => by
      rw [sum_kron]
      have hπ := isCoupling_mul
        (show IsDist (P x.1) from
          ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP x.1⟩)
        (show IsDist (P x.2) from
          ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP x.2⟩)
      have hgap := bias_le_transportCost (d := fun y z => |V y - V z|) (f := V) hπ
        (fun _ _ => le_rfl)
      have e : V x.1 - V x.2 = (r x.1 - r x.2) +
          γ * (∑ y, P x.1 y * V y - ∑ z, P x.2 z * V z) := by
        have e1 : V x.1 = r x.1 + γ * ∑ y, P x.1 y * V y := mrpValue_eq hP hγ0 hγ1 r x.1
        have e2 : V x.2 = r x.2 + γ * ∑ y, P x.2 y * V y := mrpValue_eq hP hγ0 hγ1 r x.2
        rw [e1, e2]
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg hγ0]
      simpa only [bias, transportCost] using mul_le_mul_of_nonneg_left hgap hγ0
  exact h (s, t)

/-- **For a row-stochastic matrix $P$, $0 \le \gamma < 1$ and any real reward $r$, the value of the
product chain on a finite set is nonnegative, symmetric and has the triangle inequality.** On a
finite set $S$, $U(s, t) \ge 0$, $U(s, t) = U(t, s)$ and $U(s, t) \le U(s, u) + U(u, t)$ for all
$s$, $t$, $u$. The value $U(s, s)$ can be positive.

Source: P. S. Castro, T. Kastner, P. Panangaden and M. Rowland, *MICo: Improved representations
via sampling-based state similarity for Markov decision processes*, NeurIPS 2021, in substance,
where a function with these properties is called a diffuse metric. -/
theorem productChainValue_triangle (r : S → ℝ) :
    (∀ s t, 0 ≤ productChainValue P hP hγ0 hγ1 r s t) ∧
    (∀ s t, productChainValue P hP hγ0 hγ1 r s t = productChainValue P hP hγ0 hγ1 r t s) ∧
    ∀ s t u, productChainValue P hP hγ0 hγ1 r s t ≤
      productChainValue P hP hγ0 hγ1 r s u + productChainValue P hP hγ0 hγ1 r u t := by
  obtain ⟨hU, huniq⟩ := productChainValue_eq hP hγ0 hγ1 r
  set U := productChainValue P hP hγ0 hγ1 r
  refine ⟨fun s t => mrpValue_nonneg (kron_mem hP) hγ0 hγ1 (fun _ => abs_nonneg _) (s, t),
    fun s t => ?_, fun s t u => ?_⟩
  · refine (congrFun (congrFun (huniq (fun s t => U t s) fun s t => ?_) s) t).symm
    rw [hU t s, abs_sub_comm, Finset.sum_comm]
    simp only [mul_comm (P t _)]
  · set g := Finset.univ.sup' ⟨(s, t, u), Finset.mem_univ _⟩
      fun p : S × S × S => U p.1 p.2.1 - U p.1 p.2.2 - U p.2.2 p.2.1
    have hg : ∀ x y z, U x y ≤ U x z + U z y + max g 0 := fun x y z => by
      have := Finset.le_sup' (fun p : S × S × S => U p.1 p.2.1 - U p.1 p.2.2 - U p.2.2 p.2.1)
        (Finset.mem_univ (x, y, z))
      simp only at this
      linarith [le_max_left g 0]
    have hstep : ∀ x y z, U x y - U x z - U z y ≤ γ * max g 0 := fun x y z => by
      have h3 := sum_three hP x y z U U U (max g 0) hg
      have h4 := mul_le_mul_of_nonneg_left h3 hγ0
      rw [hU x y, hU x z, hU z y]
      linarith [abs_sub_le (r x) (r z) (r y)]
    have hg0 : g ≤ 0 := by
      have : g ≤ γ * max g 0 := Finset.sup'_le _ _ fun p _ => hstep _ _ _
      by_contra hneg
      rw [max_eq_left (le_of_lt (not_le.1 hneg))] at this
      nlinarith
    have := hstep s t u
    rw [max_eq_right hg0, mul_zero] at this
    linarith

/-- **For a row-stochastic matrix $P$, $0 \le \gamma < 1$ and any real reward $r$, the value of the
product chain on a finite set is at least the right side of its equation with the cheapest coupling
in place of the independent one.** On a finite set $S$, for all $s$, $t$,

$$|r(s) - r(t)| + \gamma\, \mathrm{EM}_U(P(s, \cdot), P(t, \cdot)) \le U(s, t),$$

where $\mathrm{EM}_U(p, q)$ is the least cost $\sum_{x, y} \pi(x, y)\, U(x, y)$ over the
couplings $\pi$ of $p$ and $q$; the independent coupling is one of them.

Source: derived here. -/
theorem le_productChainValue (r : S → ℝ) (s t : S) :
    |r s - r t| + γ * earthmover (productChainValue P hP hγ0 hγ1 r)
        ⟨P s, fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP s⟩
        ⟨P t, fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP t⟩ ≤
      productChainValue P hP hγ0 hγ1 r s t := by
  have hπ := isCoupling_mul (S := P s) (T := P t)
    ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP s⟩
    ⟨fun _ => nonneg_of_mem_rowStochastic hP, sum_row_of_mem_rowStochastic hP t⟩
  have h := mul_le_mul_of_nonneg_left (earthmover_le_transportCost
    (d := productChainValue P hP hγ0 hγ1 r) (S := ⟨P s, fun _ => nonneg_of_mem_rowStochastic hP,
      sum_row_of_mem_rowStochastic hP s⟩) (T := ⟨P t, fun _ => nonneg_of_mem_rowStochastic hP,
      sum_row_of_mem_rowStochastic hP t⟩) hπ) hγ0
  rw [(productChainValue_eq hP hγ0 hγ1 r).1 s t]
  simp only [transportCost] at h
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.ProductChainValue
