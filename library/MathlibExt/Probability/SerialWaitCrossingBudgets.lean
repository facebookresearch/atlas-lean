/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Crossing budgets for two-stage waiting-time mixtures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies independent summands. Finite moment comparison and
feasible hidden rate-pair allocations for exponential delays are local.
-/

@[expose] public section

namespace MathlibExt.Probability.SerialWaitCrossingBudgets
open Finset Polynomial

/-- **Scaled moment of the sum of two independent exponential waits with different means.**
For means $x<y$, the moment of order $k$ divided by $k!$ sums the terms $x^j y^{k-j}$
over all splits of the order. The divided difference below is the same geometric sum.
Order zero is one, so agreement of unnormalized readings also fixes total mixture mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan studies sums of independent random variables. The serial-wait
moment measurements are defined here. -/
noncomputable def moment (x y : ℝ) (k : ℕ) := (y^(k+1)-x^(k+1))/(y-x)

private def flux (E : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℝ) (i : ℕ) :=
  ∑ p∈E,if i∈Ico p.1 p.2 then v p else 0

private theorem telescope (E : Finset (ℕ × ℕ)) (n : ℕ) (ends : ∀ p ∈ E, p.1 ≤ p.2 ∧ p.2 ≤ n)
    (v : ℕ × ℕ → ℝ) (f : ℕ → ℝ) :
    (∑ i∈range n,flux E v i*(f (i+1)-f i))=∑ p∈E,v p*(f p.2-f p.1) := by
  classical
  simp only [flux,sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro p hp
  simp only [ite_mul,zero_mul,sum_ite_mem]
  have sub : Ico p.1 p.2 ⊆ range n := fun i hi ↦ mem_range.mpr ((mem_Ico.mp hi).2.trans_le
      (ends p hp).2)
  rw [inter_eq_right.mpr sub,←mul_sum,sum_Ico_sub f (ends p hp).1]

private theorem isolate (n : ℕ) (a t : ℕ → ℝ) (inc : StrictMono a)
    (zero : ∀ d ≤ n, (∑ i ∈ range n, t i * (a (i + 1) ^ d - a i ^ d)) = 0) : ∀ i < n, t i = 0 := by
  classical
  intro k hk
  let R := range (n+1); let H := fun j : ℕ ↦ if k<j then (1:ℝ) else 0
  let F := Lagrange.interpolate R a H
  have inj : Set.InjOn a R := inc.injective.injOn
  have dg : F.natDegree<n+1 := by
    by_cases z : F=0
    · simp [z]
    · apply (natDegree_lt_iff_degree_lt z).2; simpa [F,R] using Lagrange.degree_interpolate_lt H inj
  have eval (j) (hj : j≤n) : F.eval (a j)=H j := Lagrange.eval_interpolate_at_node H inj
      (mem_range.mpr (by omega))
  have identity : (∑ i∈range n,t i*(F.eval (a (i+1))-F.eval (a i)))=0 := by
    simp only [eval_eq_sum_range' dg,←sum_sub_distrib,mul_sum]; rw [sum_comm]; apply sum_eq_zero
    intro d hd
    have term (i) : t i*(F.coeff d*a (i+1)^d-F.coeff d*a i^d) =
        F.coeff d*(t i*(a (i+1)^d-a i^d)) := by
      ring
    simp only [term,←mul_sum,zero d (by have h := mem_range.mp hd; omega),mul_zero]
  rw [sum_eq_single_of_mem k (mem_range.mpr hk) (fun j hj ne ↦ by
    have v := mem_range.mp hj
    rw [eval _ (by omega),eval _ (by omega)]
    have iff : (k<j+1) ↔ k<j := by
      omega
    simp [H,iff])] at identity
  simpa [eval _ (show k+1≤n by omega),eval _ hk.le,H] using identity

/-- **Cut budgets characterize simultaneous long-pair masses in anonymous serial-wait mixtures.**
There are $n+1$ ordered distinct exponential means. A reference mixture places mass
$b_i$ on the neighboring means $a_i,a_{i+1}$. Prescribe weights on any roster of pairs
skipping at least one intermediate mean. These weights can be completed by nonnegative
neighbor-pair masses to reproduce all reference moments of orders zero through $n-1$
exactly when, on every elementary gap, the sum of crossing prescribed weights divided
by their full mean spans is at most the reference mass divided by its gap. In particular
the neighboring contributions are not individually reserved capacities for every long
pair. The criterion is homogeneous in the masses. The algebra permits real means and
signed prescribed weights; the waiting-law interpretation uses positive means and
nonnegative mixture weights, with a common normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, Theorem 2.21, p. 22. Vadhan considers sums of independent observations. The coupled
inventory of hidden nonneighbor pairs from a serial-delay moment survey is derived here. -/
theorem completion (n : ℕ) (a b : ℕ → ℝ) (inc : StrictMono a) (E : Finset (ℕ × ℕ))
    (span : ∀ p ∈ E, p.1 + 2 ≤ p.2 ∧ p.2 ≤ n) (w : ℕ × ℕ → ℝ) :
    let gap := fun i ↦ a (i+1)-a i
    let v := fun p : ℕ × ℕ ↦ w p/(a p.2-a p.1)
    (∃ q : ℕ → ℝ,(∀ i<n,0≤q i) ∧ ∀ k<n,
      (∑ i∈range n,q i*moment (a i) (a (i+1)) k)+(∑ p∈E,w p*moment (a p.1) (a p.2) k)=
        ∑ i∈range n,b i*moment (a i) (a (i+1)) k) ↔
      ∀ i<n,(∑ p∈E,if i∈Ico p.1 p.2 then v p else 0)≤b i/gap i := by
  classical
  intro gap v
  have pos (i) : 0<gap i := sub_pos.mpr (inc (Nat.lt_succ_self i))
  have ends (p) (m : p∈E) : p.1≤p.2 ∧ p.2≤n := ⟨by have h := (span p m).1; omega,(span p m).2⟩
  let T := fun (q : ℕ → ℝ) i ↦ q i/gap i+flux E v i-b i/gap i
  have formula (q : ℕ → ℝ) (k : ℕ) :
      (∑ i∈range n,T q i*(a (i+1)^(k+1)-a i^(k+1)))=
      (∑ i∈range n,q i*moment (a i) (a (i+1)) k)+(∑ p∈E,w p*moment (a p.1) (a p.2) k)-
        ∑ i∈range n,b i*moment (a i) (a (i+1)) k := by
    dsimp only [T]; simp only [add_mul,sub_mul,sum_sub_distrib,sum_add_distrib]
    rw [telescope E n ends v (fun j ↦ a j^(k+1))]
    simp only [v,gap,moment,div_mul_eq_mul_div,mul_div_assoc]
  constructor
  · rintro ⟨q,nn,read⟩; have all (d) (hd : d≤n) : (∑ i∈range n,T q i*(a (i+1)^d-a i^d))=0 := by
      cases d with
      | zero => simp
      | succ k => rw [formula,read k (by omega),sub_self]
    have eq := isolate n a (T q) inc all
    intro i hi; have h := eq i hi; dsimp [T,flux] at h; linarith [div_nonneg (nn i hi) (pos i).le]
  · intro budget; let q := fun i ↦ (b i/gap i-flux E v i)*gap i
    refine ⟨q,fun i hi ↦ mul_nonneg (sub_nonneg.mpr (budget i hi)) (pos i).le,?_⟩; intro k _
    apply sub_eq_zero.mp; rw [←formula]; apply sum_eq_zero; intro i _
    have eq : T q i=0 := by dsimp [T,q]; rw [mul_div_cancel_right₀ _ (pos i).ne']; ring
    rw [eq,zero_mul]

end MathlibExt.Probability.SerialWaitCrossingBudgets
