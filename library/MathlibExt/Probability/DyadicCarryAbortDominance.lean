/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Single-carry dominance in dyadic odds products

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23; Problem 2.2, p. 41. Vadhan discusses repeated random trials and fair choices.
Here the odds factors compare separate versus carried binary weights in layer-abort accounting.
-/

@[expose] public section
namespace MathlibExt.Probability.DyadicCarryAbortDominance
open Finset Filter

/-- **Odds multiplier for retaining two equal binary weights rather than their carry.**
A binary weight contributes $1+u$ to the unnormalized abort factor. Two
copies contribute $(1+u)^2$, whereas carrying them to the next bit gives
$1+u^2$. The argument at bit $i$ is the input odds raised to $2^i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23; Problem 2.2, p. 41. Vadhan discusses simulation from random choices. This
factor comparison concerns paired dyadic layer weights, not the cost of a particular extraction
algorithm. -/
noncomputable def fee (u : ℝ) := (1+u)^2/(1+u^2)

private theorem finiteTail (x : ℝ) (px : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (∏ i∈range n,fee (x^(2^i)))=(1+x)/(1-x)*((1-x^(2^n))/(1+x^(2^n))) := by
  have ox := sub_pos.mpr px.2; have ex := px.1
  induction n with
  | zero => simp; field_simp
  | succ n ih =>
    rw [prod_range_succ,ih,pow_succ, pow_mul]; let z := x^(2^n)
    change _*fee z=(1+x)/(1-x)*((1-z^2)/(1+z^2))
    have pz : 0<z := pow_pos ex _
    have next : ((1-z)/(1+z))*fee z=(1-z^2)/(1+z^2) := by
      unfold fee; field_simp [show 1+z≠0 by linarith,show 1+z^2≠0 by positivity]; ring
    rw [mul_assoc,next]

/-- **The cubic odds boundary belongs to the strict finite dominance region.**
For odds $t$ strictly between zero and one, compare the carry multiplier at
the current bit with the product at any finite subset of higher bits, each
used at most once. It strictly exceeds every such product if and only if
$t+t^2+t^3\le1$. At equality the limiting product of all higher bits is the
current multiplier but no finite set reaches it. Above the boundary some
finite initial string of higher bits strictly beats the current bit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23; Problem 2.2, p. 41. Vadhan motivates repeated random trials. The threshold
here compares the odds factors under binary carrying and is not a statement about arbitrary coin
procedures. -/
theorem boundary (t : ℝ) (pt : t ∈ Set.Ioo (0 : ℝ) 1) :
    let y := t^2; let top := (1+y)/(1-y); let w := fun i : ℕ ↦ fee (y^(2^i))
    Tendsto (fun n ↦ ∏ i∈range n,w i) atTop (nhds top) ∧
      ((∀ S : Finset ℕ,(∏ i∈S,w i)<fee t) ↔ t+t^2+t^3≤1) ∧
      (t+t^2+t^3=1 → fee t=top) ∧ (1<t+t^2+t^3 → ∃ n : ℕ,fee t<∏ i∈range n,w i) := by
  intro y top w
  have py : y∈Set.Ioo (0:ℝ) 1 := ⟨pow_pos pt.1 _,pow_lt_one₀ pt.1.le pt.2 (by decide : 2≠0)⟩
  have den := sub_pos.mpr py.2; have plus : 0<1+y := by linarith only [py.1]
  have ptop := div_pos plus den; change 0<top at ptop
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one py.1.le py.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ)))
  have seq : Tendsto (fun n : ℕ ↦ y^(2^n)) atTop (nhds 0) := lim
  have ratio : Tendsto (fun n : ℕ ↦ (1-y^(2^n))/(1+y^(2^n))) atTop (nhds 1) := by
    simpa [Pi.div_def] using ((tendsto_const_nhds (x:=(1:ℝ))).sub seq).div ((tendsto_const_nhds
        (x:=(1:ℝ))).add seq) (by norm_num)
  have converge : Tendsto (fun n ↦ ∏ i∈range n,w i) atTop (nhds top) := by
    simp only [w,finiteTail y py]; simpa using (tendsto_const_nhds (x:=top)).mul ratio
  have below (n : ℕ) : (∏ i∈range n,w i)<top := by
    rw [show (∏ i∈range n,w i)=top*((1-y^(2^n))/(1+y^(2^n))) from finiteTail y py n]
    apply mul_lt_of_lt_one_right ptop; have pn := pow_pos py.1 (2^n)
    exact (div_lt_one (by linarith : 0<1+y^(2^n))).mpr (by linarith)
  have ge i : 1≤w i := by
    unfold w fee
    have v := pow_pos py.1 (2^i)
    apply (one_le_div (by positivity)).mpr
    nlinarith only [v]
  have alg : (fee t-top)*((1+y)*(1-y))=2*t*(1-(t+t^2+t^3)) := by
    dsimp only [fee,top]; change ((1+t)^2/(1+y)-(1+y)/(1-y))*_= _
    field_simp [plus.ne',den.ne']; dsimp [y]; ring
  have pd := mul_pos plus den; have pp : 0<2*t := by linarith only [pt.1]
  have order : top≤fee t ↔ t+t^2+t^3≤1 := by
    rw [←sub_nonneg (a:=fee t),←sub_nonneg (a:=1),←mul_nonneg_iff_of_pos_right
        pd,alg,mul_nonneg_iff_of_pos_left pp]
  refine ⟨converge,⟨?_,?_⟩,?_,?_⟩
  · intro h
    exact order.mp (le_of_tendsto converge (Filter.Eventually.of_forall fun n ↦ (h (range n)).le))
  · intro h S
    let n := S.sup id+1
    have inc : S⊆range n := fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
    have rest : 1≤∏ i∈range n \ S,w i := by
      calc 1 = ∏ _i∈range n \ S,(1:ℝ) := by simp
           _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun i _ ↦ ge i)
    have part := mul_le_mul_of_nonneg_right rest (prod_nonneg (s:=S) (fun i _ ↦ (ge i).trans'
        zero_le_one))
    rw [one_mul,prod_sdiff inc] at part; exact part.trans_lt ((below n).trans_le (order.mpr h))
  · intro eq
    rw [eq,sub_self,mul_zero] at alg
    exact sub_eq_zero.mp ((mul_eq_zero.mp alg).resolve_right pd.ne')
  · intro h
    by_contra! fail
    exact h.not_ge (order.mp (le_of_tendsto converge (Eventually.of_forall fail)))

end MathlibExt.Probability.DyadicCarryAbortDominance
