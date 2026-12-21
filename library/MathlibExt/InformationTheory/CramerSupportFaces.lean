/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace InformationTheory

open Real Set Filter Finset
open scoped Topology

private lemma upperFace {I : Type*} [Fintype I] (p X : I → ℝ) (hp : ∀ i, 0 < p i)
    {b : ℝ} (ub : ∀ i, X i ≤ b) (att : ∃ i, X i = b) :
    let mass := ∑ i, if X i = b then p i else 0
    let f := fun t : ℝ => t*b-log (∑ i, p i*exp (t*X i))
    IsLUB (range f) (-log mass) ∧ Tendsto f atTop (𝓝 (-log mass)) := by
  classical
  intro mass f
  obtain ⟨j,hj⟩ := att
  have mpos : 0 < mass := sum_pos' (fun i _ => by split <;> positivity [hp i])
    ⟨j,mem_univ _,by simp [hj,hp]⟩
  let z := fun t : ℝ => ∑ i, p i*exp (t*(X i-b))
  have le t : mass ≤ z t := sum_le_sum fun i _ => by
    by_cases h : X i = b
    · simp [h]
    · simp [h,(mul_pos (hp i) (exp_pos _)).le]
  have eq t : f t = -log (z t) := by
    have e : ∑ i, p i*exp (t*X i) = z t * exp (t*b) := by
      dsimp only [z]; rw [sum_mul]; apply sum_congr rfl; intro i _
      rw [mul_assoc,← exp_add]; congr 2; ring
    dsimp only [f]; rw [e,log_mul (mpos.trans_le (le t)).ne' (exp_pos _).ne',log_exp]; ring
  have lim : Tendsto z atTop (𝓝 mass) := by
    apply tendsto_finsetSum; intro i _; by_cases e : X i = b
    · simp [e]
    · have c := sub_neg.mpr (lt_of_le_of_ne (ub i) e)
      have h := tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_neg c).mpr tendsto_id)
      simpa [e,Function.comp_def] using h.const_mul (p i)
  have fl : Tendsto f atTop (𝓝 (-log mass)) := by
    simpa only [funext eq, Function.comp_apply] using
        ((continuousAt_log mpos.ne').tendsto.comp lim).neg
  refine ⟨⟨?_,?_⟩,fl⟩
  · rintro _ ⟨t,rfl⟩; rw [eq]; exact neg_le_neg (log_le_log mpos (le t))
  · intro u hu; exact le_of_tendsto fl (Eventually.of_forall fun t => hu ⟨t,rfl⟩)

/-- **Boundary values of the Cramér transform measure the mass on the extreme levels.**
On a finite nonempty alphabet with positive probability masses $p_i$, let a real statistic
$X$ attain minimum $a$ and maximum $b$. For $G(t,x)=tx-\log\sum_i p_i e^{tX_i}$, its
supremum over $t$ at either endpoint $x$ is $-\log\sum_{X_i=x}p_i$. Outside $[a,b]$
the objective has no finite upper bound. The endpoint formula counts every alphabet symbol
on the corresponding level, even when different symbols have the same statistic.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §15.1, Theorem 15.6(a), pp. 296–297, gives the endpoint values and the
infinite values outside the essential range for a nonconstant statistic. This formalization
proves these conclusions for finite support, including the constant case with coincident
endpoints.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem cramer_support_faces {I : Type*} [Fintype I] (p X : I → ℝ) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) {a b : ℝ} (bounds : ∀ i, X i ∈ Icc a b)
    (ha : ∃ i, X i = a) (hb : ∃ i, X i = b) :
    let G := fun x t : ℝ => t * x - log (∑ i, p i * exp (t * X i))
    let mass := fun x : ℝ => ∑ i, if X i = x then p i else 0
    IsLUB (range (G a)) (-log (mass a)) ∧ IsLUB (range (G b)) (-log (mass b)) ∧
      ∀ x ∉ Icc a b, ∀ C : ℝ, ∃ t, C < G x t := by
  classical
  intro G mass
  have hi := (upperFace p X hp (fun i => (bounds i).2) hb).1
  have lo := (upperFace p (fun i => -X i) hp (b := -a) (fun i => neg_le_neg (bounds i).1)
    (ha.imp fun i e => congrArg Neg.neg e)).1
  have flip : range (fun t => t*(-a)-log (∑ i, p i*exp (t*(-X i)))) = range (G a) := by
    ext v; constructor <;> rintro ⟨t,rfl⟩ <;> refine ⟨-t,?_⟩ <;> simp [G]
  rw [flip] at lo; simp only [neg_inj] at lo
  refine ⟨lo,hi,?_⟩; intro x hx C
  have lower (t z : ℝ) (h : ∀ i, t*X i ≤ t*z) : t*(x-z) ≤ G x t := by
    have hsum : (∑ i, p i*exp (t*X i)) ≤ exp (t*z) := by
      calc _ ≤ ∑ i, p i*exp (t*z) := sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h i)) (hp i).le
           _ = _ := by rw [← sum_mul,hn,one_mul]
    obtain ⟨i,_⟩ := hb
    have logle := log_le_log (sum_pos' (fun j _ => (mul_pos (hp j) (exp_pos _)).le)
        ⟨i,mem_univ _,mul_pos (hp _) (exp_pos _)⟩) hsum
    rw [log_exp] at logle; dsimp only [G]; linarith
  rcases not_and_or.mp hx with h|h
  · let t := -((|C|+1)/(a-x)); have pos := sub_pos.mpr (lt_of_not_ge h)
    refine ⟨t,lt_of_lt_of_le ?_ (lower t a fun i => mul_le_mul_of_nonpos_left (bounds i).1
        (neg_nonpos.mpr (div_nonneg (by positivity) pos.le)))⟩
    have eq : t*(x-a)=|C|+1 := by dsimp [t]; field_simp [pos.ne']; ring
    rw [eq]; linarith [le_abs_self C]
  · let t := (|C|+1)/(x-b); have pos := sub_pos.mpr (lt_of_not_ge h)
    refine ⟨t,lt_of_lt_of_le ?_ (lower t b fun i => mul_le_mul_of_nonneg_left (bounds i).2
        (by dsimp [t]; positivity))⟩
    dsimp [t]; rw [div_mul_cancel₀ _ pos.ne']; linarith [le_abs_self C]

end InformationTheory
