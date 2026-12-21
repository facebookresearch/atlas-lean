/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Set Real

private lemma affinity_support {X : Type*} [Fintype X] {S : Set (X → ℝ)} (hc : Convex ℝ S)
    {p q : X → ℝ} (hp : p ∈ S) (pp : ∀ x, 0 < p x)
    (extremal : ∀ r ∈ S, (∑ x, √(r x) * √(q x)) ≤ ∑ x, √(p x) * √(q x))
    (r : X → ℝ) (hr : r ∈ S) : (∑ x, r x * (√(q x) / √(p x))) ≤ ∑ x, √(p x) * √(q x) := by
  let line := fun (t : ℝ) x => p x + t * (r x - p x)
  let A := fun t => ∑ x, √(line t x) * √(q x)
  let c := ∑ x, ((r x - p x) / (2 * √(p x))) * √(q x)
  have der : HasDerivAt A c 0 := by
    apply HasDerivAt.fun_sum; intro x _
    have d : HasDerivAt (fun t => line t x) (r x - p x) 0 := by
      simpa [line] using (((hasDerivAt_id (0:ℝ)).mul_const (r x - p x)).const_add (p x))
    simpa [line] using (d.sqrt (by simpa [line] using (pp x).ne')).mul_const (√(q x))
  have top : IsMaxOn A (Icc 0 1) 0 := by
    intro t ht; have e : line t = (1 - t) • p + t • r := by funext x; dsimp [line]; ring
    have mem := hc hp hr (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rw [← e] at mem
    change A t ≤ A 0
    simpa only [A, line, zero_mul, add_zero] using extremal _ mem
  have tangent : (1:ℝ)-0 ∈ posTangentConeAt (Icc (0:ℝ) 1) 0 :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc zero_le_one])
  have sign : c ≤ 0 := by simpa using
    top.isLocalMaxOn.hasFDerivWithinAt_nonpos der.hasFDerivAt.hasFDerivWithinAt tangent
  have eq x : 2 * (((r x - p x) / (2 * √(p x))) * √(q x)) =
      r x * (√(q x) / √(p x))-√(p x) * √(q x) := by
    field_simp [(sqrt_pos.mpr (pp x)).ne']
    nlinarith [congrArg (fun z => z * √(q x)) (sq_sqrt (pp x).le)]
  have sums := sum_congr (rfl : Finset.univ = (Finset.univ : Finset X)) (fun x _ => eq x)
  rw [← mul_sum, sum_sub_distrib] at sums; dsimp only [c] at sign; linarith

/-- **One product likelihood test controls both worst-case errors for convex families.**
Let two nonempty compact convex sets consist of strictly positive laws on the same finite
alphabet. Write $A$ for their maximum Hellinger affinity, the sum of the coordinatewise
geometric means. For every $n\ge0$ one deterministic test of $n$ independent draws has
error at most $A^n$ under every law in either family. The test compares the two product
likelihoods of an affinity-maximizing pair, with ties assigned to the first family.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.2.1, Theorem 32.8 and (32.29)–(32.30), p. 613, bounds the minimax
sum of errors by an exponential involving convex-hull Hellinger separation. The explicit
positive finite-family test and its separate error bounds in affinity form are proved here;
they do not assert the sharper sum bound.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem convex_affinity_product_test {X : Type*} [Fintype X] (P Q : Set (X → ℝ))
    (pne : P.Nonempty) (qne : Q.Nonempty) (pc : IsCompact P) (qc : IsCompact Q)
    (pv : Convex ℝ P) (qv : Convex ℝ Q)
    (pl : ∀ r ∈ P, (∀ x, 0 < r x) ∧ (∑ x, r x) = 1)
    (ql : ∀ r ∈ Q, (∀ x, 0 < r x) ∧ (∑ x, r x) = 1) :
    let aff := fun (r s : X → ℝ) => ∑ x, √(r x) * √(s x)
    ∃ p ∈ P, ∃ q ∈ Q, (∀ r ∈ P, ∀ s ∈ Q, aff r s ≤ aff p q) ∧ aff p q ≤ 1 ∧
      ∀ n : ℕ, let L := fun (r : X → ℝ) (w : Fin n → X) => ∏ i, r (w i)
        (∀ r ∈ P, (∑ w, if L p w < L q w then L r w else 0) ≤ (aff p q)^n) ∧
        (∀ s ∈ Q, (∑ w, if L q w ≤ L p w then L s w else 0) ≤ (aff p q)^n) := by
  classical
  intro aff
  have ct : Continuous (fun z : (X → ℝ) × (X → ℝ) => aff z.1 z.2) := by dsimp [aff]; fun_prop
  obtain ⟨⟨p, q⟩, ⟨hp, hq⟩, best⟩ := (pc.prod qc).exists_isMaxOn (pne.prod qne) ct.continuousOn
  have mx r hr s hs : aff r s ≤ aff p q := best (show (r, s)∈P ×ˢ Q from ⟨hr, hs⟩)
  have pp := (pl p hp).1; have qp := (ql q hq).1
  have bd : aff p q ≤ 1 := by
    have h := sum_le_sum (s := univ) fun x _ => show √(p x) * √(q x) ≤ (p x + q x) / 2 by
      nlinarith [sq_nonneg (√(p x)-√(q x)), sq_sqrt (pp x).le, sq_sqrt (qp x).le]
    simpa [aff, ← sum_div, sum_add_distrib, (pl p hp).2, (ql q hq).2] using h
  refine ⟨p, hp, q, hq, mx, bd, ?_⟩; intro n L
  have product (r s t : X → ℝ) (rp : ∀ x, 0 < r x) (sp : ∀ x, 0 < s x) (tp : ∀ x, 0 < t x)
      (E : (Fin n → X) → Prop) [DecidablePred E] (he : ∀ w, E w → L s w ≤ L t w)
      (h : (∑ x, r x * (√(t x) / √(s x))) ≤ aff p q) :
      (∑ w, if E w then L r w else 0) ≤ (aff p q)^n := by
    let z := fun x => r x * (√(t x) / √(s x))
    have pos x : 0 < z x := mul_pos (rp x) (div_pos (sqrt_pos.mpr (tp x)) (sqrt_pos.mpr (sp x)))
    have root (v : X → ℝ) (vp : ∀ x, 0 < v x) w : (∏ i : Fin n, √(v (w i)))^2 = L v w := by
      rw [← Finset.prod_pow]; exact prod_congr rfl fun i _ => sq_sqrt (vp _).le
    have one w (hw : E w) : 1 ≤ ∏ i, √(t (w i)) / √(s (w i)) := by
      rw [prod_div_distrib]; apply (one_le_div (prod_pos fun i _ => sqrt_pos.mpr (sp (w i)))).mpr
      nlinarith [root s sp w, root t tp w, he w hw,
        prod_pos (s := univ) fun i _ => sqrt_pos.mpr (tp (w i)),
        prod_pos (s := univ) fun i _ => sqrt_pos.mpr (sp (w i))]
    calc _ ≤ ∑ w : Fin n → X, ∏ i, z (w i) := sum_le_sum fun w _ => by
           split_ifs with hw
           · dsimp only [z]
             rw [prod_mul_distrib]
             exact le_mul_of_one_le_right (prod_nonneg fun i _ => (rp _).le) (one w hw)
           · exact prod_nonneg fun i _ => (pos _).le
         _ = (∑ x, z x)^n := by rw [← Fintype.prod_sum]; simp
         _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun x _ => (pos x).le) h _
  constructor
  · intro r hr; apply product r p q (pl r hr).1 pp qp _ (fun w hw => le_of_lt hw)
    exact affinity_support pv hp pp (fun r hr => mx r hr q hq) r hr
  · intro s hs; apply product s q p (ql s hs).1 qp pp _ (fun w hw => hw)
    have sym (a b : X → ℝ) : aff a b = aff b a := sum_congr rfl fun x _ => mul_comm _ _
    have bound (y : X → ℝ) (hy : y ∈ Q) : aff y p ≤ aff q p := by
      rw [sym y p, sym q p]; exact mx p hp y hy
    have u := affinity_support qv hq qp bound s hs
    exact u.trans_eq (sym q p)

end InformationTheory
