/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A barrier bound on the roots of an iterated derivative -/

public noncomputable section
namespace Polynomial
open Finset Filter
namespace DerivativeBarrier

private def φ (p : ℝ[X]) (b : ℝ) := (p.roots.map fun r ↦ 1 / (b - r)).sum
private def Above (p : ℝ[X]) (b : ℝ) := ∀ r ∈ p.roots, r < b

private lemma dsplit (p : ℝ[X]) (sp : p.Splits) : p.derivative.Splits := by
  apply splits_iff_card_roots.mpr (le_antisymm p.derivative.card_roots' ?_)
  have h := p.card_roots_le_derivative; rw [← sp.natDegree_eq_card_roots] at h
  rw [natDegree_derivative]; omega

private lemma occ (p : ℝ[X]) (b : ℝ) : φ p b = ∑ i : p.roots, 1 / (b - (i : ℝ)) := by
  classical
  change _ = (univ.val.map (fun i : p.roots ↦ 1 / (b - (i : ℝ)))).sum
  rw [Multiset.map_univ p.roots (fun z : ℝ ↦ 1 / (b - z))]; rfl

private lemma positive (p : ℝ[X]) (sp : p.Splits) (d : 0 < p.natDegree) {b : ℝ}
    (above : Above p b) : 0 < φ p b := by
  classical
  have card : 0 < Fintype.card p.roots := by rwa [Multiset.card_coe, ← sp.natDegree_eq_card_roots]
  have := Fintype.card_pos_iff.mp card
  rw [occ]; exact sum_pos
    (fun i _ ↦ one_div_pos.mpr (sub_pos.mpr (above _ Multiset.coe_mem))) univ_nonempty

private lemma eval_ne (p : ℝ[X]) (pn : p ≠ 0) {b : ℝ} (above : Above p b) : p.eval b ≠ 0 :=
  fun h ↦ (above b ((mem_roots pn).mpr h)).false

-- Twice the pairwise sum over unordered pairs, expanded as a sum over ordered pairs.
private lemma cross {ι : Type*} [Fintype ι] (u v : ι → ℝ) {δ : ℝ} (hd : 0 < δ)
    (vp : ∀ i, 0 < v i)
    (relation : ∀ i j, u i * v j - u j * v i = δ * v i * v j * (u i - u j)) :
    (∑ i, u i) * (∑ i, u i * v i) ≤ (∑ i, v i) * ∑ i, u i ^ 2 := by
  have term (i j : ι) : u i * (u j * v j) + (u i * v i) * u j ≤
      v i * u j ^ 2 + u i ^ 2 * v j := by
    have h := mul_nonneg (mul_nonneg (mul_nonneg hd.le (vp i).le) (vp j).le) (sq_nonneg (u i - u j))
    nlinarith only [h, congrArg (fun t : ℝ ↦ (u i - u j) * t) (relation i j)]
  have h := sum_le_sum (s := univ) (fun i _ ↦ sum_le_sum (s := univ) (fun j _ ↦ term i j))
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith

-- Each reciprocal gap is strictly smaller than the sum when there are at least two occurrences.
private lemma shifted_above (p : ℝ[X]) (sp : p.Splits) (d : 2 ≤ p.natDegree) {b δ : ℝ}
    (above : Above p b) (ds : δ * φ p b ≤ 1) : Above p (b - δ) := by
  intro r hr; obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hr
  have mn : m ≠ 0 := by intro e; have h := sp.natDegree_eq_card_roots; simp [hm, e] at h; omega
  have tail : 0 < (m.map fun a ↦ 1 / (b - a)).sum := by
    classical
    have : Nonempty m := Fintype.card_pos_iff.mp (by
      rw [Multiset.card_coe]; exact Multiset.card_pos.mpr mn)
    rw [← Multiset.map_univ m (fun a ↦ 1 / (b - a))]
    change 0 < ∑ i : m, 1 / (b - (i : ℝ))
    exact sum_pos (fun i _ ↦ one_div_pos.mpr (sub_pos.mpr (above _
      (hm ▸ Multiset.mem_cons_of_mem (Multiset.coe_mem (x := i)))))) univ_nonempty
  have full : 1 / (b - r) < φ p b := by
    simp only [φ, hm, Multiset.map_cons, Multiset.sum_cons]; linarith
  have diff := sub_pos.mpr (above r hr)
  have h := (div_lt_iff₀ diff).mp full
  have ps := (one_div_pos.mpr diff).trans full; by_contra! bad
  nlinarith [mul_le_mul_of_nonneg_left (show b - r ≤ δ by linarith) ps.le]

private lemma quotient (p : ℝ[X]) (sp : p.Splits) (pn : p ≠ 0) {b : ℝ} (above : Above p b) :
    p.derivative.eval b / p.eval b = φ p b :=
  sp.eval_derivative_div_eval_of_ne_zero (eval_ne p pn above)

private lemma step (p : ℝ[X]) (sp : p.Splits) (d : 2 ≤ p.natDegree) {b δ : ℝ} (dp : 0 < δ)
    (above : Above p b) (ds : δ * φ p b ≤ 1) :
    Above p.derivative (b - δ) ∧ φ p.derivative (b - δ) ≤ φ p b := by
  classical
  let x := b - δ
  have old : Above p x := shifted_above p sp d above ds
  have pn := ne_zero_of_natDegree_gt (show 0 < p.natDegree by omega)
  have qn := derivative_ne_zero.mpr (show p.natDegree ≠ 0 by omega)
  have newA : Above p.derivative x := by
    intro y hy; by_contra! le; have ay : Above p y := fun r hr ↦ (old r hr).trans_le le
    have h := quotient p sp pn ay
    rw [(isRoot_of_mem_roots hy).eq_zero, zero_div] at h
    exact (positive p sp (by omega) ay).ne h
  refine ⟨newA, ?_⟩
  let u (i : p.roots) := 1 / (x - (i : ℝ)); let v (i : p.roots) := 1 / (b - (i : ℝ))
  let U := ∑ i, u i; let S := ∑ i, v i; let D := ∑ i, u i ^ 2; let C₁ := ∑ i, u i * v i
  have ueq : φ p x = U := occ p x
  have seq : φ p b = S := occ p b
  have up : 0 < U := ueq ▸ positive p sp (by omega) old
  have vp (i : p.roots) : 0 < v i := one_div_pos.mpr (sub_pos.mpr (above _ Multiset.coe_mem))
  have shift (i : p.roots) : u i - v i = δ * u i * v i := by
    have h := (sub_pos.mpr (old _ (Multiset.coe_mem (x := i)))).ne'
    have h' := (sub_pos.mpr (above _ (Multiset.coe_mem (x := i)))).ne'
    dsimp [u, v]; field_simp [h, h']; dsimp [x]; ring
  have diff : U - S = δ * C₁ := by
    dsimp [U, S, C₁]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
    simpa only [mul_assoc] using shift i
  have pairs := cross u v dp vp (fun i j ↦ by
    linear_combination v j * shift i - v i * shift j)
  change U * C₁ ≤ S * D at pairs; rw [seq] at ds
  have dn : 0 ≤ D := sum_nonneg fun i _ ↦ sq_nonneg _
  have cost : (U - S) * U ≤ D := by
    rw [diff]; nlinarith only [mul_le_mul_of_nonneg_left pairs dp.le,
      mul_le_mul_of_nonneg_right ds dn]
  have hd := HasDerivAt.fun_sum (u := (univ : Finset p.roots)) (fun i _ ↦
    ((hasDerivAt_id x).sub_const (i : ℝ)).inv (sub_ne_zero.mpr (old _ Multiset.coe_mem).ne'))
  have deriv : HasDerivAt (φ p) (-D) x := by
    have f : φ p = fun t ↦ ∑ i : p.roots, 1 / (t - (i : ℝ)) := _root_.funext (occ p)
    rw [f]; simpa [D, u, one_div, ← sum_neg_distrib, div_eq_mul_inv, Pi.inv_apply] using hd
  have eq : (fun t ↦ p.eval t * φ p t) =ᶠ[nhds x] (fun t ↦ p.derivative.eval t) := by
    filter_upwards [p.continuous.continuousAt.eventually_ne (eval_ne p pn old)] with t ht
    exact (sp.eval_derivative_eq_eval_mul_sum ht).symm
  have dq := (((p.hasDerivAt x).fun_mul deriv).congr_of_eventuallyEq eq.symm).unique
    (p.derivative.hasDerivAt x)
  have e : p.derivative.eval x = p.eval x * U :=
    (sp.eval_derivative_eq_eval_mul_sum (eval_ne p pn old)).trans (congrArg (p.eval x * ·) ueq)
  have logeq := quotient p.derivative (dsplit p sp) qn newA
  rw [← logeq, ← dq, ueq, e, seq]; change (_ * U * U + _ * -D) / (_ * U) ≤ S
  have px := eval_ne p pn old
  have simplify : (p.eval x * U * U + p.eval x * -D) / (p.eval x * U) = U - D / U := by
    field_simp [px, up.ne']; ring
  rw [simplify]; linarith [(le_div_iff₀ up).mpr cost]

end DerivativeBarrier

open DerivativeBarrier in
/-- **Upper barrier for iterated derivative roots.** Let $p$ be a real-rooted polynomial of degree
$d$, and let $b$ exceed every root. For $1\le k<d$, the $k$-th derivative splits over the reals
and every one of its roots is strictly less than $b-kp(b)/p'(b)$.

Source: M. Ravichandran, *Principal submatrices, restricted invertibility, and a quantitative
Gauss–Lucas theorem*, International Mathematics Research Notices 2020, no. 15, 4809–4832,
[DOI](https://doi.org/10.1093/imrn/rny163), read in
[arXiv:1609.04187v2](https://arxiv.org/pdf/1609.04187v2), Theorem 1.4, p. 3 (attributed there
to Marcus, 2014), and [§3, pp. 7–9](https://arxiv.org/pdf/1609.04187v2#page=7). Ravichandran
imposes no monicity hypothesis. For finite $\varphi=\Phi_p(b)=p'(b)/p(b)$, iterating Proposition
3.1 bounds the derivative's soft maximum by $b-k/\varphi$. That soft maximum lies strictly above
every root when $k<\deg p$. Proposition 3.2 states the non-strict bound after taking the
infimum. -/
theorem iterated_derivative_root_barrier (p : ℝ[X]) (sp : p.Splits) (k : ℕ) (hk : 0 < k)
    (kd : k < p.natDegree) (b : ℝ) (above : ∀ r ∈ p.roots, r < b) :
    (derivative^[k] p).Splits ∧ ∀ r ∈ (derivative^[k] p).roots,
      r < b - k * (p.eval b / p.derivative.eval b) := by
  have dp : 0 < p.natDegree := by omega
  have ps := positive p sp dp above
  have q := quotient p sp (ne_zero_of_natDegree_gt dp) above
  let δ := p.eval b / p.derivative.eval b
  have inv : δ = (φ p b)⁻¹ := by rw [← q, inv_div]
  have pos : 0 < δ := inv ▸ inv_pos.mpr ps
  have one : δ * φ p b = 1 := by rw [inv, inv_mul_cancel₀ ps.ne']
  have iter (i : ℕ) (hi : i < p.natDegree) : let f := derivative^[i] p; let x := b - i * δ
      f.Splits ∧ Above f x ∧ δ * φ f x ≤ 1 ∧ f.natDegree = p.natDegree - i := by
    induction i with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, sub_zero, Nat.sub_zero]
      exact ⟨sp, above, one.le, trivial⟩
    | succ i ih =>
      obtain ⟨rr, ab, cost, deg⟩ := ih (by omega)
      have ⟨fresh, le⟩ := step (derivative^[i] p) rr (by omega) pos ab cost
      rw [Function.iterate_succ_apply']; change _ ∧ Above _ (b - ((i + 1 : ℕ) : ℝ) * δ) ∧ _
      rw [show b - ((i + 1 : ℕ) : ℝ) * δ = (b - i * δ) - δ by push_cast; ring]
      exact ⟨dsplit _ rr, fresh, (mul_le_mul_of_nonneg_left le pos.le).trans cost,
        by rw [natDegree_derivative, deg]; omega⟩
  exact ⟨(iter k kd).1, (iter k kd).2.1⟩

end Polynomial
