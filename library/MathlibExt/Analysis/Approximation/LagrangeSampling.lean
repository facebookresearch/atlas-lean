/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Polynomial.Lagrange
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sharp error of reconstruction from polynomial samples

Away from the nodes, the value of a bounded continuous function and the value reconstructed
from its samples can be prescribed independently in their respective intervals. Reproduction
of constants and quadratics shows that with three or more distinct nodes, the Lebesgue
function is strictly greater than one at every other point. For any number of nodes the worst
error is attained on compact sets containing the nodes and at least one further point.
-/

public section

open Set Polynomial Lagrange

namespace LagrangeSampling

variable {n : ℕ} {v : Fin n → ℝ}

private theorem extend_data (S : Finset ℝ) (d : ℝ → ℝ) (hd : ∀ s ∈ S, |d s| ≤ 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧ ∀ x ∈ S, f x = d x := by
  classical
  let P := Lagrange.interpolate S id d
  refine ⟨fun x => max (-1) (min 1 (P.eval x)),
    continuous_const.max (continuous_const.min P.continuous),
    fun x => abs_le.mpr ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩, ?_⟩
  intro x hx
  have he : P.eval x = d x := eval_interpolate_at_node d Function.injective_id.injOn hx
  change max (-1) (min 1 (P.eval x)) = d x
  rw [he, min_eq_right (abs_le.mp (hd x hx)).2, max_eq_right (abs_le.mp (hd x hx)).1]

private theorem value_le {f : ℝ → ℝ} (h : ∀ i, |f (v i)| ≤ 1) (t : ℝ) :
    |evalInterpolant v f t| ≤ lebesgueFunction v t := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (h i)

/-- **Independent ranges of a function and its interpolant away from the nodes.**
Let $v_1,\ldots,v_n$ be distinct real nodes, $t$ a point different from all of them, and
$a,b\in\mathbb R$. Write $P_f$ for the Lagrange interpolant and $L(t)$ for the sum of the
absolute cardinal basis values at $t$. A real continuous function on the line with $|f|\le1$,
$f(t)=a$ and $P_f(t)=b$ exists exactly when $|a|\le1$ and $|b|\le L(t)$. For no nodes the
interpolant and the Lebesgue function are both zero.

Source: proved here. -/
theorem joint_range (hv : Function.Injective v) {t : ℝ} (ht : t ∉ range v) (a b : ℝ) :
    (∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 1) ∧ f t = a ∧ evalInterpolant v f t = b) ↔
      |a| ≤ 1 ∧ |b| ≤ lebesgueFunction v t := by
  classical
  constructor
  · rintro ⟨f, -, hf, rfl, rfl⟩; exact ⟨hf _, value_le (fun i => hf _) t⟩
  rintro ⟨ha, hb⟩
  let L := lebesgueFunction v t
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => abs_nonneg _
  let c := b / L
  have hc : |c| ≤ 1 := by
    rcases hL.eq_or_lt with h | h
    · simp [c, ← h]
    · rw [show |c| = |b| / L by simp [c, abs_div, abs_of_pos h]]
      exact (div_le_one h).mpr hb
  have hprod : c * L = b := by
    rcases eq_or_ne L 0 with h | h
    · change |b| ≤ L at hb; rw [h] at hb; simp [h, abs_nonpos_iff.mp hb]
    · exact div_mul_cancel₀ b h
  let w (i : Fin n) := evalBasis v i t
  let data (i : Fin n) := if 0 ≤ w i then c else -c
  let d := Function.extend v data (fun _ => a)
  have hnode (i : Fin n) : d (v i) = data i := hv.extend_apply _ _ i
  have hout : d t = a := Function.extend_apply' _ _ _ ht
  let S := insert t (Finset.univ.image v)
  obtain ⟨f, hcont, hf, hd⟩ := extend_data S d (by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
    · rwa [hout]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hnode]; dsimp only [data]; split_ifs <;> simpa using hc)
  refine ⟨f, hcont, hf, (hd _ (Finset.mem_insert_self ..)).trans hout, ?_⟩
  calc
    evalInterpolant v f t = ∑ i, c * |w i| := by
      apply Finset.sum_congr rfl; intro i hi
      rw [hd _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v hi)), hnode]
      change data i * w i = _
      by_cases h : 0 ≤ w i
      · simp [data, h, abs_of_nonneg h]
      · simp [data, h, abs_of_neg (lt_of_not_ge h)]
    _ = b := by rw [← Finset.mul_sum]; exact hprod

private theorem weights_sum (hv : Function.Injective v)
    (hne : (Finset.univ : Finset (Fin n)).Nonempty) (t : ℝ) : ∑ i, evalBasis v i t = 1 := by
  have h := congrArg (Polynomial.eval t) (sum_basis hv.injOn hne)
  simpa only [eval_finsetSum, eval_one, evalBasis] using h

/-- **The Lebesgue function exceeds one at every non-node for degree at least two.**
For $n\ge3$ distinct real interpolation nodes and any real $t$, the sum of the absolute
cardinal basis values at $t$ is strictly greater than one if and only if $t$ is not a node.

Source: proved here. -/
theorem strict_iff (hn : 3 ≤ n) (hv : Function.Injective v) (t : ℝ) :
    1 < lebesgueFunction v t ↔ t ∉ range v := by
  classical
  constructor
  · rintro h ⟨i, rfl⟩; rw [lebesgueFunction_at_node v hv i] at h; exact (lt_irrefl _ h)
  intro ht; let w (i : Fin n) := evalBasis v i t
  have sne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum : ∑ i, w i = 1 := weights_sum hv sne t
  have hquad : ∑ i, (v i - t) ^ 2 * w i = 0 := by
    let P : ℝ[X] := (X - C t) ^ 2
    have deg : P.degree < ↑(Finset.univ : Finset (Fin n)).card := by
      simp only [P, degree_pow, degree_X_sub_C, Finset.card_univ, Fintype.card_fin]
      change ((2 : ℕ) : WithBot ℕ) < (n : WithBot ℕ); exact_mod_cast (show 2 < n by omega)
    have h := congrArg (Polynomial.eval t) (eq_interpolate hv.injOn deg)
    simpa [P, Lagrange.interpolate_apply, eval_finsetSum, w, evalBasis] using h.symm
  by_contra! h
  have he : ∑ i, w i = ∑ i, |w i| := le_antisymm
    (Finset.sum_le_sum fun i _ => le_abs_self _) (hsum ▸ h)
  have hw (i : Fin n) : 0 ≤ w i := by
    have eq := (Finset.sum_eq_sum_iff_of_le
      (fun i (_ : i ∈ Finset.univ) => le_abs_self (w i))).mp he
    rw [eq i (Finset.mem_univ i)]; exact abs_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
    mul_nonneg (sq_nonneg (v i - t)) (hw i))).mp hquad
  have hzero (i : Fin n) : w i = 0 := (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr (fun hi => ht ⟨i, hi⟩)))
  simp only [hzero, Finset.sum_const_zero] at hsum; norm_num at hsum

/-- **Sharp uniform interpolation error on a compact set.**
Let $K\subseteq\mathbb R$ be compact and contain all $n$ distinct interpolation nodes and
at least one further point. Some $t\in K$ maximizes the Lebesgue function $L$ on $K$. The
largest error $|f(s)-P_f(s)|$, over $s\in K$ and all real functions continuous and bounded
by one in absolute value on $K$, is $1+L(t)$.

Source: proved here. -/
theorem compact_error {K : Set ℝ} (hK : IsCompact K) (hv : Function.Injective v)
    (hsub : range v ⊆ K) (hex : ∃ s ∈ K, s ∉ range v) : ∃ t ∈ K,
      (∀ s ∈ K, lebesgueFunction v s ≤ lebesgueFunction v t) ∧
      IsGreatest {r : ℝ | ∃ f : ℝ → ℝ, ContinuousOn f K ∧ (∀ x ∈ K, |f x| ≤ 1) ∧
        ∃ s ∈ K, r = |f s - evalInterpolant v f s|} (1 + lebesgueFunction v t) := by
  obtain ⟨s, hs, hsn⟩ := hex
  have hc : Continuous (lebesgueFunction v) := by
    unfold lebesgueFunction evalBasis
    exact continuous_finsetSum _ (fun i _ => (Lagrange.basis Finset.univ v i).continuous.abs)
  obtain ⟨z, hz, hzmax⟩ := hK.exists_isMaxOn ⟨s, hs⟩ hc.continuousOn
  obtain ⟨t, ht, hm, htn⟩ : ∃ t ∈ K, IsMaxOn (lebesgueFunction v) K t ∧ t ∉ range v := by
    by_cases h : z ∈ range v
    · obtain ⟨j, rfl⟩ := h
      have hle : lebesgueFunction v (v j) ≤ lebesgueFunction v s := calc
        lebesgueFunction v (v j) = 1 := lebesgueFunction_at_node v hv j
        _ = ∑ i, evalBasis v i s := (weights_sum hv ⟨j, Finset.mem_univ j⟩ s).symm
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le_abs_self (evalBasis v i s)
      exact ⟨s, hs, fun _ hu ↦ (hzmax hu).trans hle, hsn⟩
    · exact ⟨z, hz, hzmax, h⟩
  have hL : 0 ≤ lebesgueFunction v t := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨f, hf, hb, hft, hpt⟩ := (joint_range hv htn (-1) (lebesgueFunction v t)).mpr
    ⟨by norm_num, by rw [abs_of_nonneg hL]⟩
  refine ⟨t, ht, fun x hx => hm hx, ⟨f, hf.continuousOn, fun x _ => hb x, t, ht, ?_⟩, ?_⟩
  · rw [hft, hpt, abs_of_nonpos (by linarith : -1 - lebesgueFunction v t ≤ 0)]; ring
  · rintro r ⟨g, -, hg, z, hz, rfl⟩
    have hz' := (value_le (fun i => hg _ (hsub ⟨i, rfl⟩)) z).trans (hm hz)
    exact (abs_sub _ _).trans (add_le_add (hg z hz) hz')

end LagrangeSampling
