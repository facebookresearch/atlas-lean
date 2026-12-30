/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.HistogramMoment
public import MathlibExt.Combinatorics.Erdos625.MultiplicitySum
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

private abbrev Kind := ℕ × ℕ × ℕ
private abbrev Vh (h : Multiset Kind) := (h.map (fun k => k.2.2)).sum
private abbrev N (r : Multiset ℕ) (k : Kind) :=
  r.count k.1 * r.count k.2.1 * overlapBlockWeight k.1 k.2.1 k.2.2

/-- **Activity of one overlap type.** For a residual size multiset $r$, a real vertex price $p$
and $k=(u,v,x)$, the activity is $r_u r_v\binom ux\binom vx x!2^{\binom x2}/p^x$.
For $p>0$, the factor $p^x$ is the price assigned to this cell by sampling without replacement.
At $p=0$, the denominator is one if $x=0$; otherwise the quotient is defined to be zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public noncomputable def overlapActivity (r : Multiset ℕ) (p : ℝ) (k : ℕ × ℕ × ℕ) :=
  ((r.count k.1 * r.count k.2.1 * overlapBlockWeight k.1 k.2.1 k.2.2 : ℕ) : ℝ) / p ^ k.2.2

private theorem price_prod (p : ℝ) (h : Multiset Kind) :
    ∏ k ∈ h.toFinset, (p ^ k.2.2) ^ h.count k = p ^ Vh h := by
  rw [← prod_multiset_map_count]
  induction h using Multiset.induction_on with
  | empty => simp [Vh]
  | cons k h ih =>
    simp only [Vh, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, pow_add] at ih ⊢
    rw [ih]

private theorem priced_coef (s : ℕ) (r : Multiset ℕ) (p : ℝ) (K : Finset Kind) (h : Multiset Kind)
    (hs : h.toFinset ⊆ K) (hp : 0 < p) (hden : p ^ Vh h ≤ s.descFactorial (Vh h)) :
    histogramCoefficient s r h ≤
      ∏ k ∈ K, overlapActivity r p k ^ h.count k / (h.count k).factorial := by
  let f (k : Kind) := (N r k : ℝ) ^ h.count k / (h.count k).factorial
  change _ ≤ _
  have hnum : histogramCoefficient s r h = (∏ k ∈ h.toFinset, f k) / s.descFactorial (Vh h) := by
    simp only [histogramCoefficient, f, N, Nat.cast_mul, Vh]
  rw [hnum]
  apply (div_le_div_of_nonneg_left (prod_nonneg (fun k _ => by dsimp [f]; positivity))
    (pow_pos hp _) hden).trans_eq
  rw [← price_prod p h, ← prod_div_distrib]
  apply Eq.trans _ (prod_subset hs (f := fun k => overlapActivity r p k ^ h.count k /
    (h.count k).factorial) (fun k _ hk => by
      simp [Multiset.count_eq_zero_of_notMem (by simpa using hk)]))
  apply prod_congr rfl; intro k hk
  dsimp only [f, overlapActivity, N]; rw [div_pow]; ring

/-- **Poisson summation of residual histogram coefficients.** Fix a residual profile $r$, $s$
vertices, and a positive real price $p$. For any finite collection $H$ of distinct histograms
supported on a set of types $K$, write $D_h=\sum_{(u,v,x)\in h}x$, with multiplicity. If
$p\le s+1-D_h$ for every $h\in H$, the sum of their residual coefficients is at most the
exponential of the sum of the activities over $K$. This uses $(s)_{D_h}\ge p^{D_h}$ rather than
replacing $(s)_{D_h}$ by $s^{D_h}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The price and histogram-summation bounds in the displayed form are derived here. -/
public theorem histogram_price_sum (s : ℕ) (r : Multiset ℕ) (p : ℝ) (hp : 0 < p)
    (K : Finset (ℕ × ℕ × ℕ)) (H : Finset (Multiset (ℕ × ℕ × ℕ)))
    (hs : ∀ h ∈ H, h.toFinset ⊆ K)
    (hc : ∀ h ∈ H, p ≤ ((s + 1 - (h.map (fun k => k.2.2)).sum : ℕ) : ℝ)) :
    (∑ h ∈ H, histogramCoefficient s r h) ≤ exp (∑ k ∈ K, overlapActivity r p k) :=
  (sum_le_sum (fun h hh => priced_coef s r p K h (hs h hh) hp
    ((pow_le_pow_left₀ hp.le (hc h hh) _).trans
      (by exact_mod_cast Nat.pow_sub_le_descFactorial s (Vh h))))).trans
    (sum_multiplicity_weights K H _ (fun k _ => by unfold overlapActivity; positivity) hs)

/-- **Residual partition weight summed over a histogram set.** For a complete profile on $s$
and a finite set $H$ of histograms, the residual weight restricted to $H$ is at most the sum of
the individual histogram coefficients over $H$.
The profile need only have the correct total size. If it has no realization, the empty sum
and the squared index count are zero and the residual weight is zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The price and histogram-summation bounds in the displayed form are derived here. -/
public theorem residual_weight_le_histogram_sum {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (r : Multiset ℕ) (hm : r.sum = s.card) (H : Finset (Multiset (ℕ × ℕ × ℕ))) :
    residualPairWeight s r (fun A B => blockOverlapHistogram A B ∈ H) ≤
      ∑ h ∈ H, histogramCoefficient s.card r h := by
  classical
  apply le_trans _ (sum_le_sum fun h (_ : h ∈ H) => residual_histogram_bound s r hm h)
  unfold residualPairWeight; dsimp only
  rw [← sum_div, sum_comm (s := H)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply sum_le_sum; intro z hz
  let h := blockOverlapHistogram z.1.val z.2.val
  by_cases hh : h ∈ H
  · simp only [show blockOverlapHistogram z.1.val z.2.val ∈ H from hh, ite_true]
    rw [sum_eq_single h]
    · simp [h]
    · intro k hk hne
      exact ite_eq_right (show blockOverlapHistogram z.1.val z.2.val ≠ k from hne.symm)
    · exact fun hx => (hx hh).elim
  · simp only [show blockOverlapHistogram z.1.val z.2.val ∉ H from hh, ite_false]
    exact sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- **Price bound for an actual unordered residual moment.** Let $r$ be a profile of total
size $|s|$, and $H$ a finite collection of histograms supported on a common set of types $K$.
If $0<p\le |s|+1-D_h$ for every $h\in H$, then the residual second-moment multiplier restricted
to pairs whose histogram belongs to $H$ is at most $\exp(\sum_{k\in K}z_k)$, where $z_k$ is
the activity at price $p$. The residual partitions are averaged as two unordered indices.
If no partition realizes $r$, the residual index set is empty and its normalized weight is zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The price and histogram-summation bounds in the displayed form are derived here. -/
public theorem residual_histogram_price_bound {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (r : Multiset ℕ) (hm : r.sum = s.card) (p : ℝ) (hp : 0 < p)
    (K : Finset (ℕ × ℕ × ℕ)) (H : Finset (Multiset (ℕ × ℕ × ℕ)))
    (hs : ∀ h ∈ H, h.toFinset ⊆ K)
    (hc : ∀ h ∈ H, p ≤ ((s.card + 1 - (h.map (fun k => k.2.2)).sum : ℕ) : ℝ)) :
    residualPairWeight s r (fun A B => blockOverlapHistogram A B ∈ H) ≤
      exp (∑ k ∈ K, overlapActivity r p k) :=
  (residual_weight_le_histogram_sum s r hm H).trans (histogram_price_sum s.card r p hp K H hs hc)

private theorem scaled_activity {q g : ℝ} (hq : 0 < q) (hg : 0 < g) (r : Multiset ℕ) (k : Kind) :
    overlapActivity r (q / g) k = g ^ k.2.2 * overlapActivity r q k := by
  unfold overlapActivity; rw [div_pow]; field_simp

private theorem expand_product (K : Finset Kind) (y z : Kind → ℝ) (h : Multiset Kind) :
    (∏ k ∈ K, (y k * z k) ^ h.count k / (h.count k).factorial) =
      (∏ k ∈ K, y k ^ h.count k) * ∏ k ∈ K, z k ^ h.count k / (h.count k).factorial := by
  rw [← prod_mul_distrib]; exact prod_congr rfl fun k _ => by rw [mul_pow, mul_div_assoc]

/-- **Histogram sum at a reduced vertex price.** Let $q>0$, $g\ge1$, and suppose all histograms
$h$ in a finite set $H$ are supported on $K$, with $D_h\le d|h|+U$ and $(q/g)^{D_h}\le(s)_{D_h}$
whenever $D_h\le s$. Their residual coefficients sum to at most
$g^U\exp(g^d\sum_{k\in K}z_k(q))$, where
$z_k(q)$ is the activity at price $q$. The factor $g^U$ is paid only once for the full sum.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The price and histogram-summation bounds in the displayed form are derived here. -/
public theorem reduced_price_histogram_sum (s : ℕ) (r : Multiset ℕ) {q g : ℝ} (hq : 0 < q)
    (hg : 1 ≤ g) (d U : ℕ) (K : Finset (ℕ × ℕ × ℕ)) (H : Finset (Multiset (ℕ × ℕ × ℕ)))
    (hs : ∀ h ∈ H, h.toFinset ⊆ K) (hvol : ∀ h ∈ H, (h.map (fun k => k.2.2)).sum ≤ d * h.card + U)
    (hprice : ∀ h ∈ H, let v := (h.map (fun k => k.2.2)).sum
      v ≤ s → (q / g) ^ v ≤ s.descFactorial v) :
    (∑ h ∈ H, histogramCoefficient s r h) ≤
      g ^ U * exp (g ^ d * ∑ k ∈ K, overlapActivity r q k) := by
  let z := overlapActivity r q
  have hg0 := zero_lt_one.trans_le hg
  have hz (k : Kind) : 0 ≤ z k := by dsimp only [z, overlapActivity]; positivity
  let f (h : Multiset Kind) := ∏ k ∈ K, (g ^ d * z k) ^ h.count k / (h.count k).factorial
  have one (h : Multiset Kind) (hh : h ∈ H) : histogramCoefficient s r h ≤ g ^ U * f h := by
    by_cases hv : s < Vh h
    · unfold histogramCoefficient
      rw [Nat.descFactorial_of_lt hv, Nat.cast_zero, div_zero]
      exact mul_nonneg (pow_nonneg hg0.le _) (prod_nonneg fun k _ => by positivity [hz k])
    have hcoef := priced_coef s r (q/g) K h (hs h hh) (div_pos hq hg0)
      (hprice h hh (le_of_not_gt hv))
    simp_rw [scaled_activity hq hg0] at hcoef
    rw [expand_product K (fun k => g ^ k.2.2)] at hcoef
    have he : ∏ k ∈ K, (g ^ k.2.2) ^ h.count k = g ^ Vh h :=
      (prod_subset (hs h hh) (fun k _ hk => by simp [Multiset.count_eq_zero_of_notMem
        (Multiset.mem_toFinset.not.mp hk)])).symm.trans (price_prod g h)
    rw [he] at hcoef
    dsimp only [f]; rw [expand_product K (fun _ => g ^ d), prod_pow_eq_pow_sum,
      Multiset.sum_count_eq_card (fun k hk => hs h hh (Multiset.mem_toFinset.mpr hk)), ← pow_mul,
      ← mul_assoc, ← pow_add]
    apply hcoef.trans
    apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun k _ => by positivity [hz k]))
    exact pow_le_pow_right₀ hg ((hvol h hh).trans_eq (add_comm ..))
  apply (sum_le_sum one).trans
  rw [← Finset.mul_sum, Finset.mul_sum (a := g^d)]
  exact mul_le_mul_of_nonneg_left (sum_multiplicity_weights K H (fun k => g^d * z k)
    (fun k _ => mul_nonneg (pow_nonneg hg0.le _) (hz k)) hs) (pow_nonneg hg0.le U)

end SimpleGraph.BoundedColoring
