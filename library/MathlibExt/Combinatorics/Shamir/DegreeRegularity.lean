/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Shamir.DegreeTails
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Degree-cut concentration along the full deletion process -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Uniform concentration of degree sums on vertex subsets -/

section
open Finset Real

private def cutClass {α : Type*} [DecidableEq α] (K : Finset (Finset α)) (W : Finset α) (j : ℕ) :=
  K.filter (fun e => j < (e ∩ W).card)

private lemma sum_degree_cut {α : Type*} [DecidableEq α] (K H : Finset (Finset α))
    (hH : H ⊆ K) (hk : ∀ e ∈ K, e.card = 3) (W : Finset α) :
    ∑ v ∈ W, degreeOf H {v} = ∑ j ∈ range 3, (H ∩ cutClass K W j).card := by
  have hg (v : α) : degreeOf H {v} = ∑ e ∈ H, if v ∈ e then 1 else 0 := by
    simp only [degreeOf, card_filter, singleton_subset_iff]
  rw [sum_congr rfl (fun v _ => hg v), sum_comm]
  have h₁ (e : Finset α) : (∑ v ∈ W, if v ∈ e then 1 else 0) = (e ∩ W).card := by
    rw [← card_filter]
    congr 1
    ext v; simp [and_comm]
  rw [sum_congr rfl (fun e _ => h₁ e)]
  have h₂ (j : ℕ) : (H ∩ cutClass K W j).card = ∑ e ∈ H, if j < (e ∩ W).card then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext e
    simp only [cutClass, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hH h.1, h.2⟩⟩
  rw [sum_congr rfl (fun j _ => h₂ j), sum_comm]
  apply sum_congr rfl
  intro e he
  have h₃ : (e ∩ W).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (hk e (hH he))
  rw [← card_filter]
  have hset : (range 3).filter (fun j => j < (e ∩ W).card) = range (e ∩ W).card := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le h₃
  rw [hset, card_range]

/- **Degree-cut identities for triples.** In a fixed family $K$ of triples on $3n$ vertices,
let $A_j$ consist of complete triples meeting $W$ in more than $j$ vertices, for $j=0,1,2$.
For every $H\subseteq K$, the sum of degrees over $W$ is the sum of $|H\cap A_j|$. When $K$ is
complete and $n>0$, the sum of the three layer means for a sample of size $m$ is $m|W|/n$.
The statement uses the complete family for $K$; the identity holds also for $m$ outside the
feasible range as an algebraic scaling identity, not as an expectation.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (54), (129))][kahn2023shamir];
the finite cut decomposition is derived here. -/
private lemma triple_cut_means {n : ℕ} (hn : 0 < n) (W : Finset (Fin (3 * n))) (m : ℕ) :
    let K := (univ : Finset (Fin (3 * n))).powersetCard 3
    let A := fun j => K.filter (fun e => j < (e ∩ W).card)
    (∀ H ⊆ K, ∑ v ∈ W, degreeOf H {v} = ∑ j ∈ range 3, (H ∩ A j).card) ∧
    (∑ j ∈ range 3, (m : ℝ) * ((A j).card / (K.card : ℝ))) = m * (W.card / (n : ℝ)) := by
  let V := (univ : Finset (Fin (3 * n)))
  let K := V.powersetCard 3
  let A := cutClass K W
  have hk (e : Finset (Fin (3 * n))) (he : e ∈ K) : e.card = 3 := (mem_powersetCard.mp he).2
  refine ⟨fun H hH => sum_degree_cut K H hH hk W, ?_⟩
  have hc := sum_degree_cut K K Subset.rfl hk W
  have hV : V.card = 3 * n := by simp [V]
  have hstar (v : Fin (3 * n)) : degreeOf K {v} = (3 * n - 1).choose 2 := by
    dsimp only [degreeOf, K]
    rw [card_filter_powersetCard_subset {v} V 3 (subset_univ _) (by simp), card_singleton, hV]
  have ha (j : ℕ) : K ∩ cutClass K W j = A j := inter_eq_right.mpr (filter_subset _ _)
  simp only [hstar, ha, sum_const, nsmul_eq_mul] at hc
  have he : K.card = n * (3 * n - 1).choose 2 := by
    rw [show K = _ from rfl, card_powersetCard, hV]
    simpa only [Nat.mul_comm n 3] using Nat.choose_mul_right (m := n) (n := 3) (by decide)
  have hkn : (0 : ℝ) < K.card := by
    apply Nat.cast_pos.mpr
    rw [he]
    exact Nat.mul_pos hn (Nat.choose_pos (by omega))
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  change (∑ j ∈ range 3, (m : ℝ) * ((A j).card / (K.card : ℝ))) = _
  rw [← mul_sum, ← sum_div, ← Nat.cast_sum, ← hc, Nat.cast_mul]
  have hreal : (K.card : ℝ) = n * ((3 * n - 1).choose 2 : ℝ) := by exact_mod_cast he
  field_simp
  linear_combination (m : ℝ) * W.card * hreal.symm

/-- **Uniform excess bound for vertex-subset degree sums.** On $3n$ vertices, a finite edge
family $H$ meets the bound with tolerance $d$ if every vertex subset $W$ has total degree at most
$|H||W|/n+d|H|$. Division by $n=0$ is interpreted as zero. For triple systems the baseline
$|H||W|/n$ is the sum over $W$ of the mean vertex degree.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (54), (129))][kahn2023shamir];
the cut formulation is used here to imply concentration for almost all vertices. -/
@[expose] def degreeCutBound (n : ℕ) (d : ℝ) (H : Finset (Finset (Fin (3 * n)))) : Prop :=
  ∀ W : Finset (Fin (3 * n)), (∑ v ∈ W, (degreeOf H {v} : ℝ)) ≤
    (H.card : ℝ) * (W.card / (n : ℝ)) + d * H.card

private lemma cut_rate_pos {d : ℝ} (hd : 0 < d) : 0 < (1 + d) * log (1 + d) - d := by
  have hx : 0 < 1 + d := by linarith
  have hh := log_lt_sub_one_of_pos (inv_pos.mpr hx) (show (1 + d)⁻¹ ≠ 1 by
    rw [ne_eq, inv_eq_one]; linarith)
  rw [log_inv] at hh
  have hh' := mul_lt_mul_of_pos_left hh hx
  rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hh'
  linarith only [hh']

private lemma marked_excess {α : Type*} [DecidableEq α] (K A : Finset α) (hA : A ⊆ K)
    (hK : 0 < K.card) {m : ℕ} (hm : m ≤ K.card) {d : ℝ} (hd : 0 < d) :
    let μ := (m : ℝ) * (A.card / (K.card : ℝ))
    (((K.powersetCard m).filter (fun H => μ + d * m ≤ ((H ∩ A).card : ℝ))).card : ℝ) /
      (K.powersetCard m).card ≤ exp (-((1 + d) * log (1 + d) - d) * m) := by
  let μ := (m : ℝ) * (A.card / (K.card : ℝ))
  let θ := log (1 + d)
  have hx : 0 < 1 + d := by linarith
  have hθ : 0 ≤ θ := log_nonneg (by linarith)
  have h := count_tail hA hK hm θ (μ + d * m) (fun H => μ + d * m ≤ ((H ∩ A).card : ℝ))
    (fun H _ he => mul_le_mul_of_nonneg_left he hθ)
  apply h.trans
  apply exp_le_exp.mpr
  have hμ : μ ≤ m := by
    have hp := (div_le_one (by exact_mod_cast hK : (0 : ℝ) < K.card)).mpr
      (by exact_mod_cast card_le_card hA : (A.card : ℝ) ≤ K.card)
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have ht : 0 ≤ d - θ := by dsimp [θ]; linarith [log_le_sub_one_of_pos hx]
  change μ * (exp θ - 1) - θ * (μ + d * m) ≤ _
  rw [show exp θ = 1 + d from exp_log hx]
  change μ * (1 + d - 1) - θ * (μ + d * m) ≤ -((1 + d) * θ - d) * m
  linarith only [mul_le_mul_of_nonneg_right hμ ht]

open Classical in
/- **Fixed-layer tail for simultaneous degree cuts.** Let $n>0$, $d>0$ and
$0\leq m\leq\binom{3n}{3}$. In the uniform $m$-edge triple system the probability that some
vertex subset has total degree greater than $m|W|/n+3dm$ is at most
$3\,2^{3n}\exp[-m((1+d)\log(1+d)-d)]$. All choices of the subset are allowed after seeing the
graph. The estimate can exceed one in small layers.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (54), (129))][kahn2023shamir];
the explicit simultaneous bound follows by counting degree cuts. -/
private lemma degree_cut_tail {n m : ℕ} (hn : 0 < n) (hm : m ≤ (3 * n).choose 3) {d : ℝ}
    (hd : 0 < d) :
    let K := (univ : Finset (Fin (3 * n))).powersetCard 3
    let L := K.powersetCard m
    ((L.filter (fun H => ¬degreeCutBound n (3 * d) H)).card : ℝ) / L.card ≤
      3 * (2 : ℝ) ^ (3 * n) * exp (-((1 + d) * log (1 + d) - d) * m) := by
  classical
  let V := (univ : Finset (Fin (3 * n)))
  let K := V.powersetCard 3
  let L := K.powersetCard m
  let I := V.powerset ×ˢ range 3
  let μ := fun (W : Finset (Fin (3 * n))) (j : ℕ) =>
    (m : ℝ) * ((cutClass K W j).card / (K.card : ℝ))
  let B := fun z : Finset (Fin (3 * n)) × ℕ => L.filter (fun H => μ z.1 z.2 + d * m ≤
    ((H ∩ cutClass K z.1 z.2).card : ℝ))
  have hK : K.card = (3 * n).choose 3 := by simp [K, V]
  have hK₀ : 0 < K.card := hK ▸ Nat.choose_pos (by omega)
  have hsub : L.filter (fun H => ¬degreeCutBound n (3 * d) H) ⊆ I.biUnion B := by
    intro H hH
    obtain ⟨hHL, hfail⟩ := mem_filter.mp hH
    obtain ⟨hHK, hsize⟩ := mem_powersetCard.mp hHL
    by_contra hnot
    apply hfail
    intro W
    have hgood (j : ℕ) (hj : j ∈ range 3) :
        ((H ∩ cutClass K W j).card : ℝ) ≤ μ W j + d * m := by
      by_contra! hlarge
      exact hnot (mem_biUnion.mpr ⟨(W, j), mem_product.mpr ⟨mem_powerset.mpr (subset_univ _), hj⟩,
        mem_filter.mpr ⟨hHL, hlarge.le⟩⟩)
    obtain ⟨hc, hμ⟩ := triple_cut_means hn W m
    have he : (∑ v ∈ W, (degreeOf H {v} : ℝ)) =
        ∑ j ∈ range 3, ((H ∩ cutClass K W j).card : ℝ) := by exact_mod_cast hc H hHK
    change (∑ j ∈ range 3, μ W j) = _ at hμ
    rw [he, hsize]
    have hs := sum_le_sum hgood
    rw [sum_add_distrib, hμ, sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat] at hs
    linarith only [hs]
  have ht (z : Finset (Fin (3 * n)) × ℕ) (hz : z ∈ I) : ((B z).card : ℝ) / L.card ≤
      exp (-((1 + d) * log (1 + d) - d) * m) :=
    marked_excess K (cutClass K z.1 z.2) (filter_subset _ _) hK₀ (hK ▸ hm) hd
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hprob : ((L.filter (fun H => ¬degreeCutBound n (3 * d) H)).card : ℝ) / L.card ≤
      ∑ z ∈ I, ((B z).card : ℝ) / L.card := by
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  apply (hprob.trans (sum_le_sum ht)).trans_eq
  simp only [sum_const, nsmul_eq_mul, I, card_product, card_powerset, card_range, V, card_univ,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

open Classical in
/- **Overwhelming concentration of all degree cuts.** Fix $a,b>0$. For every sufficiently large
$n$, uniformly in $n\log n\leq m\leq\binom{3n}{3}$, the probability that any vertex subset in
the uniform $m$-edge triple system has a degree sum exceeding $m|W|/n+am$ is at most $n^{-b}$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Appendix, (54), (129))][kahn2023shamir];
the simultaneous cut formulation is derived here. -/
private lemma degree_cut_overwhelming {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m : ℕ, n * log n ≤ m → m ≤ (3 * n).choose 3 →
      let L := ((univ : Finset (Fin (3 * n))).powersetCard 3).powersetCard m
      ((L.filter (fun H => ¬degreeCutBound n a H)).card : ℝ) / L.card ≤ (n : ℝ) ^ (-b) := by
  let d := a / 3
  let κ := (1 + d) * log (1 + d) - d
  have hd : 0 < d := by dsimp [d]; positivity
  have hk : 0 < κ := cut_rate_pos hd
  have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := tendsto_log_atTop.comp hnat
  filter_upwards [Filter.eventually_ge_atTop 3,
    hlog.eventually_ge_atTop ((3 * log 2 + b + 1) / κ)] with n hn hlarge
  intro m hm hK
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := degree_cut_tail (by omega : 0 < n) hK hd
  rw [show 3 * d = a by dsimp [d]; ring] at h
  apply h.trans
  change 3 * (2 : ℝ) ^ (3 * n) * exp (-κ * m) ≤ _
  have h₃ : (3 : ℝ) ≤ exp n := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hn', add_one_le_exp (n : ℝ)]
  have he : (2 : ℝ) ^ (3 * n) = exp ((3 * (n : ℝ)) * log 2) := by
    rw [show 3 * (n : ℝ) = ((3 * n : ℕ) : ℝ) by push_cast; rfl, exp_nat_mul,
      exp_log (by norm_num)]
  rw [he, rpow_def_of_pos hn₀]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (exp_pos _).le)
    (exp_pos _).le)
  rw [← exp_add, ← exp_add]
  apply exp_le_exp.mpr
  change (3 * log 2 + b + 1) / κ ≤ log (n : ℝ) at hlarge
  have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hlarge) hn₀.le
  have h₂ := mul_le_mul_of_nonneg_left hm hk.le
  have h₃' := mul_le_mul_of_nonneg_left (log_le_self hn₀.le) hb.le
  linarith only [h₁, h₂, h₃']

end

/-! ## Regularity of all layers of the supercritical deletion process -/

section
open Finset Real Filter Topology

/-- **Regularity of a triple system.** Write $D=|H|/n$, with division by zero defined as zero.
A family on $3n$ vertices is regular with parameters $c,C,a$ if every vertex degree is at least
$cD$ and less than $CD$, every distinct pair has codegree less than $aD$, and every vertex subset
$W$ has total degree at most $D|W|+a|H|$. For actual triples the last condition implies that the
sum of the absolute degree deviations from $D$ is at most $2a|H|$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, (54)–(56))][kahn2023shamir];
the cut bound is a quantitative strengthening of the almost-all degree condition. -/
@[expose] def degreeRegularity (n : ℕ) (c C a : ℝ) (H : Finset (Edge n)) : Prop :=
  (∀ v : Vertex n, c * (H.card / (n : ℝ)) ≤ degreeOf H {v}) ∧
  (∀ v : Vertex n, (degreeOf H {v} : ℝ) < C * (H.card / (n : ℝ))) ∧
  (∀ Q ∈ (univ : Finset (Vertex n)).powersetCard 2, (degreeOf H Q : ℝ) < a * (H.card / (n : ℝ))) ∧
  degreeCutBound n a H

private lemma failure_conj (n M : ℕ) (R S : Finset (Edge n) → Prop) :
    regularityFailure n M (fun H => R H ∧ S H) ≤
      regularityFailure n M R + regularityFailure n M S := by
  classical
  let K := (univ : Finset (Vertex n)).powersetCard 3
  let T := K.card - M
  let F := deletionPaths K T
  let E := fun (P : Finset (Edge n) → Prop) =>
    F.filter (fun w => ∃ s < T, ¬P (remaining K (w.take s)))
  have hsub : E (fun H => R H ∧ S H) ⊆ E R ∪ E S := by
    intro w hw
    simp only [E, mem_filter] at hw
    obtain ⟨hw, s, hs, hb⟩ := hw
    by_cases hr : R (remaining K (w.take s))
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, s, hs, fun h => hb ⟨hr, h⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, s, hs, hr⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hreal := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hc) (Nat.cast_nonneg F.card)
  rw [Nat.cast_add, add_div] at hreal
  exact hreal

private lemma process_cut {d : ℝ} (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, ∀ M : ℕ,
    M ≤ (3 * n).choose 3 → n * log n ≤ M → regularityFailure n M (degreeCutBound n d) ≤ 1 / n := by
  filter_upwards [degree_cut_overwhelming hd (by norm_num : (0 : ℝ) < 8), eventually_ge_atTop 28]
    with n h hn
  intro M hM hlog
  let P := fun (_i : Unit) (_m : ℕ) (H : Finset (Edge n)) => ¬degreeCutBound n d H
  have hi : ({()} : Finset Unit).card ≤ n ^ 3 := by
    rw [card_singleton]; exact Nat.one_le_pow _ _ (by omega)
  have he := rare_layer_tests hn hM {()} hi P (fun m hm hk _ _ => by
    apply le_trans _ (h m (hlog.trans (Nat.cast_le.mpr hm)) hk)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro H hw
    simpa only [mem_filter, P] using hw)
  simpa [P] using he

private lemma vanishing_tolerances (P : ℕ → ℝ → Prop) (h : ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, P n a) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ᶠ n in atTop, P n (a n) := by
  classical
  let v := fun j : ℕ => 1 / ((j : ℝ) + 1)
  let k := fun n : ℕ => Nat.findGreatest (fun j => P n (v j)) n
  have hv (j : ℕ) : 0 < v j := by dsimp [v]; positivity
  have hk : Tendsto k atTop atTop := tendsto_atTop.mpr fun j => by
    filter_upwards [h (v j) (hv j), eventually_ge_atTop j] with n hn hj
    exact Nat.le_findGreatest hj hn
  have hlim : Tendsto v atTop (𝓝 0) := by
    have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop (hnat.atTop_add tendsto_const_nhds)
  refine ⟨v ∘ k, fun n => hv (k n), hlim.comp hk, ?_⟩
  filter_upwards [h (v 0) (hv 0)] with n hn
  exact Nat.findGreatest_spec (P := fun j => P n (v j)) (Nat.zero_le n) hn

/-- **Regularity throughout the supercritical deletion process.** Given $\varepsilon>0$ there
are a constant $c>0$ and a positive sequence $a_n\to0$ with the following property. Take any
sequence of positive feasible terminal sizes $M(n)\geq(1+\varepsilon)n\log n$ for all sufficiently
large $n$. With probability tending to one along one uniform deletion path, every proper prefix
has vertex degrees between $cD$ and $(e+8)D$, pair codegrees below $a_nD$, and total degree on
every vertex subset $W$ at most $D|W|+a_n|H|$, where $D=|H|/n$. In particular the sum of the
absolute degree deviations is at most $2a_n|H|$. The choices of $c,a_n$ do not depend on $M$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 5, (54)–(56), and Appendix,
proof of (20))][kahn2023shamir]; the simultaneous cut estimate is derived here. -/
lemma process_regularity {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ a : ℕ → ℝ,
    (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ ∀ M : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, 0 < M n ∧ (1 + ε) * n * log n ≤ M n ∧ M n ≤ (3 * n).choose 3) →
      Tendsto (fun n => regularityFailure n (M n) (degreeRegularity n c (exp 1 + 8) (a n)))
        atTop (𝓝 0) := by
  classical
  obtain ⟨c, hc, hmin⟩ := process_min_degree hε
  let Min := fun n (H : Finset (Edge n)) => ∀ v : Vertex n,
    c * (H.card / (n : ℝ)) ≤ (degreeOf H {v} : ℝ)
  let Max := fun n (H : Finset (Edge n)) => ∀ v : Vertex n,
    (degreeOf H {v} : ℝ) < (exp 1 + 8) * (H.card / (n : ℝ))
  let Pair := fun n (d : ℝ) (H : Finset (Edge n)) =>
    ∀ Q ∈ (univ : Finset (Vertex n)).powersetCard 2, (degreeOf H Q : ℝ) < d * (H.card / (n : ℝ))
  let P := fun (n : ℕ) (d : ℝ) => ∀ M : ℕ, M ≤ (3 * n).choose 3 → n * log n ≤ M →
    regularityFailure n M (Pair n d) ≤ 1 / n ∧ regularityFailure n M (degreeCutBound n d) ≤ 1 / n
  have hp (d : ℝ) (hd : 0 < d) : ∀ᶠ n : ℕ in atTop, P n d := by
    filter_upwards [process_max_codegree hd, process_cut hd] with n h₁ h₂
    exact fun M hm hlog => ⟨h₁ M hm hlog, h₂ M hm hlog⟩
  obtain ⟨a, ha, hlim, hrare⟩ := vanishing_tolerances P hp
  refine ⟨c, hc, a, ha, hlim, ?_⟩
  intro M hM
  have hlow := hmin M hM
  have hminlim : Tendsto (fun n => regularityFailure n (M n) (Min n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) _ hlow
    filter_upwards with n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    simp only [mem_filter] at hw ⊢
    obtain ⟨hw, s, hs, hbad⟩ := hw
    change ¬∀ v : Vertex n, _ ≤ _ at hbad
    push Not at hbad
    exact ⟨hw, s, hs.le, hbad⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrest : Tendsto (fun n : ℕ => (3 : ℝ) / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hnat
  have herr := hminlim.add hrest
  rw [add_zero] at herr
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) _ herr
  filter_upwards [hM, hrare, eventually_ge_atTop 28] with n hM hrare hn
  have hlog : n * log n ≤ M n := by
    apply le_trans _ hM.2.1
    have hnlog := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (log_natCast_nonneg n)
    nlinarith only [mul_nonneg hε.le hnlog]
  obtain ⟨hpair, hcut⟩ := hrare (M n) hM.2.2 hlog
  have hmax := process_max_degree hn hM.2.2 hlog
  let F := fun R => regularityFailure n (M n) R
  let Q := Pair n (a n)
  let S := degreeCutBound n (a n)
  have h₁ := failure_conj n (M n) (Min n) (fun H => Max n H ∧ Q H ∧ S H)
  have h₂ := failure_conj n (M n) (Max n) (fun H => Q H ∧ S H)
  have h₃ := failure_conj n (M n) Q S
  change F (degreeRegularity n c (exp 1 + 8) (a n)) ≤ F (Min n) + 3 / n
  change F (degreeRegularity n c (exp 1 + 8) (a n)) ≤ _ at h₁
  change F (Max n) ≤ _ at hmax
  change F Q ≤ _ at hpair
  change F S ≤ _ at hcut
  calc
    _ ≤ F (Min n) + (F (Max n) + (F Q + F S)) :=
      h₁.trans (add_le_add le_rfl (h₂.trans (add_le_add le_rfl h₃)))
    _ ≤ F (Min n) + ((1 / n : ℝ) + (1 / n + 1 / n)) :=
      add_le_add le_rfl (add_le_add hmax (add_le_add hpair hcut))
    _ = _ := by ring

end

end MathlibExt.Combinatorics.Shamir
