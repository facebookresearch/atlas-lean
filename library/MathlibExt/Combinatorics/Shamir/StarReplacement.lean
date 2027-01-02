/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Shamir.Conditioning
public import MathlibExt.Combinatorics.Shamir.Matchings
public import MathlibExt.Combinatorics.Shamir.Sampling
public import MathlibExt.Combinatorics.Shamir.TwoViewpoints
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates for vertex replacements -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## All-triple typicality after removing a heavy triple -/

section
universe u

open Finset Real Filter Topology

private lemma restricted_edges {α : Type*} [DecidableEq α] (V Z : Finset α)
    (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3) :
    H ∩ (V \ Z).powersetCard 3 = survivingEdges H Z := by
  ext e
  simp only [survivingEdges, mem_filter, mem_inter, mem_powersetCard, subset_sdiff]
  constructor
  · rintro ⟨he, ⟨_, hd⟩, _⟩; exact ⟨he, hd⟩
  · rintro ⟨he, hd⟩
    obtain ⟨hV, h₃⟩ := mem_powersetCard.mp (hH he)
    exact ⟨he, ⟨hV, hd⟩, h₃⟩

open Classical in
/- **Typicality of the residual graph at a heavy triple.** Fix $d,b>0$, $0<v\le1$, and
$C\ge0$. Suppose the loss per matching edge and the nonnegative relative codegree bound tend
to zero. On $3n$ vertices sample a uniform $m$-edge triple system with $m\ge dn\log n$ in a
feasible layer. Uniformly for all sufficiently large $n$ and all specified triples $Z$, the
probability is at most $n^{-b}$ that the system meets the profile, $Z$ has weight at least the
present-edge reference value, and the system induced outside $Z$ fails all-triple typicality
at tolerance $v$. Conditioning on the outside edge set restores the uniform residual layer;
the maximum-degree part of the profile ensures that at least half the original edges remain.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 6, (64)–(65))][kahn2023shamir]. -/
private lemma residual_typical_tail {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ r n) {C d v b : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hv : 0 < v)
    (hv' : v ≤ 1) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : Type u) [DecidableEq α] (V : Finset α), V.card = 3 * n →
      ∀ m : ℕ, d * n * log n ≤ m → m ≤ (3 * n).choose 3 → ∀ Z ∈ V.powersetCard 3,
        let L := (V.powersetCard 3).powersetCard m
        ((L.filter (fun H => weightProfile V n H (a n) (r n) C ∧
          referenceWeight V H n ≤ (matchWeight V H Z : ℝ) ∧
          ¬allTripleTypical (V \ Z) (n - 1) (survivingEdges H Z) v)).card : ℝ) /
            L.card ≤ (n : ℝ) ^ (-b) := by
  classical
  let a' := fun k : ℕ => (((k : ℝ) + 1) * a (k + 1) + 4 * log ((k : ℝ) + 1) + 3) / k
  let r' := fun k : ℕ => 2 * r (k + 1)
  have har : Tendsto a' atTop (𝓝 0) := residual_loss_tendsto ha
  have hrr : Tendsto r' atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hr.comp (tendsto_add_atTop_nat 1)).const_mul 2
  have htail := all_triple_layer_tail.{u} har hrr (fun k => mul_nonneg (by norm_num) (hr₀ (k + 1)))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) (d := d / 2) (by positivity) hv hv'
    (by positivity : 0 < 2 * b)
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (N + 1), eventually_ge_atTop 28,
    hnat.eventually_ge_atTop (6 * C), (tendsto_log_atTop.comp hnat).eventually_ge_atTop (1 / d)]
    with n hn hlarge hbig hlog
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro α inst V hV m hm _ Z hZ
  let W := V \ Z
  let K := V.powersetCard 3
  let A := W.powersetCard 3
  let J := fun j : ℕ => d / 2 * k * log k ≤ j
  let P := fun G => weightProfile W k G (a' k) (r' k) (2 * C) ∧ ¬allTripleTypical W k G v
  have hk : 0 < k := by omega
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hW : W.card = 3 * k := by
    rw [show W = _ from rfl, card_sdiff_of_subset (mem_powersetCard.mp hZ).1,
      (mem_powersetCard.mp hZ).2, hV]; omega
  have hn₀ : 0 < (k : ℝ) + 1 := by positivity
  simp only [Nat.cast_succ, Function.comp_apply] at hbig hlog hm ⊢
  have hD : 1 ≤ m / ((k : ℝ) + 1) := (le_div_iff₀ hn₀).mpr (by
    nlinarith only [hm, mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hlog) hn₀.le])
  have hD₀ := (le_div_iff₀ hn₀).mp hD
  have hpush (H : Finset (Finset α)) (hH : H ∈ K.powersetCard m)
      (hprof : weightProfile V (k + 1) H (a (k + 1)) (r (k + 1)) C)
      (hw : referenceWeight V H (k + 1) ≤ (matchWeight V H Z : ℝ)) :
      J (H ∩ A).card ∧ weightProfile W k (H ∩ A) (a' k) (r' k) (2 * C) := by
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hH
    have hne : H.Nonempty := by
      apply card_pos.mp
      rw [hsize]
      exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < m)
    have hcut := cutoff_le_scale V H (Nat.succ_pos k) hV hsub hne zero_lt_one
      (by norm_num; exact_mod_cast (by omega : 27 ≤ k + 1))
    simp only [Nat.cast_succ, one_mul] at hcut
    have h := profile_after_triple V hk H hprof (hr₀ _) hC hbig (hsize ▸ hD) hZ
      (4 * log ((k : ℝ) + 1)) (hcut.trans hw)
    rw [restricted_edges V Z H hsub]
    refine ⟨?_, h.2⟩
    have hcount := h.1
    rw [hsize] at hcount
    have hl := log_le_log hk₀ (by linarith : (k : ℝ) ≤ k + 1)
    have hmul := mul_le_mul (by linarith : (k : ℝ) ≤ k + 1) hl (log_natCast_nonneg k) hn₀.le
    dsimp only [J]
    nlinarith only [hm, hcount, mul_le_mul_of_nonneg_left hmul hd.le]
  apply restriction_layer_bound K A (powersetCard_mono sdiff_subset) m P _ J (by positivity)
  · intro H hH he
    obtain ⟨hprof, hw, hbad⟩ := he
    obtain ⟨hsize, hp⟩ := hpush H hH hprof hw
    refine ⟨hsize, hp, ?_⟩
    rw [restricted_edges V Z H (mem_powersetCard.mp hH).1]
    exact hbad
  · intro j hj hmin
    have hcap : A.card = (3 * k).choose 3 := by simp [A, hW]
    have h := hN k (by omega) α W hW j hmin (hj.trans_eq hcap)
    apply h.trans
    have h₂ : (k : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by
      have htwo : 2 ≤ k := by omega
      have hkn : k + 1 ≤ k ^ 2 := by nlinarith only [htwo, Nat.mul_le_mul_left k htwo]
      exact_mod_cast hkn
    have he := rpow_le_rpow_of_nonpos hn₀ h₂ (neg_nonpos.mpr hb.le)
    have hex : -(2 * b) = ((2 : ℕ) : ℝ) * (-b) := by push_cast; ring
    rw [hex, rpow_natCast_mul hk₀.le]
    exact he

end

/-! ## Exposing the edges outside a vertex star -/

section
open Finset Real

-- All candidates which contain the pivot and avoid the other deleted vertices.
private def starPool {α : Type*} [DecidableEq α] (U : Finset (Finset α)) (Y : Finset α) (x : α) :=
  U.filter (fun e => x ∈ e ∧ Disjoint e Y)

-- Contribution of a candidate to the replacement weight once the edges outside the star are fixed.
private noncomputable def starContribution {α : Type*} [DecidableEq α] (V : Finset α)
    (F : Finset (Finset α)) (Y : Finset α) (x y : α) (e : Finset α) : ℝ :=
  if y ∈ e then 0 else
    matchWeight (V \ insert x Y) (survivingEdges F (insert x Y)) (insert y (e.erase x))

private lemma star_reveal {α : Type*} [DecidableEq α] (V : Finset α) (U F : Finset (Finset α))
    (hU : ∀ e ∈ U, e ⊆ V) (Y : Finset α) {x y : α} (hxV : x ∈ V) (hxy : x ≠ y) (hx : x ∉ Y)
    (hF : F ⊆ U \ starPool U Y x) (J : Finset (Finset α)) (hJ : J ⊆ starPool U Y x) :
    (matchWeight V (F ∪ J) (insert y Y) : ℝ) = ∑ e ∈ J, starContribution V F Y x y e := by
  have hsub : F ∪ J ⊆ U := union_subset (hF.trans sdiff_subset) (hJ.trans (filter_subset _ _))
  have heq : (F ∪ J).filter (fun e => x ∈ e ∧ Disjoint e Y) = J := by
    ext e
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, ha⟩
      · obtain ⟨heU, hno⟩ := mem_sdiff.mp (hF h)
        exact (hno (mem_filter.mpr ⟨heU, ha⟩)).elim
      · exact h
    · intro h
      exact ⟨Or.inr h, (mem_filter.mp (hJ h)).2⟩
  have hsurv : survivingEdges (F ∪ J) (insert x Y) = survivingEdges F (insert x Y) := by
    ext e
    simp only [survivingEdges, mem_filter, mem_union, disjoint_insert_right]
    constructor
    · rintro ⟨hf | hj, hab⟩
      · exact ⟨hf, hab⟩
      · exact (hab.1 (mem_filter.mp (hJ hj)).2.1).elim
    · rintro ⟨h, ha⟩
      exact ⟨Or.inl h, ha⟩
  rw [swap_weight_sum V (F ∪ J) (fun e he => hU e (hsub he)) Y hxV hxy hx, heq, hsurv,
    Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : y ∈ e <;> simp [he, starContribution]

-- The denominator is the size of the actual conditioning fiber. The exceptional fraction refers
-- to the fixed outside graph, not to the random completion under test.
private lemma conditional_swap_tail {α : Type*} [DecidableEq α] (V : Finset α)
    (U F : Finset (Finset α))
    (hU : ∀ e ∈ U, e ⊆ V) (Y : Finset α) {x y : α} (hxV : x ∈ V) (hxy : x ≠ y) (hx : x ∉ Y)
    (hF : F ⊆ U \ starPool U Y x) {m : ℕ} (hm : F.card ≤ m)
    (hk : m - F.card ≤ (starPool U Y x).card)
    (hA : 0 < (starPool U Y x).card) {b η ρ θ : ℝ} (hb : 0 < b) (hθ : 0 ≤ θ)
    (hρ : (((starPool U Y x).filter (fun e => starContribution V F Y x y e < b)).card : ℝ) ≤
      ρ * (starPool U Y x).card) :
    let k := m - F.card
    let A := starPool U Y x
    (((U.powersetCard m).filter (fun H => H \ A = F ∧
      (matchWeight V H (insert y Y) : ℝ) < (1 - η) * k * b)).card : ℝ) /
      ((U.powersetCard m).filter (fun H => H \ A = F)).card ≤
      exp (k * (ρ * (exp θ - 1) - θ * η)) := by
  classical
  let A := starPool U Y x
  let k := m - F.card
  let L := U.powersetCard m
  change ((L.filter (fun H => H \ A = F ∧ _)).card : ℝ) / (L.filter _).card ≤ _
  have hAU : A ⊆ U := filter_subset _ _
  have hFU : F ⊆ U \ A := hF
  have hden : (L.filter (fun H => H \ A = F)).card = (A.powersetCard k).card := by
    simpa only [and_true, filter_true] using fixed_outside_count hAU hFU hm (fun _ => True)
  let bad := fun H => (matchWeight V H (insert y Y) : ℝ) < (1 - η) * k * b
  change ((L.filter (fun H => H \ A = F ∧ bad H)).card : ℝ) / _ ≤ _
  have hnum : (L.filter (fun H => H \ A = F ∧ bad H)).card =
      ((A.powersetCard k).filter (fun J => bad (F ∪ J))).card := fixed_outside_count hAU hFU hm bad
  rw [hden, hnum]
  have hn (e : Finset α) : 0 ≤ starContribution V F Y x y e := by
    unfold starContribution
    split <;> positivity
  have hl := sample_sum_lower_tail A hA (starContribution V F Y x y) (fun e _ => hn e) hk
    (η := η) hb hθ hρ
  apply le_trans _ hl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro J hJ
  obtain ⟨hJ, hw⟩ := mem_filter.mp hJ
  exact mem_filter.mpr ⟨hJ, (star_reveal V U F hU Y hxV hxy hx hF J
    (mem_powersetCard.mp hJ).1) ▸ hw⟩

end

/-! ## Exceptional replacement vertices in a fixed exposed graph -/

section
open Finset

private lemma star_pair {α : Type*} [DecidableEq α] (V Z : Finset α) {x : α}
    {e : Finset α} (he : e ∈ starPool (V.powersetCard 3) (Z.erase x) x) :
    x ∈ e ∧ e.erase x ∈ (V \ Z).powersetCard 2 := by
  obtain ⟨heK, hxe, hd⟩ := mem_filter.mp he
  obtain ⟨heV, hsize⟩ := mem_powersetCard.mp heK
  refine ⟨hxe, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro v hv
    obtain ⟨hn, he'⟩ := mem_erase.mp hv
    exact mem_sdiff.mpr ⟨heV he', fun h => disjoint_left.mp hd he' (mem_erase.mpr ⟨hn, h⟩)⟩
  · rw [card_erase_of_mem hxe, hsize]

/- **Size of a star avoiding the other deleted vertices.** For $x\in Z\subseteq V$, the
number of triples in $V$ meeting $Z$ in exactly $x$ equals $\binom{|V\setminus Z|}{2}$. The
correspondence removes the vertex $x$. This includes ground sets with fewer than two remaining
vertices, when both sides vanish.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (70)–(72))][kahn2023shamir]. -/
private lemma star_pool_size {α : Type*} [DecidableEq α] (V Z : Finset α) (hz : Z ⊆ V) {x : α}
    (hx : x ∈ Z) : (starPool (V.powersetCard 3) (Z.erase x) x).card = (V \ Z).card.choose 2 := by
  rw [← card_powersetCard]
  apply card_bij (fun e _ => e.erase x) (fun e he => (star_pair V Z (x := x) he).2)
  · intro a ha b hb hab
    have h₁ := (star_pair V Z (x := x) ha).1
    have h₂ := (star_pair V Z (x := x) hb).1
    simpa only [insert_erase h₁, insert_erase h₂] using congrArg (insert x) hab
  · intro S hS
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hS
    have hn : x ∉ S := fun h => (mem_sdiff.mp (hs h)).2 hx
    refine ⟨insert x S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset (hz hx)
      (hs.trans sdiff_subset), by rw [card_insert_of_notMem hn, hc]⟩, mem_insert_self .., ?_⟩,
      erase_insert hn⟩
    apply disjoint_left.mpr
    intro v hv hv'
    rcases mem_insert.mp hv with rfl | hvS
    · exact notMem_erase v Z hv'
    · exact (mem_sdiff.mp (hs hvS)).2 (mem_of_mem_erase hv')

private lemma sum_incidence_le {α : Type*} [DecidableEq α] (W : Finset α)
    (E : Finset (Finset α)) (he : ∀ e ∈ E, e.card ≤ 3) :
    ∑ y ∈ W, (E.filter (y ∈ ·)).card ≤ 3 * E.card := by
  classical
  let R := fun (y : α) (e : Finset α) => y ∈ e
  have ht := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := W) (t := E) R
  change ∑ y ∈ W, (E.bipartiteAbove R y).card ≤ _
  rw [ht]
  calc
    _ ≤ ∑ _e ∈ E, 3 := sum_le_sum fun e hE => (card_le_card (show W.bipartiteBelow R e ⊆ e from
        fun y hy => (mem_filter.mp hy).2)).trans (he e hE)
    _ = _ := by simp [Nat.mul_comm]

open Classical in
/- **Few replacement vertices have many deficient contributions.** Fix $x\in Z\subseteq V$ and
a finite exposed edge family $F$. Write $W=V\setminus Z$, $G=F-Z$, $M=k\Phi(G)/|G|$, and $A$
for the complete candidate star at $x$ avoiding the other vertices of $Z$. Assume $G$ is typical
on all triples of $W$ with tolerance $0\le v\le1/2$. For $\rho>0$, $|A|>0$ and any natural $j$
with $3+v|W|\le\rho j$, at most $j$ vertices $y\in W$ have more than $\rho |A|$ candidate edges
of contribution below $M/2$. The reference value is zero for an empty edge family. Coincidence
of $y$ with a vertex of the candidate pair is included among the deficient contributions.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (73)–(75))][kahn2023shamir];
the estimate is an incidence count. -/
private lemma few_deficient_vertices {α : Type*} [DecidableEq α] (V Z : Finset α) (hz : Z ⊆ V)
    {x : α} (hx : x ∈ Z) (F : Finset (Finset α)) (k j : ℕ) {v ρ : ℝ} (hv : 0 ≤ v)
    (hv' : v ≤ 1 / 2) (hρ : 0 < ρ) (hA : 0 < (starPool (V.powersetCard 3) (Z.erase x) x).card)
    (hcut : 3 + v * (V \ Z).card ≤ ρ * j)
    (htyp : allTripleTypical (V \ Z) k (survivingEdges F Z) v) :
    let W := V \ Z
    let A := starPool (V.powersetCard 3) (Z.erase x) x
    let M := referenceWeight W (survivingEdges F Z) k
    (W.filter (fun y => ρ * A.card < ((A.filter (fun e =>
      starContribution V F (Z.erase x) x y e < M / 2)).card : ℝ))).card ≤ j := by
  classical
  let W := V \ Z
  let G := survivingEdges F Z
  let M := referenceWeight W G k
  let A := starPool (V.powersetCard 3) (Z.erase x) x
  let B := (W.powersetCard 3).filter (weightOutlier W G k v)
  let D := fun y => A.filter (fun e => starContribution V F (Z.erase x) x y e < M / 2)
  let Y := W.filter (fun y => ρ * A.card < ((D y).card : ℝ))
  have hM : 0 ≤ M := by unfold M referenceWeight; positivity
  have hpair (y : α) (hy : y ∈ W) : (D y).card ≤ (A.filter (y ∈ ·)).card +
      (B.filter (y ∈ ·)).card := by
    let D' := (B.filter (y ∈ ·)).image (fun U => insert x (U.erase y))
    have hsub : D y ⊆ (A.filter (y ∈ ·)) ∪ D' := by
      intro e hde
      obtain ⟨he, he'⟩ := mem_filter.mp hde
      by_cases hye : y ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨he, hye⟩)
      · obtain ⟨hxe, hep⟩ := star_pair V Z (x := x) he
        obtain ⟨hes, hec⟩ := mem_powersetCard.mp hep
        have hy' : y ∉ e.erase x := fun h => hye (mem_of_mem_erase h)
        let U := insert y (e.erase x)
        have hu : U ∈ W.powersetCard 3 := mem_powersetCard.mpr
          ⟨insert_subset hy hes, by simp only [U, card_insert_of_notMem hy', hec]⟩
        have hw : (matchWeight W G U : ℝ) < M / 2 := by
          simpa only [starContribution, ite_eq_right hye, insert_erase hx] using he'
        have hout : weightOutlier W G k v U := by
          change v * M < |(matchWeight W G U : ℝ) - M|
          apply lt_of_lt_of_le _ (neg_le_abs _)
          linarith only [hw, mul_le_mul_of_nonneg_right hv' hM]
        have hU : U ∈ B := mem_filter.mpr ⟨hu, hout⟩
        have hyU : y ∈ U := mem_insert_self ..
        have hBU : U ∈ B.filter (y ∈ ·) := mem_filter.mpr ⟨hU, hyU⟩
        have hback : insert x (U.erase y) = e := by
          simp only [U, erase_insert hy', insert_erase hxe]
        have him : e ∈ D' := mem_image.mpr ⟨U, hBU, hback⟩
        exact mem_union_right _ him
    exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have hdeg := (sum_le_sum hpair).trans_eq (sum_add_distrib ..)
  have h₁ := sum_incidence_le W A fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2.le
  have h₂ := sum_incidence_le W B fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2.le
  have hsum : (∑ y ∈ W, ((D y).card : ℝ)) ≤ 3 * A.card + 3 * B.card := by
    exact_mod_cast hdeg.trans (Nat.add_le_add h₁ h₂)
  have htri := Nat.choose_succ_right_eq W.card 2
  have hpoly : 3 * (W.powersetCard 3).card ≤ W.card * A.card := by
    rw [card_powersetCard, show A.card = W.card.choose 2 from star_pool_size V Z hz hx]
    simpa only [Nat.mul_comm] using htri.trans_le
      (Nat.mul_le_mul_left (W.card.choose 2) (Nat.sub_le W.card 2))
  have hpoly' : 3 * ((W.powersetCard 3).card : ℝ) ≤ W.card * A.card := by exact_mod_cast hpoly
  change (B.card : ℝ) ≤ v * (W.powersetCard 3).card at htyp
  have hlow := sum_le_sum (s := Y) (fun y hy => (mem_filter.mp hy).2.le :
    ∀ y ∈ Y, ρ * A.card ≤ ((D y).card : ℝ))
  have htotal := hlow.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ W)
    (fun y _ _ => Nat.cast_nonneg (α := ℝ) (D y).card))
  rw [sum_const, nsmul_eq_mul] at htotal
  have hpos : 0 < ρ * (A.card : ℝ) := mul_pos hρ (Nat.cast_pos.mpr hA)
  change Y.card ≤ j
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_right (a := ρ * (A.card : ℝ)) _ hpos
  nlinarith only [htotal, hsum, htyp, mul_le_mul_of_nonneg_left hpoly' hv,
    mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg (α := ℝ) A.card)]

end

/-! ## Deterministic lower bounds for a sampled star -/

section
open Finset

/- **Star degree after excluding two vertices.** Let $x\in Z$ for a triple $Z$, and suppose
all pair codegrees of an edge family $H$ are at most $rD$. The number of edges at $x$ avoiding
the other two vertices of $Z$ is at least $d_H(x)-2rD$. No edge size or positivity assumption
on $D$ is needed.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (72))][kahn2023shamir]. -/
private lemma star_degree_lower {α : Type*} [DecidableEq α] (H : Finset (Finset α)) (Z : Finset α)
    (hZ : Z.card = 3) {x : α} (hx : x ∈ Z) {r D : ℝ}
    (hpair : ∀ Q : Finset α, Q.card = 2 → (degreeOf H Q : ℝ) ≤ r * D) :
    (degreeOf H {x} : ℝ) ≤ (starPool H (Z.erase x) x).card + 2 * r * D := by
  classical
  let Y := Z.erase x
  let A := starPool H Y x
  let B := fun y : α => H.filter (fun e => ({x, y} : Finset α) ⊆ e)
  have hs : H.filter (fun e => ({x} : Finset α) ⊆ e) ⊆ A ∪ Y.biUnion B := by
    intro e he
    obtain ⟨hH, hxe⟩ := mem_filter.mp he
    have hx' := singleton_subset_iff.mp hxe
    by_cases hd : Disjoint e Y
    · exact mem_union_left _ (mem_filter.mpr ⟨hH, hx', hd⟩)
    · obtain ⟨y, hye, hy⟩ := not_disjoint_iff.mp hd
      have hxy : ({x, y} : Finset α) ⊆ e := insert_subset hx' (singleton_subset_iff.mpr hye)
      have hB : e ∈ B y := mem_filter.mpr ⟨hH, hxy⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨y, hy, hB⟩)
  have hc := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have he : (degreeOf H {x} : ℝ) ≤ A.card + ∑ y ∈ Y, ((B y).card : ℝ) := by exact_mod_cast hc
  have hh (y : α) (hy : y ∈ Y) : ((B y).card : ℝ) ≤ r * D :=
    hpair {x, y} (by simp [(ne_of_mem_erase hy).symm])
  have hu := sum_le_sum hh
  have hY : Y.card = 2 := by rw [show Y = _ from rfl, card_erase_of_mem hx, hZ]
  rw [sum_const, nsmul_eq_mul, hY] at hu
  push_cast at hu
  change _ ≤ (A.card : ℝ) + _
  linarith only [hu, he]

/- **The exposed complement determines the residual graph.** Remove from $H\subseteq K$ all
candidate edges at $x$ avoiding $Z\setminus\{x\}$, for $x\in Z$. The family of edges disjoint
from $Z$ is unchanged. The number of removed edges is the size of the corresponding star in $H$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (70)–(72))][kahn2023shamir]. -/
private lemma star_outside_residual {α : Type*} [DecidableEq α] (K H : Finset (Finset α))
    (hH : H ⊆ K)
    (Z : Finset α) {x : α} (hx : x ∈ Z) :
    let A := starPool K (Z.erase x) x
    survivingEdges (H \ A) Z = survivingEdges H Z ∧
      H.card - (H \ A).card = (starPool H (Z.erase x) x).card := by
  let A := starPool K (Z.erase x) x
  constructor
  · ext e
    simp only [survivingEdges, mem_filter, mem_sdiff]
    exact ⟨fun z => ⟨z.1.1, z.2⟩, fun z => ⟨⟨z.1, fun he => disjoint_left.mp z.2
      (mem_filter.mp he).2.1 hx⟩, z.2⟩⟩
  · have he : H ∩ A = starPool H (Z.erase x) x := by
      ext e
      simp only [A, starPool, mem_inter, mem_filter]
      exact ⟨fun z => ⟨z.1, z.2.2⟩, fun z => ⟨z.1, hH z.1, z.2⟩⟩
    have hc := card_sdiff_add_card_inter H A
    rw [he] at hc
    change H.card - (H \ A).card = _
    omega

end

/-! ## Uniform star estimates before revealing the outside graph -/

section
open Finset Real

open Classical in
/-- **Deficient one-vertex replacements.** Given $x\in Z\subseteq V$, these are the vertices
$y\in V\setminus Z$ for which replacing $x$ by $y$ lowers the matching weight below $f$ times
its original value. The definition is a finite set and also makes sense for arbitrary $f,x,Z$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 6, (60)–(61))][kahn2023shamir]. -/
@[expose] noncomputable def failedReplacements {α : Type*} [DecidableEq α] (V : Finset α)
    (H : Finset (Finset α)) (Z : Finset α) (x : α) (f : ℝ) :=
  (V \ Z).filter (fun y => (matchWeight V H (insert y (Z.erase x)) : ℝ) < f * matchWeight V H Z)

private lemma replacement_scale {n k m g : ℕ} (hn : 2 ≤ n) (hg : 0 < g)
    (hgm : g ≤ m) {w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hk : c * (m / (n : ℝ)) / 2 ≤ k) :
    c / 16 * w ≤ (1 - 1 / 2 : ℝ) * k * ((w * (n - 1 : ℕ) / g) / 2) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hg₀ : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hk
  rw [← mul_div_assoc, div_le_iff₀ hn₀] at hmul
  have hlarge : (n : ℝ) ≤ 2 * (n - 1 : ℕ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
  have he : c * (g : ℝ) ≤ 4 * k * (n - 1 : ℕ) := by
    nlinarith only [hmul, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hgm) hc,
      mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α := ℝ) k)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he hw]

open Classical in
/- **Finite replacement tail on a fixed star.** On $3n$ vertices with $n\ge2$, fix a triple $Z$
and $x\in Z$. Write $D=m/n$, $W=V\setminus Z$, and $G=H-Z$. Let $c,\rho,\theta>0$ and
$0\le v\le1/2$ satisfy $3+v|W|\le\rho n$ and $\rho(e^\theta-1)\le\theta/4$. In a uniform
$m$-edge triple system, $m>0$, the probability of the following joint event is at most
$|W|\exp[-(cD/2)\theta/4]$: the star of $x$ avoiding the other deleted vertices has at least
$cD/2$ sampled edges, $G$ is nonempty with positive matching count and satisfies all-triple
typicality at tolerance $v$, yet more than $n$ vertices give replacement weight below
$c\Phi(G)/16$. The fraction for an infeasible layer is zero.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 7, (70)–(75))][kahn2023shamir];
the constants suffice for three successive replacements. -/
private lemma star_replacement_tail {α : Type*} [DecidableEq α] (V Z : Finset α) {x : α}
    (hx : x ∈ Z)
    (hZ : Z ∈ V.powersetCard 3) {n m : ℕ} (hn : 2 ≤ n) (hV : V.card = 3 * n)
    {c ρ θ v : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hθ : 0 < θ) (hv : 0 ≤ v) (hv' : v ≤ 1 / 2)
    (hcut : 3 + v * (V \ Z).card ≤ ρ * n) (htilt : ρ * (exp θ - 1) ≤ θ / 4) :
    let W := V \ Z
    let K := V.powersetCard 3
    let L := K.powersetCard m
    let E := fun H => let G := survivingEdges H Z
      c * (m / (n : ℝ)) / 2 ≤ (starPool H (Z.erase x) x).card ∧ G.Nonempty ∧
      0 < matchWeight V H Z ∧ allTripleTypical W (n - 1) G v ∧
      n < (failedReplacements V H Z x (c / 16)).card
    ((L.filter E).card : ℝ) / L.card ≤ W.card * exp (-(c * (m / (n : ℝ)) / 2) * θ / 4) := by
  classical
  let W := V \ Z
  let K := V.powersetCard 3
  let L := K.powersetCard m
  let Y := Z.erase x
  let A := starPool K Y x
  let E := fun H : Finset (Finset α) => let G := survivingEdges H Z
    c * (m / (n : ℝ)) / 2 ≤ (starPool H Y x).card ∧ G.Nonempty ∧
      0 < matchWeight V H Z ∧ allTripleTypical W (n - 1) G v ∧
      n < (failedReplacements V H Z x (c / 16)).card
  let q := exp (-(c * (m / (n : ℝ)) / 2) * θ / 4)
  have hZV := (mem_powersetCard.mp hZ).1
  have hxV := hZV hx
  have hW : W.card = 3 * n - 3 := by rw [show W = _ from rfl, card_sdiff_of_subset hZV,
    (mem_powersetCard.mp hZ).2, hV]
  have hA : 0 < A.card := by
    rw [show A.card = W.card.choose 2 from star_pool_size V Z hZV hx]
    exact Nat.choose_pos (by omega)
  change ((L.filter E).card : ℝ) / L.card ≤ W.card * q
  rcases L.eq_empty_or_nonempty with hnil | hpos
  · rw [hnil, filter_empty, card_empty, Nat.cast_zero, div_zero]; positivity
  apply (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr hpos))).mpr
  apply combine_fiber_bounds L (fun H => H \ A) E
  intro F _
  let B := L.filter (fun H => H \ A = F ∧ E H)
  let S := L.filter (fun H => H \ A = F)
  change (B.card : ℝ) ≤ W.card * q * S.card
  rcases B.eq_empty_or_nonempty with hnil | ⟨H₀, h₀⟩
  · rw [hnil, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hHL, he₀, hreg, hG₀, hw₀, htyp, _⟩ := mem_filter.mp h₀
  obtain ⟨hHK, hHm⟩ := mem_powersetCard.mp hHL
  have hF : F ⊆ K \ A := he₀ ▸ sdiff_subset_sdiff hHK Subset.rfl
  have hFm : F.card ≤ m := he₀ ▸ (card_le_card sdiff_subset).trans_eq hHm
  have hident := star_outside_residual K H₀ hHK Z hx
  change survivingEdges (H₀ \ A) Z = survivingEdges H₀ Z ∧
    H₀.card - (H₀ \ A).card = (starPool H₀ Y x).card at hident
  rw [he₀] at hident
  let k := m - F.card
  let G := survivingEdges F Z
  let w := (matchWeight V F Z : ℝ)
  let M := referenceWeight W G (n - 1)
  have hg : G.Nonempty := by change (survivingEdges F Z).Nonempty; rwa [hident.1]
  have hweight : matchWeight V F Z = matchWeight V H₀ Z := by simp only [matchWeight, hident.1]
  have hw : 0 < w := Nat.cast_pos.mpr (hweight ▸ hw₀)
  have hdeg : c * (m / (n : ℝ)) / 2 ≤ k := by
    have he := hident.2
    rw [hHm] at he
    dsimp only [k]
    rwa [he]
  have hcap : k ≤ A.card := by
    have he := card_sdiff_add_card_inter H₀ A
    have hi := card_le_card (inter_subset_right (s₁ := H₀) (s₂ := A))
    rw [he₀, hHm] at he
    dsimp only [k]; omega
  have hscale : c / 16 * w ≤ (1 - 1 / 2 : ℝ) * k * (M / 2) := by
    exact replacement_scale hn (card_pos.mpr hg) ((card_filter_le ..).trans hFm) hw.le hc.le hdeg
  have hM : 0 < M / 2 := by
    change 0 < (w * (n - 1 : ℕ) / G.card) / 2
    have hp := mul_pos hw (Nat.cast_pos.mpr (by omega : 0 < n - 1))
    exact div_pos (div_pos hp (Nat.cast_pos.mpr (card_pos.mpr hg))) (by norm_num)
  let deficient := fun y : α => ρ * A.card <
    ((A.filter (fun e => starContribution V F Y x y e < M / 2)).card : ℝ)
  let Gd := W.filter (fun y => ¬deficient y)
  have hnum := few_deficient_vertices V Z hZV hx F (n - 1) n hv hv' hρ hA hcut (hident.1 ▸ htyp)
  let By := fun y : α => L.filter (fun H => H \ A = F ∧
    (matchWeight V H (insert y Y) : ℝ) < (1 - 1 / 2 : ℝ) * k * (M / 2))
  have cover : B ⊆ Gd.biUnion By := by
    intro H hH
    obtain ⟨hL, hid, _, _, _, _, hfail⟩ := mem_filter.mp hH
    have hsur := (star_outside_residual K H (mem_powersetCard.mp hL).1 Z hx).1
    change survivingEdges (H \ A) Z = survivingEdges H Z at hsur
    rw [hid] at hsur
    have hew : w = (matchWeight V H Z : ℝ) := by simp only [w, matchWeight, hsur]
    have hnsub : ¬failedReplacements V H Z x (c / 16) ⊆ W.filter deficient := fun hs =>
      (not_lt_of_ge ((card_le_card hs).trans hnum)) hfail
    obtain ⟨y, hy, hny⟩ := not_subset.mp hnsub
    obtain ⟨hyW, hlow⟩ := mem_filter.mp hy
    have hgood : ¬deficient y := fun h => hny (mem_filter.mpr ⟨hyW, h⟩)
    exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨hyW, hgood⟩, mem_filter.mpr ⟨hL, hid,
      hlow.trans_le (hew ▸ hscale)⟩⟩
  have hSp : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨H₀, mem_filter.mpr ⟨hHL, he₀⟩⟩)
  have bound (y : α) (hy : y ∈ Gd) : ((By y).card : ℝ) ≤ q * S.card := by
    obtain ⟨hyW, hgood⟩ := mem_filter.mp hy
    have hxy : x ≠ y := fun he => (mem_sdiff.mp hyW).2 (he ▸ hx)
    have h := conditional_swap_tail V K F (fun e he => (mem_powersetCard.mp he).1) Y hxV hxy
      (notMem_erase x Z) hF hFm hcap hA (η := 1 / 2) hM hθ.le (le_of_not_gt hgood)
    apply (div_le_iff₀ hSp).mp
    apply h.trans
    apply exp_le_exp.mpr
    change (k : ℝ) * (ρ * (exp θ - 1) - θ * (1 / 2)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left htilt (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hdeg hθ.le]
  have hcnt : (B.card : ℝ) ≤ ∑ y ∈ Gd, ((By y).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  apply (hcnt.trans (sum_le_sum bound)).trans
  rw [sum_const, nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)

end

/-! ## Replacement bounds for every heavy triple and pivot -/

section
open Finset Real Filter Topology

private lemma nonempty_edges {α : Type*} [DecidableEq α] {W : Finset α} {G : Finset (Finset α)}
    (hW : W.Nonempty) (hp : (matchings W G).Nonempty) : G.Nonempty := by
  obtain ⟨M, hM⟩ := hp
  obtain ⟨x, hx⟩ := hW
  obtain ⟨hs, _, hc⟩ := mem_matchings.mp hM
  obtain ⟨e, he, _⟩ := mem_biUnion.mp (hc ▸ hx : x ∈ M.biUnion id)
  exact ⟨e, hs he⟩

open Classical in
/-- **A fixed pivot of a heavy triple.** Fix positive lower degree factor $c$, density $d$ and
exponent $b$, nonnegative maximum-degree factor $C$, and profile errors $a_n,r_n\to0$ with
$r_n\ge0$. On $3n$ vertices with $m\ge dn\log n$ in any feasible uniform layer, fix a triple
$Z$ and $x\in Z$. The probability is at most $n^{-b}$, for all sufficiently large $n$, that the
system meets the profile, $d_H(x)\ge c m/n$, the weight of $Z$ is above the reference weight,
and more than $n$ vertices outside $Z$ produce replacement weights below $c\Phi(H-Z)/16$.
The bound is uniform in the choice of layer, labels, triple and pivot.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Sections 6–7, (64)–(65),
(70)–(75))][kahn2023shamir]; the fixed-factor consequence is derived here. -/
lemma pivot_failure_tail {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ r n) {c C d b : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d * n * log n ≤ m → m ≤ (3 * n).choose 3 →
      let V := (univ : Finset (Vertex n))
      let K := V.powersetCard 3
      ∀ Z ∈ K, ∀ x ∈ Z, let L := K.powersetCard m
        ((L.filter (fun H => weightProfile V n H (a n) (r n) C ∧
          c * (m / (n : ℝ)) ≤ degreeOf H {x} ∧ referenceWeight V H n < (matchWeight V H Z : ℝ) ∧
          n < (failedReplacements V H Z x (c / 16)).card)).card : ℝ) / L.card ≤ (n : ℝ) ^ (-b) := by
  classical
  let θ := 8 * (b + 3) / (c * d)
  let ρ := θ / (4 * exp θ)
  let v := min (1 / 4 : ℝ) (ρ / 6)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hv : 0 < v := lt_min (by norm_num) (by positivity)
  have hv' : v ≤ 1 / 2 := (min_le_left ..).trans (by norm_num)
  have hvρ : v ≤ ρ / 6 := min_le_right ..
  have htilt : ρ * (exp θ - 1) ≤ θ / 4 := by
    have h := mul_le_mul_of_nonneg_left (sub_le_self (exp θ) zero_le_one) hρ.le
    apply h.trans_eq
    dsimp only [ρ]; field_simp
  have hθid : θ * c * d = 8 * (b + 3) := by dsimp only [θ]; field_simp
  have hres := residual_typical_tail.{0} ha hr hr₀ hC hd hv (hv'.trans (by norm_num))
    (by linarith : 0 < b + 3)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop 5, hn.eventually_ge_atTop (6 / ρ),
    hr.eventually_le_const (by positivity : 0 < c / 4), hres] with n hn' hbig hrc hres
  intro m hm hcap
  dsimp only
  intro Z hZ x hx
  let V := (univ : Finset (Vertex n))
  let W := V \ Z
  let K := V.powersetCard 3
  let L := K.powersetCard m
  let D := m / (n : ℝ)
  let R := fun H => weightProfile V n H (a n) (r n) C
  let E := fun H => R H ∧ c * D ≤ degreeOf H {x} ∧ referenceWeight V H n < (matchWeight V H Z : ℝ) ∧
    n < (failedReplacements V H Z x (c / 16)).card
  let F := fun H => allTripleTypical W (n - 1) (survivingEdges H Z) v
  let Br := L.filter (fun H => R H ∧ referenceWeight V H n ≤ (matchWeight V H Z : ℝ) ∧ ¬F H)
  let Bs := L.filter (fun H => c * D / 2 ≤ (starPool H (Z.erase x) x).card ∧
    (survivingEdges H Z).Nonempty ∧ 0 < matchWeight V H Z ∧ F H ∧
    n < (failedReplacements V H Z x (c / 16)).card)
  have hV : V.card = 3 * n := by simp [V]
  have hW : W.card = 3 * n - 3 := by
    rw [show W = _ from rfl, card_sdiff_of_subset (mem_powersetCard.mp hZ).1,
      (mem_powersetCard.mp hZ).2, hV]
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hWne : W.Nonempty := card_pos.mp (by omega)
  have hDl : d * log n ≤ D := (le_div_iff₀ hn₀).mpr (by linarith only [hm])
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hcut : 3 + v * W.card ≤ ρ * n := by
    have hsize : (W.card : ℝ) ≤ 3 * n := by exact_mod_cast (hW.trans_le (Nat.sub_le ..))
    nlinarith only [mul_le_mul_of_nonneg_left hsize hv.le,
      mul_le_mul_of_nonneg_right hvρ (Nat.cast_nonneg (α := ℝ) n), (div_le_iff₀ hρ).mp hbig]
  have hsplit : L.filter E ⊆ Br ∪ Bs := by
    intro H hH
    obtain ⟨hHL, hprof, hd₀, hw, hf⟩ := mem_filter.mp hH
    by_cases htyp : F H
    swap
    · exact mem_union_left _ (mem_filter.mpr ⟨hHL, hprof, hw.le, htyp⟩)
    have hsize := (mem_powersetCard.mp hHL).2
    have hnon : 0 < matchWeight V H Z := Nat.cast_pos.mp ((show 0 ≤ referenceWeight V H n by
      dsimp only [referenceWeight]; positivity).trans_lt hw)
    have hp := nonempty_edges hWne (card_pos.mp hnon)
    have hpair (Q : Edge n) (hq : Q.card = 2) : (degreeOf H Q : ℝ) ≤ r n * D := by
      have hh := hprof.2.2.2.2.2 Q hq
      simpa only [hsize] using hh
    have hs := star_degree_lower H Z (mem_powersetCard.mp hZ).2 hx hpair
    have hk : c * D / 2 ≤ (starPool H (Z.erase x) x).card := by
      linarith only [hs, hd₀, mul_le_mul_of_nonneg_right hrc hD₀]
    exact mem_union_right _ (mem_filter.mpr ⟨hHL, hk, hp, hnon, htyp, hf⟩)
  have hcnt := (card_le_card hsplit).trans (card_union_le ..)
  have hnum : ((L.filter E).card : ℝ) ≤ Br.card + Bs.card := by exact_mod_cast hcnt
  have hpr := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (α := ℝ) L.card)
  rw [add_div] at hpr
  have h₁ : (Br.card : ℝ) / L.card ≤ (n : ℝ) ^ (-(b + 3)) := hres (Vertex n) V hV m hm hcap Z hZ
  have h₂ := star_replacement_tail (m := m) V Z hx hZ (by omega : 2 ≤ n) hV hc hρ hθ hv.le hv'
    hcut htilt
  have he : exp (-(c * D / 2) * θ / 4) ≤ (n : ℝ) ^ (-(b + 3)) := by
    rw [rpow_def_of_pos hn₀]
    apply exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left hDl (mul_pos hθ hc).le
    linarith only [hh, congrArg (· * log (n : ℝ)) hθid]
  have hW' : (W.card : ℝ) ≤ 3 * n := by exact_mod_cast (hW.trans_le (Nat.sub_le ..))
  change (Bs.card : ℝ) / L.card ≤ W.card * exp (-(c * D / 2) * θ / 4) at h₂
  apply hpr.trans
  apply (add_le_add h₁ (h₂.trans (mul_le_mul hW' he (exp_pos _).le (by positivity)))).trans
  have hsum : 1 + 3 * (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hh : 1 + 3 * n ≤ n ^ 3 := by
      nlinarith only [hn', Nat.mul_le_mul_left (n ^ 2) hn', Nat.mul_le_mul_left n hn']
    exact_mod_cast hh
  calc
    _ = (1 + 3 * (n : ℝ)) * n ^ (-(b + 3)) := by ring
    _ ≤ (n : ℝ) ^ 3 * n ^ (-(b + 3)) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by rw [← rpow_natCast (n : ℝ) 3, ← rpow_add hn₀]; congr 1; push_cast; ring

end

end MathlibExt.Combinatorics.Shamir
