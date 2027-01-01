/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Combinatorics.Shamir.StarReplacement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # High-probability bounded edge losses -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Counting ordered paths of three vertex replacements -/

section
open Finset

-- A bad unordered triple can account for at most 27 ordered choices, even without using
-- distinctness. This coarse constant suffices for a vanishing exceptional fraction.
private lemma triple_path_escapes {V : Type*} [Finite V] [DecidableEq V] (s : Finset V)
    (t : V → Finset V) (u : V → V → Finset V) (a : ℕ) (hs : a ≤ s.card)
    (ht : ∀ x ∈ s, a ≤ (t x).card) (hu : ∀ x ∈ s, ∀ y ∈ t x, a ≤ (u x y).card)
    (bad : Finset (Finset V)) (h3 : ∀ B ∈ bad, B.card = 3) (hbad : 27 * bad.card < a ^ 3) :
    ∃ x ∈ s, ∃ y ∈ t x, ∃ z ∈ u x y, {z, y, x} ∉ bad := by
  classical
  let instFin : Fintype V := Fintype.ofFinite V
  let P := (univ : Finset (V × V × V)).filter (fun v =>
    v.1 ∈ s ∧ v.2.1 ∈ t v.1 ∧ v.2.2 ∈ u v.1 v.2.1)
  have hcnt : P.card = ∑ x ∈ s, ∑ y ∈ t x, (u x y).card := by
    rw [show P = _ from rfl, card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_const_zero, ← card_filter]
    simp
  have hlower : a ^ 3 ≤ P.card := by
    rw [hcnt]
    calc
      _ = a * (a * a) := by ring
      _ ≤ s.card * (a * a) := Nat.mul_le_mul_right _ hs
      _ = ∑ _x ∈ s, a * a := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        calc
          _ ≤ (t x).card * a := Nat.mul_le_mul_right a (ht x hx)
          _ = ∑ _y ∈ t x, a := by simp
          _ ≤ _ := sum_le_sum fun y hy => hu x hx y hy
  by_contra! h
  let cubes := bad.biUnion fun B => B ×ˢ (B ×ˢ B)
  have hsub : P ⊆ cubes := by
    rintro ⟨x, y, z⟩ hP
    obtain ⟨hx, hy, hz⟩ := (mem_filter.mp hP).2
    refine mem_biUnion.mpr ⟨{z, y, x}, h x hx y hy z hz, ?_⟩
    simp
  have hupper : cubes.card ≤ 27 * bad.card := calc
    _ ≤ ∑ B ∈ bad, (B ×ˢ (B ×ˢ B)).card := card_biUnion_le
    _ = ∑ _B ∈ bad, 27 := sum_congr rfl fun B hB => by simp [card_product, h3 B hB]
    _ = 27 * bad.card := by simp [Nat.mul_comm]
  exact hbad.not_ge (hlower.trans ((card_le_card hsub).trans hupper))

end

/-! ## Propagation of a heavy triple by vertex replacements -/

section
open Finset

-- Three replacements compare a maximal weight with a typical weight. The one-step factor can be
-- taken uniformly from a lower bound on the minimum degree divided by the average degree.
open Classical in
private lemma three_replacements {V : Type*} [Fintype V] [DecidableEq V] (w : Finset V → ℝ)
    (hw : ∀ Z, 0 ≤ w Z) {factor τ K : ℝ} (hl : 0 < factor) (hl' : factor ≤ 1) (b a : ℕ)
    (hN : a + b + 5 ≤ Fintype.card V)
    (hC : ∀ Z : Finset V, Z.card = 3 → τ < w Z → ∀ x ∈ Z,
      (univ.filter (fun y : V => y ∉ Z ∧ w (insert y (Z.erase x)) < factor * w Z)).card ≤ b)
    (hF : 27 * (((univ : Finset V).powersetCard 3).filter (fun Z => K < w Z)).card < a ^ 3)
    (Z₀ : Finset V) (hZ : Z₀.card = 3) : w Z₀ ≤ max (τ / factor ^ 2) (K / factor ^ 3) := by
  classical
  by_cases heavy : τ < factor ^ 2 * w Z₀
  swap
  · apply le_trans _ (le_max_left ..)
    rw [le_div_iff₀ (sq_pos_of_pos hl)]
    linarith
  obtain ⟨x, y, z, hxy, hxz, hyz, he₀⟩ := card_eq_three.mp hZ
  let fail := fun (Z : Finset V) x => univ.filter (fun y : V =>
    y ∉ Z ∧ w (insert y (Z.erase x)) < factor * w Z)
  let choices := fun (E Z : Finset V) x => univ \ (E ∪ fail Z x)
  have size (E Z : Finset V) (x : V) (hE : E.card ≤ 5) (hf : (fail Z x).card ≤ b) :
      a ≤ (choices E Z x).card := by
    rw [show choices E Z x = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    have hU := card_union_le (s := E) (t := fail Z x)
    omega
  have step (E Z : Finset V) (x u : V) (hZE : Z ⊆ E) (hu : u ∈ choices E Z x) :
      u ∉ E ∧ factor * w Z ≤ w (insert u (Z.erase x)) := by
    have hnot := (mem_sdiff.mp hu).2
    have he : u ∉ E := fun h => hnot (mem_union_left _ h)
    exact ⟨he, le_of_not_gt fun h => hnot (mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, fun hh => he (hZE hh), h⟩))⟩
  let Z₁ := fun u => ({u, y, z} : Finset V)
  let Z₂ := fun u v => ({v, u, z} : Finset V)
  let s := choices Z₀ Z₀ x
  let t := fun u => choices (insert u Z₀) (Z₁ u) y
  let r := fun u v => choices (insert v (insert u Z₀)) (Z₂ u v) z
  have hfactor₁ : factor * w Z₀ ≤ w Z₀ := by simpa using mul_le_mul_of_nonneg_right hl' (hw Z₀)
  have hfactor₂ : factor ^ 2 * w Z₀ ≤ factor * w Z₀ := by
    nlinarith [mul_le_mul_of_nonneg_left hfactor₁ hl.le]
  have hs : a ≤ s.card := size _ _ _ (by omega)
    (hC _ hZ (heavy.trans_le (hfactor₂.trans hfactor₁)) x (by simp [he₀]))
  have hstep₁ u (hu : u ∈ s) : u ∉ Z₀ ∧ factor * w Z₀ ≤ w (Z₁ u) := by
    have h := step Z₀ Z₀ x u Subset.rfl hu
    simpa [Z₁, he₀, hxy, hxz] using h
  have ht u (hu : u ∈ s) : a ≤ (t u).card := by
    have h := hstep₁ u hu
    have hcard : (Z₁ u).card = 3 := card_eq_three.mpr ⟨u, y, z, fun he => h.1 (by simp [he₀, he]),
      fun he => h.1 (by simp [he₀, he]), hyz, rfl⟩
    apply size _ _ _ (by have hI := card_insert_le u Z₀; omega)
    exact hC _ hcard (heavy.trans_le (hfactor₂.trans h.2)) y (by simp [Z₁])
  have hstep₂ u (hu : u ∈ s) v (hv : v ∈ t u) :
      v ∉ insert u Z₀ ∧ factor * w (Z₁ u) ≤ w (Z₂ u v) := by
    have hny : u ≠ y := fun he => (hstep₁ u hu).1 (by simp [he₀, he])
    have hsub : Z₁ u ⊆ insert u Z₀ := by simp [Z₁, he₀, insert_subset_iff]
    have h := step _ _ _ _ hsub hv
    simpa [Z₁, Z₂, erase_insert_of_ne hny, hyz] using h
  have hr u (hu : u ∈ s) v (hv : v ∈ t u) : a ≤ (r u v).card := by
    have h := hstep₂ u hu v hv
    have huz : u ≠ z := fun he => (hstep₁ u hu).1 (by simp [he₀, he])
    have hcard : (Z₂ u v).card = 3 := card_eq_three.mpr ⟨v, u, z,
      fun he => h.1 (by simp [he]), fun he => h.1 (by simp [he₀, he]), huz, rfl⟩
    have hsz := card_insert_le v (insert u Z₀)
    have hsz' := card_insert_le u Z₀
    apply size _ _ _ (by omega)
    apply hC _ hcard _ z (by simp [Z₂])
    nlinarith [mul_le_mul_of_nonneg_left (hstep₁ u hu).2 hl.le, h.2]
  let bad := ((univ : Finset V).powersetCard 3).filter (fun Z => K < w Z)
  obtain ⟨u, hu, v, hv, q, hq, hout⟩ := triple_path_escapes s t r a hs ht hr bad
    (fun B hB => (mem_powersetCard.mp (mem_filter.mp hB).1).2) hF
  have h₂ := hstep₂ u hu v hv
  have huz : u ≠ z := fun he => (hstep₁ u hu).1 (by simp [he₀, he])
  have hvz : v ≠ z := fun he => h₂.1 (by simp [he₀, he])
  have hvu : v ≠ u := fun he => h₂.1 (by simp [he])
  have hsub : Z₂ u v ⊆ insert v (insert u Z₀) := by simp [Z₂, he₀, insert_subset_iff]
  have h₃ := step _ _ _ _ hsub hq
  have hw₃ : factor * w (Z₂ u v) ≤ w {q, v, u} := by
    simpa [Z₂, erase_insert_of_ne hvz, erase_insert_of_ne huz] using h₃.2
  have hKU : w {q, v, u} ≤ K := by
    apply le_of_not_gt fun h => hout (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, h⟩)
    exact card_eq_three.mpr ⟨q, v, u, fun he => h₃.1 (by simp [he]),
      fun he => h₃.1 (by simp [he]), hvu, rfl⟩
  apply le_trans _ (le_max_right ..)
  rw [le_div_iff₀ (pow_pos hl 3)]
  nlinarith only [hKU, hw₃, mul_le_mul_of_nonneg_left h₂.2 hl.le,
    mul_le_mul_of_nonneg_left (hstep₁ u hu).2 (sq_nonneg factor)]

end

/-! ## From typical triples and replacement weights to bounded edge loss -/

section
open Finset Real Filter Topology

private lemma balance_from_pivots {n : ℕ} (hn : 5 ≤ n) (H : Finset (Edge n))
    (hH : H ⊆ (univ : Finset (Vertex n)).powersetCard 3) (hΦ : (matchings univ H).Nonempty)
    {c : ℝ} (hc : 0 < c)
    (htyp : allTripleTypical univ n H (1 / 1000))
    (hswap : ∀ Z ∈ (univ : Finset (Vertex n)).powersetCard 3,
      referenceWeight univ H n < (matchWeight univ H Z : ℝ) → ∀ x ∈ Z,
      (failedReplacements univ H Z x (c / 16)).card ≤ n) :
    let f := min 1 (c / 16)
    boundedLoss univ n (max (1 / f ^ 2) (2 / f ^ 3)) H := by
  classical
  let V := (univ : Finset (Vertex n))
  let K := V.powersetCard 3
  let M := referenceWeight V H n
  let w := fun Z : Edge n => (matchWeight V H Z : ℝ)
  let f := min 1 (c / 16)
  have hf : 0 < f := lt_min zero_lt_one (by positivity)
  have hM : 0 ≤ M := by dsimp only [M, referenceWeight]; positivity
  have h₃ : 27 * (K.filter (fun Z => 2 * M < w Z)).card < n ^ 3 := by
    have hsub : K.filter (fun Z => 2 * M < w Z) ⊆ K.filter (weightOutlier V H n (1 / 1000)) := by
      intro Z hz
      obtain ⟨hK, hlarge⟩ := mem_filter.mp hz
      apply mem_filter.mpr ⟨hK, ?_⟩
      change 1 / 1000 * M < |w Z - M|
      apply lt_of_lt_of_le _ (le_abs_self _)
      linarith only [hlarge, hM]
    change ((K.filter (weightOutlier V H n (1 / 1000))).card : ℝ) ≤ 1 / 1000 * K.card at htyp
    have hbad := (Nat.cast_le.mpr (card_le_card hsub)).trans htyp
    have hK : (K.card : ℝ) ≤ 27 * (n : ℝ) ^ 3 := by
      have he : K.card = (3 * n).choose 3 := by simp [K, V]
      have hnat := he.trans_le (Nat.choose_le_pow (3 * n) 3)
      exact_mod_cast (by simpa only [mul_pow, show 3 ^ 3 = 27 by decide] using hnat :
        K.card ≤ 27 * n ^ 3)
    have hpos : 0 < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) _
    have hreal : 27 * ((K.filter (fun Z => 2 * M < w Z)).card : ℝ) < n ^ 3 := by
      linarith only [hbad, hK, hpos]
    exact_mod_cast hreal
  have hrep (Z : Edge n) (hZ : Z.card = 3) (hw : M < w Z) (x : Vertex n) (hx : x ∈ Z) :
      (univ.filter (fun y : Vertex n => y ∉ Z ∧ w (insert y (Z.erase x)) < f * w Z)).card ≤ n := by
    apply le_trans _ (hswap Z (mem_powersetCard.mpr ⟨subset_univ _, hZ⟩) hw x hx)
    apply card_le_card
    intro y hy
    obtain ⟨_, hny, he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hny⟩,
      he.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))⟩
  refine ⟨hΦ, ?_⟩
  intro e he
  have h := three_replacements w (fun Z => Nat.cast_nonneg _) hf (min_le_left ..) n n
    (by simp only [Fintype.card_fin]; omega) hrep h₃ e (mem_powersetCard.mp (hH he)).2
  have hs : max (M / f ^ 2) (2 * M / f ^ 3) = M * max (1 / f ^ 2) (2 / f ^ 3) := by
    rw [mul_max_of_nonneg _ _ hM]
    congr 1 <;> ring
  have hp : (0 : ℝ) < (matchings V H).card := Nat.cast_pos.mpr (card_pos.mpr hΦ)
  change w e / ((matchings V H).card : ℝ) ≤ _
  rw [div_le_iff₀ hp]
  apply (h.trans_eq hs).trans_eq
  dsimp only [M, referenceWeight, V, f]
  ring

open Classical in
/-- **Uniform fixed-layer bound on matching-weight imbalance.** Fix $c,d,b>0$ and $C\ge0$. Let
$a_n\to0$ be the allowed profile loss per matching edge and let $r_n\ge0$ tend to zero. Put
$f=\min(1,c/16)$ and $J=\max(f^{-2},2f^{-3})$. Uniformly over feasible $m\ge dn\log n$,
for all sufficiently large $n$ the probability of the following joint event is at most $n^{-b}$:
the graph meets the profile and every degree is at least $cm/n$, but either it has no perfect
matching or some edge carries more than $Jn/m$ of all its perfect matchings. Here the profile
itself requires a positive matching count; the formulation uses the same balance event as the
stopped deletion process. The constant $J$ does not depend on the allowed count loss.

Source: [J. Kahn, *Asymptotics for Shamir's problem*
(Sections 5–7, (58), (63)–(69))][kahn2023shamir];
the fixed constant is derived here. -/
lemma weight_balance_tail {a r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hr₀ : ∀ n, 0 ≤ r n) {c C d b : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d) (hb : 0 < b) :
    let f := min 1 (c / 16)
    let J := max (1 / f ^ 2) (2 / f ^ 3)
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, d * n * log n ≤ m → m ≤ (3 * n).choose 3 →
      let V := (univ : Finset (Vertex n))
      let L := (V.powersetCard 3).powersetCard m
      ((L.filter (fun H => weightProfile V n H (a n) (r n) C ∧
        (∀ x : Vertex n, c * (m / (n : ℝ)) ≤ degreeOf H {x}) ∧ ¬boundedLoss V n J H)).card : ℝ) /
          L.card ≤ (n : ℝ) ^ (-b) := by
  classical
  let f := min 1 (c / 16)
  let J := max (1 / f ^ 2) (2 / f ^ 3)
  have hpiv := pivot_failure_tail ha hr hr₀ hc hC hd (by linarith : 0 < b + 5)
  have hall := all_triple_layer_tail.{0} ha hr hr₀ hC hd
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) (by linarith : 0 < b + 5)
  filter_upwards [hpiv, hall, eventually_ge_atTop 100] with n hpiv hall hn
  intro m hm hmK
  let V := (univ : Finset (Vertex n))
  let K := V.powersetCard 3
  let L := K.powersetCard m
  let R := fun H => weightProfile V n H (a n) (r n) C
  let M := fun H => referenceWeight V H n
  let E := L.filter (fun H => R H ∧ (∀ x : Vertex n, c * (m / (n : ℝ)) ≤ degreeOf H {x}) ∧
    ¬boundedLoss V n J H)
  let B₀ := L.filter (fun H => R H ∧ ¬allTripleTypical V n H (1 / 1000))
  let I := (K ×ˢ V).filter (fun z => z.2 ∈ z.1)
  let B := fun z : Edge n × Vertex n => L.filter (fun H => R H ∧
    c * (m / (n : ℝ)) ≤ degreeOf H {z.2} ∧ M H < (matchWeight V H z.1 : ℝ) ∧
    n < (failedReplacements V H z.1 z.2 (c / 16)).card)
  have hcover : E ⊆ B₀ ∪ I.biUnion B := by
    intro H he
    obtain ⟨hL, hR, hmin, hnB⟩ := mem_filter.mp he
    by_cases hF : allTripleTypical V n H (1 / 1000)
    swap
    · exact mem_union_left _ (mem_filter.mpr ⟨hL, hR, hF⟩)
    apply mem_union_right
    by_contra hnU
    apply hnB
    apply balance_from_pivots (by omega) H (mem_powersetCard.mp hL).1 hR.2.2.1 hc hF
    intro Z hZ hw x hx
    by_contra! hnum
    have hi : (Z, x) ∈ I := mem_filter.mpr ⟨mem_product.mpr ⟨hZ, mem_univ _⟩, hx⟩
    exact hnU (mem_biUnion.mpr ⟨(Z, x), hi, mem_filter.mpr ⟨hL, hR, hmin x, hw, hnum⟩⟩)
  have hcnt := (card_le_card hcover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have hreal : (E.card : ℝ) ≤ B₀.card + ∑ z ∈ I, ((B z).card : ℝ) := by exact_mod_cast hcnt
  have hprob := div_le_div_of_nonneg_right hreal (Nat.cast_nonneg (α := ℝ) L.card)
  rw [add_div, sum_div] at hprob
  let q := (n : ℝ) ^ (-(b + 5))
  have hb₀ : (B₀.card : ℝ) / L.card ≤ q := hall (Vertex n) V (by simp [V]) m hm hmK
  have hP (z : Edge n × Vertex n) (hz : z ∈ I) : ((B z).card : ℝ) / L.card ≤ q :=
    hpiv m hm hmK z.1 (mem_product.mp (mem_filter.mp hz).1).1 z.2 (mem_filter.mp hz).2
  have he := hprob.trans (add_le_add hb₀ (sum_le_sum hP))
  rw [sum_const, nsmul_eq_mul] at he
  apply he.trans
  have hs : I.card + 1 ≤ n ^ 5 := by
    have hK : K.card = (3 * n).choose 3 := by simp [K, V]
    have hi : I.card ≤ (K ×ˢ V).card := card_filter_le ..
    rw [card_product, hK, show V.card = 3 * n by simp [V]] at hi
    have hk := Nat.mul_le_mul_right (3 * n) (Nat.choose_le_pow (3 * n) 3)
    have hp : 0 < n ^ 4 := pow_pos (by omega) _
    nlinarith only [hi, hk, hp, Nat.mul_le_mul_right (n ^ 4) hn]
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc
    q + I.card * q = ((I.card : ℝ) + 1) * q := by ring
    _ ≤ (n : ℝ) ^ 5 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (rpow_nonneg hn₀.le _)
    _ = _ := by
      dsimp only [q]
      rw [← rpow_natCast (n : ℝ) 5, ← rpow_add hn₀]; congr 1; push_cast; ring

end

end MathlibExt.Combinatorics.Shamir
