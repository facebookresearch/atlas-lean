/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151.WeightBound

/-!
# Cloning and the terminal support

A clone changes one value of a coloring into a fixed template. For a property preserved by
nondecreasing moves, maximize the edge count and then the sum of the color indices among
colorings satisfying the property. Any two different colors in the support must occur together,
so cleanliness makes the support a packing.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted

namespace FiveTriangle

open Finset

variable {n m : ℕ} {G : Finset (Finset (Fin m))}

/-- For two edges meeting in four points, no edge contains their symmetric difference. -/
def Clean (G : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).card = 4 → ∀ C ∈ G, ¬ symmDiff A B ⊆ C

/-- A blow-up of some `S(4,5,11)` has sizes within `δ * (n / 11)` of `n / 11`
and differs from the family in at most `δ * (n / 11) ^ 5` edges, with real division. -/
def Close (G : Finset (Finset (Fin n))) (δ : ℝ) : Prop :=
  ∃ D, IsSteinerSystem 4 5 11 D ∧ ∃ φ : Fin n → Fin 11,
    (∀ i, |((univ.filter fun j => φ j = i).card : ℝ) - n / 11| ≤ δ * (n / 11)) ∧
    ((symmDiff G (blowUp D 5 φ)).card : ℝ) ≤ δ * (n / 11 : ℝ) ^ 5

/-- The family has at least `(66 - 10⁻²⁰⁰⁰) * (n / 11) ^ 5` edges, with real division. -/
def Near (G : Finset (Finset (Fin n))) : Prop :=
  (66 - 1 / 10 ^ 2000) * (n / 11 : ℝ) ^ 5 ≤ G.card

/-- Every vertex has degree at least `(30 - 10⁻⁴⁰⁰) * (n / 11) ^ 4`, with real division. -/
def High (G : Finset (Finset (Fin n))) : Prop :=
  ∀ i, (30 - 1 / 10 ^ 400) * (n / 11 : ℝ) ^ 4 ≤ (G.filter (i ∈ ·)).card

lemma clean_of_insert (hu : SetFamily.IsUniform G 5)
    (h : ∀ (T : Finset (Fin m)), T.card = 4 → ∀ i ∉ T, ∀ j ∉ T, i ≠ j →
      insert i T ∈ G → insert j T ∈ G → ∀ C ∈ G, i ∈ C → j ∉ C) : Clean G := by
  intro A ha B hb ht C hc hsub
  let T := A ∩ B
  obtain ⟨i, hi, he⟩ := exists_eq_insert_iff.mpr
    ⟨show T ⊆ A from inter_subset_left, by unfold T; rw [ht, hu A ha]⟩
  obtain ⟨j, hj, he'⟩ := exists_eq_insert_iff.mpr
    ⟨show T ⊆ B from inter_subset_right, by unfold T; rw [ht, hu B hb]⟩
  have ia : i ∈ A := he ▸ mem_insert_self _ _
  have jb : j ∈ B := he' ▸ mem_insert_self _ _
  have ib : i ∉ B := fun h => hi (mem_inter.mpr ⟨ia, h⟩)
  have ja : j ∉ A := fun h => hj (mem_inter.mpr ⟨h, jb⟩)
  exact h T ht i hi j hj (fun e => ib (e.symm ▸ jb)) (he.symm ▸ ha) (he'.symm ▸ hb) C hc
    (hsub (mem_symmDiff.mpr (.inl ⟨ia, ib⟩))) (hsub (mem_symmDiff.mpr (.inr ⟨jb, ja⟩)))

lemma Clean.no_triangle (hc : Clean G) : ¬ ContainsGeneralizedTriangle 5 G := by
  rintro ⟨A, ha, B, hb, C, hc', he, hs, _⟩
  exact hc A ha B hb (by omega) C hc' hs

lemma Clean.pullback (hc : Clean G) (φ : Fin n → Fin m) : Clean (blowUp G 5 φ) := by
  apply clean_of_insert (fun _ ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2)
  intro T ht i hi j hj hij ha hb C hC hci hcj
  have hcinj := card_image_iff.mp ((mem_filter.mp hC).2.1.trans
    (mem_powersetCard.mp (mem_filter.mp hC).1).2.symm)
  have hne : φ i ≠ φ j := fun e => hij (hcinj hci hcj e)
  have hA := (mem_filter.mp ha).2
  have hB := (mem_filter.mp hb).2
  rw [image_insert] at hA hB
  have hT : (T.image φ).card ≤ 4 := card_image_le.trans ht.le
  have hni : φ i ∉ T.image φ := by
    intro e
    rw [insert_eq_of_mem e] at hA
    omega
  have hnj : φ j ∉ T.image φ := by
    intro e
    rw [insert_eq_of_mem e] at hB
    omega
  have he : (insert (φ i) (T.image φ) ∩ insert (φ j) (T.image φ)).card = 4 := by
    rw [insert_inter_of_notMem (by simp [hne, hni]), inter_insert_of_notMem hnj, inter_self]
    rw [card_insert_of_notMem hni] at hA
    omega
  apply hc _ hA.2 _ hB.2 he _ (mem_filter.mp hC).2.2
  intro v hv
  simp only [mem_symmDiff, mem_insert] at hv
  rcases hv with ⟨h, nh⟩ | ⟨h, nh⟩
  · exact h.elim (fun e => e.symm ▸ mem_image_of_mem _ hci) (fun e => (nh (.inr e)).elim)
  · exact h.elim (fun e => e.symm ▸ mem_image_of_mem _ hcj) (fun e => (nh (.inr e)).elim)

private lemma avoids_update (φ : Fin n → Fin m) (u : Fin n) (i : Fin m) {B : Finset (Fin n)}
    (hb : u ∉ B) :
    B ∈ blowUp G 5 (Function.update φ u i) ↔ B ∈ blowUp G 5 φ := by
  have he : B.image (Function.update φ u i) = B.image φ :=
    image_congr fun j hj => Function.update_of_ne (show j ≠ u from fun e => hb (e ▸ hj)) i φ
  simp only [blowUp, mem_filter, he]

private lemma clone_degree (φ : Fin n → Fin m) {u v : Fin n}
    (havoid : ∀ B ∈ blowUp G 5 φ, u ∈ B → v ∉ B) :
    ((blowUp G 5 φ).filter (v ∈ ·)).card ≤
      ((blowUp G 5 (Function.update φ u (φ v))).filter (u ∈ ·)).card := by
  let f := fun B : Finset (Fin n) => insert u (B.erase v)
  let S := (blowUp G 5 φ).filter (v ∈ ·)
  have hn (B) (hb : B ∈ S) : u ∉ B.erase v :=
    fun h => havoid B (mem_filter.mp hb).1 (mem_erase.mp h).2 (mem_filter.mp hb).2
  apply card_le_card_of_injOn f
  · intro B hb
    have h' := hn B hb
    obtain ⟨hb, hv⟩ := mem_filter.mp hb
    obtain ⟨hb, ht⟩ := mem_filter.mp hb
    have hsize := (mem_powersetCard.mp hb).2
    have he : (f B).image (Function.update φ u (φ v)) = B.image φ := by
      have hφ : (B.erase v).image (Function.update φ u (φ v)) = (B.erase v).image φ :=
        image_congr fun j hj => Function.update_of_ne (show j ≠ u from fun e => h' (e ▸ hj)) (φ v) φ
      rw [show f B = insert u (B.erase v) from rfl, image_insert, Function.update_self, hφ,
        ← image_insert, insert_erase hv]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
      by rwa [he]⟩, mem_insert_self ..⟩
    unfold f
    rw [card_insert_of_notMem h', card_erase_of_mem hv, hsize]
  · intro B hb C hc he
    have h := congrArg (fun T => insert v (T.erase u)) he
    simpa only [f, erase_insert (hn B hb), erase_insert (hn C hc),
      insert_erase (mem_filter.mp hb).2, insert_erase (mem_filter.mp hc).2] using h

private lemma clone_size (φ : Fin n → Fin m) {u v : Fin n}
    (havoid : ∀ B ∈ blowUp G 5 φ, u ∈ B → v ∉ B) :
    (blowUp G 5 φ).card + ((blowUp G 5 φ).filter (v ∈ ·)).card ≤
      (blowUp G 5 (Function.update φ u (φ v))).card + ((blowUp G 5 φ).filter (u ∈ ·)).card := by
  have he : (blowUp G 5 (Function.update φ u (φ v))).filter (u ∉ ·) =
      (blowUp G 5 φ).filter (u ∉ ·) := by
    ext B
    simp only [mem_filter]
    exact and_congr_left fun h => avoids_update φ u (φ v) h
  rw [← card_filter_add_card_filter_not (s := blowUp G 5 φ) (u ∈ ·),
    ← card_filter_add_card_filter_not (s := blowUp G 5 (Function.update φ u (φ v))) (u ∈ ·), he]
  have := clone_degree φ havoid
  omega

private lemma supported_packing (hu : SetFamily.IsUniform G 5) (hc : Clean G)
    (S : Finset (Fin m)) (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ C ∈ G, i ∈ C ∧ j ∈ C) :
    Packing S (G.filter (· ⊆ S)) := by
  refine ⟨fun B hb => ⟨(mem_filter.mp hb).2, hu B (mem_filter.mp hb).1⟩, ?_⟩
  intro B hb C hc' T ht htb htc
  obtain ⟨hb, hbs⟩ := mem_filter.mp hb
  obtain ⟨hc', hcs⟩ := mem_filter.mp hc'
  obtain ⟨i, hi, rfl⟩ := exists_eq_insert_iff.mpr ⟨htb, by rw [ht, hu B hb]⟩
  obtain ⟨j, hj, rfl⟩ := exists_eq_insert_iff.mpr ⟨htc, by rw [ht, hu C hc']⟩
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨R, hR, hiR, hjR⟩ := h i (hbs (mem_insert_self ..)) j (hcs (mem_insert_self ..)) hij
  have he : (insert i T ∩ insert j T).card = 4 := by
    rw [insert_inter_of_notMem (by simp [hij, hi]), inter_insert_of_notMem hj, inter_self, ht]
  exfalso
  apply hc _ hb _ hc' he R hR
  intro v hv
  simp only [mem_symmDiff, mem_insert] at hv
  rcases hv with ⟨h, nh⟩ | ⟨h, nh⟩
  · exact h.elim (fun e => e.symm ▸ hiR) (fun e => (nh (.inr e)).elim)
  · exact h.elim (fun e => e.symm ▸ hjR) (fun e => (nh (.inr e)).elim)

/-- For a clean five-uniform template, suppose a property holds for some coloring and
persists under every single-vertex move that does not decrease the blow-up size. Then a
coloring with that property induces a packing on the colors it uses. -/
lemma terminal (hu : SetFamily.IsUniform G 5) (hc : Clean G) (P : (Fin n → Fin m) → Prop)
    (hex : ∃ φ, P φ)
    (hstep : ∀ φ, P φ → ∀ u i, (blowUp G 5 φ).card ≤ (blowUp G 5 (Function.update φ u i)).card →
      P (Function.update φ u i)) :
    ∃ φ, P φ ∧ Packing (univ.image φ) (G.filter (· ⊆ univ.image φ)) := by
  classical
  let score := fun φ : Fin n → Fin m => toLex ((blowUp G 5 φ).card, ∑ i, (φ i).val)
  let S := univ.filter P
  obtain ⟨φ, hφ, hmax⟩ := exists_max_image S score (by
    obtain ⟨φ, hφ⟩ := hex
    exact ⟨φ, mem_filter.mpr ⟨mem_univ _, hφ⟩⟩)
  have hp := (mem_filter.mp hφ).2
  refine ⟨φ, hp, supported_packing hu hc _ ?_⟩
  intro i hi j hj hij
  obtain ⟨u, _, rfl⟩ := mem_image.mp hi
  obtain ⟨v, _, rfl⟩ := mem_image.mp hj
  by_contra! he
  have havoid : ∀ B ∈ blowUp G 5 φ, u ∈ B → v ∉ B := fun B hb hu hv =>
    he _ (mem_filter.mp hb).2.2 (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
  let deg := fun u => ((blowUp G 5 φ).filter (u ∈ ·)).card
  have hbound (a b : Fin n) (hab : ∀ B ∈ blowUp G 5 φ, a ∈ B → b ∉ B) :
      deg b < deg a ∨ deg b = deg a ∧ (φ b).val ≤ (φ a).val := by
    have hgain := clone_size φ hab
    change (blowUp G 5 φ).card + deg b ≤
      (blowUp G 5 (Function.update φ a (φ b))).card + deg a at hgain
    by_cases hlt : deg b < deg a
    · exact .inl hlt
    have hle : (blowUp G 5 φ).card ≤ (blowUp G 5 (Function.update φ a (φ b))).card := by omega
    have hh := hmax _ (mem_filter.mpr ⟨mem_univ _, hstep _ hp _ _ hle⟩)
    unfold score at hh
    rw [Prod.Lex.toLex_le_toLex] at hh
    dsimp only at hh
    have heq : ∑ i, (Function.update φ a (φ b) i).val =
        (∑ i ∈ univ.erase a, (φ i).val) + (φ b).val := by
      rw [← sum_erase_add _ _ (mem_univ a), Function.update_self]
      congr 1
      exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
    have hold := sum_erase_add univ (fun i => (φ i).val) (mem_univ a)
    omega
  have hu' := hbound u v havoid
  have hv' := hbound v u (fun B hb hv hu => havoid B hb hu hv)
  exact hij (Fin.ext (by omega))

lemma blow_id (hu : SetFamily.IsUniform G 5) : blowUp G 5 id = G := by
  ext B
  simp only [blowUp, mem_filter, mem_powersetCard, subset_univ, true_and, image_id]
  exact ⟨fun h => h.2.2, fun h => ⟨hu B h, hu B h, h⟩⟩

private lemma support_weight (hu : SetFamily.IsUniform G 5) (φ : Fin n → Fin m) :
    ((blowUp G 5 φ).card : ℝ) =
      weight (G.filter (· ⊆ univ.image φ)) (fun i => sizes φ i) := by
  rw [card_blowUp hu, count, Nat.cast_sum, weight]
  simp only [Nat.cast_prod]
  symm
  refine sum_subset (filter_subset _ _) fun B hb hnot => ?_
  obtain ⟨i, hi, he⟩ := not_subset.mp (show ¬ B ⊆ univ.image φ from
    fun e => hnot (mem_filter.mpr ⟨hb, e⟩))
  apply prod_eq_zero hi
  have hzero : (univ.filter fun j => φ j = i) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun j hj => he (mem_image.mpr ⟨j, (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩)
  simp [sizes, hzero]

/-- The sizes of the used colors sum to the number of vertices, by
`Finset.card_eq_sum_card_fiberwise` on the image of the coloring. -/
private lemma sum_support (φ : Fin n → Fin m) :
    (∑ i ∈ univ.image φ, (sizes φ i : ℝ)) = n := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ.image φ) (f := φ)
    (fun i hi => mem_image_of_mem φ hi)
  rw [card_univ, Fintype.card_fin] at h
  exact_mod_cast h.symm

private lemma pullback_bound (hu : SetFamily.IsUniform G 5) (hc : Clean G) (φ : Fin n → Fin m) :
    ((blowUp G 5 φ).card : ℝ) ≤ 66 * ((n : ℝ) / 11) ^ 5 := by
  obtain ⟨ψ, he, hp⟩ := terminal hu hc (fun ψ : Fin n → Fin m =>
    (blowUp G 5 φ).card ≤ (blowUp G 5 ψ).card) ⟨φ, le_rfl⟩ (fun _ h _ _ h' => h.trans h')
  apply (Nat.cast_le.mpr he).trans
  rw [support_weight hu]
  have hl := hp.weight_bound (fun i => (sizes ψ i : ℝ)) (fun _ _ => by positivity)
  rwa [sum_support] at hl

private lemma subset_bound (hu : SetFamily.IsUniform G 5) (hc : Clean G) (U : Finset (Fin m)) :
    ((G.filter (· ⊆ U)).card : ℝ) ≤ 66 * (U.card / 11 : ℝ) ^ 5 := by
  let φ := fun j => (U.equivFin.symm j).val
  have he : univ.image φ = U := by
    ext i
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact (U.equivFin.symm j).property
    · intro hi
      exact mem_image.mpr ⟨U.equivFin ⟨i, hi⟩, mem_univ _, by simp [φ]⟩
  have hs (i) (hi : i ∈ U) : sizes φ i = 1 := by
    apply card_eq_one.mpr
    refine ⟨U.equivFin ⟨i, hi⟩, ?_⟩
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => U.equivFin.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext h),
      by rintro rfl; simp [φ]⟩
  have hw := pullback_bound hu hc φ
  rw [support_weight hu, he, weight] at hw
  have hprod (B) (hb : B ∈ G.filter (· ⊆ U)) : (∏ j ∈ B, (sizes φ j : ℝ)) = 1 :=
    prod_eq_one fun j hj => by rw [hs j ((mem_filter.mp hb).2 hj), Nat.cast_one]
  simpa only [sum_congr rfl hprod, sum_const, nsmul_eq_mul, mul_one] using hw

private lemma deleted_bound (hu : SetFamily.IsUniform G 5) (hc : Clean G) (S : Finset (Fin m))
    {a : ℝ} (hs : ∀ i ∈ S, ((G.filter (i ∈ ·)).card : ℝ) ≤ a) :
    (G.card : ℝ) ≤ 66 * (((m : ℝ) - S.card) / 11) ^ 5 + S.card * a := by
  have hs' : G ⊆ G.filter (· ⊆ Sᶜ) ∪ S.biUnion (fun i => G.filter (i ∈ ·)) := by
    intro B hb
    by_cases h : B ⊆ Sᶜ
    · exact mem_union_left _ (mem_filter.mpr ⟨hb, h⟩)
    obtain ⟨i, hi, hi'⟩ := not_subset.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, by simpa using hi', mem_filter.mpr ⟨hb, hi⟩⟩)
  have h0 := (card_le_card hs').trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))
  have h1 := Nat.cast_le (α := ℝ) |>.mpr h0
  rw [Nat.cast_add, Nat.cast_sum] at h1
  apply h1.trans
  have hb := subset_bound hu hc Sᶜ
  rw [card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_fin] at hb
  apply add_le_add hb
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ hs

private lemma deletion_cost {r k : ℝ} (hk : 0 ≤ k) (hle : k ≤ r) :
    66 * ((11 * r - k) / 11) ^ 5 ≤ 66 * r ^ 5 - 30 * k * r ^ 4 + 6 * k ^ 2 * r ^ 3 := by
  obtain ⟨u, hu, rfl⟩ := exists_nonneg_add_of_le hle
  rw [← sub_nonneg]
  ring_nf
  positivity

set_option exponentiation.threshold 2101 in
/-- In a clean five-uniform family satisfying `Near` on `11 * r` vertices, `r ≥ 10 ^ 1000`,
all but at most `r / 10 ^ 300` vertices have degree at least `(30 - 10⁻³⁰) * r ^ 4`. -/
lemma few_low (hu : SetFamily.IsUniform G 5) (hc : Clean G) (he : Near G) {r : ℝ}
    (hr : (m : ℝ) = 11 * r) (hn : 10 ^ 1000 ≤ r) :
    ∃ V : Finset (Fin m), (Vᶜ.card : ℝ) ≤ r / 10 ^ 300 ∧
      ∀ v ∈ V, (30 - 1 / 10 ^ 30) * r ^ 4 ≤ (G.filter (v ∈ ·)).card := by
  classical
  let a := (30 - 1 / 10 ^ 30) * r ^ 4
  let V := univ.filter fun v => a ≤ (G.filter (v ∈ ·)).card
  refine ⟨V, ?_, fun v hv => (mem_filter.mp hv).2⟩
  have hr0 : 0 < r := by linarith
  have hp : 0 < r ^ 5 := by positivity
  let k := ⌊r / 10 ^ 300⌋₊
  by_contra! hcard
  have hk : (k : ℝ) ≤ r / 10 ^ 300 := Nat.floor_le (by positivity)
  have hkl : r / 10 ^ 300 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk' : k ≤ Vᶜ.card := Nat.cast_le.mp (hk.trans hcard.le)
  obtain ⟨S, hs, hs'⟩ := exists_subset_card_eq hk'
  have hb := deleted_bound hu hc S (a := a) fun i hi =>
    le_of_not_ge (fun h => mem_compl.mp (hs hi) (mem_filter.mpr ⟨mem_univ _, h⟩))
  rw [hs', hr] at hb
  have hr' : (m : ℝ) / 11 = r := by rw [hr]; ring
  unfold Near at he
  rw [hr'] at he
  unfold a at hb
  have hd := deletion_cost (r := r) (Nat.cast_nonneg k) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ (k : ℝ) * r ^ 3 by positivity)
  have h2 : r / (2 * 10 ^ 300) ≤ (k : ℝ) := by linarith only [hkl, hn]
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ r ^ 4 by positivity)
  linarith only [he, hb, hd, h1, h3, hp]

lemma design_packing {D : Finset (Finset (Fin 11))} (hd : IsSteinerSystem 4 5 11 D) :
    Packing univ D := by
  refine ⟨fun B hb => ⟨subset_univ _, hd.1 B hb⟩, ?_⟩
  intro B hb C hc T ht hb' hc'
  exact (hd.2 T ht).unique ⟨hb, hb'⟩ ⟨hc, hc'⟩

lemma near_sizes {x : Fin 11 → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : ∑ i, x i ≤ 11 * r) (hl : ∀ i, (1 - 1 / 10 ^ 68) * r ≤ x i) (i : Fin 11) :
    |x i - r| ≤ 1 / (2 * 10 ^ 60) * r := by
  let U := univ.erase i
  have h : 10 * ((1 - 1 / 10 ^ 68) * r) ≤ ∑ j ∈ U, x j := by
    have he : U.card = 10 := by simp [U]
    simpa only [he, nsmul_eq_mul, Nat.cast_ofNat] using card_nsmul_le_sum U x _ (fun j _ => hl j)
  have he : (∑ j ∈ U, x j) + x i ≤ 11 * r := (sum_erase_add univ x (mem_univ i)).le.trans hs
  rw [abs_le]
  constructor <;> linarith only [hr, h, he, hl i]

private lemma design_relabel {U : Finset (Fin m)} {E : Finset (Finset (Fin m))}
    (hp : Packing U E) (he : E.card = 66) (hu : U.card = 11) :
    ∃ (f : Fin m → Fin 11) (D : Finset (Finset (Fin 11))), IsSteinerSystem 4 5 11 D ∧
      Set.InjOn f ↑U ∧ (∀ i, ∃ j ∈ U, f j = i) ∧ D = E.image (fun B => B.image f) := by
  let e : U ≃ Fin 11 := Finset.equivFinOfCardEq hu
  let f := fun i => if hi : i ∈ U then e ⟨i, hi⟩ else 0
  have hi : Set.InjOn f ↑U := by
    intro i hi j hj hij
    have h' : e ⟨i, hi⟩ = e ⟨j, hj⟩ := by
      simpa [f, show i ∈ U from hi, show j ∈ U from hj] using hij
    exact congrArg Subtype.val (e.injective h')
  let D := E.image (fun B => B.image f)
  refine ⟨f, D, ?_, hi, ?_, rfl⟩
  · apply pack_full
    · constructor
      · intro B hb
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
        exact ⟨subset_univ _, (card_image_of_injOn (hi.mono (hp.1 B hB).1)).trans (hp.1 B hB).2⟩
      · intro B hb C hc T ht htb htc
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hb
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hc
        have ht' : 4 ≤ (B ∩ C).card := by
          have hsub : T ⊆ B.image f ∩ C.image f := subset_inter htb htc
          have hi' : Set.InjOn f (↑B ∪ ↑C) := hi.mono
            (Set.union_subset (hp.1 _ hB).1 (hp.1 _ hC).1)
          rw [← image_inter_of_injOn B C hi'] at hsub
          exact ht.ge.trans ((card_le_card hsub).trans card_image_le)
        obtain ⟨T', ht', hT'⟩ := exists_subset_card_eq ht'
        rw [hp.2 B hB C hC T' hT' (ht'.trans inter_subset_left) (ht'.trans inter_subset_right)]
    · unfold D
      rw [card_image_of_injOn, he]
      exact fun B hb C hc h => (image_eq_image_iff_of_injOn hi (hp.1 B hb).1 (hp.1 C hc).1).mp h
  · intro i
    refine ⟨(e.symm i).val, (e.symm i).property, ?_⟩
    simp [f, (e.symm i).property]

private lemma common_part {F H K : Finset (Finset (Fin n))} {r : ℝ}
    (hf : (F.card : ℝ) ≤ 66 * r ^ 5) (hh : (H.card : ℝ) ≤ 66 * r ^ 5)
    (hk : 66 * ((1 - 1 / 10 ^ 68) * r) ^ 5 ≤ (K.card : ℝ)) (hfk : K ⊆ F) (hhk : K ⊆ H) :
    ((symmDiff F H).card : ℝ) ≤ 1 / (2 * 10 ^ 60) * r ^ 5 := by
  have hsub : symmDiff F H ⊆ (F \ K) ∪ (H \ K) :=
    union_subset_union (sdiff_subset_sdiff (Subset.refl F) hhk)
      (sdiff_subset_sdiff (Subset.refl H) hfk)
  have hle := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
  rw [card_sdiff_of_subset hfk, card_sdiff_of_subset hhk, Nat.cast_add,
    Nat.cast_sub (card_le_card hfk), Nat.cast_sub (card_le_card hhk)] at hle
  linarith only [hle, hf, hh, hk, Nat.cast_nonneg (α := ℝ) F.card]


set_option exponentiation.threshold 2101 in
lemma terminal_close (hu : SetFamily.IsUniform G 5) (hc : Clean G) (φ : Fin n → Fin m)
    (hp : Packing (univ.image φ) (G.filter (· ⊆ univ.image φ)))
    (hn : 0 < n) (he : Near (blowUp G 5 φ)) : Close (blowUp G 5 φ) (1 / (2 * 10 ^ 60)) := by
  let r := (n : ℝ) / 11
  have hr : 0 < r := by unfold r; positivity
  have hr' : 11 * r = n := by unfold r; ring
  have hw : (66 - 1 / 10 ^ 240) * r ^ 5 ≤
      weight (G.filter (· ⊆ univ.image φ)) (fun i => sizes φ i) := by
    rw [← support_weight hu]
    apply le_trans _ he
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨U, _, hU, E, he', hE, he66, hl⟩ := hp.near_design (fun i => (sizes φ i : ℝ))
    (fun _ _ => by positivity) hr ((sum_support φ).le.trans hr'.ge) hw
  obtain ⟨f, D, hd, hi, hsurj, hD⟩ := design_relabel hE he66 hU
  let ψ := f ∘ φ
  have hs : (∑ i, (sizes ψ i : ℝ)) = 11 * r := by rw [← Nat.cast_sum, sum_sizes, hr']
  have hl' (i : Fin 11) : (1 - 1 / 10 ^ 68) * r ≤ (sizes ψ i : ℝ) := by
    obtain ⟨j, hj, rfl⟩ := hsurj i
    apply (hl _ hj).trans
    apply Nat.cast_le.mpr
    refine card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact congrArg f (mem_filter.mp hv).2
  refine ⟨D, hd, ψ, near_sizes hr hs.le hl', ?_⟩
  have hun : SetFamily.IsUniform E 5 := fun B hb => (hE.1 B hb).2
  have hkl : 66 * ((1 - 1 / 10 ^ 68) * r) ^ 5 ≤ ((blowUp E 5 φ).card : ℝ) := by
    rw [card_blowUp hun, count, Nat.cast_sum, show (66 : ℝ) = E.card by rw [he66]; norm_num,
      ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun B hb => ?_
    rw [Nat.cast_prod, ← hun B hb, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => mul_nonneg (by norm_num) hr.le)
      (fun j hj => hl j ((hE.1 B hb).1 hj))
  have hupper : ((blowUp D 5 ψ).card : ℝ) ≤ 66 * r ^ 5 := by
    have hw' := (design_packing hd).weight_bound (fun i => (sizes ψ i : ℝ))
      (fun _ _ => by positivity)
    rw [hs, show 11 * r / 11 = r by ring, weight] at hw'
    rw [card_blowUp hd.1, count, Nat.cast_sum]
    simpa only [Nat.cast_prod] using hw'
  apply common_part (pullback_bound hu hc φ) hupper hkl
  · intro T ht
    obtain ⟨ht, ht', hb⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, ht', (mem_filter.mp (he' hb)).1⟩
  · intro T ht
    obtain ⟨ht, ht', hb⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨ht, ?_⟩
    rw [show T.image ψ = (T.image φ).image f from image_image.symm,
      card_image_of_injOn (hi.mono (hE.1 _ hb).1), ht', hD]
    exact ⟨rfl, mem_image_of_mem _ hb⟩

end FiveTriangle

end MathlibExt.Combinatorics.GeneralizedTriangleTuranNumberAIMCombinatoricsProblem151Wanted
