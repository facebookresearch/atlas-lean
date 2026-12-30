/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.EquivFin
public import MathlibExt.Combinatorics.Shamir.MatchingEntropy
public import MathlibExt.Combinatorics.Shamir.Matchings
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.InformationTheory.Pinsker

/-! # Stability of matching weights from the entropy deficit -/

public section

namespace MathlibExt.Combinatorics.Shamir

/-! ## Codegrees control collisions with a perfect matching -/

section
open Finset Real

-- Incidences are counted once per vertex in the edge, not once per candidate partner set.
private def incidences {n : ℕ} (H : Finset (Edge n)) :=
  (H ×ˢ (univ : Finset (Vertex n))).filter fun x => x.2 ∈ x.1

private lemma incidence_sum {n : ℕ} {R : Type*} [AddCommMonoid R] (H : Finset (Edge n))
    (f : Edge n × Vertex n → R) : ∑ x ∈ incidences H, f x = ∑ e ∈ H, ∑ v ∈ e, f (e, v) := by
  simp only [incidences, sum_filter, sum_product]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter]
  simp

private lemma incidences_card {n : ℕ} (H : Finset (Edge n)) (hH : ∀ e ∈ H, e.card = 3) :
    (incidences H).card = 3 * H.card := by
  calc
    _ = ∑ _x ∈ incidences H, (1 : ℕ) := by simp
    _ = ∑ e ∈ H, ∑ _v ∈ e, (1 : ℕ) := incidence_sum H (fun _ => (1 : ℕ))
    _ = ∑ _e ∈ H, 3 := sum_congr rfl fun e he => by simpa using hH e he
    _ = _ := by simp [Nat.mul_comm]

private lemma row_edge_membership {n : ℕ} {G : Layout n} {i : Fin n} {x : Vertex n} :
    x ∈ rowEdge G i ↔ (G.symm x).1 = i := by
  constructor
  · intro hx
    obtain ⟨c, _, rfl⟩ := mem_image.mp hx
    simp
  · intro h
    exact mem_image.mpr ⟨(G.symm x).2, mem_univ _, by rw [← h, Prod.mk.eta, G.apply_symm_apply]⟩

private lemma edgeAt_iff {n : ℕ} {G : Layout n} {v : Vertex n} {Y : Edge n} :
    edgeAt G v = Y ↔ Y ∈ layoutEdges G ∧ v ∈ Y := by
  constructor
  · rintro rfl
    exact ⟨mem_image_of_mem _ (mem_univ _), (row_edge_membership).mpr rfl⟩
  · rintro ⟨hm, hv⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact congrArg (rowEdge G) ((row_edge_membership).mp hv)

private lemma pair_witness {n : ℕ} (G : Layout n) {Y : Edge n} {v : Vertex n}
    (hY : Y.card = 3) (hv : v ∈ Y) (hc : (contacts G v Y).card ≠ 2) :
    ∃ i : Fin n, ∃ Q ∈ (rowEdge G i).powersetCard 2, Q ⊆ Y := by
  let b := fun x : Vertex n => (G.symm x).1
  have hn : ¬ Set.InjOn b ↑Y := by
    intro hinj
    have hm : b v ∈ Y.image b := mem_image_of_mem _ hv
    apply hc
    change ((Y.image b).erase (b v)).card = 2
    rw [card_erase_of_mem hm, card_image_of_injOn hinj, hY]
  obtain ⟨x, hx, y, hy, hb, hxy⟩ : ∃ x ∈ Y, ∃ y ∈ Y, b x = b y ∧ x ≠ y := by
    simpa only [Set.InjOn, not_forall, not_imp, mem_coe, exists_prop] using hn
  refine ⟨b y, {x, y}, mem_powersetCard.mpr ⟨?_, card_pair hxy⟩, ?_⟩
  · exact insert_subset ((row_edge_membership).mpr hb)
      (singleton_subset_iff.mpr ((row_edge_membership).mpr rfl))
  · exact insert_subset hx (singleton_subset_iff.mpr hy)

private lemma layout_bad_count {n : ℕ} (G : Layout n) (H : Finset (Edge n))
    (hH : ∀ e ∈ H, e.card = 3) (κ : ℕ)
    (hk : ∀ Q : Edge n, Q.card = 2 → (H.filter (Q ⊆ ·)).card ≤ κ) :
    ((incidences H).filter (fun x => (contacts G x.2 x.1).card ≠ 2)).card ≤ 9 * n * κ := by
  let pairs := univ.biUnion fun i : Fin n => (rowEdge G i).powersetCard 2
  let bad := pairs.biUnion fun Q => H.filter (Q ⊆ ·)
  have hr (i : Fin n) : (rowEdge G i).card = 3 := by
    have hinj : Function.Injective (fun c : Fin 3 => G (i, c)) := fun _ _ h =>
      congrArg Prod.snd (G.injective h)
    simp [rowEdge, card_image_of_injective _ hinj]
  have hpair : pairs.card ≤ 3 * n := by
    apply card_biUnion_le.trans
    simp [hr, Nat.mul_comm]
  have hbad : bad.card ≤ pairs.card * κ := by
    apply card_biUnion_le.trans
    apply sum_le_card_nsmul
    intro Q hQ
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hQ
    exact hk Q (mem_powersetCard.mp hi).2
  have hsub : bad ⊆ H := fun e he => by
    obtain ⟨Q, _, h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).1
  have hi : (incidences H).filter (fun x => (contacts G x.2 x.1).card ≠ 2) ⊆ incidences bad := by
    rintro ⟨e, v⟩ h
    obtain ⟨hi, hc⟩ := mem_filter.mp h
    obtain ⟨hmem, hv⟩ := mem_filter.mp hi
    have he := (mem_product.mp hmem).1
    obtain ⟨i, Q, hQ, hQe⟩ := pair_witness G (hH e he) hv hc
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_biUnion.mpr ⟨Q, mem_biUnion.mpr ⟨i, mem_univ _, hQ⟩,
      mem_filter.mpr ⟨he, hQe⟩⟩, mem_univ _⟩, hv⟩
  apply (card_le_card hi).trans
  rw [incidences_card bad (fun e he => hH e (hsub he))]
  calc
    _ ≤ 3 * ((3 * n) * κ) := Nat.mul_le_mul_left _ (hbad.trans (Nat.mul_le_mul_right _ hpair))
    _ = _ := by ring

-- At most three vertex incidences for each of three pairs per matching edge, times the codegree.
private lemma sum_collision_le {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (hp : ∀ f, 0 ≤ p f) (hs : ∑ f, p f = 1) (H : Finset (Edge n)) (hH : ∀ e ∈ H, e.card = 3)
    (κ : ℕ) (hk : ∀ Q : Edge n, Q.card = 2 → (H.filter (Q ⊆ ·)).card ≤ κ) :
    ∑ x ∈ incidences H, collision G p x.2 x.1 ≤ (9 : ℝ) * n * κ := by
  unfold collision
  rw [sum_comm]
  calc
    _ = ∑ f, (((incidences H).filter (fun x => (contacts (G f) x.2 x.1).card ≠ 2)).card : ℝ) *
        p f := by
      apply sum_congr rfl
      intro f _
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp_all
    _ ≤ ∑ f, (9 * n * κ : ℝ) * p f := by
      exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_right
        (by exact_mod_cast layout_bad_count (G f) H hH κ hk) (hp f)
    _ = _ := by rw [← mul_sum, hs, mul_one]

end

/-! ## Enumerating the blocks and the vertices of a perfect matching -/

section
open Finset

-- The ordered presentation loses neither matchings nor vertices. No enumeration is part of
-- the input to a matching: it can always be supplied by this lemma.
private lemma exists_layout {n : ℕ} (M : Finset (Edge n)) (hM : M.card = n)
    (h3 : ∀ e ∈ M, e.card = 3) (hd : (M : Set (Edge n)).PairwiseDisjoint id) :
    ∃ G : Layout n, layoutEdges G = M := by
  classical
  let rows : Fin n ≃ ↥M := (Fintype.equivFinOfCardEq (by simpa using hM)).symm
  let coords (i : Fin n) : Fin 3 ≃ ↥(rows i).val :=
    (Fintype.equivFinOfCardEq (by simpa using h3 _ (rows i).prop)).symm
  let g := fun ic : Fin n × Fin 3 => ((coords ic.1 ic.2).val : Vertex n)
  have hrow (i : Fin n) (c : Fin 3) : g (i, c) ∈ (rows i).val := (coords i c).prop
  have hg : Function.Injective g := by
    rintro ⟨i, c⟩ ⟨j, d⟩ heq
    have hij : i = j := by
      by_contra hne
      have hne' : (rows i).val ≠ (rows j).val := fun h => hne (rows.injective (Subtype.ext h))
      exact disjoint_left.mp (hd (rows i).prop (rows j).prop hne') (hrow i c) (heq ▸ hrow j d)
    subst j
    have hcd := (coords i).injective (Subtype.ext heq)
    exact Prod.ext rfl hcd
  let G : Layout n := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg, by simp [Nat.mul_comm]⟩)
  have he (i : Fin n) : rowEdge G i = (rows i).val := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, _, rfl⟩ := mem_image.mp hx
      exact hrow i c
    · intro hx
      obtain ⟨c, hc⟩ := (coords i).surjective ⟨x, hx⟩
      exact mem_image.mpr ⟨c, mem_univ _, congrArg Subtype.val hc⟩
  refine ⟨G, ?_⟩
  ext e
  simp only [layoutEdges, mem_image, mem_univ, true_and, he]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (rows i).prop, fun h =>
    ⟨rows.symm ⟨e, h⟩, congrArg Subtype.val (rows.apply_symm_apply ⟨e, h⟩)⟩⟩

end

/-! ## Entropy deficit and distance from the uniform law -/

section
open Finset Real Filter Topology

-- The alphabet may grow and the law may give some letters zero probability.
private lemma uniform_deficit_controls_l1 {α : Type*} [Fintype α] [Nonempty α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) :
    (∑ a, |p a - (Fintype.card α : ℝ)⁻¹|) ^ 2 ≤
      2 * (log (Fintype.card α) + ∑ a, p a * log (p a)) := by
  let N : ℝ := Fintype.card α
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := α))
  have hU : (∑ _a : α, N⁻¹) = 1 := by simp [N, Fintype.card_ne_zero]
  have h := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_nonneg
    p (fun _ => N⁻¹) hp (fun _ => inv_pos.mpr hN) hs hU
  have he a : p a * log (p a / N⁻¹) = p a * log N + p a * log (p a) := by
    by_cases h₀ : p a = 0
    · simp [h₀]
    · rw [div_inv_eq_mul, log_mul h₀ hN.ne']; ring
  simpa only [he, sum_add_distrib, ← sum_mul, hs, one_mul, N] using h

end

/-! ## Transferring small uniform averages using a bounded entropy deficit -/

section
open Finset Real Filter Topology

private lemma tilt_atom {p u t g : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (hg : 0 ≤ g) (hg' : g ≤ 1) :
    t * (p * g) ≤ p * log p - p * log u + u + u * (exp t - 1) * g - p := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hg') hg (by ring : 1 - g + g = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hc
  have he : exp (t * g) ≤ 1 + (exp t - 1) * g := by rw [mul_comm]; linarith
  have hu' := mul_le_mul_of_nonneg_left he hu.le
  rcases hp.eq_or_lt with h | h
  · rw [← h]; simp only [zero_mul, mul_zero, sub_zero, zero_add]
    linarith [mul_pos hu (exp_pos (t * g))]
  have hl := log_le_sub_one_of_pos (div_pos (mul_pos hu (exp_pos (t * g))) h)
  rw [log_div (mul_pos hu (exp_pos _)).ne' h.ne', log_mul hu.ne' (exp_pos _).ne', log_exp] at hl
  have hh := mul_le_mul_of_nonneg_left hl h.le
  have hx : p * (u * exp (t * g) / p - 1) = u * exp (t * g) - p := by field_simp
  rw [hx] at hh
  linarith only [hh, hu']

-- Normalize the original weights only after summing, so their total mass need not be one.
private lemma tilt_sum {α : Type*} (S : Finset α) (p g : α → ℝ) {N t : ℝ} (hN : 0 < N)
    (hS : 0 < S.card) (hp : ∀ i ∈ S, 0 ≤ p i) (hm : ∑ i ∈ S, p i = N)
    (hg : ∀ i ∈ S, 0 ≤ g i ∧ g i ≤ 1) :
    t * ((∑ i ∈ S, p i * g i) / N) ≤ log (S.card / N) + (∑ i ∈ S, p i * log (p i)) / N +
      (exp t - 1) * ((∑ i ∈ S, g i) / S.card) := by
  have hL : 0 < (S.card : ℝ) := by exact_mod_cast hS
  have h := sum_le_sum (s := S) fun i hi => tilt_atom (t := t) (hp i hi)
    (div_pos hN hL) (hg i hi).1 (hg i hi).2
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const,
    nsmul_eq_mul, hm] at h
  rw [log_div hN.ne' hL.ne'] at h
  rw [log_div hL.ne' hN.ne']
  field_simp at h ⊢
  linarith only [h]

end

/-! ## Entropy stability on edge incidences -/

section
open Finset Real

-- Inclusion probability of an edge in a matching of the specified law.
private noncomputable def edgeMass {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (Y : Edge n) := ∑ f, if Y ∈ layoutEdges (G f) then p f else 0

private lemma marginal_incidence {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (v : Vertex n) (Y : Edge n) (hv : v ∈ Y) : marginal G p v Y = edgeMass G p Y := by
  simp only [marginal, edgeMass, edgeAt_iff, hv, and_true]

private lemma marginal_off {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (H : Finset (Edge n)) (hsub : ∀ f, layoutEdges (G f) ⊆ H) (e : Edge n) (v : Vertex n)
    (hx : (e, v) ∉ incidences H) : marginal G p v e = 0 := by
  apply sum_eq_zero
  intro f _
  apply ite_eq_right
  intro he
  obtain ⟨hY, hv⟩ := (edgeAt_iff).mp he
  exact hx (mem_filter.mpr ⟨mem_product.mpr ⟨hsub f hY, mem_univ _⟩, hv⟩)

private lemma supported_marginal_sum {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n) (p : F → ℝ)
    (H : Finset (Edge n)) (hsub : ∀ f, layoutEdges (G f) ⊆ H) (a : Vertex n → Edge n → ℝ)
    (ha : ∀ v e, marginal G p v e = 0 → a v e = 0) :
    (∑ x ∈ incidences H, a x.2 x.1) = ∑ v, ∑ e, a v e := by
  calc
    _ = ∑ x : Edge n × Vertex n, a x.2 x.1 := sum_subset (subset_univ _) fun x _ hx =>
      ha x.2 x.1 (marginal_off G p H hsub x.1 x.2 hx)
    _ = _ := by rw [Fintype.sum_prod_type, sum_comm]

-- The entropy gap from the uniform incidence law. The first term is log of the mean degree.
private noncomputable def incidenceGap {n : ℕ} {F : Type*} [Fintype F] (G : F → Layout n)
    (p : F → ℝ)
    (H : Finset (Edge n)) := log (H.card / (n : ℝ)) +
      (∑ v, ∑ e, marginal G p v e * log (marginal G p v e)) / (3 * n)

-- Quantitative form of the entropy comparison: a single exponential tilt absorbs the
-- collision term, uniformly in the graph and in the number of matchings.
private lemma incidenceGap_le {n : ℕ} (hn : 0 < n) {F : Type*} [Fintype F] (G : F → Layout n)
    (hinj : Function.Injective (fun f => layoutEdges (G f))) (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (h₁ : ∑ f, p f = 1) (H : Finset (Edge n)) (hh : H.Nonempty) (hH : ∀ e ∈ H, e.card = 3)
    (hsub : ∀ f, layoutEdges (G f) ⊆ H) (κ : ℕ)
    (hk : ∀ Q : Edge n, Q.card = 2 → (H.filter (Q ⊆ ·)).card ≤ κ) (a : ℝ)
    (hA : n * log (H.card / (n : ℝ)) - 2 * n - n * a ≤ -(∑ f, p f * log (p f))) :
    incidenceGap G p H ≤ (π + 3) * (a + (π + 2 + 2 * log n) / n) +
      (π + 2) * (exp (π + 3) - 1) * √(3 * n * (κ : ℝ) / H.card) := by
  let S := incidences H
  let m := fun x : Edge n × Vertex n => marginal G p x.2 x.1
  let γ := fun x : Edge n × Vertex n => collision G p x.2 x.1
  let N : ℝ := 3 * n
  let D := H.card / (n : ℝ)
  let K := π + 2 + 2 * log n
  let gap := incidenceGap G p H
  let T := (∑ x ∈ S, m x * √(γ x)) / N
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hN : 0 < N := mul_pos (by norm_num) hn₀
  have hm₀ x : 0 ≤ m x := marginal_nonneg G hp ..
  have hmass : ∑ x ∈ S, m x = N := by
    rw [show ∑ x ∈ S, m x = _ from supported_marginal_sum G p H hsub _ (fun _ _ h => h)]
    simp [marginal_sum G h₁, N]
  have hc : S.card = 3 * H.card := incidences_card H hH
  have hH₀ : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hh)
  have hS : 0 < (S.card : ℝ) := by
    rw [hc, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_pos (by norm_num) hH₀
  have hg (x : Edge n × Vertex n) : 0 ≤ γ x ∧ γ x ≤ 1 := collision_bounds G hp h₁ ..
  have hsumlog : (∑ x ∈ S, m x * log (m x)) =
      ∑ v, ∑ e, marginal G p v e * log (marginal G p v e) :=
    supported_marginal_sum G p H hsub (fun v e => marginal G p v e * log (marginal G p v e))
      (fun v e h => by rw [h, zero_mul])
  have hsumerr : (∑ x ∈ S, m x * √(γ x)) =
      ∑ v, ∑ e, marginal G p v e * √(collision G p v e) :=
    supported_marginal_sum G p H hsub (fun v e => marginal G p v e * √(collision G p v e))
      (fun v e h => by rw [h, zero_mul])
  have hratio : (S.card : ℝ) / N = D := by rw [hc]; dsimp [D, N]; push_cast; field_simp
  have hgap : log ((S.card : ℝ) / N) + (∑ x ∈ S, m x * log (m x)) / N = gap := by
    rw [hratio, hsumlog]; rfl
  have htilt := tilt_sum (t := π + 3) S m (fun x => √(γ x)) hN (by exact_mod_cast hS)
    (fun x _ => hm₀ x) hmass (fun x _ => ⟨sqrt_nonneg _, sqrt_le_one.mpr (hg x).2⟩)
  rw [hgap] at htilt
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => √(γ x))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_sqrt (hg _).1] at hcs
  have hcoll := sum_collision_le G p hp h₁ H hH κ hk
  have hroot : (∑ x ∈ S, √(γ x)) / S.card ≤ √(3 * n * (κ : ℝ) / H.card) := by
    apply le_sqrt_of_sq_le
    rw [div_pow]
    have hb : (∑ x ∈ S, √(γ x)) ^ 2 ≤ S.card * (9 * n * (κ : ℝ)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hcoll hS.le)
    rw [hc, Nat.cast_mul, Nat.cast_ofNat] at hb ⊢
    field_simp
    linarith only [hb]
  have hpen := mul_le_mul_of_nonneg_left hroot
    (show 0 ≤ exp (π + 3) - 1 by have h := add_one_le_exp (π + 3); linarith [pi_pos])
  have hbound := matching_entropy_bound hn G hinj p hp h₁
  simp only [sum_neg_distrib] at hbound
  rw [← hsumlog, ← hsumerr] at hbound
  have hmain : gap ≤ a + K / n + (π + 2) * T := by
    rw [← hgap, hratio]
    dsimp only [T, N, D, K]
    field_simp
    linarith only [hA, hbound]
  have hT : T ≤ a + K / n + (exp (π + 3) - 1) * √(3 * n * (κ : ℝ) / H.card) := by
    change (π + 3) * T ≤ _ at htilt
    linarith only [htilt, hpen, hmain]
  change gap ≤ _
  dsimp only [K] at hmain hT
  linarith only [hmain, mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ π + 2)]

end

/-! ## Concentration of the weights of present edges -/

section
open Finset Real

private lemma weighted_pinsker {α : Type*} (S : Finset α) (hS : S.Nonempty) (q : α → ℝ)
    (hq : ∀ x ∈ S, 0 ≤ q x) {N : ℝ} (hN : 0 < N) (hm : ∑ x ∈ S, q x = N) :
    (∑ x ∈ S, |q x / N - (S.card : ℝ)⁻¹|) ^ 2 ≤
      2 * (log (S.card / N) + (∑ x ∈ S, q x * log (q x)) / N) := by
  classical
  let inhabitedS : Nonempty (↥S) := hS.to_subtype
  have hQ : (∑ x : ↥S, q x / N) = 1 := by
    rw [sum_coe_sort S (fun x => q x / N), ← sum_div, hm, div_self hN.ne']
  have h := uniform_deficit_controls_l1 (fun x : ↥S => q x / N)
    (fun x => div_nonneg (hq x x.prop) hN.le) hQ
  rw [Fintype.card_coe, sum_coe_sort S (fun x => |q x / N - (S.card : ℝ)⁻¹|),
    sum_coe_sort S (fun x => q x / N * log (q x / N))] at h
  apply h.trans_eq
  have hf x : q x / N * log (q x / N) = (q x * log (q x) - q x * log N) / N := by
    by_cases hx : q x = 0
    · simp [hx]
    · rw [log_div hx hN.ne']; ring
  simp only [hf, ← sum_div, sum_sub_distrib, ← sum_mul, hm]
  rw [log_div (Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne') hN.ne']
  field_simp
  ring

private lemma uniform_mass {n : ℕ} (H : Finset (Edge n)) (P : Finset (Finset (Edge n)))
    (hP : P = matchings univ H) (G : ↥P → Layout n) (hg : ∀ f, layoutEdges (G f) = f.val)
    {e : Edge n} (he : e ∈ H) (h3 : e.card = 3) :
    edgeMass G (fun _ => (P.card : ℝ)⁻¹) e = matchWeight univ H e / (P.card : ℝ) := by
  classical
  have hw := matchWeight_eq_containing he (subset_univ e) (card_pos.mp (by rw [h3]; decide))
  rw [← hP] at hw
  rw [edgeMass, hw]
  simp only [hg, sum_coe_sort P (fun M => if e ∈ M then (P.card : ℝ)⁻¹ else 0),
    ← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

-- A finite version of the deterministic implication from (76) to typical edge weights. The
-- left side is the squared distance between the normalized deletion weights and uniformity.
private lemma edge_weight_stability {n : ℕ} (hn : 0 < n) (H : Finset (Edge n)) (hh : H.Nonempty)
    (hH : ∀ e ∈ H, e.card = 3) (hP : (matchings univ H).Nonempty) (κ : ℕ)
    (hk : ∀ Q : Edge n, Q.card = 2 → (H.filter (Q ⊆ ·)).card ≤ κ) (a : ℝ)
    (hA : n * log (H.card / (n : ℝ)) - 2 * n - n * a ≤ log (matchings univ H).card) :
    (∑ e ∈ H, |(matchWeight univ H e : ℝ) / (n * (matchings univ H).card : ℝ) -
      (H.card : ℝ)⁻¹|) ^ 2 ≤ 2 * ((π + 3) * (a + (π + 2 + 2 * log n) / n) +
        (π + 2) * (exp (π + 3) - 1) * √(3 * n * (κ : ℝ) / H.card)) := by
  classical
  let P := matchings univ H
  have hΦ : 0 < (P.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hP)
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH₀ : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hh)
  let p := fun _ : ↥P => (P.card : ℝ)⁻¹
  have hp (f : ↥P) : 0 ≤ p f := (inv_pos.mpr hΦ).le
  have h₁ : ∑ f, p f = 1 := by simp [p, hΦ.ne']
  have hG (f : ↥P) : ∃ G : Layout n, layoutEdges G = f.val :=
    exists_layout f.val (size_of_triple_matching (by simp) hH f.prop)
      (fun e he => hH e ((mem_matchings.mp f.prop).1 he)) (mem_matchings.mp f.prop).2.1
  let G := fun f : ↥P => (hG f).choose
  have hg (f : ↥P) : layoutEdges (G f) = f.val := (hG f).choose_spec
  have hinj : Function.Injective (fun f => layoutEdges (G f)) := fun x y h =>
    Subtype.ext (by simpa only [hg] using h)
  have hsub (f : ↥P) : layoutEdges (G f) ⊆ H := hg f ▸ (mem_matchings.mp f.prop).1
  have hlog : -(∑ f, p f * log (p f)) = log P.card := by
    simp [p, hΦ.ne', log_inv]
  have hb := incidenceGap_le hn G hinj p hp h₁ H hh hH hsub κ hk a (hlog ▸ hA)
  let S := incidences H
  let m := fun x : Edge n × Vertex n => marginal G p x.2 x.1
  have hc : S.card = 3 * H.card := incidences_card H hH
  have hSn : S.Nonempty := card_pos.mp (by rw [hc]; exact Nat.mul_pos (by decide) (card_pos.mpr hh))
  have hmass : (∑ x ∈ S, m x) = 3 * n := by
    rw [show ∑ x ∈ S, m x = _ from supported_marginal_sum G p H hsub _ (fun _ _ h => h)]
    simp [marginal_sum G h₁]
  have hpin := weighted_pinsker S hSn m (fun x _ => marginal_nonneg G hp ..)
    (mul_pos (by norm_num) hn₀) hmass
  have hlogsum : (∑ x ∈ S, m x * log (m x)) =
      ∑ v, ∑ e, marginal G p v e * log (marginal G p v e) :=
    supported_marginal_sum G p H hsub (fun v e => marginal G p v e * log (marginal G p v e))
      (fun v e h => by rw [h, zero_mul])
  have hrat : (S.card : ℝ) / (3 * n) = H.card / (n : ℝ) := by rw [hc]; push_cast; field_simp
  rw [hrat, hlogsum] at hpin
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
  apply le_trans _ hpin
  apply le_of_eq
  congr 1
  rw [incidence_sum]
  apply sum_congr rfl
  intro e he
  let z := (matchWeight univ H e : ℝ) / (n * P.card) - (H.card : ℝ)⁻¹
  have hz v (hv : v ∈ e) : |m (e, v) / (3 * n) - (S.card : ℝ)⁻¹| = |z| / 3 := by
    have hm : m (e, v) = (matchWeight univ H e : ℝ) / P.card :=
      (marginal_incidence G p v e hv).trans (uniform_mass H P rfl G hg he (hH e he))
    have heq : m (e, v) / (3 * n) - (S.card : ℝ)⁻¹ = z / 3 := by
      rw [hm, hc, Nat.cast_mul, Nat.cast_ofNat]
      dsimp [z]
      field_simp
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [sum_congr rfl hz, sum_const, nsmul_eq_mul, hH e he, Nat.cast_ofNat]
  change |z| = _
  ring

end

/-! ## Relabeling the residual ground set of a matching problem -/

section
open Finset

-- Map the edge sets as well as the vertices; isolated vertices stay in the chosen ground set.
private def mapFamily {α β : Type*} (e : α ↪ β) (H : Finset (Finset α)) :=
  H.map (mapEmbedding e).toEmbedding

private lemma mem_mapFamily {α β : Type*} {e : α ↪ β} {H : Finset (Finset α)} {Y : Finset β} :
    Y ∈ mapFamily e H ↔ ∃ Z ∈ H, Z.map e = Y := mem_map

private lemma map_biUnion_blocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (M : Finset (Finset α)) :
    (mapFamily e M).biUnion id = (M.biUnion id).map e := by
  ext y
  constructor
  · intro hy
    obtain ⟨B, hB, hyB⟩ := mem_biUnion.mp hy
    obtain ⟨A, hA, rfl⟩ := (mem_mapFamily (e := e)).mp hB
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hyB
    exact mem_map.mpr ⟨x, mem_biUnion.mpr ⟨A, hA, hx⟩, rfl⟩
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨A.map e, (mem_mapFamily (e := e)).mpr ⟨A, hA, rfl⟩,
      mem_map.mpr ⟨x, hxA, rfl⟩⟩

private lemma pairwise_map_blocks {α β : Type*} (e : α ↪ β) {M : Finset (Finset α)} :
    (mapFamily e M : Set (Finset β)).PairwiseDisjoint id ↔
      (M : Set (Finset α)).PairwiseDisjoint id := by
  constructor
  · intro h A hA B hB hne
    apply (disjoint_map e).mp
    exact h ((mem_mapFamily (e := e)).mpr ⟨A, hA, rfl⟩) ((mem_mapFamily (e := e)).mpr ⟨B, hB, rfl⟩)
      (fun he => hne ((mapEmbedding e).injective he))
  · intro h A hA B hB hne
    obtain ⟨C, hC, rfl⟩ := (mem_mapFamily (e := e)).mp hA
    obtain ⟨D, hD, rfl⟩ := (mem_mapFamily (e := e)).mp hB
    exact (disjoint_map e).mpr (h hC hD (fun he => hne (congrArg (map e) he)))

private lemma matching_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    {V : Finset α} {H M : Finset (Finset α)} :
    mapFamily e M ∈ matchings (V.map e) (mapFamily e H) ↔ M ∈ matchings V H := by
  rw [mem_matchings, mem_matchings, pairwise_map_blocks, map_biUnion_blocks, map_inj]
  simp only [mapFamily, map_subset_map]

-- Counts are invariant under an injection, so the ambient type need not even be the same size.
private lemma matching_card_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (V : Finset α) (H : Finset (Finset α)) :
    (matchings (V.map e) (mapFamily e H)).card = (matchings V H).card := by
  classical
  symm
  apply card_bij (fun M _ => mapFamily e M)
  · intro M hM
    exact (matching_map_iff e (V := V) (H := H) (M := M)).mpr hM
  · intro M _ N _ he
    exact (mapEmbedding (mapEmbedding e).toEmbedding).injective he
  · intro N hN
    let M := H.filter (fun B => B.map e ∈ N)
    have he : mapFamily e M = N := by
      ext C
      rw [mem_mapFamily]
      constructor
      · rintro ⟨B, hB, rfl⟩
        exact (mem_filter.mp hB).2
      · intro hC
        obtain ⟨B, hB, rfl⟩ := (mem_mapFamily (e := e)).mp ((mem_matchings.mp hN).1 hC)
        exact ⟨B, mem_filter.mpr ⟨hB, hC⟩, rfl⟩
    exact ⟨M, (matching_map_iff e (V := V) (H := H) (M := M)).mp (he.symm ▸ hN), he⟩

-- Deleting the image of a set commutes with relabeling, including its matching count.
private lemma matchWeight_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (V : Finset α) (H : Finset (Finset α)) (Z : Finset α) :
    matchWeight (V.map e) (mapFamily e H) (Z.map e) = matchWeight V H Z := by
  have he : survivingEdges (mapFamily e H) (Z.map e) = mapFamily e (survivingEdges H Z) := by
    simp only [survivingEdges, mapFamily, filter_map]
    congr 1
    exact filter_congr fun A _ => disjoint_map e
  rw [matchWeight, ← map_sdiff, he, matching_card_map]; rfl

-- A hypergraph of triples supported on V is literally an image of a hypergraph on Fin |V|.
private lemma triple_relabel {α : Type*} (V : Finset α) {l : ℕ} (hV : V.card = l)
    (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3) :
    ∃ (e : Fin l ↪ α) (J : Finset (Finset (Fin l))), univ.map e = V ∧ mapFamily e J = H ∧
      J ⊆ (univ : Finset (Fin l)).powersetCard 3 := by
  classical
  let eqv : Fin l ≃ ↥V := (Fintype.equivFinOfCardEq (by simpa using hV)).symm
  let e := eqv.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  have he : univ.map e = V := by
    ext x
    exact ⟨fun h => by obtain ⟨i, _, rfl⟩ := mem_map.mp h; exact (eqv i).prop,
      fun h => mem_map.mpr ⟨eqv.symm ⟨x, h⟩, mem_univ _,
        congrArg Subtype.val (eqv.apply_symm_apply _)⟩⟩
  let J := ((univ : Finset (Fin l)).powersetCard 3).filter (fun B => B.map e ∈ H)
  refine ⟨e, J, he, ?_, filter_subset _ _⟩
  ext A
  rw [mem_mapFamily]
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact (mem_filter.mp hB).2
  · intro hA
    obtain ⟨hAV, ha⟩ := mem_powersetCard.mp (hH hA)
    let B := univ.filter fun i => e i ∈ A
    have hB : B.map e = A := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i, _, hi⟩ := mem_map.mp (he.symm.subset (hAV hx))
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi.symm ▸ hx⟩, hi⟩
    exact ⟨B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [← ha, ← hB, card_map]⟩,
      hB.symm ▸ hA⟩, hB⟩

end

/-! ## Weight stability on a residual ground set -/

section
open Finset Real

/-- **Stability of edge weights on a finite ground set.** Let a nonempty family of triples on $3n$
vertices have $n>0$, matching count $\Phi>0$, $m$ edges, and pair codegrees at most $\kappa$. Put
$D=m/n$. If $\log\Phi\ge n\log D-2n-na$, the square of $\sum_{e\in H}|\Phi(H-e)/(n\Phi)-1/m|$ is
at most $2(\pi+3)(a+(\pi+2+2\log n)/n)+2(\pi+2)(e^{\pi+3}-1)\sqrt{3\kappa/D}$. Here $H-e$ deletes
the vertices of $e$.

Source: [J. Kahn, *Asymptotics for Shamir's problem* (Section 8, (76)–(79))][kahn2023shamir]
uses entropy to establish asymptotic weight stability. The finite squared-deviation bound and its
explicit constants are derived here. -/
lemma edge_stability_on {α : Type*} [DecidableEq α] (V : Finset α) {n : ℕ} (hn : 0 < n)
    (hV : V.card = 3 * n) (H : Finset (Finset α)) (hH : H ⊆ V.powersetCard 3) (hh : H.Nonempty)
    (hP : (matchings V H).Nonempty) (κ : ℕ)
    (hk : ∀ Q : Finset α, Q.card = 2 → (H.filter (Q ⊆ ·)).card ≤ κ) (a : ℝ)
    (hA : n * log (H.card / (n : ℝ)) - 2 * n - n * a ≤ log (matchings V H).card) :
    (∑ e ∈ H, |(matchWeight V H e : ℝ) / (n * (matchings V H).card : ℝ) -
      (H.card : ℝ)⁻¹|) ^ 2 ≤ 2 * ((π + 3) * (a + (π + 2 + 2 * log n) / n) +
        (π + 2) * (exp (π + 3) - 1) * √(3 * n * (κ : ℝ) / H.card)) := by
  obtain ⟨e, J, he, hJ, ht⟩ := triple_relabel V hV H hH
  have hcard : J.card = H.card := by rw [← hJ, mapFamily, card_map]
  have hΦ := matching_card_map e univ J
  rw [he, hJ] at hΦ
  have hw (Z : Finset (Vertex n)) : matchWeight V H (Z.map e) = matchWeight univ J Z := by
    rw [← he, ← hJ, matchWeight_map]
  have hkJ (Q : Finset (Vertex n)) (hq : Q.card = 2) : (J.filter (Q ⊆ ·)).card ≤ κ := by
    have h := hk (Q.map e) (by rwa [card_map])
    rw [← hJ, mapFamily, filter_map, card_map] at h
    have hfilter : J.filter (fun z => Q ⊆ z) = J.filter ((fun a => Q.map e ⊆ a) ∘
        (mapEmbedding e).toEmbedding) := filter_congr (fun z _ => map_subset_map.symm)
    rwa [hfilter]
  have h := edge_weight_stability hn J (card_pos.mp (hcard ▸ card_pos.mpr hh))
    (fun Z hZ => (mem_powersetCard.mp (ht hZ)).2) (card_pos.mp (hΦ ▸ card_pos.mpr hP)) κ hkJ a
    (by rwa [hcard, ← hΦ])
  rw [hcard, ← hΦ] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  conv_lhs =>
    enter [1]
    rw [← hJ, mapFamily]
  rw [sum_map]
  exact sum_congr rfl fun Z _ => hw Z ▸ rfl

end

end MathlibExt.Combinatorics.Shamir
