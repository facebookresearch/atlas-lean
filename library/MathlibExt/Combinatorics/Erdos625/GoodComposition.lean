/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.LayerDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Filter Real Topology

private abbrev Γ (n : ℕ) := SimpleGraph (Fin n)
private abbrev Blocks (n : ℕ) := Finset (Finset (Fin n))
private abbrev plant {n : ℕ} (P : Blocks n) := {G : Γ n // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
private abbrev z {n : ℕ} (P : Blocks n) (W : Finset (Fin n)) :=
  (P.filter (fun A => (A ∩ W).Nonempty)).card
private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊
private noncomputable abbrev freq {Ω : Type*} (p : Ω → Prop) :=
  (Nat.card {x // p x} : ℝ) / Nat.card Ω

/-- **Conditional probability of intermediate composition.** For a family $P$ on $n$ vertices
and size bounds $b,a$, condition the uniform graph on every block in $P$ being homogeneous. This
is the conditional probability of a clique or independent set of size $b\le u\le a$ meeting $z$
blocks with $3\le z$ and $z+2(a-u)+2\le u$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public noncomputable def intermediateTail {n : ℕ} (P : Finset (Finset (Fin n)))
    (b a : ℕ) : ℝ :=
  let I := {G : SimpleGraph (Fin n) // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
  (Nat.card {G : I // ∃ W ∈ intermediateTests P b a, G.val.IsIndepSet W ∨ G.val.IsClique W} : ℝ) /
    Nat.card I

private theorem outside_pair {n : ℕ} {P : Blocks n} {W A : Finset (Fin n)}
    (hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (hA : A ∈ P) (hz : 3 ≤ z P W) :
    2 ≤ (W \ A).card := by
  let T := P.filter (fun B => (B ∩ W).Nonempty)
  have ht : 3 ≤ T.card := hz
  have h2 : 1 < (T.erase A).card := by
    by_cases ha : A ∈ T
    · rw [card_erase_of_mem ha]; omega
    · simpa only [erase_eq_of_notMem ha] using (show 1 < T.card by omega)
  obtain ⟨B, hB, C, hC, hBC⟩ := one_lt_card.mp h2
  obtain ⟨hBA, hB⟩ := mem_erase.mp hB
  obtain ⟨hCA, hC⟩ := mem_erase.mp hC
  obtain ⟨hb, x, hx⟩ := mem_filter.mp hB
  obtain ⟨hc, y, hy⟩ := mem_filter.mp hC
  obtain ⟨hxb, hxw⟩ := mem_inter.mp hx
  obtain ⟨hyc, hyw⟩ := mem_inter.mp hy
  exact one_lt_card.mpr ⟨x, mem_sdiff.mpr ⟨hxw, Finset.disjoint_left.mp (hd hb hA hBA) hxb⟩, y,
    mem_sdiff.mpr ⟨hyw, Finset.disjoint_left.mp (hd hc hA hCA) hyc⟩,
    fun e => Finset.disjoint_left.mp (hd hb hc hBC) hxb (show x ∈ C from e ▸ hyc)⟩

private noncomputable abbrev wt {n : ℕ} (P : Blocks n) (W : Finset (Fin n)) : ℝ :=
  (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2

private def mild {n : ℕ} (P : Blocks n) (a : ℕ) (W : Finset (Fin n)) :=
  ∀ A ∈ P, (A ∩ W).card ≤ a - a / 32

open scoped Classical in
private noncomputable def light {n : ℕ} (P : Blocks n) (b a : ℕ) :=
  (intermediateTests P b a).filter (mild P a)

private theorem light_spec {n b a : ℕ} {P : Blocks n} {W : Finset (Fin n)}
    (hW : W ∈ light P b a) : b ≤ W.card ∧ W.card ≤ a ∧ 3 ≤ z P W ∧
      z P W + 2 * (a - W.card) + 2 ≤ W.card ∧ mild P a W := by
  classical
  obtain ⟨hi, hm⟩ := mem_filter.mp hW
  obtain ⟨_, hl, hu, hz, hbad⟩ := mem_filter.mp hi
  exact ⟨hl, hu, hz, hbad, hm⟩

private theorem cover_cases {n a b : ℕ} (P : Blocks n)
    (hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (G : plant P) :
    (∃ W ∈ intermediateTests P b a, G.val.IsIndepSet W ∨ G.val.IsClique W) →
      (largeIntersectionPair P (a - a / 32) G.val ∨ largeIntersectionPair P (a - a / 32) G.valᶜ) ∨
      ∃ W ∈ light P b a, G.val.IsIndepSet W ∨ G.val.IsClique W := by
  classical
  rintro ⟨W, hW, hG⟩
  by_cases h : mild P a W
  · exact Or.inr ⟨W, mem_filter.mpr ⟨hW, h⟩, hG⟩
  · unfold mild at h; push Not at h
    obtain ⟨A, hA, hlarge⟩ := h
    have htwo := outside_pair hd hA (W := W) (mem_filter.mp hW).2.2.2.1
    left
    rcases hG with hG | hG
    · exact Or.inl ⟨A, hA, W, hlarge.le, htwo, hG⟩
    · exact Or.inr ⟨A, hA, W, hlarge.le, htwo, by simpa only [isIndepSet_compl] using hG⟩

private theorem light_total {n a b : ℕ} (P : Blocks n)
    (hd : (P : Set (Finset (Fin n))).PairwiseDisjoint id) (hs : ∀ B ∈ P, B.card ≤ a)
    (hcover : P.biUnion id = univ) (ha : 1024 ≤ a) (hc : P.card ≤ 2 ^ a)
    (hb : a - a / 128 ≤ b) {e : ℝ} (he : 0 ≤ e) (hpow : ((2 : ℝ) ^ a)⁻¹ ≤ e)
    (hdense : ∀ u t : ℕ, b ≤ u → u ≤ a → 0 < t → a ≤ 2048 * t → t + 2 * (a - u) + 2 ≤ u →
      (n.choose t : ℝ) * (t * a).choose (u - t) *
        (2 ^ (u - t + 1).choose 2 / 2 ^ u.choose 2) ≤ e) :
    (∑ W ∈ light P b a, wt P W) ≤ ((a : ℝ) + 1)^2 * e := by
  classical
  let F := light P b a
  let ix (W : Finset (Fin n)) := (W.card, z P W)
  let I := range (a + 1) ×ˢ range (a + 1)
  have hm (W : Finset (Fin n)) (hW : W ∈ F) : ix W ∈ I := by
    obtain ⟨_, hu, _, hz, _⟩ := light_spec hW
    exact mem_product.mpr ⟨mem_range.mpr (by change W.card < a + 1; omega),
      mem_range.mpr (by change z P W < a + 1; omega)⟩
  have hbnd (i : ℕ × ℕ) (hi : i ∈ I) : (∑ W ∈ F with ix W = i, wt P W) ≤ e := by
    let L := F.filter (fun W => ix W = i)
    by_cases hL : L.Nonempty
    · obtain ⟨W, hW⟩ := hL
      have spec (S : Finset (Fin n)) (hS : S ∈ L) := light_spec (mem_filter.mp hS).1
      have idx (S : Finset (Fin n)) (hS : S ∈ L) : S.card = i.1 ∧ z P S = i.2 :=
        ⟨congrArg Prod.fst (mem_filter.mp hS).2, congrArg Prod.snd (mem_filter.mp hS).2⟩
      have hsub (S : Finset (Fin n)) : S ⊆ P.biUnion id := hcover ▸ subset_univ _
      by_cases hsmall : 2048 * i.2 ≤ a
      · apply le_trans (sparse_layer_weight P L hd hs ha hc hsmall _) hpow
        intro S hS
        exact ⟨hsub S, hb.trans (spec S hS).1, (idx S hS).2, (spec S hS).2.2.2.2⟩
      · have hc' := composition_layer_weight P L hd hs (fun S hS =>
          ⟨hsub S, (idx S hS).1, (idx S hS).2⟩)
        obtain ⟨hbu, hua, hz, hbad, _⟩ := spec W hW
        rw [(idx W hW).1] at hbu hua hbad
        rw [(idx W hW).2] at hz hbad
        rw [Fintype.card_fin] at hc'
        exact hc'.trans (hdense _ _ hbu hua (by omega) (by omega) hbad)
    · change L.sum (wt P) ≤ e
      simpa only [Finset.not_nonempty_iff_eq_empty.mp hL, sum_empty] using he
  rw [← sum_fiberwise_of_maps_to hm (wt P)]
  apply (sum_le_sum hbnd).trans_eq
  simp [I, pow_two, mul_assoc]

private theorem freq_split {Ω : Type*} [Finite Ω] (t p q : Ω → Prop)
    (h : ∀ x, t x → p x ∨ q x) : freq t ≤ freq p + freq q := by
  classical
  let instΩ := Fintype.ofFinite Ω
  let f (x : Subtype t) : {x // p x ∨ q x} := ⟨x.val, h x.val x.property⟩
  have hc := Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (Subtype.mk.inj he))
  have hs : Nat.card {x // p x ∨ q x} ≤ Nat.card (Subtype p) + Nat.card (Subtype q) := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_or p q
  unfold freq
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc.trans hs) (Nat.cast_nonneg _)

private theorem scale_bounds : ∀ᶠ n : ℕ in atTop, n ≤ 2 ^ aN n ∧
    ((aN n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
  let D := 2 * (2 / log 2) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  have hpoly := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 8)).const_mul_left (D ^ 2)).eventuallyLE
  filter_upwards [alpha_lower_nineteen_twentieths, hscale, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpoly] with n hlo hs hn hpoly
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have he : 19 / 20 * (2 / log 2) * log n * log 2 = 19 / 10 * log n := by field_simp; ring
  have hlog := mul_le_mul_of_nonneg_right hlo h2.le
  rw [he] at hlog
  have hN : (n : ℝ) ≤ (2 : ℝ) ^ aN n := by
    rw [← log_le_log_iff hn0 (by positivity), log_pow]
    linarith only [hlog, log_natCast_nonneg n]
  have hu : (aN n : ℝ) + 1 ≤ D * log n := by
    dsimp only [D]; nlinarith only [hs.2.2.2.2, hs.2.1]
  change ‖D ^ 2 * (log n) ^ (2 : ℝ)‖ ≤ ‖(n : ℝ) ^ (1/8 : ℝ)‖ at hpoly
  rw [show (log n) ^ (2 : ℝ) = (log n) ^ (2 : ℕ) from rpow_natCast ..,
    norm_eq_abs, abs_of_nonneg (by positivity), norm_eq_abs,
    abs_of_nonneg (rpow_nonneg hn0.le _), ← mul_pow] at hpoly
  exact ⟨by exact_mod_cast hN, (pow_le_pow_left₀ (by positivity) hu 2).trans hpoly⟩

/-- **Intermediate compositions are rare under homogeneous planting.** On $n$ labeled vertices
put $a=\lfloor\alpha_0(n)\rfloor$ and $w=\lceil8\sqrt{\log n}\rceil$. For every partition
$P$ into blocks of sizes in $[2,a]$, condition the uniform graph on all blocks being homogeneous.
For all large $n$, uniformly in $P$, the probability of a homogeneous $u$-set with
$a-w\le u\le a$ meeting $z$ blocks with $3\le z\le u-2(a-u)-2$ is at most $10n^{-1/16}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here the forbidden compositions are treated for homogeneous blocks. -/
public theorem intermediate_tail_bound : ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    ∀ P : Finset (Finset (Fin n)), (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.biUnion id = univ → P.card ≤ n → (∀ S ∈ P, 2 ≤ S.card ∧ S.card ≤ a) →
      intermediateTail P (a - retainedWidth n) a ≤ 10 * (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
  filter_upwards [dominant_intersection_rare, dense_layer_decay, scale_bounds,
    retainedWidth_sublinear (by norm_num : (0 : ℝ) < 128),
    alphaFloor_tendsto.eventually_ge_atTop 1024, eventually_ge_atTop 1]
    with n hdom hdec hsc hw ha hn
  intro a P hd hcover hc hs
  let b := a - retainedWidth n
  let l := a - a / 32
  let D (G : plant P) := largeIntersectionPair P l G.val ∨ largeIntersectionPair P l G.valᶜ
  let L (G : plant P) := ∃ W ∈ light P b a, G.val.IsIndepSet W ∨ G.val.IsClique W
  have hb : intermediateTail P b a ≤ freq D + freq L := freq_split _ D L (cover_cases P hd)
  have hd' : freq D ≤ 8 * (n : ℝ) ^ (-(1 / 16 : ℝ)) := hdom P hd hc hs
  have hl' := homogeneous_test_union_le P (light P b a) hd (fun S hS => (hs S hS).1)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw' : 128 * retainedWidth n ≤ a := by
    exact_mod_cast (show 128 * (retainedWidth n : ℝ) ≤ a by linarith only [hw])
  have hi : ((2 : ℝ) ^ a)⁻¹ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    apply (inv_anti₀ hn0 (show (n : ℝ) ≤ (2 : ℝ)^a by exact_mod_cast hsc.1)).trans
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hlight := light_total P hd (fun S hS => (hs S hS).2) hcover ha (hc.trans hsc.1)
    (show a - a / 128 ≤ b by dsimp only [b]; omega) (rpow_nonneg hn0.le _) hi (hdec · ·)
  have hm : ((a : ℝ) + 1) ^ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-(1 / 16 : ℝ)) := by
    apply (mul_le_mul_of_nonneg_right hsc.2 (rpow_nonneg hn0.le _)).trans
    rw [← rpow_add hn0]; exact rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hl : freq L ≤ 2 * (n : ℝ) ^ (-(1 / 16 : ℝ)) :=
    hl'.trans (mul_le_mul_of_nonneg_left (hlight.trans hm) (by norm_num))
  linarith only [hb, hd', hl]

end SimpleGraph.BoundedColoring
