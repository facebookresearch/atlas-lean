/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.TwoBlock
import MathlibExt.Combinatorics.Erdos625.OverlapBudget
import Mathlib.Tactic

namespace SimpleGraph

open Finset

variable {V : Type*} [DecidableEq V]

private abbrev touched (P : Finset (Finset V)) (W : Finset V) :=
  P.filter (fun A => (A ∩ W).Nonempty)

/-- **Test sets of intermediate block composition.** For a family of blocks $P$ on a finite
vertex set and natural numbers $b,a$, take all sets $W$ with $b\le u=|W|\le a$ that meet $z$ blocks,
where $3\le z$ and $z+2(a-u)+2\le u$. This definition does not impose a graph condition.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public def intermediateTests [Fintype V] (P : Finset (Finset V)) (b a : ℕ) :
    Finset (Finset V) :=
  univ.filter fun W : Finset V => let z := (P.filter (fun A => (A ∩ W).Nonempty)).card
    b ≤ W.card ∧ W.card ≤ a ∧ 3 ≤ z ∧ z + 2 * (a - W.card) + 2 ≤ W.card

private abbrev independentLaw (P : Finset (Finset V)) :=
  {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A}

open scoped Classical in
/-- **Conditional test-set first moment.** For a pairwise disjoint family of blocks $P$ and
any finite collection $F$ of test sets, condition the uniform graph on the blocks being
independent. The conditional expected number of independent members of $F$ is exactly
$\sum_{W\in F} 2^{\sum_{A\in P}\binom{|A\cap W|}{2}-\binom{|W|}{2}}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here finite occupancy counts are used to control the stated compositions. -/
public theorem conditional_test_mean [Fintype V] (P F : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) :
    let I := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A}
    (∑ G : I, (Nat.card {W : F // G.val.IsIndepSet W.val} : ℝ)) / Nat.card I =
      ∑ W ∈ F, (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2 := by
  classical
  intro I
  have hswap : (∑ G : I, Nat.card {W : F // G.val.IsIndepSet W.val}) =
      ∑ W : F, Nat.card {G : I // G.val.IsIndepSet W.val} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]; rw [sum_comm]
  rw [← Nat.cast_sum, hswap, Nat.cast_sum, Finset.sum_div]
  rw [← sum_coe_sort F (fun W => (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2)]
  apply sum_congr rfl
  intro W hW
  convert! conditional_test_independent P hd W.val

open scoped Classical in
/-- **Multiblock union bound under homogeneous planting.** Let $P$ be pairwise disjoint blocks
of size at least two on a finite vertex set. For any collection $F$ of test sets, conditional on
each block of $P$ being independent or complete, the probability that some $W\in F$ is a clique
or independent set is at most $2\sum_{W\in F}2^{\sum_{A\in P}\binom{|A\cap W|}2-\binom{|W|}2}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here finite occupancy counts are used to control the stated compositions. -/
public theorem homogeneous_test_union_le [Finite V] (P F : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, 2 ≤ A.card) :
    let C := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
    (Nat.card {G : C // ∃ W ∈ F, G.val.IsIndepSet W ∨ G.val.IsClique W} : ℝ) / Nat.card C ≤
      2 * ∑ W ∈ F, (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2 := by
  classical
  let instV := Fintype.ofFinite V
  intro C
  let I := independentLaw P
  let q (G : SimpleGraph V) := ∃ W ∈ F, G.IsIndepSet W
  have hdown (G H : SimpleGraph V) (h : G ≤ H) (hh : q H) : q G := by
    obtain ⟨W, hW, hI⟩ := hh
    exact ⟨W, hW, fun _ hx _ hy hne he => hI hx hy hne (h he)⟩
  have he (G : C) : (∃ W ∈ F, G.val.IsIndepSet W ∨ G.val.IsClique W) ↔ q G.val ∨ q G.valᶜ := by
    simp only [q, isIndepSet_compl]; aesop
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  apply (conditional_bad_homogeneous_le P hd hs q hdown).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← conditional_test_mean P F hd]
  let inc (x : {G : I // q G.val}) : Σ G : I, {W : F // G.val.IsIndepSet W.val} :=
    ⟨x.val, ⟨x.property.choose, x.property.choose_spec.1⟩, x.property.choose_spec.2⟩
  have hc := Nat.card_le_card_of_injective inc
    (fun x y h => Subtype.ext (congrArg Sigma.fst h))
  rw [Nat.card_sigma] at hc
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

private theorem transversal (P : Finset (Finset V)) (W : Finset V)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) :
    ∃ R ⊆ W, R.card = (touched P W).card ∧ touched P R = touched P W := by
  classical
  let F := touched P W
  let f (A : F) : V := ((mem_filter.mp A.property).2 : (A.val ∩ W).Nonempty).choose
  have hv (A : F) : f A ∈ A.val ∩ W := (mem_filter.mp A.property).2.choose_spec
  have hinj : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    by_contra hne
    have hdis := hd (mem_filter.mp A.property).1 (mem_filter.mp B.property).1 hne
    have hfB : f A ∈ B.val := he ▸ (mem_inter.mp (hv B)).1
    exact Finset.disjoint_left.mp hdis (mem_inter.mp (hv A)).1 hfB
  let R := univ.image f
  have hsub : R ⊆ W := by
    intro x hx; obtain ⟨A, _, rfl⟩ := mem_image.mp hx; exact (mem_inter.mp (hv A)).2
  refine ⟨R, hsub, ?_, ?_⟩
  · simp [R, card_image_of_injective _ hinj, F]
  · ext A
    constructor
    · rintro ha; obtain ⟨hA, x, hx⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hA, x, mem_inter.mpr ⟨(mem_inter.mp hx).1, hsub (mem_inter.mp hx).2⟩⟩
    · intro ha
      let U : F := ⟨A, ha⟩
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1, f U,
        mem_inter.mpr ⟨(mem_inter.mp (hv U)).1, mem_image_of_mem f (mem_univ U)⟩⟩

private abbrev envelope (P : Finset (Finset V)) (R : Finset V) := (touched P R).biUnion id

private theorem envelope_card {P : Finset (Finset V)} (R : Finset V) {a : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, A.card ≤ a) :
    (envelope P R).card ≤ R.card * a := by
  obtain ⟨B, hB, hc, _⟩ := transversal P R hd
  have hle := (hc ▸ card_le_card hB : (touched P R).card ≤ R.card)
  have h := (touched P R).sum_le_card_nsmul Finset.card a (fun A hA => hs A (mem_filter.mp hA).1)
  exact card_biUnion_le.trans (h.trans (Nat.mul_le_mul_right _ hle))

private theorem contained {P : Finset (Finset V)} {W : Finset V} (h : W ⊆ P.biUnion id) :
    W ⊆ envelope P W := by
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp (h hx)
  exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, x, mem_inter.mpr ⟨hxA, hx⟩⟩, hxA⟩

private abbrev codes [Fintype V] (P : Finset (Finset V)) (u z : ℕ) :=
  Σ R : (univ : Finset V).powersetCard z, (envelope P R.val).powersetCard (u - z)

private theorem count_layer [Fintype V] (P F : Finset (Finset V)) {a u z : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, A.card ≤ a)
    (hF : ∀ W ∈ F, W ⊆ P.biUnion id ∧ W.card = u ∧ (touched P W).card = z) :
    F.card ≤ (Fintype.card V).choose z * (z * a).choose (u - z) := by
  classical
  choose R hsub hcard htouch using fun W : F => transversal P W.val hd
  have hR (W : F) : R W ∈ (univ : Finset V).powersetCard z :=
    mem_powersetCard.mpr ⟨subset_univ _, (hcard W).trans (hF _ W.property).2.2⟩
  have hD (W : F) : W.val \ R W ∈ (envelope P (R W)).powersetCard (u - z) := by
    apply mem_powersetCard.mpr
    constructor
    · change _ ⊆ (touched P (R W)).biUnion id
      rw [htouch]; exact sdiff_subset.trans (contained (hF _ W.property).1)
    · rw [card_sdiff_of_subset (hsub W), (hF _ W.property).2.1, (mem_powersetCard.mp (hR W)).2]
  let encode (W : F) : codes P u z := ⟨⟨R W, hR W⟩, W.val \ R W, hD W⟩
  let decode (c : codes P u z) := c.1.val ∪ c.2.val
  have hrecover (W : F) : decode (encode W) = W.val := union_sdiff_of_subset (hsub W)
  have hinj : Function.Injective encode := by
    intro W W' he
    exact Subtype.ext ((hrecover W).symm.trans ((congrArg decode he).trans (hrecover W')))
  have hbound := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe, Fintype.card_sigma] at hbound
  refine hbound.trans ?_
  calc
    _ ≤ ∑ _ : (univ : Finset V).powersetCard z, (z * a).choose (u - z) := by
      refine sum_le_sum fun S _ => ?_
      rw [Fintype.card_coe, card_powersetCard]
      apply Nat.choose_le_choose
      simpa only [(mem_powersetCard.mp S.property).2] using envelope_card S.val hd hs
    _ = _ := by simp

/-- **Weight of sets meeting a prescribed number of blocks.** Let $P$ consist of pairwise
disjoint blocks of size at most $a$ on $n$ vertices. Let $F$ consist of covered $u$-sets meeting
exactly $z$ blocks and put $q=u-z$. In the uniform graph conditioned on the blocks being
independent, the expected number of independent members of $F$ is at most
$\binom nz\binom{za}q2^{\binom{q+1}2-\binom u2}$. Choose one representative per occupied block;
the other $q$ elements belong to the union of the blocks hit by those representatives.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here finite occupancy counts are used to control the stated compositions. -/
public theorem composition_layer_weight [Fintype V] (P F : Finset (Finset V)) {a u z : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, A.card ≤ a)
    (hF : ∀ W ∈ F, W ⊆ P.biUnion id ∧ W.card = u ∧
      (P.filter (fun A => (A ∩ W).Nonempty)).card = z) :
    (∑ W ∈ F, (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2) ≤
      (Fintype.card V).choose z * ((z * a).choose (u - z) : ℝ) *
        (2 ^ (u - z + 1).choose 2 / 2 ^ u.choose 2) := by
  have hc := count_layer P F hd hs hF
  have ht (W : Finset V) (hW : W ∈ F) := Finset.single_set_collision_budget W P hd
  have hpt (W : Finset V) (hW : W ∈ F) :
      (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2 ≤
        (2 : ℝ) ^ (u - z + 1).choose 2 / 2 ^ u.choose 2 := by
    obtain ⟨_, hu, hz⟩ := hF W hW
    have h := ht W hW
    rw [hu, hz] at h
    rw [hu]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)
  have he := Finset.sum_le_sum hpt
  simp only [sum_const, nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

private abbrev smallCodes (P : Finset (Finset V)) (z : ℕ) :=
  Σ U : P.powersetCard z, (U.val.biUnion id).powerset

private theorem container_count (P F : Finset (Finset V)) {a z : ℕ}
    (hs : ∀ A ∈ P, A.card ≤ a)
    (hF : ∀ W ∈ F, W ⊆ P.biUnion id ∧ (touched P W).card = z) :
    F.card ≤ P.card.choose z * 2 ^ (z * a) := by
  classical
  let enc (W : F) : smallCodes P z :=
    ⟨⟨touched P W.val, mem_powersetCard.mpr ⟨filter_subset .., (hF _ W.property).2⟩⟩,
      W.val, mem_powerset.mpr (contained (hF _ W.property).1)⟩
  have h1 := Fintype.card_le_of_injective enc (fun _ _ he => Subtype.ext
    (congrArg (fun s : smallCodes P z => s.2.val) he))
  rw [Fintype.card_coe, Fintype.card_sigma] at h1
  apply h1.trans
  calc
    _ ≤ ∑ _ : P.powersetCard z, 2 ^ (z * a) := by
      apply sum_le_sum
      intro U hU
      simp only [Fintype.card_coe, card_powerset]
      apply Nat.pow_le_pow_right (by decide)
      obtain ⟨hUsub, hUc⟩ := mem_powersetCard.mp U.property
      have h := U.val.sum_le_card_nsmul Finset.card a (fun B hB => hs B (hUsub hB))
      apply card_biUnion_le.trans
      change U.val.sum Finset.card ≤ z * a
      simpa only [hUc, nsmul_eq_mul, Nat.cast_id] using h
    _ = _ := by simp

private theorem edge_loss {P : Finset (Finset V)} {W : Finset V}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) {v : ℕ}
    (hm : ∀ A ∈ P, (A ∩ W).card ≤ v) :
    2 * (∑ A ∈ P, ((A ∩ W).card.choose 2 : ℝ)) ≤ (v - 1 : ℕ) * (W.card : ℝ) := by
  have hdis : (P : Set (Finset V)).PairwiseDisjoint (fun A => A ∩ W) :=
    fun A hA B hB h => (hd hA hB h).mono inter_subset_left inter_subset_left
  have hcard : (∑ A ∈ P, (A ∩ W).card) ≤ W.card := by
    rw [← card_biUnion hdis]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  rw [Finset.mul_sum]
  apply le_trans (sum_le_sum (g := fun A => ((v - 1 : ℕ) : ℝ) * (A ∩ W).card) ?_)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (Nat.cast_nonneg _)
  · intro A hA
    have hm' : (((A ∩ W).card : ℝ) - 1) ≤ ((v - 1 : ℕ) : ℝ) := by
      obtain rfl | hv := Nat.eq_zero_or_pos v
      · have he := Nat.le_zero.mp (hm A hA); simp [he]
      · rw [Nat.cast_sub hv, Nat.cast_one]; exact sub_le_sub_right (Nat.cast_le.mpr (hm A hA)) _
    rw [Nat.cast_choose_two]
    nlinarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) (A ∩ W).card)]

private theorem dispersed_saving (P : Finset (Finset V)) (W : Finset V) {a z : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (ha : 1024 ≤ a)
    (hu : a - a / 128 ≤ W.card) (hz : 2048 * z ≤ a)
    (hm : ∀ A ∈ P, (A ∩ W).card ≤ a - a / 32) :
    (∑ A ∈ P, (A ∩ W).card.choose 2) + 2 * a * z + a ≤ W.card.choose 2 := by
  let u := W.card
  let v := a - a / 32
  have hv : 1 ≤ v := by dsimp only [v]; omega
  have hv' : (128 : ℝ) * ((u : ℝ) - v) ≥ 2 * a := by
    rw [← Nat.cast_sub (by dsimp [u, v]; omega : v ≤ u)]
    exact_mod_cast (show 2 * a ≤ 128 * (u - v) by dsimp [u, v]; omega)
  have hu' : (a : ℝ) ≤ 2 * u := by exact_mod_cast (show a ≤ 2 * u by dsimp [u]; omega)
  have hz' : 2048 * (z : ℝ) ≤ a := by exact_mod_cast hz
  have ha' : (1024 : ℝ) ≤ a := by exact_mod_cast ha
  have hg := edge_loss hd hm
  rw [Nat.cast_sub hv, Nat.cast_one] at hg
  change _ ≤ ((v : ℝ) - 1) * u at hg
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
  rw [Nat.cast_choose_two ℝ W.card]
  change _ ≤ (u : ℝ) * (u - 1 : ℝ) / 2
  nlinarith only [hg, mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg (α := ℝ) u),
    mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ) a),
    mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) a)]

/-- **Lightly occupied blocks without a dominant intersection.** Suppose $P$ consists of at most
$2^a$ disjoint blocks, each of size at most $a$, with $a\ge1024$. Let $F$ be any family of covered
sets of size at least $a-\lfloor a/128\rfloor$, each meeting exactly $z\le a/2048$ blocks and
using at most $a-\lfloor a/32\rfloor$ vertices in any one block. Under independent planting the
sum of the test-set probabilities over $F$ is at most $2^{-a}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
Here finite occupancy counts are used to control the stated compositions. -/
public theorem sparse_layer_weight (P F : Finset (Finset V)) {a z : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, A.card ≤ a)
    (ha : 1024 ≤ a) (hc : P.card ≤ 2 ^ a) (hz : 2048 * z ≤ a)
    (hF : ∀ W ∈ F, W ⊆ P.biUnion id ∧ a - a / 128 ≤ W.card ∧
      (P.filter (fun A => (A ∩ W).Nonempty)).card = z ∧ ∀ A ∈ P, (A ∩ W).card ≤ a - a / 32) :
    (∑ W ∈ F, (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2) ≤
      ((2 : ℝ)^a)⁻¹ := by
  have he (W : Finset V) (hW : W ∈ F) := dispersed_saving P W hd ha (hF W hW).2.1 hz (hF W hW).2.2.2
  have hcount := container_count P F hs (fun W hW => ⟨(hF W hW).1, (hF W hW).2.2.1⟩)
  have hc' : F.card ≤ 2 ^ (2 * a * z) := by
    apply hcount.trans
    have hh := (Nat.choose_le_pow P.card z).trans (Nat.pow_le_pow_left hc z)
    apply (Nat.mul_le_mul_right _ hh).trans_eq
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hp (W : Finset V) (hW : W ∈ F) :
      (2 : ℝ) ^ (∑ A ∈ P, (A ∩ W).card.choose 2) / 2 ^ W.card.choose 2 ≤
        1 / 2 ^ (2 * a * z + a) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    simpa only [add_assoc] using he W hW
  have hsum := sum_le_sum hp
  simp only [sum_const, nsmul_eq_mul, mul_one_div] at hsum
  apply hsum.trans
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)

end SimpleGraph
