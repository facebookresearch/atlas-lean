/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ProfileMoment
public import MathlibExt.Combinatorics.Erdos625.Orientation
import Mathlib.Tactic

namespace SimpleGraph

open Finset Real

private noncomputable abbrev prob {Ω : Type*} (q : Ω → Prop) : ℝ :=
  Nat.card {x // q x} / (Nat.card Ω : ℝ)

private theorem prob_mono {Ω : Type*} [Finite Ω] {p q : Ω → Prop} (h : ∀ x, p x → q x) :
    prob p ≤ prob q := by
  let f (x : Subtype p) : Subtype q := ⟨x.val, h x.val x.property⟩
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.card_le_card_of_injective f
          (fun _ _ he => Subtype.ext (Subtype.mk.inj he)))
    (Nat.cast_nonneg _)

private theorem prob_exists_le {Ω ι : Type*} [Finite Ω] [Fintype ι] (q : ι → Ω → Prop) :
    prob (fun x => ∃ i, q i x) ≤ ∑ i, prob (q i) := by
  classical
  let f (x : {x // ∃ i, q i x}) : Σ i, {x // q i x} :=
    ⟨x.property.choose, x.val, x.property.choose_spec⟩
  have hi : Function.Injective f := fun x y h => Subtype.ext
    (congrArg (fun v : Σ i, {x // q i x} => v.2.val) h)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sigma] at hc
  simp only [prob, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hc

variable {V : Type*} [DecidableEq V]

/-- **Two-block independence witness.** For a finite block family $P$, graph $G$, and natural
threshold $b$, take distinct $A,B\in P$ and subsets $S\subseteq A$, $U\subseteq B$. A witness
has $|S|,|U|\ge2$, $|S|+|U|\ge b$, and independent union $S\cup U$. No disjointness is
required: the sum may exceed the size of the union. For disjoint blocks the two sizes add
to $|S\cup U|$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The formula above defines the version used here. -/
@[expose] public def badTwoBlock (P : Finset (Finset V)) (b : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ ∃ S : Finset V, S ⊆ A ∧ ∃ U : Finset V, U ⊆ B ∧
    2 ≤ S.card ∧ 2 ≤ U.card ∧ b ≤ S.card + U.card ∧ G.IsIndepSet (S ∪ U : Finset V)

private abbrev cond (P : Finset (Finset V)) := {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S}
private abbrev anchors (P : Finset (Finset V)) (l : ℕ) := Σ A : P, A.val.powersetCard l
private abbrev rect (P : Finset (Finset V)) (l r : ℕ) (G : SimpleGraph V) :=
  ∃ i : anchors P l × anchors P r, i.1.1.val ≠ i.2.1.val ∧
    G.IsIndepSet (i.1.2.val ∪ i.2.2.val : Finset V)

omit [DecidableEq V] in
private theorem anchor_card {P : Finset (Finset V)} {a : ℕ} (hs : ∀ A ∈ P, A.card ≤ a) (l : ℕ) :
    Fintype.card (anchors P l) ≤ P.card * a.choose l := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : P, a.choose l := sum_le_sum fun A _ => by
      rw [Fintype.card_coe, card_powersetCard]; exact Nat.choose_le_choose _ (hs A.val A.property)
    _ = _ := by simp

private theorem rectangle_mass [Finite V] {P : Finset (Finset V)} {a : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, A.card ≤ a) (l r : ℕ) :
    prob (fun G : cond P => rect P l r G.val) ≤
      P.card ^ 2 * (a.choose l : ℝ) * a.choose r / 2 ^ (l * r) := by
  classical
  let W := anchors P l × anchors P r
  let q (i : W) (G : cond P) := i.1.1.val ≠ i.2.1.val ∧
    G.val.IsIndepSet (i.1.2.val ∪ i.2.2.val : Finset V)
  have hterm (i : W) : prob (q i) ≤ ((2 : ℝ) ^ (l * r))⁻¹ := by
    by_cases h : i.1.1.val = i.2.1.val
    · have hem : IsEmpty (Subtype (q i)) := ⟨fun x => x.property.1 h⟩
      rw [prob, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]; positivity
    · obtain ⟨hx, hc⟩ := mem_powersetCard.mp i.1.2.property
      obtain ⟨hy, hd'⟩ := mem_powersetCard.mp i.2.2.property
      have he := conditional_two_block_independent P hd i.1.1.property i.2.1.property h hx hy
      rw [hc, hd'] at he
      refine (prob_mono (q := fun G : cond P => G.val.IsIndepSet
        (i.1.2.val ∪ i.2.2.val : Finset V)) (fun _ hq => hq.2)).trans_eq ?_
      convert! he
  have hc : Fintype.card W ≤ (P.card * a.choose l) * (P.card * a.choose r) := by
    change Fintype.card (anchors P l × anchors P r) ≤ _
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (anchor_card hs l) (anchor_card hs r)
  calc
    _ ≤ ∑ i : W, prob (q i) := prob_exists_le q
    _ ≤ ∑ _ : W, ((2 : ℝ) ^ (l * r))⁻¹ := sum_le_sum fun i _ => hterm i
    _ = (Fintype.card W : ℝ) * ((2 : ℝ) ^ (l * r))⁻¹ := by simp
    _ ≤ (((P.card * a.choose l) * (P.card * a.choose r) : ℕ) : ℝ) * ((2 : ℝ) ^ (l * r))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by push_cast; ring

private theorem trim {P : Finset (Finset V)} {A B S U : Finset V} {G : SimpleGraph V}
    (hA : A ∈ P) (hB : B ∈ P) (hne : A ≠ B) (hS : S ⊆ A) (hU : U ⊆ B)
    (h : G.IsIndepSet (S ∪ U : Finset V)) {l r : ℕ} (hl : l ≤ S.card) (hr : r ≤ U.card) :
    rect P l r G := by
  obtain ⟨S', hs, hc⟩ := exists_subset_card_eq hl
  obtain ⟨U', hu, hc'⟩ := exists_subset_card_eq hr
  refine ⟨⟨⟨⟨A, hA⟩, ⟨S', mem_powersetCard.mpr ⟨hs.trans hS, hc⟩⟩⟩,
    ⟨⟨B, hB⟩, ⟨U', mem_powersetCard.mpr ⟨hu.trans hU, hc'⟩⟩⟩⟩, hne, ?_⟩
  have hsub := union_subset_union hs hu
  exact fun _ hx _ hy hne => h (hsub hx) (hsub hy) hne

private theorem two_cases {P : Finset (Finset V)} {b a : ℕ} {G : SimpleGraph V}
    (ha : 112 ≤ a) (hb : a - a / 16 ≤ b) (h : badTwoBlock P b G) :
    rect P 2 (a - a / 8) G ∨ rect P 8 (a / 3) G := by
  obtain ⟨A, hA, B, hB, hne, S, hs, U, hu, h₂, h₂', hsize, hSU⟩ := h
  have hUS : G.IsIndepSet (U ∪ S : Finset V) := union_comm S U ▸ hSU
  by_cases hsmall : min S.card U.card < 8
  · left
    rcases le_total S.card U.card with h | h
    · exact trim hA hB hne hs hu hSU h₂ (by omega)
    · exact trim hB hA hne.symm hu hs hUS h₂' (by omega)
  · right
    rcases le_total S.card U.card with h | h
    · exact trim hA hB hne hs hu hSU (by omega) (by omega)
    · exact trim hB hA hne.symm hu hs hUS (by omega) (by omega)

private theorem left_weight (a : ℕ) :
    (a.choose (a - a / 8) : ℝ) / 2 ^ (2 * (a - a / 8)) ≤ 1 / 2 ^ (a + a / 8) := by
  let y := a - a / 8
  have hy : y ≤ a := Nat.sub_le _ _
  have hb : 4 ^ y * a.choose y ≤ 5 ^ a := by
    have he := add_pow (4 : ℕ) 1 a
    have ht := single_le_sum (s := range (a + 1)) (f := fun i => 4^i * 1^(a-i) * a.choose i)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hy))
    simp only [Nat.cast_id] at he
    rw [← he] at ht; simpa using ht
  have h5 : 5 ^ a * 2 ^ (a + a / 8) ≤ 16 ^ y := by
    apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).mp
    rw [mul_pow, ← pow_mul 5, mul_comm a 8, pow_mul 5, ← pow_mul 2]
    calc
      _ ≤ (2 ^ 19) ^ a * 2 ^ ((a + a / 8) * 8) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 5 ^ 8 ≤ 2 ^ 19) a)
      _ = 2 ^ (19 * a + (a + a / 8) * 8) := by rw [← pow_mul, pow_add]
      _ ≤ 2 ^ (4 * (y * 8)) := Nat.pow_le_pow_right (by decide) (by dsimp [y]; omega)
      _ = (16 ^ y) ^ 8 := by rw [pow_mul, pow_mul]; norm_num
  have hh : 4 ^ y * (a.choose y * 2 ^ (a + a / 8)) ≤ 4 ^ y * 2 ^ (2 * y) := calc
    _ = (4 ^ y * a.choose y) * 2 ^ (a + a / 8) := by ring
    _ ≤ 5 ^ a * 2 ^ (a + a / 8) := Nat.mul_le_mul_right _ hb
    _ ≤ 16 ^ y := h5
    _ = _ := by rw [pow_mul, ← mul_pow]; norm_num
  have hc := Nat.le_of_mul_le_mul_left hh (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simpa only [one_mul] using (show (a.choose y : ℝ) * 2 ^ (a + a / 8) ≤ 2 ^ (2 * y) by
    exact_mod_cast hc)

private theorem right_weight {a : ℕ} (ha : 112 ≤ a) :
    (a.choose (a / 3) : ℝ) / 2 ^ (8 * (a / 3)) ≤ 1 / 2 ^ (a + a / 8) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ (a + a / 8)) (Nat.choose_le_two_pow a (a / 3))).trans
    (show 2 ^ a * 2 ^ (a + a / 8) ≤ 2 ^ (8 * (a / 3)) by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))

/-- **Conditional bound for an improperly split two-block independent set.** Let $P$ consist of
pairwise disjoint blocks of at most $a$ vertices on a finite vertex set, with $a\ge112$. Condition
a uniformly random simple graph on all blocks being independent. Let $b\ge a-\lfloor a/16\rfloor$.
The probability of an independent set of size at least $b$ in the union of two distinct blocks,
using at least two vertices of each, is at most
$2|P|^2a^8/2^{a+\lfloor a/8\rfloor}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2)][heckelPanagiotou2024],
for the tests on independent color classes.
The size-sum formulation and its finite bound are developed here.
This bound uses two or eight anchor vertices in the smaller intersection. -/
public theorem conditional_two_block_error [Finite V] {P : Finset (Finset V)} {a b : ℕ}
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ A ∈ P, A.card ≤ a) (ha : 112 ≤ a)
    (hb : a - a / 16 ≤ b) :
    let I := {G : SimpleGraph V // ∀ A ∈ P, G.IsIndepSet A}
    (Nat.card {G : I // badTwoBlock P b G.val} : ℝ) / Nat.card I ≤
      2 * P.card ^ 2 * (a : ℝ)^8 / 2 ^ (a + a / 8) := by
  intro I
  let q (bit : Bool) (G : I) := if bit then rect P 2 (a - a / 8) G.val else rect P 8 (a / 3) G.val
  have hsub (G : I) (h : badTwoBlock P b G.val) : ∃ bit, q bit G := by
    rcases two_cases ha hb h with hh | hh
    · exact ⟨true, by simpa [q] using hh⟩
    · exact ⟨false, by simpa [q] using hh⟩
  have hsmall (l y : ℕ) (hl : l ≤ 8)
      (hy : (a.choose y : ℝ) / 2 ^ (l * y) ≤ 1 / 2 ^ (a + a / 8)) :
      prob (fun G : I => rect P l y G.val) ≤ P.card ^ 2 * (a : ℝ)^8 / 2 ^ (a + a / 8) := by
    refine (rectangle_mass hd hs l y).trans ?_
    have hC : (a.choose l : ℝ) ≤ (a : ℝ)^8 := by
      exact_mod_cast (Nat.choose_le_pow a l).trans (Nat.pow_le_pow_right (by omega : 0 < a) hl)
    rw [mul_div_assoc]
    calc
      _ ≤ (P.card ^ 2 * (a : ℝ)^8) * (1 / 2 ^ (a + a / 8)) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ bit : Bool, prob (q bit) := (prob_mono hsub).trans (prob_exists_le q)
    _ ≤ _ := by
      rw [Fintype.sum_bool]
      have h1 := hsmall 2 (a - a / 8) (by decide) (left_weight a)
      have h2 := hsmall 8 (a / 3) le_rfl (right_weight ha)
      change prob (fun G : I => rect P 2 (a - a / 8) G.val) +
        prob (fun G : I => rect P 8 (a / 3) G.val) ≤ _
      exact (add_le_add h1 h2).trans_eq (by ring)

end SimpleGraph
