/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace SimpleGraph

variable {V : Type*} (P : Finset (Finset V))

-- All edges internal to at least one selected block.
private def mask (b : P → Bool) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ S : P, b S = true ∧ x ∈ S.val ∧ y ∈ S.val
  symm := ⟨fun _ _ ⟨hne, S, hS, hx, hy⟩ => ⟨hne.symm, S, hS, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev Blank := {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S}
private abbrev Mono := {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S}

-- Forget the edges inside the blocks. The untouched edge bits still specify
-- a graph on the original vertex set, with every prescribed block independent.
private def eraseInside (G : SimpleGraph V) : Blank P :=
  ⟨G \ mask P (fun _ => true), fun S hS _ hx _ hy hne hadj =>
    hadj.2 ⟨hne, ⟨S, hS⟩, rfl, hx, hy⟩⟩

open scoped Classical in
private noncomputable def signs (G : SimpleGraph V) (S : P) : Bool := decide (G.IsClique S.val)

private theorem reconstruct (G : Mono P) :
    (eraseInside P G.val).val ⊔ mask P (signs P G.val) = G.val := by
  classical
  ext x y
  constructor
  · rintro (h | ⟨hne, S, hS, hx, hy⟩)
    · exact h.1
    · exact (of_decide_eq_true hS : G.val.IsClique S.val) hx hy hne
  · intro h
    by_cases hc : (mask P (fun _ => true)).Adj x y
    · obtain ⟨hne, S, _, hx, hy⟩ := hc
      rcases G.property S.val S.property with hind | hcl
      · exact (hind hx hy hne h).elim
      · exact Or.inr ⟨hne, S, decide_eq_true hcl, hx, hy⟩
    · exact Or.inl ⟨h, hc⟩

private noncomputable def encode (G : Mono P) := (eraseInside P G.val, signs P G.val)

private theorem encode_injective : Function.Injective (encode P) := by
  intro G H he
  apply Subtype.ext
  rw [← reconstruct P G, ← reconstruct P H]
  exact congrArg (fun pair : Blank P × (P → Bool) => pair.1.val ⊔ mask P pair.2) he

-- The inequality permits overlapping blocks. In particular a block shared by
-- two partitions is counted only once when their block families are united.
private theorem card_homogeneous_le_pow_mul_independent [Finite V] (P : Finset (Finset V)) :
    Nat.card {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S} ≤
      2 ^ P.card * Nat.card {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S} := by
  classical
  have h := Nat.card_le_card_of_injective _ (encode_injective P)
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := ↥P), Fintype.card_coe, mul_comm] using h

-- On a block of a disjoint family the decoded graph has precisely its assigned sign.
private theorem decode_adj (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (G : Blank P) {b : P → Bool} (S : P) {x y : V} (hx : x ∈ S.val) (hy : y ∈ S.val)
    (hne : x ≠ y) : (G.val ⊔ mask P b).Adj x y ↔ b S = true := by
  constructor
  · rintro (h | ⟨_, T, hb, hxT, _⟩)
    · exact (G.property S.val S.property hx hy hne h).elim
    · have he : T = S := by
        apply Subtype.ext
        by_contra hneTS
        exact Finset.disjoint_left.mp (hd T.property S.property hneTS) hxT hx
      simpa only [he] using hb
  · exact fun hb => Or.inr ⟨hne, S, hb, hx, hy⟩

private theorem encode_surjective (hd : (↑P : Set (Finset V)).PairwiseDisjoint id)
    (hsize : ∀ S ∈ P, 2 ≤ S.card) : Function.Surjective (encode P) := by
  classical
  rintro ⟨G, b⟩
  let D := G.val ⊔ mask P b
  have hD : ∀ S ∈ P, D.IsIndepSet S ∨ D.IsClique S := by
    intro S hS
    by_cases hb : b ⟨S, hS⟩ = true
    · exact Or.inr (fun _ hx _ hy hne => (decode_adj P hd G (b := b) ⟨S, hS⟩ hx hy hne).mpr hb)
    · exact Or.inl (fun _ hx _ hy hne h => hb ((decode_adj P hd G (b := b) ⟨S, hS⟩ hx hy hne).mp h))
  refine ⟨⟨D, hD⟩, Prod.ext (Subtype.ext ?_) (funext fun S => ?_)⟩
  · change (eraseInside P D).val = G.val
    ext x y
    constructor
    · rintro ⟨h | ⟨hne, S, _, hx, hy⟩, hno⟩
      · exact h
      · exact (hno ⟨hne, S, rfl, hx, hy⟩).elim
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro ⟨hne, S, _, hx, hy⟩
      exact G.property S.val S.property hx hy hne h
  · change signs P D S = b S
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (hsize S.val S.property)
    have hcl : D.IsClique S.val ↔ b S = true :=
      ⟨fun h => (decode_adj P hd G (b := b) S hx hy hne).mp (h hx hy hne),
        fun hb _ hu _ hv huv => (decode_adj P hd G (b := b) S hu hv huv).mpr hb⟩
    simp [signs, hcl]

-- Each disjoint block of size at least two contributes one unrestricted bit.
private theorem card_homogeneous_eq_pow_mul_independent (P : Finset (Finset V))
    (hd : (↑P : Set (Finset V)).PairwiseDisjoint id) (hsize : ∀ S ∈ P, 2 ≤ S.card) :
    Nat.card {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S} =
      2 ^ P.card * Nat.card {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S} := by
  classical
  have h := Nat.card_congr
    (Equiv.ofBijective (encode P) ⟨encode_injective P, encode_surjective P hd hsize⟩)
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := ↥P), Fintype.card_coe, mul_comm] using h

-- Count the same incidence relation by configurations, then by graphs.
private theorem sum_valid_count {ι : Type*} [Fintype ι] [Fintype V] [DecidableEq V]
    (R : ι → SimpleGraph V → Prop) :
    (∑ G : SimpleGraph V, Nat.card {i : ι // R i G}) =
      ∑ i : ι, Nat.card {G : SimpleGraph V // R i G} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]

open scoped Classical in
/-- **Orientation factor for an indexed family of block systems.** Let $V$ and $I$ be finite sets
and let $k$ be a nonnegative integer. For each $i\in I$ fix a family of exactly $k$ pairwise
disjoint subsets of $V$, each of size at least two. In a uniformly random simple graph on $V$,
let $X$ count the indices for which all blocks are independent, and let $Y$ count the indices for
which each block is independent or a clique. Then $\mathbb E Y=2^k\mathbb E X$.

Source: [ATLAS contributors, *ATLAS mathematics library*
(Cocolorable graphs)][atlasFiniteGraphProbability], for the two kinds of block.
Counting orientations gives the factor $2^k$. -/
public theorem expected_homogeneous_eq_pow_mul_independent {ι : Type*} [Finite ι] [Fintype V]
    (F : ι → Finset (Finset V)) (k : ℕ) (hk : ∀ i, (F i).card = k)
    (hd : ∀ i, (↑(F i) : Set (Finset V)).PairwiseDisjoint id)
    (hs : ∀ i S, S ∈ F i → 2 ≤ S.card) :
    (∑ G : SimpleGraph V, (Nat.card {i : ι //
      ∀ S ∈ F i, G.IsIndepSet S ∨ G.IsClique S} : ℝ)) / Fintype.card (SimpleGraph V) =
      2 ^ k * ((∑ G : SimpleGraph V, (Nat.card {i : ι //
        ∀ S ∈ F i, G.IsIndepSet S} : ℝ)) / Fintype.card (SimpleGraph V)) := by
  classical
  let instI := Fintype.ofFinite ι
  have h := sum_valid_count (fun i (G : SimpleGraph V) =>
    ∀ S ∈ F i, G.IsIndepSet S ∨ G.IsClique S)
  simp_rw [fun i => card_homogeneous_eq_pow_mul_independent (F i) (hd i) (hs i), hk] at h
  rw [← Finset.mul_sum, ← sum_valid_count
    (fun i (G : SimpleGraph V) => ∀ S ∈ F i, G.IsIndepSet S)] at h
  rw [← mul_div_assoc]
  congr 1
  exact_mod_cast h

open scoped Classical in
/-- **Joint orientation bound for two block families.** Fix finite families $P,Q$ of subsets of a
finite vertex set. In a uniformly random simple graph on that set, let $A$ be the event that all
blocks in $P\cup Q$ are independent, and let $H$ be the event that each such block is either
independent or a clique. Then $\Pr(H)\le 2^{|P|+|Q|-|P\cap Q|}\Pr(A)$. No disjointness or
lower bound on the block sizes is required.

Source: [ATLAS contributors, *ATLAS mathematics library*
(Cocolorable graphs)][atlasFiniteGraphProbability], for the two kinds of block.
The exponent counts distinct blocks. -/
public theorem joint_homogeneous_probability_le [Fintype V] (P Q : Finset (Finset V)) :
    (Nat.card {G : SimpleGraph V // ∀ S ∈ P ∪ Q, G.IsIndepSet S ∨ G.IsClique S} : ℝ) /
        Fintype.card (SimpleGraph V) ≤
      2 ^ (P.card + Q.card - (P ∩ Q).card) *
        ((Nat.card {G : SimpleGraph V // ∀ S ∈ P ∪ Q, G.IsIndepSet S} : ℝ) /
          Fintype.card (SimpleGraph V)) := by
  classical
  have h := card_homogeneous_le_pow_mul_independent (P ∪ Q)
  have hc := Finset.card_union_add_card_inter P Q
  rw [show (P ∪ Q).card = P.card + Q.card - (P ∩ Q).card by omega] at h
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

-- Erasing internal edges can only create independent sets. Keep the orientation bits so this
-- restriction is an injection even for the graphs also satisfying a decreasing event.
private theorem count_bad_mono [Finite V] (q : SimpleGraph V → Prop)
    (hdown : ∀ G H : SimpleGraph V, G ≤ H → q H → q G) :
    Nat.card {G : Mono P // q G.val} ≤ 2 ^ P.card * Nat.card {G : Blank P // q G.val} := by
  classical
  let f (x : {G : Mono P // q G.val}) : {G : Blank P // q G.val} × (P → Bool) :=
    ⟨⟨eraseInside P x.val.val, hdown _ _ (fun _ _ h => h.1) x.property⟩, signs P x.val.val⟩
  have hif : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply encode_injective P
    exact congrArg (fun w : {G : Blank P // q G.val} × (P → Bool) => (w.1.val, w.2)) he
  simpa only [Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, Nat.card_eq_fintype_card (α := ↥P), Fintype.card_coe, mul_comm] using
    Nat.card_le_card_of_injective f hif

private def flip (G : Mono P) : Mono P := ⟨G.valᶜ, fun S hS => by
  simpa only [isIndepSet_compl, isClique_compl, or_comm] using G.property S hS⟩

private theorem flip_injective : Function.Injective (flip P) := by
  intro x y he
  apply Subtype.ext
  exact compl_injective (congrArg Subtype.val he)

private theorem count_bad_either [Finite V] (q : SimpleGraph V → Prop) :
    Nat.card {G : Mono P // q G.val ∨ q G.valᶜ} ≤ 2 * Nat.card {G : Mono P // q G.val} := by
  classical
  let instV := Fintype.ofFinite V
  let B := {G : Mono P // q G.val}
  have instB : Finite B := by dsimp [B, Mono]; infer_instance
  let f (x : {G : Mono P // q G.val ∨ q G.valᶜ}) : B ⊕ B :=
    if h : q x.val.val then .inl ⟨x.val, h⟩ else .inr ⟨flip P x.val, x.property.resolve_left h⟩
  have hinj : Function.Injective f := by
    intro x y he
    by_cases hx : q x.val.val <;> by_cases hy : q y.val.val
    · simp only [f, dite_eq_left hx, dite_eq_left hy, Sum.inl.injEq] at he
      exact Subtype.ext (Subtype.mk.inj he)
    · simp [f, hx, hy] at he
    · simp [f, hx, hy] at he
    · simp only [f, dite_eq_right hx, dite_eq_right hy, Sum.inr.injEq] at he
      exact Subtype.ext (flip_injective P (Subtype.mk.inj he))
  simpa only [Nat.card_sum, B, two_mul] using Nat.card_le_card_of_injective f hinj

/-- **Transferring a decreasing bad event to homogeneous blocks.** Let $P$ be a pairwise disjoint
family of subsets of a finite vertex set, each of size at least two. Let $B$ be any event on
simple graphs that is preserved on deleting edges. In a uniform graph $G$, condition first on
every member of $P$ being independent or a clique. The conditional probability of
$B(G)\lor B(\overline G)$ is at most twice the probability of $B(G)$ conditional on every member
of $P$ being independent.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The transfer between independent and homogeneous planting is derived here.
The transfer erases internal edges and uses complement symmetry. -/
public theorem conditional_bad_homogeneous_le [Finite V] (P : Finset (Finset V))
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ S ∈ P, 2 ≤ S.card)
    (q : SimpleGraph V → Prop) (hdown : ∀ G H : SimpleGraph V, G ≤ H → q H → q G) :
    let C := {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S}
    let I := {G : SimpleGraph V // ∀ S ∈ P, G.IsIndepSet S}
    (Nat.card {G : C // q G.val ∨ q G.valᶜ} : ℝ) / Nat.card C ≤
      2 * ((Nat.card {G : I // q G.val} : ℝ) / Nat.card I) := by
  classical
  dsimp only
  have instI : Nonempty (Blank P) := ⟨⟨⊥, fun _ _ _ _ _ _ _ h => h⟩⟩
  have hden : (0 : ℝ) < Nat.card (Blank P) := by exact_mod_cast Nat.card_pos
  change _ / (Nat.card (Mono P) : ℝ) ≤ 2 * (_ / (Nat.card (Blank P) : ℝ))
  have hn : Nat.card (Mono P) = 2 ^ P.card * Nat.card (Blank P) :=
    card_homogeneous_eq_pow_mul_independent P hd hs
  rw [hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) hden) hden]
  have bound := (count_bad_either P q).trans (Nat.mul_le_mul_left 2 (count_bad_mono P q hdown))
  have hreal : (Nat.card {G : Mono P // q G.val ∨ q G.valᶜ} : ℝ) ≤
      2 * (2 ^ P.card * (Nat.card {G : Blank P // q G.val} : ℝ)) := by exact_mod_cast bound
  nlinarith only [mul_le_mul_of_nonneg_right hreal hden.le]

end SimpleGraph
