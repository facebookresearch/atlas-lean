/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.GoodMoment
public import MathlibExt.Combinatorics.Erdos625.Concentration
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

open scoped Classical in
/-- **Good cocoloring second moment.** For a size multiset $m$ and cutoffs $b,a$, let $Z(G)$
count homogeneous block families of that profile passing the three partition tests on $G$.
This is the mean of $Z(G)^2$ in the uniform graph on $n$ labeled vertices. The same graph is
used for both factors. The square counts all ordered pairs, including equal pairs, of the
**good** families, not all homogeneous families of the given profile.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§4, Definition 4.2 and Proposition 4.4)][heckelPanagiotou2024] for the second moment
of the restricted ordinary-coloring count. Here the count uses good homogeneous families. -/
@[expose] public noncomputable def goodProfileSecond (n b a : ℕ) (m : Multiset ℕ) : ℝ :=
  (∑ G : SimpleGraph (Fin n), (goodProfileCount b a m G : ℝ) ^ 2) / Nat.card (SimpleGraph (Fin n))

private theorem color_from_blocks {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n)
    (G : SimpleGraph (Fin n)) (P : (univ : Finset (Fin n)).profileFamilies m)
    (h : ∀ S ∈ P.val, G.IsIndepSet S ∨ G.IsClique S) : G.Cocolorable m.card := by
  classical
  have hsum := (congrArg Multiset.sum P.property.1).trans hm
  have hcover : P.val.biUnion id = univ := by
    apply eq_univ_of_card
    rw [card_biUnion P.property.2.2, Fintype.card_fin]; exact hsum
  have pick (v : Fin n) : ∃ S ∈ P.val, v ∈ S := by
    have hv : v ∈ P.val.biUnion id := by rw [hcover]; exact mem_univ _
    exact mem_biUnion.mp hv
  let block (v : Fin n) : P.val := ⟨(pick v).choose, (pick v).choose_spec.1⟩
  have hmem (v : Fin n) : v ∈ (block v).val := (pick v).choose_spec.2
  let e := Fintype.equivFinOfCardEq (α := P.val) (n := m.card) (by
    rw [Fintype.card_coe]
    have hh := congrArg Multiset.card P.property.1
    rw [Multiset.card_map] at hh
    exact hh)
  refine ⟨fun v => e (block v), fun i => ?_⟩
  have hsub (v : Fin n) (hv : e (block v) = i) : v ∈ (e.symm i).val :=
    (e.injective (hv.trans (e.apply_symm_apply i).symm)) ▸ hmem v
  rcases h _ (e.symm i).property with hI | hC
  · left
    apply eq_bot_iff_forall_not_adj.mpr
    rintro ⟨v, hv⟩ ⟨w, hw⟩ he
    exact hI (hsub v hv) (hsub w hw) (show v ≠ w from fun h => he.ne (Subtype.ext h)) he
  · right
    apply eq_top_iff_forall_ne_adj.mpr
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hne
    exact hC (hsub v hv) (hsub w hw) (fun h => hne (Subtype.ext h))

/-- **A complete good profile witnesses a cochromatic upper bound.** If the block sizes in $m$
sum to $n$ and a graph $G$ on $n$ vertices has at least one good homogeneous block family of
profile $m$, then $\zeta(G)\le |m|$, where $|m|$ counts classes with their multiplicities.

Source: [ATLAS contributors, *ATLAS mathematics library*
(Cocolorable graphs)][atlasFiniteGraphProbability], for the definition of the cochromatic number. -/
public theorem cochromatic_le_of_good_count {n b a : ℕ} {m : Multiset ℕ} (hm : m.sum = n)
    (G : SimpleGraph (Fin n)) (hz : 0 < goodProfileCount b a m G) :
    G.cochromaticNumber.toNat ≤ m.card := by
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp hz).1
  rw [cochromaticNumber_toNat_eq_sInf]
  exact Nat.sInf_le (color_from_blocks hm G w.val w.property.1)

private theorem support_cs {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) :
    (∑ x, (Z x : ℝ)) ^ 2 ≤ (Nat.card {x // 0 < Z x} : ℝ) * ∑ x, (Z x : ℝ) ^ 2 := by
  classical
  let S := univ.filter (fun x : Ω => 0 < Z x)
  have hsum : (∑ x ∈ S, (Z x : ℝ)) = ∑ x, (Z x : ℝ) := by
    apply Finset.sum_filter_of_ne
    intro x _ hx; exact Nat.pos_of_ne_zero (fun hz => hx (by simp [hz]))
  have hsq : (∑ x ∈ S, (Z x : ℝ) ^ 2) ≤ ∑ x, (Z x : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have hcard : S.card = Nat.card {x // 0 < Z x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => (Z x : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hsum, hcard] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

/-- **Second-moment lower bound for a cocoloring witness.** For a complete profile $m$ on $n$
vertices, write $Z$ for the good cocoloring count with test parameters $b,a$. In the uniform
graph the probability of $\zeta(G)\le |m|$ multiplied by $\mathbb E Z^2$ is at least
$(\mathbb E Z)^2$. The inequality also holds when the profile has no good witness.

Source: [The mathlib Community, *The mathlib4 Library*
(Algebra/Order/BigOperators/Ring/Finset, lines 170–175)][mathlibFiniteProbability436],
for the squared finite-sum Cauchy–Schwarz inequality. It is applied here on the support of $Z$. -/
public theorem cochromatic_second_moment_witness {n : ℕ} (b a : ℕ) (m : Multiset ℕ)
    (hm : m.sum = n) : goodProfileMean n b a m ^ 2 ≤
    ((Nat.card {G : SimpleGraph (Fin n) // G.cochromaticNumber.toNat ≤ m.card} : ℝ) /
      Nat.card (SimpleGraph (Fin n))) * goodProfileSecond n b a m := by
  classical
  let Ω := SimpleGraph (Fin n)
  let Z : Ω → ℕ := goodProfileCount b a m
  let D := (Nat.card Ω : ℝ)
  let f (x : {G : Ω // 0 < Z G}) : {G : Ω // G.cochromaticNumber.toNat ≤ m.card} :=
    ⟨x.val, cochromatic_le_of_good_count hm x.val x.property⟩
  have hc := Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (Subtype.mk.inj he))
  have hc' : (Nat.card {G : Ω // 0 < Z G} : ℝ) ≤
      Nat.card {G : Ω // G.cochromaticNumber.toNat ≤ m.card} := by exact_mod_cast hc
  have h := (support_cs Z).trans (mul_le_mul_of_nonneg_right hc'
    (show 0 ≤ ∑ x, (Z x : ℝ) ^ 2 by positivity))
  unfold goodProfileMean goodProfileSecond
  rw [div_pow, div_mul_div_comm, ← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg D)
  convert! h using 1

end SimpleGraph.BoundedColoring
