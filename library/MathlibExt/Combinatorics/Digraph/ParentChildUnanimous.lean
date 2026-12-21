/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus

/-!
# Unanimous arcs in parent-child consensus trees

Single-tree and clusterwise existence statements in Aguse, Qi and El-Kebir,
*Summarizing the solution space in tumor phylogeny inference by multiple consensus trees*,
§3.1, Lemma 2 and Corollary 2, <https://doi.org/10.1093/bioinformatics/btz312>.

The main result `ParentChildConsensus.retainsCommon_of_forall_cost_le` is stronger than Lemma 2
in the source: *every* unrestricted single-tree optimum retains all unanimous arcs of a nonempty
indexed family, with no distinctness assumption on the input trees. The source-faithful theorems
`exists_unanimous_single` and `exists_unanimous_multiple` retain the distinct-input hypothesis
only for fidelity to the paper.
-/

@[expose] public section

namespace ParentChildConsensus

open Finset

/-- Every arc common to the observations of this fiber belongs to its representative. -/
def RetainsCommon {V I : Type*} (T : I → Tree V) (A : Finset I) (R : Tree V) : Prop :=
  ∀ e, (∀ i ∈ A, e ∈ (T i).1) → e ∈ R.1

private def toDigraph {V : Type*} (E : Finset (V × V)) : Digraph V :=
  Digraph.mk fun u v ↦ (u, v) ∈ E

private theorem frequency_eq_card_of_unanimous {V I : Type*} [DecidableEq V]
    (T : I → Tree V) (A : Finset I) {e : V × V} (he : ∀ i ∈ A, e ∈ (T i).1) :
    frequency T A e = A.card := by
  unfold frequency
  rw [filter_true_of_mem he]

private theorem frequency_lt_card_of_not_unanimous {V I : Type*} [DecidableEq V]
    (T : I → Tree V) (A : Finset I) {e : V × V} (he : ¬ ∀ i ∈ A, e ∈ (T i).1) :
    frequency T A e < A.card := by
  push Not at he
  obtain ⟨i, hi, hni⟩ := he
  unfold frequency
  refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h ↦ ?_⟩)
  have : i ∈ A.filter (fun j ↦ e ∈ (T j).1) := h.symm ▸ hi
  exact hni (mem_filter.mp this).2

private theorem frequency_eq_zero_of_unanimous_ne {V I : Type*} [DecidableEq V]
    (T : I → Tree V) (A : Finset I) {u v w : V}
    (huv : ∀ i ∈ A, (u, v) ∈ (T i).1) (hw : w ≠ u) :
    frequency T A (w, v) = 0 := by
  unfold frequency
  rw [card_eq_zero, filter_eq_empty_iff]
  intro i hi hmem
  obtain ⟨r, hr⟩ := (T i).2
  have hv : v ≠ r := fun hvr ↦ hr.2.1 u (hvr ▸ huv i hi)
  exact hw ((hr.2.2.1 v hv).unique hmem (huv i hi))

private theorem exists_nonunanimous_on_path {V I : Type*}
    (T : I → Tree V) (A : Finset I) {i₀ : I} (hi₀ : i₀ ∈ A)
    {E : Finset (V × V)} {x y : V}
    (hxy : Relation.TransGen (toDigraph E).Adj x y) :
    Relation.TransGen (toDigraph (T i₀).1).Adj x y ∨
      ∃ a b, (a, b) ∈ E ∧ (¬ ∀ i ∈ A, (a, b) ∈ (T i).1) ∧
        Relation.ReflTransGen (toDigraph E).Adj x a ∧
        Relation.ReflTransGen (toDigraph E).Adj b y := by
  induction hxy with
  | @single z hxz =>
    by_cases hu : ∀ i ∈ A, (x, z) ∈ (T i).1
    · exact Or.inl (Relation.TransGen.single (hu i₀ hi₀))
    · exact Or.inr ⟨x, z, hxz, hu, .refl, .refl⟩
  | @tail z w hxz hzw ih =>
    rcases ih with hT | ⟨a, b, hab, hnu, hxa, hbz⟩
    · by_cases hu : ∀ i ∈ A, (z, w) ∈ (T i).1
      · exact Or.inl (hT.tail (hu i₀ hi₀))
      · exact Or.inr ⟨z, w, hzw, hu, hxz.to_reflTransGen, .refl⟩
    · exact Or.inr ⟨a, b, hab, hnu, hxa, hbz.tail hzw⟩

private theorem reach_preserved {V : Type*} {E E' : Finset (V × V)}
    {x y : V} (h : Relation.ReflTransGen (toDigraph E).Adj x y)
    (hstep : ∀ p q, (p, q) ∈ E → Relation.ReflTransGen (toDigraph E).Adj x p →
      Relation.ReflTransGen (toDigraph E).Adj q y → (p, q) ∈ E') :
    Relation.ReflTransGen (toDigraph E').Adj x y := by
  induction h with
  | refl => exact .refl
  | @tail p q hxp hpq ih =>
    refine (ih fun a b hab hxa hbp ↦ hstep a b hab hxa (hbp.tail hpq)).tail ?_
    exact hstep p q hpq hxp .refl

/-- Case 1 swap: when `v` is not an ancestor of `u` in `R`, replacing `v`'s unique incoming arc
`(w, v)` with `(u, v)` yields a rooted tree with the same root. -/
private def swapNonAncestor {V : Type*} [DecidableEq V] (R : Tree V) {r u v w : V}
    (hr : (toDigraph R.1).IsRootedTree r) (hwv : (w, v) ∈ R.1)
    (hvu : ¬ Relation.ReflTransGen (toDigraph R.1).Adj v u) : Tree V := by
  let E' : Finset (V × V) := insert (u, v) (R.1.erase (w, v))
  have hv_ne_r : v ≠ r := fun hvr ↦ hvu (hvr ▸ hr.2.2.2 u)
  have huniq_v : ∀ x, (x, v) ∈ R.1 → x = w := fun x hx ↦ (hr.2.2.1 v hv_ne_r).unique hx hwv
  refine ⟨E', r, Digraph.isRootedTree_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    rcases mem_insert.mp hx with heq | hx'
    · exact hv_ne_r (Prod.mk.inj heq).2.symm
    · exact hr.2.1 x (mem_of_mem_erase hx')
  · intro y hy
    by_cases hyv : y = v
    · subst hyv
      refine ⟨u, mem_insert_self _ _, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with heq | hx'
      · exact (Prod.mk.inj heq).1
      · exfalso
        have hxw := huniq_v x (mem_of_mem_erase hx')
        exact (mem_erase.mp hx').1 (by rw [hxw])
    · obtain ⟨p, hp, huniq⟩ := hr.2.2.1 y hy
      have hmem : ∀ x, (x, y) ∈ E' ↔ (x, y) ∈ R.1 := fun x ↦ by
        simp [E', hyv]
      exact ⟨p, (hmem p).mpr hp, fun x hx ↦ huniq x ((hmem x).mp hx)⟩
  · have h_not_v : ∀ y, ¬ Relation.ReflTransGen (toDigraph R.1).Adj v y →
        Relation.ReflTransGen (toDigraph E').Adj r y := fun y hvy ↦
      reach_preserved (hr.2.2.2 y) fun p q hpq _ hqy ↦
        mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦ hvy ((Prod.mk.inj heq).2 ▸ hqy), hpq⟩)
    have hru : Relation.ReflTransGen (toDigraph E').Adj r u := h_not_v u hvu
    have hrv : Relation.ReflTransGen (toDigraph E').Adj r v :=
      hru.tail (mem_insert_self _ _)
    intro y
    by_cases hvy : Relation.ReflTransGen (toDigraph R.1).Adj v y
    · refine hrv.trans (reach_preserved hvy fun p q hpq hvp _ ↦ ?_)
      refine mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦ ?_, hpq⟩)
      have hqv : q = v := (Prod.mk.inj heq).2
      exact hr.1 v (Relation.TransGen.trans_right hvp (.single (hqv ▸ hpq)))
    · exact h_not_v y hvy

/-- Subcase 2a swap: when `v = r` is the root of `R` and `(a, b)` lies on the path from `v` to
`u`, removing `(a, b)` and adding `(u, v)` yields a rooted tree rooted at `b`. -/
private def swapRootAncestor {V : Type*} [DecidableEq V] (R : Tree V) {u v a b : V}
    (hr : (toDigraph R.1).IsRootedTree v) (hab : (a, b) ∈ R.1)
    (hva : Relation.ReflTransGen (toDigraph R.1).Adj v a)
    (hbu : Relation.ReflTransGen (toDigraph R.1).Adj b u) : Tree V := by
  let E' : Finset (V × V) := insert (u, v) (R.1.erase (a, b))
  have hb_ne_v : b ≠ v := fun hbv ↦
    hr.1 v (Relation.TransGen.trans_right hva (.single (hbv ▸ hab)))
  have huniq_b : ∀ x, (x, b) ∈ R.1 → x = a := fun x hx ↦ (hr.2.2.1 b hb_ne_v).unique hx hab
  refine ⟨E', b, Digraph.isRootedTree_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    rcases mem_insert.mp hx with heq | hx'
    · exact hb_ne_v (Prod.mk.inj heq).2
    · have hxa := huniq_b x (mem_of_mem_erase hx')
      exact (mem_erase.mp hx').1 (by rw [hxa])
  · intro y hy
    by_cases hyv : y = v
    · subst hyv
      refine ⟨u, mem_insert_self _ _, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with heq | hx'
      · exact (Prod.mk.inj heq).1
      · exact (hr.2.1 x (mem_of_mem_erase hx')).elim
    · obtain ⟨p, hp, huniq⟩ := hr.2.2.1 y hyv
      have hmem : ∀ x, (x, y) ∈ E' ↔ (x, y) ∈ R.1 := fun x ↦ by
        simp [E', hyv, hy]
      exact ⟨p, (hmem p).mpr hp, fun x hx ↦ huniq x ((hmem x).mp hx)⟩
  · have h_from_b : ∀ y, Relation.ReflTransGen (toDigraph R.1).Adj b y →
        Relation.ReflTransGen (toDigraph E').Adj b y := fun y hby ↦
      reach_preserved hby fun p q hpq hbp _ ↦
        mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦
          hr.1 b (Relation.TransGen.trans_right hbp
            (.single ((Prod.mk.inj heq).2 ▸ hpq))), hpq⟩)
    have hbv : Relation.ReflTransGen (toDigraph E').Adj b v :=
      (h_from_b u hbu).tail (mem_insert_self _ _)
    intro y
    by_cases hby : Relation.ReflTransGen (toDigraph R.1).Adj b y
    · exact h_from_b y hby
    · refine hbv.trans (reach_preserved (hr.2.2.2 y) fun p q hpq _ hqy ↦ ?_)
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun heq ↦
        hby ((Prod.mk.inj heq).2 ▸ hqy), hpq⟩)

/-- Subcase 2b swap: when `v ≠ r` has parent `w` in `R` and `(a, b)` lies on the path from `v`
to `u`, replacing `(w, v)` and `(a, b)` by `(u, v)` and `(w, b)` yields a rooted tree at `r`. -/
private def swapNonRootAncestor {V : Type*} [DecidableEq V] (R : Tree V) {r u v w a b : V}
    (hr : (toDigraph R.1).IsRootedTree r) (hwv : (w, v) ∈ R.1) (hab : (a, b) ∈ R.1)
    (hva : Relation.ReflTransGen (toDigraph R.1).Adj v a)
    (hbu : Relation.ReflTransGen (toDigraph R.1).Adj b u) : Tree V := by
  let E' : Finset (V × V) := insert (u, v) (insert (w, b) ((R.1.erase (w, v)).erase (a, b)))
  have hv_ne_r : v ≠ r := fun hvr ↦ hr.2.1 w (hvr ▸ hwv)
  have hb_ne_r : b ≠ r := fun hbr ↦ hr.2.1 a (hbr ▸ hab)
  have hvb_trans : Relation.TransGen (toDigraph R.1).Adj v b :=
    Relation.TransGen.trans_right hva (.single hab)
  have hb_ne_v : b ≠ v := fun hbv ↦ hr.1 v (hbv ▸ hvb_trans)
  have huniq_v : ∀ x, (x, v) ∈ R.1 → x = w := fun x hx ↦ (hr.2.2.1 v hv_ne_r).unique hx hwv
  have huniq_b : ∀ x, (x, b) ∈ R.1 → x = a := fun x hx ↦ (hr.2.2.1 b hb_ne_r).unique hx hab
  refine ⟨E', r, Digraph.isRootedTree_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    rcases mem_insert.mp hx with heq | hx1
    · exact hv_ne_r (Prod.mk.inj heq).2.symm
    · rcases mem_insert.mp hx1 with heq | hx2
      · exact hb_ne_r (Prod.mk.inj heq).2.symm
      · exact hr.2.1 x (mem_of_mem_erase (mem_of_mem_erase hx2))
  · intro y hy
    by_cases hyv : y = v
    · subst hyv
      refine ⟨u, mem_insert_self _ _, fun x hx ↦ ?_⟩
      rcases mem_insert.mp hx with heq | hx1
      · exact (Prod.mk.inj heq).1
      · rcases mem_insert.mp hx1 with heq | hx2
        · exact (hb_ne_v (Prod.mk.inj heq).2.symm).elim
        · have hxw := huniq_v x (mem_of_mem_erase (mem_of_mem_erase hx2))
          exact ((mem_erase.mp (mem_of_mem_erase hx2)).1 (by rw [hxw])).elim
    · by_cases hyb : y = b
      · subst hyb
        refine ⟨w, mem_insert_of_mem (mem_insert_self _ _), fun x hx ↦ ?_⟩
        rcases mem_insert.mp hx with heq | hx1
        · exact (hb_ne_v (Prod.mk.inj heq).2).elim
        · rcases mem_insert.mp hx1 with heq | hx2
          · exact (Prod.mk.inj heq).1
          · have hxa := huniq_b x (mem_of_mem_erase (mem_of_mem_erase hx2))
            exact ((mem_erase.mp hx2).1 (by rw [hxa])).elim
      · obtain ⟨p, hp, huniq⟩ := hr.2.2.1 y hy
        have hmem : ∀ x, (x, y) ∈ E' ↔ (x, y) ∈ R.1 := fun x ↦ by
          simp [E', hyv, hyb]
        exact ⟨p, (hmem p).mpr hp, fun x hx ↦ huniq x ((hmem x).mp hx)⟩
  · have h_not_v : ∀ y, ¬ Relation.ReflTransGen (toDigraph R.1).Adj v y →
        Relation.ReflTransGen (toDigraph E').Adj r y := fun y hvy ↦
      reach_preserved (hr.2.2.2 y) fun p q hpq _ hqy ↦ by
        refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hpq⟩⟩))
        · intro heq
          exact hvy (hvb_trans.to_reflTransGen.trans ((Prod.mk.inj heq).2 ▸ hqy))
        · intro heq
          exact hvy ((Prod.mk.inj heq).2 ▸ hqy)
    have hvw : ¬ Relation.ReflTransGen (toDigraph R.1).Adj v w := fun h ↦
      hr.1 v (Relation.TransGen.trans_right h (.single hwv))
    have hrb : Relation.ReflTransGen (toDigraph E').Adj r b :=
      (h_not_v w hvw).tail (mem_insert_of_mem (mem_insert_self _ _))
    have h_from_b : ∀ y, Relation.ReflTransGen (toDigraph R.1).Adj b y →
        Relation.ReflTransGen (toDigraph E').Adj b y := fun y hby ↦
      reach_preserved hby fun p q hpq hbp _ ↦ by
        refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hpq⟩⟩))
        · intro heq
          exact hr.1 b (Relation.TransGen.trans_right hbp
            (.single ((Prod.mk.inj heq).2 ▸ hpq)))
        · intro heq
          have hbv : Relation.TransGen (toDigraph R.1).Adj b v :=
            Relation.TransGen.trans_right hbp (.single ((Prod.mk.inj heq).2 ▸ hpq))
          exact hr.1 v (hvb_trans.trans hbv)
    have hrv : Relation.ReflTransGen (toDigraph E').Adj r v :=
      (hrb.trans (h_from_b u hbu)).tail (mem_insert_self _ _)
    intro y
    by_cases hvy : Relation.ReflTransGen (toDigraph R.1).Adj v y
    · by_cases hby : Relation.ReflTransGen (toDigraph R.1).Adj b y
      · exact hrb.trans (h_from_b y hby)
      · refine hrv.trans (reach_preserved hvy fun p q hpq hvp hqy ↦ ?_)
        refine mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hpq⟩⟩))
        · intro heq
          exact hby ((Prod.mk.inj heq).2 ▸ hqy)
        · intro heq
          exact hr.1 v (Relation.TransGen.trans_right hvp
            (.single ((Prod.mk.inj heq).2 ▸ hpq)))
    · exact h_not_v y hvy

/-- Every unrestricted single-tree optimum retains every arc shared by all observations in a
nonempty fiber. -/
theorem retainsCommon_of_forall_cost_le {V I : Type*} [DecidableEq V] [Finite V]
    (T : I → Tree V) (A : Finset I) (hne : A.Nonempty) {R : Tree V}
    (hopt : ∀ Q, cost T A R ≤ cost T A Q) :
    RetainsCommon T A R := by
  rintro ⟨u, v⟩ huv
  by_contra hnotmem
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨r₀, hr₀⟩ := (T i₀).2
  have huv_ne : u ≠ v := fun h ↦ hr₀.1 u (Relation.TransGen.single (h ▸ huv i₀ hi₀))
  have hfreq_uv : frequency T A (u, v) = A.card := frequency_eq_card_of_unanimous T A huv
  have hcard_pos : 0 < A.card := card_pos.mpr ⟨i₀, hi₀⟩
  obtain ⟨r, hr⟩ := R.2
  by_cases hvu : Relation.ReflTransGen (toDigraph R.1).Adj v u
  · have hvu_trans : Relation.TransGen (toDigraph R.1).Adj v u :=
      (Relation.reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left huv_ne
    rcases exists_nonunanimous_on_path T A hi₀ hvu_trans with hcyc | ⟨a, b, hab, hnu, hva, hbu⟩
    · exact hr₀.1 v (hcyc.tail (huv i₀ hi₀))
    · have hfreq_ab : frequency T A (a, b) < A.card :=
        frequency_lt_card_of_not_unanimous T A hnu
      by_cases hvr : v = r
      · subst hvr
        let R' := swapRootAncestor R hr hab hva hbu
        have hle : weight T A R' ≤ weight T A R := (cost_le_iff_weight_le T A R R').mp (hopt R')
        have hu_not_er : (u, v) ∉ R.1.erase (a, b) := fun h ↦ hnotmem (mem_of_mem_erase h)
        have hsum1 : weight T A R' = frequency T A (u, v) +
            ∑ e ∈ R.1.erase (a, b), frequency T A e := by
          change ∑ e ∈ insert (u, v) (R.1.erase (a, b)), frequency T A e = _
          rw [sum_insert hu_not_er]
        have hsum2 : frequency T A (a, b) + ∑ e ∈ R.1.erase (a, b), frequency T A e =
            weight T A R := add_sum_erase R.1 (frequency T A) hab
        omega
      · obtain ⟨w, hwv, _⟩ := hr.2.2.1 v hvr
        have hwu : w ≠ u := fun h ↦ hnotmem (h ▸ hwv)
        have hfreq_wv : frequency T A (w, v) = 0 :=
          frequency_eq_zero_of_unanimous_ne T A huv hwu
        have hvb_trans : Relation.TransGen (toDigraph R.1).Adj v b :=
          Relation.TransGen.trans_right hva (.single hab)
        have hb_ne_v : b ≠ v := fun hbv ↦ hr.1 v (hbv ▸ hvb_trans)
        have hwb_notmem : (w, b) ∉ R.1 := fun hwb ↦ by
          have hb_ne_r : b ≠ r := fun hbr ↦ hr.2.1 a (hbr ▸ hab)
          have hwa : w = a := (hr.2.2.1 b hb_ne_r).unique hwb hab
          exact hr.1 v (Relation.TransGen.trans_right hva (.single (hwa ▸ hwv)))
        let R' := swapNonRootAncestor R hr hwv hab hva hbu
        have hle : weight T A R' ≤ weight T A R := (cost_le_iff_weight_le T A R R').mp (hopt R')
        have hab_er : (a, b) ∈ R.1.erase (w, v) :=
          mem_erase.mpr ⟨fun h ↦ hb_ne_v (Prod.mk.inj h).2, hab⟩
        have hwb_not_er : (w, b) ∉ (R.1.erase (w, v)).erase (a, b) := fun h ↦
          hwb_notmem (mem_of_mem_erase (mem_of_mem_erase h))
        have huv_not_ins : (u, v) ∉ insert (w, b) ((R.1.erase (w, v)).erase (a, b)) := fun h ↦ by
          rcases mem_insert.mp h with heq | h'
          · exact hb_ne_v (Prod.mk.inj heq).2.symm
          · exact hnotmem (mem_of_mem_erase (mem_of_mem_erase h'))
        have hsum1 : weight T A R' = frequency T A (u, v) + frequency T A (w, b) +
            ∑ e ∈ (R.1.erase (w, v)).erase (a, b), frequency T A e := by
          change ∑ e ∈ insert (u, v) (insert (w, b) ((R.1.erase (w, v)).erase (a, b))),
            frequency T A e = _
          rw [sum_insert huv_not_ins, sum_insert hwb_not_er, Nat.add_assoc]
        have hsum2 : frequency T A (a, b) +
            ∑ e ∈ (R.1.erase (w, v)).erase (a, b), frequency T A e =
            ∑ e ∈ R.1.erase (w, v), frequency T A e :=
          add_sum_erase (R.1.erase (w, v)) (frequency T A) hab_er
        have hsum3 : frequency T A (w, v) + ∑ e ∈ R.1.erase (w, v), frequency T A e =
            weight T A R := add_sum_erase R.1 (frequency T A) hwv
        omega
  · have hv_ne_r : v ≠ r := fun hvr ↦ hvu (hvr ▸ hr.2.2.2 u)
    obtain ⟨w, hwv, _⟩ := hr.2.2.1 v hv_ne_r
    have hwu : w ≠ u := fun h ↦ hnotmem (h ▸ hwv)
    have hfreq_wv : frequency T A (w, v) = 0 := frequency_eq_zero_of_unanimous_ne T A huv hwu
    let R' := swapNonAncestor R hr hwv hvu
    have hle : weight T A R' ≤ weight T A R := (cost_le_iff_weight_le T A R R').mp (hopt R')
    have hu_not_er : (u, v) ∉ R.1.erase (w, v) := fun h ↦ hnotmem (mem_of_mem_erase h)
    have hsum1 : weight T A R' = frequency T A (u, v) +
        ∑ e ∈ R.1.erase (w, v), frequency T A e := by
      change ∑ e ∈ insert (u, v) (R.1.erase (w, v)), frequency T A e = _
      rw [sum_insert hu_not_er]
    have hsum2 : frequency T A (w, v) + ∑ e ∈ R.1.erase (w, v), frequency T A e =
        weight T A R := add_sum_erase R.1 (frequency T A) hwv
    omega

/-- Some unrestricted single-tree optimum retains the unanimous arcs (Lemma 2).
No observed-union condition is imposed on its remaining arcs. -/
theorem exists_unanimous_single {V I : Type*} [DecidableEq V] [Finite V]
    (T : I → Tree V) (A : Finset I) (hne : A.Nonempty) (hd : Set.InjOn T A) :
    ∃ R, (∀ Q, cost T A R ≤ cost T A Q) ∧ RetainsCommon T A R := by
  classical
  let _ := hd
  have ⟨i₀, _⟩ := hne
  let P (b : ℕ) := ∃ R : Tree V, cost T A R = b
  have hex : ∃ b, P b := ⟨_, T i₀, rfl⟩
  obtain ⟨R, hR⟩ := Nat.find_spec hex
  have hopt : ∀ Q, cost T A R ≤ cost T A Q := fun Q ↦
    hR.trans_le (Nat.find_min' hex (show P _ from ⟨Q, rfl⟩))
  exact ⟨R, hopt, retainsCommon_of_forall_cost_le T A hne hopt⟩

/-- Some optimum has the edges shared by the observations in each nonempty cluster
(Corollary 2); the quantifier concerns the assigned fiber only. -/
theorem exists_unanimous_multiple {V : Type*} [DecidableEq V] [Finite V]
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (T : Fin n → Tree V) (hd : Function.Injective T) :
    ∃ (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V), Optimal T σ R ∧
      ∀ s, RetainsCommon T (univ.filter (σ.1 · = s)) (R s) := by
  let _ := hd
  obtain ⟨σ, R, hopt⟩ := exists_optimal hk hkn T
  have hfixed := (fixed_optimum_iff T σ R).mp fun S ↦ hopt σ S
  refine ⟨σ, R, hopt, fun s ↦ ?_⟩
  obtain ⟨i, hi⟩ := σ.2 s
  have hne : (univ.filter (σ.1 · = s)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  exact retainsCommon_of_forall_cost_le T _ hne (hfixed s)

end ParentChildConsensus
