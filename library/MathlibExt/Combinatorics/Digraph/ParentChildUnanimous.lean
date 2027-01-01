/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unanimous arcs in parent-child consensus trees

Single-tree and clusterwise existence statements in Aguse, Qi and El-Kebir,
*Summarizing the solution space in tumor phylogeny inference by multiple consensus trees*,
§3.1, Lemma 2 and Corollary 2, <https://doi.org/10.1093/bioinformatics/btz312>.

The main result `ParentChildConsensus.retainsCommon_of_forall_cost_le` is stronger than Lemma 2
in the source: *every* unrestricted single-tree optimum retains all unanimous arcs of a nonempty
indexed family, with no distinctness assumption on the input trees.
Likewise, `exists_unanimous_single` and `exists_unanimous_multiple` need no distinct-input
hypothesis (Aguse, Qi, and El-Kebir assume distinct input trees; the statements without
injectivity are derived here).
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
private theorem swapNonAncestor {V : Type*} [DecidableEq V] (R : Tree V) {r u v w : V}
    (hr : (toDigraph R.1).IsRootedTree r) (hwv : (w, v) ∈ R.1)
    (hvu : ¬ Relation.ReflTransGen (toDigraph R.1).Adj v u) :
    (toDigraph (insert (u, v) (R.1.erase (w, v)))).IsRootedTree r := by
  let E' : Finset (V × V) := insert (u, v) (R.1.erase (w, v))
  have hv_ne_r : v ≠ r := fun hvr ↦ hvu (hvr ▸ hr.2.2.2 u)
  have huniq_v : ∀ x, (x, v) ∈ R.1 → x = w := fun x hx ↦ (hr.2.2.1 v hv_ne_r).unique hx hwv
  refine Digraph.isRootedTree_iff.mpr ⟨?_, ?_, ?_⟩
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
  have hvb : Relation.TransGen (toDigraph R.1).Adj v b :=
    Relation.TransGen.trans_right hva (.single hab)
  have hb_ne_v : b ≠ v := fun h ↦ hr.1 v (h ▸ hvb)
  have hbw : ¬ Relation.ReflTransGen (toDigraph R.1).Adj b w := fun h ↦
    hr.1 v ((hvb.trans_left h).tail hwv)
  -- First make b and v siblings under w.
  have hs := swapNonAncestor R hr hab hbw
  let S : Tree V := ⟨_, r, hs⟩
  have hwv' : (w, v) ∈ S.1 :=
    mem_insert_of_mem (mem_erase.mpr ⟨fun h ↦ hb_ne_v (Prod.mk.inj h).2.symm, hwv⟩)
  -- A path from v to a descendant of b would have to go through b's new parent w.
  have back {x y : V} (hxy : (x, y) ∈ S.1) (hy : y ≠ v)
      (hvy : Relation.ReflTransGen (toDigraph S.1).Adj v y) :
      Relation.ReflTransGen (toDigraph S.1).Adj v x := by
    obtain ⟨z, hvz, hzy⟩ := hvy.cases_tail.resolve_left hy
    have hyr : y ≠ r := fun h ↦ hs.2.1 x (h ▸ hxy)
    exact (hs.2.2.1 y hyr).unique hzy hxy ▸ hvz
  have hvu : ¬ Relation.ReflTransGen (toDigraph S.1).Adj v u := by
    induction hbu with
    | refl =>
      intro h
      have hvw := back (x := w) (mem_insert_self _ _) hb_ne_v h
      exact hs.1 v (Relation.TransGen.trans_right hvw (.single hwv'))
    | @tail p q hbp hpq ih =>
      have hbq := Relation.TransGen.trans_right hbp (.single hpq)
      have hqv : q ≠ v := fun h ↦ hr.1 v (h ▸ hvb.trans hbq)
      have hpq' : (p, q) ∈ S.1 := mem_insert_of_mem (mem_erase.mpr
        ⟨fun h ↦ hr.1 b ((Prod.mk.inj h).2 ▸ hbq), hpq⟩)
      exact fun h ↦ ih (back hpq' hqv h)
  exact ⟨_, r, swapNonAncestor S hs hwv' hvu⟩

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
  have zero {w : V} (hwv : (w, v) ∈ R.1) : frequency T A (w, v) = 0 :=
    frequency_eq_zero_of_unanimous_ne T A huv fun h ↦ hnotmem (h ▸ hwv)
  -- Replacing a nonunanimous arc by (u, v) improves the weight even if zero-weight arcs vanish.
  have improve {e : V × V} (he : e ∈ R.1) (hlt : frequency T A e < A.card) (Q : Tree V)
      (hkeep : ∀ x ∈ insert (u, v) (R.1.erase e), frequency T A x ≠ 0 → x ∈ Q.1) : False := by
    apply not_lt_of_ge ((cost_le_iff_weight_le T A R Q).mp (hopt Q))
    refine lt_of_lt_of_le ?_ (sum_le_sum_of_ne_zero hkeep)
    have hmiss : (u, v) ∉ R.1.erase e := fun h ↦ hnotmem (mem_of_mem_erase h)
    rw [weight, ← add_sum_erase _ _ he, sum_insert hmiss, frequency_eq_card_of_unanimous T A huv]
    exact Nat.add_lt_add_right hlt _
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
        exact improve hab hfreq_ab (swapRootAncestor R hr hab hva hbu) fun _ h _ ↦ h
      · obtain ⟨w, hwv, _⟩ := hr.2.2.1 v hvr
        refine improve hab hfreq_ab (swapNonRootAncestor R hr hwv hab hva hbu) ?_
        intro x hx hpos
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, mem_insert_of_mem hx⟩)
          rintro rfl
          exact hpos (zero hwv)
  · have hv_ne_r : v ≠ r := fun hvr ↦ hvu (hvr ▸ hr.2.2.2 u)
    obtain ⟨w, hwv, _⟩ := hr.2.2.1 v hv_ne_r
    have hlt := (zero hwv).trans_lt (card_pos.mpr ⟨i₀, hi₀⟩)
    exact improve hwv hlt ⟨_, r, swapNonAncestor R hr hwv hvu⟩ fun _ h _ ↦ h

/-- Some unrestricted single-tree optimum retains the unanimous arcs (Lemma 2).
No observed-union condition is imposed on its remaining arcs. -/
theorem exists_unanimous_single {V I : Type*} [DecidableEq V] [Finite V]
    (T : I → Tree V) (A : Finset I) (hne : A.Nonempty) :
    ∃ R, (∀ Q, cost T A R ≤ cost T A Q) ∧ RetainsCommon T A R := by
  classical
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
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (T : Fin n → Tree V) :
    ∃ (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V), Optimal T σ R ∧
      ∀ s, RetainsCommon T (univ.filter (σ.1 · = s)) (R s) := by
  obtain ⟨σ, R, hopt⟩ := exists_optimal hk hkn T
  have hfixed := (fixed_optimum_iff T σ R).mp fun S ↦ hopt σ S
  refine ⟨σ, R, hopt, fun s ↦ ?_⟩
  obtain ⟨i, hi⟩ := σ.2 s
  have hne : (univ.filter (σ.1 · = s)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  exact retainsCommon_of_forall_cost_le T _ hne (hfixed s)

end ParentChildConsensus
