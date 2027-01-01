/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1036.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.GraphTheory.ErdosProblem1036Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.GraphTheory.ErdosProblem1036
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Erdős–Hajnal bound for induced subgraphs

`MathlibExt.GraphTheory.ErdosProblem1036Wanted.erdosHajnal_holds` counts graphs by
their adjacency patterns on a tuple of vertices. If too few patterns occur, groups of
vertices with a common pattern can be accumulated on one side of a forbidden biclique.

Historical source cited in the theorem statement, Erdős–Hajnal [ErHa89b] (not read; unverified).
-/
@[expose] public section

open Filter

namespace MathlibExt.GraphTheory.ErdosProblem1036Wanted

section Helpers

open Finset SimpleGraph Real

variable {n a L d r m : ℕ} (G : SimpleGraph (Fin n))

private def label (t : Fin a → Fin n) (x : Fin n) : Set (Fin a) :=
  {i | G.Adj x (t i)}

open scoped Classical in
private noncomputable def splitters (x y : Fin n) :=
  univ.filter fun z => ¬ (G.Adj x z ↔ G.Adj y z)

-- Cover all unsuccessful tuples by boxes indexed by pairs of vertices.
private lemma sample (h : n ^ 2 * (n - d) ^ a < n ^ a) :
    ∃ t : Fin a → Fin n, ∀ x y, label G t x = label G t y → #(splitters G x y) ≤ d := by
  classical
  let pairs := (univ : Finset (Fin n × Fin n)).filter fun p => d < #(splitters G p.1 p.2)
  let box (p : Fin n × Fin n) :=
    Fintype.piFinset fun _ : Fin a => (splitters G p.1 p.2)ᶜ
  have bound : #(pairs.biUnion box) ≤ n ^ 2 * (n - d) ^ a := by
    refine (card_biUnion_le_card_mul pairs box ((n - d) ^ a) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa [pow_two] using card_le_univ pairs))
    intro p hp
    simp only [box, Fintype.card_piFinset_const, card_compl, Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (mem_filter.mp hp).2.le _) _
  have small : #(pairs.biUnion box) < #(univ : Finset (Fin a → Fin n)) := by
    simpa using bound.trans_lt h
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨t, fun x y same => le_of_not_gt fun large => ht (mem_biUnion.mpr
    ⟨(x, y), mem_filter.mpr ⟨mem_univ _, large⟩, Fintype.mem_piFinset.mpr ?_⟩)⟩
  intro i
  exact mem_compl.mpr fun hz => (mem_filter.mp hz).2 (Set.ext_iff.mp same i)

-- Each step keeps at least a third of the right side. Accumulate the left vertices
-- separately according to whether they see all or none of the surviving right side.
private lemma accumulate {α : Type} [DecidableEq α] (p : Fin n → α)
    (close : ∀ x y, p x = p y → #(splitters G x y) ≤ d)
    (pos : 0 < L) (cost : L + L * d ≤ r) (W Y : Finset (Fin n))
    (left : #(univ.image p) * L + m * L < #W) (right : 3 ^ m * r ≤ #Y) :
    ∃ A B Z : Finset (Fin n), A ⊆ W ∧ B ⊆ W ∧ Z ⊆ Y ∧ r ≤ #Z ∧
      #A + #B = m * L ∧ (∀ x ∈ A, ∀ y ∈ Z, G.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ Z, Gᶜ.Adj x y) := by
  classical
  induction m generalizing W Y with
  | zero => exact ⟨∅, ∅, Y, by simpa using right⟩
  | succ m ih =>
    rw [Nat.succ_mul] at left
    rw [pow_succ', mul_assoc] at right
    obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun x (_ : x ∈ W) => mem_image_of_mem p (mem_univ x))
      (show #(univ.image p) * L < #W by omega)
    obtain ⟨U, hu, size⟩ := exists_subset_card_eq hb.le
    have sub : U ⊆ W := hu.trans (filter_subset _ _)
    obtain ⟨v, hv⟩ := card_pos.mp (pos.trans_eq size.symm)
    let E := U ∪ U.biUnion (splitters G v)
    have he : #E ≤ r := by
      refine (card_union_le _ _).trans ((Nat.add_le_add_left
        (card_biUnion_le_card_mul U (splitters G v) d ?_) _).trans ?_)
      · exact fun x hx => close v x ((mem_filter.mp (hu hv)).2.trans (mem_filter.mp (hu hx)).2.symm)
      · rwa [size]
    let R := Y \ E
    have big : 2 * (3 ^ m * r) ≤ #R := by
      have := le_card_sdiff E Y
      have hr : r ≤ 3 ^ m * r := Nat.le_mul_of_pos_left _ (by positivity)
      unfold R
      omega
    have step : ∃ Z ⊆ R, 3 ^ m * r ≤ #Z ∧
        ((∀ x ∈ U, ∀ y ∈ Z, G.Adj x y) ∨ (∀ x ∈ U, ∀ y ∈ Z, Gᶜ.Adj x y)) := by
      have same (x) (hx : x ∈ U) (y) (hy : y ∈ R) : G.Adj v y ↔ G.Adj x y := by
        by_contra bad
        exact (mem_sdiff.mp hy).2 (mem_union_right _ (mem_biUnion.mpr
          ⟨x, hx, mem_filter.mpr ⟨mem_univ _, bad⟩⟩))
      by_cases h : 3 ^ m * r ≤ #(R.filter (G.Adj v))
      · exact ⟨_, filter_subset _ _, h, .inl fun x hx y hy =>
          (same x hx y (mem_filter.mp hy).1).mp (mem_filter.mp hy).2⟩
      refine ⟨R.filter (fun y => ¬ G.Adj v y), filter_subset _ _, by
        have := card_filter_add_card_filter_not (s := R) (G.Adj v)
        omega, .inr ?_⟩
      intro x hx y hy
      obtain ⟨hy, hn⟩ := mem_filter.mp hy
      exact ⟨fun e => (mem_sdiff.mp hy).2 (mem_union_left _ (e ▸ hx)),
        fun adj => hn ((same x hx y hy).mpr adj)⟩
    obtain ⟨S, hs, hsize, hall⟩ := step
    obtain ⟨A, B, Z, ha, hb', hz, hr, hc, hA, hB⟩ := ih (W \ U) S
      (by have := card_sdiff_add_card_eq_card sub; omega) hsize
    have hzy := hz.trans (hs.trans (sdiff_subset : R ⊆ Y))
    rcases hall with h | h
    · have dis : Disjoint A U := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (ha hx)).2
      refine ⟨A ∪ U, B, Z, union_subset (ha.trans sdiff_subset) sub, hb'.trans sdiff_subset,
        hzy, hr, by rw [card_union_of_disjoint dis, Nat.succ_mul]; omega, ?_, hB⟩
      exact fun x hx y hy => (mem_union.mp hx).elim (fun k => hA x k y hy)
        (fun k => h x k y (hz hy))
    · have dis : Disjoint B U := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hb' hx)).2
      refine ⟨A, B ∪ U, Z, ha.trans sdiff_subset, union_subset (hb'.trans sdiff_subset) sub,
        hzy, hr, by rw [card_union_of_disjoint dis, Nat.succ_mul]; omega, hA, ?_⟩
      exact fun x hx y hy => (mem_union.mp hx).elim (fun k => hB x k y hy)
        (fun k => h x k y (hz hy))

private lemma biclique {k : ℕ} {A Z : Finset (Fin n)} (ha : k ≤ #A) (hz : k ≤ #Z)
    (h : ∀ x ∈ A, ∀ y ∈ Z, G.Adj x y) :
    (completeBipartiteGraph (Fin k) (Fin k)).IsContained G := by
  obtain ⟨X, hx, hX⟩ := exists_subset_card_eq ha
  obtain ⟨Y, hy, hY⟩ := exists_subset_card_eq hz
  apply completeBipartiteGraph_isContained_iff.mpr
  refine ⟨X, Y, by simpa using hX, by simpa using hY, ?_⟩
  intro x hxx y hyy
  exact h x (hx hxx) y (hy hyy)

-- Canonical representatives allow us to forget the original vertex names.
private lemma canon :
    ∃ f : Set (Fin n) → Set (Fin n), (∀ s, Nonempty (G.induce s ≃g G.induce (f s))) ∧
      ∀ s t, (G.induce (f s) ≃g G.induce (f t)) → f s = f t := by
  let R : Setoid (Set (Fin n)) :=
    ⟨fun s t => Nonempty (G.induce s ≃g G.induce t),
      ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩⟩
  refine ⟨fun s => (Quotient.mk R s).out, fun s => Quotient.exact
    (Quotient.out_eq (Quotient.mk R s)).symm, ?_⟩
  intro s t e
  have h : Quotient.mk R (Quotient.mk R s).out = Quotient.mk R (Quotient.mk R t).out :=
    Quotient.sound ⟨e⟩
  rw [Quotient.out_eq, Quotient.out_eq] at h
  exact congrArg Quotient.out h

-- In each representative, specifying the images of the sample recovers the chosen
-- set of labels by reading all the patterns and removing those of the sample itself.
open scoped Classical in
private lemma encode (t : Fin a → Fin n) :
    ∃ S : Finset (Set (Fin n)), (S : Set _).Pairwise
      (fun s u => IsEmpty (G.induce s ≃g G.induce u)) ∧
      ∃ b : ℕ, #(univ.image (label G t)) ≤ b + a ∧ 2 ^ b ≤ #S * n ^ a := by
  classical
  obtain ⟨f, iso, uniq⟩ := canon G
  let S := univ.image f
  let M := univ.image (fun i => label G t (t i))
  let P := univ.image (label G t) \ M
  refine ⟨S, ?_, #P, card_le_card_sdiff_add_card.trans (Nat.add_le_add_left
    (show #M ≤ a from card_image_le.trans (by simp)) _), ?_⟩
  · intro s hs u hu ne
    obtain ⟨x, _, rfl⟩ := mem_image.mp hs
    obtain ⟨y, _, rfl⟩ := mem_image.mp hu
    exact ⟨fun e => ne (uniq x y e)⟩
  let vertices (U : Finset (Set (Fin a))) := {x | label G t x ∈ U ∪ M}
  let e (U) := (iso (vertices U)).some
  let marks (U) (i) : vertices U :=
    ⟨t i, mem_union_right _ (mem_image_of_mem (fun j => label G t (t j)) (mem_univ i))⟩
  let code (U) := (f (vertices U), fun i => (e U (marks U i)).val)
  let decode (c : Set (Fin n) × (Fin a → Fin n)) :=
    c.1.toFinset.image (label G c.2) \ M
  have inverse (U) (hU : U ∈ P.powerset) : decode (code U) = U := by
    have read (x : vertices U) : label G (code U).2 (e U x).val = label G t x.val := by
      ext i
      exact (e U).map_adj_iff (v := x) (w := marks U i)
    ext b
    constructor
    · intro hb
      obtain ⟨hb, hm⟩ := mem_sdiff.mp hb
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      obtain ⟨x, hx⟩ := (e U).surjective ⟨y, Set.mem_toFinset.mp hy⟩
      have he := read x
      rw [hx] at he
      have hmem : label G (code U).2 y ∈ U ∪ M := he.symm ▸ x.property
      exact (mem_union.mp hmem).resolve_right hm
    · intro hb
      obtain ⟨h, hm⟩ := mem_sdiff.mp (mem_powerset.mp hU hb)
      obtain ⟨x, _, rfl⟩ := mem_image.mp h
      let w : vertices U := ⟨x, mem_union_left _ hb⟩
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_, Set.mem_toFinset.mpr (e U w).property, read w⟩, hm⟩
  have bound : #P.powerset ≤ #(S ×ˢ (univ : Finset (Fin a → Fin n))) := by
    apply card_le_card_of_injOn code
    · exact fun U _ => mem_product.mpr ⟨mem_image_of_mem f (mem_univ _), mem_univ _⟩
    · exact fun U hu V hv eq => (inverse U hu).symm.trans
        ((congrArg decode eq).trans (inverse V hv))
  simpa using bound

private lemma sample_cost (hd : d < n) (ha : 2 * log n * n < (a : ℝ) * d) :
    n ^ 2 * (n - d) ^ a < n ^ a := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hp : (0 : ℝ) < n - (d : ℝ) := sub_pos.mpr (by exact_mod_cast hd)
  have h := log_le_sub_one_of_pos (div_pos hp hn)
  rw [log_div hp.ne' hn.ne', sub_div, div_self hn.ne'] at h
  have hl : 2 * log n + a * log (n - (d : ℝ)) < a * log n := by
    have ht := (lt_div_iff₀ hn).mpr ha
    rw [mul_div_assoc] at ht
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)]
  rw [← Nat.cast_sub hd.le] at hl hp
  have goal : (n : ℝ) ^ 2 * (↑(n - d) : ℝ) ^ a < (n : ℝ) ^ a := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, Nat.cast_ofNat]
    exact hl
  exact_mod_cast goal

private lemma profit {s b : ℕ} (hn : 0 < n) (hl : 0 < L)
    (many : n ≤ 2 * ((b + a) * L)) (cost : 8 * (L : ℝ) * a * (log n + 1) ≤ n)
    (code : 2 ^ b ≤ s * n ^ a) :
    (2 : ℝ) ^ ((1 / (8 * (L : ℝ))) * n) ≤ s := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_mul] at code
    exact (by positivity : 0 < 2 ^ b).not_ge code
  have hc : (2 : ℝ) ^ b ≤ s * (n : ℝ) ^ a := by exact_mod_cast code
  have h := log_le_log (by positivity) hc
  rw [log_pow, log_mul (by positivity) (by positivity), log_pow] at h
  have h2 : 1 / 2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have upper : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb : (n : ℝ) / (8 * L) ≤ (b + (a : ℝ)) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (n : ℝ) ≤ 2 * ((b + (a : ℝ)) * L) by exact_mod_cast many]
  have ha : (a : ℝ) * (log n + 1) ≤ n / (8 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by norm_num),
    one_div, inv_mul_eq_div]
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left upper (show 0 ≤ (n : ℝ) / (8 * L) by positivity),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn))]

variable {q : ℕ}

-- With 2q steps, at least q groups contribute to the same side of the dichotomy.
private lemma abundance {α : Type} [DecidableEq α] (p : Fin n → α)
    (close : ∀ x y, p x = p y → #(splitters G x y) ≤ r ^ 2)
    (hl : 0 < L) (hq : 1 ≤ q) (hr : r = 2 ^ q) (room : 4 * L * q ≤ r)
    (hn : r ^ 8 ≤ n) {u : ℝ} (hu : u < 2 * ((q * L : ℕ) : ℝ)) (hG : NoLargeBiclique G u) :
    n ≤ 2 * (#(univ.image p) * L) := by
  classical
  have hr2 : 2 ≤ r := hr.symm ▸ Nat.le_self_pow (by omega) 2
  have hr3 : r ≤ r ^ 3 := Nat.le_self_pow (by decide) _
  have hL : 2 * L ≤ r := by nlinarith
  have hcost : L + L * r ^ 2 ≤ r ^ 3 := by
    have h : 1 ≤ r ^ 2 := one_le_pow₀ (by omega)
    nlinarith [Nat.mul_le_mul_right (r ^ 2) hL, Nat.mul_le_mul_left L h]
  have hright : 3 ^ (2 * q) * r ^ 3 ≤ n := by
    calc
      _ ≤ 4 ^ (2 * q) * r ^ 3 := by gcongr; decide
      _ = r ^ 7 := by rw [hr, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, ← pow_add,
          ← pow_mul]; ring_nf
      _ ≤ r ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ n := hn
  have hsmall : 4 * L * q ≤ n := room.trans ((Nat.le_self_pow (by decide) r).trans hn)
  by_contra! few
  have hleft : #(univ.image p) * L + 2 * q * L < n := by
    rw [mul_right_comm 2 q L]
    nlinarith
  obtain ⟨A, B, Z, _, _, _, hz, hc, ha, hb⟩ := accumulate G p close hl hcost univ univ
    (by simpa using hleft : #(univ.image p) * L + 2 * q * L < #(univ : Finset (Fin n)))
    (by simpa using hright)
  have hZ : q * L ≤ #Z := le_trans (by nlinarith : q * L ≤ r) (hr3.trans hz)
  apply hu.not_ge
  apply hG
  rw [mul_assoc] at hc
  rcases le_total (#A) (#B) with h | h
  · exact Or.inr (biclique Gᶜ (by omega) hZ hb)
  · exact Or.inl (biclique G (by omega) hZ ha)

private lemma finite_bound {u : ℝ} (hl : 0 < L) (hq : 1 ≤ q)
    (room : 512 * L * q ≤ 2 ^ q) (hn : (2 ^ q) ^ 8 ≤ n)
    (hu : u < 2 * ((q * L : ℕ) : ℝ)) (hlog : log n ≤ 16 * (q : ℝ)) (hG : NoLargeBiclique G u) :
    HasManyNonIsomorphicInducedSubgraphs G ((2 : ℝ) ^ ((1 / (8 * (L : ℝ))) * n)) := by
  classical
  let r := 2 ^ q
  let a := n / r + 1
  have hr : 2 ≤ r := Nat.le_self_pow (by omega) 2
  have hd : r ^ 2 < n :=
    (pow_lt_pow_right₀ (by omega : 1 < r) (by decide : 2 < 8)).trans_le hn
  have hrn := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hd
  have hlow : (n : ℝ) ≤ a * (r : ℝ) := by
    norm_cast
    unfold a
    rw [Nat.succ_mul]
    have := Nat.mod_add_div n r
    have := Nat.mod_lt n (by omega : 0 < r)
    rw [mul_comm (n / r)]
    omega
  have hhigh : (a : ℝ) * r ≤ 2 * n := by
    norm_cast
    unfold a
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self n r
    omega
  have budget : 512 * (L : ℝ) * q ≤ r := by exact_mod_cast room
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl' : (1 : ℝ) ≤ L := by exact_mod_cast hl
  have hsep : 2 * log n * n < (a : ℝ) * ↑(r ^ 2) := by
    have h : 2 * log n < r := by nlinarith
    rw [Nat.cast_pow]
    linarith [mul_lt_mul_of_pos_right h (show (0 : ℝ) < n by exact_mod_cast Nat.zero_lt_of_lt hd),
      mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α := ℝ) r)]
  have hcost : 8 * (L : ℝ) * a * (log n + 1) ≤ n := by
    have h : 16 * (L : ℝ) * (log n + 1) ≤ (r : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) L)]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) a)]
  obtain ⟨t, ht⟩ := sample G (sample_cost hd hsep)
  have hp := abundance G (label G t) ht hl hq rfl (by unfold r; nlinarith) hn hu hG
  obtain ⟨S, hs, b, hb, hc⟩ := encode G t
  refine ⟨S, hs, ?_⟩
  rw [Set.ncard_coe_finset]
  exact profit (Nat.zero_lt_of_lt hd) hl (hp.trans (by gcongr)) hcost hc

private lemma eventually_budget (L : ℕ) (hl : 0 < L) :
    ∀ᶠ q : ℕ in atTop, 512 * L * q ≤ 2 ^ q := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / (512 * L) by positivity))] with q hq
  have h' := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hq
  rw [pow_one, one_mul, mul_comm] at h'
  exact_mod_cast h'.le

end Helpers

open Real in
/--
Resolved true: Shelah proved the Erdos-Renyi question: an n-vertex graph with no clique or
independent set larger than c log n has 2^{Omega_c(n)} pairwise non-isomorphic induced
subgraphs. mainClaim matches, with natural log since the constant absorbs the base. alonHajnal
is the weaker exp(n (log n)^{-O(log log n)}) bound and is also implied by mainClaim. erdosHajnal
assumes no balanced biclique K_{k,k} with 2k > c log n in G or its complement. A clique on 2k
vertices contains K_{k,k}, so that hypothesis bounds clique and independence numbers by c log n
+ 2, and mainClaim (with a larger c) implies erdosHajnal as well. This records external
mathematics; no external Lean proof was replayed or imported by this migration. This target
holds: Erdos-Hajnal [ErHa89b]; also a corollary of mainClaim via the clique-contains-biclique
argument. Source: Erdos Problems #1036, https://www.erdosproblems.com/1036; formal-conjectures
ErdosProblems/1036.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1036.lean.
Moved from `OpenConjectures/GraphTheory/ErdosProblem1036`.
-/
public theorem erdosHajnal_holds : erdosHajnal
    := by
  intro c hc
  obtain ⟨L, hL⟩ := exists_nat_gt (8 * c)
  have hl : 0 < L := by exact_mod_cast (show (0 : ℝ) < L by linarith)
  refine ⟨1 / (8 * L), by positivity, ?_⟩
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have steps : Tendsto (fun n : ℕ => ⌊log n / 8⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (logs.atTop_div_const (by norm_num : (0 : ℝ) < 8))
  filter_upwards [steps.eventually_ge_atTop 1, steps.eventually (eventually_budget L hl),
    eventually_ge_atTop 1] with n hq room hn G hG
  let q := ⌊log n / 8⌋₊
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have upper : log n ≤ 16 * (q : ℝ) := by
    have h : log n / 8 < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine finite_bound G hl hq room ?_ ?_ upper hG
  · have lower : (q : ℝ) ≤ log n / 8 := Nat.floor_le (div_nonneg (log_nonneg hn') (by norm_num))
    have h : ((2 : ℝ) ^ q) ^ 8 ≤ n := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_pow, log_pow]
      norm_num
      have ht : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) q)]
    exact_mod_cast h
  · rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left upper hc.le,
      mul_lt_mul_of_pos_left hL (by linarith : 0 < (q : ℝ))]

end MathlibExt.GraphTheory.ErdosProblem1036Wanted
