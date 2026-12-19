/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ThreeDMToFourBin
public import CSLibExt.Computability.Complexity.Karp.Color

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loopless 3-COLOR to `PMPM2|chains; p_i=1|Σw_iC_i`

Internal Stage 3 combinatorial reduction from loopless 3-COLOR (`Cslib.Complexity.Karp.edgeGraph`)
to 3-dimensional matching (`ThreeDimensionalMatching.ThreeDimensionalMatchingFeasible`), together
with its composition with Stages 1 and 2 (`colorToMPM`, `colorToMPM_wellFormed`, and
`colorToMPM_feasible_iff`).

The 3-COLOR to 3-DIMENSIONAL MATCHING construction (free, pass, absorb, and port triples) and the
resulting combined reduction `colorToMPM` are derived here. For the 3-DIMENSIONAL MATCHING
definitions imported via `ThreeDMToFourBin`: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 3-DIMENSIONAL MATCHING (not read; unverified), and R. M. Karp,
Reducibility among combinatorial problems (1972) (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
namespace Internal

open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
  (ThreeDimensionalMatchingFeasible)

-- Stage 3: 3-COLOR to 3-dimensional matching.

-- Rank of `w ∉ {u, v}` among `{0, …, n - 1} \ {u, v}`.
def dummyRank (u v w : ℕ) : ℕ :=
    w - (if u < w then 1 else 0) - (if v < w then 1 else 0)

-- The `3 * m` edge-free triples (color `c`).
def freeTriples (n m c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range m).map fun e =>
    (3 * n * m + e * (n + 1) + 2, 3 * n * m + e * (n + 1) + c, 3 * n * m + e * (n + 1) + n)

-- The `n * m` pass triples for color `c`.
def passTriples (n m c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun v =>
  (List.range m).map fun e =>
      (3 * (e * n + v) + c, 3 * (e * n + v) + c, 3 * n * m + e * (n + 1) + v)

-- The `n * m` absorb triples for color `c`.
def absorbTriples (n m c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun v =>
  (List.range m).map fun e =>
      (3 * (e * n + v) + c, 3 * (((e + 1) % m) * n + v) + c, 3 * (e * n + v) + c)

-- The `n * m` port-consumption triples for color `c`.
def portTriples (n : ℕ) (es : List (ℕ × ℕ)) (c : ℕ) : List (ℕ × ℕ × ℕ) :=
  let m := es.length
  (List.range n).flatMap fun v =>
  (List.range m).map fun e =>
      let uv := es.getD e (0, 0)
      if v = uv.1 then
        (3 * n * m + e * (n + 1), 3 * n * m + e * (n + 1) + c, 3 * (e * n + v) + c)
      else if v = uv.2 then
        (3 * n * m + e * (n + 1) + 1, 3 * n * m + e * (n + 1) + c, 3 * (e * n + v) + c)
      else
        let d := dummyRank uv.1 uv.2 v
        (3 * n * m + e * (n + 1) + 3 + d, 3 * n * m + e * (n + 1) + 3 + d, 3 * (e * n + v) + c)

-- All `(9 * n + 3) * es.length` triples of the 3-COLOR-to-3DM construction.
def colorTriples (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  let m := es.length
  (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
  (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2) ++
  (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
  (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2)

-- The `4 * p` items of the exact 4-bin packing instance produced from `(n, es)`.
def colorItems (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  fourBinItems ((4 * n + 1) * es.length) (3 * n * es.length) (colorTriples n es)

-- The full instance-level reduction from loopless 3-COLOR to `PMPM2|chains; p_i=1|Σw_iC_i`.
def colorToMPM (n : ℕ) (es : List (ℕ × ℕ)) :
    MPMParallelTwoMachinesUnitChainsWeightedCompletionInstance :=
  let m := es.length
  toMPM ((9 * n + 3) * m) (binTarget ((4 * n + 1) * m)) (colorItems n es)

private theorem dummyRank_lt {n u v w : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (hw : w < n) (hwu : w ≠ u) (hwv : w ≠ v) : dummyRank u v w < n - 2 := by
  unfold dummyRank; split_ifs <;> omega

private theorem dummyRank_inj {u v w₁ w₂ : ℕ} (huv : u ≠ v) (hw1u : w₁ ≠ u) (hw1v : w₁ ≠ v)
    (hw2u : w₂ ≠ u) (hw2v : w₂ ≠ v) (heq : dummyRank u v w₁ = dummyRank u v w₂) : w₁ = w₂ := by
  unfold dummyRank at heq; split_ifs at heq <;> omega

private theorem dummyRank_exists_unique {n u v d : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (hd : d < n - 2) :
    ∃! w : ℕ, w < n ∧ w ≠ u ∧ w ≠ v ∧ dummyRank u v w = d := by
  let S : Finset ℕ := ((Finset.range n).erase u).erase v
  have hS_mem : ∀ w, w ∈ S ↔ w < n ∧ w ≠ u ∧ w ≠ v := fun w => by
    simp only [S, Finset.mem_erase, Finset.mem_range]; tauto
  have hScard : S.card = n - 2 := by
    have hu_in : u ∈ Finset.range n := Finset.mem_range.2 hu
    have hv_in : v ∈ (Finset.range n).erase u :=
      Finset.mem_erase.2 ⟨huv.symm, Finset.mem_range.2 hv⟩
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu_in, Finset.card_range]; omega
  have hinj : Set.InjOn (dummyRank u v) S := fun a ha b hb h =>
    dummyRank_inj huv ((hS_mem a).1 ha).2.1 ((hS_mem a).1 ha).2.2
      ((hS_mem b).1 hb).2.1 ((hS_mem b).1 hb).2.2 h
  have himg_sub : S.image (dummyRank u v) ⊆ Finset.range (n - 2) := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have hwm := (hS_mem w).1 hw
    exact Finset.mem_range.2 (dummyRank_lt hu hv huv hwm.1 hwm.2.1 hwm.2.2)
  have himg : S.image (dummyRank u v) = Finset.range (n - 2) :=
    Finset.eq_of_subset_of_card_le himg_sub (by
      rw [Finset.card_image_of_injOn hinj, hScard, Finset.card_range])
  have hd_mem : d ∈ S.image (dummyRank u v) := himg ▸ Finset.mem_range.2 hd
  obtain ⟨w, hw, hwd⟩ := Finset.mem_image.1 hd_mem
  have hwm := (hS_mem w).1 hw
  refine ⟨w, ⟨hwm.1, hwm.2.1, hwm.2.2, hwd⟩, fun w' hw' => ?_⟩
  exact dummyRank_inj huv hw'.2.1 hw'.2.2.1 hwm.2.1 hwm.2.2 (hw'.2.2.2.trans hwd.symm)

private theorem length_colorTriples (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  have hfree (c : ℕ) : (freeTriples n es.length c).length = es.length := by
    simp [freeTriples]
  have hflat : ∀ (A B : ℕ) (f : ℕ → ℕ → ℕ × ℕ × ℕ),
      ((List.range A).flatMap fun a => (List.range B).map (f a)).length = A * B := by
    intro A B f
    induction A with
    | zero => simp
    | succ A ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        List.length_map, List.length_range]
      ring
  have hpass (c : ℕ) : (passTriples n es.length c).length = n * es.length := hflat n es.length _
  have habs (c : ℕ) : (absorbTriples n es.length c).length = n * es.length := hflat n es.length _
  have hport (c : ℕ) : (portTriples n es c).length = n * es.length := hflat n es.length _
  simp only [colorTriples, List.length_append, hfree, hpass, habs, hport]
  ring

private theorem filter_range_map_len {α : Type*} (A : ℕ) (f : ℕ → α) (P : α → Bool) :
    (((List.range A).map f).filter P).length =
      (Finset.univ.filter fun a : Fin A => P (f a.1) = true).card := by
  have h1 : (((List.range A).map f).filter P).length =
      ((List.finRange A).filter fun a => P (f a.1)).length := by
    have hr : (List.range A).map f = (List.finRange A).map fun a => f a.1 := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rw [hr, List.filter_map, List.length_map]; rfl
  rw [h1, ← List.toFinset_card_of_nodup ((List.nodup_finRange A).filter _)]
  congr 1; ext a; simp

private theorem filter_flatMap_range_len {α : Type*} (A B : ℕ) (f : ℕ → ℕ → α) (P : α → Bool) :
    (((List.range A).flatMap fun a => (List.range B).map (f a)).filter P).length =
      (Finset.univ.filter fun p : Fin A × Fin B => P (f p.1.1 p.2.1) = true).card := by
  have hsum : (((List.range A).flatMap fun a => (List.range B).map (f a)).filter P).length =
      ∑ a : Fin A, (Finset.univ.filter fun b : Fin B => P (f a.1 b.1) = true).card := by
    have haux : ∀ k,
        (((List.range k).flatMap fun a => (List.range B).map (f a)).filter P).length =
        ((List.range k).map fun a =>
          (Finset.univ.filter fun b : Fin B => P (f a b.1) = true).card).sum := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.filter_append,
          List.length_append, ih, filter_range_map_len, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
    rw [haux A]
    have hfin : ∀ (g : ℕ → ℕ) (k : ℕ), ((List.range k).map g).sum = ∑ a : Fin k, g a.1 := by
      intro g k; induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl
    exact hfin _ A
  rw [hsum]
  have hpart : (Finset.univ.filter fun p : Fin A × Fin B => P (f p.1.1 p.2.1) = true) =
      Finset.univ.biUnion fun a : Fin A =>
        (Finset.univ.filter fun b : Fin B => P (f a.1 b.1) = true).map
          ⟨fun b => (a, b), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
    exact ⟨fun h => ⟨a, b, h, rfl⟩,
      by rintro ⟨a', b', h, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => (Finset.card_map _).symm
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_map] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
    exact hne (Prod.mk.inj heq).1.symm

private theorem colorTriples_bounds (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ∀ t ∈ colorTriples n es,
      t.1 < (4 * n + 1) * es.length ∧
      t.2.1 < (4 * n + 1) * es.length ∧
      t.2.2 < (4 * n + 1) * es.length := by
  set m := es.length
  set q := (4 * n + 1) * m
  have hbase : ∀ e < m, ∀ r < n + 1, 3 * n * m + e * (n + 1) + r < q := fun e he r hr => by
    have : e * (n + 1) + r < m * (n + 1) := by nlinarith
    have : q = 3 * n * m + m * (n + 1) := by dsimp [q]; ring
    omega
  have hgrid : ∀ v < n, ∀ e < m, ∀ c < 3, 3 * (e * n + v) + c < q := fun v hv e he c hc => by
    have : e * n + v < m * n := by nlinarith
    have : 3 * n * m = 3 * (m * n) := by ring
    have : 3 * n * m ≤ q := by dsimp [q]; nlinarith
    omega
  have hfr : ∀ c < 3, ∀ t ∈ freeTriples n m c, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
    intro c hc t ht
    simp only [freeTriples, List.mem_map, List.mem_range] at ht
    obtain ⟨e, he, rfl⟩ := ht
    exact ⟨hbase e he 2 (by omega), hbase e he c (by omega), hbase e he n (by omega)⟩
  have hpa : ∀ c < 3, ∀ t ∈ passTriples n m c, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
    intro c hc t ht
    simp only [passTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨v, hv, e, he, rfl⟩ := ht
    exact ⟨hgrid v hv e he c hc, hgrid v hv e he c hc, hbase e he v (by omega)⟩
  have hab : ∀ c < 3, ∀ t ∈ absorbTriples n m c, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
    intro c hc t ht
    simp only [absorbTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨v, hv, e, he, rfl⟩ := ht
    exact ⟨hgrid v hv e he c hc,
      hgrid v hv ((e + 1) % m) (Nat.mod_lt _ (by omega)) c hc, hgrid v hv e he c hc⟩
  have hpo : ∀ c < 3, ∀ t ∈ portTriples n es c, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := by
    intro c hc t ht
    simp only [portTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
    obtain ⟨v, hv, e, he, rfl⟩ := ht
    have he_mem : es.getD e (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    have heb := hes _ he_mem
    have hg := hgrid v hv e he c hc
    split_ifs with h1 h2
    · exact ⟨hbase e he 0 (by omega), hbase e he c (by omega), hg⟩
    · exact ⟨hbase e he 1 (by omega), hbase e he c (by omega), hg⟩
    · have hd := dummyRank_lt heb.1 heb.2.1 heb.2.2 hv h1 h2
      have hb := hbase e he (3 + dummyRank (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 v) (by omega)
      exact ⟨by simpa only [Nat.add_assoc] using hb, by simpa only [Nat.add_assoc] using hb, hg⟩
  intro t ht
  simp only [colorTriples, List.mem_append] at ht
  rcases ht with ((((ht | ht) | ht) | ((ht | ht) | ht)) | ((ht | ht) | ht)) | ((ht | ht) | ht)
  · exact hfr 0 (by decide) t ht
  · exact hfr 1 (by decide) t ht
  · exact hfr 2 (by decide) t ht
  · exact hpa 0 (by decide) t ht
  · exact hpa 1 (by decide) t ht
  · exact hpa 2 (by decide) t ht
  · exact hab 0 (by decide) t ht
  · exact hab 1 (by decide) t ht
  · exact hab 2 (by decide) t ht
  · exact hpo 0 (by decide) t ht
  · exact hpo 1 (by decide) t ht
  · exact hpo 2 (by decide) t ht

private theorem grid_inj {n v₁ v₂ e₁ e₂ c₁ c₂ : ℕ}
    (hv1 : v₁ < n) (hv2 : v₂ < n) (hc1 : c₁ < 3) (hc2 : c₂ < 3)
    (heq : 3 * (e₁ * n + v₁) + c₁ = 3 * (e₂ * n + v₂) + c₂) :
    v₁ = v₂ ∧ e₁ = e₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by omega
  have hq : e₁ * n + v₁ = e₂ * n + v₂ := by omega
  have hmod := congrArg (· % n) hq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
  have hmul : e₁ * n = e₂ * n := Nat.add_right_cancel (hmod ▸ hq)
  have he : e₁ = e₂ := Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact ⟨hmod, he, hc⟩

private theorem block_inj {n m e₁ e₂ r₁ r₂ : ℕ}
    (hr1 : r₁ < n + 1) (hr2 : r₂ < n + 1)
    (heq : 3 * n * m + e₁ * (n + 1) + r₁ = 3 * n * m + e₂ * (n + 1) + r₂) :
    e₁ = e₂ ∧ r₁ = r₂ := by
  have hq : e₁ * (n + 1) + r₁ = e₂ * (n + 1) + r₂ := by omega
  have hmod := congrArg (· % (n + 1)) hq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
  have hmul : e₁ * (n + 1) = e₂ * (n + 1) := Nat.add_right_cancel (hmod ▸ hq)
  have he : e₁ = e₂ := Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact ⟨he, hmod⟩

private theorem grid_lt_cut {n m v e c : ℕ} (hv : v < n) (he : e < m) (hc : c < 3) :
    3 * (e * n + v) + c < 3 * n * m := by
  have : e * n + v < m * n := by nlinarith
  have : 3 * n * m = 3 * (m * n) := by ring
  omega

private theorem colorTriples_mults (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let q := (4 * n + 1) * es.length
    let cut := 3 * n * es.length
    (∀ i < q, ((colorTriples n es).filter (fun t => decide (t.1 = i))).length =
      if i < cut then 2 else 3) ∧
    (∀ j < q, ((colorTriples n es).filter (fun t => decide (t.2.1 = j))).length =
      if j < cut then 2 else 3) ∧
    (∀ k < q, ((colorTriples n es).filter (fun t => decide (t.2.2 = k))).length =
      if k < cut then 2 else 3) := by
  set m := es.length
  set q := (4 * n + 1) * m
  set cut := 3 * n * m
  have hcard_zero : ∀ {α : Type} [Fintype α] {P : α → Prop} [DecidablePred P],
      (∀ x, ¬ P x) → (Finset.univ.filter P).card = 0 := by
    intro α _ P _ h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _; exact h x
  have hcard_one : ∀ {α : Type} [Fintype α] {P : α → Prop} [DecidablePred P] (a : α),
      (∀ x, P x ↔ x = a) → (Finset.univ.filter P).card = 1 := by
    intro α _ P _ a h
    have : Finset.univ.filter P = {a} := by ext x; simp [h x]
    rw [this, Finset.card_singleton]
  have hcard_two : ∀ {α : Type} [Fintype α] [DecidableEq α] {P : α → Prop} [DecidablePred P]
      (a b : α), a ≠ b → (∀ x, P x ↔ x = a ∨ x = b) → (Finset.univ.filter P).card = 2 := by
    intro α _ _ P _ a b hab h
    have : Finset.univ.filter P = {a, b} := by ext x; simp [h x]
    rw [this, Finset.card_pair hab]
  have hsplit_filter : ∀ (P : ℕ × ℕ × ℕ → Bool),
      ((colorTriples n es).filter P).length =
      ((freeTriples n m 0).filter P).length + ((freeTriples n m 1).filter P).length +
      ((freeTriples n m 2).filter P).length + ((passTriples n m 0).filter P).length +
      ((passTriples n m 1).filter P).length + ((passTriples n m 2).filter P).length +
      ((absorbTriples n m 0).filter P).length + ((absorbTriples n m 1).filter P).length +
      ((absorbTriples n m 2).filter P).length + ((portTriples n es 0).filter P).length +
      ((portTriples n es 1).filter P).length + ((portTriples n es 2).filter P).length := fun P => by
    simp only [colorTriples, List.filter_append, List.length_append]; ring
  let portT (c : ℕ) (p : Fin n × Fin m) : ℕ × ℕ × ℕ :=
    let uv := es.getD p.2.1 (0, 0)
    if p.1.1 = uv.1 then (cut + p.2.1 * (n + 1), cut + p.2.1 * (n + 1) + c,
      3 * (p.2.1 * n + p.1.1) + c)
    else if p.1.1 = uv.2 then (cut + p.2.1 * (n + 1) + 1, cut + p.2.1 * (n + 1) + c,
      3 * (p.2.1 * n + p.1.1) + c)
    else let d := dummyRank uv.1 uv.2 p.1.1
      (cut + p.2.1 * (n + 1) + 3 + d, cut + p.2.1 * (n + 1) + 3 + d,
        3 * (p.2.1 * n + p.1.1) + c)
  have hfree_c (c : ℕ) (P : ℕ × ℕ × ℕ → Bool) :
      ((freeTriples n m c).filter P).length =
      (Finset.univ.filter fun e : Fin m =>
        P (cut + e.1 * (n + 1) + 2, cut + e.1 * (n + 1) + c,
          cut + e.1 * (n + 1) + n) = true).card :=
    filter_range_map_len m _ P
  have hpass_c (c : ℕ) (P : ℕ × ℕ × ℕ → Bool) :
      ((passTriples n m c).filter P).length =
      (Finset.univ.filter fun p : Fin n × Fin m =>
        P (3 * (p.2.1 * n + p.1.1) + c, 3 * (p.2.1 * n + p.1.1) + c,
          cut + p.2.1 * (n + 1) + p.1.1) = true).card :=
    filter_flatMap_range_len n m _ P
  have habs_c (c : ℕ) (P : ℕ × ℕ × ℕ → Bool) :
      ((absorbTriples n m c).filter P).length =
      (Finset.univ.filter fun p : Fin n × Fin m =>
        P (3 * (p.2.1 * n + p.1.1) + c, 3 * (((p.2.1 + 1) % m) * n + p.1.1) + c,
          3 * (p.2.1 * n + p.1.1) + c) = true).card :=
    filter_flatMap_range_len n m _ P
  have hport_c (c : ℕ) (P : ℕ × ℕ × ℕ → Bool) :
      ((portTriples n es c).filter P).length =
      (Finset.univ.filter fun p : Fin n × Fin m => P (portT c p) = true).card :=
    filter_flatMap_range_len n m _ P
  have hgrid_card : ∀ (c : ℕ) (hc : c < 3) (i : ℕ) (hi : i < cut),
      (Finset.univ.filter fun p : Fin n × Fin m => 3 * (p.2.1 * n + p.1.1) + c = i).card =
        if i % 3 = c then 1 else 0 := by
    intro c hc i hi
    by_cases hmod : i % 3 = c
    · rw [ite_eq_left_iff.2 (fun h => absurd hmod h)]
      have hdiv : i / 3 < m * n := by
        have : cut = 3 * (m * n) := by dsimp [cut]; ring
        omega
      let v0 : Fin n := ⟨(i / 3) % n, Nat.mod_lt _ (by omega)⟩
      let e0 : Fin m := ⟨(i / 3) / n, (Nat.div_lt_iff_lt_mul (by omega)).2 hdiv⟩
      have hrec : 3 * (e0.1 * n + v0.1) + c = i := by
        have h1 := Nat.div_add_mod (i / 3) n
        have h2 := Nat.div_add_mod i 3
        have hcomm : e0.1 * n + v0.1 = n * ((i / 3) / n) + (i / 3) % n := by dsimp [e0, v0]; ring
        omega
      exact hcard_one (v0, e0) fun ⟨v, e⟩ => ⟨fun h => by
        obtain ⟨hv, he, _⟩ := grid_inj v.isLt v0.isLt hc hc (h.trans hrec.symm)
        exact Prod.ext (Fin.ext hv) (Fin.ext he), fun h => by rw [h]; exact hrec⟩
    · rw [ite_eq_right_iff.2 (fun h => absurd h hmod)]
      exact hcard_zero fun ⟨v, e⟩ h => hmod (by omega)
  have hshift_card : ∀ (c : ℕ) (hc : c < 3) (j : ℕ) (hj : j < cut),
      (Finset.univ.filter fun p : Fin n × Fin m =>
        3 * (((p.2.1 + 1) % m) * n + p.1.1) + c = j).card =
        if j % 3 = c then 1 else 0 := by
    intro c hc j hj
    rw [← hgrid_card c hc j hj]
    let rot : Fin n × Fin m → Fin n × Fin m :=
      fun p => (p.1, ⟨(p.2.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)
    have hrot_inj : Function.Injective rot := fun ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h => by
      have hv : v₁ = v₂ := (Prod.mk.inj h).1
      have he : (e₁.1 + 1) % m = (e₂.1 + 1) % m := congrArg Fin.val (Prod.mk.inj h).2
      have he' : e₁.1 = e₂.1 := by
        have h1 := e₁.isLt; have h2 := e₂.isLt
        by_cases ha : e₁.1 + 1 < m <;> by_cases hb : e₂.1 + 1 < m
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he; omega
        · rw [Nat.mod_eq_of_lt ha, show e₂.1 + 1 = m by omega, Nat.mod_self] at he; omega
        · rw [show e₁.1 + 1 = m by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at he; omega
        · omega
      exact Prod.ext hv (Fin.ext he')
    refine Finset.card_bij (fun p _ => rot p) (fun p hp => by simpa [rot] using hp)
      (fun _ _ _ _ h => hrot_inj h) fun ⟨v, e⟩ h => ?_
    let e' : Fin m := ⟨(e.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hrot_e' : (e'.1 + 1) % m = e.1 := by
      have := e.isLt
      by_cases h0 : e.1 = 0
      · simp [e', h0, Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
      · have hlt : e.1 + m - 1 - m = e.1 - 1 := by omega
        have hmod : (e.1 + m - 1) % m = e.1 - 1 := by
          rw [show e.1 + m - 1 = (e.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp [e', hmod, show e.1 - 1 + 1 = e.1 by omega, Nat.mod_eq_of_lt this]
    refine ⟨(v, e'), ?_, Prod.ext rfl (Fin.ext hrot_e')⟩
    simpa [rot, hrot_e'] using h
  refine ⟨?_, ?_, ?_⟩
  · -- Coordinate 1 (`X`).
    intro i hi
    rw [hsplit_filter]
    simp_rw [hfree_c, hpass_c, habs_c, hport_c, decide_eq_true_eq]
    by_cases hcut_i : i < cut
    · rw [ite_eq_left_iff.2 (fun h => absurd hcut_i h)]
      have hf0 : (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + 2 = i).card = 0 :=
        hcard_zero fun e h => by omega
      have hp0 := hgrid_card 0 (by decide) i hcut_i
      have hp1 := hgrid_card 1 (by decide) i hcut_i
      have hp2 := hgrid_card 2 (by decide) i hcut_i
      have hpo0' (c : ℕ) : (Finset.univ.filter fun p : Fin n × Fin m =>
          (portT c p).1 = i).card = 0 :=
        hcard_zero fun p h => by
          dsimp only [portT] at h; split_ifs at h <;> dsimp only at h <;> omega
      rw [hf0, hp0, hp1, hp2, hpo0' 0, hpo0' 1, hpo0' 2]
      have hmod3 : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod3 with h | h | h <;> simp [h]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hcut_i)]
      have hpa0 (c : ℕ) (hc : c < 3) : (Finset.univ.filter fun p : Fin n × Fin m =>
          3 * (p.2.1 * n + p.1.1) + c = i).card = 0 :=
        hcard_zero fun p h => by have := grid_lt_cut (m := m) p.1.isLt p.2.isLt hc; omega
      rw [hpa0 0 (by decide), hpa0 1 (by decide), hpa0 2 (by decide)]
      have hsub_lt : i - cut < m * (n + 1) := by
        have : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
        omega
      let e0 : Fin m := ⟨(i - cut) / (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 hsub_lt⟩
      let r0 : ℕ := (i - cut) % (n + 1)
      have hr0_lt : r0 < n + 1 := Nat.mod_lt _ (by omega)
      have hi_eq : i = cut + e0.1 * (n + 1) + r0 := by
        have h1 := Nat.div_add_mod (i - cut) (n + 1)
        have hcomm : e0.1 * (n + 1) + r0 =
            (n + 1) * ((i - cut) / (n + 1)) + (i - cut) % (n + 1) := by
          dsimp [e0, r0]; ring
        omega
      have heb := hes (es.getD e0.1 (0, 0))
        (by rw [List.getD_eq_getElem _ _ e0.isLt]; exact List.getElem_mem e0.isLt)
      have hfree_eq : (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + 2 = i).card =
          if r0 = 2 then 1 else 0 := by
        by_cases hr2 : r0 = 2
        · rw [ite_eq_left_iff.2 (fun h => absurd hr2 h)]
          exact hcard_one e0 fun e => ⟨fun h => by
            obtain ⟨he, _⟩ := block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hi_eq)
            exact Fin.ext he, fun h => by rw [h, hi_eq, hr2]⟩
        · rw [ite_eq_right_iff.2 (fun h => absurd h hr2)]
          exact hcard_zero fun e h =>
            hr2 (block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hi_eq)).2.symm
      have hport_eq (c : ℕ) : (Finset.univ.filter fun p : Fin n × Fin m =>
          (portT c p).1 = i).card = if r0 = 2 then 0 else 1 := by
        have hstep_p : ∀ p : Fin n × Fin m,
            ((portT c p).1 = i) ↔
            (p.2 = e0 ∧
              (if p.1.1 = (es.getD e0.1 (0, 0)).1 then 0
               else if p.1.1 = (es.getD e0.1 (0, 0)).2 then 1
               else 3 + dummyRank (es.getD e0.1 (0, 0)).1
                 (es.getD e0.1 (0, 0)).2 p.1.1) = r0) := fun ⟨v, e⟩ => by
          have he_b := hes (es.getD e.1 (0, 0))
            (by rw [List.getD_eq_getElem _ _ e.isLt]; exact List.getElem_mem e.isLt)
          constructor
          · intro h
            rw [hi_eq] at h
            dsimp only [portT] at h
            split_ifs at h with h1 h2
            · obtain ⟨he, hr⟩ := block_inj (n := n) (m := m) (r₁ := 0) (by omega) hr0_lt
                (by simpa only [Nat.add_zero] using h)
              have he' : e = e0 := Fin.ext he; subst he'
              exact ⟨rfl, by simp only [h1, ↓reduceIte]; exact hr⟩
            · obtain ⟨he, hr⟩ := block_inj (n := n) (m := m) (r₁ := 1) (by omega) hr0_lt h
              have he' : e = e0 := Fin.ext he; subst he'
              exact ⟨rfl, by simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; exact hr⟩
            · have hd := dummyRank_lt he_b.1 he_b.2.1 he_b.2.2 v.isLt h1 h2
              obtain ⟨he, hr⟩ := block_inj (n := n) (m := m)
                (r₁ := 3 + dummyRank (es.getD e.1 (0, 0)).1 (es.getD e.1 (0, 0)).2 v.1)
                (by omega) hr0_lt (by simpa only [Nat.add_assoc] using h)
              have he' : e = e0 := Fin.ext he; subst he'
              exact ⟨rfl, by simp only [h1, h2, ↓reduceIte]; exact hr⟩
          · rintro ⟨rfl, hr⟩
            rw [hi_eq]; dsimp only [portT]
            by_cases h1 : v.1 = (es.getD e0.1 (0, 0)).1
            · simp only [h1, ↓reduceIte] at hr ⊢; omega
            · by_cases h2 : v.1 = (es.getD e0.1 (0, 0)).2
              · simp only [h1, ↓reduceIte] at hr ⊢; simp only [h2, ↓reduceIte] at hr ⊢; omega
              · simp only [h1, h2, ↓reduceIte] at hr ⊢; omega
        simp_rw [hstep_p]
        by_cases hr2 : r0 = 2
        · rw [ite_eq_left_iff.2 (fun h => absurd hr2 h)]
          exact hcard_zero fun ⟨v, e⟩ ⟨_, hr⟩ => by split_ifs at hr <;> omega
        · rw [ite_eq_right_iff.2 (fun h => absurd h hr2)]
          by_cases hr0 : r0 = 0
          · exact hcard_one (⟨(es.getD e0.1 (0, 0)).1, heb.1⟩, e0) fun ⟨v, e⟩ => by
              constructor
              · rintro ⟨rfl, hr⟩; split_ifs at hr with h1 h2
                · exact Prod.ext (Fin.ext h1) rfl
                · omega
                · omega
              · intro h; obtain ⟨hv, he⟩ := Prod.mk.inj h; subst hv he; simp [hr0]
          · by_cases hr1 : r0 = 1
            · exact hcard_one (⟨(es.getD e0.1 (0, 0)).2, heb.2.1⟩, e0) fun ⟨v, e⟩ => by
                constructor
                · rintro ⟨rfl, hr⟩; split_ifs at hr with h1 h2
                  · omega
                  · exact Prod.ext (Fin.ext h2) rfl
                  · omega
                · intro h; obtain ⟨hv, he⟩ := Prod.mk.inj h; subst hv he
                  simp only [heb.2.2.symm, ↓reduceIte, hr1, and_self]
            · obtain ⟨w, ⟨hw_lt, hwu, hwv, hwd⟩, hw_uniq⟩ :=
                dummyRank_exists_unique heb.1 heb.2.1 heb.2.2 (show r0 - 3 < n - 2 by omega)
              exact hcard_one (⟨w, hw_lt⟩, e0) fun ⟨v, e⟩ => by
                constructor
                · rintro ⟨rfl, hr⟩; split_ifs at hr with h1 h2
                  · omega
                  · omega
                  · exact Prod.ext (Fin.ext (hw_uniq v.1 ⟨v.isLt, h1, h2, by
                      change 3 + dummyRank (es.getD e0.1 (0, 0)).1
                        (es.getD e0.1 (0, 0)).2 v.1 = r0 at hr
                      omega⟩)) rfl
                · intro h; obtain ⟨hv, he⟩ := Prod.mk.inj h; subst hv he
                  simp only [hwu, hwv, ↓reduceIte, hwd, true_and]; omega
      rw [hfree_eq, hport_eq 0, hport_eq 1, hport_eq 2]
      by_cases hr2 : r0 = 2 <;> simp [hr2]
  · -- Coordinate 2 (`Y`).
    intro j hj
    rw [hsplit_filter]
    simp_rw [hfree_c, hpass_c, habs_c, hport_c, decide_eq_true_eq]
    by_cases hcut_j : j < cut
    · rw [ite_eq_left_iff.2 (fun h => absurd hcut_j h)]
      have hf0 (c : ℕ) :
          (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + c = j).card = 0 :=
        hcard_zero fun e h => by omega
      have hpo0 (c : ℕ) : (Finset.univ.filter fun p : Fin n × Fin m =>
          (portT c p).2.1 = j).card = 0 :=
        hcard_zero fun p h => by
          dsimp only [portT] at h; split_ifs at h <;> dsimp only at h <;> omega
      rw [hf0 0, hf0 1, hf0 2, hgrid_card 0 (by decide) j hcut_j, hgrid_card 1 (by decide) j hcut_j,
        hgrid_card 2 (by decide) j hcut_j, hshift_card 0 (by decide) j hcut_j,
        hshift_card 1 (by decide) j hcut_j, hshift_card 2 (by decide) j hcut_j,
        hpo0 0, hpo0 1, hpo0 2]
      have hmod3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hmod3 with h | h | h <;> simp [h]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hcut_j)]
      have hpa0 (c : ℕ) (hc : c < 3) : (Finset.univ.filter fun p : Fin n × Fin m =>
          3 * (p.2.1 * n + p.1.1) + c = j).card = 0 :=
        hcard_zero fun p h => by have := grid_lt_cut (m := m) p.1.isLt p.2.isLt hc; omega
      have hab0 (c : ℕ) (hc : c < 3) : (Finset.univ.filter fun p : Fin n × Fin m =>
          3 * (((p.2.1 + 1) % m) * n + p.1.1) + c = j).card = 0 :=
        hcard_zero fun p h => by
          have := grid_lt_cut (m := m) p.1.isLt (Nat.mod_lt (p.2.1 + 1) (by omega)) hc; omega
      rw [hpa0 0 (by decide), hpa0 1 (by decide), hpa0 2 (by decide),
        hab0 0 (by decide), hab0 1 (by decide), hab0 2 (by decide)]
      have hsub_lt : j - cut < m * (n + 1) := by
        have : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
        omega
      let e0 : Fin m := ⟨(j - cut) / (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 hsub_lt⟩
      let r0 : ℕ := (j - cut) % (n + 1)
      have hr0_lt : r0 < n + 1 := Nat.mod_lt _ (by omega)
      have hj_eq : j = cut + e0.1 * (n + 1) + r0 := by
        have h1 := Nat.div_add_mod (j - cut) (n + 1)
        have hcomm : e0.1 * (n + 1) + r0 =
            (n + 1) * ((j - cut) / (n + 1)) + (j - cut) % (n + 1) := by
          dsimp [e0, r0]; ring
        omega
      have heb := hes (es.getD e0.1 (0, 0))
        (by rw [List.getD_eq_getElem _ _ e0.isLt]; exact List.getElem_mem e0.isLt)
      have hfree_eq (c : ℕ) (hc : c < 3) :
          (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + c = j).card =
          if r0 = c then 1 else 0 := by
        by_cases hrc : r0 = c
        · rw [ite_eq_left_iff.2 (fun h => absurd hrc h)]
          exact hcard_one e0 fun e => ⟨fun h => by
            obtain ⟨he, _⟩ := block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hj_eq)
            exact Fin.ext he, fun h => by rw [h, hj_eq, hrc]⟩
        · rw [ite_eq_right_iff.2 (fun h => absurd h hrc)]
          exact hcard_zero fun e h =>
            hrc (block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hj_eq)).2.symm
      have hport_eq (c : ℕ) (hc : c < 3) : (Finset.univ.filter fun p : Fin n × Fin m =>
          (portT c p).2.1 = j).card =
          if r0 < 3 then (if r0 = c then 2 else 0) else 1 := by
        have hstep_p : ∀ p : Fin n × Fin m,
            ((portT c p).2.1 = j) ↔
            (p.2 = e0 ∧
              (if p.1.1 = (es.getD e0.1 (0, 0)).1 ∨ p.1.1 = (es.getD e0.1 (0, 0)).2 then c
               else 3 + dummyRank (es.getD e0.1 (0, 0)).1
                 (es.getD e0.1 (0, 0)).2 p.1.1) = r0) := fun ⟨v, e⟩ => by
          have he_b := hes (es.getD e.1 (0, 0))
            (by rw [List.getD_eq_getElem _ _ e.isLt]; exact List.getElem_mem e.isLt)
          constructor
          · intro h
            rw [hj_eq] at h
            dsimp only [portT] at h
            split_ifs at h with h1 h2
            · obtain ⟨he, hr⟩ := block_inj (n := n) (m := m) (r₁ := c) (by omega) hr0_lt h
              have he' : e = e0 := Fin.ext he; subst he'
              exact ⟨rfl, by simp only [h1, true_or, ↓reduceIte]; exact hr⟩
            · obtain ⟨he, hr⟩ := block_inj (n := n) (m := m) (r₁ := c) (by omega) hr0_lt h
              have he' : e = e0 := Fin.ext he; subst he'
              exact ⟨rfl, by simp only [h2, or_true, ↓reduceIte]; exact hr⟩
            · have hd := dummyRank_lt he_b.1 he_b.2.1 he_b.2.2 v.isLt h1 h2
              obtain ⟨he, hr⟩ := block_inj (n := n) (m := m)
                (r₁ := 3 + dummyRank (es.getD e.1 (0, 0)).1 (es.getD e.1 (0, 0)).2 v.1)
                (by omega) hr0_lt (by simpa only [Nat.add_assoc] using h)
              have he' : e = e0 := Fin.ext he; subst he'
              exact ⟨rfl, by simp only [h1, h2, or_self, ↓reduceIte]; exact hr⟩
          · rintro ⟨rfl, hr⟩
            rw [hj_eq]; dsimp only [portT]
            by_cases h1 : v.1 = (es.getD e0.1 (0, 0)).1
            · simp only [h1, true_or, ↓reduceIte] at hr ⊢; rw [hr]
            · by_cases h2 : v.1 = (es.getD e0.1 (0, 0)).2
              · simp only [h1, ↓reduceIte] at hr ⊢; simp only [h2, or_true, ↓reduceIte] at hr ⊢
                rw [hr]
              · simp only [h1, h2, or_self, ↓reduceIte] at hr ⊢; omega
        simp_rw [hstep_p]
        by_cases hr3 : r0 < 3
        · rw [ite_eq_left_iff.2 (fun h => absurd hr3 h)]
          by_cases hrc : r0 = c
          · rw [ite_eq_left_iff.2 (fun h => absurd hrc h)]
            refine hcard_two (⟨(es.getD e0.1 (0, 0)).1, heb.1⟩, e0)
              (⟨(es.getD e0.1 (0, 0)).2, heb.2.1⟩, e0)
              (fun h => heb.2.2 (congrArg Fin.val (Prod.mk.inj h).1)) fun ⟨v, e⟩ => ?_
            constructor
            · rintro ⟨rfl, hr⟩; split_ifs at hr with h12
              · rcases h12 with h1 | h2
                · exact Or.inl (Prod.ext (Fin.ext h1) rfl)
                · exact Or.inr (Prod.ext (Fin.ext h2) rfl)
              · omega
            · rintro (h | h) <;> (obtain ⟨hv, he⟩ := Prod.mk.inj h; subst hv he; simp [hrc])
          · rw [ite_eq_right_iff.2 (fun h => absurd h hrc)]
            exact hcard_zero fun ⟨v, e⟩ ⟨_, hr⟩ => by split_ifs at hr <;> omega
        · rw [ite_eq_right_iff.2 (fun h => absurd h hr3)]
          obtain ⟨w, ⟨hw_lt, hwu, hwv, hwd⟩, hw_uniq⟩ :=
            dummyRank_exists_unique heb.1 heb.2.1 heb.2.2 (show r0 - 3 < n - 2 by omega)
          exact hcard_one (⟨w, hw_lt⟩, e0) fun ⟨v, e⟩ => by
            constructor
            · rintro ⟨rfl, hr⟩; split_ifs at hr with h12
              · omega
              · push Not at h12
                exact Prod.ext (Fin.ext (hw_uniq v.1 ⟨v.isLt, h12.1, h12.2, by
                  change 3 + dummyRank (es.getD e0.1 (0, 0)).1
                    (es.getD e0.1 (0, 0)).2 v.1 = r0 at hr
                  omega⟩)) rfl
            · intro h; obtain ⟨hv, he⟩ := Prod.mk.inj h; subst hv he
              simp only [hwu, hwv, or_self, ↓reduceIte, hwd, true_and]; omega
      rw [hfree_eq 0 (by decide), hfree_eq 1 (by decide), hfree_eq 2 (by decide),
        hport_eq 0 (by decide), hport_eq 1 (by decide), hport_eq 2 (by decide)]
      by_cases h0 : r0 = 0
      · simp [h0]
      · by_cases h1 : r0 = 1
        · simp [h1]
        · by_cases h2 : r0 = 2
          · simp [h2]
          · have hge3 : ¬ r0 < 3 := by omega
            simp [h0, h1, h2, hge3]
  · -- Coordinate 3 (`Z`).
    intro k hk
    rw [hsplit_filter]
    simp_rw [hfree_c, hpass_c, habs_c, hport_c, decide_eq_true_eq]
    have hport_z (c : ℕ) : (Finset.univ.filter fun p : Fin n × Fin m =>
        (portT c p).2.2 = k).card =
        (Finset.univ.filter fun p : Fin n × Fin m => 3 * (p.2.1 * n + p.1.1) + c = k).card := by
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, portT]
      split_ifs <;> rfl
    rw [hport_z 0, hport_z 1, hport_z 2]
    by_cases hcut_k : k < cut
    · rw [ite_eq_left_iff.2 (fun h => absurd hcut_k h)]
      have hf0 : (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + n = k).card = 0 :=
        hcard_zero fun e h => by omega
      have hp0 : (Finset.univ.filter fun p : Fin n × Fin m =>
          cut + p.2.1 * (n + 1) + p.1.1 = k).card = 0 :=
        hcard_zero fun p h => by omega
      rw [hf0, hp0, hgrid_card 0 (by decide) k hcut_k, hgrid_card 1 (by decide) k hcut_k,
        hgrid_card 2 (by decide) k hcut_k]
      have hmod3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hmod3 with h | h | h <;> simp [h]
    · rw [ite_eq_right_iff.2 (fun h => absurd h hcut_k)]
      have hgz (c : ℕ) (hc : c < 3) : (Finset.univ.filter fun p : Fin n × Fin m =>
          3 * (p.2.1 * n + p.1.1) + c = k).card = 0 :=
        hcard_zero fun p h => by have := grid_lt_cut (m := m) p.1.isLt p.2.isLt hc; omega
      rw [hgz 0 (by decide), hgz 1 (by decide), hgz 2 (by decide)]
      have hsub_lt : k - cut < m * (n + 1) := by
        have : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
        omega
      let e0 : Fin m := ⟨(k - cut) / (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 hsub_lt⟩
      let r0 : ℕ := (k - cut) % (n + 1)
      have hr0_lt : r0 < n + 1 := Nat.mod_lt _ (by omega)
      have hk_eq : k = cut + e0.1 * (n + 1) + r0 := by
        have h1 := Nat.div_add_mod (k - cut) (n + 1)
        have hcomm : e0.1 * (n + 1) + r0 =
            (n + 1) * ((k - cut) / (n + 1)) + (k - cut) % (n + 1) := by
          dsimp [e0, r0]; ring
        omega
      by_cases hrn : r0 = n
      · have hf1 : (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + n = k).card = 1 :=
          hcard_one e0 fun e => ⟨fun h => Fin.ext
            (block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hk_eq)).1,
            fun h => by rw [h, hk_eq, hrn]⟩
        have hp0 : (Finset.univ.filter fun p : Fin n × Fin m =>
            cut + p.2.1 * (n + 1) + p.1.1 = k).card = 0 :=
          hcard_zero fun ⟨v, e⟩ h => by
            have := (block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hk_eq)).2
            have := v.isLt; omega
        rw [hf1, hp0]
      · have hf0 : (Finset.univ.filter fun e : Fin m => cut + e.1 * (n + 1) + n = k).card = 0 :=
          hcard_zero fun e h => hrn
            (block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hk_eq)).2.symm
        have hp1 : (Finset.univ.filter fun p : Fin n × Fin m =>
            cut + p.2.1 * (n + 1) + p.1.1 = k).card = 1 :=
          hcard_one (⟨r0, by omega⟩, e0) fun ⟨v, e⟩ => ⟨fun h => by
            obtain ⟨he, hr⟩ := block_inj (n := n) (m := m) (by omega) hr0_lt (h.trans hk_eq)
            exact Prod.ext (Fin.ext hr) (Fin.ext he), fun h => by
              rw [h]; exact hk_eq.symm⟩
        rw [hf0, hp1]

private theorem feasible_of_finset (q : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (hwf : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) (M : Finset (Fin ts.length))
    (hMcard : M.card = q)
    (hMx : ∀ i : Fin q, ∃ r ∈ M, (ts.get r).1 = i.1)
    (hMy : ∀ j : Fin q, ∃ r ∈ M, (ts.get r).2.1 = j.1)
    (hMz : ∀ k : Fin q, ∃ r ∈ M, (ts.get r).2.2 = k.1) :
    ThreeDimensionalMatchingFeasible (q, ts) := by
  classical
  let idxL : List (Fin ts.length) := (List.finRange ts.length).filter (· ∈ M)
  let matching : List (ℕ × ℕ × ℕ) := idxL.map (fun r => ts.get r)
  have hsub : matching.Sublist ts := by
    have h2 := (List.filter_sublist (l := List.finRange ts.length)
      (p := fun r => decide (r ∈ M))).map (fun r => ts.get r)
    have h3 : (List.finRange ts.length).map (fun r => ts.get r) = ts :=
      List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    rwa [h3] at h2
  have hlen : matching.length = q := by
    have hnd : idxL.Nodup := (List.nodup_finRange ts.length).filter _
    have htf : idxL.toFinset = M := by ext r; simp [idxL]
    rw [List.length_map, ← List.toFinset_card_of_nodup hnd, htf, hMcard]
  have huniq : ∀ (coord : ℕ × ℕ × ℕ → ℕ), (∀ t ∈ ts, coord t < q) →
      (∀ a : Fin q, ∃ r ∈ M, coord (ts.get r) = a.1) →
      ∀ a < q, ∃! t ∈ matching, coord t = a := by
    intro coord hlt hcov a ha
    have himg : (M.image fun r : Fin ts.length => coord (ts.get r)) = Finset.range q := by
      ext x; simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨r, _, h⟩ => h ▸ hlt _ (List.get_mem _ r), fun hx => hcov ⟨x, hx⟩⟩
    have hinj : Set.InjOn (fun r : Fin ts.length => coord (ts.get r)) M :=
      Finset.injOn_of_card_image_eq (by rw [himg, Finset.card_range, hMcard])
    obtain ⟨r₀, hr₀M, hr₀⟩ := hcov ⟨a, ha⟩
    refine ⟨ts.get r₀, ⟨List.mem_map.2 ⟨r₀, List.mem_filter.2
      ⟨List.mem_finRange r₀, by simpa using hr₀M⟩, rfl⟩, hr₀⟩, ?_⟩
    rintro t ⟨ht, hct⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    have hrM : r ∈ M := by simpa using (List.mem_filter.1 hr).2
    rw [hinj hrM hr₀M (hct.trans hr₀.symm)]
  exact ⟨matching, hsub, hlen,
    huniq Prod.fst (fun t ht => (hwf t ht).1) hMx,
    huniq (fun t => t.2.1) (fun t ht => (hwf t ht).2.1) hMy,
    huniq (fun t => t.2.2) (fun t ht => (hwf t ht).2.2) hMz⟩

private theorem colorable_to_threeDM (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hcol : (edgeGraph n es).Colorable 3) :
    ThreeDimensionalMatchingFeasible ((4 * n + 1) * es.length, colorTriples n es) := by
  classical
  set m := es.length
  set q := (4 * n + 1) * m
  set cut := 3 * n * m
  set ts := colorTriples n es
  have hts_len : ts.length = (9 * n + 3) * m := length_colorTriples n es
  have hget_free : ∀ (c : Fin 3) (e : Fin m),
      ∃ idx : Fin ts.length, idx.1 = c.1 * m + e.1 ∧
        ts.get idx = (cut + e.1 * (n + 1) + 2, cut + e.1 * (n + 1) + c.1,
          cut + e.1 * (n + 1) + n) := by
    intro c e
    have hidx : c.1 * m + e.1 < ts.length := by rw [hts_len]; nlinarith [c.isLt, e.isLt]
    refine ⟨⟨c.1 * m + e.1, hidx⟩, rfl, ?_⟩
    have hfl (k : ℕ) : (freeTriples n m k).length = m := by simp [freeTriples]
    have hlt3m :
        c.1 * m + e.1 < (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2).length := by
      simp only [List.length_append, hfl]; nlinarith [c.isLt, e.isLt]
    have hidx' : c.1 * m + e.1 <
        (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
          (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
          (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
          (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2)).length := hidx
    change (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
      (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
      (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
      (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2))[c.1 * m + e.1]'hidx' = _
    rw [List.getElem_append_left (by simp only [List.length_append] at hlt3m ⊢; omega),
      List.getElem_append_left (by simp only [List.length_append] at hlt3m ⊢; omega),
      List.getElem_append_left hlt3m]
    fin_cases c
    · change (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2)[0 * m + e.1]'hlt3m = _
      rw [List.getElem_append_left (by simp [hfl]; omega),
        List.getElem_append_left (by simp [hfl])]
      simp [freeTriples, cut]
    · change (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2)[1 * m + e.1]'hlt3m = _
      rw [List.getElem_append_left (by simp [hfl]),
        List.getElem_append_right (by simp [hfl])]
      have hsub : 1 * m + e.1 - (freeTriples n m 0).length = e.1 := by rw [hfl]; omega
      rw [getElem_congr_idx hsub]
      simp [freeTriples, cut]
    · change (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2)[2 * m + e.1]'hlt3m = _
      rw [List.getElem_append_right (by simp [hfl]; omega)]
      have hsub : 2 * m + e.1 - (freeTriples n m 0 ++ freeTriples n m 1).length = e.1 := by
        simp [hfl]; omega
      rw [getElem_congr_idx hsub]
      simp [freeTriples, cut]
  have hflat_get : ∀ {α : Type} (A B : ℕ) (f : ℕ → ℕ → α) (a : Fin A) (b : Fin B),
      ((List.range A).flatMap fun x => (List.range B).map (f x))[a.1 * B + b.1]'(by
        have hlen : ((List.range A).flatMap fun x => (List.range B).map (f x)).length = A * B := by
          clear a b; induction A with
          | zero => simp
          | succ A ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              ih, List.length_map, List.length_range]; ring
        rw [hlen]; nlinarith [a.isLt, b.isLt]) = f a.1 b.1 := by
    intro α A B f a b
    have haux : ∀ (k : ℕ) (ha : a.1 < k),
        ((List.range k).flatMap fun x => (List.range B).map (f x))[a.1 * B + b.1]'(by
          have hlen : ((List.range k).flatMap fun x =>
              (List.range B).map (f x)).length = k * B := by
            clear ha; induction k with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
                ih, List.length_map, List.length_range]; ring
          rw [hlen]; nlinarith [b.isLt]) = f a.1 b.1 := by
      intro k; induction k with
      | zero => intro ha; omega
      | succ k ih =>
        intro ha
        have hlenk : ((List.range k).flatMap fun x => (List.range B).map (f x)).length = k * B := by
          clear ha ih; induction k with
          | zero => simp
          | succ k ih =>
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              ih, List.length_map, List.length_range]; ring
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        by_cases hak : a.1 < k
        · rw [List.getElem_append_left (by rw [hlenk]; nlinarith [b.isLt])]
          exact ih hak
        · have haeq : a.1 = k := by omega
          rw [List.getElem_append_right (by rw [hlenk, haeq]; omega)]
          simp [haeq]
    exact haux A a.isLt
  have hlen_nm : ∀ (f : ℕ → ℕ → ℕ × ℕ × ℕ),
      ((List.range n).flatMap fun v => (List.range m).map (f v)).length = n * m := fun f => by
    clear * -; induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
        List.length_map, List.length_range]; ring
  have hget_pass : ∀ (c : Fin 3) (v : Fin n) (e : Fin m),
      ∃ idx : Fin ts.length, idx.1 = 3 * m + c.1 * (n * m) + (v.1 * m + e.1) ∧
        ts.get idx = (3 * (e.1 * n + v.1) + c.1, 3 * (e.1 * n + v.1) + c.1,
          cut + e.1 * (n + 1) + v.1) := by
    intro c v e
    have hve : v.1 * m + e.1 < n * m := by nlinarith [v.isLt, e.isLt]
    have hcl : c.1 * (n * m) ≤ 2 * (n * m) :=
      Nat.mul_le_mul_right (n * m) (by have := c.isLt; omega)
    have hidx : 3 * m + c.1 * (n * m) + (v.1 * m + e.1) < ts.length := by
      have : (9 * n + 3) * m = 3 * m + 9 * (n * m) := by ring
      rw [hts_len]; omega
    refine ⟨⟨3 * m + c.1 * (n * m) + (v.1 * m + e.1), hidx⟩, rfl, ?_⟩
    have hfl (k : ℕ) : (freeTriples n m k).length = m := by simp [freeTriples]
    have hpl (k : ℕ) : (passTriples n m k).length = n * m := hlen_nm _
    have hidx' : 3 * m + c.1 * (n * m) + (v.1 * m + e.1) <
        (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
          (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
          (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
          (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2)).length := hidx
    change (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
      (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
      (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
      (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2))[
        3 * m + c.1 * (n * m) + (v.1 * m + e.1)]'hidx' = _
    rw [List.getElem_append_left (by simp only [List.length_append, hfl, hpl]; omega),
      List.getElem_append_left (by simp only [List.length_append, hfl, hpl]; omega),
      List.getElem_append_right (by simp only [List.length_append, hfl]; omega)]
    have hsub0 : 3 * m + c.1 * (n * m) + (v.1 * m + e.1) -
        (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2).length =
        c.1 * (n * m) + (v.1 * m + e.1) := by simp only [List.length_append, hfl]; omega
    rw [getElem_congr_idx hsub0]
    fin_cases c
    · rw [List.getElem_append_left (by simp [hpl]; omega),
        List.getElem_append_left (by simp [hpl]; omega)]
      simpa [passTriples] using hflat_get n m (fun v e =>
        (3 * (e * n + v) + 0, 3 * (e * n + v) + 0, cut + e * (n + 1) + v)) v e
    · rw [List.getElem_append_left (by simp [hpl]; omega),
        List.getElem_append_right (by simp [hpl])]
      have hsub1 : 1 * (n * m) + (v.1 * m + e.1) - (passTriples n m 0).length = v.1 * m + e.1 := by
        rw [hpl]; omega
      rw [getElem_congr_idx hsub1]
      simpa [passTriples] using hflat_get n m (fun v e =>
        (3 * (e * n + v) + 1, 3 * (e * n + v) + 1, cut + e * (n + 1) + v)) v e
    · rw [List.getElem_append_right (by simp [hpl]; omega)]
      have hsub2 : 2 * (n * m) + (v.1 * m + e.1) - (passTriples n m 0 ++ passTriples n m 1).length =
          v.1 * m + e.1 := by simp [hpl]; omega
      rw [getElem_congr_idx hsub2]
      simpa [passTriples] using hflat_get n m (fun v e =>
        (3 * (e * n + v) + 2, 3 * (e * n + v) + 2, cut + e * (n + 1) + v)) v e
  have hget_abs : ∀ (c : Fin 3) (v : Fin n) (e : Fin m),
      ∃ idx : Fin ts.length, idx.1 = 3 * m + 3 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) ∧
        ts.get idx = (3 * (e.1 * n + v.1) + c.1, 3 * (((e.1 + 1) % m) * n + v.1) + c.1,
          3 * (e.1 * n + v.1) + c.1) := by
    intro c v e
    have hve : v.1 * m + e.1 < n * m := by nlinarith [v.isLt, e.isLt]
    have hcl : c.1 * (n * m) ≤ 2 * (n * m) :=
      Nat.mul_le_mul_right (n * m) (by have := c.isLt; omega)
    have hidx : 3 * m + 3 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) < ts.length := by
      have : (9 * n + 3) * m = 3 * m + 9 * (n * m) := by ring
      rw [hts_len]; omega
    refine ⟨⟨3 * m + 3 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1), hidx⟩, rfl, ?_⟩
    have hfl (k : ℕ) : (freeTriples n m k).length = m := by simp [freeTriples]
    have hpl (k : ℕ) : (passTriples n m k).length = n * m := hlen_nm _
    have hal (k : ℕ) : (absorbTriples n m k).length = n * m := hlen_nm _
    have hidx' : 3 * m + 3 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) <
        (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
          (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
          (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
          (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2)).length := hidx
    change (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
      (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
      (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
      (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2))[
        3 * m + 3 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1)]'hidx' = _
    rw [List.getElem_append_left (by simp only [List.length_append, hfl, hpl, hal]; omega),
      List.getElem_append_right (by simp only [List.length_append, hfl, hpl]; omega)]
    have hsub0 : 3 * m + 3 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) -
        (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2 ++
          (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)).length =
        c.1 * (n * m) + (v.1 * m + e.1) := by simp only [List.length_append, hfl, hpl]; omega
    rw [getElem_congr_idx hsub0]
    fin_cases c
    · rw [List.getElem_append_left (by simp [hal]; omega),
        List.getElem_append_left (by simp [hal]; omega)]
      simpa [absorbTriples] using hflat_get n m (fun v e =>
        (3 * (e * n + v) + 0, 3 * (((e + 1) % m) * n + v) + 0, 3 * (e * n + v) + 0)) v e
    · rw [List.getElem_append_left (by simp [hal]; omega),
        List.getElem_append_right (by simp [hal])]
      have hsub1 :
          1 * (n * m) + (v.1 * m + e.1) - (absorbTriples n m 0).length = v.1 * m + e.1 := by
        rw [hal]; omega
      rw [getElem_congr_idx hsub1]
      simpa [absorbTriples] using hflat_get n m (fun v e =>
        (3 * (e * n + v) + 1, 3 * (((e + 1) % m) * n + v) + 1, 3 * (e * n + v) + 1)) v e
    · rw [List.getElem_append_right (by simp [hal]; omega)]
      have hsub2 : 2 * (n * m) + (v.1 * m + e.1) -
          (absorbTriples n m 0 ++ absorbTriples n m 1).length = v.1 * m + e.1 := by
        simp [hal]; omega
      rw [getElem_congr_idx hsub2]
      simpa [absorbTriples] using hflat_get n m (fun v e =>
        (3 * (e * n + v) + 2, 3 * (((e + 1) % m) * n + v) + 2, 3 * (e * n + v) + 2)) v e
  have hget_port : ∀ (c : Fin 3) (v : Fin n) (e : Fin m),
      ∃ idx : Fin ts.length, idx.1 = 3 * m + 6 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) ∧
        ts.get idx =
          let uv := es.getD e.1 (0, 0)
          if v.1 = uv.1 then
            (cut + e.1 * (n + 1), cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
          else if v.1 = uv.2 then
            (cut + e.1 * (n + 1) + 1, cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
          else (cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
                cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
                3 * (e.1 * n + v.1) + c.1) := by
    intro c v e
    have hve : v.1 * m + e.1 < n * m := by nlinarith [v.isLt, e.isLt]
    have hcl : c.1 * (n * m) ≤ 2 * (n * m) :=
      Nat.mul_le_mul_right (n * m) (by have := c.isLt; omega)
    have hidx : 3 * m + 6 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) < ts.length := by
      have : (9 * n + 3) * m = 3 * m + 9 * (n * m) := by ring
      rw [hts_len]; omega
    refine ⟨⟨3 * m + 6 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1), hidx⟩, rfl, ?_⟩
    have hfl (k : ℕ) : (freeTriples n m k).length = m := by simp [freeTriples]
    have hpl (k : ℕ) : (passTriples n m k).length = n * m := hlen_nm _
    have hal (k : ℕ) : (absorbTriples n m k).length = n * m := hlen_nm _
    have hpol (k : ℕ) : (portTriples n es k).length = n * m := hlen_nm _
    have hidx' : 3 * m + 6 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) <
        (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
          (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
          (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
          (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2)).length := hidx
    change (((freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2) ++
      (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2)) ++
      (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2) ++
      (portTriples n es 0 ++ portTriples n es 1 ++ portTriples n es 2))[
        3 * m + 6 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1)]'hidx' = _
    rw [List.getElem_append_right (by simp only [List.length_append, hfl, hpl, hal]; omega)]
    have hsub0 : 3 * m + 6 * (n * m) + c.1 * (n * m) + (v.1 * m + e.1) -
        (freeTriples n m 0 ++ freeTriples n m 1 ++ freeTriples n m 2 ++
          (passTriples n m 0 ++ passTriples n m 1 ++ passTriples n m 2) ++
          (absorbTriples n m 0 ++ absorbTriples n m 1 ++ absorbTriples n m 2)).length =
        c.1 * (n * m) + (v.1 * m + e.1) := by simp only [List.length_append, hfl, hpl, hal]; omega
    rw [getElem_congr_idx hsub0]
    fin_cases c
    · rw [List.getElem_append_left (by simp [hpol]; nlinarith [v.isLt, e.isLt]),
        List.getElem_append_left (by simp [hpol]; nlinarith [v.isLt, e.isLt])]
      simpa [portTriples] using hflat_get n m (fun v e =>
        let uv := es.getD e (0, 0)
        if v = uv.1 then (cut + e * (n + 1), cut + e * (n + 1) + 0, 3 * (e * n + v) + 0)
        else if v = uv.2 then (cut + e * (n + 1) + 1, cut + e * (n + 1) + 0, 3 * (e * n + v) + 0)
        else (cut + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v,
              cut + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v, 3 * (e * n + v) + 0)) v e
    · rw [List.getElem_append_left (by simp [hpol]; nlinarith [v.isLt, e.isLt]),
        List.getElem_append_right (by simp [hpol])]
      have hsub1 : 1 * (n * m) + (v.1 * m + e.1) - (portTriples n es 0).length = v.1 * m + e.1 := by
        rw [hpol]; omega
      rw [getElem_congr_idx hsub1]
      simpa [portTriples] using hflat_get n m (fun v e =>
        let uv := es.getD e (0, 0)
        if v = uv.1 then (cut + e * (n + 1), cut + e * (n + 1) + 1, 3 * (e * n + v) + 1)
        else if v = uv.2 then (cut + e * (n + 1) + 1, cut + e * (n + 1) + 1, 3 * (e * n + v) + 1)
        else (cut + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v,
              cut + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v, 3 * (e * n + v) + 1)) v e
    · rw [List.getElem_append_right (by simp [hpol]; omega)]
      have hsub2 : 2 * (n * m) + (v.1 * m + e.1) -
          (portTriples n es 0 ++ portTriples n es 1).length = v.1 * m + e.1 := by
        simp [hpol]; omega
      rw [getElem_congr_idx hsub2]
      simpa [portTriples] using hflat_get n m (fun v e =>
        let uv := es.getD e (0, 0)
        if v = uv.1 then (cut + e * (n + 1), cut + e * (n + 1) + 2, 3 * (e * n + v) + 2)
        else if v = uv.2 then (cut + e * (n + 1) + 1, cut + e * (n + 1) + 2, 3 * (e * n + v) + 2)
        else (cut + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v,
              cut + e * (n + 1) + 3 + dummyRank uv.1 uv.2 v, 3 * (e * n + v) + 2)) v e
  obtain ⟨col⟩ := hcol
  have hcol_adj : ∀ e : Fin m,
      let uv := es.getD e.1 (0, 0)
      ∀ (hu : uv.1 < n) (hv : uv.2 < n), col ⟨uv.1, hu⟩ ≠ col ⟨uv.2, hv⟩ := by
    intro e uv hu hv
    have hmem : uv ∈ es := by
      dsimp [uv]; rw [List.getD_eq_getElem _ _ e.isLt]; exact List.getElem_mem e.isLt
    have hne : uv.1 ≠ uv.2 := (hes uv hmem).2.2
    exact col.valid (by
      change (⟨uv.1, hu⟩ : Fin n) ≠ ⟨uv.2, hv⟩ ∧ _
      exact ⟨fun h => hne (congrArg Fin.val h), Or.inl hmem⟩)
  -- Third color for edge `e`: `3 - c1 - c2`.
  let thirdColor (c1 c2 : Fin 3) : Fin 3 := ⟨(3 - c1.1 - c2.1) % 3, Nat.mod_lt _ (by decide)⟩
  have hthird_ne : ∀ c1 c2 : Fin 3, c1 ≠ c2 →
      thirdColor c1 c2 ≠ c1 ∧ thirdColor c1 c2 ≠ c2 ∧
      ∀ c : Fin 3, c = c1 ∨ c = c2 ∨ c = thirdColor c1 c2 := by
    intro c1 c2 hne
    fin_cases c1 <;> fin_cases c2 <;>
      first
      | exact absurd rfl hne
      | exact ⟨by decide, by decide, fun c => by fin_cases c <;> decide⟩
  let fIdx (c : Fin 3) (e : Fin m) : Fin ts.length := (hget_free c e).choose
  let pIdx (c : Fin 3) (v : Fin n) (e : Fin m) : Fin ts.length := (hget_pass c v e).choose
  let aIdx (c : Fin 3) (v : Fin n) (e : Fin m) : Fin ts.length := (hget_abs c v e).choose
  let poIdx (c : Fin 3) (v : Fin n) (e : Fin m) : Fin ts.length := (hget_port c v e).choose
  have hfSpec (c : Fin 3) (e : Fin m) := (hget_free c e).choose_spec
  have hpSpec (c : Fin 3) (v : Fin n) (e : Fin m) := (hget_pass c v e).choose_spec
  have haSpec (c : Fin 3) (v : Fin n) (e : Fin m) := (hget_abs c v e).choose_spec
  have hpoSpec (c : Fin 3) (v : Fin n) (e : Fin m) := (hget_port c v e).choose_spec
  let edgeCol (e : Fin m) : Fin 3 :=
    have heb := hes _ (by rw [List.getD_eq_getElem _ _ e.isLt]; exact List.getElem_mem e.isLt)
    thirdColor (col ⟨(es.getD e.1 (0, 0)).1, heb.1⟩) (col ⟨(es.getD e.1 (0, 0)).2, heb.2.1⟩)
  let Mfree : Finset (Fin ts.length) := Finset.univ.image fun e : Fin m => fIdx (edgeCol e) e
  let Mpass : Finset (Fin ts.length) :=
    Finset.univ.image fun p : Fin n × Fin m => pIdx (col p.1) p.1 p.2
  let Mabs : Finset (Fin ts.length) :=
    (Finset.univ.filter fun t : Fin 3 × Fin n × Fin m => t.1 ≠ col t.2.1).image
      fun t => aIdx t.1 t.2.1 t.2.2
  let Mport : Finset (Fin ts.length) :=
    Finset.univ.image fun p : Fin n × Fin m => poIdx (col p.1) p.1 p.2
  let M : Finset (Fin ts.length) := Mfree ∪ Mpass ∪ Mabs ∪ Mport
  -- Bounds on raw index ranges show the 4 sets are pairwise disjoint and each map is injective.
  have hf_lt : ∀ r ∈ Mfree, r.1 < 3 * m := by
    intro r hr; obtain ⟨e, _, rfl⟩ := Finset.mem_image.1 hr
    rw [(hfSpec _ e).1]; nlinarith [(edgeCol e).isLt, e.isLt]
  have hp_rng : ∀ r ∈ Mpass, 3 * m ≤ r.1 ∧ r.1 < 3 * m + 3 * (n * m) := by
    intro r hr; obtain ⟨⟨v, e⟩, _, rfl⟩ := Finset.mem_image.1 hr
    rw [(hpSpec _ v e).1]; refine ⟨by omega, ?_⟩
    have hve : v.1 * m + e.1 < n * m := by nlinarith [v.isLt, e.isLt]
    have hcl : (col v).1 * (n * m) ≤ 2 * (n * m) :=
      Nat.mul_le_mul_right (n * m) (by have := (col v).isLt; omega)
    linarith
  have ha_rng : ∀ r ∈ Mabs, 3 * m + 3 * (n * m) ≤ r.1 ∧ r.1 < 3 * m + 6 * (n * m) := by
    intro r hr; obtain ⟨⟨c, v, e⟩, _, rfl⟩ := Finset.mem_image.1 hr
    rw [(haSpec c v e).1]; refine ⟨by omega, ?_⟩
    have hve : v.1 * m + e.1 < n * m := by nlinarith [v.isLt, e.isLt]
    have hcl : c.1 * (n * m) ≤ 2 * (n * m) :=
      Nat.mul_le_mul_right (n * m) (by have := c.isLt; omega)
    linarith
  have hpo_ge : ∀ r ∈ Mport, 3 * m + 6 * (n * m) ≤ r.1 := by
    intro r hr; obtain ⟨⟨v, e⟩, _, rfl⟩ := Finset.mem_image.1 hr
    rw [(hpoSpec _ v e).1]; omega
  have hM_card : M.card = q := by
    have hd1 : Disjoint Mfree Mpass := Finset.disjoint_left.2 fun r h1 h2 => by
      have := hf_lt r h1; have := hp_rng r h2; omega
    have hd2 : Disjoint (Mfree ∪ Mpass) Mabs := Finset.disjoint_left.2 fun r h1 h2 => by
      have h2' := ha_rng r h2
      rcases Finset.mem_union.1 h1 with h | h
      · have := hf_lt r h; omega
      · have := hp_rng r h; omega
    have hd3 : Disjoint (Mfree ∪ Mpass ∪ Mabs) Mport := Finset.disjoint_left.2 fun r h1 h2 => by
      have h2' := hpo_ge r h2
      rcases Finset.mem_union.1 h1 with h1 | h
      · rcases Finset.mem_union.1 h1 with h | h
        · have := hf_lt r h; omega
        · have := hp_rng r h; omega
      · have := ha_rng r h; omega
    have hcF : Mfree.card = m := by
      rw [Finset.card_image_of_injective _ (fun e₁ e₂ h => by
        have hv := congrArg Fin.val h; rw [(hfSpec _ e₁).1, (hfSpec _ e₂).1] at hv
        have hmod := congrArg (· % m) hv
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt e₁.isLt, Nat.mod_eq_of_lt e₂.isLt] at hmod
        exact Fin.ext hmod), Finset.card_univ, Fintype.card_fin]
    have hpair_inj : ∀ {c₁ c₂ : Fin 3} {v₁ v₂ : Fin n} {e₁ e₂ : Fin m},
        c₁.1 * (n * m) + (v₁.1 * m + e₁.1) = c₂.1 * (n * m) + (v₂.1 * m + e₂.1) →
        c₁ = c₂ ∧ v₁ = v₂ ∧ e₁ = e₂ := by
      intro c₁ c₂ v₁ v₂ e₁ e₂ h
      have hb1 : v₁.1 * m + e₁.1 < n * m := by nlinarith [v₁.isLt, e₁.isLt]
      have hb2 : v₂.1 * m + e₂.1 < n * m := by nlinarith [v₂.isLt, e₂.isLt]
      have hmod := congrArg (· % (n * m)) h
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hmod
      have hnm_pos : 0 < n * m := by nlinarith
      have hcmul : c₁.1 * (n * m) = c₂.1 * (n * m) := Nat.add_right_cancel (hmod ▸ h)
      have hc : c₁.1 = c₂.1 := Nat.eq_of_mul_eq_mul_right hnm_pos hcmul
      have hm2 := congrArg (· % m) hmod
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt e₁.isLt, Nat.mod_eq_of_lt e₂.isLt] at hm2
      have hvmul : v₁.1 * m = v₂.1 * m := Nat.add_right_cancel (hm2 ▸ hmod)
      have hv : v₁.1 = v₂.1 := Nat.eq_of_mul_eq_mul_right (by omega) hvmul
      exact ⟨Fin.ext hc, Fin.ext hv, Fin.ext hm2⟩
    have hcP : Mpass.card = n * m := by
      rw [Finset.card_image_of_injective _ (fun ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h => by
        have hv := congrArg Fin.val h; rw [(hpSpec _ v₁ e₁).1, (hpSpec _ v₂ e₂).1] at hv
        dsimp only at hv; rw [Nat.add_assoc, Nat.add_assoc] at hv
        obtain ⟨_, hv'', he''⟩ := hpair_inj (Nat.add_left_cancel hv)
        exact Prod.ext hv'' he''), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hcPo : Mport.card = n * m := by
      rw [Finset.card_image_of_injective _ (fun ⟨v₁, e₁⟩ ⟨v₂, e₂⟩ h => by
        have hv := congrArg Fin.val h; rw [(hpoSpec _ v₁ e₁).1, (hpoSpec _ v₂ e₂).1] at hv
        dsimp only at hv
        have hv' : (col v₁).1 * (n * m) + (v₁.1 * m + e₁.1) =
            (col v₂).1 * (n * m) + (v₂.1 * m + e₂.1) := by linarith
        obtain ⟨_, hv'', he''⟩ := hpair_inj hv'
        exact Prod.ext hv'' he''), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    have hcA : Mabs.card = 2 * (n * m) := by
      rw [Finset.card_image_of_injective _ (fun ⟨c₁, v₁, e₁⟩ ⟨c₂, v₂, e₂⟩ h => by
        have hv := congrArg Fin.val h; rw [(haSpec c₁ v₁ e₁).1, (haSpec c₂ v₂ e₂).1] at hv
        have hv' : c₁.1 * (n * m) + (v₁.1 * m + e₁.1) =
            c₂.1 * (n * m) + (v₂.1 * m + e₂.1) := by linarith
        obtain ⟨hc', hv'', he''⟩ := hpair_inj hv'
        exact Prod.ext hc' (Prod.ext hv'' he''))]
      have hcomp : (Finset.univ.filter fun t : Fin 3 × Fin n × Fin m => t.1 ≠ col t.2.1).card +
          (Finset.univ.filter fun t : Fin 3 × Fin n × Fin m => t.1 = col t.2.1).card =
          3 * (n * m) := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 3 × Fin n × Fin m))) (fun t => t.1 = col t.2.1)
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
        linarith
      have heq_card :
          (Finset.univ.filter fun t : Fin 3 × Fin n × Fin m => t.1 = col t.2.1).card = n * m := by
        have hbij : (Finset.univ.filter fun t : Fin 3 × Fin n × Fin m => t.1 = col t.2.1) =
            Finset.univ.image fun p : Fin n × Fin m => (col p.1, p.1, p.2) := by
          ext ⟨c, v, e⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨(v, e), by rw [h]⟩, by rintro ⟨⟨v', e'⟩, h⟩; cases h; rfl⟩
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h =>
          Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj (Prod.mk.inj h).2).2),
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, hcF, hcP, hcA, hcPo]
    dsimp [q]; ring
  have hM : (∀ i : Fin q, ∃ r ∈ M, (ts.get r).1 = i.1) ∧
      (∀ j : Fin q, ∃ r ∈ M, (ts.get r).2.1 = j.1) ∧
      (∀ k : Fin q, ∃ r ∈ M, (ts.get r).2.2 = k.1) := by
    refine ⟨?_, ?_, ?_⟩
    · -- Cover every `X`-element `i < q`.
      intro ⟨i, hi⟩
      by_cases hci : i < cut
      · have hdiv : i / 3 < m * n := by
          have hcut_eq : cut = 3 * (m * n) := by dsimp [cut]; ring
          omega
        let c : Fin 3 := ⟨i % 3, Nat.mod_lt _ (by decide)⟩
        let v : Fin n := ⟨(i / 3) % n, Nat.mod_lt _ (by omega)⟩
        let e : Fin m := ⟨(i / 3) / n, (Nat.div_lt_iff_lt_mul (by omega)).2 hdiv⟩
        have hrec : 3 * (e.1 * n + v.1) + c.1 = i := by
          have h1 := Nat.div_add_mod (i / 3) n; have h2 := Nat.div_add_mod i 3
          have hcomm : e.1 * n + v.1 = n * ((i / 3) / n) + (i / 3) % n := by dsimp [e, v]; ring
          change 3 * (e.1 * n + v.1) + i % 3 = i; omega
        by_cases hc : c = col v
        · refine ⟨pIdx (col v) v e, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩))), ?_⟩
          rw [(hpSpec (col v) v e).2, ← hc]; exact hrec
        · refine ⟨aIdx c v e, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(c, v, e), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩)), ?_⟩
          rw [(haSpec c v e).2]; exact hrec
      · have hsub_lt : i - cut < m * (n + 1) := by
          have hq_eq : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
          omega
        let e : Fin m := ⟨(i - cut) / (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 hsub_lt⟩
        let r : ℕ := (i - cut) % (n + 1)
        have hr_lt : r < n + 1 := Nat.mod_lt _ (by omega)
        have hi_eq : cut + e.1 * (n + 1) + r = i := by
          have h1 := Nat.div_add_mod (i - cut) (n + 1)
          have hcomm :
              e.1 * (n + 1) + r = (n + 1) * ((i - cut) / (n + 1)) + (i - cut) % (n + 1) := by
            dsimp [e, r]; ring
          omega
        have heb := hes (es.getD e.1 (0, 0))
          (by rw [List.getD_eq_getElem _ _ e.isLt]; exact List.getElem_mem e.isLt)
        by_cases hr0 : r = 0
        · let v : Fin n := ⟨(es.getD e.1 (0, 0)).1, heb.1⟩
          refine ⟨poIdx (col v) v e, Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩), ?_⟩
          rw [(hpoSpec (col v) v e).2]; simp only [v, ↓reduceIte]; omega
        · by_cases hr1 : r = 1
          · let v : Fin n := ⟨(es.getD e.1 (0, 0)).2, heb.2.1⟩
            refine ⟨poIdx (col v) v e, Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩), ?_⟩
            rw [(hpoSpec (col v) v e).2]; simp only [v, heb.2.2.symm, ↓reduceIte]; omega
          · by_cases hr2 : r = 2
            · refine ⟨fIdx (edgeCol e) e, Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩))), ?_⟩
              rw [(hfSpec (edgeCol e) e).2]; change cut + e.1 * (n + 1) + 2 = i; omega
            · obtain ⟨w, ⟨hw_lt, hwu, hwv, hwd⟩, _⟩ :=
                dummyRank_exists_unique heb.1 heb.2.1 heb.2.2 (show r - 3 < n - 2 by omega)
              let v : Fin n := ⟨w, hw_lt⟩
              refine ⟨poIdx (col v) v e, Finset.mem_union_right _
                (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩), ?_⟩
              rw [(hpoSpec (col v) v e).2]
              simp only [v, hwu, hwv, ↓reduceIte, hwd]; omega
    · -- Cover every `Y`-element `j < q`.
      intro ⟨j, hj⟩
      by_cases hcj : j < cut
      · have hdiv : j / 3 < m * n := by
          have hcut_eq : cut = 3 * (m * n) := by dsimp [cut]; ring
          omega
        let c : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩
        let v : Fin n := ⟨(j / 3) % n, Nat.mod_lt _ (by omega)⟩
        let e : Fin m := ⟨(j / 3) / n, (Nat.div_lt_iff_lt_mul (by omega)).2 hdiv⟩
        have hrec : 3 * (e.1 * n + v.1) + c.1 = j := by
          have h1 := Nat.div_add_mod (j / 3) n; have h2 := Nat.div_add_mod j 3
          have hcomm : e.1 * n + v.1 = n * ((j / 3) / n) + (j / 3) % n := by dsimp [e, v]; ring
          change 3 * (e.1 * n + v.1) + j % 3 = j; omega
        by_cases hc : c = col v
        · refine ⟨pIdx (col v) v e, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩))), ?_⟩
          rw [(hpSpec (col v) v e).2, ← hc]; exact hrec
        · let e' : Fin m := ⟨(e.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hrot : (e'.1 + 1) % m = e.1 := by
            have := e.isLt
            by_cases h0 : e.1 = 0
            · simp [e', h0, Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
            · have hmod : (e.1 + m - 1) % m = e.1 - 1 := by
                rw [show e.1 + m - 1 = (e.1 - 1) + m by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)]
              simp [e', hmod, show e.1 - 1 + 1 = e.1 by omega, Nat.mod_eq_of_lt this]
          refine ⟨aIdx c v e', Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2
              ⟨(c, v, e'), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩)), ?_⟩
          rw [(haSpec c v e').2]; dsimp only; rw [hrot]; exact hrec
      · have hsub_lt : j - cut < m * (n + 1) := by
          have hq_eq : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
          omega
        let e : Fin m := ⟨(j - cut) / (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 hsub_lt⟩
        let r : ℕ := (j - cut) % (n + 1)
        have hr_lt : r < n + 1 := Nat.mod_lt _ (by omega)
        have hj_eq : cut + e.1 * (n + 1) + r = j := by
          have h1 := Nat.div_add_mod (j - cut) (n + 1)
          have hcomm :
              e.1 * (n + 1) + r = (n + 1) * ((j - cut) / (n + 1)) + (j - cut) % (n + 1) := by
            dsimp [e, r]; ring
          omega
        have heb := hes (es.getD e.1 (0, 0))
          (by rw [List.getD_eq_getElem _ _ e.isLt]; exact List.getElem_mem e.isLt)
        by_cases hr3 : r < 3
        · let c : Fin 3 := ⟨r, hr3⟩
          let uFin : Fin n := ⟨(es.getD e.1 (0, 0)).1, heb.1⟩
          let vFin : Fin n := ⟨(es.getD e.1 (0, 0)).2, heb.2.1⟩
          have hne_col : col uFin ≠ col vFin := hcol_adj e heb.1 heb.2.1
          rcases (hthird_ne (col uFin) (col vFin) hne_col).2.2 c with hc | hc | hc
          · refine ⟨poIdx (col uFin) uFin e, Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(uFin, e), Finset.mem_univ _, rfl⟩), ?_⟩
            rw [(hpoSpec (col uFin) uFin e).2]; simp only [uFin, ↓reduceIte]
            rw [← hc]; exact hj_eq
          · refine ⟨poIdx (col vFin) vFin e, Finset.mem_union_right _
              (Finset.mem_image.2 ⟨(vFin, e), Finset.mem_univ _, rfl⟩), ?_⟩
            rw [(hpoSpec (col vFin) vFin e).2]; simp only [vFin, heb.2.2.symm, ↓reduceIte]
            rw [← hc]; exact hj_eq
          · refine ⟨fIdx (edgeCol e) e, Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩))), ?_⟩
            rw [(hfSpec (edgeCol e) e).2]; dsimp only
            have hed : edgeCol e = thirdColor (col uFin) (col vFin) := rfl
            rw [hed, ← hc]; exact hj_eq
        · obtain ⟨w, ⟨hw_lt, hwu, hwv, hwd⟩, _⟩ :=
            dummyRank_exists_unique heb.1 heb.2.1 heb.2.2 (show r - 3 < n - 2 by omega)
          let v : Fin n := ⟨w, hw_lt⟩
          refine ⟨poIdx (col v) v e, Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩), ?_⟩
          rw [(hpoSpec (col v) v e).2]
          simp only [v, hwu, hwv, ↓reduceIte, hwd]; omega
    · -- Cover every `Z`-element `k < q`.
      intro ⟨k, hk⟩
      by_cases hck : k < cut
      · have hdiv : k / 3 < m * n := by
          have hcut_eq : cut = 3 * (m * n) := by dsimp [cut]; ring
          omega
        let c : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩
        let v : Fin n := ⟨(k / 3) % n, Nat.mod_lt _ (by omega)⟩
        let e : Fin m := ⟨(k / 3) / n, (Nat.div_lt_iff_lt_mul (by omega)).2 hdiv⟩
        have hrec : 3 * (e.1 * n + v.1) + c.1 = k := by
          have h1 := Nat.div_add_mod (k / 3) n; have h2 := Nat.div_add_mod k 3
          have hcomm : e.1 * n + v.1 = n * ((k / 3) / n) + (k / 3) % n := by dsimp [e, v]; ring
          change 3 * (e.1 * n + v.1) + k % 3 = k; omega
        by_cases hc : c = col v
        · refine ⟨poIdx (col v) v e, Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩), ?_⟩
          rw [(hpoSpec (col v) v e).2]; dsimp only
          split_ifs <;> (dsimp only; rw [← hc]; exact hrec)
        · refine ⟨aIdx c v e, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(c, v, e), Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, rfl⟩)), ?_⟩
          rw [(haSpec c v e).2]; exact hrec
      · have hsub_lt : k - cut < m * (n + 1) := by
          have hq_eq : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
          omega
        let e : Fin m := ⟨(k - cut) / (n + 1), (Nat.div_lt_iff_lt_mul (by omega)).2 hsub_lt⟩
        let r : ℕ := (k - cut) % (n + 1)
        have hr_lt : r < n + 1 := Nat.mod_lt _ (by omega)
        have hk_eq : cut + e.1 * (n + 1) + r = k := by
          have h1 := Nat.div_add_mod (k - cut) (n + 1)
          have hcomm :
              e.1 * (n + 1) + r = (n + 1) * ((k - cut) / (n + 1)) + (k - cut) % (n + 1) := by
            dsimp [e, r]; ring
          omega
        by_cases hrn : r = n
        · refine ⟨fIdx (edgeCol e) e, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩))), ?_⟩
          rw [(hfSpec (edgeCol e) e).2]; change cut + e.1 * (n + 1) + n = k; omega
        · let v : Fin n := ⟨r, by omega⟩
          refine ⟨pIdx (col v) v e, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(v, e), Finset.mem_univ _, rfl⟩))), ?_⟩
          rw [(hpSpec (col v) v e).2]; exact hk_eq
  obtain ⟨hMx, hMy, hMz⟩ := hM
  exact feasible_of_finset q ts (colorTriples_bounds n es hn hm hes) M hM_card hMx hMy hMz

private theorem threeDM_to_colorable (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h3 : ThreeDimensionalMatchingFeasible ((4 * n + 1) * es.length, colorTriples n es)) :
    (edgeGraph n es).Colorable 3 := by
  classical
  set m := es.length
  set q := (4 * n + 1) * m
  set cut := 3 * n * m
  set ts := colorTriples n es
  have hts_b := colorTriples_bounds n es hn hm hes
  obtain ⟨matching, hsub, _, hMx, hMy, hMz⟩ := h3
  have hinjX : ∀ {t₁ t₂}, t₁ ∈ matching → t₂ ∈ matching → t₁.1 = t₂.1 → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    obtain ⟨u, _, hu⟩ := hMx t₁.1 (hts_b t₁ (hsub.subset h1)).1
    exact (hu t₁ ⟨h1, rfl⟩).trans (hu t₂ ⟨h2, heq.symm⟩).symm
  have hinjY : ∀ {t₁ t₂}, t₁ ∈ matching → t₂ ∈ matching → t₁.2.1 = t₂.2.1 → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    obtain ⟨u, _, hu⟩ := hMy t₁.2.1 (hts_b t₁ (hsub.subset h1)).2.1
    exact (hu t₁ ⟨h1, rfl⟩).trans (hu t₂ ⟨h2, heq.symm⟩).symm
  have hinjZ : ∀ {t₁ t₂}, t₁ ∈ matching → t₂ ∈ matching → t₁.2.2 = t₂.2.2 → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    obtain ⟨u, _, hu⟩ := hMz t₁.2.2 (hts_b t₁ (hsub.subset h1)).2.2
    exact (hu t₁ ⟨h1, rfl⟩).trans (hu t₂ ⟨h2, heq.symm⟩).symm
  -- Classify every triple `t ∈ ts` by its 4 groups.
  have hmem_classify : ∀ t ∈ ts,
      (∃ (c : Fin 3) (e : Fin m), t =
        (cut + e.1 * (n + 1) + 2, cut + e.1 * (n + 1) + c.1, cut + e.1 * (n + 1) + n)) ∨
      (∃ (c : Fin 3) (v : Fin n) (e : Fin m), t =
        (3 * (e.1 * n + v.1) + c.1, 3 * (e.1 * n + v.1) + c.1, cut + e.1 * (n + 1) + v.1)) ∨
      (∃ (c : Fin 3) (v : Fin n) (e : Fin m), t =
        (3 * (e.1 * n + v.1) + c.1, 3 * (((e.1 + 1) % m) * n + v.1) + c.1,
          3 * (e.1 * n + v.1) + c.1)) ∨
      (∃ (c : Fin 3) (v : Fin n) (e : Fin m), t =
        let uv := es.getD e.1 (0, 0)
        if v.1 = uv.1 then
          (cut + e.1 * (n + 1), cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
        else if v.1 = uv.2 then
          (cut + e.1 * (n + 1) + 1, cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
        else (cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
              cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
              3 * (e.1 * n + v.1) + c.1)) := by
    intro t ht
    simp only [ts, colorTriples, List.mem_append] at ht
    rcases ht with ((((ht | ht) | ht) | ((ht | ht) | ht)) | ((ht | ht) | ht)) | ((ht | ht) | ht)
    · simp only [freeTriples, List.mem_map, List.mem_range] at ht
      obtain ⟨e, he, h⟩ := ht; exact Or.inl ⟨0, ⟨e, he⟩, h.symm⟩
    · simp only [freeTriples, List.mem_map, List.mem_range] at ht
      obtain ⟨e, he, h⟩ := ht; exact Or.inl ⟨1, ⟨e, he⟩, h.symm⟩
    · simp only [freeTriples, List.mem_map, List.mem_range] at ht
      obtain ⟨e, he, h⟩ := ht; exact Or.inl ⟨2, ⟨e, he⟩, h.symm⟩
    · simp only [passTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inl ⟨0, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩)
    · simp only [passTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inl ⟨1, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩)
    · simp only [passTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inl ⟨2, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩)
    · simp only [absorbTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inr (Or.inl ⟨0, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩))
    · simp only [absorbTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inr (Or.inl ⟨1, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩))
    · simp only [absorbTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inr (Or.inl ⟨2, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩))
    · simp only [portTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inr (Or.inr ⟨0, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩))
    · simp only [portTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inr (Or.inr ⟨1, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩))
    · simp only [portTriples, List.mem_flatMap, List.mem_map, List.mem_range] at ht
      obtain ⟨v, hv, e, he, h⟩ := ht; exact Or.inr (Or.inr (Or.inr ⟨2, ⟨v, hv⟩, ⟨e, he⟩, h.symm⟩))
  -- Step 1: Each `(v, e)` has `dZ v e = cut + e*(n+1) + v` covered by a `pass` triple.
  have hpass_ex : ∀ (v : Fin n) (e : Fin m), ∃ (c : Fin 3),
      (3 * (e.1 * n + v.1) + c.1, 3 * (e.1 * n + v.1) + c.1, cut + e.1 * (n + 1) + v.1) ∈
        matching := by
    intro v e
    have hlt : cut + e.1 * (n + 1) + v.1 < q := by
      have : e.1 * (n + 1) + v.1 < m * (n + 1) := by nlinarith [v.isLt, e.isLt]
      have : q = cut + m * (n + 1) := by dsimp [q, cut]; ring
      omega
    obtain ⟨t, ⟨htM, htz⟩, _⟩ := hMz (cut + e.1 * (n + 1) + v.1) hlt
    rcases hmem_classify t (hsub.subset htM) with
      ⟨c, e', h⟩ | ⟨c, v', e', h⟩ | ⟨c, v', e', h⟩ | ⟨c, v', e', h⟩
    · rw [h] at htz; dsimp only at htz
      have := (block_inj (n := n) (m := m) (by omega) (by omega) htz).2; omega
    · rw [h] at htz; dsimp only at htz
      obtain ⟨he', hv'⟩ := block_inj (n := n) (m := m) (by omega) (by omega) htz
      exact ⟨c, by rw [← he', ← hv', ← h]; exact htM⟩
    · rw [h] at htz; dsimp only at htz
      have := grid_lt_cut (m := m) v'.isLt e'.isLt c.isLt; omega
    · rw [h] at htz; dsimp only at htz; split_ifs at htz <;> dsimp only at htz <;>
        (have := grid_lt_cut (m := m) v'.isLt e'.isLt c.isLt; omega)
  let colVE (v : Fin n) (e : Fin m) : Fin 3 := (hpass_ex v e).choose
  have hcolVE_spec (v : Fin n) (e : Fin m) := (hpass_ex v e).choose_spec
  have habs_in : ∀ (v : Fin n) (e : Fin m) (c : Fin 3), c ≠ colVE v e →
      (3 * (e.1 * n + v.1) + c.1, 3 * (((e.1 + 1) % m) * n + v.1) + c.1,
        3 * (e.1 * n + v.1) + c.1) ∈ matching := by
    intro v e c hne
    have hlt_cut := grid_lt_cut (m := m) v.isLt e.isLt c.isLt
    have hlt : 3 * (e.1 * n + v.1) + c.1 < q := by dsimp [q, cut]; nlinarith
    obtain ⟨t, ⟨htM, htx⟩, _⟩ := hMx (3 * (e.1 * n + v.1) + c.1) hlt
    rcases hmem_classify t (hsub.subset htM) with
      ⟨c', e', h⟩ | ⟨c', v', e', h⟩ | ⟨c', v', e', h⟩ | ⟨c', v', e', h⟩
    · rw [h] at htx; dsimp only at htx; omega
    · rw [h] at htx; dsimp only at htx
      obtain ⟨hv', he', hc'⟩ := grid_inj v'.isLt v.isLt c'.isLt c.isLt htx
      have ht_eq := hinjZ htM (hcolVE_spec v e) (by dsimp only; rw [h, hv', he'])
      rw [h] at ht_eq
      have h1 := congrArg Prod.fst ht_eq; dsimp only at h1
      have hc_eq : c'.1 = (colVE v e).1 := by
        have := grid_inj v'.isLt v.isLt c'.isLt (colVE v e).isLt h1; omega
      exact absurd (Fin.ext (hc'.symm.trans hc_eq)) hne
    · rw [h] at htx; dsimp only at htx
      obtain ⟨hv', he', hc'⟩ := grid_inj v'.isLt v.isLt c'.isLt c.isLt htx
      rw [← hv', ← he', ← hc', ← h]; exact htM
    · rw [h] at htx; dsimp only at htx; split_ifs at htx <;> dsimp only at htx <;> omega
  have hcol_step : ∀ (v : Fin n) (e : Fin m),
      colVE v ⟨(e.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = colVE v e := by
    intro v e
    let e1 : Fin m := ⟨(e.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    by_contra hne
    have heq := hinjY (habs_in v e (colVE v e1) hne) (hcolVE_spec v e1) rfl
    have h3 := congrArg (fun t => t.2.2) heq; dsimp only at h3
    have := grid_lt_cut (m := m) v.isLt e.isLt (colVE v e1).isLt; omega
  have hcol_const : ∀ (v : Fin n) (e : Fin m), colVE v e = colVE v ⟨0, by omega⟩ := by
    intro v ⟨e, he⟩
    induction e with
    | zero => rfl
    | succ e ih =>
      have hstep := hcol_step v ⟨e, by omega⟩
      have hmod : (e + 1) % m = e + 1 := Nat.mod_eq_of_lt he
      have heq : (⟨(e + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨e + 1, he⟩ := Fin.ext hmod
      rw [heq] at hstep
      exact hstep.trans (ih (by omega))
  have hport_in : ∀ (v : Fin n) (e : Fin m),
      (let uv := es.getD e.1 (0, 0)
       let c := colVE v e
       if v.1 = uv.1 then
         (cut + e.1 * (n + 1), cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
       else if v.1 = uv.2 then
         (cut + e.1 * (n + 1) + 1, cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
       else (cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
             cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
             3 * (e.1 * n + v.1) + c.1)) ∈ matching := by
    intro v e
    set c := colVE v e
    have hlt_cut := grid_lt_cut (m := m) v.isLt e.isLt c.isLt
    have hlt : 3 * (e.1 * n + v.1) + c.1 < q := by dsimp [q, cut]; nlinarith
    obtain ⟨t, ⟨htM, htz⟩, _⟩ := hMz (3 * (e.1 * n + v.1) + c.1) hlt
    rcases hmem_classify t (hsub.subset htM) with
      ⟨c', e', h⟩ | ⟨c', v', e', h⟩ | ⟨c', v', e', h⟩ | ⟨c', v', e', h⟩
    · rw [h] at htz; dsimp only at htz; omega
    · rw [h] at htz; dsimp only at htz; omega
    · rw [h] at htz; dsimp only at htz
      obtain ⟨hv', he', hc'⟩ := grid_inj v'.isLt v.isLt c'.isLt c.isLt htz
      have ht_eq := hinjX htM (hcolVE_spec v e) (by dsimp only; rw [h, hv', he', hc'])
      rw [h] at ht_eq
      have h3 := congrArg (fun t => t.2.2) ht_eq; dsimp only at h3; omega
    · have htz' : 3 * (e'.1 * n + v'.1) + c'.1 = 3 * (e.1 * n + v.1) + c.1 := by
        rw [h] at htz; dsimp only at htz; split_ifs at htz <;> exact htz
      obtain ⟨hv', he', hc'⟩ := grid_inj v'.isLt v.isLt c'.isLt c.isLt htz'
      have hteq : t = (let uv := es.getD e.1 (0, 0)
          if v.1 = uv.1 then
            (cut + e.1 * (n + 1), cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
          else if v.1 = uv.2 then
            (cut + e.1 * (n + 1) + 1, cut + e.1 * (n + 1) + c.1, 3 * (e.1 * n + v.1) + c.1)
          else (cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
                cut + e.1 * (n + 1) + 3 + dummyRank uv.1 uv.2 v.1,
                3 * (e.1 * n + v.1) + c.1)) := by
        rw [h, hv', he', hc']
      rw [← hteq]; exact htM
  refine ⟨SimpleGraph.Coloring.mk (fun v => colVE v ⟨0, by omega⟩) ?_⟩
  have hedge_ne : ∀ (a b : Fin n), a ≠ b → (a.1, b.1) ∈ es →
      colVE a ⟨0, by omega⟩ ≠ colVE b ⟨0, by omega⟩ := fun a b hab hmem hcol_eq => by
    obtain ⟨e, he, hget⟩ := List.mem_iff_getElem.1 hmem
    have hgd : es.getD e (0, 0) = (a.1, b.1) := (List.getD_eq_getElem _ _ he).trans hget
    have hra := hport_in a ⟨e, he⟩
    have hrb := hport_in b ⟨e, he⟩
    dsimp only at hra hrb
    rw [hgd] at hra hrb
    have hab_ne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    simp only [↓reduceIte, hab_ne.symm] at hra hrb
    have hca : colVE a ⟨e, he⟩ = colVE b ⟨e, he⟩ :=
      (hcol_const a ⟨e, he⟩).trans (hcol_eq.trans (hcol_const b ⟨e, he⟩).symm)
    have heq := hinjY hra hrb (by dsimp only; rw [hca])
    have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
  intro u v hadj hcol_eq
  rcases hadj.2 with hmem | hmem
  · exact hedge_ne u v hadj.1 hmem hcol_eq
  · exact hedge_ne v u hadj.1.symm hmem hcol_eq.symm

-- Stage 3 equivalence: `edgeGraph n es` is 3-colorable iff `colorTriples n es` has a 3DM.
theorem colorable_iff_threeDM (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔
      ThreeDimensionalMatchingFeasible ((4 * n + 1) * es.length, colorTriples n es) :=
  ⟨colorable_to_threeDM n es hn hm hes, threeDM_to_colorable n es hn hm hes⟩

-- Well-formedness of `colorToMPM n es` on loopless graphs with `n ≥ 3` and `es.length ≥ 1`.
theorem colorToMPM_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    WellFormed (colorToMPM n es) := by
  set m := es.length
  set q := (4 * n + 1) * m
  set cut := 3 * n * m
  set p := (9 * n + 3) * m
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  have hcut : cut ≤ q := by dsimp [q, cut]; nlinarith
  have hp_eq : (colorTriples n es).length = p := length_colorTriples n es
  have hp_cut : (colorTriples n es).length = 3 * q - cut := by
    have hmul : 3 * q = p + cut := by dsimp [p, q, cut]; ring
    rw [hp_eq]; omega
  have hlen_pos := fourBinItems_length_and_pos q cut (colorTriples n es) hq hcut hp_cut
  have hmult := colorTriples_mults n es hn hm hes
  have hsum := fourBinItems_sum q cut (colorTriples n es) hq hcut hp_cut
    (colorTriples_bounds n es hn hm hes) hmult.1 hmult.2.1 hmult.2.2
  rw [hp_eq] at hlen_pos hsum
  exact toMPM_wellFormed p (binTarget q) (colorItems n es) (by dsimp [p]; nlinarith)
    hlen_pos.1 hsum

-- Combinatorial equivalence of the full 3-stage reduction: `edgeGraph n es` is 3-colorable iff
-- `colorToMPM n es` is feasible for `PMPM2|chains; p_i=1|Σw_iC_i`.
theorem colorToMPM_feasible_iff (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔
      MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible (colorToMPM n es) := by
  set m := es.length
  set q := (4 * n + 1) * m
  set cut := 3 * n * m
  set p := (9 * n + 3) * m
  have hq : 1 ≤ q := by dsimp [q]; nlinarith
  have hcut : cut ≤ q := by dsimp [q, cut]; nlinarith
  have hp_eq : (colorTriples n es).length = p := length_colorTriples n es
  have hp_cut : (colorTriples n es).length = 3 * q - cut := by
    have hmul : 3 * q = p + cut := by dsimp [p, q, cut]; ring
    rw [hp_eq]; omega
  have hlen_pos := fourBinItems_length_and_pos q cut (colorTriples n es) hq hcut hp_cut
  have hmult := colorTriples_mults n es hn hm hes
  have hsum := fourBinItems_sum q cut (colorTriples n es) hq hcut hp_cut
    (colorTriples_bounds n es hn hm hes) hmult.1 hmult.2.1 hmult.2.2
  have h3 := colorable_iff_threeDM n es hn hm hes
  have h2 := threeDM_iff_exactFourBin q cut (colorTriples n es) hq
    (colorTriples_bounds n es hn hm hes) hmult.1 hmult.2.1 hmult.2.2
  rw [hp_eq] at hlen_pos hsum h2
  have h1 := toMPM_feasible_iff p (binTarget q) (colorItems n es) (by dsimp [p]; nlinarith)
    hlen_pos.1 hlen_pos.2 hsum
  exact h3.trans (h2.trans h1.symm)

end Internal
end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
