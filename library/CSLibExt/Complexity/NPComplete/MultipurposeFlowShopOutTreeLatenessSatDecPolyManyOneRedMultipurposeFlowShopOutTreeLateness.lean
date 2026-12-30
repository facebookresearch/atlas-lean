/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLatenessOneStage
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Data.List.Sigma
import Mathlib.Data.Fintype.EquivFin

/-!
# SAT reduces to `FMPM|outtree; p_ij = 1|L_max`

The reduction uses independent sets and unit-time chains in a single stage.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (Prec completionTime)
open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.PolynomialEncoding

private abbrev Edge := ℕ × ℕ

-- Vertex, depth, copy number (zero for chain jobs), side, first endpoint.
private abbrev Tag := ℕ × ℕ × ℕ × Bool × ℕ

private def chain (v d : ℕ) : Tag := (v, d, 0, false, 0)

private def pad (i : ℕ) : Tag := (0, 0, i + 1, false, 0)

private def leaf (p : Edge × ℕ) (b : Bool) (i : ℕ) : Tag :=
  (if b then p.1.2 else p.1.1, 2 * p.2 + 1, i + 1, b, p.1.1)

private def jobs (n k : ℕ) (es : List Edge) : List Tag :=
  (List.range (n + 1 + k)).map pad ++
  ((List.range n ×ˢ List.range (2 * es.length + 1)).map (fun p => chain p.1 p.2) ++
  (es.zipIdx ×ˢ ([false, true] ×ˢ List.range (n + 1))).map (fun p => leaf p.1 p.2.1 p.2.2))

private def due (x : Tag) : ℕ :=
  if x.2.2.1 = 0 then x.2.1 + 2 else if x.2.1 = 0 then 1 else x.2.1 + 2

private def earlier (x y : Tag) : Bool :=
  decide (x.2.2.1 = 0) && decide (x.1 = y.1) && decide (x.2.1 < y.2.1)

private theorem earlier_iff {x y : Tag} : earlier x y ↔
    x.2.2.1 = 0 ∧ x.1 = y.1 ∧ x.2.1 < y.2.1 := by
  simp [earlier, and_assoc]

private def arcs (l : List Tag) : List Edge :=
  (l.zipIdx ×ˢ l.zipIdx).flatMap fun q =>
    if earlier q.1.1 q.2.1 then [(q.1.2, q.2.2)] else []

private abbrev shop (m : ℕ) (l : List Tag) : MultipurposeFlowShopOutTreeLatenessInstance :=
  (m, [List.range m], l.map (fun x => (due x, 0)), arcs l, 0, 0)

private def Fits (m : ℕ) (l : List Tag) : Prop :=
  ∃ t : Tag → ℕ, (∀ x ∈ l, t x + 1 ≤ due x) ∧
    (∀ x ∈ l, ∀ y ∈ l, earlier x y → t x < t y) ∧
    ∀ r (A : Finset Tag), (∀ x ∈ A, x ∈ l ∧ t x = r) → A.card ≤ m

/-! ### Passing between job names and the encoded schedule -/

private theorem mem_arcs {l : List Tag} {i j : ℕ} :
    (i, j) ∈ arcs l ↔ ∃ (hi : i < l.length) (hj : j < l.length), earlier l[i] l[j] := by
  rw [arcs, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨x, a⟩, ⟨y, b⟩⟩, hm, hp⟩
    simp only [List.mem_product, List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hm
    obtain ⟨⟨ha, h⟩, ⟨hb, h'⟩⟩ := hm
    split at hp
    · simp only [List.mem_singleton, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨ha, hb, by rwa [h, h']⟩
    · simp at hp
  · rintro ⟨hi, hj, he⟩
    exact ⟨((l[i], i), (l[j], j)), by simp [List.mem_zipIdx_iff_getElem?, hi, hj], by simp [he]⟩

private def name {m : ℕ} {l : List Tag} (j : Job (shop m l)) : Tag :=
  l[j.val]'(by simpa [shop] using j.isLt)

private theorem name_mem {m : ℕ} {l : List Tag} (j : Job (shop m l)) : name j ∈ l :=
  List.getElem_mem _

private theorem name_inj {m : ℕ} {l : List Tag} (hd : l.Nodup) :
    Function.Injective (name (m := m) (l := l)) := by
  intro i j h
  exact Fin.ext ((hd.getElem_inj_iff ..).mp h)

private theorem prec_iff {m : ℕ} {l : List Tag} {i j : Job (shop m l)} :
    Prec (arcs l) i j ↔ earlier (name i) (name j) := by
  exact mem_arcs.trans ⟨fun ⟨_, _, h⟩ => h, fun h =>
    ⟨by simpa [shop] using i.isLt, by simpa [shop] using j.isLt, h⟩⟩

private theorem date_eq {m : ℕ} {l : List Tag} (j : Job (shop m l)) :
    dueDate (shop m l) j = (due (name j) : ℤ) := by
  simp [dueDate, shop, List.get_eq_getElem, name]

private theorem wellFormed {m : ℕ} {l : List Tag} (hd : l.Nodup) (hne : l ≠ [])
    (hc : ∀ x ∈ l, x.2.2.1 = 0 → x = chain x.1 x.2.1) : WellFormed (shop m l) := by
  refine ⟨by simp [MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed],
    by simpa [shop] using hne, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj, -⟩ := mem_arcs.mp h
    simpa [shop] using And.intro hi hj
  · refine { irrefl := ?_, trans := ?_ }
    · intro i h
      exact (Nat.lt_irrefl _) (earlier_iff.mp (prec_iff.mp h)).2.2
    · intro i j k h g
      obtain ⟨hi, hij, hij'⟩ := earlier_iff.mp (prec_iff.mp h)
      obtain ⟨-, hjk, hjk'⟩ := earlier_iff.mp (prec_iff.mp g)
      exact prec_iff.mpr (earlier_iff.mpr ⟨hi, hij.trans hjk, hij'.trans hjk'⟩)
  · intro k i j hi hj
    obtain ⟨ci, vi, -⟩ := earlier_iff.mp (prec_iff.mp hi.1)
    obtain ⟨cj, vj, -⟩ := earlier_iff.mp (prec_iff.mp hj.1)
    have hv := vi.trans vj.symm
    rcases lt_trichotomy (name i).2.1 (name j).2.1 with h | h | h
    · exact (hi.2 j ⟨prec_iff.mpr (earlier_iff.mpr ⟨ci, hv, h⟩), hj.1⟩).elim
    · apply name_inj hd
      exact (hc _ (name_mem i) ci).trans ((congrArg₂ chain hv h).trans (hc _ (name_mem j) cj).symm)
    · exact (hj.2 i ⟨prec_iff.mpr (earlier_iff.mpr ⟨cj, hv.symm, h⟩), hi.1⟩).elim

private theorem single_stage {m : ℕ} {l : List Tag}
    (σ : Job (shop m l) → Stage (shop m l) → ℕ) (i : Job (shop m l)) :
    completionTime (fun _ _ => 1) σ i = σ i 0 + 1 := by
  have h : (Finset.univ : Finset (Stage (shop m l))) = {0} := by
    change (Finset.univ : Finset (Fin 1)) = {0}
    ext s
    simp [Subsingleton.elim s 0]
  rw [completionTime, h, Finset.sup_singleton]

private theorem feasible_of_fits {m : ℕ} {l : List Tag} (hd : l.Nodup) (h : Fits m l) :
    MultipurposeFlowShopOutTreeLatenessFeasible (shop m l) := by
  obtain ⟨t, ht, hp, hcap⟩ := h
  let pool (r : ℕ) := l.toFinset.filter (fun x => t x = r)
  have hm (r : ℕ) : (pool r).card ≤ m := hcap r _ (by simp [pool])
  let rank (i : Job (shop m l)) := (pool (t (name i))).equivFin
    ⟨name i, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (name_mem i), rfl⟩⟩
  let a (i : Job (shop m l)) : Fin m := (rank i).castLE (hm _)
  refine ⟨fun i _ => t (name i), fun i _ => a i, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i s
    change (a i).val ∈ [List.range m].get s
    change Fin 1 at s
    simp [Subsingleton.elim s 0]
  · intro i s hs
    exact (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le s.val)) hs).elim
  · intro i s j s' hne he
    have htime : t (name i) ≠ t (name j) := by
      intro hij
      have hr : (rank i).val = (rank j).val := congrArg Fin.val he
      have inj {r s : ℕ} (h : r = s) (x : pool r) (y : pool s)
          (e : ((pool r).equivFin x).val = ((pool s).equivFin y).val) : x.val = y.val := by
        subst s
        exact congrArg Subtype.val ((pool r).equivFin.injective (Fin.ext e))
      have hs : s = s' := Subsingleton.elim (α := Fin 1) s s'
      exact hne (Prod.ext (name_inj hd (inj hij _ _ hr)) hs)
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [Finset.mem_Ico] at hr hr'
    omega
  · intro i j hij s
    rw [single_stage]
    exact hp _ (name_mem i) _ (name_mem j) (prec_iff.mp hij)
  · intro i
    rw [single_stage, date_eq]
    have := ht _ (name_mem i)
    change ((t (name i) + 1 : ℕ) : ℤ) - due (name i) ≤ 0
    omega

private theorem fits_of_feasible {m : ℕ} {l : List Tag}
    (h : MultipurposeFlowShopOutTreeLatenessFeasible (shop m l)) : Fits m l := by
  classical
  obtain ⟨σ, a, ⟨hs, hp⟩, hd⟩ := h
  have rep (x : Tag) (hx : x ∈ l) : ∃ i : Job (shop m l), name i = x := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, by simpa [shop] using hi⟩, rfl⟩
  choose idx he using rep
  let t (x : Tag) := if hx : x ∈ l then σ (idx x hx) 0 else 0
  let mach (x : Tag) := if hx : x ∈ l then (a (idx x hx) 0).val else 0
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x hx
    have h := hd (idx x hx)
    rw [single_stage, date_eq, he] at h
    change ((σ (idx x hx) 0 + 1 : ℕ) : ℤ) - due x ≤ 0 at h
    simp only [t, dite_eq_left hx]
    omega
  · intro x hx y hy hxy
    simp only [t, dite_eq_left hx, dite_eq_left hy]
    have h := hp (idx x hx) (idx y hy) (prec_iff.mpr (by rwa [he, he])) 0
    rwa [single_stage] at h
  · intro r A hA
    rw [← Finset.card_range m]
    apply Finset.card_le_card_of_injOn mach
    · intro x hx
      have h := (hA x hx).1
      exact Finset.mem_range.mpr (by simp [mach, h])
    · intro x hx y hy heq
      obtain ⟨hx', htx⟩ := hA x hx
      obtain ⟨hy', hty⟩ := hA y hy
      simp only [mach, t, dite_eq_left hx', dite_eq_left hy'] at htx hty heq
      by_contra hne
      have hpair : (idx x hx', (0 : Fin 1)) ≠ (idx y hy', 0) := fun h =>
        hne ((he x hx').symm.trans ((congrArg name (congrArg Prod.fst h)).trans (he y hy')))
      have hdis := hs.2.2 _ _ _ _ hpair (Fin.ext heq)
      have h₁ : r ∈ Finset.Ico (σ (idx x hx') 0) (σ (idx x hx') 0 + 1) := by simp [htx]
      exact Finset.disjoint_left.mp hdis h₁ (by simp [hty])

/-! ### The three kinds of jobs -/

private theorem mem_jobs {x : Tag} {n k : ℕ} {es : List Edge} :
    x ∈ jobs n k es ↔ (∃ i < n + 1 + k, x = pad i) ∨
      (∃ v < n, ∃ d ≤ 2 * es.length, x = chain v d) ∨
      ∃ p ∈ es.zipIdx, ∃ b, ∃ i ≤ n, x = leaf p b i := by
  simp only [jobs, List.mem_append, List.mem_map]
  refine or_congr (by simp [eq_comm]) (or_congr ?_ ?_)
  · constructor
    · rintro ⟨⟨v, d⟩, hm, rfl⟩
      simp only [List.mem_product, List.mem_range] at hm
      exact ⟨v, hm.1, d, Nat.le_of_lt_succ hm.2, rfl⟩
    · rintro ⟨v, hv, d, hd, rfl⟩
      exact ⟨(v, d), by simp [hv, hd], rfl⟩
  · constructor
    · rintro ⟨⟨p, b, i⟩, hm, rfl⟩
      simp only [List.mem_product, List.mem_range] at hm
      exact ⟨p, hm.1, b, i, Nat.le_of_lt_succ hm.2.2, rfl⟩
    · rintro ⟨p, hp, b, i, hi, rfl⟩
      exact ⟨(p, b, i), by cases b <;> simp [hp, hi], rfl⟩

private theorem edge_index {es : List Edge} {p q : Edge × ℕ}
    (hp : p ∈ es.zipIdx) (hq : q ∈ es.zipIdx) (he : p.2 = q.2) : p = q :=
  List.inj_on_of_nodup_map (List.nodup_zipIdx_map_snd es) hp hq he

private theorem jobs_nodup (n k : ℕ) (es : List Edge) : (jobs n k es).Nodup := by
  have hn := List.Nodup.of_map _ (List.nodup_zipIdx_map_snd es)
  rw [jobs, List.nodup_append, List.nodup_append]
  refine ⟨List.nodup_range.map (by intro i j h; simpa [pad] using h), ⟨?_, ?_, ?_⟩, ?_⟩
  · apply (List.nodup_range.product List.nodup_range).map
    rintro ⟨v, d⟩ ⟨w, e⟩ h
    simpa [chain] using h
  · refine (hn.product ((show [false, true].Nodup by decide).product List.nodup_range)).map_on ?_
    rintro ⟨p, b, i⟩ hp ⟨q, c, j⟩ hq h
    simp only [leaf, Prod.mk.injEq] at h
    have he := edge_index (List.mem_product.mp hp).1 (List.mem_product.mp hq).1 (by omega)
    exact Prod.ext he (Prod.ext h.2.2.2.1 (Nat.succ.inj h.2.2.1))
  · intro x hx y hy
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    simp [chain, leaf]
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with h | h <;>
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp h <;> simp [pad, chain, leaf]

private theorem chain_only {n k : ℕ} {es : List Edge} {x : Tag}
    (h : x ∈ jobs n k es) (hc : x.2.2.1 = 0) : x = chain x.1 x.2.1 := by
  rcases mem_jobs.mp h with ⟨i, -, rfl⟩ | ⟨v, -, d, -, rfl⟩ | ⟨p, -, b, i, -, rfl⟩
  · simp [pad] at hc
  · rfl
  · simp [leaf] at hc

private theorem shop_spec (n k : ℕ) (es : List Edge) :
    OneStageOutput (bitEncode (shop (2 * n + 1) (jobs n k es))) ∧
      (multipurposeFlowShopOutTreeLatenessDec (bitEncode (shop (2 * n + 1) (jobs n k es))) = true ↔
        Fits (2 * n + 1) (jobs n k es)) := by
  have hn : jobs n k es ≠ [] := List.ne_nil_of_mem (mem_jobs.mpr (.inl ⟨0, by omega, rfl⟩) :
    pad 0 ∈ jobs n k es)
  have hw := wellFormed (m := 2 * n + 1) (jobs_nodup n k es) hn (fun _ h => chain_only h)
  refine ⟨.inr ⟨_, _, _, Nat.succ_pos _, ?_, hw, rfl⟩, ?_⟩
  · intro d hd
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hd
    rfl
  simp only [multipurposeFlowShopOutTreeLatenessDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  exact ⟨fits_of_feasible, feasible_of_fits (jobs_nodup n k es)⟩

private def Independent (n k : ℕ) (es : List Edge) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.card = k ∧ ∀ e ∈ es, e.1 ∈ S → e.2 ∉ S

-- At time zero there are pads and the roots of the chains outside S.
private def initial (n k : ℕ) (S : Finset ℕ) : Finset Tag :=
  (Finset.range (n + 1 + k)).image pad ∪ ((Finset.range n) \ S).image (fun v => chain v 0)

private theorem initial_size {n : ℕ} (k : ℕ) {S : Finset ℕ} (hs : S ⊆ Finset.range n) :
    (initial n k S).card = n + 1 + k + (n - S.card) := by
  have hi : Function.Injective pad := by intro i j h; simpa [pad] using h
  have hj : Function.Injective (fun v => chain v 0) := by intro i j h; simpa [chain] using h
  rw [initial, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ hj, Finset.card_sdiff_of_subset hs, Finset.card_range,
    Finset.card_range]
  rw [Finset.disjoint_left]
  simp [pad, chain]

/-! ### From an independent set to a schedule -/

private def delay (S : Finset ℕ) (v : ℕ) : ℕ := if v ∈ S then 1 else 0

private def start (S : Finset ℕ) (x : Tag) : ℕ :=
  if x.2.2.1 = 0 then x.2.1 + delay S x.1 else if x.2.1 = 0 then 0 else
    x.2.1 + (if x.2.2.2.1 then 1 - delay S x.2.2.2.2 else delay S x.2.2.2.2)

private theorem start_leaf (S : Finset ℕ) (p : Edge × ℕ) (b : Bool) (i : ℕ) :
    start S (leaf p b i) = 2 * p.2 + 1 + (if b then 1 - delay S p.1.1 else delay S p.1.1) := by
  cases b <;> simp [start, leaf]

private theorem start_order {n k : ℕ} {es : List Edge} {S : Finset ℕ}
    (hs : ∀ e ∈ es, e.1 ∈ S → e.2 ∉ S) {x y : Tag}
    (hy : y ∈ jobs n k es) (h : earlier x y) : start S x < start S y := by
  obtain ⟨hc, hv, hd⟩ := earlier_iff.mp h
  have hx : start S x = x.2.1 + delay S y.1 := by simp [start, hc, hv]
  rw [hx]
  rcases mem_jobs.mp hy with ⟨i, -, rfl⟩ | ⟨v, -, d, -, rfl⟩ | ⟨p, hp, b, i, -, rfl⟩
  · simp [pad] at hd
  · simpa [start, chain] using hd
  · rw [start_leaf]
    have he := hs _ (List.fst_mem_of_mem_zipIdx hp)
    change x.2.1 < 2 * p.2 + 1 at hd
    cases b
    · exact Nat.add_lt_add_right hd (delay S p.1.1)
    · change x.2.1 + delay S p.1.2 < 2 * p.2 + 1 + (1 - delay S p.1.1)
      unfold delay
      split_ifs <;> first | omega | solve_by_elim

-- For positive times, reserve n machines for chains and n + 1 for an endpoint's copies.
private def lane (n : ℕ) (x : Tag) : ℕ :=
  if x.2.2.1 = 0 then x.1 else n + (x.2.2.1 - 1)

private theorem leaf_time {es : List Edge} {p q : Edge × ℕ} (hp : p ∈ es.zipIdx)
    (hq : q ∈ es.zipIdx) {S : Finset ℕ} {b c : Bool} {i j : ℕ}
    (h : start S (leaf p b i) = start S (leaf q c j)) : p = q ∧ b = c := by
  rw [start_leaf, start_leaf] at h
  have h₁ : delay S p.1.1 ≤ 1 := by simp [delay]; split <;> omega
  have h₂ : delay S q.1.1 ≤ 1 := by simp [delay]; split <;> omega
  have h₃ : p.2 = q.2 := by split_ifs at h <;> omega
  obtain rfl := edge_index hp hq h₃
  exact ⟨rfl, by cases b <;> cases c <;> simp at h ⊢ <;> omega⟩

private theorem lanes {n k : ℕ} {es : List Edge} {S : Finset ℕ} {r : ℕ} (hr : r ≠ 0)
    (A : Finset Tag) (ha : ∀ x ∈ A, x ∈ jobs n k es ∧ start S x = r) : A.card ≤ 2 * n + 1 := by
  have cases' (x : Tag) (hx : x ∈ A) :
      (∃ v < n, ∃ d, x = chain v d) ∨
      ∃ p ∈ es.zipIdx, ∃ b, ∃ i ≤ n, x = leaf p b i := by
    obtain ⟨h, ht⟩ := ha x hx
    rcases mem_jobs.mp h with ⟨i, -, rfl⟩ | ⟨v, hv, d, -, rfl⟩ | h
    · exact (hr (ht.symm.trans (by simp [start, pad]))).elim
    · exact .inl ⟨v, hv, d, rfl⟩
    · exact .inr h
  rw [← Finset.card_range (2 * n + 1)]
  apply Finset.card_le_card_of_injOn (lane n)
  · intro x hx
    apply Finset.mem_range.mpr
    rcases cases' x hx with ⟨v, hv, d, rfl⟩ | ⟨p, -, b, i, hi, rfl⟩ <;>
      simp [lane, chain, leaf] <;> omega
  · intro x hx y hy he
    have ht := (ha x hx).2.trans (ha y hy).2.symm
    rcases cases' x hx with ⟨v, hv, d, rfl⟩ | ⟨p, hp, b, i, -, rfl⟩ <;>
      rcases cases' y hy with ⟨w, hw, e, rfl⟩ | ⟨q, hq, c, j, -, rfl⟩
    · change v = w at he
      subst w
      have hde : d = e := by simpa [start, chain] using ht
      rw [hde]
    · simp [lane, chain, leaf] at he
      omega
    · simp [lane, chain, leaf] at he
      omega
    · obtain ⟨rfl, rfl⟩ := leaf_time hp hq ht
      have hij : i = j := by simpa [lane, leaf] using he
      rw [hij]

private theorem fits_of_independent {n k : ℕ} {es : List Edge} (h : Independent n k es) :
    Fits (2 * n + 1) (jobs n k es) := by
  obtain ⟨S, hs, hk, he⟩ := h
  refine ⟨start S, ?_, fun _ _ _ hy => start_order he hy, ?_⟩
  · intro x _
    unfold start due delay
    split_ifs <;> omega
  · intro r A ha
    by_cases hr : r = 0
    · apply le_trans (b := (initial n k S).card)
      · apply Finset.card_le_card
        intro x hx
        obtain ⟨hm, ht⟩ := ha x hx
        rw [hr] at ht
        rcases mem_jobs.mp hm with ⟨i, hi, rfl⟩ | ⟨v, hv, d, -, rfl⟩ | ⟨p, -, b, i, -, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
        · have hn : v ∉ S := by intro h; simp [start, chain, delay, h] at ht
          have hd : d = 0 := by simpa [start, chain, delay, hn] using ht
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, hn⟩, by rw [hd]⟩)
        · rw [start_leaf] at ht
          omega
      · rw [initial_size k hs, hk]
        have := Finset.card_le_card hs
        rw [Finset.card_range, hk] at this
        omega
    · exact lanes hr A ha

/-! ### From a schedule to an independent set -/

private theorem independent_of_fits {n k : ℕ} {es : List Edge}
    (h : Fits (2 * n + 1) (jobs n k es)) : Independent n k es := by
  obtain ⟨t, ht, hp, hcap⟩ := h
  let S := (Finset.range n).filter (fun v => t (chain v 0) ≠ 0)
  have hs : S ⊆ Finset.range n := Finset.filter_subset ..
  have mem (v d : ℕ) (hv : v < n) (hd : d ≤ 2 * es.length) : chain v d ∈ jobs n k es :=
    mem_jobs.mpr (.inr (.inl ⟨v, hv, d, hd, rfl⟩))
  have hk : k ≤ S.card := by
    have h₀ : (initial n k S).card ≤ 2 * n + 1 := by
      apply hcap 0
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hmem : pad i ∈ jobs n k es := mem_jobs.mpr (.inl ⟨i, Finset.mem_range.mp hi, rfl⟩)
        exact ⟨hmem, by simpa [due, pad] using ht _ hmem⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hvn, hvs⟩ := Finset.mem_sdiff.mp hv
        exact ⟨mem v 0 (Finset.mem_range.mp hvn) (by omega),
          by by_contra hn; exact hvs (Finset.mem_filter.mpr ⟨hvn, hn⟩)⟩
    rw [initial_size k hs] at h₀
    omega
  have late (v : ℕ) (hv : v ∈ S) (d : ℕ) (hd : d ≤ 2 * es.length) :
      d < t (chain v d) := by
    obtain ⟨hvn, hv₀⟩ := Finset.mem_filter.mp hv
    induction d with
    | zero => exact Nat.pos_of_ne_zero hv₀
    | succ d ih =>
      have h₁ := ih (by omega)
      have h₂ := hp _ (mem v d (Finset.mem_range.mp hvn) (by omega)) _
        (mem v (d + 1) (Finset.mem_range.mp hvn) hd) (by simp [earlier, chain])
      omega
  obtain ⟨T, hT, heq⟩ := Finset.exists_subset_card_eq hk
  refine ⟨T, hT.trans hs, heq, ?_⟩
  intro e he hu hv
  obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp he
  have hiz : (e, j) ∈ es.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hj, hj'⟩)
  let f (q : Bool × ℕ) := leaf (e, j) q.1 q.2
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨c, a⟩ h
    simp only [f, leaf, Prod.mk.injEq] at h
    exact Prod.ext h.2.2.2.1 (Nat.succ.inj h.2.2.1)
  have hc := hcap (2 * j + 2) ((Finset.univ ×ˢ Finset.range (n + 1)).image f)
  rw [Finset.card_image_of_injective _ hf, Finset.card_product, Finset.card_range,
    Finset.card_univ, Fintype.card_bool] at hc
  suffices 2 * (n + 1) ≤ 2 * n + 1 by omega
  apply hc
  intro x hx
  obtain ⟨⟨b, i⟩, hm, rfl⟩ := Finset.mem_image.mp hx
  have hi : i < n + 1 := Finset.mem_range.mp (Finset.mem_product.mp hm).2
  have hmem : f (b, i) ∈ jobs n k es :=
    mem_jobs.mpr (.inr (.inr ⟨_, hiz, b, i, Nat.le_of_lt_succ hi, rfl⟩))
  refine ⟨hmem, ?_⟩
  have hv' : (f (b, i)).1 ∈ S := by
    cases b
    · exact hT hu
    · exact hT hv
  have hvn := Finset.mem_range.mp (hs hv')
  have h₁ := late _ hv' (2 * j) (by omega)
  have h₂ := hp _ (mem _ (2 * j) hvn (by omega)) _ hmem (by simp [earlier, chain, f, leaf])
  have h₃ := ht _ hmem
  rw [show due (f (b, i)) = 2 * j + 1 + 2 by simp [due, f, leaf]] at h₃
  omega

private theorem independent_iff {n k : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    (∃ s, (toGraph n bits).IsNIndepSet k s) ↔ Independent n k (edgesOfBits n bits) := by
  simp_rw [← SimpleGraph.isNClique_compl, ← toGraph_map_not hb, exists_natClique_iff]
  constructor
  · rintro ⟨S, hs, hk, h⟩
    refine ⟨S, fun v hv => Finset.mem_range.mpr (hs v hv), hk, ?_⟩
    rintro ⟨u, v⟩ he hu hv
    obtain ⟨huv, hvn⟩ := edge_increasing he
    have ha := h u hu v hv huv
    rw [adjBits_map_not hb huv.ne (hs _ hu) hvn, (mem_edges hb huv hvn).mp he] at ha
    contradiction
  · rintro ⟨S, hs, hk, h⟩
    have hs' (v : ℕ) (hv : v ∈ S) : v < n := Finset.mem_range.mp (hs hv)
    refine ⟨S, hs', hk, ?_⟩
    intro u hu v hv huv
    rw [adjBits_map_not hb huv.ne (hs' _ hu) (hs' _ hv)]
    have hn : adjBits n bits u v ≠ true := fun he =>
      h (u, v) ((mem_edges hb huv (hs' _ hv)).mpr he) hu hv
    simp [hn]

/-! ### Computing the lists and their canonical encoding -/

open PolyRaw (pair fst snd snd_fst snd_snd const natAdd natMul natEq natLt)

private theorem rawProduct {α β γ : Type} [eα : BitstringEncoding α] [eβ : BitstringEncoding β]
    [eγ : BitstringEncoding γ] {f : α → List β} {g : α → List γ} (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw (fun x => f x ×ˢ g x) := by
  exact hf.listFlatMap (f := fun x b => (g x).map (b, ·))
    ((fst.comp hg).listMap (f := fun p c => (p.2, c)) (pair (fst.comp snd) snd))

private theorem rawLeaf : PolyRaw (fun p : (Edge × ℕ) × Bool × ℕ => leaf p.1 p.2.1 p.2.2) := by
  have hu : PolyRaw (fun p : (Edge × ℕ) × Bool × ℕ => p.1.1.1) := fst.comp (fst.comp fst)
  have hv : PolyRaw (fun p : (Edge × ℕ) × Bool × ℕ => p.1.1.2) := fst.comp (fst.comp snd)
  have hd := natAdd (natMul (const 2) (fst.comp snd :
    PolyRaw (fun p : (Edge × ℕ) × Bool × ℕ => p.1.2))) (const 1)
  exact pair (PolyRaw.ite snd_fst hv hu)
    (pair hd (pair (natAdd snd_snd (const 1)) (pair snd_fst hu)))

private theorem rawDue : PolyRaw due := by
  have hc : PolyRaw (fun x : Tag => x.2.2.1) := snd.comp snd_fst
  have hd : PolyRaw (fun x : Tag => x.2.1) := snd_fst
  have h := natAdd hd (const 2)
  exact (PolyRaw.ite ((hc.pair (const 0)).comp natEq) h
    (PolyRaw.ite ((hd.pair (const 0)).comp natEq) (const 1) h)).congr fun x => by simp [due]

private theorem rawEarlier : PolyRaw (fun p : Tag × Tag => earlier p.1 p.2) := by
  have hc : PolyRaw (fun x : Tag => x.2.2.1) := snd.comp snd_fst
  exact PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (((fst.comp hc).pair (const 0)).comp natEq)
      ((pair (fst.comp fst) snd_fst).comp natEq))
    ((pair (fst.comp snd_fst) (snd.comp snd_fst)).comp natLt)

private theorem rawArcs : PolyRaw arcs := by
  have hz : PolyRaw (fun l : List Tag => l.zipIdx) := PolyRaw.zipIdx
  have h : PolyRaw (fun p : (Tag × ℕ) × (Tag × ℕ) =>
      if earlier p.1.1 p.2.1 then [(p.1.2, p.2.2)] else []) :=
    PolyRaw.ite ((pair (fst.comp fst) snd_fst).comp rawEarlier)
      (PolyRaw.singleton (pair (fst.comp snd) snd_snd)) PolyRaw.nil
  exact (rawProduct hz hz).listFlatMap (f := fun _ p =>
    if earlier p.1.1 p.2.1 then [(p.1.2, p.2.2)] else []) (snd.comp h)

-- The pair-bit input witnesses unary bounds on both numbers in the edge-list tuple.
private abbrev Input := List Bool × ℕ × List Edge × ℕ × ℕ

private def count (x : Input) := min x.2.1 x.1.length

private def quota (x : Input) := min x.2.2.2.1 x.1.length

private def build (x : Input) := shop (2 * count x + 1) (jobs (count x) (quota x) x.2.2.1)

private theorem rawBuild : PolyRaw build := by
  have clamp {g : Input → ℕ} (hg : PolyRaw g) : PolyRaw (fun x => min (g x) x.1.length) := by
    have hl : PolyRaw (fun x : Input => x.1.length) := fst.comp PolyRaw.length
    refine (PolyRaw.ite ((hg.pair hl).comp natLt) hg hl).congr fun x => ?_
    simp only [decide_eq_true_eq]
    split <;> omega
  have hn : PolyRaw count := clamp snd_fst
  have hk : PolyRaw quota := clamp (snd.comp (snd.comp snd_fst))
  have he : PolyRaw (fun x : Input => x.2.2.1) := snd.comp snd_fst
  have bound' (x : Input) : count x ≤ (bitEncode x).length ∧ quota x ≤ (bitEncode x).length ∧
      x.2.2.1.length ≤ (bitEncode x).length := by
    have h₁ := PolyRaw.length_le_encode_list x.1
    have h₂ := PolyRaw.length_le_encode_list x.2.2.1
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit, count, quota]
    omega
  have loop {g : Input → ℕ} (hg : PolyRaw g) (hb : ∀ x, g x ≤ 2 * (bitEncode x).length + 1) :
      PolyRaw (fun x => List.range (g x)) := by
    exact hg.range (Polynomial.C 2 * Polynomial.X + 1) (by simpa using hb)
  have hn' := natAdd hn (const 1)
  have hm := natAdd (natMul (const 2) hn) (const 1)
  have hm' := loop hm (fun x => by have := bound' x; omega)
  have hpad := loop (natAdd hn' hk) (fun x => by have := bound' x; omega)
  have hv := loop hn (fun x => by have := bound' x; omega)
  have hd := loop (natAdd (natMul (const 2) (he.comp PolyRaw.length)) (const 1))
    (fun x => by have := bound' x; omega)
  have hc := loop hn' (fun x => by have := bound' x; omega)
  have h₁ := hpad.listMap (f := fun _ i => pad i)
    (pair (const 0) (pair (const 0) (pair (natAdd snd (const 1)) (const (false, 0)))))
  have h₂ := (rawProduct hv hd).listMap (f := fun _ p => chain p.1 p.2)
    (pair snd_fst (pair snd_snd (const (0, false, 0))))
  have h₃ := (rawProduct (he.comp PolyRaw.zipIdx) (rawProduct (const [false, true]) hc)).listMap
    (f := fun _ p => leaf p.1 p.2.1 p.2.2) (snd.comp rawLeaf)
  have hj : PolyRaw (fun x : Input => jobs (count x) (quota x) x.2.2.1) :=
    h₁.append (h₂.append h₃)
  have hdates := hj.listMap (f := fun _ x => (due x, (0 : ℕ)))
    (pair (snd.comp rawDue) (const 0))
  exact pair hm (pair hm'.singleton (pair hdates (pair (hj.comp rawArcs) (const (0, 0)))))

open FrameLoop (polyIte polyIsEmpty polyPack)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

-- Use the existing pair-bit converter only to read the graph. Its empty output means rejection.
private theorem reduceIndependent :
    ∃ g : List Bool → List Bool, IsPolyTime g ∧ ∀ x,
      indSetDec x = multipurposeFlowShopOutTreeLatenessDec (g x) ∧ OneStageOutput (g x) := by
  obtain ⟨f, hf, hbuild⟩ := rawBuild
  have hc := isPolyTime_cliqueToDensest
  let g (x : List Bool) := if (cliqueToDensest x).isEmpty then [] else
    f (delimit (bitEncode x) ++ cliqueToDensest x)
  refine ⟨g, polyIte (hc.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hc).comp hf), ?_⟩
  intro x
  have hbad : multipurposeFlowShopOutTreeLatenessDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    simp only [g, cliqueToDensest, hx, List.isEmpty_nil, ↓reduceIte, hbad]
    exact ⟨kgDec_of_decodeKG_eq_none hx, .inl rfl⟩
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · let x := encodeKG k n bits
      let y := (n, edgesOfBits n bits, k, k.choose 2)
      have hg : g x = f (bitEncode (x, y)) := by
        simp only [g, x, cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
        have hy : (bitEncode y).isEmpty = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          rw [List.isEmpty_iff_length_eq_zero, PolyRaw.encode_prod, List.length_append,
            length_delimit] at h
          omega
        rw [hy]
        rfl
      have hn : n ≤ x.length := by simp [x, encodeKG]; omega
      have hk : k ≤ x.length := by simp [x, encodeKG]
      have he : build (x, y) = shop (2 * n + 1) (jobs n k (edgesOfBits n bits)) := by
        simp only [build, count, quota, y, min_eq_left hn, min_eq_left hk]
      obtain ⟨hout, hfits⟩ := shop_spec n k (edgesOfBits n bits)
      rw [hg, hbuild, he, hfits, and_iff_right hb, independent_iff hb]
      exact ⟨⟨fits_of_independent, independent_of_fits⟩, hout⟩
    · simp [hb, g, cliqueToDensest, hbad, OneStageOutput]

/-- **SAT reduces to one-stage out-tree flow-shop lateness.** A polynomial-time reduction
preserves the decision on every bit string and outputs either the empty string or a well-formed
one-stage instance as specified by `OneStageOutput`. -/
public theorem exists_satDec_reduction_oneStage :
    ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x,
      Cslib.CookLevin.satDec x = multipurposeFlowShopOutTreeLatenessDec (f x) ∧
        OneStageOutput (f x) := by
  obtain ⟨f, hf, h⟩ := Cslib.Complexity.PolyManyOneRed.trans satDec_polyManyOneRed_cliqueDec
    cliqueDec_polyManyOneRed_indSetDec
  obtain ⟨g, hg, hg'⟩ := reduceIndependent
  exact ⟨g ∘ f, hf.comp hg, fun x => ⟨(h x).trans (hg' (f x)).1, (hg' (f x)).2⟩⟩

/-- **SAT reduces to `FMPM|outtree; p_ij = 1|L_max`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10 and Table 5.3; Brucker, Garey
and Johnson (1977); Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeFlowShopOutTreeLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeFlowShopOutTreeLatenessDec := by
  obtain ⟨f, hf, h⟩ := exists_satDec_reduction_oneStage
  exact ⟨f, hf, fun x => (h x).1⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopOutTreeLateness
