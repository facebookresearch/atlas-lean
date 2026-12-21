/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-machine unit open shop with chains and a bound on the number of late jobs

Replace each start time by its rank among the occupied slots. This preserves strict comparisons
and cannot delay any operation. The certificate lists the two new times of each job and the indices
of the late jobs. It also supplies an increasing list of indices for scanning the two tables
(start times and precedence arcs). The verifier checks that this list covers both tables.
On an input of `b` bits, each input list has length at most `b`, so indices from `0` through `b`
suffice. With this choice the certificate takes at most `50 (b + 1)²` bits (`short_witness`).

In each table distinct rows must differ in both columns: this checks machine capacities for the
start times, and excludes repeated arcs, branching and merging for the chains. Strict increase of
start times along the arcs rules out cycles without a separate reachability computation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Table := List (ℕ × ℕ)

private def row (t : Table) (j : ℕ) := t.getD j (0, 0)

private def Separate (t : Table) : Prop :=
  ∀ i < t.length, ∀ j < t.length, i ≠ j →
    (row t i).1 ≠ (row t j).1 ∧ (row t i).2 ≠ (row t j).2

private def Before (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∧ p.1 < q.2 ∧ p.2 < q.1 ∧ p.2 < q.2

private def Valid (d : List ℕ) (e : Table) (k : ℕ) (t : Table) (l : List ℕ) : Prop :=
  t.length = d.length ∧ l.length ≤ k ∧ Separate e ∧ Separate t ∧
    (∀ a ∈ e, a.1 < t.length ∧ a.2 < t.length ∧ Before (row t a.1) (row t a.2)) ∧
    ∀ j < d.length, (row t j).1 ≠ (row t j).2 ∧
      ((row t j).1 < d.getD j 0 ∧ (row t j).2 < d.getD j 0 ∨ j ∈ l)

private theorem row_get {t : Table} {j : ℕ} (h : j < t.length) : row t j = t[j] := by
  simp [row, List.getD_eq_getElem?_getD, h]

private theorem separate_iff (e : Table) : Separate e ↔ e.Nodup ∧
    (∀ a ∈ e, ∀ b ∈ e, a.1 = b.1 → a = b) ∧ (∀ a ∈ e, ∀ b ∈ e, a.2 = b.2 → a = b) := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro h
    have h' : ∀ i (hi : i < e.length) j (hj : j < e.length),
        e[i].1 = e[j].1 ∨ e[i].2 = e[j].2 → i = j := by
      intro i hi j hj he
      by_contra hn
      have hs := h i hi j hj hn
      rw [row_get hi, row_get hj] at hs
      exact he.elim hs.1 hs.2
    refine ⟨fun {i j} he => Fin.ext (h' i i.isLt j j.isLt (.inl (congrArg Prod.fst he))), ?_, ?_⟩
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain rfl := h' i hi j hj (.inl he)
      rfl
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
      obtain rfl := h' i hi j hj (.inr he)
      rfl
  · rintro ⟨hn, hf, hs⟩ i hi j hj hij
    rw [row_get hi, row_get hj]
    have hne : e[i] ≠ e[j] := fun he => hij (congrArg Fin.val
      (@hn ⟨i, hi⟩ ⟨j, hj⟩ he))
    exact ⟨fun he => hne (hf _ (List.getElem_mem hi) _ (List.getElem_mem hj) he),
      fun he => hne (hs _ (List.getElem_mem hi) _ (List.getElem_mem hj) he)⟩

private theorem valid_sound {d l : List ℕ} {e t : Table} {k : ℕ} (h : Valid d e k t l) :
    WellFormed (d, e, k) ∧ O2UnitChainsLateJobsFeasible (d, e, k) := by
  obtain ⟨ht, hl, he, hs, ha, hj⟩ := h
  obtain ⟨hn, hf, hg⟩ := (separate_iff e).mp he
  let σ : Fin 2 → Fin d.length → ℕ := fun m j =>
    if m = 0 then (row t j).1 else (row t j).2
  refine ⟨⟨hn, fun a hmem => ht ▸ (show a.1 < t.length ∧ a.2 < t.length from
    ⟨(ha a hmem).1, (ha a hmem).2.1⟩), hf, hg, ?_⟩, σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · have inc : ∀ {a b}, Relation.TransGen (fun i j => (i, j) ∈ e) a b →
        (row t a).1 < (row t b).1 := by
      intro a b hab
      induction hab with
      | single h => exact (ha _ h).2.2.1
      | tail _ h ih => exact ih.trans (ha _ h).2.2.1
    exact fun _ hc => lt_irrefl _ (inc hc)
  · intro m i j hij
    apply Fin.ext
    by_contra hne
    obtain ⟨h₀, h₁⟩ := hs i (ht.symm ▸ i.isLt) j (ht.symm ▸ j.isLt) hne
    by_cases hm : m = 0 <;> simp [σ, hm, h₀, h₁] at hij
  · intro j a b hab
    have hne := (hj j j.isLt).1
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hne hab).elim
    · exact (hne hab.symm).elim
    · rfl
  · intro i j hij a b
    obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := (ha (i, j) hij).2.2
    unfold σ
    split <;> split <;> assumption
  · change (Finset.univ.filter fun j : Fin d.length =>
      d.get j < max (σ 0 j) (σ 1 j) + 1).card ≤ k
    refine le_trans (Finset.card_le_card_of_injOn (t := l.toFinset) Fin.val ?_
      Fin.val_injective.injOn) (l.toFinset_card_le.trans hl)
    intro j hm
    have hlate := (Finset.mem_filter.mp hm).2
    change d[j.val] < max (row t j).1 (row t j).2 + 1 at hlate
    rw [Finset.mem_coe, List.mem_toFinset]
    rcases (hj j j.isLt).2 with htime | hmem
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
        Option.getD_some] at htime
      omega
    · exact hmem

/-! ### Eliminating idle slots -/

private theorem compress {n : ℕ} {e : Table} {σ : Fin 2 → Fin n → ℕ}
    (h : IsUnitOpenShopSchedule 2 n e σ) :
    ∃ τ, IsUnitOpenShopSchedule 2 n e τ ∧ ∀ m j, τ m j ≤ σ m j ∧ τ m j < 2 * n := by
  let s := Finset.univ.image (fun p : Fin 2 × Fin n => σ p.1 p.2)
  let rank := fun x => (s.filter fun y => y < x).card
  have mem (m j) : σ m j ∈ s := Finset.mem_image.mpr ⟨(m, j), Finset.mem_univ _, rfl⟩
  have strict {x y} (hx : x ∈ s) (hxy : x < y) : rank x < rank y := by
    apply Finset.card_lt_card
    exact ⟨Finset.monotone_filter_right _ (fun _ _ hlt => hlt.trans hxy), fun hsub =>
      lt_irrefl x (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, hxy⟩))).2⟩
  have inj : Set.InjOn rank s := by
    intro x hx y hy he
    exact le_antisymm (le_of_not_gt fun hlt => (strict hy hlt).ne he.symm)
      (le_of_not_gt fun hlt => (strict hx hlt).ne he)
  refine ⟨fun m j => rank (σ m j), ⟨fun m i j he => h.1 m (inj (mem m i) (mem m j) he),
    fun j a b he => h.2.1 j (inj (mem a j) (mem b j) he),
    fun i j hij a b => strict (mem a i) (h.2.2 i j hij a b)⟩, fun m j => ⟨?_, ?_⟩⟩
  · rw [← Finset.card_range (σ m j)]
    exact Finset.card_le_card fun _ hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  · have hc : s.card ≤ 2 * n := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := fun p : Fin 2 × Fin n =>
        σ p.1 p.2))
    exact lt_of_lt_of_le (Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub =>
      lt_irrefl _ (Finset.mem_filter.mp (hsub (mem m j))).2⟩) hc

private theorem valid_complete {d : List ℕ} {e : Table} {k : ℕ} (hw : WellFormed (d, e, k))
    (hf : O2UnitChainsLateJobsFeasible (d, e, k)) :
    ∃ t l, Valid d e k t l ∧ (∀ p ∈ t, p.1 < 2 * d.length ∧ p.2 < 2 * d.length) ∧
      l.length ≤ d.length ∧ ∀ j ∈ l, j < d.length := by
  obtain ⟨σ, hs, hk⟩ := hf
  obtain ⟨τ, ht, hb⟩ := compress hs
  let t := List.ofFn fun j : Fin d.length => (τ 0 j, τ 1 j)
  let late := Finset.univ.filter fun j : Fin d.length => d.get j < max (σ 0 j) (σ 1 j) + 1
  let l := late.toList.map Fin.val
  have hlen : t.length = d.length := List.length_ofFn
  have get (j : ℕ) (hj : j < d.length) : row t j = (τ 0 ⟨j, hj⟩, τ 1 ⟨j, hj⟩) := by
    rw [row_get (hlen.symm ▸ hj)]
    simp [t]
  have hl : l.length = late.card := by simp [l]
  refine ⟨t, l, ⟨hlen, hl.trans_le hk, (separate_iff e).mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩,
    ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [get i (hlen ▸ hi), get j (hlen ▸ hj)]
    exact ⟨fun he => hij (congrArg Fin.val (ht.1 0 he)),
      fun he => hij (congrArg Fin.val (ht.1 1 he))⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := hw.2.1 _ hij
    have hprec := ht.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < t.length ∧ j < t.length ∧ Before (row t i) (row t j)
    rw [hlen, get i hi, get j hj]
    exact ⟨hi, hj, hprec 0 0, hprec 0 1, hprec 1 0, hprec 1 1⟩
  · intro j hj
    rw [get j hj]
    let u : Fin d.length := ⟨j, hj⟩
    refine ⟨fun he => (by decide : (0 : Fin 2) ≠ 1) (ht.2.1 u he), ?_⟩
    by_cases hm : u ∈ late
    · exact Or.inr (List.mem_map.mpr ⟨u, Finset.mem_toList.mpr hm, rfl⟩)
    · have hon : max (σ 0 u) (σ 1 u) + 1 ≤ d.get u :=
        le_of_not_gt fun hlt => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact Or.inl ⟨lt_of_le_of_lt (hb 0 u).1 ((le_max_left _ _).trans_lt hon),
        lt_of_le_of_lt (hb 1 u).1 ((le_max_right _ _).trans_lt hon)⟩
  · intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨(hb 0 j).2, (hb 1 j).2⟩
  · rw [hl]
    simpa using Finset.card_le_univ late
  · intro j hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hj
    exact u.isLt

/-! ### Checking the index list -/

private abbrev Word := List Bool

-- The verifier prepends 0 to the supplied tail `I`, and compares consecutive entries,
-- including the last entry against the proposed length `N`.
private def indices (I : Word) := delimit [] ++ I

private def enumOk (N I : Word) : Bool :=
  frameCountEq N (indices I) &&
    all2 (fun _ a b => decide (decodeNat a < decodeNat b)) [] (indices I) (I ++ delimit N)

private theorem enumOk_iff {I : Word} {is : List ℕ} (hi : bitDecode I = some is) (N : Word) :
    enumOk N I = true ↔ 0 :: is = List.range (decodeNat N) := by
  have h₀ : bitDecode (indices I) = some (0 :: is) := by
    rw [indices, decode_list_delimit, hi]
    rfl
  have h₁ : bitDecode (I ++ delimit N) = some (is ++ [decodeNat N]) := by
    rw [decode_list_nat] at hi ⊢
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hcat : I ++ delimit N = ((bs ++ [N]).map delimit).flatten := by
      simp [blocks_decode_sound hb]
    rw [hcat, undelimitBlocks_flatten_delimit]
    simp
  have hchain : enumOk N I = true ↔ (0 :: is).length = decodeNat N ∧
      (0 :: is ++ [decodeNat N]).Pairwise (· < ·) := by
    rw [enumOk, frameCountEq_decode h₀, all2_decode h₀ h₁ (Q := fun a b => decide (a < b))
      (fun a b x y ha hb => by rw [(Option.some.inj ha : decodeNat a = x),
        (Option.some.inj hb : decodeNat b = y)]), ← List.isChain_iff_pairwise,
        List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp
  rw [hchain]
  constructor
  · rintro ⟨hlen, hp⟩
    obtain ⟨hs, _, hb⟩ := List.pairwise_append.mp hp
    have hsub : 0 :: is ⊆ List.range (decodeNat N) := fun _ hm =>
      List.mem_range.mpr (hb _ hm _ (List.mem_singleton.mpr rfl))
    exact List.Perm.eq_of_pairwise' hs List.pairwise_lt_range
      ((List.subperm_of_subset (hs.imp ne_of_lt) hsub).perm_of_length_le (by simp [hlen]))
  · intro he
    rw [he, ← List.range_succ, List.length_range]
    exact ⟨rfl, List.pairwise_lt_range⟩

/-! ### Checks over raw frames -/

-- `J` enumerates at least all the positions in `X`. Use the actual number of frames of `X`
-- as the cutoff, not the (possibly much larger) values of any of its entries.
private def onRows (P : Word → Word → Bool) (c X J : Word) : Bool :=
  allF (fun s j => !frameLt j (firstFrame s) || P (afterFrame s) j) (delimit X ++ c) J

private theorem onRows_iff {α : Type} [BitstringEncoding α] {X J : Word} {xs : List α} {n : ℕ}
    (hx : bitDecode X = some xs) (hj : bitDecode J = some (List.range n)) (hn : xs.length ≤ n)
    {P : Word → Word → Bool} {c : Word} (Q : ℕ → Prop)
    (hp : ∀ j, decodeNat j < xs.length → (P c j = true ↔ Q (decodeNat j))) :
    onRows P c X J = true ↔ ∀ i < xs.length, Q i := by
  classical
  unfold onRows
  rw [allF_decode hj (Q := fun i => decide (i < xs.length → Q i))]
  · simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h i hi => h i (hi.trans_le hn) hi, fun h i _ => h i⟩
  · intro j i hi
    rw [← (Option.some.inj hi : decodeNat j = i), firstFrame_delimit, afterFrame_delimit,
      frameLt_decode hx]
    by_cases hb : decodeNat j < xs.length
    · rw [Bool.eq_iff_iff]
      simp [hb, hp j hb]
    · simp [hb]

private theorem pair_fields {x : Word} {p : ℕ × ℕ} (hx : bitDecode x = some p) :
    decodeNat (firstFrame x) = p.1 ∧ decodeNat (afterFrame x) = p.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨ha, hb⟩ := decode_pair_fields hx
  exact ⟨Option.some.inj ha, Option.some.inj hb⟩

private theorem readRow {X j : Word} {t : Table} (ht : bitDecode X = some t)
    (hj : decodeNat j < t.length) :
    decodeNat (firstFrame (frameAt j X)) = (row t (decodeNat j)).1 ∧
    decodeNat (afterFrame (frameAt j X)) = (row t (decodeNat j)).2 := by
  rw [row_get hj]
  exact pair_fields (frameAt_decode ht hj)

private def apart (s j : Word) : Bool :=
  let i := afterFrame s
  let p := frameAt i (firstFrame s)
  let q := frameAt j (firstFrame s)
  decide (decodeNat i = decodeNat j) ||
    (!decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) &&
      !decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)))

private def separateRaw (X J : Word) : Bool :=
  onRows (fun s i => onRows apart (delimit (firstFrame s) ++ i) (firstFrame s) (afterFrame s))
    (delimit X ++ J) X J

private theorem separateRaw_iff {X J : Word} {t : Table} {n : ℕ} (ht : bitDecode X = some t)
    (hj : bitDecode J = some (List.range n)) (hn : t.length ≤ n) :
    separateRaw X J = true ↔ Separate t := by
  unfold separateRaw Separate
  apply onRows_iff ht hj hn
  intro i hi
  rw [firstFrame_delimit, afterFrame_delimit]
  apply onRows_iff ht hj hn
  intro j hji
  obtain ⟨hi₁, hi₂⟩ := readRow ht hi
  obtain ⟨hj₁, hj₂⟩ := readRow ht hji
  simp only [apart, firstFrame_delimit, afterFrame_delimit, hi₁, hi₂, hj₁, hj₂,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  by_cases he : decodeNat i = decodeNat j <;> simp [he]

private def arcOk (T a : Word) : Bool :=
  let p := frameAt (firstFrame a) T
  let q := frameAt (afterFrame a) T
  frameLt (firstFrame a) T && (frameLt (afterFrame a) T &&
    (decide (decodeNat (firstFrame p) < decodeNat (firstFrame q)) &&
      (decide (decodeNat (firstFrame p) < decodeNat (afterFrame q)) &&
        (decide (decodeNat (afterFrame p) < decodeNat (firstFrame q)) &&
          decide (decodeNat (afterFrame p) < decodeNat (afterFrame q))))))

private theorem arcs_iff {T E : Word} {t e : Table} (ht : bitDecode T = some t)
    (he : bitDecode E = some e) : allF arcOk T E = true ↔
      ∀ a ∈ e, a.1 < t.length ∧ a.2 < t.length ∧ Before (row t a.1) (row t a.2) := by
  classical
  rw [allF_decode he (Q := fun a => decide (a.1 < t.length ∧ a.2 < t.length ∧
    Before (row t a.1) (row t a.2)))]
  · simp
  · intro b a ha
    obtain ⟨hf, hg⟩ := pair_fields ha
    rw [Bool.eq_iff_iff, decide_eq_true_iff, ← hf, ← hg]
    simp only [arcOk, frameLt_decode ht, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun hi => and_congr_right fun hj => ?_
    obtain ⟨hi₁, hi₂⟩ := readRow ht hi
    obtain ⟨hj₁, hj₂⟩ := readRow ht hj
    rw [hi₁, hi₂, hj₁, hj₂, Before]

private def jobOk (s j : Word) : Bool :=
  let p := frameAt j (firstFrame s)
  let d := frameAt j (firstFrame (afterFrame s))
  !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    ((decide (decodeNat (firstFrame p) < decodeNat d) &&
      decide (decodeNat (afterFrame p) < decodeNat d)) ||
      anyF (fun a b => decide (decodeNat a = decodeNat b)) j (afterFrame (afterFrame s)))

private theorem jobs_iff {T D L J : Word} {t : Table} {d l : List ℕ} {n : ℕ}
    (ht : bitDecode T = some t) (hd : bitDecode D = some d) (hl : bitDecode L = some l)
    (hj : bitDecode J = some (List.range n)) (hn : d.length ≤ n) (hlen : t.length = d.length) :
    onRows jobOk (delimit T ++ (delimit D ++ L)) D J = true ↔
      ∀ j < d.length, (row t j).1 ≠ (row t j).2 ∧
        ((row t j).1 < d.getD j 0 ∧ (row t j).2 < d.getD j 0 ∨ j ∈ l) := by
  apply onRows_iff hd hj hn
  intro j h
  obtain ⟨hf, hg⟩ := readRow ht (j := j) (by omega)
  have hdate : decodeNat (frameAt j D) = d[decodeNat j] := Option.some.inj (frameAt_decode hd h)
  simp only [jobOk, firstFrame_delimit, afterFrame_delimit, hf, hg, hdate]
  rw [anyF_decode hl (Q := fun b => decide (decodeNat j = b))
    (fun b a ha => by rw [(Option.some.inj ha : decodeNat b = a)])]
  simp [List.getD_eq_getElem?_getD, h]

-- `N`, the tail of the enumeration, the start-time table, and the exceptions to the due dates.
private abbrev Certificate := ℕ × List ℕ × Table × List ℕ

private def checkFields (D E K N I T L : Word) : Bool :=
  let J := indices I
  enumOk N I && (!frameLt N D && (!frameLt N E &&
    (all2 (fun _ _ _ => true) [] T D && (!frameLt K L &&
      (separateRaw E J && (separateRaw T J && (allF arcOk T E &&
        onRows jobOk (delimit T ++ (delimit D ++ L)) D J)))))))

private def checkRaw (x w : Word) : Bool :=
  checkFields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (afterFrame (afterFrame (afterFrame w)))

private def verify (q : Word × Word) : Bool :=
  (bitDecode (α := F3UnitChainsLateJobsInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem verify_iff {x w : Word} {d is l : List ℕ} {e t : Table} {k n : ℕ}
    (hx : bitDecode x = some (d, e, k)) (hw : bitDecode w = some (n, is, t, l)) :
    verify (x, w) = true ↔ 0 :: is = List.range n ∧ d.length ≤ n ∧ e.length ≤ n ∧
      Valid d e k t l := by
  obtain ⟨hd, he₀⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields he₀
  obtain ⟨hn, hi₀⟩ := decode_pair_fields hw
  obtain ⟨hi, ht₀⟩ := decode_pair_fields hi₀
  obtain ⟨ht, hl⟩ := decode_pair_fields ht₀
  have hlen : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame (afterFrame w)))
      (firstFrame x) = true ↔ t.length = d.length := by
    rw [all2_decode ht hd (Q := fun _ _ => true) (fun _ _ _ _ _ _ => rfl)]
    simp
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, checkFields,
    Bool.and_eq_true, enumOk_iff hi, frameLt_decode hd, frameLt_decode he, frameLt_decode hl,
    (Option.some.inj hn : decodeNat (firstFrame w) = n),
    (Option.some.inj hk : decodeNat (afterFrame (afterFrame x)) = k), Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, hlen, Valid]
  refine and_congr_right fun hI => and_congr_right fun hD => and_congr_right fun hE =>
    and_congr_right fun hT => ?_
  have hj : bitDecode (indices (firstFrame (afterFrame w))) = some (List.range n) := by
    rw [← hI, indices, decode_list_delimit, hi]
    rfl
  rw [separateRaw_iff he hj hE, separateRaw_iff ht hj (hT.trans_le hD), arcs_iff ht he,
    jobs_iff ht hd hl hj hD hT]

/-! ### Polynomial time on the raw bit strings -/

private theorem polyOnRows {P : Word → Word → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c X J : Word → Word} (hc : IsPolyTime c) (hx : IsPolyTime X) (hj : IsPolyTime J) :
    IsPolyTime fun s => onRows P (c s) (X s) (J s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have h := (polyPack (hF.comp hA) hA).comp hp
  apply polyAllF _ (polyPack hx hc) hj
  refine combine Bool.or (polyNotB (polyFrameLt hA (hF.comp hF))) ?_
  simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using h

private theorem polySeparate {X J : Word → Word} (hx : IsPolyTime X) (hj : IsPolyTime J) :
    IsPolyTime fun s => separateRaw (X s) (J s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := polyFrameAt (hF.comp hA) (hF.comp hF)
  have hq := polyFrameAt hA (hF.comp hF)
  have ha : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hA) hA) (combine Bool.and
      (polyNotB (polyNatEq (hp.comp hF) (hq.comp hF)))
      (polyNotB (polyNatEq (hp.comp hA) (hq.comp hA))))
  exact polyOnRows (P := fun s i => onRows apart (delimit (firstFrame s) ++ i)
      (firstFrame s) (afterFrame s))
    (polyOnRows ha (polyPack (hF.comp hF) hA) (hF.comp hF) (hF.comp hA)) (polyPack hx hj) hx hj

private theorem polyArc : IsPolyTime fun s => arcOk (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := polyFrameAt (hA.comp hF) hF
  have hq := polyFrameAt (hA.comp hA) hF
  exact combine Bool.and (polyFrameLt (hA.comp hF) hF) (combine Bool.and
    (polyFrameLt (hA.comp hA) hF) (combine Bool.and (polyNatLt (hp.comp hF) (hq.comp hF))
      (combine Bool.and (polyNatLt (hp.comp hF) (hq.comp hA))
        (combine Bool.and (polyNatLt (hp.comp hA) (hq.comp hF))
          (polyNatLt (hp.comp hA) (hq.comp hA))))))

private theorem polyJob : IsPolyTime fun s => jobOk (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hp := polyFrameAt hA (hF.comp hF)
  have hd := polyFrameAt hA ((hF.comp hA).comp hF)
  exact combine Bool.and (polyNotB (polyNatEq (hp.comp hF) (hp.comp hA))) (combine Bool.or
    (combine Bool.and (polyNatLt (hp.comp hF) hd) (polyNatLt (hp.comp hA) hd))
    (polyAnyF (P := fun a b => decide (decodeNat a = decodeNat b)) (polyNatEq hF hA) hA
      ((hF.comp hA).comp hA)))

private theorem polyFields {D E K N I T L : Word → Word} (hd : IsPolyTime D)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hn : IsPolyTime N) (hi : IsPolyTime I)
    (ht : IsPolyTime T) (hl : IsPolyTime L) :
    IsPolyTime fun s => checkFields (D s) (E s) (K s) (N s) (I s) (T s) (L s) := by
  have hj := polyPack (polyConst []) hi
  have ha := polyAfterFrame
  have henum : IsPolyTime fun s => enumOk (N s) (I s) :=
    combine Bool.and (polyFrameCountEq hn hj)
      (polyAll2 (P := fun _ a b => decide (decodeNat a < decodeNat b))
        (polyNatLt (ha.comp polyFirstFrame) (ha.comp ha)) (polyConst []) hj
        (polyAppend hi (hn.comp polyDelimit)))
  have htrue : IsPolyTime (fun _ : Word => true) := polyHead (polyConst [true])
  have hlen := polyAll2 (P := fun _ _ _ => true) htrue (polyConst []) ht hd
  exact combine Bool.and henum (combine Bool.and (polyNotB (polyFrameLt hn hd))
    (combine Bool.and (polyNotB (polyFrameLt hn he)) (combine Bool.and hlen
      (combine Bool.and (polyNotB (polyFrameLt hk hl)) (combine Bool.and (polySeparate he hj)
        (combine Bool.and (polySeparate ht hj) (combine Bool.and (polyAllF polyArc ht he)
          (polyOnRows polyJob (polyPack ht (polyPack hd hl)) hd hj))))))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have f := polyFirstFrame
  have a := polyAfterFrame
  have x := f.comp hu
  have w := a.comp hu
  have p := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have l := polyDecodable_list polyDecodable_nat
  have hx : PolyDecodable F3UnitChainsLateJobsInstance :=
    polyDecodable_prod l (polyDecodable_prod p polyDecodable_nat)
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod l (polyDecodable_prod p l))
  have hraw := polyFields (x.comp f) ((x.comp a).comp f) ((x.comp a).comp a) (w.comp f)
    ((w.comp a).comp f) (((w.comp a).comp a).comp f) (((w.comp a).comp a).comp a)
  refine polyFromRaw (combine Bool.and (combine Bool.and (hx _ x) (hw _ w)) hraw) ?_
  rintro ⟨u, v⟩
  have huv : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [huv, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, checkRaw]

/-! ### Certificate length and NP membership -/

private theorem table_length (m : ℕ) (t : Table)
    (hb : ∀ p ∈ t, p.1 < 2 * m ∧ p.2 < 2 * m) :
    (bitEncode t).length ≤ t.length * (12 * m + 3) := by
  induction t with
  | nil =>
    rw [List.length_nil, Nat.zero_mul]
    rfl
  | cons p t ih =>
    have hp := hb p List.mem_cons_self
    have h₁ : p.1.size ≤ 2 * m := Nat.size_le.mpr (hp.1.trans Nat.lt_two_pow_self)
    have h₂ : p.2.size ≤ 2 * m := Nat.size_le.mpr (hp.2.trans Nat.lt_two_pow_self)
    have ht := ih fun q hq => hb q (List.mem_cons_of_mem _ hq)
    change (delimit (bitEncode p) ++ bitEncode t).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.succ_mul t.length]
    omega

private theorem short_witness {x : Word} {d : List ℕ} {e : Table} {k : ℕ}
    (hx : bitDecode x = some (d, e, k)) (hw : WellFormed (d, e, k))
    (hf : O2UnitChainsLateJobsFeasible (d, e, k)) :
    ∃ w : Word, w.length ≤ 50 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨t, l, hv, hb, hl, hj⟩ := valid_complete hw hf
  have hd := decoded_fst_list_length_le hx
  have he := decoded_middle_list_length_le hx
  let is := (List.range x.length).map Nat.succ
  let c : Certificate := (x.length + 1, is, t, l)
  refine ⟨bitEncode c, ?_, (verify_iff hx (bitDecode_bitEncode c)).mpr
    ⟨List.range_succ_eq_map.symm, hd.trans (Nat.le_succ _), he.trans (Nat.le_succ _), hv⟩⟩
  have hI := bounded_nat_list_encode_length_le is (x.length + 1) (by simp [is]) (by
    intro j h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact Nat.succ_lt_succ (List.mem_range.mp ha))
  have hL := bounded_nat_list_encode_length_le l x.length (hl.trans hd)
    (fun j hm => (hj j hm).trans_le hd)
  have hT := (table_length d.length t hb).trans
    (Nat.mul_le_mul (hv.1.trans_le hd) (show 12 * d.length + 3 ≤ 12 * x.length + 3 by omega))
  have hN : (x.length + 1).size ≤ x.length + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode (x.length + 1)) ++ (delimit (bitEncode is) ++
    (delimit (bitEncode t) ++ bitEncode l))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **OPEN SHOP `O2|p_ij=1;chains|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem o2UnitChainsLateJobs_mem_NP :
    o2UnitChainsLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 50 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x with
  | none => simp [o2UnitChainsLateJobsDec, hx, verify]
  | some i =>
    obtain ⟨d, e, k⟩ := i
    simp only [o2UnitChainsLateJobsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hlen, hv⟩ := short_witness hx hw hf
      exact ⟨w, by simpa using hlen, hv⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact valid_sound ((verify_iff hx hw).mp hv).2.2.2

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs
