/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSatDefs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# 3SAT reduces to 3-SAT WITH BOUNDED OCCURRENCES

This module proves `sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat`: 3SAT reduces to 3-SAT WITH
BOUNDED OCCURRENCES.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Logic.LegacyPL
open MonotoneThreeSat (MonotoneThreeSatInstance monotoneThreeSatDec MonotoneThreeSatFeasible)

-- 3SAT reduces to MONOTONE 3-SAT, whose formulas have exactly three literals per clause. The
-- literal at position `k` of the clause `j` is an occurrence with the label `3 j + k`, and every
-- occurrence becomes a variable of its own. The clause `j` keeps its signs on the variables
-- `3 j`, `3 j + 1` and `3 j + 2`. The occurrences of one variable of the formula, in the order of
-- their labels, form a cycle, the last one followed by the first; for an occurrence `p` followed
-- by `q` the clause `¬p ∨ q ∨ q` asks that `p` implies `q`. Around a cycle these implications
-- make all occurrences of a variable equal. Every new variable occurs once in its own clause,
-- once in the clause to the occurrence that follows it, and twice in the clause from the
-- occurrence it follows: four times in all.

/-! ### The formula on the occurrences -/

-- The occurrences of a formula, each literal with its label.
private def occs (φ : CNF) : List ((ℕ × Bool) × ℕ) :=
  φ.zipIdx.flatMap fun cj => cj.1.zipIdx.map fun lk => (lk.1, 3 * cj.2 + lk.2)

-- The clauses of the formula, on the labels of their occurrences.
private def relabel (φ : CNF) : CNF :=
  φ.zipIdx.map fun cj => cj.1.zipIdx.map fun lk => (3 * cj.2 + lk.2, lk.1.2)

-- The number of occurrences of the variable `x` with a label in `[lo, hi)`.
private def inside (os : List ((ℕ × Bool) × ℕ)) (x lo hi : ℕ) : ℕ :=
  os.countP fun q => decide (q.1.1 = x) && !decide (q.2 < lo) && decide (q.2 < hi)

-- The occurrence `q` follows `p` on the cycle of their variable: it is the next occurrence of
-- that variable, or the first one when `p` is the last.
private def follows (os : List ((ℕ × Bool) × ℕ)) (p q : (ℕ × Bool) × ℕ) : Bool :=
  decide (q.1.1 = p.1.1) &&
    if inside os p.1.1 (p.2 + 1) os.length = 0 then decide (inside os p.1.1 0 q.2 = 0)
    else decide (p.2 < q.2) && decide (inside os p.1.1 (p.2 + 1) q.2 = 0)

-- The clauses `¬p ∨ q ∨ q` for an occurrence `p` followed by `q`.
private def links (os : List ((ℕ × Bool) × ℕ)) : CNF :=
  os.flatMap fun p => os.flatMap fun q =>
    if follows os p q then [[(p.2, false), (q.2, true), (q.2, true)]] else []

-- A clause that is not a clause of MONOTONE 3-SAT with variables below `n`.
private def badClause (n : ℕ) (c : CNFClause) : Bool :=
  !decide (c.length = 3) || decide (0 < c.countP fun l => !decide (l.1 < n)) ||
    decide (0 < c.countP fun l => l.2) && decide (0 < c.countP fun l => !l.2)

-- Malformed formulas go to a formula with an empty clause, which is malformed.
private def toInstance (i : MonotoneThreeSatInstance) : BoundedOccurrenceThreeSatInstance :=
  if i.2.countP (badClause i.1) = 0 then (3 * i.2.length, relabel i.2 ++ links (occs i.2))
  else (0, [[]])

private theorem countP_badClause (i : MonotoneThreeSatInstance) :
    i.2.countP (badClause i.1) = 0 ↔ MonotoneThreeSat.WellFormed i := by
  have hc (c : CNFClause) : badClause i.1 c = false ↔ c.length = 3 ∧ (∀ l ∈ c, l.1 < i.1) ∧
      ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false)) := by
    simp only [badClause, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not, List.countP_pos_iff, not_exists, not_and,
      Bool.not_eq_true', Bool.not_eq_false]
    constructor
    · rintro ⟨⟨h3, hv⟩, hs⟩
      refine ⟨h3, fun l hl => by simpa using hv l hl, ?_⟩
      rcases hs with hs | hs
      · exact .inr fun l hl => by simpa using hs l hl
      · exact .inl fun l hl => by simpa using hs l hl
    · rintro ⟨h3, hv, hs⟩
      refine ⟨⟨h3, fun l hl => by simpa using hv l hl⟩, ?_⟩
      rcases hs with hs | hs
      · exact .inr fun l hl => by simp [hs l hl]
      · exact .inl fun l hl => by simp [hs l hl]
  rw [List.countP_eq_zero]
  exact ⟨fun h c hc' => (hc c).mp (by simpa using h c hc'),
    fun h c hc' => by simpa using (hc c).mpr (h c hc')⟩

/-! ### Occurrences and labels -/

section Occurrences

variable {φ : CNF}

private theorem mem_occs {q : (ℕ × Bool) × ℕ} :
    q ∈ occs φ ↔ ∃ j c k, φ[j]? = some c ∧ c[k]? = some q.1 ∧ q.2 = 3 * j + k := by
  simp only [occs, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨c, j⟩, hc, ⟨l, k⟩, hl, rfl⟩
    exact ⟨j, c, k, hc, hl, rfl⟩
  · rintro ⟨j, c, k, hc, hl, hq⟩
    exact ⟨(c, j), hc, (q.1, k), hl, Prod.ext rfl hq.symm⟩

private theorem label_spec (hw : ∀ c ∈ φ, c.length = 3) {q : (ℕ × Bool) × ℕ}
    (hq : q ∈ occs φ) : q.2 < 3 * φ.length ∧ ∃ c ∈ φ, q.1 ∈ c ∧
      φ[q.2 / 3]? = some c ∧ c[q.2 % 3]? = some q.1 := by
  obtain ⟨j, c, k, hc, hl, h⟩ := mem_occs.mp hq
  have hj := (List.getElem?_eq_some_iff.mp hc).1
  have hk : k < 3 := hw c (List.mem_of_getElem? hc) ▸ (List.getElem?_eq_some_iff.mp hl).1
  refine ⟨by omega, c, List.mem_of_getElem? hc, List.mem_of_getElem? hl, ?_, ?_⟩
  · rwa [show q.2 / 3 = j by omega]
  · rwa [show q.2 % 3 = k by omega]

private theorem label_inj (hw : ∀ c ∈ φ, c.length = 3) {q r : (ℕ × Bool) × ℕ}
    (hq : q ∈ occs φ) (hr : r ∈ occs φ) (h : q.2 = r.2) : q = r := by
  obtain ⟨-, c, -, -, hc, hl⟩ := label_spec hw hq
  obtain ⟨-, c', -, -, hc', hl'⟩ := label_spec hw hr
  rw [h, hc'] at hc
  rw [h, ← Option.some.inj hc, hl'] at hl
  exact Prod.ext (Option.some.inj hl).symm h

private theorem nodup_occs (hw : ∀ c ∈ φ, c.length = 3) : (occs φ).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun cj _ => ?_, ?_⟩
  · refine List.Nodup.map_on (fun a _ b _ h => ?_) (List.Nodup.of_map Prod.snd ?_)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)
    · rw [List.zipIdx_map_snd]
      exact List.nodup_range'
  · have hp : φ.zipIdx.Pairwise (fun a b => a.2 < b.2) := by
      rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
      exact List.pairwise_lt_range'
    refine hp.imp_of_mem fun {a b} ha _ hab e he he' => ?_
    simp only [List.mem_map] at he he'
    obtain ⟨lk, hlk, rfl⟩ := he
    obtain ⟨lk', -, heq⟩ := he'
    have hlen := hw a.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp ha))
    have hk := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hlk)).1
    simp only [Prod.mk.injEq] at heq
    omega

private theorem length_occs (hw : ∀ c ∈ φ, c.length = 3) : (occs φ).length = 3 * φ.length := by
  rw [occs, List.length_flatMap, List.map_congr_left (g := fun _ => 3) fun cj hcj => by
    rw [List.length_map, List.length_zipIdx,
      hw cj.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hcj))],
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_zipIdx, Nat.mul_comm]

private theorem flatten_relabel : (relabel φ).flatten = (occs φ).map fun q => (q.2, q.1.2) := by
  rw [relabel, ← List.flatMap_def, occs, List.map_flatMap]
  simp only [List.map_map]
  rfl

end Occurrences

/-! ### The cycle of the occurrences of a variable -/

section Cycle

variable {os : List ((ℕ × Bool) × ℕ)}

private theorem inside_eq_zero {x lo hi : ℕ} :
    inside os x lo hi = 0 ↔ ∀ r ∈ os, r.1.1 = x → lo ≤ r.2 → hi ≤ r.2 := by
  simp only [inside, List.countP_eq_zero, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt, not_and]
  exact ⟨fun h r hr hx hlo => h r hr ⟨hx, hlo⟩, fun h r hr hxlo => h r hr hxlo.1 hxlo.2⟩

private theorem follows_iff {p q : (ℕ × Bool) × ℕ} : follows os p q = true ↔ q.1.1 = p.1.1 ∧
    if inside os p.1.1 (p.2 + 1) os.length = 0 then inside os p.1.1 0 q.2 = 0
    else p.2 < q.2 ∧ inside os p.1.1 (p.2 + 1) q.2 = 0 := by
  unfold follows
  split <;> simp

-- With every label below the length of the list, an occurrence without later occurrences of its
-- variable has the largest label of them.
private theorem last_iff (hl : ∀ r ∈ os, r.2 < os.length) {p : (ℕ × Bool) × ℕ} :
    inside os p.1.1 (p.2 + 1) os.length = 0 ↔ ∀ r ∈ os, r.1.1 = p.1.1 → r.2 ≤ p.2 := by
  rw [inside_eq_zero]
  constructor
  · intro h r hr hx
    by_contra hlt
    have := h r hr hx (by omega)
    have := hl r hr
    omega
  · intro h r hr hx hle
    have := h r hr hx
    omega

private theorem follows_exists (hl : ∀ r ∈ os, r.2 < os.length) {p : (ℕ × Bool) × ℕ}
    (hp : p ∈ os) : ∃ q ∈ os, follows os p q = true := by
  classical
  by_cases hlast : inside os p.1.1 (p.2 + 1) os.length = 0
  · -- the first occurrence of the variable
    have hex : ∃ t, ∃ r ∈ os, r.1.1 = p.1.1 ∧ r.2 = t := ⟨p.2, p, hp, rfl, rfl⟩
    obtain ⟨q, hq, hx, ht⟩ := Nat.find_spec hex
    refine ⟨q, hq, follows_iff.mpr ⟨hx, ?_⟩⟩
    simp only [hlast, ↓reduceIte]
    rw [inside_eq_zero]
    intro r hr hrx _
    rw [ht]
    exact Nat.find_min' hex ⟨r, hr, hrx, rfl⟩
  · -- the next occurrence of the variable
    have hex : ∃ t, ∃ r ∈ os, r.1.1 = p.1.1 ∧ p.2 < r.2 ∧ r.2 = t := by
      rw [last_iff hl] at hlast
      push Not at hlast
      obtain ⟨r, hr, hrx, hlt⟩ := hlast
      exact ⟨r.2, r, hr, hrx, hlt, rfl⟩
    obtain ⟨q, hq, hx, hlt, ht⟩ := Nat.find_spec hex
    refine ⟨q, hq, follows_iff.mpr ⟨hx, ?_⟩⟩
    simp only [hlast, ↓reduceIte]
    rw [inside_eq_zero]
    refine ⟨hlt, fun r hr hrx hle => ?_⟩
    rw [ht]
    exact Nat.find_min' hex ⟨r, hr, hrx, by omega, rfl⟩

-- Two occurrences following one occurrence, or followed by one occurrence, have one label.
private theorem follows_label {p q q' : (ℕ × Bool) × ℕ} (hq : q ∈ os) (hq' : q' ∈ os)
    (h : follows os p q = true) (h' : follows os p q' = true) : q.2 = q'.2 := by
  rw [follows_iff] at h h'
  obtain ⟨hx, h⟩ := h
  obtain ⟨hx', h'⟩ := h'
  by_cases hc : inside os p.1.1 (p.2 + 1) os.length = 0 <;> simp only [hc, ↓reduceIte] at h h'
  · have e1 := inside_eq_zero.mp h q' hq' hx' (Nat.zero_le _)
    have e2 := inside_eq_zero.mp h' q hq hx (Nat.zero_le _)
    omega
  · have e1 := inside_eq_zero.mp h.2 q' hq' hx' h'.1
    have e2 := inside_eq_zero.mp h'.2 q hq hx h.1
    omega

private theorem follows_label' (hl : ∀ r ∈ os, r.2 < os.length) {p p' q : (ℕ × Bool) × ℕ}
    (hp : p ∈ os) (hp' : p' ∈ os) (h : follows os p q = true) (h' : follows os p' q = true) :
    p.2 = p'.2 := by
  rw [follows_iff] at h h'
  obtain ⟨hx, h⟩ := h
  obtain ⟨hx', h'⟩ := h'
  have hpp : p'.1.1 = p.1.1 := hx'.symm.trans hx
  by_cases hc : inside os p.1.1 (p.2 + 1) os.length = 0 <;>
    by_cases hc' : inside os p'.1.1 (p'.2 + 1) os.length = 0 <;>
    simp only [hc, hc', ↓reduceIte] at h h'
  · have e1 := (last_iff hl).mp hc p' hp' hpp
    have e2 := (last_iff hl).mp hc' p hp hpp.symm
    omega
  · have e := inside_eq_zero.mp h p' hp' hpp (Nat.zero_le _)
    omega
  · have e := inside_eq_zero.mp h' p hp hpp.symm (Nat.zero_le _)
    omega
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have e := inside_eq_zero.mp h.2 p' hp' hpp hlt
      omega
    · have e := inside_eq_zero.mp h'.2 p hp hpp.symm hlt
      omega

end Cycle

/-! ### Every new variable occurs at most four times -/

private theorem countP_le_one {α : Type} {l : List α} {P : α → Bool} (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, P a = true → P b = true → a = b) : l.countP P ≤ 1 := by
  rw [List.countP_eq_length_filter]
  have hn := hl.filter P
  match hf : l.filter P with
  | [] => simp
  | [_] => simp
  | a :: b :: t =>
    have ha : a ∈ l.filter P := by rw [hf]; simp
    have hb : b ∈ l.filter P := by rw [hf]; simp
    rw [List.mem_filter] at ha hb
    rw [hf, h a ha.1 b hb.1 ha.2 hb.2] at hn
    simp at hn

-- A flat map over a list without repetitions where one element passes the test.
private theorem flatMap_one {α β : Type} {l : List α} {P : α → Bool} {f : α → List β} {a : α}
    (hl : l.Nodup) (ha : a ∈ l) (hPa : P a = true) (hu : ∀ b ∈ l, P b = true → b = a) :
    (l.flatMap fun b => if P b then f b else []) = f a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons]
    by_cases hc : c = a
    · subst hc
      have hrest : (l.flatMap fun b => if P b then f b else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro b hb
        cases hPb : P b
        · rfl
        · have := hu b (List.mem_cons_of_mem _ hb) hPb
          subst this
          exact absurd hb hl.1
      simp [hPa, hrest]
    · have hPc : P c = false := by
        cases hPc : P c
        · rfl
        · exact absurd (hu c (by simp) hPc) hc
      simp only [hPc, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih hl.2 ((List.mem_cons.mp ha).resolve_left (Ne.symm hc))
        fun b hb => hu b (List.mem_cons_of_mem _ hb)

private theorem countP_triples {α : Type} (l : List α) (a b : α → ℕ) (v : ℕ) :
    ((l.flatMap fun p => [(a p, false), (b p, true), (b p, true)]).countP fun e => e.1 == v) =
      l.countP (fun p => a p == v) + 2 * l.countP (fun p => b p == v) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons, List.countP_cons]
    by_cases h1 : a p = v <;> by_cases h2 : b p = v <;> simp [h1, h2] <;> omega

private theorem target_wellFormed {i : MonotoneThreeSatInstance}
    (hw : MonotoneThreeSat.WellFormed i) :
    WellFormed (3 * i.2.length, relabel i.2 ++ links (occs i.2)) := by
  have h3 : ∀ c ∈ i.2, c.length = 3 := fun c hc => (hw c hc).1
  have hl : ∀ r ∈ occs i.2, r.2 < (occs i.2).length := fun r hr => by
    rw [length_occs h3]
    exact (label_spec h3 hr).1
  refine ⟨fun c hc => ?_, fun v _ => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · -- a clause of the formula
      simp only [relabel, List.mem_map] at hc
      obtain ⟨cj, hcj, rfl⟩ := hc
      have hcj' := List.mem_zipIdx_iff_getElem?.mp hcj
      have hlen := h3 cj.1 (List.mem_of_getElem? hcj')
      have hj := (List.getElem?_eq_some_iff.mp hcj').1
      refine ⟨by simp [hlen], fun l hl' => ?_⟩
      simp only [List.mem_map] at hl'
      obtain ⟨lk, hlk, rfl⟩ := hl'
      have hk := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hlk)).1
      dsimp only
      omega
    · -- a clause of a cycle
      simp only [links, List.mem_flatMap] at hc
      obtain ⟨p, hp, q, hq, hc⟩ := hc
      split at hc
      · rw [List.mem_singleton] at hc
        subst hc
        have h1 := (label_spec h3 hp).1
        have h2 := (label_spec h3 hq).1
        refine ⟨rfl, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro l (rfl | rfl | rfl) <;> assumption
      · simp at hc
  · -- the occurrences of `v`
    choose! s hs using fun p (hp : p ∈ occs i.2) => follows_exists hl hp
    have hlinks : links (occs i.2) =
        (occs i.2).map fun p => [(p.2, false), ((s p).2, true), ((s p).2, true)] := by
      rw [links, List.map_eq_flatMap]
      refine List.flatMap_congr fun p hp => ?_
      exact flatMap_one (nodup_occs h3) (hs p hp).1 (hs p hp).2 fun q hq hf =>
        label_inj h3 hq (hs p hp).1 (follows_label hq (hs p hp).1 hf (hs p hp).2)
    have hown : (occs i.2).countP (fun p => p.2 == v) ≤ 1 :=
      countP_le_one (nodup_occs h3) fun a ha b hb h1 h2 =>
        label_inj h3 ha hb (by simp only [beq_iff_eq] at h1 h2; omega)
    have hnext : (occs i.2).countP (fun p => (s p).2 == v) ≤ 1 :=
      countP_le_one (nodup_occs h3) fun a ha b hb h1 h2 => by
        simp only [beq_iff_eq] at h1 h2
        have hab : s a = s b := label_inj h3 (hs a ha).1 (hs b hb).1 (h1.trans h2.symm)
        exact label_inj h3 ha hb
          (follows_label' hl ha hb (hs a ha).2 (hab ▸ (hs b hb).2))
    rw [← List.countP_eq_length_filter, List.flatten_append, List.countP_append, flatten_relabel,
      List.countP_map, hlinks]
    have hmap : ((occs i.2).map fun p => [(p.2, false), ((s p).2, true), ((s p).2, true)]).flatten =
        (occs i.2).flatMap fun p => [(p.2, false), ((s p).2, true), ((s p).2, true)] := rfl
    rw [hmap, countP_triples]
    have hc : (occs i.2).countP ((fun l => l.1 == v) ∘ fun q => (q.2, q.1.2)) =
        (occs i.2).countP (fun p => p.2 == v) := rfl
    rw [hc]
    omega

/-! ### Satisfiable formulas give satisfiable formulas, and back -/

section Feasible

variable {i : MonotoneThreeSatInstance}

-- The literal of the formula behind each literal of a relabelled clause.
private theorem mem_relabel {c : CNFClause} (hc : c ∈ relabel i.2) :
    ∃ j, ∃ d : CNFClause, i.2[j]? = some d ∧
      c = d.zipIdx.map fun lk => (3 * j + lk.2, lk.1.2) := by
  simp only [relabel, List.mem_map] at hc
  obtain ⟨cj, hcj, rfl⟩ := hc
  exact ⟨cj.2, cj.1, List.mem_zipIdx_iff_getElem?.mp hcj, rfl⟩

private theorem feasible_of_sat (hw : MonotoneThreeSat.WellFormed i)
    (h : MonotoneThreeSatFeasible i) :
    BoundedOccurrenceThreeSatFeasible (3 * i.2.length, relabel i.2 ++ links (occs i.2)) := by
  classical
  obtain ⟨a, -, hsat⟩ := h
  have h3 : ∀ c ∈ i.2, c.length = 3 := fun c hc => (hw c hc).1
  -- every new variable takes the value of the variable of its occurrence
  let val : ℕ → Bool := fun t =>
    (((occs i.2).find? fun q => q.2 == t).map fun q => a.getD q.1.1 false).getD false
  have hval : ∀ q ∈ occs i.2, val q.2 = a.getD q.1.1 false := by
    intro q hq
    cases hf : (occs i.2).find? (fun r => r.2 == q.2) with
    | none => exact absurd (List.find?_eq_none.mp hf q hq) (by simp)
    | some r =>
      have hrq := List.find?_some hf
      simp only [beq_iff_eq] at hrq
      rw [label_inj h3 (List.mem_of_find?_eq_some hf) hq hrq] at hf
      simp [val, hf]
  have hb : ∀ t < 3 * i.2.length,
      (List.ofFn fun t : Fin (3 * i.2.length) => val t).getD t false = val t := fun t ht => by
    simp [List.getD_eq_getElem?_getD, ht]
  refine ⟨List.ofFn fun t : Fin (3 * i.2.length) => val t, List.length_ofFn, ?_⟩
  rw [CNF.satisfies_def]
  intro c hc
  rw [CNFClause.satisfies_def]
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, d, hd, rfl⟩ := mem_relabel hc
    obtain ⟨l, hl, hls⟩ := CNFClause.satisfies_def.mp
      ((CNF.satisfies_def.mp hsat) d (List.mem_of_getElem? hd))
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
    have hq : (l, 3 * j + k) ∈ occs i.2 := mem_occs.mpr ⟨j, d, k, hd, hk, rfl⟩
    refine ⟨(3 * j + k, l.2), List.mem_map.mpr ⟨(l, k), List.mem_zipIdx_iff_getElem?.mpr hk, rfl⟩,
      ?_⟩
    rw [hb _ (label_spec h3 hq).1, hval _ hq]
    exact hls
  · simp only [links, List.mem_flatMap] at hc
    obtain ⟨p, hp, q, hq, hc⟩ := hc
    split at hc
    · rw [List.mem_singleton] at hc
      subst hc
      have hx := (follows_iff.mp ‹follows (occs i.2) p q = true›).1
      have e : val p.2 = val q.2 := by rw [hval p hp, hval q hq, hx]
      cases hvq : val q.2
      · exact ⟨(p.2, false), by simp, by rw [hb _ (label_spec h3 hp).1, e, hvq]⟩
      · exact ⟨(q.2, true), by simp, by rw [hb _ (label_spec h3 hq).1, hvq]⟩
    · simp at hc

private theorem sat_of_feasible (hw : MonotoneThreeSat.WellFormed i)
    (h : BoundedOccurrenceThreeSatFeasible (3 * i.2.length, relabel i.2 ++ links (occs i.2))) :
    MonotoneThreeSatFeasible i := by
  classical
  obtain ⟨b, -, hsat⟩ := h
  have h3 : ∀ c ∈ i.2, c.length = 3 := fun c hc => (hw c hc).1
  have hl : ∀ r ∈ occs i.2, r.2 < (occs i.2).length := fun r hr => by
    rw [length_occs h3]
    exact (label_spec h3 hr).1
  rw [CNF.satisfies_def] at hsat
  -- the clause from `p` to the occurrence `q` that follows it
  have step : ∀ p ∈ occs i.2, ∀ q ∈ occs i.2, follows (occs i.2) p q = true →
      b.getD p.2 false = true → b.getD q.2 false = true := by
    intro p hp q hq hf hpv
    have hmem : [(p.2, false), (q.2, true), (q.2, true)] ∈ relabel i.2 ++ links (occs i.2) :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr
        ⟨q, hq, by simp [hf]⟩⟩)
    obtain ⟨l, hl', hls⟩ := CNFClause.satisfies_def.mp (hsat _ hmem)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl
    · exact absurd (hpv.symm.trans hls) (by simp)
    · exact hls
    · exact hls
  -- all occurrences of a variable take one value
  have same : ∀ p ∈ occs i.2, ∀ q ∈ occs i.2, q.1.1 = p.1.1 →
      b.getD q.2 false = b.getD p.2 false := by
    intro p hp q hq hx
    have hex : ∃ t, ∃ r ∈ occs i.2, r.1.1 = p.1.1 ∧ r.2 = t := ⟨p.2, p, hp, rfl, rfl⟩
    obtain ⟨f, hf, hfx, hft⟩ := Nat.find_spec hex
    have hmin : ∀ r ∈ occs i.2, r.1.1 = p.1.1 → f.2 ≤ r.2 := fun r hr hrx =>
      hft ▸ Nat.find_min' hex ⟨r, hr, hrx, rfl⟩
    -- from any occurrence back to the first one
    have back : ∀ d, ∀ r ∈ occs i.2, (occs i.2).length - r.2 = d → r.1.1 = p.1.1 →
        b.getD r.2 false = true → b.getD f.2 false = true := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hr hd hrx hrv
        obtain ⟨s, hs, hfs⟩ := follows_exists hl hr
        have hsv := step r hr s hs hfs hrv
        obtain ⟨hsx, hcase⟩ := follows_iff.mp hfs
        by_cases hlast : inside (occs i.2) r.1.1 (r.2 + 1) (occs i.2).length = 0
        · simp only [hlast, ↓reduceIte] at hcase
          have hle := inside_eq_zero.mp hcase f hf (hfx.trans hrx.symm) (Nat.zero_le _)
          have := hmin s hs (hsx.trans hrx)
          rwa [label_inj h3 hf hs (by omega)]
        · simp only [hlast, ↓reduceIte] at hcase
          have := hl r hr
          exact ih _ (by have := hl s hs; omega) s hs rfl (hsx.trans hrx) hsv
    -- from the first occurrence to every other one
    have forth : ∀ d, ∀ r ∈ occs i.2, r.2 = d → r.1.1 = p.1.1 →
        b.getD f.2 false = true → b.getD r.2 false = true := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro r hr hd hrx hfv
        by_cases hrf : r.2 = f.2
        · rwa [label_inj h3 hr hf hrf]
        have hfr : f.2 < r.2 := lt_of_le_of_ne (hmin r hr hrx) (Ne.symm hrf)
        -- the occurrence before `r`
        let P : ℕ → Prop := fun t => ∃ u ∈ occs i.2, u.1.1 = p.1.1 ∧ u.2 = t
        have hP : P (Nat.findGreatest P (r.2 - 1)) :=
          Nat.findGreatest_spec (m := f.2) (by omega) ⟨f, hf, hfx, rfl⟩
        obtain ⟨u, hu, hux, hut⟩ := hP
        have hule : u.2 ≤ r.2 - 1 := hut ▸ Nat.findGreatest_le (r.2 - 1)
        have hfu : follows (occs i.2) u r = true := by
          refine follows_iff.mpr ⟨hrx.trans hux.symm, ?_⟩
          have hnl : ¬inside (occs i.2) u.1.1 (u.2 + 1) (occs i.2).length = 0 := by
            rw [last_iff hl]
            intro hall
            have := hall r hr (hrx.trans hux.symm)
            omega
          simp only [hnl, ↓reduceIte]
          refine ⟨by omega, inside_eq_zero.mpr fun w hw' hwx hlo => ?_⟩
          by_contra hlt
          exact Nat.findGreatest_is_greatest (P := P) (n := r.2 - 1) (k := w.2) (by omega)
            (by omega)
            ⟨w, hw', hwx.trans hux, rfl⟩
        exact step u hu r hr hfu (ih u.2 (by omega) u hu rfl hux hfv)
    cases hpv : b.getD p.2 false
    · cases hqv : b.getD q.2 false
      · rfl
      · have := forth _ p hp rfl rfl (back _ q hq rfl hx hqv)
        rw [hpv] at this
        exact absurd this (by simp)
    · exact forth _ q hq rfl hx (back _ p hp rfl rfl hpv)
  -- the value of a variable is the value of any of its occurrences
  let val : ℕ → Bool := fun x =>
    (((occs i.2).find? fun q => q.1.1 == x).map fun q => b.getD q.2 false).getD false
  have hval : ∀ q ∈ occs i.2, val q.1.1 = b.getD q.2 false := by
    intro q hq
    cases hf : (occs i.2).find? (fun r => r.1.1 == q.1.1) with
    | none => exact absurd (List.find?_eq_none.mp hf q hq) (by simp)
    | some r =>
      have hrq := List.find?_some hf
      simp only [beq_iff_eq] at hrq
      have hr := List.mem_of_find?_eq_some hf
      simp only [val, hf, Option.map_some, Option.getD_some]
      exact same q hq r hr hrq
  have ha : ∀ x < i.1, (List.ofFn fun x : Fin i.1 => val x).getD x false = val x := fun x hx => by
    simp [List.getD_eq_getElem?_getD, hx]
  refine ⟨List.ofFn fun x : Fin i.1 => val x, List.length_ofFn, ?_⟩
  rw [CNF.satisfies_def]
  intro d hd
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hd
  have hmem : (d.zipIdx.map fun lk => (3 * j + lk.2, lk.1.2)) ∈ relabel i.2 ++ links (occs i.2) :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(d, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩)
  obtain ⟨e, he, hes⟩ := CNFClause.satisfies_def.mp (hsat _ hmem)
  obtain ⟨⟨l, k⟩, hlk, rfl⟩ := List.mem_map.mp he
  have hk := List.mem_zipIdx_iff_getElem?.mp hlk
  have hq : (l, 3 * j + k) ∈ occs i.2 := mem_occs.mpr ⟨j, d, k, hj, hk, rfl⟩
  have hlm : l ∈ d := List.mem_of_getElem? hk
  rw [CNFClause.satisfies_def]
  refine ⟨l, hlm, ?_⟩
  rw [ha _ ((hw d hd).2.1 l hlm), hval _ hq]
  exact hes

end Feasible

/-! ### The reduction is polynomial-time -/

private theorem polyRaw_countP {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    {xs : γ → List α} {t : γ → α → Bool} (hxs : PolyRaw xs)
    (ht : PolyRaw fun q : γ × α => t q.1 q.2) : PolyRaw fun c => (xs c).countP (t c) := by
  refine ((PolyRaw.listFlatMap (f := fun c a => if t c a then [0] else ([] : List ℕ)) hxs
    (PolyRaw.ite ht (PolyRaw.const [0]) PolyRaw.nil)).comp PolyRaw.length).congr fun c => ?_
  generalize xs c = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.countP_cons]
    cases t c a <;> simp [Nat.add_comm]

private theorem polyRaw_inside {γ : Type} [BitstringEncoding γ]
    {os : γ → List ((ℕ × Bool) × ℕ)} {x lo hi : γ → ℕ} (hos : PolyRaw os) (hx : PolyRaw x)
    (hlo : PolyRaw lo) (hhi : PolyRaw hi) :
    PolyRaw fun c => inside (os c) (x c) (lo c) (hi c) := by
  have hv : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => q.2.1.1 :=
    PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hl : PolyRaw fun q : γ × ((ℕ × Bool) × ℕ) => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have e1 := (PolyRaw.pair hv (PolyRaw.fst.comp hx)).comp PolyRaw.natEq
  have e2 := (PolyRaw.pair hl (PolyRaw.fst.comp hlo)).comp PolyRaw.natLt
  have e3 := (PolyRaw.pair hl (PolyRaw.fst.comp hhi)).comp PolyRaw.natLt
  exact (polyRaw_countP (t := fun c q => decide (q.1.1 = x c) && !decide (q.2 < lo c) &&
    decide (q.2 < hi c)) hos (PolyRaw.boolOp (· && ·)
      (PolyRaw.boolOp (fun a b => a && !b) e1 e2) e3)).congr fun c => rfl

private theorem polyRaw_follows {γ : Type} [BitstringEncoding γ]
    {os : γ → List ((ℕ × Bool) × ℕ)} {p q : γ → (ℕ × Bool) × ℕ} (hos : PolyRaw os)
    (hp : PolyRaw p) (hq : PolyRaw q) : PolyRaw fun c => follows (os c) (p c) (q c) := by
  have hpx : PolyRaw fun c => (p c).1.1 := hp.comp (PolyRaw.fst.comp PolyRaw.fst)
  have hpl : PolyRaw fun c => (p c).2 := hp.comp PolyRaw.snd
  have hql : PolyRaw fun c => (q c).2 := hq.comp PolyRaw.snd
  have hnext := PolyRaw.natAdd hpl (PolyRaw.const 1)
  have hlen : PolyRaw fun c => (os c).length := hos.comp PolyRaw.length
  have zero {f : γ → ℕ} (hf : PolyRaw f) : PolyRaw fun c => decide (f c = 0) :=
    (PolyRaw.pair hf (PolyRaw.const 0)).comp PolyRaw.natEq
  have hvar := (PolyRaw.pair (hq.comp (PolyRaw.fst.comp PolyRaw.fst)) hpx).comp PolyRaw.natEq
  have hlast := zero (polyRaw_inside hos hpx hnext hlen)
  have hfirst := zero (polyRaw_inside hos hpx (PolyRaw.const 0) hql)
  have hbetween := PolyRaw.boolOp (· && ·) ((PolyRaw.pair hpl hql).comp PolyRaw.natLt)
    (zero (polyRaw_inside hos hpx hnext hql))
  exact (PolyRaw.boolOp (· && ·) hvar (PolyRaw.ite hlast hfirst hbetween)).congr fun c => by
    simp only [follows, decide_eq_true_eq]

private theorem polyRaw_toInstance : PolyRaw toInstance := by
  -- the occurrences and the relabelled clauses
  have hocc : PolyRaw fun φ : CNF => occs φ :=
    PolyRaw.listFlatMapIdx (h := fun φ : CNF => φ)
      (f := fun _ cj => cj.1.zipIdx.map fun lk => (lk.1, 3 * cj.2 + lk.2)) PolyRaw.id
      (PolyRaw.listMapIdx (h := fun p : CNF × (CNFClause × ℕ) => p.2.1)
        (f := fun p lk => (lk.1, 3 * p.2.2 + lk.2)) (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
          (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
            (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))) (PolyRaw.snd.comp PolyRaw.snd))))
  have hrel : PolyRaw fun φ : CNF => relabel φ :=
    PolyRaw.listMapIdx (h := fun φ : CNF => φ)
      (f := fun _ cj => cj.1.zipIdx.map fun lk => (3 * cj.2 + lk.2, lk.1.2)) PolyRaw.id
      (PolyRaw.listMapIdx (h := fun p : CNF × (CNFClause × ℕ) => p.2.1)
        (f := fun p lk => (3 * p.2.2 + lk.2, lk.1.2)) (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.pair (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 3)
            (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))) (PolyRaw.snd.comp PolyRaw.snd))
          (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.snd))))
  -- the clauses of the cycles
  have hlinks : PolyRaw fun os : List ((ℕ × Bool) × ℕ) => links os := by
    have hf := polyRaw_follows (γ := (List ((ℕ × Bool) × ℕ) × ((ℕ × Bool) × ℕ)) ×
        ((ℕ × Bool) × ℕ)) (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd)
      PolyRaw.snd
    have hcl : PolyRaw fun r : (List ((ℕ × Bool) × ℕ) × ((ℕ × Bool) × ℕ)) × ((ℕ × Bool) × ℕ) =>
        [(r.1.2.2, false), (r.2.2, true), (r.2.2, true)] :=
      PolyRaw.cons (PolyRaw.pair (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd))
        (PolyRaw.const false)) (PolyRaw.cons (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
          (PolyRaw.const true)) (PolyRaw.singleton (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
            (PolyRaw.const true))))
    exact PolyRaw.listFlatMap (h := fun os => os)
      (f := fun os p => os.flatMap fun q =>
        if follows os p q then [[(p.2, false), (q.2, true), (q.2, true)]] else [])
      PolyRaw.id (PolyRaw.listFlatMap (h := fun r : List ((ℕ × Bool) × ℕ) × ((ℕ × Bool) × ℕ) =>
          r.1)
        (f := fun r q => if follows r.1 r.2 q then [[(r.2.2, false), (q.2, true), (q.2, true)]]
          else []) PolyRaw.fst (PolyRaw.ite hf (PolyRaw.singleton hcl) PolyRaw.nil))
  -- the test of the clauses
  have hbad : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause => badClause q.1.1 q.2 := by
    have hc : PolyRaw fun q : MonotoneThreeSatInstance × CNFClause => q.2 := PolyRaw.snd
    have hvar : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) =>
        !decide (r.2.1 < r.1.1.1) :=
      PolyRaw.boolOp (fun a _ => !a) ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
        ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
        (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
    have hsgn : PolyRaw fun r : (MonotoneThreeSatInstance × CNFClause) × (ℕ × Bool) => r.2.2 :=
      PolyRaw.snd.comp PolyRaw.snd
    have pos {f : MonotoneThreeSatInstance × CNFClause → ℕ} (hf : PolyRaw f) :
        PolyRaw fun q => decide (0 < f q) := (PolyRaw.pair (PolyRaw.const 0) hf).comp PolyRaw.natLt
    have c1 := pos (polyRaw_countP (t := fun q (l : ℕ × Bool) => !decide (l.1 < q.1.1)) hc hvar)
    have c2 := pos (polyRaw_countP (t := fun _ (l : ℕ × Bool) => l.2) hc hsgn)
    have c3 := pos (polyRaw_countP (t := fun _ (l : ℕ × Bool) => !l.2) hc
      (PolyRaw.boolOp (fun a _ => !a) hsgn hsgn))
    have h3 := (PolyRaw.pair (hc.comp PolyRaw.length) (PolyRaw.const 3)).comp PolyRaw.natEq
    exact (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (fun a b => !a || b) h3 c1)
      (PolyRaw.boolOp (· && ·) c2 c3)).congr fun q => rfl
  have hgood := (PolyRaw.pair (polyRaw_countP (xs := fun i : MonotoneThreeSatInstance => i.2)
    (t := fun i c => badClause i.1 c) PolyRaw.snd hbad) (PolyRaw.const 0)).comp PolyRaw.natEq
  have hφ : PolyRaw fun i : MonotoneThreeSatInstance => i.2 := PolyRaw.snd
  exact (PolyRaw.ite hgood (PolyRaw.pair (PolyRaw.natMul (PolyRaw.const 3) (hφ.comp PolyRaw.length))
    (PolyRaw.append (hφ.comp hrel) (hφ.comp (hocc.comp hlinks))))
    (PolyRaw.const (0, [[]]))).congr fun i => by simp only [toInstance, decide_eq_true_eq]

/-! ### The reduction -/

private theorem toInstance_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (WellFormed (toInstance i) ∧ BoundedOccurrenceThreeSatFeasible (toInstance i)) := by
  by_cases hg : i.2.countP (badClause i.1) = 0
  · have hw := (countP_badClause i).mp hg
    rw [show toInstance i = (3 * i.2.length, relabel i.2 ++ links (occs i.2)) by
      simp [toInstance, hg]]
    exact ⟨fun h => ⟨target_wellFormed hw, feasible_of_sat hw h.2⟩,
      fun h => ⟨hw, sat_of_feasible hw h.2⟩⟩
  · rw [show toInstance i = (0, [[]]) by simp [toInstance, hg]]
    exact ⟨fun h => absurd ((countP_badClause i).mpr h.1) hg,
      fun h => absurd (h.1.1 [] (by simp)).1 (by simp)⟩

/-- **3SAT reduces to 3-SAT WITH BOUNDED OCCURRENCES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability: A Guide to the Theory of NP-Completeness* (1979), 3-SAT with bounded occurrences;
C. A. Tovey, "A simplified NP-complete satisfiability problem" (1984). -/
public theorem sat3Dec_polyManyOneRed_boundedOccurrenceThreeSat :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec boundedOccurrenceThreeSatDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.sat3Dec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim (0, [[]]) toInstance),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        polyRaw_toInstance (0, [[]])).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none =>
    simp [monotoneThreeSatDec, boundedOccurrenceThreeSatDec, hx, bitDecode_bitEncode, WellFormed]
  | some i =>
    simp only [monotoneThreeSatDec, boundedOccurrenceThreeSatDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toInstance_correct i)

end MetaMathlibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat
