/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegreeDefs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# PARTITION INTO CLIQUES with bounded maximum degree belongs to NP

The binary vertex count `n` can be exponential in the input length. Instead of a label for each
vertex, a certificate lists `n - K` pairs `(v, r)` assigning distinct vertices `v` to adjacent
representatives `r`. No representative is assigned away, and vertices assigned to the same
representative must be pairwise adjacent. The remaining `K` vertices represent the blocks,
including all singletons. Conversely, choose one representative per nonempty block and retain just
`n - K` assignments, splitting off any omitted vertices as singletons.

Each pair is an edge in one orientation, so the list is short. The verifier counts occurrences
of each endpoint in the two columns of the edge list together to check the degree bound. It
normalizes both columns before counting, since distinct bit strings can encode the same number.
The verifier works for any fixed `k`; NP-completeness needs `k ≥ 3`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree

open PartitionIntoCliques (PartitionIntoCliquesInstance Graph PartitionIntoCliquesFeasible)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-- Lists of ordered pairs of natural numbers used for edges and assignments to representatives. -/
public abbrev Pairs := List (ℕ × ℕ)

/-- Two natural numbers are linked by a list of ordered pairs if the list contains their
pair in at least one orientation. -/
public def linked (E : Pairs) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- An assignment list `L` has distinct first entries, and each assignment links its first
entry to its second in `E`. No second entry occurs as a first entry, and distinct first entries
assigned to the same second entry are linked in `E`. -/
public def stars (E L : Pairs) : Prop :=
  (L.map Prod.fst).Nodup ∧ ∀ p ∈ L, linked E p.1 p.2 ∧ ∀ q ∈ L,
    p.2 ≠ q.1 ∧ (p.2 = q.2 → p.1 ≠ q.1 → linked E p.1 q.1)

private theorem endpoints {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i)
    {u v : ℕ} (h : linked i.2.1 u v) : u < i.1 ∧ v < i.1 ∧ u ≠ v := by
  rcases h with h | h
  · obtain ⟨a, b, c, -⟩ := hw.1.2 _ h
    exact ⟨a, b, c⟩
  · obtain ⟨a, b, c, -⟩ := hw.1.2 _ h
    exact ⟨b, a, Ne.symm c⟩

/-- For a well-formed PARTITION INTO CLIQUES instance with `n` vertices and bound `K`, if
`L` satisfies `stars` for the edge list and `K + L.length = n`, then the vertices can be
partitioned into at most `K` cliques. -/
public theorem feasible_of_stars {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) {L : Pairs} (hs : stars i.2.1 L)
    (hlen : i.2.2 + L.length = i.1) : PartitionIntoCliquesFeasible i := by
  classical
  let D := (L.map Prod.fst).toFinset
  let R := Finset.range i.1 \ D
  have hD : D ⊆ Finset.range i.1 := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_range.mpr (endpoints hw (hs.2 p hp).1).1
  have hR : Fintype.card R = i.2.2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hD, Finset.card_range,
      List.toFinset_card_of_nodup hs.1, List.length_map]
    omega
  have assign (v : Fin i.1) : ∃ r : R, v.val = r.val ∨ (v.val, r.val) ∈ L := by
    by_cases h : v.val ∈ D
    · obtain ⟨⟨a, b⟩, hp, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      change a = v.val at ha
      subst a
      have hb : b ∉ D := by
        intro h'
        obtain ⟨q, hq, hqb⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
        exact (hs.2 _ hp).2 q hq |>.1 <| hqb.symm
      exact ⟨⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (endpoints hw
        (hs.2 _ hp).1).2.1, hb⟩⟩, Or.inr hp⟩
    · exact ⟨⟨v.val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr v.isLt, h⟩⟩, Or.inl rfl⟩
  choose r hr using assign
  refine ⟨_, hR.le, fun v => Fintype.equivFin R (r v), ?_⟩
  intro j u hu v hv huv
  have he := (Fintype.equivFin R).injective (Eq.trans hu (Eq.symm hv))
  have h := hr u
  rw [he] at h
  refine ⟨huv, ?_⟩
  rcases h with h | h <;> rcases hr v with g | g
  · exact (huv (Fin.ext (h.trans g.symm))).elim
  · rw [← h] at g
    exact Or.symm (hs.2 _ g).1
  · rw [← g] at h
    exact (hs.2 _ h).1
  · exact ((hs.2 _ h).2 _ g).2 rfl (fun e => huv (Fin.ext e))

/-- For a well-formed PARTITION INTO CLIQUES instance with `n` vertices and bound `K`, a
partition into at most `K` cliques implies the existence of a list `L` satisfying `stars` for the
edge list and `K + L.length = n`. -/
public theorem stars_of_feasible {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) (hf : PartitionIntoCliquesFeasible i) :
    ∃ L : Pairs, i.2.2 + L.length = i.1 ∧ stars i.2.1 L := by
  classical
  obtain ⟨m, hm, c, hc⟩ := hf
  have : Nonempty (Fin i.1) := ⟨⟨0, hw.2.1.trans_le hw.2.2⟩⟩
  let r := Function.invFun c
  have hr (u : Fin i.1) : c (r (c u)) = c u := Function.invFun_eq ⟨u, rfl⟩
  let R := Finset.univ.image r
  have hb : R.card ≤ m := Finset.card_image_le.trans (by simp)
  have hd : i.1 - i.2.2 ≤ (Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq hd
  have sep (u v : Fin i.1) (hv : v ∈ D) : r (c u) ≠ v := by
    intro e
    exact (Finset.mem_sdiff.mp (hD hv)).2 (Finset.mem_image.mpr ⟨c u, Finset.mem_univ _, e⟩)
  have adj (u v : Fin i.1) (h : c v = c u) (hne : u ≠ v) : linked i.2.1 u.val v.val :=
    (hc (c u) (show u ∈ {x | c x = c u} from rfl) (show v ∈ {x | c x = c u} from h) hne).2
  refine ⟨D.toList.map (fun u => (u.val, (r (c u)).val)), ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList, hcard, Nat.add_sub_of_le hw.2.2]
  · rw [List.map_map]
    exact D.nodup_toList.map Fin.val_injective
  · simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    intro u hu
    refine ⟨adj u _ (hr u) (sep u u hu).symm, fun v hv => ⟨?_, ?_⟩⟩
    · exact fun e => sep u v hv (Fin.ext e)
    · intro e hne
      apply adj u v _ (fun he => hne (congrArg Fin.val he))
      rw [← hr v, ← Fin.ext e, hr]

/-! ### Degree as endpoint multiplicity -/

private def both (E : Pairs) := E ++ E.map Prod.swap

private theorem mem_both {E : Pairs} {u v : ℕ} : (u, v) ∈ both E ↔ linked E u v := by
  simp [both, linked]

open Classical in
private theorem degree_count {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) (v : Fin i.1) :
    ((both i.2.1).map Prod.fst).count v.val = (Graph i).degree v := by
  classical
  have hn : (both i.2.1).Nodup := by
    refine List.nodup_append.mpr ⟨hw.1.1, hw.1.1.map Prod.swap_injective, ?_⟩
    intro e he p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rintro rfl
    exact (hw.1.2 q hq).2.2.2 he
  let A := (both i.2.1).filter fun p => p.1 == v.val
  have hA : (A.map Prod.snd).Nodup := by
    refine (hn.filter _).map_on fun p hp q hq e => Prod.ext ?_ e
    exact (beq_iff_eq.mp (List.mem_filter.mp hp).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hq).2).symm
  have he : (A.map Prod.snd).toFinset = ((Graph i).neighborFinset v).image Fin.val := by
    ext u
    simp only [A, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq,
      Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hp, ha⟩, hb⟩
      change a = v.val at ha
      change b = u at hb
      subst a b
      have h := mem_both.mp hp
      obtain ⟨-, hu, hne⟩ := endpoints hw h
      exact ⟨⟨u, hu⟩, ⟨fun e => hne (congrArg Fin.val e), h⟩, rfl⟩
    · rintro ⟨w, hw', rfl⟩
      exact ⟨(v.val, w.val), ⟨mem_both.mpr hw'.2, rfl⟩, rfl⟩
  rw [List.count, List.countP_map, List.countP_eq_length_filter]
  change A.length = _
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup hA, he,
    Finset.card_image_of_injective _ Fin.val_injective, SimpleGraph.card_neighborFinset_eq_degree]

private theorem degree_bound {i : PartitionIntoCliquesInstance}
    (hw : PartitionIntoCliques.WellFormed i) (k : ℕ) :
    (∀ a, (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).count a ≤ k) ↔ WellFormed k i := by
  have he : i.2.1.map Prod.fst ++ i.2.1.map Prod.snd = (both i.2.1).map Prod.fst := by
    rw [both, List.map_append, List.map_map]; rfl
  rw [he]
  constructor
  · exact fun h => ⟨hw, fun v => (degree_count hw v) ▸ h v.val⟩
  · intro h a
    by_cases ha : a ∈ (both i.2.1).map Prod.fst
    · obtain ⟨⟨u, v⟩, hp, rfl⟩ := List.mem_map.mp ha
      let w : Fin i.1 := ⟨u, (endpoints hw (mem_both.mp hp)).1⟩
      exact (degree_count hw w).le.trans (h.2 w)
    · rw [List.count_eq_zero_of_not_mem ha]; exact Nat.zero_le _

/-! ### Canonical codes for multiplicity checks -/

open BanksWinner (canonStep canonFinish closeBit append_closeBit)

private def canonical := frameMap canonStep canonFinish (false, false, none)

private def column (left : Bool) := frameMap (cutStep left (!left)) (fun _ => []) (some false)

private def cap (k : ℕ) (s : List Bool) :=
  FrameCount.countCheck false s (List.replicate (k + 1) true)

private def framesOf {α : Type} [BitstringEncoding α] (xs : List α) :=
  ((xs.map bitEncode).map delimit).flatten

-- At the boundary between fields the scan closes the first code and resets its last-bit state.
private theorem pair_scan {s : List Bool} {p : ℕ × ℕ} (hs : bitDecode s = some p) :
    scan canonStep canonFinish (false, false, none) s = bitEncode p := by
  obtain ⟨u, v⟩ := p
  obtain ⟨a, b, rfl, ha, hb⟩ := decoded_pair_parts hs
  have tail (t : List Bool) (l : Option Bool) :
      scan canonStep canonFinish (true, false, l) t = t ++ closeBit (t.getLast?.or l) := by
    induction t generalizing l with
    | nil => rfl
    | cons x t ih => simp [scan, canonStep, ih, List.getLast?_cons]
  have whole (t : List Bool) (l : Option Bool) :
      scan canonStep canonFinish (false, false, l) (delimit t ++ b) =
        delimit (t ++ closeBit (t.getLast?.or l)) ++ bitEncode (decodeNat b) := by
    induction t generalizing l with
    | nil => simp [scan, canonStep, delimit, tail, append_closeBit]
    | cons x t ih => simp [delimit, scan, canonStep, ih, List.getLast?_cons]
  rw [whole, Option.or_none, append_closeBit, (Option.some.inj ha : decodeNat a = u),
    (Option.some.inj hb : decodeNat b = v)]
  rfl

private theorem canonical_eq {s : List Bool} {E : Pairs} (hs : bitDecode s = some E) :
    canonical s = framesOf E := by
  obtain ⟨ps, rfl, h⟩ := MinimumEquivalentDigraph.list_frames hs
  rw [canonical, frameMap_frames, framesOf]
  clear hs
  induction h with
  | nil => rfl
  | cons hp _ ih => simp [pair_scan hp, ih]

private theorem column_eq (E : Pairs) :
    column true (framesOf E) = framesOf (E.map Prod.fst) ∧
    column false (framesOf E) = framesOf (E.map Prod.snd) := by
  have hp (e : ℕ × ℕ) : bitEncode e = delimit (bitEncode e.1) ++ bitEncode e.2 := rfl
  simp only [column, framesOf, frameMap_frames, Bool.not_true, Bool.not_false, ← firstFrame_eq,
    ← afterFrame_eq]
  simp [Function.comp_def, hp]

private theorem cap_iff {α : Type} [BitstringEncoding α] [DecidableEq α] (k : ℕ) (xs : List α) :
    cap k (framesOf xs) = true ↔ ∀ a, xs.count a ≤ k := by
  have inj : Function.Injective (bitEncode (α := α)) := fun a b h => by
    simpa using congrArg (bitDecode (α := α)) h
  simp only [cap, framesOf, FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_map,
    List.all_eq_true, Function.comp_apply, List.length_replicate,
    List.count_map_of_injective _ _ inj, beq_iff_eq, decide_eq_false_iff_not, not_le,
    Nat.lt_succ_iff]
  constructor
  · intro h a
    by_cases ha : a ∈ xs
    · exact h a ha
    · rw [List.count_eq_zero_of_not_mem ha]; exact Nat.zero_le _
  · exact fun h a _ => h a

private theorem ends_iff {s : List Bool} {E : Pairs} (h : bitDecode s = some E) (k : ℕ) :
    cap k (column true (canonical s) ++ column false (canonical s)) = true ↔
      ∀ a, (E.map Prod.fst ++ E.map Prod.snd).count a ≤ k := by
  rw [canonical_eq h, (column_eq E).1, (column_eq E).2, ← cap_iff]
  simp [framesOf]

/-! ### Raw edge and star tests -/

private def listed (E u v : List Bool) :=
  anyF (fun key p => decide (decodeNat (firstFrame key) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame key) = decodeNat (afterFrame p))) (delimit u ++ v) E

private def joined (E u v : List Bool) := listed E u v || listed E v u

private def validEdge (c p : List Bool) :=
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame p) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p)) &&
    !listed (afterFrame c) (afterFrame p) (firstFrame p)

-- `c` packs the edge list and the first assignment `p`; `q` is the second assignment.
private def compatible (c q : List Bool) :=
  let p := afterFrame c
  !decide (decodeNat (afterFrame p) = decodeNat (firstFrame q)) &&
    (!decide (decodeNat (afterFrame p) = decodeNat (afterFrame q)) ||
      decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
      joined (firstFrame c) (firstFrame p) (firstFrame q))

private def validAssignment (c p : List Bool) :=
  joined (firstFrame c) (firstFrame p) (afterFrame p) &&
    allF compatible (delimit (firstFrame c) ++ p) (afterFrame c)

private theorem listed_iff {s : List Bool} {E : Pairs} (h : bitDecode s = some E)
    (u v : List Bool) : listed s u v = true ↔ (decodeNat u, decodeNat v) ∈ E := by
  rw [listed, anyF_decode h (Q := fun p => decide ((decodeNat u, decodeNat v) = p))]
  · simp
  · rintro p ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hp
    simp only [firstFrame_delimit, afterFrame_delimit, Option.some.inj ha, Option.some.inj hb,
      Prod.mk.injEq, Bool.decide_and]

private theorem joined_iff {s : List Bool} {E : Pairs} (h : bitDecode s = some E)
    (u v : List Bool) : joined s u v = true ↔ linked E (decodeNat u) (decodeNat v) := by
  rw [joined, Bool.or_eq_true, listed_iff h, listed_iff h, linked]

private theorem allPairs_iff {s c : List Bool} {E : Pairs} {P : List Bool → List Bool → Bool}
    {Q : ℕ × ℕ → Prop} (h : bitDecode s = some E)
    (hp : ∀ p a b, decodeNat (firstFrame p) = a → decodeNat (afterFrame p) = b →
      (P c p = true ↔ Q (a, b))) : allF P c s = true ↔ ∀ e ∈ E, Q e := by
  classical
  rw [allF_decode h (Q := fun e => decide (Q e))]
  · simp
  · rintro p ⟨a, b⟩ he
    obtain ⟨ha, hb⟩ := decode_pair_fields he
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hp p a b (Option.some.inj ha) (Option.some.inj hb)

private theorem validEdges_iff {s : List Bool} {E : Pairs} (h : bitDecode s = some E)
    (n : List Bool) : allF validEdge (delimit n ++ s) s = true ↔
      ∀ e ∈ E, e.1 < decodeNat n ∧ e.2 < decodeNat n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E := by
  apply allPairs_iff h
  intro p a b ha hb
  simp only [validEdge, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, firstFrame_delimit,
    afterFrame_delimit, listed_iff h, ha, hb, decide_eq_true_eq, and_assoc, ne_eq]

private theorem assignments_iff {s t : List Bool} {E L : Pairs} (hs : bitDecode s = some E)
    (ht : bitDecode t = some L) :
    (cap 1 (column true (canonical t)) && allF validAssignment (delimit s ++ t) t) = true ↔
      stars E L := by
  rw [Bool.and_eq_true, canonical_eq ht, (column_eq L).1, cap_iff, ← List.nodup_iff_count_le_one,
    stars]
  apply and_congr_right
  intro _
  apply allPairs_iff ht
  intro p a b ha hb
  rw [validAssignment, Bool.and_eq_true, firstFrame_delimit, afterFrame_delimit, joined_iff hs,
    ha, hb]
  apply and_congr_right
  intro _
  apply allPairs_iff ht
  intro q u v hu hv
  simp only [compatible, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    joined_iff hs, ha, hb, hu, hv, ne_eq]
  simp only [imp_iff_not_or, not_not, or_assoc]

/-! ### The verifier and its running time -/

private def check (k : ℕ) (n E K d L : List Bool) :=
  (decide (decodeNat [] < decodeNat K) && decide (decodeNat K + decodeNat d = decodeNat n) &&
    frameCountEq d L) &&
  (cap 1 (canonical E) && allF validEdge (delimit n ++ E) E) &&
  cap k (column true (canonical E) ++ column false (canonical E)) &&
  (cap 1 (column true (canonical L)) && allF validAssignment (delimit E ++ L) L)

private def verify (k : ℕ) (q : List Bool × List Bool) :=
  (bitDecode (α := PartitionIntoCliquesInstance) q.1).isSome &&
    (bitDecode (α := ℕ × Pairs) q.2).isSome &&
    check k (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (afterFrame q.2)

private theorem verify_iff (k : ℕ) {x w : List Bool} {i : PartitionIntoCliquesInstance}
    {d : ℕ} {L : Pairs} (hx : bitDecode x = some i) (hw : bitDecode w = some (d, L)) :
    verify k (x, w) = true ↔ WellFormed k i ∧ i.2.2 + L.length = i.1 ∧ L.length = d ∧
      stars i.2.1 L := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hn, hrest⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hrest
  obtain ⟨hd, hL⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, check]
  rw [Bool.and_eq_true, assignments_iff hE hL, Bool.and_eq_true, ends_iff hE,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    canonical_eq hE, cap_iff, ← List.nodup_iff_count_le_one, validEdges_iff hE,
    frameCountEq_decode hL, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
    (Option.some.inj hn : decodeNat _ = n), (Option.some.inj hK : decodeNat _ = K),
    (Option.some.inj hd : decodeNat _ = d)]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp, he⟩, rfl⟩, hg⟩, hc⟩, hs⟩
    have hf : PartitionIntoCliques.WellFormed (n, E, K) := ⟨hg, hp, by dsimp; omega⟩
    exact ⟨(degree_bound hf k).mp hc, he, rfl, hs⟩
  · rintro ⟨hf, he, rfl, hs⟩
    exact ⟨⟨⟨⟨⟨hf.1.2.1, he⟩, rfl⟩, hf.1.1⟩, (degree_bound hf.1 k).mpr hf⟩, hs⟩

private theorem polyListed {E u v : List Bool → List Bool} (hE : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => listed (E s) (u s) (v s) := by
  unfold listed
  apply polyAnyF _ (polyPack hu hv) hE
  exact combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyJoined {E u v : List Bool → List Bool} (hE : IsPolyTime E)
    (hu : IsPolyTime u) (hv : IsPolyTime v) : IsPolyTime fun s => joined (E s) (u s) (v s) :=
  combine Bool.or (polyListed hE hu hv) (polyListed hE hv hu)

private theorem polyCap (k : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => cap k (f s) :=
  (polyPair hf (polyConst (List.replicate (k + 1) true))).comp
    (FrameCount.isPolyTime_countCheck false)

private theorem polyCheck (k : ℕ) {n E K d L : List Bool → List Bool}
    (hn : IsPolyTime n) (hE : IsPolyTime E) (hK : IsPolyTime K) (hd : IsPolyTime d)
    (hL : IsPolyTime L) : IsPolyTime fun s => check k (n s) (E s) (K s) (d s) (L s) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have edge : IsPolyTime fun s => validEdge (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt (a.comp f) (f.comp f))
      (polyNatLt (a.comp a) (f.comp f))) (polyNotB (polyNatEq (a.comp f) (a.comp a))))
      (polyNotB (polyListed (f.comp a) (a.comp a) (a.comp f)))
  have pair : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (polyNatEq ((f.comp a).comp a) (a.comp f)))
      (combine Bool.or (combine Bool.or (polyNotB (polyNatEq ((f.comp a).comp a) (a.comp a)))
        (polyNatEq ((f.comp a).comp f) (a.comp f)))
        (polyJoined (f.comp f) ((f.comp a).comp f) (a.comp f)))
  have star : IsPolyTime fun s => validAssignment (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyJoined (f.comp f) (a.comp f) (a.comp a))
      (polyAllF pair (polyPack (f.comp f) a) (f.comp a))
  have normalize : IsPolyTime canonical := polyFrameMap _ _ _
  have col (b : Bool) : IsPolyTime (column b) := polyFrameMap _ _ _
  have arithmetic := combine Bool.and (combine Bool.and (polyNatLt (polyConst []) hK)
    (ResourceConstrainedScheduling.polyAddEq hK hd hn)) (polyFrameCountEq hd hL)
  have graph := combine Bool.and (polyCap 1 (hE.comp normalize)) (polyAllF edge (polyPack hn hE) hE)
  have deg := polyCap k (polyAppend ((hE.comp normalize).comp (col true))
    ((hE.comp normalize).comp (col false)))
  have cert := combine Bool.and (polyCap 1 ((hL.comp normalize).comp (col true)))
    (polyAllF star (polyPack hE hL) hL)
  exact combine Bool.and (combine Bool.and (combine Bool.and arithmetic graph) deg) cert

private theorem polyVerify (k : ℕ) : IsPolyTime (verify k) := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unframe
  have w := polyAfterFrame.comp unframe
  have pairs : PolyDecodable Pairs :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_prod pairs polyDecodable_nat)
  have cert := polyDecodable_prod polyDecodable_nat pairs
  have test := polyCheck k (x.comp polyFirstFrame) ((x.comp polyAfterFrame).comp polyFirstFrame)
    ((x.comp polyAfterFrame).comp polyAfterFrame) (w.comp polyFirstFrame) (w.comp polyAfterFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) test) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### Length bound and membership -/

/-- If `x` decodes to a well-formed PARTITION INTO CLIQUES instance with `n` vertices and
bound `K`, and `L` satisfies `stars` for its edge list with `K + L.length = n`, the encoding of
`(L.length, L)` has length at most `16 * (x.length + 1) ^ 2`. -/
public theorem short {x : List Bool} {i : PartitionIntoCliquesInstance} (hx : bitDecode x = some i)
    (hw : PartitionIntoCliques.WellFormed i) {L : Pairs} (hs : stars i.2.1 L)
    (hlen : i.2.2 + L.length = i.1) :
    (bitEncode (L.length, L)).length ≤ 16 * (x.length + 1) ^ 2 := by
  have sub : L ⊆ both i.2.1 := fun p hp => mem_both.mpr (hs.2 p hp).1
  have hl := ((List.Nodup.of_map _ hs.1).subperm sub).length_le
  simp only [both, List.length_append, List.length_map] at hl
  have he : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : i.1.size ≤ x.length := by
    obtain ⟨n, E, K⟩ := i
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    have h := MinimumEquivalentDigraph.size_decodeNat_le p
    rw [(Option.some.inj hp : decodeNat p = n)] at h
    simp only [List.length_append, length_delimit]
    omega
  have hL := MinimumEquivalentDigraph.length_encode_list_le L (3 * x.length + 1) fun p hp => by
    obtain ⟨hu, hv, -⟩ := endpoints hw (hs.2 p hp).1
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := Nat.size_le_size hu.le
    have := Nat.size_le_size hv.le
    omega
  have hd : L.length.size ≤ x.length := (Nat.size_le_size (by omega : L.length ≤ i.1)).trans hn
  change (delimit (encodeNat L.length) ++ bitEncode L).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  have hmul := Nat.mul_le_mul_right (2 * (3 * x.length + 1) + 1)
    (by omega : L.length ≤ 2 * x.length)
  nlinarith

private theorem mem_NP_for_bound (k : ℕ) :
    partitionIntoCliquesMaxDegreeDec k ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify k, polyVerify k, fun x => ?_⟩
  cases hx : bitDecode (α := PartitionIntoCliquesInstance) x with
  | none => simp [partitionIntoCliquesMaxDegreeDec, hx, verify]
  | some i =>
    simp only [partitionIntoCliquesMaxDegreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨L, he, hs⟩ := stars_of_feasible hw.1 hf
      refine ⟨bitEncode (L.length, L), ?_, (verify_iff k hx (bitDecode_bitEncode _)).mpr
        ⟨hw, he, rfl, hs⟩⟩
      simpa using short hx hw.1 hs he
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := ℕ × Pairs) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨d, L⟩ := c
        obtain ⟨hg, he, -, hs⟩ := (verify_iff k hx hw).mp hv
        exact ⟨hg, feasible_of_stars hg.1 hs he⟩

/-- **PARTITION INTO CLIQUES on graphs of maximum degree at most `k` belongs to NP for every fixed
`k : ℕ`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoCliquesMaxDegree_mem_NP (k : ℕ) :
    partitionIntoCliquesMaxDegreeDec k ∈ Cslib.Complexity.NP :=
  mem_NP_for_bound k

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesMaxDegree
