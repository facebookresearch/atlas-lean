/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
import CSLibExt.Complexity.NPComplete.KAnonymityMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Data.Fintype.BigOperators

/-!
# MINIMUM ERROR CORRECTION belongs to NP

Each certificate cell gives the input symbol, both haplotype bits for its column and the
choice of haplotype for its row. Finite-state scans project this table onto the input and
check the row choices. Counting equal projected rows checks that both haplotypes are shared.
A final scan emits one bit per mismatch; the binary slack in the certificate makes the
budget check an equality. No scan iterates up to a binary bound, even with no rows.

Source:
R. Cilibrasi, L. van Iersel, S. Kelk and J. Tromp, "The complexity of the single individual
SNP haplotyping problem", Algorithmica 49 (2007), 13-36, doi:10.1007/s00453-007-0029-z,
arXiv:q-bio/0508012, Section II.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.FrameCount Cslib.Complexity.FramedCNF
open Computability (encodeNat decodeNat)
open MetaMathlibExt.Complexity.NPComplete.KAnonymity

private abbrev Bits := List Bool
private abbrev Table := List (List Bits)

/-! ### Reading five bits of each certificate cell -/

-- The register retains the last five bits, padding shorter payloads on the left with zeros.
-- In order: side, first haplotype, second haplotype, hole flag, observed allele.
private abbrev Cell := Bool × Bool × Bool × Bool × Bool

private def shift (q : Cell) (b : Bool) : Cell := (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, b)

private def cell (e : Bits) : Cell := e.foldl shift default

private def value (q : Cell) : ℕ := if q.2.2.2.1 then 2 else if q.2.2.2.2 then 1 else 0

private def hap (q : Cell) : Bits := [q.2.1, q.2.2.1]

private def mark (q : Cell) : Bits :=
  if value q ≠ 2 ∧ decide (value q = 1) ≠ (if q.1 then q.2.2.1 else q.2.1) then [true] else []

private def project (f : Cell → Bits) : Bits → Bits :=
  map2 (fun q b => (shift q b, [])) f default

private theorem project_eq (f : Cell → Bits) (T : Table) :
    project f (enc2 T) = enc2 (T.map (·.map (f ∘ cell))) := by
  have run (e : Bits) (q : Cell) :
      scan (fun q b => (shift q b, [])) f q e = f (e.foldl shift q) := by
    induction e generalizing q with
    | nil => rfl
    | cons b e ih => exact ih (shift q b)
  rw [project, map2_enc2, show scan (fun q b => (shift q b, [])) f default = f ∘ cell from
    funext fun e => run e default]

private def sameFrames (x : Bits) : Bool := countCheck true x (frameMarks x)

private theorem sameFrames_iff (xs : List Bits) :
    sameFrames (xs.map delimit).flatten = true ↔ ∀ x ∈ xs, ∀ y ∈ xs, x = y := by
  rw [sameFrames, frameMarks_frames, countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_replicate]
  exact all_count_iff

private def equalBits (x y : Bits) := sameFrames (delimit x ++ delimit y)

private theorem equalBits_iff (x y : Bits) : equalBits x y = true ↔ x = y := by
  rw [equalBits, show delimit x ++ delimit y = ([x, y].map delimit).flatten by simp,
    sameFrames_iff]
  constructor
  · exact fun h => h x (by simp) y (by simp)
  · rintro rfl
    simp

private def values (T : Table) := T.map (·.map (value ∘ cell))

private theorem matches_iff (T R : Table) :
    equalBits (project (encodeNat ∘ value) (enc2 T)) (canonRows (enc2 R)) = true ↔
      values T = R.map (·.map decodeNat) := by
  have hh : Function.Injective (encodeNat : ℕ → Bits) := fun _ _ h => by
    simpa using congrArg decodeNat h
  have inj := List.map_injective_iff.mpr (List.map_injective_iff.mpr hh)
  have inj₂ : Function.Injective enc2 := fun _ _ => enc2_inj
  rw [equalBits_iff, project_eq, canonRows, map2_enc2, inj₂.eq_iff, ← inj.eq_iff,
    show scan natStep natFinish none = normalizeNat from funext scan_nat]
  simp only [values, List.map_map, Function.comp_def, show normalizeNat = encodeNat ∘ decodeNat
    from funext normalizeNat_eq_encode_decode]

private theorem shared_iff (T : Table) :
    sameFrames (project hap (enc2 T)) = true ↔
      ∀ r ∈ T, ∀ s ∈ T, r.map (hap ∘ cell) = s.map (hap ∘ cell) := by
  rw [project_eq, enc2_eq, sameFrames_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ⟨flatten_delimit_inj, fun h => by rw [h]⟩

/-! ### Consistent choices within each row -/

-- On a sequence of framed single bits, emit a bit whenever the side changes.
private def sideStep (q : Bool × Option Bool) (b : Bool) : (Bool × Option Bool) × Bits :=
  if q.1 then ((false, some b), if q.2.getD b = b then [] else [true]) else ((b, q.2), [])

private def sideFlags (s : Option Bool) := scan sideStep (fun _ => []) (false, s)

private theorem sideFlags_iff (xs : List Bits) (s : Option Bool) :
    sideFlags s ((xs.map fun e => delimit [(cell e).1]).flatten) = [] ↔
      ∃ b, s.getD b = b ∧ ∀ e ∈ xs, (cell e).1 = b := by
  induction xs generalizing s with
  | nil => cases s <;> simp [sideFlags, scan]
  | cons x xs ih =>
    change ((if s.getD (cell x).1 = (cell x).1 then [] else [true]) ++
      sideFlags (some (cell x).1) ((xs.map fun e => delimit [(cell e).1]).flatten)) = [] ↔ _
    rw [List.append_eq_nil_iff, ih]
    cases h : (cell x).1 <;> simp [h]

private def consistent (A : Bits) : Bool :=
  equalBits (unframeBits (frameMap sideStep (fun _ => []) (false, none)
    (project (fun q => [q.1]) A))) []

private theorem consistent_iff (T : Table) :
    consistent (enc2 T) = true ↔ ∀ r ∈ T, ∃ b, ∀ e ∈ r, (cell e).1 = b := by
  rw [consistent, equalBits_iff, project_eq, enc2_eq, frameMap_frames]
  simp only [List.map_map, Function.comp_def]
  have strip (l : List Bits) : unframeBits (l.map delimit).flatten = l.flatten :=
    unframeBits_frames l
  rw [show (T.map fun x => delimit (scan sideStep (fun _ => []) (false, none)
      (x.map fun e => delimit [(cell e).1]).flatten)).flatten =
      ((T.map fun x => sideFlags none (x.map fun e => delimit [(cell e).1]).flatten).map
        delimit).flatten by simp only [sideFlags, List.map_map, Function.comp_def], strip]
  simp [List.flatten_eq_nil_iff, sideFlags_iff]

private def marksOf (T : Table) := (T.map (·.map (mark ∘ cell))).flatten.flatten

private theorem marksOf_eq (T : Table) :
    unframeBits (unframeBits (project mark (enc2 T))) = marksOf T := by
  rw [project_eq, enc2_eq, unframeBits_frames]
  have join (xs : Table) : (xs.map fun x => (x.map delimit).flatten).flatten =
      (xs.flatten.map delimit).flatten := by
    simp only [List.map_flatten, List.flatten_flatten, List.map_map, Function.comp_def]
  rw [join, unframeBits_frames]
  rfl

/-! ### Verifier on raw bit strings -/

private def verify (x w : Bits) : Bool :=
  let y := field false true x
  let R := field true false y
  let A := field true false w
  (undelimit x).isSome && (undelimit y).isSome && tableOK R && tableOK A &&
    equalBits (project (encodeNat ∘ value) A) (canonRows R) &&
    sameFrames (project hap A) && consistent A &&
    (!(undelimit A).isSome || KAnonymity.guard (field true false x) []
      (field true false (rowLengths A))) &&
    KAnonymity.guard (field false true y) (field false true w)
      (unframeBits (unframeBits (project mark A)))

private def raw (p : Bits) (R : Table) (k : Bits) := delimit p ++ (delimit (enc2 R) ++ k)

private def Good (i : MinimumErrorCorrectionInstance) (T : Table) (sl : Bits) : Prop :=
  values T = i.2.1 ∧ (∀ r ∈ T, ∀ s ∈ T, r.map (hap ∘ cell) = s.map (hap ∘ cell)) ∧
  (∀ r ∈ T, ∃ b, ∀ e ∈ r, (cell e).1 = b) ∧ (T = [] ∨ (T.headD []).length = i.1) ∧
  (marksOf T).length + decodeNat sl = i.2.2

private theorem verify_iff (p k w : Bits) (R T : Table) (hw : field true false w = enc2 T) :
    verify (raw p R k) w = true ↔
      Good (decodeNat p, R.map (·.map decodeNat), decodeNat k) T (field false true w) := by
  simp only [verify, raw, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, undelimit_delimit, Option.isSome_some, hw, tableOK_enc2, Bool.true_and,
    Bool.and_eq_true, matches_iff, shared_iff, consistent_iff, first_iff, marksOf_eq,
    guard_iff, Good, and_assoc]

private theorem parsed {x w : Bits} (h : verify x w = true) :
    (∃ p R k, x = raw p R k) ∧ ∃ T, field true false w = enc2 T := by
  simp only [verify, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hr⟩, ha⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨?_, exists_of_tableOK ha⟩
  obtain ⟨⟨p, y⟩, hp⟩ := Option.isSome_iff_exists.mp hx
  obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hy hr
  obtain ⟨⟨r, k⟩, hk⟩ := Option.isSome_iff_exists.mp hy
  obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hk
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hr
  obtain ⟨R, rfl⟩ := exists_of_tableOK hr
  exact ⟨p, R, k, rfl⟩

private theorem polySame : IsPolyTime sameFrames :=
  polyCount true isPolyTime_id (polyScan marksStep (fun _ => []) false)

private theorem polyEqual {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun z => equalBits (f z) (g z)) :=
  (polyAppend (hf.comp polyDelimit) (hg.comp polyDelimit)).comp polySame

private theorem polyProject (f : Cell → Bits) : IsPolyTime (project f) :=
  polyMap2 _ _ _

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime (fun z => verify (x z) (w z)) := by
  have hy := hx.comp (polyField false true)
  have hr := hy.comp (polyField true false)
  have ha := hw.comp (polyField true false)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have nil := isPolyTime_const (α := Bits) ([] : Bits)
  have h₁ := IsPolyTime.combine Bool.and (hx.comp polyUndelimitIsSome) (hy.comp polyUndelimitIsSome)
  have h₂ := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and h₁ (hr.comp polyTableOK))
    (ha.comp polyTableOK)
  have h₃ := IsPolyTime.combine Bool.and h₂ (polyEqual (ha.comp (polyProject (encodeNat ∘ value)))
    (hr.comp (polyMap2 natStep natFinish none)))
  have h₄ := IsPolyTime.combine Bool.and h₃ ((ha.comp (polyProject hap)).comp polySame)
  have sides := ha.comp (polyProject (fun q => [q.1]))
  have h₅ := IsPolyTime.combine Bool.and h₄ (polyEqual
    ((sides.comp (polyFrameMap sideStep (fun _ => []) (false, none))).comp hu) nil)
  have h₆ := IsPolyTime.combine Bool.and h₅ (IsPolyTime.combine Bool.or
    ((ha.comp polyUndelimitIsSome).comp polyNot) (polyGuard (hx.comp (polyField true false)) nil
      ((ha.comp (polyFrameMap marksStep (fun _ => []) false)).comp (polyField true false))))
  exact IsPolyTime.combine Bool.and h₆ (polyGuard (hy.comp (polyField false true))
    (hw.comp (polyField false true)) (((ha.comp (polyProject mark)).comp hu).comp hu))

private theorem polyVerify : IsPolyTime (fun q : Bits × Bits => verify q.1 q.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := polyRaw ((polyField true false).comp hu) ((polyField false true).comp hu)
  apply polyEncoded (h.comp isPolyTime_singleton)
  rintro ⟨x, w⟩
  change [verify (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (field _ _ (delimit (bitEncode x) ++ bitEncode w)))] = [verify x w]
  simp [field_delimit, unframeBits_encode]

/-! ### Reading the witnesses from an accepted table -/

private def tabulate {n m : ℕ} (E : Fin n → Fin m → Bits) : Table :=
  List.ofFn fun r => List.ofFn (E r)

private theorem cost_eq (i : MinimumErrorCorrectionInstance)
  (E : Fin i.2.1.length → Fin i.1 → Bits)
  (a b : Fin i.1 → Bool) (s : Fin i.2.1.length → Bool)
    (hv : ∀ r j, value (cell (E r j)) = (i.2.1.get r).getD j 2)
    (hh : ∀ r j, hap (cell (E r j)) = [a j, b j])
    (hs : ∀ r j, (cell (E r j)).1 = s r) :
    (marksOf (tabulate E)).length =
      ∑ r, mismatches (i.2.1.get r) (if s r then b else a) := by
  simp only [marksOf, tabulate, List.length_flatten, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, mismatches, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j _
  have he := hh r j
  simp only [hap, List.cons.injEq, and_true] at he
  simp only [mark, hv, hs, he.1, he.2, ite_apply]
  split_ifs <;> rfl

private theorem read_values (i : MinimumErrorCorrectionInstance)
    (E : Fin i.2.1.length → Fin i.1 → Bits) (h : values (tabulate E) = i.2.1)
    (r : Fin i.2.1.length) (j : Fin i.1) :
    value (cell (E r j)) = (i.2.1.get r).getD j 2 := by
  have hr := congrArg (fun xs => (xs.getD r []).getD j 2) h
  simpa [values, tabulate, List.getD_eq_getElem?_getD, List.get_eq_getElem,
    r.isLt, j.isLt] using hr

private theorem sound {i : MinimumErrorCorrectionInstance} {T : Table} {sl : Bits}
    (h : Good i T sl) : WellFormed i ∧ MinimumErrorCorrectionFeasible i := by
  obtain ⟨hv, hh, hs, hw, hk⟩ := h
  have hn : T.length = i.2.1.length := by simpa [values] using congrArg List.length hv
  have hm (r) (hr : r ∈ T) : r.length = i.1 := by
    have ht : T.headD [] ∈ T := by
      cases T with
      | nil => exact (List.not_mem_nil hr).elim
      | cons => simp
    have hl := congrArg List.length (hh r hr _ ht)
    rw [List.length_map, List.length_map] at hl
    exact hl.trans (hw.resolve_left (List.ne_nil_of_mem hr))
  constructor
  · intro r hr
    rw [← hv] at hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    refine ⟨by simpa using hm t ht, ?_⟩
    intro x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply, value]
    split_ifs <;> decide
  let E (r : Fin i.2.1.length) (j : Fin i.1) := (T.getD r []).getD j []
  have ht : T = tabulate E := eq_ofFn_getD T hn hm
  rw [ht] at hv hh hs hk
  have mem (r) : List.ofFn (E r) ∈ tabulate E := List.mem_ofFn.mpr ⟨r, rfl⟩
  choose s hside using fun r => hs _ (mem r)
  have hshare : ∃ a b : Fin i.1 → Bool, ∀ r j, hap (cell (E r j)) = [a j, b j] := by
    by_cases hpos : 0 < i.2.1.length
    · let t : Fin i.2.1.length := ⟨0, hpos⟩
      refine ⟨fun j => (cell (E t j)).2.1, fun j => (cell (E t j)).2.2.1, ?_⟩
      intro r j
      have he := hh _ (mem r) _ (mem t)
      rw [List.map_ofFn, List.map_ofFn] at he
      exact congrFun (List.ofFn_inj.mp he) j
    · exact ⟨fun _ => false, fun _ => false, fun r => (hpos (Nat.zero_lt_of_lt r.isLt)).elim⟩
  obtain ⟨a, b, hab⟩ := hshare
  refine ⟨a, b, s, ?_⟩
  rw [← cost_eq i E a b s (read_values i E hv) hab
    (fun r j => hside r _ (List.mem_ofFn.mpr ⟨j, rfl⟩))]
  exact Nat.le.intro hk

/-! ### Building a linearly bounded certificate -/

private theorem makeTable (i : MinimumErrorCorrectionInstance) (hw : WellFormed i)
    (hf : MinimumErrorCorrectionFeasible i) :
    ∃ (E : Fin i.2.1.length → Fin i.1 → Bits) (d : ℕ),
      (∀ r j, (E r j).length = 5) ∧ d ≤ i.2.2 ∧ Good i (tabulate E) (encodeNat d) := by
  obtain ⟨a, b, s, hc⟩ := hf
  let x (r : Fin i.2.1.length) (j : Fin i.1) := (i.2.1.get r).getD j 2
  let E (r : Fin i.2.1.length) (j : Fin i.1) :=
    [s r, a j, b j, decide (x r j = 2), decide (x r j = 1)]
  have hv (r j) : value (cell (E r j)) = (i.2.1.get r).getD j 2 := by
    obtain ⟨hl, he⟩ := hw _ (List.get_mem _ r)
    have hj : j.val < (i.2.1.get r).length := hl.symm ▸ j.isLt
    have hx : x r j ≤ 2 := by
      unfold x
      rw [List.getD_eq_getElem _ _ hj]
      exact he _ (List.getElem_mem hj)
    change (if decide (x r j = 2) then 2 else if decide (x r j = 1) then 1 else 0) = x r j
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  have ha (r j) : hap (cell (E r j)) = [a j, b j] := rfl
  have hs (r j) : (cell (E r j)).1 = s r := rfl
  rw [← cost_eq i E a b s hv ha hs] at hc
  refine ⟨E, i.2.2 - (marksOf (tabulate E)).length, fun _ _ => rfl, Nat.sub_le _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [values, tabulate])
    intro r _ hr
    let v : Fin i.2.1.length := ⟨r, hr⟩
    have hl := (hw _ (List.getElem_mem hr)).1
    simp only [values, tabulate, List.getElem_map, List.getElem_ofFn]
    apply List.ext_getElem (by simp [hl])
    intro j hj hj'
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    exact (hv v ⟨j, hl ▸ hj'⟩).trans (List.getD_eq_getElem _ 2 hj')
  · intro u hu v hv'
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hu
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hv'
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => (ha r j).trans (ha t j).symm)
  · intro u hu
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hu
    refine ⟨s r, fun e he => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    exact hs r j
  · have hl : ∀ u ∈ tabulate E, u.length = i.1 := by
      intro u hu
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hu
      exact List.length_ofFn
    generalize tabulate E = T at hl ⊢
    cases T with
    | nil => exact Or.inl rfl
    | cons u us => exact Or.inr (hl u (by simp))
  · rw [Computability.decode_encodeNat, Nat.add_sub_of_le hc]

private theorem complete {x : Bits} (h : minimumErrorCorrectionDec x = true) :
    ∃ w : Bits, w.length ≤ 11 * x.length + 2 ∧ verify x w = true := by
  classical
  unfold minimumErrorCorrectionDec at h
  cases hd : bitDecode (α := MinimumErrorCorrectionInstance) x with
  | none => simp [hd] at h
  | some i =>
    simp only [hd, decide_eq_true_eq] at h
    obtain ⟨m, rows, l⟩ := i
    obtain ⟨p, y, rfl, hp, hy⟩ := decoded_pair_parts hd
    obtain ⟨z, k, rfl, hz, hk⟩ := decoded_pair_parts hy
    obtain ⟨R, rfl, rfl⟩ := (decode_rows_iff _ _).mp hz
    obtain rfl := Option.some.inj (show some (decodeNat p) = some m from hp)
    obtain rfl := Option.some.inj (show some (decodeNat k) = some l from hk)
    obtain ⟨hw, hf⟩ := h
    obtain ⟨E, d, he, hd', hg⟩ := makeTable _ hw hf
    refine ⟨delimit (enc2 (tabulate E)) ++ encodeNat d, ?_, ?_⟩
    · have hr (r) (h : r ∈ R) : r.length = decodeNat p := by
        simpa using (hw _ (List.mem_map_of_mem (f := (·.map decodeNat)) h)).1
      have ht : (enc2 (tabulate E)).length ≤ 11 * (enc2 R).length := by
        have hn : R.length = (R.map (·.map decodeNat)).length := by simp
        have hR := eq_ofFn_getD R hn hr
        conv_rhs => rw [hR]
        exact length_enc2_le E _ 5 fun r j => by rw [he]; omega
      have hs : (encodeNat d).length ≤ k.length + 1 := by
        have hh := length_normalizeNat_le k
        rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] at hh
        rw [BinaryNatEncoding.length_encodeNat]
        exact (Nat.size_le_size hd').trans hh
      simp only [List.length_append, length_delimit]
      omega
    · apply (verify_iff p k (delimit (enc2 (tabulate E)) ++ encodeNat d) R (tabulate E)
        (by simp [field_delimit])).mpr
      simpa only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append] using hg

/-- **MINIMUM ERROR CORRECTION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumErrorCorrection_mem_NP :
    minimumErrorCorrectionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 11 * Polynomial.X + Polynomial.C 2,
    fun q => verify q.1 q.2, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  constructor
  · exact complete
  · rintro ⟨w, -, hw⟩
    obtain ⟨⟨p, R, k, rfl⟩, T, ht⟩ := parsed hw
    have hs := sound ((verify_iff p k w R T ht).mp hw)
    have hd : bitDecode (α := MinimumErrorCorrectionInstance) (raw p R k) =
        some (decodeNat p, R.map (·.map decodeNat), decodeNat k) := by
      rw [raw, bitDecode_pair, bitDecode_pair, (decode_rows_iff _ _).mpr ⟨R, rfl, rfl⟩]
      rfl
    simpa only [minimumErrorCorrectionDec, hd, decide_eq_true_eq] using hs

end MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
