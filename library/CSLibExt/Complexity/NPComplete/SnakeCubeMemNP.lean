/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SnakeCubeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# SNAKE CUBE belongs to NP

This module proves `snakeCube_mem_NP`: the decision problem `snakeCubeDec` of
`CSLibExt.Complexity.NPComplete.SnakeCubeDefs` lies in `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SnakeCube

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Word := List Bool

-- The certificate lists one entry per position of the chain: the coordinates of its cell, then
-- the axis and sign of its entry face and of its exit face.
private abbrev Entry := (ℕ × ℕ × ℕ) × (ℕ × Bool) × (ℕ × Bool)

/-! ### Distinct values on frames -/

-- `distinctBy`, `distinctBy_iff` and `polyDistinctBy` are copied from
-- `CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathMemNP`, where they are private.

/-- No two frames have the same value under `f`, even with different spellings. -/
private def distinctBy {α : Type} [DecidableEq α] (f : Word → α) (xs : Word) : Bool :=
  FrameCount.countCheck false xs [true, true] &&
    allF (fun l a => allF (fun b c => !decide (f b = f c) || decide (b = c)) a l) xs xs

private theorem distinctBy_iff {α : Type} [DecidableEq α] (f : Word → α)
    {xs : Word} {ps : List Word} (h : undelimitBlocks xs = some ps) :
    distinctBy f xs = true ↔ (ps.map f).Nodup := by
  have hcount : FrameCount.countCheck false xs [true, true] = true ↔ ps.Nodup := by
    simp only [FrameCount.countCheck, h, List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      List.length_cons, List.length_nil, List.nodup_iff_count_eq_one]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    have := List.count_pos_iff.mpr ha
    omega
  rw [distinctBy, Bool.and_eq_true, hcount]
  simp only [allF, h, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not]
  exact ⟨fun ⟨hd, hi⟩ => hd.map_on hi, fun hd => ⟨hd.of_map f, List.inj_on_of_nodup_map hd⟩⟩

private theorem polyDistinctBy {α : Type} [DecidableEq α] {f : Word → α}
    (hf : IsPolyTime fun s => decide (f (firstFrame s) = f (afterFrame s)))
    {xs : Word → Word} (hx : IsPolyTime xs) : IsPolyTime fun s => distinctBy f (xs s) := by
  have count := (polyPair hx (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false)
  have same := (polyPair polyFirstFrame polyAfterFrame).comp polyListEq
  have inner : IsPolyTime fun s => !decide (f (firstFrame s) = f (afterFrame s)) ||
      decide (firstFrame s = afterFrame s) := combine Bool.or (polyNotB hf) same
  exact combine Bool.and count (polyAllF (P := fun l a =>
    allF (fun b c => !decide (f b = f c) || decide (b = c)) a l)
    (polyAllF inner polyAfterFrame polyFirstFrame) hx hx)

/-! ### The checks on decoded entries -/

/-- Compares the coordinates `xj` and `yj` along axis `j` with the axis `a` and sign `s` of a
face: when `a = j`, `yj = xj + 1` if `s` and `xj = yj + 1` otherwise; when `a ≠ j`, `yj = xj`. -/
private def axisStep (j a xj yj : ℕ) (s : Bool) : Bool :=
  (decide (a = j) && ((s && decide (yj = xj + 1)) || (!s && decide (xj = yj + 1)))) ||
    (!decide (a = j) && decide (yj = xj))

/-- `axisStep` holds along axes `0`, `1` and `2` for the coordinates of `x` and `y` and the face
`f`. When the axis of `f` is below `3`, this says that the cell `y` lies across the face `f` of
the cell `x`. -/
private def across (x : ℕ × ℕ × ℕ) (f : ℕ × Bool) (y : ℕ × ℕ × ℕ) : Bool :=
  axisStep 0 f.1 x.1 y.1 f.2 && axisStep 1 f.1 x.2.1 y.2.1 f.2 &&
    axisStep 2 f.1 x.2.2 y.2.2 f.2

/-- `across` holds for the cell of `t`, the exit face of `t` and the cell of `u`, and the entry
face of `u` has the axis of that exit face and the other sign. When the exit axis of `t` is below
`3`, this says that the entry `u` follows the entry `t`: its cell lies across the exit face of
`t`, and it is entered through that face, seen from the other side. -/
private def stepOk (t u : Entry) : Bool :=
  across t.1 t.2.2 u.1 && decide (u.2.1.1 = t.2.2.1) && (u.2.1.2 == !t.2.2.2)

/-- For a turn (`true`), the entry and exit axes of `t` differ; for a straight cube (`false`), they
agree and the signs differ. When both axes are below `3`, this says that the faces of the entry `t`
fit the symbol `b`: on different axes for a turn, opposite for a straight cube. -/
private def symOk (b : Bool) (t : Entry) : Bool :=
  (b && !decide (t.2.1.1 = t.2.2.1)) ||
    (!b && decide (t.2.1.1 = t.2.2.1) && (t.2.1.2 == !t.2.2.2))

/-- The coordinates of the entry `t` are below `N` and its axes below `3`. -/
private def inRange (N : ℕ) (t : Entry) : Bool :=
  decide (t.1.1 < N) && decide (t.1.2.1 < N) && decide (t.1.2.2 < N) &&
    decide (t.2.1.1 < 3) && decide (t.2.2.1 < 3)

/-- A list of entries describing a folding of the chain `syms` into the `N × N × N` cube. -/
private def Fold (N : ℕ) (syms : List Bool) (L : List Entry) : Prop :=
  L.length = syms.length ∧ L.all (inRange N) = true ∧
    (syms.zip L).all (fun p => symOk p.1 p.2) = true ∧
    L.IsChain (fun t u => stepOk t u = true) ∧ (L.map Prod.fst).Nodup

/-! ### Entries and foldings -/

/-- The coordinates of a cell, as a triple. -/
private def tri {N : ℕ} (x : Cell N) : ℕ × ℕ × ℕ := ((x 0 : ℕ), (x 1 : ℕ), (x 2 : ℕ))

/-- Coordinate `j` of a triple. -/
private def coord (x : ℕ × ℕ × ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then x.1 else if j = 1 then x.2.1 else x.2.2

private theorem forall_fin3 (P : Fin 3 → Prop) : (∀ b, P b) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ b => by fin_cases b <;> assumption⟩

/-- The cell with the coordinates of a triple below `N`. -/
private def mkCell {N : ℕ} (x : ℕ × ℕ × ℕ) (h : x.1 < N ∧ x.2.1 < N ∧ x.2.2 < N) : Cell N :=
  fun j => ⟨coord x j, by fin_cases j <;> simp [coord, h.1, h.2.1, h.2.2]⟩

private theorem tri_mkCell {N : ℕ} (x : ℕ × ℕ × ℕ) (h : x.1 < N ∧ x.2.1 < N ∧ x.2.2 < N) :
    tri (mkCell x h) = x := by
  simp [tri, mkCell, coord]

private theorem tri_injective {N : ℕ} : Function.Injective (tri (N := N)) := by
  intro x y h
  simp only [tri, Prod.mk.injEq] at h
  funext j
  fin_cases j <;> exact Fin.ext (by simp_all)

private theorem across_iff {N : ℕ} (x y : Cell N) (f : Fin 3 × Bool) :
    across (tri x) ((f.1 : ℕ), f.2) (tri y) = true ↔ Across x f y := by
  obtain ⟨a, s⟩ := f
  simp only [across, axisStep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  simp only [Across, tri, forall_fin3]
  fin_cases a <;> cases s <;> simp [Fin.ext_iff] <;> tauto

private theorem stepOk_iff {N : ℕ} (x y : Cell N) (e o e' o' : Fin 3 × Bool) :
    stepOk (tri x, ((e.1 : ℕ), e.2), ((o.1 : ℕ), o.2))
        (tri y, ((e'.1 : ℕ), e'.2), ((o'.1 : ℕ), o'.2)) = true ↔
      Across x o y ∧ e' = opp o := by
  simp only [stepOk, Bool.and_eq_true, across_iff, decide_eq_true_eq, beq_iff_eq, opp,
    Prod.ext_iff, Fin.ext_iff, and_assoc]

private theorem symOk_iff (b : Bool) (x : ℕ × ℕ × ℕ) (e o : Fin 3 × Bool) :
    symOk b (x, ((e.1 : ℕ), e.2), ((o.1 : ℕ), o.2)) = true ↔
      if b then e.1 ≠ o.1 else e = opp o := by
  cases b <;> simp [symOk, opp, Prod.ext_iff, Fin.ext_iff]

private theorem inRange_iff {N : ℕ} {t : Entry} :
    inRange N t = true ↔
      (t.1.1 < N ∧ t.1.2.1 < N ∧ t.1.2.2 < N) ∧ t.2.1.1 < 3 ∧ t.2.2.1 < 3 := by
  simp [inRange, and_assoc]

-- A folding read off the cells and faces of a folded state, and conversely.
private theorem feasible_iff {N : ℕ} {syms : List Bool} (hlen : syms.length = N ^ 3) :
    SnakeCubeFeasible (N, syms) ↔ ∃ L, Fold N syms L := by
  unfold SnakeCubeFeasible
  dsimp only
  constructor
  · rintro ⟨c, e, o, hc, hstep, hsym⟩
    let f : Fin (N ^ 3) → Entry := fun k =>
      (tri (c k), (((e k).1 : ℕ), (e k).2), (((o k).1 : ℕ), (o k).2))
    have hL : ∀ (i : ℕ) (h : i < (List.ofFn f).length), (List.ofFn f)[i] =
        f ⟨i, by simpa using h⟩ := fun i h => List.getElem_ofFn ..
    refine ⟨List.ofFn f, by simp [hlen], ?_, ?_, ?_, ?_⟩
    · rw [List.all_eq_true]
      intro t ht
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
      simp [f, inRange, tri]
    · rw [List.all_eq_true]
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < N ^ 3 := by simp at hi; omega
      have hs := hsym ⟨i, hi'⟩
      rw [List.getElem_zip, hL]
      simp only at hs ⊢
      rw [List.getD_eq_getElem _ _ (by omega)] at hs
      exact (symOk_iff _ _ _ _).mpr hs
    · refine List.isChain_iff_getElem.mpr fun i hi => ?_
      have hi' : i + 1 < N ^ 3 := by simpa using hi
      rw [hL, hL]
      exact (stepOk_iff _ _ _ _ _ _).mpr (hstep ⟨i, by omega⟩ hi')
    · rw [List.map_ofFn]
      exact List.nodup_ofFn.mpr (tri_injective.comp hc.1)
  · rintro ⟨L, hlenL, hrange, hsymL, hchain, hnodup⟩
    have hk (k : Fin (N ^ 3)) : k.1 < L.length := by omega
    have hb (k : Fin (N ^ 3)) := inRange_iff.mp (List.all_eq_true.mp hrange _
      (List.getElem_mem (hk k)))
    let c : Fin (N ^ 3) → Cell N := fun k => mkCell (L[k.1]'(hk k)).1 (hb k).1
    let e : Fin (N ^ 3) → Fin 3 × Bool := fun k =>
      (⟨(L[k.1]'(hk k)).2.1.1, (hb k).2.1⟩, (L[k.1]'(hk k)).2.1.2)
    let o : Fin (N ^ 3) → Fin 3 × Bool := fun k =>
      (⟨(L[k.1]'(hk k)).2.2.1, (hb k).2.2⟩, (L[k.1]'(hk k)).2.2.2)
    have hent (k : Fin (N ^ 3)) : L[k.1]'(hk k) =
        (tri (c k), (((e k).1 : ℕ), (e k).2), (((o k).1 : ℕ), (o k).2)) := by
      simp only [c, e, o, tri_mkCell]
    refine ⟨c, e, o, ?_, ?_, ?_⟩
    · refine (Fintype.bijective_iff_injective_and_card c).mpr ⟨fun i j hij => ?_, by simp⟩
      have h1 : (L.map Prod.fst)[i.1]'(by rw [List.length_map]; exact hk i) =
          (L.map Prod.fst)[j.1]'(by rw [List.length_map]; exact hk j) := by
        simp only [List.getElem_map]
        rw [← tri_mkCell (L[i.1]'(hk i)).1 (hb i).1, ← tri_mkCell (L[j.1]'(hk j)).1 (hb j).1]
        exact congrArg tri hij
      exact Fin.ext ((hnodup.getElem_inj_iff).mp h1)
    · intro k h
      have hs := List.isChain_iff_getElem.mp hchain k.1 (by omega)
      rw [hent k, hent ⟨k.1 + 1, h⟩] at hs
      exact (stepOk_iff _ _ _ _ _ _).mp hs
    · intro k
      have hz : k.1 < (syms.zip L).length := by simp; omega
      have hs := List.all_eq_true.mp hsymL _ (List.getElem_mem hz)
      rw [List.getElem_zip] at hs
      simp only at hs
      rw [hent k] at hs
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (symOk_iff _ _ _ _).mp hs

/-! ### Reading entries from raw frames -/

/-- The cell triple read from the raw frames of a cell. -/
private def readCell (c : Word) : ℕ × ℕ × ℕ :=
  (decodeNat (firstFrame c), decodeNat (firstFrame (afterFrame c)),
    decodeNat (afterFrame (afterFrame c)))

/-- The axis and sign read from the raw frames of a face. -/
private def readFace (f : Word) : ℕ × Bool :=
  (decodeNat (firstFrame f), (afterFrame f).headD false)

/-- The entry read from the raw frames of an entry. -/
private def readEntry (r : Word) : Entry :=
  (readCell (firstFrame r), readFace (firstFrame (afterFrame r)),
    readFace (afterFrame (afterFrame r)))

private theorem nat_of_decode {p : Word} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem readFace_of_decode {f : Word} {a : ℕ × Bool} (h : bitDecode f = some a) :
    readFace f = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  simp [readFace, nat_of_decode h₁, bool_eq_of_decode h₂]

private theorem readEntry_of_decode {r : Word} {t : Entry} (h : bitDecode r = some t) :
    readEntry r = t := by
  obtain ⟨⟨x₀, x₁, x₂⟩, a, b⟩ := t
  obtain ⟨hc, hf⟩ := decode_pair_fields h
  obtain ⟨hx₀, hx⟩ := decode_pair_fields hc
  obtain ⟨hx₁, hx₂⟩ := decode_pair_fields hx
  obtain ⟨ha, hb⟩ := decode_pair_fields hf
  simp [readEntry, readCell, nat_of_decode hx₀, nat_of_decode hx₁, nat_of_decode hx₂,
    readFace_of_decode ha, readFace_of_decode hb]

-- A raw frame decoding to an entry is the self-delimiting frame of its cell, so it is nonempty.
private theorem frames_of_decode {w : Word} {L : List Entry} (h : bitDecode w = some L) :
    ∃ ps, undelimitBlocks w = some ps ∧ ps.map readEntry = L ∧ ∀ b ∈ ps, b ≠ [] := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some L at h
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨ps, hp, ?_⟩
  clear h hp
  replace hm := List.mapM_eq_some_iff_forall₂.mp hm
  induction hm with
  | nil => simp
  | cons he _ ih =>
    refine ⟨by simp [readEntry_of_decode he, ih.1], ?_⟩
    simp only [List.forall_mem_cons]
    refine ⟨?_, ih.2⟩
    rintro rfl
    have hnone : bitDecode (α := Entry) [] = none := rfl
    simp [hnone] at he

/-! ### The verifier on raw bit strings -/

/-- `symOk` holds for the first bit of `b` and the entry read from `r`. When `b` decodes to a
symbol and `r` to an entry whose axes are below `3`, this says that the faces of that entry fit
that symbol. -/
private def symRaw (_ b r : Word) : Bool := symOk (b.headD false) (readEntry r)

/-- `inRange` holds for the value of `n` and the entry read from `r`. When `n` decodes to `N` and
`r` to an entry, this says that the coordinates of that entry are below `N` and its axes below
`3`. -/
private def rangeRaw (n r : Word) : Bool := inRange (decodeNat n) (readEntry r)

/-- `b` is empty (the end marker), or `stepOk` holds for the entries read from `a` and `b`. When
`a` and `b` decode to entries and the exit axis of the first is below `3`, this says that the
second follows the first. -/
private def stepRaw (_ a b : Word) : Bool := b.isEmpty || stepOk (readEntry a) (readEntry b)

/-- The binary encoding of the cube of the value of `n`. -/
private def cube (n : Word) : Word := encodeNat (decodeNat n * decodeNat n * decodeNat n)

-- The instance `x` is `delimit N ++ syms` and the certificate `w` lists the entries. Lockstep
-- with the symbols checks the number of entries; lockstep with the entries shifted by one, and
-- an empty end marker, checks consecutive entries.
/-- The checks on an instance `x` and a certificate `w`. -/
private def check (x w : Word) : Bool :=
  decide (0 < decodeNat (firstFrame x)) &&
    frameCountEq (cube (firstFrame x)) (afterFrame x) &&
    all2 symRaw [] (afterFrame x) w &&
    allF rangeRaw (firstFrame x) w &&
    all2 stepRaw [] w (afterFrame w ++ delimit []) &&
    distinctBy (fun r => readCell (firstFrame r)) w

private theorem chain_iff (ps : List Word) (hne : ∀ b ∈ ps, b ≠ []) :
    ((ps.zip (ps.tail ++ [[]])).all fun q => stepRaw [] q.1 q.2) = true ↔
      (ps.map readEntry).IsChain (fun t u => stepOk t u = true) := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    cases ps with
    | nil => simp [stepRaw]
    | cons b ps =>
      have hb : b ≠ [] := hne b (by simp)
      specialize ih (fun z hz => hne z (List.mem_cons_of_mem _ hz))
      simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, List.map_cons, List.isChain_cons_cons] at ih ⊢
      rw [← ih]
      simp [stepRaw, hb]

private theorem check_iff {x w : Word} {N : ℕ} {syms : List Bool} {L : List Entry}
    (hx : bitDecode x = some (N, syms)) (hw : bitDecode w = some L) :
    check x w = true ↔ WellFormed (N, syms) ∧ Fold N syms L := by
  obtain ⟨hn, hs⟩ := decode_pair_fields hx
  have hN := nat_of_decode hn
  obtain ⟨ps, hps, rfl, hne⟩ := frames_of_decode hw
  have hshift : undelimitBlocks (afterFrame w ++ delimit []) = some (ps.tail ++ [[]]) := by
    rw [blocks_decode_sound hps]
    convert undelimitBlocks_flatten_delimit (ps.tail ++ [[]]) using 2
    cases ps <;> simp
  have hsym := all2_decode (P := symRaw) (Q := symOk) (c := []) hs hw fun _ _ _ _ ha hb => by
    rw [symRaw, bool_eq_of_decode ha, readEntry_of_decode hb]
    rfl
  have hrange := allF_decode (P := rangeRaw) (Q := inRange N) (c := firstFrame x) hw
    fun _ _ hb => by rw [rangeRaw, hN, readEntry_of_decode hb]
  rw [check, frameCountEq_decode hs, hsym, hrange]
  simp only [all2, hps, hshift, Bool.and_eq_true, decide_eq_true_eq, cube, decode_encodeNat, hN,
    distinctBy_iff _ hps, List.length_append, List.length_tail, List.length_singleton,
    List.length_map, chain_iff ps hne, WellFormed, Fold, List.map_map]
  have hfst : (Prod.fst ∘ readEntry) = fun r => readCell (firstFrame r) := rfl
  rw [hfst]
  constructor
  · rintro ⟨⟨⟨⟨⟨hpos, hcube⟩, hlen, hz⟩, hr⟩, _, hc⟩, hd⟩
    exact ⟨⟨hpos, by rw [hcube]; ring⟩, hlen.symm, hr, hz, hc, hd⟩
  · rintro ⟨⟨hpos, hcube⟩, hlen, hr, hz, hc, hd⟩
    have hpos' : 0 < ps.length := by
      rw [hlen, hcube]
      exact pow_pos hpos 3
    refine ⟨⟨⟨⟨⟨hpos, by rw [hcube]; ring⟩, hlen.symm, hz⟩, hr⟩, by omega, hc⟩, hd⟩

/-! ### Polynomial time -/

private theorem polyNatLtConst (j : ℕ) {a : Word → Word} (ha : IsPolyTime a) :
    IsPolyTime fun s => decide (decodeNat (a s) < j) := by
  simpa using polyNatLt ha (polyConst (encodeNat j))

private theorem polyNatEqConst (j : ℕ) {a : Word → Word} (ha : IsPolyTime a) :
    IsPolyTime fun s => decide (decodeNat (a s) = j) := by
  simpa using polyNatEq ha (polyConst (encodeNat j))

private theorem polyNatSucc {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (b s) = decodeNat (a s) + 1) := by
  have h := polyNatEq hb (polyEncodeAdd ha (polyConst (encodeNat 1)))
  simpa using h

private theorem polyAxisStep (j : ℕ) {A S X Y : Word → Word} (hA : IsPolyTime A)
    (hS : IsPolyTime S) (hX : IsPolyTime X) (hY : IsPolyTime Y) :
    IsPolyTime fun s => axisStep j (decodeNat (A s)) (decodeNat (X s)) (decodeNat (Y s))
      ((S s).headD false) := by
  have hj := polyNatEqConst j hA
  have hs := polyHead hS
  have h := combine Bool.or (combine Bool.and hj (combine Bool.or
      (combine Bool.and hs (polyNatSucc hX hY))
      (combine Bool.and (polyNotB hs) (polyNatSucc hY hX))))
    (combine Bool.and (polyNotB hj) (polyNatEq hY hX))
  exact h

private theorem polyAcross {C D F : Word → Word} (hC : IsPolyTime C) (hD : IsPolyTime D)
    (hF : IsPolyTime F) :
    IsPolyTime fun s => across (readCell (C s)) (readFace (F s)) (readCell (D s)) := by
  have F₁ := polyFirstFrame
  have A₁ := polyAfterFrame
  have ha := hF.comp F₁
  have hs := hF.comp A₁
  have h := combine Bool.and (combine Bool.and
    (polyAxisStep 0 ha hs (hC.comp F₁) (hD.comp F₁))
    (polyAxisStep 1 ha hs ((hC.comp A₁).comp F₁) ((hD.comp A₁).comp F₁)))
    (polyAxisStep 2 ha hs ((hC.comp A₁).comp A₁) ((hD.comp A₁).comp A₁))
  exact h

private theorem polyStepOk {R R' : Word → Word} (hR : IsPolyTime R) (hR' : IsPolyTime R') :
    IsPolyTime fun s => stepOk (readEntry (R s)) (readEntry (R' s)) := by
  have F₁ := polyFirstFrame
  have A₁ := polyAfterFrame
  have exitR := (hR.comp A₁).comp A₁
  have entryR' := (hR'.comp A₁).comp F₁
  have h := combine Bool.and (combine Bool.and
    (polyAcross (hR.comp F₁) (hR'.comp F₁) exitR)
    (polyNatEq (entryR'.comp F₁) (exitR.comp F₁)))
    (combine (fun u v => u == !v) (polyHead (entryR'.comp A₁)) (polyHead (exitR.comp A₁)))
  exact h

private theorem polySymOk {B R : Word → Word} (hB : IsPolyTime B) (hR : IsPolyTime R) :
    IsPolyTime fun s => symOk ((B s).headD false) (readEntry (R s)) := by
  have F₁ := polyFirstFrame
  have A₁ := polyAfterFrame
  have entry := (hR.comp A₁).comp F₁
  have exit := (hR.comp A₁).comp A₁
  have hb := polyHead hB
  have same := polyNatEq (entry.comp F₁) (exit.comp F₁)
  have h := combine Bool.or (combine Bool.and hb (polyNotB same))
    (combine Bool.and (combine Bool.and (polyNotB hb) same)
      (combine (fun u v => u == !v) (polyHead (entry.comp A₁)) (polyHead (exit.comp A₁))))
  exact h

private theorem polyInRange {M R : Word → Word} (hM : IsPolyTime M) (hR : IsPolyTime R) :
    IsPolyTime fun s => inRange (decodeNat (M s)) (readEntry (R s)) := by
  have F₁ := polyFirstFrame
  have A₁ := polyAfterFrame
  have cell := hR.comp F₁
  have entry := (hR.comp A₁).comp F₁
  have exit := (hR.comp A₁).comp A₁
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatLt (cell.comp F₁) hM) (polyNatLt ((cell.comp A₁).comp F₁) hM))
    (polyNatLt ((cell.comp A₁).comp A₁) hM))
    (polyNatLtConst 3 (entry.comp F₁))) (polyNatLtConst 3 (exit.comp F₁))
  exact h

private theorem polyCellEq :
    IsPolyTime fun s => decide (readCell (firstFrame (firstFrame s)) =
      readCell (firstFrame (afterFrame s))) := by
  have F₁ := polyFirstFrame
  have A₁ := polyAfterFrame
  have c := F₁.comp F₁
  have d := A₁.comp F₁
  have h := combine Bool.and (combine Bool.and
    (polyNatEq (c.comp F₁) (d.comp F₁)) (polyNatEq ((c.comp A₁).comp F₁) ((d.comp A₁).comp F₁)))
    (polyNatEq ((c.comp A₁).comp A₁) ((d.comp A₁).comp A₁))
  convert h using 2 with s
  rw [Bool.eq_iff_iff]
  simp only [readCell, Function.comp_apply, decide_eq_true_eq, Bool.and_eq_true, Prod.mk.injEq,
    and_assoc]

private theorem polyCheck {X W : Word → Word} (hX : IsPolyTime X) (hW : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have F₁ := polyFirstFrame
  have A₁ := polyAfterFrame
  have hN := hX.comp F₁
  have hcube : IsPolyTime fun s => cube (firstFrame (X s)) := by
    have h := polyEncodeMul (polyEncodeMul hN hN) hN
    simpa [cube, Function.comp_def] using h
  have hpos : IsPolyTime fun s => decide (0 < decodeNat (firstFrame (X s))) := by
    have h := polyNatLt (polyConst []) hN
    have h0 : decodeNat ([] : Word) = 0 := rfl
    simp only [h0, Function.comp_def] at h
    exact h
  have hsym : IsPolyTime fun s => symRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polySymOk (A₁.comp F₁) (A₁.comp A₁)
  have hrange : IsPolyTime fun s => rangeRaw (firstFrame s) (afterFrame s) := polyInRange F₁ A₁
  have hstep : IsPolyTime fun s => stepRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or ((A₁.comp A₁).comp polyIsEmpty) (polyStepOk (A₁.comp F₁) (A₁.comp A₁))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hpos (polyFrameCountEq hcube (hX.comp A₁)))
    (polyAll2 hsym (polyConst []) (hX.comp A₁) hW))
    (polyAllF hrange hN hW))
    (polyAll2 hstep (polyConst []) hW (polyAppend (hW.comp A₁) (polyConst (delimit [])))))
    (polyDistinctBy (f := fun r => readCell (firstFrame r)) polyCellEq hW)
  exact h

/-- Reject undecodable instances and certificates before the checks. -/
private def verify (q : Word × Word) : Bool :=
  (bitDecode (α := SnakeCubeInstance) q.1).isSome &&
    (bitDecode (α := List Entry) q.2).isSome && check q.1 q.2

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have left := polyFirstFrame.comp unframe
  have right := polyAfterFrame.comp unframe
  have inst := polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_bool)
  have face := polyDecodable_prod polyDecodable_nat polyDecodable_bool
  have entry := polyDecodable_prod
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_prod face face)
  have decoded := combine Bool.and (inst _ left) (polyDecodable_list entry _ right)
  refine polyFromRaw (combine Bool.and decoded (polyCheck left right)) ?_
  rintro ⟨x, w⟩
  have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Certificate size -/

private theorem size_le_of_lt {a m : ℕ} (h : a < m) : a.size ≤ m :=
  Nat.size_le.mpr (h.trans (Nat.lt_two_pow_self))

private theorem entry_length (t : Entry) :
    (bitEncode t).length = 4 * t.1.1.size + 4 * t.1.2.1.size + 2 * t.1.2.2.size +
      4 * t.2.1.1.size + 2 * t.2.2.1.size + 12 := by
  obtain ⟨⟨a, b, c⟩, ⟨d, s⟩, ⟨e, u⟩⟩ := t
  change (delimit (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ bitEncode c)) ++
    (delimit (delimit (bitEncode d) ++ bitEncode s) ++
      (delimit (bitEncode e) ++ bitEncode u))).length = _
  have hs : (bitEncode s).length = 1 := rfl
  have hu : (bitEncode u).length = 1 := rfl
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, hs, hu]
  omega

private theorem list_length_le (L : List Entry) (B : ℕ) (h : ∀ t ∈ L, (bitEncode t).length ≤ B) :
    (bitEncode L).length ≤ L.length * (2 * B + 1) := by
  induction L with
  | nil => simp only [List.length_nil, Nat.zero_mul]; rfl
  | cons t L ih =>
    have ht := h t (by simp)
    have hL := ih (fun u hu => h u (by simp [hu]))
    change (delimit (bitEncode t) ++ bitEncode L).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

-- Every coordinate is below `N ≤ N³`, the number of symbols, and there are as many entries.
private theorem cert_length_le {x : Word} {N : ℕ} {syms : List Bool} {L : List Entry}
    (hx : bitDecode x = some (N, syms)) (hlen : syms.length = N ^ 3) (hF : Fold N syms L) :
    (bitEncode L).length ≤ x.length * (2 * (10 * x.length + 24) + 1) := by
  have hs := decoded_snd_list_length_le hx
  have hN : N ≤ x.length := (Nat.le_self_pow (by norm_num) N).trans (hlen ▸ hs)
  refine (list_length_le L _ fun t ht => ?_).trans
    (Nat.mul_le_mul_right _ (hF.1 ▸ hs))
  obtain ⟨⟨h₀, h₁, h₂⟩, ha, hb⟩ := inRange_iff.mp (List.all_eq_true.mp hF.2.1 t ht)
  have s₀ := size_le_of_lt (h₀.trans_le hN)
  have s₁ := size_le_of_lt (h₁.trans_le hN)
  have s₂ := size_le_of_lt (h₂.trans_le hN)
  have sa : t.2.1.1.size ≤ 2 := Nat.size_le.mpr (ha.trans_le (by norm_num))
  have sb : t.2.2.1.size ≤ 2 := Nat.size_le.mpr (hb.trans_le (by norm_num))
  rw [entry_length]
  omega

/-- **SNAKE CUBE belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem snakeCube_mem_NP :
    snakeCubeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * (10 * Polynomial.X + 24) + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := SnakeCubeInstance) x with
  | none => simp [snakeCubeDec, verify, hx]
  | some i =>
    obtain ⟨N, syms⟩ := i
    simp only [snakeCubeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hfeas⟩
      obtain ⟨L, hL⟩ := (feasible_iff hwf.2).mp hfeas
      refine ⟨bitEncode L, by simpa using cert_length_le hx hwf.2 hL, ?_⟩
      have hc := (check_iff hx (bitDecode_bitEncode L)).mpr ⟨hwf, hL⟩
      simp [verify, hx, hc]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some L =>
        have hc : check x w = true := by simpa [verify, hx, hw] using hv
        obtain ⟨hwf, hL⟩ := (check_iff hx hw).mp hc
        exact ⟨hwf, (feasible_iff hwf.2).mpr ⟨L, hL⟩⟩

end MetaMathlibExt.Complexity.NPComplete.SnakeCube
