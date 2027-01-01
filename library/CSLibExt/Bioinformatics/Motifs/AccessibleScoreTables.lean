/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.AccessibleScore
public import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BitArith
public import CSLibExt.Computability.Complexity.PolynomialEncoding.NatSucc

/-!
# Tables of the accessible score problem as raw bit-string functions

Raw polynomial-time functions on the binary encodings of two-letter tables of natural numbers:
replacing the target by its successor or by zero, and a test for whether a bit string encodes a
table at all (a finite scan of the frames and a comparison of the numbers of entries of the two
rows).
-/

@[expose] public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled
namespace Cslib.Bioinformatics.Motifs.PWM

/-- Replace the target of a nonnegative table by its successor.

Source: derived here. -/
def natTableSucc (x : List Bool) : List Bool :=
  delimit (delimit (succBits (field true false (field true false x))) ++
    field false true (field true false x)) ++ field false true x

/-- Replace the target of a nonnegative table by zero.

Source: derived here. -/
def natTableZero (x : List Bool) : List Bool :=
  delimit (delimit [] ++ field false true (field true false x)) ++ field false true x

theorem isPolyTime_natTableSucc : IsPolyTime natTableSucc := by
  have hA : IsPolyTime (field true false) := polyField _ _
  have hB : IsPolyTime (field false true) := polyField _ _
  have hS : IsPolyTime succBits := Cslib.Complexity.PolynomialEncoding.polySuccBits
  have h1 : IsPolyTime fun x => delimit (succBits (field true false (field true false x))) :=
    (((hA.comp hA).comp hS)).comp polyDelimit
  have h2 : IsPolyTime fun x => field false true (field true false x) := hA.comp hB
  have h3 : IsPolyTime fun x => delimit (delimit
      (succBits (field true false (field true false x))) ++
      field false true (field true false x)) := (polyAppend h1 h2).comp polyDelimit
  exact polyAppend h3 hB

theorem isPolyTime_natTableZero : IsPolyTime natTableZero := by
  have hA : IsPolyTime (field true false) := polyField _ _
  have hB : IsPolyTime (field false true) := polyField _ _
  have h2 : IsPolyTime fun x => field false true (field true false x) := hA.comp hB
  have h3 : IsPolyTime fun x => delimit (delimit [] ++ field false true (field true false x)) :=
    (polyAppend (isPolyTime_const (delimit [])) h2).comp polyDelimit
  exact polyAppend h3 hB

theorem encodeNatTable_eq (cols : List (ℕ × ℕ)) (t : ℕ) :
    encodeNatTable cols t = delimit (delimit (encodeNat t) ++ row (cols.map Prod.fst)) ++
      row (cols.map Prod.snd) := rfl

theorem natTableSucc_encode (cols : List (ℕ × ℕ)) (t : ℕ) :
    natTableSucc (encodeNatTable cols t) = encodeNatTable cols (t + 1) := by
  rw [encodeNatTable_eq, encodeNatTable_eq]
  simp only [natTableSucc, field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append, succBits_encodeNat]

theorem natTableZero_encode (cols : List (ℕ × ℕ)) (t : ℕ) :
    natTableZero (encodeNatTable cols t) = encodeNatTable cols 0 := by
  rw [encodeNatTable_eq, encodeNatTable_eq]
  simp only [natTableZero, field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.nil_append]
  rfl

/-- Concatenation of the framed blocks of a list of payloads.

Source: derived here. -/
abbrev fr (ps : List (List Bool)) : List Bool :=
  MetaMathlibExt.Complexity.NPComplete.EqualCardinalityPartition.frames ps

private lemma fr_def (ps : List (List Bool)) : fr ps = (ps.map delimit).flatten := rfl

theorem undelimitBlocksAux_eq_some : ∀ (fuel : ℕ) (r : List Bool) (ps : List (List Bool)),
    undelimitBlocksAux fuel r = some ps → r = fr ps := by
  intro fuel
  induction fuel with
  | zero =>
    intro r ps h
    cases r with
    | nil => simp only [undelimitBlocksAux, Option.some.injEq] at h; subst h; rfl
    | cons b r => simp [undelimitBlocksAux] at h
  | succ n ih =>
    intro r ps h
    cases r with
    | nil => simp only [undelimitBlocksAux, Option.some.injEq] at h; subst h; rfl
    | cons b r =>
      simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨p, rest⟩, hu, ps', hps', rfl⟩ := h
      have e := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      rw [e, ih rest ps' hps']
      simp [fr_def]

theorem undelimitBlocks_eq_some {r : List Bool} {ps : List (List Bool)}
    (h : undelimitBlocks r = some ps) : r = fr ps := undelimitBlocksAux_eq_some _ _ _ h

theorem undelimitBlocks_fr (ps : List (List Bool)) : undelimitBlocks (fr ps) = some ps :=
  undelimitBlocks_flatten_delimit ps

/-- Marks the frames whose payload ends in a zero bit.

Source: derived here. -/
def badCanon : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun last => if last = some false then [true] else [])

theorem badCanon_fr : ∀ ps : List (List Bool),
    badCanon (fr ps) =
      (ps.map fun p => if p.getLast? = some false then [true] else []).flatten := by
  intro ps
  induction ps with
  | nil => simp [badCanon, fr_def]
  | cons p ps ih =>
    have : fr (p :: ps) = delimit p ++ fr ps := by simp [fr_def]
    rw [this]
    unfold badCanon at ih ⊢
    rw [blocks_frame, ih]
    simp

theorem marks_fr (ps : List (List Bool)) :
    marks [true] (fr ps) = List.replicate ps.length true := by
  rw [fr_def, marks_frames]
  simp

/-- Whether a bit string is a nonnegative table encoding, tested by a finite scan of the frames
and a comparison of the numbers of entries of the two rows.

Source: derived here. -/
def tabValid (x : List Bool) : Bool :=
  (undelimit x).isSome &&
    (undelimitBlocks (field true false x)).isSome &&
    (undelimitBlocks (field false true x)).isSome &&
    !(field true false x).isEmpty &&
    (badCanon (field true false x)).isEmpty && (badCanon (field false true x)).isEmpty &&
    (cmpBits (marks [true] (field false true (field true false x)))
      (marks [true] (field false true x))).2

theorem isCanon_of_getLast {p : List Bool} (h : p.getLast? ≠ some false) : IsCanon p := by
  induction p with
  | nil => exact True.intro
  | cons b t ih =>
    cases t with
    | nil =>
      change b = true
      cases b <;> simp_all
    | cons c t => exact ih (by simpa only [List.getLast?_cons_cons] using h)

theorem badCanon_fr_eq_nil {ps : List (List Bool)} (h : ∀ p ∈ ps, IsCanon p) :
    badCanon (fr ps) = [] := by
  rw [badCanon_fr]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p (by simp)
    have : (if p.getLast? = some false then ([true] : List Bool) else []) = [] := by
      suffices p.getLast? ≠ some false by simp [this]
      clear h ih
      induction p with
      | nil => simp
      | cons b t ih =>
        cases t with
        | nil => change b = true at hp; simp [hp]
        | cons c t => simpa only [List.getLast?_cons_cons] using ih hp
    simp only [List.map_cons, List.flatten_cons, this, List.nil_append]
    exact ih (fun q hq => h q (by simp [hq]))

theorem canon_of_badCanon {ps : List (List Bool)} (h : badCanon (fr ps) = []) :
    ∀ p ∈ ps, IsCanon p := by
  rw [badCanon_fr] at h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · apply isCanon_of_getLast
      intro hl
      simp [hl] at h
    · exact ih h.2 q hq

theorem tabValid_of (ps qs : List (List Bool)) (hp : ∀ p ∈ ps, IsCanon p)
    (hq : ∀ q ∈ qs, IsCanon q) (hne : ps ≠ []) (hlen : ps.length = qs.length + 1) :
    tabValid (delimit (fr ps) ++ fr qs) = true := by
  obtain ⟨p0, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hfr : fr (p0 :: ps') = delimit p0 ++ fr ps' := by simp [fr_def]
  have hlen' : ps'.length = qs.length := by simpa using hlen
  have hA : field true false (delimit (fr (p0 :: ps')) ++ fr qs) = fr (p0 :: ps') := by
    simp [field_delimit]
  have hB : field false true (delimit (fr (p0 :: ps')) ++ fr qs) = fr qs := by
    simp [field_delimit]
  have hAB : field false true (fr (p0 :: ps')) = fr ps' := by
    rw [hfr]; simp [field_delimit]
  unfold tabValid
  rw [hA, hB, hAB, undelimit_delimit, undelimitBlocks_fr, undelimitBlocks_fr,
    badCanon_fr_eq_nil hp, badCanon_fr_eq_nil hq, marks_fr, marks_fr, hlen']
  have hc := (cmpBits_spec (List.replicate qs.length true) (List.replicate qs.length true)).2
  have hne' : (delimit p0 ++ fr ps').isEmpty = false := by
    cases p0 <;> simp [delimit]
  simp [hfr, hc, hne']

theorem tabValid_exists {x : List Bool} (h : tabValid x = true) :
    ∃ ps qs : List (List Bool), x = delimit (fr ps) ++ fr qs ∧ (∀ p ∈ ps, IsCanon p) ∧
      (∀ q ∈ qs, IsCanon q) ∧ ps ≠ [] ∧ ps.length = qs.length + 1 := by
  unfold tabValid at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨⟨A, B⟩, hu⟩ := Option.isSome_iff_exists.mp h1
  have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
  have hA : field true false x = A := by rw [hx]; simp [field_delimit]
  have hB : field false true x = B := by rw [hx]; simp [field_delimit]
  rw [hA] at h2 h4 h5 h7
  rw [hB] at h3 h6 h7
  obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp h2
  obtain ⟨qs, hqs⟩ := Option.isSome_iff_exists.mp h3
  have eA := undelimitBlocks_eq_some hps
  have eB := undelimitBlocks_eq_some hqs
  subst eA eB
  obtain ⟨p0, ps', rfl⟩ : ∃ p0 ps', ps = p0 :: ps' := by
    cases ps with
    | nil => simp [fr_def] at h4
    | cons p0 ps' => exact ⟨p0, ps', rfl⟩
  have hfr : fr (p0 :: ps') = delimit p0 ++ fr ps' := by simp [fr_def]
  have hAB : field false true (fr (p0 :: ps')) = fr ps' := by
    rw [hfr]; simp [field_delimit]
  rw [hAB, marks_fr, marks_fr] at h7
  have hc := (cmpBits_spec (List.replicate ps'.length true) (List.replicate qs.length true)).2
  rw [h7] at hc
  have hv : bitsVal (List.replicate ps'.length true) = bitsVal (List.replicate qs.length true) :=
    of_decide_eq_true hc.symm
  have hrep : ∀ n, bitsVal (List.replicate n true) = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ, bitsVal_cons, ih, Bool.toNat_true]
      have := Nat.one_le_two_pow (n := n)
      rw [pow_succ]; omega
  rw [hrep, hrep] at hv
  have hlen : ps'.length = qs.length := by
    have h1 := Nat.one_le_two_pow (n := ps'.length)
    have h2 := Nat.one_le_two_pow (n := qs.length)
    have := Nat.pow_right_injective (le_refl 2) (show 2 ^ ps'.length = 2 ^ qs.length by omega)
    exact this
  refine ⟨p0 :: ps', qs, hx, canon_of_badCanon (by simpa using h5),
    canon_of_badCanon (by simpa using h6), by simp, by simp [hlen]⟩

theorem canon_eq {p : List Bool} (h : IsCanon p) : p = encodeNat (bitsVal p) :=
  canon_unique h (isCanon_encodeNat _) (by rw [bitsVal_encodeNat])

theorem tabValid_encode (cols : List (ℕ × ℕ)) (t : ℕ) :
    tabValid (encodeNatTable cols t) = true := by
  have h : encodeNatTable cols t =
      delimit (fr (encodeNat t :: (cols.map Prod.fst).map encodeNat)) ++
      fr ((cols.map Prod.snd).map encodeNat) := by
    rw [encodeNatTable_eq]
    simp [fr_def, row, List.flatMap_def, List.map_map, Function.comp_def]
  rw [h]
  apply tabValid_of
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact isCanon_encodeNat _
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hp
      exact isCanon_encodeNat _
  · intro q hq
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hq
    exact isCanon_encodeNat _
  · simp
  · simp

theorem tabValid_iff (x : List Bool) : tabValid x = true ↔ (decodeNatTable x).isSome = true := by
  constructor
  · intro h
    obtain ⟨ps, qs, hx, hp, hq, hne, hlen⟩ := tabValid_exists h
    obtain ⟨p0, ps', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hps' : ∀ p ∈ ps', IsCanon p := fun p hp' => hp p (by simp [hp'])
    have hp0 : IsCanon p0 := hp p0 (by simp)
    have hl : ps'.length = qs.length := by simpa using hlen
    have e1 : ps'.map (fun x => delimit (encodeNat (bitsVal x))) = ps'.map delimit :=
      List.map_congr_left fun p hp' => by rw [← canon_eq (hps' p hp')]
    have e2 : qs.map (fun x => delimit (encodeNat (bitsVal x))) = qs.map delimit :=
      List.map_congr_left fun p hp' => by rw [← canon_eq (hq p hp')]
    have hcols : x = encodeNatTable ((ps'.map bitsVal).zip (qs.map bitsVal)) (bitsVal p0) := by
      rw [hx, encodeNatTable_eq, List.map_fst_zip (by simp [hl]),
        List.map_snd_zip (by simp [hl])]
      have : p0 = encodeNat (bitsVal p0) := canon_eq hp0
      simp only [fr_def, row, List.flatMap_def, List.map_map, Function.comp_def, List.map_cons,
        List.flatten_cons]
      rw [e1, e2, ← this]
    rw [hcols, decodeNatTable_encode]
    rfl
  · intro h
    obtain ⟨⟨cols, t⟩, hd⟩ := Option.isSome_iff_exists.mp h
    rw [← decodeNatTable_eq_some.mp hd]
    exact tabValid_encode cols t

theorem rep_band_aux : Rep (fun p : Bool × Bool => p.1 && p.2) :=
  Rep.ofBounded _ 7 (fun p => by
    obtain ⟨a, b⟩ := p
    simp [bitEncode_pair, bitEncode_bool, length_delimit])

theorem rep_bnot : Rep (fun b : Bool => !b) :=
  Rep.ofBounded _ 7 (fun b => by simp [bitEncode_bool])

theorem Rep.band' {α : Type} [BitstringEncoding α] {f g : α → Bool} (hf : Rep f) (hg : Rep g) :
    Rep (fun a => f a && g a) :=
  Rep.comp (f := fun a => (f a, g a)) (g := fun p : Bool × Bool => p.1 && p.2)
    (Rep.pair hf hg) rep_band_aux

theorem rep_tabValid : Rep tabValid := by
  have hF1 : Rep (field true false) := Rep.of_list (polyField _ _)
  have hF2 : Rep (field false true) := Rep.of_list (polyField _ _)
  have p1 : Rep fun x : List Bool => (undelimit x).isSome := Rep.of_list polyUndelimitIsSome
  have hUB : Rep fun y : List Bool => (undelimitBlocks y).isSome :=
    Rep.of_list polyUndelimitBlocksIsSome
  have p2 : Rep fun x : List Bool => (undelimitBlocks (field true false x)).isSome :=
    Rep.comp (f := field true false) (g := fun y : List Bool => (undelimitBlocks y).isSome) hF1 hUB
  have p3 : Rep fun x : List Bool => (undelimitBlocks (field false true x)).isSome :=
    Rep.comp (f := field false true) (g := fun y : List Bool => (undelimitBlocks y).isSome) hF2 hUB
  have p4 : Rep fun x : List Bool => !(field true false x).isEmpty :=
    Rep.comp (f := field true false) (g := fun y : List Bool => !y.isEmpty) hF1
      (Rep.comp (f := fun y : List Bool => y.isEmpty) (g := fun b : Bool => !b) Rep.isEmpty
        rep_bnot)
  have hBC : Rep fun y : List Bool => (badCanon y).isEmpty :=
    Rep.comp (f := badCanon) (g := fun z : List Bool => z.isEmpty) (Rep.of_list (polyBlocks _ _ _))
      Rep.isEmpty
  have p5 : Rep fun x : List Bool => (badCanon (field true false x)).isEmpty :=
    Rep.comp (f := field true false) (g := fun y : List Bool => (badCanon y).isEmpty) hF1 hBC
  have p6 : Rep fun x : List Bool => (badCanon (field false true x)).isEmpty :=
    Rep.comp (f := field false true) (g := fun y : List Bool => (badCanon y).isEmpty) hF2 hBC
  have hm1 : Rep fun x : List Bool => marks [true] (field false true (field true false x)) :=
    Rep.comp (f := field true false) (g := fun y => marks [true] (field false true y)) hF1
      (Rep.comp (f := field false true) (g := marks [true]) hF2
        (Rep.of_list (polyBlocks _ _ _)))
  have hm2 : Rep fun x : List Bool => marks [true] (field false true x) :=
    Rep.comp (f := field false true) (g := marks [true]) hF2 (Rep.of_list (polyBlocks _ _ _))
  have p7 : Rep fun x : List Bool => (cmpBits (marks [true] (field false true (field true false x)))
      (marks [true] (field false true x))).2 :=
    Rep.comp (f := fun x : List Bool => (marks [true] (field false true (field true false x)),
        marks [true] (field false true x)))
      (g := fun p : List Bool × List Bool => (cmpBits p.1 p.2).2) (Rep.pair hm1 hm2)
      (Rep.comp (f := fun p : List Bool × List Bool => cmpBits p.1 p.2)
        (g := fun q : Bool × Bool => q.2) Rep.cmpBits Rep.snd)
  exact Rep.band' (Rep.band' (Rep.band' (Rep.band' (Rep.band' (Rep.band' p1 p2) p3) p4) p5) p6) p7

end Cslib.Bioinformatics.Motifs.PWM
