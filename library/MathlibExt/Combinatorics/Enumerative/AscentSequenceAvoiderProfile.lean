/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Range
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93

/-!
# Profiles of ascent sequences that avoid patterns of length three

The *profile* of a nonempty ascent sequence lists, in increasing order, the values that matter for
the letters to come if some patterns of length three are forbidden: the letters that can no longer
be used, and the usable values, with two flags that say whether the value already occurs and
whether it is larger than the last letter. The function `upd` gives the state after one more
letter, and `paths F n s` is the number of ways to append `n` letters from the state `s`.

* `ncard_ascentAvoiders`: the number of ascent sequences of length `n + 1` that avoid a set of
  patterns of length three is the number of paths of length `n` from the state of the word `0`.
* `paths_squash`: merging neighbouring letters that can no longer be used does not change the
  number of paths.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.RascalNumbersWanted (IsAscentSeq wordAscents)

namespace AscentProfile

open List
open weakAscent_wilf_class93 (contains_triple pair_append triple_append)

@[expose] public section

-- Which of the thirteen patterns of length three are forbidden.
structure Flags where
  (p000 p001 p010 p011 p012 p021 p100 p101 p102 p110 p120 p201 p210 : Bool)
deriving DecidableEq

-- The patterns of length three that belong to `P`.
def flagsOf (P : Finset (List ℕ)) : Flags where
  p000 := decide ([0, 0, 0] ∈ P)
  p001 := decide ([0, 0, 1] ∈ P)
  p010 := decide ([0, 1, 0] ∈ P)
  p011 := decide ([0, 1, 1] ∈ P)
  p012 := decide ([0, 1, 2] ∈ P)
  p021 := decide ([0, 2, 1] ∈ P)
  p100 := decide ([1, 0, 0] ∈ P)
  p101 := decide ([1, 0, 1] ∈ P)
  p102 := decide ([1, 0, 2] ∈ P)
  p110 := decide ([1, 1, 0] ∈ P)
  p120 := decide ([1, 2, 0] ∈ P)
  p201 := decide ([2, 0, 1] ∈ P)
  p210 := decide ([2, 1, 0] ∈ P)

-- A value that still matters: `dead` is a letter of the word that can no longer be used, and
-- `site u a` is a value that can be the next letter, where `u` says whether it already occurs and
-- `a` whether it is larger than the last letter.
inductive Sym where
  | dead : Sym
  | site : Bool → Bool → Sym
deriving DecidableEq

-- Whether some symbol of the list is a letter of the word.
def anyUsed : List Sym → Bool
  | [] => false
  | .dead :: _ => true
  | .site u _ :: l => u || anyUsed l

-- Whether a usable value below the new letter becomes unusable. Here `xu` says whether the new
-- letter already occurs, `ab` whether some letter above it does, `u` whether the value occurs, and
-- `b` and `c` whether some letter below it, or between it and the new letter, does.
def killBelow (F : Flags) (xu ab u b c : Bool) : Bool :=
  (F.p110 && xu) || (F.p210 && ab) || (F.p010 && u) || (F.p021 && b) || (F.p120 && c)

-- Whether a usable value above the new letter becomes unusable. Here `xu` says whether the new
-- letter already occurs, `bl` whether some letter below it does, `u` whether the value occurs, and
-- `b` and `c` whether some letter between the new letter and the value, or above the value, does.
def killAbove (F : Flags) (xu bl u b c : Bool) : Bool :=
  (F.p001 && xu) || (F.p012 && bl) || (F.p101 && u) || (F.p102 && b) || (F.p201 && c)

-- Update the symbols on one side of the new letter; `a` says whether they lie above it. A usable
-- value that becomes unusable disappears unless it is a letter of the word.
def sweep (kill : Bool → Bool → Bool → Bool) (a : Bool) : Bool → List Sym → List Sym
  | _, [] => []
  | _, .dead :: l => .dead :: sweep kill a true l
  | b, .site u _ :: l =>
    if kill u b (anyUsed l) then
      if u then .dead :: sweep kill a true l else sweep kill a b l
    else .site u a :: sweep kill a (b || u) l

-- A state is a profile together with a flag that says whether the largest value allowed by the
-- number of ascents can be used. This is the state after the letter `site u a`, which has the
-- symbols `l` below it and `r` above it.
def upd (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym) :
    Bool × List Sym :=
  (op && !((F.p001 && u) || (F.p012 && anyUsed l) || (F.p102 && anyUsed r)),
    sweep (killBelow F u (anyUsed r)) false false l ++
      (if (F.p000 && u) || (F.p011 && anyUsed l) || (F.p100 && anyUsed r) then .dead
        else .site true false) ::
      (sweep (killAbove F u (anyUsed l)) true false r ++
        if a && (op && !((F.p001 && u) || (F.p012 && anyUsed l) || (F.p102 && anyUsed r))) then
          [.site false true] else []))

-- The states reached by using one site of the second list as the next letter, with the first list
-- below it.
def kids (F : Flags) (op : Bool) : List Sym → List Sym → List (Bool × List Sym)
  | _, [] => []
  | l, .dead :: r => kids F op (l ++ [.dead]) r
  | l, .site u a :: r => upd F op l u a r :: kids F op (l ++ [.site u a]) r

-- The number of ways to append `n` letters from a given state.
def paths (F : Flags) : ℕ → Bool × List Sym → ℕ
  | 0, _ => 1
  | n + 1, s => ((kids F s.1 [] s.2).map (paths F n)).sum

-- The state of the word `0`.
def start : Bool × List Sym := (true, [.site true false, .site false true])

-- Merge neighbouring dead symbols; the first argument says whether the previous symbol is dead.
def squash : Bool → List Sym → List Sym
  | _, [] => []
  | true, .dead :: l => squash true l
  | false, .dead :: l => .dead :: squash true l
  | _, .site u a :: l => .site u a :: squash false l

end

/-! ### Forbidden triples -/

-- The word `abc` is an occurrence of a forbidden pattern.
private def Flags.Bad (F : Flags) (a b c : ℕ) : Prop :=
  (F.p000 = true ∧ a = b ∧ b = c) ∨ (F.p001 = true ∧ a = b ∧ b < c) ∨
  (F.p010 = true ∧ a < b ∧ c = a) ∨ (F.p011 = true ∧ a < b ∧ b = c) ∨
  (F.p012 = true ∧ a < b ∧ b < c) ∨ (F.p021 = true ∧ a < c ∧ c < b) ∨
  (F.p100 = true ∧ b < a ∧ b = c) ∨ (F.p101 = true ∧ b < a ∧ c = a) ∨
  (F.p102 = true ∧ b < a ∧ a < c) ∨ (F.p110 = true ∧ a = b ∧ c < b) ∨
  (F.p120 = true ∧ c < a ∧ a < b) ∨ (F.p201 = true ∧ b < c ∧ c < a) ∨
  (F.p210 = true ∧ c < b ∧ b < a)

-- The value `v` can be appended to `w` without creating a forbidden pattern.
private def Ok (F : Flags) (w : List ℕ) (v : ℕ) : Prop :=
  ∀ a b, [a, b] <+ w → ¬ F.Bad a b v

-- No three letters of `w` form a forbidden pattern.
private def Avoids (F : Flags) (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ w → ¬ F.Bad a b c

private theorem pair_concat {a b x : ℕ} {w : List ℕ} :
    [a, b] <+ w ++ [x] ↔ [a, b] <+ w ∨ (a ∈ w ∧ b = x) := by
  simp [pair_append]

private theorem triple_concat {a b c x : ℕ} {w : List ℕ} :
    [a, b, c] <+ w ++ [x] ↔ [a, b, c] <+ w ∨ ([a, b] <+ w ∧ c = x) := by
  simp [triple_append]

private theorem ok_concat {F : Flags} {w : List ℕ} {x v : ℕ} :
    Ok F (w ++ [x]) v ↔ Ok F w v ∧ ¬ ∃ a ∈ w, F.Bad a x v := by
  simp only [Ok, pair_concat]
  grind

private theorem avoids_concat {F : Flags} {w : List ℕ} {x : ℕ} :
    Avoids F (w ++ [x]) ↔ Avoids F w ∧ Ok F w x := by
  simp only [Avoids, Ok, triple_concat]
  grind

-- For a value above all letters, only the patterns with a strictly largest last letter matter.
private theorem ok_top {F : Flags} {w : List ℕ} {v v' : ℕ} (hv : ∀ a ∈ w, a < v)
    (hv' : ∀ a ∈ w, a < v') (h : Ok F w v) : Ok F w v' := by
  intro a b hab hbad
  refine h a b hab ?_
  have ha := hab.subset (show a ∈ [a, b] by simp)
  have hb := hab.subset (show b ∈ [a, b] by simp)
  have := hv a ha; have := hv b hb; have := hv' a ha; have := hv' b hb
  simp only [Flags.Bad] at hbad ⊢
  grind (splits := 40)

-- Which triples with middle letter `x` and first letter in `w` are forbidden, according to the
-- position of the last letter.
private theorem bad_below {F : Flags} {w : List ℕ} {x v : ℕ} (hv : v < x) :
    (∃ a ∈ w, F.Bad a x v) ↔ ((((F.p110 = true ∧ x ∈ w) ∨ F.p210 = true ∧ ∃ a ∈ w, x < a) ∨
      F.p010 = true ∧ v ∈ w) ∨ F.p021 = true ∧ ∃ a ∈ w, a < v) ∨
        F.p120 = true ∧ ∃ a ∈ w, v < a ∧ a < x := by
  simp only [Flags.Bad]
  grind (splits := 40)

private theorem bad_above {F : Flags} {w : List ℕ} {x v : ℕ} (hv : x < v) :
    (∃ a ∈ w, F.Bad a x v) ↔ ((((F.p001 = true ∧ x ∈ w) ∨ F.p012 = true ∧ ∃ a ∈ w, a < x) ∨
      F.p101 = true ∧ v ∈ w) ∨ F.p102 = true ∧ ∃ a ∈ w, x < a ∧ a < v) ∨
        F.p201 = true ∧ ∃ a ∈ w, v < a := by
  simp only [Flags.Bad]
  grind (splits := 40)

private theorem bad_same {F : Flags} {w : List ℕ} {x : ℕ} :
    (∃ a ∈ w, F.Bad a x x) ↔ ((F.p000 = true ∧ x ∈ w) ∨ F.p011 = true ∧ ∃ a ∈ w, a < x) ∨
      F.p100 = true ∧ ∃ a ∈ w, x < a := by
  simp only [Flags.Bad]
  grind (splits := 40)

private theorem bad_top {F : Flags} {w : List ℕ} {x v : ℕ} (hw : ∀ a ∈ w, a < v) (hv : x < v) :
    (∃ a ∈ w, F.Bad a x v) ↔ ((F.p001 = true ∧ x ∈ w) ∨ F.p012 = true ∧ ∃ a ∈ w, a < x) ∨
      F.p102 = true ∧ ∃ a ∈ w, x < a := by
  simp only [Flags.Bad]
  grind (splits := 40)

/-! ### The state of a word -/

open Classical in
-- The symbol of the value `v`, if it matters.
private noncomputable def symOf (F : Flags) (w : List ℕ) (v : ℕ) : Option Sym :=
  if Ok F w v then some (.site (decide (v ∈ w)) (decide (w.getLastD 0 < v)))
  else if v ∈ w then some .dead else none

private theorem anyUsed_iff {F : Flags} {w : List ℕ} (L : List ℕ) :
    anyUsed (L.filterMap (symOf F w)) = true ↔ ∃ v ∈ L, v ∈ w := by
  induction L with
  | nil => simp [anyUsed]
  | cons v L ih =>
    rw [filterMap_cons]
    by_cases h : Ok F w v <;> by_cases hv : v ∈ w <;> simp [symOf, h, hv, anyUsed, ih]

-- The update of the symbols of an interval of values on one side of the new letter `x`.
private theorem sweep_eq {F : Flags} {w : List ℕ} {x lo hi : ℕ} {a : Bool}
    {kill : Bool → Bool → Bool → Bool} (hside : ∀ v, lo ≤ v → v < hi → v ≠ x ∧ (x < v ↔ a = true))
    (hkill : ∀ v u b c, lo ≤ v → v < hi → (u = true ↔ v ∈ w) →
      (b = true ↔ ∃ a ∈ w, lo ≤ a ∧ a < v) → (c = true ↔ ∃ a ∈ w, v < a ∧ a < hi) →
      (kill u b c = true ↔ ∃ a ∈ w, F.Bad a x v)) :
    ∀ (m s : ℕ) (b : Bool), lo ≤ s → s + m = hi → (b = true ↔ ∃ a ∈ w, lo ≤ a ∧ a < s) →
      sweep kill a b ((range' s m).filterMap (symOf F w)) =
        (range' s m).filterMap (symOf F (w ++ [x])) := by
  intro m
  induction m with
  | zero => intros; simp [sweep]
  | succ m ih =>
    intro s b hs hm hb
    obtain ⟨hne, hx⟩ := hside s hs (by omega)
    have hused : anyUsed ((range' (s + 1) m).filterMap (symOf F w)) = true ↔
        ∃ a ∈ w, s < a ∧ a < hi := by
      rw [anyUsed_iff]
      simp only [mem_range'_1]
      grind
    have hcond := hkill s (decide (s ∈ w)) b _ hs (by omega) (by simp) hb hused
    have ht (h : s ∈ w) := ih (s + 1) true (by omega) (by omega) (by grind)
    have hf (h : s ∉ w) := ih (s + 1) b (by omega) (by omega) (by grind)
    have hu := ih (s + 1) (b || decide (s ∈ w)) (by omega) (by omega) (by grind)
    rw [range'_succ, filterMap_cons, filterMap_cons]
    by_cases hok : Ok F w s
    · have h1 : symOf F w s = some (.site (decide (s ∈ w)) (decide (w.getLastD 0 < s))) := by
        simp [symOf, hok]
      rw [h1]
      simp only [sweep]
      by_cases hB : ∃ a ∈ w, F.Bad a x s
      · have h2 : ¬ Ok F (w ++ [x]) s := fun h => (ok_concat.mp h).2 hB
        rw [ite_eq_left (hcond.mpr hB)]
        by_cases hsw : s ∈ w
        · simp [symOf, h2, hsw, ht]
        · simp [symOf, h2, hsw, hne, hf]
      · have h2 : Ok F (w ++ [x]) s := ok_concat.mpr ⟨hok, hB⟩
        rw [ite_eq_right (fun h => hB (hcond.mp h)), hu]
        simp [symOf, h2, hne, hx]
    · have h2 : ¬ Ok F (w ++ [x]) s := fun h => hok (ok_concat.mp h).1
      by_cases hsw : s ∈ w
      · simp [symOf, hok, h2, hsw, sweep, ht]
      · simp [symOf, hok, h2, hsw, hne, hf]

private theorem wordAscents_concat (w : List ℕ) (hw : w ≠ []) (x : ℕ) :
    wordAscents (w ++ [x]) = wordAscents w + if w.getLastD 0 < x then 1 else 0 := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    cases w with
    | nil => simp [wordAscents]
    | cons b w =>
      have h := ih (by simp)
      simp only [cons_append, wordAscents, getLastD_cons] at h ⊢
      omega

private theorem isAscentSeq_left {u v : List ℕ} (h : IsAscentSeq (u ++ v)) : IsAscentSeq u := by
  refine ⟨fun hp => ?_, fun i hi => ?_⟩
  · have := h.1 (by simp; omega)
    rwa [getElem_append_left hp] at this
  · have := h.2 i (by simp; omega)
    rwa [getElem_append_left hi, take_append_of_le_length hi.le] at this

private theorem isAscentSeq_concat {w : List ℕ} (hw : w ≠ []) {x : ℕ} :
    IsAscentSeq (w ++ [x]) ↔ IsAscentSeq w ∧ x ≤ wordAscents w + 1 := by
  have hlen : 0 < w.length := length_pos_of_ne_nil hw
  refine ⟨fun h => ⟨isAscentSeq_left h, by simpa using h.2 w.length (by simp)⟩, ?_⟩
  rintro ⟨⟨h₀, h⟩, hx⟩
  refine ⟨fun hp => by rw [getElem_append_left hlen]; exact h₀ hlen, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i w.length with hi' | hi'
  · rw [getElem_append_left hi', take_append_of_le_length hi'.le]; exact h i hi'
  · obtain rfl : i = w.length := by simp at hi; omega
    simpa using hx

-- A nonempty ascent sequence, with the bound on its letters that it implies.
private structure Good (w : List ℕ) : Prop where
  ne : w ≠ []
  seq : IsAscentSeq w
  le : ∀ a ∈ w, a ≤ wordAscents w

private theorem Good.concat {w : List ℕ} (hw : Good w) {x : ℕ} (hx : x ≤ wordAscents w + 1) :
    Good (w ++ [x]) := by
  refine ⟨by simp, (isAscentSeq_concat hw.ne).mpr ⟨hw.seq, hx⟩, fun a ha => ?_⟩
  have hlast : w.getLastD 0 ≤ wordAscents w := by
    obtain ⟨v, y, rfl⟩ := eq_nil_or_concat w |>.resolve_left hw.ne
    simpa using hw.le y (by simp)
  rw [wordAscents_concat w hw.ne]
  rcases mem_append.mp ha with h | h
  · have := hw.le a h; omega
  · obtain rfl : a = x := by simpa using h
    split_ifs <;> omega

open Classical in
-- The state of a word: whether its largest allowed value can be used, and its profile.
private noncomputable def stateOf (F : Flags) (w : List ℕ) : Bool × List Sym :=
  (decide (Ok F w (wordAscents w + 1)), (range (wordAscents w + 2)).filterMap (symOf F w))

private theorem upd_eq {F : Flags} {w : List ℕ} (hw : Good w) {x : ℕ}
    (hx : x ≤ wordAscents w + 1) (hok : Ok F w x) :
    upd F (stateOf F w).1 ((range x).filterMap (symOf F w)) (decide (x ∈ w))
        (decide (w.getLastD 0 < x))
        ((range' (x + 1) (wordAscents w + 1 - x)).filterMap (symOf F w)) =
      stateOf F (w ++ [x]) := by
  classical
  have hle := hw.le
  have hgood := hw.concat hx
  have hasc := wordAscents_concat w hw.ne x
  have hbl : anyUsed ((range x).filterMap (symOf F w)) = decide (∃ a ∈ w, a < x) := by
    rw [Bool.eq_iff_iff, anyUsed_iff, decide_eq_true_eq]
    simp only [mem_range, and_comm]
  have hab : anyUsed ((range' (x + 1) (wordAscents w + 1 - x)).filterMap (symOf F w)) =
      decide (∃ a ∈ w, x < a) := by
    rw [Bool.eq_iff_iff, anyUsed_iff, decide_eq_true_eq]
    simp only [mem_range'_1]
    grind
  -- whether the largest value stays available
  have htop : (decide (Ok F w (wordAscents w + 1)) && !((F.p001 && decide (x ∈ w)) ||
      (F.p012 && decide (∃ a ∈ w, a < x)) || (F.p102 && decide (∃ a ∈ w, x < a)))) =
      decide (Ok F (w ++ [x]) (wordAscents (w ++ [x]) + 1)) := by
    have h1 : ∀ a ∈ w, a < wordAscents (w ++ [x]) + 1 := fun a ha =>
      Nat.lt_succ_of_le (hgood.le a (by simp [ha]))
    have h2 : x < wordAscents (w ++ [x]) + 1 := Nat.lt_succ_of_le (hgood.le x (by simp))
    have h3 : ∀ a ∈ w, a < wordAscents w + 1 := fun a ha => Nat.lt_succ_of_le (hle a ha)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ok_concat]
    refine and_congr ⟨ok_top h3 h1, ok_top h1 h3⟩ ?_
    rw [← Bool.not_eq_true, not_iff_not, bad_top h1 h2]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  -- the symbol of the new letter
  have hmid : (if (F.p000 && decide (x ∈ w)) || (F.p011 && decide (∃ a ∈ w, a < x)) ||
      (F.p100 && decide (∃ a ∈ w, x < a)) then Sym.dead else Sym.site true false) ::
        ([] : List Sym) = [x].filterMap (symOf F (w ++ [x])) := by
    have hcond : ((F.p000 && decide (x ∈ w)) || (F.p011 && decide (∃ a ∈ w, a < x)) ||
        (F.p100 && decide (∃ a ∈ w, x < a))) = true ↔ ∃ a ∈ w, F.Bad a x x := by
      rw [bad_same]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hB : ∃ a ∈ w, F.Bad a x x
    · rw [ite_eq_left (hcond.mpr hB)]
      simp [symOf, ok_concat, hB]
    · rw [ite_eq_right (fun h => hB (hcond.mp h))]
      simp [symOf, ok_concat, hB, hok]
  have hbelow : sweep (killBelow F (decide (x ∈ w)) (decide (∃ a ∈ w, x < a))) false false
      ((range' 0 x).filterMap (symOf F w)) = (range' 0 x).filterMap (symOf F (w ++ [x])) := by
    refine sweep_eq (lo := 0) (hi := x) (by simp; omega) (fun v u b c _ hv hu hb hc => ?_) x 0
      false le_rfl (by omega) (by simp)
    rw [bad_below hv]
    simp only [killBelow, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hu, hb, hc,
      Nat.zero_le, true_and]
  have habove : sweep (killAbove F (decide (x ∈ w)) (decide (∃ a ∈ w, a < x))) true false
      ((range' (x + 1) (wordAscents w + 1 - x)).filterMap (symOf F w)) =
        (range' (x + 1) (wordAscents w + 1 - x)).filterMap (symOf F (w ++ [x])) := by
    refine sweep_eq (lo := x + 1) (hi := wordAscents w + 2) (by simp; omega)
      (fun v u b c hv _ hu hb hc => ?_) _ _ false le_rfl (by omega) (by simp)
    have hc' : c = true ↔ ∃ a ∈ w, v < a := by
      rw [hc]; exact ⟨fun ⟨a, h, h'⟩ => ⟨a, h, h'.1⟩, fun ⟨a, h, h'⟩ => ⟨a, h, h', by grind⟩⟩
    rw [bad_above hv]
    simp only [killAbove, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hu, hb, hc',
      Nat.succ_le_iff]
  rw [← range_eq_range'] at hbelow
  -- the values of the new state
  have hsplit : range (wordAscents (w ++ [x]) + 2) =
      range x ++ [x] ++ range' (x + 1) (wordAscents w + 1 - x) ++
        if w.getLastD 0 < x then [wordAscents w + 2] else [] := by
    have h1 : range (wordAscents w + 2) = range x ++ [x] ++
        range' (x + 1) (wordAscents w + 1 - x) := by
      rw [← range_succ, range_eq_range', range_eq_range',
        show range' (x + 1) (wordAscents w + 1 - x) =
          range' (0 + 1 * (x + 1)) (wordAscents w + 1 - x) by simp, range'_append]
      congr 1; omega
    rw [hasc]
    split_ifs
    · rw [show wordAscents w + 1 + 2 = (wordAscents w + 2) + 1 by omega, range_succ, h1]
    · rw [Nat.add_zero, h1, append_nil]
  unfold stateOf upd
  dsimp only
  rw [hbl, hab, htop]
  refine Prod.ext rfl ?_
  dsimp only
  rw [hbelow, habove, hsplit, filterMap_append, filterMap_append, filterMap_append, ← hmid]
  simp only [append_assoc, cons_append, nil_append]
  congr 3
  by_cases hlast : w.getLastD 0 < x
  · have hnotin : wordAscents w + 2 ∉ w ++ [x] := by grind
    have hval : wordAscents (w ++ [x]) + 1 = wordAscents w + 2 := by
      rw [hasc, ite_eq_left hlast]
    rw [hval, ite_eq_left hlast, decide_eq_true hlast, Bool.true_and]
    have hlt : x < wordAscents w + 2 := by omega
    by_cases hv : Ok F (w ++ [x]) (wordAscents w + 2) <;>
      simp [symOf, hv, hlt, hnotin]
  · rw [ite_eq_right hlast, decide_eq_false hlast, Bool.false_and]
    simp

-- The states reached from the state of `w` are those of the words obtained by appending an allowed
-- letter; here `A` and `B` list the values already passed and still to be tried.
private theorem sum_kids_eq {F : Flags} {w : List ℕ} (hw : Good w) (g : Bool × List Sym → ℕ) :
    ∀ B A : List ℕ, A ++ B = range (wordAscents w + 2) →
      ((kids F (stateOf F w).1 (A.filterMap (symOf F w)) (B.filterMap (symOf F w))).map g).sum =
        (B.map fun x => open Classical in
          if Ok F w x then g (stateOf F (w ++ [x])) else 0).sum := by
  classical
  intro B
  induction B with
  | nil => intro A _; simp [kids]
  | cons x B ih =>
    intro A hAB
    have hAB' : A ++ [x] ++ B = range (wordAscents w + 2) := by simpa using hAB
    have hlen := congrArg length hAB
    simp only [length_append, length_cons, length_range] at hlen
    have hx : x = A.length := by
      have h : (A ++ x :: B)[A.length]? = some x := by simp
      rw [hAB, getElem?_range (by omega)] at h
      simpa using h.symm
    have hA : A = range x := by
      have h : (A ++ x :: B).take A.length = A := by simp
      rw [hAB, take_range, ← hx, min_eq_left (by omega)] at h
      exact h.symm
    have hB : B = range' (x + 1) (wordAscents w + 1 - x) := by
      have h : (A ++ [x] ++ B).drop (A.length + 1) = B := by
        rw [show A.length + 1 = (A ++ [x]).length by simp, drop_left]
      rw [hAB', range_eq_range', drop_range'] at h
      rw [← h, ← hx]
      congr 1 <;> omega
    have hih := ih (A ++ [x]) hAB'
    rw [filterMap_append] at hih
    rw [filterMap_cons, map_cons, sum_cons, ← hih]
    by_cases hok : Ok F w x
    · have hs : symOf F w x = some (.site (decide (x ∈ w)) (decide (w.getLastD 0 < x))) := by
        rw [symOf, ite_eq_left hok]
      simp only [hs, ite_eq_left hok, filterMap_cons, filterMap_nil, kids, map_cons, sum_cons]
      rw [hA, hB, upd_eq hw (by omega) hok]
    · by_cases hxw : x ∈ w <;> simp [symOf, hok, hxw, kids]

/-! ### Extensions of a word -/

open Classical in
-- The words of length `n` that extend `w` to an ascent sequence without forbidden patterns, built
-- letter by letter.
private noncomputable def extensions (F : Flags) : ℕ → List ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | n + 1, w => ((Finset.range (wordAscents w + 2)).filter (Ok F w)).biUnion fun x =>
      (extensions F n (w ++ [x])).image (x :: ·)

private theorem card_extensions {F : Flags} : ∀ (n : ℕ) {w : List ℕ}, Good w →
    (extensions F n w).card = paths F n (stateOf F w) := by
  classical
  intro n
  induction n with
  | zero => intro w _; simp [extensions, paths]
  | succ n ih =>
    intro w hw
    rw [extensions, Finset.card_biUnion]
    · rw [paths, show (stateOf F w).2 = (range (wordAscents w + 2)).filterMap (symOf F w) from rfl,
        ← filterMap_nil (f := symOf F w), sum_kids_eq hw _ (range (wordAscents w + 2)) [] rfl,
        Finset.sum_filter]
      refine (Finset.sum_congr rfl fun x hx => ?_).trans
        (rfl : ∑ x ∈ Finset.range (wordAscents w + 2), _ = ((range (wordAscents w + 2)).map _).sum)
      split_ifs
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ih (hw.concat (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)))]
      · rfl
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu hu'
      simp only [Finset.mem_image] at hu hu'
      obtain ⟨a, _, rfl⟩ := hu
      obtain ⟨b, _, h⟩ := hu'
      exact hxy (List.cons.inj h).1.symm

private theorem mem_extensions {F : Flags} : ∀ (n : ℕ) {w : List ℕ}, Good w → Avoids F w →
    ∀ u, u ∈ extensions F n w ↔ u.length = n ∧ IsAscentSeq (w ++ u) ∧ Avoids F (w ++ u) := by
  classical
  intro n
  induction n with
  | zero =>
    intro w hw ha u
    simp only [extensions, Finset.mem_singleton, length_eq_zero_iff]
    exact ⟨by rintro rfl; simpa using ⟨hw.seq, ha⟩, fun h => h.1⟩
  | succ n ih =>
    intro w hw ha u
    simp only [extensions, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨hx, hok⟩, v, hv, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (ih (hw.concat (Nat.lt_succ_iff.mp hx))
        (avoids_concat.mpr ⟨ha, hok⟩) v).mp hv
      exact ⟨by simp [h1], by simpa using h2, by simpa using h3⟩
    · rintro ⟨h1, h2, h3⟩
      match u, h1 with
      | x :: v, h1 =>
        rw [show w ++ x :: v = w ++ [x] ++ v by simp] at h2 h3
        have hx := ((isAscentSeq_concat hw.ne).mp (isAscentSeq_left h2)).2
        have hok : Ok F w x := (avoids_concat.mp fun a b c h =>
          h3 a b c (h.trans (sublist_append_left _ _))).2
        exact ⟨x, ⟨Nat.lt_succ_of_le hx, hok⟩, v, (ih (hw.concat hx)
          (avoids_concat.mpr ⟨ha, hok⟩) v).mpr ⟨by simpa using h1, h2, h3⟩, rfl⟩

private theorem avoids_iff {P : Finset (List ℕ)} (hP : P ⊆ lengthThreePatterns) (w : List ℕ) :
    (∀ p ∈ P, ¬ ContainsPattern w p) ↔ Avoids (flagsOf P) w := by
  constructor
  · intro h a b c hs hbad
    simp only [Flags.Bad, flagsOf, decide_eq_true_eq] at hbad
    rcases hbad with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
      exact h _ h'.1 ((contains_triple _ _ _ _).mpr ⟨a, b, c, hs, by omega⟩)
  · intro h p hp hc
    have hmem := hP hp
    simp only [lengthThreePatterns, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      obtain ⟨a, b, c, hs, ho⟩ := (contains_triple _ _ _ _).mp hc <;>
      refine h a b c hs ?_ <;>
      simp only [Flags.Bad, flagsOf, hp, decide_true, true_and] <;> omega

-- For a set `P` of patterns of length three, the number of ascent sequences of length `n + 1` that
-- avoid `P` is the number of paths of length `n` from the state of the word `0`.
public theorem ncard_ascentAvoiders {P : Finset (List ℕ)} (hP : P ⊆ lengthThreePatterns)
    (n : ℕ) : (ascentAvoiders P (n + 1)).ncard = paths (flagsOf P) n start := by
  classical
  have hshort {l : List ℕ} (h : 1 < l.length) : ¬ l <+ [0] := fun h' => by
    have := h'.length_le
    simp only [length_singleton] at this
    omega
  have hgood : Good [0] := by
    refine ⟨by simp, ⟨fun _ => rfl, fun i hi => ?_⟩, fun a ha => ?_⟩
    · obtain rfl : i = 0 := by simpa using hi
      simp
    · simp_all
  have hav : Avoids (flagsOf P) [0] := fun a b c h => (hshort (by simp) h).elim
  have hstate : stateOf (flagsOf P) [0] = start := by
    have hok (v : ℕ) : Ok (flagsOf P) [0] v := fun a b h => (hshort (by simp) h).elim
    simp [stateOf, start, hok, symOf, wordAscents, range_succ]
  have hset : ascentAvoiders P (n + 1) =
      ((extensions (flagsOf P) n [0]).image (0 :: ·) : Finset (List ℕ)) := by
    ext w
    rw [Finset.mem_coe, Finset.mem_image]
    change (w.length = n + 1 ∧ IsAscentSeq w ∧ _) ↔ _
    rw [avoids_iff hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      match w, h1 with
      | x :: v, h1 =>
        obtain rfl : x = 0 := h2.1 (by simp)
        exact ⟨v, (mem_extensions n hgood hav v).mpr ⟨by simpa using h1, h2, h3⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (mem_extensions n hgood hav v).mp hv
      exact ⟨by simp [h1], h2, h3⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun _ _ h => (List.cons.inj h).2), card_extensions n hgood, hstate]

/-! ### Merging neighbouring dead symbols -/

-- The second list arises from the first by merging some neighbouring dead symbols.
private inductive Merge : List Sym → List Sym → Prop
  | nil : Merge [] []
  | cons (x : Sym) {l l' : List Sym} : Merge l l' → Merge (x :: l) (x :: l')
  | dup {l l' : List Sym} : Merge (.dead :: l) l' → Merge (.dead :: .dead :: l) l'

private theorem Merge.refl : ∀ l : List Sym, Merge l l
  | [] => .nil
  | x :: l => .cons x (Merge.refl l)

private theorem Merge.append {l l' r r' : List Sym} (h : Merge l l') (h' : Merge r r') :
    Merge (l ++ r) (l' ++ r') := by
  induction h with
  | nil => exact h'
  | cons x _ ih => exact .cons x ih
  | dup _ ih => exact .dup ih

private theorem Merge.anyUsed_eq {l l' : List Sym} (h : Merge l l') : anyUsed l = anyUsed l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [anyUsed, ih]
  | dup _ ih => rw [← ih]; rfl

private theorem merge_sweep {kill : Bool → Bool → Bool → Bool} {a : Bool} {l l' : List Sym}
    (h : Merge l l') : ∀ b, Merge (sweep kill a b l) (sweep kill a b l') := by
  induction h with
  | nil => exact fun _ => .nil
  | cons x h ih =>
    intro b
    cases x with
    | dead => exact .cons _ (ih true)
    | site u a =>
      simp only [sweep, h.anyUsed_eq]
      split_ifs
      · exact .cons _ (ih true)
      · exact ih b
      · exact .cons _ (ih _)
  | dup _ ih => exact fun b => .dup (ih b)

private theorem merge_paths {F : Flags} : ∀ (n : ℕ) {l l' : List Sym}, Merge l l' → ∀ op : Bool,
    paths F n (op, l) = paths F n (op, l') := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    have hupd {op u a : Bool} {l l' r r' : List Sym} (h : Merge l l') (h' : Merge r r') :
        paths F n (upd F op l u a r) = paths F n (upd F op l' u a r') := by
      unfold upd
      rw [h.anyUsed_eq, h'.anyUsed_eq]
      exact ih ((merge_sweep h _).append
        (.cons _ ((merge_sweep h' _).append (Merge.refl _)))) _
    have left {op : Bool} (r : List Sym) : ∀ {l l' : List Sym}, Merge l l' →
        ((kids F op l r).map (paths F n)).sum = ((kids F op l' r).map (paths F n)).sum := by
      induction r with
      | nil => intros; rfl
      | cons x r ihr =>
        intro l l' h
        cases x with
        | dead => exact ihr (h.append (Merge.refl _))
        | site u a =>
          simp only [kids, map_cons, sum_cons]
          rw [hupd h (Merge.refl r), ihr (h.append (Merge.refl _))]
    have right {op : Bool} {r r' : List Sym} (h : Merge r r') : ∀ l : List Sym,
        ((kids F op l r).map (paths F n)).sum = ((kids F op l r').map (paths F n)).sum := by
      induction h with
      | nil => intros; rfl
      | cons x h ihr =>
        intro l
        cases x with
        | dead => exact ihr _
        | site u a =>
          simp only [kids, map_cons, sum_cons]
          rw [hupd (Merge.refl l) h, ihr]
      | dup h ihr =>
        intro l
        rw [← ihr l]
        simp only [kids]
        refine left _ ?_
        rw [append_assoc]
        exact (Merge.refl l).append (.dup (Merge.refl _))
    exact fun {_ _} h op => right h []

private theorem merge_squash : ∀ l : List Sym, Merge l (squash false l) ∧
    Merge (.dead :: l) (.dead :: squash true l)
  | [] => ⟨.nil, .cons _ .nil⟩
  | .dead :: l => ⟨(merge_squash l).2, .dup (merge_squash l).2⟩
  | .site _ _ :: l => ⟨.cons _ (merge_squash l).1, .cons _ (.cons _ (merge_squash l).1)⟩

-- Merging neighbouring dead symbols does not change the number of paths.
public theorem paths_squash (F : Flags) (n : ℕ) (op : Bool) (l : List Sym) :
    paths F n (op, squash false l) = paths F n (op, l) :=
  (merge_paths n (merge_squash l).1 op).symm

end AscentProfile
end MetaMathlibExt
