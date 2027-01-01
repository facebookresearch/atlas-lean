/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfile
import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93

/-!
# Profiles of weak ascent sequences that avoid patterns of length three

The profile of a nonempty weak ascent sequence lists, in increasing order, the values that matter
for the letters to come if some patterns of length three are forbidden. The symbols are those of
`AscentSequenceAvoiderProfile`, except that the second flag of a usable value says whether the
value is at least the last letter.

* `ncard_weakAscentAvoiders`: the number of weak ascent sequences of length `n + 1` that avoid a
  set of patterns of length three is the number of paths of length `n` from the state of the
  word `0`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags flagsOf Sym anyUsed killBelow killAbove sweep)
open weakAscent_wilf_class93 (contains_triple pair_append triple_append)

@[expose] public section

-- A letter of the word, which can be used again or not.
def letter (u a : Bool) : Sym := if u then .site true a else .dead

-- Whether the largest value that the number of weak ascents allows is usable after a letter with
-- the symbols `l` below it and `r` above it. This value is above all letters.
def topUsable (F : Flags) (op u : Bool) (l r : List Sym) : Bool :=
  op && !killAbove F u (anyUsed l) false (anyUsed r) false

-- Whether the letter itself can be used again.
def reusable (F : Flags) (u : Bool) (l r : List Sym) : Bool :=
  !(F.p000 && u || F.p011 && anyUsed l || F.p100 && anyUsed r)

-- The state after the letter `site u a`, which has the symbols `l` below it and `r` above it. The
-- first component says whether the largest value allowed by the number of weak ascents is usable.
-- Unlike in `AscentProfile.upd`, the letter itself is marked as at least the last letter, because
-- repeating it is a weak ascent.
def upd (F : Flags) (op : Bool) (l : List Sym) (u a : Bool) (r : List Sym) : Bool × List Sym :=
  (topUsable F op u l r, sweep (killBelow F u (anyUsed r)) false false l ++
    letter (reusable F u l r) true :: (sweep (killAbove F u (anyUsed l)) true false r ++
      if a && topUsable F op u l r then [.site false true] else []))

-- The ways to choose a usable value of a profile, with the symbols below and above it.
def splits : List Sym → List (List Sym × (Bool × Bool) × List Sym)
  | [] => []
  | .dead :: l => (splits l).map fun s => (.dead :: s.1, s.2)
  | .site u a :: l => ([], (u, a), l) :: (splits l).map fun s => (.site u a :: s.1, s.2)

-- The states reached by using one site of the second list as the next letter, with the first list
-- below it.
def kids (F : Flags) (op : Bool) (l r : List Sym) : List (Bool × List Sym) :=
  (splits r).map fun s => upd F op (l ++ s.1) s.2.1.1 s.2.1.2 s.2.2

-- The sum of the weights `w` of the ends of all walks with `n` steps from a state, if `next` lists
-- the states after one step.
def walks {α : Type} (next : α → List α) (w : α → ℕ) : ℕ → α → ℕ
  | 0, s => w s
  | n + 1, s => ((next s).map (walks next w n)).sum

-- The number of ways to append `n` letters from a given state.
def paths (F : Flags) : ℕ → Bool × List Sym → ℕ :=
  walks (fun s => kids F s.1 [] s.2) fun _ => 1

-- The state of the word `0`.
def start : Bool × List Sym := (true, [.site true true, .site false true])

-- The flags of the patterns with the listed decimal codes, such as `21` for `021`.
@[simps] def forbid (l : List ℕ) : Flags :=
  ⟨0 ∈ l, 1 ∈ l, 10 ∈ l, 11 ∈ l, 12 ∈ l, 21 ∈ l, 100 ∈ l, 101 ∈ l, 102 ∈ l, 110 ∈ l, 120 ∈ l,
    201 ∈ l, 210 ∈ l⟩

end

@[simp] public theorem topUsable_eq (F : Flags) (op u : Bool) (l r : List Sym) :
    topUsable F op u l r =
      (op && !(F.p001 && u || F.p012 && anyUsed l || F.p102 && anyUsed r)) := by
  simp [topUsable, killAbove]

@[simp] public theorem reusable_eq (F : Flags) (u : Bool) (l r : List Sym) :
    reusable F u l r = !(F.p000 && u || F.p011 && anyUsed l || F.p100 && anyUsed r) := rfl

@[simp] public theorem kids_nil (F : Flags) (op : Bool) (l : List Sym) : kids F op l [] = [] := rfl

@[simp] public theorem kids_dead (F : Flags) (op : Bool) (l r : List Sym) :
    kids F op l (.dead :: r) = kids F op (l ++ [.dead]) r := by
  simp [kids, splits, Function.comp_def]

@[simp] public theorem kids_site (F : Flags) (op : Bool) (l : List Sym) (u a : Bool)
    (r : List Sym) : kids F op l (.site u a :: r) =
      upd F op l u a r :: kids F op (l ++ [.site u a]) r := by
  simp [kids, splits, Function.comp_def]

public theorem paths_zero (F : Flags) (s : Bool × List Sym) : paths F 0 s = 1 := rfl

public theorem paths_succ (F : Flags) (n : ℕ) (s : Bool × List Sym) :
    paths F (n + 1) s = ((kids F s.1 [] s.2).map (paths F n)).sum := rfl

/-! ### Forbidden triples -/

-- Whether the letters `a`, `b`, `c` form, in this order, an occurrence of a forbidden pattern.
private def forb (F : Flags) (a b c : ℕ) : Bool :=
  if a = b then if c = b then F.p000 else if b < c then F.p001 else F.p110
  else if a < b then
    if c = a then F.p010 else if c = b then F.p011 else if b < c then F.p012
    else if a < c then F.p021 else F.p120
  else if c = b then F.p100 else if c = a then F.p101 else if a < c then F.p102
    else if b < c then F.p201 else F.p210

-- The value `v` can follow the word `w` without completing a forbidden pattern.
private def Fine (F : Flags) (w : List ℕ) (v : ℕ) : Prop :=
  ∀ a b, [a, b] <+ w → forb F a b v = false

private def Avoids (F : Flags) (w : List ℕ) : Prop :=
  ∀ a b c, [a, b, c] <+ w → forb F a b c = false

private theorem fine_append {F : Flags} {w : List ℕ} {x v : ℕ} :
    Fine F (w ++ [x]) v ↔ Fine F w v ∧ ∀ a ∈ w, forb F a x v = false := by
  have h (a b : ℕ) : [a, b] <+ w ++ [x] ↔ [a, b] <+ w ∨ a ∈ w ∧ b = x := by
    simp [pair_append]
  simp only [Fine, h]
  grind

private theorem avoids_append {F : Flags} {w : List ℕ} {x : ℕ} :
    Avoids F (w ++ [x]) ↔ Avoids F w ∧ Fine F w x := by
  have h (a b c : ℕ) : [a, b, c] <+ w ++ [x] ↔ [a, b, c] <+ w ∨ [a, b] <+ w ∧ c = x := by
    simp [triple_append]
  simp only [Avoids, Fine, h]
  grind

private theorem forb_congr {F : Flags} {a b c x y z : ℕ} (h1 : a < b ↔ x < y) (h2 : b < a ↔ y < x)
    (h3 : a < c ↔ x < z) (h4 : c < a ↔ z < x) (h5 : b < c ↔ y < z) (h6 : c < b ↔ z < y) :
    forb F a b c = forb F x y z := by
  have h7 : a = b ↔ x = y := by omega
  have h8 : c = b ↔ z = y := by omega
  have h9 : c = a ↔ z = x := by omega
  simp only [forb, h1, h3, h5, h7, h8, h9]

private theorem avoids_iff {P : Finset (List ℕ)} (hP : P ⊆ lengthThreePatterns) (w : List ℕ) :
    (∀ p ∈ P, ¬ ContainsPattern w p) ↔ Avoids (flagsOf P) w := by
  have hlen : ∀ p ∈ lengthThreePatterns, p.length = 3 := by decide
  constructor
  · intro h a b c hs
    refine Bool.eq_false_iff.mpr fun hf => ?_
    unfold forb flagsOf at hf
    split_ifs at hf <;> exact h _ (of_decide_eq_true hf)
      ((contains_triple _ _ _ _).mpr ⟨a, b, c, hs, by omega⟩)
  · intro h p hp hc
    obtain ⟨x, y, z, rfl⟩ := length_eq_three.mp (hlen p (hP hp))
    obtain ⟨a, b, c, hs, h1, h2, h3, h4, h5, h6⟩ := (contains_triple w x y z).mp hc
    have hf := h a b c hs
    rw [forb_congr h1 h2 h3 h4 h5 h6] at hf
    have hm := hP hp
    simp only [lengthThreePatterns, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      rw [hm] at hp <;> cases hm <;> exact of_decide_eq_false hf hp

/-! ### The symbols on one side of the new letter -/

-- What becomes of a value on one side of the new letter; see `AscentProfile.sweep`.
private def step (kill : Bool → Bool → Bool → Bool) (a b c : Bool) : Option Sym → Option Sym
  | some (.site u _) => if kill u b c then if u then some .dead else none else some (.site u a)
  | s => s

private theorem anyUsed_filterMap {f : ℕ → Option Sym} {used : ℕ → Prop}
    (hf : ∀ v, anyUsed (f v).toList = true ↔ used v) (l : List ℕ) :
    anyUsed (l.filterMap f) = true ↔ ∃ y ∈ l, used y := by
  induction l with
  | nil => simp [anyUsed]
  | cons y l ih =>
    have hy := hf y
    rw [filterMap_cons]
    generalize f y = z at hy ⊢
    rcases z with _ | _ | ⟨u, _⟩ <;> simp [anyUsed, ih] at hy ⊢ <;> grind

private theorem sweep_filterMap (kill : Bool → Bool → Bool → Bool) (a : Bool) (f g : ℕ → Option Sym)
    (used : ℕ → Prop) (hf : ∀ v, anyUsed (f v).toList = true ↔ used v) : ∀ vs : List ℕ,
      vs.Pairwise (· < ·) → ∀ b : Bool, (∀ v ∈ vs, ∀ b' c, (b' = true ↔ b = true ∨ ∃ y ∈ vs, y < v ∧
        used y) → (c = true ↔ ∃ y ∈ vs, v < y ∧ used y) → g v = step kill a b' c (f v)) →
      sweep kill a b (vs.filterMap f) = vs.filterMap g
  | [], _, _, _ => rfl
  | v :: vs, hs, b, h => by
    have hany := anyUsed_filterMap hf
    obtain ⟨hv, hs⟩ := pairwise_cons.mp hs
    have h0 := h v (by simp) b (anyUsed (vs.filterMap f)) (by grind) (by rw [hany]; grind)
    have ih (b' : Bool) (hb : b' = true ↔ b = true ∨ used v) :=
      sweep_filterMap kill a f g used hf vs hs b' fun y hy c d hc hd =>
        h y (by simp [hy]) c d (by grind) (by grind)
    simp only [← hf v] at ih
    rw [filterMap_cons, filterMap_cons, h0]
    generalize f v = z at ih ⊢
    rcases z with _ | _ | ⟨u, a'⟩
    · exact ih b (by simp [anyUsed])
    · simp [step, sweep, ih true (by simp [anyUsed])]
    · have h1 := ih (b || u) (by simp [anyUsed])
      cases u <;> simp only [step, sweep, Bool.or_false, Bool.or_true] at h1 ⊢ <;>
        split_ifs <;> simp_all

/-! ### The state of a word -/

private theorem forb_below {F : Flags} {w : List ℕ} {x v : ℕ} (hv : v < x) :
    killBelow F (decide (x ∈ w)) (decide (∃ a ∈ w, x < a)) (decide (v ∈ w))
      (decide (∃ a ∈ w, a < v)) (decide (∃ a ∈ w, v < a ∧ a < x)) = true ↔
        ∃ a ∈ w, forb F a x v = true := by
  have h (a : ℕ) : forb F a x v = if a = x then F.p110 else if x < a then F.p210 else
      if a = v then F.p010 else if a < v then F.p021 else F.p120 := by grind [forb]
  simp only [killBelow, h, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  grind (splits := 30)

private theorem forb_above {F : Flags} {w : List ℕ} {x v : ℕ} (hv : x < v) :
    killAbove F (decide (x ∈ w)) (decide (∃ a ∈ w, a < x)) (decide (v ∈ w))
      (decide (∃ a ∈ w, x < a ∧ a < v)) (decide (∃ a ∈ w, v < a)) = true ↔
        ∃ a ∈ w, forb F a x v = true := by
  have h (a : ℕ) : forb F a x v = if a = x then F.p001 else if a < x then F.p012 else
      if a = v then F.p101 else if a < v then F.p102 else F.p201 := by grind [forb]
  simp only [killAbove, h, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  grind (splits := 30)

private theorem forb_same {F : Flags} {w : List ℕ} {x : ℕ} :
    (F.p000 && decide (x ∈ w) || F.p011 && decide (∃ a ∈ w, a < x) ||
      F.p100 && decide (∃ a ∈ w, x < a)) = true ↔ ∃ a ∈ w, forb F a x x = true := by
  have h (a : ℕ) : forb F a x x = if a = x then F.p000 else if a < x then F.p011 else F.p100 := by
    grind [forb]
  simp only [h, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  grind (splits := 30)

open Classical in
-- The symbol of the value `v`, if it matters.
private noncomputable def look (F : Flags) (w : List ℕ) (v : ℕ) : Option Sym :=
  if Fine F w v then some (.site (v ∈ w) (w.getLastD 0 ≤ v)) else if v ∈ w then some .dead else none

private theorem anyUsed_look (F : Flags) (w : List ℕ) (v : ℕ) :
    anyUsed (look F w v).toList = true ↔ v ∈ w := by
  by_cases h : Fine F w v <;> by_cases hv : v ∈ w <;> simp [look, h, hv, anyUsed]

private theorem look_append {F : Flags} {w : List ℕ} {x v : ℕ} (hv : v ≠ x)
    {kill : Bool → Bool → Bool → Bool} {b c : Bool}
    (hk : kill (decide (v ∈ w)) b c = true ↔ ∃ a ∈ w, forb F a x v = true) :
    look F (w ++ [x]) v = step kill (decide (x ≤ v)) b c (look F w v) := by
  have h : Fine F (w ++ [x]) v ↔ Fine F w v ∧ ¬ kill (decide (v ∈ w)) b c = true := by
    rw [hk, fine_append]; simp
  by_cases hf : Fine F w v <;> by_cases hw : v ∈ w <;>
    simp only [look, step, h, hf, hw, hv, mem_append, mem_singleton, or_false, true_and,
      false_and, ite_true, ite_false, decide_true, decide_false, getLastD_concat] <;>
    split_ifs <;> simp_all

private theorem wordWeakAscents_append {w : List ℕ} (hw : w ≠ []) (x : ℕ) :
    wordWeakAscents (w ++ [x]) = wordWeakAscents w + if w.getLastD 0 ≤ x then 1 else 0 := by
  obtain ⟨v, y, rfl⟩ := (eq_nil_or_concat w).resolve_left hw
  simp only [concat_eq_append, getLastD_concat]
  induction v with
  | nil => simp [wordWeakAscents]
  | cons a v ih => cases v <;> simp_all [wordWeakAscents, Nat.add_assoc]

private theorem isWeakAscentSeq_iff (w : List ℕ) : IsWeakAscentSeq w ↔
    (∀ a, [a] <+: w → a = 0) ∧ ∀ u x, u ++ [x] <+: w → x ≤ wordWeakAscents u + 1 := by
  refine and_congr ?_ ⟨fun h u x ⟨t, ht⟩ => ?_, fun h i hi => ?_⟩
  · rcases w with _ | ⟨b, w⟩ <;> simp
  · subst ht
    simpa using h u.length (by simp)
  · exact h (w.take i) w[i] ⟨w.drop (i + 1), by simp⟩

-- A nonempty weak ascent sequence whose letters are bounded by its number of weak ascents.
private def Good (w : List ℕ) : Prop :=
  w ≠ [] ∧ IsWeakAscentSeq w ∧ ∀ a ∈ w, a ≤ wordWeakAscents w

private theorem Good.append {w : List ℕ} (hw : Good w) {x : ℕ} (hx : x ≤ wordWeakAscents w + 1) :
    Good (w ++ [x]) := by
  obtain ⟨hne, hseq, hle⟩ := hw
  refine ⟨by simp, ?_, fun a ha => ?_⟩
  · obtain ⟨h1, h2⟩ := (isWeakAscentSeq_iff w).mp hseq
    refine (isWeakAscentSeq_iff _).mpr ⟨fun a ha => ?_, fun u y hu => ?_⟩
    · rcases prefix_concat_iff.mp ha with h | h
      · have := congrArg length h
        exact absurd (length_eq_zero_iff.mp (by simpa using this.symm)) hne
      · exact h1 a h
    · rcases prefix_concat_iff.mp hu with h | h
      · obtain ⟨rfl, h⟩ := append_inj' h rfl
        obtain rfl : y = x := by simpa using h
        exact hx
      · exact h2 u y h
  · have hl : w.getLastD 0 ≤ wordWeakAscents w := by
      obtain ⟨v, y, rfl⟩ := (eq_nil_or_concat w).resolve_left hne
      simpa using hle y (by simp)
    rw [wordWeakAscents_append hne]
    rcases mem_append.mp ha with h | h
    · exact (hle a h).trans (by omega)
    · rw [mem_singleton.mp h]
      split_ifs <;> omega

open Classical in
-- The state of a word: whether its largest allowed value can be used, and its profile.
private noncomputable def state (F : Flags) (w : List ℕ) : Bool × List Sym :=
  (decide (Fine F w (wordWeakAscents w + 1)),
    (range (wordWeakAscents w + 2)).filterMap (look F w))

private theorem fine_congr {F : Flags} {w : List ℕ} {v v' : ℕ}
    (h : ∀ a ∈ w, (a < v ↔ a < v') ∧ (v < a ↔ v' < a)) : Fine F w v ↔ Fine F w v' := by
  refine forall₃_congr fun a b hs => ?_
  obtain ⟨ha, ha'⟩ := h a (hs.subset (by simp))
  obtain ⟨hb, hb'⟩ := h b (hs.subset (by simp))
  rw [forb_congr Iff.rfl Iff.rfl ha ha' hb hb']

private theorem upd_state {F : Flags} {w : List ℕ} (hw : Good w) {x : ℕ}
    (hx : x ≤ wordWeakAscents w + 1) (hok : Fine F w x) :
    upd F (state F w).1 ((range x).filterMap (look F w)) (decide (x ∈ w))
        (decide (w.getLastD 0 ≤ x))
        ((range' (x + 1) (wordWeakAscents w + 1 - x)).filterMap (look F w)) =
      state F (w ++ [x]) := by
  classical
  have hu := anyUsed_look F w
  have hle := hw.2.2
  have hg := (hw.append hx).2.2
  have hasc := wordWeakAscents_append hw.1 x
  have hlow : anyUsed ((range x).filterMap (look F w)) = decide (∃ a ∈ w, a < x) := by
    rw [Bool.eq_iff_iff, anyUsed_filterMap hu, decide_eq_true_eq]
    simp only [mem_range, and_comm]
  have hhigh : anyUsed ((range' (x + 1) (wordWeakAscents w + 1 - x)).filterMap (look F w)) =
      decide (∃ a ∈ w, x < a) := by
    rw [Bool.eq_iff_iff, anyUsed_filterMap hu, decide_eq_true_eq]
    simp only [mem_range'_1]
    exact ⟨fun ⟨a, h, ha⟩ => ⟨a, ha, by omega⟩,
      fun ⟨a, ha, h⟩ => ⟨a, ⟨h, by have := hle a ha; omega⟩, ha⟩⟩
  -- the values above all letters
  have htop (v : ℕ) (hv : ∀ a ∈ w ++ [x], a < v) : Fine F (w ++ [x]) v ↔
      Fine F w (wordWeakAscents w + 1) ∧ ¬ killAbove F (decide (x ∈ w))
        (decide (∃ a ∈ w, a < x)) false (decide (∃ a ∈ w, x < a)) false = true := by
    have h1 (a : ℕ) (ha : a ∈ w) : a < v := hv a (by simp [ha])
    have h2 : (∃ a ∈ w, x < a ∧ a < v) ↔ ∃ a ∈ w, x < a := by grind
    have h3 : ¬ ∃ a ∈ w, v < a := by grind
    have h4 : v ∉ w := fun h => lt_irrefl _ (h1 v h)
    have h := forb_above (F := F) (w := w) (hv x (by simp))
    simp only [h2, h3, h4, decide_false] at h
    rw [fine_append, fine_congr (v' := wordWeakAscents w + 1) fun a ha => by
      have := h1 a ha; have := hle a ha; omega, h]
    simp
  have hbelow : sweep (killBelow F (decide (x ∈ w)) (decide (∃ a ∈ w, x < a))) false false
      ((range x).filterMap (look F w)) = (range x).filterMap (look F (w ++ [x])) := by
    refine sweep_filterMap _ _ _ _ _ hu _ pairwise_lt_range _ fun v hv b c hb hc => ?_
    have hv := mem_range.mp hv
    obtain rfl : b = decide (∃ a ∈ w, a < v) := by
      rw [Bool.eq_iff_iff, hb, decide_eq_true_eq]
      simp only [mem_range]; grind
    obtain rfl : c = decide (∃ a ∈ w, v < a ∧ a < x) := by
      rw [Bool.eq_iff_iff, hc, decide_eq_true_eq]
      simp only [mem_range]; grind
    rw [look_append hv.ne (forb_below hv), decide_eq_false hv.not_ge]
  have habove : sweep (killAbove F (decide (x ∈ w)) (decide (∃ a ∈ w, a < x))) true false
      ((range' (x + 1) (wordWeakAscents w + 1 - x)).filterMap (look F w)) =
        (range' (x + 1) (wordWeakAscents w + 1 - x)).filterMap (look F (w ++ [x])) := by
    refine sweep_filterMap _ _ _ _ _ hu _ pairwise_lt_range' _ fun v hv b c hb hc => ?_
    simp only [mem_range'_1] at hv hb hc
    have hv : x < v := hv.1
    have hmem (a : ℕ) (ha : a ∈ w) (h : x < a) : x + 1 ≤ a ∧
        a < x + 1 + (wordWeakAscents w + 1 - x) := by have := hle a ha; omega
    obtain rfl : b = decide (∃ a ∈ w, x < a ∧ a < v) := by
      rw [Bool.eq_iff_iff, hb, decide_eq_true_eq]; grind
    obtain rfl : c = decide (∃ a ∈ w, v < a) := by
      rw [Bool.eq_iff_iff, hc, decide_eq_true_eq]
      exact ⟨fun ⟨a, _, h, ha⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, hmem a ha (hv.trans h), h, ha⟩⟩
    rw [look_append hv.ne' (forb_above hv), decide_eq_true hv.le]
  have hmid : [letter (!(F.p000 && decide (x ∈ w) || F.p011 && decide (∃ a ∈ w, a < x) ||
      F.p100 && decide (∃ a ∈ w, x < a))) true] = [x].filterMap (look F (w ++ [x])) := by
    have h : Fine F (w ++ [x]) x ↔ ¬ (F.p000 && decide (x ∈ w) ||
        F.p011 && decide (∃ a ∈ w, a < x) || F.p100 && decide (∃ a ∈ w, x < a)) = true := by
      rw [forb_same, fine_append]; simp [hok]
    simp only [filterMap_cons, filterMap_nil, look, h, ite_not, letter]
    split_ifs <;> simp_all
  have hrange : range (wordWeakAscents (w ++ [x]) + 2) = range x ++ ([x] ++
      (range' (x + 1) (wordWeakAscents w + 1 - x) ++
        if w.getLastD 0 ≤ x then [wordWeakAscents w + 2] else [])) := by
    have h : range (wordWeakAscents w + 2) = range x ++ ([x] ++
        range' (x + 1) (wordWeakAscents w + 1 - x)) := by
      have h := range'_append_1 (s := 0) (m := x) (n := wordWeakAscents w + 1 - x + 1)
      rw [Nat.zero_add] at h
      rw [range_eq_range', range_eq_range', singleton_append, ← range'_succ, h]
      congr 1; omega
    rw [hasc]
    split_ifs
    · rw [show wordWeakAscents w + 1 + 2 = wordWeakAscents w + 2 + 1 by omega, range_succ, h]
      simp
    · rw [Nat.add_zero, h, append_nil]
  have hnew : ∀ a ∈ w ++ [x], a < wordWeakAscents (w ++ [x]) + 1 := fun a ha =>
    Nat.lt_succ_of_le (hg a ha)
  have hop : (decide (Fine F w (wordWeakAscents w + 1)) && !killAbove F (decide (x ∈ w))
      (decide (∃ a ∈ w, a < x)) false (decide (∃ a ∈ w, x < a)) false) =
        decide (Fine F (w ++ [x]) (wordWeakAscents (w ++ [x]) + 1)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, htop _ hnew, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.not_eq_true]
  unfold upd topUsable reusable state
  dsimp only
  rw [hlow, hhigh, hbelow, habove, hop, hrange]
  refine Prod.ext rfl ?_
  dsimp only
  rw [filterMap_append, filterMap_append, filterMap_append, ← hmid, singleton_append]
  congr 3
  by_cases hl : w.getLastD 0 ≤ x
  · rw [ite_eq_left hl] at hasc
    rw [hasc] at hnew ⊢
    have h1 : wordWeakAscents w + 2 ∉ w ++ [x] := fun h => lt_irrefl _ (hnew _ h)
    have h2 : (w ++ [x]).getLastD 0 ≤ wordWeakAscents w + 2 := by
      rw [getLastD_concat]; exact (hnew x (by simp)).le
    rw [ite_eq_left hl, decide_eq_true hl, filterMap_cons, filterMap_nil, look,
      decide_eq_false h1, decide_eq_true h2, ite_eq_right h1]
    by_cases h3 : Fine F (w ++ [x]) (wordWeakAscents w + 2) <;> simp [h3]
  · rw [ite_eq_right hl, decide_eq_false hl]
    rfl

/-! ### Extensions of a word -/

-- The words of length `n` that extend `w` to a weak ascent sequence without forbidden patterns.
private def exts (F : Flags) (n : ℕ) (w : List ℕ) : Set (List ℕ) :=
  {u | u.length = n ∧ IsWeakAscentSeq (w ++ u) ∧ Avoids F (w ++ u)}

private theorem cons_mem_exts {F : Flags} {n : ℕ} {w v : List ℕ} {x : ℕ} :
    x :: v ∈ exts F (n + 1) w ↔
      x ≤ wordWeakAscents w + 1 ∧ Fine F w x ∧ v ∈ exts F n (w ++ [x]) := by
  have h : w ++ x :: v = w ++ [x] ++ v := by simp
  simp only [exts, Set.mem_ofPred_eq, length_cons, Nat.add_right_cancel_iff, h]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨((isWeakAscentSeq_iff _).mp h2).2 w x (prefix_append _ v),
    (avoids_append.mp fun a b c hs => h3 a b c (hs.trans (sublist_append_left _ v))).2, h1, h2, h3⟩,
    fun h => h.2.2⟩

private theorem encard_exts {F : Flags} : ∀ (n : ℕ) {w : List ℕ}, Good w → Avoids F w →
    (exts F n w).encard = paths F n (state F w)
  | 0, w, hw, ha => by
    refine .trans (congrArg _ (Set.ext fun u => ?_)) (Set.encard_singleton [])
    rw [Set.mem_singleton_iff, ← length_eq_zero_iff]
    exact ⟨And.left, fun h => ⟨h, by simpa [length_eq_zero_iff.mp h] using ⟨hw.2.1, ha⟩⟩⟩
  | n + 1, w, hw, ha => by
    -- the extensions whose first letter is at least `x`
    have key (k : ℕ) : ∀ x, x + k = wordWeakAscents w + 2 →
        {u ∈ exts F (n + 1) w | x ≤ u.headD 0}.encard = ((kids F (state F w).1
          ((range x).filterMap (look F w)) ((range' x k).filterMap (look F w))).map
            (paths F n)).sum := by
      induction k with
      | zero =>
        intro x hx
        refine Set.encard_eq_zero.mpr (Set.eq_empty_of_forall_notMem fun u ⟨hu, h⟩ => ?_)
        rcases u with _ | ⟨y, v⟩
        · simp [exts] at hu
        · have := (cons_mem_exts.mp hu).1
          simp at h; omega
      | succ k ih =>
        intro x hx
        have ih := ih (x + 1) (by omega)
        have hk : k = wordWeakAscents w + 1 - x := by omega
        rw [range_succ, filterMap_append, filterMap_cons, filterMap_nil] at ih
        rw [range'_succ, filterMap_cons]
        have hunion : {u ∈ exts F (n + 1) w | x ≤ u.headD 0} = {u ∈ exts F (n + 1) w |
            u.headD 0 = x} ∪ {u ∈ exts F (n + 1) w | x + 1 ≤ u.headD 0} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_union, ← and_or_left]
          exact and_congr_right fun _ => by omega
        rw [hunion, Set.encard_union_eq (Set.disjoint_left.mpr fun u h h' => by
          have := h.2; have := h'.2; omega), ih]
        by_cases hf : Fine F w x
        · have hx' : {u ∈ exts F (n + 1) w | u.headD 0 = x} = (x :: ·) '' exts F n (w ++ [x]) := by
            ext u
            rcases u with _ | ⟨y, v⟩
            · simp [exts]
            · simp only [Set.mem_ofPred_eq, cons_mem_exts, headD_cons, Set.mem_image, cons.injEq]
              grind
          have hs : look F w x = some (.site (x ∈ w) (w.getLastD 0 ≤ x)) := by
            simp only [look, ite_eq_left hf]
          rw [hx', (cons_injective).encard_image, encard_exts n (hw.append (by omega))
            (avoids_append.mpr ⟨ha, hf⟩), ← upd_state hw (by omega) hf, ← hk]
          simp [hs]
        · have hx' : {u ∈ exts F (n + 1) w | u.headD 0 = x} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun u ⟨hu, h⟩ => ?_
            rcases u with _ | ⟨y, v⟩
            · simp [exts] at hu
            · obtain rfl : y = x := h
              exact hf (cons_mem_exts.mp hu).2.1
          rw [hx', Set.encard_empty, zero_add]
          by_cases hxw : x ∈ w <;> simp [look, hf, hxw]
    have h := key (wordWeakAscents w + 2) 0 (by omega)
    simpa [paths_succ, state, range_eq_range'] using h

-- For a set `P` of patterns of length three, the number of weak ascent sequences of length `n + 1`
-- that avoid `P` is the number of paths of length `n` from the state of the word `0`.
public theorem ncard_weakAscentAvoiders {P : Finset (List ℕ)} (hP : P ⊆ lengthThreePatterns)
    (n : ℕ) : (weakAscentAvoiders P (n + 1)).ncard = paths (flagsOf P) n start := by
  have hfine (v : ℕ) : Fine (flagsOf P) [0] v := fun a b h => by simpa using h.length_le
  have hgood : Good [0] := by
    refine ⟨by simp, (isWeakAscentSeq_iff _).mpr ⟨fun a h => by simpa using h, fun u x h => ?_⟩,
      by simp⟩
    obtain rfl : u = [] := by simpa using h.length_le
    simp_all
  have hset : weakAscentAvoiders P (n + 1) = (0 :: ·) '' exts (flagsOf P) n [0] := by
    ext w
    change (w.length = n + 1 ∧ IsWeakAscentSeq w ∧ _) ↔ _
    rw [avoids_iff hP]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨x, v, rfl⟩ := exists_cons_of_length_eq_add_one h1
      obtain rfl : x = 0 := h2.1 (by simp)
      exact ⟨v, ⟨by simpa using h1, h2, h3⟩, rfl⟩
    · rintro ⟨v, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨by simp [h1], h2, h3⟩
  have hstate : state (flagsOf P) [0] = start := by
    simp [state, start, hfine, look, wordWeakAscents, range_succ]
  rw [hset, Set.ncard_image_of_injective _ cons_injective, Set.ncard,
    encard_exts n hgood fun a b c h => by simpa using h.length_le, hstate]
  rfl

public theorem ncard_weakAscentAvoiders_zero {P : Finset (List ℕ)} (hP : P ⊆ lengthThreePatterns) :
    (weakAscentAvoiders P 0).ncard = 1 := by
  refine Set.ncard_eq_one.mpr ⟨[], Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨rfl, by simp [IsWeakAscentSeq], fun p hp h => ?_⟩, fun w hw => length_eq_zero_iff.mp hw.1⟩⟩
  obtain ⟨s, hs, hl, -⟩ := h
  have h3 : ∀ q ∈ lengthThreePatterns, 0 < q.length := by decide
  have := h3 p (hP hp)
  simp [sublist_nil.mp hs] at hl
  omega

end MetaMathlibExt.WeakAscentProfile
