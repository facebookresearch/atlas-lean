/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ACMatchingDefs
public import CSLibExt.Computability.Complexity.Karp.ColorCorrect
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to AC-MATCHING

Use the loop-free graphs of the SAT to 3-COLOR reduction. Each edge gives one equation:
the AC sum of its two endpoint variables and one fresh variable must match the sum of three
distinct constants. A free binary symbol joins these equations into one ordered list. To rule
out spurious solutions we interpret that symbol injectively and give AC sums a numerical
value. Among triples of ground terms, only permutations of the three constants give the
palette's value.

The binary graph encoder already allocates three fresh indices per edge. We keep the first
of them, so the conversion of its output to token lists only needs finite-state scans.

We derive this construction via three-colouring here. The original statement credits
D. Benanav, D. Kapur and P. Narendran, *Complexity of matching problems*, Journal of Symbolic
Computation 3 (1987), pp. 203–216 (not read; unverified), for the underlying NP-hardness result.
-/

open FirstOrder FirstOrder.Language
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

namespace MetaMathlibExt.Complexity.NPComplete

namespace UnificationForFinitelyPresentedAlgebras

-- With an injective variable numbering, the arity table determines a term uniquely from its
-- prefix tokens: the symbol index recovers even the arity erased from `Term.listEncode`.
public theorem tokens_injective {ar : List ℕ} {α : Type} {f : α → ℕ} (hf : Function.Injective f) :
    Function.Injective (tokens (ar := ar) f) := by
  let tag : α ⊕ (Σ i, (lang ar).Functions i) → ℕ × ℕ :=
    Sum.elim (fun a => (0, f a)) (fun s => (1, s.2.1.val))
  have ht : Function.Injective tag := by
    rintro (a | ⟨n, i, hi⟩) (b | ⟨m, j, hj⟩) h
    · exact congrArg Sum.inl (hf (congrArg Prod.snd h))
    · exact absurd (congrArg Prod.fst h) (by decide : (0 : ℕ) ≠ 1)
    · exact absurd (congrArg Prod.fst h) (by decide : (1 : ℕ) ≠ 0)
    · have hij : i = j := Fin.ext (congrArg Prod.snd h)
      subst j
      obtain rfl := hi.symm.trans hj
      rfl
  intro x y h
  exact Term.listEncode_injective (List.map_injective_iff.mpr ht h)

end UnificationForFinitelyPresentedAlgebras

namespace ACMatching

open UnificationForFinitelyPresentedAlgebras (lang tokens tokens_injective)

namespace Hardness

-- Symbol 0 is the AC sum, 1 the list constructor and 2, 3, 4 the palette.
public abbrev ar : List ℕ := [2, 2, 0, 0, 0]
private abbrev T := (lang ar).Term
private abbrev Ground := T Empty
private def plus : (lang ar).Functions 2 := ⟨0, rfl⟩
private def link : (lang ar).Functions 2 := ⟨1, rfl⟩

private def atom {α : Type} (k : Fin 3) : T α :=
  Term.func (⟨⟨k.val + 2, by simp [ar]; omega⟩, by fin_cases k <;> rfl⟩ :
    (lang ar).Functions 0) Fin.elim0

private def triple {α : Type} (x y z : T α) : T α := plus.apply₂ x (plus.apply₂ y z)

private def palette : Ground := triple (atom 0) (atom 1) (atom 2)

private def varAt (m i : ℕ) : T (Fin m) :=
  if h : i < m then Term.var ⟨i, h⟩ else atom 0

private def pattern (m : ℕ) : ℕ → List (ℕ × ℕ) → T (Fin m)
  | _, [] => atom 0
  | c, (u, v) :: es =>
    link.apply₂ (triple (varAt m u) (varAt m c) (varAt m v)) (pattern m (c + 3) es)

private def subject : List (ℕ × ℕ) → Ground
  | [] => atom 0
  | _ :: es => link.apply₂ palette (subject es)

-- The pattern in prefix order, with the first fresh variable numbered `c`. Each edge consumes
-- three indices of the graph encoder but uses only the first.
@[expose] public def patternTokens : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => [(1, 2)]
  | c, (u, v) :: es =>
    [(1, 1), (1, 0), (0, u), (1, 0), (0, c), (0, v)] ++ patternTokens (c + 3) es

-- One copy of the three-colour sum under a list constructor for each edge, terminated by the
-- first colour constant.
@[expose] public def subjectTokens : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(1, 2)]
  | _ :: es => [(1, 1), (1, 0), (1, 2), (1, 0), (1, 3), (1, 4)] ++ subjectTokens es

-- A matching instance for a graph on `n` vertices with edge list `es`. Symbol `0` is AC,
-- symbol `1` is free, and the three nullary symbols stand for the colours.
@[expose] public def ofEdges (n : ℕ) (es : List (ℕ × ℕ)) : ACMatchingInstance :=
  (ar, [0], n + 3 * es.length, patternTokens n es, subjectTokens es)

private theorem tokens_bin {α : Type} (g : α → ℕ) (f : (lang ar).Functions 2) (x y : T α) :
    tokens g (f.apply₂ x y) = (1, f.1.val) :: (tokens g x ++ tokens g y) := by
  change List.map _ (_ :: (x.listEncode ++ (y.listEncode ++ []))) = _
  simp [tokens]

private theorem tokens_pattern {m c : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < c ∧ e.2 < c) (hm : c + 3 * es.length ≤ m) :
    tokens Fin.val (pattern m c es) = patternTokens c es := by
  induction es generalizing c with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    have huv := hb (u, v) (by simp)
    simp only [List.length_cons] at hm
    have ht := ih (c := c + 3) (fun e he => by
      have := hb e (List.mem_cons_of_mem _ he); omega) (by omega)
    simp only [pattern, triple, tokens_bin, ht, varAt, dite_eq_left (show u < m by omega),
      dite_eq_left (show c < m by omega), dite_eq_left (show v < m by omega)]
    rfl

private theorem tokens_subject (es : List (ℕ × ℕ)) :
    tokens Empty.elim (subject es) = subjectTokens es := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [subject, tokens_bin, ih]; rfl

private theorem subst_bin {α : Type} (σ : α → Ground) (f : (lang ar).Functions 2) (x y : T α) :
    (f.apply₂ x y).subst σ = f.apply₂ (x.subst σ) (y.subst σ) := by
  simp only [Functions.apply₂, Term.subst]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem congr_bin (f : (lang ar).Functions 2) {x x' y y' : Ground}
    (hx : ACEquiv [0] x x') (hy : ACEquiv [0] y y') :
    ACEquiv [0] (f.apply₂ x y) (f.apply₂ x' y') := by
  intro R eqv cong assoc comm
  apply cong
  intro i
  fin_cases i
  · exact hx R eqv cong assoc comm
  · exact hy R eqv cong assoc comm

/-! ### Completing a colouring to a substitution -/

private def Fits (a b d : Fin 3) := ACEquiv [0] (triple (atom a) (atom b) (atom d)) palette

private theorem Fits.swap {a b d : Fin 3} (h : Fits a b d) : Fits a d b := by
  intro R eqv cong assoc comm
  refine eqv.trans ?_ (h R eqv cong assoc comm)
  apply cong
  intro i
  fin_cases i
  · exact eqv.refl _
  · exact comm plus (by simp [plus]) _ _

private theorem Fits.rotate {a b d : Fin 3} (h : Fits a b d) : Fits d a b := by
  intro R eqv cong assoc comm
  refine eqv.trans ?_ (h R eqv cong assoc comm)
  exact eqv.trans (comm plus (by simp [plus]) _ _)
    (eqv.symm (assoc plus (by simp [plus]) _ _ _))

private theorem fill (a d : Fin 3) (h : a ≠ d) : ∃ b, Fits a b d := by
  have h₀ : Fits 0 1 2 := fun _ eqv _ _ _ => eqv.refl _
  fin_cases a <;> fin_cases d
  · contradiction
  · exact ⟨_, h₀.swap⟩
  · exact ⟨_, h₀⟩
  · exact ⟨_, h₀.rotate.rotate⟩
  · contradiction
  · exact ⟨_, h₀.rotate.rotate.swap⟩
  · exact ⟨_, h₀.rotate.swap⟩
  · exact ⟨_, h₀.rotate⟩
  · contradiction

private theorem complete {m c : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < c ∧ e.2 < c) (hm : c + 3 * es.length ≤ m) (hf : ColProper f es) :
    ∃ σ : Fin m → Ground, (∀ i : Fin m, i.val < c → σ i = atom (f i.val)) ∧
      ACEquiv [0] ((pattern m c es).subst σ) (subject es) := by
  induction es generalizing c f with
  | nil =>
    refine ⟨fun i => atom (f i.val), fun _ _ => rfl, ?_⟩
    have he : ((atom 0 : T (Fin m)).subst fun i => atom (α := Empty) (f i.val)) = atom 0 := by
      simp only [atom, Term.subst]
      congr 1
      funext i
      exact i.elim0
    rw [pattern, subject, he]
    exact fun _ eqv _ _ _ => eqv.refl _
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    obtain ⟨hu, hv⟩ := hb (u, v) (by simp)
    obtain ⟨b, hfit⟩ := fill (f u) (f v) (hf (u, v) (by simp))
    let g := Function.update f c b
    have old (i : ℕ) (hi : i < c) : g i = f i := Function.update_of_ne hi.ne _ _
    have hg : ColProper g es := by
      intro e he
      obtain ⟨h₁, h₂⟩ := hb e (List.mem_cons_of_mem _ he)
      rw [old _ h₁, old _ h₂]
      exact hf e (List.mem_cons_of_mem _ he)
    simp only [List.length_cons] at hm
    obtain ⟨σ, hs, ht⟩ := ih (c := c + 3) (fun e he => by
      have := hb e (List.mem_cons_of_mem _ he); omega) (by omega) hg
    refine ⟨σ, fun i hi => (hs i (by omega)).trans (congrArg atom (old _ hi)), ?_⟩
    rw [pattern, subject, subst_bin]
    refine congr_bin link ?_ ht
    have val (i : ℕ) (hi : i ≤ c) : (varAt m i).subst σ = atom (g i) := by
      rw [varAt, dite_eq_left (show i < m by omega)]
      exact hs _ (by simp; omega)
    rw [triple, subst_bin, subst_bin, val u (by omega), val c le_rfl, val v (by omega),
      old u hu, old v hv, show g c = b from Function.update_self ..]
    exact hfit

/-! ### A separating interpretation for soundness -/

private def interpret : (l : ℕ) → (lang ar).Functions l → (Fin l → ℕ) → ℕ
  | 2, f, x => if f.1.val = 0 then x 0 + x 1 + 5 else Nat.pair (x 0) (x 1) + 5
  | _, f, _ => if f.1.val = 2 then 0 else if f.1.val = 3 then 1 else 3

local instance instPaletteStructure : (lang ar).Structure ℕ where
  funMap := fun {n} => interpret n
  RelMap := fun r => Empty.elim r

private def weight (x : Ground) : ℕ := x.realize Empty.elim

private theorem weight_eq {x y : Ground} (h : ACEquiv [0] x y) : weight x = weight y := by
  apply h (fun a b => weight a = weight b) ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  · intro n f u v huv
    exact congrArg (interpret n f) (funext huv)
  · intro f hf u v w
    have he : f = plus := Subtype.ext (Fin.ext (List.mem_singleton.mp hf))
    subst f
    change weight u + (weight v + weight w + 5) + 5 = weight u + weight v + 5 + weight w + 5
    omega
  · intro f hf u v
    have he : f = plus := Subtype.ext (Fin.ext (List.mem_singleton.mp hf))
    subst f
    change weight u + weight v + 5 = weight v + weight u + 5
    omega

private theorem weight_cases (t : Ground) :
    weight t = 0 ∨ weight t = 1 ∨ weight t = 3 ∨ 5 ≤ weight t := by
  cases t with
  | var x => exact x.elim
  | @func n f ts =>
    have he : weight (Term.func f ts) = interpret n f (fun i => weight (ts i)) := rfl
    rw [he]
    unfold interpret
    split <;> split_ifs <;> omega

private def colour (t : Ground) : Fin 3 :=
  if weight t = 0 then 0 else if weight t = 1 then 1 else 2

private theorem distinct {x y z : Ground} (h : weight (triple x y z) = weight palette) :
    colour x ≠ colour z := by
  change weight x + (weight y + weight z + 5) + 5 = 14 at h
  have hx := weight_cases x
  have hy := weight_cases y
  have hz := weight_cases z
  unfold colour
  split_ifs <;> omega

private theorem weight_link {a b x y : Ground}
    (h : weight (link.apply₂ a x) = weight (link.apply₂ b y)) :
    weight a = weight b ∧ weight x = weight y := by
  change Nat.pair (weight a) (weight x) + 5 = Nat.pair (weight b) (weight y) + 5 at h
  exact Nat.pair_eq_pair.mp (Nat.add_right_cancel h)

private theorem sound {m c : ℕ} {es : List (ℕ × ℕ)} (σ : Fin m → Ground)
    (h : weight ((pattern m c es).subst σ) = weight (subject es)) :
    ColProper (fun i => colour ((varAt m i).subst σ)) es := by
  induction es generalizing c with
  | nil => simp [ColProper]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [pattern, subject, subst_bin] at h
    obtain ⟨hh, ht⟩ := weight_link h
    rw [triple, subst_bin, subst_bin] at hh
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact distinct hh
    · exact ih ht e he

-- For endpoints below `n`, matching the instance of `ofEdges` is equivalent to assigning three
-- colours to the natural numbers so that the endpoints of every listed edge differ. Repeated
-- edges do not matter, and a loop makes the instance infeasible.
public theorem ofEdges_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    acMatchingDec (bitEncode (ofEdges n es)) = true ↔ ∃ f, ColProper f es := by
  let m := n + 3 * es.length
  have hp := tokens_pattern (m := m) hb le_rfl
  have ht := tokens_subject es
  simp only [acMatchingDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨-, s, hs, t, hte, σ, hσ⟩
    have hs' : s = pattern m n es := tokens_injective Fin.val_injective (hs.trans hp.symm)
    have ht' : t = subject es := tokens_injective (fun i => i.elim) (hte.trans ht.symm)
    subst s t
    exact ⟨_, sound σ (weight_eq hσ)⟩
  · rintro ⟨f, hf⟩
    obtain ⟨σ, -, hσ⟩ := complete (m := m) hb le_rfl hf
    exact ⟨⟨by simp [ofEdges], ⟨_, hp⟩, _, ht⟩, _, hp, _, ht, σ, hσ⟩

/-! ### Streaming the two token lists

`GraphColoring.Hardness.gad` expands an edge `(u,v)` into six pairs. The first is `(u,c)`
and the last is `(c+2,v)`. We read `u,c,v` in precisely that order and ignore the rest.
The variable token for `i` is framed as `true, false` followed by `delimit (bitEncode i)`,
since zero has empty binary encoding. The same scan in subject mode emits a fixed row.
-/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open GraphColoring.Hardness (gadget gad target)

private abbrev Bits := List Bool
private abbrev State := Fin 6 × Fin 7

private def header (s : Bool) (j : Fin 6) : Bits :=
  if j = 0 then
    if s then bitEncode ([(1, 1), (1, 0), (1, 2), (1, 0), (1, 3), (1, 4)] : List (ℕ × ℕ))
    else bitEncode ([(1, 1), (1, 0)] : List (ℕ × ℕ)) ++ [true, false]
  else []

private def middle (s : Bool) (j : Fin 6) : Bits :=
  if s then []
  else if j = 0 then bitEncode ([(1, 0)] : List (ℕ × ℕ)) ++ [true, false]
  else if j = 5 then [true, false] else []

private def leftOn (s : Bool) (j : Fin 6) := !s && j == 0
private def rightOn (s : Bool) (j : Fin 6) := !s && (j == 0 || j == 5)

-- Inside a framed pair each left bit b is `111b`, followed at the end of the left field
-- by `10`. Each right bit b is `1b` and `0` ends the pair. State 0 starts a new pair,
-- states 1–4 read the left field, and states 5–6 the right field.
private def step (s : Bool) : State → Bool → State × Bits
  | (j, 0), _ => ((j, 1), header s j)
  | (j, 1), true => ((j, 2), [])
  | (j, 1), false => ((j, 5), (if leftOn s j then [false] else []) ++ middle s j)
  | (j, 2), _ => ((j, 3), [])
  | (j, 3), b => ((j, 4), if leftOn s j then [true, b] else [])
  | (j, 4), _ => ((j, 1), [])
  | (j, 5), true => ((j, 6), [])
  | (j, 5), false => ((j + 1, 0), if rightOn s j then [false] else [])
  | (j, 6), b => ((j, 5), if rightOn s j then [true, b] else [])

private def run (s : Bool) :=
  scan (step s) (fun _ => bitEncode ([(1, 2)] : List (ℕ × ℕ)))

private theorem run_right (s : Bool) (j : Fin 6) (y r : Bits) :
    run s (j, 5) (delimit y ++ r) =
      (if rightOn s j then delimit y else []) ++ run s (j + 1, 0) r := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    change (if rightOn s j then [true, b] else []) ++ run s (j, 5) (delimit y ++ r) = _
    rw [ih]
    cases rightOn s j <;> rfl

private theorem run_left (s : Bool) (j : Fin 6) (x y r : Bits) :
    run s (j, 4) (delimit (delimit x ++ y) ++ r) =
      (if leftOn s j then delimit x else []) ++ (middle s j ++ run s (j, 5) (delimit y ++ r)) := by
  induction x with
  | nil =>
    change ((if leftOn s j then [false] else []) ++ middle s j) ++ _ = _
    rw [List.append_assoc]
    rfl
  | cons b x ih =>
    change (if leftOn s j then [true, b] else []) ++
      run s (j, 4) (delimit (delimit x ++ y) ++ r) = _
    rw [ih]
    cases leftOn s j <;> rfl

private theorem run_pair (s : Bool) (j : Fin 6) (u v : ℕ) (r : Bits) :
    run s (j, 0) (delimit (bitEncode (u, v)) ++ r) =
      header s j ++ ((if leftOn s j then delimit (bitEncode u) else []) ++
        (middle s j ++ ((if rightOn s j then delimit (bitEncode v) else []) ++
          run s (j + 1, 0) r))) := by
  rw [← run_right, ← run_left]
  change run s (j, 0) (delimit (delimit (bitEncode u) ++ bitEncode v) ++ r) = _
  cases bitEncode u <;> rfl

private theorem run_gad (s : Bool) (c : ℕ) (es : List (ℕ × ℕ)) :
    run s (0, 0) (bitEncode (gad c es)) =
      bitEncode (if s then subjectTokens es else patternTokens c es) := by
  induction es generalizing c with
  | nil => cases s <;> rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [gad, gadget, List.cons_append, List.nil_append, bitEncode_cons, run_pair]
    rw [show (0 + 1 + 1 + 1 + 1 + 1 + 1 : Fin 6) = 0 by decide, ih]
    cases s <;> rfl

private def convert (x : Bits) : Bits :=
  let es := field true false (field false true x)
  delimit (bitEncode ar) ++ (delimit (bitEncode ([0] : List ℕ)) ++
    (delimit (field true false x) ++ (delimit (run false (0, 0) es) ++ run true (0, 0) es)))

private theorem poly_convert : IsPolyTime convert := by
  have he := (polyField false true).comp (polyField true false)
  exact polyAppend (polyConst _) (polyAppend (polyConst _)
    (polyAppend ((polyField true false).comp polyDelimit)
      (polyAppend ((he.comp (polyScan (step false) _ (0, 0))).comp polyDelimit)
        (he.comp (polyScan (step true) _ (0, 0))))))

private theorem convert_target (n : ℕ) (es : List (ℕ × ℕ)) :
    convert (bitEncode (target n es)) = bitEncode (ofEdges n es) := by
  change convert (delimit (bitEncode (n + 3 * es.length)) ++
    (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ))) = _
  simp only [convert, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, run_gad]
  rfl

end Hardness

open Hardness GraphColoring.Hardness GraphColoring.Transducer

/-- **SAT reduces to AC-MATCHING.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Benanav, Kapur and Narendran (1987). -/
public theorem satDec_polyManyOneRed_acMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec acMatchingDec := by
  refine ⟨convert ∘ convF ∘ reduceCol,
    (isPolyTime_reduceCol.comp isPolyTime_convF).comp poly_convert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he,
    convF_encodeE, convert_target]
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  exact Bool.eq_iff_iff.mpr (by
    rw [col3Dec_encodeE_eq_true, and_iff_right hb', colorable_iff_exists_colProper hb,
      ofEdges_iff hb'])

end ACMatching

end MetaMathlibExt.Complexity.NPComplete
