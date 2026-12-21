/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KernelDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.List.Dedup

/-!
# From SAT to KERNEL via 3-COLOR

For each endpoint of an input edge, three mutually adjacent vertices represent the colors.
A directed triangle with exits from its first vertex to the three colors forces at least one
color into the kernel. For each edge, arcs between equal colors forbid a clash. Repeated arcs
are removed. Vertex numbers are powers of two so their binary codes are easy to generate from
unary input; unused vertices are isolated and can all be included in the kernel.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Kernel

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ

private def slot (u i : ℕ) : ℕ := 2 ^ (6 * u + i)

private def inside : List Edge :=
  [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1),
   (3, 4), (4, 5), (5, 3), (3, 0), (3, 1), (3, 2)]

private def across : List Edge := [(0, 0), (1, 1), (2, 2)]

private def links (u v : ℕ) (ps : List Edge) : List Edge :=
  ps.map fun p => (slot u p.1, slot v p.2)

private def expandEdge (e : Edge) : List Edge :=
  links e.1 e.1 inside ++ links e.2 e.2 inside ++ links e.1 e.2 across

private def fromColor (n : ℕ) (es : List Edge) : KernelInstance :=
  (2 ^ (6 * n), (es.flatMap expandEdge).dedup)

private def Active (es : List Edge) (u : ℕ) : Prop := ∃ e ∈ es, u = e.1 ∨ u = e.2

private theorem inside_iff (i j : ℕ) :
    (i, j) ∈ inside ↔ (i < 3 ∧ j < 3 ∧ i ≠ j) ∨ (i = 3 ∧ (j = 4 ∨ j < 3)) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 3) := by
  simp [inside]
  omega

private theorem across_iff (i j : ℕ) : (i, j) ∈ across ↔ i < 3 ∧ j = i := by
  simp [across]
  omega

private theorem arcs_iff (n : ℕ) (es : List Edge) (x y : ℕ) :
    (x, y) ∈ (fromColor n es).2 ↔
      (∃ u i j, Active es u ∧ (i, j) ∈ inside ∧ slot u i = x ∧ slot u j = y) ∨
      (∃ u v i, (u, v) ∈ es ∧ i < 3 ∧ slot u i = x ∧ slot v i = y) := by
  simp only [fromColor, List.mem_dedup, List.mem_flatMap, expandEdge, List.mem_append,
    links, List.mem_map, Prod.mk.injEq, Prod.exists, across_iff]
  constructor
  · rintro ⟨u, v, he, ((⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩) | ⟨i, j, ⟨h, rfl⟩, rfl, rfl⟩)⟩
    · exact .inl ⟨u, i, j, ⟨(u, v), he, .inl rfl⟩, h, rfl, rfl⟩
    · exact .inl ⟨v, i, j, ⟨(u, v), he, .inr rfl⟩, h, rfl, rfl⟩
    · exact .inr ⟨u, v, j, he, h, rfl, rfl⟩
  · rintro (⟨w, i, j, ⟨⟨u, v⟩, he, rfl | rfl⟩, h, rfl, rfl⟩ | ⟨u, v, i, he, h, rfl, rfl⟩)
    · exact ⟨w, v, he, .inl (.inl ⟨i, j, h, rfl, rfl⟩)⟩
    · exact ⟨u, w, he, .inl (.inr ⟨i, j, h, rfl, rfl⟩)⟩
    · exact ⟨u, v, he, .inr ⟨i, i, ⟨h, rfl⟩, rfl, rfl⟩⟩

private theorem slot_eq {u v i j : ℕ} (hi : i < 6) (hj : j < 6)
    (h : slot u i = slot v j) : u = v ∧ i = j := by
  have := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective h
  omega

private theorem valid {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) : WellFormed (fromColor n es) := by
  have lt {u i : ℕ} (hu : u < n) (hi : i < 6) : slot u i < (fromColor n es).1 :=
    pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) (show 6 * u + i < 6 * n by omega)
  refine ⟨List.nodup_dedup _, ?_⟩
  rintro ⟨x, y⟩ h
  rcases (arcs_iff _ _ _ _).mp h with
    ⟨u, i, j, ⟨e, he, hu⟩, hij, rfl, rfl⟩ | ⟨u, v, i, he, hi, rfl, rfl⟩
  · have := hb e he
    rw [inside_iff] at hij
    have h₁ : i < 6 := by omega
    have h₂ : j < 6 := by omega
    exact ⟨lt (by omega) h₁, lt (by omega) h₂, fun h => by
      have := (slot_eq h₁ h₂ h).2
      omega⟩
  · obtain ⟨hu, hv, hne⟩ := hb _ he
    exact ⟨lt hu (by omega), lt hv (by omega), fun h =>
      hne (slot_eq (i := i) (j := i) (by omega) (by omega) h).1⟩

-- Extending a kernel by all out-of-range numbers lets us reason without dependent indices.
private theorem kernel_iff (g : KernelInstance) (hw : WellFormed g) :
    KernelFeasible g ↔ ∃ S : ℕ → Prop,
      (∀ x y, (x, y) ∈ g.2 → S x → ¬ S y) ∧ (∀ x, ¬ S x → ∃ y, (x, y) ∈ g.2 ∧ S y) := by
  classical
  constructor
  · rintro ⟨K, hi, ha⟩
    refine ⟨fun x => ∀ h : x < g.1, (⟨x, h⟩ : Fin g.1) ∈ K, ?_, ?_⟩
    · intro x y h hx hy
      exact hi _ (hx (hw.2 _ h).1) _ (hy (hw.2 _ h).2.1) h
    · intro x hx
      push Not at hx
      obtain ⟨h, hn⟩ := hx
      obtain ⟨y, hy, he⟩ := ha _ hn
      exact ⟨y, he, fun _ => hy⟩
  · rintro ⟨S, hi, ha⟩
    refine ⟨Finset.univ.filter fun x => S x.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun x hx y hy h => hi _ _ h hx hy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      obtain ⟨y, he, hy⟩ := ha _ hx
      exact ⟨⟨y, (hw.2 _ he).2.1⟩, hy, he⟩

private theorem feasible_iff {n : ℕ} {es : List Edge} (hw : WellFormed (fromColor n es)) :
    KernelFeasible (fromColor n es) ↔ ∃ c, ColProper c es := by
  classical
  rw [kernel_iff _ hw]
  constructor
  · rintro ⟨S, hi, ha⟩
    have pick (u : ℕ) : ∃ k : Fin 3, Active es u → S (slot u k) := by
      by_cases hu : Active es u
      · by_contra! hn
        have no (i : ℕ) (h : i < 3) : ¬ S (slot u i) := (hn ⟨i, h⟩).2
        -- With all exits unavailable, membership must alternate around an odd cycle.
        have next (i j : ℕ) (h : (i, j) = (3, 4) ∨ (i, j) = (4, 5) ∨ (i, j) = (5, 3)) :
            S (slot u i) ↔ ¬ S (slot u j) := by
          simp only [Prod.mk.injEq] at h
          refine ⟨hi _ _ ((arcs_iff n es _ _).2 (.inl
            ⟨u, i, j, hu, (inside_iff _ _).2 (by omega), rfl, rfl⟩)), ?_⟩
          intro hj
          by_contra hni
          obtain ⟨y, he, hy⟩ := ha _ hni
          rcases (arcs_iff _ _ _ _).1 he with
            ⟨v, k, l, _, hk, heq, rfl⟩ | ⟨v, w, k, _, hk, heq, rfl⟩
          · rw [inside_iff] at hk
            obtain ⟨rfl, rfl⟩ := slot_eq (i := k) (j := i) (by omega) (by omega) heq
            rcases show l < 3 ∨ l = j by omega with hl | rfl
            · exact no _ hl hy
            · exact hj hy
          · have := (slot_eq (i := k) (j := i) (by omega) (by omega) heq).2
            omega
        have h₃ := next 3 4 (by decide)
        have h₄ := next 4 5 (by decide)
        have h₅ := next 5 3 (by decide)
        tauto
      · exact ⟨0, fun h => (hu h).elim⟩
    choose c hc using pick
    refine ⟨c, ?_⟩
    rintro ⟨u, v⟩ he (h : c u = c v)
    have hv := hc v ⟨(u, v), he, .inr rfl⟩
    rw [← h] at hv
    exact hi _ _ ((arcs_iff n es _ _).2 (.inr ⟨u, v, c u, he, (c u).isLt, rfl, rfl⟩))
      (hc u ⟨(u, v), he, .inl rfl⟩) hv
  · rintro ⟨c, hc⟩
    -- Take the chosen color and slot 5 in every active block, and all isolated vertices.
    let S (x : ℕ) := ∀ u i, Active es u → i < 6 → slot u i = x → i = (c u).val ∨ i = 5
    have yes (u i : ℕ) (h : i = (c u).val ∨ i = 5) : S (slot u i) := by
      intro v j _ hj he
      obtain ⟨rfl, rfl⟩ := slot_eq hj (by omega) he
      exact h
    refine ⟨S, ?_, ?_⟩
    · intro x y he hx hy
      rcases (arcs_iff _ _ _ _).1 he with
        ⟨u, i, j, hu, hij, rfl, rfl⟩ | ⟨u, v, i, huv, hi, rfl, rfl⟩
      · rw [inside_iff] at hij
        have h₁ := hx u i hu (by omega) rfl
        have h₂ := hy u j hu (by omega) rfl
        omega
      · have h₁ := hx u i ⟨(u, v), huv, .inl rfl⟩ (by omega) rfl
        have h₂ := hy v i ⟨(u, v), huv, .inr rfl⟩ (by omega) rfl
        exact hc _ huv (Fin.ext (by change (c u).val = (c v).val; omega))
    · intro x hx
      unfold S at hx
      push Not at hx
      obtain ⟨u, i, hu, hi, rfl, hne, h₅⟩ := hx
      by_cases h : i = 4
      · exact ⟨_, (arcs_iff _ _ _ _).2 (.inl
          ⟨u, i, 5, hu, (inside_iff _ _).2 (by omega), rfl, rfl⟩), yes u 5 (.inr rfl)⟩
      · exact ⟨_, (arcs_iff _ _ _ _).2 (.inl
          ⟨u, i, c u, hu, (inside_iff _ _).2 (by omega), rfl, rfl⟩), yes u _ (.inl rfl)⟩

/-! ### A bounded pass over records

The state holds the unread records, padding proportional to their size, and the output so far.
The length check makes the step nonexpanding even on malformed states. On the intended inputs
the padding freed by consuming a record pays for its output. Each bit of input with its 1024
padding bits occupies 2050 bits after framing. This covers the 27 arcs of `expandEdge`:
`expand_size` bounds their total encoding length by `504*u + 468*v + 1053`, while the two
unary frames consume `2*u + 2*v + 2` input bits. -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe)

private abbrev Word := List Bool

private theorem polyCopies (n : ℕ) (b : Bool) :
    IsPolyTime (fun s : Word => List.replicate (n * s.length) b) := by
  convert polyScan (fun (_ : Unit) _ => ((), List.replicate n b)) (fun _ => []) () using 1
  funext s
  induction s with
  | nil => simp [scan]
  | cons a s ih =>
    simp only [scan, List.length_cons, Nat.mul_succ, Nat.add_comm (n * s.length),
      List.replicate_add, ih]

private def tape (xs acc : Word) : Word :=
  delimit xs ++ (delimit (List.replicate (1024 * xs.length) false) ++ acc)

private theorem tape_size (xs acc : Word) :
    (tape xs acc).length = 2050 * xs.length + 2 + acc.length := by
  simp only [tape, List.length_append, length_delimit, List.length_replicate]
  omega

private theorem polyTape {xs acc : Word → Word} (hx : IsPolyTime xs) (ha : IsPolyTime acc) :
    IsPolyTime (fun s => tape (xs s) (acc s)) :=
  polyPack hx (polyPack (hx.comp (polyCopies 1024 false)) ha)

private def advance (drop emit : Word → Word) (s : Word) : Word :=
  let xs := firstFrame s
  let t := tape (drop xs) (afterFrame (afterFrame s) ++ emit xs)
  if xs.isEmpty then s else if t.length ≤ s.length then t else []

private theorem pass {src out : List Edge → Word} (drop emit : Word → Word)
    (hd : IsPolyTime drop) (he : IsPolyTime emit) (hs : src [] = []) (ho : out [] = [])
    (ht : ∀ e es, drop (src (e :: es)) = src es)
    (hl : ∀ e es, (src es).length < (src (e :: es)).length)
    (hb : ∀ e es, (emit (src (e :: es))).length + 2050 * (src es).length ≤
      2050 * (src (e :: es)).length)
    (hc : ∀ e es, out (e :: es) = emit (src (e :: es)) ++ out es) :
    ∃ f : Word → Word, IsPolyTime f ∧ ∀ es, f (src es) = out es := by
  have hid : IsPolyTime (fun x : Word => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ha := polyAfterFrame.comp polyAfterFrame
  have htape := polyTape (polyFirstFrame.comp hd) (polyAppend ha (polyFirstFrame.comp he))
  have hstep : IsPolyTime (advance drop emit) := by
    have hlen := (polyPair hid htape).comp polyLengthLe
    unfold advance
    simpa only [Function.comp_def, decide_eq_true_eq] using
      polyIte (polyFirstFrame.comp polyIsEmpty) hid (polyIte hlen htape (polyConst []))
  have hit := IsPolyTime.iterate hstep 0 (fun s => by
    simp only [length_bitEncode_bits, advance]
    have hn : ([] : Word).length = 0 := rfl
    split_ifs <;> omega)
  have run (es : List Edge) (acc : Word) (k : ℕ) (hk : (src es).length ≤ k) :
      (advance drop emit)^[k] (tape (src es) acc) = tape [] (acc ++ out es) := by
    induction es generalizing k acc with
    | nil =>
      rw [hs, ho, List.append_nil]
      apply Function.iterate_fixed
      simp [advance, tape]
    | cons e es ih =>
      have hlt := hl e es
      cases k with
      | zero => omega
      | succ k =>
        have hn : (src (e :: es)).isEmpty = false := by
          simp only [List.isEmpty_eq_false_iff]
          exact List.ne_nil_of_length_pos (by omega)
        have hlen : (tape (src es) (acc ++ emit (src (e :: es)))).length ≤
            (tape (src (e :: es)) acc).length := by
          rw [tape_size, tape_size, List.length_append]
          have := hb e es
          omega
        have hnext : advance drop emit (tape (src (e :: es)) acc) =
            tape (src es) (acc ++ emit (src (e :: es))) := by
          simp only [advance, tape, firstFrame_delimit, afterFrame_delimit, hn,
            Bool.false_eq_true, ↓reduceIte, ht]
          exact ite_eq_left hlen
        rw [Function.iterate_succ_apply, hnext, ih _ _ (by omega), hc, List.append_assoc]
  refine ⟨_, ((polyTape hid (polyConst [])).comp hit).comp ha, ?_⟩
  intro es
  have hk : (src es).length ≤ (bitEncode (tape (src es) [])).length + 1 := by
    rw [length_bitEncode_bits, tape_size]
    omega
  simp only [Function.comp_apply, run es [] _ hk]
  simp only [tape, afterFrame_delimit, List.nil_append]

private theorem list_code (es : List Edge) :
    bitEncode es = ((es.map bitEncode).map delimit).flatten := rfl

-- Appending a high bit makes the numeric comparison faithful even for trailing zeros.
private theorem polySame : IsPolyTime fun s : Word => decide (firstFrame s = afterFrame s) := by
  have inj : Function.Injective (fun x : Word => Computability.decodeNat (x ++ [true])) := by
    intro x y h
    have norm (w : Word) := (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff
      (w ++ [true])).2 (Or.inr (by simp))
    have hh := congrArg Computability.encodeNat h
    simp only [norm] at hh
    simpa using hh
  simpa only [inj.eq_iff] using
    polyNatEq (polyAppend polyFirstFrame (polyConst [true]))
      (polyAppend polyAfterFrame (polyConst [true]))

private theorem discardCopies : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ es : List Edge, f (bitEncode es) = bitEncode es.dedup := by
  let seen (s : Word) := anyF (fun a b => decide (a = b)) (firstFrame s) (afterFrame s)
  have hs : IsPolyTime seen := polyAnyF (P := fun a b => decide (a = b)) polySame
    polyFirstFrame polyAfterFrame
  have seen_iff (e : Edge) (es : List Edge) : seen (bitEncode (e :: es)) ↔ e ∈ es := by
    have inj : Function.Injective (bitEncode (α := Edge)) := by
      intro x y h
      simpa using congrArg (bitDecode (α := Edge)) h
    simp only [seen, list_code, List.map_cons, List.flatten_cons, firstFrame_delimit,
      afterFrame_delimit, anyF, undelimitBlocks_flatten_delimit]
    simp [inj.eq_iff]
  apply pass (src := fun es => bitEncode es) (out := fun es => bitEncode es.dedup)
    afterFrame (fun s => if seen s then [] else delimit (firstFrame s)) polyAfterFrame
    (polyIte hs (polyConst []) (polyFirstFrame.comp polyDelimit)) rfl rfl
  · intro e es
    simp [list_code]
  · intro e es
    simp [list_code]
  · intro e es
    split <;> simp only [list_code, List.map_cons, List.flatten_cons, firstFrame_delimit,
      List.length_append, List.length_nil, length_delimit] <;> omega
  · intro e es
    simp only [List.dedup_cons, seen_iff]
    split <;> simp [list_code]

/-! ### Converting the unary graph encoding -/

private theorem slot_code (u i : ℕ) :
    bitEncode (slot u i) = List.replicate (6 * u + i) false ++ [true] :=
  Emit3.encodeNat_two_pow _

private theorem polySlot {x : Word → Word} (hx : IsPolyTime x) (i : ℕ) :
    IsPolyTime fun s => bitEncode (slot (x s).length i) := by
  simpa only [slot_code, List.replicate_add, List.append_assoc, Function.comp_def] using
    polyAppend (hx.comp (polyCopies 6 false)) (polyConst (List.replicate i false ++ [true]))

private theorem polyLinks {x y : Word → Word} (hx : IsPolyTime x) (hy : IsPolyTime y)
    (ps : List Edge) :
    IsPolyTime fun s => bitEncode (links (x s).length (y s).length ps) := by
  induction ps with
  | nil => exact polyConst []
  | cons p ps ih => exact polyPack (polyPack (polySlot hx p.1) (polySlot hy p.2)) ih

private theorem links_size (u v : ℕ) (ps : List Edge) (hp : ∀ p ∈ ps, p.1 < 6 ∧ p.2 < 6) :
    (bitEncode (links u v ps)).length ≤ ps.length * (24 * u + 12 * v + 39) := by
  induction ps with
  | nil => simp [links, list_code]
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht := ih fun q hq => hp q (by simp [hq])
    change (delimit (delimit (bitEncode (slot u p.1)) ++ bitEncode (slot v p.2)) ++
      bitEncode (links u v ps)).length ≤ _
    simp only [List.length_append, length_delimit, slot_code, List.length_replicate,
      List.length_cons, List.length_nil]
    rw [Nat.succ_mul ps.length]
    omega

private theorem expand_size (u v : ℕ) :
    (bitEncode (expandEdge (u, v))).length ≤ 504 * u + 468 * v + 1053 := by
  have hi : ∀ p ∈ inside, p.1 < 6 ∧ p.2 < 6 := by decide
  have h₁ := links_size u u inside hi
  have h₂ := links_size v v inside hi
  have h₃ := links_size u v across (by decide)
  simp only [show inside.length = 12 by rfl, show across.length = 3 by rfl] at h₁ h₂ h₃
  have cat (a b : List Edge) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
    simp [list_code]
  simp only [expandEdge, cat, List.length_append]
  omega

private def records (es : List Edge) : Word :=
  es.flatMap fun e => delimit (List.replicate e.1 true) ++ delimit (List.replicate e.2 true)

private theorem expandPass : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ es, f (records es) = bitEncode (es.flatMap expandEdge) := by
  let emit (s : Word) := bitEncode (expandEdge ((firstFrame s).length,
    (firstFrame (afterFrame s)).length))
  have he : IsPolyTime emit := by
    have h := polyAfterFrame.comp polyFirstFrame
    have h' := polyAppend (polyAppend (polyLinks polyFirstFrame polyFirstFrame inside)
      (polyLinks h h inside)) (polyLinks polyFirstFrame h across)
    simpa only [emit, expandEdge, Function.comp_def, list_code, List.map_append,
      List.flatten_append] using h'
  have recs (e : Edge) (es : List Edge) : records (e :: es) = delimit (List.replicate e.1 true) ++
      (delimit (List.replicate e.2 true) ++ records es) := by simp [records]
  have hgood (e : Edge) (es : List Edge) : emit (records (e :: es)) = bitEncode (expandEdge e) := by
    simp only [emit, recs, firstFrame_delimit, afterFrame_delimit, List.length_replicate]
  apply pass (src := records) (out := fun es => bitEncode (es.flatMap expandEdge))
    (afterFrame ∘ afterFrame) emit (polyAfterFrame.comp polyAfterFrame) he rfl rfl
  · simp only [recs, Function.comp_apply, afterFrame_delimit, implies_true]
  · intro e es
    simp only [recs, List.length_append, length_delimit]
    omega
  · rintro ⟨u, v⟩ es
    rw [hgood, recs]
    simp only [List.length_append, length_delimit, List.length_replicate]
    have := expand_size u v
    omega
  · intro e es
    rw [hgood]
    simp [list_code]

private def reframe : Word → Word :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem reframe_encode (n : ℕ) (es : List Edge) :
    reframe (encodeE n es) = delimit (List.replicate n true) ++ records es := by
  have frame (k : ℕ) (r : Word) : reframe (List.replicate k true ++ false :: r) =
      delimit (List.replicate k true) ++ reframe r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: true :: reframe (List.replicate k true ++ false :: r) =
        true :: true :: (delimit (List.replicate k true) ++ reframe r)
      rw [ih]
  rw [encodeE, frame]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, frame, ih]
    simp [records]

private theorem convertGraph : ∃ f : Word → Word, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (fromColor n es) := by
  obtain ⟨f, hf, hfe⟩ := expandPass
  obtain ⟨g, hg, hge⟩ := discardCopies
  have hr : IsPolyTime reframe := polyScan _ _ _
  refine ⟨_, hr.comp (polyPack (polySlot polyFirstFrame 0)
    ((polyAfterFrame.comp hf).comp hg)), ?_⟩
  intro n es
  simp only [Function.comp_apply, reframe_encode, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, hfe, hge]
  rfl

/-- **SAT reduces to KERNEL.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT57]; Chvátal (1973); Fraenkel
(1981). -/
public theorem satDec_polyManyOneRed_kernel :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kernelDec := by
  classical
  obtain ⟨f, hf, hconvert⟩ := convertGraph
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, hconvert, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [kernelDec, bitDecode_bitEncode, decide_eq_true_eq, feasible_iff (valid hb),
    valid hb, true_and]

end MetaMathlibExt.Complexity.NPComplete.Kernel
