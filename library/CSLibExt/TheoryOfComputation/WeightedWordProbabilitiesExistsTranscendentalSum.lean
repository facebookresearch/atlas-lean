/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordValues
public import Mathlib.RingTheory.Algebraic.Defs
import CSLibExt.Computability.Languages.ContextFree.NonClosure
import CSLibExt.Computability.Languages.Finite
import MathlibExt.NumberTheory.LiouvilleExponentGapSeries
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Integral

/-!
# Transcendental finite-word values

Under uniform letter-or-stop draws, an integer-weight sum automaton has a transcendental
CDF height at threshold zero. The automaton assigns value one to valid counter computations
and nonpositive values to all other words. The probability of a valid computation is a sum of
inverse powers of five. The ratios of successive exponents tend to infinity, making the sum
a Liouville number.

Capping the automaton's value at zero gives a second integer-weight sum automaton. Their
expectations are finite and differ by the probability of a valid computation, so at least one
expectation is transcendental.

Michaliszyn and Otop, *Non-deterministic weighted automata evaluated over Markov chains*,
JCSS 108 (2020), 118–136, corrected version arXiv:1908.04625v2, Theorem 6(1).
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory Filter
open scoped ENNReal Computability

local instance instMeasurableSpaceListFin_challenge (n : ℕ) :
    MeasurableSpace (List (Fin n)) := ⊤
local instance instWordSingleton (n : ℕ) : MeasurableSingletonClass (List (Fin n)) :=
  ⟨fun _ => trivial⟩

private abbrev Letter := Fin 4
private abbrev Marked := Letter × Fin 5
private abbrev Row := ℕ × ℕ

private def cost (v : List Marked) : ℤ :=
  (v.map fun a => (a.2.val : ℤ) - 2).sum

private theorem cost_append (u v : List Marked) : cost (u ++ v) = cost u + cost v := by
  simp [cost]

/-- Store the annotation of the most recent letter as part of the state. -/
private def compile {Q : Type} [Fintype Q] (D : DFA Marked Q) {n : ℕ}
    (e : Fin n ≃ Q × Fin 5) : WeightedNFA Letter (Fin n) where
  step s a := {t | (e t).1 = D.step (e s).1 (a, (e t).2)}
  start := {s | (e s).1 = D.start}
  accept := {s | (e s).1 ∈ D.accept}
  weight _ _ t _ := (((e t).2.val : ℤ) - 2 : ℤ)

private theorem compile_path {Q : Type} [Fintype Q] (D : DFA Marked Q) {n : ℕ}
    (e : Fin n ≃ Q × Fin 5) {s t : Fin n} {w : List Letter}
    (p : (compile D e).toNFA.Path s t w) :
    ∃ v : List Marked, v.map Prod.fst = w ∧
      D.evalFrom (e s).1 v = (e t).1 ∧ (compile D e).pathSum p = (cost v : ℚ) := by
  induction p with
  | nil s => exact ⟨[], rfl, rfl, by simp [cost]⟩
  | cons t s u a w h p ih =>
    obtain ⟨v, rfl, hv, hp⟩ := ih
    have ht : (e t).1 = D.step (e s).1 (a, (e t).2) := h
    refine ⟨(a, (e t).2) :: v, rfl, ?_, ?_⟩
    · rwa [DFA.evalFrom_cons, ← ht]
    · rw [WeightedNFA.pathSum_cons, hp]
      simp [cost, compile]

private theorem compile_lift {Q : Type} [Fintype Q] (D : DFA Marked Q) {n : ℕ}
    (e : Fin n ≃ Q × Fin 5) (s : Fin n) (v : List Marked) :
    ∃ t, ∃ p : (compile D e).toNFA.Path s t (v.map Prod.fst),
      (e t).1 = D.evalFrom (e s).1 v ∧ (compile D e).pathSum p = (cost v : ℚ) := by
  induction v generalizing s with
  | nil => exact ⟨s, .nil s, rfl, by simp [cost]⟩
  | cons a v ih =>
    let t := e.symm (D.step (e s).1 a, a.2)
    have ht : e t = (D.step (e s).1 a, a.2) := e.apply_symm_apply _
    have hstep : t ∈ (compile D e).step s a.1 := by
      change (e t).1 = D.step (e s).1 (a.1, (e t).2)
      rw [ht]
    obtain ⟨u, p, hu, hp⟩ := ih t
    refine ⟨u, .cons t s u _ _ hstep p, ?_, ?_⟩
    · rw [hu, DFA.evalFrom_cons, ht]
    · rw [WeightedNFA.pathSum_cons, hp]
      simp [compile, cost, ht]

private theorem regular_costs {L : Language Marked} (hL : L.IsRegular) :
    ∃ n, ∃ A : WeightedNFA Letter (Fin n), A.HasIntegerWeights ∧
      ∀ w, A.sumValue w =
        sInf {z : EReal | ∃ v ∈ L, v.map Prod.fst = w ∧ z = ((cost v : ℝ) : EReal)} := by
  obtain ⟨Q, hQ, D, rfl⟩ := Language.isRegular_iff.mp hL
  let _ := hQ
  let e := (Fintype.equivFin (Q × Fin 5)).symm
  refine ⟨_, compile D e, fun _ _ _ _ => ⟨_, rfl⟩, fun w => ?_⟩
  rw [WeightedNFA.sumValue]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨v, hv, rfl, rfl⟩
    let s := e.symm (D.start, 0)
    have hs : (e s).1 = D.start := by simp [s]
    obtain ⟨t, p, ht, hp⟩ := compile_lift D e s v
    have ha : t ∈ (compile D e).accept := by
      change (e t).1 ∈ D.accept
      rwa [ht, hs]
    exact (iInf_le _ ⟨s, t, hs, ha, p⟩).trans_eq (by simp [hp])
  · apply le_iInf
    intro r
    obtain ⟨v, hv, ht, hp⟩ := compile_path D e r.path
    have hs : (e r.first).1 = D.start := r.starts
    have ha : D.eval v ∈ D.accept := by
      rw [DFA.eval, ← hs, ht]
      exact r.accepts
    exact sInf_le ⟨v, ha, hv, by simp [hp]⟩

private def block {β : Type*} (a b sep : β) (p : Row) : List β :=
  List.replicate p.1 a ++ List.replicate p.2 b ++ [sep]

private def encode (ps : List Row) : List Letter :=
  (ps.map (block 0 1 2)).flatten

private theorem encode_append (ps qs : List Row) : encode (ps ++ qs) = encode ps ++ encode qs := by
  simp [encode]

private theorem encode_cons (p : Row) (ps : List Row) :
    encode (p :: ps) = block 0 1 2 p ++ encode ps := rfl

private theorem block_cancel {p q : Row} {u v : List Letter}
    (h : block 0 1 2 p ++ u = block 0 1 2 q ++ v) : p = q ∧ u = v := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [block, List.append_assoc, List.singleton_append] at h
  have hx : x = x' := by
    have he := congrArg (fun l : List Letter => (l.takeWhile (· == 0)).length) h
    cases y <;> cases y' <;>
      simpa [List.takeWhile_append, List.replicate_succ] using he
  subst x'
  have h := List.append_cancel_left h
  have hy : y = y' := by
    have he := congrArg (fun l : List Letter => (l.takeWhile (· == 1)).length) h
    simpa [List.takeWhile_append] using he
  subst y'
  exact ⟨rfl, List.cons.inj (List.append_cancel_left h) |>.2⟩

private theorem encode_injective : Function.Injective encode := by
  intro ps qs h
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs => simpa [encode, block] using congrArg List.length h
  | cons p ps ih =>
    cases qs with
    | nil => simpa [encode, block] using congrArg List.length h
    | cons q qs =>
      obtain ⟨rfl, htail⟩ := block_cancel h
      rw [ih htail]

private def letterLang {β : Type*} (a : β) : Language β := {[a]}

private theorem regular_letter {β : Type*} (a : β) : (letterLang a).IsRegular :=
  Cslib.Language.IsRegular.char a

private def rowLang {β : Type*} (a b sep : β) : Language β :=
  (letterLang a)∗ * (letterLang b)∗ * letterLang sep

private theorem regular_row {β : Type*} (a b sep : β) : (rowLang a b sep).IsRegular :=
  Cslib.Language.IsRegular.mul
    (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.kstar (regular_letter a))
      (Cslib.Language.IsRegular.kstar (regular_letter b))) (regular_letter sep)

private theorem mem_row {β : Type*} {a b sep : β} {w : List β} :
    w ∈ rowLang a b sep ↔ ∃ p, w = block a b sep p := by
  simp only [rowLang, Language.mem_mul, letterLang, Cslib.Language.mem_kstar_singleton,
    Language.mem_singleton]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, _, rfl, rfl⟩
    exact ⟨(x, y), rfl⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩, _, rfl, rfl⟩

private theorem mem_rowStar {β : Type*} {a b sep : β} {w : List β} :
    w ∈ (rowLang a b sep)∗ ↔ ∃ ps : List Row, w = (ps.map (block a b sep)).flatten := by
  classical
  rw [Language.mem_kstar]
  constructor
  · rintro ⟨ws, rfl, hws⟩
    induction ws with
    | nil => exact ⟨[], rfl⟩
    | cons u us ih =>
      obtain ⟨p, rfl⟩ := mem_row.mp (hws u (by simp))
      obtain ⟨ps, hps⟩ := ih (fun v hv => hws v (by simp [hv]))
      exact ⟨p :: ps, congrArg (block a b sep p ++ ·) hps⟩
  · rintro ⟨ps, rfl⟩
    refine ⟨_, rfl, ?_⟩
    intro u hu
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hu
    exact mem_row.mpr ⟨p, rfl⟩

/-- The regular part of the encoding fixes the first row and requires a zero final countdown. -/
private def shape {β : Type*} (start a b sep : β) : Language β :=
  letterLang start *
    (({block a b sep (1, 0)} : Language β) +
      ({block a b sep (1, 0)} * (rowLang a b sep)∗ * ((letterLang a)∗ * letterLang sep)))

private theorem regular_shape {β : Type*} (start a b sep : β) :
    (shape start a b sep).IsRegular := by
  have hi := Cslib.Language.IsRegular.singleton_word (block a b sep (1, 0))
  apply Cslib.Language.IsRegular.mul (regular_letter start)
  apply Language.IsRegular.add hi
  apply Cslib.Language.IsRegular.mul
  · exact Cslib.Language.IsRegular.mul hi (Cslib.Language.IsRegular.kstar (regular_row a b sep))
  · exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.kstar (regular_letter a))
      (regular_letter sep)

private theorem mem_shape {β : Type*} {start a b sep : β} {w : List β} :
    w ∈ shape start a b sep ↔
      w = start :: block a b sep (1, 0) ∨
      ∃ ps : List Row, ∃ x : ℕ, w = start ::
        (block a b sep (1, 0) ++ (ps.map (block a b sep)).flatten ++ block a b sep (x, 0)) := by
  simp only [shape, Language.mem_mul, Language.mem_add, letterLang, Language.mem_singleton,
    Cslib.Language.mem_kstar_singleton, mem_rowStar]
  constructor
  · rintro ⟨_, rfl, v, hv, rfl⟩
    rcases hv with hv | ⟨_, ⟨_, rfl, _, ⟨ps, rfl⟩, rfl⟩,
      _, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, rfl⟩
    · exact Or.inl (congrArg (start :: ·) hv)
    · exact Or.inr ⟨ps, x, by simp [block]⟩
  · rintro (rfl | ⟨ps, x, rfl⟩)
    · exact ⟨_, rfl, _, Or.inl rfl, rfl⟩
    · exact ⟨_, rfl, _, Or.inr
        ⟨_, ⟨_, rfl, _, ⟨ps, rfl⟩, rfl⟩, _, ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩, rfl⟩, by simp [block]⟩

private def advance (p : Row) : Row :=
  (2 * p.1, if p.2 = 0 then p.1 else p.2 - 1)

private def valid : Set (List Letter) :=
  {w | ∃ ps : List Row, w = 3 :: encode ps ∧
    ps.head? = some (1, 0) ∧ (∃ pre x, ps = pre ++ [(x, 0)]) ∧
    ps.IsChain (fun p q => q = advance p)}

private theorem shape_iff {w : List Letter} :
    w ∈ shape 3 0 1 2 ↔ ∃ ps : List Row, w = 3 :: encode ps ∧
      ps.head? = some (1, 0) ∧ ∃ pre x, ps = pre ++ [(x, 0)] := by
  rw [mem_shape]
  constructor
  · rintro (rfl | ⟨ps, x, rfl⟩)
    · exact ⟨[(1, 0)], rfl, rfl, [], 1, rfl⟩
    · refine ⟨(1, 0) :: (ps ++ [(x, 0)]), ?_, rfl, (1, 0) :: ps, x, rfl⟩
      simp [encode, List.append_assoc]
  · rintro ⟨ps, rfl, hhead, pre, x, hp⟩
    cases pre with
    | nil =>
      have hx : x = 1 := by simpa [hp] using hhead
      exact Or.inl (by simp [hp, hx, encode, block])
    | cons p pre =>
      have hp' : p = (1, 0) := by simpa [hp] using hhead
      subst p
      exact Or.inr ⟨pre, x, by simp [hp, encode, List.append_assoc]⟩

private def zeroMark (a : Letter) : Marked := (a, 2)

private def costedLetters (k : Fin 5) : Language Marked :=
  Set.range (fun a : Letter => [(a, k)])

private theorem regular_costedLetters (k : Fin 5) : (costedLetters k).IsRegular :=
  Cslib.Language.IsRegular.of_finite (Set.finite_range _)

private def plain : Language Marked := (costedLetters 2)∗

private theorem regular_plain : plain.IsRegular :=
  Cslib.Language.IsRegular.kstar (regular_costedLetters 2)

private theorem mem_plain {v : List Marked} :
    v ∈ plain ↔ ∃ w : List Letter, v = w.map zeroMark := by
  rw [plain, Language.mem_kstar]
  constructor
  · rintro ⟨vs, rfl, hs⟩
    induction vs with
    | nil => exact ⟨[], rfl⟩
    | cons u us ih =>
      obtain ⟨a, rfl⟩ := hs u (by simp)
      obtain ⟨w, hw⟩ := ih (fun u hu => hs u (by simp [hu]))
      exact ⟨a :: w, congrArg (zeroMark a :: ·) hw⟩
  · rintro ⟨w, rfl⟩
    refine ⟨w.map (fun a => [zeroMark a]), ?_, ?_⟩
    · induction w with
      | nil => rfl
      | cons a w ih => simp [ih]
    · intro u hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact ⟨a, rfl⟩

private theorem cost_plain (w : List Letter) : cost (w.map zeroMark) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (2 : ℤ) - 2 + cost (w.map zeroMark) = 0
    omega

private theorem map_block {β γ : Type*} (f : β → γ) (a b sep : β) (p : Row) :
    (block a b sep p).map f = block (f a) (f b) (f sep) p := by
  simp [block]

private theorem shape_zero (w : List Letter) :
    w.map zeroMark ∈ shape (zeroMark 3) (zeroMark 0) (zeroMark 1) (zeroMark 2) ↔
      w ∈ shape 3 0 1 2 := by
  simp only [mem_shape]
  constructor
  · intro h
    rcases h with h | ⟨ps, x, h⟩
    · left
      simpa [map_block, Function.comp_def, zeroMark] using congrArg (List.map Prod.fst) h
    · right
      refine ⟨ps, x, ?_⟩
      simpa [map_block, List.map_flatten, List.map_map, Function.comp_def, zeroMark] using
        congrArg (List.map Prod.fst) h
  · rintro (rfl | ⟨ps, x, rfl⟩)
    · left
      simp [map_block]
    · right
      exact ⟨ps, x, by simp [map_block, List.map_flatten, List.map_map, Function.comp_def]⟩

private def badShape : Language Marked :=
  plain ⊓ (shape (zeroMark 3) (zeroMark 0) (zeroMark 1) (zeroMark 2))ᶜ

private theorem regular_badShape : badShape.IsRegular :=
  regular_plain.inf (regular_shape _ _ _ _).compl

private theorem mem_badShape {v : List Marked} :
    v ∈ badShape ↔ ∃ w, v = w.map zeroMark ∧ w ∉ shape 3 0 1 2 := by
  change (v ∈ plain ∧ v ∉ _) ↔ _
  simp only [mem_plain]
  constructor
  · rintro ⟨⟨w, rfl⟩, h⟩
    exact ⟨w, rfl, mt (shape_zero w).mpr h⟩
  · rintro ⟨w, rfl, h⟩
    exact ⟨⟨w, rfl⟩, mt (shape_zero w).mp h⟩

private def unitCost : Language Marked := costedLetters 3 * plain

private theorem regular_unitCost : unitCost.IsRegular :=
  Cslib.Language.IsRegular.mul (regular_costedLetters 3) regular_plain

private theorem mem_unitCost {v : List Marked} :
    v ∈ unitCost ↔ ∃ (a : Letter) (w : List Letter), v = (a, 3) :: w.map zeroMark := by
  rw [unitCost, Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, hv, rfl⟩
    obtain ⟨w, rfl⟩ := mem_plain.mp hv
    exact ⟨a, w, rfl⟩
  · rintro ⟨a, w, rfl⟩
    exact ⟨[(a, 3)], ⟨a, rfl⟩, _, mem_plain.mpr ⟨w, rfl⟩, rfl⟩

private def signedMark (flip : Bool) (m : Fin 5) : Fin 5 := if flip then m.rev else m

private def markBlock (flip : Bool) (marks : Fin 5 × Fin 5 × Fin 5) (p : Row) : List Marked :=
  block (0, signedMark flip marks.1) (1, signedMark flip marks.2.1)
    (2, signedMark flip marks.2.2) p

private def firstMarks (i : Fin 3) : Fin 5 × Fin 5 × Fin 5 :=
  if i = 0 then (0, 2, 2) else if i = 1 then (1, 2, 2) else (2, 1, 3)

private def nextMarks (i : Fin 3) : Fin 5 × Fin 5 × Fin 5 :=
  if i = 0 then (3, 2, 2) else (2, 3, 2)

private def applicable (i : Fin 3) (p : Row) : Prop :=
  if i = 0 then True else if i = 1 then p.2 = 0 else 0 < p.2

private def discrepancy (i : Fin 3) (p q : Row) : ℤ :=
  if i = 0 then (q.1 : ℤ) - 2 * p.1
  else if i = 1 then (q.2 : ℤ) - p.1 else (q.2 : ℤ) - p.2 + 1

private theorem all_checks {p q : Row} :
    (∀ i, applicable i p → discrepancy i p q = 0) ↔ q = advance p := by
  have h0 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  constructor
  · intro h
    have hx := h 0 (by simp [applicable])
    rw [discrepancy, ite_eq_left rfl] at hx
    apply Prod.ext
    · exact_mod_cast (sub_eq_zero.mp hx)
    · by_cases hp : p.2 = 0
      · have hy := h 1 (by simpa [applicable] using hp)
        simp [discrepancy] at hy
        simpa [advance, hp] using (Int.ofNat_inj.mp (sub_eq_zero.mp hy))
      · have hy := h 2 (by simpa [applicable, Nat.pos_iff_ne_zero] using hp)
        simp [discrepancy] at hy
        simp only [advance, hp, ite_false]
        omega
  · rintro rfl i hi
    rcases h0 i with rfl | rfl | rfl <;>
      simp_all [applicable, discrepancy, advance]
    omega

private def firstBlockLang (i : Fin 3) (flip : Bool) : Language Marked :=
  let marks := firstMarks i
  let a : Marked := (0, signedMark flip marks.1)
  let b : Marked := (1, signedMark flip marks.2.1)
  let sep : Marked := (2, signedMark flip marks.2.2)
  if i = 0 then rowLang a b sep
  else if i = 1 then (letterLang a)∗ * letterLang sep
  else (letterLang a)∗ * (letterLang b * (letterLang b)∗) * letterLang sep

private theorem regular_firstBlock (i : Fin 3) (flip : Bool) :
    (firstBlockLang i flip).IsRegular := by
  unfold firstBlockLang
  split
  · exact regular_row _ _ _
  · split
    · exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.kstar (regular_letter _))
        (regular_letter _)
    · apply Cslib.Language.IsRegular.mul _ (regular_letter _)
      apply Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.kstar (regular_letter _))
      exact Cslib.Language.IsRegular.mul (regular_letter _)
        (Cslib.Language.IsRegular.kstar (regular_letter _))

private theorem mem_firstBlock {i : Fin 3} {flip : Bool} {v : List Marked} :
    v ∈ firstBlockLang i flip ↔ ∃ p, applicable i p ∧ v = markBlock flip (firstMarks i) p := by
  by_cases hi : i = 0
  · simp [firstBlockLang, hi, applicable, markBlock, mem_row]
  by_cases hj : i = 1
  · simp only [firstBlockLang, applicable, ite_eq_right hi, ite_eq_left hj, Language.mem_mul,
      letterLang, Cslib.Language.mem_kstar_singleton, Language.mem_singleton]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩
      exact ⟨(x, 0), rfl, by simp [markBlock, block]⟩
    · rintro ⟨⟨x, _⟩, rfl, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, _, rfl, by simp [markBlock, block]⟩
  · simp only [firstBlockLang, applicable, ite_eq_right hi, ite_eq_right hj, Language.mem_mul,
      letterLang, Cslib.Language.mem_kstar_singleton, Language.mem_singleton]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨_, rfl, _, ⟨y, rfl⟩, rfl⟩, rfl⟩, _, rfl, rfl⟩
      exact ⟨(x, y + 1), Nat.succ_pos _, by simp [markBlock, block, List.replicate_succ]⟩
    · rintro ⟨⟨x, y⟩, hy, rfl⟩
      cases y with
      | zero => exact (Nat.not_lt_zero _ hy).elim
      | succ y =>
        exact ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨_, rfl, _, ⟨y, rfl⟩, rfl⟩, rfl⟩, _, rfl,
          by simp [markBlock, block, List.replicate_succ]⟩

private def padding : Language Marked :=
  (rowLang (zeroMark 0) (zeroMark 1) (zeroMark 2))∗

private def testing (i : Fin 3) (flip : Bool) : Language Marked :=
  letterLang (3, 3) *
    (padding * firstBlockLang i flip *
      rowLang (0, signedMark flip (nextMarks i).1) (1, signedMark flip (nextMarks i).2.1)
        (2, signedMark flip (nextMarks i).2.2) * padding)

private theorem regular_testing (i : Fin 3) (flip : Bool) : (testing i flip).IsRegular := by
  have hp : padding.IsRegular := Cslib.Language.IsRegular.kstar (regular_row _ _ _)
  apply Cslib.Language.IsRegular.mul (regular_letter _)
  apply Cslib.Language.IsRegular.mul _ hp
  apply Cslib.Language.IsRegular.mul _ (regular_row _ _ _)
  exact Cslib.Language.IsRegular.mul hp (regular_firstBlock i flip)

private def zeroRows (ps : List Row) : List Marked :=
  (ps.map (block (zeroMark 0) (zeroMark 1) (zeroMark 2))).flatten

private theorem zeroRows_eq (ps : List Row) : zeroRows ps = (encode ps).map zeroMark := by
  simp [zeroRows, encode, List.map_flatten, List.map_map, Function.comp_def, map_block]

private def checkWord (i : Fin 3) (flip : Bool) (pre : List Row) (p q : Row) (post : List Row) :
    List Marked :=
  (3, 3) :: (zeroRows pre ++ markBlock flip (firstMarks i) p ++
    markBlock flip (nextMarks i) q ++ zeroRows post)

private theorem mem_testing {i : Fin 3} {flip : Bool} {v : List Marked} :
    v ∈ testing i flip ↔ ∃ pre p q post, applicable i p ∧ v = checkWord i flip pre p q post := by
  simp only [testing, padding, Language.mem_mul, letterLang, Language.mem_singleton,
    mem_rowStar, mem_firstBlock, mem_row]
  constructor
  · rintro ⟨_, rfl, _, ⟨_, ⟨_, ⟨_, ⟨pre, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩,
      _, ⟨q, rfl⟩, rfl⟩, _, ⟨post, rfl⟩, rfl⟩, rfl⟩
    exact ⟨pre, p, q, post, hp, rfl⟩
  · rintro ⟨pre, p, q, post, hp, rfl⟩
    exact ⟨_, rfl, _, ⟨_, ⟨_, ⟨_, ⟨pre, rfl⟩, _, ⟨p, hp, rfl⟩, rfl⟩,
      _, ⟨q, rfl⟩, rfl⟩, _, ⟨post, rfl⟩, rfl⟩, rfl⟩

private theorem check_projection (i flip pre p q post) :
    (checkWord i flip pre p q post).map Prod.fst = 3 :: encode (pre ++ p :: q :: post) := by
  simp [checkWord, zeroRows_eq, encode_append, encode_cons, markBlock,
    map_block, List.map_map, Function.comp_def, zeroMark, List.append_assoc]

private theorem cost_block (a b sep : Marked) (p : Row) :
    cost (block a b sep p) =
      p.1 * ((a.2.val : ℤ) - 2) + p.2 * ((b.2.val : ℤ) - 2) + ((sep.2.val : ℤ) - 2) := by
  simp [cost, block, List.sum_replicate, add_assoc]

private theorem check_cost (i flip pre p q post) :
    cost (checkWord i flip pre p q post) =
      1 + (if flip then -1 else 1) * discrepancy i p q := by
  change (3 : ℤ) - 2 + cost (_ ++ _ ++ _ ++ _) = _
  simp only [cost_append, zeroRows_eq, cost_plain, zero_add, add_zero, markBlock, cost_block]
  fin_cases i <;> cases flip <;>
    norm_num [firstMarks, nextMarks, signedMark, Fin.rev, discrepancy] <;> ring

private def checks : Language Marked := ⨆ j : Fin 3 × Bool, testing j.1 j.2

private theorem regular_checks : checks.IsRegular := by
  simpa [checks] using (Cslib.Language.IsRegular.iSup
    (s := (Set.univ : Set (Fin 3 × Bool))) (fun j _ => regular_testing j.1 j.2))

private def certificates : Language Marked := unitCost + badShape + checks

private theorem regular_certificates : certificates.IsRegular :=
  (regular_unitCost.add regular_badShape).add regular_checks

private def values (L : Language Marked) (w : List Letter) : Set EReal :=
  {z | ∃ v ∈ L, v.map Prod.fst = w ∧ z = ((cost v : ℝ) : EReal)}

private theorem values_valid {w : List Letter} (hw : w ∈ valid) :
    values certificates w = {1} := by
  classical
  obtain ⟨ps, rfl, hhead, hlast, hchain⟩ := hw
  have hshape := shape_iff.mpr ⟨ps, rfl, hhead, hlast⟩
  ext z
  constructor
  · rintro ⟨v, hv, hvw, rfl⟩
    simp only [certificates, Language.mem_add] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨a, w, rfl⟩ := mem_unitCost.mp hv
      have hc : cost ((a, 3) :: w.map zeroMark) = 1 := by
        change (3 : ℤ) - 2 + cost (w.map zeroMark) = 1
        rw [cost_plain]
        norm_num
      simp [hc]
    · obtain ⟨w, rfl, hw⟩ := mem_badShape.mp hv
      have he : w = 3 :: encode ps := by
        simpa [List.map_map, Function.comp_def, zeroMark] using hvw
      exact (hw (he.symm ▸ hshape)).elim
    · obtain ⟨⟨i, flip⟩, hv⟩ := Language.mem_iSup.mp hv
      obtain ⟨pre, p, q, post, hp, rfl⟩ := mem_testing.mp hv
      rw [check_projection] at hvw
      have he := encode_injective (List.cons.inj hvw).2
      have hd := List.isChain_iff_forall_rel_of_append_cons_cons.mp hchain he.symm
      simp [check_cost, all_checks.mpr hd i hp]
  · rintro rfl
    refine ⟨(3, 3) :: (encode ps).map zeroMark, ?_, ?_, ?_⟩
    · exact (Language.mem_add _ _ _).mpr (Or.inl ((Language.mem_add _ _ _).mpr
        (Or.inl (mem_unitCost.mpr ⟨3, _, rfl⟩))))
    · simp [List.map_map, Function.comp_def, zeroMark]
    · change (1 : EReal) = (((3 : ℤ) - 2 + cost ((encode ps).map zeroMark) : ℤ) : ℝ)
      rw [cost_plain]
      norm_num

private theorem values_invalid {w : List Letter} (hw : w ∉ valid) :
    ∃ z ∈ values certificates w, z ≤ 0 := by
  classical
  by_cases hs : w ∈ shape 3 0 1 2
  · obtain ⟨ps, rfl, hhead, hlast⟩ := shape_iff.mp hs
    have hc : ¬ ps.IsChain (fun p q => q = advance p) :=
      fun hc => hw ⟨ps, rfl, hhead, hlast, hc⟩
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
    push Not at hc
    obtain ⟨p, q, pre, post, rfl, hneq⟩ := hc
    have he : ¬ ∀ i, applicable i p → discrepancy i p q = 0 :=
      fun h => hneq (all_checks.mp h)
    push Not at he
    obtain ⟨i, hi, hd⟩ := he
    let flip : Bool := decide (0 < discrepancy i p q)
    let v := checkWord i flip pre p q post
    have hc : cost v ≤ 0 := by
      rw [check_cost]
      by_cases h : 0 < discrepancy i p q
      · simp [flip, h]
        omega
      · simp [flip, h]
        omega
    refine ⟨_, ⟨v, ?_, check_projection i flip pre p q post, rfl⟩, ?_⟩
    · exact (Language.mem_add _ _ _).mpr (Or.inr (Language.mem_iSup.mpr
        ⟨(i, flip), mem_testing.mpr ⟨pre, p, q, post, hi, rfl⟩⟩))
    · exact_mod_cast hc
  · refine ⟨0, ⟨w.map zeroMark, ?_, ?_, by simp [cost_plain]⟩, le_rfl⟩
    · exact (Language.mem_add _ _ _).mpr (Or.inl ((Language.mem_add _ _ _).mpr
        (Or.inr (mem_badShape.mpr ⟨w, rfl, hs⟩))))
    · simp [List.map_map, Function.comp_def, zeroMark]

private theorem values_capped (w : List Letter) :
    values (certificates + plain) w = values certificates w ∪ {0} := by
  ext z
  constructor
  · rintro ⟨v, hv, hp, rfl⟩
    rcases (Language.mem_add _ _ _).mp hv with hv | hv
    · exact Or.inl ⟨v, hv, hp, rfl⟩
    · obtain ⟨u, rfl⟩ := mem_plain.mp hv
      exact Or.inr (by simp [cost_plain])
  · rintro (⟨v, hv, hp, rfl⟩ | rfl)
    · exact ⟨v, (Language.mem_add _ _ _).mpr (Or.inl hv), hp, rfl⟩
    · exact ⟨w.map zeroMark, (Language.mem_add _ _ _).mpr (Or.inr (mem_plain.mpr ⟨w, rfl⟩)),
        by simp [List.map_map, Function.comp_def, zeroMark], by simp [cost_plain]⟩

private theorem values_lower (L : Language Marked) (w : List Letter) :
    (((-2 * (w.length : ℝ)) : ℝ) : EReal) ≤ sInf (values L w) := by
  have hcost (v : List Marked) : -2 * (v.length : ℤ) ≤ cost v := by
    induction v with
    | nil => simp [cost]
    | cons a v ih =>
      change -2 * ((v.length : ℤ) + 1) ≤ (a.2.val : ℤ) - 2 + cost v
      omega
  apply le_sInf
  rintro z ⟨v, _, hv, rfl⟩
  have hl := congrArg List.length hv
  simp only [List.length_map] at hl
  rw [← hl]
  exact EReal.coe_le_coe_iff.mpr (by exact_mod_cast hcost v)

private def runRow : ℕ → Row
  | 0 => (1, 0)
  | n + 1 => advance (runRow n)

private theorem runRow_first (n : ℕ) : (runRow n).1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runRow, advance, ih, pow_succ, mul_comm]

private theorem runRow_second_le (n : ℕ) : (runRow n).2 ≤ (runRow n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [runRow, advance]
    split <;> omega

private def rows (n : ℕ) : List Row := (List.range (n + 1)).map runRow

private theorem rows_succ (n : ℕ) : rows (n + 1) = rows n ++ [runRow (n + 1)] := by
  simp only [rows, List.range_succ (n := n + 1), List.map_append, List.map_cons, List.map_nil]

private theorem rows_chain (n : ℕ) : (rows n).IsChain (fun p q => q = advance p) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp [rows, runRow]

private theorem eq_rows {ps : List Row} (hh : ps.head? = some (1, 0))
    (hc : ps.IsChain (fun p q => q = advance p)) :
    ps = rows (ps.length - 1) := by
  have hlen : 0 < ps.length := by
    cases ps <;> simp_all
  have hget (i : ℕ) (hi : i < ps.length) : ps[i] = runRow i := by
    induction i with
    | zero =>
      cases ps with
      | nil => simp at hh
      | cons p ps => simpa [runRow] using hh
    | succ i ih =>
      rw [List.isChain_iff_getElem.mp hc i hi, ih (by omega)]
      rfl
  apply List.ext_getElem
  · simp [rows]; omega
  · intro i hi hi'
    simpa [rows] using hget i hi

private theorem rows_last (n : ℕ) : (rows n).getLast? = some (runRow n) := by
  cases n with
  | zero => rfl
  | succ n => simp [rows_succ]

private theorem rows_head (n : ℕ) : (rows n).head? = some (1, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rows_succ, List.head?_append, ih]

private def checkpoint : ℕ → ℕ
  | 0 => 0
  | n + 1 => checkpoint n + (2 ^ checkpoint n + 1)

private theorem checkpoint_strict : StrictMono checkpoint :=
  strictMono_nat_of_lt_succ fun n => by
    rw [checkpoint]
    exact lt_add_of_pos_right _ (Nat.succ_pos _)

private theorem le_checkpoint (n : ℕ) : n ≤ checkpoint n := checkpoint_strict.id_le n

private theorem countdown {t : ℕ} (ht : (runRow t).2 = 0) (j : ℕ) (hj : j ≤ 2 ^ t) :
    (runRow (t + 1 + j)).2 = 2 ^ t - j := by
  induction j with
  | zero => simp [runRow, advance, ht, runRow_first]
  | succ j ih =>
    have e := ih (by omega)
    have hp : 2 ^ t - j ≠ 0 := by omega
    rw [Nat.add_succ, runRow]
    simp only [advance, e, hp, ite_false]
    omega

private theorem checkpoint_zero (n : ℕ) : (runRow (checkpoint n)).2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [checkpoint, Nat.add_comm (2 ^ checkpoint n) 1, Nat.add_assoc]
      using countdown ih (2 ^ checkpoint n) le_rfl

private theorem zero_checkpoint {t : ℕ} (ht : (runRow t).2 = 0) :
    ∃ n, t = checkpoint n := by
  have h : ∃ n, t < checkpoint (n + 1) :=
    ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (le_checkpoint (t + 1))⟩
  let n := Nat.find h
  have hu : t < checkpoint (n + 1) := Nat.find_spec h
  have hl : checkpoint n ≤ t := by
    cases hn : n with
    | zero => simp [checkpoint]
    | succ k =>
      apply Nat.le_of_not_gt
      intro hk
      have hkn : k < Nat.find h := by change k < n; omega
      exact Nat.find_min h hkn (by simpa [hn] using hk)
  refine ⟨n, le_antisymm ?_ hl⟩
  by_contra hn
  have he : t = checkpoint n + 1 + (t - (checkpoint n + 1)) := by omega
  have hj : t - (checkpoint n + 1) < 2 ^ checkpoint n := by
    simp only [checkpoint] at hu
    omega
  have hz := countdown (checkpoint_zero n) _ hj.le
  rw [← he, ht] at hz
  omega

private def checkpointWord (n : ℕ) : List Letter := 3 :: encode (rows (checkpoint n))

private theorem valid_eq_range : valid = Set.range checkpointWord := by
  ext w
  constructor
  · rintro ⟨ps, rfl, hh, ⟨pre, x, hp⟩, hc⟩
    obtain ⟨n, hn⟩ : ∃ n, ps = rows n := ⟨_, eq_rows hh hc⟩
    have hz : (runRow n).2 = 0 := by
      have he := (rows_last n).symm.trans (congrArg List.getLast? (hn.symm.trans hp))
      simpa using congrArg (Option.map Prod.snd) he
    obtain ⟨j, rfl⟩ := zero_checkpoint hz
    exact ⟨j, congrArg (fun ps => 3 :: encode ps) hn.symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨_, rfl, rows_head _, ?_, rows_chain _⟩
    cases hn : checkpoint n with
    | zero => exact ⟨[], 1, rfl⟩
    | succ k =>
      refine ⟨rows k, (runRow (k + 1)).1, ?_⟩
      rw [rows_succ]
      have hz := checkpoint_zero n
      rw [hn] at hz
      rw [← hz]

private def exponentAt (n : ℕ) : ℕ := (3 :: encode (rows n)).length + 1

private theorem exponentAt_succ (n : ℕ) :
    exponentAt (n + 1) = exponentAt n + (runRow (n + 1)).1 + (runRow (n + 1)).2 + 1 := by
  simp [exponentAt, rows_succ, encode, block]
  omega

private theorem exponentAt_strict : StrictMono exponentAt :=
  strictMono_nat_of_lt_succ fun n => by rw [exponentAt_succ]; omega

private theorem exponentAt_bounds (n : ℕ) : 2 ^ n ≤ exponentAt n ∧ exponentAt n ≤ 6 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := runRow_second_le (n + 1)
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    rw [exponentAt_succ, runRow_first] at *
    rw [pow_succ] at *
    omega

private theorem exponent_gaps :
    Tendsto (fun n => (exponentAt (checkpoint (n + 1)) : ℝ) / exponentAt (checkpoint n))
      atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * r)
  filter_upwards [eventually_ge_atTop N] with n hn
  have ht : n ≤ checkpoint n := le_checkpoint n
  have hpow : n ≤ 2 ^ (2 ^ checkpoint n + 1) := by
    have h₁ : checkpoint n < 2 ^ checkpoint n := Nat.lt_two_pow_self
    have h₂ : 2 ^ checkpoint n + 1 < 2 ^ (2 ^ checkpoint n + 1) := Nat.lt_two_pow_self
    omega
  have hmul : n * 2 ^ checkpoint n ≤ 2 ^ checkpoint (n + 1) := by
    rw [checkpoint, pow_add, mul_comm n]
    exact Nat.mul_le_mul_left _ hpow
  have hlo := (exponentAt_bounds (checkpoint (n + 1))).1
  have hhi := (exponentAt_bounds (checkpoint n)).2
  have hstep : n * exponentAt (checkpoint n) ≤ 6 * exponentAt (checkpoint (n + 1)) := by
    calc
      _ ≤ n * (6 * 2 ^ checkpoint n) := Nat.mul_le_mul_left _ hhi
      _ = 6 * (n * 2 ^ checkpoint n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hmul.trans hlo)
  have hstep' : (n : ℝ) * (exponentAt (checkpoint n) : ℝ) ≤
      6 * (exponentAt (checkpoint (n + 1)) : ℝ) := by exact_mod_cast hstep
  have hn' : 6 * r ≤ (n : ℝ) :=
    hN.le.trans (by exact_mod_cast hn)
  have hpos : (0 : ℝ) < exponentAt (checkpoint n) := by unfold exponentAt; positivity
  rw [le_div_iff₀ hpos]
  nlinarith only [hstep', mul_le_mul_of_nonneg_right hn' hpos.le]

private noncomputable def law : Measure (List Letter) := (StoppingSource.uniform Letter).wordLaw

private theorem measure_valid :
    ∃ d : ℝ, Transcendental ℚ d ∧ 0 ≤ d ∧ law valid = ENNReal.ofReal d := by
  let a := exponentAt ∘ checkpoint
  let d : ℝ := ∑' n, ((5 : ℝ)⁻¹) ^ a n
  have ha : StrictMono a := exponentAt_strict.comp checkpoint_strict
  have hs : Summable (fun n => ((5 : ℝ)⁻¹) ^ a n) :=
    (summable_geometric_of_lt_one (r := (5 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp_injective
      ha.injective
  have hpos : ∀ n : ℕ, 0 ≤ ((5 : ℝ)⁻¹) ^ a n := fun _ => by positivity
  have htr : Transcendental ℚ d := by
    intro hd
    exact (liouville_of_exponent_gaps (b := 5) (by decide) ha (by decide)
      exponent_gaps).transcendental ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hd)
  refine ⟨d, htr, tsum_nonneg hpos, ?_⟩
  have hword : Function.Injective checkpointWord := by
    intro i j h
    apply ha.injective
    exact congrArg (fun w : List Letter => w.length + 1) h
  have he : valid = ⋃ n, ({checkpointWord n} : Set (List Letter)) := by
    rw [valid_eq_range, Set.iUnion_singleton_eq_range]
  rw [he, measure_iUnion, ENNReal.ofReal_tsum_of_nonneg hpos hs]
  · congr 1 with n
    simp only [law, StoppingSource.wordLaw_singleton, StoppingSource.uniform_wordMass,
      Fintype.card_fin]
    change ((4 : ℝ≥0∞) + 1)⁻¹ ^ a n = ENNReal.ofReal (((5 : ℝ)⁻¹) ^ a n)
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · intro i j hij
    simp [hword.ne hij]
  · exact fun _ => measurableSet_singleton _

private theorem length_integral_finite :
    (∫⁻ w : List Letter, 2 * (w.length : ℝ≥0∞) ∂law) ≠ ∞ := by
  classical
  rw [lintegral_countable',
    ← List.equivSigmaTuple.symm.tsum_eq (fun w : List Letter => _ * law {w}), tsum_sigma']
  have he (n : ℕ) :
      (∑' f : Fin n → Letter, 2 * ((List.equivSigmaTuple.symm ⟨n, f⟩).length : ℝ≥0∞) *
          law {List.equivSigmaTuple.symm ⟨n, f⟩}) =
        ENNReal.ofReal ((2 / 5 : ℝ) * (n : ℝ) * (4 / 5 : ℝ) ^ n) := by
    simp [law, StoppingSource.uniform_wordMass, tsum_fintype, nsmul_eq_mul, pow_succ,
      ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_natCast, div_eq_mul_inv,
      mul_pow, mul_assoc, mul_comm, mul_left_comm, ← ENNReal.inv_pow]
    norm_num
  simp_rw [he]
  apply Summable.tsum_ofReal_ne_top
  simpa only [pow_one, mul_assoc] using
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (r := (4 / 5 : ℝ)) (by norm_num [Real.norm_eq_abs])).mul_left (2 / 5 : ℝ)

private theorem cdf_of_values {n : ℕ} (A : WeightedNFA Letter (Fin n))
    (hgood : ∀ w ∈ valid, A.sumValue w = 1)
    (hbad : ∀ w ∉ valid, A.sumValue w ≤ 0) :
    ∃ d : ℝ, Transcendental ℚ d ∧ wordCDF law A.sumValue 0 = ENNReal.ofReal d ∧ 0 ≤ d := by
  obtain ⟨d, htr, hd, hm⟩ := measure_valid
  have hpro : IsProbabilityMeasure law := by unfold law; infer_instance
  have htop : law valid ≠ ∞ := measure_ne_top _ _
  have hd1 : d ≤ 1 := by
    have h : law valid ≤ 1 := prob_le_one
    rw [hm, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h
  have hset : {w | A.sumValue w ≤ (0 : EReal)} = validᶜ := by
    ext w
    by_cases hw : w ∈ valid
    · simp [hw, hgood w hw]
    · simp [hw, hbad w hw]
  refine ⟨1 - d, ?_, ?_, sub_nonneg.mpr hd1⟩
  · intro h
    apply htr
    simpa using (isAlgebraic_one (R := ℚ) (A := ℝ)).sub h
  · change law {w | A.sumValue w ≤ (0 : EReal)} = _
    rw [hset, measure_compl (by trivial) htop, measure_univ, hm, ENNReal.ofReal_sub 1 hd,
      ENNReal.ofReal_one]

private theorem expectation_of_values {n m : ℕ} (A : WeightedNFA Letter (Fin n))
    (B : WeightedNFA Letter (Fin m)) (hcap : ∀ w, B.sumValue w = min (A.sumValue w) 0)
    (hgood : ∀ w ∈ valid, A.sumValue w = 1)
    (hbad : ∀ w ∉ valid, A.sumValue w ≤ 0)
    (hlower : ∀ w, (((-2 * (w.length : ℝ)) : ℝ) : EReal) ≤ A.sumValue w) :
    (∃ e : ℝ, Transcendental ℚ e ∧ signedMean law A.sumValue = e) ∨
      (∃ e : ℝ, Transcendental ℚ e ∧ signedMean law B.sumValue = e) := by
  classical
  obtain ⟨d, hd, hd0, hm⟩ := measure_valid
  let N := ∫⁻ w, (-(A.sumValue w)).toENNReal ∂law
  have hN : N ≠ ∞ := by
    apply ne_top_of_le_ne_top length_integral_finite
    apply lintegral_mono
    intro w
    have h : -(A.sumValue w) ≤ ((2 * (w.length : ℝ) : ℝ) : EReal) := by
      have hh := EReal.neg_le_neg_iff.mpr (hlower w)
      rwa [← EReal.coe_neg, neg_mul, neg_neg] at hh
    simpa only [EReal.real_coe_toENNReal, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_natCast, (by norm_num : ENNReal.ofReal (2 : ℝ) = 2)]
      using EReal.toENNReal_le_toENNReal h
  have hpositive : (fun w => (A.sumValue w).toENNReal) = valid.indicator (fun _ => 1) := by
    funext w
    by_cases hw : w ∈ valid
    · rw [Set.indicator_of_mem hw, hgood w hw]
      change ((1 : ℝ) : EReal).toENNReal = 1
      rw [EReal.real_coe_toENNReal, ENNReal.ofReal_one]
    · simp [hw, EReal.toENNReal_of_nonpos (hbad w hw)]
  have hnegative : (fun w => (-(B.sumValue w)).toENNReal) =
      (fun w => (-(A.sumValue w)).toENNReal) := by
    funext w
    by_cases hw : w ∈ valid
    · simp [hcap, hgood w hw, EReal.toENNReal_of_nonpos]
    · rw [hcap, min_eq_left (hbad w hw)]
  have hA : signedMean law A.sumValue = ((d - N.toReal : ℝ) : EReal) := by
    rw [signedMean, hpositive, lintegral_indicator (by trivial : MeasurableSet valid)]
    rw [setLIntegral_one, hm, EReal.coe_ennreal_ofReal, max_eq_left hd0, EReal.coe_sub]
    exact congrArg (fun x : EReal => (d : EReal) - x) (EReal.coe_ennreal_toReal hN).symm
  have hB : signedMean law B.sumValue = ((-N.toReal : ℝ) : EReal) := by
    have hb : (fun w => (B.sumValue w).toENNReal) = fun _ => 0 := by
      funext w
      exact EReal.toENNReal_of_nonpos ((hcap w).trans_le (min_le_right _ _))
    rw [signedMean, hb, hnegative, lintegral_zero, EReal.coe_ennreal_zero,
      zero_sub, EReal.coe_neg, EReal.coe_ennreal_toReal hN]
  by_cases h : Transcendental ℚ (-N.toReal)
  · exact Or.inr ⟨_, h, hB⟩
  · refine Or.inl ⟨_, ?_, hA⟩
    change ¬ ¬ IsAlgebraic ℚ (-N.toReal) at h
    rw [not_not] at h
    intro h'
    exact hd (by simpa using h'.sub h)

/-- Theorem 6(1). For uniform letter-or-stop draws there is an integer-weight
sum automaton with a transcendental CDF height at a rational threshold, and there is an
integer-weight sum automaton with a finite transcendental expectation. -/
public theorem exists_transcendental_sum :
    (∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ (r : ℚ) (d : ℝ), Transcendental ℚ d ∧
        wordCDF (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue r = ENNReal.ofReal d ∧
        0 ≤ d) ∧
    (∃ k n : ℕ, ∃ A : WeightedNFA (Fin (k + 1)) (Fin n), A.HasIntegerWeights ∧
      ∃ e : ℝ, Transcendental ℚ e ∧
        signedMean (StoppingSource.uniform (Fin (k + 1))).wordLaw A.sumValue = e)
    := by
  obtain ⟨n, A, hA, hval⟩ := regular_costs regular_certificates
  obtain ⟨m, B, hB, hval'⟩ := regular_costs (regular_certificates.add regular_plain)
  change ∀ w, A.sumValue w = sInf (values certificates w) at hval
  change ∀ w, B.sumValue w = sInf (values (certificates + plain) w) at hval'
  have hgood : ∀ w ∈ valid, A.sumValue w = 1 := by
    intro w hw
    rw [hval, values_valid hw, sInf_singleton]
  have hbad : ∀ w ∉ valid, A.sumValue w ≤ 0 := by
    intro w hw
    obtain ⟨z, hz, hz0⟩ := values_invalid hw
    exact (hval w).trans_le ((sInf_le hz).trans hz0)
  have hcap : ∀ w, B.sumValue w = min (A.sumValue w) 0 := by
    intro w
    rw [hval', values_capped, sInf_union, sInf_singleton, hval]
  constructor
  · obtain ⟨d, hd, he, hpos⟩ := cdf_of_values A hgood hbad
    exact ⟨3, n, A, hA, 0, d, hd, by simpa [law] using he, hpos⟩
  · rcases expectation_of_values A B hcap hgood hbad
        (fun w => (hval w).symm ▸ values_lower certificates w) with h | h
    · exact ⟨3, n, A, hA, h⟩
    · exact ⟨3, m, B, hB, h⟩

end Cslib.Automata.WordProbability
