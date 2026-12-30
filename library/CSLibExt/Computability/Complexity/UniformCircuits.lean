/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Tactic.FunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.Situation
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Circuits of polynomial-time maps

A circuit is a list of CIRCUIT SAT gates, evaluated by
`MetaMathlibExt.Complexity.NPComplete.CircuitSat.EvalCircuit`. This module proves that the
evaluation of circuits is polynomial-time, and that every polynomial-time map is computed by
circuits that a polynomial-time map writes down.

## Main results

* `Cslib.Complexity.UniformCircuits.polyRaw_evalCircuit`: evaluating a circuit is polynomial-time.
* `Cslib.Complexity.UniformCircuits.exists_polyRaw_circuit`: if `g (a, x)` is polynomial-time, with
  lengths of `x` and of `g (a, x)` that are written in unary from `a` in polynomial time, then some
  polynomial-time map sends `a` to a circuit whose last gate values on `x` are `g (a, x)`.

Source: derived here.
-/

set_option autoImplicit false

namespace Cslib.Complexity.UniformCircuits

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyBlocks polyDelimit unframeBits
  unframeBits_encode)
open Cslib.Complexity.CookLevin.Situation _root_.Turing
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-! ### Evaluating circuits -/

-- Evaluation of further gates after the values `vals`.
private def run (x vals : List Bool) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  gs.foldl (fun vals g => vals ++ [GateValue x vals g]) vals

private theorem run_append (x vals : List Bool) (gs hs : List (ℕ × ℕ × ℕ)) :
    run x vals (gs ++ hs) = run x (run x vals gs) hs := List.foldl_append

private theorem run_cons (x vals : List Bool) (g : ℕ × ℕ × ℕ) (gs : List (ℕ × ℕ × ℕ)) :
    run x vals (g :: gs) = run x (vals ++ [GateValue x vals g]) gs := rfl

private theorem length_run (x : List Bool) (gs : List (ℕ × ℕ × ℕ)) : ∀ vals : List Bool,
    (run x vals gs).length = vals.length + gs.length := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro vals
    rw [run_cons, ih, List.length_append, List.length_singleton, List.length_cons]
    ring

private theorem circuitRef_eq (x vals : List Bool) (i : ℕ) :
    CircuitRef x vals i = (x ++ vals).getD i false := by
  unfold CircuitRef
  split_ifs with h
  · exact (List.getD_append _ _ _ _ h).symm
  · exact (List.getD_append_right _ _ _ _ (by omega)).symm

private theorem gateValue_eq (x vals : List Bool) (g : ℕ × ℕ × ℕ) :
    GateValue x vals g =
      if g.1 = 0 then (x ++ vals).getD g.2.1 false && (x ++ vals).getD g.2.2 false
      else if g.1 = 1 then (x ++ vals).getD g.2.1 false || (x ++ vals).getD g.2.2 false
      else if g.1 = 2 then !(x ++ vals).getD g.2.1 false
      else if g.1 = 3 then x.getD g.2.1 false
      else decide (g.1 = 4) := by
  obtain ⟨o, a, b⟩ := g
  match o with
  | 0 | 1 | 2 => simp [GateValue, circuitRef_eq]
  | 3 | 4 | o + 5 => simp [GateValue]

-- If the maps sending `a` to a bit string `x a` and to a circuit `C a`, a list of CIRCUIT SAT
-- gates, are raw polynomial-time, then so is the map sending `a` to the list of the gate values of
-- `C a` on the input `x a`.
@[fun_prop]
public theorem polyRaw_evalCircuit {α : Type} [BitstringEncoding α] {x : α → List Bool}
    {C : α → List (ℕ × ℕ × ℕ)} (hx : PolyRaw x) (hC : PolyRaw C) :
    PolyRaw fun a => EvalCircuit (x a) (C a) := by
  have hf : PolyRaw fun p : (List Bool × List Bool) × (ℕ × ℕ × ℕ) =>
      (p.1.1, p.1.2 ++ [GateValue p.1.1 p.1.2 p.2]) := by
    simp only [gateValue_eq]
    fun_prop
  have h (x : List Bool) (C : List (ℕ × ℕ × ℕ)) : ∀ vals : List Bool,
      C.foldl (fun c g => (c.1, c.2 ++ [GateValue c.1 c.2 g])) (x, vals) = (x, run x vals C) := by
    induction C with
    | nil => exact fun _ => rfl
    | cons g C ih => exact fun vals => ih _
  have hF := PolyRaw.foldl hf (Polynomial.C 3 * Polynomial.X) fun c l => by
    have := PolyRaw.length_le_encode_list l
    simp only [h, PolyRaw.encode_prod, List.length_append, length_delimit, length_run,
      FrameLoop.length_bitEncode_bits, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine ((PolyRaw.pair (.pair hx .nil) hC).comp hF).snd_comp.congr fun a => ?_
  simp only [h]
  rfl

/-! ### Circuits with named wires -/

-- The value of the conjunction (`c` true) or disjunction (`c` false) of the literals `ls` when the
-- names have the values `v`. A literal `(k, b)` says that the name `k` has the value `b`.
private def value {κ : Type} (v : κ → Bool) (c : Bool) (ls : List (κ × Bool)) : Bool :=
  if c then ls.all fun l => v l.1 == l.2 else ls.any fun l => v l.1 == l.2

-- The gates of a conjunction or disjunction of literals about wires, placed at the wires `s`,
-- `s + 1`, …: a constant, then for each literal its value and the running value.
private def ruleGates (s : ℕ) (c : Bool) (ls : List (ℕ × Bool)) : List (ℕ × ℕ × ℕ) :=
  (if c then 4 else 5, 0, 0) :: ls.zipIdx.flatMap fun p =>
    [(if p.1.2 then 0 else 2, p.1.1, p.1.1),
      (if c then 0 else 1, s + 2 * p.2, s + 2 * p.2 + 1)]

private theorem run_ruleGates (x vals : List Bool) (c : Bool) (ls : List (ℕ × Bool))
    (hls : ∀ l ∈ ls, l.1 < x.length + vals.length) :
    ∃ mid : List Bool, mid.length = 2 * ls.length ∧
      run x vals (ruleGates (x.length + vals.length) c ls) =
        vals ++ mid ++ [value (fun i => (x ++ vals).getD i false) c ls] := by
  suffices h : ∀ (ls : List (ℕ × Bool)) (j : ℕ) (mid : List Bool) (acc : Bool),
      mid.length = 2 * j → (∀ l ∈ ls, l.1 < x.length + vals.length) →
      ∃ mid' : List Bool, mid'.length = 2 * (j + ls.length) ∧
        run x (vals ++ mid ++ [acc]) ((ls.zipIdx j).flatMap fun p =>
          [(if p.1.2 then 0 else 2, p.1.1, p.1.1), (if c then 0 else 1,
            x.length + vals.length + 2 * p.2, x.length + vals.length + 2 * p.2 + 1)]) =
          vals ++ mid' ++ [if c then acc && value (fun i => (x ++ vals).getD i false) c ls
            else acc || value (fun i => (x ++ vals).getD i false) c ls] by
    obtain ⟨mid, hm, h⟩ := h ls 0 [] c rfl hls
    refine ⟨mid, by simpa using hm, ?_⟩
    have h₀ : run x vals [(if c then 4 else 5, 0, 0)] = vals ++ [] ++ [c] := by
      cases c <;> simp [run, GateValue]
    rw [ruleGates, ← List.singleton_append, run_append, h₀, h]
    cases c <;> simp
  intro ls
  induction ls with
  | nil =>
    intro j mid acc hm _
    exact ⟨mid, by simpa using hm, by cases c <;> simp [run, value]⟩
  | cons l ls ih =>
    intro j mid acc hm hl
    obtain ⟨i, b⟩ := l
    set r := (x ++ vals).getD i false with hr
    have hi : i < x.length + vals.length := hl (i, b) (by simp)
    have h₁ : (x ++ (vals ++ mid ++ [acc])).getD i false = r := by
      rw [hr, List.append_assoc, ← List.append_assoc x,
        List.getD_append _ _ _ _ (by simpa using hi)]
    have h₂ (l : List Bool) : (x ++ (vals ++ mid ++ [acc] ++ l)).getD
        (x.length + vals.length + 2 * j) false = acc := by
      rw [List.getD_append_right _ _ _ _ (by omega), List.append_assoc, List.append_assoc,
        List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega)]
      simp [show x.length + vals.length + 2 * j - x.length - vals.length - mid.length = 0 by omega]
    have h₃ (u : Bool) : (x ++ (vals ++ mid ++ [acc] ++ [u])).getD
        (x.length + vals.length + 2 * j + 1) false = u := by
      rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by simp; omega)]
      simp [show x.length + vals.length + 2 * j + 1 - x.length - (vals.length + (mid.length + 1)) =
        0 by omega]
    obtain ⟨mid', hm', h⟩ := ih (j + 1) (mid ++ [acc, r == b])
      (if c then acc && (r == b) else acc || (r == b)) (by simp [hm]; ring)
      fun l h => hl l (by simp [h])
    refine ⟨mid', by simp only [List.length_cons]; omega, ?_⟩
    have g₁ : GateValue x (vals ++ mid ++ [acc]) (if b then 0 else 2, i, i) = (r == b) := by
      cases b
      · change (!CircuitRef x _ i) = _
        rw [circuitRef_eq, h₁, beq_false]
      · change (CircuitRef x _ i && CircuitRef x _ i) = _
        rw [circuitRef_eq, h₁, Bool.and_self, beq_true]
    have g₂ : GateValue x (vals ++ mid ++ [acc] ++ [r == b]) (if c then 0 else 1,
        x.length + vals.length + 2 * j, x.length + vals.length + 2 * j + 1) =
        if c then acc && (r == b) else acc || (r == b) := by
      cases c
      · change (CircuitRef x _ _ || CircuitRef x _ _) = _
        rw [circuitRef_eq, circuitRef_eq, h₂, h₃]
        rfl
      · change (CircuitRef x _ _ && CircuitRef x _ _) = _
        rw [circuitRef_eq, circuitRef_eq, h₂, h₃]
        rfl
    rw [List.zipIdx_cons, List.flatMap_cons, List.cons_append, List.singleton_append, run_cons,
      run_cons, g₁, g₂, show vals ++ mid ++ [acc] ++ [r == b] = vals ++ (mid ++ [acc, r == b]) by
        simp, h]
    cases c <;> simp only [value, List.all_cons, List.any_cons, Bool.and_assoc, Bool.or_assoc,
      ← hr, ↓reduceIte, Bool.false_eq_true]

-- A rule `(k, c, ls)` defines the wire named `k` as the conjunction or disjunction of `ls`.
private abbrev Rule (κ : Type) := κ × Bool × List (κ × Bool)

-- The number of gates of the first `e` rules of a program.
private def start {κ : Type} (P : List (Rule κ)) (e : ℕ) : ℕ :=
  ((P.take e).flatMap fun r => true :: r.2.2.flatMap fun _ => [true, true]).length

-- The names that a program defines, each with the wire that holds its value when the first gate of
-- the program is the wire `s`.
private def wires {κ : Type} (s : ℕ) (P : List (Rule κ)) : List (κ × ℕ) :=
  P.zipIdx.map fun p => (p.1.1, s + start P p.2 + 2 * p.1.2.2.length)

-- The first wire that `T` lists for the name `k`.
private def lookup {κ : Type} [DecidableEq κ] (T : List (κ × ℕ)) (k : κ) : ℕ :=
  ((T.filter fun e => decide (e.1 = k)).map Prod.snd).headD 0

-- The gates of a program from the wire `s` on, when `T` lists the wires of all names.
private def progGates {κ : Type} [DecidableEq κ] (T : List (κ × ℕ)) (s : ℕ) (P : List (Rule κ)) :
    List (ℕ × ℕ × ℕ) :=
  P.zipIdx.flatMap fun p =>
    ruleGates (s + start P p.2) p.1.2.1 (p.1.2.2.map fun l => (lookup T l.1, l.2))

-- Every literal of a rule is about a name that `K` contains or that an earlier rule defines.
private def Avail {κ : Type} : (κ → Prop) → List (Rule κ) → Prop
  | _, [] => True
  | K, r :: P => (∀ l ∈ r.2.2, K l.1) ∧ Avail (fun k => K k ∨ k = r.1) P

-- The circuit on `n` inputs that runs the gates `pre`, whose values are named by `names`, then the
-- program `P`, and in the end copies the wires named by `outs`.
private def compile {κ : Type} [DecidableEq κ] (n : ℕ) (pre : List (ℕ × ℕ × ℕ)) (names : List κ)
    (P : List (Rule κ)) (outs : List κ) : List (ℕ × ℕ × ℕ) :=
  pre ++ (progGates (names.zipIdx.map (fun p => (p.1, n + p.2)) ++ wires (n + pre.length) P)
    (n + pre.length) P ++ outs.map fun k =>
      (0, lookup (names.zipIdx.map (fun p => (p.1, n + p.2)) ++ wires (n + pre.length) P) k,
        lookup (names.zipIdx.map (fun p => (p.1, n + p.2)) ++ wires (n + pre.length) P) k))

section program

variable {κ : Type}

private theorem value_map (v : ℕ → Bool) (w : κ → Bool) (f : κ → ℕ) (c : Bool)
    (ls : List (κ × Bool)) (h : ∀ l ∈ ls, v (f l.1) = w l.1) :
    value v c (ls.map fun l => (f l.1, l.2)) = value w c ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have := ih fun l hl => h l (by simp [hl])
    cases c <;> simp_all [value]

private theorem start_cons (r : Rule κ) (P : List (Rule κ)) (e : ℕ) :
    start (r :: P) (e + 1) = 2 * r.2.2.length + 1 + start P e := by
  simp [start, List.length_flatMap]
  ring

private theorem wires_cons (s : ℕ) (r : Rule κ) (P : List (Rule κ)) :
    wires s (r :: P) = (r.1, s + 2 * r.2.2.length) :: wires (s + (2 * r.2.2.length + 1)) P := by
  simp only [wires, List.zipIdx_cons, List.map_cons, Nat.zero_add, List.zipIdx_succ, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, start_cons]
  congr 1
  ring

private theorem map_fst_wires (s : ℕ) (P : List (Rule κ)) :
    (wires s P).map Prod.fst = P.map Prod.fst := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 P]
  simp only [wires, List.map_map, Function.comp_def]

private theorem Avail.mono {P : List (Rule κ)} : ∀ {K K' : κ → Prop}, Avail K P →
    (∀ k, K k → K' k) → Avail K' P := by
  induction P with
  | nil => exact fun _ _ => trivial
  | cons r P ih =>
    exact fun h hK => ⟨fun l hl => hK _ (h.1 l hl), ih h.2 fun k => Or.imp_left (hK k)⟩

private theorem avail_of_forall {P : List (Rule κ)} {K : κ → Prop}
    (h : ∀ r ∈ P, ∀ l ∈ r.2.2, K l.1) : Avail K P := by
  induction P with
  | nil => trivial
  | cons r P ih =>
    exact ⟨h r (by simp), (ih fun r hr => h r (by simp [hr])).mono fun _ => Or.inl⟩

private theorem Avail.append {P Q : List (Rule κ)} : ∀ {K : κ → Prop}, Avail K P →
    Avail (fun k => K k ∨ ∃ r ∈ P, r.1 = k) Q → Avail K (P ++ Q) := by
  induction P with
  | nil => exact fun _ h => h.mono fun k hk => by simpa using hk
  | cons r P ih =>
    refine fun h hQ => ⟨h.1, ih h.2 (hQ.mono fun k hk => ?_)⟩
    simp only [List.mem_cons, exists_eq_or_imp] at hk
    tauto

variable [DecidableEq κ]

private theorem progGates_cons (T : List (κ × ℕ)) (s : ℕ) (r : Rule κ) (P : List (Rule κ)) :
    progGates T s (r :: P) = ruleGates s r.2.1 (r.2.2.map fun l => (lookup T l.1, l.2)) ++
      progGates T (s + (2 * r.2.2.length + 1)) P := by
  simp only [progGates, List.zipIdx_cons, List.flatMap_cons, Nat.zero_add, List.zipIdx_succ,
    List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun p _ => ?_
  simp only [start_cons]
  congr 1
  ring

-- A name listed in `T` is looked up at a wire that `T` lists for it.
private theorem lookup_mem {T T' : List (κ × ℕ)} {k : κ} (h : k ∈ T.map Prod.fst) :
    (k, lookup (T ++ T') k) ∈ T := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  have h : e ∈ T.filter fun e' => decide (e'.1 = e.1) := by simp [he]
  obtain ⟨e', l, hl⟩ : ∃ e' l, (T.filter fun e' => decide (e'.1 = e.1)) = e' :: l :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_mem h)
  have he' : e' ∈ T.filter fun e' => decide (e'.1 = e.1) := by rw [hl]; simp
  simp only [List.mem_filter, decide_eq_true_eq] at he'
  rw [lookup, List.filter_append, hl]
  simpa [← he'.2] using he'.1

-- If the names in `D` are on wires with their values under `v`, and `v` satisfies the rules of a
-- program, then in the end all names are on wires with their values under `v`.
private theorem run_progGates (v : κ → Bool) (x : List Bool) :
    ∀ (P : List (Rule κ)) (vals : List Bool) (D : List (κ × ℕ)),
      (∀ e ∈ D, e.2 < x.length + vals.length ∧ (x ++ vals).getD e.2 false = v e.1) →
      Avail (fun k => k ∈ D.map Prod.fst) P → (∀ r ∈ P, v r.1 = value v r.2.1 r.2.2) →
      ∃ vals' : List Bool,
        run x vals (progGates (D ++ wires (x.length + vals.length) P) (x.length + vals.length) P) =
          vals ++ vals' ∧
        ∀ e ∈ D ++ wires (x.length + vals.length) P,
          e.2 < x.length + (vals ++ vals').length ∧
            (x ++ (vals ++ vals')).getD e.2 false = v e.1 := by
  intro P
  induction P with
  | nil => exact fun vals D hD _ _ => ⟨[], by simp [progGates, run], by simpa [wires] using hD⟩
  | cons r P ih =>
    intro vals D hD hA hv
    obtain ⟨k, c, ls⟩ := r
    set T := D ++ wires (x.length + vals.length) ((k, c, ls) :: P) with hT
    have hl : ∀ l ∈ ls, lookup T l.1 < x.length + vals.length ∧
        (x ++ vals).getD (lookup T l.1) false = v l.1 := fun l hl => hD _ (lookup_mem (hA.1 l hl))
    obtain ⟨mid, hm, h⟩ := run_ruleGates x vals c (ls.map fun l => (lookup T l.1, l.2))
      fun l h => by
        obtain ⟨l, hl', rfl⟩ := List.mem_map.mp h
        exact (hl l hl').1
    rw [value_map _ v _ _ _ fun l h => (hl l h).2, ← hv (k, c, ls) (by simp)] at h
    rw [List.length_map] at hm
    have hs : x.length + vals.length + (2 * ls.length + 1) =
        x.length + (vals ++ mid ++ [v k]).length := by simp [hm]; ring
    have hT' : T = (D ++ [(k, x.length + vals.length + 2 * ls.length)]) ++
        wires (x.length + (vals ++ mid ++ [v k]).length) P := by
      rw [hT, wires_cons, hs]
      simp
    have hD' : ∀ e ∈ D ++ [(k, x.length + vals.length + 2 * ls.length)],
        e.2 < x.length + (vals ++ mid ++ [v k]).length ∧
          (x ++ (vals ++ mid ++ [v k])).getD e.2 false = v e.1 := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨h₁, h₂⟩ := hD e he
        refine ⟨by simp; omega, ?_⟩
        rw [List.append_assoc, ← List.append_assoc x, List.getD_append _ _ _ _ (by simpa using h₁),
          h₂]
      · obtain rfl := List.mem_singleton.mp he
        refine ⟨by simp [hm]; omega, ?_⟩
        rw [← List.append_assoc, List.getD_append_right _ _ _ _ (by simp [hm]; omega)]
        simp [hm, show x.length + vals.length + 2 * ls.length - (x.length + (vals.length +
          2 * ls.length)) = 0 by omega]
    obtain ⟨vals', h', hT''⟩ := ih _ _ hD' (hA.2.mono fun k' hk' => by simpa using hk')
      fun r hr => hv r (by simp [hr])
    refine ⟨mid ++ [v k] ++ vals', ?_, ?_⟩
    · rw [progGates_cons, run_append, h, hs, hT', h']
      simp
    · rw [← hT'] at hT''
      simpa using hT''

private theorem suffix_compile (v : κ → Bool) (x : List Bool) (pre : List (ℕ × ℕ × ℕ))
    (names : List κ) (P : List (Rule κ)) (outs : List κ)
    (hpre : EvalCircuit x pre = names.map v) (hA : Avail (· ∈ names) P)
    (hv : ∀ r ∈ P, v r.1 = value v r.2.1 r.2.2)
    (ho : ∀ k ∈ outs, k ∈ names ∨ ∃ r ∈ P, r.1 = k) :
    outs.map v <:+ EvalCircuit x (compile x.length pre names P outs) := by
  have hl : pre.length = (names.map v).length := by
    rw [← hpre]
    exact ((length_run x pre []).trans (Nat.zero_add _)).symm
  set T₀ := names.zipIdx.map fun p => (p.1, x.length + p.2) with hT₀
  have hT₀' : T₀.map Prod.fst = names := by
    rw [hT₀, List.map_map]
    exact List.zipIdx_map_fst 0 names
  obtain ⟨vals, h, hT⟩ := run_progGates v x P (names.map v) T₀ (fun e he => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, hp'⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
    refine ⟨by simpa using hi, ?_⟩
    rw [List.getD_append_right _ _ _ _ (by simp), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, hp'])
    (by rwa [hT₀']) hv
  -- The last gates copy the wires of the names `outs`.
  have hc : ∀ (outs : List κ), (∀ k ∈ outs, k ∈ names ∨ ∃ r ∈ P, r.1 = k) → ∀ out : List Bool,
      run x (names.map v ++ vals ++ out) (outs.map fun k =>
        (0, lookup (T₀ ++ wires (x.length + (names.map v).length) P) k,
          lookup (T₀ ++ wires (x.length + (names.map v).length) P) k)) =
        names.map v ++ vals ++ out ++ outs.map v := by
    intro outs
    induction outs with
    | nil => simp [run]
    | cons k outs ih =>
      intro ho out
      have hk : k ∈ (T₀ ++ wires (x.length + (names.map v).length) P).map Prod.fst := by
        rw [List.map_append, List.mem_append, hT₀', map_fst_wires]
        exact (ho k (by simp)).imp_right fun ⟨r, hr, h⟩ => h ▸ List.mem_map_of_mem hr
      have hk := hT _ (by simpa only [List.append_nil] using lookup_mem (T' := []) hk)
      have hg : GateValue x (names.map v ++ vals ++ out)
          (0, lookup (T₀ ++ wires (x.length + (names.map v).length) P) k,
            lookup (T₀ ++ wires (x.length + (names.map v).length) P) k) = v k := by
        change (CircuitRef x _ _ && CircuitRef x _ _) = _
        rw [circuitRef_eq, Bool.and_self, ← List.append_assoc,
          List.getD_append _ _ _ _ (by simpa using hk.1), hk.2]
      rw [List.map_cons, run_cons, hg, List.append_assoc _ out,
        ih (fun k hk => ho k (by simp [hk]))]
      simp
  refine ⟨names.map v ++ vals, ?_⟩
  have hc := hc outs ho []
  rw [List.append_nil] at hc
  rw [compile, EvalCircuit, ← run, run_append, show run x [] pre = names.map v from hpre,
    run_append, hl, ← hT₀, h, hc]

variable [BitstringEncoding κ] {α : Type} [BitstringEncoding α]

private theorem polyCompile {n : α → ℕ} {pre : α → List (ℕ × ℕ × ℕ)} {names outs : α → List κ}
    {P : α → List (Rule κ)} (hn : PolyRaw n) (hpre : PolyRaw pre) (hnames : PolyRaw names)
    (hP : PolyRaw P) (ho : PolyRaw outs) :
    PolyRaw fun a => compile (n a) (pre a) (names a) (P a) (outs a) := by
  unfold compile progGates wires lookup ruleGates start
  fun_prop

end program

/-! ### The circuit of a machine run -/

-- The row of a configuration of `M` holds the code of its label and state and the codes of the top
-- `H` cells of each of the `E.KK` stacks. The configuration is in one of `E.N` situations: the
-- situation `i` has the label and state `E.la i` and, on each stack `k`, the top `depth M` cells
-- `E.wa i k`. The step from it leads to the label and state `E.na i`, and on stack `k` it removes
-- `E.cn i k` cells and leaves `E.pl i k` new ones, with the codes `E.pu i k`.

section machine

variable {M : FinTM2} (E : Enc M)

-- Names of the wires: `(0, j)` for the input bit `j`, `(1, t, a)` for "the label and state at time
-- `t` have code `a`", `(2, t, k, j, x)` for "at time `t`, the cell at depth `j` of stack `k` has
-- code `x`", `(3, t, i)` for "the situation at time `t` is `i`", `(4, t, i, k, j, x)` for "the
-- situation at time `t` is `i` and it leaves code `x` at depth `j` of stack `k`", and `(5, j)` for
-- the output bit `j`.
private abbrev Name := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

-- The value of each wire, for the run `c`, the row height `H`, the input `u` and the output `w`.
private def sem (c : ℕ → M.Cfg) (H : ℕ) (u w : List Bool) : Name → Bool
  | (0, j, _) => u.getD j false
  | (1, t, a, _) => decide (E.code (c t) = a)
  | (2, t, k, j, x, _) => decide (E.cell (c t) k j = x)
  | (3, t, i, _) => decide (E.sitIdx (c t) = i)
  | (4, t, i, k, j, x) =>
    decide (E.sitIdx (c t) = i) && decide (E.tabRow H i (E.cell (c t)) k j = x)
  | (_, j, _) => w.getD j false

-- The rules of the row at time `0`, for an input of length `L` whose bits have the symbols `γ`.
private def rowRules (γ : Bool → M.Γ M.k₀) (H L : ℕ) : List (Rule Name) :=
  (List.range E.A0).map (fun a =>
    ((1, 0, a, 0, 0, 0), decide (E.lc (some M.main, M.initialState) = a), [])) ++
  (List.range E.KK).flatMap fun k => (List.range E.g).flatMap fun x => (List.range H).map fun j =>
    ((2, 0, k, j, x, 0), if k = E.kc M.k₀ ∧ j < L then
      (false, (if E.enc M.k₀ (γ true) = x then [((0, j, 0, 0, 0, 0), true)] else []) ++
        if E.enc M.k₀ (γ false) = x then [((0, j, 0, 0, 0, 0), false)] else [])
      else (decide (0 = x), []))

-- The rules of the step from time `t` to time `t + 1`.
private def stepRules (H t : ℕ) : List (Rule Name) :=
  (List.range E.N).map (fun i => ((3, t, i, 0, 0, 0), true, ((1, t, E.la i, 0, 0, 0), true) ::
    (List.range E.KK).flatMap fun k => (List.range (depth M)).map fun j =>
      ((2, t, k, j, E.wa i k j, 0), true))) ++
  ((List.range E.N).flatMap (fun i => (List.range E.KK).flatMap fun k =>
    (List.range E.g).flatMap fun x => (List.range H).map fun j =>
      ((4, t, i, k, j, x), true, ((3, t, i, 0, 0, 0), true) ::
        if j < E.pl i k then
          if j ∈ (List.range (E.pl i k)).filter (fun j => E.pu i k j = x) then []
            else [((3, t, i, 0, 0, 0), false)]
        else if j < H - max (E.pl i k) (E.cn i k) + E.pl i k then
          [((2, t, k, j - E.pl i k + E.cn i k, x, 0), true)]
        else if x = 0 then [] else [((3, t, i, 0, 0, 0), false)])) ++
  ((List.range E.A0).map (fun a => ((1, t + 1, a, 0, 0, 0), false,
    ((List.range E.N).filter fun i => E.na i = a).map fun i => ((3, t, i, 0, 0, 0), true))) ++
  (List.range E.KK).flatMap fun k => (List.range E.g).flatMap fun x => (List.range H).map fun j =>
    ((2, t + 1, k, j, x, 0), false, (List.range E.N).map fun i => ((4, t, i, k, j, x), true))))

open Classical in
-- The rules of the `m` output bits, read at time `T` where the output stack holds the encoding of
-- the output: bit `j` is on the cell at depth `3 j + 1`, and `θ` is the symbol of the bit true.
private noncomputable def outRules (θ : M.Γ M.k₁) (T m : ℕ) : List (Rule Name) :=
  (List.range m).map fun j => ((5, j, 0, 0, 0, 0), false,
    ((List.range E.g).filter fun x => E.decO M.k₁ x = some θ).map fun x =>
      ((2, T, E.kc M.k₁, 3 * j + 1, x, 0), true))

variable {E}

private theorem value_nil (v : Name → Bool) (c : Bool) : value v c [] = c := by cases c <;> rfl

private theorem stepRules_value {s : List (M.Γ M.k₀)} {H t : ℕ} {u w : List Bool}
    (hh : ∀ k, ((runI M (initList M s) t).stk k).length ≤ H - depth M) :
    ∀ r ∈ stepRules E H t, sem E (runI M (initList M s)) H u w r.1 =
      value (sem E (runI M (initList M s)) H u w) r.2.1 r.2.2 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := E.table_agree_run H s t hh
  intro r hr
  simp only [stepRules, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hr
  rcases hr with ⟨i, hi, rfl⟩ | ⟨i, hi, k, hk, x, hx, j, hj, rfl⟩ | ⟨a, ha, rfl⟩ |
    ⟨k, hk, x, hx, j, hj, rfl⟩
  · rw [Bool.eq_iff_iff]
    simp only [sem, value, decide_eq_true_eq, ↓reduceIte, List.all_cons, List.all_flatMap,
      List.all_map, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Function.comp_apply]
    constructor
    · rintro rfl
      exact ⟨h₂.symm, fun k hk j hj => (h₃ k hk j hj).symm⟩
    · rintro ⟨hl, hw⟩
      exact (E.sit_inj _ (E.run_good s t) hi hl.symm fun k hk j hj => (hw k hk j hj).symm).symm
  · by_cases hs : E.sitIdx (runI M (initList M s) t) = i
    · simp only [sem, value, hs, Enc.tabRow, List.mem_filter, List.mem_range, decide_eq_true_eq]
      split_ifs <;> simp_all [eq_comm]
    · simp [sem, value, hs]
  · rw [Bool.eq_iff_iff]
    simp only [sem, value, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, List.any_map,
      List.any_eq_true, List.mem_filter, List.mem_range, Function.comp_apply, beq_iff_eq, h₄]
    exact ⟨fun h => ⟨_, ⟨h₁, h⟩, rfl⟩, fun ⟨i, ⟨_, h⟩, h'⟩ => h' ▸ h⟩
  · rw [Bool.eq_iff_iff]
    simp only [sem, value, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, List.any_map,
      List.any_eq_true, List.mem_range, Function.comp_apply, beq_iff_eq, Bool.and_eq_true,
      h₅ k hk j hj]
    exact ⟨fun h => ⟨_, h₁, rfl, h⟩, fun ⟨i, _, h, h'⟩ => h ▸ h'⟩

private theorem rowRules_value (γ : Bool → M.Γ M.k₀) {H : ℕ} {u w : List Bool} :
    ∀ r ∈ rowRules E γ H u.length, sem E (runI M (initList M (u.map γ))) H u w r.1 =
      value (sem E (runI M (initList M (u.map γ))) H u w) r.2.1 r.2.2 := by
  intro r hr
  simp only [rowRules, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hr
  rcases hr with ⟨a, ha, rfl⟩ | ⟨k, hk, x, hx, j, hj, rfl⟩
  · rw [value_nil]
    rfl
  · have h₀ : sem E (runI M (initList M (u.map γ))) H u w (2, 0, k, j, x, 0) =
        decide (E.cell (initList M (u.map γ)) k j = x) := rfl
    rw [h₀]
    by_cases hkj : k = E.kc M.k₀ ∧ j < u.length
    · obtain ⟨rfl, hj⟩ := hkj
      rw [E.cell0_k₀, ite_eq_left ⟨rfl, hj⟩, List.getElem?_map, List.getElem?_eq_getElem hj]
      cases hu : u[j] <;> split_ifs <;> simp_all [value, sem]
    · rw [ite_eq_right hkj, value_nil]
      congr 1
      have hc : E.cell (initList M (u.map γ)) k j = 0 := by
        by_cases h : k = E.kc M.k₀
        · subst h
          rw [E.cell0_k₀, List.getElem?_eq_none (by simpa using fun h => hkj ⟨rfl, h⟩)]
          rfl
        · have : E.kd k ≠ M.k₀ := fun h' => h (by rw [← h', E.kc_kd k hk])
          simp [Enc.cell, Enc.initList_ne _ _ this]
      rw [hc]

private theorem getElem?_bitEncode (w : List Bool) (j : ℕ) :
    (bitEncode w)[3 * j + 1]? = w[j]? := by
  induction w generalizing j with
  | nil => simp [PolyRaw.encode_nil]
  | cons b w ih =>
    have h : bitEncode (b :: w) = [true, b, false] ++ bitEncode w := rfl
    cases j with
    | zero => rw [h]; rfl
    | succ j =>
      rw [h, List.getElem?_append_right (by simp; omega), List.getElem?_cons_succ, ← ih]
      congr 1

private theorem outRules_value {c : ℕ → M.Cfg} (θ : Bool → M.Γ M.k₁) (hθ : Function.Injective θ)
    {H T : ℕ} {u w : List Bool} (hc : E.Good (c T))
    (hT : c T = haltList M ((bitEncode w).map θ)) :
    ∀ r ∈ outRules E (θ true) T w.length, sem E c H u w r.1 =
      value (sem E c H u w) r.2.1 r.2.2 := by
  intro r hr
  simp only [outRules, List.mem_map, List.mem_range] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  have hw := getElem?_bitEncode w j
  have hs : (c T).stk M.k₁ = (bitEncode w).map θ := by
    rw [hT]
    exact MetaMathlibExt.TM2Composition.haltList_stk_self _ _
  have hd := E.decO_cell (c T) hc M.k₁ (3 * j + 1)
  rw [← E.cell_kc, hs, List.getElem?_map, hw, List.getElem?_eq_getElem hj] at hd
  rw [Bool.eq_iff_iff]
  simp only [sem, value, Bool.false_eq_true, ↓reduceIte, List.any_map, List.any_eq_true,
    List.mem_filter, List.mem_range, Function.comp_apply, beq_iff_eq, decide_eq_true_eq]
  rw [List.getD_eq_getElem _ _ hj]
  constructor
  · intro h
    exact ⟨_, ⟨E.cell_lt _ hc _ _, by rw [hd, h]; rfl⟩, rfl⟩
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    rw [hd] at hx
    exact hθ (Option.some.inj hx)

-- The names of the row at time `t`.
variable (E) in
private def Row (H t : ℕ) (n : Name) : Prop :=
  (∃ a < E.A0, (1, t, a, 0, 0, 0) = n) ∨
    ∃ k < E.KK, ∃ x < E.g, ∃ j < H, (2, t, k, j, x, 0) = n

private theorem rowRules_avail (γ : Bool → M.Γ M.k₀) (H L : ℕ) :
    Avail (· ∈ (List.range L).map fun j => ((0, j, 0, 0, 0, 0) : Name)) (rowRules E γ H L) := by
  refine avail_of_forall fun r hr l hl => ?_
  simp only [rowRules, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hr
  rcases hr with ⟨a, _, rfl⟩ | ⟨k, _, x, _, j, _, rfl⟩
  · simp at hl
  · have h : j < L ∧ (0, j, 0, 0, 0, 0) = l.1 := by
      simp only at hl
      split_ifs at hl <;> aesop
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr h.1, h.2⟩

private theorem row_zero {γ : Bool → M.Γ M.k₀} {H L : ℕ} {n : Name} (hn : Row E H 0 n) :
    ∃ r ∈ rowRules E γ H L, r.1 = n := by
  simp only [rowRules, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  rcases hn with ⟨a, ha, rfl⟩ | ⟨k, hk, x, hx, j, hj, rfl⟩
  · exact ⟨_, Or.inl ⟨a, ha, rfl⟩, rfl⟩
  · exact ⟨_, Or.inr ⟨k, hk, x, hx, j, hj, rfl⟩, rfl⟩

private theorem stepRules_avail {H t : ℕ} (hH : depth M ≤ H) :
    Avail (Row E H t) (stepRules E H t) := by
  refine .append (avail_of_forall fun r hr l hl => ?_)
    (.append (avail_of_forall fun r hr l hl => ?_) (avail_of_forall fun r hr l hl => ?_))
  · simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    simp only [List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range] at hl
    rcases hl with rfl | ⟨k, hk, j, hj, rfl⟩
    · exact Or.inl ⟨_, E.la_lt i, rfl⟩
    · exact Or.inr ⟨k, hk, _, E.wa_lt i k j, j, by omega, rfl⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, k, hk, x, hx, j, hj, rfl⟩ := hr
    have hS : ∃ r ∈ (List.range E.N).map (fun i => (((3, t, i, 0, 0, 0) : Name), true,
        (((1, t, E.la i, 0, 0, 0) : Name), true) :: (List.range E.KK).flatMap fun k =>
          (List.range (depth M)).map fun j => (((2, t, k, j, E.wa i k j, 0) : Name), true))),
        r.1 = (3, t, i, 0, 0, 0) :=
      ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, rfl⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact Or.inr hS
    · split_ifs at hl with h₁ h₂ h₃ h₄ <;> simp only [List.mem_singleton, List.not_mem_nil] at hl
      · subst hl
        exact Or.inr hS
      · subst hl
        exact Or.inl (Or.inr ⟨k, hk, x, hx, _, by omega, rfl⟩)
      · subst hl
        exact Or.inr hS
  · simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨a, ha, rfl⟩ | ⟨k, hk, x, hx, j, hj, rfl⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range] at hl
      obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hl
      exact Or.inl (Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, rfl⟩)
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      refine Or.inr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr
        ⟨k, List.mem_range.mpr hk, List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx,
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩⟩⟩⟩, rfl⟩

private theorem row_succ {H t : ℕ} {n : Name} (hn : Row E H (t + 1) n) :
    ∃ r ∈ stepRules E H t, r.1 = n := by
  simp only [stepRules, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  rcases hn with ⟨a, ha, rfl⟩ | ⟨k, hk, x, hx, j, hj, rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩)), rfl⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨k, hk, x, hx, j, hj, rfl⟩)), rfl⟩

private theorem steps_avail {H : ℕ} (hH : depth M ≤ H) {K : Name → Prop}
    (hK : ∀ n, Row E H 0 n → K n) : ∀ T : ℕ, Avail K ((List.range T).flatMap (stepRules E H)) ∧
      ∀ n, Row E H T n → K n ∨ ∃ r ∈ (List.range T).flatMap (stepRules E H), r.1 = n
  | 0 => ⟨trivial, fun n hn => Or.inl (hK n hn)⟩
  | T + 1 => by
    obtain ⟨h₁, h₂⟩ := steps_avail hH hK T
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨h₁.append ((stepRules_avail hH).mono h₂), fun n hn => Or.inr ?_⟩
    obtain ⟨r, hr, h⟩ := row_succ hn
    exact ⟨r, List.mem_append_right _ hr, h⟩

variable {α : Type} [BitstringEncoding α]

private theorem polyRowRules (γ : Bool → M.Γ M.k₀) {h : α → List Bool} {L : α → ℕ}
    (hh : PolyRaw h) (hL : PolyRaw L) : PolyRaw fun a => rowRules E γ (h a).length (L a) := by
  unfold rowRules
  refine .append (.const _) (.flatMap_const _ fun k _ => .flatMap_const _ fun x _ => ?_)
  fun_prop

private theorem polyStepRules {h : α → List Bool} {t : α → ℕ} (hh : PolyRaw h) (ht : PolyRaw t) :
    PolyRaw fun a => stepRules E (h a).length (t a) := by
  unfold stepRules
  refine .append (.map_const _ fun i _ => .pair (by fun_prop) (.pair (.const _) (.cons (by fun_prop)
    (.flatMap_const _ fun k _ => .map_const _ fun j _ => by fun_prop)))) (.append
      (.flatMap_const _ fun i _ => .flatMap_const _ fun k _ => .flatMap_const _ fun x _ => ?_)
      (.append (.map_const _ fun a _ => ?_)
        (.flatMap_const _ fun k _ => .flatMap_const _ fun x _ => ?_)))
  all_goals fun_prop

private theorem polyOutRules (θ : M.Γ M.k₁) {t b : α → List Bool} (ht : PolyRaw t)
    (hb : PolyRaw b) : PolyRaw fun a => outRules E θ (t a).length (b a).length := by
  unfold outRules
  fun_prop

-- The gates that write the encoding of the pair of `z` and the input bits `0, …, n - 1`.
private def inputGates (z : List Bool) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (delimit (bitEncode z)).map (fun b => (if b then 4 else 5, 0, 0)) ++
    (List.range n).flatMap fun i => [(4, 0, 0), (3, i, 0), (5, 0, 0)]

private theorem map_getD_range (x : List Bool) :
    ((List.range x.length).map fun i => x.getD i false) = x :=
  List.ext_getElem (by simp) fun i _ h => by simp [h]

private theorem evalCircuit_inputGates (z x : List Bool) :
    EvalCircuit x (inputGates z x.length) = bitEncode (z, x) := by
  have h : ∀ (gs : List (ℕ × ℕ × ℕ)) (vals : List Bool),
      (∀ g ∈ gs, ∀ vals, GateValue x vals g = GateValue x [] g) →
      run x vals gs = vals ++ gs.map (GateValue x []) := by
    intro gs
    induction gs with
    | nil => simp [run]
    | cons g gs ih =>
      intro vals hg
      have := ih (vals ++ [GateValue x vals g]) fun g' hg' => hg g' (by simp [hg'])
      rw [run, List.foldl_cons, ← run, this, hg g (by simp)]
      simp
  have hx : ∀ x : List Bool, bitEncode x = x.flatMap fun b => [true, b, false] := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => rw [PolyRaw.encode_cons, ih]; rfl
  rw [EvalCircuit, ← run, h _ _ (fun g hg vals => ?_), inputGates, List.map_append, List.map_map,
    List.map_flatMap, PolyRaw.encode_pair, List.nil_append]
  · congr 1
    · conv_rhs => rw [← List.map_id (delimit (bitEncode z))]
      exact List.map_congr_left fun b _ => by cases b <;> rfl
    · rw [hx]
      conv_rhs => rw [← map_getD_range x, List.flatMap_map]
      rfl
  · simp only [inputGates, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons] at hg
    rcases hg with ⟨b, _, rfl⟩ | ⟨i, _, rfl | rfl | rfl | h⟩
    · cases b <;> rfl
    · rfl
    · rfl
    · rfl
    · simp at h

end machine

-- The main result for maps on pairs of bit strings, with the lengths of the input and of the output
-- given by the bit strings `a` and `b`.
private theorem exists_circuit {g : List Bool × List Bool → List Bool} (hg : IsPolyTime g) :
    ∃ circ : List Bool × List Bool × List Bool → List (ℕ × ℕ × ℕ), PolyRaw circ ∧
      ∀ z a b x : List Bool, x.length = a.length → (g (z, x)).length = b.length →
        g (z, x) <:+ EvalCircuit x (circ (z, a, b)) := by
  obtain ⟨m⟩ := hg
  let E := Enc.ofFinTM2 m.tm
  let γ : Bool → m.tm.Γ m.tm.k₀ := m.inputAlphabet.invFun
  let θ : Bool → m.tm.Γ m.tm.k₁ := m.outputAlphabet.invFun
  let d := depth m.tm
  let t : List Bool × List Bool × List Bool → List Bool := fun c =>
    List.replicate (m.time.eval (bitEncode c).length) true
  let h : List Bool × List Bool × List Bool → List Bool := fun c =>
    List.replicate ((Polynomial.X + (m.time + 1) * Polynomial.C d + 1).eval (bitEncode c).length)
      true
  have ht : PolyRaw t := .replicateLength _
  have hh : PolyRaw h := .replicateLength _
  have hi : PolyRaw fun c : List Bool × List Bool × List Bool => inputGates c.1 c.2.1.length := by
    have hd : PolyRaw fun c : List Bool × List Bool × List Bool => delimit (bitEncode c.1) :=
      .comp (g := fun z : List Bool => delimit (bitEncode z)) .fst
        (.of_bits (polyEncode.comp polyDelimit))
    unfold inputGates
    fun_prop
  refine ⟨fun c => compile c.2.1.length (inputGates c.1 c.2.1.length)
    ((List.range (inputGates c.1 c.2.1.length).length).map fun j => (0, j, 0, 0, 0, 0))
    (rowRules E γ (h c).length (inputGates c.1 c.2.1.length).length ++
      ((List.range (t c).length).flatMap (stepRules E (h c).length) ++
        outRules E (θ true) (t c).length c.2.2.length))
    ((List.range c.2.2.length).map fun j => (5, j, 0, 0, 0, 0)), ?_, ?_⟩
  · have h₁ := polyRowRules (E := E) γ hh hi.length_comp
    have h₂ := PolyRaw.listFlatMap (f := fun c i => stepRules E (h c).length i) ht.range_length_comp
      (polyStepRules (.comp .fst hh) .snd)
    have h₃ := polyOutRules (E := E) (θ true) ht
      (b := fun c : List Bool × List Bool × List Bool => c.2.2) (by fun_prop)
    exact polyCompile (by fun_prop) hi (by fun_prop) (.append h₁ (.append h₂ h₃)) (by fun_prop)
  · intro z a b x hx hw
    set c := runI m.tm (initList m.tm ((bitEncode (z, x)).map γ)) with hc
    have hin : (inputGates z a.length).length = (bitEncode (z, x)).length := by
      rw [← hx, ← evalCircuit_inputGates, EvalCircuit, ← run, length_run, List.length_nil,
        Nat.zero_add]
    have hH : (h (z, a, b)).length = capH (bitEncode (z, a, b)).length (t (z, a, b)).length d := by
      simp [h, t, capH]
    have hu : ((bitEncode (z, x)).map γ).length ≤ (bitEncode (z, a, b)).length := by
      simp only [List.length_map, PolyRaw.encode_pair, List.length_append, length_delimit,
        FrameLoop.length_bitEncode_bits, hx]
      omega
    have hs (i : ℕ) (hi : i ≤ (t (z, a, b)).length) (k : m.tm.K) :
        ((c i).stk k).length ≤ (h (z, a, b)).length - d := hH ▸ capH_height _ hu hi k
    have hT : c (t (z, a, b)).length = haltList m.tm ((bitEncode (g (z, x))).map θ) :=
      runI_haltList _ _ _ (m.outputsFun (z, x)) (by
        rw [List.length_map] at hu
        rw [List.length_replicate]
        exact MetaMathlibExt.TM2Composition.eval_mono _ hu)
    have hdH : d ≤ (h (z, a, b)).length := hH ▸ depth_le_capH _ _ _
    have hθ : Function.Injective θ := m.outputAlphabet.symm.injective
    have key := suffix_compile (sem E c (h (z, a, b)).length (bitEncode (z, x)) (g (z, x))) x
      (inputGates z a.length)
      ((List.range (inputGates z a.length).length).map fun j => (0, j, 0, 0, 0, 0))
      (rowRules E γ (h (z, a, b)).length (inputGates z a.length).length ++
        ((List.range (t (z, a, b)).length).flatMap (stepRules E (h (z, a, b)).length) ++
          outRules E (θ true) (t (z, a, b)).length b.length))
      ((List.range b.length).map fun j => (5, j, 0, 0, 0, 0)) ?_ ?_ ?_ ?_
    · rw [List.map_map, hx] at key
      have hout : (List.range b.length).map (fun j => (g (z, x)).getD j false) = g (z, x) :=
        hw ▸ map_getD_range _
      rw [← hout]
      exact key
    · rw [hin, ← hx, evalCircuit_inputGates, List.map_map]
      exact (map_getD_range _).symm
    · obtain ⟨h₁, h₂⟩ := steps_avail (E := E) hdH (K := fun n =>
        n ∈ (List.range (inputGates z a.length).length).map (fun j => (0, j, 0, 0, 0, 0)) ∨
          ∃ r ∈ rowRules E γ (h (z, a, b)).length (inputGates z a.length).length, r.1 = n)
        (fun n hn => Or.inr (row_zero hn)) (t (z, a, b)).length
      refine (rowRules_avail γ _ _).append (h₁.append (avail_of_forall fun r hr l hl => ?_))
      simp only [outRules, List.mem_map, List.mem_range] at hr
      obtain ⟨j, hj, rfl⟩ := hr
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hl
      obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hl
      refine h₂ _ (Or.inr ⟨_, E.kc_lt _, y, hy, _, ?_, rfl⟩)
      have := hs _ le_rfl m.tm.k₁
      rw [hT, MetaMathlibExt.TM2Composition.haltList_stk_self, List.length_map,
        FrameLoop.length_bitEncode_bits, hw] at this
      omega
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · rw [hin] at hr
        exact rowRules_value γ r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        exact stepRules_value (hs i (List.mem_range.mp hi).le) r hr
      · rw [← hw] at hr
        exact outRules_value θ hθ (E.run_good _ _) hT r hr
    · intro n hn
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
      exact Or.inr ⟨_, List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j, hj, rfl⟩)), rfl⟩

-- Let `g` be a raw polynomial-time map that sends an element of `α` and a bit string to a bit
-- string, and let `p` and `r` be raw polynomial-time maps from `α` to bit strings. Then some raw
-- polynomial-time map sends every `a` to a circuit, a list of CIRCUIT SAT gates, such that for
-- every bit string `x` as long as `p a` for which `g (a, x)` is as long as `r a`, the last gate
-- values of the circuit on the input `x` are the bits of `g (a, x)`, in order.
-- Derived here. Compare the completeness of the circuit value problem for P: Richard E. Ladner,
-- "The circuit value problem is log space complete for P", SIGACT News 7 (1975), 18-20
-- (not read; unverified).
public theorem exists_polyRaw_circuit {α : Type} [BitstringEncoding α]
    {g : α × List Bool → List Bool} (hg : PolyRaw g) {p r : α → List Bool} (hp : PolyRaw p)
    (hr : PolyRaw r) :
    ∃ circ : α → List (ℕ × ℕ × ℕ), PolyRaw circ ∧ ∀ (a : α) (x : List Bool),
      x.length = (p a).length → (g (a, x)).length = (r a).length →
        g (a, x) <:+ EvalCircuit x (circ a) := by
  obtain ⟨F, hF, hFe⟩ := hg
  have hG : IsPolyTime fun q : List Bool × List Bool =>
      unframeBits (F (delimit q.1 ++ bitEncode q.2)) :=
    (PolyRaw.comp (.append (.comp .fst (.of_bits polyDelimit)) (.comp .snd (.of_bits polyEncode)))
      (.comp (.of_bits hF) (.of_bits (polyBlocks _ _ _)))).isPolyTime
  obtain ⟨circ, hc, h⟩ := exists_circuit hG
  have he : PolyRaw fun a : α => bitEncode a := ⟨bitEncode, polyEncode, fun _ => rfl⟩
  refine ⟨fun a => circ (bitEncode a, p a, r a), .comp (.pair he (.pair hp hr)) hc,
    fun a x hx hl => ?_⟩
  have hg : unframeBits (F (delimit (bitEncode a) ++ bitEncode x)) = g (a, x) := by
    rw [← PolyRaw.encode_pair, hFe, unframeBits_encode]
  have := h (bitEncode a) (p a) (r a) x hx (by simpa only [hg] using hl)
  simpa only [hg] using this

end Cslib.Complexity.UniformCircuits
