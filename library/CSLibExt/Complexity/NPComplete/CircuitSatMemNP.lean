/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp

/-!
# CIRCUIT SAT belongs to NP

The number `n` of variables is written in binary, so an assignment to all of them can be
exponentially longer than the instance. The certificate `(T, C)` is therefore sparse: `T` lists
the variables set to true, and `C` gives each gate `j`, in order, the pair `(n + j, v)` of its
input index and its value `v`. The check `check i (T, C)` asks that

* `C` has one entry per gate, its indices count up by one from `n`, and its last value is true
  (`chainOk`);
* each gate `(o, a, b)`, against its entry `(s, v)`, has `o ≤ 5`, uses only inputs below `s`
  (a variable gate only an input below `n`), and has the value `v` when a variable input `r < n`
  takes the value `r ∈ T` and a gate input `r ≥ n` the value of the entry `(r, ·)` (`gateOk`).

The main steps:

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance that the
  assignment "`x_r` is true when `r ∈ T`" satisfies, and a well-formed instance with a satisfying
  assignment passes the certificate of that assignment, which has at most `20 (|x| + 1)²` bits on
  an encoding `x` (`length_certificateOf_le_of_decode`).
* `checkPoly`: the decoded check compares consecutive entries and checks the gates against
  the corresponding entries using a zipped list.
* `circuitSat_mem_NP`: CIRCUIT SAT belongs to NP.

The sparse certificate proofs follow the layout of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircuitSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

/-! ### The check on decoded instances -/

/-- The certificate `(T, C)`: the variables `T` set to true, and for each gate `j` of an instance
with `n` variables, in order, the pair of its input index `n + j` and its value. -/
private abbrev Certificate := List ℕ × List (ℕ × Bool)

/-- The value that a certificate `(T, C)` gives the input `r` of an instance with `n` variables:
whether `r ∈ T` for a variable `r < n`, and otherwise whether `C` has an entry `(r, true)`. -/
private def refVal (n : ℕ) (T : List ℕ) (C : List (ℕ × Bool)) (r : ℕ) : Bool :=
  if r < n then T.contains r else C.any fun e => decide (e.1 = r) && e.2

/-- A gate `(o, a, b)` checked against its certificate entry `(s, v)`: `o ≤ 5`, the inputs that the
gate uses are below `s` (the input of a variable gate below `n`), and `v` is the value of the gate
on the values that `refVal` gives its inputs. -/
private def gateOk (n : ℕ) (T : List ℕ) (C : List (ℕ × Bool)) (g : ℕ × ℕ × ℕ) (e : ℕ × Bool) :
    Bool :=
  decide (g.1 < 6) &&
    (!decide (g.1 = 0) || decide (g.2.1 < e.1) && decide (g.2.2 < e.1) &&
      e.2 == (refVal n T C g.2.1 && refVal n T C g.2.2)) &&
    (!decide (g.1 = 1) || decide (g.2.1 < e.1) && decide (g.2.2 < e.1) &&
      e.2 == (refVal n T C g.2.1 || refVal n T C g.2.2)) &&
    (!decide (g.1 = 2) || decide (g.2.1 < e.1) && e.2 == !refVal n T C g.2.1) &&
    (!decide (g.1 = 3) || decide (g.2.1 < n) && e.2 == refVal n T C g.2.1) &&
    (!decide (g.1 = 4) || e.2) && (!decide (g.1 = 5) || !e.2)

/-- The indices of the entries count up by one, and the value of the last entry is true. -/
private def chainOk : List (ℕ × Bool) → Bool
  | [] => false
  | [e] => e.2
  | e :: f :: C => decide (e.1 + 1 = f.1) && chainOk (f :: C)

/-- The check of a certificate against a decoded instance. -/
private def check (i : CircuitSatInstance) (w : Certificate) : Bool :=
  chainOk w.2 && decide ((w.2.headD (0, false)).1 = i.1) &&
    (decide (i.2.length = w.2.length) && (i.2.zip w.2).all fun p => gateOk i.1 w.1 w.2 p.1 p.2)

/-- A passing chain counts up from its first index and ends with a true value. -/
private theorem chainOk_spec : ∀ (e : ℕ × Bool) (C : List (ℕ × Bool)), chainOk (e :: C) = true →
    (∀ k (hk : k < (e :: C).length), ((e :: C)[k]).1 = e.1 + k) ∧
      ((e :: C).map Prod.snd).getLast? = some true
  | e, [], h => by
    refine ⟨fun k hk => ?_, by simpa [chainOk] using h⟩
    obtain rfl : k = 0 := by simpa using hk
    simp
  | e, f :: C, h => by
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hk, hl⟩ := chainOk_spec f C h.2
    refine ⟨fun k hk' => ?_, by simpa using hl⟩
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ]
      rw [hk k (by simpa using hk')]
      omega

/-- The chain of the values `vs` at the indices `s, s + 1, …` passes when the last value is
true. -/
private theorem chainOk_zipIdx : ∀ (vs : List Bool) (s : ℕ), vs.getLast? = some true →
    chainOk ((vs.zipIdx s).map Prod.swap) = true
  | [], _, h => by simp at h
  | [v], s, h => by simpa [chainOk] using h
  | v :: v' :: vs, s, h => by
    have ih := chainOk_zipIdx (v' :: vs) (s + 1) (by simpa using h)
    simp only [List.zipIdx_cons, List.map_cons, Prod.swap_prod_mk] at ih ⊢
    simp [chainOk, ih]

private theorem evalCircuit_append (assign : List Bool) (gs : List (ℕ × ℕ × ℕ))
    (g : ℕ × ℕ × ℕ) :
    EvalCircuit assign (gs ++ [g]) =
      EvalCircuit assign gs ++ [GateValue assign (EvalCircuit assign gs) g] := by
  simp [EvalCircuit, List.foldl_append]

theorem length_evalCircuit (assign : List Bool) (gs : List (ℕ × ℕ × ℕ)) :
    (EvalCircuit assign gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [evalCircuit_append, ih]

/-- The first `j` values of an evaluation are the evaluation of the first `j` gates. -/
private theorem take_evalCircuit (assign : List Bool) (gs : List (ℕ × ℕ × ℕ)) (j : ℕ) :
    (EvalCircuit assign gs).take j = EvalCircuit assign (gs.take j) := by
  induction gs using List.reverseRecOn generalizing j with
  | nil => simp [EvalCircuit]
  | append_singleton gs g ih =>
    rw [evalCircuit_append]
    by_cases hj : j ≤ gs.length
    · rw [List.take_append_of_le_length (by simpa [length_evalCircuit] using hj), ih,
        List.take_append_of_le_length hj]
    · rw [List.take_of_length_le (by simp [length_evalCircuit]; omega),
        List.take_of_length_le (by simp; omega), evalCircuit_append]

/-- Each value of an evaluation is the value of its gate on the values before it. -/
private theorem getElem_evalCircuit (assign : List Bool) (gs : List (ℕ × ℕ × ℕ)) (j : ℕ)
    (hj : j < gs.length) :
    (EvalCircuit assign gs)[j]'(by rw [length_evalCircuit]; exact hj) =
      GateValue assign ((EvalCircuit assign gs).take j) gs[j] := by
  have hgs : gs.take (j + 1) = gs.take j ++ [gs[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  have h := take_evalCircuit assign gs (j + 1)
  rw [hgs, evalCircuit_append, ← take_evalCircuit] at h
  have hl : ((EvalCircuit assign gs).take j).length = j := by
    simp only [List.length_take, length_evalCircuit]
    omega
  have h' : ((EvalCircuit assign gs).take (j + 1))[j]? =
      ((EvalCircuit assign gs).take j ++
        [GateValue assign ((EvalCircuit assign gs).take j) gs[j]])[j]? := by
    rw [h]
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self j), List.getElem?_append_right hl.le, hl,
    Nat.sub_self, List.getElem?_eq_getElem (by rw [length_evalCircuit]; exact hj)] at h'
  simpa using h'

/-- On an input below `n + j`, `refVal` gives the value that evaluation gives it after `j` gates,
when the entries of `C` are `(n + k, v)`. -/
private theorem refVal_eq {n j r : ℕ} {T : List ℕ} {C : List (ℕ × Bool)} {assign : List Bool}
    (hlen : assign.length = n) (hC : ∀ k (hk : k < C.length), (C[k]).1 = n + k)
    (hj : j ≤ C.length) (hr : r < n + j) (hT : r < n → T.contains r = assign.getD r false) :
    refVal n T C r = CircuitRef assign ((C.take j).map Prod.snd) r := by
  unfold refVal CircuitRef
  rw [hlen]
  by_cases h : r < n
  · rw [ite_eq_left h, ite_eq_left h, hT h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hk : r - n < C.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt (by omega),
      List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.getD_some]
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨e, he, hb⟩
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have hkr : k = r - n := by have := hC k hk'; omega
      subst hkr
      exact hb.2
    · intro hv
      refine ⟨C[r - n], List.getElem_mem hk, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, hC _ hk, hv, and_true]
      omega

/-- With the inputs of a gate below `n + j` read as evaluation reads them, the gate passes its
check against `(n + j, v)` exactly when it is well formed at position `j` and `v` is its value. -/
private theorem gateOk_iff {n j : ℕ} {T : List ℕ} {C : List (ℕ × Bool)} {assign vals : List Bool}
    {g : ℕ × ℕ × ℕ} {v : Bool} (hlen : assign.length = n)
    (ha : g.2.1 < n + j → refVal n T C g.2.1 = CircuitRef assign vals g.2.1)
    (hb : g.2.2 < n + j → refVal n T C g.2.2 = CircuitRef assign vals g.2.2) :
    gateOk n T C g (n + j, v) = true ↔
      (g.1 ≤ 5 ∧ ((g.1 = 0 ∨ g.1 = 1) → g.2.1 < n + j ∧ g.2.2 < n + j) ∧
        (g.1 = 2 → g.2.1 < n + j) ∧ (g.1 = 3 → g.2.1 < n)) ∧ v = GateValue assign vals g := by
  obtain ⟨o, a, b⟩ := g
  dsimp only at ha hb ⊢
  -- A variable input below `n` reads the assignment.
  have ha' : a < n → refVal n T C a = assign.getD a false := fun h => by
    rw [ha (by omega)]
    simp [CircuitRef, hlen, h]
  match o with
  | 0 =>
    by_cases h₁ : a < n + j <;> by_cases h₂ : b < n + j <;>
      simp [gateOk, GateValue, h₁, h₂, ha, hb]
  | 1 =>
    by_cases h₁ : a < n + j <;> by_cases h₂ : b < n + j <;>
      simp [gateOk, GateValue, h₁, h₂, ha, hb]
  | 2 =>
    by_cases h₁ : a < n + j <;> simp [gateOk, GateValue, h₁, ha]
  | 3 =>
    by_cases h₁ : a < n <;> simp [gateOk, GateValue, h₁, ha']
  | 4 => simp [gateOk, GateValue]
  | 5 => simp [gateOk, GateValue]
  | o + 6 => simp [gateOk]

/-- **Soundness.** A passing certificate `(T, C)` gives a well-formed instance that the assignment
"`x_r` is true when `r ∈ T`" satisfies. -/
private theorem check_sound {i : CircuitSatInstance} {w : Certificate} (h : check i w = true) :
    WellFormed i ∧ CircuitSatFeasible i := by
  obtain ⟨n, gates⟩ := i
  obtain ⟨T, C⟩ := w
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hchain, hhead⟩, hlen, hgates⟩ := h
  cases C with
  | nil => simp [chainOk] at hchain
  | cons e C =>
  obtain ⟨hidx, hlast⟩ := chainOk_spec e C hchain
  simp only [List.headD_cons] at hhead
  have hC : ∀ k (hk : k < (e :: C).length), ((e :: C)[k]).1 = n + k := fun k hk => by
    rw [hidx k hk, hhead]
  -- The assignment that sets exactly the variables in `T` to true.
  set assign : List Bool := (List.range n).map fun x => T.contains x with hassign
  have hal : assign.length = n := by simp [hassign]
  have hT : ∀ r, r < n → T.contains r = assign.getD r false := fun r hr => by
    simp [hassign, List.getD_eq_getElem?_getD, hr]
  -- Gate `j` passes its check against `(n + j, v)`.
  have hgate : ∀ j (hj : j < gates.length),
      gateOk n T (e :: C) gates[j] (n + j, ((e :: C)[j]'(by omega)).2) = true := by
    intro j hj
    have hj' : j < (gates.zip (e :: C)).length := by simp only [List.length_zip]; omega
    have hmem := hgates _ (List.getElem_mem hj')
    rw [List.getElem_zip] at hmem
    rwa [show (e :: C)[j] = (n + j, ((e :: C)[j]).2) from Prod.ext (hC j _) rfl] at hmem
  have href : ∀ j (hj : j ≤ (e :: C).length) r, r < n + j →
      refVal n T (e :: C) r = CircuitRef assign (((e :: C).take j).map Prod.snd) r :=
    fun j hj r hr => refVal_eq hal hC hj hr (hT r)
  -- The values of the entries are the evaluation.
  have heval : ∀ j, j ≤ gates.length →
      EvalCircuit assign (gates.take j) = ((e :: C).take j).map Prod.snd := by
    intro j
    induction j with
    | zero => intro; simp [EvalCircuit]
    | succ j ih =>
      intro hj
      have hj' : j < gates.length := by omega
      have hjC : j < (e :: C).length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some, evalCircuit_append,
        ih hj'.le, List.take_add_one (l := e :: C), List.getElem?_eq_getElem hjC,
        Option.toList_some, List.map_append, List.map_singleton]
      congr 2
      exact ((gateOk_iff hal (href j hjC.le _) (href j hjC.le _)).mp (hgate j hj')).2.symm
  refine ⟨fun p hp => ?_, assign, hal, ?_⟩
  · obtain ⟨g, j⟩ := p
    dsimp only at hp ⊢
    obtain ⟨hj, hg⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)
    dsimp only at hj hg
    subst hg
    exact ((gateOk_iff hal (href j (by omega) _) (href j (by omega) _)).mp (hgate j hj)).1
  · rw [← List.take_length (l := gates), heval _ le_rfl, hlen, List.take_length]
    exact hlast

/-- The certificate of an assignment: the variables that it sets to true among the inputs that the
gates name, and the values of the evaluation with their input indices. -/
private def certificateOf (i : CircuitSatInstance) (assign : List Bool) : Certificate :=
  ((i.2.flatMap fun g => [g.2.1, g.2.2]).filter fun r => assign.getD r false,
    ((EvalCircuit assign i.2).zipIdx i.1).map Prod.swap)

/-- **Completeness.** A well-formed instance that an assignment satisfies passes the certificate
of that assignment. -/
private theorem check_complete {i : CircuitSatInstance} (hw : WellFormed i) {assign : List Bool}
    (hlen : assign.length = i.1) (hsat : (EvalCircuit assign i.2).getLast? = some true) :
    check i (certificateOf i assign) = true := by
  obtain ⟨n, gates⟩ := i
  dsimp only at hlen hsat hw ⊢
  have hvl : (EvalCircuit assign gates).length = gates.length := length_evalCircuit _ _
  have hval := getElem_evalCircuit assign gates
  set vals := EvalCircuit assign gates with hvals
  set T := (gates.flatMap fun g => [g.2.1, g.2.2]).filter fun r => assign.getD r false with hTdef
  set C := (vals.zipIdx n).map Prod.swap with hCdef
  have hCl : C.length = gates.length := by simp [hCdef, hvl]
  have hCk : ∀ k (hk : k < C.length), C[k] = (n + k, vals[k]'(by simp [hCdef] at hk; omega)) :=
    fun k hk => by simp [hCdef, List.getElem_zipIdx]
  have hC : ∀ k (hk : k < C.length), (C[k]).1 = n + k := fun k hk => by rw [hCk]
  have hCv : ∀ j, (C.take j).map Prod.snd = vals.take j := fun j => by
    rw [List.map_take, hCdef, List.map_map]
    congr 1
    exact (List.zipIdx_map_fst n vals)
  obtain ⟨v₀, vs, hv⟩ : ∃ v₀ vs, vals = v₀ :: vs := by
    cases h : vals with
    | nil => rw [h] at hsat; simp at hsat
    | cons v₀ vs => exact ⟨v₀, vs, rfl⟩
  change check (n, gates) (T, C) = true
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨chainOk_zipIdx _ _ hsat, by rw [hCdef, hv]; simp⟩, hCl.symm, fun p hp => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hk' : k < gates.length := by simp only [List.length_zip] at hk; omega
  rw [List.getElem_zip, hCk k (by omega)]
  -- The inputs of gate `k` are among the inputs that `T` filters.
  have hT : ∀ r, (r = gates[k].2.1 ∨ r = gates[k].2.2) → r < n →
      T.contains r = assign.getD r false := by
    intro r hr _
    rw [Bool.eq_iff_iff, List.contains_iff_mem, hTdef, List.mem_filter, List.mem_flatMap]
    exact ⟨fun h => h.2, fun h => ⟨⟨gates[k], List.getElem_mem hk',
      by rcases hr with rfl | rfl <;> simp⟩, h⟩⟩
  have href : ∀ r, (r = gates[k].2.1 ∨ r = gates[k].2.2) → r < n + k →
      refVal n T C r = CircuitRef assign (vals.take k) r := fun r hr hrk => by
    rw [← hCv k]
    exact refVal_eq hlen hC (by omega) hrk (hT r hr)
  refine (gateOk_iff hlen (href _ (Or.inl rfl)) (href _ (Or.inr rfl))).mpr ⟨?_, hval k hk'⟩
  exact hw (gates[k], k) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hk']))

/-! ### Polynomial-time checks on decoded inputs -/

-- Check consecutive indices in parallel, and read the last value separately. The default
-- makes the empty chain fail.
private theorem chainOk_eq (C : List (ℕ × Bool)) :
    chainOk C = ((C.zip C.tail).all (fun p => decide (p.1.1 + 1 = p.2.1)) &&
      (C.getD (C.length - 1) (0, false)).2) := by
  match C with
  | [] => rfl
  | [_] => simp [chainOk, List.getD]
  | e :: f :: cs =>
    rw [chainOk, chainOk_eq (f :: cs)]
    simp [List.getD_eq_getElem?_getD, Bool.and_assoc]

private theorem polyChain : PolyRaw chainOk := by
  simp_rw [show chainOk = _ from funext chainOk_eq, ← List.drop_one]
  apply PolyRaw.and_comp
  · apply PolyRaw.all_comp
    · exact (PolyRaw.id.pair (PolyRaw.id.drop_comp (PolyRaw.const 1))).comp PolyRaw.zip
    · fun_prop
  · fun_prop

private theorem checkPoly : Checks (fun z : CircuitSatInstance × Certificate =>
    check z.1 z.2 = true) := by
  have h : Reads (fun z : CircuitSatInstance × Certificate => z) := Reads.self
  have hc := h.snd.snd
  have hh : Reads (fun z : CircuitSatInstance × Certificate => (z.2.2.headD (0, false)).1) := by
    have hget : Reads (fun z : CircuitSatInstance × Certificate => z.2.2.getD 0 (0, false)) :=
      Decoded.Readable.get hc (Reads.const 0) _
    simpa only [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, List.headD_eq_head?_getD]
      using hget.fst
  have hz : Reads (fun z : CircuitSatInstance × Certificate => z.1.2.zip z.2.2) := by
    obtain ⟨P, hp, ep⟩ := h.fst.snd.pair hc
    obtain ⟨F, hf, ef⟩ := Decodable.canon (α := List (ℕ × ℕ × ℕ) × List (ℕ × Bool))
    obtain ⟨Z, hz, ez⟩ := PolyRaw.zip (δ := ℕ × ℕ × ℕ) (β := ℕ × Bool)
    refine ⟨_, (hp.comp hf).comp hz, fun hd => ?_⟩
    simp only [Function.comp_apply, ef _ _ (ep hd), ez, bitDecode_bitEncode]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply Checks.and _ ((Checks.lengthEq h.fst.snd (Decoded.Readable.len hc)).and _)
  · apply Checks.and _ (Checks.eq hh h.fst.fst)
    obtain ⟨C, hC, eC⟩ := hc
    exact ⟨_, hC.comp (polyDecodeThen polyChain.isPolyTime false), fun hd => by simp [eC hd]⟩
  · apply Checks.all hz
    have hg : PolyRaw (fun z : (CircuitSatInstance × Certificate) × (ℕ × ℕ × ℕ) × ℕ × Bool =>
        gateOk z.1.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2) := by
      simp only [gateOk, refVal, List.contains_eq_mem, Bool.beq_eq_decide_eq]
      fun_prop
    exact ⟨_, polyDecodeThen hg.isPolyTime false, fun hd => by simp [hd]⟩

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate of an assignment to the `n` variables of an
instance is at most `20 (|x| + 1)²` bits long on an encoding `x` of the instance. -/
private theorem length_certificateOf_le_of_decode {x : List Bool} {i : CircuitSatInstance}
    (hx : bitDecode x = some i) {assign : List Bool} (hlen : assign.length = i.1) :
    (bitEncode (certificateOf i assign)).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨n, gates⟩ := i
  obtain ⟨Np, Gp, rfl, hNp, hGp⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  dsimp only at hlen
  have hm : gates.length ≤ Gp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hGp
  have hsn : n.size ≤ Np.length + 1 := by
    rw [← show decodeNat Np = n from Option.some.inj hNp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  -- The variables set to true are among the `2 m` inputs and are below `n`.
  have hTl : ((gates.flatMap fun g => [g.2.1, g.2.2]).filter fun r =>
      assign.getD r false).length ≤ 2 * gates.length := by
    refine (List.length_filter_le _ _).trans (le_of_eq ?_)
    induction gates with
    | nil => rfl
    | cons g gates ih => simp; omega
  have hTs : ∀ t ∈ ((gates.flatMap fun g => [g.2.1, g.2.2]).filter fun r =>
      assign.getD r false), t.size ≤ n.size := by
    intro t ht
    have ht' := (List.mem_filter.mp ht).2
    have htn : t < n := by
      by_contra h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at ht'
      simp at ht'
    exact Nat.size_le_size htn.le
  have hTb := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le _ _ hTs
  -- The indices `n + k` of the entries have at most `size n + m` bits.
  have hsize : ∀ k, (n + k).size ≤ n.size + k := fun k => by
    rw [Nat.size_le, pow_add]
    have h₁ := Nat.lt_size_self n
    have h₂ : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h₃ : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
    nlinarith
  have hCs : ∀ e ∈ ((EvalCircuit assign gates).zipIdx n).map Prod.swap,
      e.1.size ≤ n.size + gates.length := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    simp only [List.length_map, List.length_zipIdx, length_evalCircuit] at hk
    simp only [List.getElem_map, List.getElem_zipIdx, Prod.fst_swap]
    exact (hsize k).trans (by omega)
  have hCb : (bitEncode (((EvalCircuit assign gates).zipIdx n).map Prod.swap)).length ≤
      gates.length * (4 * (n.size + gates.length) + 5) := by
    have he : ∀ e ∈ ((EvalCircuit assign gates).zipIdx n).map Prod.swap,
        (bitEncode e).length ≤ 2 * (n.size + gates.length) + 2 := by
      intro e h
      rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, length_bitEncode_bool]
      have := hCs e h
      omega
    simpa only [List.length_map, List.length_zipIdx, length_evalCircuit, show
      2 * (2 * (n.size + gates.length) + 2) + 1 = 4 * (n.size + gates.length) + 5 by omega]
      using length_bitEncode_list_le he
  change (delimit (bitEncode ((gates.flatMap fun g => [g.2.1, g.2.2]).filter fun r =>
      assign.getD r false)) ++ bitEncode (((EvalCircuit assign gates).zipIdx n).map
        Prod.swap)).length ≤ _
  simp only [List.length_append, length_delimit]
  set L := (delimit Np ++ Gp).length
  have hL : Np.length + 1 + Gp.length ≤ L := by
    simp only [L, List.length_append, length_delimit]
    omega
  have h₁ : ((gates.flatMap fun g => [g.2.1, g.2.2]).filter fun r =>
      assign.getD r false).length * (2 * n.size + 1) ≤ 2 * L * (2 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : gates.length * (4 * (n.size + gates.length) + 5) ≤ L * (8 * L + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- **CIRCUIT SAT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem circuitSat_mem_NP :
    circuitSatDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hi : PolyDecodable CircuitSatInstance := polyDecodable_prod hn
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn)))
  have hw : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list hn)
    (polyDecodable_list (polyDecodable_prod hn polyDecodable_bool))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CircuitSatFeasible i)
    (check := fun i c => check i c = true) hi hw (Polynomial.C 20 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => check_sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := CircuitSatInstance) x <;> simp [circuitSatDec, hx]
  · obtain ⟨hwf, assign, hlen, hsat⟩ := hg
    exact ⟨certificateOf i assign, check_complete hwf hlen hsat,
      by simpa using length_certificateOf_le_of_decode hx hlen⟩

end MetaMathlibExt.Complexity.NPComplete.CircuitSat
