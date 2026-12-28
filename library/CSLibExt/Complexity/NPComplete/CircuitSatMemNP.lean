/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CircuitSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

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
* `checkRaw`, the verifier: the check on bit strings, read on the raw input with the
  polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; the
  successor test `s + 1 = s'` is the SUBSET-SUM verifier on the instance `(s, 1; s')` (`succRaw`).
  `checkRaw_eq` relates it to `check`, and `polyVerify` proves it polynomial-time.
* `circuitSat_mem_NP`: CIRCUIT SAT belongs to NP.

The layout of the verifier and of these proofs, and the proof of `circuitSat_mem_NP` from them,
follow `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircuitSat

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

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

private theorem length_evalCircuit (assign : List Bool) (gs : List (ℕ × ℕ × ℕ)) :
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

/-! ### Helpers adapted from other modules

Each helper in this section copies or adapts a private helper of another module, which its note
names. -/

-- Adapted from the private `guard` of `KAnonymityMemNP.lean`.
/-- `decodeNat x + 1 = decodeNat y`, decided by the SUBSET-SUM verifier on the instance
`(decodeNat x, 1; decodeNat y)` with the full mask. -/
private def succRaw (x y : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat y) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat x) ++ delimit [true])) [true, true]

-- Adapted from the private `guard_iff` of `KAnonymityMemNP.lean`.
private theorem succRaw_iff (x y : List Bool) :
    succRaw x y = true ↔ decodeNat x + 1 = decodeNat y := by
  have he : delimit (Cslib.Complexity.FramedCNF.normalizeNat y) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat x) ++ delimit [true]) =
        Cslib.Complexity.Karp.encodeSS [decodeNat x, 1] (decodeNat y) := by
    simp only [Cslib.Complexity.Karp.encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rfl
  rw [succRaw, he, Cslib.Complexity.Karp.SSVerify.ssCheck_encode]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

-- Adapted from the private `polyGuard` of `KAnonymityMemNP.lean`.
private theorem polySucc {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => succRaw (a s) (b s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hs := polyPack (hb.comp hn) (polyPack (ha.comp hn) (polyConst (delimit [true])))
  exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hs (polyConst [true, true])).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck

-- Copy of the private lemma `blocks_of_decode` of `FrameLoop.lean`.
private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

-- Copy of the private lemma `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### The check on raw bit strings -/

/-- A natural `t` equal to the natural `k`, read on `delimit k ++ t`. -/
private def natEqRaw (k t : List Bool) : Bool := decide (decodeNat t = decodeNat k)

/-- A certificate entry `e` with index `k` and value true, read on `delimit k ++ e`. -/
private def entryRaw (k e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat k) && (afterFrame e).headD false

/-- The value of the input `r`, read on `delimit c ++ r` for `c = delimit N ++ delimit T ++ C`. -/
private def refRaw (c r : List Bool) : Bool :=
  if decide (decodeNat r < decodeNat (firstFrame c)) then
    anyF natEqRaw r (firstFrame (afterFrame c))
  else anyF entryRaw r (afterFrame (afterFrame c))

/-- Consecutive certificate entries `e` and `f`, read on `delimit c ++ delimit e ++ f`: the index
of `f` is one more than that of `e`, and when `f` is empty (after the last entry) the value of `e`
is true. -/
private def chainRaw (_ e f : List Bool) : Bool :=
  if f.isEmpty then (afterFrame e).headD false else succRaw (firstFrame e) (firstFrame f)

/-- A gate `g` checked against its certificate entry `e`, read on `delimit c ++ delimit g ++ e`
for `c = delimit N ++ delimit T ++ C`. -/
private def gateRaw (c g e : List Bool) : Bool :=
  decide (decodeNat (firstFrame g) < 6) &&
    (!decide (decodeNat (firstFrame g) = 0) ||
      decide (decodeNat (firstFrame (afterFrame g)) < decodeNat (firstFrame e)) &&
        decide (decodeNat (afterFrame (afterFrame g)) < decodeNat (firstFrame e)) &&
        (afterFrame e).headD false ==
          (refRaw c (firstFrame (afterFrame g)) && refRaw c (afterFrame (afterFrame g)))) &&
    (!decide (decodeNat (firstFrame g) = 1) ||
      decide (decodeNat (firstFrame (afterFrame g)) < decodeNat (firstFrame e)) &&
        decide (decodeNat (afterFrame (afterFrame g)) < decodeNat (firstFrame e)) &&
        (afterFrame e).headD false ==
          (refRaw c (firstFrame (afterFrame g)) || refRaw c (afterFrame (afterFrame g)))) &&
    (!decide (decodeNat (firstFrame g) = 2) ||
      decide (decodeNat (firstFrame (afterFrame g)) < decodeNat (firstFrame e)) &&
        (afterFrame e).headD false == !refRaw c (firstFrame (afterFrame g))) &&
    (!decide (decodeNat (firstFrame g) = 3) ||
      decide (decodeNat (firstFrame (afterFrame g)) < decodeNat (firstFrame c)) &&
        (afterFrame e).headD false == refRaw c (firstFrame (afterFrame g))) &&
    (!decide (decodeNat (firstFrame g) = 4) || (afterFrame e).headD false) &&
    (!decide (decodeNat (firstFrame g) = 5) || !(afterFrame e).headD false)

/-- **The verifier.** The check on a raw instance `x = delimit N ++ G` and a raw certificate
`w = delimit T ++ C`: both decode, and the chain of `C` and every gate pass. -/
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := CircuitSatInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    all2 chainRaw [] (afterFrame w) (afterFrame (afterFrame w) ++ delimit []) &&
    decide (decodeNat (firstFrame (firstFrame (afterFrame w))) = decodeNat (firstFrame x)) &&
    all2 gateRaw (delimit (firstFrame x) ++ w) (afterFrame x) (afterFrame w)

/-! ### The raw check reads the decoded instance -/

private theorem refRaw_eq {N Tw Cw : List Bool} {T : List ℕ} {C : List (ℕ × Bool)}
    (hT : bitDecode Tw = some T) (hC : bitDecode Cw = some C) (r : List Bool) :
    refRaw (delimit N ++ (delimit Tw ++ Cw)) r = refVal (decodeNat N) T C (decodeNat r) := by
  simp only [refRaw, refVal, firstFrame_delimit, afterFrame_delimit, decide_eq_true_eq]
  rw [anyF_decode hT (Q := fun t => decide (t = decodeNat r)) (fun t k ht => by
      simp only [natEqRaw, Option.some.inj ht]),
    anyF_decode hC (Q := fun e => decide (e.1 = decodeNat r) && e.2) (fun e' p hp => by
      obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
      simp only [entryRaw, Option.some.inj hp₁, bool_eq_of_decode hp₂, List.headD_cons])]
  have hc : (T.any fun t => decide (t = decodeNat r)) = T.contains (decodeNat r) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
    simp
  rw [hc]

private theorem gateRaw_eq {N Tw Cw g e : List Bool} {T : List ℕ} {C : List (ℕ × Bool)}
    {gate : ℕ × ℕ × ℕ} {entry : ℕ × Bool} (hT : bitDecode Tw = some T)
    (hC : bitDecode Cw = some C) (hg : bitDecode g = some gate)
    (he : bitDecode e = some entry) :
    gateRaw (delimit N ++ (delimit Tw ++ Cw)) g e = gateOk (decodeNat N) T C gate entry := by
  obtain ⟨o, a, b⟩ := gate
  obtain ⟨s, v⟩ := entry
  obtain ⟨ho, hab⟩ := decode_pair_fields hg
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  obtain ⟨hs, hv⟩ := decode_pair_fields he
  have ev : (afterFrame e).headD false = v := by rw [bool_eq_of_decode hv]; rfl
  simp only [gateRaw, gateOk, refRaw_eq hT hC, firstFrame_delimit, Option.some.inj ho,
    Option.some.inj ha, Option.some.inj hb, Option.some.inj hs, ev]

private theorem chain_blocks : ∀ {b : List Bool} {e : ℕ × Bool} {bs : List (List Bool)}
    {C : List (ℕ × Bool)}, bitDecode b = some e →
    List.Forall₂ (fun b a => bitDecode (α := ℕ × Bool) b = some a) bs C →
    ((b :: bs).zip (bs ++ [[]])).all (fun p => chainRaw [] p.1 p.2) = chainOk (e :: C)
  | b, e, [], [], hb, .nil => by
    obtain ⟨-, hv⟩ := decode_pair_fields hb
    simp [chainRaw, chainOk, bool_eq_of_decode hv]
  | b, e, b' :: bs, e' :: C, hb, .cons hb' hf => by
    have ih := chain_blocks hb' hf
    obtain ⟨hs, -⟩ := decode_pair_fields hb
    obtain ⟨hs', -⟩ := decode_pair_fields hb'
    obtain ⟨p, r, rfl, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb'
    have hne : (delimit p ++ r).isEmpty = false := by
      cases p <;> simp [delimit]
    have hsucc : chainRaw [] b (delimit p ++ r) = decide (e.1 + 1 = e'.1) := by
      rw [chainRaw, hne, ite_eq_right Bool.false_ne_true, Bool.eq_iff_iff, succRaw_iff,
        Option.some.inj hs, Option.some.inj hs', decide_eq_true_eq]
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, hsucc, ih, chainOk]

/-- On a decoded certificate list, the raw chain check is the chain check. -/
private theorem chainRaw_eq {Cw : List Bool} {C : List (ℕ × Bool)}
    (hC : bitDecode Cw = some C) :
    all2 chainRaw [] Cw (afterFrame Cw ++ delimit []) = chainOk C := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode hC
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases hf with
  | nil => rfl
  | @cons b e bs C hba hf' =>
    have h₁ : afterFrame ((b :: bs).map delimit).flatten ++ delimit [] =
        ((bs ++ [[]]).map delimit).flatten := by simp
    rw [h₁, all2_frames, decide_eq_true (by simp), Bool.true_and]
    exact chain_blocks hba hf'

private theorem headRaw_eq {Cw : List Bool} {C : List (ℕ × Bool)} (hC : bitDecode Cw = some C) :
    decodeNat (firstFrame (firstFrame Cw)) = (C.headD (0, false)).1 := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode hC
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  cases hf with
  | nil => rfl
  | cons hba _ =>
    simp only [List.map_cons, List.flatten_cons, firstFrame_delimit, List.headD_cons]
    exact Option.some.inj (decode_pair_fields hba).1

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : CircuitSatInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, gates⟩ := i
  obtain ⟨T, C⟩ := c
  rw [checkRaw, hx, hw]
  obtain ⟨N, G, rfl, hN, hG⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Tw, Cw, rfl, hT, hC⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hw
  have en : decodeNat N = n := Option.some.inj hN
  simp only [check, Option.isSome_some, Bool.true_and, firstFrame_delimit, afterFrame_delimit]
  rw [chainRaw_eq hC, headRaw_eq hC, en, all2_decode (Q := fun g e => gateOk n T C g e) hG hC
    (fun g e gate entry hg he => by rw [gateRaw_eq hT hC hg he, en])]

/-! ### The verifier is polynomial-time -/

private theorem polyNatEqConst {a : List Bool → List Bool} (ha : IsPolyTime a) (k : ℕ) :
    IsPolyTime fun s => decide (decodeNat (a s) = k) := by
  have h := polyNatEq ha (polyConst (encodeNat k))
  simp only [decode_encodeNat] at h
  exact h

private theorem polyNatLtConst {a : List Bool → List Bool} (ha : IsPolyTime a) (k : ℕ) :
    IsPolyTime fun s => decide (decodeNat (a s) < k) := by
  have h := polyNatLt ha (polyConst (encodeNat k))
  simp only [decode_encodeNat] at h
  exact h

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) hF) (polyHead (hA.comp hA))
  have hRef : ∀ {c r : List Bool → List Bool}, IsPolyTime c → IsPolyTime r →
      IsPolyTime fun s => refRaw (c s) (r s) := fun hc hr =>
    polyIteB (polyNatLt hr (hc.comp hF)) (polyAnyF hNatEq hr ((hc.comp hA).comp hF))
      (polyAnyF hEntry hr ((hc.comp hA).comp hA))
  have hChain : IsPolyTime fun s => chainRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB ((hA.comp hA).comp polyIsEmpty) (polyHead ((hA.comp hF).comp hA))
      (polySucc ((hA.comp hF).comp hF) ((hA.comp hA).comp hF))
  -- The fields of the gate `firstFrame (afterFrame s)` and of its entry
  -- `afterFrame (afterFrame s)`, for the context `firstFrame s`.
  have hG := hA.comp hF
  have hE := hA.comp hA
  have hO := hG.comp hF
  have hIa := (hG.comp hA).comp hF
  have hIb := (hG.comp hA).comp hA
  have hS := hE.comp hF
  have hV := polyHead (hE.comp hA)
  have hN := hF.comp hF
  have hRa := hRef hF hIa
  have hRb := hRef hF hIb
  have hGate : IsPolyTime fun s => gateRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLtConst hO 6)
        (combine Bool.or (polyNotB (polyNatEqConst hO 0))
          (combine Bool.and (combine Bool.and (polyNatLt hIa hS) (polyNatLt hIb hS))
            (combine (· == ·) hV (combine Bool.and hRa hRb)))))
        (combine Bool.or (polyNotB (polyNatEqConst hO 1))
          (combine Bool.and (combine Bool.and (polyNatLt hIa hS) (polyNatLt hIb hS))
            (combine (· == ·) hV (combine Bool.or hRa hRb)))))
        (combine Bool.or (polyNotB (polyNatEqConst hO 2))
          (combine Bool.and (polyNatLt hIa hS) (combine (· == ·) hV (polyNotB hRa)))))
        (combine Bool.or (polyNotB (polyNatEqConst hO 3))
          (combine Bool.and (polyNatLt hIa hN) (combine (· == ·) hV hRa))))
        (combine Bool.or (polyNotB (polyNatEqConst hO 4)) hV))
      (combine Bool.or (polyNotB (polyNatEqConst hO 5)) (polyNotB hV))
  have hCw := hW.comp hA
  have hChains := polyAll2 hChain (polyConst []) hCw
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hCw.comp hA)
      (polyConst (delimit [])))
  have hHead := polyNatEq ((hCw.comp hF).comp hF) (hX.comp hF)
  have hGates := polyAll2 hGate (polyPack (hX.comp hF) hW) (hX.comp hA) hCw
  have hinst : PolyDecodable CircuitSatInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_bool))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX)
    (hcert _ hW)) hChains) hHead) hGates

/-- The verifier, as a test on pairs of bit strings, is polynomial-time. -/
private theorem polyVerify : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_
  -- The encoding of the pair `(x, w)` is `delimit (bitEncode x) ++ bitEncode w`.
  change checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
      (firstFrame (delimit (bitEncode q.1) ++ bitEncode q.2)))
    (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits
      (afterFrame (delimit (bitEncode q.1) ++ bitEncode q.2))) = checkRaw q.1 q.2
  rw [firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### The certificate is short -/

/-- The encoding of a list of certificate entries `(s, v)` takes `4 size(s) + 5` bits per entry,
where `size(s)` is the number of binary digits of `s`. -/
private theorem length_encode_entries (C : List (ℕ × Bool)) :
    (bitEncode C).length = (C.map fun e => 4 * e.1.size + 5).sum := by
  induction C with
  | nil => rfl
  | cons e C ih =>
    change (delimit (delimit (bitEncode e.1) ++ [e.2]) ++ bitEncode C).length = _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_cons, List.length_nil, ih, List.map_cons, List.sum_cons]
    omega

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
    have := size_decodeNat_le Np
    rwa [Option.some.inj hNp] at this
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
    rw [length_encode_entries]
    refine (List.sum_le_length_nsmul _ (4 * (n.size + gates.length) + 5) fun y hy => ?_).trans
      (le_of_eq ?_)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      have := hCs e he
      omega
    · simp [length_evalCircuit]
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
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := CircuitSatInstance) x with
  | none => simp [circuitSatDec, checkRaw, hx]
  | some i =>
    simp only [circuitSatDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, assign, hlen, hsat⟩
      refine ⟨bitEncode (certificateOf i assign), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hlen
      · rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hlen hsat
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [checkRaw, hw] at hv
      | some c =>
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.CircuitSat
