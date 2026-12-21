/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.VectorBinPackingDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import Mathlib.Tactic.Linarith
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to VECTOR BIN PACKING

Reduce through PARTITION. For a list of total `t > 0`, give each occurrence of `a` the vector
`(2a / t, 0)` and ask for two bins. The total first-coordinate load is two, so both bins must
be full. A zero total needs no division: the empty packing is a yes-instance.

The PARTITION to SUBSET-SUM map supplies the doubled entries and the total. A finite-state
scan prepares the prefix of each vector encoding. A stack machine appends the same suffix,
containing the total and the zero coordinate, to each prefix.
-/

namespace MetaMathlibExt.Complexity.NPComplete.VectorBinPacking

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity.PolynomialEncoding StreamScan FrameMap FrameLoop
open Cslib.Complexity.Karp (encodeSS noSS)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Two bins of equal load -/

private theorem split_iff {n t : ℕ} (w : Fin n → ℕ) (ht : ∑ j, w j = t * 2) :
    (∃ S : Finset (Fin n), ∑ j ∈ S, w j = t) ↔
      ∃ σ : Fin n → Fin 2, ∀ b, ∑ j ∈ univ.filter (fun j => σ j = b), w j ≤ t := by
  constructor
  · rintro ⟨S, hS⟩
    have hc := S.sum_add_sum_compl w
    let σ : Fin n → Fin 2 := fun j => if j ∈ S then 0 else 1
    refine ⟨σ, fun b => ?_⟩
    fin_cases b
    · have h : univ.filter (fun j => σ j = 0) = S := by ext; simp [σ]
      exact le_of_eq (h ▸ hS : ∑ j ∈ univ.filter (fun j => σ j = 0), w j = t)
    · have h : univ.filter (fun j => σ j = 1) = Sᶜ := by ext; simp [σ]
      change ∑ j ∈ univ.filter (fun j => σ j = 1), w j ≤ t
      rw [h]
      omega
  · rintro ⟨σ, hσ⟩
    have h := sum_fiberwise univ σ w
    rw [Fin.sum_univ_two, ht] at h
    have h₀ := hσ 0
    have h₁ := hσ 1
    exact ⟨univ.filter (fun j => σ j = 0), by omega⟩

private def row (t a : ℕ) : List (ℕ × ℕ) := [(a, t), (0, 1)]

private abbrev packing (as : List ℕ) (t : ℕ) : VectorBinPackingInstance := (2, as.map (row t), 2)

private theorem packing_iff (as : List ℕ) (t : ℕ) (ht : 0 < t) (hs : as.sum = t * 2) :
    (∃ s : List ℕ, s.Sublist as ∧ s.sum = t) ↔
      WellFormed (packing as t) ∧ VectorBinPackingFeasible (packing as t) := by
  let i := packing as t
  let num := fun v : List (ℕ × ℕ) => (v.getD 0 (0, 1)).1
  let w : Item i → ℕ := num ∘ i.2.1.get
  have hw : (List.finRange i.2.1.length).map w = as := by
    rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]
    change (as.map (row t)).map num = as
    rw [List.map_map]
    exact List.map_id _
  have total : ∑ j, w j = t * 2 := by rw [← Fin.sum_ofFn, List.ofFn_eq_map, hw, hs]
  have sub := List.exists_sublist_map_sum_eq_iff _ (List.nodup_finRange _) w t
  rw [hw] at sub
  simp only [List.mem_finRange, implies_true, true_and] at sub
  have entry (j : Item i) : i.2.1.get j = row t (w j) := by
    have h : i.2.1.get j ∈ as.map (row t) := List.get_mem _ _
    obtain ⟨a, _, ha⟩ := List.mem_map.mp h
    change i.2.1.get j = row t (num (i.2.1.get j))
    rw [← ha]
    rfl
  have load (S : Finset (Item i)) :
      (∀ c : Fin 2, ∑ j ∈ S, coord i j c ≤ 1) ↔ ∑ j ∈ S, w j ≤ t := by
    have first (j : Item i) : coord i j 0 = (w j : ℚ) / t := by
      rw [coord, entry]; rfl
    have second (j : Item i) : coord i j 1 = 0 := by
      rw [coord, entry]
      change (0 : ℕ) / (1 : ℚ) = 0
      simp
    have cap : (∑ j ∈ S, coord i j 0) ≤ 1 ↔ ∑ j ∈ S, w j ≤ t := by
      simp only [first, ← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr ht : (0 : ℚ) < t),
        one_mul, ← Nat.cast_sum, Nat.cast_le]
    refine ⟨fun h => cap.mp (h 0), fun h c => ?_⟩
    fin_cases c
    · exact cap.mpr h
    · simp [second]
  rw [sub, split_iff w total]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨le_rfl, ?_, Nat.zero_lt_succ 1⟩, σ, fun b => (load _).mpr (hσ b)⟩
    intro v hv
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
    have hj : w j ≤ t := (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨mem_univ j, rfl⟩ : j ∈ univ.filter (fun k => σ k = σ j))).trans (hσ _)
    change (i.2.1.get j).length = 2 ∧ ∀ x ∈ i.2.1.get j, 0 < x.2 ∧ x.1 ≤ x.2
    rw [entry]
    simp [row, ht, hj]
  · rintro ⟨_, σ, hσ⟩
    exact ⟨σ, fun b => (load _).mp (hσ b)⟩

/-! ### Appending a common suffix to a sequence of frames -/

namespace Splice

open Turing Function TM2Program Cslib.Complexity.Host

-- Each payload bit is copied once. Each frame terminator emits the entire suffix instead.
private def expand (s : List Bool) : List Bool → List Bool
  | [] => []
  | false :: x => s ++ expand s x
  | true :: b :: x => b :: expand s x
  | [true] => false :: expand s []

private theorem expand_frame (s p x : List Bool) :
    expand s (delimit p ++ x) = p ++ (s ++ expand s x) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, expand, ih]

private def splice (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (s, r) => expand s r

private inductive Tape | input | suffix | tmp | acc | out
  deriving DecidableEq

private inductive Label | header | body | save | restore | emit | done
  deriving DecidableEq

-- Both the suffix and the accumulating output are stored backwards. Restoring the suffix
-- with `splitB` puts a copy on the accumulator in the same pass.
private def prog : Label → TM2.Stmt (fun _ : Tape => Bool) Label Bool
  | .header => .peek .input (fun _ o => o.isSome) <| .branch id
      (.pop .input (fun _ o => o.getD false) <| .branch id
        (.pop .input (fun _ o => o.getD false) <| .push .suffix id <| .goto fun _ => .header)
        (.goto fun _ => .body))
      (.goto fun _ => .done)
  | .body => .peek .input (fun _ o => o.isSome) <| .branch id
      (.pop .input (fun _ o => o.getD false) <| .branch id
        (.pop .input (fun _ o => o.getD false) <| .push .acc id <| .goto fun _ => .body)
        (.goto fun _ => .save))
      (.goto fun _ => .emit)
  | .save => moveB .suffix .tmp some id .save .restore
  | .restore => splitB .tmp .suffix .acc some id id .restore .body
  | .emit => moveB .acc .out some id .emit .done
  | .done => .halt

private def st (x s a : List Bool) : Tape → List Bool
  | .input => x
  | .suffix => s
  | .acc => a
  | _ => []

private theorem copy_run (x s a : List Bool) :
    Run prog (2 * s.length + 2) ⟨some .save, false, st x s a⟩
      ⟨some .body, false, st x s (s ++ a)⟩ := by
  obtain ⟨U, h, hs, ht, ha, hk⟩ := copyB_run (M := prog) (a := .suffix) (b := .acc)
    (t := .tmp) (first := .save) (second := .restore) (next := .body) (da := some)
    (dt := some) (ga := id) (gb := id) (gt := id) rfl rfl (by decide) (by decide)
    (by decide) (fun _ => rfl) (fun _ => rfl) s [] false (st x s a) (by simp [st]) rfl rfl
  have hu : U = st x s (s ++ a) := by
    funext k
    cases k with
    | suffix => exact hs
    | tmp => exact ht
    | acc => simpa [st] using ha
    | input => exact hk _ (by decide) (by decide) (by decide)
    | out => exact hk _ (by decide) (by decide) (by decide)
  rwa [hu] at h

private theorem body_run (x s a : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog ((3 * s.length + 4) * x.length + a.length + 2)
      ⟨some .body, v, st x s a⟩ ⟨some .done, v', S⟩ ∧
      S .out = a.reverse ++ expand s.reverse x := by
  induction x using expand.induct generalizing a v with
  | case1 =>
    have start : Run prog 1 ⟨some .body, v, st [] s a⟩ ⟨some .emit, false, st [] s a⟩ :=
      Run.single rfl
    obtain ⟨v', U, h, _, ho, _⟩ := moveB_run (M := prog) (self := .emit) (next := .done)
      (a := .acc) (b := .out) (d := some) (g := id) rfl (by decide) a a [] false
      (st [] s a) (by simp [st]) rfl rfl
    exact ⟨v', U, (start.trans h).le (by simp; omega), by simpa [st, expand] using ho⟩
  | case2 x ih =>
    have start : Run prog 1 ⟨some .body, v, st (false :: x) s a⟩
        ⟨some .save, false, st x s a⟩ := by
      apply Run.single
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    obtain ⟨v', U, h, ho⟩ := ih (s ++ a) false
    refine ⟨v', U, (((start.trans (copy_run x s a)).le le_rfl).trans h).mono ?_, ?_⟩
    · simp only [List.length_cons, List.length_append, Nat.mul_succ]; omega
    · simpa [expand, List.reverse_append, List.append_assoc] using ho
  | case3 b x ih =>
    have start : Run prog 1 ⟨some .body, v, st (true :: b :: x) s a⟩
        ⟨some .body, b, st x s (b :: a)⟩ := by
      apply Run.single
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    obtain ⟨v', U, h, ho⟩ := ih (b :: a) b
    refine ⟨v', U, ((start.le le_rfl).trans h).mono ?_, ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]; omega
    · simpa [expand, List.reverse_cons] using ho
  | case4 ih =>
    have start : Run prog 1 ⟨some .body, v, st [true] s a⟩
        ⟨some .body, false, st [] s (false :: a)⟩ := by
      apply Run.single
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    obtain ⟨v', U, h, ho⟩ := ih (false :: a) false
    refine ⟨v', U, ((start.le le_rfl).trans h).mono ?_, ?_⟩
    · simp; omega
    · simpa [expand, List.reverse_cons] using ho

private theorem header_run (x s : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog ((3 * (s.length + x.length) + 5) * (x.length + 1))
      ⟨some .header, v, st x s []⟩ ⟨some .done, v', S⟩ ∧
      S .out = (match undelimit x with
        | none => []
        | some (p, r) => expand (s.reverse ++ p) r) := by
  induction x using expand.induct generalizing s v with
  | case1 =>
    exact ⟨false, st [] s [], (Run.single rfl).le (by simp), rfl⟩
  | case2 x _ =>
    have start : Run prog 1 ⟨some .header, v, st (false :: x) s []⟩
        ⟨some .body, false, st x s []⟩ := by
      apply Run.single
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    obtain ⟨v', U, h, ho⟩ := body_run x s [] false
    refine ⟨v', U, ((start.le le_rfl).trans h).mono ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]; nlinarith
    · simpa [undelimit] using ho
  | case3 b x ih =>
    have start : Run prog 1 ⟨some .header, v, st (true :: b :: x) s []⟩
        ⟨some .header, b, st x (b :: s) []⟩ := by
      apply Run.single
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    obtain ⟨v', U, h, ho⟩ := ih (b :: s) b
    refine ⟨v', U, ((start.le le_rfl).trans h).mono ?_, ?_⟩
    · simp only [List.length_cons]; nlinarith
    · cases he : undelimit x <;> simpa [undelimit, he, List.reverse_cons] using ho
  | case4 ih =>
    have start : Run prog 1 ⟨some .header, v, st [true] s []⟩
        ⟨some .header, false, st [] (false :: s) []⟩ := by
      apply Run.single
      apply congrArg (TM2.Cfg.mk _ _)
      funext k; cases k <;> rfl
    obtain ⟨v', U, h, ho⟩ := ih (false :: s) false
    exact ⟨v', U, ((start.le le_rfl).trans h).mono (by simp; omega), ho⟩

private def tapes : List Tape := [.input, .suffix, .tmp, .acc, .out]

private noncomputable def machine : Comp where
  K := Tape
  finK := Fintype.ofList tapes (by intro k; cases k <;> decide)
  Γ := fun _ => Bool
  L := Label
  finL := Fintype.ofList [.header, .body, .save, .restore, .emit, .done]
    (by intro k; cases k <;> decide)
  prog := prog
  ks := tapes
  ks_nodup := by decide
  mem_ks := by intro k; cases k <;> decide

private theorem poly_splice : IsPolyTime splice := by
  refine isPolyTime_reduction (c := machine) (cX := .input) (cO := .out) (gX := id)
    (start := .header) (done := .done) (Equiv.refl Bool) splice
    ((Polynomial.C 3 * Polynomial.X + Polynomial.C 5) * (Polynomial.X + 1)) rfl ?_
  intro x
  obtain ⟨v, S, h, ho⟩ := header_run x [] false
  refine ⟨v, S, ?_, ?_⟩
  · change RunLe prog _ ⟨some .header, false, update (fun _ => []) .input (x.map id)⟩
      ⟨some .done, v, S⟩
    have hi : update (fun _ : Tape => []) .input x = st x [] [] := by
      funext k; cases k <;> rfl
    simpa [hi] using h
  · change S .out = (splice x).map id
    simpa [splice] using ho

end Splice

/-! ### From canonical SUBSET-SUM records to vectors -/

open Splice

-- The numerator is framed inside the pair, inside the row, inside the list of rows.
private def escape (x : List Bool) := x.flatMap fun b => [true, b]

private def front (p : List Bool) := escape (escape (delimit p))

private def back (d : List Bool) := delimit (delimit d ++ delimit (bitEncode ((0, 1) : ℕ × ℕ)))

private theorem row_encoding (a t : ℕ) :
    front (encodeNat a) ++ back (encodeNat t) = delimit (bitEncode (row t a)) := by
  change _ = delimit (delimit (delimit (encodeNat a) ++ encodeNat t) ++
    (delimit (bitEncode ((0, 1) : ℕ × ℕ)) ++ []))
  rw [List.append_nil, delimit_append (delimit (encodeNat a)), List.append_assoc,
    delimit_append]
  rfl

private def emit (_ : Unit) (b : Bool) := ((), escape (escape [true, b]))

private def closeRow (_ : Unit) := escape (escape [false])

private theorem scan_front (p : List Bool) : scan emit closeRow () p = front p := by
  induction p with
  | nil => rfl
  | cons b p ih => rw [scan, ih]; rfl

private def insertRows (d xs : List Bool) : List Bool :=
  splice (delimit (back d) ++ frameMap emit closeRow () xs)

private theorem insertRows_eq (as : List ℕ) (t : ℕ) :
    insertRows (encodeNat t) (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map (row t)) := by
  have h : (as.flatMap fun a => delimit (encodeNat a)) =
      ((as.map encodeNat).map delimit).flatten := by
    simp only [List.flatMap_def, List.map_map, Function.comp_def]
  rw [insertRows, splice, undelimit_delimit, h, frameMap_frames]
  change expand (back (encodeNat t)) _ = (((as.map (row t)).map bitEncode).map delimit).flatten
  clear h
  simp only [scan_front]
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.flatten_cons, expand_frame]
    rw [← List.append_assoc, row_encoding, ih]

private def convertInput (x : List Bool) : List Bool :=
  if (firstFrame x).isEmpty then bitEncode (packing [] 1)
  else if (afterFrame x).isEmpty then []
  else delimit (encodeNat 2) ++
    (delimit (insertRows (firstFrame x) (afterFrame x)) ++ encodeNat 2)

private theorem poly_convertInput : IsPolyTime convertInput := by
  have hb : IsPolyTime back := (polyAppend polyDelimit
    (polyConst (delimit (bitEncode ((0, 1) : ℕ × ℕ))))).comp polyDelimit
  have hi : IsPolyTime (fun x => insertRows (firstFrame x) (afterFrame x)) :=
    (polyPack (polyFirstFrame.comp hb) (polyAfterFrame.comp (polyFrameMap emit closeRow ()))).comp
      poly_splice
  exact polyIte (polyFirstFrame.comp polyIsEmpty) (polyConst (bitEncode (packing [] 1)))
    (polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst [])
      (polyPack (polyConst (encodeNat 2)) (polyPack hi (polyConst (encodeNat 2)))))

private theorem convertInput_eq (as : List ℕ) (t : ℕ) (hn : as ≠ [] ∨ t = 0) :
    convertInput (encodeSS as t) =
      if t = 0 then bitEncode (packing [] 1) else bitEncode (packing as t) := by
  have hz : (encodeNat t).isEmpty = true ↔ t = 0 := by
    rw [List.isEmpty_iff, ← decodeNat_eq_zero_iff, decode_encodeNat]
  simp only [convertInput, encodeSS, afterFrame_delimit, firstFrame_delimit, hz, insertRows_eq]
  split
  · rfl
  · rename_i h
    have he : (as.flatMap fun a => delimit (encodeNat a)).isEmpty = false := by
      obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (hn.resolve_right h)
      rw [List.flatMap_cons]
      cases encodeNat a <;> rfl
    rw [he, ite_eq_right Bool.false_ne_true]
    simp only [packing, bitEncode, BitstringEncoding.toEncoding, encodingNatBool]

private def reduce := convertInput ∘ Partition.reduceToSubsetSum

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x = vectorBinPackingDec (reduce x) := by
  classical
  unfold reduce Function.comp Partition.partitionDec Partition.reduceToSubsetSum
  cases hd : bitDecode (α := List ℕ) x with
  | none => rfl
  | some as =>
    have hn : as.map (· * 2) ≠ [] ∨ as.sum = 0 := by cases as <;> simp
    rw [convertInput_eq _ _ hn, Bool.eq_iff_iff]
    by_cases hz : as.sum = 0
    · rw [ite_eq_left hz]
      have hp : Partition.PartitionFeasible as := ⟨[], List.nil_sublist _, by simp [hz]⟩
      have hw : WellFormed (packing [] 1) := by simp [WellFormed]
      have hf : VectorBinPackingFeasible (packing [] 1) := by
        refine ⟨fun _ => 0, fun b c => ?_⟩
        simp [Item, packing]
      simp [vectorBinPackingDec, hp, hw, hf]
    · rw [ite_eq_right hz]
      have ht : (as.map (· * 2)).sum = as.sum * 2 := by
        simpa using List.sum_map_mul_right as id 2
      simp only [vectorBinPackingDec, bitDecode_bitEncode, decide_eq_true_eq]
      exact (Partition.feasible_iff_doubled_sublist as).trans
        (packing_iff _ _ (Nat.pos_of_ne_zero hz) ht)

/-- **SAT reduces to VECTOR BIN PACKING.** The reduction is polynomial-time and preserves the
decision on every bit string.

Woeginger (1997) for the vector-packing model; for explicit hardness with a bin-count threshold in
dimension two, see A. Ray, *There is no APTAS for 2-dimensional vector bin packing: Revisited*,
arXiv:2104.13362v2, §2, Lemma 5 and proof of Theorem 6. Garey and Johnson (1979), [SR1], concerns
scalar bin packing. -/
public theorem satDec_polyManyOneRed_vectorBinPacking :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec vectorBinPackingDec := by
  have hp : IsPolyTime reduce :=
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp poly_convertInput
  exact Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
    ⟨reduce, hp, reduce_correct⟩ _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP

end MetaMathlibExt.Complexity.NPComplete.VectorBinPacking
