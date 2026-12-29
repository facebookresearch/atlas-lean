/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Program

/-!
# NP-hardness of leakage-minimizing data splitting

Theorem 1 of Joeres, Blumenthal and Kalinina for the (k, R, C)-DataSAIL problem of
`Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting`: for all fixed $k \ge 2$,
$R \ge 1$ and $C \ge 1$, the threshold decision version `dataSAILDec k R C` is NP-hard
(`dataSAILDec_npHard`).

The proof reduces PARTITION, proved NP-complete in
`CSLibExt.Computability.Complexity.Karp.PartitionComplete`, along the answer-preserving map
`fromPartition` of the model module (`dataSAILDec_fromPartition`); the polynomial-time
computability of that map on bitstrings is derived here. The existing polynomial-time map
`reduceToSubsetSum` turns an encoded list $a$ into the frame of its sum $S$ followed by the
frames of the numbers $2 a_j$. Finite-state scans
(`Cslib.Complexity.PolynomialEncoding.StreamScan`) turn these frames into the encoded elements
of `fromPartition k a` and into one unary digit per element. A multi-stack machine with two
nested counter loops writes the $n \times n$ similarity matrix from the unary count $n$. The
fixed SUBSET-SUM no-instance that `reduceToSubsetSum` produces on an undecodable bitstring is
sent to an instance whose leakage threshold is $-1$, which no split meets.

## References

* R. Joeres, D. B. Blumenthal and O. V. Kalinina, *Data splitting to avoid information leakage
  with DataSAIL*, Nature Communications 16 (2025), 3337,
  <https://doi.org/10.1038/s41467-025-58606-8>, PMCID PMC11978981: section
  "The (k, R, C)-DataSAIL problem", Eqs. (2)–(6) and Theorem 1, and Methods, section
  "Proof of Theorem 1".
* M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), PARTITION [SP12].
-/

namespace WantedExt.Biology.ComputationalBiology.LeakageMinimizingDataSplittingWanted

open Domains.Biology.ComputationalBiology.LeakageMinimizingDataSplitting

section Proof

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
  Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### A machine writing `n` rows of `n` copies of a word -/

/-- Stacks of the matrix machine: the input counter `a`, its loop index `ad`, a copy `b` of the
counter, the scratch stacks `w` and `t`, and the output `o`. -/
private inductive SqK | a | ad | b | w | t | o
  deriving DecidableEq

private instance instFintypeSqK : Fintype SqK where
  elems := {.a, .ad, .b, .w, .t, .o}
  complete x := by cases x <;> simp

/-- Labels of the matrix machine. -/
private inductive SqLab | c1 | c2 | head | body | i1 | i2 | i3 | rest | done
  deriving DecidableEq

private instance instFintypeSqLab : Fintype SqLab where
  elems := {.c1, .c2, .head, .body, .i1, .i2, .i3, .rest, .done}
  complete x := by cases x <;> simp

/-- The matrix machine for a word `Z`: it copies the input counter, then for each unit of the
counter prepends `false` and `n` copies of `Z` to the output. -/
private def sqProg (Z : List Bool) : SqLab → TM2.Stmt (fun _ : SqK => Bool) SqLab Bool
  | .c1 => xfer .a [⟨.b, true⟩, ⟨.w, true⟩] .c1 .c2
  | .c2 => xfer .w [⟨.a, true⟩] .c2 .head
  | .head => forHead .a .ad true .body .rest
  | .body => emitR .o [false] .i1
  | .i1 => xfer .b [⟨.t, true⟩, ⟨.w, true⟩] .i1 .i2
  | .i2 => xfer .w [⟨.b, true⟩] .i2 .i3
  | .i3 => xferE .t .o Z .i3 .head
  | .rest => xfer .ad [⟨.a, true⟩] .rest .done
  | .done => .halt

/-- `n` rows of `n` copies of `Z`, each row closed by `false`, for the length `n` of `x`. -/
private def sq (Z x : List Bool) : List Bool := rep (rep Z x.length ++ [false]) x.length

private theorem sq_run (Z x : List Bool) :
    ∃ v S, Run (sqProg Z) (2 * x.length + 2 +
        (sumFrom (fun _ => 3 * x.length + 4 + 1) 0 x.length + x.length + 2))
      ⟨some .c1, false, update (fun _ => []) .a (x.map fun _ => true)⟩
      ⟨some .done, v, S⟩ ∧ S .o = sq Z x := by
  set n := x.length
  set S₀ : SqK → List Bool := update (fun _ => []) .a (x.map fun _ => true) with hS₀
  have ha : S₀ .a = cnt true n := by simp [S₀, n, cnt]
  have r₁ := copy_run (M := sqProg Z) (a := SqK.a) (c := SqK.b) (t := SqK.w) (ua := true)
    (uc := true) (ut := true) (l₁ := SqLab.c1) (l₂ := SqLab.c2) (next := SqLab.head) rfl rfl
    (by decide) (by decide) (by decide) n 0 false S₀ ha (by simp [S₀]) (by simp [S₀])
  set S₁ := update S₀ SqK.b (cnt true (n + 0)) with hS₁
  let P : ℕ → (SqK → List Bool) → Prop := fun i S =>
    S .b = cnt true n ∧ S .w = [] ∧ S .t = [] ∧ S .o = rep (rep Z n ++ [false]) i
  have h0 : P 0 S₁ := ⟨by simp [S₁], by simp [S₁, S₀], by simp [S₁, S₀], by simp [S₁, S₀]⟩
  obtain ⟨S', hrun, -, -, hP⟩ := forLoop_run (M := sqProg Z) (c := SqK.a) (cd := SqK.ad)
    (uc := true) (ucd := true) (head := SqLab.head) (body := SqLab.body) (rest := SqLab.rest)
    (next := SqLab.done) rfl rfl (by decide) n P
    (fun i S S' h hP => by
      obtain ⟨h1, h2, h3, h4⟩ := hP
      exact ⟨by rw [h .b (by decide) (by decide), h1], by rw [h .w (by decide) (by decide), h2],
        by rw [h .t (by decide) (by decide), h3], by rw [h .o (by decide) (by decide), h4]⟩)
    (fun _ => 3 * n + 4)
    (fun i _ S _ _ hP => by
      obtain ⟨hb, hw, ht, ho⟩ := hP
      have e₁ := emitR_run (M := sqProg Z) (self := SqLab.body) (next := SqLab.i1) (k := SqK.o)
        (ys := [false]) rfl (Flag.tag true) S
      set T₁ := update S SqK.o ([false] ++ S SqK.o) with hT₁
      have e₂ := copy_run (M := sqProg Z) (a := SqK.b) (c := SqK.t) (t := SqK.w) (ua := true)
        (uc := true) (ut := true) (l₁ := SqLab.i1) (l₂ := SqLab.i2) (next := SqLab.i3) rfl rfl
        (by decide) (by decide) (by decide) n 0 (Flag.tag true) T₁ (by simp [T₁, hb])
        (by simp [T₁, ht]) (by simp [T₁, hw])
      set T₂ := update T₁ SqK.t (cnt true (n + 0)) with hT₂
      have e₃ := xferE_run (M := sqProg Z) (self := SqLab.i3) (next := SqLab.head) (k := SqK.t)
        (o := SqK.o) (ys := Z) rfl (by decide) true n (Flag.tag false) T₂ (by simp [T₂])
      refine ⟨_, _, ((e₁.trans e₂).trans e₃).of_eq (by omega), by simp [T₂, T₁],
        by simp [T₂, T₁], by simp [T₂, T₁, hb], by simp [T₂, T₁, hw], by simp, ?_⟩
      simp [T₂, T₁, ho, rep_succ])
    false S₁ (by simp [S₁, ha]) (by simp [S₁, S₀]) h0
  exact ⟨_, S', r₁.trans hrun, hP.2.2.2⟩

/-- The matrix machine as a component of the reduction host. -/
private noncomputable def sqComp (Z : List Bool) : Host.Comp where
  K := SqK
  Γ := fun _ => Bool
  L := SqLab
  prog := sqProg Z
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

/-- Writing `n` rows of `n` copies of a fixed word takes polynomial time in `n`. -/
private theorem isPolyTime_sq (Z : List Bool) : ComplexityTheory.IsPolyTime (sq Z) :=
  Host.isPolyTime_reduction (c := sqComp Z) (cX := SqK.a) (cO := SqK.o) (gX := fun _ => true)
    (start := SqLab.c1) (done := SqLab.done) (Equiv.refl Bool) (sq Z)
    (Polynomial.C 4 * (Polynomial.X + 1) ^ 2) rfl (fun x => by
      obtain ⟨v, S, h, ho⟩ := sq_run Z x
      refine ⟨v, S, h.le ?_, by rw [ho]; exact (List.map_id _).symm⟩
      simp only [sumFrom_const, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      nlinarith)

/-! ### Finite-state scans over frames -/

/-- One step of a frame scan. The state records whether the scan is in the first frame, whether a
payload bit is due, and whether the current frame has a payload bit. A frame with a payload is
written as `opn`, then `mrk ++ bit b` for each payload bit `b`, then `cls`; an empty frame is
dropped. Only the first frame is written when `selF`, and only the later frames when `selR`. -/
private def fstep (selF selR : Bool) (opn mrk cls : List Bool) (bit : Bool → List Bool)
    (q : Bool × Bool × Bool) (b : Bool) : (Bool × Bool × Bool) × List Bool :=
  if q.2.1 then ((q.1, false, true), if (if q.1 then selF else selR) then bit b else [])
  else if b then ((q.1, true, true),
    if (if q.1 then selF else selR) then (if q.2.2 then [] else opn) ++ mrk else [])
  else ((false, false, false), if (if q.1 then selF else selR) && q.2.2 then cls else [])

/-- The frame scan of `fstep`. -/
private def fscan (selF selR : Bool) (opn mrk cls : List Bool) (bit : Bool → List Bool) :
    List Bool → List Bool :=
  scan (fstep selF selR opn mrk cls bit) (fun _ => []) (true, false, false)

/-- What a frame scan writes for a frame with payload `q`. -/
private def fout (opn mrk cls : List Bool) (bit : Bool → List Bool) (q : List Bool) :
    List Bool :=
  if q = [] then [] else opn ++ q.flatMap (fun b => mrk ++ bit b) ++ cls

private theorem scan_frame (selF selR : Bool) (opn mrk cls : List Bool) (bit : Bool → List Bool)
    (f : Bool) (q r : List Bool) : ∀ s : Bool,
    scan (fstep selF selR opn mrk cls bit) (fun _ => []) (f, false, s) (delimit q ++ r) =
      (if (if f then selF else selR) then
        (if s then q.flatMap (fun b => mrk ++ bit b) ++ cls else fout opn mrk cls bit q)
        else []) ++
      scan (fstep selF selR opn mrk cls bit) (fun _ => []) (false, false, false) r := by
  induction q with
  | nil =>
    intro s
    cases f <;> cases selF <;> cases selR <;> cases s <;> simp [delimit, scan, fstep, fout]
  | cons b q ih =>
    intro s
    have h := ih true
    simp only [delimit, List.cons_append, scan, fstep]
    cases f <;> cases selF <;> cases selR <;> cases s <;>
      simp_all [fout, List.flatMap_cons, List.append_assoc]

private theorem scan_frames (selF selR : Bool) (opn mrk cls : List Bool)
    (bit : Bool → List Bool) (qs : List (List Bool)) :
    scan (fstep selF selR opn mrk cls bit) (fun _ => []) (false, false, false)
        (qs.map delimit).flatten =
      if selR then (qs.map (fout opn mrk cls bit)).flatten else [] := by
  induction qs with
  | nil => cases selR <;> rfl
  | cons q qs ih =>
    rw [List.map_cons, List.flatten_cons, scan_frame _ _ _ _ _ _ false q _ false, ih]
    cases selR <;> simp

private theorem fscan_eq (selF selR : Bool) (opn mrk cls : List Bool) (bit : Bool → List Bool)
    (p : List Bool) (qs : List (List Bool)) :
    fscan selF selR opn mrk cls bit (delimit p ++ (qs.map delimit).flatten) =
      (if selF then fout opn mrk cls bit p else []) ++
        (if selR then (qs.map (fout opn mrk cls bit)).flatten else []) := by
  rw [fscan, scan_frame _ _ _ _ _ _ true p _ false, scan_frames]
  rfl

private theorem isPolyTime_fscan (selF selR : Bool) (opn mrk cls : List Bool)
    (bit : Bool → List Bool) : ComplexityTheory.IsPolyTime (fscan selF selR opn mrk cls bit) :=
  polyScan _ _ _

/-! ### Detecting the fixed no-instance -/

/-- One step of the scan that recognizes the bitstring `[true, true, false]`. -/
private def tstep (q : Fin 5) (b : Bool) : Fin 5 × List Bool :=
  (if q = 0 ∧ b = true then 1 else if q = 1 ∧ b = true then 2
    else if q = 2 ∧ b = false then 3 else 4, [])

/-- Write `yes` on the bitstring `[true, true, false]` and `no` on every other bitstring. -/
private def tscan (yes no : List Bool) : List Bool → List Bool :=
  scan tstep (fun q => if q = 3 then yes else no) 0

private theorem tscan_eq (yes no y : List Bool) :
    tscan yes no y = if y = [true, true, false] then yes else no := by
  have h4 : ∀ r, scan tstep (fun q => if q = 3 then yes else no) 4 r = no := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan, tstep] using ih
  rcases y with _ | ⟨b₁, y⟩
  · simp [tscan, scan]
  rcases y with _ | ⟨b₂, y⟩
  · cases b₁ <;> simp [tscan, scan, tstep]
  rcases y with _ | ⟨b₃, y⟩
  · cases b₁ <;> cases b₂ <;> simp [tscan, scan, tstep]
  cases b₁ <;> cases b₂ <;> cases b₃ <;> rcases y with _ | ⟨b₄, y⟩ <;>
    simp [tscan, scan, tstep, h4]

/-! ### Polynomial-time closure -/

private theorem isPolyTime_rep {f : List Bool → List Bool} (hf : ComplexityTheory.IsPolyTime f)
    (m : ℕ) : ComplexityTheory.IsPolyTime (fun y => rep (f y) m) := by
  induction m with
  | zero => simpa using isPolyTime_const (α := List Bool) ([] : List Bool)
  | succ m ih => simpa only [rep_succ] using polyAppend hf ih

/-! ### The map on bitstrings -/

/-- The encoded rational number $0 = 0/1$. -/
private def qz : EncodedRat := (false, 0, 1)

/-- The encoding of one matrix entry inside an encoded row frame. -/
private def zrow : List Bool := (delimit (bitEncode qz)).flatMap (fun b => [true, b])

/-- The element frames of the numbers after the first frame. -/
private def eRest : List Bool → List Bool :=
  fscan false true [true, false] [true, true, true] [true, false, false] (fun b => [b])

/-- The element frame of the number in the first frame. -/
private def eFirst : List Bool → List Bool :=
  fscan true false [true, false] [true, true, true] [true, false, false] (fun b => [b])

/-- One unary digit per nonzero number after the first frame. -/
private def uRest : List Bool → List Bool := fscan false true [true] [] [] (fun _ => [])

/-- One unary digit if the number in the first frame is nonzero. -/
private def uFirst : List Bool → List Bool := fscan true false [true] [] [] (fun _ => [])

/-- The map on bitstrings that follows `reduceToSubsetSum`. -/
private def assemble (k : ℕ) (y : List Bool) : List Bool :=
  delimit (eRest y ++ rep (eFirst y) (k - 2)) ++
    (delimit (sq zrow (uRest y ++ rep (uFirst y) (k - 2))) ++
      (delimit (bitEncode (List.replicate k ((false, 1, k) : EncodedRat))) ++
        delimit (bitEncode qz) ++ delimit (bitEncode qz) ++
        tscan (bitEncode ((true, 1, 1) : EncodedRat)) (bitEncode qz) y))

private theorem isPolyTime_assemble (k : ℕ) : ComplexityTheory.IsPolyTime (assemble k) := by
  have hE : ComplexityTheory.IsPolyTime (fun y => eRest y ++ rep (eFirst y) (k - 2)) :=
    polyAppend (isPolyTime_fscan _ _ _ _ _ _) (isPolyTime_rep (isPolyTime_fscan _ _ _ _ _ _) _)
  have hU : ComplexityTheory.IsPolyTime (fun y => uRest y ++ rep (uFirst y) (k - 2)) :=
    polyAppend (isPolyTime_fscan _ _ _ _ _ _) (isPolyTime_rep (isPolyTime_fscan _ _ _ _ _ _) _)
  have h₁ : ComplexityTheory.IsPolyTime (fun y => delimit (eRest y ++ rep (eFirst y) (k - 2))) :=
    hE.comp polyDelimit
  have h₂ : ComplexityTheory.IsPolyTime
      (fun y => delimit (sq zrow (uRest y ++ rep (uFirst y) (k - 2)))) :=
    (hU.comp (isPolyTime_sq zrow)).comp polyDelimit
  have h₃ := polyAppend (isPolyTime_const (α := List Bool)
      (delimit (bitEncode (List.replicate k ((false, 1, k) : EncodedRat))) ++
        delimit (bitEncode qz) ++ delimit (bitEncode qz)))
    (polyScan tstep (fun q => if q = 3 then bitEncode ((true, 1, 1) : EncodedRat)
      else bitEncode qz) 0)
  exact polyAppend h₁ (polyAppend h₂ h₃)

/-! ### Correctness -/

private theorem delimit_eq (w : List Bool) :
    delimit w = w.flatMap (fun b => [true, b]) ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [delimit, ih]

private theorem encodeNat_eq_nil_iff (n : ℕ) : Computability.encodeNat n = [] ↔ n = 0 := by
  rw [← List.length_eq_zero_iff, BinaryNatEncoding.length_encodeNat, Nat.size_eq_zero]

private theorem rep_nil (n : ℕ) : rep ([] : List Bool) n = [] := by
  simp [rep]

/-- The element frame written by `eRest` and `eFirst` for the frame of a number `c`. -/
private theorem fout_e (c : ℕ) :
    fout [true, false] [true, true, true] [true, false, false] (fun b => [b])
        (Computability.encodeNat c) =
      if c = 0 then [] else delimit (bitEncode ((0, c, []) : ℕ × ℕ × List ℕ)) := by
  rw [fout]
  by_cases hc : c = 0
  · simp [hc, Computability.encodeNat, Computability.encodeNum]
  · have hq := (encodeNat_eq_nil_iff c).not.mpr hc
    simp only [hq, hc, ite_false]
    change _ = delimit (delimit (Computability.encodeNat 0) ++
      (delimit (Computability.encodeNat c) ++ []))
    have h0 : Computability.encodeNat 0 = [] := rfl
    rw [h0, List.append_nil, delimit_eq (delimit [] ++ _),
      delimit_eq (Computability.encodeNat c)]
    simp [delimit, List.flatMap_append, List.flatMap_assoc]

private theorem fout_u (c : ℕ) :
    fout [true] [] [] (fun _ => []) (Computability.encodeNat c) = if c = 0 then [] else [true] := by
  by_cases hc : c = 0
  · simp [fout, hc, Computability.encodeNat, Computability.encodeNum]
  · simp [fout, hc, (encodeNat_eq_nil_iff c).not.mpr hc]

private theorem flatten_map_ite_zero {β : Type} (g : ℕ → List β) (a : List ℕ) :
    (a.map fun x => if x = 0 then [] else g x).flatten = ((a.filter (· ≠ 0)).map g).flatten := by
  induction a with
  | nil => rfl
  | cons x a ih => by_cases hx : x = 0 <;> simp [hx, ih]

private theorem flatMap_flatten_replicate (f : Bool → List Bool) (w : List Bool) (n : ℕ) :
    (List.replicate n w).flatten.flatMap f = (List.replicate n (w.flatMap f)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.flatMap_append, ih]

/-- The encoding of an `n × n` matrix of zeros. -/
private theorem bitEncode_zeroMatrix (n : ℕ) :
    bitEncode (List.replicate n (List.replicate n qz)) = rep (rep zrow n ++ [false]) n := by
  have hrow : bitEncode (List.replicate n qz) = rep (delimit (bitEncode qz)) n := by
    change ((((List.replicate n qz).map bitEncode).map delimit).flatten) = _
    simp [rep, List.map_replicate]
  change ((((List.replicate n (List.replicate n qz)).map bitEncode).map delimit).flatten) = _
  rw [List.map_replicate, List.map_replicate, hrow, rep, delimit_eq, rep, rep]
  congr 2
  rw [zrow, flatMap_flatten_replicate]

private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    Cslib.Complexity.Karp.encodeSS as t = delimit (Computability.encodeNat t) ++
      ((as.map Computability.encodeNat).map delimit).flatten := by
  simp [Cslib.Complexity.Karp.encodeSS, List.flatMap, List.map_map, Function.comp_def]

private theorem map_mul_two_filter (a : List ℕ) :
    (a.map (· * 2)).filter (· ≠ 0) = (a.filter (· ≠ 0)).map (2 * ·) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
    by_cases hx : x = 0 <;> simp [hx, Nat.mul_comm]

/-- The element frame of a number. -/
private abbrev elemFrame (c : ℕ) : List Bool := delimit (bitEncode ((0, c, []) : ℕ × ℕ × List ℕ))

private theorem bitEncode_elems (l : List ℕ) :
    bitEncode (l.map fun c => ((0, c, []) : ℕ × ℕ × List ℕ)) = (l.map elemFrame).flatten := by
  change ((((l.map fun c => ((0, c, []) : ℕ × ℕ × List ℕ)).map bitEncode).map delimit).flatten) = _
  simp [List.map_map, Function.comp_def]

private theorem flatten_map_const_true {β : Type} (l : List β) :
    (l.map fun _ => [true]).flatten = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.replicate_succ]

private theorem rep_true (n : ℕ) : rep [true] n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, List.replicate_succ]; rfl

private theorem sum_eq_zero_filter {a : List ℕ} (h : a.sum = 0) : a.filter (· ≠ 0) = [] := by
  rw [List.filter_eq_nil_iff]
  intro x hx
  simpa using List.sum_eq_zero_iff.mp h x hx

private theorem fscan_rest (opn mrk cls : List Bool) (bit : Bool → List Bool) (p : List Bool)
    (cs : List ℕ) :
    fscan false true opn mrk cls bit
        (delimit p ++ ((cs.map Computability.encodeNat).map delimit).flatten) =
      (cs.map fun c => fout opn mrk cls bit (Computability.encodeNat c)).flatten := by
  rw [fscan_eq]
  simp [List.map_map, Function.comp_def]

private theorem fscan_first (opn mrk cls : List Bool) (bit : Bool → List Bool) (p : List Bool)
    (qs : List (List Bool)) :
    fscan true false opn mrk cls bit (delimit p ++ (qs.map delimit).flatten) =
      fout opn mrk cls bit p := by
  rw [fscan_eq]
  simp

/-- On the SUBSET-SUM encoding produced from a PARTITION instance `a`, the map writes the
encoding of `fromPartition k a`. -/
private theorem assemble_encodeSS (k : ℕ) (a : List ℕ) :
    assemble k (Cslib.Complexity.Karp.encodeSS (a.map (· * 2)) a.sum) =
      bitEncode (fromPartition k a) := by
  set y := Cslib.Complexity.Karp.encodeSS (a.map (· * 2)) a.sum with hy
  have hy' : y = delimit (Computability.encodeNat a.sum) ++
      ((((a.map (· * 2)).map Computability.encodeNat)).map delimit).flatten := encodeSS_eq _ _
  have hE₁ : eRest y = (((a.filter (· ≠ 0)).map (2 * ·)).map elemFrame).flatten := by
    rw [hy', eRest, fscan_rest, ← map_mul_two_filter, ← flatten_map_ite_zero]
    congr 1
    apply List.map_congr_left
    intro c _
    exact fout_e c
  have hE₂ : eFirst y = if a.sum = 0 then [] else elemFrame a.sum := by
    rw [hy', eFirst, fscan_first]
    exact fout_e _
  have hU₁ : uRest y = List.replicate (a.filter (· ≠ 0)).length true := by
    rw [hy', uRest, fscan_rest]
    have : ((a.map (· * 2)).map fun c => fout [true] [] [] (fun _ => [])
        (Computability.encodeNat c)) =
        (a.map (· * 2)).map (fun c => if c = 0 then [] else [true]) := by
      apply List.map_congr_left
      intro c _
      exact fout_u c
    rw [this, flatten_map_ite_zero, flatten_map_const_true, map_mul_two_filter, List.length_map]
  have hU₂ : uFirst y = if a.sum = 0 then [] else [true] := by
    rw [hy', uFirst, fscan_first]
    exact fout_u _
  have hT : tscan (bitEncode ((true, 1, 1) : EncodedRat)) (bitEncode qz) y = bitEncode qz := by
    rw [tscan_eq, ite_eq_right_iff]
    intro h
    exfalso
    by_cases hS : a.sum = 0
    · rw [hy', hS] at h
      simp [Computability.encodeNat, Computability.encodeNum, delimit] at h
    · have h₂ : [true, true, false] = delimit [true] ++ ([] : List Bool) := rfl
      rw [hy', h₂] at h
      have h' := congrArg undelimit h
      rw [undelimit_delimit, undelimit_delimit] at h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      have hnil := h'.2
      rw [List.flatten_eq_nil_iff] at hnil
      have ha : a = [] := by
        rcases a with _ | ⟨x, a⟩
        · rfl
        · have := hnil (delimit (Computability.encodeNat (x * 2))) (by simp)
          cases h₀ : Computability.encodeNat (x * 2) <;> simp [h₀, delimit] at this
      exact hS (by simp [ha])
  -- the cardinalities of the gadget
  have hcards : partitionGadgetCards k a =
      if a.sum = 0 then [] else (a.filter (· ≠ 0)).map (2 * ·) ++ List.replicate (k - 2) a.sum :=
    rfl
  have hE : eRest y ++ rep (eFirst y) (k - 2) =
      ((partitionGadgetCards k a).map elemFrame).flatten := by
    rw [hE₁, hE₂, hcards]
    by_cases hS : a.sum = 0
    · rw [sum_eq_zero_filter hS]
      simp [hS, rep_nil]
    · simp [hS, rep, List.map_replicate]
  have hU : uRest y ++ rep (uFirst y) (k - 2) =
      List.replicate (partitionGadgetCards k a).length true := by
    rw [hU₁, hU₂, hcards]
    by_cases hS : a.sum = 0
    · rw [sum_eq_zero_filter hS]
      simp [hS, rep_nil]
    · simp [hS, rep_true]
  rw [assemble, hE, hU, hT, sq, List.length_replicate, ← bitEncode_zeroMatrix, ← bitEncode_elems]
  simp only [List.append_assoc]
  rfl

/-- The instance written for the fixed SUBSET-SUM no-instance. -/
private def noInstance (k : ℕ) : DataSAILInstance :=
  (List.replicate (k - 2) (0, 1, []), List.replicate (k - 2) (List.replicate (k - 2) qz),
    List.replicate k (false, 1, k), qz, qz, (true, 1, 1))

private theorem assemble_noSS (k : ℕ) :
    assemble k [true, true, false] = bitEncode (noInstance k) := by
  have hy : [true, true, false] = delimit (Computability.encodeNat 1) ++
      (([] : List (List Bool)).map delimit).flatten := rfl
  have hE₁ : eRest [true, true, false] = [] := by rw [hy, eRest, fscan_eq]; rfl
  have hE₂ : eFirst [true, true, false] = elemFrame 1 := by
    rw [hy, eFirst, fscan_eq]
    simpa using fout_e 1
  have hU₁ : uRest [true, true, false] = [] := by rw [hy, uRest, fscan_eq]; rfl
  have hU₂ : uFirst [true, true, false] = [true] := by
    rw [hy, uFirst, fscan_eq]
    simpa using fout_u 1
  have hT : tscan (bitEncode ((true, 1, 1) : EncodedRat)) (bitEncode qz) [true, true, false] =
      bitEncode ((true, 1, 1) : EncodedRat) := by
    rw [tscan_eq, ite_eq_left_iff]
    intro h
    exact absurd rfl h
  have hl : ((List.replicate (k - 2) 1).map elemFrame).flatten = rep (elemFrame 1) (k - 2) := by
    simp [rep, List.map_replicate]
  rw [assemble, hE₁, hE₂, hU₁, hU₂, hT, List.nil_append, List.nil_append, rep_true, sq,
    List.length_replicate, ← bitEncode_zeroMatrix, ← hl, ← bitEncode_elems, List.map_replicate]
  simp only [List.append_assoc]
  rfl

private theorem getD_getD_zeroMatrix (m x y : ℕ) :
    ((List.replicate m (List.replicate m qz)).getD x []).getD y (false, 0, 1) = qz := by
  by_cases hx : x < m
  · rw [List.getD_replicate (h := hx)]
    by_cases hy : y < m
    · exact List.getD_replicate qz hy
    · rw [List.getD_eq_default]
      · rfl
      · simpa using hy
  · rw [List.getD_eq_default (List.replicate m (List.replicate m qz)) [] (n := x)
      (by simpa using hx)]
    rfl

/-- The instance written for the fixed SUBSET-SUM no-instance is rejected: its leakage
threshold is $-1$, while every split has leakage $0$. -/
private theorem dataSAILDec_noInstance (k R C : ℕ) :
    dataSAILDec k R C (bitEncode (noInstance k)) = false := by
  rw [Bool.eq_false_iff, ne_eq, dataSAILDec_bitEncode]
  rintro ⟨-, π, -, hπ⟩
  have h0 : (noInstance k).toDataset.leakage π = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have hs : (noInstance k).toDataset.sim p.1 p.2 = 0 := by
      change EncodedRat.val (((List.replicate (k - 2) (List.replicate (k - 2) qz)).getD p.1
        []).getD p.2 (false, 0, 1)) = 0
      rw [getD_getD_zeroMatrix]
      simp [EncodedRat.val, qz]
    split_ifs <;> simp [hs]
  have hB : EncodedRat.val (noInstance k).2.2.2.2.2 = -1 := by
    simp [noInstance, EncodedRat.val]
  rw [h0, hB] at hπ
  norm_num at hπ

/-- The map from PARTITION on bitstrings. -/
private def reduce (k : ℕ) : List Bool → List Bool :=
  assemble k ∘ MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum

private theorem reduce_correct {k R : ℕ} (C : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (x : List Bool) :
    MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec x =
      dataSAILDec k R C (reduce k x) := by
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    have hy : MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum x =
        [true, true, false] := by
      simp [MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum, hd,
        Cslib.Complexity.Karp.noSS, Cslib.Complexity.Karp.encodeSS]
      rfl
    rw [reduce, Function.comp_apply, hy, assemble_noSS, dataSAILDec_noInstance,
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec]
    simp [hd]
  | some a =>
    have hy : MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum x =
        Cslib.Complexity.Karp.encodeSS (a.map (· * 2)) a.sum := by
      simp [MetaMathlibExt.Complexity.NPComplete.Partition.reduceToSubsetSum, hd]
    rw [reduce, Function.comp_apply, hy, assemble_encodeSS, dataSAILDec_fromPartition C hk hR a,
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec,
      MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec]
    simp [hd]

private theorem isPolyTime_reduce (k : ℕ) : ComplexityTheory.IsPolyTime (reduce k) :=
  MetaMathlibExt.Complexity.NPComplete.Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp
    (isPolyTime_assemble k)

end Proof

/-- **NP-hardness of leakage-minimizing data splitting** (Joeres, Blumenthal and Kalinina,
Theorem 1). Let $k \ge 2$, $R \ge 1$ and $C \ge 1$ be natural numbers. The (k, R, C)-DataSAIL
problem takes finitely many data elements $x$ with entity types $t(x) \in \{0, \dots, R - 1\}$,
cardinalities $\kappa(x) \ge 1$ and sets of classes $\sigma(x) \subseteq \{0, \dots, C - 1\}$, a
similarity $\mathrm{sim}$, split fractions $s_0, \dots, s_{k-1} \in (0, 1)$ with
$\sum_i s_i = 1$ and tolerances $\epsilon \in [0, 1)$ and $\delta \in [0, 1]$, and asks to
minimize the leakage

$$L(\pi) = \sum_{x < x'} [\pi(x) \ne \pi(x')]\, \mathrm{sim}(x, x')\, \kappa(x)\, \kappa(x')$$

over the splits $\pi$ of the elements into $k$ folds $\mathcal{D}_i^\pi = \pi^{-1}(i)$ that
satisfy, for every fold $i$, entity type $r$ and class $c$, the size constraints

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r} \kappa(x) \ge (1 - \epsilon)\, s_i\, n_r$$

and the stratification constraints

$$\sum_{x \in \mathcal{D}_i^\pi,\ t(x) = r,\ c \in \sigma(x)} \kappa(x) \ge
(1 - \delta)\, s_i\, n_r^c,$$

where $n_r$ and $n_r^c$ are the total cardinalities of the elements of type $r$ and of the
elements of type $r$ in class $c$. Then the threshold decision version of this problem over the
canonical bitstring encoding of instances with rational data (`dataSAILDec k R C`: is there such
a split with $L(\pi) \le B$ for a given rational $B$?) is NP-hard (`Cslib.Complexity.NPHard`):
every decision problem in NP has a polynomial-time many-one reduction to it. The hypothesis
$C \ge 1$ is not used: the instances of the reduction have no classes, so the conclusion holds
for every $C$.

Source: R. Joeres, D. B. Blumenthal and O. V. Kalinina, "Data splitting to avoid information
leakage with DataSAIL", Nature Communications 16 (2025), 3337, section
"The (k, R, C)-DataSAIL problem", Eqs. (2)–(6) and Theorem 1; the proof is in Methods, section
"Proof of Theorem 1". -/
public theorem dataSAILDec_npHard (k R C : ℕ) (hk : 2 ≤ k) (hR : 1 ≤ R) (_hC : 1 ≤ C) :
    Cslib.Complexity.NPHard (dataSAILDec k R C) :=
  Cslib.Complexity.NPHard.of_polyManyOneRed
    (fun A hA => MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete.2 A hA)
    ⟨reduce k, isPolyTime_reduce k, reduce_correct C hk hR⟩

end WantedExt.Biology.ComputationalBiology.LeakageMinimizingDataSplittingWanted
