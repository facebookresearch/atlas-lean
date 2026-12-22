/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesFixedKHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.Host

/-!
# SAT reduces to PARTITION INTO CLIQUES

This module proves `satDec_polyManyOneRed_partitionIntoCliques`: SAT (`Cslib.CookLevin.satDec`)
has a polynomial-time many-one reduction to `partitionIntoCliquesDec`.

The proof composes the fixed-bound `K = 3` reduction
`PartitionIntoCliquesFixedK.satDec_polyManyOneRed_partitionIntoCliquesFixedK 3 le_rfl` with a
linear-time many-one reduction from `partitionIntoCliquesFixedKDec 3` to `partitionIntoCliquesDec`.
Under `MetaMathlibExt.BitstringEncoding`, an instance `(n, es, K)` is encoded as two
self-delimiting blocks (for `n` and `es`) followed by the raw binary encoding of `K`, and
`Computability.decodeNat l = 3` holds if and only if `l = [true, true]`. A four-stack `TM2`
filter scans past the two leading self-delimiting blocks, verifies that the remaining suffix is
`[true, true]`, and emits the original input unchanged if so and the undecodable empty bitstring
otherwise.

The filter reuses `Cslib.Complexity.FramedCNF.Block.read`,
`Cslib.Complexity.PolynomialEncoding.splitB`, and `Cslib.Complexity.Host.isPolyTime_reduction`.

Sources:
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT15] PARTITION INTO CLIQUES
  (not read; unverified).
- R. M. Karp, "Reducibility among combinatorial problems", in R. E. Miller and J. W. Thatcher
  (eds.), *Complexity of Computer Computations*, Plenum Press (1972), 85-103,
  doi:10.1007/978-1-4684-2001-2_9 (as CLIQUE COVER) (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.PolynomialEncoding

/-! ### Exact recognition of bound `K = 3` in canonical bitstring encoding -/

private theorem decodeNat_eq_three_iff (l : List Bool) :
    Computability.decodeNat l = 3 ↔ l = [true, true] := by
  constructor
  · intro h
    cases l with
    | nil => simp [Computability.decodeNat, Computability.decodeNum] at h
    | cons b₁ l₁ =>
      cases b₁ with
      | false =>
        have h' : (Computability.decodePosNum l₁ : ℕ) +
            (Computability.decodePosNum l₁ : ℕ) = 3 := by
          simpa [Computability.decodeNat, Computability.decodeNum,
            Computability.decodePosNum] using h
        omega
      | true =>
        cases l₁ with
        | nil =>
          simp [Computability.decodeNat, Computability.decodeNum, Computability.decodePosNum] at h
        | cons b₂ l₂ =>
          cases b₂ with
          | false =>
            have h' : ((Computability.decodePosNum l₂ : ℕ) +
                (Computability.decodePosNum l₂ : ℕ)) +
                ((Computability.decodePosNum l₂ : ℕ) +
                (Computability.decodePosNum l₂ : ℕ)) + 1 = 3 := by
              simpa [Computability.decodeNat, Computability.decodeNum,
                Computability.decodePosNum] using h
            omega
          | true =>
            cases l₂ with
            | nil => rfl
            | cons b₃ l₃ =>
              have hpos : 0 < (Computability.decodePosNum (b₃ :: l₃) : ℕ) :=
                PosNum.cast_pos _
              have h' : ((Computability.decodePosNum (b₃ :: l₃) : ℕ) +
                  (Computability.decodePosNum (b₃ :: l₃) : ℕ) + 1) +
                  ((Computability.decodePosNum (b₃ :: l₃) : ℕ) +
                  (Computability.decodePosNum (b₃ :: l₃) : ℕ) + 1) + 1 = 3 := by
                simpa [Computability.decodeNat, Computability.decodeNum,
                  Computability.decodePosNum] using h
              omega
  · rintro rfl
    rfl

private theorem bitDecode_instance_eq (x : List Bool) :
    bitDecode (α := PartitionIntoCliquesInstance) x =
      match undelimit x with
      | none => none
      | some (b₁, r₁) =>
        match undelimit r₁ with
        | none => none
        | some (b₂, r₂) =>
          match bitDecode (α := List (ℕ × ℕ)) b₂ with
          | some es => some (Computability.decodeNat b₁, es, Computability.decodeNat r₂)
          | none => none := by
  have hnat : ∀ l : List Bool, bitDecode (α := ℕ) l = some (Computability.decodeNat l) :=
    fun _ => rfl
  have hpair : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (s : List Bool),
      bitDecode (α := α × β) s =
        match undelimit s with
        | none => none
        | some (p, r) =>
          match bitDecode (α := α) p, bitDecode (α := β) r with
          | some a, some b => some (a, b)
          | _, _ => none := fun _ => rfl
  rw [hpair]
  cases undelimit x with
  | none => rfl
  | some pr₁ =>
    rcases pr₁ with ⟨b₁, r₁⟩
    dsimp only
    rw [hnat, hpair]
    cases undelimit r₁ with
    | none => rfl
    | some pr₂ =>
      rcases pr₂ with ⟨b₂, r₂⟩
      dsimp only
      rw [hnat]
      cases bitDecode (α := List (ℕ × ℕ)) b₂ <;> rfl

private def keepIfThree (x r₂ : List Bool) : List Bool :=
  match r₂ with
  | [true, true] => x
  | _ => []

/-- Keep `x` unchanged when it begins with two self-delimiting blocks followed by `[true, true]`
(the unique raw bitstring decoding to `3`), and reject by outputting `[]` otherwise. -/
private def filterBound3 (x : List Bool) : List Bool :=
  match undelimit x with
  | some (_, r₁) =>
    match undelimit r₁ with
    | some (_, r₂) => keepIfThree x r₂
    | none => []
  | none => []

private theorem fixedK3Dec_eq_dec_filterBound3 (x : List Bool) :
    PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec 3 x =
      partitionIntoCliquesDec (filterBound3 x) := by
  have hnil : partitionIntoCliquesDec [] = false := by
    have h : bitDecode (α := PartitionIntoCliquesInstance) [] = none := rfl
    simp [partitionIntoCliquesDec, h]
  unfold filterBound3
  cases h₁ : undelimit x with
  | none =>
    simp [PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec, bitDecode_instance_eq, h₁, hnil]
  | some pr₁ =>
    obtain ⟨b₁, r₁⟩ := pr₁
    dsimp only
    cases h₂ : undelimit r₁ with
    | none =>
      simp [PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec, bitDecode_instance_eq, h₁, h₂,
        hnil]
    | some pr₂ =>
      obtain ⟨b₂, r₂⟩ := pr₂
      dsimp only
      by_cases hr₂ : r₂ = [true, true]
      · subst hr₂
        have hk : Computability.decodeNat [true, true] = 3 := rfl
        simp only [keepIfThree, PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec,
          partitionIntoCliquesDec, bitDecode_instance_eq, h₁, h₂, hk]
        cases bitDecode (α := List (ℕ × ℕ)) b₂ with
        | none => rfl
        | some es =>
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          simp [PartitionIntoCliquesFixedK.WellFormed]
      · have hne : Computability.decodeNat r₂ ≠ 3 :=
          mt (decodeNat_eq_three_iff r₂).mp hr₂
        have hkeep : keepIfThree x r₂ = [] := by
          cases r₂ with
          | nil => rfl
          | cons c₁ t₁ =>
            cases c₁ with
            | false => rfl
            | true =>
              cases t₁ with
              | nil => rfl
              | cons c₂ t₂ =>
                cases c₂ with
                | false => rfl
                | true =>
                  cases t₂ with
                  | nil => exact absurd rfl hr₂
                  | cons c₃ t₃ => rfl
        rw [hkeep, hnil]
        simp only [PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec,
          bitDecode_instance_eq, h₁, h₂]
        cases bitDecode (α := List (ℕ × ℕ)) b₂ with
        | none => rfl
        | some es =>
          simp [PartitionIntoCliquesFixedK.WellFormed, hne]

/-! ### Linear-time `TM2` filter for `filterBound3` -/

private inductive FilterK | inp | copy | buf | out
  deriving DecidableEq

private instance instFintypeFilterK : Fintype FilterK where
  elems := ⟨↑[FilterK.inp, .copy, .buf, .out], by decide⟩
  complete k := by cases k <;> decide

private inductive FilterLab
  | split | restore | blk1 | blk2 | chk1 | chk2 | chk3 | emit | done
  deriving DecidableEq

private instance instFintypeFilterLab : Fintype FilterLab where
  elems := ⟨↑[FilterLab.split, .restore, .blk1, .blk2, .chk1, .chk2, .chk3, .emit, .done],
    by decide⟩
  complete l := by cases l <;> decide

private def filterProg : FilterLab → TM2.Stmt (fun _ : FilterK => Bool) FilterLab Bool
  | .split => splitB .inp .copy .buf some id id .split .restore
  | .restore => moveB .buf .inp some id .restore .blk1
  | .blk1 => FramedCNF.Block.read .inp .buf some id .blk1 .blk2 .done
  | .blk2 => FramedCNF.Block.read .inp .buf some id .blk2 .chk1 .done
  | .chk1 => .pop .inp (fun _ o => o == some true) <|
      .branch id (.goto fun _ => .chk2) (.goto fun _ => .done)
  | .chk2 => .pop .inp (fun _ o => o == some true) <|
      .branch id (.goto fun _ => .chk3) (.goto fun _ => .done)
  | .chk3 => .peek .inp (fun _ o => o.isNone) <|
      .branch id (.goto fun _ => .emit) (.goto fun _ => .done)
  | .emit => moveB .copy .out some id .emit .done
  | .done => .halt

private def filterSt (inp copy buf out : List Bool) : FilterK → List Bool
  | .inp => inp
  | .copy => copy
  | .buf => buf
  | .out => out

private theorem blk_none {self good : FilterLab}
    (hM : filterProg self = FramedCNF.Block.read .inp .buf some id self good .done)
    (input : List Bool) (v : Bool) (S : FilterK → List Bool)
    (hS : S .inp = input) (hn : undelimit input = none) :
    ∃ v' S', RunLe filterProg (input.length + 1) ⟨some self, v, S⟩ ⟨some .done, v', S'⟩ ∧
      S' .out = S .out := by
  match input with
  | [] =>
    refine ⟨false, S, (Run.single ?_).le (by simp), rfl⟩
    simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS]
  | false :: _ => simp [undelimit] at hn
  | [true] =>
    refine ⟨false, update S .inp [], (Run.single ?_).le (by simp), by simp⟩
    simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS]
  | true :: c :: input =>
    let S₁ := update (update S .inp input) .buf (c :: S .buf)
    have r₁ : Run filterProg 1 ⟨some self, v, S⟩ ⟨some self, c, S₁⟩ := by
      apply Run.single
      simp [hM, FramedCNF.Block.read, TM2.stepAux, isBit, bitOf, hS, S₁]
    have hn' : undelimit input = none := by simpa [undelimit] using hn
    obtain ⟨v', S', hr, ho⟩ := blk_none hM input c S₁ (by simp [S₁]) hn'
    exact ⟨v', S', ((r₁.le le_rfl).trans hr).mono (by simp; omega), by simpa [S₁] using ho⟩
termination_by input.length

private theorem chk_run (x r₂ buf : List Bool) (v : Bool) :
    ∃ v' S', RunLe filterProg (x.length + 4)
      ⟨some .chk1, v, filterSt r₂ x.reverse buf []⟩ ⟨some .done, v', S'⟩ ∧
      S' .out = keepIfThree x r₂ := by
  cases r₂ with
  | nil =>
    refine ⟨false, update (filterSt [] x.reverse buf []) .inp [],
      (Run.single ?_).le (by omega), by simp [filterSt, keepIfThree]⟩
    simp [filterProg, TM2.stepAux, filterSt]
  | cons c₁ t₁ =>
    cases c₁ with
    | false =>
      refine ⟨false, update (filterSt (false :: t₁) x.reverse buf []) .inp t₁,
        (Run.single ?_).le (by omega), by simp [filterSt, keepIfThree]⟩
      simp [filterProg, TM2.stepAux, filterSt]
    | true =>
      have s₁ : Run filterProg 1 ⟨some .chk1, v, filterSt (true :: t₁) x.reverse buf []⟩
          ⟨some .chk2, true, filterSt t₁ x.reverse buf []⟩ := by
        apply Run.single
        simp only [filterProg, TM2.stepAux, filterSt, List.head?_cons, List.tail_cons,
          beq_self_eq_true, id_eq, Bool.cond_true]
        congr 2
        funext k
        cases k <;> simp [filterSt]
      cases t₁ with
      | nil =>
        have s₂ : Run filterProg 1 ⟨some .chk2, true, filterSt [] x.reverse buf []⟩
            ⟨some .done, false, update (filterSt [] x.reverse buf []) .inp []⟩ := by
          apply Run.single
          simp [filterProg, TM2.stepAux, filterSt]
        exact ⟨false, _, (s₁.trans s₂).le (by omega), by simp [filterSt, keepIfThree]⟩
      | cons c₂ t₂ =>
        cases c₂ with
        | false =>
          have s₂ : Run filterProg 1 ⟨some .chk2, true, filterSt (false :: t₂) x.reverse buf []⟩
              ⟨some .done, false, update (filterSt (false :: t₂) x.reverse buf []) .inp t₂⟩ := by
            apply Run.single
            simp [filterProg, TM2.stepAux, filterSt]
          exact ⟨false, _, (s₁.trans s₂).le (by omega), by simp [filterSt, keepIfThree]⟩
        | true =>
          have s₂ : Run filterProg 1 ⟨some .chk2, true, filterSt (true :: t₂) x.reverse buf []⟩
              ⟨some .chk3, true, filterSt t₂ x.reverse buf []⟩ := by
            apply Run.single
            simp only [filterProg, TM2.stepAux, filterSt, List.head?_cons, List.tail_cons,
              beq_self_eq_true, id_eq, Bool.cond_true]
            congr 2
            funext k
            cases k <;> simp [filterSt]
          cases t₂ with
          | nil =>
            have s₃ : Run filterProg 1 ⟨some .chk3, true, filterSt [] x.reverse buf []⟩
                ⟨some .emit, true, filterSt [] x.reverse buf []⟩ := by
              apply Run.single
              simp [filterProg, TM2.stepAux, filterSt]
            obtain ⟨v', S', r₄, -, hO, -⟩ := moveB_run (M := filterProg) (self := .emit)
              (next := .done) (a := FilterK.copy) (b := .out) (d := some) (g := id)
              rfl (by decide) x.reverse x.reverse [] true (filterSt [] x.reverse buf [])
              (by simp [filterSt]) (by simp [IsBitBlock]) rfl
            refine ⟨v', S', (((s₁.trans s₂).trans s₃).trans r₄).le ?_, ?_⟩
            · simp only [List.length_reverse]
              omega
            · simpa [filterSt, keepIfThree] using hO
          | cons c₃ t₃ =>
            have s₃ : Run filterProg 1
                ⟨some .chk3, true, filterSt (c₃ :: t₃) x.reverse buf []⟩
                ⟨some .done, false, filterSt (c₃ :: t₃) x.reverse buf []⟩ := by
              apply Run.single
              simp [filterProg, TM2.stepAux, filterSt]
            exact ⟨false, _, ((s₁.trans s₂).trans s₃).le (by omega), rfl⟩

private theorem filter_run (x : List Bool) :
    ∃ v' S', RunLe filterProg (5 * x.length + 8)
      ⟨some .split, false, filterSt x [] [] []⟩ ⟨some .done, v', S'⟩ ∧
      S' .out = filterBound3 x := by
  obtain ⟨S₁, r₁, h1i, h1c, h1b, h1f⟩ := splitB_run (M := filterProg) (self := .split)
    (next := .restore) (a := FilterK.inp) (b := .copy) (c := .buf) (d := some)
    (gb := id) (gc := id) rfl (by decide) (by decide) (by decide) id (fun _ => rfl)
    x [] false (filterSt x [] [] []) rfl (by simp [filterSt])
  have e₁ : S₁ = filterSt [] x.reverse x.reverse [] := by
    funext k
    cases k with
    | inp => exact h1i
    | copy => simpa [filterSt] using h1c
    | buf => simpa [filterSt] using h1b
    | out => exact h1f .out (by decide) (by decide) (by decide)
  rw [e₁] at r₁
  obtain ⟨v₂, S₂, r₂, h2b, h2i, h2f⟩ := moveB_run (M := filterProg) (self := .restore)
    (next := .blk1) (a := FilterK.buf) (b := .inp) (d := some) (g := id)
    rfl (by decide) x.reverse x.reverse [] false (filterSt [] x.reverse x.reverse [])
    (by simp [filterSt]) (by simp [IsBitBlock]) rfl
  have e₂ : S₂ = filterSt x x.reverse [] [] := by
    funext k
    cases k with
    | inp => simpa [filterSt] using h2i
    | copy => exact h2f .copy (by decide) (by decide)
    | buf => exact h2b
    | out => exact h2f .out (by decide) (by decide)
  rw [e₂] at r₂
  have r₁₂ : Run filterProg (2 * x.length + 2)
      ⟨some .split, false, filterSt x [] [] []⟩ ⟨some .blk1, v₂, filterSt x x.reverse [] []⟩ :=
    (r₁.trans r₂).of_eq (by simp; omega)
  unfold filterBound3
  cases h₁ : undelimit x with
  | none =>
    obtain ⟨v', S', r₃, hO⟩ := blk_none (self := .blk1) (good := .blk2) rfl x v₂
      (filterSt x x.reverse [] []) rfl h₁
    exact ⟨v', S', ((r₁₂.le le_rfl).trans r₃).mono (by omega), hO⟩
  | some pr₁ =>
    obtain ⟨b₁, r₁'⟩ := pr₁
    dsimp only
    have hx₁ : x = delimit b₁ ++ r₁' := (Cslib.CookLevin.undelimit_eq_some_iff x b₁ r₁').mp h₁
    have hlen₁ : x.length = 2 * b₁.length + 1 + r₁'.length := by
      rw [hx₁, List.length_append, length_delimit]
    obtain ⟨S₃, r₃, h3i, h3b, h3f⟩ := FramedCNF.Block.run_delimit (M := filterProg)
      (self := .blk1) (good := .blk2) (bad := .done) (a := FilterK.inp) (b := .buf)
      (d := some) (g := id) rfl (by decide) id (fun _ => rfl) b₁ r₁' v₂
      (filterSt x x.reverse [] []) (by simp [filterSt, hx₁])
    have e₃ : S₃ = filterSt r₁' x.reverse b₁.reverse [] := by
      funext k
      cases k with
      | inp => exact h3i
      | copy => exact h3f .copy (by decide) (by decide)
      | buf => simpa [filterSt] using h3b
      | out => exact h3f .out (by decide) (by decide)
    rw [e₃] at r₃
    cases h₂ : undelimit r₁' with
    | none =>
      obtain ⟨v', S', r₄, hO⟩ := blk_none (self := .blk2) (good := .chk1) rfl r₁' false
        (filterSt r₁' x.reverse b₁.reverse []) rfl h₂
      exact ⟨v', S', (((r₁₂.trans r₃).le le_rfl).trans r₄).mono (by omega), hO⟩
    | some pr₂ =>
      obtain ⟨b₂, r₂'⟩ := pr₂
      have hx₂ : r₁' = delimit b₂ ++ r₂' :=
        (Cslib.CookLevin.undelimit_eq_some_iff r₁' b₂ r₂').mp h₂
      have hlen₂ : r₁'.length = 2 * b₂.length + 1 + r₂'.length := by
        rw [hx₂, List.length_append, length_delimit]
      obtain ⟨S₄, r₄, h4i, h4b, h4f⟩ := FramedCNF.Block.run_delimit (M := filterProg)
        (self := .blk2) (good := .chk1) (bad := .done) (a := FilterK.inp) (b := .buf)
        (d := some) (g := id) rfl (by decide) id (fun _ => rfl) b₂ r₂' false
        (filterSt r₁' x.reverse b₁.reverse []) (by simp [filterSt, hx₂])
      have e₄ : S₄ = filterSt r₂' x.reverse (b₂.reverse ++ b₁.reverse) [] := by
        funext k
        cases k with
        | inp => exact h4i
        | copy => exact h4f .copy (by decide) (by decide)
        | buf => simpa [filterSt] using h4b
        | out => exact h4f .out (by decide) (by decide)
      rw [e₄] at r₄
      obtain ⟨v', S', r₅, hO⟩ := chk_run x r₂' (b₂.reverse ++ b₁.reverse) false
      exact ⟨v', S', ((((r₁₂.trans r₃).trans r₄).le le_rfl).trans r₅).mono (by omega), hO⟩

private theorem isPolyTime_filterBound3 : IsPolyTime filterBound3 := by
  let c : Host.Comp := {
    K := FilterK
    Γ := fun _ => Bool
    L := FilterLab
    prog := filterProg
    ks := [.inp, .copy, .buf, .out]
    ks_nodup := by decide
    mem_ks := fun k => by cases k <;> decide }
  refine Host.isPolyTime_reduction (c := c) (cX := .inp) (cO := .out) (gX := id)
    (start := .split) (done := .done) (Equiv.refl Bool) filterBound3
    (Polynomial.C 5 * Polynomial.X + Polynomial.C 8) rfl ?_
  intro x
  obtain ⟨v', S', hr, hO⟩ := filter_run x
  have hin : update (fun _ : FilterK => ([] : List Bool)) .inp (x.map id) =
      filterSt x [] [] [] := by
    funext k
    cases k <;> simp [filterSt]
  rw [hin]
  refine ⟨v', S', ?_, ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      using hr
  · change S' .out = (filterBound3 x).map id
    rw [List.map_id, hO]

private theorem fixedK3Dec_polyManyOneRed_dec :
    Cslib.Complexity.PolyManyOneRed
      (PartitionIntoCliquesFixedK.partitionIntoCliquesFixedKDec 3)
      partitionIntoCliquesDec :=
  ⟨filterBound3, isPolyTime_filterBound3, fixedK3Dec_eq_dec_filterBound3⟩

/-! ### Main theorem -/

/-- **SAT reduces to PARTITION INTO CLIQUES.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT15]; Karp (1972). -/
public theorem satDec_polyManyOneRed_partitionIntoCliques :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesDec :=
  (PartitionIntoCliquesFixedK.satDec_polyManyOneRed_partitionIntoCliquesFixedK 3 le_rfl).trans
    fixedK3Dec_polyManyOneRed_dec

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliques
