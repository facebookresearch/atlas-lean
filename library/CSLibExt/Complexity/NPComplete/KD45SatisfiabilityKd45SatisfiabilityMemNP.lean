/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KD45SatisfiabilityDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# KD45 satisfiability belongs to NP

This module proves `kd45Satisfiability_mem_NP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability

open Cslib.Modal
open MetaMathlibExt.Complexity.NPComplete.ModalLogicS5Satisfiability
  (ModalLogicS5SatisfiabilityInstance WellFormed parse)

section Helpers

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- Each column records the result and two operand bits for each world. -/
private abbrev Column := List (Bool × Bool × Bool)
private abbrev Certificate := List (List ℕ) × List Column

private abbrev Bits := List Bool

private def bump : Bits → Bits :=
  scan (fun c b => (b && c, [b ^^ c])) (fun c => if c then [true] else []) true

private theorem bump_encode (n : ℕ) : bump (encodeNat n) = encodeNat (n + 1) := by
  have h (c : Bool) (xs : Bits) :
      scan (fun c b => (b && c, [b ^^ c])) (fun c => if c then [true] else []) c xs =
        Cslib.Complexity.Karp.SSVerify.incB c xs := by
    induction xs generalizing c with
    | nil => cases c <;> rfl
    | cons b xs ih => simp [scan, Cslib.Complexity.Karp.SSVerify.incB, ih]
  rw [bump, h, Cslib.Complexity.Karp.SSVerify.incB_encodeNat]
  rfl

private def boundBits (n : Bits) : Bits :=
  bump (bump (bump (Cslib.Complexity.FramedCNF.normalizeNat n)))

private theorem decode_boundBits (n : Bits) : decodeNat (boundBits n) = decodeNat n + 3 := by
  simp [boundBits, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bump_encode,
    Nat.add_assoc]

private def valueBit (s : Bits) : Bool := (firstFrame s).headD false

private def operandBit (left : Bool) (s : Bits) : Bool :=
  (if left then firstFrame (afterFrame s) else afterFrame (afterFrame s)).headD false

private def copies (left : Bool) (r a : Bits) : Bool :=
  all2 (fun _ x y => operandBit left x == valueBit y) [] r a

private def andColumn (r a b : Bits) : Bool :=
  copies true r a && copies false r b &&
    allF (fun _ x => valueBit x == (operandBit true x && operandBit false x)) [] r

private def negColumn (r a : Bits) : Bool :=
  copies true r a && allF (fun _ x => valueBit x == !operandBit true x) [] r

private def boxColumn (r a : Bits) : Bool :=
  let v := allF (fun _ x => valueBit x) [] (afterFrame a)
  copies true r a && allF (fun c x => valueBit x == c.headD false) [v] r

private def atomColumn (t env r : Bits) : Bool :=
  all2 (fun t x w => (valueBit x == anyF (fun t u => decodeNat t == decodeNat u) t w))
    t r env

-- A step consumes a token and a column. For a successful step the same column is
-- pushed onto the evaluation stack after any operands have been popped.
private def step (s : Bits) : Bits :=
  let n := firstFrame s
  let s := afterFrame s
  let env := firstFrame s
  let s := afterFrame s
  let ts := firstFrame s
  let s := afterFrame s
  let rs := firstFrame s
  let stk := afterFrame s
  let t := firstFrame ts
  let r := firstFrame rs
  let a := firstFrame stk
  let stk₁ := afterFrame stk
  let b := firstFrame stk₁
  let stk₂ := afterFrame stk₁
  let push := fun tail => delimit n ++ (delimit env ++ (delimit (afterFrame ts) ++
    (delimit (afterFrame rs) ++ (delimit r ++ tail))))
  if s.isEmpty && stk.isEmpty then []
  else if ts.isEmpty then (if rs.isEmpty then
    delimit n ++ (delimit env ++ (delimit ts ++ (delimit rs ++ stk))) else [])
  else if rs.isEmpty then []
  else if decodeNat t == 0 then
    if !stk₁.isEmpty && andColumn r b a then push stk₂ else []
  else if decodeNat t == 1 then
    if !stk.isEmpty && negColumn r a then push stk₁ else []
  else if decodeNat t == 2 then
    if !stk.isEmpty && boxColumn r a then push stk₁ else []
  else if decodeNat t < decodeNat n && atomColumn t env r then push stk else []

private def initial (x w : Bits) : Bits :=
  delimit (boundBits (firstFrame x)) ++
    (delimit (firstFrame w) ++ (delimit (afterFrame x) ++ delimit (afterFrame w)))

private def finish (s : Bits) : Bool :=
  let s := afterFrame (afterFrame s)
  let ts := firstFrame s
  let rs := firstFrame (afterFrame s)
  let stk := afterFrame (afterFrame s)
  ts.isEmpty && rs.isEmpty && (afterFrame stk).isEmpty &&
    valueBit (firstFrame (firstFrame stk))

private def verify (x w : Bits) : Bool :=
  let s := initial x w
  (bitDecode (α := ModalLogicS5SatisfiabilityInstance) x).isSome &&
    ((bitDecode (α := Certificate) w).isSome &&
      (!(afterFrame (firstFrame w)).isEmpty && finish (step^[(bitEncode s).length + 1] s)))

private theorem polyConst (c : Bits) : IsPolyTime (fun _ : Bits => c) := by
  have h := polyScan (fun (_ : Unit) _ => ((), [])) (fun _ => c) ()
  convert h using 2 with s
  induction s with
  | nil => rfl
  | cons b s ih => simpa only [scan, List.nil_append] using ih

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s && g s) :=
  IsPolyTime.combine Bool.and hf hg

private theorem polyBEq {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => f s == g s) :=
  IsPolyTime.combine (· == ·) hf hg

private theorem polyValueBit : IsPolyTime valueBit := polyHead polyFirstFrame

private theorem polyOperandBit (left : Bool) : IsPolyTime (operandBit left) := by
  cases left
  · exact polyHead (polyAfterFrame.comp polyAfterFrame)
  · exact polyHead (polyAfterFrame.comp polyFirstFrame)

private theorem polyCopies {r a : Bits → Bits} (left : Bool)
    (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime (fun s => copies left (r s) (a s)) :=
  polyAll2 (polyBEq ((polyAfterFrame.comp polyFirstFrame).comp (polyOperandBit left))
    ((polyAfterFrame.comp polyAfterFrame).comp polyValueBit)) (polyConst []) hr ha

private theorem polyAndColumn {r a b : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a)
    (hb : IsPolyTime b) : IsPolyTime (fun s => andColumn (r s) (a s) (b s)) :=
  polyAnd (polyAnd (polyCopies true hr ha) (polyCopies false hr hb))
    (polyAllF (polyBEq (polyAfterFrame.comp polyValueBit)
      (polyAnd (polyAfterFrame.comp (polyOperandBit true))
        (polyAfterFrame.comp (polyOperandBit false)))) (polyConst []) hr)

private theorem polyNegColumn {r a : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime (fun s => negColumn (r s) (a s)) :=
  polyAnd (polyCopies true hr ha) (polyAllF (polyBEq (polyAfterFrame.comp polyValueBit)
    (polyNotB (polyAfterFrame.comp (polyOperandBit true)))) (polyConst []) hr)

private theorem polyBoxColumn {r a : Bits → Bits} (hr : IsPolyTime r) (ha : IsPolyTime a) :
    IsPolyTime (fun s => boxColumn (r s) (a s)) :=
  polyAnd (polyCopies true hr ha) <|
    polyAllF (polyBEq (polyAfterFrame.comp polyValueBit) (polyHead polyFirstFrame))
    ((polyAllF (polyAfterFrame.comp polyValueBit) (polyConst []) (ha.comp polyAfterFrame)).comp
      isPolyTime_singleton) hr

private theorem polyAtomColumn {t env r : Bits → Bits} (ht : IsPolyTime t)
    (he : IsPolyTime env) (hr : IsPolyTime r) :
    IsPolyTime (fun s => atomColumn (t s) (env s) (r s)) :=
  polyAll2 (polyBEq ((polyAfterFrame.comp polyFirstFrame).comp polyValueBit)
    (polyAnyF (polyNatEq polyFirstFrame polyAfterFrame) polyFirstFrame
      (polyAfterFrame.comp polyAfterFrame))) ht hr he

private theorem polyBoundBits : IsPolyTime boundBits := by
  have h : IsPolyTime bump := polyScan _ _ _
  exact ((Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat.comp h).comp h).comp h

private theorem polyStep : IsPolyTime step := by
  let hF := polyFirstFrame
  let hA := polyAfterFrame
  let hE := polyIsEmpty
  have hn := hF
  have he := hA.comp hF
  have hts := (hA.comp hA).comp hF
  have hs := (hA.comp hA).comp hA
  have hrs := hs.comp hF
  have hstk := hs.comp hA
  have ht := hts.comp hF
  have hr := hrs.comp hF
  have ha := hstk.comp hF
  have hs₁ := hstk.comp hA
  have hb := hs₁.comp hF
  have hs₂ := hs₁.comp hA
  have push {f : Bits → Bits} (hf : IsPolyTime f) := polyPack hn (polyPack he
    (polyPack (hts.comp hA) (polyPack (hrs.comp hA) (polyPack hr hf))))
  have hzero : IsPolyTime (fun _ : Bits => ([] : Bits)) := polyConst []
  exact polyIte (polyAnd (hs.comp hE) (hstk.comp hE)) hzero
    (polyIte (hts.comp hE)
      (polyIte (hrs.comp hE) (polyPack hn (polyPack he (polyPack hts (polyPack hrs hstk)))) hzero)
      (polyIte (hrs.comp hE) hzero
        (polyIte (polyNatEq ht (polyConst (encodeNat 0)))
          (polyIte (polyAnd (polyNotB (hs₁.comp hE)) (polyAndColumn hr hb ha)) (push hs₂) hzero)
          (polyIte (polyNatEq ht (polyConst (encodeNat 1)))
            (polyIte (polyAnd (polyNotB (hstk.comp hE)) (polyNegColumn hr ha)) (push hs₁) hzero)
            (polyIte (polyNatEq ht (polyConst (encodeNat 2)))
              (polyIte (polyAnd (polyNotB (hstk.comp hE)) (polyBoxColumn hr ha)) (push hs₁) hzero)
              (polyIte (polyAnd (polyNatLt ht hn) (polyAtomColumn ht he hr)) (push hstk) hzero))))))

private theorem length_step (s : Bits) : (step s).length ≤ s.length + 5 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  have h₃ := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h₄ := length_frames (firstFrame (afterFrame (afterFrame (afterFrame s))))
  have h₅ := length_afterFrame_le (firstFrame (afterFrame (afterFrame s)))
  have h₆ := length_afterFrame_le (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have h₇ := length_afterFrame_le (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))
  simp only [step]
  repeat' split
  all_goals simp only [List.length_nil, List.length_append, length_delimit]
  all_goals omega

private theorem polyFinish : IsPolyTime finish := by
  have hA := polyAfterFrame
  have hF := polyFirstFrame
  have h := hA.comp hA
  have hstk := h.comp h
  exact polyAnd (polyAnd (polyAnd ((h.comp hF).comp polyIsEmpty)
    (((h.comp hA).comp hF).comp polyIsEmpty)) ((hstk.comp hA).comp polyIsEmpty))
    ((hstk.comp (hF.comp hF)).comp polyValueBit)

set_option maxHeartbeats 800000 in
-- Elaborating the nested decodability checks and the iteration composition takes extra fuel.
private theorem polyVerifyRaw :
    IsPolyTime (fun s => verify (firstFrame s) (afterFrame s)) := by
  have hinit : IsPolyTime (fun s => initial (firstFrame s) (afterFrame s)) :=
    polyPack ((polyFirstFrame.comp polyFirstFrame).comp polyBoundBits)
      (polyPack (polyAfterFrame.comp polyFirstFrame)
        (polyPack (polyFirstFrame.comp polyAfterFrame)
          ((polyAfterFrame.comp polyAfterFrame).comp polyDelimit)))
  have hsize (s : Bits) : (bitEncode (step s)).length ≤ (bitEncode s).length + 15 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_step s
    omega
  have hiter := IsPolyTime.iterate polyStep 15 hsize
  have hx : PolyDecodable ModalLogicS5SatisfiabilityInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat)
  have hcol : PolyDecodable Column :=
    polyDecodable_list (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod polyDecodable_bool polyDecodable_bool))
  have hw : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_list hcol)
  have henv := ((polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame).comp polyIsEmpty
  exact polyAnd (hx _ polyFirstFrame) (polyAnd (hw _ polyAfterFrame)
    (polyAnd (polyNotB henv) ((hinit.comp hiter).comp polyFinish)))

private theorem polyVerify : IsPolyTime (fun p : Bits × Bits => verify p.1 p.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := (polyField true false).comp hu
  have hw := (polyField false true).comp hu
  apply polyEncoded ((polyPack hx hw).comp (polyVerifyRaw.comp isPolyTime_singleton))
  rintro ⟨x, w⟩
  let pack (s : Bits) := delimit (unframeBits (field true false s)) ++
    unframeBits (field false true s)
  have hfields : (bitEncode (x, w) : Bits) = delimit (bitEncode x) ++ bitEncode w := rfl
  have hp : pack (bitEncode (x, w)) = delimit x ++ w := by
    simp [pack, hfields, field_delimit, unframeBits_encode]
  change [verify (firstFrame (pack (bitEncode (x, w))))
    (afterFrame (pack (bitEncode (x, w))))] = [verify x w]
  rw [hp, firstFrame_delimit, afterFrame_delimit]

private def boxArgs : Formula ℕ → List (Formula ℕ)
  | .atom _ | .bot => []
  | .imp a b => boxArgs a ++ boxArgs b
  | .box a => a :: boxArgs a

private theorem length_boxArgs_parse {ts : List ℕ} {stack : List (Formula ℕ)}
    {φ : Formula ℕ} (hp : parse ts stack = some φ) :
    (boxArgs φ).length ≤ ts.length + (stack.map fun f => (boxArgs f).length).sum := by
  induction ts generalizing stack with
  | nil =>
    cases stack with
    | nil => simp [parse] at hp
    | cons a stack =>
      cases stack with
      | nil => cases hp; simp
      | cons b stack => simp [parse] at hp
  | cons t ts ih =>
    rcases t with _ | _ | _ | t
    · rcases stack with _ | ⟨b, _ | ⟨a, stack⟩⟩
      · simp [parse] at hp
      · simp [parse] at hp
      · have h := ih (stack := Formula.and a b :: stack) hp
        simp [Formula.and, Formula.neg, boxArgs] at h ⊢
        omega
    · rcases stack with _ | ⟨a, stack⟩
      · simp [parse] at hp
      · have h := ih (stack := Formula.neg a :: stack) hp
        simp [Formula.neg, boxArgs] at h ⊢
        omega
    · rcases stack with _ | ⟨a, stack⟩
      · simp [parse] at hp
      · have h := ih (stack := Formula.box a :: stack) hp
        simp [boxArgs] at h ⊢
        omega
    · have h := ih (stack := Formula.atom t :: stack) hp
      simp [boxArgs] at h ⊢
      omega

private def restrictCluster {W : Type} (M : KripkeModel W ℕ) (cluster : List W) :
    KripkeModel W ℕ :=
  ⟨M.nonempty_world, fun _ v => v ∈ cluster, M.valuation⟩

private theorem preserves_on_cluster {W : Type} {M : KripkeModel W ℕ} {root : W}
    {cluster : List W} (hsub : ∀ v ∈ cluster, M.rel root v)
    (heq : ∀ v, v = root ∨ M.rel root v → ∀ u, M.rel v u ↔ M.rel root u)
    {φ : Formula ℕ}
    (hcounter : ∀ a ∈ boxArgs φ, ¬M.Satisfies root (.box a) →
      ∃ v ∈ cluster, ¬M.Satisfies v a)
    (v : W) (hv : v = root ∨ M.rel root v) :
    (restrictCluster M cluster).Satisfies v φ ↔ M.Satisfies v φ := by
  induction φ generalizing v with
  | atom => rfl
  | bot => rfl
  | imp a b ia ib =>
    have ha := ia (fun f hf => hcounter f (List.mem_append_left _ hf)) v hv
    have hb := ib (fun f hf => hcounter f (List.mem_append_right _ hf)) v hv
    simp only [KripkeModel.satisfies_imp, ha, hb]
  | box a ih =>
    have hinner (u : W) (hu : u ∈ cluster) :
        (restrictCluster M cluster).Satisfies u a ↔ M.Satisfies u a :=
      ih (fun f hf => hcounter f (List.mem_cons_of_mem _ hf)) u (Or.inr (hsub u hu))
    constructor
    · intro h
      by_contra hn
      have hnr : ¬M.Satisfies root (.box a) := by
        intro hr
        apply hn
        exact fun u hu => hr u ((heq v hv u).mp hu)
      obtain ⟨u, hu, hnu⟩ := hcounter a (List.mem_cons_self) hnr
      exact hnu ((hinner u hu).mp (h u hu))
    · exact fun h u hu => (hinner u hu).mpr (h u ((heq v hv u).mpr (hsub u hu)))

-- Every relevant false box gets one witness in the root's successor cluster.
private theorem small_cluster {W : Type} {M : KripkeModel W ℕ} {root : W}
    {φ : Formula ℕ} (hs : Relation.Serial M.rel) (ht : IsTrans W M.rel)
    (he : Relation.RightEuclidean M.rel) (hφ : M.Satisfies root φ) :
    ∃ cluster : List W, cluster ≠ [] ∧ cluster.length ≤ (boxArgs φ).length + 1 ∧
      (restrictCluster M cluster).Satisfies root φ := by
  classical
  obtain ⟨initial, hi⟩ := hs.serial root
  have hex (a : Formula ℕ) (h : ¬M.Satisfies root (.box a)) :
      ∃ v, M.rel root v ∧ ¬M.Satisfies v a := by
    simpa only [KripkeModel.satisfies_box, not_forall, not_imp, exists_prop] using h
  let pick (a : Formula ℕ) := if h : ¬M.Satisfies root (.box a) then
    (hex a h).choose else initial
  let cluster := initial :: (boxArgs φ).map pick
  have hsub : ∀ v ∈ cluster, M.rel root v := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    unfold pick
    split
    · rename_i hn
      exact (hex a hn).choose_spec.1
    · exact hi
  have heq (v : W) (hv : v = root ∨ M.rel root v) (u : W) :
      M.rel v u ↔ M.rel root u := by
    rcases hv with rfl | hv
    · rfl
    · exact ⟨fun h => ht.trans _ _ _ hv h, fun h => he.rightEuclidean hv h⟩
  refine ⟨cluster, by simp [cluster], by simp [cluster], ?_⟩
  apply (preserves_on_cluster hsub heq ?_ root (Or.inl rfl)).mpr hφ
  intro a ha hn
  refine ⟨pick a, List.mem_cons_of_mem _ (List.mem_map_of_mem ha), ?_⟩
  change ¬M.Satisfies (if h : ¬M.Satisfies root (.box a) then
    (hex a h).choose else initial) a
  rw [dite_eq_left hn]
  exact (hex a hn).choose_spec.2

private def frames (xs : List Bits) : Bits := (xs.map delimit).flatten

@[simp] private theorem frames_cons (x : Bits) (xs : List Bits) :
    frames (x :: xs) = delimit x ++ frames xs := rfl

@[simp] private theorem frames_nil : frames [] = [] := rfl

@[simp] private theorem delimit_ne_nil (x : Bits) : delimit x ≠ [] := by
  cases x <;> simp [delimit]

@[simp] private theorem firstFrame_delimit_self (x : Bits) : firstFrame (delimit x) = x := by
  simpa only [List.append_nil] using firstFrame_delimit x []

@[simp] private theorem afterFrame_delimit_self (x : Bits) : afterFrame (delimit x) = [] := by
  simpa only [List.append_nil] using afterFrame_delimit x []

@[simp] private theorem delimit_append_nonempty (x xs : Bits) :
    (delimit x ++ xs).isEmpty = false := by
  cases x <;> rfl

private def state (n env : Bits) (ts rs stk : List Bits) : Bits :=
  delimit n ++ (delimit env ++ (delimit (frames ts) ++ (delimit (frames rs) ++ frames stk)))

private def resultBit (r : Bits) : Bool := valueBit (firstFrame r)

-- The list-level transition uses the same local checks as the bitstring machine.
private def run (n env : Bits) : List Bits → List Bits → List Bits → Bool
  | [], [], [r] => resultBit r
  | t :: ts, r :: rs, stk =>
    match decodeNat t with
    | 0 => match stk with
      | a :: b :: tail => andColumn r b a && run n env ts rs (r :: tail)
      | _ => false
    | 1 => match stk with
      | a :: tail => negColumn r a && run n env ts rs (r :: tail)
      | _ => false
    | 2 => match stk with
      | a :: tail => boxColumn r a && run n env ts rs (r :: tail)
      | _ => false
    | k + 3 => decide (k + 3 < decodeNat n) && atomColumn t env r &&
        run n env ts rs (r :: stk)
  | _, _, _ => false

private theorem step_nil : step [] = [] := rfl

private theorem finish_nil : finish [] = false := rfl

private theorem run_eq_finish (n env : Bits) (ts rs stk : List Bits) (fuel : ℕ)
    (hf : ts.length + 1 ≤ fuel) :
    finish (step^[fuel] (state n env ts rs stk)) = run n env ts rs stk := by
  induction ts generalizing rs stk fuel with
  | nil =>
    cases rs with
    | nil =>
      have hfix : step (state n env [] [] stk) = state n env [] [] stk := by
        simp [step, state]
      rw [Function.iterate_fixed hfix]
      rcases stk with _ | ⟨r, _ | ⟨b, stk⟩⟩
      all_goals simp [finish, run, state, resultBit, valueBit]
    | cons r rs =>
      cases fuel with
      | zero => simp at hf
      | succ fuel =>
        have hbad : step (state n env [] (r :: rs) stk) = [] := by
          simp [step, state]
        rw [Function.iterate_succ_apply, hbad, Function.iterate_fixed step_nil]
        rfl
  | cons t ts ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hf' : ts.length + 1 ≤ fuel := by simp at hf; omega
      rw [Function.iterate_succ_apply]
      cases rs with
      | nil => simp [step, state, Function.iterate_fixed step_nil, finish_nil, run]
      | cons r rs =>
        rcases ht : decodeNat t with _ | _ | _ | k
        · rcases stk with _ | ⟨a, _ | ⟨b, stk⟩⟩
          · simp [step, state, ht, Function.iterate_fixed step_nil, finish_nil, run]
          · simp [step, state, ht, Function.iterate_fixed step_nil, finish_nil, run]
          · cases h : andColumn r b a
            · simp [step, state, ht, h, Function.iterate_fixed step_nil, finish_nil, run]
            · simpa [step, state, ht, h, List.append_assoc, run] using ih rs (r :: stk) fuel hf'
        · rcases stk with _ | ⟨a, stk⟩
          · simp [step, state, ht, Function.iterate_fixed step_nil, finish_nil, run]
          · cases h : negColumn r a
            · simp [step, state, ht, h, Function.iterate_fixed step_nil, finish_nil, run]
            · simpa [step, state, ht, h, List.append_assoc, run] using ih rs (r :: stk) fuel hf'
        · rcases stk with _ | ⟨a, stk⟩
          · simp [step, state, ht, Function.iterate_fixed step_nil, finish_nil, run]
          · cases h : boxColumn r a
            · simp [step, state, ht, h, Function.iterate_fixed step_nil, finish_nil, run]
            · simpa [step, state, ht, h, List.append_assoc, run] using ih rs (r :: stk) fuel hf'
        · change decodeNat t = k + 3 at ht
          have h₀ : (k + 3 == 0) = false := by simp
          have h₁ : (k + 3 == 1) = false := by simp
          have h₂ : (k + 3 == 2) = false := by simp
          by_cases hlt : k + 3 < decodeNat n
          · cases ha : atomColumn t env r
            · simp [step, state, ht, h₀, h₁, h₂, hlt, ha,
                Function.iterate_fixed step_nil, finish_nil, run]
            · simpa [step, state, ht, h₀, h₁, h₂, hlt, ha, List.append_assoc, run] using
                ih rs (r :: stk) fuel hf'
          · simp [step, state, ht, h₀, h₁, h₂, hlt,
              Function.iterate_fixed step_nil, finish_nil, run]

private abbrev Entry := Bool × Bool × Bool

private def vals (r : Column) : List Bool := r.map Prod.fst

private def leftBit (left : Bool) (e : Entry) : Bool := if left then e.2.1 else e.2.2

private theorem valueBit_of_decode {x : Bits} {e : Entry} (h : bitDecode x = some e) :
    valueBit x = e.1 := by
  have h' := (decode_pair_fields h).1
  unfold valueBit
  rw [bool_eq_of_decode h']
  rfl

private theorem operandBit_of_decode (left : Bool) {x : Bits} {e : Entry}
    (h : bitDecode x = some e) : operandBit left x = leftBit left e := by
  obtain ⟨ha, hb⟩ := decode_pair_fields (decode_pair_fields h).2
  cases left
  · have he := bool_eq_of_decode hb
    simp [operandBit, leftBit, he]
  · have he := bool_eq_of_decode ha
    simp [operandBit, leftBit, he]

private theorem zip_eq_iff {α β : Type*} (f : α → Bool) (g : β → Bool)
    (xs : List α) (ys : List β) :
    (decide (xs.length = ys.length) && (xs.zip ys).all (fun p => f p.1 == g p.2)) = true ↔
    xs.map f = ys.map g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.map_cons, List.cons.injEq]
      rw [← ih]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      tauto

private theorem all_eq_iff {α : Type*} (f g : α → Bool) (xs : List α) :
    xs.all (fun x => f x == g x) = true ↔ xs.map f = xs.map g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem copies_spec (left : Bool) {r a : Bits} {rr aa : Column}
    (hr : bitDecode r = some rr) (ha : bitDecode a = some aa) :
    copies left r a = true ↔ rr.map (leftBit left) = vals aa := by
  rw [copies, all2_decode hr ha (Q := fun x y => leftBit left x == y.1)
    (fun _ _ _ _ hx hy => by rw [operandBit_of_decode left hx, valueBit_of_decode hy])]
  exact zip_eq_iff _ _ _ _

private theorem andColumn_spec {r a b : Bits} {rr aa bb : Column}
    (hr : bitDecode r = some rr) (ha : bitDecode a = some aa) (hb : bitDecode b = some bb) :
    andColumn r a b = true ↔ rr.map (leftBit true) = vals aa ∧
      rr.map (leftBit false) = vals bb ∧
      vals rr = rr.map (fun e => e.2.1 && e.2.2) := by
  unfold andColumn
  rw [allF_decode hr (Q := fun e => e.1 == (e.2.1 && e.2.2))
    (fun _ _ he => by simp [valueBit_of_decode he, operandBit_of_decode, he, leftBit])]
  simp only [Bool.and_eq_true, copies_spec true hr ha, copies_spec false hr hb, all_eq_iff,
    vals, and_assoc]

private theorem negColumn_spec {r a : Bits} {rr aa : Column}
    (hr : bitDecode r = some rr) (ha : bitDecode a = some aa) :
    negColumn r a = true ↔ rr.map (leftBit true) = vals aa ∧
      vals rr = rr.map (fun e => !e.2.1) := by
  unfold negColumn
  rw [allF_decode hr (Q := fun e => e.1 == !e.2.1)
    (fun _ _ he => by simp [valueBit_of_decode he, operandBit_of_decode, he, leftBit])]
  simp only [Bool.and_eq_true, copies_spec true hr ha, all_eq_iff, vals]

private theorem decode_nat (x : Bits) : bitDecode (α := ℕ) x = some (decodeNat x) := rfl

private theorem atomColumn_spec {t env r : Bits} {worlds : List (List ℕ)} {rr : Column}
    (he : bitDecode env = some worlds) (hr : bitDecode r = some rr) :
    atomColumn t env r = true ↔ vals rr = worlds.map (fun w => w.contains (decodeNat t)) := by
  unfold atomColumn
  rw [all2_decode hr he (Q := fun e w => e.1 == w.contains (decodeNat t)) (by
    intro x y a b hx hy
    rw [valueBit_of_decode hx, anyF_decode hy (Q := fun k => decodeNat t == k)]
    · congr 1
      rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem]
      simp only [beq_iff_eq]
      exact ⟨fun ⟨y, hy, h⟩ => h.symm ▸ hy, fun h => ⟨_, h, rfl⟩⟩
    · intro c k hc
      rw [decode_nat] at hc
      cases hc
      rfl)]
  exact zip_eq_iff _ _ _ _

private theorem split_frames {α : Type} [BitstringEncoding α] {x : Bits} {as : List α}
    (h : bitDecode x = some as) :
    ∃ xs, x = frames xs ∧ List.Forall₂ (fun b a => bitDecode b = some a) xs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨xs, hx, ha⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨xs, blocks_decode_sound hx, List.mapM_eq_some_iff_forall₂.mp ha⟩

private theorem boxColumn_spec {r a : Bits} {rr aa : Column}
    (hr : bitDecode r = some rr) (ha : bitDecode a = some aa) :
    boxColumn r a = true ↔ rr.map (leftBit true) = vals aa ∧
      vals rr = rr.map (fun _ => (vals aa).tail.all id) := by
  have htail : bitDecode (α := Column) (afterFrame a) = some aa.tail := by
    obtain ⟨ps, rfl, hps⟩ := split_frames ha
    cases hps with
    | nil => rfl
    | cons _ hs =>
      rw [frames_cons, afterFrame_delimit]
      change (undelimitBlocks (frames _)).bind (List.mapM bitDecode) = _
      rw [frames, undelimitBlocks_flatten_delimit]
      exact List.mapM_eq_some_iff_forall₂.mpr hs
  unfold boxColumn
  dsimp only
  rw [allF_decode htail (Q := Prod.fst) (fun _ _ h => valueBit_of_decode h)]
  rw [allF_decode hr (Q := fun e => e.1 == aa.tail.all Prod.fst)
    (fun _ _ h => by simp [valueBit_of_decode h])]
  have hv : aa.tail.all Prod.fst = (vals aa).tail.all id := by
    cases aa <;> simp [vals, List.all_map]
  rw [hv, Bool.and_eq_true, copies_spec true hr ha, all_eq_iff]
  rfl

open Classical in
private noncomputable def truth {W : Type} (M : KripkeModel W ℕ) (ws : List W)
    (φ : Formula ℕ) : List Bool := ws.map fun v => decide (M.Satisfies v φ)

private theorem truth_neg {W : Type} (M : KripkeModel W ℕ) (ws : List W) (a : Formula ℕ) :
    truth M ws (Formula.neg a) = (truth M ws a).map (!·) := by
  classical
  simp [truth, List.map_map, Function.comp_def]

private theorem zip_self {α β : Type*} (f : α → α → β) (xs : List α) :
    List.zipWith f xs xs = xs.map (fun x => f x x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.zipWith_cons_cons, List.map_cons, ih]

private theorem truth_and {W : Type} (M : KripkeModel W ℕ) (ws : List W)
    (a b : Formula ℕ) :
    truth M ws (Formula.and a b) = List.zipWith (· && ·) (truth M ws a) (truth M ws b) := by
  classical
  rw [truth, truth, truth, List.zipWith_map, zip_self]
  apply List.map_congr_left
  intro v _
  simp

private theorem truth_box {W : Type} (M : KripkeModel W ℕ) (root : W) (cs : List W)
    (rel : ∀ v u, M.rel v u ↔ u ∈ cs) (a : Formula ℕ) :
    truth M (root :: cs) (.box a) =
      (root :: cs).map (fun _ => (truth M cs a).all id) := by
  classical
  unfold truth
  apply List.map_congr_left
  intro v _
  rw [Bool.eq_iff_iff]
  simp [KripkeModel.satisfies_box, rel, List.all_eq_true]

private theorem and_values {aa bb rr : Column}
    (h : rr.map (leftBit true) = vals aa ∧ rr.map (leftBit false) = vals bb ∧
        vals rr = rr.map (fun e => e.2.1 && e.2.2)) :
    vals rr = List.zipWith (· && ·) (vals aa) (vals bb) := by
  rw [← h.1, ← h.2.1, List.zipWith_map, zip_self]
  exact h.2.2

private theorem neg_values {aa rr : Column}
    (h : rr.map (leftBit true) = vals aa ∧ vals rr = rr.map (fun e => !e.2.1)) :
    vals rr = (vals aa).map (!·) := by
  rw [← h.1, List.map_map]
  exact h.2

private theorem box_values {W : Type} {M : KripkeModel W ℕ} {root : W} {cs : List W}
    {a : Formula ℕ} {aa rr : Column} (rel : ∀ v u, M.rel v u ↔ u ∈ cs)
    (ha : vals aa = truth M (root :: cs) a)
    (h : rr.map (leftBit true) = vals aa ∧ vals rr = rr.map (fun _ => (vals aa).tail.all id)) :
    vals rr = truth M (root :: cs) (.box a) := by
  have hl := congrArg List.length h.1
  rw [truth_box M root cs rel, h.2, ha]
  change (rr.map (Function.const _ ((truth M cs a).all id))) =
    (root :: cs).map (Function.const _ ((truth M cs a).all id))
  simp only [List.length_map, ha, truth] at hl
  rw [List.map_const, List.map_const, hl]

private theorem resultBit_spec {r : Bits} {rr : Column} (hr : bitDecode r = some rr) :
    resultBit r = (vals rr).headD false := by
  obtain ⟨xs, rfl, hxs⟩ := split_frames hr
  cases hxs with
  | nil => rfl
  | cons h _ => simpa [resultBit, vals] using valueBit_of_decode h

private abbrev ColumnTruth {W : Type} (M : KripkeModel W ℕ) (ws : List W)
    (r : Bits) (f : Formula ℕ) : Prop :=
  ∃ c : Column, bitDecode r = some c ∧ vals c = truth M ws f

private theorem run_sound {W : Type} {M : KripkeModel W ℕ} {root : W} {cs : List W}
    (rel : ∀ v u, M.rel v u ↔ u ∈ cs) {n env : Bits} {en : List (List ℕ)}
    (he : bitDecode env = some en) (ts rs stk : List Bits) (fs : List (Formula ℕ))
    (hatom : ∀ t ∈ ts, 3 ≤ decodeNat t → en.map (fun w => w.contains (decodeNat t)) =
      truth M (root :: cs) (.atom (decodeNat t - 3)))
    (hrs : ∀ r ∈ rs, ∃ c : Column, bitDecode r = some c)
    (hstk : List.Forall₂ (ColumnTruth M (root :: cs)) stk fs)
    (h : run n env ts rs stk = true) :
    (∀ t ∈ ts, 3 ≤ decodeNat t → decodeNat t < decodeNat n) ∧
      ∃ φ, parse (ts.map decodeNat) fs = some φ ∧ M.Satisfies root φ := by
  classical
  induction ts generalizing rs stk fs with
  | nil =>
    cases rs with
    | cons r rs => simp [run] at h
    | nil =>
      cases hstk with
      | nil => simp [run] at h
      | cons ha ht =>
        cases ht with
        | cons _ _ => simp [run] at h
        | nil =>
          obtain ⟨c, hc, hv⟩ := ha
          simp only [run, resultBit_spec hc, hv, truth, List.map_cons, List.headD_cons,
            decide_eq_true_eq] at h
          exact ⟨by simp, _, rfl, h⟩
  | cons t ts ih =>
    cases rs with
    | nil => simp [run] at h
    | cons r rs =>
      obtain ⟨rr, hr⟩ := hrs r (List.mem_cons_self)
      have hrs' : ∀ b ∈ rs, ∃ c : Column, bitDecode b = some c :=
        fun b hb => hrs b (List.mem_cons_of_mem _ hb)
      have hatom' := fun b hb => hatom b (List.mem_cons_of_mem _ hb)
      rcases ht : decodeNat t with _ | _ | _ | k
      · cases hstk with
        | nil => simp [run, ht] at h
        | cons ha hs =>
          cases hs with
          | nil => simp [run, ht] at h
          | cons hb tail =>
            obtain ⟨aa, ha', hva⟩ := ha
            obtain ⟨bb, hb', hvb⟩ := hb
            simp only [run, ht, Bool.and_eq_true] at h
            have hv := and_values ((andColumn_spec hr hb' ha').mp h.1)
            rw [hva, hvb, ← truth_and] at hv
            obtain ⟨hbnd, φ, hp, hs⟩ :=
              ih _ _ _ hatom' hrs' (.cons ⟨rr, hr, hv⟩ tail) h.2
            refine ⟨?_, φ, ?_, hs⟩
            · intro u hu hu'
              rcases List.mem_cons.mp hu with rfl | hu
              · omega
              · exact hbnd u hu hu'
            · simpa only [List.map_cons, ht, parse] using hp
      · cases hstk with
        | nil => simp [run, ht] at h
        | cons ha tail =>
          obtain ⟨aa, ha', hva⟩ := ha
          simp only [run, ht, Bool.and_eq_true] at h
          have hv := neg_values ((negColumn_spec hr ha').mp h.1)
          rw [hva, ← truth_neg] at hv
          obtain ⟨hbnd, φ, hp, hs⟩ :=
            ih _ _ _ hatom' hrs' (.cons ⟨rr, hr, hv⟩ tail) h.2
          refine ⟨?_, φ, ?_, hs⟩
          · intro u hu hu'
            rcases List.mem_cons.mp hu with rfl | hu
            · omega
            · exact hbnd u hu hu'
          · simpa only [List.map_cons, ht, parse] using hp
      · cases hstk with
        | nil => simp [run, ht] at h
        | cons ha tail =>
          obtain ⟨aa, ha', hva⟩ := ha
          simp only [run, ht, Bool.and_eq_true] at h
          have hv := box_values rel hva ((boxColumn_spec hr ha').mp h.1)
          obtain ⟨hbnd, φ, hp, hs⟩ :=
            ih _ _ _ hatom' hrs' (.cons ⟨rr, hr, hv⟩ tail) h.2
          refine ⟨?_, φ, ?_, hs⟩
          · intro u hu hu'
            rcases List.mem_cons.mp hu with rfl | hu
            · omega
            · exact hbnd u hu hu'
          · simpa only [List.map_cons, ht, parse] using hp
      · simp only [run, ht, Bool.and_eq_true, decide_eq_true_eq] at h
        have hv := ((atomColumn_spec he hr).mp h.1.2).trans (hatom t List.mem_cons_self (by omega))
        have heq : decodeNat t - 3 = k := by omega
        rw [heq] at hv
        obtain ⟨hbnd, φ, hp, hs⟩ :=
          ih _ _ _ hatom' hrs' (.cons ⟨rr, hr, hv⟩ hstk) h.2
        refine ⟨?_, φ, ?_, hs⟩
        · intro u hu hu'
          rcases List.mem_cons.mp hu with rfl | hu
          · simpa only [ht] using h.1.1
          · exact hbnd u hu hu'
        · simpa only [List.map_cons, ht, parse] using hp

-- Each row in a complete trace is built from the three semantic bits it records.
private noncomputable def row {W : Type} (M : KripkeModel W ℕ) (ws : List W)
    (f a b : Formula ℕ) : Column := by
  classical
  exact ws.map fun v => (decide (M.Satisfies v f), decide (M.Satisfies v a),
    decide (M.Satisfies v b))

private theorem vals_row {W : Type} (M : KripkeModel W ℕ) (ws : List W) (f a b : Formula ℕ) :
    vals (row M ws f a b) = truth M ws f := by
  classical
  simp [row, vals, truth, List.map_map, Function.comp_def]

private theorem row_left {W : Type} (M : KripkeModel W ℕ) (ws : List W) (f a b : Formula ℕ) :
    (row M ws f a b).map (leftBit true) = truth M ws a := by
  classical
  simp [row, truth, leftBit, List.map_map, Function.comp_def]

private theorem row_right {W : Type} (M : KripkeModel W ℕ) (ws : List W) (f a b : Formula ℕ) :
    (row M ws f a b).map (leftBit false) = truth M ws b := by
  classical
  simp [row, truth, leftBit, List.map_map, Function.comp_def]

private theorem run_complete {W : Type} {M : KripkeModel W ℕ} {root : W} {cs : List W}
    (rel : ∀ v u, M.rel v u ↔ u ∈ cs) {n env : Bits} {en : List (List ℕ)}
    (he : bitDecode env = some en) (ts stk : List Bits) (fs : List (Formula ℕ))
    (hatom : ∀ t ∈ ts, 3 ≤ decodeNat t → en.map (fun w => w.contains (decodeNat t)) =
      truth M (root :: cs) (.atom (decodeNat t - 3)))
    (hbnd : ∀ t ∈ ts, 3 ≤ decodeNat t → decodeNat t < decodeNat n)
    (hstk : List.Forall₂ (ColumnTruth M (root :: cs)) stk fs)
    {φ : Formula ℕ} (hp : parse (ts.map decodeNat) fs = some φ)
    (hs : M.Satisfies root φ) :
    ∃ rs : List Column, rs.length = ts.length ∧
      (∀ r ∈ rs, r.length = cs.length + 1) ∧ run n env ts (rs.map bitEncode) stk = true := by
  classical
  induction ts generalizing stk fs with
  | nil =>
    cases hstk with
    | nil => simp [parse] at hp
    | cons ha tail =>
      cases tail with
      | cons _ _ => simp [parse] at hp
      | nil =>
        obtain ⟨aa, ha', hva⟩ := ha
        obtain rfl : _ = φ := Option.some.inj hp
        exact ⟨[], rfl, by simp, by
          simpa [run, resultBit_spec ha', hva, truth] using hs⟩
  | cons t ts ih =>
    have hatom' := fun b hb => hatom b (List.mem_cons_of_mem _ hb)
    have hbnd' := fun b hb => hbnd b (List.mem_cons_of_mem _ hb)
    have emit (f a b : Formula ℕ) (tail : List Bits) (gs : List (Formula ℕ))
        (htail : List.Forall₂ (ColumnTruth M (root :: cs)) tail gs)
        (hp' : parse (ts.map decodeNat) (f :: gs) = some φ)
        (hstep : ∀ rs, run n env ts rs (bitEncode (row M (root :: cs) f a b) :: tail) = true →
          run n env (t :: ts) (bitEncode (row M (root :: cs) f a b) :: rs) stk = true) :
        ∃ rs : List Column, rs.length = (t :: ts).length ∧
          (∀ r ∈ rs, r.length = cs.length + 1) ∧
          run n env (t :: ts) (rs.map bitEncode) stk = true := by
      let r := row M (root :: cs) f a b
      obtain ⟨rs, hl, hw, hr⟩ := ih _ _ hatom' hbnd'
        (.cons ⟨r, bitDecode_bitEncode _, vals_row _ _ _ _ _⟩ htail) hp'
      refine ⟨r :: rs, by simp [hl], ?_, hstep _ hr⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp [r, row]
      · exact hw c hc
    rcases ht : decodeNat t with _ | _ | _ | k
    · cases hstk with
      | nil => simp [ht, parse] at hp
      | @cons bBits b bs gs ha tail =>
        cases tail with
        | nil => simp [ht, parse] at hp
        | @cons aBits a tailBits tailFs hb tail =>
          obtain ⟨aa, ha', hva⟩ := ha
          obtain ⟨bb, hb', hvb⟩ := hb
          apply emit (Formula.and a b) a b _ _ tail (by simpa [ht, parse] using hp)
          intro rs hr
          simp only [run, ht, hr, Bool.and_true]
          apply (andColumn_spec (bitDecode_bitEncode _) hb' ha').mpr
          refine ⟨(row_left ..).trans hvb.symm, (row_right ..).trans hva.symm, ?_⟩
          rw [vals_row, truth_and, truth, truth, List.zipWith_map, zip_self]
          simp [row, List.map_map, Function.comp_def]
    · cases hstk with
      | nil => simp [ht, parse] at hp
      | @cons aBits a tailBits tailFs ha tail =>
        obtain ⟨aa, ha', hva⟩ := ha
        apply emit (Formula.neg a) a .bot _ _ tail (by simpa [ht, parse] using hp)
        intro rs hr
        simp only [run, ht, hr, Bool.and_true]
        apply (negColumn_spec (bitDecode_bitEncode _) ha').mpr
        refine ⟨(row_left ..).trans hva.symm, ?_⟩
        rw [vals_row, truth_neg]
        simp [truth, row, List.map_map, Function.comp_def]
    · cases hstk with
      | nil => simp [ht, parse] at hp
      | @cons aBits a tailBits tailFs ha tail =>
        obtain ⟨aa, ha', hva⟩ := ha
        apply emit (.box a) a .bot _ _ tail (by simpa [ht, parse] using hp)
        intro rs hr
        simp only [run, ht, hr, Bool.and_true]
        apply (boxColumn_spec (bitDecode_bitEncode _) ha').mpr
        refine ⟨(row_left ..).trans hva.symm, ?_⟩
        rw [vals_row, truth_box M root cs rel, hva]
        simp [row, truth, List.map_map, Function.comp_def]
    · apply emit (.atom k) .bot .bot _ _ hstk (by simpa [ht, parse] using hp)
      intro rs hr
      have hlt := hbnd t List.mem_cons_self (by omega)
      simp only [run, ht, hr, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, (atomColumn_spec he (bitDecode_bitEncode _)).mpr ?_⟩
      rw [vals_row]
      have heq : decodeNat t - 3 = k := by omega
      simpa only [heq] using (hatom t List.mem_cons_self (by omega)).symm

private theorem decode_frames_map {α : Type} [BitstringEncoding α] (xs : List α) :
    frames (xs.map bitEncode) = bitEncode xs := rfl

private theorem nonempty_env_tail {env : Bits} {en : List (List ℕ)}
    (he : bitDecode env = some en) :
    (!(afterFrame env).isEmpty) = decide (2 ≤ en.length) := by
  obtain ⟨xs, rfl, hs⟩ := split_frames he
  cases hs with
  | nil => rfl
  | cons _ hs =>
    cases hs with
    | nil => simp
    | cons _ _ => simp

private theorem verify_run {x w : Bits} {i : ModalLogicS5SatisfiabilityInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c)
    {ts rs : List Bits} (ht : afterFrame x = frames ts) (hr : afterFrame w = frames rs) :
    verify x w = (decide (2 ≤ c.1.length) &&
      run (boundBits (firstFrame x)) (firstFrame w) ts rs []) := by
  have hi : initial x w = state (boundBits (firstFrame x)) (firstFrame w) ts rs [] := by
    simp [initial, state, ht, hr]
  have hlen : ts.length + 1 ≤ (bitEncode (initial x w)).length + 1 := by
    have h := length_le_length_flatten_delimit ts
    rw [length_bitEncode_bits, hi]
    simp only [state, List.length_append, length_delimit, frames_nil, List.length_nil]
    change ts.length ≤ (frames ts).length at h
    omega
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and]
  have he : bitDecode (α := List (List ℕ)) (firstFrame w) = some c.1 :=
    (decode_pair_fields hw).1
  rw [nonempty_env_tail he]
  rw [hi]
  exact congrArg (_ && ·) (run_eq_finish _ _ _ _ _ _ (hi ▸ hlen))

private theorem decode_tokens {ts : List Bits} {tokens : List ℕ}
    (ht : List.Forall₂ (fun b a => bitDecode b = some a) ts tokens) :
    ts.map decodeNat = tokens := by
  induction ht with
  | nil => rfl
  | cons h _ ih =>
    rw [decode_nat, Option.some.injEq] at h
    simp [h, ih]

private theorem decoded_bound {x : Bits} {i : ModalLogicS5SatisfiabilityInstance}
    (hx : bitDecode x = some i) :
    decodeNat (boundBits (firstFrame x)) = i.1 + 3 := by
  have hn := (decode_pair_fields hx).1
  rw [decode_nat, Option.some.injEq] at hn
  rw [decode_boundBits, hn]

private theorem column_of_mem {rs : List Bits} {cols : List Column}
    (h : List.Forall₂ (fun b a => bitDecode b = some a) rs cols) :
    ∀ r ∈ rs, ∃ c : Column, bitDecode r = some c := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro r hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, h⟩
    · exact ih r hm

private theorem verify_sound {x w : Bits} (h : verify x w = true) :
    kd45SatisfiabilityDec x = true := by
  classical
  cases hx : bitDecode (α := ModalLogicS5SatisfiabilityInstance) x with
  | none => simp [verify, hx] at h
  | some i =>
    cases hw : bitDecode (α := Certificate) w with
    | none => simp [verify, hx, hw] at h
    | some c =>
      obtain ⟨ts, hts, ht⟩ := split_frames (decode_pair_fields hx).2
      obtain ⟨rs, hrs, hr⟩ := split_frames (decode_pair_fields hw).2
      rw [verify_run hx hw hts hrs, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlen, hrun⟩ := h
      cases he : c.1 with
      | nil => simp [he] at hlen
      | cons root cluster =>
        have hcluster : cluster ≠ [] := by
          intro hnil
          simp [he, hnil] at hlen
        let M : KripkeModel (List ℕ) ℕ :=
          ⟨⟨root⟩, fun _ v => v ∈ cluster, fun v a => a + 3 ∈ v⟩
        have hatom (t : Bits) (_ : t ∈ ts) (hlt : 3 ≤ decodeNat t) :
            c.1.map (fun w => w.contains (decodeNat t)) =
              truth M (root :: cluster) (.atom (decodeNat t - 3)) := by
          rw [he, truth]
          apply List.map_congr_left
          intro v _
          have hnat : decodeNat t - 3 + 3 = decodeNat t := by omega
          simp [M, hnat]
        obtain ⟨hb, φ, hp, hs⟩ := run_sound (M := M) (root := root) (cs := cluster)
          (fun _ _ => Iff.rfl) (decode_pair_fields hw).1 ts rs [] []
          hatom (column_of_mem hr) .nil hrun
        rw [decode_tokens ht] at hp
        simp only [kd45SatisfiabilityDec, hx, decide_eq_true_eq]
        refine ⟨⟨by simp [hp], ?_⟩, φ, hp, List ℕ, M, root, ?_, ?_, ?_, hs⟩
        · intro t hmem hle
          rw [← decode_tokens ht] at hmem
          obtain ⟨b, hbmem, rfl⟩ := List.mem_map.mp hmem
          have hlt := hb b hbmem hle
          rw [decoded_bound hx] at hlt
          omega
        · cases cluster with
          | nil => contradiction
          | cons v vs => exact ⟨fun _ => ⟨v, List.mem_cons_self⟩⟩
        · exact ⟨fun _ _ _ _ h => h⟩
        · exact ⟨fun _ h => h⟩

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (xs : List α) (k : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ k) :
    (bitEncode xs).length ≤ (2 * k + 1) * xs.length := by
  induction xs with
  | nil => simp; rfl
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    change (delimit (bitEncode a) ++ bitEncode xs).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.mul_succ]
    omega

private theorem length_encode_filter_le {α : Type} [BitstringEncoding α] (f : α → Bool)
    (xs : List α) : (bitEncode (xs.filter f)).length ≤ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : f a = true
    · rw [List.filter_cons_of_pos h]
      change (delimit (bitEncode a) ++ bitEncode (xs.filter f)).length ≤
        (delimit (bitEncode a) ++ bitEncode xs).length
      simpa using ih
    · rw [List.filter_cons_of_neg h]
      change _ ≤ (delimit (bitEncode a) ++ bitEncode xs).length
      simp only [List.length_append]
      omega

private theorem length_encode_column (r : Column) :
    (bitEncode r).length ≤ 15 * r.length := by
  refine length_encode_list_le r 7 (fun e _ => ?_)
  rcases e with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private noncomputable def certificateBound : Polynomial ℕ :=
  Polynomial.C 50 * (Polynomial.X + Polynomial.C 2) ^ 2

private theorem verify_complete {x : Bits} (h : kd45SatisfiabilityDec x = true) :
    ∃ w, w.length ≤ certificateBound.eval x.length ∧ verify x w = true := by
  classical
  cases hx : bitDecode (α := ModalLogicS5SatisfiabilityInstance) x with
  | none => simp [kd45SatisfiabilityDec, hx] at h
  | some i =>
    simp only [kd45SatisfiabilityDec, hx, decide_eq_true_eq] at h
    obtain ⟨hwf, φ, hp, W, M, root, hser, htrans, heucl, hsat⟩ := h
    obtain ⟨cluster, hne, hcl, hsat⟩ := small_cluster hser htrans heucl hsat
    have ht := (decode_pair_fields hx).2
    obtain ⟨ts, hts, ht'⟩ := split_frames ht
    have htok := decode_tokens ht'
    let env : List (List ℕ) := (root :: cluster).map fun v =>
      i.2.filter (fun t => decide (M.valuation v (t - 3)))
    let N := restrictCluster M cluster
    have hatom (t : Bits) (hm : t ∈ ts) (_ : 3 ≤ decodeNat t) :
        env.map (fun w => w.contains (decodeNat t)) =
          truth N (root :: cluster) (.atom (decodeNat t - 3)) := by
      have hmem : decodeNat t ∈ i.2 := htok ▸ List.mem_map_of_mem hm
      simp only [env, List.map_map, truth]
      apply List.map_congr_left
      intro v _
      rw [Bool.eq_iff_iff]
      simp [N, restrictCluster, hmem]
    have hbound (t : Bits) (htm : t ∈ ts) (htl : 3 ≤ decodeNat t) :
        decodeNat t < decodeNat (boundBits (firstFrame x)) := by
      have hmem : decodeNat t ∈ i.2 := htok ▸ List.mem_map_of_mem htm
      have := hwf.2 _ hmem htl
      rw [decoded_bound hx]
      omega
    obtain ⟨rs, hcount, hwidth, hrun⟩ :=
      run_complete (M := N) (root := root) (cs := cluster) (fun _ _ => Iff.rfl)
        (bitDecode_bitEncode env) ts [] [] hatom hbound .nil (htok.symm ▸ hp) hsat
    let w : Bits := bitEncode ((env, rs) : Certificate)
    have hw : bitDecode w = some ((env, rs) : Certificate) := bitDecode_bitEncode _
    have hwl : afterFrame w = frames (rs.map bitEncode) := by
      change afterFrame (delimit (bitEncode env) ++ bitEncode rs) = _
      rw [afterFrame_delimit, decode_frames_map]
    have hnEnv : 2 ≤ env.length := by
      cases cluster with
      | nil => contradiction
      | cons v vs => simp [env]
    refine ⟨w, ?_, by
      rw [verify_run hx hw hts hwl, decide_eq_true hnEnv, Bool.true_and]
      have hwe : firstFrame w = bitEncode env := firstFrame_delimit _ _
      rw [hwe]
      exact hrun⟩
    have htBits := (decoded_list_nat_encode_length_le ht).trans
      (Nat.mul_le_mul_left 3 (length_afterFrame_le x))
    have htCount := (decoded_list_length_le ht).trans (length_afterFrame_le x)
    have hcs := length_boxArgs_parse hp
    have hEnv : env.length ≤ x.length + 2 := by
      simp only [env, List.length_map, List.length_cons]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hcs
      omega
    have henvBits := length_encode_list_le env (3 * x.length) (fun v hv => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
      exact (length_encode_filter_le _ _).trans htBits)
    have hrsBits := length_encode_list_le rs (15 * (x.length + 2)) (fun r hr => by
      have hw := hwidth r hr
      have hle : r.length ≤ x.length + 2 := by
        simpa [env, hw] using hEnv
      exact (length_encode_column r).trans (Nat.mul_le_mul_left 15 hle))
    have hrsCount : rs.length ≤ x.length := by
      rw [hcount, ← List.length_map (f := decodeNat), htok]
      exact htCount
    have hE := henvBits.trans (Nat.mul_le_mul_left _ hEnv)
    have hR := hrsBits.trans (Nat.mul_le_mul_left _ hrsCount)
    change (delimit (bitEncode env) ++ bitEncode rs).length ≤ _
    simp only [List.length_append, length_delimit, certificateBound, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    nlinarith

end Helpers

/-- **KD45 SATISFIABILITY (single-agent belief) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem kd45Satisfiability_mem_NP :
    kd45SatisfiabilityDec ∈ Cslib.Complexity.NP
    := by
  change ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧ ∀ x, kd45SatisfiabilityDec x = true ↔
      ∃ w, w.length ≤ p.eval x.length ∧ R (x, w) = true
  exact ⟨certificateBound, fun p => verify p.1 p.2, polyVerify, fun _ =>
    ⟨verify_complete, fun ⟨_, _, h⟩ => verify_sound h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.KD45Satisfiability
