/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestRowsCheck
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

/-! # A finite host for the checked CLOSEST input components and a search plug-in -/

namespace Cslib.Complexity.ClosestAssembly

open _root_.Turing Function Computability
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PermutationConsensus ClosestValidityTools

set_option autoImplicit false

/- The parameter factor used by the CLOSEST time bound. -/
def factor (c d : ℕ) : ℕ := (d + 2) ^ (c * (d + 1))

/- Length of the three canonical input tapes of a local search. -/
def size (rows : List (List ℕ)) (d : ℕ) : ℕ :=
  (bitEncode rows).length + (encodeNat d).length + (rows.headD []).length

/- Place the three inputs directly on their named tapes; all other tapes are empty. -/
def searchInput {s : ℕ} (r t n : Fin s) (w b : List Bool) (degree : ℕ) : Fin s → List Bool :=
  fun i => if i = r then w else if i = t then b else if i = n then cnt true degree else []

/- A local TM2 search contract. It is only required to run on valid canonical inputs, and may
leave private work tapes populated at exit. The degree is supplied in unary and the threshold in
canonical binary. The search returns its answer on a dedicated tape. -/
structure Search (m : Move) (s : ℕ) (A : Type) where
  /- Search tape holding canonical rows. -/
  rows : Fin s
  /- Search tape holding the canonical binary threshold. -/
  threshold : Fin s
  /- Search tape holding the unary degree. -/
  degree : Fin s
  /- Dedicated output tape. -/
  output : Fin s
  /- Row and threshold tapes are distinct. -/
  rt : rows ≠ threshold
  /- Row and degree tapes are distinct. -/
  rn : rows ≠ degree
  /- Threshold and degree tapes are distinct. -/
  tn : threshold ≠ degree
  /- Row and output tapes are distinct. -/
  ro : rows ≠ output
  /- Threshold and output tapes are distinct. -/
  threshold_ne_output : threshold ≠ output
  /- Degree and output tapes are distinct. -/
  no : degree ≠ output
  /- Search entry label. -/
  entry : A
  /- Search exit label, before executing its halt. -/
  exit : A
  /- The plug-in controls its initial local bit. -/
  initial : Bool
  /- The plug-in's program. -/
  prog : A → TM2.Stmt (fun _ : Fin s => Bool) A Bool
  /- The exit is a genuine stopping label. -/
  halt_exit : prog exit = .halt
  /- Polynomial in the combined length of the input tapes. -/
  q : Polynomial ℕ
  /- Coefficient of the search exponent. -/
  c : ℕ
  /- Correct executions and their bounded time on every valid canonical input. -/
  runs : ∀ (rs : List (List ℕ)) (d : ℕ), wellFormed rs = true →
    ∃ v S, RunLe prog (q.eval (size rs d) * factor c d)
      ⟨some entry, initial, searchInput rows threshold degree (bitEncode rs) (encodeNat d)
        (rs.headD []).length⟩
      ⟨some exit, v, S⟩ ∧ S output = [accepts (.moves m) .closest none (rs, d)]

/- Private tapes for each preprocessing component and the search workspace. The named handoff
keys of the preprocessing components are routed directly into the search workspace. -/
inductive K (s : ℕ)
  | norm (k : ClosestNormalize.K) | valid (k : ClosestRowsCheck.K) | work (j : Fin s)
  deriving DecidableEq

instance (s : ℕ) : Fintype (K s) where
  elems := Finset.univ.image K.norm ∪ Finset.univ.image K.valid ∪ Finset.univ.image K.work
  complete k := by cases k <;> simp

/- The host phases, including the rejection step and a shared terminal label. -/
inductive Lab (A : Type)
  | norm (l : ClosestNormalize.Lab) | valid (l : ClosestRowsCheck.Lab) | search (l : A)
  | reset | reject | done
  deriving DecidableEq, Fintype

variable {m : Move} {s : ℕ} {A : Type} (P : Search m s A)

/- The host's raw-input stack. -/
abbrev inputStack : K s := .norm ClosestNormalize.inputStack

/- The host's initial label. -/
abbrev entry : Lab A := .norm ClosestNormalize.start

def normKey (k : ClosestNormalize.K) : K s :=
  if k = .rowsOut then .work P.rows
  else if k = ClosestNormalize.thresholdStack then .work P.threshold else .norm k

def validKey (k : ClosestRowsCheck.K) : K s :=
  if k = .source then .work P.rows
  else if k = ClosestRowsCheck.degreeStack then .work P.degree else .valid k

def normEmb : SEmb (fun _ : ClosestNormalize.K => Bool) (fun _ : K s => Bool) where
  e := normKey P
  inj a b h := by
    by_cases a₁ : a = .rowsOut <;> by_cases b₁ : b = .rowsOut <;>
      by_cases a₂ : a = ClosestNormalize.thresholdStack <;>
      by_cases b₂ : b = ClosestNormalize.thresholdStack <;>
      simp_all [normKey, P.rt, P.rt.symm]
  ι _ := Equiv.refl Bool

def validEmb : SEmb (fun _ : ClosestRowsCheck.K => Bool) (fun _ : K s => Bool) where
  e := validKey P
  inj a b h := by
    by_cases a₁ : a = .source <;> by_cases b₁ : b = .source <;>
      by_cases a₂ : a = ClosestRowsCheck.degreeStack <;>
      by_cases b₂ : b = ClosestRowsCheck.degreeStack <;>
      simp_all [validKey, P.rn, P.rn.symm]
  ι _ := Equiv.refl Bool

def searchEmb : SEmb (fun _ : Fin s => Bool) (fun _ : K s => Bool) where
  e := K.work
  inj _ _ h := K.work.inj h
  ι _ := Equiv.refl Bool

def normLabel : ClosestNormalize.Lab → Lab A
  | .good => .valid ClosestRowsCheck.start
  | .bad => .reject
  | l => .norm l

def validLabel : ClosestRowsCheck.Lab → Lab A
  | .good => .reset
  | .bad => .reject
  | l => .valid l

section Program

variable [DecidableEq A]

def searchLabel (l : A) : Lab A := if l = P.exit then .done else .search l

/- The real homogeneous host program. Handoffs between normalizer, validator and search use the
same physical row, threshold and degree tapes. -/
def prog : Lab A → TM2.Stmt (fun _ : K s => Bool) (Lab A) Bool
  | .norm l => mapS (normEmb P) normLabel (ClosestNormalize.prog l)
  | .valid l => mapS (validEmb P) validLabel (ClosestRowsCheck.prog l)
  | .search l => mapS searchEmb (searchLabel P) (P.prog l)
  | .reset => .load (fun _ => P.initial) (.goto fun _ => searchLabel P P.entry)
  | .reject => .push (.work P.output) (fun _ => false) (.goto fun _ => .done)
  | .done => .halt

private theorem embeds_norm : Embeds (normEmb P) normLabel ClosestNormalize.prog (prog P) := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_valid : Embeds (validEmb P) validLabel ClosestRowsCheck.prog (prog P) := by
  intro l
  cases l with
  | good | bad => exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem embeds_search : Embeds searchEmb (searchLabel P) P.prog (prog P) := by
  intro l
  by_cases h : l = P.exit
  · exact Or.inr (h ▸ P.halt_exit)
  · exact Or.inl (by simp [searchLabel, h, prog])

end Program

/- Only the three shared tapes may be occupied at a successful preprocessing boundary. -/
def layout (w b : List Bool) (n : ℕ) : K s → List Bool
  | .norm _ | .valid _ => []
  | .work i => searchInput P.rows P.threshold P.degree w b n i

/- Before normalization, only the raw input tape is occupied. -/
def initial (x : List Bool) : K s → List Bool :=
  update (layout P [] [] 0) inputStack x

private theorem agree_norm_in (x : List Bool) :
    Agree (normEmb P) (ClosestNormalize.initialStacks x) (initial P x) := by
  intro k
  cases k with
  | nat k => cases k <;> simp [normEmb, normKey, initial, layout, searchInput, ClosestNormalize.st,
      FramedCNF.NormalizeMachine.st, P.rt.symm]
  | row k =>
    cases k <;> try rfl
    rename_i j
    cases j <;> rfl
  | _ => simp [normEmb, normKey, initial, layout, searchInput, ClosestNormalize.st]

private theorem agree_norm_out (rs : List (List ℕ)) (d : ℕ) :
    Agree (normEmb P) (ClosestNormalize.outputStacks rs d)
      (layout P (bitEncode rs) (encodeNat d) 0) := by
  intro k
  cases k with
  | nat k => cases k <;> simp [normEmb, normKey, layout, searchInput, ClosestNormalize.st,
      FramedCNF.NormalizeMachine.st, P.rt.symm]
  | row k =>
    cases k <;> try rfl
    rename_i j
    cases j <;> rfl
  | _ => simp [normEmb, normKey, layout, searchInput, ClosestNormalize.st]

private theorem frame_norm_out (x w b : List Bool) :
    Frame (normEmb P) (initial P x) (layout P w b 0) := by
  intro k hk
  have hIn : k ≠ inputStack := (hk ClosestNormalize.inputStack).symm
  rw [initial, update_of_ne hIn]
  cases k with
  | work i =>
    have hr : i ≠ P.rows := fun h => hk .rowsOut (by simp [normEmb, normKey, h])
    have ht : i ≠ P.threshold := fun h =>
      hk ClosestNormalize.thresholdStack (by simp [normEmb, normKey, h])
    simp [layout, searchInput, hr, ht]
  | _ => rfl

private theorem agree_valid (rs : List (List ℕ)) (d n : ℕ) :
    Agree (validEmb P) (ClosestRowsCheck.st (bitEncode rs) [] n [] [])
      (layout P (bitEncode rs) (encodeNat d) n) := by
  intro k
  cases k with
  | row j => cases j with
    | degree => simp [validEmb, validKey, layout, searchInput, ClosestRowsCheck.st,
        ClosestRowCheck.st, P.rn.symm, P.tn.symm]
    | count k =>
      cases k <;> simp [validEmb, validKey, layout, ClosestRowsCheck.st, ClosestRowCheck.st,
        PolynomialEncoding.ListCount.st]
    | mem k => cases k with
      | order k => cases k with
        | word k | work k => cases k <;> rfl
        | temp => rfl
      | source | scan | copyTmp | splitTmp => rfl
    | fuel | temp => rfl
  | source => simp [validEmb, validKey, layout, searchInput, ClosestRowsCheck.st]
  | _ => rfl

private theorem frame_valid_out (w b : List Bool) (n : ℕ) :
    Frame (validEmb P) (layout P w b 0) (layout P w b n) := by
  intro k hk
  cases k with
  | work i =>
    have hn : i ≠ P.degree := fun h =>
      hk ClosestRowsCheck.degreeStack (by simp [validEmb, validKey, h])
    simp [layout, searchInput, hn]
  | _ => rfl

private theorem layout_out (w b : List Bool) (n : ℕ) : layout P w b n (.work P.output) = [] := by
  simp [layout, searchInput, P.ro.symm, P.threshold_ne_output.symm, P.no.symm]

private theorem out_off_norm (j : ClosestNormalize.K) : (normEmb P).e j ≠ .work P.output := by
  by_cases h₁ : j = .rowsOut <;> by_cases h₂ : j = ClosestNormalize.thresholdStack <;>
    simp [normEmb, normKey, h₁, h₂, P.ro, P.threshold_ne_output]

private theorem out_off_valid (j : ClosestRowsCheck.K) : (validEmb P).e j ≠ .work P.output := by
  by_cases h₁ : j = .source <;> by_cases h₂ : j = ClosestRowsCheck.degreeStack <;>
    simp [validEmb, validKey, h₁, h₂, P.ro, P.no]

private theorem eq_from_frame {J : Type} (E : SEmb (fun _ : J => Bool) (fun _ : K s => Bool))
    {R : J → List Bool} {S T U : K s → List Bool} (ha : Agree E R T) (hb : Agree E R U)
    (hf : Frame E S T) (hg : Frame E S U) : T = U := by
  funext k
  by_cases h : ∃ j, E.e j = k
  · obtain ⟨j, rfl⟩ := h
    exact (ha j).trans (hb j).symm
  · have hn (j : J) : E.e j ≠ k := fun hj => h ⟨j, hj⟩
    exact (hf k hn).trans (hg k hn).symm

variable [DecidableEq A]

private theorem reject_run (v : Bool) (S : K s → List Bool) (h : S (.work P.output) = []) :
    RunLe (prog P) 1 ⟨some .reject, v, S⟩
      ⟨some .done, v, update S (.work P.output) [false]⟩ := by
  apply (Run.single ?_).le le_rfl
  simp [prog, TM2.stepAux, h]

private theorem search_run (rs : List (List ℕ)) (d : ℕ) (v : Bool) (h : wellFormed rs = true) :
    ∃ v' S, RunLe (prog P) (1 + P.q.eval (size rs d) * factor P.c d)
      ⟨some .reset, v, layout P (bitEncode rs) (encodeNat d) (rs.headD []).length⟩
      ⟨some .done, v', S⟩ ∧ S (.work P.output) = [accepts (.moves m) .closest none (rs, d)] := by
  let T := layout P (bitEncode rs) (encodeNat d) (rs.headD []).length
  have first : RunLe (prog P) 1 ⟨some .reset, v, T⟩
      ⟨some (searchLabel P P.entry), P.initial, T⟩ := (Run.single rfl).le le_rfl
  obtain ⟨v', U, hr, hout⟩ := P.runs rs d h
  obtain ⟨S, run, ha, _⟩ := runLe_embed (searchLabel P) (embeds_search P) hr
    (S' := T) (by intro j; simp [searchEmb, T, layout])
  have run' : RunLe (prog P) (P.q.eval (size rs d) * factor P.c d)
      ⟨some (searchLabel P P.entry), P.initial, T⟩ ⟨some .done, v', S⟩ := by
    simpa only [show searchLabel P P.exit = .done by simp [searchLabel]] using run
  exact ⟨v', S, first.trans run', by simpa [searchEmb, hout] using ha P.output⟩

/- Preprocessing plus the one transition that either begins the search or outputs rejection. -/
def preCost (n : ℕ) : ℕ := 8 * n + 5 + ClosestRowsCheck.bound (2 * n) + 1

private theorem validity_bound_mono {n k : ℕ} (h : n ≤ k) :
    ClosestRowsCheck.bound n ≤ ClosestRowsCheck.bound k := by
  unfold ClosestRowsCheck.bound ClosestRowsCheck.turnCost ClosestRowCheck.tick
  gcongr

/- A raw word either fails preprocessing and is rejected, or runs the plug-in with exactly the
decoded canonical inputs. `budget` need only bound the plug-in on this word's valid branch. -/
theorem run_to_done (x : List Bool) (budget : ℕ)
    (hbudget : ∀ rs d, bitDecode (α := Instance) x = some (rs, d) → wellFormed rs = true →
      P.q.eval (size rs d) * factor P.c d ≤ budget) :
    ∃ v S, RunLe (prog P) (preCost x.length + budget)
      ⟨some entry, false, initial P x⟩ ⟨some .done, v, S⟩ ∧
      S (.work P.output) = [language (.moves m) .closest none x] := by
  obtain ⟨v₁, T, rn, hframe, hnorm⟩ := ClosestNormalize.run_embedded (normEmb P)
    normLabel (embeds_norm P) x false (initial P x) (agree_norm_in P x)
  cases hx : bitDecode (α := Instance) x with
  | none =>
    have hr : RunLe (prog P) (8 * x.length + 5)
        ⟨some entry, false, initial P x⟩ ⟨some .reject, v₁, T⟩ := by
      simpa [hx, normLabel] using rn
    have hblank : T (.work P.output) = [] := by
      rw [hframe _ (out_off_norm P), initial, update_of_ne (by simp [inputStack]), layout_out]
    use v₁, update T (.work P.output) [false]
    exact ⟨(hr.trans (reject_run P v₁ T hblank)).mono (by unfold preCost; omega),
      by simp [language, hx]⟩
  | some val =>
    obtain ⟨rs, d⟩ := val
    let W := layout P (bitEncode rs) (encodeNat d) 0
    have he : T = W := eq_from_frame (normEmb P) (hnorm rs d hx) (agree_norm_out P rs d)
      hframe (frame_norm_out P x _ _)
    have hr : RunLe (prog P) (8 * x.length + 5)
        ⟨some entry, false, initial P x⟩ ⟨some (.valid ClosestRowsCheck.start), v₁, W⟩ := by
      simpa [hx, normLabel, he] using rn
    obtain ⟨v₂, U, rv, hf₂, _, hov⟩ := ClosestRowsCheck.run_embedded (validEmb P)
      validLabel (embeds_valid P) rs v₁ W (agree_valid P rs d 0)
    have hl := (ClosestNormalize.output_length_le hx).1
    have hv : ClosestRowsCheck.bound (bitEncode rs).length ≤
        ClosestRowsCheck.bound (2 * x.length) := validity_bound_mono (by omega)
    cases hs : wellFormed rs with
    | false =>
      have hv' : RunLe (prog P) (ClosestRowsCheck.bound (2 * x.length))
          ⟨some (.valid ClosestRowsCheck.start), v₁, W⟩ ⟨some .reject, v₂, U⟩ := by
        simpa [hs, validLabel] using rv.mono hv
      have hblank : U (.work P.output) = [] := (hf₂ _ (out_off_valid P)).trans (layout_out P _ _ _)
      use v₂, update U (.work P.output) [false]
      exact ⟨((hr.trans hv').trans (reject_run P v₂ U hblank)).mono (by unfold preCost; omega),
        by simp [language, hx, accepts, hs]⟩
    | true =>
      let V := layout P (bitEncode rs) (encodeNat d) (rs.headD []).length
      have he' : U = V := eq_from_frame (validEmb P) (hov hs) (agree_valid P rs d _)
        hf₂ (frame_valid_out P _ _ _)
      have hv' : RunLe (prog P) (ClosestRowsCheck.bound (2 * x.length))
          ⟨some (.valid ClosestRowsCheck.start), v₁, W⟩ ⟨some .reset, v₂, V⟩ := by
        simpa [hs, validLabel, he'] using rv.mono hv
      obtain ⟨v₃, S, hlast, ho⟩ := search_run P rs d v₂ hs
      have h := hbudget rs d hx hs
      exact ⟨v₃, S, ((hr.trans hv').trans hlast).mono (by unfold preCost; omega),
        by simpa [language, hx] using ho⟩

end Cslib.Complexity.ClosestAssembly
