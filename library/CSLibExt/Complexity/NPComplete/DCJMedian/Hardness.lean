/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DCJMedian.Emit
public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.Karp.ColorComplete
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin

/-!
# SAT reduces to DCJ MEDIAN (multichromosomal genomes)

Proves `MetaMathlibExt.Complexity.NPComplete.DCJMedian.satDec_polyManyOneRed_dcjMedian` by
composing the polynomial-time SAT to 3-COLOR reduction (`Cslib.Complexity.Karp.reduceCol`) with
the `TM2` bitstring emitter (`Emit.dcjCode` via `Host.isPolyTime_reduction`) and the completeness
and soundness theorem `colInstance_spec`.

The polynomial-time emitter correctness proof and composition are derived here. For the underlying
NP-hardness result: E. Tannier, C. Zheng and D. Sankoff, *Multichromosomal median and halving
problems under different genomic distances*, BMC Bioinformatics 10 (2009), 120,
doi:10.1186/1471-2105-10-120 (Theorem 5).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Emit

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap length_bitEncode_list)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer
  (ones ones_split head_false length_split)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness
  (dropWhile_unary ones_unary)

-- ### Register baseline, parsed input specification, and arithmetic helpers

def baseR (n e : ℕ) : Reg → ℕ
  | .rN => n
  | .rE => e
  | .rQ => colQ e
  | .rQ6 => 6 * colQ e
  | .rQ18 => 18 * colQ e
  | .rCB => 18 * colQ e * n
  | .rV => colV n e
  | _ => 0

private theorem dropWhile_cons_len {xs r : List Bool} {b : Bool} (h : xs.dropWhile id = b :: r) :
    ones xs + r.length + 1 = xs.length := by
  have hs := length_split xs
  rw [h, List.length_cons] at hs
  omega

def parseEdges : List Bool → Option (List (ℕ × ℕ))
  | [] => some []
  | b :: bs =>
    match _h1 : (b :: bs).dropWhile id with
    | [] => none
    | _ :: r =>
      match _h2 : r.dropWhile id with
      | [] => none
      | _ :: t =>
        (parseEdges t).map ((ones (b :: bs), ones r) :: ·)
termination_by xs => xs.length
decreasing_by
  have l1 := dropWhile_cons_len _h1
  have l2 := dropWhile_cons_len _h2
  change t.length < (b :: bs).length
  omega

def convF (x : List Bool) : List Bool :=
  match x.dropWhile id with
  | [] => []
  | _ :: r =>
    match parseEdges r with
    | none => []
    | some es => bitEncode (colInstance (ones x) es)

private theorem parseEdges_cons_eq {x r t : List Bool} {b₁ b₂ : Bool} (hx : x ≠ [])
    (h1 : x.dropWhile id = b₁ :: r) (h2 : r.dropWhile id = b₂ :: t) :
    parseEdges x = (parseEdges t).map ((ones x, ones r) :: ·) := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs =>
    rw [parseEdges.eq_2]
    split <;> rename_i h1'
    · rw [h1] at h1'; cases h1'
    · rw [h1] at h1'; injection h1' with _ hr; subst hr
      split <;> rename_i h2'
      · rw [h2] at h2'; cases h2'
      · rw [h2] at h2'; injection h2' with _ ht; subst ht; rfl

private theorem parseEdges_drop_nil {x : List Bool} (hx : x ≠ []) (h1 : x.dropWhile id = []) :
    parseEdges x = none := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs =>
    rw [parseEdges.eq_2]
    split <;> rename_i h1'
    · rfl
    · rw [h1] at h1'; cases h1'

private theorem parseEdges_snd_nil {x r : List Bool} {b₁ : Bool} (hx : x ≠ [])
    (h1 : x.dropWhile id = b₁ :: r) (h2 : r.dropWhile id = []) :
    parseEdges x = none := by
  cases x with
  | nil => exact absurd rfl hx
  | cons b bs =>
    rw [parseEdges.eq_2]
    split <;> rename_i h1'
    · rfl
    · rw [h1] at h1'; injection h1' with _ hr; subst hr
      split <;> rename_i h2'
      · rfl
      · rw [h2] at h2'; cases h2'

private theorem parseEdges_bounds {r : List Bool} {es : List (ℕ × ℕ)}
    (h : parseEdges r = some es) : ∀ p ∈ es, p.1 ≤ r.length ∧ p.2 ≤ r.length := by
  induction hr : r.length using Nat.strong_induction_on generalizing r es with
  | ind len ih =>
    cases r with
    | nil => simp only [parseEdges, Option.some.injEq] at h; subst h; intro p hp; cases hp
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      cases h1 : (b :: bs).dropWhile id with
      | nil => rw [parseEdges_drop_nil hne h1] at h; cases h
      | cons b₁ r₁ =>
        cases h2 : r₁.dropWhile id with
        | nil => rw [parseEdges_snd_nil hne h1 h2] at h; cases h
        | cons b₂ t =>
          rw [parseEdges_cons_eq hne h1 h2] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨rest, hrest, rfl⟩ := h
          have l1 := dropWhile_cons_len h1
          have l2 := dropWhile_cons_len h2
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨by omega, by omega⟩
          · have hsub := ih t.length (by omega) hrest rfl p hp
            exact ⟨by omega, by omega⟩

private theorem countFalsePairs_of_parseEdges {r : List Bool} {es : List (ℕ × ℕ)}
    (h : parseEdges r = some es) : countFalsePairs r false = some es.length := by
  induction hr : r.length using Nat.strong_induction_on generalizing r es with
  | ind len ih =>
    cases r with
    | nil => simp only [parseEdges, Option.some.injEq] at h; subst h; rfl
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      cases h1 : (b :: bs).dropWhile id with
      | nil => rw [parseEdges_drop_nil hne h1] at h; cases h
      | cons b₁ r₁ =>
        have hb₁ : b₁ = false := head_false h1
        subst hb₁
        cases h2 : r₁.dropWhile id with
        | nil => rw [parseEdges_snd_nil hne h1 h2] at h; cases h
        | cons b₂ t =>
          have hb₂ : b₂ = false := head_false h2
          subst hb₂
          rw [parseEdges_cons_eq hne h1 h2] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨rest, hrest, rfl⟩ := h
          have hsp1 := (ones_split (b :: bs)).symm; rw [h1] at hsp1
          have hsp2 := (ones_split r₁).symm; rw [h2] at hsp2
          have l1 := dropWhile_cons_len h1
          have l2 := dropWhile_cons_len h2
          have hlt : t.length < len := by omega
          have hskip : ∀ k (s : Bool) (ys : List Bool),
              countFalsePairs (List.replicate k true ++ ys) s = countFalsePairs ys s := by
            intro k s ys; induction k with
            | zero => rfl
            | succ k ihk => simp [List.replicate_succ, countFalsePairs, ihk]
          rw [← hsp1, hskip]
          change countFalsePairs r₁ true = _
          rw [← hsp2, hskip]
          change (countFalsePairs t false).map (· + 1) = some (rest.length + 1)
          rw [ih t.length hlt hrest rfl]
          rfl

private theorem parseEdges_edgeBits (es : List (ℕ × ℕ)) : parseEdges (edgeBits es) = some es := by
  induction es with
  | nil => simp [edgeBits, parseEdges]
  | cons e rest ih =>
    obtain ⟨u, v⟩ := e
    have hx : edgeBits ((u, v) :: rest) =
        List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits rest) := by
      simp [edgeBits, List.append_assoc]
    have hne : edgeBits ((u, v) :: rest) ≠ [] := by
      rw [hx]; cases u <;> simp [List.replicate_succ]
    rw [parseEdges_cons_eq hne (by rw [hx, dropWhile_unary]) (dropWhile_unary _ _),
      hx, ones_unary, ones_unary, ih]
    rfl

theorem convF_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    convF (encodeE n es) = bitEncode (colInstance n es) := by
  simp only [encodeE_eq, convF, dropWhile_unary, ones_unary, parseEdges_edgeBits]

-- ### Reusable step helpers

private theorem runs_eq_dst {p q : PC} {t : ℕ} {R₁ R₂ R₂' : Reg → ℕ}
    {i₁ i₂ a₁ a₂ o₁ o₂ : List Bool}
    (h : Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂) (hR : R₂ = R₂') :
    Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂' i₂ a₂ o₂ := hR ▸ h

private theorem runs_toR {p q : PC} {t : ℕ} {R₁ R₂ : Reg → ℕ}
    {i₁ i₂ a₁ a₂ o₁ o₂ : List Bool}
    (h : Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂) (R₂' : Reg → ℕ) (hR : R₂ = R₂') :
    Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂' i₂ a₂ o₂ := hR ▸ h

private theorem runs_eq_acc {p q : PC} {t : ℕ} {R₁ R₂ : Reg → ℕ}
    {i₁ i₂ a₁ a₂ a₂' o₁ o₂ : List Bool}
    (h : Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂) (ha : a₂ = a₂') :
    Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂ i₂ a₂' o₂ := ha ▸ h

private theorem runs_toAcc {p q : PC} {t : ℕ} {R₁ R₂ : Reg → ℕ}
    {i₁ i₂ a₁ a₂ o₁ o₂ : List Bool}
    (h : Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂ i₂ a₂ o₂) (a₂' : List Bool) (ha : a₂ = a₂') :
    Runs dcjCode t p R₁ i₁ a₁ o₁ q R₂ i₂ a₂' o₂ := ha ▸ h

private theorem rev_bitEncode_append (xs ys acc : List Bool) :
    ys.reverse ++ (xs.reverse ++ acc) = (xs ++ ys).reverse ++ acc := by
  simp [List.reverse_append, List.append_assoc]

-- ### Phase 0 and Phase 1

private theorem cb_loop_run (n e : ℕ) (inp : List Bool) :
    ∀ k m,
      Runs dcjCode (k * (36 * colQ e + 3) + 1)
        .p0_CB_dec
        (fun r => match r with
          | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
          | .rC1 => k | .rCB => 18 * colQ e * m | _ => 0)
        inp [] []
        .p0_V1
        (fun r => match r with
          | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
          | .rCB => 18 * colQ e * (m + k) | _ => 0)
        inp [] [] := by
  intro k
  induction k with
  | zero =>
    intro m
    let R0 : Reg → ℕ := fun r => match r with
      | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
      | .rC1 => 0 | .rCB => 18 * colQ e * m | _ => 0
    have hR : R0 = (fun r => match r with
        | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
        | .rCB => 18 * colQ e * (m + 0) | _ => 0) := by
      funext r; cases r <;> simp [R0]
    exact (runs_eq_dst (runs_dec_zero (code := dcjCode) (p := .p0_CB_dec) rfl R0 rfl inp [] [])
      hR).mono (by omega)
  | succ k ih =>
    intro m
    let R0 : Reg → ℕ := fun r => match r with
      | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
      | .rC1 => k + 1 | .rCB => 18 * colQ e * m | _ => 0
    have r1 := runs_dec_pos (code := dcjCode) (p := .p0_CB_dec) rfl R0 k rfl inp [] []
    have r2 := runs_addMul (code := dcjCode) (p := .p0_CB_add) rfl (update R0 .rC1 k) inp [] []
    have hR : update (update R0 .rC1 k) .rCB
        (update R0 .rC1 k .rCB + 1 * update R0 .rC1 k .rQ18) =
        (fun r => match r with
          | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
          | .rC1 => k | .rCB => 18 * colQ e * (m + 1) | _ => 0) := by
      funext r; cases r <;> simp [R0]; ring
    have r3 := ih (m + 1)
    have hR' : (fun r : Reg => match r with
          | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
          | .rCB => 18 * colQ e * (m + 1 + k) | _ => 0) =
        (fun r : Reg => match r with
          | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
          | .rCB => 18 * colQ e * (m + (k + 1)) | _ => 0) := by
      funext r; cases r <;> simp; omega
    refine (runs_eq_dst ((r1.trans r2).trans (hR ▸ r3)) hR').mono ?_
    simp only [R0, update_of_ne (show Reg.rQ18 ≠ .rC1 by decide)]
    nlinarith

private theorem phase0_after_cnt (n e : ℕ) (inp : List Bool) :
    let M := n + e + 1
    Runs dcjCode (5000000 * M ^ 2)
      .p0_Q1 (fun r => match r with | .rN => n | .rE => e | _ => 0) inp [] []
      .p2a_init (baseR n e) inp [] (bitEncode (colBudget n e)) := by
  intro M
  let R0 : Reg → ℕ := fun r => match r with | .rN => n | .rE => e | _ => 0
  have h1 := runs_toR (((((runs_addMul (code := dcjCode) (p := .p0_Q1) rfl R0 inp [] []).trans
    (runs_addConst (code := dcjCode) (p := .p0_Q2) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_Q6) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_Q18) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_CB_init) rfl _ inp [] []))
    (fun r => match r with
      | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
      | .rC1 => n | .rCB => 18 * colQ e * 0 | _ => 0)
    (by funext r; cases r <;> simp [R0, colQ] <;> ring)
  have r6 := cb_loop_run n e inp n 0
  let R6 : Reg → ℕ := fun r => match r with
    | .rN => n | .rE => e | .rQ => colQ e | .rQ6 => 6 * colQ e | .rQ18 => 18 * colQ e
    | .rCB => 18 * colQ e * (0 + n) | _ => 0
  have h2 := runs_toR (((((((runs_addMul (code := dcjCode) (p := .p0_V1) rfl R6 inp [] []).trans
    (runs_addMul (code := dcjCode) (p := .p0_V2) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_K1) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_K2) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_K3) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_K4) rfl _ inp [] [])).trans
    (runs_addMul (code := dcjCode) (p := .p0_K5) rfl _ inp [] []))
    (update (baseR n e) .rK (colBudget n e))
    (by funext r; cases r <;> simp [R6, baseR, colV, colBudget, colQ]; ring)
  have r14 := runs_emitK (code := dcjCode) (p := .p1_emitK) rfl
    (update (baseR n e) .rK (colBudget n e)) inp [] []
  have h14 : update (update (baseR n e) .rK (colBudget n e)) .rK 0 = baseR n e := by
    funext r; cases r <;> simp [baseR]
  have hfin := runs_eq_dst ((h1.trans r6).trans (h2.trans r14)) h14
  simp only [update_self, List.append_nil] at hfin
  refine hfin.mono ?_
  have hQ : colQ e = 3 * e + 6 := by unfold colQ; ring
  have hB : colBudget n e = 2214 * n * e + 4567 * n + 12 * e := rfl
  simp only [R0, R6, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, hQ, hB, M]
  nlinarith

-- ### Phase 2a: `networkIntList V`

private theorem p2a_step_run (n e u : ℕ) (rem : ℕ) (inp acc out : List Bool) :
    ∀ k : ℕ, (hk : k ≤ 24) →
      let R : Reg → ℕ := update (update (baseR n e) .rC1 rem) .rC3 u
      let pairs := (internalEdges.drop k).map fun e => (60 * u + e.1.val, 60 * u + e.2.val)
      Runs dcjCode ((24 - k) * (100000 * (u + 1) + 100000))
        (if h : k < 24 then .p2a_x ⟨k, h⟩ else .p2a_inc) R inp acc out
        .p2a_inc R inp ((bitEncode pairs).reverse ++ acc) out := by
  intro k
  induction hm : 24 - k generalizing k acc with
  | zero =>
    intro hk R pairs
    have hk24 : k = 24 := by omega
    subst hk24
    have hp : pairs = [] := by
      dsimp [pairs]; rw [List.drop_eq_nil_of_le (by rw [internalEdges_length])]; rfl
    simp only [Nat.lt_irrefl, ↓reduceDIte, hp, bitEncode_eq_flatMap, List.flatMap_nil,
      List.reverse_nil,
      List.nil_append]
    exact (Runs.refl _ _ _ _ _).mono (by omega)
  | succ d ih =>
    intro hk R pairs
    have hlt : k < 24 := by omega
    simp only [hlt, ↓reduceDIte]
    let kf : Fin 24 := ⟨k, hlt⟩
    let ed := internalEdges[k]'(by rw [internalEdges_length]; exact hlt)
    have h123 := runs_toR
      (((runs_addMul (code := dcjCode) (p := .p2a_x kf) rfl R inp acc out).trans
        (runs_addMul (code := dcjCode) (p := .p2a_y kf) rfl _ inp acc out)).trans
        (runs_emitPair (code := dcjCode) (p := .p2a_emit kf) rfl _ inp acc out)) R
      (by funext r; cases r <;> simp [R, baseR])
    simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.zero_add, Nat.one_mul, kf] at h123
    have hrec := ih ((delimit (bitEncode (60 * u + ed.1.val, 60 * u + ed.2.val))).reverse ++ acc)
      (k + 1) (by omega) (by omega)
    have hcomb := h123.trans hrec
    have hdrop : internalEdges.drop k = ed :: internalEdges.drop (k + 1) :=
      List.drop_eq_getElem_cons (by rw [internalEdges_length]; exact hlt)
    have hacc : (bitEncode ((internalEdges.drop (k + 1)).map fun e =>
        (60 * u + e.1.val, 60 * u + e.2.val))).reverse ++
        ((delimit (bitEncode (60 * u + ed.1.val, 60 * u + ed.2.val))).reverse ++ acc) =
        (bitEncode pairs).reverse ++ acc := by
      have hp' : pairs = (60 * u + ed.1.val, 60 * u + ed.2.val) ::
          (internalEdges.drop (k + 1)).map fun e => (60 * u + e.1.val, 60 * u + e.2.val) := by
        dsimp [pairs]; rw [hdrop]; rfl
      rw [hp', bitEncode_cons, rev_bitEncode_append]
    refine (runs_eq_acc hcomb hacc).mono ?_
    have he1 := ed.1.isLt
    have he2 := ed.2.isLt
    nlinarith

private theorem p2a_loop_run (n e : ℕ) (inp out : List Bool) :
    ∀ rem u (acc : List Bool),
      let R := update (update (baseR n e) .rC1 rem) .rC3 u
      let pairs := (List.range' u rem).flatMap fun v =>
        internalEdges.map fun e => (60 * v + e.1.val, 60 * v + e.2.val)
      Runs dcjCode (rem * (3000000 * (u + rem + 1)) + (u + rem) + 10)
        .p2a_dec R inp acc out .p2b_init (baseR n e) inp
        ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro u acc R pairs
    have r1 := runs_dec_zero (code := dcjCode) (p := .p2a_dec) rfl R (by simp [R]) inp acc out
    have r2 := runs_clear (code := dcjCode) (p := .p2a_clr) rfl R inp acc out
    have hR : update R .rC3 0 = baseR n e := by
      funext r; cases r <;> simp [R, baseR]
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    refine (runs_eq_dst (r1.trans r2) hR).mono ?_
    simp [R]; omega
  | succ rem ih =>
    intro u acc R pairs
    have r1 := runs_dec_pos (code := dcjCode) (p := .p2a_dec) rfl R rem (by simp [R]) inp acc out
    have hR1 : update R .rC1 rem = update (update (baseR n e) .rC1 rem) .rC3 u := by
      funext r; cases r <;> simp [R]
    have r2 := p2a_step_run n e u rem inp acc out 0 (by omega)
    simp only [show (0 : ℕ) < 24 by decide, ↓reduceDIte, List.drop_zero, Nat.sub_zero] at r2
    let p0 := internalEdges.map fun e => (60 * u + e.1.val, 60 * u + e.2.val)
    have r3 := runs_addConst (code := dcjCode) (p := .p2a_inc) rfl
      (update (update (baseR n e) .rC1 rem) .rC3 u) inp ((bitEncode p0).reverse ++ acc) out
    have hR3 : update (update (update (baseR n e) .rC1 rem) .rC3 u) .rC3
        (update (update (baseR n e) .rC1 rem) .rC3 u .rC3 + 1) =
        update (update (baseR n e) .rC1 rem) .rC3 (u + 1) := by
      funext r; cases r <;> simp
    have r4 := ih (u + 1) ((bitEncode p0).reverse ++ acc)
    have hcomb := ((runs_eq_dst r1 hR1).trans r2).trans ((runs_eq_dst r3 hR3).trans r4)
    have hacc : (bitEncode ((List.range' (u + 1) rem).flatMap fun v =>
        internalEdges.map fun e => (60 * v + e.1.val, 60 * v + e.2.val))).reverse ++
        ((bitEncode p0).reverse ++ acc) = (bitEncode pairs).reverse ++ acc := by
      simp only [rev_bitEncode_append, bitEncode_eq_flatMap, ← List.flatMap_append]
      simp [pairs, p0, List.range'_succ]
    refine (runs_eq_acc hcomb hacc).mono ?_
    nlinarith

private theorem phase2a_run (n e : ℕ) (inp acc out : List Bool) :
    let M := n + e + 1
    Runs dcjCode (50000000000 * M ^ 4)
      .p2a_init (baseR n e) inp acc out
      .p2b_init (baseR n e) inp ((bitEncode (networkIntList (colV n e))).reverse ++ acc) out := by
  intro M
  have r1 := runs_addMul (code := dcjCode) (p := .p2a_init) rfl (baseR n e) inp acc out
  have hR1 : update (baseR n e) .rC1 (baseR n e .rC1 + 1 * baseR n e .rV) =
      update (update (baseR n e) .rC1 (colV n e)) .rC3 0 := by
    funext r; cases r <;> simp [baseR]
  have r2 := p2a_loop_run n e inp out (colV n e) 0 acc
  have hnet : (List.range' 0 (colV n e)).flatMap (fun v =>
      internalEdges.map fun e => (60 * v + e.1.val, 60 * v + e.2.val)) =
      networkIntList (colV n e) := by
    simp [networkIntList, List.range_eq_range'.symm]
  rw [hnet] at r2
  refine ((runs_eq_dst r1 hR1).trans r2).mono ?_
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hV : colV n e ≤ 120 * M ^ 2 := by unfold colV colQ; dsimp only [M]; nlinarith
  have hV2 : colV n e * colV n e ≤ (120 * M ^ 2) * (120 * M ^ 2) := Nat.mul_le_mul hV hV
  have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  simp only [baseR]
  nlinarith

-- ### Phase 2b: `torusMainExtList n e`

private def torusCellList (e vc b a : ℕ) : List (ℕ × ℕ) :=
  let Q := colQ e
  let u := (vc * Q + b) * 6 + a
  let e0 := portPair u 0 ((vc * Q + b) * 6 + (a + 1) % 6) 0
  let e1 := portPair u 1 ((vc * Q + (b + 1) % Q) * 6 + a) 1
  let e2 := portPair u 2 ((vc * Q + (b + Q - 1) % Q) * 6 + (a + 5) % 6) 2
  let loops45 := if isG3Hole e a b then [] else [portPair u 4 u 4, portPair u 5 u 5]
  let loop3 := if isG3Hole e a b || isG2Hole e a b then [] else [portPair u 3 u 3]
  [e0, e1, e2] ++ loops45 ++ loop3

private def torusBList (e vc b : ℕ) : List (ℕ × ℕ) :=
  (List.range 6).flatMap (torusCellList e vc b)

private theorem isG3Kind_eq {e b : ℕ} (k : Fin 9) (a : Fin 6)
    (hk : (k.val < 3 ∧ b < 3 * e ∧ b % 3 = k.val) ∨ (3 ≤ k.val ∧ b = 3 * e + (k.val - 3))) :
    isG3Kind k a = isG3Hole e a.val b := by
  rcases hk with ⟨hlt, hb, _⟩ | ⟨hge, rfl⟩
  · have h1 : isG3Kind k a = false := by
      unfold isG3Kind; fin_cases k <;> fin_cases a <;> simp at hlt ⊢
    have h2 : isG3Hole e a.val b = false := by
      unfold isG3Hole; simp [show b ≠ 3 * e by omega, show b ≠ 3 * e + 1 by omega]
    rw [h1, h2]
  · unfold isG3Kind isG3Hole
    fin_cases k <;> fin_cases a <;> simp at hge ⊢

private theorem isG2Kind_eq {e b : ℕ} (k : Fin 9) (a : Fin 6)
    (hk : (k.val < 3 ∧ b < 3 * e ∧ b % 3 = k.val) ∨ (3 ≤ k.val ∧ b = 3 * e + (k.val - 3))) :
    isG2Kind k a = isG2Hole e a.val b := by
  rcases hk with ⟨hlt, hb, hm⟩ | ⟨hge, rfl⟩
  · unfold isG2Kind isG2Hole
    fin_cases k <;> fin_cases a <;> simp [hb, hm] at hlt ⊢
  · have h1 : isG2Kind k a = false := by
      unfold isG2Kind; fin_cases k <;> simp at hge ⊢
    have h2 : isG2Hole e a.val (3 * e + (k.val - 3)) = false := by
      unfold isG2Hole; simp [show ¬ (3 * e + (k.val - 3) < 3 * e) by omega]
    rw [h1, h2]

private theorem p2b_selfloop_run {p1 p2 p3 nxt : PC} {a : Fin 6} {port : Fin 6}
    (hc1 : dcjCode p1 = .addMul .rX .rB1 1 (by decide) p2)
    (hc2 : dcjCode p2 = .addMul .rY .rB1 1 (by decide) p3)
    (hc3 : dcjCode p3 = .emitPair 60 (60 * a.val + (outPort port).val)
      (60 * a.val + (inPort port).val) nxt)
    (n e remVC remE vc b : ℕ) (hb : b < colQ e) (inp acc out : List Bool) :
    let vcBase := vc * (6 * colQ e)
    let R := update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 remE)
      .rC3 vcBase) .rU (6 * b)) .rB1 (vcBase + 6 * b)
    let u := (vc * colQ e + b) * 6 + a.val
    Runs dcjCode (200000 * (vcBase + 6 * colQ e + 20))
      p1 R inp acc out nxt R inp
      ((delimit (bitEncode (portPair u port u port))).reverse ++ acc) out := by
  intro vcBase R u
  have hu_eq : vcBase + 6 * b = (vc * colQ e + b) * 6 := by dsimp [vcBase]; ring
  have h := runs_toR
    (((runs_addMul hc1 R inp acc out).trans (runs_addMul hc2 _ inp acc out)).trans
      (runs_emitPair hc3 _ inp acc out)) R
    (by funext r; cases r <;> simp [R, baseR])
  have hp : (60 * (vcBase + 6 * b) + (60 * a.val + (outPort port).val),
      60 * (vcBase + 6 * b) + (60 * a.val + (inPort port).val)) = portPair u port u port := by
    unfold u portPair; rw [← hu_eq]; congr 1 <;> ring
  simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    Nat.zero_add, Nat.one_mul, hp] at h
  exact h.mono (by
    have := a.isLt; have := (outPort port).isLt; have := (inPort port).isLt; nlinarith)

private theorem p2b_cell_run (n e remVC remE vc b : ℕ) (k : Fin 9) (a : Fin 6)
    (hk : (k.val < 3 ∧ b < 3 * e ∧ b % 3 = k.val) ∨ (3 ≤ k.val ∧ b = 3 * e + (k.val - 3)))
    (inp acc out : List Bool) :
    let vcBase := vc * (6 * colQ e)
    let R : Reg → ℕ :=
      update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 remE)
        .rC3 vcBase) .rU (6 * b)) .rB1 (vcBase + 6 * b)
    Runs dcjCode (1500000 * (vcBase + 6 * colQ e + 20))
      (.p2b_e0x k a) R inp acc out
      (p2bNextA k a) R inp ((bitEncode (torusCellList e vc b a.val)).reverse ++ acc) out := by
  intro vcBase R
  have hQ : colQ e = 3 * e + 6 := by unfold colQ; ring
  have hb_lt : b < colQ e := by rcases hk with ⟨_, hb, _⟩ | ⟨_, rfl⟩ <;> omega
  have hu_eq : vcBase + 6 * b = (vc * colQ e + b) * 6 := by dsimp [vcBase]; ring
  -- e0
  have he0 : Runs dcjCode (200000 * (vcBase + 6 * colQ e + 20)) (.p2b_e0x k a) R inp acc out
      (.p2b_e1x k a) R inp
      ((delimit (bitEncode (portPair ((vc * colQ e + b) * 6 + a.val) 0
        ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0))).reverse ++ acc) out := by
    have h := runs_toR
      (((runs_addMul (code := dcjCode) (p := .p2b_e0x k a) rfl R inp acc out).trans
        (runs_addMul (code := dcjCode) (p := .p2b_e0y k a) rfl _ inp acc out)).trans
        (runs_emitPair (code := dcjCode) (p := .p2b_e0 k a) rfl _ inp acc out)) R
      (by funext r; cases r <;> simp [R, baseR])
    have hp0 : (60 * (vcBase + 6 * b) + (60 * a.val + (outPort 0).val),
        60 * (vcBase + 6 * b) + (60 * ((a.val + 1) % 6) + (inPort 0).val)) =
        portPair ((vc * colQ e + b) * 6 + a.val) 0
          ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0 := by
      unfold portPair; rw [← hu_eq]; congr 1 <;> ring
    simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.zero_add, Nat.one_mul, hp0] at h
    exact h.mono (by
      have := a.isLt; have := Nat.mod_lt (a.val + 1) (show 0 < 6 by decide)
      have := (outPort 0).isLt; have := (inPort 0).isLt; nlinarith)
  -- e1
  let acc1 := (delimit (bitEncode (portPair ((vc * colQ e + b) * 6 + a.val) 0
    ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0))).reverse ++ acc
  have r1x := runs_addMul (code := dcjCode) (p := .p2b_e1x k a) rfl R inp acc1 out
  have hR1_eq : (if k.val = 8 then vcBase else vcBase + 6 * b) + (if k.val = 8 then 0 else 6) =
      (vc * colQ e + (b + 1) % colQ e) * 6 := by
    by_cases hk8 : k.val = 8
    · have hb8 : b = colQ e - 1 := by rcases hk with ⟨hlt, _, _⟩ | ⟨_, rfl⟩ <;> omega
      have hmod : (b + 1) % colQ e = 0 := by rw [show b + 1 = colQ e by omega, Nat.mod_self]
      simp [hk8, hmod, vcBase]; ring
    · have hlt' : b + 1 < colQ e := by rcases hk with ⟨_, hb, _⟩ | ⟨_, rfl⟩ <;> omega
      simp [hk8, Nat.mod_eq_of_lt hlt', vcBase]; ring
  have he1 : Runs dcjCode (200000 * (vcBase + 6 * colQ e + 20)) (.p2b_e1x k a) R inp acc1 out
      (.p2b_e2x k a) R inp
      ((delimit (bitEncode (portPair ((vc * colQ e + b) * 6 + a.val) 1
        ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1))).reverse ++ acc1) out := by
    by_cases hk8 : k.val = 8
    · have hc1y : dcjCode (.p2b_e1y k a) = .addMul .rY .rC3 1 (by decide) (.p2b_e1 k a) := by
        simp [dcjCode, hk8]
      have hc1e : dcjCode (.p2b_e1 k a) = .emitPair 60 (60 * a.val + (outPort 1).val)
          (60 * (0 + a.val) + (inPort 1).val) (.p2b_e2x k a) := by
        simp [dcjCode, hk8]
      have h := runs_toR
        ((r1x.trans (runs_addMul hc1y _ inp acc1 out)).trans (runs_emitPair hc1e _ inp acc1 out)) R
        (by funext r; cases r <;> simp [R, baseR])
      have hp1 : (60 * (vcBase + 6 * b) + (60 * a.val + (outPort 1).val),
          60 * vcBase + (60 * a.val + (inPort 1).val)) =
          portPair ((vc * colQ e + b) * 6 + a.val) 1
            ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1 := by
        simp only [hk8, ↓reduceIte, Nat.add_zero] at hR1_eq
        unfold portPair; rw [← hu_eq, ← hR1_eq]; congr 1 <;> ring
      simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Nat.zero_add, Nat.one_mul, hp1] at h
      exact h.mono (by have := a.isLt; have := (outPort 1).isLt; have := (inPort 1).isLt; nlinarith)
    · have hc1y : dcjCode (.p2b_e1y k a) = .addMul .rY .rB1 1 (by decide) (.p2b_e1 k a) := by
        simp [dcjCode, hk8]
      have hc1e : dcjCode (.p2b_e1 k a) = .emitPair 60 (60 * a.val + (outPort 1).val)
          (60 * (6 + a.val) + (inPort 1).val) (.p2b_e2x k a) := by
        simp [dcjCode, hk8]
      have h := runs_toR
        ((r1x.trans (runs_addMul hc1y _ inp acc1 out)).trans (runs_emitPair hc1e _ inp acc1 out)) R
        (by funext r; cases r <;> simp [R, baseR])
      have hp1 : (60 * (vcBase + 6 * b) + (60 * a.val + (outPort 1).val),
          60 * (vcBase + 6 * b) + (60 * (6 + a.val) + (inPort 1).val)) =
          portPair ((vc * colQ e + b) * 6 + a.val) 1
            ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1 := by
        simp only [hk8, ↓reduceIte] at hR1_eq
        unfold portPair; rw [← hu_eq, ← hR1_eq]; congr 1 <;> ring
      simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Nat.zero_add, Nat.one_mul, hp1] at h
      exact h.mono (by have := a.isLt; have := (outPort 1).isLt; have := (inPort 1).isLt; nlinarith)
  -- e2
  let acc2 := (delimit (bitEncode (portPair ((vc * colQ e + b) * 6 + a.val) 1
    ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1))).reverse ++ acc1
  let e2pair := portPair ((vc * colQ e + b) * 6 + a.val) 2
    ((vc * colQ e + (b + colQ e - 1) % colQ e) * 6 + (a.val + 5) % 6) 2
  let nxt2 := if isG3Kind k a then p2bNextA k a else .p2b_l4x k a
  have he2 : Runs dcjCode (200000 * (vcBase + 6 * colQ e + 20)) (.p2b_e2x k a) R inp acc2 out
      nxt2 R inp ((delimit (bitEncode e2pair)).reverse ++ acc2) out := by
    have r2x := runs_addMul (code := dcjCode) (p := .p2b_e2x k a) rfl R inp acc2 out
    have r2z := runs_isZero (code := dcjCode) (p := .p2b_e2z k a) rfl
      (update R .rX (R .rX + 1 * R .rB1)) inp acc2 out
    have hmod5 : (a.val + 5) % 6 < 6 := Nat.mod_lt _ (by decide)
    by_cases hb0 : b = 0
    · have hz : update R .rX (R .rX + 1 * R .rB1) .rU = 0 := by simp [R, hb0]
      simp only [hz, ↓reduceIte] at r2z
      have h := runs_toR (((((r2x.trans r2z).trans
        (runs_addMul (code := dcjCode) (p := .p2b_e2y0a k a) rfl _ inp acc2 out)).trans
        (runs_addMul (code := dcjCode) (p := .p2b_e2y0b k a) rfl _ inp acc2 out)).trans
        (runs_subConst (code := dcjCode) (p := .p2b_e2y0c k a) rfl _ inp acc2 out)).trans
        (runs_emitPair (code := dcjCode) (p := .p2b_e2 k a) rfl _ inp acc2 out)) R
        (by funext r; cases r <;> simp [R, baseR])
      have hmod : (b + colQ e - 1) % colQ e = colQ e - 1 := by
        rw [hb0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hsub : vcBase + 6 * colQ e - 6 = (vc * colQ e + (b + colQ e - 1) % colQ e) * 6 := by
        rw [hmod]; dsimp [vcBase]; omega
      have hp2 : (60 * (vcBase + 6 * b) + (60 * a.val + (outPort 2).val),
          60 * (vcBase + 6 * colQ e - 6) + (60 * ((a.val + 5) % 6) + (inPort 2).val)) = e2pair := by
        unfold e2pair portPair; rw [← hu_eq, hsub]; congr 1 <;> ring
      simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Nat.zero_add, Nat.one_mul, hp2] at h
      exact h.mono (by
        have := a.isLt; have := (outPort 2).isLt; have := (inPort 2).isLt
        have hle : vcBase + 6 * colQ e - 6 ≤ vcBase + 6 * colQ e := Nat.sub_le _ _
        nlinarith)
    · have hnz : update R .rX (R .rX + 1 * R .rB1) .rU ≠ 0 := by simp [R]; omega
      simp only [hnz, ↓reduceIte] at r2z
      have h := runs_toR ((((r2x.trans r2z).trans
        (runs_addMul (code := dcjCode) (p := .p2b_e2y1a k a) rfl _ inp acc2 out)).trans
        (runs_subConst (code := dcjCode) (p := .p2b_e2y1b k a) rfl _ inp acc2 out)).trans
        (runs_emitPair (code := dcjCode) (p := .p2b_e2 k a) rfl _ inp acc2 out)) R
        (by funext r; cases r <;> simp [R, baseR])
      have hmod : (b + colQ e - 1) % colQ e = b - 1 := by
        rw [show b + colQ e - 1 = (b - 1) + colQ e by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hsub : vcBase + 6 * b - 6 = (vc * colQ e + (b + colQ e - 1) % colQ e) * 6 := by
        rw [hmod]; dsimp [vcBase]; omega
      have hp2 : (60 * (vcBase + 6 * b) + (60 * a.val + (outPort 2).val),
          60 * (vcBase + 6 * b - 6) + (60 * ((a.val + 5) % 6) + (inPort 2).val)) = e2pair := by
        unfold e2pair portPair; rw [← hu_eq, hsub]; congr 1 <;> ring
      simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Nat.zero_add, Nat.one_mul, hp2] at h
      exact h.mono (by
        have := a.isLt; have := (outPort 2).isLt; have := (inPort 2).isLt
        have hle : vcBase + 6 * b - 6 ≤ vcBase + 6 * colQ e := by omega
        nlinarith)
  -- Helper for self-loops l4, l5, l3
  let acc3 := (delimit (bitEncode e2pair)).reverse ++ acc2
  have hbase3 : acc3 = (bitEncode [portPair ((vc * colQ e + b) * 6 + a.val) 0
      ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0,
      portPair ((vc * colQ e + b) * 6 + a.val) 1
      ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1, e2pair]).reverse ++ acc := by
    simp only [acc3, acc2, acc1, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
  have h012 := (he0.trans he1).trans he2
  have hg3 := isG3Kind_eq k a hk
  have hg2 := isG2Kind_eq k a hk
  cases hg3v : isG3Kind k a with
  | true =>
    have hcell : torusCellList e vc b a.val = [portPair ((vc * colQ e + b) * 6 + a.val) 0
        ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0,
        portPair ((vc * colQ e + b) * 6 + a.val) 1
        ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1, e2pair] := by
      simp [torusCellList, ← hg3, hg3v, e2pair]
    simp only [nxt2, hg3v, ↓reduceIte] at h012
    rw [hcell, ← hbase3]
    exact h012.mono (by omega)
  | false =>
    simp only [nxt2, hg3v, Bool.false_eq_true, ↓reduceIte] at h012
    let u := (vc * colQ e + b) * 6 + a.val
    let p4 := portPair u 4 u 4
    let p5 := portPair u 5 u 5
    let p3 := portPair u 3 u 3
    have he4 := p2b_selfloop_run (p1 := .p2b_l4x k a) (p2 := .p2b_l4y k a) (p3 := .p2b_l4 k a)
      (nxt := .p2b_l5x k a) (a := a) (port := 4) rfl rfl rfl n e remVC remE vc b hb_lt inp acc3 out
    let acc4 := (delimit (bitEncode p4)).reverse ++ acc3
    have he5 := p2b_selfloop_run (p1 := .p2b_l5x k a) (p2 := .p2b_l5y k a) (p3 := .p2b_l5 k a)
      (nxt := if isG2Kind k a then p2bNextA k a else .p2b_l3x k a) (a := a) (port := 5)
      rfl rfl rfl n e remVC remE vc b hb_lt inp acc4 out
    let acc5 := (delimit (bitEncode p5)).reverse ++ acc4
    cases hg2v : isG2Kind k a with
    | true =>
      simp only [hg2v, ↓reduceIte] at he5
      have hacc5 : acc5 = (bitEncode (torusCellList e vc b a.val)).reverse ++ acc := by
        have hcell : torusCellList e vc b a.val = [portPair u 0
            ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0,
            portPair u 1 ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1, e2pair, p4, p5] := by
          simp [torusCellList, ← hg3, ← hg2, hg3v, hg2v, e2pair, p4, p5, u]
        rw [hcell]
        simp only [acc5, acc4, hbase3, u, bitEncode_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.reverse_append, List.append_assoc]
      exact (runs_eq_acc ((h012.trans he4).trans he5) hacc5).mono (by omega)
    | false =>
      simp only [hg2v, Bool.false_eq_true, ↓reduceIte] at he5
      have he3 := p2b_selfloop_run (p1 := .p2b_l3x k a) (p2 := .p2b_l3y k a) (p3 := .p2b_l3 k a)
        (nxt := p2bNextA k a) (a := a) (port := 3) rfl rfl rfl n e remVC remE vc b hb_lt
        inp acc5 out
      have hacc6 : (delimit (bitEncode p3)).reverse ++ acc5 =
          (bitEncode (torusCellList e vc b a.val)).reverse ++ acc := by
        have hcell : torusCellList e vc b a.val = [portPair u 0
            ((vc * colQ e + b) * 6 + (a.val + 1) % 6) 0,
            portPair u 1 ((vc * colQ e + (b + 1) % colQ e) * 6 + a.val) 1, e2pair, p4, p5, p3] := by
          simp [torusCellList, ← hg3, ← hg2, hg3v, hg2v, e2pair, p4, p5, p3, u]
        rw [hcell]
        simp only [acc5, acc4, hbase3, u, bitEncode_eq_flatMap, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.reverse_append, List.append_assoc]
      exact (runs_eq_acc (((h012.trans he4).trans he5).trans he3) hacc6).mono (by omega)

private theorem p2b_row_run (n e remVC remE vc b : ℕ) (k : Fin 9)
    (hk : (k.val < 3 ∧ b < 3 * e ∧ b % 3 = k.val) ∨ (3 ≤ k.val ∧ b = 3 * e + (k.val - 3)))
    (inp acc out : List Bool) :
    let vcBase := vc * (6 * colQ e)
    let R := update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 remE)
      .rC3 vcBase) .rU (6 * b)) .rB1 (vcBase + 6 * b)
    let R' := update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 remE)
      .rC3 vcBase) .rU (6 * (b + 1))) .rB1 (vcBase + 6 * (b + 1))
    Runs dcjCode (10000000 * (vcBase + 6 * colQ e + 20))
      (.p2b_e0x k 0) R inp acc out
      (p2bNextB k) R' inp ((bitEncode (torusBList e vc b)).reverse ++ acc) out := by
  intro vcBase R R'
  have hcomb := runs_toR
    ((((((((p2b_cell_run n e remVC remE vc b k 0 hk inp acc out).trans
      (p2b_cell_run n e remVC remE vc b k 1 hk inp _ out)).trans
      (p2b_cell_run n e remVC remE vc b k 2 hk inp _ out)).trans
      (p2b_cell_run n e remVC remE vc b k 3 hk inp _ out)).trans
      (p2b_cell_run n e remVC remE vc b k 4 hk inp _ out)).trans
      (p2b_cell_run n e remVC remE vc b k 5 hk inp _ out)).trans
      (runs_addConst (code := dcjCode) (p := .p2b_bInc1 k) rfl R inp _ out)).trans
      (runs_addConst (code := dcjCode) (p := .p2b_bInc2 k) rfl _ inp _ out)) R'
    (by funext r; cases r <;> simp [R, R'] <;> omega)
  have hacc : (bitEncode (torusCellList e vc b 5)).reverse ++
      ((bitEncode (torusCellList e vc b 4)).reverse ++
      ((bitEncode (torusCellList e vc b 3)).reverse ++
      ((bitEncode (torusCellList e vc b 2)).reverse ++
      ((bitEncode (torusCellList e vc b 1)).reverse ++
      ((bitEncode (torusCellList e vc b 0)).reverse ++ acc))))) =
      (bitEncode (torusBList e vc b)).reverse ++ acc := by
    have h6 : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
    simp only [torusBList, h6, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
      List.flatMap_append, List.append_nil, List.reverse_append, List.append_assoc]
  exact (runs_eq_acc hcomb hacc).mono (by omega)

private theorem p2b_e_loop_run (n e remVC vc : ℕ) (inp out : List Bool) :
    ∀ rem j (_hj : j + rem = e) (acc : List Bool),
      let vcBase := vc * (6 * colQ e)
      let R := update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 rem)
        .rC3 vcBase) .rU (6 * (3 * j))) .rB1 (vcBase + 6 * (3 * j))
      let R' := update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 0)
        .rC3 vcBase) .rU (6 * (3 * e))) .rB1 (vcBase + 6 * (3 * e))
      let pairs := (List.range' (3 * j) (3 * rem)).flatMap (torusBList e vc)
      Runs dcjCode (rem * (31000000 * (vcBase + 6 * colQ e + 20)) + 2)
        .p2b_eDec R inp acc out
        (.p2b_e0x 3 0) R' inp ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro j hj acc vcBase R R' pairs
    have hj' : j = e := by omega
    subst hj'
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    exact (runs_dec_zero (code := dcjCode) (p := .p2b_eDec) rfl R (by simp [R]) inp acc out).mono
      (by omega)
  | succ rem ih =>
    intro j _hj acc vcBase R R' pairs
    have rdec := runs_dec_pos (code := dcjCode) (p := .p2b_eDec) rfl R rem (by simp [R]) inp acc out
    have hRd : update R .rC2 rem =
        update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 rem)
          .rC3 vcBase) .rU (6 * (3 * j))) .rB1 (vcBase + 6 * (3 * j)) := by
      funext r; cases r <;> simp [R]
    have h012 := runs_toR
      ((((runs_eq_dst rdec hRd).trans
        (p2b_row_run n e remVC rem vc (3 * j) 0
          (Or.inl ⟨by decide, by omega, by omega⟩) inp acc out)).trans
        (p2b_row_run n e remVC rem vc (3 * j + 1) 1
          (Or.inl ⟨by decide, by omega, by omega⟩) inp _ out)).trans
        (p2b_row_run n e remVC rem vc (3 * j + 2) 2
          (Or.inl ⟨by decide, by omega, by omega⟩) inp _ out))
      (update (update (update (update (update (baseR n e) .rC1 remVC) .rC2 rem)
        .rC3 vcBase) .rU (6 * (3 * (j + 1)))) .rB1 (vcBase + 6 * (3 * (j + 1))))
      (by funext r; cases r <;> simp <;> ring)
    have hcomb := h012.trans (ih (j + 1) (by omega) _)
    have hacc : (bitEncode ((List.range' (3 * (j + 1)) (3 * rem)).flatMap
          (torusBList e vc))).reverse ++
        ((bitEncode (torusBList e vc (3 * j + 2))).reverse ++
        ((bitEncode (torusBList e vc (3 * j + 1))).reverse ++
        ((bitEncode (torusBList e vc (3 * j))).reverse ++ acc))) =
        (bitEncode pairs).reverse ++ acc := by
      have hr : List.range' (3 * j) (3 * (rem + 1)) =
          3 * j :: (3 * j + 1) :: (3 * j + 2) :: List.range' (3 * (j + 1)) (3 * rem) := by
        rw [show 3 * (rem + 1) = 3 * rem + 3 by omega, List.range'_succ, List.range'_succ,
          List.range'_succ]
        have h1 : 3 * j + 1 + 1 = 3 * j + 2 := by omega
        have h2 : 3 * j + 1 + 1 + 1 = 3 * (j + 1) := by omega
        rw [h1, h2]
      simp only [pairs, hr, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_append,
        List.reverse_append, List.append_assoc]
    exact (runs_eq_acc hcomb hacc).mono (by dsimp only [vcBase]; nlinarith)

private theorem p2b_vc_loop_run (n e : ℕ) (inp out : List Bool) :
    ∀ rem vc (_hvc : vc + rem = 3 * n) (acc : List Bool),
      let R := update (update (baseR n e) .rC1 rem) .rC3 (vc * (6 * colQ e))
      let pairs := (List.range' vc rem).flatMap fun vc' =>
        (List.range (colQ e)).flatMap (torusBList e vc')
      Runs dcjCode (rem * (65000000 * (colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20)) +
          3 * n * (6 * colQ e) + 20)
        .p2b_vcDec R inp acc out .p2c_init1 (baseR n e) inp
        ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro vc hvc acc R pairs
    have r1 := runs_dec_zero (code := dcjCode) (p := .p2b_vcDec) rfl R (by simp [R]) inp acc out
    have r2 := runs_clear (code := dcjCode) (p := .p2b_clrC3) rfl R inp acc out
    have hR : update R .rC3 0 = baseR n e := by funext r; cases r <;> simp [R, baseR]
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    refine (runs_eq_dst (r1.trans r2) hR).mono ?_
    have hle : vc ≤ 3 * n := by omega
    simp only [R, update_self]
    nlinarith
  | succ rem ih =>
    intro vc _hvc acc R pairs
    let vcBase := vc * (6 * colQ e)
    have r123 := runs_toR
      (((runs_dec_pos (code := dcjCode) (p := .p2b_vcDec) rfl R rem (by simp [R]) inp acc out).trans
        (runs_addMul (code := dcjCode) (p := .p2b_vcB1) rfl _ inp acc out)).trans
        (runs_addMul (code := dcjCode) (p := .p2b_eInit) rfl _ inp acc out))
      (update (update (update (update (update (baseR n e) .rC1 rem) .rC2 e)
        .rC3 vcBase) .rU (6 * (3 * 0))) .rB1 (vcBase + 6 * (3 * 0)))
      (by funext r; cases r <;> simp [R, baseR, vcBase])
    have htail := runs_toR
      (((((((((((r123.trans
        (p2b_e_loop_run n e rem vc inp out e 0 (by omega) acc)).trans
        (p2b_row_run n e rem 0 vc (3 * e) 3 (Or.inr ⟨by decide, by omega⟩) inp _ out)).trans
        (p2b_row_run n e rem 0 vc (3 * e + 1) 4 (Or.inr ⟨by decide, by omega⟩) inp _ out)).trans
        (p2b_row_run n e rem 0 vc (3 * e + 2) 5 (Or.inr ⟨by decide, by omega⟩) inp _ out)).trans
        (p2b_row_run n e rem 0 vc (3 * e + 3) 6 (Or.inr ⟨by decide, by omega⟩) inp _ out)).trans
        (p2b_row_run n e rem 0 vc (3 * e + 4) 7 (Or.inr ⟨by decide, by omega⟩) inp _ out)).trans
        (p2b_row_run n e rem 0 vc (3 * e + 5) 8 (Or.inr ⟨by decide, by omega⟩) inp _ out)).trans
        (runs_clear (code := dcjCode) (p := .p2b_vcClrU) rfl _ inp _ out)).trans
        (runs_clear (code := dcjCode) (p := .p2b_vcClrB1) rfl _ inp _ out)).trans
        (runs_addMul (code := dcjCode) (p := .p2b_vcInc) rfl _ inp _ out)))
      (update (update (baseR n e) .rC1 rem) .rC3 ((vc + 1) * (6 * colQ e)))
      (by funext r; cases r <;> simp [baseR]; ring)
    have hcomb := htail.trans (ih (vc + 1) (by omega) _)
    have hacc : (bitEncode ((List.range' (vc + 1) rem).flatMap fun vc' =>
          (List.range (colQ e)).flatMap (torusBList e vc'))).reverse ++
        ((bitEncode (torusBList e vc (3 * e + 5))).reverse ++
        ((bitEncode (torusBList e vc (3 * e + 4))).reverse ++
        ((bitEncode (torusBList e vc (3 * e + 3))).reverse ++
        ((bitEncode (torusBList e vc (3 * e + 2))).reverse ++
        ((bitEncode (torusBList e vc (3 * e + 1))).reverse ++
        ((bitEncode (torusBList e vc (3 * e))).reverse ++
        ((bitEncode ((List.range' (3 * 0) (3 * e)).flatMap
          (torusBList e vc))).reverse ++ acc))))))) =
        (bitEncode pairs).reverse ++ acc := by
      have hQ : List.range (colQ e) =
          List.range' 0 (3 * e) ++ [3 * e, 3 * e + 1, 3 * e + 2, 3 * e + 3,
            3 * e + 4, 3 * e + 5] := by
        have hq : colQ e = 3 * e + 6 := by unfold colQ; ring
        rw [hq, ← List.range_eq_range'.symm]
        have ha := @List.range'_append 0 (3 * e) 6 1
        simpa [List.range'_succ] using ha.symm
      simp only [pairs, List.range'_succ, bitEncode_eq_flatMap, List.flatMap_cons, hQ,
        List.flatMap_append, List.flatMap_nil, List.append_nil, Nat.mul_zero,
        List.reverse_append, List.append_assoc]
    refine (runs_eq_acc hcomb hacc).mono ?_
    have hle : vc * (6 * colQ e) ≤ 3 * n * (6 * colQ e) := Nat.mul_le_mul_right _ (by omega)
    have hQe : 3 * e + 6 = colQ e := by unfold colQ; ring
    have he1 : e + 6 ≤ colQ e + 1 := by omega
    have hS : vc * (6 * colQ e) + 6 * colQ e + 20 ≤
        3 * n * (6 * colQ e) + 6 * colQ e + 20 := by omega
    have hmul : e * (vc * (6 * colQ e) + 6 * colQ e + 20) ≤
        colQ e * (3 * n * (6 * colQ e) + 6 * colQ e + 20) := Nat.mul_le_mul (by omega) hS
    have hre : e * (31000000 * (vc * (6 * colQ e) + 6 * colQ e + 20)) =
        31000000 * (e * (vc * (6 * colQ e) + 6 * colQ e + 20)) := by ring
    have h65 : (rem + 1) * (65000000 * (colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20)) =
        rem * (65000000 * (colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20)) +
        65000000 * (colQ e * (3 * n * (6 * colQ e) + 6 * colQ e + 20)) +
        65000000 * (3 * n * (6 * colQ e) + 6 * colQ e + 20) := by ring
    simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.zero_add, Nat.one_mul]
    rw [hre, h65]
    omega

private theorem phase2b_run (n e : ℕ) (inp acc out : List Bool) :
    let M := n + e + 1
    Runs dcjCode (500000000000 * M ^ 4)
      .p2b_init (baseR n e) inp acc out
      .p2c_init1 (baseR n e) inp ((bitEncode (torusMainExtList n e)).reverse ++ acc) out := by
  intro M
  have r1 := runs_addMul (code := dcjCode) (p := .p2b_init) rfl (baseR n e) inp acc out
  have hR1 : update (baseR n e) .rC1 (baseR n e .rC1 + 3 * baseR n e .rN) =
      update (update (baseR n e) .rC1 (3 * n)) .rC3 (0 * (6 * colQ e)) := by
    funext r; cases r <;> simp [baseR]
  have r2 := p2b_vc_loop_run n e inp out (3 * n) 0 (by omega) acc
  have htor : (List.range' 0 (3 * n)).flatMap (fun vc =>
      (List.range (colQ e)).flatMap (torusBList e vc)) = torusMainExtList n e := by
    rw [List.range_eq_range'.symm]
    unfold torusMainExtList torusBList torusCellList
    have hsplit : ∀ m, (List.range (3 * m)).flatMap (fun vc =>
        (List.range (colQ e)).flatMap fun b => (List.range 6).flatMap fun a =>
          torusCellList e vc b a) =
        (List.range m).flatMap fun v => (List.range 3).flatMap fun c =>
          (List.range (colQ e)).flatMap fun b => (List.range 6).flatMap fun a =>
            torusCellList e (v * 3 + c) b a := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hr3 : List.range (3 * (m + 1)) =
            List.range (3 * m) ++ [3 * m, 3 * m + 1, 3 * m + 2] := by
          rw [show 3 * (m + 1) = 3 * m + 3 by omega, List.range_add]
          simp [List.range_succ]
        rw [hr3, List.flatMap_append, List.range_succ (n := m), List.flatMap_append, ih]
        have h3 : List.range 3 = [0, 1, 2] := by decide
        simp [h3, Nat.mul_comm]
    simpa [torusCellList, torusIdx] using hsplit n
  rw [htor] at r2
  refine ((runs_eq_dst r1 hR1).trans r2).mono ?_
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hQ : colQ e ≤ 6 * M := by unfold colQ; dsimp [M]; omega
  have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM14 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) M
  have hM0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  have hQn : colQ e * n ≤ 6 * M * M := Nat.mul_le_mul hQ (by dsimp [M]; omega)
  have hQ2n : (colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20) ≤
      (7 * M) * (108 * M ^ 2 + 56 * M) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  have hnQ : (3 * n) * ((colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20)) ≤
      (3 * M) * ((7 * M) * (108 * M ^ 2 + 56 * M)) :=
    Nat.mul_le_mul (by dsimp [M]; omega) hQ2n
  have h35 : (3 * M) * ((7 * M) * (108 * M ^ 2 + 56 * M)) ≤ 3500 * M ^ 4 := by
    have hA : 108 * M ^ 2 + 56 * M ≤ 164 * M ^ 2 := by nlinarith
    have hB := Nat.mul_le_mul_left (7 * M) hA
    have hC := Nat.mul_le_mul_left (3 * M) hB
    nlinarith
  have hre : 3 * n * (65000000 * (colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20)) =
      65000000 * ((3 * n) * ((colQ e + 1) * (3 * n * (6 * colQ e) + 6 * colQ e + 20))) := by ring
  have h18 : 3 * n * (6 * colQ e) = 18 * (colQ e * n) := by ring
  have hM2' : 6 * M * M = 6 * M ^ 2 := by ring
  have hnM : n ≤ M := by dsimp [M]; omega
  simp only [baseR]
  rw [hre, h18]
  linarith

-- ### Phase 2c: `g3ExtList n e`

private theorem g3Idx_formula (n e v : ℕ) (p : Fin 3 × Fin 4 × Fin 6) :
    g3Idx n e v p.1.val p.2.1.val =
      (if p.2.1.val < 3 then 18 * colQ e * v + p.2.1.val * (6 * colQ e) + 18 * e
       else 18 * colQ e * n + 3 * v) + g3VertOff p := by
  unfold g3Idx g3VertOff torusIdx clauseIdx
  by_cases h : p.2.1.val < 3
  · simp only [h, ↓reduceIte]
    have hl := p.1.isLt
    match hl' : p.1.val with
    | 0 => simp; ring
    | 1 => simp; ring
    | 2 => simp; ring
    | k + 3 => omega
  · simp only [h, ↓reduceIte]

private theorem p2c_step_run (n e rem v : ℕ) (inp acc out : List Bool) :
    ∀ k : ℕ, (hk : k ≤ 45) →
      let R := update (update (update (baseR n e) .rC1 rem) .rC3 (18 * colQ e * v))
        .rU (18 * colQ e * n + 3 * v)
      let pairs := (g3Pairs.drop k).map fun pr =>
        portPair (g3Idx n e v pr.1.1.val pr.1.2.1.val) pr.1.2.2
          (g3Idx n e v pr.2.1.val pr.2.2.1.val) pr.2.2.2
      Runs dcjCode ((45 - k) * (100000 * (18 * colQ e * (v + n + 1) + 3 * v + 10)))
        (if h : k < 45 then .p2c_x1 ⟨k, h⟩ else .p2c_inc1) R inp acc out
        .p2c_inc1 R inp ((bitEncode pairs).reverse ++ acc) out := by
  intro k
  induction hm : 45 - k generalizing k acc with
  | zero =>
    intro hk R pairs
    have hk45 : k = 45 := by omega
    subst hk45
    have hp : pairs = [] := by
      dsimp [pairs]; rw [List.drop_eq_nil_of_le (by rw [g3Pairs_length])]; rfl
    simp only [Nat.lt_irrefl, ↓reduceDIte, hp, bitEncode_eq_flatMap, List.flatMap_nil,
      List.reverse_nil,
      List.nil_append]
    exact (Runs.refl _ _ _ _ _).mono (by omega)
  | succ d ih =>
    intro hk R pairs
    have hlt : k < 45 := by omega
    simp only [hlt, ↓reduceDIte]
    let kf : Fin 45 := ⟨k, hlt⟩
    let pr := g3Pairs[k]'(by rw [g3Pairs_length]; exact hlt)
    let vxBase := if pr.1.2.1.val < 3 then 18 * colQ e * v + pr.1.2.1.val * (6 * colQ e) + 18 * e
      else 18 * colQ e * n + 3 * v
    let vyBase := if pr.2.2.1.val < 3 then 18 * colQ e * v + pr.2.2.1.val * (6 * colQ e) + 18 * e
      else 18 * colQ e * n + 3 * v
    have hx : Runs dcjCode (10 * (18 * colQ e * (v + n + 1) + 3 * v + 10))
        (.p2c_x1 kf) R inp acc out (.p2c_y1 kf) (update R .rX vxBase) inp acc out := by
      by_cases h1 : pr.1.2.1.val < 3
      · have hc1 : dcjCode (.p2c_x1 kf) = .addMul .rX .rC3 1 (by decide) (.p2c_x2 kf) := by
          simp [dcjCode, pr, kf, h1]
        have hraw := ((runs_addMul hc1 R inp acc out).trans
          (runs_addMul (code := dcjCode) (p := .p2c_x2 kf) rfl _ inp acc out)).trans
          (runs_addMul (code := dcjCode) (p := .p2c_x3 kf) rfl _ inp acc out)
        refine (runs_eq_dst hraw
          (by funext r; cases r <;> simp [R, baseR, vxBase, h1, pr, kf])).mono ?_
        have hQe : e ≤ colQ e := by unfold colQ; omega
        simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
        nlinarith
      · have hc1 : dcjCode (.p2c_x1 kf) = .addMul .rX .rU 1 (by decide) (.p2c_y1 kf) := by
          simp [dcjCode, pr, kf, h1]
        have r1 := runs_addMul hc1 R inp acc out
        refine (runs_eq_dst r1 (by funext r; cases r <;> simp [R, baseR, vxBase, h1])).mono ?_
        simp only [R, update_self]
        nlinarith
    have hy : Runs dcjCode (10 * (18 * colQ e * (v + n + 1) + 3 * v + 10))
        (.p2c_y1 kf) (update R .rX vxBase) inp acc out
        (.p2c_emit kf) (update (update R .rX vxBase) .rY vyBase) inp acc out := by
      by_cases h2 : pr.2.2.1.val < 3
      · have hc1 : dcjCode (.p2c_y1 kf) = .addMul .rY .rC3 1 (by decide) (.p2c_y2 kf) := by
          simp [dcjCode, pr, kf, h2]
        have hraw := ((runs_addMul hc1 (update R .rX vxBase) inp acc out).trans
          (runs_addMul (code := dcjCode) (p := .p2c_y2 kf) rfl _ inp acc out)).trans
          (runs_addMul (code := dcjCode) (p := .p2c_y3 kf) rfl _ inp acc out)
        refine (runs_eq_dst hraw
          (by funext r; cases r <;> simp [R, baseR, vyBase, h2, pr, kf])).mono ?_
        have hQe : e ≤ colQ e := by unfold colQ; omega
        simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
        nlinarith
      · have hc1 : dcjCode (.p2c_y1 kf) = .addMul .rY .rU 1 (by decide) (.p2c_emit kf) := by
          simp [dcjCode, pr, kf, h2]
        have r1 := runs_addMul hc1 (update R .rX vxBase) inp acc out
        refine (runs_eq_dst r1 (by funext r; cases r <;> simp [R, baseR, vyBase, h2])).mono ?_
        simp only [R, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
        nlinarith
    have re := runs_emitPair (code := dcjCode) (p := .p2c_emit kf) rfl
      (update (update R .rX vxBase) .rY vyBase) inp acc out
    have hRe : update (update (update (update R .rX vxBase) .rY vyBase) .rX 0) .rY 0 = R := by
      funext r; cases r <;> simp [R, baseR]
    let ep := portPair (g3Idx n e v pr.1.1.val pr.1.2.1.val) pr.1.2.2
      (g3Idx n e v pr.2.1.val pr.2.2.1.val) pr.2.2.2
    have hpe : (60 * vxBase + (60 * g3VertOff pr.1 + (outPort pr.1.2.2).val),
        60 * vyBase + (60 * g3VertOff pr.2 + (inPort pr.2.2.2).val)) = ep := by
      unfold ep portPair
      rw [g3Idx_formula n e v pr.1, g3Idx_formula n e v pr.2]
      dsimp only [vxBase, vyBase]; congr 1 <;> ring
    have he := runs_eq_dst ((hx.trans hy).trans re) hRe
    simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, pr, kf, hpe] at he
    have hrec := ih ((delimit (bitEncode ep)).reverse ++ acc) (k + 1) (by omega) (by omega)
    have hdrop : g3Pairs.drop k = pr :: g3Pairs.drop (k + 1) :=
      List.drop_eq_getElem_cons (by rw [g3Pairs_length]; exact hlt)
    have hacc : (bitEncode ((g3Pairs.drop (k + 1)).map fun pr =>
        portPair (g3Idx n e v pr.1.1.val pr.1.2.1.val) pr.1.2.2
          (g3Idx n e v pr.2.1.val pr.2.2.1.val) pr.2.2.2)).reverse ++
        ((delimit (bitEncode ep)).reverse ++ acc) = (bitEncode pairs).reverse ++ acc := by
      have hp' : pairs = ep :: (g3Pairs.drop (k + 1)).map fun pr =>
          portPair (g3Idx n e v pr.1.1.val pr.1.2.1.val) pr.1.2.2
            (g3Idx n e v pr.2.1.val pr.2.2.1.val) pr.2.2.2 := by
        dsimp [pairs]; rw [hdrop]; rfl
      rw [hp', bitEncode_cons, rev_bitEncode_append]
    refine (runs_eq_acc (he.trans hrec) hacc).mono ?_
    have hQe : 3 * e + 6 = colQ e := by unfold colQ; ring
    have hvx : vxBase ≤ 18 * colQ e * (v + n + 1) + 3 * v := by
      dsimp [vxBase]; split_ifs with h1 <;> nlinarith [pr.1.2.1.isLt]
    have hvy : vyBase ≤ 18 * colQ e * (v + n + 1) + 3 * v := by
      dsimp [vyBase]; split_ifs with h2 <;> nlinarith [pr.2.2.1.isLt]
    have ho1 : g3VertOff pr.1 ≤ 7 := by
      unfold g3VertOff; split_ifs <;> have := pr.1.1.isLt <;> omega
    have ho2 : g3VertOff pr.2 ≤ 7 := by
      unfold g3VertOff; split_ifs <;> have := pr.2.1.isLt <;> omega
    have hp1 := (outPort pr.1.2.2).isLt
    have hp2 := (inPort pr.2.2.2).isLt
    nlinarith

private theorem p2c_loop_run (n e : ℕ) (inp out : List Bool) :
    ∀ rem v (_hv : v + rem = n) (acc : List Bool),
      let R := update (update (update (baseR n e) .rC1 rem) .rC3 (18 * colQ e * v))
        .rU (18 * colQ e * n + 3 * v)
      let pairs := (List.range' v rem).flatMap fun v' =>
        g3Pairs.map fun pr =>
          portPair (g3Idx n e v' pr.1.1.val pr.1.2.1.val) pr.1.2.2
            (g3Idx n e v' pr.2.1.val pr.2.2.1.val) pr.2.2.2
      Runs dcjCode (rem * (5000000 * (18 * colQ e * (2 * n + 1) + 3 * n + 10)) +
          36 * colQ e * n + 6 * n + 20)
        .p2c_dec R inp acc out .p2d_loop (baseR n e) inp
        ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro v hv acc R pairs
    have h123 := runs_toR
      (((runs_dec_zero (code := dcjCode) (p := .p2c_dec) rfl R (by simp [R]) inp acc out).trans
        (runs_clear (code := dcjCode) (p := .p2c_clr1) rfl _ inp acc out)).trans
        (runs_clear (code := dcjCode) (p := .p2c_clr2) rfl _ inp acc out)) (baseR n e)
      (by funext r; cases r <;> simp [R, baseR])
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    refine h123.mono ?_
    have hv' : v ≤ n := by omega
    simp only [R, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    nlinarith
  | succ rem ih =>
    intro v _hv acc R pairs
    have r1 := runs_dec_pos (code := dcjCode) (p := .p2c_dec) rfl R rem (by simp [R]) inp acc out
    have hR1 : update R .rC1 rem =
        update (update (update (baseR n e) .rC1 rem) .rC3 (18 * colQ e * v))
          .rU (18 * colQ e * n + 3 * v) := by
      funext r; cases r <;> simp [R]
    have r2 := p2c_step_run n e rem v inp acc out 0 (by omega)
    simp only [show (0 : ℕ) < 45 by decide, ↓reduceDIte, List.drop_zero, Nat.sub_zero] at r2
    let p0 := g3Pairs.map fun pr =>
      portPair (g3Idx n e v pr.1.1.val pr.1.2.1.val) pr.1.2.2
        (g3Idx n e v pr.2.1.val pr.2.2.1.val) pr.2.2.2
    have h34 := runs_toR
      ((runs_addMul (code := dcjCode) (p := .p2c_inc1) rfl
        (update (update (update (baseR n e) .rC1 rem) .rC3 (18 * colQ e * v))
          .rU (18 * colQ e * n + 3 * v)) inp ((bitEncode p0).reverse ++ acc) out).trans
        (runs_addConst (code := dcjCode) (p := .p2c_inc2) rfl _ inp
          ((bitEncode p0).reverse ++ acc) out))
      (update (update (update (baseR n e) .rC1 rem) .rC3 (18 * colQ e * (v + 1)))
        .rU (18 * colQ e * n + 3 * (v + 1)))
      (by funext r; cases r <;> simp [baseR] <;> ring)
    have r5 := ih (v + 1) (by omega) ((bitEncode p0).reverse ++ acc)
    have hcomb := (((runs_eq_dst r1 hR1).trans r2).trans (h34.trans r5))
    have hacc : (bitEncode ((List.range' (v + 1) rem).flatMap fun v' =>
          g3Pairs.map fun pr => portPair (g3Idx n e v' pr.1.1.val pr.1.2.1.val) pr.1.2.2
            (g3Idx n e v' pr.2.1.val pr.2.2.1.val) pr.2.2.2)).reverse ++
        ((bitEncode p0).reverse ++ acc) = (bitEncode pairs).reverse ++ acc := by
      simp only [rev_bitEncode_append, bitEncode_eq_flatMap, ← List.flatMap_append]
      simp [pairs, p0, List.range'_succ]
    refine (runs_eq_acc hcomb hacc).mono ?_
    have hv' : v ≤ n := by omega
    simp only [baseR, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    nlinarith

private theorem phase2c_run (n e : ℕ) (inp acc out : List Bool) :
    let M := n + e + 1
    Runs dcjCode (5000000000 * M ^ 4)
      .p2c_init1 (baseR n e) inp acc out
      .p2d_loop (baseR n e) inp ((bitEncode (g3ExtList n e)).reverse ++ acc) out := by
  intro M
  have r12 := runs_toR
    ((runs_addMul (code := dcjCode) (p := .p2c_init1) rfl (baseR n e) inp acc out).trans
      (runs_addMul (code := dcjCode) (p := .p2c_init2) rfl _ inp acc out))
    (update (update (update (baseR n e) .rC1 n) .rC3 (18 * colQ e * 0))
      .rU (18 * colQ e * n + 3 * 0))
    (by funext r; cases r <;> simp [baseR])
  have r3 := p2c_loop_run n e inp out n 0 (by omega) acc
  have hg3 : (List.range' 0 n).flatMap (fun v' =>
      g3Pairs.map fun pr => portPair (g3Idx n e v' pr.1.1.val pr.1.2.1.val) pr.1.2.2
        (g3Idx n e v' pr.2.1.val pr.2.2.1.val) pr.2.2.2) = g3ExtList n e := by
    rw [List.range_eq_range'.symm]
    unfold g3ExtList g3Pairs
    apply congrArg (List.flatMap · (List.range n))
    funext v
    simp only [List.map_append, List.map_map]
    rfl
  rw [hg3] at r3
  refine (r12.trans r3).mono ?_
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hQ : colQ e ≤ 6 * M := by unfold colQ; dsimp [M]; omega
  have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM3 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM14 : M ≤ M ^ 4 := Nat.le_self_pow (by decide) M
  have hM0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  have hQn : colQ e * (2 * n + 1) ≤ (6 * M) * (3 * M) :=
    Nat.mul_le_mul hQ (by dsimp [M]; omega)
  have hQn' : 18 * colQ e * (2 * n + 1) ≤ 324 * M ^ 2 := by
    rw [Nat.mul_assoc]; linarith
  have hMQ : n * (18 * colQ e * (2 * n + 1) + 3 * n + 10) ≤ M * (324 * M ^ 2 + 13 * M) :=
    Nat.mul_le_mul (by dsimp [M]; omega) (by dsimp [M] at *; omega)
  have h340 : M * (324 * M ^ 2 + 13 * M) ≤ 340 * M ^ 4 := by
    have h1 : 324 * M ^ 2 + 13 * M ≤ 337 * M ^ 2 := by nlinarith
    have h2 := Nat.mul_le_mul_left M h1
    nlinarith
  have hre : n * (5000000 * (18 * colQ e * (2 * n + 1) + 3 * n + 10)) =
      5000000 * (n * (18 * colQ e * (2 * n + 1) + 3 * n + 10)) := by ring
  have hQen : colQ e * n ≤ 6 * M * M := Nat.mul_le_mul hQ (by dsimp [M]; omega)
  have hM2' : 6 * M * M = 6 * M ^ 2 := by ring
  have h36 : 36 * colQ e * n = 36 * (colQ e * n) := by ring
  have h18 : 18 * colQ e * n = 18 * (colQ e * n) := by ring
  have hnM : n ≤ M := by dsimp [M]; omega
  simp only [baseR, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  rw [hre, h36, h18]
  linarith

-- ### Phase 2d: `g2ExtList n es`

private def g2ExtListFrom (n e j : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (u, v) :: rest => g2EdgeExtList n e j u v ++ g2ExtListFrom n e (j + 1) rest

private theorem g2ExtList_eq_from (n : ℕ) (es : List (ℕ × ℕ)) :
    g2ExtList n es = g2ExtListFrom n es.length 0 es := by
  have hgen : ∀ (e j : ℕ) (xs : List (ℕ × ℕ)),
      ((List.range xs.length).flatMap fun i =>
        match xs[i]? with | some (u, v) => g2EdgeExtList n e (j + i) u v | none => []) =
      g2ExtListFrom n e j xs := by
    intro e j xs
    induction xs generalizing j with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨u, v⟩ := p
      simp only [List.length_cons, g2ExtListFrom]
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
      congr 1
      have := ih (j + 1)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  have h0 := hgen es.length 0 es
  simp only [Nat.zero_add] at h0
  exact h0

private theorem p2d_b1_loop (n e u v j : ℕ) (inp acc out : List Bool) :
    ∀ rem k,
      let R := update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
        .rC2 rem) .rB1 (18 * colQ e * k + 18 * j)
      Runs dcjCode (rem * (36 * colQ e + 3) + 1)
        .p2d_b1Dec R inp acc out .p2d_b2Init
        (update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
          .rC2 0) .rB1 (18 * colQ e * (k + rem) + 18 * j)) inp acc out := by
  intro rem
  induction rem with
  | zero =>
    intro k R
    exact (runs_dec_zero (code := dcjCode) (p := .p2d_b1Dec) rfl R (by simp [R]) inp acc out).mono
      (by omega)
  | succ rem ih =>
    intro k R
    have h12 := runs_toR
      ((runs_dec_pos (code := dcjCode) (p := .p2d_b1Dec) rfl R rem (by simp [R]) inp acc out).trans
        (runs_addMul (code := dcjCode) (p := .p2d_b1Add) rfl _ inp acc out))
      (update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
        .rC2 rem) .rB1 (18 * colQ e * (k + 1) + 18 * j))
      (by funext r; cases r <;> simp [R, baseR]; ring)
    have r3 := ih (k + 1)
    have hR' : update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
          .rC2 0) .rB1 (18 * colQ e * (k + 1 + rem) + 18 * j) =
        update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
          .rC2 0) .rB1 (18 * colQ e * (k + (rem + 1)) + 18 * j) := by
      congr 1; ring
    refine (runs_eq_dst (h12.trans r3) hR').mono ?_
    simp only [R, baseR, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    nlinarith

private theorem p2d_b2_loop (n e u v j : ℕ) (inp acc out : List Bool) :
    ∀ rem k,
      let R := update (update (update (update (update (update (baseR n e) .rU u) .rW v)
        .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rC2 rem) .rB2 (18 * colQ e * k + 18 * j)
      Runs dcjCode (rem * (36 * colQ e + 3) + 1)
        .p2d_b2Dec R inp acc out (.p2d_p1 0 0)
        (update (update (update (update (update (update (baseR n e) .rU u) .rW v)
          .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rC2 0)
          .rB2 (18 * colQ e * (k + rem) + 18 * j)) inp acc out := by
  intro rem
  induction rem with
  | zero =>
    intro k R
    exact (runs_dec_zero (code := dcjCode) (p := .p2d_b2Dec) rfl R (by simp [R]) inp acc out).mono
      (by omega)
  | succ rem ih =>
    intro k R
    have h12 := runs_toR
      ((runs_dec_pos (code := dcjCode) (p := .p2d_b2Dec) rfl R rem (by simp [R]) inp acc out).trans
        (runs_addMul (code := dcjCode) (p := .p2d_b2Add) rfl _ inp acc out))
      (update (update (update (update (update (update (baseR n e) .rU u) .rW v)
        .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rC2 rem)
        .rB2 (18 * colQ e * (k + 1) + 18 * j))
      (by funext r; cases r <;> simp [R, baseR]; ring)
    have r3 := ih (k + 1)
    have hR' : update (update (update (update (update (update (baseR n e) .rU u) .rW v)
          .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rC2 0)
          .rB2 (18 * colQ e * (k + 1 + rem) + 18 * j) =
        update (update (update (update (update (update (baseR n e) .rU u) .rW v)
          .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rC2 0)
          .rB2 (18 * colQ e * (k + (rem + 1)) + 18 * j) := by
      congr 1; ring
    refine (runs_eq_dst (h12.trans r3) hR').mono ?_
    simp only [R, baseR, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    nlinarith

private theorem p2d_pair_step (n e u v j : ℕ) (c : Fin 3) (m : Fin 6) (inp acc out : List Bool) :
    let uB := 18 * colQ e * u + 18 * j
    let vB := 18 * colQ e * v + 18 * j
    let R := update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
      .rB1 uB) .rB2 vB
    let sp := g2PairSpec m
    let pair := portPair ((if sp.1 then vB else uB) + c.val * (6 * colQ e) + sp.2.1) 3
      ((if sp.2.2.1 then vB else uB) + c.val * (6 * colQ e) + sp.2.2.2) 3
    Runs dcjCode (100000 * (uB + vB + 18 * colQ e + 20))
      (.p2d_p1 c m) R inp acc out (p2dNextP c m) R inp
      ((delimit (bitEncode pair)).reverse ++ acc) out := by
  intro uB vB R sp pair
  have r1 : Runs dcjCode (2 * (uB + vB) + 2) (.p2d_p1 c m) R inp acc out
      (.p2d_p2 c m) (update R .rX (if sp.1 then vB else uB)) inp acc out := by
    cases h1 : sp.1 with
    | false =>
      have hc1 : dcjCode (.p2d_p1 c m) = .addMul .rX .rB1 1 (by decide) (.p2d_p2 c m) := by
        simp [dcjCode, sp, h1]
      exact (runs_toR (runs_addMul hc1 R inp acc out) (update R .rX uB)
        (by funext r; cases r <;> simp [R, baseR])).mono (by simp [R])
    | true =>
      have hc1 : dcjCode (.p2d_p1 c m) = .addMul .rX .rB2 1 (by decide) (.p2d_p2 c m) := by
        simp [dcjCode, sp, h1]
      exact (runs_toR (runs_addMul hc1 R inp acc out) (update R .rX vB)
        (by funext r; cases r <;> simp [R, baseR])).mono (by simp [R])
  have r2 := runs_toR
    (runs_addMul (code := dcjCode) (p := .p2d_p2 c m) rfl
      (update R .rX (if sp.1 then vB else uB)) inp acc out)
    (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e)))
    (by funext r; cases r <;> simp [R, baseR])
  have r3 : Runs dcjCode (2 * (uB + vB) + 2) (.p2d_p3 c m)
      (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) inp acc out
      (.p2d_p4 c m)
      (update (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) .rY
        (if sp.2.2.1 then vB else uB)) inp acc out := by
    cases h2 : sp.2.2.1 with
    | false =>
      have hc3 : dcjCode (.p2d_p3 c m) = .addMul .rY .rB1 1 (by decide) (.p2d_p4 c m) := by
        simp [dcjCode, sp, h2]
      exact (runs_toR
        (runs_addMul hc3 (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e)))
          inp acc out)
        (update (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) .rY uB)
        (by funext r; cases r <;> simp [R, baseR])).mono (by simp [R])
    | true =>
      have hc3 : dcjCode (.p2d_p3 c m) = .addMul .rY .rB2 1 (by decide) (.p2d_p4 c m) := by
        simp [dcjCode, sp, h2]
      exact (runs_toR
        (runs_addMul hc3 (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e)))
          inp acc out)
        (update (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) .rY vB)
        (by funext r; cases r <;> simp [R, baseR])).mono (by simp [R])
  have r4 := runs_toR
    (runs_addMul (code := dcjCode) (p := .p2d_p4 c m) rfl
      (update (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) .rY
        (if sp.2.2.1 then vB else uB)) inp acc out)
    (update (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) .rY
      ((if sp.2.2.1 then vB else uB) + c.val * (6 * colQ e)))
    (by funext r; cases r <;> simp [R, baseR])
  have r5 := runs_emitPair (code := dcjCode) (p := .p2d_pEmit c m) rfl
    (update (update R .rX ((if sp.1 then vB else uB) + c.val * (6 * colQ e))) .rY
      ((if sp.2.2.1 then vB else uB) + c.val * (6 * colQ e))) inp acc out
  have hcomb := runs_toR ((((r1.trans r2).trans r3).trans r4).trans r5) R
    (by funext r; cases r <;> simp [R, baseR])
  have hp : (60 * ((if sp.1 then vB else uB) + c.val * (6 * colQ e)) +
        (60 * sp.2.1 + (outPort 3).val),
      60 * ((if sp.2.2.1 then vB else uB) + c.val * (6 * colQ e)) +
        (60 * sp.2.2.2 + (inPort 3).val)) = pair := by
    unfold pair portPair; congr 1 <;> ring
  simp only [update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, sp, hp] at hcomb
  refine hcomb.mono ?_
  have hc := c.isLt
  have hs1 : sp.2.1 ≤ 10 := by fin_cases m <;> decide
  have hs2 : sp.2.2.2 ≤ 10 := by fin_cases m <;> decide
  have hp1 := (outPort 3).isLt
  have hp2 := (inPort 3).isLt
  have hb1 : (if sp.1 then vB else uB) ≤ uB + vB := by split_ifs <;> omega
  have hb2 : (if sp.2.2.1 then vB else uB) ≤ uB + vB := by split_ifs <;> omega
  simp only [R, baseR, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  nlinarith

private theorem p2d_pairs_all (n e u v j : ℕ) (inp acc out : List Bool) :
    let uB := 18 * colQ e * u + 18 * j
    let vB := 18 * colQ e * v + 18 * j
    let R := update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
      .rB1 uB) .rB2 vB
    let pairs := (List.range 3).flatMap fun c =>
      let x0 := torusIdx e u c 3 (3 * j)
      let y0 := torusIdx e u c 4 (3 * j)
      let z0 := torusIdx e u c 4 (3 * j + 1)
      let x1 := torusIdx e v c 3 (3 * j)
      let y1 := torusIdx e v c 4 (3 * j)
      let z1 := torusIdx e v c 4 (3 * j + 1)
      [portPair x0 3 y1 3, portPair y1 3 z0 3, portPair z0 3 x1 3,
       portPair x1 3 y0 3, portPair y0 3 z1 3, portPair z1 3 x0 3]
    Runs dcjCode (1800000 * (uB + vB + 18 * colQ e + 20))
      (.p2d_p1 0 0) R inp acc out .p2d_wClrB1 R inp ((bitEncode pairs).reverse ++ acc) out := by
  intro uB vB R pairs
  have h1c : ∀ c : Fin 3, ∀ acc',
      let cPairs :=
        let x0 := torusIdx e u c.val 3 (3 * j)
        let y0 := torusIdx e u c.val 4 (3 * j)
        let z0 := torusIdx e u c.val 4 (3 * j + 1)
        let x1 := torusIdx e v c.val 3 (3 * j)
        let y1 := torusIdx e v c.val 4 (3 * j)
        let z1 := torusIdx e v c.val 4 (3 * j + 1)
        [portPair x0 3 y1 3, portPair y1 3 z0 3, portPair z0 3 x1 3,
         portPair x1 3 y0 3, portPair y0 3 z1 3, portPair z1 3 x0 3]
      Runs dcjCode (600000 * (uB + vB + 18 * colQ e + 20))
        (.p2d_p1 c 0) R inp acc' out (p2dNextP c 5) R inp
        ((bitEncode cPairs).reverse ++ acc') out := by
    intro c acc' cPairs
    have hcomb := (((((p2d_pair_step n e u v j c 0 inp acc' out).trans
      (p2d_pair_step n e u v j c 1 inp _ out)).trans
      (p2d_pair_step n e u v j c 2 inp _ out)).trans
      (p2d_pair_step n e u v j c 3 inp _ out)).trans
      (p2d_pair_step n e u v j c 4 inp _ out)).trans
      (p2d_pair_step n e u v j c 5 inp _ out)
    have hidx : ∀ x a δ, (18 * colQ e * x + 18 * j) + c.val * (6 * colQ e) + (6 * δ + a) =
        torusIdx e x c.val a (3 * j + δ) := by
      intro x a δ; unfold torusIdx; ring
    have hx0 := hidx u 3 0; have hy0 := hidx u 4 0; have hz0 := hidx u 4 1
    have hx1 := hidx v 3 0; have hy1 := hidx v 4 0; have hz1 := hidx v 4 1
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hx0 hy0 hx1 hy1
    refine (runs_toAcc hcomb ((bitEncode cPairs).reverse ++ acc') (by
      simp only [g2PairSpec, cPairs, Bool.false_eq_true, ↓reduceIte,
        hx0, hy0, hz0, hx1, hy1, hz1, bitEncode_eq_flatMap, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.reverse_append, List.append_assoc])).mono (by omega)
  have hcomb := ((h1c 0 acc).trans (h1c 1 _)).trans (h1c 2 _)
  have h3 : List.range 3 = [0, 1, 2] := by decide
  refine (runs_toAcc hcomb ((bitEncode pairs).reverse ++ acc) (by
    simp only [pairs, h3, Fin.val_zero, Fin.val_one, Fin.val_two, bitEncode_eq_flatMap,
      List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil,
      List.reverse_append, List.append_assoc])).mono (by omega)

private theorem p2d_wloop_step (n e u v j rem w : ℕ) (c : Fin 3) (m : Fin 3)
    (inp acc out : List Bool) :
    let wB := 18 * colQ e * w + 18 * j
    let R := update (update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
      .rC1 rem) .rC2 w) .rB1 wB
    let off := g2LoopOff m
    let pair := portPair (wB + c.val * (6 * colQ e) + off) 3
      (wB + c.val * (6 * colQ e) + off) 3
    Runs dcjCode (100000 * (wB + 18 * colQ e + 20))
      (.p2d_wl1 c m) R inp acc out (p2dNextWL c m) R inp
      ((delimit (bitEncode pair)).reverse ++ acc) out := by
  intro wB R off pair
  have hcomb := runs_toR
    (((((runs_addMul (code := dcjCode) (p := .p2d_wl1 c m) rfl R inp acc out).trans
      (runs_addMul (code := dcjCode) (p := .p2d_wl2 c m) rfl _ inp acc out)).trans
      (runs_addMul (code := dcjCode) (p := .p2d_wl3 c m) rfl _ inp acc out)).trans
      (runs_addMul (code := dcjCode) (p := .p2d_wl4 c m) rfl _ inp acc out)).trans
      (runs_emitPair (code := dcjCode) (p := .p2d_wlEmit c m) rfl _ inp acc out)) R
    (by funext r; cases r <;> simp [R, baseR])
  have hp : (60 * (wB + c.val * (6 * colQ e)) + (60 * off + (outPort 3).val),
      60 * (wB + c.val * (6 * colQ e)) + (60 * off + (inPort 3).val)) = pair := by
    unfold pair portPair; congr 1 <;> ring
  simp only [R, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    Nat.zero_add, Nat.one_mul, off, hp] at hcomb
  refine hcomb.mono ?_
  have hc := c.isLt
  have ho : off ≤ 10 := by fin_cases m <;> decide
  have hp1 := (outPort 3).isLt
  have hp2 := (inPort 3).isLt
  nlinarith

private theorem p2d_w_loop (n e u v j : ℕ) (inp out : List Bool) :
    ∀ rem w (_hw : w + rem = n) (acc : List Bool),
      let wB := 18 * colQ e * w + 18 * j
      let R := update (update (update (update (update (update (baseR n e) .rU u) .rW v)
        .rJ (18 * j))
        .rC1 rem) .rC2 w) .rB1 wB
      let pairs := (List.range' w rem).flatMap fun w' =>
        if w' = u ∨ w' = v then []
        else (List.range 3).flatMap fun c =>
          let xw := torusIdx e w' c 3 (3 * j)
          let yw := torusIdx e w' c 4 (3 * j)
          let zw := torusIdx e w' c 4 (3 * j + 1)
          [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3]
      Runs dcjCode (rem * (1000000 * (18 * colQ e * (n + 1) + 18 * j + n + 20)) +
          u + v + 18 * colQ e * n + 18 * j + n + 20)
        .p2d_wDec R inp acc out .p2d_loop
        (update (baseR n e) .rJ (18 * (j + 1))) inp ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro w hw acc wB R pairs
    have h05 := runs_toR
      ((((((runs_dec_zero (code := dcjCode) (p := .p2d_wDec) rfl R (by simp [R]) inp acc out).trans
        (runs_clear (code := dcjCode) (p := .p2d_eClr1) rfl _ inp acc out)).trans
        (runs_clear (code := dcjCode) (p := .p2d_eClr2) rfl _ inp acc out)).trans
        (runs_clear (code := dcjCode) (p := .p2d_eClr3) rfl _ inp acc out)).trans
        (runs_clear (code := dcjCode) (p := .p2d_eClr4) rfl _ inp acc out)).trans
        (runs_addConst (code := dcjCode) (p := .p2d_eIncJ) rfl _ inp acc out))
      (update (baseR n e) .rJ (18 * (j + 1)))
      (by funext r; cases r <;> simp [R, baseR]; omega)
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    refine h05.mono ?_
    have hw' : w ≤ n := by omega
    simp only [R, wB, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    nlinarith
  | succ rem ih =>
    intro w _hw acc wB R pairs
    have rdec := runs_dec_pos (code := dcjCode) (p := .p2d_wDec) rfl R rem (by simp [R]) inp acc out
    let R' := update (update (update (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
      .rC1 rem) .rC2 w) .rB1 wB
    have hRd : update R .rC1 rem = R' := by funext r; cases r <;> simp [R, R']
    have rcmpU := runs_cmpEq (code := dcjCode) (p := .p2d_wCmpU) rfl R' inp acc out
    let wPairs := if w = u ∨ w = v then []
      else (List.range 3).flatMap fun c =>
        let xw := torusIdx e w c 3 (3 * j)
        let yw := torusIdx e w c 4 (3 * j)
        let zw := torusIdx e w c 4 (3 * j + 1)
        [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3]
    have hbody : Runs dcjCode (950000 * (wB + 18 * colQ e + w + 20))
        .p2d_wCmpU R' inp acc out .p2d_wNext1 R' inp ((bitEncode wPairs).reverse ++ acc) out := by
      by_cases hwu : w = u
      · have hcond : R' .rC2 = R' .rU := by simp [R', hwu]
        simp only [hcond, ↓reduceIte] at rcmpU
        have hp : wPairs = [] := by simp [wPairs, hwu]
        simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
        exact rcmpU.mono (by simp [R']; omega)
      · have hcond : R' .rC2 ≠ R' .rU := by simp [R', hwu]
        simp only [hcond, ↓reduceIte] at rcmpU
        have rcmpV := runs_cmpEq (code := dcjCode) (p := .p2d_wCmpV) rfl R' inp acc out
        by_cases hwv : w = v
        · have hcond2 : R' .rC2 = R' .rW := by simp [R', hwv]
          simp only [hcond2, ↓reduceIte] at rcmpV
          have hp : wPairs = [] := by simp [wPairs, hwv]
          simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
          exact (rcmpU.trans rcmpV).mono (by simp [R']; omega)
        · have hcond2 : R' .rC2 ≠ R' .rW := by simp [R', hwv]
          simp only [hcond2, ↓reduceIte] at rcmpV
          have h1c : ∀ c : Fin 3, ∀ acc',
              let xw := torusIdx e w c.val 3 (3 * j)
              let yw := torusIdx e w c.val 4 (3 * j)
              let zw := torusIdx e w c.val 4 (3 * j + 1)
              Runs dcjCode (300000 * (wB + 18 * colQ e + 20))
                (.p2d_wl1 c 0) R' inp acc' out (p2dNextWL c 2) R' inp
                ((bitEncode [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3]).reverse ++
                  acc') out := by
            intro c acc' xw yw zw
            have s012 := ((p2d_wloop_step n e u v j rem w c 0 inp acc' out).trans
              (p2d_wloop_step n e u v j rem w c 1 inp _ out)).trans
              (p2d_wloop_step n e u v j rem w c 2 inp _ out)
            have hidx : ∀ a δ, wB + c.val * (6 * colQ e) + (6 * δ + a) =
                torusIdx e w c.val a (3 * j + δ) := by
              intro a δ; unfold torusIdx; dsimp [wB]; ring
            have hx := hidx 3 0; have hy := hidx 4 0; have hz := hidx 4 1
            simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at hx hy
            exact (runs_toAcc s012
              ((bitEncode [portPair xw 3 xw 3, portPair yw 3 yw 3,
                portPair zw 3 zw 3]).reverse ++ acc')
              (by simp only [g2LoopOff, xw, yw, zw, hx, hy, hz, bitEncode_eq_flatMap,
                List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append,
                List.append_assoc, wB])).mono (by omega)
          have h012 := ((rcmpU.trans rcmpV).trans (h1c 0 acc)).trans ((h1c 1 _).trans (h1c 2 _))
          have h3 : List.range 3 = [0, 1, 2] := by decide
          refine (runs_toAcc h012 ((bitEncode wPairs).reverse ++ acc) (by
            simp only [wPairs, hwu, hwv, or_self, ↓reduceIte, h3, Fin.val_zero, Fin.val_one,
              Fin.val_two, bitEncode_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
              List.flatMap_append, List.append_nil, List.reverse_append,
              List.append_assoc])).mono ?_
          simp only [R', update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
          omega
    have rn12 := runs_toR
      ((runs_addConst (code := dcjCode) (p := .p2d_wNext1) rfl R' inp
        ((bitEncode wPairs).reverse ++ acc) out).trans
        (runs_addMul (code := dcjCode) (p := .p2d_wNext2) rfl _ inp
          ((bitEncode wPairs).reverse ++ acc) out))
      (update (update (update (update (update (update (baseR n e) .rU u) .rW v)
        .rJ (18 * j)) .rC1 rem) .rC2 (w + 1)) .rB1 (18 * colQ e * (w + 1) + 18 * j))
      (by funext r; cases r <;> simp [R', baseR, wB]; ring)
    have rrec := ih (w + 1) (by omega) ((bitEncode wPairs).reverse ++ acc)
    have hcomb := (((runs_eq_dst rdec hRd).trans hbody).trans rn12).trans rrec
    have hacc : (bitEncode ((List.range' (w + 1) rem).flatMap fun w' =>
          if w' = u ∨ w' = v then []
          else (List.range 3).flatMap fun c =>
            let xw := torusIdx e w' c 3 (3 * j)
            let yw := torusIdx e w' c 4 (3 * j)
            let zw := torusIdx e w' c 4 (3 * j + 1)
            [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3])).reverse ++
        ((bitEncode wPairs).reverse ++ acc) = (bitEncode pairs).reverse ++ acc := by
      simp only [rev_bitEncode_append, bitEncode_eq_flatMap, ← List.flatMap_append]
      simp [pairs, wPairs, List.range'_succ]
    refine (runs_eq_acc hcomb hacc).mono ?_
    have hw' : w ≤ n := by omega
    simp only [R', baseR, wB, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    nlinarith

private theorem phase2d_run (n e : ℕ) (out : List Bool) :
    ∀ (inp : List Bool) (j : ℕ) (acc : List Bool),
      let B := n + e + j + inp.length + 1
      match parseEdges inp with
      | some es =>
          Runs dcjCode (inp.length * (1000000000 * B ^ 3) + 100 * B)
            .p2d_loop (update (baseR n e) .rJ (18 * j)) inp acc out
            .p2_flush (baseR n e) [] ((bitEncode (g2ExtListFrom n e j es)).reverse ++ acc) out
      | none =>
          ∀ w g, ∃ w' T, RunLe (compileProg dcjCode) (inp.length * (1000000000 * B ^ 3) + 100 * B)
            ⟨some (.p2d_loop, .entry), w,
              cfg ⟨update (baseR n e) .rJ (18 * j), inp, acc, out, g⟩⟩
            ⟨some (.done, .entry), w', T⟩ ∧ T (.ss .O) = [] := by
  intro inp
  induction hlen : inp.length using Nat.strong_induction_on generalizing inp with
  | ind L ih =>
    intro j acc B
    let R0 := update (baseR n e) .rJ (18 * j)
    cases inp with
    | nil =>
      simp only [parseEdges]
      have r1 := runs_inpEmpty (code := dcjCode) (p := .p2d_loop) rfl R0 [] acc out
      simp only [List.isEmpty_nil, ↓reduceIte] at r1
      have r2 := runs_clear (code := dcjCode) (p := .p2d_clrJ) rfl R0 [] acc out
      have hR : update R0 .rJ 0 = baseR n e := by funext r; cases r <;> simp [R0, baseR]
      simp only [g2ExtListFrom, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
        List.nil_append]
      exact (runs_eq_dst (r1.trans r2) hR).mono (by simp [R0, B]; omega)
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have rEmp := runs_inpEmpty (code := dcjCode) (p := .p2d_loop) rfl R0 (b :: bs) acc out
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at rEmp
      cases h1 : (b :: bs).dropWhile id with
      | nil =>
        rw [parseEdges_drop_nil hne h1]
        intro w g
        obtain ⟨w1, g1, hr1⟩ := rEmp w g
        have hru := exec_rdUnary (code := dcjCode) (p := .p2d_rdU) rfl
          ⟨R0, b :: bs, acc, out, g1⟩ w1
        simp only [h1] at hru
        obtain ⟨w2, hr2⟩ := hru
        refine ⟨w2, _, (hr1.trans hr2).mono ?_, rfl⟩
        have hL : (b :: bs).length = L := hlen
        have hlin : 1 + ((b :: bs).length + 2) ≤ 100 * (n + e + j + L + 1) := by omega
        exact Nat.le_trans hlin (Nat.le_add_left _ _)
      | cons b₁ r₁ =>
        cases h2 : r₁.dropWhile id with
        | nil =>
          rw [parseEdges_snd_nil hne h1 h2]
          intro w g
          obtain ⟨w1, g1, hr1⟩ := rEmp w g
          have hru := exec_rdUnary (code := dcjCode) (p := .p2d_rdU) rfl
            ⟨R0, b :: bs, acc, out, g1⟩ w1
          simp only [h1] at hru
          obtain ⟨w2, hr2⟩ := hru
          have hrv := exec_rdUnary (code := dcjCode) (p := .p2d_rdV) rfl
            ⟨update R0 .rU (R0 .rU + ones (b :: bs)), r₁, acc, out, g1⟩ w2
          simp only [h2] at hrv
          obtain ⟨w3, hr3⟩ := hrv
          have hl1 := dropWhile_cons_len h1
          refine ⟨w3, _, ((hr1.trans hr2).trans hr3).mono ?_, rfl⟩
          have hL : (b :: bs).length = L := hlen
          have hlin : 1 + ((b :: bs).length + 2) + (r₁.length + 2) ≤ 100 * (n + e + j + L + 1) := by
            omega
          exact Nat.le_trans hlin (Nat.le_add_left _ _)
        | cons b₂ t =>
          rw [parseEdges_cons_eq hne h1 h2]
          let u := ones (b :: bs)
          let v := ones r₁
          have hlt_len : t.length + u + v + 2 = (b :: bs).length := by
            have l1 := dropWhile_cons_len h1
            have l2 := dropWhile_cons_len h2
            omega
          have hRdUV : Runs dcjCode (2 * (b :: bs).length + 5) .p2d_loop R0 (b :: bs) acc out
              .p2d_b1Init (update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j))
              t acc out := by
            intro w g
            obtain ⟨w1, g1, hr1⟩ := rEmp w g
            have hru := exec_rdUnary (code := dcjCode) (p := .p2d_rdU) rfl
              ⟨R0, b :: bs, acc, out, g1⟩ w1
            simp only [h1] at hru
            obtain ⟨w2, hr2⟩ := hru
            have hrv := exec_rdUnary (code := dcjCode) (p := .p2d_rdV) rfl
              ⟨update R0 .rU (R0 .rU + u), r₁, acc, out, g1⟩ w2
            simp only [h2] at hrv
            obtain ⟨w3, hr3⟩ := hrv
            have hRuv : update (update R0 .rU (R0 .rU + u)) .rW
                (update R0 .rU (R0 .rU + u) .rW + v) =
                update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j) := by
              funext r; cases r <;> simp [R0, baseR]
            change RunLe _ _ _ ⟨some (PC.p2d_b1Init, SubLab.entry), w3,
              cfg ⟨update (update R0 .rU (R0 .rU + u)) .rW
                (update R0 .rU (R0 .rU + u) .rW + v), t, acc, out, g1⟩⟩ at hr3
            rw [hRuv] at hr3
            have hl1 := dropWhile_cons_len h1
            exact ⟨w3, g1, ((hr1.trans hr2).trans hr3).mono (by omega)⟩
          -- Compute b1, b2, emit 18 pairs, run w-loop
          let Ruv := update (update (update (baseR n e) .rU u) .rW v) .rJ (18 * j)
          have hb1_init := runs_toR
            ((runs_addMul (code := dcjCode) (p := .p2d_b1Init) rfl Ruv t acc out).trans
              (runs_addMul (code := dcjCode) (p := .p2d_b1J) rfl _ t acc out))
            (update (update (update (update (update (baseR n e) .rU u) .rW v)
              .rJ (18 * j)) .rC2 u) .rB1 (18 * colQ e * 0 + 18 * j))
            (by funext r; cases r <;> simp [Ruv, baseR])
          have hb2_init := runs_toR
            ((hb1_init.trans (p2d_b1_loop n e u v j t acc out u 0)).trans
              ((runs_addMul (code := dcjCode) (p := .p2d_b2Init) rfl _ t acc out).trans
                (runs_addMul (code := dcjCode) (p := .p2d_b2J) rfl _ t acc out)))
            (update (update (update (update (update (update (baseR n e) .rU u) .rW v)
              .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rC2 v)
              .rB2 (18 * colQ e * 0 + 18 * j))
            (by funext r; cases r <;> simp [baseR])
          have hb2_done := runs_toR
            (hb2_init.trans (p2d_b2_loop n e u v j t acc out v 0))
            (update (update (update (update (update (baseR n e) .rU u) .rW v)
              .rJ (18 * j)) .rB1 (18 * colQ e * u + 18 * j)) .rB2 (18 * colQ e * v + 18 * j))
            (by funext r; cases r <;> simp [baseR])
          let p18 := (List.range 3).flatMap fun c =>
            let x0 := torusIdx e u c 3 (3 * j)
            let y0 := torusIdx e u c 4 (3 * j)
            let z0 := torusIdx e u c 4 (3 * j + 1)
            let x1 := torusIdx e v c 3 (3 * j)
            let y1 := torusIdx e v c 4 (3 * j)
            let z1 := torusIdx e v c 4 (3 * j + 1)
            [portPair x0 3 y1 3, portPair y1 3 z0 3, portPair z0 3 x1 3,
             portPair x1 3 y0 3, portPair y0 3 z1 3, portPair z1 3 x0 3]
          have hw_init := runs_toR
            (((((hb2_done.trans (p2d_pairs_all n e u v j t acc out)).trans
              (runs_clear (code := dcjCode) (p := .p2d_wClrB1) rfl _ t
                ((bitEncode p18).reverse ++ acc) out)).trans
              (runs_clear (code := dcjCode) (p := .p2d_wClrB2) rfl _ t
                ((bitEncode p18).reverse ++ acc) out)).trans
              (runs_addMul (code := dcjCode) (p := .p2d_wInitN) rfl _ t
                ((bitEncode p18).reverse ++ acc) out)).trans
              (runs_addMul (code := dcjCode) (p := .p2d_wInitB1) rfl _ t
                ((bitEncode p18).reverse ++ acc) out))
            (update (update (update (update (update (update (baseR n e) .rU u) .rW v)
              .rJ (18 * j)) .rC1 n) .rC2 0) .rB1 (18 * colQ e * 0 + 18 * j))
            (by funext r; cases r <;> simp [baseR])
          have rwl := p2d_w_loop n e u v j t out n 0 (by omega) ((bitEncode p18).reverse ++ acc)
          have hedge_acc : (bitEncode ((List.range' 0 n).flatMap fun w' =>
              if w' = u ∨ w' = v then []
              else (List.range 3).flatMap fun c =>
                let xw := torusIdx e w' c 3 (3 * j)
                let yw := torusIdx e w' c 4 (3 * j)
                let zw := torusIdx e w' c 4 (3 * j + 1)
                [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3])).reverse ++
              ((bitEncode p18).reverse ++ acc) =
              (bitEncode (g2EdgeExtList n e j u v)).reverse ++ acc := by
            simp only [rev_bitEncode_append, bitEncode_eq_flatMap, ← List.flatMap_append]
            congr 3; simp [g2EdgeExtList, p18, List.range_eq_range'.symm]
          have hedge_run : Runs dcjCode (1000000000 * B ^ 3) .p2d_loop R0 (b :: bs) acc out
              .p2d_loop (update (baseR n e) .rJ (18 * (j + 1))) t
              ((bitEncode (g2EdgeExtList n e j u v)).reverse ++ acc) out := by
            refine (runs_eq_acc ((hRdUV.trans hw_init).trans rwl) hedge_acc).mono ?_
            have hB1 : 1 ≤ B := by dsimp [B]; omega
            have hQ : colQ e ≤ 6 * B := by unfold colQ; dsimp [B]; omega
            have huB : u ≤ B := by dsimp [B]; omega
            have hvB : v ≤ B := by dsimp [B]; omega
            have hjB : j ≤ B := by dsimp [B]; omega
            have hnB : n ≤ B := by dsimp [B]; omega
            have hlenB : (b :: bs).length ≤ B := by rw [hlen]; dsimp [B]; omega
            have hB2 : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
            have hB2' : B ^ 2 ≤ B ^ 3 := Nat.pow_le_pow_right hB1 (by decide)
            have hB0 : 1 ≤ B ^ 3 := Nat.one_le_pow _ _ hB1
            have hQn1 : colQ e * (n + 1) ≤ (6 * B) * (2 * B) :=
              Nat.mul_le_mul hQ (by dsimp [B]; omega)
            have hQn1' : 18 * colQ e * (n + 1) ≤ 216 * B ^ 2 := by rw [Nat.mul_assoc]; linarith
            have hnQn : n * (18 * colQ e * (n + 1) + 18 * j + n + 20) ≤
                B * (216 * B ^ 2 + 39 * B) := Nat.mul_le_mul hnB (by nlinarith)
            have hre1 : n * (1000000 * (18 * colQ e * (n + 1) + 18 * j + n + 20)) =
                1000000 * (n * (18 * colQ e * (n + 1) + 18 * j + n + 20)) := by ring
            have hQu : colQ e * u ≤ (6 * B) * B := Nat.mul_le_mul hQ huB
            have hQv : colQ e * v ≤ (6 * B) * B := Nat.mul_le_mul hQ hvB
            have hQn : colQ e * n ≤ (6 * B) * B := Nat.mul_le_mul hQ hnB
            have hQu' : 18 * colQ e * u ≤ 108 * B ^ 2 := by rw [Nat.mul_assoc]; linarith
            have hQv' : 18 * colQ e * v ≤ 108 * B ^ 2 := by rw [Nat.mul_assoc]; linarith
            have hQn' : 18 * colQ e * n ≤ 108 * B ^ 2 := by rw [Nat.mul_assoc]; linarith
            simp only [Ruv, baseR, update_self, update_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true, Nat.zero_add, Nat.one_mul]
            rw [hre1]
            nlinarith
          have hrec := ih t.length (by omega) t rfl (j + 1)
            ((bitEncode (g2EdgeExtList n e j u v)).reverse ++ acc)
          have hB_le : n + e + (j + 1) + t.length + 1 ≤ B := by dsimp [B]; omega
          cases ht : parseEdges t with
          | none =>
            rw [ht] at hrec
            simp only [Option.map_none]
            intro w g
            obtain ⟨w1, g1, hr1⟩ := hedge_run w g
            obtain ⟨w2, T, hr2, hO⟩ := hrec w1 g1
            refine ⟨w2, T, (hr1.trans hr2).mono ?_, hO⟩
            have hpow : (n + e + (j + 1) + t.length + 1) ^ 3 ≤ B ^ 3 :=
              Nat.pow_le_pow_left hB_le 3
            have hmul : t.length * (1000000000 * (n + e + (j + 1) + t.length + 1) ^ 3) ≤
                t.length * (1000000000 * B ^ 3) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
            have hstep : (t.length + 1) * (1000000000 * B ^ 3) ≤ L * (1000000000 * B ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hstep
            omega
          | some rest =>
            rw [ht] at hrec
            simp only [Option.map_some]
            have hacc_all : (bitEncode (g2ExtListFrom n e (j + 1) rest)).reverse ++
                ((bitEncode (g2EdgeExtList n e j u v)).reverse ++ acc) =
                (bitEncode (g2ExtListFrom n e j ((u, v) :: rest))).reverse ++ acc := by
              simp only [rev_bitEncode_append, bitEncode_eq_flatMap, ← List.flatMap_append]; rfl
            refine (runs_eq_acc (hedge_run.trans hrec) hacc_all).mono ?_
            have hpow : (n + e + (j + 1) + t.length + 1) ^ 3 ≤ B ^ 3 :=
              Nat.pow_le_pow_left hB_le 3
            have hmul : t.length * (1000000000 * (n + e + (j + 1) + t.length + 1) ^ 3) ≤
                t.length * (1000000000 * B ^ 3) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
            have hstep : (t.length + 1) * (1000000000 * B ^ 3) ≤ L * (1000000000 * B ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hstep
            omega

-- ### Phases 3, 4, and 5 (`pi2List`, `pi1List`, `genes`, `finishOut`)

private theorem p3_loop_run (n e : ℕ) (out : List Bool) :
    ∀ rem i (acc : List Bool),
      let R := update (update (baseR n e) .rC1 rem) .rC3 i
      let pairs := (List.range' i rem).flatMap fun k => [(4 * k, 4 * k + 3), (4 * k + 1, 4 * k + 2)]
      Runs dcjCode (rem * (15000 * (i + rem + 1) + 5000) + (i + rem) + 10)
        .p3_dec R [] acc out .p3_flush (baseR n e) [] ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro i acc R pairs
    have r1 := runs_dec_zero (code := dcjCode) (p := .p3_dec) rfl R (by simp [R]) [] acc out
    have r2 := runs_clear (code := dcjCode) (p := .p3_clr) rfl R [] acc out
    have hR : update R .rC3 0 = baseR n e := by funext r; cases r <;> simp [R, baseR]
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    exact (runs_eq_dst (r1.trans r2) hR).mono (by simp [R]; omega)
  | succ rem ih =>
    intro i acc R pairs
    have rdec := runs_dec_pos (code := dcjCode) (p := .p3_dec) rfl R rem (by simp [R]) [] acc out
    let R' := update (update (baseR n e) .rC1 rem) .rC3 i
    have hRd : update R .rC1 rem = R' := by funext r; cases r <;> simp [R, R']
    have hp1 := runs_toR
      (((runs_addMul (code := dcjCode) (p := .p3_x1) rfl R' [] acc out).trans
        (runs_addMul (code := dcjCode) (p := .p3_y1) rfl _ [] acc out)).trans
        (runs_emitPair (code := dcjCode) (p := .p3_e1) rfl _ [] acc out)) R'
      (by funext r; cases r <;> simp [R', baseR])
    simp only [R', baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.zero_add, Nat.one_mul, Nat.add_zero] at hp1
    let acc1 := (delimit (bitEncode (4 * i, 4 * i + 3))).reverse ++ acc
    have hp2 := runs_toR
      (((runs_addMul (code := dcjCode) (p := .p3_x2) rfl R' [] acc1 out).trans
        (runs_addMul (code := dcjCode) (p := .p3_y2) rfl _ [] acc1 out)).trans
        (runs_emitPair (code := dcjCode) (p := .p3_e2) rfl _ [] acc1 out)) R'
      (by funext r; cases r <;> simp [R', baseR])
    simp only [R', baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.zero_add, Nat.one_mul] at hp2
    let acc2 := (delimit (bitEncode (4 * i + 1, 4 * i + 2))).reverse ++ acc1
    have rinc := runs_addConst (code := dcjCode) (p := .p3_inc) rfl R' [] acc2 out
    have hRi : update R' .rC3 (R' .rC3 + 1) =
        update (update (baseR n e) .rC1 rem) .rC3 (i + 1) := by
      funext r; cases r <;> simp [R']
    have rrec := ih (i + 1) acc2
    have hcomb := ((((runs_eq_dst rdec hRd).trans hp1).trans hp2).trans
      (runs_eq_dst rinc hRi)).trans rrec
    have hacc : (bitEncode ((List.range' (i + 1) rem).flatMap fun k =>
          [(4 * k, 4 * k + 3), (4 * k + 1, 4 * k + 2)])).reverse ++ acc2 =
        (bitEncode pairs).reverse ++ acc := by
      simp only [acc2, acc1, pairs, List.range'_succ, List.flatMap_cons, bitEncode_eq_flatMap,
        List.flatMap_append, List.flatMap_nil, List.append_nil, List.reverse_append,
        List.append_assoc]
    refine (runs_eq_acc hcomb hacc).mono ?_
    nlinarith

private theorem phase3_run (n e : ℕ) (out : List Bool) :
    let M := n + e + 1
    Runs dcjCode (100000000000 * M ^ 4)
      .p3_init (baseR n e) [] [] out
      .p4_init (baseR n e) [] [] (delimit (bitEncode (pi2List (15 * colV n e))) ++ out) := by
  intro M
  have r1 := runs_addMul (code := dcjCode) (p := .p3_init) rfl (baseR n e) [] [] out
  have hR1 : update (baseR n e) .rC1 (baseR n e .rC1 + 15 * baseR n e .rV) =
      update (update (baseR n e) .rC1 (15 * colV n e)) .rC3 0 := by
    funext r; cases r <;> simp [baseR]
  have r2 := p3_loop_run n e out (15 * colV n e) 0 []
  have hpi2 : (List.range' 0 (15 * colV n e)).flatMap
      (fun k => [(4 * k, 4 * k + 3), (4 * k + 1, 4 * k + 2)]) = pi2List (15 * colV n e) := by
    simp [pi2List, List.range_eq_range'.symm]
  have r2' := runs_eq_acc r2 (by rw [hpi2, List.append_nil])
  have r3 := runs_flushList (code := dcjCode) (p := .p3_flush) rfl (baseR n e) []
    (bitEncode (pi2List (15 * colV n e))).reverse out
  rw [List.reverse_reverse] at r3
  refine (((runs_eq_dst r1 hR1).trans r2').trans r3).mono ?_
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hV : colV n e ≤ 120 * M ^ 2 := by unfold colV colQ; dsimp [M]; nlinarith
  have hV2 : colV n e * colV n e ≤ (120 * M ^ 2) * (120 * M ^ 2) := Nat.mul_le_mul hV hV
  have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  have hlen : (bitEncode (pi2List (15 * colV n e))).length ≤
      (30 * colV n e) * (6 * (60 * colV n e + 4) + 12) := by
    have h1 := bitEncode_list_len_le (pi2List (15 * colV n e)) (60 * colV n e + 4) (by
      intro p hp
      simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      obtain ⟨i, hi, rfl | rfl⟩ := hp <;> constructor <;> omega)
    have h2 : (pi2List (15 * colV n e)).length = 30 * colV n e := by
      simp [pi2List, List.length_flatMap]; omega
    rw [h2] at h1; exact h1
  simp only [baseR, List.length_reverse]
  nlinarith

private theorem p4_loop_run (n e : ℕ) (out : List Bool) :
    ∀ rem j (acc : List Bool),
      let R := update (update (baseR n e) .rC1 rem) .rC3 j
      let pairs := (List.range' j rem).map fun k => (2 * k, 2 * k + 1)
      Runs dcjCode (rem * (6000 * (j + rem + 1) + 2000) + (j + rem) + 10)
        .p4_dec R [] acc out .p4_flush (baseR n e) [] ((bitEncode pairs).reverse ++ acc) out := by
  intro rem
  induction rem with
  | zero =>
    intro j acc R pairs
    have r1 := runs_dec_zero (code := dcjCode) (p := .p4_dec) rfl R (by simp [R]) [] acc out
    have r2 := runs_clear (code := dcjCode) (p := .p4_clr) rfl R [] acc out
    have hR : update R .rC3 0 = baseR n e := by funext r; cases r <;> simp [R, baseR]
    have hp : pairs = [] := rfl
    simp only [hp, bitEncode_eq_flatMap, List.flatMap_nil, List.reverse_nil,
      List.nil_append]
    exact (runs_eq_dst (r1.trans r2) hR).mono (by simp [R]; omega)
  | succ rem ih =>
    intro j acc R pairs
    have rdec := runs_dec_pos (code := dcjCode) (p := .p4_dec) rfl R rem (by simp [R]) [] acc out
    let R' := update (update (baseR n e) .rC1 rem) .rC3 j
    have hRd : update R .rC1 rem = R' := by funext r; cases r <;> simp [R, R']
    have hp1 := runs_toR
      (((runs_addMul (code := dcjCode) (p := .p4_x) rfl R' [] acc out).trans
        (runs_addMul (code := dcjCode) (p := .p4_y) rfl _ [] acc out)).trans
        (runs_emitPair (code := dcjCode) (p := .p4_e) rfl _ [] acc out)) R'
      (by funext r; cases r <;> simp [R', baseR])
    simp only [R', baseR, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Nat.zero_add, Nat.one_mul, Nat.add_zero] at hp1
    let acc1 := (delimit (bitEncode (2 * j, 2 * j + 1))).reverse ++ acc
    have rinc := runs_addConst (code := dcjCode) (p := .p4_inc) rfl R' [] acc1 out
    have hRi : update R' .rC3 (R' .rC3 + 1) =
        update (update (baseR n e) .rC1 rem) .rC3 (j + 1) := by
      funext r; cases r <;> simp [R']
    have rrec := ih (j + 1) acc1
    have hcomb := (((runs_eq_dst rdec hRd).trans hp1).trans (runs_eq_dst rinc hRi)).trans rrec
    have hacc : (bitEncode ((List.range' (j + 1) rem).map fun k => (2 * k, 2 * k + 1))).reverse ++
        acc1 = (bitEncode pairs).reverse ++ acc := by
      simp only [acc1, pairs, List.range'_succ, List.map_cons, bitEncode_cons,
        List.reverse_append, List.append_assoc]
    refine (runs_eq_acc hcomb hacc).mono ?_
    nlinarith

private theorem phase4_run (n e : ℕ) (out : List Bool) :
    let M := n + e + 1
    Runs dcjCode (100000000000 * M ^ 4)
      .p4_init (baseR n e) [] [] out
      .p5_init (baseR n e) [] [] (delimit (bitEncode (pi1List (15 * colV n e))) ++ out) := by
  intro M
  have r1 := runs_addMul (code := dcjCode) (p := .p4_init) rfl (baseR n e) [] [] out
  have hR1 : update (baseR n e) .rC1 (baseR n e .rC1 + 30 * baseR n e .rV) =
      update (update (baseR n e) .rC1 (30 * colV n e)) .rC3 0 := by
    funext r; cases r <;> simp [baseR]
  have r2 := p4_loop_run n e out (30 * colV n e) 0 []
  have hpi1 : (List.range' 0 (30 * colV n e)).map (fun k => (2 * k, 2 * k + 1)) =
      pi1List (15 * colV n e) := by
    simp [pi1List, List.range_eq_range'.symm, show 2 * (15 * colV n e) = 30 * colV n e by omega]
  have r2' := runs_eq_acc r2 (by rw [hpi1, List.append_nil])
  have r3 := runs_flushList (code := dcjCode) (p := .p4_flush) rfl (baseR n e) []
    (bitEncode (pi1List (15 * colV n e))).reverse out
  rw [List.reverse_reverse] at r3
  refine (((runs_eq_dst r1 hR1).trans r2').trans r3).mono ?_
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hV : colV n e ≤ 120 * M ^ 2 := by unfold colV colQ; dsimp [M]; nlinarith
  have hV2 : colV n e * colV n e ≤ (120 * M ^ 2) * (120 * M ^ 2) := Nat.mul_le_mul hV hV
  have hM2 : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
  have hM0 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ hM1
  have hlen : (bitEncode (pi1List (15 * colV n e))).length ≤
      (30 * colV n e) * (6 * (60 * colV n e + 2) + 12) := by
    have h1 := bitEncode_list_len_le (pi1List (15 * colV n e)) (60 * colV n e + 2) (by
      intro p hp
      simp only [pi1List, List.mem_map, List.mem_range] at hp
      obtain ⟨j, hj, rfl⟩ := hp; constructor <;> omega)
    have h2 : (pi1List (15 * colV n e)).length = 30 * colV n e := by simp [pi1List]; omega
    rw [h2] at h1; exact h1
  simp only [baseR, List.length_reverse]
  nlinarith

-- ### Size bounds and full transducer run

private theorem list_length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem pi3_length_bound {n L : ℕ} {es : List (ℕ × ℕ)} (hn : n ≤ L) (he : es.length ≤ L)
    (hL : 1 ≤ L) :
    (networkIntList (colV n es.length) ++ colExtList n es).length ≤ 10000 * L ^ 2 := by
  have hQ : colQ es.length ≤ 9 * L := by unfold colQ; omega
  have hV : colV n es.length ≤ 200 * L ^ 2 := by unfold colV; nlinarith
  have h1 : (networkIntList (colV n es.length)).length ≤ 24 * colV n es.length := by
    have := list_length_flatMap_le (List.range (colV n es.length))
      (fun v => internalEdges.map fun e => (60 * v + e.1.val, 60 * v + e.2.val)) 24
      (fun _ _ => by simp [internalEdges_length])
    rw [List.length_range, Nat.mul_comm] at this
    exact this
  have h2 : (torusMainExtList n es.length).length ≤ 108 * colQ es.length * n := by
    unfold torusMainExtList
    refine (list_length_flatMap_le (List.range n) _ (108 * colQ es.length) fun v _ => ?_).trans
      (by rw [List.length_range, Nat.mul_comm])
    refine (list_length_flatMap_le (List.range 3) _ (36 * colQ es.length) fun c _ => ?_).trans
      (by rw [List.length_range]; omega)
    refine (list_length_flatMap_le (List.range (colQ es.length)) _ 36 fun b _ => ?_).trans
      (by rw [List.length_range, Nat.mul_comm])
    refine (list_length_flatMap_le (List.range 6) _ 6 fun a _ => ?_).trans
      (by rw [List.length_range])
    simp only [List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> simp
  have h3 : (g3ExtList n es.length).length ≤ 45 * n := by
    unfold g3ExtList
    refine (list_length_flatMap_le (List.range n) _ 45 fun v _ => ?_).trans
      (by rw [List.length_range, Nat.mul_comm])
    simp [g3Arcs, g3Loops]
  have h4 : (g2ExtList n es).length ≤ es.length * (18 + 9 * n) := by
    unfold g2ExtList
    refine (list_length_flatMap_le (List.range es.length) _ (18 + 9 * n) fun j _ => ?_).trans
      (by rw [List.length_range])
    cases es[j]? with
    | none => simp
    | some uv =>
      obtain ⟨u, v⟩ := uv
      unfold g2EdgeExtList
      rw [List.length_append]
      have ha : ((List.range 3).flatMap fun c =>
          let x0 := torusIdx es.length u c 3 (3 * j)
          let y0 := torusIdx es.length u c 4 (3 * j)
          let z0 := torusIdx es.length u c 4 (3 * j + 1)
          let x1 := torusIdx es.length v c 3 (3 * j)
          let y1 := torusIdx es.length v c 4 (3 * j)
          let z1 := torusIdx es.length v c 4 (3 * j + 1)
          [portPair x0 3 y1 3, portPair y1 3 z0 3, portPair z0 3 x1 3,
           portPair x1 3 y0 3, portPair y0 3 z1 3, portPair z1 3 x0 3]).length ≤ 18 :=
        (list_length_flatMap_le (List.range 3) _ 6 fun _ _ => by simp).trans
          (by rw [List.length_range])
      have hb : ((List.range n).flatMap fun w =>
          if w = u ∨ w = v then []
          else (List.range 3).flatMap fun c =>
            let xw := torusIdx es.length w c 3 (3 * j)
            let yw := torusIdx es.length w c 4 (3 * j)
            let zw := torusIdx es.length w c 4 (3 * j + 1)
            [portPair xw 3 xw 3, portPair yw 3 yw 3, portPair zw 3 zw 3]).length ≤ 9 * n := by
        refine (list_length_flatMap_le (List.range n) _ 9 fun w _ => ?_).trans
          (by rw [List.length_range, Nat.mul_comm])
        split_ifs
        · simp
        · exact (list_length_flatMap_le (List.range 3) _ 3 fun _ _ => by simp).trans
            (by rw [List.length_range])
      omega
  simp only [colExtList, List.length_append]
  nlinarith

private theorem pi3_elem_bound {n L : ℕ} {es : List (ℕ × ℕ)} (hn : n ≤ L) (he : es.length ≤ L)
    (hL : 1 ≤ L) (hes : ∀ p ∈ es, p.1 ≤ L ∧ p.2 ≤ L) :
    ∀ p ∈ networkIntList (colV n es.length) ++ colExtList n es,
      p.1 ≤ 25000 * L ^ 2 ∧ p.2 ≤ 25000 * L ^ 2 := by
  have hQ : colQ es.length ≤ 9 * L := by unfold colQ; omega
  have hQ_pos : 0 < colQ es.length := by unfold colQ; omega
  have hV : colV n es.length ≤ 200 * L ^ 2 := by unfold colV; nlinarith
  have hpp : ∀ x y (i j : Fin 6), x ≤ 350 * L ^ 2 → y ≤ 350 * L ^ 2 →
      (portPair x i y j).1 ≤ 25000 * L ^ 2 ∧ (portPair x i y j).2 ≤ 25000 * L ^ 2 := by
    intro x y i j hx hy
    have hi := (outPort i).isLt; have hj := (inPort j).isLt
    unfold portPair; constructor <;> nlinarith
  have htor : ∀ v c a b, v ≤ L → c < 3 → a < 6 → b < colQ es.length →
      torusIdx es.length v c a b ≤ 350 * L ^ 2 := by
    intro v c a b hv hc ha hb
    have hmul : (v * 3 + c) * colQ es.length ≤ (3 * L + 2) * (9 * L) :=
      Nat.mul_le_mul (by omega) hQ
    unfold torusIdx; nlinarith
  intro p hp
  have hp' : p ∈ networkIntList (colV n es.length) ∨ p ∈ torusMainExtList n es.length ∨
      p ∈ g3ExtList n es.length ∨ p ∈ g2ExtList n es := by
    simp only [colExtList, List.mem_append, or_assoc] at hp; exact hp
  rcases hp' with hp | hp | hp | hp
  · simp only [networkIntList, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    obtain ⟨v, hv, e, _, rfl⟩ := hp
    have := e.1.isLt; have := e.2.isLt; constructor <;> nlinarith
  · simp only [torusMainExtList, List.mem_flatMap, List.mem_range] at hp
    obtain ⟨v, hv, c, hc, b, hb, a, ha, hmem⟩ := hp
    have h1 := htor v c a b (by omega) hc ha hb
    have h2 := htor v c ((a + 1) % 6) b (by omega) hc (Nat.mod_lt _ (by decide)) hb
    have h3 := htor v c a ((b + 1) % colQ es.length) (by omega) hc ha (Nat.mod_lt _ hQ_pos)
    have h4 := htor v c ((a + 5) % 6) ((b + colQ es.length - 1) % colQ es.length)
      (by omega) hc (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ hQ_pos)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ((rfl | rfl | rfl) | h45) | h3'
    · exact hpp _ _ _ _ h1 h2
    · exact hpp _ _ _ _ h1 h3
    · exact hpp _ _ _ _ h1 h4
    · split_ifs at h45
      · cases h45
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h45
        rcases h45 with rfl | rfl <;> exact hpp _ _ _ _ h1 h1
    · split_ifs at h3'
      · cases h3'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3'
        subst h3'; exact hpp _ _ _ _ h1 h1
  · simp only [g3ExtList, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map] at hp
    have hg3 : ∀ v l idx, v < n → l < 3 → idx < 4 → g3Idx n es.length v l idx ≤ 350 * L ^ 2 := by
      intro v l idx hv hl hi
      unfold g3Idx
      split_ifs with hlt
      · cases l with
        | zero =>
          exact htor v idx 0 (3 * es.length) (by omega) hlt (by decide) (by unfold colQ; omega)
        | succ l =>
          cases l with
          | zero =>
            exact htor v idx 0 (3 * es.length + 1) (by omega) hlt (by decide)
              (by unfold colQ; omega)
          | succ _ =>
            exact htor v idx 1 (3 * es.length + 1) (by omega) hlt (by decide)
              (by unfold colQ; omega)
      · unfold clauseIdx; nlinarith
    obtain ⟨v, hv, ⟨e, _, rfl⟩ | ⟨q, _, rfl⟩⟩ := hp
    · exact hpp _ _ _ _ (hg3 v _ _ hv e.1.1.isLt e.1.2.1.isLt)
        (hg3 v _ _ hv e.2.1.isLt e.2.2.1.isLt)
    · exact hpp _ _ _ _ (hg3 v _ _ hv q.1.isLt q.2.1.isLt) (hg3 v _ _ hv q.1.isLt q.2.1.isLt)
  · simp only [g2ExtList, List.mem_flatMap, List.mem_range] at hp
    obtain ⟨j, hj, hmem⟩ := hp
    cases hget : es[j]? with
    | none => rw [hget] at hmem; cases hmem
    | some uv =>
      rw [hget] at hmem
      obtain ⟨u, v⟩ := uv
      have huv : (u, v) ∈ es := List.mem_of_getElem? hget
      have ⟨huL, hvL⟩ := hes (u, v) huv
      have hb0 : 3 * j < colQ es.length := by unfold colQ; omega
      have hb1 : 3 * j + 1 < colQ es.length := by unfold colQ; omega
      simp only [g2EdgeExtList, List.mem_append, List.mem_flatMap, List.mem_range] at hmem
      rcases hmem with ⟨c, hc, h6⟩ | ⟨w, hw, hwmem⟩
      · have hx0 := htor u c 3 (3 * j) huL hc (by decide) hb0
        have hy0 := htor u c 4 (3 * j) huL hc (by decide) hb0
        have hz0 := htor u c 4 (3 * j + 1) huL hc (by decide) hb1
        have hx1 := htor v c 3 (3 * j) hvL hc (by decide) hb0
        have hy1 := htor v c 4 (3 * j) hvL hc (by decide) hb0
        have hz1 := htor v c 4 (3 * j + 1) hvL hc (by decide) hb1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h6
        rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hpp _ _ _ _ hx0 hy1
        · exact hpp _ _ _ _ hy1 hz0
        · exact hpp _ _ _ _ hz0 hx1
        · exact hpp _ _ _ _ hx1 hy0
        · exact hpp _ _ _ _ hy0 hz1
        · exact hpp _ _ _ _ hz1 hx0
      · split_ifs at hwmem
        · cases hwmem
        · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
            or_false] at hwmem
          obtain ⟨c, hc, rfl | rfl | rfl⟩ := hwmem
          · exact hpp _ _ _ _ (htor w c 3 (3 * j) (by omega) hc (by decide) hb0)
              (htor w c 3 (3 * j) (by omega) hc (by decide) hb0)
          · exact hpp _ _ _ _ (htor w c 4 (3 * j) (by omega) hc (by decide) hb0)
              (htor w c 4 (3 * j) (by omega) hc (by decide) hb0)
          · exact hpp _ _ _ _ (htor w c 4 (3 * j + 1) (by omega) hc (by decide) hb1)
              (htor w c 4 (3 * j + 1) (by omega) hc (by decide) hb1)

private theorem fullOut_bounds {n L : ℕ} {es : List (ℕ × ℕ)} (hn : n ≤ L) (he : es.length ≤ L)
    (hL1 : 1 ≤ L) (hes : ∀ p ∈ es, p.1 ≤ L ∧ p.2 ≤ L) :
    let pi3 := networkIntList (colV n es.length) ++ colExtList n es
    let fullOut := delimit (bitEncode (List.replicate (2 * (15 * colV n es.length)) true)) ++
      (delimit (bitEncode (pi1List (15 * colV n es.length))) ++
        (delimit (bitEncode (pi2List (15 * colV n es.length))) ++
          (delimit (bitEncode pi3) ++ bitEncode (colBudget n es.length))))
    colV n es.length ≤ 200 * L ^ 2 ∧
    (bitEncode pi3).length ≤ 2000000000 * L ^ 4 ∧
    fullOut.length ≤ 10000000000 * L ^ 4 := by
  intro pi3 fullOut
  have hV : colV n es.length ≤ 200 * L ^ 2 := by unfold colV colQ; nlinarith
  have hL2_le4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL1 (by decide)
  have hV2 : colV n es.length * colV n es.length ≤ (200 * L ^ 2) * (200 * L ^ 2) :=
    Nat.mul_le_mul hV hV
  have hpi3_len : (bitEncode pi3).length ≤ 2000000000 * L ^ 4 := by
    have hbound := pi3_elem_bound hn he hL1 hes
    have hcnt := pi3_length_bound hn he hL1
    have h := bitEncode_list_len_le pi3 (25000 * L ^ 2) hbound
    have hmul := Nat.mul_le_mul hcnt (show 6 * (25000 * L ^ 2) + 12 ≤ 150012 * L ^ 2 by nlinarith)
    nlinarith
  have hpi1_len : (bitEncode (pi1List (15 * colV n es.length))).length ≤ 500000000 * L ^ 4 := by
    have h1 := bitEncode_list_len_le (pi1List (15 * colV n es.length))
      (60 * colV n es.length + 2) (by
        intro p hp; simp only [pi1List, List.mem_map, List.mem_range] at hp
        obtain ⟨j, hj, rfl⟩ := hp; constructor <;> omega)
    have h2 : (pi1List (15 * colV n es.length)).length = 30 * colV n es.length := by
      simp [pi1List]; omega
    rw [h2] at h1; nlinarith
  have hpi2_len : (bitEncode (pi2List (15 * colV n es.length))).length ≤ 500000000 * L ^ 4 := by
    have h1 := bitEncode_list_len_le (pi2List (15 * colV n es.length))
      (60 * colV n es.length + 4) (by
        intro p hp
        simp only [pi2List, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        obtain ⟨i, hi, rfl | rfl⟩ := hp <;> constructor <;> omega)
    have h2 : (pi2List (15 * colV n es.length)).length = 30 * colV n es.length := by
      simp [pi2List, List.length_flatMap]; omega
    rw [h2] at h1; nlinarith
  have hg_len : (bitEncode (List.replicate (2 * (15 * colV n es.length)) true)).length ≤
      100 * colV n es.length := by
    have := (length_bitEncode_list (List.replicate (2 * (15 * colV n es.length)) true)).le
    simp only [List.length_replicate] at this; omega
  have hK_len : (bitEncode (colBudget n es.length)).length ≤ 100000 * L ^ 2 := by
    have h1 := EmitSS.encodeNat_length_le (colBudget n es.length)
    have h2 : colBudget n es.length ≤ 10000 * L ^ 2 := by unfold colBudget; nlinarith
    change (Computability.encodeNat (colBudget n es.length)).length ≤ _
    omega
  have hdel : ∀ bs : List Bool, (delimit bs).length = 2 * bs.length + 1 := fun bs => by simp
  have hfull_len : fullOut.length ≤ 10000000000 * L ^ 4 := by
    simp only [fullOut, List.length_append, hdel]
    nlinarith
  exact ⟨hV, hpi3_len, hfull_len⟩

private theorem start_run (x : List Bool) :
    ∃ w' T, RunLe (compileProg dcjCode) (100000000000000 * (x.length + 1) ^ 4)
      ⟨some (.p0_rdN, .entry), false, cfg ⟨fun _ => 0, x, [], [], []⟩⟩
      ⟨some (.done, .entry), w', T⟩ ∧ T (.ss .O) = convF x := by
  let L := x.length + 1
  have hL1 : 1 ≤ L := by omega
  have hL_le4 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
  have hxL : x.length ≤ L := by omega
  have hrd := exec_rdUnary (code := dcjCode) (p := .p0_rdN) rfl
    ⟨fun _ : Reg => 0, x, [], [], []⟩ false
  cases hdx : x.dropWhile id with
  | nil =>
    rw [hdx] at hrd
    obtain ⟨w1, hr1⟩ := hrd
    refine ⟨w1, _, hr1.mono ?_, ?_⟩
    · simp only [show x.length + 1 = L from rfl]; nlinarith
    · simp [convF, hdx, cfg]
  | cons b₀ r =>
    rw [hdx] at hrd
    obtain ⟨w1, hr1⟩ := hrd
    let n := ones x
    have hn_le := dropWhile_cons_len hdx
    have hcnt := exec_copyInpCount (code := dcjCode) (p := .p0_cntE) rfl
      ⟨update (fun _ : Reg => 0) .rN (0 + n), r, [], [], []⟩ w1
    cases hcf : countFalsePairs r false with
    | none =>
      rw [hcf] at hcnt
      obtain ⟨w2, S2, hr2, hO⟩ := hcnt
      have hpe : parseEdges r = none := by
        cases hp : parseEdges r with
        | none => rfl
        | some es =>
          have := countFalsePairs_of_parseEdges hp
          rw [hcf] at this; cases this
      refine ⟨w2, S2, (hr1.trans hr2).mono ?_, ?_⟩
      · simp only [show x.length + 1 = L from rfl]; omega
      · rw [hO]; simp [convF, hdx, hpe]
    | some e =>
      rw [hcf] at hcnt
      obtain ⟨w2, hr2⟩ := hcnt
      have he_le : e ≤ r.length := countFalsePairs_le r false e hcf
      have hR0' : update (update (fun _ : Reg => 0) .rN (0 + n)) .rE
          ((update (fun _ : Reg => 0) .rN (0 + n)) .rE + e) =
          (fun k => match k with | .rN => n | .rE => e | _ => 0) := by
        funext k; cases k <;> simp
      change RunLe _ _ _ ⟨some (PC.p0_Q1, SubLab.entry), w2,
        cfg ⟨update (update (fun _ : Reg => 0) .rN (0 + n)) .rE
          ((update (fun _ : Reg => 0) .rN (0 + n)) .rE + e), r, [], [], []⟩⟩ at hr2
      rw [hR0'] at hr2
      have h2abc := (((phase0_after_cnt n e r).trans
        (phase2a_run n e r [] (bitEncode (colBudget n e)))).trans
        (phase2b_run n e r _ (bitEncode (colBudget n e)))).trans
        (phase2c_run n e r _ (bitEncode (colBudget n e)))
      have hR2d : baseR n e = update (baseR n e) .rJ (18 * 0) := by
        funext k; cases k <;> simp [baseR]
      obtain ⟨w3, g3, hr3⟩ := h2abc w2 []
      rw [hR2d] at hr3
      have h2d := phase2d_run n e (bitEncode (colBudget n e)) r 0
        ((bitEncode (g3ExtList n e)).reverse ++
          ((bitEncode (torusMainExtList n e)).reverse ++
            ((bitEncode (networkIntList (colV n e))).reverse ++ [])))
      have hM_le : n + e + 1 ≤ 2 * L := by dsimp [L]; omega
      have hB_le : n + e + 0 + r.length + 1 ≤ 3 * L := by dsimp [L]; omega
      have hM2_le4 : (n + e + 1) ^ 2 ≤ (2 * L) ^ 4 := by
        have h1 : (n + e + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hM_le 2
        have h2 : (2 * L) ^ 2 ≤ (2 * L) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      cases hpe : parseEdges r with
      | none =>
        rw [hpe] at h2d
        obtain ⟨w4, T, hr4, hO⟩ := h2d w3 g3
        refine ⟨w4, T, (((hr1.trans hr2).trans hr3).trans hr4).mono ?_, ?_⟩
        · have hM4 : (n + e + 1) ^ 4 ≤ (2 * L) ^ 4 := Nat.pow_le_pow_left hM_le 4
          have hB3 : (n + e + 0 + r.length + 1) ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left hB_le 3
          have hrL : r.length ≤ L := by dsimp [L]; omega
          have hL0 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ hL1
          have hrB : r.length * (1000000000 * (n + e + 0 + r.length + 1) ^ 3) ≤
              L * (1000000000 * (3 * L) ^ 3) := Nat.mul_le_mul hrL (Nat.mul_le_mul_left _ hB3)
          have hB_le4 : (n + e + 0 + r.length + 1) ≤ 3 * L ^ 4 := by nlinarith
          simp only [show x.length + 1 = L from rfl]
          nlinarith
        · rw [hO]; simp [convF, hdx, hpe]
      | some es =>
        rw [hpe] at h2d
        have hes_len : e = es.length := by
          have := countFalsePairs_of_parseEdges hpe
          rw [hcf] at this; exact Option.some.inj this
        subst hes_len
        obtain ⟨w4, g4, hr4⟩ := h2d w3 g3
        let pi3 := networkIntList (colV n es.length) ++ colExtList n es
        have hpi3_acc : (bitEncode (g2ExtListFrom n es.length 0 es)).reverse ++
            ((bitEncode (g3ExtList n es.length)).reverse ++
              ((bitEncode (torusMainExtList n es.length)).reverse ++
                ((bitEncode (networkIntList (colV n es.length))).reverse ++ []))) =
            (bitEncode pi3).reverse := by
          simp only [pi3, colExtList, g2ExtList_eq_from, bitEncode_eq_flatMap,
            List.flatMap_append, List.reverse_append, List.append_assoc, List.append_nil]
        rw [hpi3_acc] at hr4
        have hfl2 := runs_flushList (code := dcjCode) (p := .p2_flush) rfl (baseR n es.length) []
          (bitEncode pi3).reverse (bitEncode (colBudget n es.length))
        rw [List.reverse_reverse] at hfl2
        have h3 := phase3_run n es.length
          (delimit (bitEncode pi3) ++ bitEncode (colBudget n es.length))
        have h345 := (((hfl2.trans h3).trans (phase4_run n es.length _)).trans
          (runs_addMul (code := dcjCode) (p := .p5_init) rfl (baseR n es.length) [] [] _)).trans
          (runs_emitGenes (code := dcjCode) (p := .p5_genes) rfl _ [] _)
        obtain ⟨w5, g5, hr5⟩ := h345 w4 g4
        let fullOut := delimit (bitEncode (List.replicate (2 * (15 * colV n es.length)) true)) ++
          (delimit (bitEncode (pi1List (15 * colV n es.length))) ++
            (delimit (bitEncode (pi2List (15 * colV n es.length))) ++
              (delimit (bitEncode pi3) ++ bitEncode (colBudget n es.length))))
        have hout_eq : delimit (bitEncode (List.replicate
            (update (baseR n es.length) .rC1
              (baseR n es.length .rC1 + 30 * baseR n es.length .rV) .rC1) true)) ++
            (delimit (bitEncode (pi1List (15 * colV n es.length))) ++
              (delimit (bitEncode (pi2List (15 * colV n es.length))) ++
                (delimit (bitEncode pi3) ++ bitEncode (colBudget n es.length)))) = fullOut := by
          simp only [fullOut, baseR, update_self, Nat.zero_add,
            show 30 * colV n es.length = 2 * (15 * colV n es.length) by omega]
        rw [hout_eq] at hr5
        obtain ⟨w6, hr6⟩ := exec_finishOut (code := dcjCode) (p := .p5_finish) rfl _ w5
        have hfull_eq : fullOut = bitEncode (colInstance n es) := rfl
        refine ⟨w6, _, (((((hr1.trans hr2).trans hr3).trans hr4).trans hr5).trans hr6).mono ?_, ?_⟩
        · obtain ⟨hV, hpi3_len, hfull_len⟩ := fullOut_bounds (n := n) (L := L) (es := es)
            (by omega) (by omega) hL1
            (fun p hp => by have := parseEdges_bounds hpe p hp; omega)
          have hL2_le4 : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right hL1 (by decide)
          have hM4 : (n + es.length + 1) ^ 4 ≤ (2 * L) ^ 4 := Nat.pow_le_pow_left hM_le 4
          have hB3 : (n + es.length + 0 + r.length + 1) ^ 3 ≤ (3 * L) ^ 3 :=
            Nat.pow_le_pow_left hB_le 3
          have hrL : r.length ≤ L := by dsimp [L]; omega
          have hL0 : 1 ≤ L ^ 4 := Nat.one_le_pow _ _ hL1
          have hrB : r.length * (1000000000 * (n + es.length + 0 + r.length + 1) ^ 3) ≤
              L * (1000000000 * (3 * L) ^ 3) := Nat.mul_le_mul hrL (Nat.mul_le_mul_left _ hB3)
          have hB_le4 : (n + es.length + 0 + r.length + 1) ≤ 3 * L ^ 4 := by nlinarith
          have hL_pow : L * (1000000000 * (3 * L) ^ 3) = 27000000000 * L ^ 4 := by ring
          have h2L4 : (2 * L) ^ 4 = 16 * L ^ 4 := by ring
          have hpi3_rev : (bitEncode pi3).reverse.length = (bitEncode pi3).length :=
            List.length_reverse
          have hrc1 : update (baseR n es.length) .rC1
              (baseR n es.length .rC1 + 30 * baseR n es.length .rV) .rC1 =
              30 * colV n es.length := by
            rw [update_self]
            change 0 + 30 * colV n es.length = 30 * colV n es.length
            omega
          have hrv : baseR n es.length .rV = colV n es.length := rfl
          have hL_eq : x.length + 1 = L := rfl
          rw [hpi3_rev, hrc1, hrv, hL_eq]
          linarith
        · change fullOut = convF x
          rw [hfull_eq]
          unfold convF
          rw [hdx]
          dsimp only
          rw [hpe]

noncomputable abbrev comp : Host.Comp where
  K := K
  Γ := Γ
  L := PC × SubLab
  prog := compileProg dcjCode
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem init_eq (x : List Bool) :
    update (β := fun k => List (Γ k)) (fun _ => []) (kAux .inp) (x.map id) =
      cfg ⟨fun _ => 0, x, [], [], []⟩ := by
  funext k
  rcases k with k | (r | a)
  · rw [update_of_ne (by simp)]; cases k <;> rfl
  · rw [update_of_ne (by simp)]; rfl
  · cases a <;> simp [cfg]

theorem isPolyTime_convF : ComplexityTheory.IsPolyTime convF := by
  apply Host.isPolyTime_reduction (c := comp) (cX := kAux .inp) (cO := .ss .O)
    (gX := id) (start := (.p0_rdN, .entry)) (done := (.done, .entry)) (Equiv.refl Bool) convF
    (Polynomial.C 100000000000000 * (Polynomial.X + 1) ^ 4) rfl
  intro x
  obtain ⟨w, T, r, hT⟩ := start_run x
  refine ⟨w, T, ?_, ?_⟩
  · rw [init_eq]
    simpa using r
  · change T (.ss .O) = (convF x).map id
    simpa using hT

end MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.Emit

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding Internal Internal.Emit

/-- **SAT reduces to DCJ MEDIAN for multichromosomal genomes.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Tannier, Zheng and Sankoff (2009), Theorem 5. -/
public theorem satDec_polyManyOneRed_dcjMedian :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dcjMedianDec := by
  refine ⟨convF ∘ reduceCol, isPolyTime_reduceCol.comp isPolyTime_convF, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  obtain ⟨n, es, hred, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [hred, convF_encodeE]
  have hspec := colInstance_spec n es hb
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [dcjMedianDec, bitDecode_bitEncode, decide_eq_true_eq, hspec.1, true_and, hspec.2]
  exact ⟨fun h => h.2, fun h => ⟨hb', h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.DCJMedian
