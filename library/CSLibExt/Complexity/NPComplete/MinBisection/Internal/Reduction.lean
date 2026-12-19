/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Prepare
public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.EmitClique
public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.PairWalk
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import Mathlib.Tactic.FinCases

/-! # Canonical polynomial-time CLIQUE-to-MINIMUM-BISECTION reduction machine -/

@[expose] public section

namespace Cslib.Complexity.MinBisection.Internal.Reduction

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinBisection
open Cslib.Complexity.MinBisection.Internal.Correct
open Computability (encodeNat)

/- Stacks for preparation, clique emission, pair walk, numeric serialization, and framing. -/
inductive K
  | prep (s : Prepare.K)
  | clique (s : EmitClique.K)
  | walk (s : PairWalk.K)
  | code (s : EmitSS.K)
  | buffer
  deriving DecidableEq

def kEquiv : K ≃ Prepare.K ⊕ EmitClique.K ⊕ PairWalk.K ⊕ EmitSS.K ⊕ Unit where
  toFun
    | .prep s => .inl s
    | .clique s => .inr (.inl s)
    | .walk s => .inr (.inr (.inl s))
    | .code s => .inr (.inr (.inr (.inl s)))
    | .buffer => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl s => .prep s
    | .inr (.inl s) => .clique s
    | .inr (.inr (.inl s)) => .walk s
    | .inr (.inr (.inr (.inl s))) => .code s
    | .inr (.inr (.inr (.inr ()))) => .buffer
  left_inv k := by cases k <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | ⟨⟩ <;> rfl

instance instFintypeK : Fintype K := Fintype.ofEquiv _ kEquiv.symm

@[reducible] def Γ : K → Type
  | .prep k => Prepare.Γ k
  | .clique k => EmitClique.Γ k
  | .walk k => PairWalk.Γ k
  | .code k => EmitSS.Γ k
  | .buffer => Bool

/- Control phases: prepare, emit clique D, copy n, emit clique C, copy n, walk pairs,
emit K raw, frame E, emit 2M framed. -/
inductive Lab
  | prep (l : Prepare.Lab)
  | clique (isC : Bool) (l : EmitClique.Lab)
  | copyN1 | restoreN1 | copyN2 | restoreN2
  | walk (l : PairWalk.Lab)
  | code (isTwoM : Bool) (l : UnaryNat.Lab)
  | edges | unreverse | done
  deriving DecidableEq

def labEquiv :
    Lab ≃ Prepare.Lab ⊕ (Bool × EmitClique.Lab) ⊕ PairWalk.Lab ⊕ (Bool × UnaryNat.Lab) ⊕ Fin 7 where
  toFun
    | .prep l => .inl l
    | .clique b l => .inr (.inl (b, l))
    | .walk l => .inr (.inr (.inl l))
    | .code b l => .inr (.inr (.inr (.inl (b, l))))
    | .copyN1 => .inr (.inr (.inr (.inr 0)))
    | .restoreN1 => .inr (.inr (.inr (.inr 1)))
    | .copyN2 => .inr (.inr (.inr (.inr 2)))
    | .restoreN2 => .inr (.inr (.inr (.inr 3)))
    | .edges => .inr (.inr (.inr (.inr 4)))
    | .unreverse => .inr (.inr (.inr (.inr 5)))
    | .done => .inr (.inr (.inr (.inr 6)))
  invFun
    | .inl l => .prep l
    | .inr (.inl (b, l)) => .clique b l
    | .inr (.inr (.inl l)) => .walk l
    | .inr (.inr (.inr (.inl (b, l)))) => .code b l
    | .inr (.inr (.inr (.inr 0))) => .copyN1
    | .inr (.inr (.inr (.inr 1))) => .restoreN1
    | .inr (.inr (.inr (.inr 2))) => .copyN2
    | .inr (.inr (.inr (.inr 3))) => .restoreN2
    | .inr (.inr (.inr (.inr 4))) => .edges
    | .inr (.inr (.inr (.inr 5))) => .unreverse
    | .inr (.inr (.inr (.inr 6))) => .done
  left_inv l := by cases l <;> rfl
  right_inv x := by
    rcases x with _ | ⟨_, _⟩ | _ | ⟨_, _⟩ | i
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases i <;> rfl

instance instFintypeLab : Fintype Lab := Fintype.ofEquiv _ labEquiv.symm

def prepEmb : SEmb Prepare.Γ Γ where
  e := K.prep
  inj _ _ h := K.prep.inj h
  ι _ := Equiv.refl _

/- Wire `EmitClique` directly onto `loD`/`mD` (for `D`) or `.clique .u`/`mC` (for `C`),
sharing the edge output stack with `PairWalk`. -/
def cliqueSlot (isC : Bool) : EmitClique.K → K
  | .u => if isC then .clique .u else .prep .loD
  | .rem => if isC then .prep .mC else .prep .mD
  | .edge k => .walk (.r (.edge k))
  | k => .clique k

def cliqueEmb (isC : Bool) : SEmb EmitClique.Γ Γ where
  e := cliqueSlot isC
  inj a b h := by
    cases isC <;> cases a <;> cases b <;> simp only [cliqueSlot] at h <;> cases h <;> rfl
  ι k := by
    cases isC <;> cases k <;> exact Equiv.refl _

/- Wire `PairWalk` directly onto the prepared reversed matrix and vertex count `n`. -/
def walkSlot : PairWalk.K → K
  | .r .bits => .prep .matrix
  | .r .n => .prep .n
  | k => .walk k

def walkEmb : SEmb PairWalk.Γ Γ where
  e := walkSlot
  inj a b h := by
    rcases a with a | _ | _ <;> rcases b with b | _ | _ <;>
      (try cases a) <;> (try cases b) <;> cases h <;> rfl
  ι k := by
    cases k with
    | r k => cases k <;> exact Equiv.refl _
    | _ => exact Equiv.refl _

def codeSlot (isTwoM : Bool) : EmitSS.K → K
  | .A => if isTwoM then .prep .twoM else .prep .boundK
  | k => .code k

def codeEmb (isTwoM : Bool) : SEmb EmitSS.Γ Γ where
  e := codeSlot isTwoM
  inj a b h := by cases isTwoM <;> cases a <;> cases b <;> cases h <;> rfl
  ι k := by cases isTwoM <;> cases k <;> exact Equiv.refl _

def prepLabel : Prepare.Lab → Lab
  | .good => .clique false .outerHead
  | .bad => .done
  | l => .prep l

def cliqueLabel (isC : Bool) : EmitClique.Lab → Lab
  | .done => if isC then .copyN2 else .copyN1
  | l => .clique isC l

def walkLabel : PairWalk.Lab → Lab
  | .done => .code false (.emit .hv)
  | l => .walk l

def codeLabel (isTwoM : Bool) : UnaryNat.Lab → Lab
  | .done => if isTwoM then .done else .edges
  | l => .code isTwoM l

/- Assembled reduction program. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .prep l => mapS prepEmb prepLabel (Prepare.prog l)
  | .clique isC l => mapS (cliqueEmb isC) (cliqueLabel isC) (EmitClique.prog l)
  | .copyN1 => xfer (.prep .n) [⟨.clique .u, EmitSS.U⟩, ⟨.clique .temp, EmitSS.U⟩]
      .copyN1 .restoreN1
  | .restoreN1 => xfer (.clique .temp) [⟨.prep .n, EmitSS.U⟩] .restoreN1 (.clique true .outerHead)
  | .copyN2 => xfer (.prep .n) [⟨.walk (.r .i), EmitSS.U⟩, ⟨.clique .temp, EmitSS.U⟩]
      .copyN2 .restoreN2
  | .restoreN2 => xfer (.clique .temp) [⟨.prep .n, EmitSS.U⟩] .restoreN2 (.walk .head)
  | .walk l => mapS walkEmb walkLabel (PairWalk.prog l)
  | .code isTwoM l => mapS (codeEmb isTwoM) (codeLabel isTwoM) (UnaryNat.prog isTwoM l)
  | .edges => emitFrame (.walk (.r (.edge .output))) .buffer some id .edges .unreverse
  | .unreverse => moveB .buffer (.code .O) some id .unreverse (.code true (.emit .hv))
  | .done => .halt

private theorem prep_ok : Embeds prepEmb prepLabel Prepare.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem clique_ok (isC : Bool) :
    Embeds (cliqueEmb isC) (cliqueLabel isC) EmitClique.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem walk_ok : Embeds walkEmb walkLabel PairWalk.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem code_ok (isTwoM : Bool) :
    Embeds (codeEmb isTwoM) (codeLabel isTwoM) (UnaryNat.prog isTwoM) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private def scratch (S : (k : K) → List (Γ k)) : Prop :=
  S (.code .X) = [] ∧ S (.code .H) = [] ∧ S (.code .T) = []

private def payload (isTwoM : Bool) (n : ℕ) : List Bool :=
  if isTwoM then delimit (encodeNat n) else encodeNat n

private def localCode (isTwoM : Bool) (S : (k : K) → List (Γ k)) (j : EmitSS.K) :
    List (EmitSS.Γ j) :=
  (S ((codeEmb isTwoM).e j)).map ((codeEmb isTwoM).ι j).symm

private theorem embed_num (isTwoM : Bool) (n : ℕ) (out : List Bool) (v : Bool)
    (S : (k : K) → List (Γ k)) (hn : localCode isTwoM S .A = cnt EmitSS.U n)
    (hs : scratch S) (ho : S (.code .O) = out) :
    ∃ w T, RunLe prog (710 * n + 306) ⟨some (.code isTwoM (.emit .hv)), v, S⟩
      ⟨some (codeLabel isTwoM .done), w, T⟩ ∧ T (.code .O) = payload isTwoM n ++ out ∧
      scratch T ∧ Frame (codeEmb isTwoM) S T := by
  have ha : Agree (codeEmb isTwoM) (localCode isTwoM S) S := by
    intro j; simp [localCode, List.map_map, Function.comp_def]
  have hl (j : EmitSS.K) (hj : j ≠ .A) : localCode isTwoM S j = S (.code j) := by
    cases j <;> cases isTwoM <;> first | contradiction | exact List.map_id _
  have hh := (hl .H (by decide)).trans hs.2.1
  have ht := (hl .T (by decide)).trans hs.2.2
  have hx := (hl .X (by decide)).trans hs.1
  have hos := (hl .O (by decide)).trans ho
  have hraw : ∃ w U, RunLe (UnaryNat.prog isTwoM) (710 * n + 306)
      ⟨some (.emit .hv), v, localCode isTwoM S⟩ ⟨some .done, w, U⟩ ∧
      U .O = payload isTwoM n ++ out ∧ U .X = [] ∧ U .H = [] ∧ U .T = [] := by
    cases isTwoM with
    | false =>
      obtain ⟨w, U, hr, huo, -, huh, hut, hux, -⟩ :=
        UnaryNat.run_raw n out v _ hn hh ht hos hx
      exact ⟨w, U, hr, huo, hux, huh, hut⟩
    | true =>
      obtain ⟨U, hr, huo, -, huh, hut, hf⟩ := UnaryNat.run_framed n out v _ hn hh ht hos
      exact ⟨false, U, hr.mono (by omega), huo,
        (hf .X (by decide) (by decide) (by decide) (by decide)).trans hx, huh, hut⟩
  obtain ⟨w, U, hr, huo, hux, huh, hut⟩ := hraw
  obtain ⟨T, hrun, hac, hf⟩ := runLe_embed (codeLabel isTwoM) (code_ok isTwoM) hr ha
  have hout (j : EmitSS.K) (hj : j ≠ .A) : T (.code j) = U j := by
    have ha' := hac j
    cases j <;> cases isTwoM <;> first | contradiction | exact ha'.trans (List.map_id _)
  exact ⟨w, T, hrun, (hout .O (by decide)).trans huo,
    ⟨(hout .X (by decide)).trans hux, (hout .H (by decide)).trans huh,
      (hout .T (by decide)).trans hut⟩, hf⟩

private theorem assemble_edges (es out : List Bool) (v : Bool) (S : (k : K) → List (Γ k))
    (he : S (.walk (.r (.edge .output))) = es) (ho : S (.code .O) = out)
    (hb : S .buffer = []) :
    ∃ w T, RunLe prog (3 * es.length + 3) ⟨some .edges, v, S⟩
      ⟨some (.code true (.emit .hv)), w, T⟩ ∧ T (.code .O) = delimit es ++ out ∧
      ∀ j, j ≠ .walk (.r (.edge .output)) → j ≠ .buffer → j ≠ .code .O → T j = S j := by
  obtain ⟨U, h₁, -, hu, hf⟩ := emitFrame_run (M := prog) (self := .edges) (next := .unreverse)
    rfl (by decide) id (fun _ => rfl) es [] v S rfl (by simpa using he)
  have hu' : U .buffer = (delimit es).reverse := by simpa [hb] using hu
  obtain ⟨w, T, h₂, -, ht, hTf⟩ := moveB_run (M := prog) (self := .unreverse)
    (next := .code true (.emit .hv)) rfl (by decide) (delimit es).reverse (delimit es).reverse []
    false U (by simpa using hu') rfl rfl
  refine ⟨w, T, (h₁.trans h₂).le ?_, ?_, fun j hj₁ hj₂ hj₃ => ?_⟩
  · rw [List.length_reverse, length_delimit]; omega
  · rw [ht, hf _ (by decide) (by decide), ho]; simp
  · rw [hTf j hj₂ hj₃, hf j hj₁ hj₂]

private theorem encodeList_bound (B : ℕ) (es : List (ℕ × ℕ))
    (h : ∀ e ∈ es, e.1 ≤ B ∧ e.2 ≤ B) :
    (bitEncode es).length ≤ es.length * (6 * B + 3) := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have he := h e (by simp)
    have h₁ : (bitEncode e.1).length ≤ B := (EmitSS.encodeNat_length_le e.1).trans he.1
    have h₂ : (bitEncode e.2).length ≤ B := (EmitSS.encodeNat_length_le e.2).trans he.2
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change (delimit (bitEncode e) ++ bitEncode es).length ≤ _
    rw [List.length_cons, Nat.succ_mul, List.length_append, length_delimit]
    change 2 * (delimit (bitEncode e.1) ++ bitEncode e.2).length + 1 + _ ≤ _
    rw [List.length_append, length_delimit]
    omega

private theorem bisectEdges_encode_bound {n k : ℕ} (hk : k ≤ n) (bits : List Bool)
    (hbits : bits.length = (pairs n).length) :
    (bitEncode (bisectEdges n k bits)).length ≤
      (2 * bits.length + bisectCliqueC n k * bisectCliqueC n k +
        bisectCliqueD n k * bisectCliqueD n k) * (12 * bisectHalf n + 3) := by
  have hlen : (bisectEdges n k bits).length ≤
      2 * bits.length + bisectCliqueC n k * bisectCliqueC n k +
        bisectCliqueD n k * bisectCliqueD n k := by
    unfold bisectEdges
    rw [List.length_append, List.length_append]
    have h1 := graphEdges_length_le n bits
    have h2 := cliqueEdges_length_le n (bisectCliqueC n k)
    have h3 := cliqueEdges_length_le (bisectLoD n k) (bisectCliqueD n k)
    omega
  refine (encodeList_bound (2 * bisectHalf n) _ fun e he => ?_).trans ?_
  · have hb := bisectEdges_bounds hk bits he
    exact ⟨(hb.1.trans hb.2).le, hb.2.le⟩
  · have heq : 6 * (2 * bisectHalf n) + 3 = 12 * bisectHalf n + 3 := by omega
    rw [heq]
    exact Nat.mul_le_mul_right _ hlen

private theorem mem_parse {x bits : List Bool} {k n : ℕ}
    (h : Prepare.parse x = some (k, n, bits)) :
    decodeKG x = some (k, n, bits) ∧ bits.length = (pairs n).length ∧ k ≤ n := by
  unfold Prepare.parse at h
  have := Option.filter_eq_some_iff.mp h
  simpa [and_assoc] using this

private theorem clique_step_bound {L m s : ℕ} (hm : m ≤ 3 * (L + 1)) (hs : s ≤ 6 * (L + 1)) :
    m * (m * (1432 * s + 1340) + 3 * s + 10) + 1 ≤ 95000 * (L + 1) ^ 3 := by
  have hL12 : L + 1 ≤ (L + 1) ^ 2 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (show 1 ≤ 2 by decide)
  have h1 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (by omega)
  have ha1 : 1432 * s + 1340 ≤ 9932 * (L + 1) := by linarith
  have ha2 : m * (1432 * s + 1340) ≤ 29796 * (L + 1) ^ 2 :=
    calc m * (1432 * s + 1340)
        ≤ (3 * (L + 1)) * (9932 * (L + 1)) := Nat.mul_le_mul hm ha1
      _ = 29796 * (L + 1) ^ 2 := by ring
  have hi : m * (1432 * s + 1340) + 3 * s + 10 ≤ 30000 * (L + 1) ^ 2 := by linarith
  have hmain : m * (m * (1432 * s + 1340) + 3 * s + 10) ≤ 90000 * (L + 1) ^ 3 :=
    calc m * (m * (1432 * s + 1340) + 3 * s + 10)
        ≤ (3 * (L + 1)) * (30000 * (L + 1) ^ 2) := Nat.mul_le_mul hm hi
      _ = 90000 * (L + 1) ^ 3 := by ring
  linarith

private theorem total_step_bound {L n mC mD loD twoM bndK edLen : ℕ}
    (hn : n ≤ L) (hmC : mC ≤ 3 * (L + 1)) (hmD : mD ≤ 3 * (L + 1))
    (h2M : twoM ≤ 6 * (L + 1)) (hloDmD : loD + mD = twoM) (hnmC : n + mC = loD)
    (hK : bndK ≤ L) (hE : edLen ≤ 800 * (L + 1) ^ 3) :
    200 * (L + 1) ^ 2 +
      (mD * (mD * (1432 * (loD + mD) + 1340) + 3 * (loD + mD) + 10) + 1) +
      (2 * n + 2) +
      (mC * (mC * (1432 * (n + mC) + 1340) + 3 * (n + mC) + 10) + 1) +
      (2 * n + 2) +
      (n * (n * (4296 * n + 1247) + (6 * n + 10)) + 1) +
      (710 * bndK + 306) +
      (3 * edLen + 3) +
      (710 * twoM + 306) ≤ 250000 * (L + 1) ^ 3 := by
  have hL12 : L + 1 ≤ (L + 1) ^ 2 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (show 1 ≤ 2 by decide)
  have hL1 : L + 1 ≤ (L + 1) ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (show 1 ≤ 3 by decide)
  have h1 : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (by omega)
  have hcD := hloDmD ▸ clique_step_bound hmD h2M
  have hcC := hnmC ▸ clique_step_bound hmC (by omega : loD ≤ 6 * (L + 1))
  have hw : n * (n * (4296 * n + 1247) + (6 * n + 10)) + 1 ≤ 7000 * (L + 1) ^ 3 := by
    have hn1 : n ≤ L + 1 := by omega
    have ha1 : 4296 * n + 1247 ≤ 5543 * (L + 1) := by linarith
    have ha2 : n * (4296 * n + 1247) ≤ 5543 * (L + 1) ^ 2 :=
      calc n * (4296 * n + 1247)
          ≤ (L + 1) * (5543 * (L + 1)) := Nat.mul_le_mul hn1 ha1
        _ = 5543 * (L + 1) ^ 2 := by ring
    have hi : n * (4296 * n + 1247) + (6 * n + 10) ≤ 6000 * (L + 1) ^ 2 := by linarith
    have hmain : n * (n * (4296 * n + 1247) + (6 * n + 10)) ≤ 6000 * (L + 1) ^ 3 :=
      calc n * (n * (4296 * n + 1247) + (6 * n + 10))
          ≤ (L + 1) * (6000 * (L + 1) ^ 2) := Nat.mul_le_mul hn1 hi
        _ = 6000 * (L + 1) ^ 3 := by ring
    linarith
  have hp : 200 * (L + 1) ^ 2 ≤ 200 * (L + 1) ^ 3 :=
    Nat.mul_le_mul_left 200 (Nat.pow_le_pow_right (by omega) (by decide))
  linarith

/- Input-only initial stacks. -/
def init (x : List Bool) : (k : K) → List (Γ k)
  | .prep p => Prepare.init x p
  | _ => []

private theorem bounded_total (x : List Bool) (v : Bool) :
    ∃ w T, RunLe prog (250000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), v, init x⟩ ⟨some .done, w, T⟩ ∧
      T (.code .O) = cliqueToMinBisection x := by
  let L := x.length
  obtain ⟨w₁, P, rp, hp⟩ := Prepare.run x v
  obtain ⟨S₁, r₁, a₁, f₁⟩ := runLe_embed prepLabel prep_ok rp (S' := init x)
    (fun _ => (List.map_id _).symm)
  cases h : Prepare.parse x with
  | none =>
    have hOut : cliqueToMinBisection x = [] := by
      unfold Prepare.parse at h
      unfold cliqueToMinBisection
      cases hc : decodeKG x with
      | none => rfl
      | some q =>
        obtain ⟨k, n, bits⟩ := q
        by_cases hh : bits.length = (pairs n).length ∧ k ≤ n
        · simp [hc, hh.1] at h; omega
        · simp [hh]
    simp only [h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, prepLabel] at r₁
    have hpows : (L + 1) ^ 2 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hb := Nat.mul_le_mul (show 200 ≤ 250000 by decide) hpows
    refine ⟨w₁, S₁, r₁.mono hb, ?_⟩
    rw [f₁ _ (by intro j; simp [prepEmb]), hOut]
    rfl
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain ⟨hd, hbits, hkn⟩ := mem_parse h
    have hx := decodeKG_eq_some_iff.mp hd
    have hlen : L = k + n + bits.length + 2 := by
      dsimp [L]; rw [hx]; simp [encodeKG]; omega
    have hkL : k ≤ L := by omega
    have hnL : n ≤ L := by omega
    have hbL : bits.length ≤ L := by omega
    have ha (j : Prepare.K) : S₁ (.prep j) = P j := (a₁ j).trans (List.map_id _)
    have hf (j : K) (hj : ∀ a, K.prep a ≠ j) : S₁ j = init x j := f₁ j hj
    obtain ⟨hmat, hn₁, hK₁, hmC₁, hmD₁, hloD₁, h2M₁⟩ := hp k n bits h
    simp only [h, Option.isSome_some, ↓reduceIte, prepLabel] at r₁
    let mC := bisectCliqueC n k
    let mD := bisectCliqueD n k
    let loD := bisectLoD n k
    let twoM := 2 * bisectHalf n
    let bndK := bisectBound n k
    -- Stage 1: EmitClique on D ([loD, loD + mD))
    obtain ⟨w₂, rcD⟩ := EmitClique.run loD mD [] w₁
    have h0D : Agree (cliqueEmb false) (EmitClique.st loD 0 mD 0 []) S₁ := by
      intro slot
      cases slot with
      | u => exact ((ha .loD).trans hloD₁).trans (List.map_id _).symm
      | rem => exact ((ha .mD).trans hmD₁).trans (List.map_id _).symm
      | v | inner | temp => exact (hf _ (by intro a; decide +revert)).trans (List.map_id _).symm
      | edge l =>
        have hv := hf (.walk (.r (.edge l))) (by intro a; simp)
        cases l with
        | «local» l => cases l <;> exact hv
        | _ => exact hv
    obtain ⟨S₂, r₂, a₂, f₂⟩ := runLe_embed (cliqueLabel false) (clique_ok false) rcD h0D
    let edD := bitEncode (cliqueEdges loD mD)
    have hED : S₂ (.walk (.r (.edge .output))) = edD := by
      simpa [edD, cliqueEmb, cliqueSlot, EmitClique.st] using
        (a₂ (.edge .output)).trans (List.map_id _)
    have hS₂_other (j : K) (hj : ∀ a, cliqueSlot false a ≠ j) : S₂ j = S₁ j := f₂ j hj
    -- Copy n -> .clique .u
    have hS₂_n : S₂ (.prep .n) = cnt EmitSS.U n :=
      (hS₂_other _ (by intro a; cases a <;> simp [cliqueSlot])).trans ((ha .n).trans hn₁)
    have hS₂_cu : S₂ (.clique .u) = [] :=
      (hS₂_other _ (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
    have hS₂_ct : S₂ (.clique .temp) = [] := (a₂ .temp).trans (List.map_id _)
    let S₃ := update S₂ (.clique .u) (cnt EmitSS.U n)
    have r₃ : Run prog (2 * n + 2) ⟨some .copyN1, w₂, S₂⟩
        ⟨some (.clique true .outerHead), Flag.tag false, S₃⟩ :=
      copy_run (M := prog) (l₁ := .copyN1) (l₂ := .restoreN1) (next := .clique true .outerHead)
        rfl rfl (by decide) (by decide) (by decide) n 0 w₂ S₂ hS₂_n hS₂_cu hS₂_ct
    -- Stage 2: EmitClique on C ([n, n + mC))
    obtain ⟨w₄, rcC⟩ := EmitClique.run n mC edD (Flag.tag false)
    have h0C : Agree (cliqueEmb true) (EmitClique.st n 0 mC 0 edD) S₃ := by
      intro slot
      cases slot with
      | u =>
        change S₃ (.clique .u) = (cnt EmitSS.U n).map id
        simp [S₃]
      | rem =>
        change S₃ (.prep .mC) = (cnt EmitSS.U mC).map id
        rw [List.map_id]
        exact (hS₂_other _ (by intro a; cases a <;> simp [cliqueSlot])).trans ((ha .mC).trans hmC₁)
      | v =>
        simpa [S₃, cliqueEmb, cliqueSlot, EmitClique.st] using (a₂ .v).trans (List.map_id _)
      | inner =>
        simpa [S₃, cliqueEmb, cliqueSlot, EmitClique.st] using (a₂ .inner).trans (List.map_id _)
      | temp =>
        simpa [S₃, cliqueEmb, cliqueSlot, EmitClique.st] using (a₂ .temp).trans (List.map_id _)
      | edge l =>
        have hl := (a₂ (.edge l)).trans (List.map_id _)
        cases l with
        | output =>
          change S₃ (.walk (.r (.edge .output))) = edD.map id
          rw [List.map_id]
          exact hED
        | second | buffer =>
          simpa [S₃, cliqueEmb, cliqueSlot, EmitClique.st] using hl
        | «local» l =>
          cases l <;> simpa [S₃, cliqueEmb, cliqueSlot, EmitClique.st] using hl
    obtain ⟨S₄, r₄, a₄, f₄⟩ := runLe_embed (cliqueLabel true) (clique_ok true) rcC h0C
    let edCD := bitEncode (cliqueEdges n mC) ++ edD
    have hS₄_other (j : K) (hj : ∀ a, cliqueSlot true a ≠ j) : S₄ j = S₃ j := f₄ j hj
    -- Copy n -> .walk (.r .i)
    have hS₄_n : S₄ (.prep .n) = cnt EmitSS.U n :=
      (hS₄_other _ (by intro a; cases a <;> simp [cliqueSlot])).trans (by simp [S₃, hS₂_n])
    have hS₄_wi : S₄ (.walk (.r .i)) = [] :=
      (hS₄_other _ (by intro a; cases a <;> simp [cliqueSlot])).trans (by
        rw [show S₃ (.walk (.r .i)) = S₂ (.walk (.r .i)) from rfl]
        exact (hS₂_other _ (by intro a; cases a <;> simp [cliqueSlot])).trans
          (hf _ (by intro a; simp)))
    have hS₄_ct : S₄ (.clique .temp) = [] := (a₄ .temp).trans (List.map_id _)
    let S₅ := update S₄ (.walk (.r .i)) (cnt EmitSS.U n)
    have r₅ : Run prog (2 * n + 2) ⟨some .copyN2, w₄, S₄⟩
        ⟨some (.walk .head), Flag.tag false, S₅⟩ :=
      copy_run (M := prog) (l₁ := .copyN2) (l₂ := .restoreN2) (next := .walk .head)
        rfl rfl (by decide) (by decide) (by decide) n 0 w₄ S₄ hS₄_n hS₄_wi hS₄_ct
    -- Stage 3: PairWalk on (n, bits.reverse)
    have hrev : bits.reverse.length =
        (DensestKSubgraph.Internal.CliqueWalk.revPairsPrefix n n).length := by
      simpa [DensestKSubgraph.Internal.CliqueWalk.revPairs_eq] using hbits
    obtain ⟨w₆, rw₆⟩ := PairWalk.run n n le_rfl bits.reverse edCD (Flag.tag false) hrev
    have hS₅_untouched (j : K) (hj1 : j ≠ .walk (.r .i)) (hj2 : ∀ a, cliqueSlot true a ≠ j)
        (hj3 : j ≠ .clique .u) (hj4 : ∀ a, cliqueSlot false a ≠ j) : S₅ j = S₁ j := by
      change update S₄ (.walk (.r .i)) (cnt EmitSS.U n) j = S₁ j
      rw [update_of_ne hj1, f₄ j hj2]
      change update S₂ (.clique .u) (cnt EmitSS.U n) j = S₁ j
      rw [update_of_ne hj3, f₂ j hj4]
    have h0W : Agree walkEmb (PairWalk.st bits.reverse n n 0 0 (n - n) edCD) S₅ := by
      intro slot
      cases slot with
      | d =>
        rw [Nat.sub_self]; change S₅ (.walk .d) = []
        exact (hS₅_untouched _ (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
          (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
      | temp =>
        change S₅ (.walk .temp) = []
        exact (hS₅_untouched _ (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
          (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
      | r slot =>
        cases slot with
        | bits =>
          change S₅ (.prep .matrix) = bits.reverse.map id; rw [List.map_id]
          exact (hS₅_untouched _ (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
            (by intro a; cases a <;> simp [cliqueSlot])).trans ((ha .matrix).trans hmat)
        | n => change S₅ (.prep .n) = (cnt EmitSS.U n).map id; rw [List.map_id]; exact hS₄_n
        | i => change S₅ (.walk (.r .i)) = (cnt EmitSS.U n).map id; simp [S₅]
        | j =>
          change S₅ (.walk (.r .j)) = []
          exact (hS₅_untouched _ (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
            (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
        | left =>
          change S₅ (.walk (.r .left)) = []
          exact (hS₅_untouched _ (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
            (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
        | temp =>
          change S₅ (.walk (.r .temp)) = []
          exact (hS₅_untouched _ (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
            (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
        | edge l =>
          have hl := (a₄ (.edge l)).trans (List.map_id _)
          cases l with
          | output =>
            change S₅ (.walk (.r (.edge .output))) = edCD.map id
            rw [List.map_id]
            simpa [S₅, cliqueEmb, cliqueSlot, EmitClique.st, edCD] using hl
          | second | buffer =>
            simpa [S₅, walkEmb, walkSlot, cliqueEmb, cliqueSlot, EmitClique.st, PairWalk.st,
              PairRow.st] using hl
          | «local» l =>
            cases l <;> simpa [S₅, walkEmb, walkSlot, cliqueEmb, cliqueSlot, EmitClique.st,
              PairWalk.st, PairRow.st] using hl
    obtain ⟨S₆, r₆, a₆, f₆⟩ := runLe_embed walkLabel walk_ok rw₆ h0W
    let edAll := bitEncode (bisectEdges n k bits)
    have hEAll : S₆ (.walk (.r (.edge .output))) = edAll := by
      have he := (a₆ (.r (.edge .output))).trans (List.map_id _)
      change S₆ (.walk (.r (.edge .output))) = PairWalk.emitPrefix n n bits.reverse edCD at he
      rw [he, PairWalk.emitPrefix_eq n bits edCD hbits]
      dsimp only [edAll, edCD, edD, bisectEdges]
      rw [bitEncode_list_append, bitEncode_list_append, List.append_assoc]
    have hS₆_untouched (j : K) (hj1 : ∀ a, walkSlot a ≠ j) (hj2 : j ≠ .walk (.r .i))
        (hj3 : ∀ a, cliqueSlot true a ≠ j) (hj4 : j ≠ .clique .u)
        (hj5 : ∀ a, cliqueSlot false a ≠ j) : S₆ j = S₁ j := by
      rw [f₆ j hj1]
      change update S₄ (.walk (.r .i)) (cnt EmitSS.U n) j = S₁ j
      rw [update_of_ne hj2, f₄ j hj3]
      change update S₂ (.clique .u) (cnt EmitSS.U n) j = S₁ j
      rw [update_of_ne hj4, f₂ j hj5]
    have hK₆ : S₆ (.prep .boundK) = cnt EmitSS.U bndK :=
      (hS₆_untouched _ (by intro a; rcases a with a | _ | _ <;> (try cases a) <;> simp [walkSlot])
        (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
        (by intro a; cases a <;> simp [cliqueSlot])).trans ((ha .boundK).trans hK₁)
    have h2M₆ : S₆ (.prep .twoM) = cnt EmitSS.U twoM :=
      (hS₆_untouched _ (by intro a; rcases a with a | _ | _ <;> (try cases a) <;> simp [walkSlot])
        (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
        (by intro a; cases a <;> simp [cliqueSlot])).trans ((ha .twoM).trans h2M₁)
    have hcode₆ (j : EmitSS.K) : S₆ (.code j) = [] :=
      (hS₆_untouched _ (by intro a; rcases a with a | _ | _ <;> (try cases a) <;> simp [walkSlot])
        (by simp) (by intro a; cases a <;> simp [cliqueSlot]) (by simp)
        (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
    have hbuf₆ : S₆ .buffer = [] :=
      (hS₆_untouched _ (by intro a; rcases a with a | _ | _ <;> (try cases a) <;> simp [walkSlot])
        (by decide) (by intro a; cases a <;> simp [cliqueSlot]) (by decide)
        (by intro a; cases a <;> simp [cliqueSlot])).trans (hf _ (by intro a; simp))
    -- Stage 4: emit K raw
    obtain ⟨w₇, S₇, r₇, o₇, s₇, f₇⟩ := embed_num false bndK [] w₆ S₆
      ((List.map_id _).trans hK₆) ⟨hcode₆ _, hcode₆ _, hcode₆ _⟩ (hcode₆ _)
    have ok₇ : S₇ (.code .O) = encodeNat bndK := by simpa [payload] using o₇
    have he₇ : S₇ (.walk (.r (.edge .output))) = edAll :=
      (f₇ _ (by intro j; cases j <;> decide)).trans hEAll
    have hb₇ : S₇ .buffer = [] := (f₇ _ (by intro j; cases j <;> decide)).trans hbuf₆
    have h2M₇ : S₇ (.prep .twoM) = cnt EmitSS.U twoM :=
      (f₇ _ (by intro j; cases j <;> decide)).trans h2M₆
    -- Stage 5: frame E and move onto O
    obtain ⟨w₈, S₈, r₈, o₈, f₈⟩ := assemble_edges edAll (encodeNat bndK) w₇ S₇ he₇ ok₇ hb₇
    have hs₈ : scratch S₈ := ⟨(f₈ _ (by decide) (by decide) (by decide)).trans s₇.1,
      (f₈ _ (by decide) (by decide) (by decide)).trans s₇.2.1,
      (f₈ _ (by decide) (by decide) (by decide)).trans s₇.2.2⟩
    have h2M₈ : S₈ (.prep .twoM) = cnt EmitSS.U twoM :=
      (f₈ _ (by decide) (by decide) (by decide)).trans h2M₇
    -- Stage 6: emit 2M framed
    obtain ⟨w₉, S₉, r₉, o₉, -, -⟩ := embed_num true twoM (delimit edAll ++ encodeNat bndK) w₈ S₈
      ((List.map_id _).trans h2M₈) hs₈ o₈
    have hchain := (((((((r₁.trans r₂).trans (r₃.le le_rfl)).trans r₄).trans
      (r₅.le le_rfl)).trans r₆).trans r₇).trans r₈).trans r₉
    refine ⟨w₉, S₉, hchain.mono ?_, ?_⟩
    · have hmC_le : mC ≤ 3 * (L + 1) := by dsimp only [mC]; unfold bisectCliqueC; omega
      have hmD_le : mD ≤ 3 * (L + 1) := by dsimp only [mD]; unfold bisectCliqueD; omega
      have h2M_le : twoM ≤ 6 * (L + 1) := by dsimp only [twoM]; unfold bisectHalf; omega
      have hloDmD : loD + mD = twoM := bisectLoD_add_D hkn
      have hnmC : n + mC = loD := rfl
      have hK_le : bndK ≤ L := (bisectBound_le_pairs hkn).trans (by omega)
      have hL12 : L + 1 ≤ (L + 1) ^ 2 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ L + 1) (show 1 ≤ 2 by decide)
      have hE_le : edAll.length ≤ 800 * (L + 1) ^ 3 := by
        have h1 := bisectEdges_encode_bound hkn bits hbits
        have hmC2 : mC * mC ≤ 9 * (L + 1) ^ 2 :=
          calc mC * mC ≤ (3 * (L + 1)) * (3 * (L + 1)) := Nat.mul_le_mul hmC_le hmC_le
            _ = 9 * (L + 1) ^ 2 := by ring
        have hmD2 : mD * mD ≤ 9 * (L + 1) ^ 2 :=
          calc mD * mD ≤ (3 * (L + 1)) * (3 * (L + 1)) := Nat.mul_le_mul hmD_le hmD_le
            _ = 9 * (L + 1) ^ 2 := by ring
        have h2 : 2 * bits.length + mC * mC + mD * mD ≤ 20 * (L + 1) ^ 2 := by omega
        have h3 : 12 * bisectHalf n + 3 ≤ 40 * (L + 1) := by
          have : 2 * bisectHalf n = twoM := rfl
          omega
        calc edAll.length
            ≤ (2 * bits.length + mC * mC + mD * mD) * (12 * bisectHalf n + 3) := h1
          _ ≤ (20 * (L + 1) ^ 2) * (40 * (L + 1)) := Nat.mul_le_mul h2 h3
          _ = 800 * (L + 1) ^ 3 := by ring
      exact total_step_bound hnL hmC_le hmD_le h2M_le hloDmD hnmC hK_le hE_le
    · rw [cliqueToMinBisection, hd]
      simp only [hbits, hkn, and_self, ite_true]
      change S₉ (.code .O) = delimit (encodeNat twoM) ++ (delimit edAll ++ encodeNat bndK)
      simpa [payload] using o₉

/- Polynomial-time computability of `cliqueToMinBisection` in the canonical TM2 model. -/
public theorem isPolyTime_cliqueToMinBisection : IsPolyTime cliqueToMinBisection := by
  let c : Host.Comp := {
    K := K
    Γ := Γ
    finΓ := fun j => by
      rcases j with p | cl | w | a | _
      · cases p <;> infer_instance
      · cases cl with
        | edge e => cases e with | «local» l => cases l <;> infer_instance | _ => infer_instance
        | _ => infer_instance
      · cases w with
        | r r =>
          cases r with
          | edge e => cases e with | «local» l => cases l <;> infer_instance | _ => infer_instance
          | _ => infer_instance
        | _ => infer_instance
      · cases a <;> infer_instance
      · infer_instance
    L := Lab
    prog := prog
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  refine Host.isPolyTime_reduction (c := c) (cX := .prep .input) (cO := .code .O)
    (gX := id) (start := .prep .rk) (done := .done) (Equiv.refl Bool)
    cliqueToMinBisection (Polynomial.C 250000 * (Polynomial.X + 1) ^ 3) rfl ?_
  intro x
  obtain ⟨w, S, h, ho⟩ := bounded_total x false
  have hin : update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id) = init x := by
    funext j
    cases j with
    | prep j => cases j <;> simp [init, Prepare.init]
    | _ => rfl
  change ∃ w S, RunLe prog ((Polynomial.C (250000 : ℕ) * (Polynomial.X + 1) ^ 3).eval x.length)
    ⟨some (.prep .rk), false, update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id)⟩
    ⟨some .done, w, S⟩ ∧ S (.code .O) = (cliqueToMinBisection x).map (Equiv.refl Bool).symm
  rw [hin]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Equiv.refl_symm, Equiv.coe_refl, List.map_id]
    using (⟨w, S, h, ho⟩ : ∃ w S, RunLe prog (250000 * (x.length + 1) ^ 3)
      ⟨some (.prep .rk), false, init x⟩ ⟨some .done, w, S⟩ ∧
      S (.code .O) = cliqueToMinBisection x)

/- Polynomial-time many-one reduction from `cliqueDec` to `minBisectionDec`. -/
public theorem cliqueDec_polyManyOneRed_minBisection :
    PolyManyOneRed cliqueDec minBisectionDec :=
  ⟨cliqueToMinBisection, isPolyTime_cliqueToMinBisection, cliqueDec_eq_minBisectionDec⟩

end Cslib.Complexity.MinBisection.Internal.Reduction
