/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.Input

/-!
# Unrolling a verifier uniformly

For a polynomial-time verifier whose encoding includes its accepting output symbol, `tape_readout`
identifies the final wire with the verifier's answer on each fixed input and coin string. It
requires the input and coin wires to hold those strings, the separator wire to be false, and the
number of simulated steps to be at least the verifier's time bound on the encoded pair.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Nand Simulation
open Cslib.Complexity.DenseSAT Cslib.Complexity.CookLevin.Situation Turing Tableau
namespace Compiler
variable {R : List Bool × List Bool → Bool} (V : Ver R) (E : Enc V.tm)

/-- Stack height sufficient for the whole time-bounded run. -/
def high (d T : ℕ) := capH d T (depth V.tm)
/-- The chosen stack cap strictly exceeds the maximum read depth of a verifier statement. -/
theorem deep (d T : ℕ) : depth V.tm < high V d T := by
  unfold high capH; rw [Nat.succ_mul]; omega

/-- Grid for the input width, coin count, and time bound in question. -/
def machineGrid (n m T : ℕ) := grid E (high V (raw n m) T) (deep V _ _)

/-- The gate-address list for the time-unrolled transition computation. -/
def body (n m T : ℕ) := (machineGrid V E n m T).code
  (initial V E n m) (constantLoc n m) (2 * raw n m) T

/-- First form the complemented inputs, then evaluate all tableau rows. -/
def tape (n m T : ℕ) := complements (raw n m) ++ body V E n m T

/-- Field for the accepting symbol at the top of the output stack. -/
def acceptCol := col E (E.kc V.tm.k₁) 0 (E.enc V.tm.k₁ (V.outputAlphabet.symm true))
/-- Physical address holding the acceptance field in the last row. -/
def lastAddr (n m T : ℕ) := (machineGrid V E n m T).address (initial V E n m) (2 * raw n m) T
    (acceptCol V E)

/-- The complement prefix and the unrolled machine body form a single well-formed NAND tape. -/
theorem tape_valid (n m T : ℕ) : Valid (raw n m) (tape V E n m T) := by
  have hl : (complements (raw n m)).length = raw n m := by simp [complements]
  rw [tape, valid_append, hl, ← two_mul]
  exact ⟨compPrefix _ _ le_rfl, Grid.codeValid _ (fun j _ => initial_lt V E n m j) (const_lt n m) T⟩

/-- The tape length is the initial complement count plus the depth times the size of a generated
row. -/
theorem tape_length (n m T : ℕ) : (tape V E n m T).length =
    raw n m + T * ((high V (raw n m) T * stride E) * (rowFormula E).size) := by
  simp only [tape, List.length_append, complements, List.length_map, List.length_range, body,
      Grid.codeLen]
  rfl

/-- The accepting output symbol belongs to the effective alphabet. -/
def EncAccept := ∃ i, E.dec V.tm.k₁ i = V.outputAlphabet.symm true

/-- The output symbol's accepting field has an address inside the flattened row. -/
theorem acceptCol_lt (he : EncAccept V E) (n m T : ℕ) :
    acceptCol V E < (machineGrid V E n m T).width :=
  col_lt E (E.kc_lt _) ((Nat.zero_le _).trans_lt (deep V _ _)) (E.enc_lt _ _ he)

/-- After a sufficiently long simulation the final Boolean wire equals the verifier's actual
answer on that input and coin string. -/
theorem tape_readout (x r : List Bool) (v : ℕ → Bool) (hn : v x.length = false)
    (hx : ∀ i < x.length, v i = x.getD i false) (hr : ∀ i < r.length, v (x.length + 1 + i) =
        r.getD i false)
    (T : ℕ) (ht : V.time.eval (raw x.length r.length) ≤ T) (he : EncAccept V E) :
    evalTape (raw x.length r.length) (tape V E x.length r.length T) v (lastAddr V E x.length
        r.length T) = R (x, r) := by
  let d := raw x.length r.length
  let H := high V d T
  let s := word V x r
  let G := machineGrid V E x.length r.length T
  let z := acceptCol V E
  let y := encodeRow E (initList V.tm s)
  let val := fun t => flatten E (runLayers E H y t)
  let pre := evalTape d (complements d) v
  have hinit (j : ℕ) : pre (initial V E x.length r.length j) = val 0 j :=
      initial_spec V E x r v hn hx hr j
  have hstep (t j : ℕ) : G.next (val t) j = val (t + 1) j := grid_next E H (deep V _ _) _ _
  have hsim := G.codeSpec (fun j _ => initial_lt V E x.length r.length j)
      (const_lt x.length r.length)
    pre (const_val v hn) val (fun j _ => hinit j) (fun t j _ =>
        hstep t j) T z (acceptCol_lt V E he _ _ _)
  rw [tape, eval_append, show (complements d).length = d by simp [complements]]
  change evalTape (d + d) _ pre _ = _
  rw [← two_mul]
  refine hsim.trans ?_
  change flatten E (runLayers E H y T) (col E _ 0 _) = _
  rw [flatten_col E _ (E.kc_lt _) (E.enc_lt _ _ he)]
  let out := V.outputAlphabet.symm (R (x, r))
  have ho : TM2OutputsInTime V.tm s (some [out]) (V.time.eval (raw x.length r.length)) := by
    have h := V.outputsFun (x, r)
    have hl : (Verifier.pairEncode (x, r)).length = d := by
      simpa only [word, List.length_map] using word_len V x r
    rw [hl] at h
    exact h
  have hH : H = capH s.length T (depth V.tm) := congrArg (fun n => capH n T _) (word_len V x r).symm
  rw [hH, runLayers_halt E s out ho ht]
  have good := E.run_good s T
  rw [runI_haltList V.tm s [out] ho ht] at good
  have eqv := enc_inj_eff E he (good V.tm.k₁ out (by simp [haltList]))
  simp only [eqv, out, Equiv.apply_eq_iff_eq]
  cases R (x, r) <;> rfl

end Compiler

end

section

open Nand Cslib.Complexity.PolynomialEncoding MetaMathlibExt
open Turing Cslib.Complexity.CookLevin.Situation
namespace Compiler
variable {M : FinTM2} (E : Enc M) {α : Type} [BitstringEncoding α]

private theorem polyLT {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x < g x)) := (hf.pair hg).comp PolyRaw.natLt
private theorem polyEQ {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun x => decide (f x = g x)) := (hf.pair hg).comp PolyRaw.natEq

/-- The total stack-coordinate decoder is bounded even on addresses used for control bits. -/
theorem roleK_bdd (z : ℕ) : roleK E z < E.KK := by
  by_cases h : E.A0 ≤ roleS E z
  · exact roleK_lt E z h
  · have hk := E.kc_lt M.k₀
    simpa [roleK, Nat.sub_eq_zero_of_le (by omega : roleS E z ≤ E.A0)] using
      (show 0 < E.KK by omega)

/-- Routing a fixed formula pin is polynomial-time given polynomial-time encodings of constants,
previous wires and dimensions. -/
theorem route_raw (p : Port M E) {H z : α → ℕ} (hH : PolyRaw H) (hz : PolyRaw z)
    (b : α → Bool → ℕ) (hb : ∀ {f : α → Bool}, PolyRaw f → PolyRaw (fun x => b x (f x)))
    (prev : α → ℕ → ℕ) (hp : ∀ {f : α → ℕ}, PolyRaw f → PolyRaw (fun x => prev x (f x))) :
    PolyRaw (fun x => match rowSrc E (H x) (z x) p with
      | .literal c => b x c | .prev u => prev x u) := by
  cases p with
  | const c => exact hb (PolyRaw.const c)
  | label i => exact hp (PolyRaw.const _)
  | cell i k j => exact hp (PolyRaw.const _)
  | payload i =>
    have hS : PolyRaw (fun x => roleS E (z x)) := polyMod hz (PolyRaw.const _)
    have hJ : PolyRaw (fun x => roleJ E (z x)) := hz.natDiv (PolyRaw.const _)
    have hK : PolyRaw (fun x => roleK E (z x)) :=
        (hS.natSub (PolyRaw.const _)).natDiv (PolyRaw.const _)
    have hB : PolyRaw (fun x => roleB E (z x)) := polyMod (hS.natSub (PolyRaw.const _))
        (PolyRaw.const _)
    let g (k : ℕ) (x : α) :=
      let j := roleJ E (z x)
      let c := roleB E (z x)
      if j < E.pl i k then b x (decide (c = E.pu i k j))
      else if j < H x - max (E.pl i k) (E.cn i k) + E.pl i k then
        prev x (col E k (j - E.pl i k + E.cn i k) c)
      else b x (decide (c = 0))
    have hg (k : ℕ) : PolyRaw (g k) := by
      let d (x : α) := if roleJ E (z x) < H x - max (E.pl i k) (E.cn i k) + E.pl i k then
        prev x (col E k (roleJ E (z x) - E.pl i k + E.cn i k) (roleB E (z x))) else
            b x (decide (roleB E (z x) = 0))
      have hd : PolyRaw d := by
        exact conditional (polyLT hJ ((hH.natSub (PolyRaw.const _)).natAdd (PolyRaw.const _)))
          (hp ((((hJ.natSub (PolyRaw.const _)).natAdd (PolyRaw.const _)).natMul
              (PolyRaw.const _)).natAdd
            ((PolyRaw.const (E.A0 + k * E.g)).natAdd hB))) (hb (polyEQ hB (PolyRaw.const 0)))
      exact polyChoice (E.pl i k) hJ (fun j x => b x (decide (roleB E (z x) = E.pu i k j)))
        (fun j _ => hb (polyEQ hB (PolyRaw.const _))) hd
    have hg' := polyChoiceOfLt E.KK hK (fun x => roleK_bdd E (z x)) g (fun j _ => hg j)
    have ht := conditional (polyLT hS (PolyRaw.const E.A0)) (hb (polyEQ hS (PolyRaw.const
        (E.na i)))) hg'
    refine ht.congr fun x => ?_
    simp only [rowSrc, payloadSrc, g]
    split_ifs <;> rfl

open MetaMathlibExt.BitstringEncoding

/-- The entire shared row program is polynomial-time to generate from polynomially bounded time
and width, using uniform input and constant routing. -/
theorem gridCode_raw (H W T : α → ℕ) (hH : PolyRaw H) (hW : PolyRaw W) (hT : PolyRaw T)
    (rw rt : Polynomial ℕ) (sw : ∀ x, W x ≤ rw.eval (bitEncode x).length)
    (st : ∀ x, T x ≤ rt.eval (bitEncode x).length) (hWH : ∀ x, W x = H x * stride E)
    (hd : ∀ x, depth M < H x) (B : α → ℕ) (hB : PolyRaw B)
    (init : α → ℕ → ℕ) (lit : α → Bool → ℕ)
    (hi : ∀ {β : Type} [BitstringEncoding β] {u : β → α} {q : β → ℕ},
      PolyRaw u → PolyRaw q → PolyRaw (fun y => init (u y) (q y)))
    (hc : ∀ {β : Type} [BitstringEncoding β] {u : β → α} {q : β → Bool},
      PolyRaw u → PolyRaw q → PolyRaw (fun y => lit (u y) (q y))) :
    PolyRaw (fun x => (grid E (H x) (hd x)).code (init x) (lit x) (B x) (T x)) := by
  let F := rowFormula E
  have generate := PolyRaw.range hW rw sw
  apply PolyRaw.listFlatMap (h := fun x => List.range (T x))
    (f := fun x t => (grid E (H x) (hd x)).rowCode (init x) (lit x) (B x) t)
        (PolyRaw.range hT rt st)
  let U (y : (α × ℕ) × ℕ) := y.1.1
  let time (y : (α × ℕ) × ℕ) := y.1.2
  let col (y : (α × ℕ) × ℕ) := y.2
  have hu : PolyRaw U := PolyRaw.fst.comp PolyRaw.fst
  have ht : PolyRaw time := PolyRaw.fst.comp PolyRaw.snd
  have hz : PolyRaw col := PolyRaw.snd
  have generate' : PolyRaw (fun y : α × ℕ => List.range (H y.1 * stride E)) :=
    (PolyRaw.fst.comp generate).congr fun y => by rw [hWH]
  apply PolyRaw.listFlatMap (h := fun y : α × ℕ => List.range (H y.1 * stride E))
    (f := fun y j =>
      let g := grid E (H y.1) (hd y.1)
      F.program (g.ports (init y.1) (lit y.1) (B y.1) y.2 j) (g.base (B y.1) y.2 + j * F.size))
    generate'
  have hW' : PolyRaw (fun y => H (U y) * stride E) := (hu.comp hH).natMul (PolyRaw.const _)
  have span' := hW'.natMul (PolyRaw.const F.size)
  have base' := (hu.comp hB).natAdd (ht.natMul span')
  apply Formula.polyRaw_program _ _ _ _ (base'.natAdd (hz.natMul (PolyRaw.const F.size)))
  intro i
  apply route_raw E i (hu.comp hH) hz _ (fun h => hc hu h)
  intro q hq
  have off := ((ht.natSub (PolyRaw.const 1)).natMul span')
  have read := (((hu.comp hB).natAdd off).natAdd ((hq.natAdd (PolyRaw.const 1)).natMul
      (PolyRaw.const F.size))).natSub (PolyRaw.const 1)
  refine (conditional (P :=
      fun y => time y = 0) (polyEQ ht (PolyRaw.const 0)) (hi hu hq) read).congr fun y => ?_
  rcases y with ⟨⟨x, t⟩, j⟩
  cases t <;> simp [time, U, Grid.address, Grid.base, Grid.span, grid, F]

end Compiler

end

section

open Nand Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding MetaMathlibExt Turing
open Cslib.Complexity.CookLevin.Situation
namespace Compiler
variable {R : List Bool × List Bool → Bool} (V : Ver R) (E : Enc V.tm)
variable {α : Type} [BitstringEncoding α]

/-- Selecting the stored true or false wire has a polynomial-time address computation. -/
theorem const_raw {n m : α → ℕ} {b : α → Bool} (hn : PolyRaw n) (hm : PolyRaw m) (hb : PolyRaw b) :
    PolyRaw (fun x => constantLoc (n x) (m x) (b x)) :=
  PolyRaw.ite hb (((hn.natAdd (PolyRaw.const 1)).natAdd hm).natAdd hn) hn

/-- Selecting the wire for a unary Boolean truth table is polynomial-time in the table, dimensions
and source address. -/
theorem unary_raw {n m i : α → ℕ} {a b : α → Bool} (hn : PolyRaw n) (hm : PolyRaw m) (hi :
    PolyRaw i)
    (ha : PolyRaw a) (hb : PolyRaw b) : PolyRaw (fun x =>
        unaryLoc (n x) (m x) (i x) (a x) (b x)) := by
  have h : PolyRaw (fun x => decide (a x = b x)) := PolyRaw.boolOp (fun u v => decide (u = v)) ha hb
  exact conditional h (const_raw hn hm ha) (PolyRaw.ite ha (((hn.natAdd (PolyRaw.const 1)).natAdd
      hm).natAdd hi) hi)

/-- The address of an initial verifier field is polynomial-time in the input length, coin count
and field index. -/
theorem initial_raw {n m z : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) (hz : PolyRaw z) :
    PolyRaw (fun x => initial V E (n x) (m x) (z x)) := by
  let eqConst {f : α → ℕ} (c : ℕ) (h : PolyRaw f) : PolyRaw (fun x => decide (f x = c)) :=
      (h.pair (PolyRaw.const c)).comp PolyRaw.natEq
  have hS : PolyRaw (fun x => roleS E (z x)) := polyMod hz (PolyRaw.const _)
  have hJ : PolyRaw (fun x => roleJ E (z x)) := hz.natDiv (PolyRaw.const _)
  have hK : PolyRaw (fun x => roleK E (z x)) :=
      (hS.natSub (PolyRaw.const _)).natDiv (PolyRaw.const _)
  have hB : PolyRaw (fun x => roleB E (z x)) := polyMod (hS.natSub (PolyRaw.const _))
      (PolyRaw.const _)
  have hne : PolyRaw (fun x => decide (roleK E (z x) ≠ E.kc V.tm.k₀)) :=
    (PolyRaw.boolOp (fun u _ => !u) (eqConst (E.kc V.tm.k₀) hK) (PolyRaw.const false)).congr
        fun _ => by simp
  unfold initial
  apply conditional ((hS.pair (PolyRaw.const E.A0)).comp PolyRaw.natLt) (const_raw hn hm
      (eqConst _ hS))
  apply conditional hne (const_raw hn hm (eqConst 0 hB))
  apply conditional ((hJ.pair hn).comp PolyRaw.natLt) (unary_raw hn hm hJ (eqConst _ hB)
      (eqConst _ hB))
  apply conditional ((hJ.pair hn).comp PolyRaw.natEq) (const_raw hn hm (eqConst _ hB))
  exact conditional ((hJ.pair ((hn.natAdd (PolyRaw.const 1)).natAdd hm)).comp PolyRaw.natLt)
    (unary_raw hn hm hJ (eqConst _ hB) (eqConst _ hB)) (const_raw hn hm (eqConst 0 hB))

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
