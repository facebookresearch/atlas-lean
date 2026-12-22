/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.Defs
import MathlibExt.Complexity.LinearityTest
import CSLibExt.Coding.Hadamard
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hadamard alphabet reduction for Dinur's proof of the PCP theorem

Given a powered CSP instance `P : PoweredCSP B t` over local views `Fin B → Fin 16`, this module
constructs a concrete binary CSP `alphabetReduce B t P : RawCSP16` over `Fin 16` via a
constant-size Hadamard assignment tester (PCPP), composed as in Dinur's alphabet reduction, and
binary incidence compilation:

* Each endpoint label `Fin B → Fin 16` is encoded as a `4 * B`-bit vector and represented by a
  shared Hadamard table of `2 ^ (4 * B)` binary variables (stored in bit 0 of a `Fin 16` symbol).
* Each `PoweredEdge B t` is compiled into a fixed-size system of `49 * t` quadratic equations over
  `ZMod 2` in `N₀ = 8 * B + 48 * t` variables, checked by 8 constant-query (≤ 4-bit) local tests:
  four BLR linearity tests, tensor consistency, random quadratic combination, and two projection
  consistency tests, uniformly weighted via power-of-two repetition.
* Each 4-query binary check is compiled into 4 `Edge16` incidence constraints via one auxiliary
  `Fin 16` vertex holding the 4 queried bits.

## Main results

* `alphabetReduce`: computable reduction from `PoweredCSP B t` to `RawCSP16`.
* `alphabetReduce_wellFormed`, `alphabetReduce_edges_length`, `alphabetReduce_numVars`:
  structural well-formedness and exact variable/edge count formulas for fixed `(B, t)`.
* `alphabetReduce_complete`: satisfiability is preserved with completeness `1`.
* `alphabetReduce_sound`: unsatisfiability fraction is preserved up to the universal constant
  `alphabetReduceSoundLoss = 1 / 1024`, independent of `B`, `t`, and `P`.

## References

* [I. Dinur, *The PCP theorem by gap amplification* (§3.3, Lemma 3.6; §6, step 2 of the
  construction, Lemma 6.2)][dinur2005pcp]: composing a constraint graph with an assignment tester,
  and compiling each test into binary constraints through one auxiliary vertex. Dinur's own tester
  is built differently; the Hadamard tester here is not taken from that paper.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

/-! ### Computable Hadamard assignment tester and binary incidence compilation -/

/-- Number of bits encoding one local view `Fin B → Fin 16`. -/
abbrev arLabelBits (B : ℕ) : ℕ :=
  4 * B

/-- Number of binary variables in the per-edge quadratic equation system. -/
abbrev arWitnessVars (B t : ℕ) : ℕ :=
  2 * arLabelBits B + 48 * t

/-- Dimension `N₀ * N₀` of the flattened quadratic tensor table. -/
abbrev arTensorDim (B t : ℕ) : ℕ :=
  arWitnessVars B t * arWitnessVars B t

/-- Number of quadratic equations encoding one `PoweredEdge B t`. -/
abbrev arNumEqs (t : ℕ) : ℕ :=
  49 * t

/-- Common coin-space exponent dominating all 8 local test families. -/
def arMaxCoins (B t : ℕ) : ℕ :=
  2 * arTensorDim B t + 2 * arWitnessVars B t + arNumEqs t + 2 * arLabelBits B

/-- Number of `Edge16` constraints emitted per `PoweredEdge B t`. -/
def alphabetReduceEdgeMult (B t : ℕ) : ℕ :=
  32 * 2 ^ arMaxCoins B t

/-- Number of private variables (proof tables and incidence vertices) allocated per edge. -/
def arEdgeVarBlock (B t : ℕ) : ℕ :=
  2 ^ arWitnessVars B t + 2 ^ arTensorDim B t + 8 * 2 ^ arMaxCoins B t

/-- Universal soundness loss factor, independent of `B`, `t`, and `P`. -/
def alphabetReduceSoundLoss : ℚ :=
  1 / 1024

/-- Positive edge multiplicity. -/
theorem alphabetReduceEdgeMult_pos (B t : ℕ) : 0 < alphabetReduceEdgeMult B t := by
  unfold alphabetReduceEdgeMult
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

/-- Positivity of `alphabetReduceSoundLoss`. -/
theorem alphabetReduceSoundLoss_pos : (0 : ℚ) < alphabetReduceSoundLoss := by
  unfold alphabetReduceSoundLoss
  norm_num

/-- Extract bit `k` of a `Fin 16` symbol. -/
def bitOfFin16 (x : Fin 16) (k : Fin 4) : Bool :=
  x.val.testBit k.val

/-- Extract bit 0 of a `Fin 16` symbol. -/
def bit0OfFin16 (x : Fin 16) : Bool :=
  x.val.testBit 0

/-- View a `Fin 16` symbol as a 4-bit tuple. -/
def fin16ToBits (x : Fin 16) : Fin 4 → Bool :=
  bitOfFin16 x

/-- Pack 4 Booleans into a `Fin 16` symbol. -/
def bitsToFin16 (b : Fin 4 → Bool) : Fin 16 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) +
   (if b 2 then 4 else 0) + (if b 3 then 8 else 0), by
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide⟩

/-- Encode one Boolean into bit 0 of a `Fin 16` symbol. -/
def boolToFin16 (b : Bool) : Fin 16 :=
  if b then 1 else 0

/-- Bit-packed outer product `r ⊗ s` in `Fin (2 ^ (N₀ * N₀))` for `r, s < 2 ^ N₀`. -/
def natOuterProd (N₀ r s : ℕ) : ℕ :=
  (List.range N₀).foldr
    (fun p acc => if r.testBit p then (s <<< (p * N₀)) ^^^ acc else acc) 0

/-- Bit-packed bilinear matrix over `N₀` variables from a list of index pairs `(p, q)`. -/
def matOfPairs (N₀ : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldr (fun pq acc => (1 <<< (pq.1 * N₀ + pq.2)) ^^^ acc) 0

/-- Index pairs defining the `r`-th 2-bit minterm equation for `(x0, x1)` and witness `wIdx`. -/
def pairEqPairs (wIdx x0 x1 r : ℕ) : List (ℕ × ℕ) :=
  match r with
  | 0 => [(wIdx, wIdx), (x0, x0), (x1, x1), (x0, x1)]
  | 1 => [(wIdx, wIdx), (x0, x0), (x0, x1)]
  | 2 => [(wIdx, wIdx), (x1, x1), (x0, x1)]
  | _ => [(wIdx, wIdx), (x0, x1)]

/-- Index pairs encoding the forbidden symbol pairs `(α, β)` of `pred`. -/
def predEqPairs (muABase muBBase : ℕ) (pred : Fin 16 → Fin 16 → Bool) : List (ℕ × ℕ) :=
  (List.finRange 16).flatMap fun α =>
    (List.finRange 16).flatMap fun β =>
      if pred α β then [] else [(muABase + α.val, muBBase + β.val)]

/-- Index pairs for the `m`-th quadratic equation (`0 ≤ m < 49 * t`) of powered edge `e`. -/
def edgeQuadPairs (B t : ℕ) (e : PoweredEdge B t) (m : ℕ) : List (ℕ × ℕ) :=
  let i := m / 49
  let r := m % 49
  if hi : i < t then
    let c := e.checks ⟨i, hi⟩
    let L := arLabelBits B
    let baseW := 2 * L + 48 * i
    let a0 := 4 * c.posU.val
    let b0 := L + 4 * c.posV.val
    if r < 4 then
      pairEqPairs (baseW + r) a0 (a0 + 1) r
    else if r < 8 then
      pairEqPairs (baseW + r) (a0 + 2) (a0 + 3) (r - 4)
    else if r < 24 then
      let α := r - 8
      [(baseW + 8 + α, baseW + 8 + α), (baseW + α % 4, baseW + 4 + α / 4)]
    else if r < 28 then
      pairEqPairs (baseW + r) b0 (b0 + 1) (r - 24)
    else if r < 32 then
      pairEqPairs (baseW + r) (b0 + 2) (b0 + 3) (r - 28)
    else if r < 48 then
      let β := r - 32
      [(baseW + 32 + β, baseW + 32 + β), (baseW + 24 + β % 4, baseW + 28 + β / 4)]
    else
      predEqPairs (baseW + 8) (baseW + 32) c.pred
  else
    []

/-- Right-hand side bit of the `m`-th quadratic equation. -/
def edgeQuadRhs (m : ℕ) : Bool :=
  let r := m % 49
  r == 0 || r == 4 || r == 24 || r == 28

/-- Bit-packed matrix `Q_m` of the `m`-th quadratic equation for edge `e`. -/
def edgeQuadMat (B t : ℕ) (e : PoweredEdge B t) (m : ℕ) : ℕ :=
  matOfPairs (arWitnessVars B t) (edgeQuadPairs B t e m)

/-- Random linear combination `Q_S = ∑ m, S_m • Q_m` encoded as a `ℕ` bit-vector. -/
def natCombQ (B t : ℕ) (e : PoweredEdge B t) (S : ℕ) : ℕ :=
  (List.range (arNumEqs t)).foldr
    (fun m acc => if S.testBit m then edgeQuadMat B t e m ^^^ acc else acc) 0

/-- Random linear combination `b_S = ∑ m, S_m * b_m` as a `Bool`. -/
def boolCombB (t S : ℕ) : Bool :=
  (List.range (arNumEqs t)).foldr
    (fun m acc => if S.testBit m then xor (edgeQuadRhs m) acc else acc) false

/-- A 4-query binary check on variable indices `(a0, a1, a2, a3)`. -/
structure Check4 where
  /-- First queried variable index. -/
  a0 : ℕ
  /-- Second queried variable index. -/
  a1 : ℕ
  /-- Third queried variable index. -/
  a2 : ℕ
  /-- Fourth queried variable index. -/
  a3 : ℕ
  /-- Acceptance predicate on the 4 queried bits. -/
  accept : (Fin 4 → Bool) → Bool

/-- Lookup the `k`-th queried address of a 4-query check. -/
def Check4.addr (chk : Check4) (k : Fin 4) : ℕ :=
  match k with
  | ⟨0, _⟩ => chk.a0
  | ⟨1, _⟩ => chk.a1
  | ⟨2, _⟩ => chk.a2
  | ⟨3, _⟩ => chk.a3

/-- Whether assignment `σ` satisfies a 4-query check (reading bit 0 at each queried address). -/
def Check4.sat (σ : ℕ → Fin 16) (chk : Check4) : Bool :=
  chk.accept fun k => bit0OfFin16 (σ (chk.addr k))

/-- Variable index for entry `r` of vertex `u`'s shared Hadamard table `π_u`. -/
def arPiVar (B u r : ℕ) : ℕ :=
  u * 2 ^ arLabelBits B + r

/-- Base variable index of edge `idx`'s private block. -/
def arEdgeBase (B t nV idx : ℕ) : ℕ :=
  nV * 2 ^ arLabelBits B + idx * arEdgeVarBlock B t

/-- Variable index for entry `x` of edge `idx`'s linear proof table `f_e`. -/
def arFVar (B t nV idx x : ℕ) : ℕ :=
  arEdgeBase B t nV idx + x

/-- Variable index for entry `M` of edge `idx`'s tensor proof table `g_e`. -/
def arGVar (B t nV idx M : ℕ) : ℕ :=
  arEdgeBase B t nV idx + 2 ^ arWitnessVars B t + M

/-- Variable index for the `c`-th incidence vertex of edge `idx`. -/
def arIncVar (B t nV idx c : ℕ) : ℕ :=
  arEdgeBase B t nV idx + 2 ^ arWitnessVars B t + 2 ^ arTensorDim B t + c

/-- Repeat a check list `rep` times. -/
def repeatChecks (rep : ℕ) (cs : List Check4) : List Check4 :=
  (List.replicate rep cs).flatten

/-- Test family 0: BLR linearity test on `π_u`. -/
def edgeChecks0 (B : ℕ) (u : ℕ) : List Check4 :=
  (List.range (2 ^ arLabelBits B)).flatMap fun r =>
    (List.range (2 ^ arLabelBits B)).map fun s =>
      ⟨arPiVar B u r, arPiVar B u s, arPiVar B u (r ^^^ s), arPiVar B u r,
        fun b => (xor (b 0) (b 1)) == b 2⟩

/-- Test family 1: BLR linearity test on `π_v`. -/
def edgeChecks1 (B : ℕ) (v : ℕ) : List Check4 :=
  edgeChecks0 B v

/-- Test family 2: BLR linearity test on `f_e`. -/
def edgeChecks2 (B t nV idx : ℕ) : List Check4 :=
  (List.range (2 ^ arWitnessVars B t)).flatMap fun x =>
    (List.range (2 ^ arWitnessVars B t)).map fun y =>
      ⟨arFVar B t nV idx x, arFVar B t nV idx y, arFVar B t nV idx (x ^^^ y),
        arFVar B t nV idx x, fun b => (xor (b 0) (b 1)) == b 2⟩

/-- Test family 3: BLR linearity test on `g_e`. -/
def edgeChecks3 (B t nV idx : ℕ) : List Check4 :=
  (List.range (2 ^ arTensorDim B t)).flatMap fun m1 =>
    (List.range (2 ^ arTensorDim B t)).map fun m2 =>
      ⟨arGVar B t nV idx m1, arGVar B t nV idx m2, arGVar B t nV idx (m1 ^^^ m2),
        arGVar B t nV idx m1, fun b => (xor (b 0) (b 1)) == b 2⟩

/-- Test family 4: tensor consistency test `f_e(r) * f_e(s) = g_e(M + r ⊗ s) + g_e(M)`. -/
def edgeChecks4 (B t nV idx : ℕ) : List Check4 :=
  (List.range (2 ^ arWitnessVars B t)).flatMap fun r =>
    (List.range (2 ^ arWitnessVars B t)).flatMap fun s =>
      let outer := natOuterProd (arWitnessVars B t) r s
      (List.range (2 ^ arTensorDim B t)).map fun m =>
        ⟨arFVar B t nV idx r, arFVar B t nV idx s,
          arGVar B t nV idx (m ^^^ outer), arGVar B t nV idx m,
          fun b => (b 0 && b 1) == xor (b 2) (b 3)⟩

/-- Test family 5: random linear combination of quadratic equations. -/
def edgeChecks5 (B t nV idx : ℕ) (e : PoweredEdge B t) : List Check4 :=
  (List.range (2 ^ arNumEqs t)).flatMap fun s =>
    let qS := natCombQ B t e s
    let bS := boolCombB t s
    (List.range (2 ^ arTensorDim B t)).map fun m =>
      ⟨arGVar B t nV idx (m ^^^ qS), arGVar B t nV idx m,
        arGVar B t nV idx m, arGVar B t nV idx m,
        fun b => (xor (b 0) (b 1)) == bS⟩

/-- Test family 6: `u`-projection consistency `π_u(r) = f_e(w + ι_u(r)) + f_e(w)`. -/
def edgeChecks6 (B t nV idx u : ℕ) : List Check4 :=
  (List.range (2 ^ arLabelBits B)).flatMap fun r =>
    (List.range (2 ^ arWitnessVars B t)).map fun w =>
      ⟨arPiVar B u r, arFVar B t nV idx (w ^^^ r),
        arFVar B t nV idx w, arFVar B t nV idx w,
        fun b => b 0 == xor (b 1) (b 2)⟩

/-- Test family 7: `v`-projection consistency `π_v(r) = f_e(w + ι_v(r)) + f_e(w)`. -/
def edgeChecks7 (B t nV idx v : ℕ) : List Check4 :=
  (List.range (2 ^ arLabelBits B)).flatMap fun r =>
    let shiftR := r <<< arLabelBits B
    (List.range (2 ^ arWitnessVars B t)).map fun w =>
      ⟨arPiVar B v r, arFVar B t nV idx (w ^^^ shiftR),
        arFVar B t nV idx w, arFVar B t nV idx w,
        fun b => b 0 == xor (b 1) (b 2)⟩

/-- All `8 * 2 ^ arMaxCoins B t` uniformly weighted 4-query checks for edge `idx`. -/
def edgeChecks (B t nV idx : ℕ) (e : PoweredEdge B t) : List Check4 :=
  let K := arMaxCoins B t
  let L := arLabelBits B
  let N0 := arWitnessVars B t
  let G0 := arTensorDim B t
  let M0 := arNumEqs t
  repeatChecks (2 ^ (K - 2 * L)) (edgeChecks0 B e.u) ++
  repeatChecks (2 ^ (K - 2 * L)) (edgeChecks1 B e.v) ++
  repeatChecks (2 ^ (K - 2 * N0)) (edgeChecks2 B t nV idx) ++
  repeatChecks (2 ^ (K - 2 * G0)) (edgeChecks3 B t nV idx) ++
  repeatChecks (2 ^ (K - (2 * N0 + G0))) (edgeChecks4 B t nV idx) ++
  repeatChecks (2 ^ (K - (M0 + G0))) (edgeChecks5 B t nV idx e) ++
  repeatChecks (2 ^ (K - (L + N0))) (edgeChecks6 B t nV idx e.u) ++
  repeatChecks (2 ^ (K - (L + N0))) (edgeChecks7 B t nV idx e.v)

/-- Binary incidence compilation of one 4-query check into 4 `Edge16` constraints. -/
def compileCheck4 (cVar : ℕ) (chk : Check4) : List Edge16 :=
  [ ⟨cVar, chk.a0, fun vc va =>
      chk.accept (fin16ToBits vc) && (bitOfFin16 vc 0 == bit0OfFin16 va)⟩,
    ⟨cVar, chk.a1, fun vc va =>
      chk.accept (fin16ToBits vc) && (bitOfFin16 vc 1 == bit0OfFin16 va)⟩,
    ⟨cVar, chk.a2, fun vc va =>
      chk.accept (fin16ToBits vc) && (bitOfFin16 vc 2 == bit0OfFin16 va)⟩,
    ⟨cVar, chk.a3, fun vc va =>
      chk.accept (fin16ToBits vc) && (bitOfFin16 vc 3 == bit0OfFin16 va)⟩ ]

/-- Compiled `Edge16` constraint list for powered edge `e` at index `idx`. -/
def compileEdge (B t nV idx : ℕ) (e : PoweredEdge B t) : List Edge16 :=
  ((edgeChecks B t nV idx e).zipIdx).flatMap fun p =>
    compileCheck4 (arIncVar B t nV idx p.2) p.1

/-- **Hadamard alphabet reduction from `PoweredCSP B t` to `RawCSP16`.** -/
def alphabetReduce (B t : ℕ) (P : PoweredCSP B t) : RawCSP16 :=
  { numVars := P.numVars * 2 ^ arLabelBits B + P.edges.length * arEdgeVarBlock B t
    edges := (P.edges.zipIdx).flatMap fun p => compileEdge B t P.numVars p.2 p.1 }

/-! ### List, bitwise, and structural lemmas -/

private theorem repeatChecks_length (rep : ℕ) (cs : List Check4) :
    (repeatChecks rep cs).length = rep * cs.length := by
  unfold repeatChecks
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

private theorem mem_repeatChecks {rep : ℕ} {cs : List Check4} {x : Check4}
    (hx : x ∈ repeatChecks rep cs) : x ∈ cs := by
  unfold repeatChecks at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_replicate] at hl
  rw [hl.2] at hxl
  exact hxl

private theorem filter_repeatChecks_length (rep : ℕ) (cs : List Check4) (p : Check4 → Bool) :
    ((repeatChecks rep cs).filter p).length = rep * (cs.filter p).length := by
  unfold repeatChecks
  rw [List.filter_flatten, List.map_replicate, List.length_flatten, List.map_replicate,
    List.sum_replicate, smul_eq_mul]

private theorem pow_mul_pow_sub {k K : ℕ} (hk : k ≤ K) : 2 ^ (K - k) * 2 ^ k = 2 ^ K := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]

private theorem edgeChecks0_length (B u : ℕ) :
    (edgeChecks0 B u).length = 2 ^ (2 * arLabelBits B) := by
  unfold edgeChecks0
  rw [length_flatMap_const _ _ (2 ^ arLabelBits B) (fun _ _ => by simp)]
  rw [List.length_range, ← Nat.pow_add, Nat.two_mul]

private theorem edgeChecks2_length (B t nV idx : ℕ) :
    (edgeChecks2 B t nV idx).length = 2 ^ (2 * arWitnessVars B t) := by
  unfold edgeChecks2
  rw [length_flatMap_const _ _ (2 ^ arWitnessVars B t) (fun _ _ => by simp)]
  rw [List.length_range, ← Nat.pow_add, Nat.two_mul]

private theorem edgeChecks3_length (B t nV idx : ℕ) :
    (edgeChecks3 B t nV idx).length = 2 ^ (2 * arTensorDim B t) := by
  unfold edgeChecks3
  rw [length_flatMap_const _ _ (2 ^ arTensorDim B t) (fun _ _ => by simp)]
  rw [List.length_range, ← Nat.pow_add, Nat.two_mul]

private theorem edgeChecks4_length (B t nV idx : ℕ) :
    (edgeChecks4 B t nV idx).length = 2 ^ (2 * arWitnessVars B t + arTensorDim B t) := by
  unfold edgeChecks4
  have hinner : ∀ r ∈ List.range (2 ^ arWitnessVars B t),
      ((List.range (2 ^ arWitnessVars B t)).flatMap fun s =>
        (List.range (2 ^ arTensorDim B t)).map fun m =>
          (⟨arFVar B t nV idx r, arFVar B t nV idx s,
            arGVar B t nV idx (m ^^^ natOuterProd (arWitnessVars B t) r s),
            arGVar B t nV idx m,
            fun b => (b 0 && b 1) == xor (b 2) (b 3)⟩ : Check4)).length =
      2 ^ arWitnessVars B t * 2 ^ arTensorDim B t := by
    intro r _
    rw [length_flatMap_const _ _ (2 ^ arTensorDim B t) (fun _ _ => by simp), List.length_range]
  rw [length_flatMap_const _ _ _ hinner, List.length_range]
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.two_mul]

private theorem edgeChecks5_length (B t nV idx : ℕ) (e : PoweredEdge B t) :
    (edgeChecks5 B t nV idx e).length = 2 ^ (arNumEqs t + arTensorDim B t) := by
  unfold edgeChecks5
  rw [length_flatMap_const _ _ (2 ^ arTensorDim B t) (fun _ _ => by simp)]
  rw [List.length_range, ← Nat.pow_add]

private theorem edgeChecks6_length (B t nV idx u : ℕ) :
    (edgeChecks6 B t nV idx u).length = 2 ^ (arLabelBits B + arWitnessVars B t) := by
  unfold edgeChecks6
  rw [length_flatMap_const _ _ (2 ^ arWitnessVars B t) (fun _ _ => by simp)]
  rw [List.length_range, ← Nat.pow_add]

private theorem edgeChecks7_length (B t nV idx v : ℕ) :
    (edgeChecks7 B t nV idx v).length = 2 ^ (arLabelBits B + arWitnessVars B t) := by
  unfold edgeChecks7
  rw [length_flatMap_const _ _ (2 ^ arWitnessVars B t) (fun _ _ => by simp)]
  rw [List.length_range, ← Nat.pow_add]

private theorem edgeChecks_length (B t nV idx : ℕ) (e : PoweredEdge B t) :
    (edgeChecks B t nV idx e).length = 8 * 2 ^ arMaxCoins B t := by
  unfold edgeChecks
  simp only [List.length_append, repeatChecks_length, edgeChecks1, edgeChecks0_length,
    edgeChecks2_length, edgeChecks3_length, edgeChecks4_length, edgeChecks5_length,
    edgeChecks6_length, edgeChecks7_length]
  have h0 : 2 * arLabelBits B ≤ arMaxCoins B t := by unfold arMaxCoins; omega
  have h2 : 2 * arWitnessVars B t ≤ arMaxCoins B t := by unfold arMaxCoins; omega
  have h3 : 2 * arTensorDim B t ≤ arMaxCoins B t := by unfold arMaxCoins; omega
  have h4 : 2 * arWitnessVars B t + arTensorDim B t ≤ arMaxCoins B t := by
    unfold arMaxCoins; omega
  have h5 : arNumEqs t + arTensorDim B t ≤ arMaxCoins B t := by unfold arMaxCoins; omega
  have h6 : arLabelBits B + arWitnessVars B t ≤ arMaxCoins B t := by unfold arMaxCoins; omega
  rw [pow_mul_pow_sub h0, pow_mul_pow_sub h2, pow_mul_pow_sub h3, pow_mul_pow_sub h4,
    pow_mul_pow_sub h5, pow_mul_pow_sub h6]
  omega

private theorem compileEdge_length (B t nV idx : ℕ) (e : PoweredEdge B t) :
    (compileEdge B t nV idx e).length = alphabetReduceEdgeMult B t := by
  unfold compileEdge alphabetReduceEdgeMult
  rw [length_flatMap_const _ _ 4 (fun _ _ => rfl), List.length_zipIdx, edgeChecks_length]
  omega

/-- Exact edge count of `alphabetReduce B t P`. -/
theorem alphabetReduce_edges_length (B t : ℕ) (P : PoweredCSP B t) :
    (alphabetReduce B t P).edges.length = alphabetReduceEdgeMult B t * P.edges.length := by
  unfold alphabetReduce
  dsimp only
  rw [length_flatMap_const (l := P.edges.zipIdx)
    (f := fun p => compileEdge B t P.numVars p.2 p.1)
    (c := alphabetReduceEdgeMult B t)
    (fun p _ => compileEdge_length B t P.numVars p.2 p.1),
    List.length_zipIdx, Nat.mul_comm]

/-- Exact variable-count formula for `alphabetReduce B t P`. -/
theorem alphabetReduce_numVars (B t : ℕ) (P : PoweredCSP B t) :
    (alphabetReduce B t P).numVars =
      P.numVars * 2 ^ arLabelBits B + P.edges.length * arEdgeVarBlock B t := rfl

private theorem natOuterProd_lt (N₀ r s : ℕ) (hs : s < 2 ^ N₀) :
    natOuterProd N₀ r s < 2 ^ (N₀ * N₀) := by
  unfold natOuterProd
  have hgen : ∀ l : List ℕ, (∀ p ∈ l, p < N₀) →
      l.foldr (fun p acc => if r.testBit p then (s <<< (p * N₀)) ^^^ acc else acc) 0 <
        2 ^ (N₀ * N₀) := by
    intro l hl
    induction l with
    | nil => exact Nat.two_pow_pos _
    | cons p tl ih =>
      simp only [List.foldr_cons]
      have htl := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      split_ifs
      · refine Nat.xor_lt_two_pow ?_ htl
        have hp : p < N₀ := hl p List.mem_cons_self
        rw [Nat.shiftLeft_eq]
        calc s * 2 ^ (p * N₀)
            < 2 ^ N₀ * 2 ^ (p * N₀) := Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos _)
          _ = 2 ^ ((p + 1) * N₀) := by rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          _ ≤ 2 ^ (N₀ * N₀) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right N₀ hp)
      · exact htl
  exact hgen (List.range N₀) (fun p hp => List.mem_range.mp hp)

private theorem matOfPairs_lt (N₀ : ℕ) (ps : List (ℕ × ℕ))
    (hps : ∀ pq ∈ ps, pq.1 < N₀ ∧ pq.2 < N₀) :
    matOfPairs N₀ ps < 2 ^ (N₀ * N₀) := by
  unfold matOfPairs
  induction ps with
  | nil => exact Nat.two_pow_pos _
  | cons pq tl ih =>
    simp only [List.foldr_cons]
    have htl := ih (fun x hx => hps x (List.mem_cons_of_mem pq hx))
    have ⟨hp, hq⟩ := hps pq List.mem_cons_self
    refine Nat.xor_lt_two_pow ?_ htl
    rw [Nat.one_shiftLeft]
    have hlt : pq.1 * N₀ + pq.2 < N₀ * N₀ := by
      calc pq.1 * N₀ + pq.2 < pq.1 * N₀ + N₀ := Nat.add_lt_add_left hq _
        _ = (pq.1 + 1) * N₀ := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ N₀ * N₀ := Nat.mul_le_mul_right N₀ hp
    exact Nat.pow_lt_pow_right (by decide) hlt

private theorem pairEqPairs_lt {wIdx x0 x1 r N₀ : ℕ}
    (hw : wIdx < N₀) (h0 : x0 < N₀) (h1 : x1 < N₀) :
    ∀ pq ∈ pairEqPairs wIdx x0 x1 r, pq.1 < N₀ ∧ pq.2 < N₀ := by
  intro pq hpq
  match r with
  | 0 | 1 | 2 | _ + 3 =>
    simp only [pairEqPairs, List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩

private theorem edgeQuadPairs_lt (B t : ℕ) (e : PoweredEdge B t) (m : ℕ) :
    ∀ pq ∈ edgeQuadPairs B t e m, pq.1 < arWitnessVars B t ∧ pq.2 < arWitnessVars B t := by
  intro pq hpq
  unfold edgeQuadPairs at hpq
  dsimp only at hpq
  split_ifs at hpq with hi hr4 hr8 hr24 hr28 hr32 hr48
  · have hposU := (e.checks ⟨m / 49, hi⟩).posU.isLt
    exact pairEqPairs_lt (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega) pq hpq
  · have hposU := (e.checks ⟨m / 49, hi⟩).posU.isLt
    exact pairEqPairs_lt (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega) pq hpq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl <;> (unfold arWitnessVars arLabelBits; omega)
  · have hposV := (e.checks ⟨m / 49, hi⟩).posV.isLt
    exact pairEqPairs_lt (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega) pq hpq
  · have hposV := (e.checks ⟨m / 49, hi⟩).posV.isLt
    exact pairEqPairs_lt (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega)
      (by unfold arWitnessVars arLabelBits; omega) pq hpq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
    rcases hpq with rfl | rfl <;> (unfold arWitnessVars arLabelBits; omega)
  · unfold predEqPairs at hpq
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hpq
    rcases hpq with ⟨α, β, hmem⟩
    split_ifs at hmem
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      rw [hmem]
      have hα := α.isLt
      have hβ := β.isLt
      unfold arWitnessVars arLabelBits
      omega
  · simp at hpq

private theorem edgeQuadMat_lt (B t : ℕ) (e : PoweredEdge B t) (m : ℕ) :
    edgeQuadMat B t e m < 2 ^ arTensorDim B t :=
  matOfPairs_lt (arWitnessVars B t) _ (edgeQuadPairs_lt B t e m)

private theorem natCombQ_lt (B t : ℕ) (e : PoweredEdge B t) (s : ℕ) :
    natCombQ B t e s < 2 ^ arTensorDim B t := by
  unfold natCombQ
  induction (List.range (arNumEqs t)) with
  | nil => exact Nat.two_pow_pos _
  | cons m tl ih =>
    simp only [List.foldr_cons]
    split_ifs
    · exact Nat.xor_lt_two_pow (edgeQuadMat_lt B t e m) ih
    · exact ih

private theorem mem_zipIdx_bounds {α : Type*} {l : List α} {k : ℕ} {x : α} {idx : ℕ}
    (h : (x, idx) ∈ l.zipIdx k) : x ∈ l ∧ k ≤ idx ∧ idx < k + l.length := by
  induction l generalizing k with
  | nil => simp at h
  | cons a tl ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htl
    · exact ⟨List.mem_cons_self, le_refl _, by simp⟩
    · obtain ⟨hx, hle, hlt⟩ := ih htl
      exact ⟨List.mem_cons_of_mem a hx, by omega, by simp; omega⟩

private theorem arPiVar_lt {B t nV nE u r : ℕ} (hu : u < nV) (hr : r < 2 ^ arLabelBits B) :
    arPiVar B u r < nV * 2 ^ arLabelBits B + nE * arEdgeVarBlock B t := by
  unfold arPiVar
  have h1 : u * 2 ^ arLabelBits B + r < (u + 1) * 2 ^ arLabelBits B := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (u + 1) * 2 ^ arLabelBits B ≤ nV * 2 ^ arLabelBits B :=
    Nat.mul_le_mul_right _ hu
  omega

private theorem arEdgeOffset_lt {B t nV nE idx off : ℕ} (hidx : idx < nE)
    (hoff : off < arEdgeVarBlock B t) :
    arEdgeBase B t nV idx + off < nV * 2 ^ arLabelBits B + nE * arEdgeVarBlock B t := by
  unfold arEdgeBase
  have h1 : idx * arEdgeVarBlock B t + off < (idx + 1) * arEdgeVarBlock B t := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hoff _
  have h2 : (idx + 1) * arEdgeVarBlock B t ≤ nE * arEdgeVarBlock B t :=
    Nat.mul_le_mul_right _ hidx
  omega

private theorem arFVar_lt {B t nV nE idx x : ℕ} (hidx : idx < nE)
    (hx : x < 2 ^ arWitnessVars B t) :
    arFVar B t nV idx x < nV * 2 ^ arLabelBits B + nE * arEdgeVarBlock B t := by
  refine arEdgeOffset_lt (B := B) (t := t) hidx ?_
  unfold arEdgeVarBlock
  have h1 := Nat.two_pow_pos (arTensorDim B t)
  have h2 := Nat.two_pow_pos (arMaxCoins B t)
  omega

private theorem arGVar_lt {B t nV nE idx m : ℕ} (hidx : idx < nE)
    (hm : m < 2 ^ arTensorDim B t) :
    arGVar B t nV idx m < nV * 2 ^ arLabelBits B + nE * arEdgeVarBlock B t := by
  have h := arEdgeOffset_lt (B := B) (t := t) (nV := nV) (nE := nE) hidx
    (off := 2 ^ arWitnessVars B t + m) (by
      unfold arEdgeVarBlock
      have h2 := Nat.two_pow_pos (arMaxCoins B t)
      omega)
  unfold arGVar
  omega

private theorem arIncVar_lt {B t nV nE idx c : ℕ} (hidx : idx < nE)
    (hc : c < 8 * 2 ^ arMaxCoins B t) :
    arIncVar B t nV idx c < nV * 2 ^ arLabelBits B + nE * arEdgeVarBlock B t := by
  have h := arEdgeOffset_lt (B := B) (t := t) (nV := nV) (nE := nE) hidx
    (off := 2 ^ arWitnessVars B t + 2 ^ arTensorDim B t + c) (by
      unfold arEdgeVarBlock
      omega)
  unfold arIncVar
  omega

private theorem edgeChecks_addrs_lt {B t nV nE idx : ℕ} {e : PoweredEdge B t}
    (hu : e.u < nV) (hv : e.v < nV) (hidx : idx < nE)
    {chk : Check4} (hchk : chk ∈ edgeChecks B t nV idx e) :
    ∀ k : Fin 4, chk.addr k < nV * 2 ^ arLabelBits B + nE * arEdgeVarBlock B t := by
  unfold edgeChecks at hchk
  simp only [List.mem_append] at hchk
  rcases hchk with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · have h := mem_repeatChecks h0
    unfold edgeChecks0 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨r, hr, s, hs, rfl⟩
    intro k; fin_cases k
    · exact arPiVar_lt hu hr
    · exact arPiVar_lt hu hs
    · exact arPiVar_lt hu (Nat.xor_lt_two_pow hr hs)
    · exact arPiVar_lt hu hr
  · have h := mem_repeatChecks h1
    unfold edgeChecks1 edgeChecks0 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨r, hr, s, hs, rfl⟩
    intro k; fin_cases k
    · exact arPiVar_lt hv hr
    · exact arPiVar_lt hv hs
    · exact arPiVar_lt hv (Nat.xor_lt_two_pow hr hs)
    · exact arPiVar_lt hv hr
  · have h := mem_repeatChecks h2
    unfold edgeChecks2 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨x, hx, y, hy, rfl⟩
    intro k; fin_cases k
    · exact arFVar_lt hidx hx
    · exact arFVar_lt hidx hy
    · exact arFVar_lt hidx (Nat.xor_lt_two_pow hx hy)
    · exact arFVar_lt hidx hx
  · have h := mem_repeatChecks h3
    unfold edgeChecks3 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨m1, hm1, m2, hm2, rfl⟩
    intro k; fin_cases k
    · exact arGVar_lt hidx hm1
    · exact arGVar_lt hidx hm2
    · exact arGVar_lt hidx (Nat.xor_lt_two_pow hm1 hm2)
    · exact arGVar_lt hidx hm1
  · have h := mem_repeatChecks h4
    unfold edgeChecks4 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨r, hr, s, hs, m, hm, rfl⟩
    intro k; fin_cases k
    · exact arFVar_lt hidx hr
    · exact arFVar_lt hidx hs
    · exact arGVar_lt hidx (Nat.xor_lt_two_pow hm (natOuterProd_lt _ r s hs))
    · exact arGVar_lt hidx hm
  · have h := mem_repeatChecks h5
    unfold edgeChecks5 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨s, _, m, hm, rfl⟩
    intro k; fin_cases k
    · exact arGVar_lt hidx (Nat.xor_lt_two_pow hm (natCombQ_lt B t e s))
    · exact arGVar_lt hidx hm
    · exact arGVar_lt hidx hm
    · exact arGVar_lt hidx hm
  · have h := mem_repeatChecks h6
    unfold edgeChecks6 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨r, hr, w, hw, rfl⟩
    have hrN : r < 2 ^ arWitnessVars B t := by
      refine lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) ?_)
      unfold arWitnessVars; omega
    intro k; fin_cases k
    · exact arPiVar_lt hu hr
    · exact arFVar_lt hidx (Nat.xor_lt_two_pow hw hrN)
    · exact arFVar_lt hidx hw
    · exact arFVar_lt hidx hw
  · have h := mem_repeatChecks h7
    unfold edgeChecks7 at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
    rcases h with ⟨r, hr, w, hw, rfl⟩
    have hrN : r <<< arLabelBits B < 2 ^ arWitnessVars B t := by
      rw [Nat.shiftLeft_eq]
      calc r * 2 ^ arLabelBits B
          < 2 ^ arLabelBits B * 2 ^ arLabelBits B :=
            Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
        _ = 2 ^ (2 * arLabelBits B) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ arWitnessVars B t :=
            Nat.pow_le_pow_right (by decide) (by unfold arWitnessVars; omega)
    intro k; fin_cases k
    · exact arPiVar_lt hv hr
    · exact arFVar_lt hidx (Nat.xor_lt_two_pow hw hrN)
    · exact arFVar_lt hidx hw
    · exact arFVar_lt hidx hw

/-- Well-formedness of `alphabetReduce B t P`. -/
theorem alphabetReduce_wellFormed {B t : ℕ} {P : PoweredCSP B t} (hwf : P.WellFormed) :
    (alphabetReduce B t P).WellFormed := by
  intro ed hed
  unfold alphabetReduce at hed
  dsimp only at hed
  rw [List.mem_flatMap] at hed
  rcases hed with ⟨⟨e, idx⟩, hp, hed⟩
  have ⟨he, _, hidx⟩ := mem_zipIdx_bounds hp
  simp only [Nat.zero_add] at hidx
  have ⟨hu, hv⟩ := hwf e he
  unfold compileEdge at hed
  rw [List.mem_flatMap] at hed
  rcases hed with ⟨⟨chk, cIdx⟩, hchk, hed⟩
  have ⟨hchkMem, _, hcIdx⟩ := mem_zipIdx_bounds hchk
  simp only [Nat.zero_add, edgeChecks_length] at hcIdx
  have hInc := arIncVar_lt (nV := P.numVars) (nE := P.edges.length) hidx hcIdx
  have hAddr := edgeChecks_addrs_lt hu hv hidx hchkMem
  unfold compileCheck4 at hed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
  rcases hed with rfl | rfl | rfl | rfl
  · exact ⟨hInc, hAddr 0⟩
  · exact ⟨hInc, hAddr 1⟩
  · exact ⟨hInc, hAddr 2⟩
  · exact ⟨hInc, hAddr 3⟩

/-! ### Bit-vector algebra over `ZMod 2` -/

open MathlibExt.Complexity.LinearityTest

private def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private def zmod2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  decide +revert

private theorem zmod2_mul_self (x : ZMod 2) : x * x = x := by
  decide +revert

private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  decide +revert

private theorem zmod2_add_eq_zero_iff (x y : ZMod 2) : x + y = 0 ↔ x = y := by
  decide +revert

private theorem boolToZMod2_zmod2ToBool (x : ZMod 2) : boolToZMod2 (zmod2ToBool x) = x := by
  decide +revert

private theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  decide +revert

private theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  decide +revert

private theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  decide +revert

private theorem boolToZMod2_inj {a b : Bool} (h : boolToZMod2 a = boolToZMod2 b) : a = b := by
  cases a <;> cases b <;> simp_all [boolToZMod2]

private theorem bit0OfFin16_boolToFin16 (b : Bool) : bit0OfFin16 (boolToFin16 b) = b := by
  cases b <;> decide

private theorem bitOfFin16_bitsToFin16 (b : Fin 4 → Bool) (k : Fin 4) :
    bitOfFin16 (bitsToFin16 b) k = b k := by
  have h : ∀ (b0 b1 b2 b3 : Bool) (k : Fin 4),
      bitOfFin16 (bitsToFin16 fun i => match i with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3) k =
      match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 := by
    decide
  have hfun : b = fun i : Fin 4 => match i with
      | ⟨0, _⟩ => b 0 | ⟨1, _⟩ => b 1 | ⟨2, _⟩ => b 2 | ⟨3, _⟩ => b 3 := by
    funext i; fin_cases i <;> rfl
  conv_lhs => rw [hfun]
  conv_rhs => rw [hfun]
  exact h (b 0) (b 1) (b 2) (b 3) k

private theorem fin16ToBits_bitsToFin16 (b : Fin 4 → Bool) : fin16ToBits (bitsToFin16 b) = b :=
  funext (bitOfFin16_bitsToFin16 b)

private theorem bitsToFin16_fin16ToBits (x : Fin 16) : bitsToFin16 (fin16ToBits x) = x := by
  fin_cases x <;> decide

private def natToBits (k n : ℕ) : Fin k → ZMod 2 :=
  fun i => boolToZMod2 (n.testBit i.val)

private def bitsToNat (k : ℕ) (v : Fin k → ZMod 2) : ℕ :=
  ∑ i : Fin k, if v i = 1 then 2 ^ i.val else 0

private theorem natToBits_zero (k : ℕ) : natToBits k 0 = 0 := by
  funext i
  simp [natToBits, boolToZMod2]

private theorem natToBits_xor (k a b : ℕ) :
    natToBits k (a ^^^ b) = natToBits k a + natToBits k b := by
  funext i
  simp [natToBits, Nat.testBit_xor, boolToZMod2_xor]

private theorem natToBits_one_shiftLeft {k j : ℕ} (hj : j < k) :
    natToBits k (1 <<< j) = Pi.single (⟨j, hj⟩ : Fin k) 1 := by
  funext i
  simp only [natToBits, Nat.one_shiftLeft, Nat.testBit_two_pow, boolToZMod2]
  by_cases h : i = ⟨j, hj⟩
  · subst h; simp
  · have hne : j ≠ i.val := fun heq => h (Fin.ext heq.symm)
    simp [Pi.single_eq_of_ne h, hne]

private theorem bitsToNat_lt (k : ℕ) (v : Fin k → ZMod 2) : bitsToNat k v < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (v ∘ Fin.castSucc)
    unfold bitsToNat at ih'
    simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last] at ih' ⊢
    rw [Nat.pow_succ]
    split_ifs <;> omega

private theorem testBit_add_two_pow_of_lt {s k j : ℕ} (hs : s < 2 ^ k) :
    (s + 2 ^ k).testBit j = if j = k then true else s.testBit j := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_eq_of_lt hs,
      Nat.div_self (Nat.two_pow_pos _)]
    decide
  · simp only [hjk, ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]
        congr 1
        omega
      have hdvd : 2 ^ j ∣ 2 ^ k := ⟨2 * 2 ^ (k - j - 1), hpow⟩
      rw [Nat.add_div_of_dvd_left hdvd]
      have hdiv : 2 ^ k / 2 ^ j = 2 * 2 ^ (k - j - 1) := by
        rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
      rw [hdiv, Nat.add_mul_mod_self_left]
    · have hlt1 : s + 2 ^ k < 2 ^ j := by
        calc s + 2 ^ k < 2 ^ k + 2 ^ k := Nat.add_lt_add_right hs _
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt
      have hlt2 : s < 2 ^ j := lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (le_of_lt hgt))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem testBit_bitsToNat (k : ℕ) (v : Fin k → ZMod 2) (j : ℕ) :
    (bitsToNat k v).testBit j = if h : j < k then decide (v ⟨j, h⟩ = 1) else false := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ x : Fin k, if v x.castSucc = 1 then 2 ^ x.val else 0) < 2 ^ k :=
      bitsToNat_lt k (v ∘ Fin.castSucc)
    have ih' := ih (v ∘ Fin.castSucc)
    unfold bitsToNat at ih'
    simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_last] at ih' ⊢
    by_cases hlast : v (Fin.last k) = 1
    · rw [ite_eq_left hlast, testBit_add_two_pow_of_lt hlt, ih']
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
        exact (decide_eq_true hlast).symm
      · simp only [hjk, ↓reduceIte]
        by_cases hj : j < k
        · have hj' : j < k + 1 := by omega
          simp [hj, hj']
        · have hj' : ¬ j < k + 1 := by omega
          simp [hj, hj']
    · rw [ite_eq_right hlast, Nat.add_zero, ih']
      by_cases hj : j < k
      · have hj' : j < k + 1 := by omega
        simp [hj, hj']
      · by_cases hjk : j = k
        · subst hjk
          simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.lt_succ_self]
          exact (decide_eq_false hlast).symm
        · have hj' : ¬ j < k + 1 := by omega
          simp [hj, hj']

private theorem natToBits_bitsToNat (k : ℕ) (v : Fin k → ZMod 2) :
    natToBits k (bitsToNat k v) = v := by
  funext i
  simp only [natToBits, testBit_bitsToNat, i.isLt, ↓reduceDIte, boolToZMod2]
  rcases zmod2_cases (v i) with h | h <;> simp [h]

private theorem bitsToNat_natToBits {k n : ℕ} (hn : n < 2 ^ k) :
    bitsToNat k (natToBits k n) = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsToNat]
  split_ifs with hj
  · simp only [natToBits, boolToZMod2]
    by_cases hb : n.testBit j = true
    · simp [hb]
    · simp [hb]
  · exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_not_lt hj)))).symm

private theorem bitsToNat_add (k : ℕ) (u v : Fin k → ZMod 2) :
    bitsToNat k (u + v) = bitsToNat k u ^^^ bitsToNat k v := by
  have hlt := Nat.xor_lt_two_pow (bitsToNat_lt k u) (bitsToNat_lt k v)
  rw [← bitsToNat_natToBits hlt, natToBits_xor, natToBits_bitsToNat, natToBits_bitsToNat]

private def bitsEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) where
  toFun n := natToBits k n.val
  invFun v := ⟨bitsToNat k v, bitsToNat_lt k v⟩
  left_inv n := Fin.ext (bitsToNat_natToBits n.isLt)
  right_inv v := natToBits_bitsToNat k v

private def pairEquiv (N₀ : ℕ) : Fin N₀ × Fin N₀ ≃ Fin (N₀ * N₀) where
  toFun pq := ⟨pq.1.val * N₀ + pq.2.val, by
    calc pq.1.val * N₀ + pq.2.val < pq.1.val * N₀ + N₀ := Nat.add_lt_add_left pq.2.isLt _
      _ = (pq.1.val + 1) * N₀ := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ N₀ * N₀ := Nat.mul_le_mul_right N₀ pq.1.isLt⟩
  invFun k :=
    have hpos : 0 < N₀ := by
      rcases Nat.eq_zero_or_pos N₀ with rfl | h
      · exact absurd k.isLt (by simp)
      · exact h
    (⟨k.val / N₀, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % N₀, Nat.mod_lt _ hpos⟩)
  left_inv pq := by
    have hpos : 0 < N₀ := lt_of_le_of_lt (Nat.zero_le _) pq.1.isLt
    ext
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt pq.2.isLt, Nat.add_zero]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt pq.2.isLt]
  right_inv k := by
    ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

private def outerVec {N₀ : ℕ} (r s : Fin N₀ → ZMod 2) : Fin (N₀ * N₀) → ZMod 2 :=
  fun k =>
    let pq := (pairEquiv N₀).symm k
    r pq.1 * s pq.2

private theorem outerVec_pairEquiv {N₀ : ℕ} (r s : Fin N₀ → ZMod 2) (p q : Fin N₀) :
    outerVec r s (pairEquiv N₀ (p, q)) = r p * s q := by
  simp [outerVec]

private theorem testBit_shiftLeft_eq (a k j : ℕ) :
    (a <<< k).testBit j = if k ≤ j then a.testBit (j - k) else false := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k ≤ j <;> simp [h]

private theorem natToBits_natOuterProd {N₀ r s : ℕ} (hs : s < 2 ^ N₀) :
    natToBits (N₀ * N₀) (natOuterProd N₀ r s) =
    outerVec (natToBits N₀ r) (natToBits N₀ s) := by
  funext k
  have hpos : 0 < N₀ := by
    rcases Nat.eq_zero_or_pos N₀ with rfl | h
    · exact absurd k.isLt (by simp)
    · exact h
  set p0 : ℕ := k.val / N₀
  set q0 : ℕ := k.val % N₀
  have hp0 : p0 < N₀ := Nat.div_lt_of_lt_mul k.isLt
  have hq0 : q0 < N₀ := Nat.mod_lt _ hpos
  have hkval : k.val = p0 * N₀ + q0 := by
    have := Nat.div_add_mod k.val N₀
    rw [Nat.mul_comm] at this
    exact this.symm
  have hfold : ∀ l : List ℕ, l.Nodup →
      (l.foldr (fun p acc => if r.testBit p then (s <<< (p * N₀)) ^^^ acc else acc) 0).testBit
        k.val =
      if p0 ∈ l then (r.testBit p0 && s.testBit q0) else false := by
    intro l hnd
    induction l with
    | nil => simp
    | cons p tl ih =>
      rw [List.nodup_cons] at hnd
      have ihtl := ih hnd.2
      simp only [List.foldr_cons, List.mem_cons]
      by_cases hpp0 : p = p0
      · subst p
        have hnot : p0 ∉ tl := hnd.1
        rw [ite_eq_right hnot] at ihtl
        simp only [true_or, ↓reduceIte]
        have hsh : (s <<< (p0 * N₀)).testBit k.val = s.testBit q0 := by
          rw [hkval, testBit_shiftLeft_eq, ite_eq_left (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        by_cases hrp : r.testBit p0
        · rw [ite_eq_left hrp, Nat.testBit_xor, hsh, ihtl, Bool.xor_false, hrp, Bool.true_and]
        · rw [ite_eq_right hrp, ihtl, Bool.eq_false_iff.mpr hrp, Bool.false_and]
      · have hsh : (s <<< (p * N₀)).testBit k.val = false := by
          rw [testBit_shiftLeft_eq]
          split_ifs with hle
          · have hlt_p : p < p0 := by
              by_contra hge
              have hpge : p0 + 1 ≤ p := by omega
              have : k.val < p * N₀ := by
                calc k.val = p0 * N₀ + q0 := hkval
                  _ < p0 * N₀ + N₀ := Nat.add_lt_add_left hq0 _
                  _ = (p0 + 1) * N₀ := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ p * N₀ := Nat.mul_le_mul_right N₀ hpge
              omega
            have hgeN : N₀ ≤ k.val - p * N₀ := by
              have : (p + 1) * N₀ ≤ p0 * N₀ := Nat.mul_le_mul_right N₀ hlt_p
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            exact Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hgeN))
          · rfl
        have hmem : (p0 = p ∨ p0 ∈ tl) ↔ p0 ∈ tl := by
          constructor
          · rintro (rfl | h)
            · exact absurd rfl hpp0
            · exact h
          · exact Or.inr
        simp only [hmem]
        by_cases hrp : r.testBit p
        · rw [ite_eq_left hrp, Nat.testBit_xor, hsh, Bool.false_xor, ihtl]
        · rw [ite_eq_right hrp, ihtl]
  unfold natOuterProd
  simp only [natToBits, hfold (List.range N₀) List.nodup_range,
    List.mem_range.mpr hp0, ↓reduceIte, boolToZMod2_and, outerVec, pairEquiv]
  rfl

private theorem linFun_outerVec {N₀ : ℕ} (z r s : Fin N₀ → ZMod 2) :
    linFun (outerVec z z) (outerVec r s) = linFun z r * linFun z s := by
  simp only [linFun_apply, dotProduct]
  rw [← Equiv.sum_comp (pairEquiv N₀)]
  simp only [outerVec_pairEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem linFun_outerVec_matOfPairs {N₀ : ℕ} (z : Fin N₀ → ZMod 2) (ps : List (ℕ × ℕ))
    (hps : ∀ pq ∈ ps, pq.1 < N₀ ∧ pq.2 < N₀) :
    linFun (outerVec z z) (natToBits (N₀ * N₀) (matOfPairs N₀ ps)) =
    (ps.map fun pq =>
      if h : pq.1 < N₀ ∧ pq.2 < N₀ then z ⟨pq.1, h.1⟩ * z ⟨pq.2, h.2⟩ else 0).sum := by
  induction ps with
  | nil => simp [matOfPairs, natToBits_zero, linFun_apply]
  | cons pq tl ih =>
    have hpq := hps pq List.mem_cons_self
    have htl := ih (fun x hx => hps x (List.mem_cons_of_mem pq hx))
    have hidx : pq.1 * N₀ + pq.2 < N₀ * N₀ := by
      calc pq.1 * N₀ + pq.2 < pq.1 * N₀ + N₀ := Nat.add_lt_add_left hpq.2 _
        _ = (pq.1 + 1) * N₀ := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ N₀ * N₀ := Nat.mul_le_mul_right N₀ hpq.1
    simp only [matOfPairs, List.foldr_cons, natToBits_xor, natToBits_one_shiftLeft hidx,
      linFun_apply, dotProduct_add, dotProduct_single_one, List.map_cons, List.sum_cons]
    rw [dite_eq_left hpq]
    have hpair : (⟨pq.1 * N₀ + pq.2, hidx⟩ : Fin (N₀ * N₀)) =
        pairEquiv N₀ (⟨pq.1, hpq.1⟩, ⟨pq.2, hpq.2⟩) := rfl
    rw [hpair, outerVec_pairEquiv]
    unfold matOfPairs at htl
    simp only [linFun_apply] at htl
    rw [htl]

private def quadVec (B t : ℕ) (e : PoweredEdge B t) (m : Fin (arNumEqs t)) :
    Fin (arTensorDim B t) → ZMod 2 :=
  natToBits (arTensorDim B t) (edgeQuadMat B t e m.val)

private def quadRhs (t : ℕ) (m : Fin (arNumEqs t)) : ZMod 2 :=
  boolToZMod2 (edgeQuadRhs m.val)

private theorem foldr_xor_init (l : List ℕ) (g : ℕ → ℕ) (init : ℕ) :
    l.foldr (fun m acc => g m ^^^ acc) init =
    l.foldr (fun m acc => g m ^^^ acc) 0 ^^^ init := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldr_cons, ih, Nat.xor_assoc]

private theorem foldr_bxor_init (l : List ℕ) (g : ℕ → Bool) (init : Bool) :
    l.foldr (fun m acc => xor (g m) acc) init =
    xor (l.foldr (fun m acc => xor (g m) acc) false) init := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldr_cons, ih, Bool.xor_assoc]

private theorem foldr_xor_range_natToBits {d : ℕ} (n s : ℕ) (f : ℕ → ℕ) :
    natToBits d ((List.range n).foldr
      (fun m acc => if s.testBit m then f m ^^^ acc else acc) 0) =
    ∑ m : Fin n, natToBits n s m • natToBits d (f m.val) := by
  have hstep : ∀ l : List ℕ,
      l.foldr (fun m acc => if s.testBit m then f m ^^^ acc else acc) 0 =
      l.foldr (fun m acc => (if s.testBit m then f m else 0) ^^^ acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.foldr_cons, ih]
      split_ifs <;> simp
  rw [hstep]
  induction n with
  | zero => simp [natToBits_zero]
  | succ n ih =>
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Nat.xor_zero]
    rw [foldr_xor_init, natToBits_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    simp only [Fin.val_last, natToBits, boolToZMod2]
    by_cases hb : s.testBit n = true
    · simp [hb]
    · simp [hb, natToBits_zero]

private theorem foldr_bxor_range_boolToZMod2 (n s : ℕ) (f : ℕ → Bool) :
    boolToZMod2 ((List.range n).foldr
      (fun m acc => if s.testBit m then xor (f m) acc else acc) false) =
    ∑ m : Fin n, natToBits n s m * boolToZMod2 (f m.val) := by
  have hstep : ∀ l : List ℕ,
      l.foldr (fun m acc => if s.testBit m then xor (f m) acc else acc) false =
      l.foldr (fun m acc => xor (if s.testBit m then f m else false) acc) false := by
    intro l
    induction l with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.foldr_cons, ih]
      split_ifs <;> simp
  rw [hstep]
  induction n with
  | zero => simp [boolToZMod2]
  | succ n ih =>
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil, Bool.xor_false]
    rw [foldr_bxor_init, boolToZMod2_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    simp only [Fin.val_last, natToBits, boolToZMod2]
    by_cases hb : s.testBit n = true
    · simp [hb]
    · simp [hb]

private theorem natToBits_natCombQ (B t : ℕ) (e : PoweredEdge B t) (s : ℕ) :
    natToBits (arTensorDim B t) (natCombQ B t e s) =
    ∑ m : Fin (arNumEqs t), natToBits (arNumEqs t) s m • quadVec B t e m :=
  foldr_xor_range_natToBits (arNumEqs t) s (edgeQuadMat B t e)

private theorem boolToZMod2_boolCombB (t s : ℕ) :
    boolToZMod2 (boolCombB t s) =
    ∑ m : Fin (arNumEqs t), natToBits (arNumEqs t) s m * quadRhs t m :=
  foldr_bxor_range_boolToZMod2 (arNumEqs t) s edgeQuadRhs

/-! ### Embeddings, projections, and local-view encoding -/

private def embedU (B t : ℕ) (r : Fin (arLabelBits B) → ZMod 2) :
    Fin (arWitnessVars B t) → ZMod 2 :=
  fun k => if h : k.val < arLabelBits B then r ⟨k.val, h⟩ else 0

private def embedV (B t : ℕ) (r : Fin (arLabelBits B) → ZMod 2) :
    Fin (arWitnessVars B t) → ZMod 2 :=
  fun k =>
    if h : arLabelBits B ≤ k.val ∧ k.val < 2 * arLabelBits B then
      r ⟨k.val - arLabelBits B, by omega⟩
    else 0

private def projU (B t : ℕ) (z : Fin (arWitnessVars B t) → ZMod 2) :
    Fin (arLabelBits B) → ZMod 2 :=
  fun i => z ⟨i.val, by unfold arWitnessVars; omega⟩

private def projV (B t : ℕ) (z : Fin (arWitnessVars B t) → ZMod 2) :
    Fin (arLabelBits B) → ZMod 2 :=
  fun i => z ⟨arLabelBits B + i.val, by unfold arWitnessVars; omega⟩

private theorem natToBits_embedU (B t : ℕ) {r : ℕ} (hr : r < 2 ^ arLabelBits B) :
    natToBits (arWitnessVars B t) r = embedU B t (natToBits (arLabelBits B) r) := by
  funext k
  unfold natToBits embedU
  split_ifs with hk
  · rfl
  · have hlt : r < 2 ^ k.val :=
      lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    simp [Nat.testBit_lt_two_pow hlt, boolToZMod2]

private theorem natToBits_embedV (B t : ℕ) {r : ℕ} (hr : r < 2 ^ arLabelBits B) :
    natToBits (arWitnessVars B t) (r <<< arLabelBits B) =
    embedV B t (natToBits (arLabelBits B) r) := by
  funext k
  unfold natToBits embedV
  rw [testBit_shiftLeft_eq]
  split_ifs with h1 h2 h3
  · rfl
  · have hge : arLabelBits B ≤ k.val - arLabelBits B := by omega
    have hlt : r < 2 ^ (k.val - arLabelBits B) :=
      lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hge)
    simp [Nat.testBit_lt_two_pow hlt, boolToZMod2]
  · omega
  · simp [boolToZMod2]

private theorem linFun_embedU (B t : ℕ) (z : Fin (arWitnessVars B t) → ZMod 2)
    (r : Fin (arLabelBits B) → ZMod 2) :
    linFun z (embedU B t r) = linFun (projU B t z) r := by
  simp only [linFun_apply, dotProduct, embedU, projU]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (arWitnessVars B t) => k.val < arLabelBits B)]
  have hzero : (∑ k ∈ Finset.univ.filter
      (fun k : Fin (arWitnessVars B t) => ¬ k.val < arLabelBits B),
      z k * if h : k.val < arLabelBits B then r ⟨k.val, h⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk]
  rw [hzero, add_zero]
  have hNdef : arWitnessVars B t = 2 * arLabelBits B + 48 * t := rfl
  symm
  refine Finset.sum_nbij (fun i : Fin (arLabelBits B) =>
      (⟨i.val, by omega⟩ : Fin (arWitnessVars B t))) ?_ ?_ ?_ ?_
  · intro i _; simp [i.isLt]
  · intro i1 _ i2 _ h; exact Fin.ext (Fin.mk.inj h)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _; simp [i.isLt]

private theorem linFun_embedV (B t : ℕ) (z : Fin (arWitnessVars B t) → ZMod 2)
    (r : Fin (arLabelBits B) → ZMod 2) :
    linFun z (embedV B t r) = linFun (projV B t z) r := by
  have hNdef : arWitnessVars B t = 2 * arLabelBits B + 48 * t := rfl
  simp only [linFun_apply, dotProduct, embedV, projV]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin (arWitnessVars B t) =>
      arLabelBits B ≤ k.val ∧ k.val < 2 * arLabelBits B)]
  have hzero : (∑ k ∈ Finset.univ.filter
      (fun k : Fin (arWitnessVars B t) =>
        ¬ (arLabelBits B ≤ k.val ∧ k.val < 2 * arLabelBits B)),
      z k * if h : arLabelBits B ≤ k.val ∧ k.val < 2 * arLabelBits B then
        r ⟨k.val - arLabelBits B, by omega⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk]
  rw [hzero, add_zero]
  symm
  refine Finset.sum_nbij (fun i : Fin (arLabelBits B) =>
      (⟨arLabelBits B + i.val, by omega⟩ : Fin (arWitnessVars B t)))
    ?_ ?_ ?_ ?_
  · intro i _; simp [show arLabelBits B ≤ arLabelBits B + i.val ∧
      arLabelBits B + i.val < 2 * arLabelBits B by omega]
  · intro i1 _ i2 _ h
    have := Fin.mk.inj h
    exact Fin.ext (by omega)
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨⟨k.val - arLabelBits B, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp only
    omega
  · intro i _
    have h1 : arLabelBits B ≤ arLabelBits B + i.val ∧
        arLabelBits B + i.val < 2 * arLabelBits B := by omega
    simp [h1]

private def encodeView {B : ℕ} (v : Fin B → Fin 16) : Fin (arLabelBits B) → ZMod 2 :=
  fun k =>
    boolToZMod2 ((v ⟨k.val / 4, Nat.div_lt_of_lt_mul (by
      have := k.isLt; unfold arLabelBits at this; omega)⟩).val.testBit (k.val % 4))

private def decodeSym {B : ℕ} (a : Fin (arLabelBits B) → ZMod 2) (pos : Fin B) : Fin 16 :=
  bitsToFin16 fun j => zmod2ToBool (a ⟨4 * pos.val + j.val, by unfold arLabelBits; omega⟩)

private def decodeView {B : ℕ} (a : Fin (arLabelBits B) → ZMod 2) : Fin B → Fin 16 :=
  fun pos => decodeSym a pos

private theorem decodeView_encodeView {B : ℕ} (v : Fin B → Fin 16) :
    decodeView (encodeView v) = v := by
  funext pos
  unfold decodeView decodeSym encodeView
  have hbits : (fun j : Fin 4 =>
      zmod2ToBool (boolToZMod2 ((v ⟨(4 * pos.val + j.val) / 4, by omega⟩).val.testBit
        ((4 * pos.val + j.val) % 4)))) = fin16ToBits (v pos) := by
    funext j
    rw [zmod2ToBool_boolToZMod2]
    have hdiv : (4 * pos.val + j.val) / 4 = pos.val := by omega
    have hmod : (4 * pos.val + j.val) % 4 = j.val := by omega
    have hfin : (⟨(4 * pos.val + j.val) / 4, by omega⟩ : Fin B) = pos := Fin.ext hdiv
    rw [hfin, hmod]
    rfl
  rw [hbits, bitsToFin16_fin16ToBits]

/-! ### Quadratic system completeness and soundness -/

private def pairMinterm (x0 x1 : ZMod 2) (r : ℕ) : ZMod 2 :=
  match r with
  | 0 => (1 + x0) * (1 + x1)
  | 1 => x0 * (1 + x1)
  | 2 => (1 + x0) * x1
  | _ => x0 * x1

private theorem pairEq0_iff (w x0 x1 : ZMod 2) :
    w * w + x0 * x0 + x1 * x1 + x0 * x1 = 1 ↔ w = pairMinterm x0 x1 0 := by
  decide +revert

private theorem pairEq1_iff (w x0 x1 : ZMod 2) :
    w * w + x0 * x0 + x0 * x1 = 0 ↔ w = pairMinterm x0 x1 1 := by
  decide +revert

private theorem pairEq2_iff (w x0 x1 : ZMod 2) :
    w * w + x1 * x1 + x0 * x1 = 0 ↔ w = pairMinterm x0 x1 2 := by
  decide +revert

private theorem pairEq3_iff (w x0 x1 : ZMod 2) :
    w * w + x0 * x1 = 0 ↔ w = pairMinterm x0 x1 3 := by
  decide +revert

private theorem minterm_eq_indicator (x0 x1 x2 x3 : ZMod 2) (α : Fin 16) :
    pairMinterm x0 x1 (α.val % 4) * pairMinterm x2 x3 (α.val / 4) =
    if bitsToFin16 (fun j : Fin 4 => match j with
      | ⟨0, _⟩ => zmod2ToBool x0 | ⟨1, _⟩ => zmod2ToBool x1
      | ⟨2, _⟩ => zmod2ToBool x2 | ⟨3, _⟩ => zmod2ToBool x3) = α
    then 1 else 0 := by
  decide +revert

private theorem sum_pairEqPairs {N₀ wIdx x0 x1 r : ℕ} (z : Fin N₀ → ZMod 2)
    (hw : wIdx < N₀) (h0 : x0 < N₀) (h1 : x1 < N₀) (hr : r < 4) :
    (linFun (outerVec z z) (natToBits (N₀ * N₀) (matOfPairs N₀ (pairEqPairs wIdx x0 x1 r))) =
      if r = 0 then 1 else 0) ↔
    z ⟨wIdx, hw⟩ = pairMinterm (z ⟨x0, h0⟩) (z ⟨x1, h1⟩) r := by
  rw [linFun_outerVec_matOfPairs z _ (pairEqPairs_lt hw h0 h1)]
  interval_cases r
  · simp only [pairEqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hw, h0, h1, and_self, ↓reduceDIte, add_zero, ↓reduceIte]
    have hassoc : z ⟨wIdx, hw⟩ * z ⟨wIdx, hw⟩ +
        (z ⟨x0, h0⟩ * z ⟨x0, h0⟩ + (z ⟨x1, h1⟩ * z ⟨x1, h1⟩ + z ⟨x0, h0⟩ * z ⟨x1, h1⟩)) =
        z ⟨wIdx, hw⟩ * z ⟨wIdx, hw⟩ + z ⟨x0, h0⟩ * z ⟨x0, h0⟩ +
        z ⟨x1, h1⟩ * z ⟨x1, h1⟩ + z ⟨x0, h0⟩ * z ⟨x1, h1⟩ := by ring
    rw [hassoc]
    exact pairEq0_iff _ _ _
  · simp only [pairEqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hw, h0, h1, and_self, ↓reduceDIte, add_zero, one_ne_zero, ↓reduceIte]
    have hassoc : z ⟨wIdx, hw⟩ * z ⟨wIdx, hw⟩ +
        (z ⟨x0, h0⟩ * z ⟨x0, h0⟩ + z ⟨x0, h0⟩ * z ⟨x1, h1⟩) =
        z ⟨wIdx, hw⟩ * z ⟨wIdx, hw⟩ + z ⟨x0, h0⟩ * z ⟨x0, h0⟩ + z ⟨x0, h0⟩ * z ⟨x1, h1⟩ := by
      ring
    rw [hassoc]
    exact pairEq1_iff _ _ _
  · simp only [pairEqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hw, h0, h1, and_self, ↓reduceDIte, add_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    have hassoc : z ⟨wIdx, hw⟩ * z ⟨wIdx, hw⟩ +
        (z ⟨x1, h1⟩ * z ⟨x1, h1⟩ + z ⟨x0, h0⟩ * z ⟨x1, h1⟩) =
        z ⟨wIdx, hw⟩ * z ⟨wIdx, hw⟩ + z ⟨x1, h1⟩ * z ⟨x1, h1⟩ + z ⟨x0, h0⟩ * z ⟨x1, h1⟩ := by
      ring
    rw [hassoc]
    exact pairEq2_iff _ _ _
  · simp only [pairEqPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hw, h0, h1, and_self, ↓reduceDIte, add_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
    exact pairEq3_iff _ _ _

private theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ZMod 2) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

private theorem list_sum_finRange {n : ℕ} (f : Fin n → ZMod 2) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_def]

private theorem sum_predEqPairs {N₀ muABase muBBase : ℕ}
    (z : Fin N₀ → ZMod 2) (pred : Fin 16 → Fin 16 → Bool)
    (hA : muABase + 16 ≤ N₀) (hB : muBBase + 16 ≤ N₀)
    (αStar βStar : Fin 16)
    (hzA : ∀ α : Fin 16, z ⟨muABase + α.val, by omega⟩ = if αStar = α then 1 else 0)
    (hzB : ∀ β : Fin 16, z ⟨muBBase + β.val, by omega⟩ = if βStar = β then 1 else 0) :
    linFun (outerVec z z)
      (natToBits (N₀ * N₀) (matOfPairs N₀ (predEqPairs muABase muBBase pred))) =
    if pred αStar βStar then 0 else 1 := by
  have hlt : ∀ pq ∈ predEqPairs muABase muBBase pred, pq.1 < N₀ ∧ pq.2 < N₀ := by
    intro pq hpq
    unfold predEqPairs at hpq
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hpq
    rcases hpq with ⟨α, β, hmem⟩
    split_ifs at hmem
    · simp at hmem
    · simp only [List.mem_singleton] at hmem
      rw [hmem]
      exact ⟨by omega, by omega⟩
  rw [linFun_outerVec_matOfPairs z _ hlt]
  unfold predEqPairs
  rw [list_sum_flatMap]
  have h1 : (List.finRange 16).map (fun α : Fin 16 =>
      (((List.finRange 16).flatMap fun β : Fin 16 =>
        if pred α β then [] else [(muABase + α.val, muBBase + β.val)]).map
          fun pq => if h : pq.1 < N₀ ∧ pq.2 < N₀ then z ⟨pq.1, h.1⟩ * z ⟨pq.2, h.2⟩ else 0).sum) =
      (List.finRange 16).map (fun α : Fin 16 =>
        ∑ β : Fin 16, if pred α β then (0 : ZMod 2) else
          (if αStar = α then 1 else 0) * (if βStar = β then 1 else 0)) := by
    apply List.map_congr_left
    intro α _
    rw [list_sum_flatMap, list_sum_finRange]
    apply Finset.sum_congr rfl
    intro β _
    by_cases hp : pred α β = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hα : muABase + α.val < N₀ := by omega
      have hβ : muBBase + β.val < N₀ := by omega
      rw [dite_eq_left ⟨hα, hβ⟩, hzA α, hzB β]
  rw [h1, list_sum_finRange]
  rw [Finset.sum_eq_single αStar]
  · rw [Finset.sum_eq_single βStar]
    · simp
    · intro β _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ βStar) h
  · intro α _ hne
    apply Finset.sum_eq_zero
    intro β _
    simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ αStar) h

private def witnessZ (B t : ℕ) (e : PoweredEdge B t) (A : ℕ → Fin B → Fin 16) :
    Fin (arWitnessVars B t) → ZMod 2 :=
  fun k =>
    let L := arLabelBits B
    if h1 : k.val < L then
      encodeView (A e.u) ⟨k.val, h1⟩
    else if h2 : k.val < 2 * L then
      encodeView (A e.v) ⟨k.val - L, by omega⟩
    else
      let i := (k.val - 2 * L) / 48
      let off := (k.val - 2 * L) % 48
      if hi : i < t then
        let c := e.checks ⟨i, hi⟩
        let a := encodeView (A e.u)
        let b := encodeView (A e.v)
        let ax := fun j : Fin 4 => a ⟨4 * c.posU.val + j.val, by unfold arLabelBits; omega⟩
        let bx := fun j : Fin 4 => b ⟨4 * c.posV.val + j.val, by unfold arLabelBits; omega⟩
        if off < 4 then
          pairMinterm (ax 0) (ax 1) off
        else if off < 8 then
          pairMinterm (ax 2) (ax 3) (off - 4)
        else if off < 24 then
          if (A e.u c.posU).val = off - 8 then 1 else 0
        else if off < 28 then
          pairMinterm (bx 0) (bx 1) (off - 24)
        else if off < 32 then
          pairMinterm (bx 2) (bx 3) (off - 28)
        else
          if (A e.v c.posV).val = off - 32 then 1 else 0
      else 0

private theorem projU_witnessZ (B t : ℕ) (e : PoweredEdge B t) (A : ℕ → Fin B → Fin 16) :
    projU B t (witnessZ B t e A) = encodeView (A e.u) := by
  funext i
  simp [projU, witnessZ, i.isLt]

private theorem projV_witnessZ (B t : ℕ) (e : PoweredEdge B t) (A : ℕ → Fin B → Fin 16) :
    projV B t (witnessZ B t e A) = encodeView (A e.v) := by
  funext i
  unfold projV witnessZ
  dsimp only
  have h1 : ¬ arLabelBits B + i.val < arLabelBits B := by omega
  have h2 : arLabelBits B + i.val < 2 * arLabelBits B := by omega
  rw [dite_eq_right h1, dite_eq_left h2]
  congr 1
  apply Fin.ext
  dsimp only
  omega

private theorem decodeSym_bits_eq {B : ℕ} (a : Fin (arLabelBits B) → ZMod 2) (pos : Fin B) :
    bitsToFin16 (fun j : Fin 4 => match j with
      | ⟨0, _⟩ => zmod2ToBool (a ⟨4 * pos.val, by unfold arLabelBits; omega⟩)
      | ⟨1, _⟩ => zmod2ToBool (a ⟨4 * pos.val + 1, by unfold arLabelBits; omega⟩)
      | ⟨2, _⟩ => zmod2ToBool (a ⟨4 * pos.val + 2, by unfold arLabelBits; omega⟩)
      | ⟨3, _⟩ => zmod2ToBool (a ⟨4 * pos.val + 3, by unfold arLabelBits; omega⟩)) =
    decodeSym a pos := by
  unfold decodeSym
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem witnessZ_quad_sat {B t : ℕ} {e : PoweredEdge B t} {A : ℕ → Fin B → Fin 16}
    (hsat : e.sat A = true) (m : Fin (arNumEqs t)) :
    linFun (outerVec (witnessZ B t e A) (witnessZ B t e A)) (quadVec B t e m) = quadRhs t m := by
  set z := witnessZ B t e A
  set L := arLabelBits B
  set i := m.val / 49
  set r := m.val % 49
  have hLdef : L = 4 * B := rfl
  have hNdef : arWitnessVars B t = 2 * L + 48 * t := rfl
  have hMdef : arNumEqs t = 49 * t := rfl
  have hi : i < t := by
    have := m.isLt; omega
  have hrlt : r < 49 := Nat.mod_lt _ (by decide)
  set c := e.checks ⟨i, hi⟩
  set baseW := 2 * L + 48 * i
  have hbaseW : baseW = 2 * L + 48 * i := rfl
  have hcheck : c.pred (A e.u c.posU) (A e.v c.posV) = true := by
    unfold PoweredEdge.sat at hsat
    rw [List.all_eq_true] at hsat
    exact hsat ⟨i, hi⟩ (List.mem_finRange _)
  have hzU : ∀ j : Fin 4,
      z ⟨4 * c.posU.val + j.val, by omega⟩ =
      encodeView (A e.u) ⟨4 * c.posU.val + j.val, by omega⟩ := by
    intro j
    have hlt : 4 * c.posU.val + j.val < L := by omega
    simp [z, witnessZ, L, hlt]
  have hzV : ∀ j : Fin 4,
      z ⟨L + 4 * c.posV.val + j.val, by omega⟩ =
      encodeView (A e.v) ⟨4 * c.posV.val + j.val, by omega⟩ := by
    intro j
    have h1 : ¬ L + 4 * c.posV.val + j.val < L := by omega
    have h2 : L + 4 * c.posV.val + j.val < 2 * L := by omega
    simp only [z, witnessZ, L, h1, ↓reduceDIte, h2]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  have hzW : ∀ off : ℕ, (hoff : off < 48) →
      z ⟨baseW + off, by omega⟩ =
      let a := encodeView (A e.u)
      let b := encodeView (A e.v)
      let ax := fun j : Fin 4 => a ⟨4 * c.posU.val + j.val, by omega⟩
      let bx := fun j : Fin 4 => b ⟨4 * c.posV.val + j.val, by omega⟩
      if off < 4 then pairMinterm (ax 0) (ax 1) off
      else if off < 8 then pairMinterm (ax 2) (ax 3) (off - 4)
      else if off < 24 then if (A e.u c.posU).val = off - 8 then 1 else 0
      else if off < 28 then pairMinterm (bx 0) (bx 1) (off - 24)
      else if off < 32 then pairMinterm (bx 2) (bx 3) (off - 28)
      else if (A e.v c.posV).val = off - 32 then 1 else 0 := by
    intro off hoff
    have h1 : ¬ baseW + off < L := by omega
    have h2 : ¬ baseW + off < 2 * L := by omega
    have hdiv : (baseW + off - 2 * L) / 48 = i := by omega
    have hmod : (baseW + off - 2 * L) % 48 = off := by omega
    simp only [z, witnessZ, L, h1, h2, ↓reduceDIte, hdiv, hmod, hi]
    rfl
  unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs
  simp only [show m.val / 49 = i from rfl, show m.val % 49 = r from rfl, dite_eq_left hi]
  split_ifs with hr4 hr8 hr24 hr28 hr32 hr48
  · have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) =
        if r = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs, sum_pairEqPairs z (by omega) (by omega) (by omega) hr4]
    rw [hzW r (by omega), ite_eq_left hr4]
    congr 1
    · exact (hzU 0).symm
    · exact (hzU 1).symm
  · have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) =
        if r - 4 = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs, sum_pairEqPairs z (by omega) (by omega) (by omega) (by omega)]
    rw [hzW r (by omega), ite_eq_right hr4, ite_eq_left hr8]
    congr 1
    · exact (hzU 2).symm
    · exact (hzU 3).symm
  · have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) = 0 := by
      interval_cases r <;> decide
    rw [hrhs, linFun_outerVec_matOfPairs z _ (by
      intro pq hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl <;> omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hα : r - 8 < 16 := by omega
    have h0 : baseW + 8 + (r - 8) < arWitnessVars B t := by omega
    have h1 : baseW + (r - 8) % 4 < arWitnessVars B t := by omega
    have h2 : baseW + 4 + (r - 8) / 4 < arWitnessVars B t := by omega
    rw [dite_eq_left ⟨h0, h0⟩, dite_eq_left ⟨h1, h2⟩, zmod2_mul_self, zmod2_add_eq_zero_iff]
    have h0' : baseW + 8 + (r - 8) = baseW + r := by omega
    have h2' : baseW + 4 + (r - 8) / 4 = baseW + (4 + (r - 8) / 4) := by omega
    have hzw0 := hzW r (by omega)
    have hzw1 := hzW ((r - 8) % 4) (by omega)
    have hzw2 := hzW (4 + (r - 8) / 4) (by omega)
    simp only [hr4, hr8, hr24, ↓reduceIte] at hzw0
    simp only [show (r - 8) % 4 < 4 by omega, ↓reduceIte] at hzw1
    simp only [show ¬ 4 + (r - 8) / 4 < 4 by omega, show 4 + (r - 8) / 4 < 8 by omega,
      Nat.add_sub_cancel_left, ↓reduceIte] at hzw2
    rw [show (⟨baseW + 8 + (r - 8), h0⟩ : Fin _) = ⟨baseW + r, by omega⟩ from Fin.ext h0',
      show (⟨baseW + 4 + (r - 8) / 4, h2⟩ : Fin _) = ⟨baseW + (4 + (r - 8) / 4), by omega⟩
        from Fin.ext h2', hzw0, hzw1, hzw2]
    set αFin : Fin 16 := ⟨r - 8, hα⟩
    rw [minterm_eq_indicator _ _ _ _ αFin]
    have hdec : bitsToFin16 (fun j : Fin 4 => match j with
        | ⟨0, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.u) ⟨4 * c.posU.val + j.val, by omega⟩) 0)
        | ⟨1, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.u) ⟨4 * c.posU.val + j.val, by omega⟩) 1)
        | ⟨2, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.u) ⟨4 * c.posU.val + j.val, by omega⟩) 2)
        | ⟨3, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.u) ⟨4 * c.posU.val + j.val, by omega⟩) 3)) =
        A e.u c.posU := by
      have h1 : bitsToFin16 (fun j : Fin 4 => match j with
          | ⟨0, _⟩ => zmod2ToBool (encodeView (A e.u) ⟨4 * c.posU.val, by omega⟩)
          | ⟨1, _⟩ => zmod2ToBool (encodeView (A e.u) ⟨4 * c.posU.val + 1, by omega⟩)
          | ⟨2, _⟩ => zmod2ToBool (encodeView (A e.u) ⟨4 * c.posU.val + 2, by omega⟩)
          | ⟨3, _⟩ => zmod2ToBool (encodeView (A e.u) ⟨4 * c.posU.val + 3, by omega⟩)) =
          A e.u c.posU := by
        rw [decodeSym_bits_eq]
        exact congrFun (decodeView_encodeView (A e.u)) c.posU
      exact h1
    rw [hdec]
    by_cases heq : A e.u c.posU = αFin
    · simp [heq, αFin]
    · have hv : (A e.u c.posU).val ≠ r - 8 := fun h => heq (Fin.ext h)
      simp [heq, hv]
  · have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) =
        if r - 24 = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs, sum_pairEqPairs z (by omega) (by omega) (by omega) (by omega)]
    rw [hzW r (by omega), ite_eq_right hr4, ite_eq_right hr8, ite_eq_right hr24, ite_eq_left hr28]
    congr 1
    · exact (hzV 0).symm
    · exact (hzV 1).symm
  · have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) =
        if r - 28 = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs, sum_pairEqPairs z (by omega) (by omega) (by omega) (by omega)]
    rw [hzW r (by omega), ite_eq_right hr4, ite_eq_right hr8, ite_eq_right hr24,
      ite_eq_right hr28, ite_eq_left hr32]
    congr 1
    · exact (hzV 2).symm
    · exact (hzV 3).symm
  · have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) = 0 := by
      interval_cases r <;> decide
    rw [hrhs, linFun_outerVec_matOfPairs z _ (by
      intro pq hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl <;> omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hβ : r - 32 < 16 := by omega
    have h0 : baseW + 32 + (r - 32) < arWitnessVars B t := by omega
    have h1 : baseW + 24 + (r - 32) % 4 < arWitnessVars B t := by omega
    have h2 : baseW + 28 + (r - 32) / 4 < arWitnessVars B t := by omega
    rw [dite_eq_left ⟨h0, h0⟩, dite_eq_left ⟨h1, h2⟩, zmod2_mul_self, zmod2_add_eq_zero_iff]
    have h0' : baseW + 32 + (r - 32) = baseW + r := by omega
    have h1' : baseW + 24 + (r - 32) % 4 = baseW + (24 + (r - 32) % 4) := by omega
    have h2' : baseW + 28 + (r - 32) / 4 = baseW + (28 + (r - 32) / 4) := by omega
    have hzw0 := hzW r (by omega)
    have hzw1 := hzW (24 + (r - 32) % 4) (by omega)
    have hzw2 := hzW (28 + (r - 32) / 4) (by omega)
    simp only [hr4, hr8, hr24, hr28, hr32, ↓reduceIte] at hzw0
    simp only [show ¬ 24 + (r - 32) % 4 < 4 by omega,
      show ¬ 24 + (r - 32) % 4 < 8 by omega,
      show ¬ 24 + (r - 32) % 4 < 24 by omega,
      show 24 + (r - 32) % 4 < 28 by omega, Nat.add_sub_cancel_left, ↓reduceIte] at hzw1
    simp only [show ¬ 28 + (r - 32) / 4 < 4 by omega,
      show ¬ 28 + (r - 32) / 4 < 8 by omega,
      show ¬ 28 + (r - 32) / 4 < 24 by omega,
      show ¬ 28 + (r - 32) / 4 < 28 by omega,
      show 28 + (r - 32) / 4 < 32 by omega, Nat.add_sub_cancel_left, ↓reduceIte] at hzw2
    rw [show (⟨baseW + 32 + (r - 32), h0⟩ : Fin _) = ⟨baseW + r, by omega⟩ from Fin.ext h0',
      show (⟨baseW + 24 + (r - 32) % 4, h1⟩ : Fin _) = ⟨baseW + (24 + (r - 32) % 4), by omega⟩
        from Fin.ext h1',
      show (⟨baseW + 28 + (r - 32) / 4, h2⟩ : Fin _) = ⟨baseW + (28 + (r - 32) / 4), by omega⟩
        from Fin.ext h2', hzw0, hzw1, hzw2]
    set βFin : Fin 16 := ⟨r - 32, hβ⟩
    rw [minterm_eq_indicator _ _ _ _ βFin]
    have hdec : bitsToFin16 (fun j : Fin 4 => match j with
        | ⟨0, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.v) ⟨4 * c.posV.val + j.val, by omega⟩) 0)
        | ⟨1, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.v) ⟨4 * c.posV.val + j.val, by omega⟩) 1)
        | ⟨2, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.v) ⟨4 * c.posV.val + j.val, by omega⟩) 2)
        | ⟨3, _⟩ => zmod2ToBool ((fun j : Fin 4 =>
            encodeView (A e.v) ⟨4 * c.posV.val + j.val, by omega⟩) 3)) =
        A e.v c.posV := by
      have h1 : bitsToFin16 (fun j : Fin 4 => match j with
          | ⟨0, _⟩ => zmod2ToBool (encodeView (A e.v) ⟨4 * c.posV.val, by omega⟩)
          | ⟨1, _⟩ => zmod2ToBool (encodeView (A e.v) ⟨4 * c.posV.val + 1, by omega⟩)
          | ⟨2, _⟩ => zmod2ToBool (encodeView (A e.v) ⟨4 * c.posV.val + 2, by omega⟩)
          | ⟨3, _⟩ => zmod2ToBool (encodeView (A e.v) ⟨4 * c.posV.val + 3, by omega⟩)) =
          A e.v c.posV := by
        rw [decodeSym_bits_eq]
        exact congrFun (decodeView_encodeView (A e.v)) c.posV
      exact h1
    rw [hdec]
    by_cases heq : A e.v c.posV = βFin
    · simp [heq, βFin]
    · have hv : (A e.v c.posV).val ≠ r - 32 := fun h => heq (Fin.ext h)
      simp [heq, hv]
  · have hr48eq : r = 48 := by omega
    have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) = 0 := by
      rw [hr48eq]; decide
    rw [hrhs]
    have hsum := sum_predEqPairs z c.pred
      (muABase := baseW + 8) (muBBase := baseW + 32) (by omega) (by omega)
      (A e.u c.posU) (A e.v c.posV)
      (fun α => by
        have h := hzW (8 + α.val) (by omega)
        simp only [show ¬ 8 + α.val < 4 by omega, show ¬ 8 + α.val < 8 by omega,
          show 8 + α.val < 24 by omega, Nat.add_sub_cancel_left, ↓reduceIte] at h
        rw [show (⟨baseW + 8 + α.val, by omega⟩ : Fin _) =
          ⟨baseW + (8 + α.val), by omega⟩ from Fin.ext (by dsimp only; omega), h]
        by_cases heq : A e.u c.posU = α
        · simp [heq]
        · have hv : (A e.u c.posU).val ≠ α.val := fun hval => heq (Fin.ext hval)
          simp [heq, hv])
      (fun β => by
        have h := hzW (32 + β.val) (by omega)
        simp only [show ¬ 32 + β.val < 4 by omega, show ¬ 32 + β.val < 8 by omega,
          show ¬ 32 + β.val < 24 by omega, show ¬ 32 + β.val < 28 by omega,
          show ¬ 32 + β.val < 32 by omega, Nat.add_sub_cancel_left, ↓reduceIte] at h
        rw [show (⟨baseW + 32 + β.val, by omega⟩ : Fin _) =
          ⟨baseW + (32 + β.val), by omega⟩ from Fin.ext (by dsimp only; omega), h]
        by_cases heq : A e.v c.posV = β
        · simp [heq]
        · have hv : (A e.v c.posV).val ≠ β.val := fun hval => heq (Fin.ext hval)
          simp [heq, hv])
    rw [hsum, hcheck]
    rfl

private theorem quad_system_sound {B t : ℕ} {e : PoweredEdge B t}
    {z : Fin (arWitnessVars B t) → ZMod 2}
    (heqs : ∀ m : Fin (arNumEqs t), linFun (outerVec z z) (quadVec B t e m) = quadRhs t m)
    {A : ℕ → Fin B → Fin 16}
    (hAu : A e.u = decodeView (projU B t z)) (hAv : A e.v = decodeView (projV B t z)) :
    e.sat A = true := by
  unfold PoweredEdge.sat
  rw [List.all_eq_true]
  intro i _
  set L := arLabelBits B
  set c := e.checks i
  set baseW := 2 * L + 48 * i.val
  have hLdef : L = 4 * B := rfl
  have hNdef : arWitnessVars B t = 2 * L + 48 * t := rfl
  have hMdef : arNumEqs t = 49 * t := rfl
  have hbaseW : baseW = 2 * L + 48 * i.val := rfl
  have heqAt : ∀ r : ℕ, (hr : r < 49) →
      linFun (outerVec z z) (quadVec B t e ⟨49 * i.val + r, by omega⟩) =
      quadRhs t ⟨49 * i.val + r, by omega⟩ :=
    fun r hr => heqs ⟨49 * i.val + r, by omega⟩
  have hloA : ∀ r : ℕ, (hr : r < 4) →
      z ⟨baseW + r, by omega⟩ =
      pairMinterm
        (z ⟨4 * c.posU.val, by omega⟩)
        (z ⟨4 * c.posU.val + 1, by omega⟩) r := by
    intro r hr
    have h := heqAt r (by omega)
    unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at h
    have hdiv : (49 * i.val + r) / 49 = i.val := by omega
    have hmod : (49 * i.val + r) % 49 = r := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, hr, ↓reduceIte] at h
    have hrhs : boolToZMod2 (r == 0 || r == 4 || r == 24 || r == 28) =
        if r = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs] at h
    exact (sum_pairEqPairs z (by omega) (by omega) (by omega) hr).mp h
  have hhiA : ∀ r : ℕ, (hr : r < 4) →
      z ⟨baseW + 4 + r, by omega⟩ =
      pairMinterm
        (z ⟨4 * c.posU.val + 2, by omega⟩)
        (z ⟨4 * c.posU.val + 3, by omega⟩) r := by
    intro r hr
    have h := heqAt (4 + r) (by omega)
    unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at h
    have hdiv : (49 * i.val + (4 + r)) / 49 = i.val := by omega
    have hmod : (49 * i.val + (4 + r)) % 49 = 4 + r := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ 4 + r < 4 by omega,
      show 4 + r < 8 by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h
    have hrhs : boolToZMod2 (4 + r == 0 || 4 + r == 4 || 4 + r == 24 || 4 + r == 28) =
        if r = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs] at h
    have hres := (sum_pairEqPairs z (by omega) (by omega) (by omega) hr).mp h
    convert hres using 2
    apply Fin.ext; dsimp only; omega
  have hmuA : ∀ α : Fin 16,
      z ⟨baseW + 8 + α.val, by omega⟩ =
      if A e.u c.posU = α then 1 else 0 := by
    intro α
    have h := heqAt (8 + α.val) (by omega)
    unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at h
    have hdiv : (49 * i.val + (8 + α.val)) / 49 = i.val := by omega
    have hmod : (49 * i.val + (8 + α.val)) % 49 = 8 + α.val := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ 8 + α.val < 4 by omega,
      show ¬ 8 + α.val < 8 by omega, show 8 + α.val < 24 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] at h
    have hrhs : boolToZMod2 (8 + α.val == 0 || 8 + α.val == 4 || 8 + α.val == 24 ||
        8 + α.val == 28) = 0 := by
      have hα := α.isLt; interval_cases α.val <;> decide
    rw [hrhs, linFun_outerVec_matOfPairs z _ (by
      intro pq hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl <;> omega)] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have h0 : baseW + 8 + α.val < arWitnessVars B t := by omega
    have h1 : baseW + α.val % 4 < arWitnessVars B t := by omega
    have h2 : baseW + 4 + α.val / 4 < arWitnessVars B t := by omega
    rw [dite_eq_left ⟨h0, h0⟩, dite_eq_left ⟨h1, h2⟩, zmod2_mul_self, zmod2_add_eq_zero_iff] at h
    rw [h, hloA (α.val % 4) (by omega), hhiA (α.val / 4) (by omega),
      minterm_eq_indicator _ _ _ _ α, hAu]
    have hdec : bitsToFin16 (fun j : Fin 4 => match j with
        | ⟨0, _⟩ => zmod2ToBool (z ⟨4 * c.posU.val, by omega⟩)
        | ⟨1, _⟩ => zmod2ToBool (z ⟨4 * c.posU.val + 1, by omega⟩)
        | ⟨2, _⟩ => zmod2ToBool (z ⟨4 * c.posU.val + 2, by omega⟩)
        | ⟨3, _⟩ => zmod2ToBool (z ⟨4 * c.posU.val + 3, by omega⟩)) =
        decodeView (projU B t z) c.posU :=
      decodeSym_bits_eq (projU B t z) c.posU
    rw [hdec]
  have hloB : ∀ r : ℕ, (hr : r < 4) →
      z ⟨baseW + 24 + r, by omega⟩ =
      pairMinterm
        (z ⟨L + 4 * c.posV.val, by omega⟩)
        (z ⟨L + 4 * c.posV.val + 1, by omega⟩) r := by
    intro r hr
    have h := heqAt (24 + r) (by omega)
    unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at h
    have hdiv : (49 * i.val + (24 + r)) / 49 = i.val := by omega
    have hmod : (49 * i.val + (24 + r)) % 49 = 24 + r := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ 24 + r < 4 by omega,
      show ¬ 24 + r < 8 by omega, show ¬ 24 + r < 24 by omega, show 24 + r < 28 by omega,
      ↓reduceIte, Nat.add_sub_cancel_left] at h
    have hrhs : boolToZMod2 (24 + r == 0 || 24 + r == 4 || 24 + r == 24 || 24 + r == 28) =
        if r = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs] at h
    have hres := (sum_pairEqPairs z (by omega) (by omega) (by omega) hr).mp h
    convert hres using 2
    apply Fin.ext; dsimp only; omega
  have hhiB : ∀ r : ℕ, (hr : r < 4) →
      z ⟨baseW + 28 + r, by omega⟩ =
      pairMinterm
        (z ⟨L + 4 * c.posV.val + 2, by omega⟩)
        (z ⟨L + 4 * c.posV.val + 3, by omega⟩) r := by
    intro r hr
    have h := heqAt (28 + r) (by omega)
    unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at h
    have hdiv : (49 * i.val + (28 + r)) / 49 = i.val := by omega
    have hmod : (49 * i.val + (28 + r)) % 49 = 28 + r := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ 28 + r < 4 by omega,
      show ¬ 28 + r < 8 by omega, show ¬ 28 + r < 24 by omega, show ¬ 28 + r < 28 by omega,
      show 28 + r < 32 by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h
    have hrhs : boolToZMod2 (28 + r == 0 || 28 + r == 4 || 28 + r == 24 || 28 + r == 28) =
        if r = 0 then 1 else 0 := by
      interval_cases r <;> decide
    rw [hrhs] at h
    have hres := (sum_pairEqPairs z (by omega) (by omega) (by omega) hr).mp h
    convert hres using 2
    apply Fin.ext; dsimp only; omega
  have hmuB : ∀ β : Fin 16,
      z ⟨baseW + 32 + β.val, by omega⟩ =
      if A e.v c.posV = β then 1 else 0 := by
    intro β
    have h := heqAt (32 + β.val) (by omega)
    unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at h
    have hdiv : (49 * i.val + (32 + β.val)) / 49 = i.val := by omega
    have hmod : (49 * i.val + (32 + β.val)) % 49 = 32 + β.val := by omega
    simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ 32 + β.val < 4 by omega,
      show ¬ 32 + β.val < 8 by omega, show ¬ 32 + β.val < 24 by omega,
      show ¬ 32 + β.val < 28 by omega, show ¬ 32 + β.val < 32 by omega,
      show 32 + β.val < 48 by omega, ↓reduceIte, Nat.add_sub_cancel_left] at h
    have hrhs : boolToZMod2 (32 + β.val == 0 || 32 + β.val == 4 || 32 + β.val == 24 ||
        32 + β.val == 28) = 0 := by
      have hβ := β.isLt; interval_cases β.val <;> decide
    rw [hrhs, linFun_outerVec_matOfPairs z _ (by
      intro pq hpq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
      rcases hpq with rfl | rfl <;> omega)] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have h0 : baseW + 32 + β.val < arWitnessVars B t := by omega
    have h1 : baseW + 24 + β.val % 4 < arWitnessVars B t := by omega
    have h2 : baseW + 28 + β.val / 4 < arWitnessVars B t := by omega
    rw [dite_eq_left ⟨h0, h0⟩, dite_eq_left ⟨h1, h2⟩, zmod2_mul_self, zmod2_add_eq_zero_iff] at h
    rw [h, hloB (β.val % 4) (by omega), hhiB (β.val / 4) (by omega),
      minterm_eq_indicator _ _ _ _ β, hAv]
    have hdec : bitsToFin16 (fun j : Fin 4 => match j with
        | ⟨0, _⟩ => zmod2ToBool (z ⟨L + 4 * c.posV.val, by omega⟩)
        | ⟨1, _⟩ => zmod2ToBool (z ⟨L + 4 * c.posV.val + 1, by omega⟩)
        | ⟨2, _⟩ => zmod2ToBool (z ⟨L + 4 * c.posV.val + 2, by omega⟩)
        | ⟨3, _⟩ => zmod2ToBool (z ⟨L + 4 * c.posV.val + 3, by omega⟩)) =
        decodeView (projV B t z) c.posV := by
      unfold decodeView
      rw [← decodeSym_bits_eq (projV B t z) c.posV]
      apply congrArg bitsToFin16
      funext j
      fin_cases j
      · rfl
      · exact congrArg zmod2ToBool (congrArg z (Fin.ext (by dsimp only [projV, L]; omega)))
      · exact congrArg zmod2ToBool (congrArg z (Fin.ext (by dsimp only [projV, L]; omega)))
      · exact congrArg zmod2ToBool (congrArg z (Fin.ext (by dsimp only [projV, L]; omega)))
    rw [hdec]
  have hpred := heqAt 48 (by decide)
  unfold quadVec quadRhs edgeQuadMat edgeQuadPairs edgeQuadRhs at hpred
  have hdiv : (49 * i.val + 48) / 49 = i.val := by omega
  have hmod : (49 * i.val + 48) % 49 = 48 := by omega
  simp only [hdiv, hmod, i.isLt, ↓reduceDIte, show ¬ (48 : ℕ) < 4 by decide,
    show ¬ (48 : ℕ) < 8 by decide, show ¬ (48 : ℕ) < 24 by decide,
    show ¬ (48 : ℕ) < 28 by decide, show ¬ (48 : ℕ) < 32 by decide,
    show ¬ (48 : ℕ) < 48 by decide, ↓reduceIte] at hpred
  have hrhs : boolToZMod2 (48 == 0 || 48 == 4 || 48 == 24 || 48 == 28) = 0 := by decide
  rw [hrhs, sum_predEqPairs z c.pred (by omega) (by omega)
    (A e.u c.posU) (A e.v c.posV) hmuA hmuB] at hpred
  cases hp : c.pred (A e.u c.posU) (A e.v c.posV)
  · simp [hp] at hpred
  · rfl

/-! ### Completeness -/

private theorem mem_zipIdx_getElem {α : Type*} {l : List α} {x : α} {idx : ℕ}
    (h : (x, idx) ∈ l.zipIdx) : ∃ hlt : idx < l.length, l[idx]'hlt = x := by
  have hgen : ∀ (l : List α) (k : ℕ), (x, idx) ∈ l.zipIdx k →
      ∃ hlt : idx - k < l.length, k ≤ idx ∧ l[idx - k]'hlt = x := by
    intro l
    induction l with
    | nil => intro k hk; simp at hk
    | cons a tl ih =>
      intro k hk
      simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at hk
      rcases hk with ⟨rfl, rfl⟩ | htl
      · exact ⟨by simp, le_refl _, by simp⟩
      · obtain ⟨hlt, hle, heq⟩ := ih (k + 1) htl
        refine ⟨by simp; omega, by omega, ?_⟩
        have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
        simp [hsub, heq]
  obtain ⟨hlt, _, heq⟩ := hgen l 0 h
  exact ⟨by simpa using hlt, by simpa using heq⟩

private theorem filter_eq_nil_iff_forall {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = 0 ↔ ∀ a ∈ l, p a = false := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h a ha
    cases hp : p a
    · rfl
    · exact absurd hp (h a ha)
  · intro h a ha
    simp [h a ha]

private theorem compileCheck4_sat {cVar : ℕ} {chk : Check4} {σ : ℕ → Fin 16}
    (hsat : chk.sat σ = true)
    (hc : σ cVar = bitsToFin16 fun k => bit0OfFin16 (σ (chk.addr k))) :
    ∀ ed ∈ compileCheck4 cVar chk, ed.sat σ = true := by
  intro ed hed
  unfold compileCheck4 at hed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
  unfold Check4.sat at hsat
  rcases hed with rfl | rfl | rfl | rfl <;>
    simp only [Edge16.sat, hc, fin16ToBits_bitsToFin16, bitOfFin16_bitsToFin16, hsat,
      Bool.true_and, beq_iff_eq] <;> rfl

/-- Completeness of Hadamard alphabet reduction: satisfiability is preserved with completeness `1`.
-/
theorem alphabetReduce_complete {B t : ℕ} {P : PoweredCSP B t}
    (hwf : P.WellFormed) (hsat : P.Satisfiable) :
    (alphabetReduce B t P).Satisfiable := by
  rcases hsat with ⟨A, hA0⟩
  have hAllSat : ∀ e ∈ P.edges, e.sat A = true := by
    intro e he
    have hnil := (filter_eq_nil_iff_forall P.edges (fun ed => !ed.sat A)).mp hA0 e he
    simpa using hnil
  set L := arLabelBits B
  set N0 := arWitnessVars B t
  set G0 := arTensorDim B t
  set nV := P.numVars
  set shared := nV * 2 ^ L
  set blk := arEdgeVarBlock B t
  have hLdef : L = 4 * B := rfl
  have hN0def : N0 = 2 * L + 48 * t := rfl
  have hG0def : G0 = N0 * N0 := rfl
  have hblkdef : blk = 2 ^ N0 + 2 ^ G0 + 8 * 2 ^ arMaxCoins B t := rfl
  have hshdef : shared = nV * 2 ^ L := rfl
  have h2N0 : 0 < 2 ^ N0 := Nat.two_pow_pos _
  have h2G0 : 0 < 2 ^ G0 := Nat.two_pow_pos _
  have h2K : 0 < 2 ^ arMaxCoins B t := Nat.two_pow_pos _
  have hblk_pos : 0 < blk := by omega
  let σBase : ℕ → Fin 16 := fun v =>
    if v < shared then
      let u := v / 2 ^ L
      let r := v % 2 ^ L
      boolToFin16 (zmod2ToBool (linFun (encodeView (A u)) (natToBits L r)))
    else
      let rem := v - shared
      let idx := rem / blk
      let off := rem % blk
      if hidx : idx < P.edges.length then
        let e := P.edges[idx]'hidx
        let z := witnessZ B t e A
        if off < 2 ^ N0 then
          boolToFin16 (zmod2ToBool (linFun z (natToBits N0 off)))
        else if off < 2 ^ N0 + 2 ^ G0 then
          boolToFin16 (zmod2ToBool (linFun (outerVec z z) (natToBits G0 (off - 2 ^ N0))))
        else 0
      else 0
  let σ : ℕ → Fin 16 := fun v =>
    if v < shared then σBase v
    else
      let rem := v - shared
      let idx := rem / blk
      let off := rem % blk
      if hidx : idx < P.edges.length then
        if 2 ^ N0 + 2 ^ G0 ≤ off then
          let cIdx := off - (2 ^ N0 + 2 ^ G0)
          let e := P.edges[idx]'hidx
          let chks := edgeChecks B t nV idx e
          if hc : cIdx < chks.length then
            bitsToFin16 fun k => bit0OfFin16 (σBase ((chks[cIdx]'hc).addr k))
          else σBase v
        else σBase v
      else σBase v
  have hσ_pi : ∀ u r, u < nV → r < 2 ^ L →
      boolToZMod2 (bit0OfFin16 (σ (arPiVar B u r))) =
      linFun (encodeView (A u)) (natToBits L r) := by
    intro u r hu hr
    have hlt : arPiVar B u r < shared := by
      unfold arPiVar
      rw [hshdef]
      calc u * 2 ^ L + r < (u + 1) * 2 ^ L := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ nV * 2 ^ L := Nat.mul_le_mul_right _ hu
    have hdiv : arPiVar B u r / 2 ^ L = u := by
      unfold arPiVar
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod : arPiVar B u r % 2 ^ L = r := by
      unfold arPiVar
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    simp only [σ, σBase, hlt, ↓reduceIte, hdiv, hmod, bit0OfFin16_boolToFin16,
      boolToZMod2_zmod2ToBool]
  have hσ_f : ∀ (idx : ℕ) (hidx : idx < P.edges.length) (x : ℕ), x < 2 ^ N0 →
      boolToZMod2 (bit0OfFin16 (σ (arFVar B t nV idx x))) =
      linFun (witnessZ B t (P.edges[idx]'hidx) A) (natToBits N0 x) := by
    intro idx hidx x hx
    have hvar : arFVar B t nV idx x = shared + idx * blk + x := rfl
    have hge : shared ≤ arFVar B t nV idx x := by omega
    have hsub : arFVar B t nV idx x - shared = idx * blk + x := by omega
    have hxblk : x < blk := by omega
    have hdiv : (arFVar B t nV idx x - shared) / blk = idx := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hxblk, Nat.add_zero]
    have hmod : (arFVar B t nV idx x - shared) % blk = x := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxblk]
    have hnot : ¬ arFVar B t nV idx x < shared := by omega
    have hnot2 : ¬ 2 ^ N0 + 2 ^ G0 ≤ x := by omega
    simp only [σ, σBase, hnot, ↓reduceIte, hdiv, hmod, hidx, ↓reduceDIte, hnot2, hx,
      bit0OfFin16_boolToFin16, boolToZMod2_zmod2ToBool]
  have hσ_g : ∀ (idx : ℕ) (hidx : idx < P.edges.length) (m : ℕ), m < 2 ^ G0 →
      boolToZMod2 (bit0OfFin16 (σ (arGVar B t nV idx m))) =
      linFun (outerVec (witnessZ B t (P.edges[idx]'hidx) A)
        (witnessZ B t (P.edges[idx]'hidx) A)) (natToBits G0 m) := by
    intro idx hidx m hm
    have hvar : arGVar B t nV idx m = shared + idx * blk + 2 ^ N0 + m := rfl
    have hge : shared ≤ arGVar B t nV idx m := by omega
    have hsub : arGVar B t nV idx m - shared = idx * blk + (2 ^ N0 + m) := by omega
    have hmblk : 2 ^ N0 + m < blk := by omega
    have hdiv : (arGVar B t nV idx m - shared) / blk = idx := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hmblk, Nat.add_zero]
    have hmod : (arGVar B t nV idx m - shared) % blk = 2 ^ N0 + m := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmblk]
    have hnot : ¬ arGVar B t nV idx m < shared := by omega
    have hnot1 : ¬ 2 ^ N0 + m < 2 ^ N0 := by omega
    have hlt2 : 2 ^ N0 + m < 2 ^ N0 + 2 ^ G0 := by omega
    have hnot3 : ¬ 2 ^ N0 + 2 ^ G0 ≤ 2 ^ N0 + m := by omega
    simp only [σ, σBase, hnot, ↓reduceIte, hdiv, hmod, hidx, ↓reduceDIte, hnot3, hnot1, hlt2,
      Nat.add_sub_cancel_left, bit0OfFin16_boolToFin16, boolToZMod2_zmod2ToBool]
  have hσ_base_pi : ∀ u r, u < nV → r < 2 ^ L → σ (arPiVar B u r) = σBase (arPiVar B u r) := by
    intro u r hu hr
    have hlt : arPiVar B u r < shared := by
      unfold arPiVar
      rw [hshdef]
      calc u * 2 ^ L + r < (u + 1) * 2 ^ L := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ nV * 2 ^ L := Nat.mul_le_mul_right _ hu
    simp [σ, hlt]
  have hσ_base_f : ∀ (idx : ℕ) (hidx : idx < P.edges.length) (x : ℕ), x < 2 ^ N0 →
      σ (arFVar B t nV idx x) = σBase (arFVar B t nV idx x) := by
    intro idx hidx x hx
    have hvar : arFVar B t nV idx x = shared + idx * blk + x := rfl
    have hsub : arFVar B t nV idx x - shared = idx * blk + x := by omega
    have hxblk : x < blk := by omega
    have hdiv : (arFVar B t nV idx x - shared) / blk = idx := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hxblk, Nat.add_zero]
    have hmod : (arFVar B t nV idx x - shared) % blk = x := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxblk]
    simp [σ, show ¬ arFVar B t nV idx x < shared by omega, hdiv, hmod, hidx,
      show ¬ 2 ^ N0 + 2 ^ G0 ≤ x by omega]
  have hσ_base_g : ∀ (idx : ℕ) (hidx : idx < P.edges.length) (m : ℕ), m < 2 ^ G0 →
      σ (arGVar B t nV idx m) = σBase (arGVar B t nV idx m) := by
    intro idx hidx m hm
    have hvar : arGVar B t nV idx m = shared + idx * blk + 2 ^ N0 + m := rfl
    have hsub : arGVar B t nV idx m - shared = idx * blk + (2 ^ N0 + m) := by omega
    have hmblk : 2 ^ N0 + m < blk := by omega
    have hdiv : (arGVar B t nV idx m - shared) / blk = idx := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hmblk, Nat.add_zero]
    have hmod : (arGVar B t nV idx m - shared) % blk = 2 ^ N0 + m := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hmblk]
    simp [σ, show ¬ arGVar B t nV idx m < shared by omega, hdiv, hmod, hidx,
      show ¬ 2 ^ N0 + 2 ^ G0 ≤ 2 ^ N0 + m by omega]
  have hσ_inc : ∀ (idx : ℕ) (hidx : idx < P.edges.length) (cIdx : ℕ)
      (hc : cIdx < (edgeChecks B t nV idx (P.edges[idx]'hidx)).length),
      σ (arIncVar B t nV idx cIdx) =
      bitsToFin16 fun k =>
        bit0OfFin16 (σBase (((edgeChecks B t nV idx (P.edges[idx]'hidx))[cIdx]'hc).addr k)) := by
    intro idx hidx cIdx hc
    have hcLt8 : cIdx < 8 * 2 ^ arMaxCoins B t := by rwa [edgeChecks_length] at hc
    have hvar : arIncVar B t nV idx cIdx = shared + idx * blk + 2 ^ N0 + 2 ^ G0 + cIdx := rfl
    have hsub : arIncVar B t nV idx cIdx - shared = idx * blk + (2 ^ N0 + 2 ^ G0 + cIdx) := by
      omega
    have hcblk : 2 ^ N0 + 2 ^ G0 + cIdx < blk := by omega
    have hdiv : (arIncVar B t nV idx cIdx - shared) / blk = idx := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_div hblk_pos, Nat.div_eq_of_lt hcblk, Nat.add_zero]
    have hmod : (arIncVar B t nV idx cIdx - shared) % blk = 2 ^ N0 + 2 ^ G0 + cIdx := by
      rw [hsub, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcblk]
    have hnot : ¬ arIncVar B t nV idx cIdx < shared := by omega
    have hge2 : 2 ^ N0 + 2 ^ G0 ≤ 2 ^ N0 + 2 ^ G0 + cIdx := by omega
    simp only [σ, hnot, ↓reduceIte, hdiv, hmod, hidx, ↓reduceDIte, hge2, Nat.add_sub_cancel_left,
      hc]
  refine ⟨σ, ?_⟩
  unfold RawCSP16.unsatCount
  rw [filter_eq_nil_iff_forall]
  intro ed hed
  simp only [Bool.not_eq_false']
  unfold alphabetReduce at hed
  dsimp only at hed
  rw [List.mem_flatMap] at hed
  rcases hed with ⟨⟨e, idx⟩, hp, hed⟩
  have ⟨heMem, _, _⟩ := mem_zipIdx_bounds hp
  obtain ⟨hidx, heEq⟩ := mem_zipIdx_getElem hp
  subst heEq
  have ⟨hu, hv⟩ := hwf (P.edges[idx]'hidx) heMem
  unfold compileEdge at hed
  rw [List.mem_flatMap] at hed
  rcases hed with ⟨⟨chk, cIdx⟩, hchk, hed⟩
  have ⟨hchkMem, _, _⟩ := mem_zipIdx_bounds hchk
  obtain ⟨hcIdx, hchkEq⟩ := mem_zipIdx_getElem hchk
  have hchkSatAndBase : chk.sat σ = true ∧ ∀ k : Fin 4, σ (chk.addr k) = σBase (chk.addr k) := by
    unfold edgeChecks at hchkMem
    simp only [List.mem_append] at hchkMem
    rcases hchkMem with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
    · have h := mem_repeatChecks h0
      unfold edgeChecks0 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨r, hr, s, hs, rfl⟩
      have hrs := Nat.xor_lt_two_pow hr hs
      refine ⟨?_, fun k => by fin_cases k <;> exact hσ_base_pi _ _ hu (by assumption)⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_pi (P.edges[idx]'hidx).u r hu hr,
        hσ_pi (P.edges[idx]'hidx).u s hu hs, hσ_pi (P.edges[idx]'hidx).u (r ^^^ s) hu hrs,
        natToBits_xor, linFun_apply, linFun_apply, linFun_apply, dotProduct_add]
    · have h := mem_repeatChecks h1
      unfold edgeChecks1 edgeChecks0 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨r, hr, s, hs, rfl⟩
      have hrs := Nat.xor_lt_two_pow hr hs
      refine ⟨?_, fun k => by fin_cases k <;> exact hσ_base_pi _ _ hv (by assumption)⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_pi (P.edges[idx]'hidx).v r hv hr,
        hσ_pi (P.edges[idx]'hidx).v s hv hs, hσ_pi (P.edges[idx]'hidx).v (r ^^^ s) hv hrs,
        natToBits_xor, linFun_apply, linFun_apply, linFun_apply, dotProduct_add]
    · have h := mem_repeatChecks h2
      unfold edgeChecks2 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨x, hx, y, hy, rfl⟩
      have hxy := Nat.xor_lt_two_pow hx hy
      refine ⟨?_, fun k => by fin_cases k <;> exact hσ_base_f idx hidx _ (by assumption)⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_f idx hidx x hx, hσ_f idx hidx y hy, hσ_f idx hidx (x ^^^ y) hxy,
        natToBits_xor, linFun_apply, linFun_apply, linFun_apply, dotProduct_add]
    · have h := mem_repeatChecks h3
      unfold edgeChecks3 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨m1, hm1, m2, hm2, rfl⟩
      have hm12 := Nat.xor_lt_two_pow hm1 hm2
      refine ⟨?_, fun k => by fin_cases k <;> exact hσ_base_g idx hidx _ (by assumption)⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_g idx hidx m1 hm1, hσ_g idx hidx m2 hm2,
        hσ_g idx hidx (m1 ^^^ m2) hm12, natToBits_xor, linFun_apply, linFun_apply,
        linFun_apply, dotProduct_add]
    · have h := mem_repeatChecks h4
      unfold edgeChecks4 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨r, hr, s, hs, m, hm, rfl⟩
      have hout := natOuterProd_lt N0 r s hs
      have hmx := Nat.xor_lt_two_pow hm hout
      refine ⟨?_, fun k => by
        fin_cases k
        · exact hσ_base_f idx hidx r hr
        · exact hσ_base_f idx hidx s hs
        · exact hσ_base_g idx hidx _ hmx
        · exact hσ_base_g idx hidx m hm⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_and, boolToZMod2_xor, hσ_f idx hidx r hr, hσ_f idx hidx s hs,
        hσ_g idx hidx _ hmx, hσ_g idx hidx m hm, natToBits_xor]
      simp only [linFun_apply]
      rw [dotProduct_add]
      set z := witnessZ B t (P.edges[idx]'hidx) A
      have hcancel : outerVec z z ⬝ᵥ natToBits G0 m +
          outerVec z z ⬝ᵥ natToBits G0 (natOuterProd N0 r s) +
          outerVec z z ⬝ᵥ natToBits G0 m =
          outerVec z z ⬝ᵥ natToBits G0 (natOuterProd N0 r s) := by
        rw [add_comm (outerVec z z ⬝ᵥ natToBits G0 m), add_assoc, zmod2_add_self, add_zero]
      rw [hcancel]
      change linFun z (natToBits N0 r) * linFun z (natToBits N0 s) =
        linFun (outerVec z z) (natToBits (N0 * N0) (natOuterProd N0 r s))
      rw [natToBits_natOuterProd hs, linFun_outerVec]
    · have h := mem_repeatChecks h5
      unfold edgeChecks5 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨s, _, m, hm, rfl⟩
      have hq := natCombQ_lt B t (P.edges[idx]'hidx) s
      have hmq := Nat.xor_lt_two_pow hm hq
      refine ⟨?_, fun k => by
        fin_cases k
        · exact hσ_base_g idx hidx _ hmq
        · exact hσ_base_g idx hidx m hm
        · exact hσ_base_g idx hidx m hm
        · exact hσ_base_g idx hidx m hm⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_g idx hidx _ hmq, hσ_g idx hidx m hm, natToBits_xor]
      simp only [linFun_apply]
      rw [dotProduct_add]
      set z := witnessZ B t (P.edges[idx]'hidx) A
      have hcancel : outerVec z z ⬝ᵥ natToBits G0 m +
          outerVec z z ⬝ᵥ natToBits G0 (natCombQ B t (P.edges[idx]'hidx) s) +
          outerVec z z ⬝ᵥ natToBits G0 m =
          outerVec z z ⬝ᵥ natToBits G0 (natCombQ B t (P.edges[idx]'hidx) s) := by
        rw [add_comm (outerVec z z ⬝ᵥ natToBits G0 m), add_assoc, zmod2_add_self, add_zero]
      rw [hcancel, natToBits_natCombQ, boolToZMod2_boolCombB, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro eqIdx _
      rw [dotProduct_smul, smul_eq_mul]
      have hsat_e : (P.edges[idx]'hidx).sat A = true := hAllSat _ heMem
      have hqsat := witnessZ_quad_sat hsat_e eqIdx
      change natToBits (arNumEqs t) s eqIdx *
          linFun (outerVec z z) (quadVec B t (P.edges[idx]'hidx) eqIdx) = _
      rw [hqsat]
    · have h := mem_repeatChecks h6
      unfold edgeChecks6 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨r, hr, w, hw, rfl⟩
      have hrN : r < 2 ^ N0 :=
        lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
      have hwr := Nat.xor_lt_two_pow hw hrN
      refine ⟨?_, fun k => by
        fin_cases k
        · exact hσ_base_pi (P.edges[idx]'hidx).u r hu hr
        · exact hσ_base_f idx hidx _ hwr
        · exact hσ_base_f idx hidx w hw
        · exact hσ_base_f idx hidx w hw⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_pi (P.edges[idx]'hidx).u r hu hr, hσ_f idx hidx _ hwr,
        hσ_f idx hidx w hw, natToBits_xor]
      simp only [linFun_apply]
      rw [dotProduct_add]
      set z := witnessZ B t (P.edges[idx]'hidx) A
      have hcancel : z ⬝ᵥ natToBits N0 w + z ⬝ᵥ natToBits N0 r + z ⬝ᵥ natToBits N0 w =
          z ⬝ᵥ natToBits N0 r := by
        rw [add_comm (z ⬝ᵥ natToBits N0 w), add_assoc, zmod2_add_self, add_zero]
      rw [hcancel]
      change linFun (encodeView (A (P.edges[idx]'hidx).u)) (natToBits L r) =
        linFun z (natToBits N0 r)
      rw [natToBits_embedU B t hr, linFun_embedU, projU_witnessZ]
    · have h := mem_repeatChecks h7
      unfold edgeChecks7 at h
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
      rcases h with ⟨r, hr, w, hw, rfl⟩
      have hrN : r <<< L < 2 ^ N0 := by
        rw [Nat.shiftLeft_eq]
        calc r * 2 ^ L < 2 ^ L * 2 ^ L := Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos _)
          _ = 2 ^ (2 * L) := by rw [← Nat.pow_add, Nat.two_mul]
          _ ≤ 2 ^ N0 := Nat.pow_le_pow_right (by decide) (by omega)
      have hwr := Nat.xor_lt_two_pow hw hrN
      refine ⟨?_, fun k => by
        fin_cases k
        · exact hσ_base_pi (P.edges[idx]'hidx).v r hv hr
        · exact hσ_base_f idx hidx _ hwr
        · exact hσ_base_f idx hidx w hw
        · exact hσ_base_f idx hidx w hw⟩
      unfold Check4.sat Check4.addr
      simp only [beq_iff_eq]
      apply boolToZMod2_inj
      rw [boolToZMod2_xor, hσ_pi (P.edges[idx]'hidx).v r hv hr, hσ_f idx hidx _ hwr,
        hσ_f idx hidx w hw, natToBits_xor]
      simp only [linFun_apply]
      rw [dotProduct_add]
      set z := witnessZ B t (P.edges[idx]'hidx) A
      have hcancel : z ⬝ᵥ natToBits N0 w + z ⬝ᵥ natToBits N0 (r <<< L) + z ⬝ᵥ natToBits N0 w =
          z ⬝ᵥ natToBits N0 (r <<< L) := by
        rw [add_comm (z ⬝ᵥ natToBits N0 w), add_assoc, zmod2_add_self, add_zero]
      rw [hcancel]
      change linFun (encodeView (A (P.edges[idx]'hidx).v)) (natToBits L r) =
        linFun z (natToBits N0 (r <<< L))
      rw [natToBits_embedV B t hr, linFun_embedV, projV_witnessZ]
  have hcVal : σ (arIncVar B t nV idx cIdx) =
      bitsToFin16 fun k => bit0OfFin16 (σ (chk.addr k)) := by
    rw [hσ_inc idx hidx cIdx hcIdx]
    exact congrArg bitsToFin16 (funext fun k => by rw [hchkEq, hchkSatAndBase.2 k])
  exact compileCheck4_sat hchkSatAndBase.1 hcVal ed hed

/-! ### Counting bridge for soundness -/

private theorem filter_range_length (n : ℕ) (p : ℕ → Bool) :
    ((List.range n).filter p).length =
    (Finset.univ.filter fun i : Fin n => p i.val = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.card_filter,
      Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [List.filter_cons, List.filter_nil, Fin.val_castSucc, Fin.val_last]
    by_cases hp : p n = true
    · simp [hp]
    · simp [hp]

private theorem filter_range_two_pow_eq (k : ℕ) (p : ℕ → Bool) :
    ((List.range (2 ^ k)).filter p).length =
    (Finset.univ.filter fun v : Fin k → ZMod 2 => p (bitsToNat k v) = true).card := by
  rw [filter_range_length]
  refine Finset.card_equiv (bitsEquiv k) fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change p i.val = true ↔ p (bitsToNat k (natToBits k i.val)) = true
  rw [bitsToNat_natToBits i.isLt]

private theorem filter_flatMap_length {α β : Type*} (l : List α) (f : α → List β)
    (p : β → Bool) :
    ((l.flatMap f).filter p).length = (l.map fun a => ((f a).filter p).length).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      List.sum_cons, ih]

private theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private theorem sum_fin_two_pow (k : ℕ) (f : ℕ → ℕ) :
    ∑ i : Fin (2 ^ k), f i.val = ∑ v : Fin k → ZMod 2, f (bitsToNat k v) := by
  refine Fintype.sum_equiv (bitsEquiv k) _ _ fun i => ?_
  change f i.val = f (bitsToNat k (natToBits k i.val))
  rw [bitsToNat_natToBits i.isLt]

private theorem filter_prod2_two_pow (k1 k2 : ℕ) (mk : ℕ → ℕ → Check4) (p : Check4 → Bool) :
    (((List.range (2 ^ k1)).flatMap fun x =>
      (List.range (2 ^ k2)).map fun y => mk x y).filter p).length =
    (Finset.univ.filter fun xy : (Fin k1 → ZMod 2) × (Fin k2 → ZMod 2) =>
      p (mk (bitsToNat k1 xy.1) (bitsToNat k2 xy.2)) = true).card := by
  rw [filter_flatMap_length, sum_map_range,
    sum_fin_two_pow k1 (fun x => (((List.range (2 ^ k2)).map fun y => mk x y).filter p).length),
    Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [List.filter_map, List.length_map, filter_range_two_pow_eq, Finset.card_filter]
  rfl

private theorem filter_prod3_two_pow (k1 k2 k3 : ℕ) (mk : ℕ → ℕ → ℕ → Check4) (p : Check4 → Bool) :
    (((List.range (2 ^ k1)).flatMap fun x =>
      (List.range (2 ^ k2)).flatMap fun y =>
        (List.range (2 ^ k3)).map fun z => mk x y z).filter p).length =
    (Finset.univ.filter fun xyz :
      ((Fin k1 → ZMod 2) × (Fin k2 → ZMod 2)) × (Fin k3 → ZMod 2) =>
      p (mk (bitsToNat k1 xyz.1.1) (bitsToNat k2 xyz.1.2) (bitsToNat k3 xyz.2)) = true).card := by
  rw [filter_flatMap_length, sum_map_range,
    sum_fin_two_pow k1 (fun x =>
      (((List.range (2 ^ k2)).flatMap fun y =>
        (List.range (2 ^ k3)).map fun z => mk x y z).filter p).length),
    Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [filter_flatMap_length, sum_map_range,
    sum_fin_two_pow k2 (fun y =>
      (((List.range (2 ^ k3)).map fun z => mk (bitsToNat k1 u) y z).filter p).length)]
  apply Finset.sum_congr rfl
  intro v _
  rw [List.filter_map, List.length_map, filter_range_two_pow_eq, Finset.card_filter]
  rfl

/-! ### Local test soundness -/

private theorem card_vec_eq (m : ℕ) : Fintype.card (Fin m → ZMod 2) = 2 ^ m :=
  Cslib.CodingTheory.Hadamard.card_positions m

private theorem card_linFun_ne {m : ℕ} {a b : Fin m → ZMod 2} (hab : a ≠ b) :
    (Finset.univ.filter fun x : Fin m → ZMod 2 => linFun a x ≠ linFun b x).card =
    2 ^ (m - 1) := by
  have h := Cslib.CodingTheory.Hadamard.hammingDist_encode hab
  rw [hammingDist] at h
  exact h

private theorem card_linFun_nonzero {m : ℕ} {a : Fin m → ZMod 2} (ha : a ≠ 0) :
    (Finset.univ.filter fun x : Fin m → ZMod 2 => linFun a x ≠ 0).card = 2 ^ (m - 1) := by
  have h := Cslib.CodingTheory.Hadamard.hammingNorm_encode ha
  rw [hammingNorm] at h
  exact h

private theorem two_mul_pow_sub_one {m : ℕ} (hm : 1 ≤ m) : 2 * 2 ^ (m - 1) = 2 ^ m := by
  rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm]

private theorem card_disagree_le_of_disagreeProb {m : ℕ} {f g : (Fin m → ZMod 2) → ZMod 2}
    (h : disagreeProb f g ≤ 1 / 32) :
    32 * (Finset.univ.filter fun x => f x ≠ g x).card ≤ 2 ^ m := by
  unfold disagreeProb at h
  rw [card_vec_eq] at h
  have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hmul : ((Finset.univ.filter fun x => f x ≠ g x).card : ℝ) ≤
      (1 / 32 : ℝ) * ((2 ^ m : ℕ) : ℝ) :=
    (div_le_iff₀ hpos).mp h
  have hreal : (32 : ℝ) * ((Finset.univ.filter fun x => f x ≠ g x).card : ℝ) ≤
      ((2 ^ m : ℕ) : ℝ) := by
    linarith
  exact_mod_cast hreal

private theorem blr_of_small_fail {m : ℕ} (f : (Fin m → ZMod 2) → ZMod 2)
    (hfail : 32 * (Finset.univ.filter fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
      f (p.1 + p.2) ≠ f p.1 + f p.2).card < 2 ^ (2 * m)) :
    ∃ a, disagreeProb f (linFun a) ≤ 1 / 32 := by
  have hcardProd : Fintype.card ((Fin m → ZMod 2) × (Fin m → ZMod 2)) = 2 ^ (2 * m) := by
    rw [Fintype.card_prod, card_vec_eq, ← Nat.pow_add, Nat.two_mul]
  have hsum : (blrAccepts f).card +
      (Finset.univ.filter fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
        f (p.1 + p.2) ≠ f p.1 + f p.2).card = 2 ^ (2 * m) := by
    unfold blrAccepts
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, hcardProd]
  have hacc : 1 - (1 / 32 : ℝ) ≤ acceptProb f := by
    unfold acceptProb
    rw [hcardProd]
    have hpos : (0 : ℝ) < ((2 ^ (2 * m) : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    have hsumR : ((blrAccepts f).card : ℝ) +
        ((Finset.univ.filter fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
          f (p.1 + p.2) ≠ f p.1 + f p.2).card : ℝ) = ((2 ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    have hfailR : (32 : ℝ) * ((Finset.univ.filter fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) =>
        f (p.1 + p.2) ≠ f p.1 + f p.2).card : ℝ) < ((2 ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast hfail
    linarith
  exact blr_soundness f (1 / 32) (by norm_num) hacc

private theorem card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun xy : α × β => P xy.1).card =
    (Finset.univ.filter P).card * Fintype.card β := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : α, (∑ _y : β, if P x then (1 : ℕ) else 0) =
      (if P x then 1 else 0) * Fintype.card β := fun x => by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
  simp_rw [hinner]
  rw [← Finset.sum_mul, ← Finset.card_filter]

private theorem card_filter_prod_snd {α β : Type*} [Fintype α] [Fintype β]
    (P : β → Prop) [DecidablePred P] :
    (Finset.univ.filter fun xy : α × β => P xy.2).card =
    Fintype.card α * (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem card_filter_prod_translate {α : Type*} [Fintype α] {n : ℕ}
    (shift : α → (Fin n → ZMod 2)) (P : (Fin n → ZMod 2) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun xy : α × (Fin n → ZMod 2) => P (xy.2 + shift xy.1)).card =
    Fintype.card α * (Finset.univ.filter P).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hinner : ∀ x : α,
      (∑ y : Fin n → ZMod 2, if P (y + shift x) then 1 else 0) =
      (Finset.univ.filter P).card := by
    intro x
    rw [Finset.card_filter]
    exact Fintype.sum_equiv (Equiv.addRight (shift x)) _ _ (fun _ => rfl)
  simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem proj_test_sound {L N0 : ℕ} (hL : 1 ≤ L)
    (π : (Fin L → ZMod 2) → ZMod 2) (f : (Fin N0 → ZMod 2) → ZMod 2)
    (a : Fin L → ZMod 2) (z : Fin N0 → ZMod 2)
    (ι : (Fin L → ZMod 2) → (Fin N0 → ZMod 2))
    (proj : (Fin N0 → ZMod 2) → (Fin L → ZMod 2))
    (hι : ∀ r, linFun z (ι r) = linFun (proj z) r)
    (hπ : disagreeProb π (linFun a) ≤ 1 / 32)
    (hf : disagreeProb f (linFun z) ≤ 1 / 32)
    (hfail : 32 * (Finset.univ.filter fun rw : (Fin L → ZMod 2) × (Fin N0 → ZMod 2) =>
      π rw.1 ≠ f (rw.2 + ι rw.1) + f rw.2).card < 2 ^ (L + N0)) :
    proj z = a := by
  by_contra hne
  have hπc := card_disagree_le_of_disagreeProb hπ
  have hfc := card_disagree_le_of_disagreeProb hf
  set D := Finset.univ.filter fun rw : (Fin L → ZMod 2) × (Fin N0 → ZMod 2) =>
    linFun a rw.1 ≠ linFun (proj z) rw.1
  set F := Finset.univ.filter fun rw : (Fin L → ZMod 2) × (Fin N0 → ZMod 2) =>
    π rw.1 ≠ f (rw.2 + ι rw.1) + f rw.2
  set B1 := Finset.univ.filter fun rw : (Fin L → ZMod 2) × (Fin N0 → ZMod 2) =>
    π rw.1 ≠ linFun a rw.1
  set B2 := Finset.univ.filter fun rw : (Fin L → ZMod 2) × (Fin N0 → ZMod 2) =>
    f (rw.2 + ι rw.1) ≠ linFun z (rw.2 + ι rw.1)
  set B3 := Finset.univ.filter fun rw : (Fin L → ZMod 2) × (Fin N0 → ZMod 2) =>
    f rw.2 ≠ linFun z rw.2
  have hsub : D ⊆ F ∪ (B1 ∪ (B2 ∪ B3)) := by
    intro rw hrw
    simp only [D, F, B1, B2, B3, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hrw ⊢
    by_cases h1 : π rw.1 ≠ linFun a rw.1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : f (rw.2 + ι rw.1) ≠ linFun z (rw.2 + ι rw.1)
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : f rw.2 ≠ linFun z rw.2
    · exact Or.inr (Or.inr (Or.inr h3))
    push Not at h1 h2 h3
    left
    rw [h1, h2, h3]
    simp only [linFun_apply]
    rw [dotProduct_add]
    have hcancel : z ⬝ᵥ rw.2 + z ⬝ᵥ ι rw.1 + z ⬝ᵥ rw.2 = linFun (proj z) rw.1 := by
      rw [add_comm (z ⬝ᵥ rw.2), add_assoc, zmod2_add_self, add_zero]
      exact hι rw.1
    rw [hcancel]
    exact hrw
  have hD : 2 * D.card = 2 ^ (L + N0) := by
    have hDc : D.card = (Finset.univ.filter fun r : Fin L → ZMod 2 =>
        linFun a r ≠ linFun (proj z) r).card * Fintype.card (Fin N0 → ZMod 2) :=
      card_filter_prod_fst (P := fun r : Fin L → ZMod 2 => linFun a r ≠ linFun (proj z) r)
    rw [hDc, card_linFun_ne (Ne.symm hne), card_vec_eq, ← Nat.mul_assoc,
      two_mul_pow_sub_one hL, Nat.pow_add]
  have hB1 : 32 * B1.card ≤ 2 ^ (L + N0) := by
    have h1c : B1.card = (Finset.univ.filter fun r : Fin L → ZMod 2 => π r ≠ linFun a r).card *
        Fintype.card (Fin N0 → ZMod 2) :=
      card_filter_prod_fst (P := fun r : Fin L → ZMod 2 => π r ≠ linFun a r)
    rw [h1c, card_vec_eq, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hπc
  have hB2 : 32 * B2.card ≤ 2 ^ (L + N0) := by
    have h2c : B2.card = Fintype.card (Fin L → ZMod 2) *
        (Finset.univ.filter fun x : Fin N0 → ZMod 2 => f x ≠ linFun z x).card :=
      card_filter_prod_translate ι (fun x : Fin N0 → ZMod 2 => f x ≠ linFun z x)
    rw [h2c, card_vec_eq, Nat.pow_add, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hfc
  have hB3 : 32 * B3.card ≤ 2 ^ (L + N0) := by
    have h3c : B3.card = Fintype.card (Fin L → ZMod 2) *
        (Finset.univ.filter fun x : Fin N0 → ZMod 2 => f x ≠ linFun z x).card :=
      card_filter_prod_snd (P := fun x : Fin N0 → ZMod 2 => f x ≠ linFun z x)
    rw [h3c, card_vec_eq, Nat.pow_add, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hfc
  have hcard : D.card ≤ F.card + B1.card + B2.card + B3.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le F (B1 ∪ (B2 ∪ B3))
    have h3 := Finset.card_union_le B1 (B2 ∪ B3)
    have h4 := Finset.card_union_le B2 B3
    omega
  omega

private theorem card_tensor_nonzero {N0 : ℕ} (hN : 1 ≤ N0)
    {D : Fin (N0 * N0) → ZMod 2} (hD : D ≠ 0) :
    2 ^ (2 * N0) ≤ 4 * (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
      linFun D (outerVec rs.1 rs.2) ≠ 0).card := by
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hD
  rw [Pi.zero_apply] at hk0
  set p0 : Fin N0 := ((pairEquiv N0).symm k0).1
  set q0 : Fin N0 := ((pairEquiv N0).symm k0).2
  set row0 : Fin N0 → ZMod 2 := fun q => D (pairEquiv N0 (p0, q))
  have hrow0 : row0 ≠ 0 := by
    intro hzero
    have hq := congrFun hzero q0
    simp only [row0, p0, q0, Prod.mk.eta, Equiv.apply_symm_apply, Pi.zero_apply] at hq
    exact hk0 hq
  set colVec : (Fin N0 → ZMod 2) → (Fin N0 → ZMod 2) :=
    fun s p => ∑ q : Fin N0, D (pairEquiv N0 (p, q)) * s q
  have hlin : ∀ r s : Fin N0 → ZMod 2, linFun D (outerVec r s) = linFun (colVec s) r := by
    intro r s
    simp only [linFun_apply, dotProduct]
    rw [← Equiv.sum_comp (pairEquiv N0)]
    simp only [outerVec_pairEquiv, Fintype.sum_prod_type, colVec]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q _
    ring
  set Sgood := Finset.univ.filter fun s : Fin N0 → ZMod 2 => linFun row0 s ≠ 0
  have hSgood : Sgood.card = 2 ^ (N0 - 1) := card_linFun_nonzero hrow0
  have hsum : (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
      linFun D (outerVec rs.1 rs.2) ≠ 0).card =
      ∑ s : Fin N0 → ZMod 2,
        (Finset.univ.filter fun r : Fin N0 → ZMod 2 => linFun (colVec s) r ≠ 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro r _
    rw [hlin]
  have hge : ∑ s ∈ Sgood, (2 ^ (N0 - 1) : ℕ) ≤
      ∑ s : Fin N0 → ZMod 2,
        (Finset.univ.filter fun r : Fin N0 → ZMod 2 => linFun (colVec s) r ≠ 0).card := by
    calc ∑ s ∈ Sgood, (2 ^ (N0 - 1) : ℕ)
        = ∑ s ∈ Sgood,
            (Finset.univ.filter fun r : Fin N0 → ZMod 2 => linFun (colVec s) r ≠ 0).card := by
          apply Finset.sum_congr rfl
          intro s hs
          simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hcol : colVec s ≠ 0 := by
            intro hz
            have hp := congrFun hz p0
            simp only [colVec, Pi.zero_apply] at hp
            exact hs hp
          exact (card_linFun_nonzero hcol).symm
      _ ≤ ∑ s : Fin N0 → ZMod 2,
            (Finset.univ.filter fun r : Fin N0 → ZMod 2 => linFun (colVec s) r ≠ 0).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.sum_const, smul_eq_mul, hSgood, ← hsum] at hge
  have hmul : 4 * (2 ^ (N0 - 1) * 2 ^ (N0 - 1)) = 2 ^ (2 * N0) := by
    calc 4 * (2 ^ (N0 - 1) * 2 ^ (N0 - 1))
        = (2 * 2 ^ (N0 - 1)) * (2 * 2 ^ (N0 - 1)) := by ring
      _ = 2 ^ N0 * 2 ^ N0 := by rw [two_mul_pow_sub_one hN]
      _ = 2 ^ (2 * N0) := by rw [← Nat.pow_add, Nat.two_mul]
  calc 2 ^ (2 * N0) = 4 * (2 ^ (N0 - 1) * 2 ^ (N0 - 1)) := hmul.symm
    _ ≤ 4 * _ := Nat.mul_le_mul_left 4 hge

private theorem tensor_test_sound {N0 : ℕ} (hN : 1 ≤ N0)
    (f : (Fin N0 → ZMod 2) → ZMod 2) (g : (Fin (N0 * N0) → ZMod 2) → ZMod 2)
    (z : Fin N0 → ZMod 2) (H : Fin (N0 * N0) → ZMod 2)
    (hf : disagreeProb f (linFun z) ≤ 1 / 32)
    (hg : disagreeProb g (linFun H) ≤ 1 / 32)
    (hfail : 32 * (Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      f rsm.1.1 * f rsm.1.2 ≠ g (rsm.2 + outerVec rsm.1.1 rsm.1.2) + g rsm.2).card <
      2 ^ (2 * N0 + N0 * N0)) :
    H = outerVec z z := by
  by_contra hne
  have hDne : H + outerVec z z ≠ 0 := by
    intro h0
    apply hne
    funext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.zero_apply] at hk
    exact (zmod2_add_eq_zero_iff _ _).mp hk
  have hfc := card_disagree_le_of_disagreeProb hf
  have hgc := card_disagree_le_of_disagreeProb hg
  set D := Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      linFun (H + outerVec z z) (outerVec rsm.1.1 rsm.1.2) ≠ 0
  set F := Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      f rsm.1.1 * f rsm.1.2 ≠ g (rsm.2 + outerVec rsm.1.1 rsm.1.2) + g rsm.2
  set B1 := Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      f rsm.1.1 ≠ linFun z rsm.1.1
  set B2 := Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      f rsm.1.2 ≠ linFun z rsm.1.2
  set B3 := Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      g (rsm.2 + outerVec rsm.1.1 rsm.1.2) ≠ linFun H (rsm.2 + outerVec rsm.1.1 rsm.1.2)
  set B4 := Finset.univ.filter fun rsm :
      ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) × (Fin (N0 * N0) → ZMod 2) =>
      g rsm.2 ≠ linFun H rsm.2
  have hsub : D ⊆ F ∪ (B1 ∪ (B2 ∪ (B3 ∪ B4))) := by
    intro rsm hrsm
    simp only [D, F, B1, B2, B3, B4, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hrsm ⊢
    by_cases h1 : f rsm.1.1 ≠ linFun z rsm.1.1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : f rsm.1.2 ≠ linFun z rsm.1.2
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : g (rsm.2 + outerVec rsm.1.1 rsm.1.2) ≠
        linFun H (rsm.2 + outerVec rsm.1.1 rsm.1.2)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    by_cases h4 : g rsm.2 ≠ linFun H rsm.2
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    push Not at h1 h2 h3 h4
    left
    rw [h1, h2, h3, h4]
    simp only [linFun_apply]
    rw [dotProduct_add]
    have hcancel : H ⬝ᵥ rsm.2 + H ⬝ᵥ outerVec rsm.1.1 rsm.1.2 + H ⬝ᵥ rsm.2 =
        linFun H (outerVec rsm.1.1 rsm.1.2) := by
      rw [add_comm (H ⬝ᵥ rsm.2), add_assoc, zmod2_add_self, add_zero]
      rfl
    rw [hcancel]
    intro heq
    apply hrsm
    rw [linFun_apply, add_dotProduct, ← linFun_apply, ← linFun_apply, linFun_outerVec]
    simp only [linFun_apply] at heq ⊢
    rw [heq, zmod2_add_self]
  have hD : 2 ^ (2 * N0 + N0 * N0) ≤ 4 * D.card := by
    have hDc : D.card = (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        linFun (H + outerVec z z) (outerVec rs.1 rs.2) ≠ 0).card *
        Fintype.card (Fin (N0 * N0) → ZMod 2) :=
      card_filter_prod_fst (P := fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        linFun (H + outerVec z z) (outerVec rs.1 rs.2) ≠ 0)
    rw [hDc, card_vec_eq, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (card_tensor_nonzero hN hDne)
  have hB1 : 32 * B1.card ≤ 2 ^ (2 * N0 + N0 * N0) := by
    have h1a : B1.card = (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        f rs.1 ≠ linFun z rs.1).card * Fintype.card (Fin (N0 * N0) → ZMod 2) :=
      card_filter_prod_fst (P := fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        f rs.1 ≠ linFun z rs.1)
    have h1b : (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        f rs.1 ≠ linFun z rs.1).card =
        (Finset.univ.filter fun r : Fin N0 → ZMod 2 => f r ≠ linFun z r).card *
          Fintype.card (Fin N0 → ZMod 2) :=
      card_filter_prod_fst (P := fun r : Fin N0 → ZMod 2 => f r ≠ linFun z r)
    rw [h1a, h1b, card_vec_eq, card_vec_eq, Nat.pow_add, Nat.two_mul, Nat.pow_add]
    calc 32 * ((Finset.univ.filter fun r => f r ≠ linFun z r).card * 2 ^ N0 * 2 ^ (N0 * N0))
        = (32 * (Finset.univ.filter fun r => f r ≠ linFun z r).card) *
            (2 ^ N0 * 2 ^ (N0 * N0)) := by ring
      _ ≤ 2 ^ N0 * (2 ^ N0 * 2 ^ (N0 * N0)) := Nat.mul_le_mul_right _ hfc
      _ = 2 ^ N0 * 2 ^ N0 * 2 ^ (N0 * N0) := by ring
  have hB2 : 32 * B2.card ≤ 2 ^ (2 * N0 + N0 * N0) := by
    have h2a : B2.card = (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        f rs.2 ≠ linFun z rs.2).card * Fintype.card (Fin (N0 * N0) → ZMod 2) :=
      card_filter_prod_fst (P := fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        f rs.2 ≠ linFun z rs.2)
    have h2b : (Finset.univ.filter fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) =>
        f rs.2 ≠ linFun z rs.2).card =
        Fintype.card (Fin N0 → ZMod 2) *
          (Finset.univ.filter fun s : Fin N0 → ZMod 2 => f s ≠ linFun z s).card :=
      card_filter_prod_snd (P := fun s : Fin N0 → ZMod 2 => f s ≠ linFun z s)
    rw [h2a, h2b, card_vec_eq, card_vec_eq, Nat.pow_add, Nat.two_mul, Nat.pow_add]
    calc 32 * (2 ^ N0 * (Finset.univ.filter fun s => f s ≠ linFun z s).card * 2 ^ (N0 * N0))
        = (32 * (Finset.univ.filter fun s => f s ≠ linFun z s).card) *
            (2 ^ N0 * 2 ^ (N0 * N0)) := by ring
      _ ≤ 2 ^ N0 * (2 ^ N0 * 2 ^ (N0 * N0)) := Nat.mul_le_mul_right _ hfc
      _ = 2 ^ N0 * 2 ^ N0 * 2 ^ (N0 * N0) := by ring
  have hB3 : 32 * B3.card ≤ 2 ^ (2 * N0 + N0 * N0) := by
    have h3c : B3.card = Fintype.card ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) *
        (Finset.univ.filter fun m : Fin (N0 * N0) → ZMod 2 => g m ≠ linFun H m).card :=
      card_filter_prod_translate
        (fun rs : (Fin N0 → ZMod 2) × (Fin N0 → ZMod 2) => outerVec rs.1 rs.2)
        (fun m : Fin (N0 * N0) → ZMod 2 => g m ≠ linFun H m)
    rw [h3c, Fintype.card_prod, card_vec_eq, Nat.pow_add, Nat.two_mul, Nat.pow_add,
      Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hgc
  have hB4 : 32 * B4.card ≤ 2 ^ (2 * N0 + N0 * N0) := by
    have h4c : B4.card = Fintype.card ((Fin N0 → ZMod 2) × (Fin N0 → ZMod 2)) *
        (Finset.univ.filter fun m : Fin (N0 * N0) → ZMod 2 => g m ≠ linFun H m).card :=
      card_filter_prod_snd (P := fun m : Fin (N0 * N0) → ZMod 2 => g m ≠ linFun H m)
    rw [h4c, Fintype.card_prod, card_vec_eq, Nat.pow_add, Nat.two_mul, Nat.pow_add,
      Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hgc
  have hcard : D.card ≤ F.card + B1.card + B2.card + B3.card + B4.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le F (B1 ∪ (B2 ∪ (B3 ∪ B4)))
    have h3 := Finset.card_union_le B1 (B2 ∪ (B3 ∪ B4))
    have h4 := Finset.card_union_le B2 (B3 ∪ B4)
    have h5 := Finset.card_union_le B3 B4
    omega
  omega

private theorem quad_test_sound {M0 G0 : ℕ} (hM : 1 ≤ M0)
    (g : (Fin G0 → ZMod 2) → ZMod 2) (H : Fin G0 → ZMod 2)
    (Q : Fin M0 → (Fin G0 → ZMod 2)) (b : Fin M0 → ZMod 2)
    (hg : disagreeProb g (linFun H) ≤ 1 / 32)
    (hfail : 32 * (Finset.univ.filter fun sm : (Fin M0 → ZMod 2) × (Fin G0 → ZMod 2) =>
      g (sm.2 + ∑ m : Fin M0, sm.1 m • Q m) + g sm.2 ≠ ∑ m : Fin M0, sm.1 m * b m).card <
      2 ^ (M0 + G0)) :
    ∀ m : Fin M0, linFun H (Q m) = b m := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨m0, hm0⟩
  set err : Fin M0 → ZMod 2 := fun m => linFun H (Q m) + b m
  have herr : err ≠ 0 := by
    intro h0
    have h := congrFun h0 m0
    simp only [err, Pi.zero_apply] at h
    exact hm0 ((zmod2_add_eq_zero_iff _ _).mp h)
  have hgc := card_disagree_le_of_disagreeProb hg
  set D := Finset.univ.filter fun sm : (Fin M0 → ZMod 2) × (Fin G0 → ZMod 2) =>
    linFun err sm.1 ≠ 0
  set F := Finset.univ.filter fun sm : (Fin M0 → ZMod 2) × (Fin G0 → ZMod 2) =>
    g (sm.2 + ∑ m : Fin M0, sm.1 m • Q m) + g sm.2 ≠ ∑ m : Fin M0, sm.1 m * b m
  set B1 := Finset.univ.filter fun sm : (Fin M0 → ZMod 2) × (Fin G0 → ZMod 2) =>
    g (sm.2 + ∑ m : Fin M0, sm.1 m • Q m) ≠ linFun H (sm.2 + ∑ m : Fin M0, sm.1 m • Q m)
  set B2 := Finset.univ.filter fun sm : (Fin M0 → ZMod 2) × (Fin G0 → ZMod 2) =>
    g sm.2 ≠ linFun H sm.2
  have hsub : D ⊆ F ∪ (B1 ∪ B2) := by
    intro sm hsm
    simp only [D, F, B1, B2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hsm ⊢
    by_cases h1 : g (sm.2 + ∑ m : Fin M0, sm.1 m • Q m) ≠
        linFun H (sm.2 + ∑ m : Fin M0, sm.1 m • Q m)
    · exact Or.inr (Or.inl h1)
    by_cases h2 : g sm.2 ≠ linFun H sm.2
    · exact Or.inr (Or.inr h2)
    push Not at h1 h2
    left
    rw [h1, h2, linFun_apply, linFun_apply, dotProduct_add]
    have hcancel : H ⬝ᵥ sm.2 + H ⬝ᵥ (∑ m : Fin M0, sm.1 m • Q m) + H ⬝ᵥ sm.2 =
        ∑ m : Fin M0, sm.1 m * linFun H (Q m) := by
      rw [add_comm (H ⬝ᵥ sm.2), add_assoc, zmod2_add_self, add_zero, dotProduct_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [dotProduct_smul, smul_eq_mul, linFun_apply]
    rw [hcancel]
    intro heq
    apply hsm
    have hlinErr : linFun err sm.1 =
        (∑ m : Fin M0, sm.1 m * linFun H (Q m)) + ∑ m : Fin M0, sm.1 m * b m := by
      simp only [linFun_apply, dotProduct, err, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hlinErr, heq, zmod2_add_self]
  have hD : 2 * D.card = 2 ^ (M0 + G0) := by
    have hDc : D.card = (Finset.univ.filter fun s : Fin M0 → ZMod 2 => linFun err s ≠ 0).card *
        Fintype.card (Fin G0 → ZMod 2) :=
      card_filter_prod_fst (P := fun s : Fin M0 → ZMod 2 => linFun err s ≠ 0)
    rw [hDc, card_linFun_nonzero herr, card_vec_eq, ← Nat.mul_assoc,
      two_mul_pow_sub_one hM, Nat.pow_add]
  have hB1 : 32 * B1.card ≤ 2 ^ (M0 + G0) := by
    have h1c : B1.card = Fintype.card (Fin M0 → ZMod 2) *
        (Finset.univ.filter fun m : Fin G0 → ZMod 2 => g m ≠ linFun H m).card :=
      card_filter_prod_translate (fun s : Fin M0 → ZMod 2 => ∑ m : Fin M0, s m • Q m)
        (fun m : Fin G0 → ZMod 2 => g m ≠ linFun H m)
    rw [h1c, card_vec_eq, Nat.pow_add, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hgc
  have hB2 : 32 * B2.card ≤ 2 ^ (M0 + G0) := by
    have h2c : B2.card = Fintype.card (Fin M0 → ZMod 2) *
        (Finset.univ.filter fun m : Fin G0 → ZMod 2 => g m ≠ linFun H m).card :=
      card_filter_prod_snd (P := fun m : Fin G0 → ZMod 2 => g m ≠ linFun H m)
    rw [h2c, card_vec_eq, Nat.pow_add, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hgc
  have hcard : D.card ≤ F.card + B1.card + B2.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le F (B1 ∪ B2)
    have h3 := Finset.card_union_le B1 B2
    omega
  omega

/-! ### Incidence soundness and global soundness -/

private theorem compileCheck4_unsat_ge_one {cVar : ℕ} {chk : Check4} {σ : ℕ → Fin 16}
    (hfail : chk.sat σ = false) :
    1 ≤ ((compileCheck4 cVar chk).filter fun ed => !ed.sat σ).length := by
  by_contra hlt
  have h0 : ((compileCheck4 cVar chk).filter fun ed => !ed.sat σ).length = 0 := by omega
  have hall := (filter_eq_nil_iff_forall (compileCheck4 cVar chk) (fun ed => !ed.sat σ)).mp h0
  simp only [compileCheck4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hall
  rcases hall with ⟨ha0, ha1, ha2, ha3⟩
  have he : ∀ k : Fin 4,
      chk.accept (fin16ToBits (σ cVar)) = true ∧
      bitOfFin16 (σ cVar) k = bit0OfFin16 (σ (chk.addr k)) := by
    intro k
    fin_cases k
    · simpa [Edge16.sat, Check4.addr] using ha0
    · simpa [Edge16.sat, Check4.addr] using ha1
    · simpa [Edge16.sat, Check4.addr] using ha2
    · simpa [Edge16.sat, Check4.addr] using ha3
  have hbits : fin16ToBits (σ cVar) = fun k => bit0OfFin16 (σ (chk.addr k)) :=
    funext fun k => (he k).2
  have hsat : chk.sat σ = true := by
    unfold Check4.sat
    rw [← hbits]
    exact (he 0).1
  rw [hfail] at hsat
  exact Bool.false_ne_true hsat

private theorem zipIdx_flatMap_filter_ge_scaled {α β : Type*} (l : List α) (k : ℕ)
    (f : α × ℕ → List β) (p : α → Bool) (q : β → Bool) (c s : ℕ)
    (h : ∀ a idx, a ∈ l → p a = false → c ≤ s * ((f (a, idx)).filter q).length) :
    c * (l.filter fun a => !p a).length ≤ s * (((l.zipIdx k).flatMap f).filter q).length := by
  induction l generalizing k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.length_append,
      List.filter_cons, Nat.mul_add]
    have htl := ih (k + 1) (fun x idx hx hp => h x idx (List.mem_cons_of_mem a hx) hp)
    cases hpa : p a
    · simp only [Bool.not_false, ↓reduceIte, List.length_cons, Nat.mul_succ]
      have ha := h a k List.mem_cons_self hpa
      omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem compileEdge_unsat_ge_checks (B t nV idx : ℕ) (e : PoweredEdge B t)
    (σ : ℕ → Fin 16) :
    ((edgeChecks B t nV idx e).filter fun chk => !chk.sat σ).length ≤
    ((compileEdge B t nV idx e).filter fun ed => !ed.sat σ).length := by
  unfold compileEdge
  have h := zipIdx_flatMap_filter_ge_scaled (edgeChecks B t nV idx e) 0
    (fun p => compileCheck4 (arIncVar B t nV idx p.2) p.1)
    (fun chk => chk.sat σ) (fun ed => !ed.sat σ) 1 1
    (fun chk cIdx _ hfail => by
      simp only [Nat.one_mul]
      exact compileCheck4_unsat_ge_one hfail)
  simpa using h

private def piTable (B : ℕ) (σ : ℕ → Fin 16) (u : ℕ) :
    (Fin (arLabelBits B) → ZMod 2) → ZMod 2 :=
  fun r => boolToZMod2 (bit0OfFin16 (σ (arPiVar B u (bitsToNat (arLabelBits B) r))))

private def fTable (B t nV idx : ℕ) (σ : ℕ → Fin 16) :
    (Fin (arWitnessVars B t) → ZMod 2) → ZMod 2 :=
  fun x => boolToZMod2 (bit0OfFin16 (σ (arFVar B t nV idx (bitsToNat (arWitnessVars B t) x))))

private def gTable (B t nV idx : ℕ) (σ : ℕ → Fin 16) :
    (Fin (arTensorDim B t) → ZMod 2) → ZMod 2 :=
  fun m => boolToZMod2 (bit0OfFin16 (σ (arGVar B t nV idx (bitsToNat (arTensorDim B t) m))))

private theorem failCount_edgeChecks0 (B u : ℕ) (σ : ℕ → Fin 16) :
    ((edgeChecks0 B u).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun rs :
      (Fin (arLabelBits B) → ZMod 2) × (Fin (arLabelBits B) → ZMod 2) =>
      piTable B σ u (rs.1 + rs.2) ≠ piTable B σ u rs.1 + piTable B σ u rs.2).card := by
  unfold edgeChecks0
  rw [filter_prod2_two_pow]
  congr 1
  apply Finset.filter_congr
  intro rs _
  unfold Check4.sat Check4.addr piTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [bitsToNat_add]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← heq, boolToZMod2_xor]

private theorem failCount_edgeChecks2 (B t nV idx : ℕ) (σ : ℕ → Fin 16) :
    ((edgeChecks2 B t nV idx).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun xy :
      (Fin (arWitnessVars B t) → ZMod 2) × (Fin (arWitnessVars B t) → ZMod 2) =>
      fTable B t nV idx σ (xy.1 + xy.2) ≠
        fTable B t nV idx σ xy.1 + fTable B t nV idx σ xy.2).card := by
  unfold edgeChecks2
  rw [filter_prod2_two_pow]
  congr 1
  apply Finset.filter_congr
  intro xy _
  unfold Check4.sat Check4.addr fTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [bitsToNat_add]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← heq, boolToZMod2_xor]

private theorem failCount_edgeChecks3 (B t nV idx : ℕ) (σ : ℕ → Fin 16) :
    ((edgeChecks3 B t nV idx).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun mm :
      (Fin (arTensorDim B t) → ZMod 2) × (Fin (arTensorDim B t) → ZMod 2) =>
      gTable B t nV idx σ (mm.1 + mm.2) ≠
        gTable B t nV idx σ mm.1 + gTable B t nV idx σ mm.2).card := by
  unfold edgeChecks3
  rw [filter_prod2_two_pow]
  congr 1
  apply Finset.filter_congr
  intro mm _
  unfold Check4.sat Check4.addr gTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  rw [bitsToNat_add]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← heq, boolToZMod2_xor]

private theorem failCount_edgeChecks4 (B t nV idx : ℕ) (σ : ℕ → Fin 16) :
    ((edgeChecks4 B t nV idx).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun rsm :
      ((Fin (arWitnessVars B t) → ZMod 2) × (Fin (arWitnessVars B t) → ZMod 2)) ×
        (Fin (arTensorDim B t) → ZMod 2) =>
      fTable B t nV idx σ rsm.1.1 * fTable B t nV idx σ rsm.1.2 ≠
        gTable B t nV idx σ (rsm.2 + outerVec rsm.1.1 rsm.1.2) +
          gTable B t nV idx σ rsm.2).card := by
  unfold edgeChecks4
  rw [filter_prod3_two_pow]
  congr 1
  apply Finset.filter_congr
  intro rsm _
  unfold Check4.sat Check4.addr fTable gTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  have hout : bitsToNat (arTensorDim B t) (rsm.2 + outerVec rsm.1.1 rsm.1.2) =
      bitsToNat (arTensorDim B t) rsm.2 ^^^
        natOuterProd (arWitnessVars B t) (bitsToNat (arWitnessVars B t) rsm.1.1)
          (bitsToNat (arWitnessVars B t) rsm.1.2) := by
    rw [bitsToNat_add]
    congr 1
    have hlt := natOuterProd_lt (arWitnessVars B t) (bitsToNat (arWitnessVars B t) rsm.1.1)
      (bitsToNat (arWitnessVars B t) rsm.1.2) (bitsToNat_lt _ _)
    rw [← bitsToNat_natToBits hlt, natToBits_natOuterProd (bitsToNat_lt _ _),
      natToBits_bitsToNat, natToBits_bitsToNat]
  rw [hout]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_and, boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← boolToZMod2_and, ← boolToZMod2_xor, heq]

private theorem failCount_edgeChecks5 (B t nV idx : ℕ) (e : PoweredEdge B t) (σ : ℕ → Fin 16) :
    ((edgeChecks5 B t nV idx e).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun sm :
      (Fin (arNumEqs t) → ZMod 2) × (Fin (arTensorDim B t) → ZMod 2) =>
      gTable B t nV idx σ (sm.2 + ∑ m : Fin (arNumEqs t), sm.1 m • quadVec B t e m) +
        gTable B t nV idx σ sm.2 ≠ ∑ m : Fin (arNumEqs t), sm.1 m * quadRhs t m).card := by
  unfold edgeChecks5
  rw [filter_prod2_two_pow]
  congr 1
  apply Finset.filter_congr
  intro sm _
  unfold Check4.sat Check4.addr gTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  have hq : bitsToNat (arTensorDim B t) (sm.2 + ∑ m : Fin (arNumEqs t), sm.1 m • quadVec B t e m) =
      bitsToNat (arTensorDim B t) sm.2 ^^^ natCombQ B t e (bitsToNat (arNumEqs t) sm.1) := by
    rw [bitsToNat_add]
    congr 1
    have hlt := natCombQ_lt B t e (bitsToNat (arNumEqs t) sm.1)
    rw [← bitsToNat_natToBits hlt, natToBits_natCombQ, natToBits_bitsToNat]
  have hb : boolToZMod2 (boolCombB t (bitsToNat (arNumEqs t) sm.1)) =
      ∑ m : Fin (arNumEqs t), sm.1 m * quadRhs t m := by
    rw [boolToZMod2_boolCombB, natToBits_bitsToNat]
  rw [hq, ← hb]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← boolToZMod2_xor, heq]

private theorem failCount_edgeChecks6 (B t nV idx u : ℕ) (σ : ℕ → Fin 16) :
    ((edgeChecks6 B t nV idx u).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun rw :
      (Fin (arLabelBits B) → ZMod 2) × (Fin (arWitnessVars B t) → ZMod 2) =>
      piTable B σ u rw.1 ≠
        fTable B t nV idx σ (rw.2 + embedU B t rw.1) + fTable B t nV idx σ rw.2).card := by
  unfold edgeChecks6
  rw [filter_prod2_two_pow]
  congr 1
  apply Finset.filter_congr
  intro rw _
  unfold Check4.sat Check4.addr piTable fTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  have hemb : bitsToNat (arWitnessVars B t) (rw.2 + embedU B t rw.1) =
      bitsToNat (arWitnessVars B t) rw.2 ^^^ bitsToNat (arLabelBits B) rw.1 := by
    rw [bitsToNat_add]
    congr 1
    have hlt : bitsToNat (arLabelBits B) rw.1 < 2 ^ arWitnessVars B t :=
      lt_of_lt_of_le (bitsToNat_lt _ _)
        (Nat.pow_le_pow_right (by decide) (by unfold arWitnessVars; omega))
    rw [← bitsToNat_natToBits hlt, natToBits_embedU B t (bitsToNat_lt _ _), natToBits_bitsToNat]
  rw [hemb]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← boolToZMod2_xor, heq]

private theorem failCount_edgeChecks7 (B t nV idx v : ℕ) (σ : ℕ → Fin 16) :
    ((edgeChecks7 B t nV idx v).filter fun chk => !chk.sat σ).length =
    (Finset.univ.filter fun rw :
      (Fin (arLabelBits B) → ZMod 2) × (Fin (arWitnessVars B t) → ZMod 2) =>
      piTable B σ v rw.1 ≠
        fTable B t nV idx σ (rw.2 + embedV B t rw.1) + fTable B t nV idx σ rw.2).card := by
  unfold edgeChecks7
  rw [filter_prod2_two_pow]
  congr 1
  apply Finset.filter_congr
  intro rw _
  unfold Check4.sat Check4.addr piTable fTable
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
  have hemb : bitsToNat (arWitnessVars B t) (rw.2 + embedV B t rw.1) =
      bitsToNat (arWitnessVars B t) rw.2 ^^^
        (bitsToNat (arLabelBits B) rw.1 <<< arLabelBits B) := by
    rw [bitsToNat_add]
    congr 1
    have hlt : bitsToNat (arLabelBits B) rw.1 <<< arLabelBits B < 2 ^ arWitnessVars B t := by
      rw [Nat.shiftLeft_eq]
      calc bitsToNat (arLabelBits B) rw.1 * 2 ^ arLabelBits B
          < 2 ^ arLabelBits B * 2 ^ arLabelBits B :=
            Nat.mul_lt_mul_of_pos_right (bitsToNat_lt _ _) (Nat.two_pow_pos _)
        _ = 2 ^ (2 * arLabelBits B) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ arWitnessVars B t :=
            Nat.pow_le_pow_right (by decide) (by unfold arWitnessVars; omega)
    rw [← bitsToNat_natToBits hlt, natToBits_embedV B t (bitsToNat_lt _ _), natToBits_bitsToNat]
  rw [hemb]
  constructor
  · intro hne heq
    apply hne
    apply boolToZMod2_inj
    rw [boolToZMod2_xor, heq]
  · intro hne heq
    apply hne
    rw [← boolToZMod2_xor, heq]

private theorem small_fail_of_rep_lt {k K c : ℕ} (hk : k ≤ K)
    (h : 32 * (2 ^ (K - k) * c) < 2 ^ K) : 32 * c < 2 ^ k := by
  by_contra hge
  push Not at hge
  have hmul : 2 ^ K ≤ 32 * (2 ^ (K - k) * c) := by
    calc 2 ^ K = 2 ^ (K - k) * 2 ^ k := (pow_mul_pow_sub hk).symm
      _ ≤ 2 ^ (K - k) * (32 * c) := Nat.mul_le_mul_left _ hge
      _ = 32 * (2 ^ (K - k) * c) := by ring
  omega

/-- Soundness of Hadamard alphabet reduction: every assignment to `alphabetReduce B t P` violates
at least an `alphabetReduceSoundLoss * δ` fraction of edges whenever `P` is `δ`-unsatisfiable. -/
theorem alphabetReduce_sound {B t : ℕ} {P : PoweredCSP B t}
    (hB : 0 < B) (ht : 0 < t) {δ : ℚ} (hδ : 0 ≤ δ)
    (hu : P.UnsatAtLeast δ) :
    (alphabetReduce B t P).UnsatAtLeast (alphabetReduceSoundLoss * δ) := by
  classical
  intro σ
  by_cases hempty : P.edges.isEmpty
  · have hP0 : P.unsatFracOf (fun _ _ => 0) = 0 := by
      simp [PoweredCSP.unsatFracOf, hempty]
    have hδ0 : δ ≤ 0 := by
      have := hu (fun _ _ => 0)
      linarith
    have hδeq : δ = 0 := le_antisymm hδ0 hδ
    rw [hδeq, mul_zero]
    unfold RawCSP16.unsatFracOf
    split_ifs
    · exact le_refl 0
    · positivity
  · have hEpos : 0 < P.edges.length := by
      cases h : P.edges
      · simp [h] at hempty
      · simp
    have hL1 : 1 ≤ arLabelBits B := by unfold arLabelBits; omega
    have hN1 : 1 ≤ arWitnessVars B t := by unfold arWitnessVars arLabelBits; omega
    have hM1 : 1 ≤ arNumEqs t := by unfold arNumEqs; omega
    let decodeVec : ℕ → (Fin (arLabelBits B) → ZMod 2) := fun u =>
      if h : ∃ a, disagreeProb (piTable B σ u) (linFun a) ≤ 1 / 32 then
        Classical.choose h
      else 0
    let A : ℕ → Fin B → Fin 16 := fun u => decodeView (decodeVec u)
    have hEdge : ∀ (e : PoweredEdge B t) (idx : ℕ), e ∈ P.edges → e.sat A = false →
        2 ^ arMaxCoins B t ≤
          32 * ((compileEdge B t P.numVars idx e).filter fun ed => !ed.sat σ).length := by
      intro e idx _ hfail
      by_contra hlt
      push Not at hlt
      have hchk : 32 * ((edgeChecks B t P.numVars idx e).filter fun chk => !chk.sat σ).length <
          2 ^ arMaxCoins B t :=
        lt_of_le_of_lt
          (Nat.mul_le_mul_left 32 (compileEdge_unsat_ge_checks B t P.numVars idx e σ)) hlt
      have hKdef : arMaxCoins B t =
          2 * arTensorDim B t + 2 * arWitnessVars B t + arNumEqs t + 2 * arLabelBits B := rfl
      unfold edgeChecks at hchk
      simp only [List.filter_append, List.length_append, filter_repeatChecks_length,
        edgeChecks1] at hchk
      have hf0 : 32 * ((edgeChecks0 B e.u).filter fun chk => !chk.sat σ).length <
          2 ^ (2 * arLabelBits B) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf1 : 32 * ((edgeChecks0 B e.v).filter fun chk => !chk.sat σ).length <
          2 ^ (2 * arLabelBits B) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf2 : 32 * ((edgeChecks2 B t P.numVars idx).filter fun chk => !chk.sat σ).length <
          2 ^ (2 * arWitnessVars B t) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf3 : 32 * ((edgeChecks3 B t P.numVars idx).filter fun chk => !chk.sat σ).length <
          2 ^ (2 * arTensorDim B t) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf4 : 32 * ((edgeChecks4 B t P.numVars idx).filter fun chk => !chk.sat σ).length <
          2 ^ (2 * arWitnessVars B t + arTensorDim B t) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf5 : 32 * ((edgeChecks5 B t P.numVars idx e).filter fun chk => !chk.sat σ).length <
          2 ^ (arNumEqs t + arTensorDim B t) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf6 : 32 * ((edgeChecks6 B t P.numVars idx e.u).filter fun chk => !chk.sat σ).length <
          2 ^ (arLabelBits B + arWitnessVars B t) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      have hf7 : 32 * ((edgeChecks7 B t P.numVars idx e.v).filter fun chk => !chk.sat σ).length <
          2 ^ (arLabelBits B + arWitnessVars B t) :=
        small_fail_of_rep_lt (K := arMaxCoins B t) (by omega) (by omega)
      rw [failCount_edgeChecks0] at hf0 hf1
      rw [failCount_edgeChecks2] at hf2
      rw [failCount_edgeChecks3] at hf3
      rw [failCount_edgeChecks4] at hf4
      rw [failCount_edgeChecks5] at hf5
      rw [failCount_edgeChecks6] at hf6
      rw [failCount_edgeChecks7] at hf7
      obtain ⟨au', hau'⟩ := blr_of_small_fail (piTable B σ e.u) hf0
      obtain ⟨av', hav'⟩ := blr_of_small_fail (piTable B σ e.v) hf1
      obtain ⟨z, hz⟩ := blr_of_small_fail (fTable B t P.numVars idx σ) hf2
      obtain ⟨H, hH⟩ := blr_of_small_fail (gTable B t P.numVars idx σ) hf3
      have hau : disagreeProb (piTable B σ e.u) (linFun (decodeVec e.u)) ≤ 1 / 32 := by
        have hex : ∃ a, disagreeProb (piTable B σ e.u) (linFun a) ≤ 1 / 32 := ⟨au', hau'⟩
        have hspec := Classical.choose_spec hex
        have heq : decodeVec e.u = Classical.choose hex := by
          dsimp only [decodeVec]; rw [dite_eq_left hex]
        rwa [heq]
      have hav : disagreeProb (piTable B σ e.v) (linFun (decodeVec e.v)) ≤ 1 / 32 := by
        have hex : ∃ a, disagreeProb (piTable B σ e.v) (linFun a) ≤ 1 / 32 := ⟨av', hav'⟩
        have hspec := Classical.choose_spec hex
        have heq : decodeVec e.v = Classical.choose hex := by
          dsimp only [decodeVec]; rw [dite_eq_left hex]
        rwa [heq]
      have hprojU : projU B t z = decodeVec e.u :=
        proj_test_sound hL1 (piTable B σ e.u) (fTable B t P.numVars idx σ) (decodeVec e.u) z
          (embedU B t) (projU B t) (linFun_embedU B t z) hau hz hf6
      have hprojV : projV B t z = decodeVec e.v :=
        proj_test_sound hL1 (piTable B σ e.v) (fTable B t P.numVars idx σ) (decodeVec e.v) z
          (embedV B t) (projV B t) (linFun_embedV B t z) hav hz hf7
      have hHtensor : H = outerVec z z :=
        tensor_test_sound hN1 (fTable B t P.numVars idx σ) (gTable B t P.numVars idx σ) z H
          hz hH hf4
      have hquad : ∀ m : Fin (arNumEqs t), linFun (outerVec z z) (quadVec B t e m) = quadRhs t m :=
        hHtensor ▸ quad_test_sound hM1 (gTable B t P.numVars idx σ) H (quadVec B t e) (quadRhs t)
          hH hf5
      have hsat : e.sat A = true :=
        quad_system_sound hquad (by simp [A, hprojU]) (by simp [A, hprojV])
      rw [hfail] at hsat
      exact Bool.false_ne_true hsat
    have hGlobal : 2 ^ arMaxCoins B t * P.unsatCount A ≤
        32 * (alphabetReduce B t P).unsatCount σ := by
      unfold PoweredCSP.unsatCount RawCSP16.unsatCount alphabetReduce
      dsimp only
      exact zipIdx_flatMap_filter_ge_scaled P.edges 0
        (fun p => compileEdge B t P.numVars p.2 p.1)
        (fun e => e.sat A) (fun ed => !ed.sat σ)
        (2 ^ arMaxCoins B t) 32 hEdge
    have hMul : alphabetReduceEdgeMult B t * P.unsatCount A ≤
        1024 * (alphabetReduce B t P).unsatCount σ := by
      unfold alphabetReduceEdgeMult
      calc 32 * 2 ^ arMaxCoins B t * P.unsatCount A
          = 32 * (2 ^ arMaxCoins B t * P.unsatCount A) := by ring
        _ ≤ 32 * (32 * (alphabetReduce B t P).unsatCount σ) := Nat.mul_le_mul_left 32 hGlobal
        _ = 1024 * (alphabetReduce B t P).unsatCount σ := by ring
    have hARnonempty : (alphabetReduce B t P).edges.isEmpty = false := by
      have hlen : 0 < (alphabetReduce B t P).edges.length := by
        rw [alphabetReduce_edges_length]
        exact Nat.mul_pos (alphabetReduceEdgeMult_pos B t) hEpos
      cases h : (alphabetReduce B t P).edges
      · simp [h] at hlen
      · rfl
    have hPA : δ ≤ (P.unsatCount A : ℚ) / (P.edges.length : ℚ) := by
      have h := hu A
      unfold PoweredCSP.unsatFracOf at h
      simpa [hempty] using h
    unfold RawCSP16.unsatFracOf alphabetReduceSoundLoss
    simp only [hARnonempty, Bool.false_eq_true, ↓reduceIte]
    rw [alphabetReduce_edges_length]
    have hMpos : (0 : ℚ) < (alphabetReduceEdgeMult B t : ℚ) :=
      Nat.cast_pos.mpr (alphabetReduceEdgeMult_pos B t)
    have hEposQ : (0 : ℚ) < (P.edges.length : ℚ) := Nat.cast_pos.mpr hEpos
    have hMulQ : (alphabetReduceEdgeMult B t : ℚ) * (P.unsatCount A : ℚ) ≤
        1024 * ((alphabetReduce B t P).unsatCount σ : ℚ) := by
      exact_mod_cast hMul
    have hstep1 : (1 / 1024 : ℚ) * ((P.unsatCount A : ℚ) / (P.edges.length : ℚ)) ≤
        ((alphabetReduce B t P).unsatCount σ : ℚ) /
          ((alphabetReduceEdgeMult B t * P.edges.length : ℕ) : ℚ) := by
      rw [Nat.cast_mul, ← mul_div_mul_comm, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hstep2 : (1 / 1024 : ℚ) * δ ≤
        (1 / 1024 : ℚ) * ((P.unsatCount A : ℚ) / (P.edges.length : ℚ)) :=
      mul_le_mul_of_nonneg_left hPA (by norm_num)
    exact le_trans hstep2 hstep1

end Cslib.Complexity.PCPTheorem
