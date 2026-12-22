/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.PCPSubsetNP
public import CSLibExt.Complexity.PCPTheorem.PolyTimePower
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur's iterated gap amplification and PCP verifier for 3-COLOR

Combines `Color3ToCSP`, `ExpanderBase`, `GraphPowering`, `AlphabetReduction`, `PolyTimeSteps`,
and `PolyTimePower` to prove that `Cslib.Complexity.Karp.col3Dec` belongs to
`PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q)` for explicit universal constants `c, q : ℕ`:

* One Dinur round `dinurStep t G := alphabetReduce (ballCap E0 t) t (powerCSP E0 G t)` preserves
  well-formedness and satisfiability, expands edge count by at most a constant factor
  `dinurEdgeMult t`, maintains `numVars ≤ edges.length`, and doubles the unsatisfiability fraction
  up to `dinurGap := alphabetReduceSoundLoss * ampCap` for large enough constant `t`.
* Iterating `Nat.log 2 (x.length + 1) + 1` rounds from `col3ToCSP x` yields a polynomially sized
  `RawCSP16` computable in `IsPolyTime` (`dinurFinalCSPEnc t x`) that is satisfiable when
  `col3Dec x = true` and at least `dinurGap`-unsatisfiable when `col3Dec x = false`.
* Sampling `R` independent edges using `O(log n)` random bits and querying `8 * R` proof bits
  places `col3Dec` in `PCP(O(log n), O(1))` (`col3Dec_mem_pcp`).

## References

* [I. Dinur, *The PCP theorem by gap amplification* (Proposition 2.1; Theorem 4.1; Corollary 4.2 and
  its proof)][dinur2005pcp]: one amplification round, its iteration from 3-colorability, and the
  resulting verifier.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
  Cslib.Complexity Cslib.Complexity.Classes Cslib.Complexity.Karp
  Cslib.Complexity.PolyTimeCore Cslib.Complexity.PolyTimeLib

/-! ### Single Dinur amplification round -/

/-- Local-view size bound for walk length `t` on `E0`. -/
abbrev dinurB (t : ℕ) : ℕ := ballCap E0 t

/-- Target constant unsatisfiability gap after Dinur amplification. -/
def dinurGap : ℚ := alphabetReduceSoundLoss * ampCap

theorem dinurGap_pos : (0 : ℚ) < dinurGap :=
  mul_pos alphabetReduceSoundLoss_pos ampCap_pos

theorem dinurGap_le_one : dinurGap ≤ 1 := by
  unfold dinurGap alphabetReduceSoundLoss ampCap
  norm_num

/-- Per-round linear edge-count growth multiplier. -/
def dinurEdgeMult (t : ℕ) : ℕ :=
  max 2 (preVarMult E0 * (preDeg E0) ^ t * alphabetReduceEdgeMult (dinurB t) t)

theorem dinurEdgeMult_ge_two (t : ℕ) : 2 ≤ dinurEdgeMult t :=
  le_max_left _ _

/-- One Dinur gap-amplification round on `RawCSP16`. -/
def dinurStep (t : ℕ) (G : RawCSP16) : RawCSP16 :=
  alphabetReduce (dinurB t) t (powerCSP E0 G t)

/-- Encoded Dinur round using unary bound `uV` (`G.1 ≤ uV.length`). -/
def dinurStepEnc (t : ℕ) (uV : List Bool) (G : CSP16Enc) : CSP16Enc :=
  alphabetReduceEnc (dinurB t) t (ballCap_pos E0 t) (powerCSPEncBounded t (uV, G))

theorem decodeCSP16_dinurStepEnc (t : ℕ) (uV : List Bool) (G : CSP16Enc) (huV : G.1 ≤ uV.length) :
    decodeCSP16 (dinurStepEnc t uV G) = dinurStep t (decodeCSP16 G) := by
  rw [dinurStepEnc, decodeCSP16_alphabetReduceEnc, decodePoweredCSP_powerCSPEncBounded t uV G huV]
  rfl

theorem isPolyTime_dinurStepEnc (t : ℕ) :
    IsPolyTime (fun p : List Bool × CSP16Enc => dinurStepEnc t p.1 p.2) :=
  (isPolyTime_powerCSPEncBounded t).comp
    (isPolyTime_alphabetReduceEnc (dinurB t) t (ballCap_pos E0 t))

private theorem arVarBound_le_edgeMult (B t : ℕ) :
    2 ^ arLabelBits B + arEdgeVarBlock B t ≤ alphabetReduceEdgeMult B t := by
  unfold arEdgeVarBlock alphabetReduceEdgeMult arMaxCoins
  have h1 : 2 ^ arLabelBits B ≤
      2 ^ (2 * arTensorDim B t + 2 * arWitnessVars B t + arNumEqs t + 2 * arLabelBits B) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ arWitnessVars B t ≤
      2 ^ (2 * arTensorDim B t + 2 * arWitnessVars B t + arNumEqs t + 2 * arLabelBits B) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ arTensorDim B t ≤
      2 ^ (2 * arTensorDim B t + 2 * arWitnessVars B t + arNumEqs t + 2 * arLabelBits B) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem powerCSP_numVars_le_edges (G : RawCSP16) (t : ℕ) :
    (powerCSP E0 G t).numVars ≤ (powerCSP E0 G t).edges.length := by
  have hlen : (powerCSP E0 G t).edges.length =
      (preprocess E0 G).numVars * (preDeg E0) ^ t := by
    simp only [powerCSP]
    have hall : ∀ d k : ℕ, (allFinFuncs d k).length = d ^ k := by
      intro d k
      induction k with
      | zero => simp [allFinFuncs]
      | succ k ih =>
          simp only [allFinFuncs]
          exact (length_flatMap_const _ _ (d ^ k) fun _ _ => by rw [List.length_map, ih]).trans
            (by rw [List.length_finRange, ← pow_succ'])
    exact (length_flatMap_const _ _ ((preprocess E0 G).deg ^ t)
      fun _ _ => by rw [List.length_map, hall]).trans
      (by rw [List.length_finRange, preprocess_deg])
  rw [hlen]
  have hpow : 1 ≤ (preDeg E0) ^ t := Nat.one_le_pow t (preDeg E0) (preDeg_pos E0)
  exact Nat.le_mul_of_pos_right _ hpow

theorem dinurStep_wellFormed (t : ℕ) (G : RawCSP16) : (dinurStep t G).WellFormed :=
  alphabetReduce_wellFormed (powerCSP_wellFormed E0 G t)

theorem dinurStep_size_bound (t : ℕ) (G : RawCSP16) (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    (dinurStep t G).numVars ≤ (dinurStep t G).edges.length ∧
    (dinurStep t G).edges.length ≤ dinurEdgeMult t * G.edges.length ∧
    0 < (dinurStep t G).edges.length := by
  set P := powerCSP E0 G t
  obtain ⟨_, hPe_le, hPe_pos⟩ := powerCSP_size_bound E0 G t hG hm
  have hPn_le_Pe : P.numVars ≤ P.edges.length := powerCSP_numVars_le_edges G t
  have he_len : (dinurStep t G).edges.length =
      P.edges.length * alphabetReduceEdgeMult (dinurB t) t := by
    rw [dinurStep, alphabetReduce_edges_length, Nat.mul_comm]
  have hn_le : (dinurStep t G).numVars ≤ (dinurStep t G).edges.length := by
    rw [he_len, dinurStep, alphabetReduce_numVars]
    calc P.numVars * 2 ^ arLabelBits (dinurB t) + P.edges.length * arEdgeVarBlock (dinurB t) t
        ≤ P.edges.length * 2 ^ arLabelBits (dinurB t) +
            P.edges.length * arEdgeVarBlock (dinurB t) t :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hPn_le_Pe) _
      _ = P.edges.length * (2 ^ arLabelBits (dinurB t) + arEdgeVarBlock (dinurB t) t) := by ring
      _ ≤ P.edges.length * alphabetReduceEdgeMult (dinurB t) t :=
          Nat.mul_le_mul_left _ (arVarBound_le_edgeMult (dinurB t) t)
  refine ⟨hn_le, ?_, ?_⟩
  · rw [he_len]
    calc P.edges.length * alphabetReduceEdgeMult (dinurB t) t
        ≤ (preVarMult E0 * (preDeg E0) ^ t * G.edges.length) *
            alphabetReduceEdgeMult (dinurB t) t := Nat.mul_le_mul_right _ hPe_le
      _ = (preVarMult E0 * (preDeg E0) ^ t * alphabetReduceEdgeMult (dinurB t) t) *
            G.edges.length := by ring
      _ ≤ dinurEdgeMult t * G.edges.length := Nat.mul_le_mul_right _ (le_max_right _ _)
  · rw [he_len]
    exact Nat.mul_pos hPe_pos (alphabetReduceEdgeMult_pos _ _)

theorem dinurStep_complete (t : ℕ) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length)
    (hsat : G.Satisfiable) : (dinurStep t G).Satisfiable :=
  alphabetReduce_complete (powerCSP_wellFormed E0 G t) (powerCSP_complete E0 G t hG hm hsat)

theorem dinurStep_sound (t : ℕ) (G : RawCSP16) (δ : ℚ)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (ht : ampMinT ≤ t)
    (hamp : 2 ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ)))
    (hδ : 0 ≤ δ) (hunsat : G.UnsatAtLeast δ) :
    (dinurStep t G).UnsatAtLeast (min dinurGap (2 * δ)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by decide : 0 < ampMinT) ht
  have hP := powerCSP_sound E0 G t δ hG hm ht hδ hunsat
  have hmin_nn : (0 : ℚ) ≤ min ampCap (ampConst E0 * (Nat.sqrt t : ℚ) * δ) :=
    le_min ampCap_pos.le
      (mul_nonneg (mul_nonneg (ampConst_pos E0).le (Nat.cast_nonneg _)) hδ)
  have hAR := alphabetReduce_sound (B := dinurB t) (t := t) (P := powerCSP E0 G t)
    (ballCap_pos E0 t) ht_pos hmin_nn hP
  intro σ
  have h1 := hAR σ
  have hloss : (0 : ℚ) ≤ alphabetReduceSoundLoss := alphabetReduceSoundLoss_pos.le
  have hmin : min dinurGap (2 * δ) ≤
      alphabetReduceSoundLoss * min ampCap (ampConst E0 * (Nat.sqrt t : ℚ) * δ) := by
    rw [mul_min_of_nonneg _ _ hloss]
    refine le_min (min_le_left _ _) ?_
    refine le_trans (min_le_right _ _) ?_
    have hmul : 2 * δ ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ)) * δ :=
      mul_le_mul_of_nonneg_right hamp hδ
    linarith
  exact hmin.trans h1

/-! ### Iterated `O(log n)`-round Dinur amplification -/

/-- Apply `k` rounds of `dinurStep t`. -/
def dinurIter (t : ℕ) : ℕ → RawCSP16 → RawCSP16
  | 0, G => G
  | k + 1, G => dinurStep t (dinurIter t k G)

theorem dinurIter_invariants (t : ℕ) (k : ℕ) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    (dinurIter t k G).WellFormed ∧
    (dinurIter t k G).edges.length ≤ (dinurEdgeMult t) ^ k * G.edges.length ∧
    0 < (dinurIter t k G).edges.length ∧
    (1 ≤ k → (dinurIter t k G).numVars ≤ (dinurIter t k G).edges.length) := by
  induction k with
  | zero =>
      exact ⟨hG, by simp [dinurIter], hm, fun h => by omega⟩
  | succ k ih =>
      obtain ⟨hwf, hle, hpos, _⟩ := ih
      obtain ⟨hn, he, hepos⟩ := dinurStep_size_bound t (dinurIter t k G) hwf hpos
      refine ⟨dinurStep_wellFormed t _, ?_, hepos, fun _ => hn⟩
      calc (dinurStep t (dinurIter t k G)).edges.length
          ≤ dinurEdgeMult t * (dinurIter t k G).edges.length := he
        _ ≤ dinurEdgeMult t * ((dinurEdgeMult t) ^ k * G.edges.length) :=
            Nat.mul_le_mul_left _ hle
        _ = (dinurEdgeMult t) ^ (k + 1) * G.edges.length := by rw [pow_succ']; ring

theorem dinurIter_complete (t : ℕ) (k : ℕ) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (hsat : G.Satisfiable) :
    (dinurIter t k G).Satisfiable := by
  induction k with
  | zero => exact hsat
  | succ k ih =>
      obtain ⟨hwf, _, hpos, _⟩ := dinurIter_invariants t k G hG hm
      exact dinurStep_complete t _ hwf hpos ih

theorem dinurIter_sound (t : ℕ) (k : ℕ) (G : RawCSP16) (δ : ℚ)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (ht : ampMinT ≤ t)
    (hamp : 2 ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ)))
    (hδ : 0 ≤ δ) (hunsat : G.UnsatAtLeast δ) :
    (dinurIter t k G).UnsatAtLeast (min dinurGap ((2 : ℚ) ^ k * δ)) := by
  induction k with
  | zero =>
      intro σ
      simpa [dinurIter] using le_trans (min_le_right dinurGap δ) (hunsat σ)
  | succ k ih =>
      obtain ⟨hwf, _, hpos, _⟩ := dinurIter_invariants t k G hG hm
      have hnonneg : 0 ≤ min dinurGap ((2 : ℚ) ^ k * δ) :=
        le_min dinurGap_pos.le (mul_nonneg (by positivity) hδ)
      have hnext := dinurStep_sound t (dinurIter t k G) (min dinurGap ((2 : ℚ) ^ k * δ))
        hwf hpos ht hamp hnonneg ih
      intro σ
      have hmin : min dinurGap ((2 : ℚ) ^ (k + 1) * δ) ≤
          min dinurGap (2 * min dinurGap ((2 : ℚ) ^ k * δ)) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℚ) ≤ 2)]
        refine le_min (min_le_left _ _) (le_min ?_ ?_)
        · exact (min_le_left _ _).trans (by linarith [dinurGap_pos])
        · refine (min_le_right _ _).trans (le_of_eq ?_)
          rw [pow_succ']; ring
      exact hmin.trans (hnext σ)

/-- Polynomial cap on variable and edge counts during `Nat.log 2 (n + 1) + 1` Dinur rounds. -/
def dinurCap (t n : ℕ) : ℕ :=
  dinurEdgeMult t * (n + 1) ^ ((dinurEdgeMult t).size + 1)

theorem dinurIter_edges_le_cap (t n k : ℕ) (hk : k ≤ Nat.log 2 (n + 1) + 1)
    (e0 : ℕ) (he0 : e0 ≤ n + 1) :
    (dinurEdgeMult t) ^ k * e0 ≤ dinurCap t n := by
  set M := dinurEdgeMult t
  have hM_ge : 1 ≤ M := by have := dinurEdgeMult_ge_two t; omega
  have hM_lt : M < 2 ^ M.size := Nat.lt_size_self M
  have hpow_log : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hk_le : M ^ k ≤ M ^ (Nat.log 2 (n + 1) + 1) := Nat.pow_le_pow_right hM_ge hk
  have hM_log : M ^ Nat.log 2 (n + 1) ≤ (n + 1) ^ M.size := by
    calc M ^ Nat.log 2 (n + 1)
        ≤ (2 ^ M.size) ^ Nat.log 2 (n + 1) := Nat.pow_le_pow_left hM_lt.le _
      _ = (2 ^ Nat.log 2 (n + 1)) ^ M.size := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      _ ≤ (n + 1) ^ M.size := Nat.pow_le_pow_left hpow_log M.size
  calc M ^ k * e0
      ≤ M ^ (Nat.log 2 (n + 1) + 1) * (n + 1) := Nat.mul_le_mul hk_le he0
    _ = M * (M ^ Nat.log 2 (n + 1) * (n + 1)) := by rw [pow_succ']; ring
    _ ≤ M * ((n + 1) ^ M.size * (n + 1)) :=
        Nat.mul_le_mul_left M (Nat.mul_le_mul_right (n + 1) hM_log)
    _ = dinurCap t n := by simp only [dinurCap, pow_succ, M]

/-- Runtime size guard for the `IsPolyTime` Dinur iteration fold. -/
def dinurGuard (t n : ℕ) (G : CSP16Enc) : Bool :=
  checkValidCSP G &&
  decide (G.1 ≤ dinurCap t n) &&
  decide (G.2.length ≤ dinurCap t n) &&
  decide (G.1 ≤ G.2.length)

/-- Guarded single step of the Dinur amplification fold. -/
def dinurGuardedStep (t : ℕ) (st : ℕ × CSP16Enc) (_ : Bool) : ℕ × CSP16Enc :=
  (st.1,
    if dinurGuard t st.1 st.2 then
      dinurStepEnc t (st.2.2.map fun _ => false) st.2
    else st.2)

/-- Encoded final amplified `RawCSP16` produced from `col3Dec` input `x`. -/
def dinurFinalCSPEnc (t : ℕ) (x : List Bool) : CSP16Enc :=
  let G0 := col3ToCSPEnc x
  let G1 := dinurStepEnc t (false :: x) G0
  let fuel := ((false :: x).map fun _ => false).take (Nat.log 2 (x.length + 1))
  (fuel.foldl (dinurGuardedStep t) (x.length, G1)).2

/-- Decoded final amplified `RawCSP16` produced from `col3Dec` input `x`. -/
def dinurFinalCSP (t : ℕ) (x : List Bool) : RawCSP16 :=
  dinurIter t (Nat.log 2 (x.length + 1) + 1) (col3ToCSP x)

private theorem bitEncode_encodeEdge16_le (e : Edge16) (bound : ℕ) (hu : e.u ≤ bound)
    (hv : e.v ≤ bound) :
    (bitEncode (encodeEdge16 e)).length ≤ 8 * bound.size + 800 := by
  simp only [encodeEdge16, length_bitEncode_pair, length_bitEncode_list_bool,
    length_encodePred16, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have h1 : e.u.size ≤ bound.size := Nat.size_le_size hu
  have h2 : e.v.size ≤ bound.size := Nat.size_le_size hv
  omega

private theorem bitEncode_encodeCSP16_le (C : RawCSP16) (B : ℕ) (hwf : C.WellFormed)
    (hV : C.numVars ≤ C.edges.length) (hE : C.edges.length ≤ B) :
    (bitEncode (encodeCSP16 C)).length ≤
      2 * B.size + 1 + B * (16 * B.size + 1601) := by
  simp only [encodeCSP16, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  have hVn : C.numVars.size ≤ B.size := Nat.size_le_size (hV.trans hE)
  have hmap : ∀ (es : List Edge16),
      (∀ e ∈ es, e.u ≤ B ∧ e.v ≤ B) →
      (bitEncode (es.map encodeEdge16)).length ≤ es.length * (16 * B.size + 1601) := by
    intro es hes
    induction es with
    | nil => simp [bitEncode_nil]
    | cons e tl ih =>
        rw [List.map_cons, length_bitEncode_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        obtain ⟨hu, hv⟩ := hes e List.mem_cons_self
        have he := bitEncode_encodeEdge16_le e B hu hv
        have htl := ih (fun x hx => hes x (List.mem_cons_of_mem e hx))
        omega
  have hm := hmap C.edges fun e he => by
    obtain ⟨hu, hv⟩ := hwf e he
    exact ⟨hu.le.trans (hV.trans hE), hv.le.trans (hV.trans hE)⟩
  have hmul : C.edges.length * (16 * B.size + 1601) ≤ B * (16 * B.size + 1601) :=
    Nat.mul_le_mul_right _ hE
  omega

private theorem isPolyTime_dinurFoldAux (t M d : ℕ)
    (hM : M = dinurEdgeMult t) (hd : d = M.size + 1) :
    IsPolyTime (fun p : (List Bool × CSP16Enc) × List Bool =>
      p.2.foldl (fun st (_ : Bool) =>
        (st.1, if dinurGuard t st.1.length st.2 then
          dinurStepEnc t (st.2.2.map fun _ => false) st.2 else st.2)) p.1) := by
  have hcap_eq : ∀ n : ℕ, dinurCap t n = M * (n + 1) ^ d := fun n => by
    simp only [dinurCap, hM, hd]
  have hcap : IsPolyTime (fun n : ℕ => dinurCap t n) := by
    refine isPolyTime_of_eq
      ((isPolyTime_pair (isPolyTime_const M)
        (((isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))).comp isPolyTime_natAdd).comp
          (isPolyTime_natPowConst d))).comp isPolyTime_natMul)
      fun n => (hcap_eq n).symm
  have hguard : IsPolyTime (fun st : ℕ × CSP16Enc => dinurGuard t st.1 st.2) :=
    (isPolyTime_pair
      ((isPolyTime_pair
        ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_checkValidCSP)
          ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
            (isPolyTime_fst.comp hcap)).comp isPolyTime_natLe)).comp isPolyTime_and)
        ((isPolyTime_pair ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_length)
          (isPolyTime_fst.comp hcap)).comp isPolyTime_natLe)).comp isPolyTime_and)
      ((isPolyTime_pair (isPolyTime_snd.comp isPolyTime_fst)
        ((isPolyTime_snd.comp isPolyTime_snd).comp isPolyTime_length)).comp isPolyTime_natLe)).comp
      isPolyTime_and
  let stepX (st : List Bool × CSP16Enc) (_ : Bool) : List Bool × CSP16Enc :=
    (st.1, if dinurGuard t st.1.length st.2 then
      dinurStepEnc t (st.2.2.map fun _ => false) st.2 else st.2)
  have hguardX : IsPolyTime (fun st : List Bool × CSP16Enc => dinurGuard t st.1.length st.2) :=
    (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_length) isPolyTime_snd).comp hguard
  have hstepX : IsPolyTime (fun q : (List Bool × CSP16Enc) × Bool => stepX q.1 q.2) :=
    isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
      (isPolyTime_ite (isPolyTime_fst.comp hguardX)
        ((isPolyTime_pair
          (((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd).comp
            (isPolyTime_map (isPolyTime_const false)))
          (isPolyTime_fst.comp isPolyTime_snd)).comp (isPolyTime_dinurStepEnc t))
        (isPolyTime_fst.comp isPolyTime_snd))
  have hstepX_size : ∀ (x : List Bool) (G : CSP16Enc) (b : Bool),
      let K := (M * M) * (x.length + 1) ^ d
      (bitEncode (stepX (x, G) b).2).length ≤
        max (bitEncode G).length (2 * K + 1 + K * (16 * K + 1601)) := by
    intro x G b
    dsimp only [stepX]
    set K := (M * M) * (x.length + 1) ^ d
    cases hg : dinurGuard t x.length G with
    | false => exact le_max_left _ _
    | true =>
        simp only [ite_true]
        refine le_trans ?_ (le_max_right _ _)
        simp only [dinurGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨⟨⟨hval, _⟩, hE_cap⟩, hV_le_E⟩ := hg
        obtain ⟨hG_wf, hG_pos⟩ := (checkValidCSP_eq_true_iff G).mp hval
        have huV : G.1 ≤ (G.2.map fun _ => false).length := by simpa using hV_le_E
        have hstep_eq : dinurStepEnc t (G.2.map fun _ => false) G =
            encodeCSP16 (dinurStep t (decodeCSP16 G)) := by
          simp only [dinurStepEnc, alphabetReduceEnc,
            decodePoweredCSP_powerCSPEncBounded t _ G huV, dinurStep]
        rw [hstep_eq]
        obtain ⟨hV', hE', _⟩ := dinurStep_size_bound t (decodeCSP16 G) hG_wf hG_pos
        have hE_le : (dinurStep t (decodeCSP16 G)).edges.length ≤ K := by
          have hlen_dec : (decodeCSP16 G).edges.length = G.2.length := by simp [decodeCSP16]
          rw [hlen_dec, ← hM] at hE'
          rw [hcap_eq x.length] at hE_cap
          calc (dinurStep t (decodeCSP16 G)).edges.length
              ≤ M * G.2.length := hE'
            _ ≤ M * (M * (x.length + 1) ^ d) := Nat.mul_le_mul_left M hE_cap
            _ = K := by simp only [K]; ring
        have hsz := bitEncode_encodeCSP16_le (dinurStep t (decodeCSP16 G)) K
          (dinurStep_wellFormed t _) hV' hE_le
        have hsz_le : K.size ≤ K := Nat.size_le.mpr Nat.lt_two_pow_self
        have hmul : K * (16 * K.size + 1601) ≤ K * (16 * K + 1601) :=
          Nat.mul_le_mul_left K (by omega)
        omega
  let Pcap : Polynomial ℕ := Polynomial.C (M * M) * (Polynomial.X + 1) ^ d
  let B : Polynomial ℕ :=
    Polynomial.C 4 * Polynomial.X + Polynomial.C 4 +
      (Polynomial.C 2 * Pcap + Polynomial.C 1 +
        Pcap * (Polynomial.C 16 * Pcap + Polynomial.C 1601))
  exact isPolyTime_foldl_poly hstepX B (fun ⟨x, G⟩ fuel i _ => by
    set K := (M * M) * (x.length + 1) ^ d
    have hinv : ∀ (l : List Bool),
        (l.foldl (fun st b => stepX st b) (x, G)).1 = x ∧
        (bitEncode (l.foldl (fun st b => stepX st b) (x, G)).2).length ≤
          max (bitEncode G).length (2 * K + 1 + K * (16 * K + 1601)) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => exact ⟨rfl, le_max_left _ _⟩
      | append_singleton l b ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          rcases hprev : l.foldl (fun st b => stepX st b) (x, G) with ⟨px, pG⟩
          rw [hprev] at ih
          obtain ⟨rfl, hpG⟩ := ih
          refine ⟨rfl, ?_⟩
          exact (hstepX_size px pG b).trans (max_le hpG (le_max_right _ _))
    obtain ⟨hx_eq, hG_le⟩ := hinv (fuel.take i)
    rw [length_bitEncode_pair, hx_eq]
    set N := (bitEncode ((x, G), fuel)).length
    have hN : N = 2 * (2 * (3 * x.length) + 1 + (bitEncode G).length) + 1 + 3 * fuel.length := by
      simp only [N, length_bitEncode_pair, length_bitEncode_list_bool]
    have hx_le : x.length ≤ N := by omega
    have hcap_le : K ≤ Pcap.eval N := by
      simp only [K, Pcap, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      exact Nat.mul_le_mul_left (M * M) (Nat.pow_le_pow_left (by omega) d)
    have hquad_le : 2 * K + 1 + K * (16 * K + 1601) ≤
        2 * Pcap.eval N + 1 + Pcap.eval N * (16 * Pcap.eval N + 1601) := by
      have hm := Nat.mul_le_mul hcap_le (by omega : 16 * K + 1601 ≤ 16 * Pcap.eval N + 1601)
      omega
    have hmax_le : max (bitEncode G).length (2 * K + 1 + K * (16 * K + 1601)) ≤
        N + (2 * Pcap.eval N + 1 + Pcap.eval N * (16 * Pcap.eval N + 1601)) :=
      max_le (by omega) (by omega)
    have hlen_x : (bitEncode x).length = 3 * x.length := length_bitEncode_list_bool x
    simp only [B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    set V := Pcap.eval N
    have hgoal : 2 * (bitEncode x).length + 1 +
        (bitEncode ((fuel.take i).foldl (fun st b => stepX st b) (x, G)).2).length ≤
        4 * N + 4 + (2 * V + 1 + V * (16 * V + 1601)) := by omega
    exact hgoal)

/-- **For every fixed constant `t : ℕ`, `dinurFinalCSPEnc t` is polynomial-time.** -/
public theorem isPolyTime_dinurFinalCSPEnc (t : ℕ) : IsPolyTime (dinurFinalCSPEnc t) := by
  have hfoldX := isPolyTime_dinurFoldAux t (dinurEdgeMult t) ((dinurEdgeMult t).size + 1) rfl rfl
  have hG1 : IsPolyTime (fun x : List Bool => dinurStepEnc t (false :: x) (col3ToCSPEnc x)) :=
    (isPolyTime_pair ((isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp isPolyTime_cons)
      isPolyTime_col3ToCSPEnc).comp (isPolyTime_dinurStepEnc t)
  have hfuel : IsPolyTime (fun x : List Bool =>
      ((false :: x).map fun _ => false).take (Nat.log 2 (x.length + 1))) :=
    (isPolyTime_pair
      (((isPolyTime_pair isPolyTime_length (isPolyTime_const (1 : ℕ))).comp isPolyTime_natAdd).comp
        isPolyTime_natLog2)
      (((isPolyTime_pair (isPolyTime_const false) isPolyTime_id).comp isPolyTime_cons).comp
        (isPolyTime_map (isPolyTime_const false)))).comp isPolyTime_take
  have hprep : IsPolyTime (fun x : List Bool =>
      ((x, dinurStepEnc t (false :: x) (col3ToCSPEnc x)),
        ((false :: x).map fun _ => false).take (Nat.log 2 (x.length + 1)))) :=
    isPolyTime_pair (isPolyTime_pair isPolyTime_id hG1) hfuel
  refine isPolyTime_of_eq ((hprep.comp hfoldX).comp isPolyTime_snd) fun x => ?_
  have hsim : ∀ (l : List Bool) (G : CSP16Enc),
      (l.foldl (fun st (_ : Bool) =>
        (st.1, if dinurGuard t st.1.length st.2 then
          dinurStepEnc t (st.2.2.map fun _ => false) st.2 else st.2)) (x, G)).2 =
        (l.foldl (dinurGuardedStep t) (x.length, G)).2 := by
    intro l
    induction l with
    | nil => intro G; rfl
    | cons _ tl ih =>
        intro G
        simp only [List.foldl_cons, dinurGuardedStep]
        exact ih _
  simpa [dinurFinalCSPEnc] using hsim _ _

/-- **Exact agreement between `dinurFinalCSPEnc t x` and `dinurFinalCSP t x`.** -/
theorem decodeCSP16_dinurFinalCSPEnc (t : ℕ) (x : List Bool) :
    decodeCSP16 (dinurFinalCSPEnc t x) = dinurFinalCSP t x := by
  set G0 := col3ToCSP x
  have hG0_wf : G0.WellFormed := col3ToCSP_wellFormed x
  have hG0_pos : 0 < G0.edges.length := col3ToCSP_edges_pos x
  have hG0_le : G0.edges.length ≤ x.length + 1 := col3ToCSP_edges_le x
  have hG0_nv : (col3ToCSPEnc x).1 ≤ (false :: x).length := by
    have h1 := col3ToCSP_numVars_le x
    simpa [col3ToCSP, decodeCSP16] using h1
  have hG1_eq : decodeCSP16 (dinurStepEnc t (false :: x) (col3ToCSPEnc x)) =
      dinurIter t 1 G0 := by
    rw [decodeCSP16_dinurStepEnc t (false :: x) (col3ToCSPEnc x) hG0_nv]
    rfl
  have hfuel_len : (((false :: x).map fun _ => false).take (Nat.log 2 (x.length + 1))).length =
      Nat.log 2 (x.length + 1) := by
    have hlog : Nat.log 2 (x.length + 1) ≤ x.length + 1 := Nat.log_le_self 2 (x.length + 1)
    simp [hlog]
  have hrun : ∀ (l : List Bool) (k : ℕ) (G : CSP16Enc),
      1 ≤ k → k + l.length ≤ Nat.log 2 (x.length + 1) + 1 →
      decodeCSP16 G = dinurIter t k G0 →
      decodeCSP16 (l.foldl (dinurGuardedStep t) (x.length, G)).2 =
        dinurIter t (k + l.length) G0 := by
    intro l
    induction l with
    | nil => intro k G _ _ hdec; simpa using hdec
    | cons _ tl ih =>
        intro k G hk hkl hdec
        simp only [List.foldl_cons, dinurGuardedStep, List.length_cons] at hkl ⊢
        obtain ⟨hwf, hle, hpos, hnv⟩ := dinurIter_invariants t k G0 hG0_wf hG0_pos
        have hnv_le : (dinurIter t k G0).numVars ≤ (dinurIter t k G0).edges.length := hnv hk
        have hcap : (dinurIter t k G0).edges.length ≤ dinurCap t x.length :=
          hle.trans (dinurIter_edges_le_cap t x.length k (by omega) G0.edges.length hG0_le)
        have hlenG : G.2.length = (dinurIter t k G0).edges.length := by
          have := congrArg (fun C => C.edges.length) hdec
          simpa [decodeCSP16] using this
        have hnvG : G.1 = (dinurIter t k G0).numVars := by
          have := congrArg (fun C => C.numVars) hdec
          simpa [decodeCSP16] using this
        have hvalG : checkValidCSP G = true :=
          (checkValidCSP_eq_true_iff G).mpr ⟨hdec.symm ▸ hwf, hdec.symm ▸ hpos⟩
        have hguard_true : dinurGuard t x.length G = true := by
          simp only [dinurGuard, hvalG, hnvG, hlenG, Bool.true_and, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨⟨hnv_le.trans hcap, hcap⟩, hnv_le⟩
        simp only [hguard_true, ite_true]
        have huV : G.1 ≤ (G.2.map fun _ => false).length := by simp [hnvG, hlenG, hnv_le]
        have hnext_dec : decodeCSP16 (dinurStepEnc t (G.2.map fun _ => false) G) =
            dinurIter t (k + 1) G0 := by
          rw [decodeCSP16_dinurStepEnc t _ G huV, hdec]
          rfl
        have hres := ih (k + 1) _ (by omega) (by omega) hnext_dec
        simpa [Nat.add_assoc, Nat.add_comm 1 tl.length] using hres
  have hfin := hrun _ 1 (dinurStepEnc t (false :: x) (col3ToCSPEnc x)) (by omega)
    (by rw [hfuel_len]; omega) hG1_eq
  simp only [dinurFinalCSPEnc, dinurFinalCSP]
  rw [hfin, hfuel_len, Nat.add_comm]

theorem dinurFinalCSP_properties (t : ℕ) (x : List Bool)
    (ht : ampMinT ≤ t)
    (hamp : 2 ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ))) :
    (dinurFinalCSP t x).WellFormed ∧
    0 < (dinurFinalCSP t x).edges.length ∧
    (dinurFinalCSP t x).edges.length ≤ dinurCap t x.length ∧
    (col3Dec x = true → (dinurFinalCSP t x).Satisfiable) ∧
    (col3Dec x = false → (dinurFinalCSP t x).UnsatAtLeast dinurGap) := by
  set G0 := col3ToCSP x
  set k := Nat.log 2 (x.length + 1) + 1
  have hG0_wf : G0.WellFormed := col3ToCSP_wellFormed x
  have hG0_pos : 0 < G0.edges.length := col3ToCSP_edges_pos x
  have hG0_le : G0.edges.length ≤ x.length + 1 := col3ToCSP_edges_le x
  obtain ⟨hwf, hle, hpos, _⟩ := dinurIter_invariants t k G0 hG0_wf hG0_pos
  refine ⟨hwf, hpos, hle.trans (dinurIter_edges_le_cap t x.length k le_rfl _ hG0_le), ?_, ?_⟩
  · intro hx
    exact dinurIter_complete t k G0 hG0_wf hG0_pos ((col3ToCSP_satisfiable_iff x).mpr hx)
  · intro hx
    have hunsat0 : G0.UnsatAtLeast (1 / (G0.edges.length : ℚ)) :=
      col3ToCSP_unsat_of_false x hx
    have hunsatK := dinurIter_sound t k G0 (1 / (G0.edges.length : ℚ))
      hG0_wf hG0_pos ht hamp (by positivity) hunsat0
    have h2k : (G0.edges.length : ℚ) ≤ (2 : ℚ) ^ k := by
      have h1 : x.length + 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by omega) (x.length + 1)
      have h2 : G0.edges.length ≤ 2 ^ k := hG0_le.trans h1.le
      exact_mod_cast h2
    have hge1 : (1 : ℚ) ≤ (2 : ℚ) ^ k * (1 / (G0.edges.length : ℚ)) := by
      have hg_pos : (0 : ℚ) < (G0.edges.length : ℚ) := Nat.cast_pos.mpr hG0_pos
      rw [mul_one_div, one_le_div hg_pos]
      exact h2k
    have hmin : min dinurGap ((2 : ℚ) ^ k * (1 / (G0.edges.length : ℚ))) = dinurGap :=
      min_eq_left (dinurGap_le_one.trans hge1)
    rwa [hmin] at hunsatK

/-! ### Non-adaptive `O(log n)`-randomness, `O(1)`-query PCP verifier for `col3Dec` -/

private theorem bernoulli_inv_rat {δ : ℚ} (_h0 : 0 ≤ δ) (h1 : δ ≤ 1) (R : ℕ) :
    (1 - δ) ^ R * (1 + (R : ℚ) * δ) ≤ 1 := by
  induction R with
  | zero => simp
  | succ R ih =>
      have hnonneg : 0 ≤ (1 - δ) ^ R := pow_nonneg (by linarith) R
      have hstep : (1 - δ) * (1 + ((R + 1 : ℕ) : ℚ) * δ) ≤ 1 + (R : ℚ) * δ := by
        push_cast
        have hsq : 0 ≤ ((R : ℚ) + 1) * δ ^ 2 := by positivity
        nlinarith
      calc (1 - δ) ^ (R + 1) * (1 + ((R + 1 : ℕ) : ℚ) * δ)
          = (1 - δ) ^ R * ((1 - δ) * (1 + ((R + 1 : ℕ) : ℚ) * δ)) := by rw [pow_succ]; ring
        _ ≤ (1 - δ) ^ R * (1 + (R : ℚ) * δ) := mul_le_mul_of_nonneg_left hstep hnonneg
        _ ≤ 1 := ih

private theorem bitsToNat_lt_two_pow_aux (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
      have hp : 2 ^ (l.length + 1) = 2 * 2 ^ l.length := by rw [Nat.pow_succ]; ring
      simp only [bitsToNat_cons, List.length_cons, hp]
      cases b <;> simp <;> omega

private theorem bitsToNat_ofFn_equiv (r : ℕ) :
    Function.Bijective (fun f : Fin r → Bool =>
      (⟨bitsToNat (List.ofFn f),
        by simpa [List.length_ofFn] using bitsToNat_lt_two_pow_aux (List.ofFn f)⟩ :
        Fin (2 ^ r))) := by
  have hinj : Function.Injective (fun f : Fin r → Bool => bitsToNat (List.ofFn f)) := by
    intro f g hfg
    funext i
    have hbit := congrArg (fun n => n.testBit i.val) hfg
    have htest : ∀ (h : Fin r → Bool), (bitsToNat (List.ofFn h)).testBit i.val = h i := by
      intro h
      have hb : ∀ (l : List Bool) (k : ℕ), (bitsToNat l).testBit k = l.getD k false := by
        intro l
        induction l with
        | nil => intro k; simp [bitsToNat]
        | cons b tl ihl =>
            intro k
            cases k with
            | zero => cases b <;> simp [bitsToNat, Nat.testBit_zero]
            | succ k =>
                have hdiv : (2 * bitsToNat tl + if b = true then 1 else 0) / 2 = bitsToNat tl := by
                  cases b
                  · simp
                  · simp; omega
                simp only [bitsToNat_cons, List.getD_cons_succ, Nat.testBit_succ, hdiv, ihl]
      rw [hb, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]
    rwa [htest f, htest g] at hbit
  have hfin : Function.Injective (fun f : Fin r → Bool => (⟨bitsToNat (List.ofFn f),
      by simpa [List.length_ofFn] using bitsToNat_lt_two_pow_aux (List.ofFn f)⟩ : Fin (2 ^ r))) :=
    fun f g h => hinj (congrArg Fin.val h)
  refine ⟨hfin, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfin, ?_⟩ |>.2⟩
  simp

private theorem card_singleBlock_acc {r m : ℕ} (hm : 0 < m) (hq : 16 * m ≤ 2 ^ r)
    (good : ℕ → Bool)
    (hunsat : dinurGap * (m : ℚ) ≤ (((List.range m).filter fun i => !good i).length : ℚ)) :
    let acc := (Finset.univ.filter fun s : Fin r → Bool =>
      good (bitsToNat (List.ofFn s) % m) = true).card
    (acc : ℚ) ≤ (1 - dinurGap / 2) * ((2 ^ r : ℕ) : ℚ) := by
  intro acc
  set q := 2 ^ r / m
  have hq_ge : 16 ≤ q := (Nat.le_div_iff_mul_le hm).mpr hq
  have hqm_le : q * m ≤ 2 ^ r := Nat.div_mul_le_self (2 ^ r) m
  have hqm_ge : 2 ^ r - m ≤ q * m := by
    have hdiv : q * m + 2 ^ r % m = 2 ^ r := by
      have h := Nat.div_add_mod (2 ^ r) m
      rw [Nat.mul_comm] at h
      exact h
    have hmod : 2 ^ r % m < m := Nat.mod_lt _ hm
    omega
  set badEdges := (Finset.range m).filter fun i => good i = false
  have hbad_eq : badEdges.card = ((List.range m).filter fun i => !good i).length := by
    have hnodup : ((List.range m).filter fun i => !good i).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext i; simp [badEdges]
  set badRange := (Finset.range (2 ^ r)).filter fun k => good (k % m) = false
  have hbadRange_ge : q * badEdges.card ≤ badRange.card := by
    have hcard_prod : (Finset.range q ×ˢ badEdges).card = q * badEdges.card := by
      rw [Finset.card_product, Finset.card_range]
    rw [← hcard_prod]
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 * m + p.2) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, badEdges,
        Finset.mem_filter] at hp
      obtain ⟨hp1, hp2, hgood⟩ := hp
      have hlt : p.1 * m + p.2 < q * m := by
        have h1 : (p.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m hp1
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      simp only [Finset.mem_coe, badRange, Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_lt_of_le hlt hqm_le, ?_⟩
      rw [Nat.mul_comm p.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
      exact hgood
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, badEdges,
        Finset.mem_filter] at hp1 hp2
      have h1 : (m * p1.1 + p1.2) / m = p1.1 := by
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hp1.2.1, Nat.add_zero]
      have h2 : (m * p2.1 + p2.2) / m = p2.1 := by
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hp2.2.1, Nat.add_zero]
      have heq' : m * p1.1 + p1.2 = m * p2.1 + p2.2 := by
        rw [Nat.mul_comm m p1.1, Nat.mul_comm m p2.1]; exact heq
      have hfst : p1.1 = p2.1 := by rw [← h1, ← h2, heq']
      have hsnd : p1.2 = p2.2 := by rw [hfst] at heq'; omega
      exact Prod.ext hfst hsnd
  -- Bijection between `Fin r → Bool` and `Fin (2 ^ r)` shows `acc + badRange.card = 2 ^ r`
  have hbij := bitsToNat_ofFn_equiv r
  set eEquiv : (Fin r → Bool) ≃ Fin (2 ^ r) := Equiv.ofBijective _ hbij
  have hbadFin : badRange.card =
      (Finset.univ.filter fun s : Fin r → Bool =>
        good (bitsToNat (List.ofFn s) % m) = false).card := by
    symm
    refine Finset.card_bij (fun s _ => bitsToNat (List.ofFn s)) (fun s hs => ?_)
      (fun s1 _ s2 _ h => ?_) (fun k hk => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp only [badRange, Finset.mem_filter, Finset.mem_range]
      exact ⟨by simpa [List.length_ofFn] using bitsToNat_lt_two_pow_aux (List.ofFn s), hs⟩
    · exact eEquiv.injective (Fin.ext h)
    · simp only [badRange, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk_lt, hk_bad⟩ := hk
      refine ⟨eEquiv.symm ⟨k, hk_lt⟩, ?_, ?_⟩
      · have hval : bitsToNat (List.ofFn (eEquiv.symm ⟨k, hk_lt⟩)) = k :=
          congrArg Fin.val (eEquiv.apply_symm_apply ⟨k, hk_lt⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval, hk_bad]
      · exact congrArg Fin.val (eEquiv.apply_symm_apply ⟨k, hk_lt⟩)
  have hsum_card : acc + badRange.card = 2 ^ r := by
    rw [hbadFin]
    have hpart : (Finset.univ.filter fun s : Fin r → Bool =>
          good (bitsToNat (List.ofFn s) % m) = true).card +
        (Finset.univ.filter fun s : Fin r → Bool =>
          good (bitsToNat (List.ofFn s) % m) = false).card =
        (Finset.univ : Finset (Fin r → Bool)).card := by
      have hcompl : (Finset.univ.filter fun s : Fin r → Bool =>
            good (bitsToNat (List.ofFn s) % m) = false) =
          (Finset.univ.filter fun s : Fin r → Bool =>
            ¬ (good (bitsToNat (List.ofFn s) % m) = true)) := by
        ext s; simp
      rw [hcompl, Finset.card_filter_add_card_filter_not]
    simpa [acc, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hpart
  have hacc_le : acc + q * badEdges.card ≤ 2 ^ r := by omega
  have h1 : (acc : ℚ) + (q : ℚ) * (badEdges.card : ℚ) ≤ ((2 ^ r : ℕ) : ℚ) := by
    exact_mod_cast hacc_le
  have h2 : dinurGap * (m : ℚ) ≤ (badEdges.card : ℚ) := by rwa [hbad_eq]
  have h3 : (q : ℚ) * (dinurGap * (m : ℚ)) ≤ (q : ℚ) * (badEdges.card : ℚ) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q)
  have hqmQ : ((2 ^ r : ℕ) : ℚ) - (m : ℚ) ≤ (q : ℚ) * (m : ℚ) := by
    have hm_le : m ≤ 2 ^ r := by omega
    have hcast : ((2 ^ r - m : ℕ) : ℚ) ≤ ((q * m : ℕ) : ℚ) := by exact_mod_cast hqm_ge
    rw [Nat.cast_sub hm_le, Nat.cast_mul] at hcast
    exact hcast
  have hm_small : (16 : ℚ) * (m : ℚ) ≤ ((2 ^ r : ℕ) : ℚ) := by exact_mod_cast hq
  have hqm_half : ((2 ^ r : ℕ) : ℚ) / 2 ≤ (q : ℚ) * (m : ℚ) := by linarith
  have hgap_nonneg : (0 : ℚ) ≤ dinurGap := dinurGap_pos.le
  have h4 : (dinurGap / 2) * ((2 ^ r : ℕ) : ℚ) ≤ (q : ℚ) * (dinurGap * (m : ℚ)) := by
    have := mul_le_mul_of_nonneg_left hqm_half hgap_nonneg
    linarith
  linarith

private theorem card_prod_blocks {R r : ℕ} (hr_pos : 0 < r) (P : (Fin r → Bool) → Bool) :
    Set.ncard {rand : Fin (R * r) → Bool |
      (List.finRange R).all (fun b =>
        P (fun j : Fin r => rand ⟨b.val * r + j.val, by
          have hb := b.isLt; have hj := j.isLt
          have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r hb
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩)) = true} =
      ((Finset.univ.filter fun s : Fin r → Bool => P s = true).card) ^ R := by
  rw [Set.ncard_eq_toFinset_card']
  let S : Finset (Fin r → Bool) := Finset.univ.filter fun s : Fin r → Bool => P s = true
  have hcardS : Fintype.card (Fin R → {s : Fin r → Bool // s ∈ S}) = S.card ^ R := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [← hcardS, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (rand : Fin (R * r) → Bool) hrand => fun b : Fin R =>
      (⟨fun j : Fin r => rand ⟨b.val * r + j.val, by
          have hb := b.isLt; have hj := j.isLt
          have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r hb
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩, by
        simp only [Set.mem_toFinset, Set.mem_ofPred_eq, List.all_eq_true] at hrand
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hrand b (List.mem_finRange b)⟩ : {s : Fin r → Bool // s ∈ S}))
    (fun _ _ => Finset.mem_univ _)
    (fun r1 _ r2 _ heq => by
      funext k
      have hdiv_lt : k.val / r < R := (Nat.div_lt_iff_lt_mul hr_pos).mpr k.isLt
      have hmod_lt : k.val % r < r := Nat.mod_lt k.val hr_pos
      have hb := congrFun (congrArg Subtype.val (congrFun heq ⟨k.val / r, hdiv_lt⟩))
        ⟨k.val % r, hmod_lt⟩
      have hidx : (k.val / r) * r + k.val % r = k.val := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      have hfin : (⟨(k.val / r) * r + k.val % r, by
        have h1 : (k.val / r + 1) * r ≤ R * r := Nat.mul_le_mul_right r hdiv_lt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (R * r)) = k := Fin.ext hidx
      simpa [hfin] using hb)
    (fun f _ => by
      let rand : Fin (R * r) → Bool := fun k =>
        (f ⟨k.val / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr k.isLt⟩).1
          ⟨k.val % r, Nat.mod_lt k.val hr_pos⟩
      have hslice : ∀ (b : Fin R) (j : Fin r),
          rand ⟨b.val * r + j.val, by
            have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r b.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ = (f b).1 j := by
        intro b j
        have hd : (b.val * r + j.val) / r = b.val := by
          rw [Nat.mul_comm b.val r, Nat.mul_add_div hr_pos, Nat.div_eq_of_lt j.isLt,
            Nat.add_zero]
        have hm : (b.val * r + j.val) % r = j.val := by
          rw [Nat.mul_comm b.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        simp only [rand]
        have hb_eq : (⟨(b.val * r + j.val) / r, (Nat.div_lt_iff_lt_mul hr_pos).mpr
            (by have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r b.isLt
                rw [Nat.add_mul, Nat.one_mul] at h1; omega)⟩ : Fin R) = b := Fin.ext hd
        have hj_eq : (⟨(b.val * r + j.val) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = j :=
          Fin.ext hm
        rw [hb_eq, hj_eq]
      refine ⟨rand, ?_, ?_⟩
      · simp only [Set.mem_toFinset, Set.mem_ofPred_eq, List.all_eq_true]
        intro b _
        have hf_eq : (fun j : Fin r => rand ⟨b.val * r + j.val, by
            have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r b.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) = (f b).1 :=
          funext (hslice b)
        rw [hf_eq]
        have hmem := (f b).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
      · funext b
        apply Subtype.ext
        funext j
        exact hslice b j)

private theorem block_slice_ofFn {R r : ℕ} (rand : Fin (R * r) → Bool) (b : Fin R) :
    ((List.ofFn rand).drop (b.val * r)).take r =
      List.ofFn (fun j : Fin r => rand ⟨b.val * r + j.val, by
        have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r b.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) := by
  have h1 : (b.val + 1) * r ≤ R * r := Nat.mul_le_mul_right r b.isLt
  rw [Nat.add_mul, Nat.one_mul] at h1
  apply List.ext_getElem (by simp; omega)
  intro i hi1 hi2
  simp [List.getElem_take, List.getElem_drop]

private def pack4Bits (b0 b1 b2 b3 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

private theorem pack4Bits_lt_16 (b0 b1 b2 b3 : Bool) : pack4Bits b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack4Bits_testBit (x : Fin 16) :
    pack4Bits (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 2) (x.val.testBit 3) = x.val := by
  fin_cases x <;> decide

private theorem isPolyTime_pack4Bits :
    IsPolyTime (fun bs : List Bool =>
      pack4Bits (bs.getD 0 false) (bs.getD 1 false) (bs.getD 2 false) (bs.getD 3 false)) := by
  have hbit : ∀ k w : ℕ, IsPolyTime (fun bs : List Bool => if bs.getD k false then w else 0) :=
    fun k w => isPolyTime_ite
      ((isPolyTime_pair isPolyTime_id (isPolyTime_const (k, false))).comp isPolyTime_getD)
      (isPolyTime_const w) (isPolyTime_const (0 : ℕ))
  exact (isPolyTime_pair
    ((isPolyTime_pair
      ((isPolyTime_pair (hbit 0 1) (hbit 1 2)).comp isPolyTime_natAdd)
      (hbit 2 4)).comp isPolyTime_natAdd)
    (hbit 3 8)).comp isPolyTime_natAdd

private theorem col3Dec_nil : col3Dec [] = false := by
  simp only [col3Dec, decide_eq_false_iff_not]
  rintro ⟨n, es, henc, _, _⟩
  have hlen := congrArg List.length henc
  simp [encodeE] at hlen

private theorem exists_dinur_params :
    ∃ t R : ℕ, ampMinT ≤ t ∧
      2 ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ)) ∧
      4 ≤ (R : ℚ) * dinurGap := by
  have hc_pos : (0 : ℚ) < alphabetReduceSoundLoss * ampConst E0 :=
    mul_pos alphabetReduceSoundLoss_pos (ampConst_pos E0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (alphabetReduceSoundLoss * ampConst E0))
  obtain ⟨R, hR⟩ := exists_nat_gt (4 / dinurGap)
  refine ⟨max ampMinT (N ^ 2), R, le_max_left _ _, ?_, ?_⟩
  · have hsqrt : N ≤ Nat.sqrt (max ampMinT (N ^ 2)) :=
      Nat.le_sqrt.mpr (by rw [← sq]; exact le_max_right ampMinT (N ^ 2))
    have hsqrtQ : (N : ℚ) ≤ (Nat.sqrt (max ampMinT (N ^ 2)) : ℚ) := by exact_mod_cast hsqrt
    have h2 : 2 ≤ (alphabetReduceSoundLoss * ampConst E0) * (N : ℚ) := by
      have := (div_lt_iff₀ hc_pos).mp hN
      linarith
    have h3 : (alphabetReduceSoundLoss * ampConst E0) * (N : ℚ) ≤
        (alphabetReduceSoundLoss * ampConst E0) * (Nat.sqrt (max ampMinT (N ^ 2)) : ℚ) :=
      mul_le_mul_of_nonneg_left hsqrtQ hc_pos.le
    linarith
  · have := (div_lt_iff₀ dinurGap_pos).mp hR
    linarith

private theorem unsatCount_eq_filter_range (C : RawCSP16) (σ : ℕ → Fin 16) :
    ((List.range C.edges.length).filter fun i =>
        !(C.edges.getD i ⟨0, 0, fun _ _ => true⟩).sat σ).length =
      C.unsatCount σ := by
  simp only [RawCSP16.unsatCount]
  have hmap : C.edges = (List.range C.edges.length).map fun i =>
      C.edges.getD i ⟨0, 0, fun _ _ => true⟩ := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem _ _ hi1).symm
  conv_rhs => rw [hmap, List.filter_map, List.length_map]
  rfl

/-- **`col3Dec` belongs to `PCP(O(log n), O(1))`.** -/
public theorem col3Dec_mem_pcp :
    ∃ c q : ℕ, col3Dec ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q) := by
  obtain ⟨t, R, ht, hamp, hR⟩ := exists_dinur_params
  set M := dinurEdgeMult t
  set d := M.size + 1
  set c1 := (16 * M).size + 2 * d
  refine ⟨R * c1, 8 * R, ?_⟩
  let rLen (x : List Bool) : ℕ := c1 * Nat.log 2 (x.length + 1)
  let blockEdge (x rand : List Bool) (b : Fin R) : Edge16Enc :=
    let G := dinurFinalCSPEnc t x
    let blk := (rand.drop (b.val * rLen x)).take (rLen x)
    let idx := bitsToNat blk % G.2.length
    G.2.getD idx (((0, 0), pred16True))
  let queries (p : List Bool × List Bool) : List ℕ :=
    if p.1.isEmpty then []
    else
      (List.finRange R).flatMap fun b =>
        let e := blockEdge p.1 p.2 b
        let u := e.1.1
        let v := e.1.2
        [4 * u, 4 * u + 1, 4 * u + 2, 4 * u + 3, 4 * v, 4 * v + 1, 4 * v + 2, 4 * v + 3]
  let dec (p : List Bool × List Bool × List Bool) : Bool :=
    if p.1.isEmpty then false
    else
      (List.finRange R).foldr (fun b acc =>
        let e := blockEdge p.1 p.2.1 b
        let slice := (p.2.2.drop (8 * b.val)).take 8
        let valU := pack4Bits (slice.getD 0 false) (slice.getD 1 false)
          (slice.getD 2 false) (slice.getD 3 false)
        let valV := pack4Bits (slice.getD 4 false) (slice.getD 5 false)
          (slice.getD 6 false) (slice.getD 7 false)
        e.2.getD (16 * valU + valV) false && acc) true
  have hrLen_pt : IsPolyTime rLen :=
    (isPolyTime_pair (isPolyTime_const c1)
      (((isPolyTime_pair isPolyTime_length (isPolyTime_const (1 : ℕ))).comp isPolyTime_natAdd).comp
        isPolyTime_natLog2)).comp isPolyTime_natMul
  have hblockEdge_pt : ∀ b : Fin R,
      IsPolyTime (fun p : List Bool × List Bool => blockEdge p.1 p.2 b) := fun b => by
    have hG : IsPolyTime (fun p : List Bool × List Bool => dinurFinalCSPEnc t p.1) :=
      isPolyTime_fst.comp (isPolyTime_dinurFinalCSPEnc t)
    have hr : IsPolyTime (fun p : List Bool × List Bool => rLen p.1) := isPolyTime_fst.comp hrLen_pt
    have hblk : IsPolyTime (fun p : List Bool × List Bool =>
        (p.2.drop (b.val * rLen p.1)).take (rLen p.1)) :=
      (isPolyTime_pair hr
        ((isPolyTime_pair ((isPolyTime_pair (isPolyTime_const b.val) hr).comp isPolyTime_natMul)
          isPolyTime_snd).comp isPolyTime_drop)).comp isPolyTime_take
    have hidx : IsPolyTime (fun p : List Bool × List Bool =>
        bitsToNat ((p.2.drop (b.val * rLen p.1)).take (rLen p.1)) %
          (dinurFinalCSPEnc t p.1).2.length) :=
      (isPolyTime_pair (hblk.comp isPolyTime_bitsToNat)
        ((hG.comp isPolyTime_snd).comp isPolyTime_length)).comp isPolyTime_natMod
    exact (isPolyTime_pair (hG.comp isPolyTime_snd)
      (isPolyTime_pair hidx (isPolyTime_const (((0 : ℕ), (0 : ℕ)), pred16True)))).comp
      isPolyTime_getD
  have hq_pt : IsPolyTime queries := by
    have hcons : ∀ {α : Type} [BitstringEncoding α] {a : List Bool × List Bool → α}
        {l : List Bool × List Bool → List α},
        IsPolyTime a → IsPolyTime l → IsPolyTime (fun p => a p :: l p) :=
      fun ha hl => (isPolyTime_pair ha hl).comp isPolyTime_cons
    have hmul4 : ∀ {f : List Bool × List Bool → ℕ}, IsPolyTime f →
        IsPolyTime (fun p => 4 * f p) := fun hf =>
      (isPolyTime_pair (isPolyTime_const (4 : ℕ)) hf).comp isPolyTime_natMul
    have haddC : ∀ {f : List Bool × List Bool → ℕ} (k : ℕ), IsPolyTime f →
        IsPolyTime (fun p => f p + k) := fun k hf =>
      (isPolyTime_pair hf (isPolyTime_const k)).comp isPolyTime_natAdd
    have hbody : IsPolyTime (fun p : List Bool × List Bool =>
        (List.finRange R).flatMap fun b =>
          let e := blockEdge p.1 p.2 b
          let u := e.1.1
          let v := e.1.2
          [4 * u, 4 * u + 1, 4 * u + 2, 4 * u + 3, 4 * v, 4 * v + 1, 4 * v + 2, 4 * v + 3]) :=
      isPolyTime_flatMap_const (List.finRange R) fun b _ =>
        have hu := ((hblockEdge_pt b).comp isPolyTime_fst).comp isPolyTime_fst
        have hv := ((hblockEdge_pt b).comp isPolyTime_fst).comp isPolyTime_snd
        hcons (hmul4 hu) (hcons (haddC 1 (hmul4 hu)) (hcons (haddC 2 (hmul4 hu))
          (hcons (haddC 3 (hmul4 hu)) (hcons (hmul4 hv) (hcons (haddC 1 (hmul4 hv))
            (hcons (haddC 2 (hmul4 hv)) (hcons (haddC 3 (hmul4 hv))
              (isPolyTime_const ([] : List ℕ)))))))))
    exact isPolyTime_ite (isPolyTime_fst.comp isPolyTime_isEmpty)
      (isPolyTime_const ([] : List ℕ)) hbody
  have hd_pt : IsPolyTime dec := by
    have hbody : IsPolyTime (fun p : List Bool × List Bool × List Bool =>
        (List.finRange R).foldr (fun b acc =>
          let e := blockEdge p.1 p.2.1 b
          let slice := (p.2.2.drop (8 * b.val)).take 8
          let valU := pack4Bits (slice.getD 0 false) (slice.getD 1 false)
            (slice.getD 2 false) (slice.getD 3 false)
          let valV := pack4Bits (slice.getD 4 false) (slice.getD 5 false)
            (slice.getD 6 false) (slice.getD 7 false)
          e.2.getD (16 * valU + valV) false && acc) true) :=
      isPolyTime_foldr_const (List.finRange R) (isPolyTime_const true) fun b _ => by
        have he : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × Bool =>
            blockEdge q.1.1 q.1.2.1 b) :=
          (isPolyTime_pair (isPolyTime_fst.comp isPolyTime_fst)
            ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_fst)).comp (hblockEdge_pt b)
        have hslice : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × Bool =>
            (q.1.2.2.drop (8 * b.val)).take 8) :=
          (isPolyTime_pair (isPolyTime_const (8 : ℕ))
            ((isPolyTime_pair (isPolyTime_const (8 * b.val))
              ((isPolyTime_fst.comp isPolyTime_snd).comp isPolyTime_snd)).comp
              isPolyTime_drop)).comp isPolyTime_take
        have hvalU : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × Bool =>
            let slice := (q.1.2.2.drop (8 * b.val)).take 8
            pack4Bits (slice.getD 0 false) (slice.getD 1 false)
              (slice.getD 2 false) (slice.getD 3 false)) :=
          hslice.comp isPolyTime_pack4Bits
        have hvalV_raw :=
          ((isPolyTime_pair (isPolyTime_const (4 : ℕ)) hslice).comp isPolyTime_drop).comp
            isPolyTime_pack4Bits
        have hvalV_eq : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × Bool =>
            let slice := (q.1.2.2.drop (8 * b.val)).take 8
            pack4Bits (slice.getD 4 false) (slice.getD 5 false)
              (slice.getD 6 false) (slice.getD 7 false)) := by
          refine isPolyTime_of_eq hvalV_raw fun q => ?_
          have hd : ∀ (l : List Bool) (k : ℕ), (l.drop 4).getD k false = l.getD (4 + k) false := by
            intro l k
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          simp only [Function.comp_apply, hd]
        have hidx16 : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × Bool =>
            let slice := (q.1.2.2.drop (8 * b.val)).take 8
            16 * pack4Bits (slice.getD 0 false) (slice.getD 1 false)
                (slice.getD 2 false) (slice.getD 3 false) +
              pack4Bits (slice.getD 4 false) (slice.getD 5 false)
                (slice.getD 6 false) (slice.getD 7 false)) :=
          (isPolyTime_pair
            ((isPolyTime_pair (isPolyTime_const (16 : ℕ)) hvalU).comp isPolyTime_natMul)
            hvalV_eq).comp isPolyTime_natAdd
        have hbit : IsPolyTime (fun q : (List Bool × List Bool × List Bool) × Bool =>
            let e := blockEdge q.1.1 q.1.2.1 b
            let slice := (q.1.2.2.drop (8 * b.val)).take 8
            let valU := pack4Bits (slice.getD 0 false) (slice.getD 1 false)
              (slice.getD 2 false) (slice.getD 3 false)
            let valV := pack4Bits (slice.getD 4 false) (slice.getD 5 false)
              (slice.getD 6 false) (slice.getD 7 false)
            e.2.getD (16 * valU + valV) false) :=
          (isPolyTime_pair (he.comp isPolyTime_snd)
            (isPolyTime_pair hidx16 (isPolyTime_const false))).comp isPolyTime_getD
        exact (isPolyTime_pair hbit isPolyTime_snd).comp isPolyTime_and
    exact isPolyTime_ite (isPolyTime_fst.comp isPolyTime_isEmpty)
      (isPolyTime_const false) hbody
  refine ⟨queries, dec, hq_pt, hd_pt, ?_, ?_⟩
  · intro x rand
    simp only [queries]
    cases x.isEmpty with
    | true => simp
    | false =>
        simp only [Bool.false_eq_true, ite_false]
        have hfl : ∀ {α : Type} (l : List α) (f : α → List ℕ),
            (∀ a ∈ l, (f a).length = 8) → (l.flatMap f).length = 8 * l.length := by
          intro α l f hf
          induction l with
          | nil => simp
          | cons a tl ih =>
              simp only [List.flatMap_cons, List.length_append, hf a List.mem_cons_self,
                ih (fun y hy => hf y (List.mem_cons_of_mem a hy)), List.length_cons]
              omega
        rw [hfl _ _ (fun _ _ => rfl), List.length_finRange]
  · intro x
    cases x with
    | nil =>
        constructor
        · intro h; simp [col3Dec_nil] at h
        · intro _ proof
          have hempty : {rand : Fin (R * c1 * Nat.log 2 (([]: List Bool).length + 1)) → Bool |
              dec ([], List.ofFn rand, (queries ([], List.ofFn rand)).map proof) = true} = ∅ := by
            ext rand; simp [dec]
          rw [hempty, Set.ncard_empty]
          exact Nat.zero_le _
    | cons xb xs =>
        set x := xb :: xs
        have hxne : x.isEmpty = false := rfl
        have hlog_pos : 1 ≤ Nat.log 2 (x.length + 1) :=
          Nat.le_log_of_pow_le (by omega) (by simp [x])
        obtain ⟨hfin_wf, hfin_pos, hfin_le, hfin_comp, hfin_sound⟩ :=
          dinurFinalCSP_properties t x ht hamp
        have hdec_fin : decodeCSP16 (dinurFinalCSPEnc t x) = dinurFinalCSP t x :=
          decodeCSP16_dinurFinalCSPEnc t x
        set Genc := dinurFinalCSPEnc t x
        set G := dinurFinalCSP t x
        have hm_eq : Genc.2.length = G.edges.length := by
          have := congrArg (fun C => C.edges.length) hdec_fin
          simpa [Genc, G, decodeCSP16] using this
        have hm_pos : 0 < Genc.2.length := hm_eq.symm ▸ hfin_pos
        -- Show `16 * Genc.2.length ≤ 2 ^ (rLen x)`
        have h16m : 16 * Genc.2.length ≤ 2 ^ rLen x := by
          have h1 : x.length + 1 < 2 ^ (Nat.log 2 (x.length + 1) + 1) :=
            Nat.lt_pow_succ_log_self (by omega) (x.length + 1)
          have h2 : x.length + 1 ≤ 2 ^ (2 * Nat.log 2 (x.length + 1)) :=
            h1.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
          have h3 : (x.length + 1) ^ d ≤ 2 ^ (2 * d * Nat.log 2 (x.length + 1)) := by
            calc (x.length + 1) ^ d
                ≤ (2 ^ (2 * Nat.log 2 (x.length + 1))) ^ d := Nat.pow_le_pow_left h2 d
              _ = 2 ^ (2 * d * Nat.log 2 (x.length + 1)) := by rw [← Nat.pow_mul]; congr 1; ring
          have h4 : 16 * M ≤ 2 ^ ((16 * M).size * Nat.log 2 (x.length + 1)) :=
            (Nat.lt_size_self (16 * M)).le.trans
              (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hlog_pos))
          have hfin_le' : Genc.2.length ≤ M * (x.length + 1) ^ d := by
            rw [hm_eq]; exact hfin_le
          calc 16 * Genc.2.length
              ≤ 16 * (M * (x.length + 1) ^ d) := Nat.mul_le_mul_left 16 hfin_le'
            _ = (16 * M) * (x.length + 1) ^ d := by ring
            _ ≤ 2 ^ ((16 * M).size * Nat.log 2 (x.length + 1)) *
                  2 ^ (2 * d * Nat.log 2 (x.length + 1)) := Nat.mul_le_mul h4 h3
            _ = 2 ^ rLen x := by
                  rw [← Nat.pow_add]; congr 1; simp only [rLen, c1]; ring
        -- Helper relating `dec` on `proof` to evaluating every block's edge on the decoded `Fin 16`
        -- assignment `σOf proof`.
        let σOf (proof : ℕ → Bool) (v : ℕ) : Fin 16 :=
          ⟨pack4Bits (proof (4 * v)) (proof (4 * v + 1)) (proof (4 * v + 2)) (proof (4 * v + 3)),
            pack4Bits_lt_16 _ _ _ _⟩
        have hdec_equiv : ∀ (proof : ℕ → Bool) (rand : Fin (R * rLen x) → Bool),
            dec (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) =
              (List.finRange R).all fun b =>
                let blk := List.ofFn fun j : Fin (rLen x) => rand ⟨b.val * rLen x + j.val, by
                  have h1 : (b.val + 1) * rLen x ≤ R * rLen x :=
                    Nat.mul_le_mul_right (rLen x) b.isLt
                  rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
                let idx := bitsToNat blk % G.edges.length
                (G.edges.getD idx ⟨0, 0, fun _ _ => true⟩).sat (σOf proof) := by
          intro proof rand
          have hslice_q : ∀ b : Fin R,
              (((queries (x, List.ofFn rand)).map proof).drop (8 * b.val)).take 8 =
                let e := blockEdge x (List.ofFn rand) b
                [proof (4 * e.1.1), proof (4 * e.1.1 + 1), proof (4 * e.1.1 + 2),
                  proof (4 * e.1.1 + 3), proof (4 * e.1.2), proof (4 * e.1.2 + 1),
                  proof (4 * e.1.2 + 2), proof (4 * e.1.2 + 3)] := by
            intro b
            have hflat : ∀ (k : ℕ) (f : Fin k → List Bool) (j : Fin k),
                (∀ i, (f i).length = 8) →
                (((List.finRange k).flatMap f).drop (8 * j.val)).take 8 = f j := by
              intro k f j hf
              have hlen_all : ((List.finRange k).flatMap f).length = 8 * k := by
                have hfl : ∀ {α : Type} (l : List α) (g : α → List Bool),
                    (∀ a ∈ l, (g a).length = 8) → (l.flatMap g).length = 8 * l.length := by
                  intro α l g hg
                  induction l with
                  | nil => simp
                  | cons a tl ih =>
                      simp only [List.flatMap_cons, List.length_append, hg a List.mem_cons_self,
                        ih (fun y hy => hg y (List.mem_cons_of_mem a hy)), List.length_cons]
                      omega
                rw [hfl _ _ (fun a _ => hf a), List.length_finRange]
              have hsplit : List.finRange k =
                  (List.finRange k).take j.val ++ [j] ++ (List.finRange k).drop (j.val + 1) := by
                have hlt : j.val < (List.finRange k).length := by simp [j.isLt]
                have h1 := List.take_append_drop j.val (List.finRange k)
                have h2 : (List.finRange k).drop j.val =
                    j :: (List.finRange k).drop (j.val + 1) := by
                  rw [List.drop_eq_getElem_cons hlt, List.getElem_finRange]
                  rfl
                calc List.finRange k
                    = (List.finRange k).take j.val ++ (List.finRange k).drop j.val := h1.symm
                  _ = (List.finRange k).take j.val ++
                        (j :: (List.finRange k).drop (j.val + 1)) := by
                      rw [h2]
                  _ = (List.finRange k).take j.val ++ [j] ++
                        (List.finRange k).drop (j.val + 1) := by
                      simp [List.append_assoc]
              have hpre_len : (((List.finRange k).take j.val).flatMap f).length = 8 * j.val := by
                have hfl : ∀ {α : Type} (l : List α) (g : α → List Bool),
                    (∀ a ∈ l, (g a).length = 8) → (l.flatMap g).length = 8 * l.length := by
                  intro α l g hg
                  induction l with
                  | nil => simp
                  | cons a tl ih =>
                      simp only [List.flatMap_cons, List.length_append, hg a List.mem_cons_self,
                        ih (fun y hy => hg y (List.mem_cons_of_mem a hy)), List.length_cons]
                      omega
                rw [hfl _ _ (fun a _ => hf a), List.length_take, List.length_finRange,
                  Nat.min_eq_left j.isLt.le]
              conv_lhs => rw [hsplit]
              rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
                List.append_assoc, List.drop_left' hpre_len, List.take_left' (hf j)]
            simp only [queries, hxne, Bool.false_eq_true, ite_false, List.map_flatMap]
            exact hflat R (fun b =>
              (let e := blockEdge x (List.ofFn rand) b
               [4 * e.1.1, 4 * e.1.1 + 1, 4 * e.1.1 + 2, 4 * e.1.1 + 3,
                4 * e.1.2, 4 * e.1.2 + 1, 4 * e.1.2 + 2, 4 * e.1.2 + 3]).map proof) b
              (fun _ => rfl)
          have hfold_all : ∀ (bs : List (Fin R)) (P : Fin R → Bool),
              bs.foldr (fun b acc => P b && acc) true = bs.all P := by
            intro bs P
            induction bs with
            | nil => rfl
            | cons b tl ih => simp [ih]
          have hall_congr : ∀ {α : Type} (l : List α) (f g : α → Bool),
              (∀ a ∈ l, f a = g a) → l.all f = l.all g := by
            intro α l f g hfg
            induction l with
            | nil => rfl
            | cons a tl ih =>
                simp only [List.all_cons, hfg a List.mem_cons_self,
                  ih (fun y hy => hfg y (List.mem_cons_of_mem a hy))]
          simp only [dec, hxne, Bool.false_eq_true, ite_false, hfold_all]
          refine hall_congr _ _ _ fun b _ => ?_
          rw [hslice_q b]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          have hGenc_def : dinurFinalCSPEnc t x = Genc := rfl
          have hbe : blockEdge x (List.ofFn rand) b =
              Genc.2.getD (bitsToNat (List.ofFn fun j : Fin (rLen x) =>
                rand ⟨b.val * rLen x + j.val, by
                  have h1 : (b.val + 1) * rLen x ≤ R * rLen x :=
                    Nat.mul_le_mul_right (rLen x) b.isLt
                  rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) % G.edges.length)
                (((0, 0), pred16True)) := by
            simp only [blockEdge, hGenc_def, block_slice_ofFn, hm_eq]
          rw [hbe]
          set blk := List.ofFn fun j : Fin (rLen x) => rand ⟨b.val * rLen x + j.val, by
            have h1 : (b.val + 1) * rLen x ≤ R * rLen x := Nat.mul_le_mul_right (rLen x) b.isLt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
          set idx := bitsToNat blk % G.edges.length
          have hidx_lt : idx < Genc.2.length := hm_eq.symm ▸ Nat.mod_lt _ hfin_pos
          have hedge : G.edges.getD idx ⟨0, 0, fun _ _ => true⟩ =
              decodeEdge16 (Genc.2.getD idx (((0, 0), pred16True))) := by
            have hG_edges : G.edges = Genc.2.map decodeEdge16 := by
              rw [← hdec_fin]; rfl
            rw [hG_edges, List.getD_eq_getElem _ _ (by simpa using hidx_lt),
              List.getElem_map, List.getD_eq_getElem _ _ hidx_lt]
          rw [hedge]
          generalize Genc.2.getD idx (((0, 0), pred16True)) = e
          rfl
        have hmul_assoc : R * c1 * Nat.log 2 (x.length + 1) = R * rLen x := by
          simp only [rLen, Nat.mul_assoc]
        constructor
        · intro htrue
          obtain ⟨σ, hσ⟩ := hfin_comp htrue
          have hall_sat : ∀ e ∈ G.edges, e.sat σ = true := by
            simp only [RawCSP16.unsatCount, List.length_eq_zero_iff, List.filter_eq_nil_iff,
              Bool.not_eq_true', Bool.eq_false_iff, not_not] at hσ
            exact hσ
          let proof : ℕ → Bool := fun k => (σ (k / 4)).val.testBit (k % 4)
          have hσ_eq : σOf proof = σ := by
            funext v
            apply Fin.ext
            simp only [σOf, proof]
            have h0 : (4 * v) / 4 = v ∧ (4 * v) % 4 = 0 := ⟨by omega, by omega⟩
            have h1 : (4 * v + 1) / 4 = v ∧ (4 * v + 1) % 4 = 1 := ⟨by omega, by omega⟩
            have h2 : (4 * v + 2) / 4 = v ∧ (4 * v + 2) % 4 = 2 := ⟨by omega, by omega⟩
            have h3 : (4 * v + 3) / 4 = v ∧ (4 * v + 3) % 4 = 3 := ⟨by omega, by omega⟩
            rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, pack4Bits_testBit]
          refine ⟨proof, ?_⟩
          have huniv : {rand : Fin (R * c1 * Nat.log 2 (x.length + 1)) → Bool |
              dec (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true} =
              Set.univ := by
            ext rand
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            have hcast := hdec_equiv proof (fun k => rand (k.cast hmul_assoc.symm))
            have hof : List.ofFn (fun k => rand (k.cast hmul_assoc.symm)) = List.ofFn rand := by
              apply List.ext_getElem (by simp [hmul_assoc])
              intro i hi1 hi2; simp
            rw [hof] at hcast
            rw [hcast, List.all_eq_true]
            intro b _
            dsimp only
            have hlt : bitsToNat (List.ofFn fun j : Fin (rLen x) =>
                rand ((⟨b.val * rLen x + j.val, by
                  have h1 : (b.val + 1) * rLen x ≤ R * rLen x :=
                    Nat.mul_le_mul_right (rLen x) b.isLt
                  rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩ : Fin (R * rLen x)).cast
                    hmul_assoc.symm)) % G.edges.length < G.edges.length := Nat.mod_lt _ hfin_pos
            rw [List.getD_eq_getElem _ _ hlt, hσ_eq]
            exact hall_sat _ (List.getElem_mem hlt)
          rw [huniv, Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card,
            Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
          omega
        · intro hfalse proof
          have hunsat := hfin_sound hfalse (σOf proof)
          have hne_G : G.edges.isEmpty = false := by
            cases h : G.edges with
            | nil => simp [h] at hfin_pos
            | cons _ _ => rfl
          rw [RawCSP16.unsatFracOf, hne_G] at hunsat
          simp only [Bool.false_eq_true, ite_false] at hunsat
          have hmQ_pos : (0 : ℚ) < (G.edges.length : ℚ) := Nat.cast_pos.mpr hfin_pos
          have hunsat_mul : dinurGap * (G.edges.length : ℚ) ≤ (G.unsatCount (σOf proof) : ℚ) := by
            have := (le_div_iff₀ hmQ_pos).mp hunsat
            linarith
          let good (i : ℕ) : Bool := (G.edges.getD i ⟨0, 0, fun _ _ => true⟩).sat (σOf proof)
          have hunsat_range : ((List.range G.edges.length).filter fun i => !good i).length =
              G.unsatCount (σOf proof) := unsatCount_eq_filter_range G (σOf proof)
          have h16m' : 16 * G.edges.length ≤ 2 ^ rLen x := by rwa [← hm_eq]
          have hunsat_q : dinurGap * (G.edges.length : ℚ) ≤
              (((List.range G.edges.length).filter fun i => !good i).length : ℚ) := by
            rw [hunsat_range]; exact hunsat_mul
          have hsingle := card_singleBlock_acc hfin_pos h16m' good hunsat_q
          set acc1 := (Finset.univ.filter fun s : Fin (rLen x) → Bool =>
            good (bitsToNat (List.ofFn s) % G.edges.length) = true).card
          have hrLen_pos : 0 < rLen x := Nat.mul_pos (by omega) hlog_pos
          have hncard : Set.ncard {rand : Fin (R * c1 * Nat.log 2 (x.length + 1)) → Bool |
              dec (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true} =
              acc1 ^ R := by
            have heq_set : Set.ncard {rand : Fin (R * c1 * Nat.log 2 (x.length + 1)) → Bool |
                dec (x, List.ofFn rand, (queries (x, List.ofFn rand)).map proof) = true} =
                Set.ncard {rand : Fin (R * rLen x) → Bool |
                  (List.finRange R).all (fun b =>
                    good (bitsToNat (List.ofFn fun j : Fin (rLen x) =>
                      rand ⟨b.val * rLen x + j.val, by
                        have h1 : (b.val + 1) * rLen x ≤ R * rLen x :=
                          Nat.mul_le_mul_right (rLen x) b.isLt
                        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩) % G.edges.length)) =
                    true} := by
              rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
              refine Finset.card_bij
                (fun rand _ => fun k : Fin (R * rLen x) => rand (k.cast hmul_assoc.symm))
                (fun rand hrand => ?_) (fun r1 _ r2 _ h => ?_) (fun rand hrand => ?_)
              · simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hrand ⊢
                have hcast := hdec_equiv proof (fun k => rand (k.cast hmul_assoc.symm))
                have hof : List.ofFn (fun k => rand (k.cast hmul_assoc.symm)) = List.ofFn rand := by
                  apply List.ext_getElem (by simp [hmul_assoc]); intro i _ _; simp
                rw [hof] at hcast
                rwa [← hcast]
              · funext k
                have := congrFun h (k.cast hmul_assoc)
                simpa using this
              · refine ⟨fun k => rand (k.cast hmul_assoc), ?_, by funext k; simp⟩
                simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hrand ⊢
                have hcast := hdec_equiv proof rand
                have hof : List.ofFn (fun k => rand (k.cast hmul_assoc)) = List.ofFn rand := by
                  apply List.ext_getElem (by simp [hmul_assoc]); intro i _ _; simp
                rw [hof]
                rwa [hcast]
            rw [heq_set]
            exact card_prod_blocks hrLen_pos
              (fun s => good (bitsToNat (List.ofFn s) % G.edges.length))
          dsimp only
          rw [hncard, hmul_assoc, Nat.mul_comm R (rLen x), Nat.pow_mul]
          -- From `acc1 ≤ (1 - dinurGap / 2) * 2 ^ rLen x` and Bernoulli,
          -- `3 * acc1 ^ R ≤ (2 ^ rLen x) ^ R`
          have hpowQ : (3 : ℚ) * ((acc1 : ℚ) ^ R) ≤ (((2 ^ rLen x) ^ R : ℕ) : ℚ) := by
            have hhalf_pos : (0 : ℚ) ≤ dinurGap / 2 := by linarith [dinurGap_pos]
            have hhalf_le : dinurGap / 2 ≤ 1 := by linarith [dinurGap_le_one]
            have hbern := bernoulli_inv_rat hhalf_pos hhalf_le R
            have h3_le : (3 : ℚ) ≤ 1 + (R : ℚ) * (dinurGap / 2) := by linarith
            have h1_sub_nn : (0 : ℚ) ≤ (1 - dinurGap / 2) ^ R := pow_nonneg (by linarith) R
            have h3_pow : (3 : ℚ) * (1 - dinurGap / 2) ^ R ≤ 1 := by
              calc (3 : ℚ) * (1 - dinurGap / 2) ^ R
                  ≤ (1 + (R : ℚ) * (dinurGap / 2)) * (1 - dinurGap / 2) ^ R :=
                    mul_le_mul_of_nonneg_right h3_le h1_sub_nn
                _ = (1 - dinurGap / 2) ^ R * (1 + (R : ℚ) * (dinurGap / 2)) := mul_comm _ _
                _ ≤ 1 := hbern
            have hacc_pow : (acc1 : ℚ) ^ R ≤
                (1 - dinurGap / 2) ^ R * (((2 ^ rLen x : ℕ) : ℚ) ^ R) := by
              rw [← mul_pow]
              exact pow_le_pow_left₀ (Nat.cast_nonneg _) hsingle R
            have h2pow_nn : (0 : ℚ) ≤ (((2 ^ rLen x : ℕ) : ℚ) ^ R) := by positivity
            calc (3 : ℚ) * (acc1 : ℚ) ^ R
                ≤ (3 : ℚ) * ((1 - dinurGap / 2) ^ R * (((2 ^ rLen x : ℕ) : ℚ) ^ R)) :=
                  mul_le_mul_of_nonneg_left hacc_pow (by norm_num)
              _ = ((3 : ℚ) * (1 - dinurGap / 2) ^ R) * (((2 ^ rLen x : ℕ) : ℚ) ^ R) := by ring
              _ ≤ 1 * (((2 ^ rLen x : ℕ) : ℚ) ^ R) := mul_le_mul_of_nonneg_right h3_pow h2pow_nn
              _ = (((2 ^ rLen x) ^ R : ℕ) : ℚ) := by push_cast; ring
          exact_mod_cast hpowQ

end Cslib.Complexity.PCPTheorem
