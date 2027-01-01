/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BayesianStackelbergCommitmentDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import Mathlib.Tactic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to Bayesian Stackelberg commitment

The theorem `satDec_polyManyOneRed_bayesianStackelbergCommitment` gives a polynomial-time
many-one reduction from SAT through clique. The game has three follower actions. For a positive
requested clique size, the rewarding action is a best response at a vertex precisely when that
vertex has probability at least the reciprocal of the size and its non-neighbors have
probability zero.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment

open scoped BigOperators
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private abbrev game (k n : ℕ) (e : ℕ → ℕ → Bool) : BayesianStackelbergCommitmentInstance :=
  (n, 3, List.replicate n 1, List.replicate n [(1, 0), (0, 0), (0, 0)],
    (List.range n).map fun v => (List.range n).map fun s =>
      [(0, 0), (1, if s = v then k else 0),
        (if s ≠ v ∧ e v s = false then 1 else 0, 0)], ((k, 0), n))

private theorem game_wellFormed (k n : ℕ) (e : ℕ → ℕ → Bool) (hn : 0 < n) :
    WellFormed (game k n e) := by
  simp [WellFormed, hn]

private theorem game_prior (k n : ℕ) (e : ℕ → ℕ → Bool) (v : Fin n) :
    prior (game k n e) ⟨v, by simp⟩ = 1 / (n : ℝ) := by
  simp [prior, List.getD_eq_getElem?_getD, v.isLt]

private theorem game_leader (k n : ℕ) (e : ℕ → ℕ → Bool) (s : Fin n) (a : Fin 3) :
    leaderUtility (game k n e) s a = if a = 0 then 1 else 0 := by
  fin_cases a <;>
    simp [leaderUtility, game, intVal, List.getD_eq_getElem?_getD,
      s.isLt]

private theorem game_follower (k n : ℕ) (e : ℕ → ℕ → Bool) (v s : Fin n) :
    (followerUtility (game k n e) ⟨v, by simp⟩ s (0 : Fin 3) = 0) ∧
    (followerUtility (game k n e) ⟨v, by simp⟩ s (1 : Fin 3) =
      1 - if s = v then (k : ℝ) else 0) ∧
    (followerUtility (game k n e) ⟨v, by simp⟩ s (2 : Fin 3) =
      if s ≠ v ∧ e v s = false then 1 else 0) := by
  simp [followerUtility, game, intVal, List.getD_eq_getElem?_getD,
    v.isLt, s.isLt, Fin.ext_iff]

private def score (k n : ℕ) (e : ℕ → ℕ → Bool) (p : Fin n → ℝ)
    (v : Fin n) (a : Fin 3) : ℝ :=
  ∑ s, p s * followerUtility (game k n e) ⟨v, by simp⟩ s a

private theorem score_zero (k n : ℕ) (e : ℕ → ℕ → Bool) (p : Fin n → ℝ)
    (v : Fin n) : score k n e p v 0 = 0 := by
  simp [score, (game_follower k n e v _).1]

private theorem score_one (k n : ℕ) (e : ℕ → ℕ → Bool) (p : Fin n → ℝ)
    (v : Fin n) (hp : ∑ s, p s = 1) : score k n e p v 1 = 1 - k * p v := by
  simp only [score, (game_follower k n e v _).2.1, mul_sub, mul_one,
    Finset.sum_sub_distrib, hp, mul_ite, mul_zero]
  simp [mul_comm]

private theorem score_two (k n : ℕ) (e : ℕ → ℕ → Bool) (p : Fin n → ℝ)
    (v : Fin n) : score k n e p v 2 = ∑ s, if s ≠ v ∧ e v s = false then p s else 0 := by
  simp [score, (game_follower k n e v _).2.2]

private theorem rewarding_response (k n : ℕ) (e : ℕ → ℕ → Bool)
    (p : Fin n → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) (v : Fin n) :
    (∀ a, score k n e p v a ≤ score k n e p v 0) ↔
      1 ≤ k * p v ∧ ∀ s, s ≠ v → e v s = false → p s = 0 := by
  rw [score_zero]
  constructor
  · intro h
    refine ⟨by have := h 1; rw [score_one _ _ _ _ _ hs] at this; linarith, ?_⟩
    intro s hne he
    have hu := h 2
    rw [score_two] at hu
    have hl : p s ≤ ∑ j, if j ≠ v ∧ e v j = false then p j else 0 := by
      have := Finset.single_le_sum (f := fun j =>
        if j ≠ v ∧ e v j = false then p j else 0)
        (fun j _ => by split <;> simp_all) (Finset.mem_univ s)
      simpa [hne, he] using this
    exact le_antisymm (hl.trans hu) (hp s)
  · rintro ⟨hv, hz⟩ a
    fin_cases a
    · change score k n e p v 0 ≤ 0
      rw [score_zero]
    · change score k n e p v 1 ≤ 0
      rw [score_one _ _ _ _ _ hs]; linarith
    · change score k n e p v 2 ≤ 0
      rw [score_two]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro s _
      split
      · rename_i h
        exact hz s h.1 h.2
      · rfl

private theorem game_payoff (k n : ℕ) (e : ℕ → ℕ → Bool)
    (p : Fin n → ℝ) (hs : ∑ s, p s = 1) (t : Fin n → Fin 3) :
    (∑ v : Fin n, (1 / (n : ℝ)) * ∑ s, p s * leaderUtility (game k n e) s (t v)) =
      (∑ v : Fin n, if t v = 0 then (1 : ℝ) else 0) / n := by
  simp_rw [game_leader]
  simp only [← Finset.sum_mul, hs, one_mul]
  rw [← Finset.mul_sum]
  ring

private theorem game_feasible (k n : ℕ) (e : ℕ → ℕ → Bool) (hn : 0 < n) :
    BayesianStackelbergCommitmentFeasible (game k n e) ↔
      ∃ p : Fin n → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
        ∃ t : Fin n → Fin 3, (∀ v a, score k n e p v a ≤ score k n e p v (t v)) ∧
          (k : ℝ) ≤ ∑ v, if t v = 0 then (1 : ℝ) else 0 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let reindex : Fin n ≃ Fin (game k n e).2.2.1.length := finCongr (by simp)
  have hu (v : Fin n) : prior (game k n e) (reindex v) = 1 / (n : ℝ) :=
    game_prior k n e v
  have payoff (p : Fin n → ℝ) (hs : ∑ s, p s = 1)
      (t : Fin (game k n e).2.2.1.length → Fin 3) :
      (∑ v, prior (game k n e) v * ∑ s, p s * leaderUtility (game k n e) s (t v)) =
        (∑ v : Fin n, if t (reindex v) = 0 then (1 : ℝ) else 0) / n := by
    rw [← Equiv.sum_comp reindex]
    simp_rw [hu]
    exact game_payoff k n e p hs (fun v => t (reindex v))
  have payoff_iff (p : Fin n → ℝ) (hs : ∑ s, p s = 1)
      (t : Fin (game k n e).2.2.1.length → Fin 3) :
      (threshold (game k n e) ≤
        ∑ v, prior (game k n e) v * ∑ s, p s * leaderUtility (game k n e) s (t v)) ↔
        (k : ℝ) ≤ ∑ v : Fin n, if t (reindex v) = 0 then (1 : ℝ) else 0 := by
    rw [payoff p hs t]
    simpa [threshold, intVal] using
      (div_le_div_iff_of_pos_right hnR : (k : ℝ) / n ≤
        (∑ v : Fin n, if t (reindex v) = 0 then (1 : ℝ) else 0) / n ↔ _)
  constructor
  · rintro ⟨p, hp, hs, t, ht, hpay⟩
    refine ⟨p, hp, hs, fun v => t (reindex v), ?_, (payoff_iff p hs t).mp hpay⟩
    exact fun v a => ht (reindex v) a
  · rintro ⟨p, hp, hs, t, ht, hcount⟩
    let response : Fin (game k n e).2.2.1.length → Fin 3 := fun v => t (reindex.symm v)
    refine ⟨p, hp, hs, response, ?_, (payoff_iff p hs response).mpr ?_⟩
    · intro v a
      obtain ⟨w, rfl⟩ := reindex.surjective v
      change score k n e p w a ≤ score k n e p w (response (reindex w))
      simpa only [response, Equiv.symm_apply_apply] using ht w a
    · simpa only [response, Equiv.symm_apply_apply] using hcount

private theorem game_clique_iff (k n : ℕ) (e : ℕ → ℕ → Bool)
    (hk : 0 < k) (hn : 0 < n) :
    BayesianStackelbergCommitmentFeasible (game k n e) ↔
      ∃ C : Finset (Fin n), C.card = k ∧
        ∀ v ∈ C, ∀ w ∈ C, v ≠ w → e v w = true := by
  classical
  rw [game_feasible _ _ _ hn]
  constructor
  · rintro ⟨p, hp, hs, t, ht, hc⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v => t v = 0
    have hS : k ≤ S.card := by
      have he : (∑ v : Fin n, if t v = 0 then (1 : ℝ) else 0) = S.card := by
        simp [S]
      rw [he] at hc
      exact_mod_cast hc
    have good (v : Fin n) (hv : v ∈ S) :
        1 ≤ k * p v ∧ ∀ w, w ≠ v → e v w = false → p w = 0 := by
      have hz : t v = 0 := (Finset.mem_filter.mp hv).2
      apply (rewarding_response k n e p hp hs v).mp
      intro a
      simpa [hz] using ht v a
    obtain ⟨C, hCS, hcard⟩ := Finset.exists_subset_card_eq hS
    refine ⟨C, hcard, ?_⟩
    intro v hv w hw hne
    cases he : e v w with
    | true => rfl
    | false =>
      have hz := (good v (hCS hv)).2 w hne.symm he
      have hb := (good w (hCS hw)).1
      norm_num [hz] at hb
  · rintro ⟨C, hC, he⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    let p : Fin n → ℝ := fun v => if v ∈ C then 1 / (k : ℝ) else 0
    have hp (v : Fin n) : 0 ≤ p v := by
      dsimp [p]
      split <;> positivity
    have hs : ∑ v, p v = 1 := by
      simp [p, hC, hkR.ne']
    have good (v : Fin n) (hv : v ∈ C) : ∀ a, score k n e p v a ≤ score k n e p v 0 := by
      apply (rewarding_response k n e p hp hs v).mpr
      constructor
      · simp [p, hv, hkR.ne']
      · intro w hne hw
        have hnot : w ∉ C := by
          intro hc
          have := he v hv w hc hne.symm
          simp [hw] at this
        simp [p, hnot]
    have maxima (v : Fin n) : ∃ a, ∀ b, score k n e p v b ≤ score k n e p v a := by
      obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (score k n e p v)
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3)).Nonempty)
      exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
    choose a ha using maxima
    let t : Fin n → Fin 3 := fun v => if v ∈ C then 0 else a v
    refine ⟨p, hp, hs, t, ?_, ?_⟩
    · intro v b
      by_cases hv : v ∈ C
      · simpa [t, hv] using good v hv b
      · simpa [t, hv] using ha v b
    · calc
        (k : ℝ) = ∑ v ∈ C, (1 : ℝ) := by simp [hC]
        _ = ∑ v : Fin n, if v ∈ C then (1 : ℝ) else 0 := by simp
        _ ≤ ∑ v : Fin n, if t v = 0 then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hv : v ∈ C
          · simp [t, hv]
          · simp only [t, hv, ite_false]
            split <;> norm_num

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polySize polyLengthLe)

-- A decreasing polynomial reserve pays for each variable-length output block.
private theorem polyCollect (f : List Bool → ℕ → List Bool)
    (hf : IsPolyTime fun z => f (firstFrame z) (afterFrame z).length)
    (u : List Bool → List Bool) (hu : IsPolyTime u) :
    IsPolyTime fun x => (List.range (u x).length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let reserve (x b : List Bool) :=
    List.replicate ((Polynomial.X * q).eval (delimit x ++ b).length) false
  let pack (x b a : List Bool) := delimit x ++
    (delimit b ++ (delimit (reserve x b) ++ a))
  let read (z : List Bool) := afterFrame (afterFrame (afterFrame z))
  let advance (z : List Bool) := pack (firstFrame z) (firstFrame (afterFrame z)).tail
    (f (firstFrame z) (firstFrame (afterFrame z)).tail.length ++ read z)
  let tick (z : List Bool) := if (firstFrame (afterFrame z)).isEmpty then z else
    if decide ((advance z).length ≤ z.length) then advance z else z
  have ident : IsPolyTime (fun z : List Bool => z) :=
    ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hread : IsPolyTime read := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hp {a b c : List Bool → List Bool} (ha : IsPolyTime a)
      (hb : IsPolyTime b) (hc : IsPolyTime c) :
      IsPolyTime fun z => pack (a z) (b z) (c z) :=
    polyPack ha (polyPack hb
      (polyPack ((polyPack ha hb).comp (polySize (Polynomial.X * q))) hc))
  have hc := polyAfterFrame.comp polyFirstFrame
  have hb := hc.comp polyTail
  have hblock := (polyPack polyFirstFrame hb).comp hf
  have hav : IsPolyTime advance := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit]
      using hp polyFirstFrame hb (polyAppend hblock hread)
  have htick : IsPolyTime tick := polyIte (hc.comp polyIsEmpty) ident
    (polyIte ((polyPair ident hav).comp polyLengthLe) hav ident)
  have hit := htick.iterate 0 (by
    intro z
    simp only [length_bitEncode_bits, tick, decide_eq_true_eq]
    split_ifs <;> omega)
  have output (x b a : List Bool) (r : ℕ) (hr : b.length ≤ r) :
      read (tick^[r] (pack x b a)) = (List.range b.length).flatMap (f x) ++ a := by
    induction b generalizing a r with
    | nil =>
      have he : tick (pack x [] a) = pack x [] a := by simp [tick, pack]
      rw [Function.iterate_fixed he]
      simp [read, pack]
    | cons c b ih =>
      cases r with
      | zero => simp at hr
      | succ r =>
        have hbound : (f x b.length).length ≤ q.eval (delimit x ++ b).length := by
          simpa using hq (delimit x ++ b)
        have hm := TM2Composition.eval_mono q
          (Nat.le_succ (delimit x ++ b).length)
        have hbLen : (delimit x ++ c :: b).length = (delimit x ++ b).length + 1 := by
          simp [Nat.add_assoc]
        have funded : (reserve x b).length + (f x b.length).length ≤
            (reserve x (c :: b)).length := by
          simp only [reserve, List.length_replicate, Polynomial.eval_mul,
            Polynomial.eval_X, hbLen]
          calc
            _ ≤ (delimit x ++ b).length * q.eval ((delimit x ++ b).length + 1) +
                q.eval ((delimit x ++ b).length + 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hm) (hbound.trans hm)
            _ = _ := by ring
        have fits : (pack x b (f x b.length ++ a)).length ≤ (pack x (c :: b) a).length := by
          simp only [pack, List.length_append, length_delimit, List.length_cons] at *
          omega
        have first : tick (pack x (c :: b) a) = pack x b (f x b.length ++ a) := by
          have next : advance (pack x (c :: b) a) = pack x b (f x b.length ++ a) := by
            simp [advance, pack, read]
          have nonempty : (firstFrame (afterFrame (pack x (c :: b) a))).isEmpty = false := by
            simp [pack]
          simp only [tick, nonempty, next, Bool.false_eq_true, ite_false,
            decide_eq_true_eq, ite_eq_left fits]
        rw [Function.iterate_succ_apply, first, ih _ r (by simpa using hr)]
        simp [List.range_succ, List.append_assoc]
  convert ((hp ident hu (polyConst [])).comp hit).comp hread using 2 with x
  have hout := output x (u x) [] ((bitEncode (pack x (u x) [])).length + 1)
    (by simp [pack, length_bitEncode_bits, length_delimit]; omega)
  simpa using hout.symm

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Computability

private theorem polyBinaryLength : IsPolyTime fun z : List Bool => encodeNat z.length := by
  refine Cslib.Complexity.Host.isPolyTime_reduction
    (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl ?_
  intro z
  obtain ⟨v, T, hr, ho, _⟩ := UnaryNat.run_raw z.length [] false
    (Function.update (fun _ => []) EmitSS.K.A (z.map fun _ => EmitSS.U))
    (by simp [TM2Program.cnt]) rfl rfl rfl rfl
  exact ⟨v, T, by simpa using hr, by simpa using ho⟩

private def unaryHead : List Bool → List Bool :=
  scan (fun (q b : Bool) => (q && b, if q && b then [false] else [])) (fun _ => []) true

private def unaryTail : List Bool → List Bool :=
  scan (fun (q b : Bool) => (q && b, if q then [] else [b])) (fun _ => []) true

private theorem unary_read (m : ℕ) (r : List Bool) :
    unaryHead (List.replicate m true ++ false :: r) = List.replicate m false ∧
    unaryTail (List.replicate m true ++ false :: r) = r := by
  have hz (s : List Bool) :
      scan (fun (q b : Bool) => (q && b, if q && b then [false] else []))
        (fun _ => []) false s = [] ∧
      scan (fun (q b : Bool) => (q && b, if q then [] else [b]))
        (fun _ => []) false s = s := by
    induction s with
    | nil => exact ⟨rfl, rfl⟩
    | cons b s ih => simpa [scan] using ih
  induction m with
  | zero => simpa [unaryHead, unaryTail, scan] using hz r
  | succ m ih =>
      simpa [unaryHead, unaryTail, scan, List.replicate_succ] using
        (And.intro (congrArg (false :: ·) ih.1) ih.2)

private def vertexWord (x : List Bool) := unaryHead (unaryTail x)

private def edgePayload (x : List Bool) := firstFrame (afterFrame (cliqueToDensest x))

private def matchEdge (c z : List Bool) : Bool :=
  (decide (decodeNat (firstFrame c) = decodeNat (firstFrame z)) &&
    decide (decodeNat (afterFrame c) = decodeNat (afterFrame z))) ||
  (decide (decodeNat (firstFrame c) = decodeNat (afterFrame z)) &&
    decide (decodeNat (afterFrame c) = decodeNat (firstFrame z)))

private def rawEdge (x : List Bool) (v s : ℕ) :=
  anyF matchEdge (delimit (encodeNat v) ++ encodeNat s) (edgePayload x)

private theorem polyRawEdge {x v s : List Bool → List Bool}
    (hx : IsPolyTime x) (hv : IsPolyTime v) (hs : IsPolyTime s) :
    IsPolyTime fun z => rawEdge (x z) (v z).length (s z).length := by
  apply polyAnyF (P := matchEdge) _
    (polyPack (hv.comp polyBinaryLength) (hs.comp polyBinaryLength))
    (((hx.comp isPolyTime_cliqueToDensest).comp polyAfterFrame).comp polyFirstFrame)
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)))

private theorem encodePair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private def rowCode (x : List Bool) (v s : ℕ) : List Bool :=
  bitEncode ([(0, 0), (1, if s = v then (unaryHead x).length else 0),
    (if s ≠ v ∧ rawEdge x v s = false then 1 else 0, 0)] : List (ℕ × ℕ))

private theorem polyRowCode {x v s : List Bool → List Bool}
    (hx : IsPolyTime x) (hv : IsPolyTime v) (hs : IsPolyTime s) :
    IsPolyTime fun z => rowCode (x z) (v z).length (s z).length := by
  have heq := polyNatEq (hs.comp polyBinaryLength) (hv.comp polyBinaryLength)
  have hk := (hx.comp (polyScan _ _ _ : IsPolyTime unaryHead)).comp polyBinaryLength
  have hn := IsPolyTime.combine Bool.and (polyNotB heq) (polyNotB (polyRawEdge hx hv hs))
  have hzero := polyConst (bitEncode ((0, 0) : ℕ × ℕ))
  have hone := polyPack (polyConst (encodeNat 1)) (polyIte heq hk (polyConst []))
  have hlast := polyPack (polyIte hn (polyConst (encodeNat 1)) (polyConst [])) (polyConst [])
  convert polyAppend (hzero.comp polyDelimit)
    (polyAppend (hone.comp polyDelimit) (hlast.comp polyDelimit)) using 2 with z
  by_cases he : (s z).length = (v z).length <;>
    cases hr : rawEdge (x z) (v z).length (s z).length <;>
    simp [rowCode, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, encodePair,
      Function.comp_def, unaryHead, he, hr, show encodeNat 0 = [] from rfl,
      show bitEncode ([] : List (ℕ × ℕ)) = [] from rfl]

private def tableCode (x : List Bool) (v : ℕ) :=
  (List.range (vertexWord x).length).flatMap fun s => delimit (rowCode x v s)

private theorem polyTableCode : IsPolyTime fun z =>
    tableCode (firstFrame z) (afterFrame z).length := by
  apply polyCollect (fun z s => delimit (rowCode (firstFrame z) (afterFrame z).length s))
    _ (fun z => vertexWord (firstFrame z)) _
  · exact (polyRowCode (polyFirstFrame.comp polyFirstFrame)
      (polyFirstFrame.comp polyAfterFrame) polyAfterFrame).comp polyDelimit
  · exact (polyFirstFrame.comp (polyScan _ _ _ : IsPolyTime unaryTail)).comp
      (polyScan _ _ _ : IsPolyTime unaryHead)

private def followerCode (x : List Bool) :=
  (List.range (vertexWord x).length).flatMap fun v => delimit (tableCode x v)

private theorem polyFollowerCode : IsPolyTime followerCode := by
  exact polyCollect (fun x v => delimit (tableCode x v))
    (polyTableCode.comp polyDelimit) vertexWord
    ((polyScan _ _ _ : IsPolyTime unaryTail).comp (polyScan _ _ _ : IsPolyTime unaryHead))

private def gameCode (x : List Bool) : List Bool :=
  bitEncode (game (unaryHead x).length (vertexWord x).length (rawEdge x))

private theorem replicate_code {α : Type} [BitstringEncoding α] (a : α) (n : ℕ) :
    bitEncode (List.replicate n a) =
      (List.range n).flatMap (fun _ => delimit (bitEncode a)) := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  conv_lhs => rw [show List.replicate n a = (List.range n).map (fun _ => a) by simp]
  rw [List.flatMap_map]

private theorem polyGameCode : IsPolyTime gameCode := by
  have hn : IsPolyTime vertexWord :=
    (polyScan _ _ _ : IsPolyTime unaryTail).comp (polyScan _ _ _ : IsPolyTime unaryHead)
  have hk : IsPolyTime unaryHead := polyScan _ _ _
  have hw := polyCollect (fun _ _ => delimit (bitEncode (1 : ℕ))) (polyConst _) vertexWord hn
  have hl := polyCollect
    (fun _ _ => delimit (bitEncode ([(1, 0), (0, 0), (0, 0)] : List (ℕ × ℕ))))
    (polyConst _) vertexWord hn
  have h := polyPack (hn.comp polyBinaryLength) (polyPack (polyConst (bitEncode (3 : ℕ)))
    (polyPack hw (polyPack hl (polyPack polyFollowerCode
      (polyPack (polyPack (hk.comp polyBinaryLength) (polyConst []))
        (hn.comp polyBinaryLength))))))
  convert h using 2 with x
  simp only [gameCode, game, encodePair, replicate_code]
  simp [followerCode, tableCode, rowCode,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map,
    encodeNat, encodeNum]

private theorem rawEdge_membership (k n : ℕ) (bs : List Bool)
    (hb : bs.length = (pairs n).length) (v w : ℕ) :
    rawEdge (encodeKG k n bs) v w =
      decide ((v, w) ∈ edgesOfBits n bs ∨ (w, v) ∈ edgesOfBits n bs) := by
  have payload : edgePayload (encodeKG k n bs) = bitEncode (edgesOfBits n bs) := by
    simp [edgePayload, cliqueToDensest, hb, encodePair]
  unfold rawEdge
  rw [payload]
  have decoded (z : List Bool) (a : ℕ × ℕ) (hz : bitDecode z = some a) :
      matchEdge (delimit (encodeNat v) ++ encodeNat w) z =
        decide ((v, w) = a ∨ (w, v) = a) := by
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hz
    change some (decodeNat (firstFrame z)) = some a.1 at h₁
    change some (decodeNat (afterFrame z)) = some a.2 at h₂
    have hv := Option.some.inj h₁
    have hw := Option.some.inj h₂
    simp [matchEdge, hv, hw, Prod.ext_iff, and_comm]
  rw [anyF_decode (bitDecode_bitEncode (edgesOfBits n bs)) decoded]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  aesop

private theorem rawEdge_adj (k n : ℕ) (bs : List Bool)
    (hb : bs.length = (pairs n).length) (v w : ℕ) :
    rawEdge (encodeKG k n bs) v w = adjBits n bs v w := by
  have marks (p : ℕ × ℕ) : p ∈ edgesOfBits n bs ↔ (p, true) ∈ (pairs n).zip bs := by
    simp only [edgesOfBits, Cslib.Complexity.DensestKSubgraph.Internal.markedEdges,
      List.mem_filterMap]
    constructor
    · rintro ⟨⟨q, b⟩, hq, h⟩
      cases b <;> simp_all
    · intro h
      exact ⟨(p, true), h, rfl⟩
  have increasing {a b : ℕ} (h : (a, b) ∈ edgesOfBits n bs) : a < b :=
    (mem_pairs.mp (List.of_mem_zip ((marks _).mp h)).1).1
  have sorted : ((v, w) ∈ edgesOfBits n bs ∨ (w, v) ∈ edgesOfBits n bs) ↔
      (min v w, max v w) ∈ edgesOfBits n bs := by
    rcases le_total v w with h | h
    · simp only [min_eq_left h, max_eq_right h]
      constructor
      · rintro (hmem | hmem)
        · exact hmem
        · exact (Nat.not_lt_of_ge h (increasing hmem)).elim
      · exact Or.inl
    · simp only [min_eq_right h, max_eq_left h]
      constructor
      · rintro (hmem | hmem)
        · exact (Nat.not_lt_of_ge h (increasing hmem)).elim
        · exact hmem
      · exact Or.inr
  have hkeys : (((pairs n).zip bs).map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega : (pairs n).length ≤ bs.length)]
    exact pairs_nodup n
  have lookup (p : ℕ × ℕ) : (p, true) ∈ (pairs n).zip bs ↔
      ((pairs n).zip bs).lookup p = some true := by
    constructor
    · exact KGVerify.lookup_of_mem hkeys
    · intro hp
      obtain ⟨a, b, he, _⟩ := List.lookup_eq_some_iff.mp hp
      rw [he]
      simp
  rw [rawEdge_membership _ _ _ hb, Bool.eq_iff_iff, decide_eq_true_eq, sorted, marks, lookup]
  unfold adjBits
  cases ((pairs n).zip bs).lookup (min v w, max v w) <;> simp

private theorem code_on_graph (k n : ℕ) (bs : List Bool)
    (hb : bs.length = (pairs n).length) :
    gameCode (encodeKG k n bs) = bitEncode (game k n (adjBits n bs)) := by
  have h₁ := unary_read k (List.replicate n true ++ false :: bs)
  have h₂ := unary_read n bs
  have he : rawEdge (encodeKG k n bs) = adjBits n bs := by
    funext v w
    exact rawEdge_adj k n bs hb v w
  simp only [gameCode, vertexWord, encodeKG, h₁.1, h₁.2, h₂.1, List.length_replicate]
  rw [show rawEdge (List.replicate k true ++ false ::
    (List.replicate n true ++ false :: bs)) = adjBits n bs from he]

private theorem game_graph_iff (k n : ℕ) (bs : List Bool) (hk : 0 < k) (hn : 0 < n) :
    BayesianStackelbergCommitmentFeasible (game k n (adjBits n bs)) ↔
      ∃ C, (toGraph n bs).IsNClique k C := by
  rw [game_clique_iff _ _ _ hk hn]
  refine exists_congr fun C => ?_
  rw [SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hc, he⟩
    refine ⟨?_, hc⟩
    intro v hv w hw hne
    exact ⟨hne, he v hv w hw hne⟩
  · rintro ⟨he, hc⟩
    exact ⟨hc, fun v hv w hw hne => (he hv hw hne).2⟩

private abbrev yesGame : BayesianStackelbergCommitmentInstance :=
  (1, 1, [1], [[(0, 0)]], [[[(0, 0)]]], ((0, 0), 1))

private theorem yesGame_accepts : bayesianStackelbergCommitmentDec (bitEncode yesGame) = true := by
  classical
  simp only [bayesianStackelbergCommitmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · norm_num [WellFormed]
  · refine ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun _ => 0, ?_, ?_⟩
    · intro v a
      fin_cases v
      fin_cases a
      rfl
    · norm_num [threshold, intVal, prior, leaderUtility, yesGame]

private def convertGame (x : List Bool) :=
  if (unaryHead x).isEmpty then bitEncode yesGame
  else if (vertexWord x).isEmpty then [] else gameCode x

private theorem polyConvertGame : IsPolyTime convertGame :=
  polyIte ((polyScan _ _ _ : IsPolyTime unaryHead).comp polyIsEmpty) (polyConst _)
    (polyIte (((polyScan _ _ _ : IsPolyTime unaryTail).comp
      (polyScan _ _ _ : IsPolyTime unaryHead)).comp polyIsEmpty) (polyConst []) polyGameCode)

private theorem convertGame_correct (k n : ℕ) (bs : List Bool)
    (hb : bs.length = (pairs n).length) :
    cliqueDec (encodeKG k n bs) = bayesianStackelbergCommitmentDec
      (convertGame (encodeKG k n bs)) := by
  classical
  have hkw : unaryHead (encodeKG k n bs) = List.replicate k false :=
    (unary_read k (List.replicate n true ++ false :: bs)).1
  have hnw : vertexWord (encodeKG k n bs) = List.replicate n false := by
    simp only [vertexWord, encodeKG,
      (unary_read k (List.replicate n true ++ false :: bs)).2, (unary_read n bs).1]
  apply Bool.eq_iff_iff.mpr
  rw [cliqueDec, kgDec_encodeKG_eq_true]
  by_cases hk : k = 0
  · subst k
    simp [convertGame, hkw, yesGame_accepts, hb]
  · by_cases hn : n = 0
    · subst n
      have hno : ¬ ∃ C, (toGraph 0 bs).IsNClique k C := by
        rintro ⟨C, hc⟩
        have hle := Finset.card_le_univ C
        rw [hc.card_eq, Fintype.card_fin] at hle
        omega
      have hreject : bayesianStackelbergCommitmentDec [] = false := rfl
      simp [convertGame, hkw, hnw, hk, hno, hreject]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hw := game_wellFormed k n (adjBits n bs) hnpos
      simp only [convertGame, hkw, hnw, List.isEmpty_replicate, hk, hn,
        decide_false, Bool.false_eq_true, ite_false]
      rw [code_on_graph _ _ _ hb]
      simp only [bayesianStackelbergCommitmentDec, bitDecode_bitEncode, decide_eq_true_eq,
        hw, true_and, hb, game_graph_iff _ _ _ hkpos hnpos]

/-- **SAT reduces to the threshold decision version of OPTIMAL MIXED STRATEGY TO COMMIT TO in
two-player Bayesian games.** The reduction is polynomial-time and preserves the decision on every
bit string.

For the underlying NP-hardness result: Conitzer and Sandholm (2006), Theorem 7. -/
public theorem satDec_polyManyOneRed_bayesianStackelbergCommitment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec bayesianStackelbergCommitmentDec
    := by
  refine ⟨convertGame ∘ reduceClique, isPolyTime_reduceClique.comp polyConvertGame, ?_⟩
  intro x
  rw [satDec_eq_cliqueDec_reduceClique]
  change cliqueDec (reduceClique x) = bayesianStackelbergCommitmentDec
    (convertGame (reduceClique x))
  cases hx : Cslib.CookLevin.decodeCNF x with
  | none =>
    simpa [reduceClique, hx, noKG] using convertGame_correct 1 0 [] rfl
  | some φ =>
    simpa [reduceClique, hx, toClique] using
      convertGame_correct φ.length (occs φ).length (cliqueBits φ) (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.BayesianStackelbergCommitment
