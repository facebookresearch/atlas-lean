/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.GIInNPCoAM.ReplyVerifier
public import CSLibExt.Computability.Complexity.Classes
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Graph isomorphism is in NP and coAM

Directed graph isomorphism is in `NP` (the isomorphism is the witness) and its complement is in
`AM`: non-isomorphism has an Arthur-Merlin proof via the set lower-bound protocol. Graphs
decode to `(n, edges₁, edges₂)`; isomorphism is a bijection preserving adjacency in both
directions.
-/

/-!
## References

* Set lower bounds and the rigidified orbit: [S. Arora and B. Barak, *Computational Complexity:
  A Modern Approach* (§8.4, Theorem 8.9 and Claim 8.13.1, pp. 152–156)][arora2007complexity].
* The earlier private-coin protocol: [O. Goldreich, S. Micali and A. Wigderson, *Proofs That
  Yield Nothing But Their Validity or All Languages in NP Have Zero-Knowledge Proof Systems*
  (§2.1, Protocol 1 and Theorem 1, p. 701)][goldreich1991proofs].
* [J. Köbler, U. Schöning and J. Torán, *The Graph Isomorphism Problem: Its Structural Complexity*
  (chapter “Quantifiers, Games, and Interactive Proofs”)][kobler1993graph] (not read; unverified).

The separate Goldreich title in the declaration, *On the complexity of graph isomorphism*
(not read; unverified), is not used in the proof.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open Internal

open Classical in
/-- **Directed graph isomorphism as a decision problem.** The decision problem accepts a bitstring
$x$ exactly when $x$ decodes, under the canonical bitstring encoding, to a triple $(n, E_1, E_2)$
of a natural number $n$ and two lists $E_1$ and $E_2$ of pairs of natural numbers for which
there is a bijection $f$ of $\{0, \dots, n - 1\}$ such that for all $a, b < n$, $(a, b) \in E_1$
if and only if $(f(a), f(b)) \in E_2$. Bitstrings that do not decode to such a triple are
rejected.

Pairs in $E_1$ or $E_2$ with an entry at least $n$ play no role. -/
noncomputable def graphIsoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) x with
  | some i => decide (∃ f : Fin i.1 → Fin i.1, Function.Bijective f ∧
      ∀ a b : Fin i.1,
        ((a.val, b.val) ∈ i.2.1 ↔ ((f a).val, (f b).val) ∈ i.2.2))
  | none => false

open MetaMathlibExt.BitstringEncoding

private theorem yes_iff_iso {x : List Bool} {n : ℕ} {es fs : Edges}
    (hx : bitDecode x = some (n, es, fs)) : graphIsoDec x = true ↔ Iso n es fs := by
  simp only [graphIsoDec, hx, decide_eq_true_eq]
  exact ⟨fun ⟨f, hf, h⟩ => ⟨Equiv.ofBijective f hf, h⟩,
    fun ⟨e, h⟩ => ⟨⇑e, e.bijective, h⟩⟩

private theorem graphIsoDec_mem_NP : graphIsoDec ∈ NP := by
  obtain ⟨V, hV, h⟩ := hasVerifier
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, V, hV, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [graphIsoDec, hx, h]
  | some i =>
    obtain ⟨n, es, fs⟩ := i
    rw [yes_iff_iso hx]
    constructor
    · intro hIso
      obtain ⟨t, ht, hl⟩ := valid_complete hIso
      exact ⟨bitEncode t, by simpa using size_bound hx ht.1 hl,
        (h _ _).mpr ⟨(n, es, fs), t, hx, bitDecode_bitEncode t, ht⟩⟩
    · rintro ⟨w, -, hw⟩
      obtain ⟨i, t, hi, -, ht⟩ := (h _ _).mp hw
      rw [hx, Option.some.injEq] at hi
      subst i
      exact valid_sound ht

open MulAction
open MathlibExt.Complexity.AffineHash
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open scoped Pointwise

private theorem finiteProtocol {x : List Bool} {n : ℕ} {es fs : Edges}
    (hx : bitDecode x = some (n, es, fs)) (hm : (active n fs).card = (active n es).card) :
    let m := (active n es).card
    let C := Fin 8 → Seed (Domain m) (outputWidth m.factorial) × Bits (outputWidth m.factorial)
    let A := compGraph (n := n) es rfl
    let B := compGraph fs hm
    (graphIsoDec x = false → 2 * Fintype.card C ≤ 3 * (accepted A B).card) ∧
    (graphIsoDec x = true → 3 * (accepted A B).card ≤ Fintype.card C) := by
  classical
  let m := (active n es).card
  let A := compGraph (n := n) es rfl
  let B := compGraph fs hm
  let G := Equiv.Perm (Fin m)
  have iso : graphIsoDec x = true ↔ B ∈ orbit G A := by
    rw [yes_iff_iso hx, iso_iff_compressed, digraph_orbit_iff]
    exact ⟨fun ⟨_, e, h⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨hm, e, h⟩⟩
  let S := wireSet (rigidOrbit G A ∪ rigidOrbit G B)
  have card := wireSet_card (rigidOrbit G A ∪ rigidOrbit G B)
  rw [digraph_rigid_card] at card
  change S.card = (if B ∈ orbit G A then m.factorial else 2 * m.factorial) ^ 4 at card
  have gap := affine_gap (a := m.factorial) (Nat.factorial_pos _) S
  constructor
  · intro noIso
    apply gap.1
    have hn : B ∉ orbit G A := fun h => Bool.noConfusion ((iso.mpr h).symm.trans noIso)
    simpa only [ite_eq_right hn] using card
  · intro yesIso
    apply gap.2
    simpa only [ite_eq_left (iso.mp yesIso)] using card

private theorem coinEvent_spec (x : List Bool) :
    (graphIsoDec x = false → 2 * 2 ^ (coinPoly.eval x.length) ≤ 3 * (coinEvent x).ncard) ∧
    (graphIsoDec x = true → 3 * (coinEvent x).ncard ≤ 2 ^ (coinPoly.eval x.length)) := by
  classical
  cases hx : bitDecode (α := Instance) x with
  | none => simp [coinEvent, graphIsoDec, hx, Set.ncard_univ, Nat.card_eq_fintype_card]
  | some i =>
    obtain ⟨n, es, fs⟩ := i
    by_cases hm : (active n fs).card = (active n es).card
    · let m := (active n es).card
      let L := coinPoly.eval x.length
      let w := outputWidth m.factorial
      let C := Fin 8 → Seed (Domain m) w × Bits w
      let A := compGraph (n := n) es rfl
      let B := compGraph fs hm
      have h : coinCount (Domain m) w ≤ L := coinPoly_le ((active_card_le n es).trans
        (Nat.mul_le_mul_left _ (Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le
            hx)))
      have count : (coinEvent x).ncard = (accepted A B).card * 2 ^ (L - coinCount (Domain m) w) :=
          by
        have hd : coinCount (Domain (active n es).card) (outputWidth (active n es).card.factorial) ≤
            coinPoly.eval x.length := h
        simpa only [coinEvent, hx, dite_eq_left hm, dite_eq_left hd, m, w, L, A,
            B] using padded_card A B h
      have total : 2 ^ L = Fintype.card C * 2 ^ (L - coinCount (Domain m) w) := by
        simpa only [C, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin] using
          Fintype.card_congr (paddedCoins h)
      obtain ⟨large, small⟩ := finiteProtocol hx hm
      change (graphIsoDec x = false → 2 * 2 ^ L ≤ 3 * (coinEvent x).ncard) ∧
        (graphIsoDec x = true → 3 * (coinEvent x).ncard ≤ 2 ^ L)
      rw [total, count]
      simp only [← mul_assoc]
      exact ⟨fun no => Nat.mul_le_mul_right _ (large no),
          fun yes => Nat.mul_le_mul_right _ (small yes)⟩
    · have no : graphIsoDec x ≠ true :=
        fun g => hm (iso_iff_compressed.mp ((yes_iff_iso hx).mp g)).choose
      simp [coinEvent, hx, hm, no, Set.ncard_univ, Nat.card_eq_fintype_card]

private theorem close_of_reply_checker (q : Polynomial ℕ)
    (R : List Bool × List Bool × List Bool → Bool) (hR : IsPolyTime R)
    (accepts : ∀ x (r : Fin (coinPoly.eval x.length) → Bool), r ∈ coinEvent x ↔
      ∃ w : List Bool, w.length ≤ q.eval x.length ∧ R (x, List.ofFn r, w) = true) :
    graphIsoDec ∈ NP ∧ graphIsoDec ∈ Cslib.Complexity.Classes.coAM := by
  refine ⟨graphIsoDec_mem_NP, coinPoly, q, R, hR, fun x => ?_⟩
  have event : {r : Fin (coinPoly.eval x.length) → Bool | ∃ w : List Bool,
      w.length ≤ q.eval x.length ∧ R (x, List.ofFn r, w) = true} = coinEvent x :=
    Set.ext fun r => (accepts x r).symm
  rw [event]
  have gaps := coinEvent_spec x
  change ((!graphIsoDec x) = true → _) ∧ ((!graphIsoDec x) = false → _)
  cases hg : graphIsoDec x <;> simpa [hg] using gaps

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open ReplyOps

private def readOr {A : Type} [BitstringEncoding A] [Inhabited A] (s : List Bool) : A :=
  (bitDecode s).elim default id

private theorem polyReadOr {A : Type} [BitstringEncoding A] [Inhabited A] [GoodCode A] :
    IsPolyTime (readOr (A := A)) :=
  PolyRaw.decodeElim GoodCode.canon GoodCode.dec PolyRaw.id default

private theorem polyParses {A : Type} [BitstringEncoding A] [GoodCode A] :
    IsPolyTime (fun s : List Bool => (bitDecode (α := A) s).isSome) :=
        GoodCode.dec id PolyTime.polyId

open Classical in
private noncomputable def replyChecker (q : List Bool × List Bool × List Bool) : Bool :=
  if (bitDecode (α := Instance) q.1).isSome then
    (bitDecode (α := Reply) q.2.2).isSome &&
      decide (replyOK (readOr q.1) q.2.1 (readOr q.2.2))
  else true

private theorem polyReplyChecker : IsPolyTime replyChecker := by
  have hx := PolyTime.fst (α := List Bool) (β := List Bool × List Bool)
  have hr := (PolyTime.snd (α := List Bool) (β := List Bool × List Bool)).comp PolyTime.fst
  have hw := (PolyTime.snd (α := List Bool) (β := List Bool × List Bool)).comp PolyTime.snd
  have hdata := PolyTime.pair (hx.comp (polyReadOr (A := Instance)))
    (PolyTime.pair hr (hw.comp (polyReadOr (A := Reply))))
  exact PolyTime.ite (hx.comp (polyParses (A := Instance)))
    (PolyTime.comp2 (hw.comp (polyParses (A :=
        Reply))) (hdata.comp replyTest.isPolyTime) PolyTime.band)
    (PolyTime.const true)

/-- **Graph isomorphism is in NP and coAM.** The directed graph isomorphism decision problem
belongs to NP and to coAM.

Source: O. Goldreich, "On the complexity of graph
isomorphism" and the Goldreich-Micali-Wigderson interactive proof for graph non-
isomorphism; see J. Köbler, U. Schöning, and J. Torán, The Graph Isomorphism Problem: Its
Structural Complexity, Birkhäuser, 1993. -/
public theorem graph_iso_in_np_coam :
    graphIsoDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧ graphIsoDec ∈ coAM := by
  classical
  apply close_of_reply_checker replyPoly replyChecker polyReplyChecker
  intro x r
  cases hx : bitDecode (α := Instance) x with
  | none =>
    simp only [coinEvent, hx, Set.mem_univ, true_iff]
    exact ⟨[], Nat.zero_le _, by simp [replyChecker, hx]⟩
  | some i =>
    obtain ⟨n, es, fs⟩ := i
    rw [event_iff_reply hx]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨bitEncode c, reply_bound hx hc, by simp [replyChecker, readOr, hx, hc]⟩
    · rintro ⟨w, -, hw⟩
      cases hd : bitDecode (α := Reply) w with
      | none => simp [replyChecker, hx, hd] at hw
      | some c => exact ⟨c, by simpa [replyChecker, readOr, hx, hd] using hw⟩

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM
