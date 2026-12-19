/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SubgraphIsomorphismDefs
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
import Mathlib.Data.Fintype.EquivFin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# CLIQUE reduces to SUBGRAPH ISOMORPHISM

`cliqueDec_polyManyOneRed_subgraphIsomorphism` gives a polynomial-time reduction preserving
the decision on every bit string.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism

section Helpers

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

private def hostEdges (n : ℕ) (bits : List Bool) : List (ℕ × ℕ) :=
  (pairs n).filter fun e => adjBits n bits e.1 e.2

private def cliqueInstance (k n : ℕ) (bits : List Bool) : SubgraphIsomorphismInstance :=
  (n, hostEdges n bits, k, pairs k)

private theorem oriented_edges_wellFormed (n : ℕ) (es : List (ℕ × ℕ))
    (hnd : es.Nodup) (hsub : ∀ e ∈ es, e ∈ pairs n) :
    es.Nodup ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es := by
  refine ⟨hnd, fun e he => ?_⟩
  have h := mem_pairs.mp (hsub e he)
  refine ⟨h.1.trans h.2, h.2, h.1.ne, fun hr => ?_⟩
  have hrev := mem_pairs.mp (hsub _ hr)
  exact h.1.not_gt hrev.1

private theorem cliqueInstance_wellFormed (k n : ℕ) (bits : List Bool) :
    WellFormed (cliqueInstance k n bits) := by
  have hh := oriented_edges_wellFormed n (hostEdges n bits)
    ((pairs_nodup n).filter _) (fun _ he => (List.mem_filter.mp he).1)
  have hp := oriented_edges_wellFormed k (pairs k) (pairs_nodup k) (fun _ he => he)
  exact ⟨hh.1, hh.2, hp.1, hp.2⟩

private theorem cliqueInstance_adj (k n : ℕ) (bits : List Bool) (a b : Fin n) :
    (GraphHost (cliqueInstance k n bits)).Adj a b ↔ (toGraph n bits).Adj a b := by
  change (edgeGraph n (hostEdges n bits)).Adj a b ↔ _
  simp only [edgeGraph, SimpleGraph.fromRel_adj, hostEdges, List.mem_filter, mem_pairs,
    toGraph]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h.2⟩
    · exact ⟨hne, (adjBits_comm n bits b.val a.val).symm.trans h.2⟩
  · rintro ⟨hne, hadj⟩
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact Or.inl ⟨⟨hlt, b.isLt⟩, hadj⟩
    · exact Or.inr ⟨⟨hlt, a.isLt⟩, (adjBits_comm n bits a.val b.val).symm.trans hadj⟩

private theorem clique_iff_embedding (k n : ℕ) (G : SimpleGraph (Fin n)) :
    (∃ s, G.IsNClique k s) ↔
      ∃ f : Fin k → Fin n, Function.Injective f ∧ ∀ a b, a ≠ b → G.Adj (f a) (f b) := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    let e : Fin k ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
    let f : Fin k → Fin n := fun a => (e a).val
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    exact ⟨f, hf, fun a b hab => hs.isClique (e a).property (e b).property (hf.ne hab)⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨Finset.univ.image f, ?_⟩
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ hf]; simp⟩
    intro a ha b hb hab
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
    exact h a' b' (fun he => hab (congrArg f he))

private theorem cliqueInstance_feasible (k n : ℕ) (bits : List Bool) :
    SubgraphIsomorphismFeasible (cliqueInstance k n bits) ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  rw [clique_iff_embedding]
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun a b hab => ?_⟩
    rcases lt_or_gt_of_ne (fun he => hab (Fin.ext he)) with hlt | hlt
    · exact (cliqueInstance_adj k n bits (f a) (f b)).mp
        (h (a.val, b.val) (mem_pairs.mpr ⟨hlt, b.isLt⟩) a.isLt b.isLt)
    · exact ((cliqueInstance_adj k n bits (f b) (f a)).mp
        (h (b.val, a.val) (mem_pairs.mpr ⟨hlt, a.isLt⟩) b.isLt a.isLt)).symm
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun e he h1 h2 => ?_⟩
    have hlt := (mem_pairs.mp he).1
    exact (cliqueInstance_adj k n bits _ _).mpr
      (h ⟨e.1, h1⟩ ⟨e.2, h2⟩ (fun hh => hlt.ne (congrArg Fin.val hh)))

private theorem cliqueInstance_dec (k n : ℕ) (bits : List Bool) :
    subgraphIsomorphismDec (bitEncode (cliqueInstance k n bits)) = true ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  classical
  simp only [subgraphIsomorphismDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [and_iff_right (cliqueInstance_wellFormed k n bits), cliqueInstance_feasible]

private theorem undecodable_no : subgraphIsomorphismDec [] = false := rfl

private def reduceCliqueToSubgraph (x : List Bool) : List Bool :=
  match decodeKG x with
  | none => []
  | some (k, n, bits) =>
    if bits.length = (pairs n).length then bitEncode (cliqueInstance k n bits) else []

private theorem reduceCliqueToSubgraph_correct (x : List Bool) :
    cliqueDec x = subgraphIsomorphismDec (reduceCliqueToSubgraph x) := by
  cases hd : decodeKG x with
  | none =>
    rw [cliqueDec, kgDec_of_decodeKG_eq_none hd]
    simpa [reduceCliqueToSubgraph, hd] using undecodable_no.symm
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hx := decodeKG_eq_some_iff.mp hd
    by_cases hlen : bits.length = (pairs n).length
    · apply Bool.eq_iff_iff.mpr
      rw [hx, cliqueDec, kgDec_encodeKG_eq_true]
      simpa only [reduceCliqueToSubgraph, decodeKG_encodeKG, hlen, ite_true, true_and]
        using (cliqueInstance_dec k n bits).symm
    · have hno : cliqueDec x = false := by
        rw [Bool.eq_false_iff]
        intro ht
        rw [hx, cliqueDec, kgDec_encodeKG_eq_true] at ht
        exact hlen ht.1
      rw [hno]
      simpa [reduceCliqueToSubgraph, hd, hlen] using undecodable_no.symm

open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private def triangleBits (x : List Bool) : List Bool :=
  match Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse x with
  | none => []
  | some (k, _, _) => List.replicate (k.choose 2) true

namespace TriangleMachine

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.Karp

private abbrev P := Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.K

private inductive K | prep (p : P) | output
  deriving DecidableEq

private instance : Fintype K where
  elems := {K.output} ∪ Finset.univ.image K.prep
  complete k := by cases k <;> simp

private abbrev Γ : K → Type
  | .prep p => Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.Γ p
  | .output => Bool

private inductive Lab
  | prep (p : Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.Lab) | emit | done
  deriving DecidableEq

private instance : Fintype Lab where
  elems := {Lab.emit, .done} ∪ Finset.univ.image Lab.prep
  complete l := by cases l <;> simp

private def emb : SEmb Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.Γ Γ where
  e := K.prep
  inj _ _ h := K.prep.inj h
  ι _ := Equiv.refl _

private def label : Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.Lab → Lab
  | .good => .emit
  | .bad => .done
  | l => .prep l

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .prep l => mapS emb label
      (Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.prog l)
  | .emit => xfer (.prep .threshold) [⟨.output, true⟩] .emit .done
  | .done => .halt

private theorem embeds : Embeds emb label
    Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.prog prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private def init (x : List Bool) : (j : K) → List (Γ j)
  | .prep j => Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.init x j
  | .output => []

private theorem bounded (x : List Bool) :
    ∃ w T, RunLe prog (22 * (x.length + 1) ^ 2)
      ⟨some (.prep .rk), false, init x⟩ ⟨some .done, w, T⟩ ∧
      T .output = triangleBits x := by
  obtain ⟨v, S, hr, hs⟩ :=
    Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.run x false
  obtain ⟨T, hrun, ha, hf⟩ := runLe_embed label embeds hr (S' := init x)
    (by intro j; exact (List.map_id _).symm)
  have hout : T .output = [] := hf .output (by intro j; simp [emb])
  cases hp : Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse x with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, label] at hrun
    exact ⟨v, T, hrun.mono (by omega), by simpa [triangleBits, hp] using hout⟩
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hth : T (.prep .threshold) = cnt EmitSS.U (k.choose 2) :=
      ((ha .threshold).trans (List.map_id _)).trans (hs k n bits hp).2.2.1
    simp only [hp, Option.isSome_some, ↓reduceIte, label] at hrun
    have hx : x = encodeKG k n bits := by
      unfold Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse at hp
      exact decodeKG_eq_some_iff.mp (Option.filter_eq_some_iff.mp hp).1
    have hk : k ≤ x.length := by simp [hx, encodeKG]
    have hb : k.choose 2 ≤ x.length ^ 2 := by
      rw [Nat.choose_two_right, pow_two]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hk (by omega))
    have he := xfer_run (M := prog) (self := .emit) rfl (by simp) (by simp)
      EmitSS.U (k.choose 2) v T hth
    refine ⟨false, _, (hrun.trans (he.le le_rfl)).mono (by nlinarith), ?_⟩
    simp only [triangleBits, hp]
    rw [addU_single_self, update_of_ne (by decide), hout, List.append_nil]

private theorem poly_triangleBits : IsPolyTime triangleBits := by
  let c : Cslib.Complexity.Host.Comp := {
    K := K, Γ := Γ,
    finΓ := fun j => by
      cases j with
      | prep p => cases p <;> infer_instance
      | output => infer_instance,
    L := Lab, prog := prog,
    ks := Finset.univ.toList, ks_nodup := Finset.nodup_toList _, mem_ks := by simp }
  apply Cslib.Complexity.Host.isPolyTime_reduction
    (c := c) (cX := .prep .input) (cO := .output)
    (gX := id) (start := .prep .rk) (done := .done) (Equiv.refl Bool)
    triangleBits (Polynomial.C 22 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨w, T, hr, ho⟩ := bounded x
  have hi : update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id) = init x := by
    funext j
    cases j with
    | prep p => cases p <;> simp [init,
        Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.init]
    | output => rfl
  refine ⟨w, T, ?_, ?_⟩
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    change RunLe prog (22 * (x.length + 1) ^ 2) ⟨some (.prep .rk), false,
      update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id)⟩ ⟨some .done, w, T⟩
    rw [hi]
    exact hr
  · rw [ho]
    exact (List.map_id _).symm

end TriangleMachine

private theorem polyConst (y : List Bool) : IsPolyTime (fun _ : List Bool => y) := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [])
  have he : scan step (fun _ => y) () = fun _ => y := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step] using ih
  rw [← he]
  exact polyScan _ _ _

private def unaryStep (active b : Bool) : Bool × List Bool :=
  (active && b, if active && b then [true] else [])

private def firstUnary : List Bool → List Bool := scan unaryStep (fun _ => []) true

private theorem firstUnary_encode (k n : ℕ) (bits : List Bool) :
    firstUnary (encodeKG k n bits) = List.replicate k true := by
  have stop (x : List Bool) : scan unaryStep (fun _ => []) false x = [] := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, unaryStep, ih]
  have pref (k : ℕ) (x : List Bool) :
      firstUnary (List.replicate k true ++ false :: x) = List.replicate k true := by
    induction k with
    | zero => simp [firstUnary, scan, unaryStep, stop]
    | succ k ih => simpa [firstUnary, scan, unaryStep, List.replicate_succ] using ih
  exact pref k _

private def completeInput (x : List Bool) : List Bool :=
  firstUnary x ++ [false] ++ firstUnary x ++ [false] ++ triangleBits x

private def denseOutput :=
  Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest

private def tailField (x : List Bool) : List Bool := field false true x

private def headField (x : List Bool) : List Bool := field true false x

private def assembledOutput (x : List Bool) : List Bool :=
  delimit (headField (denseOutput x)) ++
    delimit (headField (tailField (denseOutput x))) ++
    delimit (headField (tailField (tailField (denseOutput x)))) ++
    headField (tailField (denseOutput (completeInput x)))

private def fastReduction (x : List Bool) : List Bool :=
  if (denseOutput x).isEmpty then [] else assembledOutput x

private theorem poly_fastReduction : IsPolyTime fastReduction := by
  have hu : IsPolyTime firstUnary := polyScan _ _ _
  have hc : IsPolyTime (fun _ : List Bool => [false]) :=
    polyConst _
  have hi : IsPolyTime completeInput :=
    polyAppend (polyAppend (polyAppend (polyAppend hu hc) hu) hc)
      TriangleMachine.poly_triangleBits
  have hd : IsPolyTime denseOutput :=
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest
  have ht : IsPolyTime tailField := polyField _ _
  have hh : IsPolyTime headField := polyField _ _
  have h₁ := (hd.comp hh).comp polyDelimit
  have h₂ := ((hd.comp ht).comp hh).comp polyDelimit
  have h₃ := (((hd.comp ht).comp ht).comp hh).comp polyDelimit
  have h₄ := ((hi.comp hd).comp ht).comp hh
  have ha : IsPolyTime assembledOutput := polyAppend (polyAppend (polyAppend h₁ h₂) h₃) h₄
  have hz : IsPolyTime (fun _ : List Bool => ([] : List Bool)) :=
    polyConst _
  exact polyIte (hd.comp polyIsEmpty) hz ha

private theorem filter_lookup (ps : List (ℕ × ℕ)) (bits : List Bool)
    (hnd : ps.Nodup) (hb : bits.length = ps.length) :
    ps.filter (fun p => ((ps.zip bits).lookup p).getD false) =
      (ps.zip bits).filterMap (fun p => if p.2 then some p.1 else none) := by
  induction ps generalizing bits with
  | nil => simp
  | cons a ps ih =>
    cases bits with
    | nil => simp at hb
    | cons b bs =>
      have he : ps.filter (fun p => ((((a, b) :: ps.zip bs).lookup p).getD false)) =
          ps.filter (fun p => ((ps.zip bs).lookup p).getD false) := by
        apply List.filter_congr
        intro p hp
        have hpa : p ≠ a := by
          intro h
          exact (List.nodup_cons.mp hnd).1 (h ▸ hp)
        simp only [List.lookup_cons, beq_false_of_ne hpa]
      have ht := ih bs (List.nodup_cons.mp hnd).2 (by simpa using hb)
      rw [List.zip_cons_cons]
      simp only [List.filter_cons]
      rw [he, ht]
      cases b <;> simp

private theorem hostEdges_eq (n : ℕ) (bits : List Bool)
    (hb : bits.length = (pairs n).length) :
    hostEdges n bits =
      Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits n bits := by
  rw [hostEdges, Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits,
    Cslib.Complexity.DensestKSubgraph.Internal.markedEdges]
  rw [← filter_lookup _ _ (pairs_nodup n) hb]
  apply List.filter_congr
  intro p hp
  obtain ⟨u, v⟩ := p
  have hlt := (mem_pairs.mp hp).1.le
  simp [adjBits, min_eq_left hlt, max_eq_right hlt]

private theorem complete_edges (k : ℕ) :
    Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits k
      (List.replicate (k.choose 2) true) = pairs k := by
  have hlen : k.choose 2 = (pairs k).length := by
    rw [length_pairs, Nat.choose_two_right]
  rw [Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits, hlen,
    Cslib.Complexity.DensestKSubgraph.Internal.markedEdges]
  generalize pairs k = ps
  induction ps with
  | nil => rfl
  | cons a ps ih => simpa [List.replicate_succ] using congrArg (a :: ·) ih

private theorem fastReduction_eq (x : List Bool) :
    fastReduction x = reduceCliqueToSubgraph x := by
  cases hd : decodeKG x with
  | none => simp [fastReduction, denseOutput,
      Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest,
      reduceCliqueToSubgraph, hd]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    by_cases hb : bits.length = (pairs n).length
    · have hp : Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse x =
          some (k, n, bits) := by
        simp [Cslib.Complexity.DensestKSubgraph.Internal.CliquePrepare.parse, hd, hb]
      have hx := decodeKG_eq_some_iff.mp hd
      have hi : completeInput x = encodeKG k k (List.replicate (k.choose 2) true) := by
        have hu : firstUnary x = List.replicate k true := hx ▸ firstUnary_encode k n bits
        simp only [completeInput, hu, triangleBits, hp, encodeKG, List.append_assoc,
          List.cons_append, List.nil_append]
      have hk : (List.replicate (k.choose 2) true).length = (pairs k).length := by
        simp [length_pairs, Nat.choose_two_right]
      let es := Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits n bits
      have hdx : denseOutput x = delimit (bitEncode n) ++
          (delimit (bitEncode es) ++ (delimit (bitEncode k) ++ bitEncode (k.choose 2))) := by
        simp only [denseOutput,
          Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest, hd, hb,
          ite_true]
        rfl
      have hdc : denseOutput (completeInput x) = delimit (bitEncode k) ++
          (delimit (bitEncode (pairs k)) ++
            (delimit (bitEncode k) ++ bitEncode (k.choose 2))) := by
        simp only [hi, denseOutput,
          Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest,
          decodeKG_encodeKG, hk, ite_true, complete_edges]
        rfl
      have hne : (denseOutput x).isEmpty = false := by
        rw [hdx]
        cases bitEncode n <;> rfl
      rw [fastReduction, hne]
      simp only [Bool.false_eq_true, ite_false, assembledOutput, hdx, hdc,
        headField, tailField, field_delimit, ite_true, ite_false, List.nil_append,
        List.append_nil]
      simp only [reduceCliqueToSubgraph, hd, hb, ite_true, cliqueInstance,
        hostEdges_eq n bits hb]
      change delimit (bitEncode n) ++ delimit (bitEncode es) ++ delimit (bitEncode k) ++
        bitEncode (pairs k) = delimit (bitEncode n) ++
          (delimit (bitEncode es) ++ (delimit (bitEncode k) ++ bitEncode (pairs k)))
      simp only [List.append_assoc]
    · simp [fastReduction, denseOutput,
        Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.cliqueToDensest,
        reduceCliqueToSubgraph, hd, hb]

end Helpers

/-- **CLIQUE reduces to SUBGRAPH ISOMORPHISM.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SUBGRAPH ISOMORPHISM. -/
public theorem cliqueDec_polyManyOneRed_subgraphIsomorphism :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.cliqueDec subgraphIsomorphismDec
    := by
  refine ⟨fastReduction, poly_fastReduction, fun x => ?_⟩
  rw [fastReduction_eq]
  exact reduceCliqueToSubgraph_correct x

end MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
