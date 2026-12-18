/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Verifier.KeepOrder
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Membership in a canonical Nat row without consuming the row or target -/

namespace Cslib.Complexity.ClosestCanonicalMember

open Turing Function Computability
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat length_encodeNat)
open PolynomialEncoding ClosestValidityTools DensestKSubgraph.Internal

set_option autoImplicit false

/- The immutable source, scan copy, splitter buffer, and binary comparator workspace. -/
inductive K | source | scan | copyTmp | splitTmp | order (k : KeepOrder.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {.source, .scan, .copyTmp, .splitTmp} ∪ Finset.univ.image K.order
  complete k := by cases k <;> simp

/- A finite flag records whether an earlier element matched. -/
inductive Lab
  | copy | restore | loop (found : Bool) | split (found : Bool) (l : PairSplit.Lab)
  | order (found : Bool) (l : KeepOrder.Lab) | clear (found : Bool) | done (found : Bool)
  deriving DecidableEq, Fintype

/- The stack holding the queried canonical Nat word. -/
abbrev target : K := .order (.word .b)

abbrev candidate : K := .order (.word .a)

def splitKeys : SplitKeys K :=
  ⟨.scan, candidate, .splitTmp, by decide, by decide, by decide⟩

def orderEmb : SEmb (fun _ : KeepOrder.K => Bool) (fun _ : K => Bool) where
  e := K.order
  inj _ _ h := K.order.inj h
  ι _ := Equiv.refl Bool

def splitLabel (found : Bool) : PairSplit.Lab → Lab
  | .good => .order found (.copy .a)
  | .bad => .done false
  | l => .split found l

def orderLabel (found : Bool) : KeepOrder.Lab → Lab
  | .done o => .clear (found || decide (o = .eq))
  | l => .order found l

/- Compare each framed entry to the target; the original row is never consumed. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .copy => moveB .source .copyTmp some id .copy .restore
  | .restore => splitB .copyTmp .source .scan some id id .restore (.loop false)
  | .loop found => .peek .scan (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .split found .read) (.goto fun _ => .done found)
  | .split found l => mapS splitKeys.emb (splitLabel found) (PairSplit.prog l)
  | .order found l => mapS orderEmb (orderLabel found) (KeepOrder.prog l)
  | .clear found => cleanS [candidate] (.clear found) (.loop found)
  | .done _ => .halt

private theorem embeds_split (found : Bool) :
    Embeds splitKeys.emb (splitLabel found) PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private theorem embeds_order (found : Bool) :
    Embeds orderEmb (orderLabel found) KeepOrder.prog prog := by
  intro l
  cases l with
  | copy | restore | cmp => exact Or.inl rfl
  | done => exact Or.inr rfl

/- Invariant: the source and target are preserved and temporary subroutines start clean. -/
def st (source scan elem query : List Bool) : K → List Bool
  | .source => source
  | .scan => scan
  | .copyTmp | .splitTmp => []
  | .order k => KeepOrder.st elem query [] [] k

private theorem frame_run (x p r q : List Bool) (found v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.split found .read), v, st x (delimit p ++ r) [] q⟩
      ⟨some (.order found (.copy .a)), v', st x r p q⟩ := by
  obtain ⟨v', hr⟩ := split_run splitKeys (splitLabel found) (embeds_split found) p r
    (st x (delimit p ++ r) [] q) v rfl rfl
  have he : update (update (st x (delimit p ++ r) [] q) splitKeys.src r) splitKeys.dst
      (p ++ st x (delimit p ++ r) [] q splitKeys.dst) = st x r p q := by
    funext k
    cases k with
    | source | scan | copyTmp | splitTmp => simp [splitKeys, st]
    | order k => cases k with
      | temp => rfl
      | work k | word k => cases k <;> simp [splitKeys, st, KeepOrder.st]
  rw [he] at hr
  exact ⟨v', hr⟩

private theorem compare_run (x r : List Bool) (a q : ℕ) (found v : Bool) :
    ∃ v', RunLe prog (3 * (a.size + q.size) + 5)
      ⟨some (.order found (.copy .a)), v, st x r (encodeNat a) (encodeNat q)⟩
      ⟨some (.clear (found || decide (q = a))), v', st x r (encodeNat a) (encodeNat q)⟩ := by
  obtain ⟨v', hr⟩ := KeepOrder.run a q v
  have ha : Agree orderEmb (KeepOrder.st (encodeNat a) (encodeNat q) [] [])
      (st x r (encodeNat a) (encodeNat q)) := by intro k; simp [orderEmb, st]
  have h := embed_to (embeds_order found) hr ha ha (.refl _)
  have hc : (compare a q = .eq) = (q = a) := propext (Nat.compare_eq_eq.trans eq_comm)
  refine ⟨v', ?_⟩
  simpa only [orderLabel, hc] using h

private theorem element_run (x r : List Bool) (a q : ℕ) (found v : Bool) :
    RunLe prog (6 * a.size + 3 * q.size + 9)
      ⟨some (.loop found), v, st x (delimit (encodeNat a) ++ r) [] (encodeNat q)⟩
      ⟨some (.loop (found || decide (q = a))), false, st x r [] (encodeNat q)⟩ := by
  have first : RunLe prog 1
      ⟨some (.loop found), v, st x (delimit (encodeNat a) ++ r) [] (encodeNat q)⟩
      ⟨some (.split found .read), true, st x (delimit (encodeNat a) ++ r) [] (encodeNat q)⟩ := by
    apply (Run.single ?_).le le_rfl
    cases encodeNat a <;> rfl
  obtain ⟨v₁, frame⟩ := frame_run x (encodeNat a) r (encodeNat q) found true
  obtain ⟨v₂, cmp⟩ := compare_run x r a q found v₁
  have clear : RunLe prog (a.size + 1)
      ⟨some (.clear (found || decide (q = a))), v₂, st x r (encodeNat a) (encodeNat q)⟩
      ⟨some (.loop (found || decide (q = a))), false, st x r [] (encodeNat q)⟩ := by
    have hr := ClosestValidityTools.clear_run (M := prog) (a := candidate)
      (self := .clear (found || decide (q = a))) (next := .loop (found || decide (q = a)))
      rfl (st x r (encodeNat a) (encodeNat q)) v₂
    have eq : update (st x r (encodeNat a) (encodeNat q)) candidate [] =
        st x r [] (encodeNat q) := by
      funext k
      cases k with
      | source | scan | copyTmp | splitTmp => rfl
      | order k => cases k with
        | temp => rfl
        | work k | word k => cases k <;> rfl
    rwa [eq, show st x r (encodeNat a) (encodeNat q) candidate = encodeNat a from rfl,
      length_encodeNat] at hr
  exact (((first.trans frame).trans cmp).trans clear).mono (by rw [length_encodeNat]; omega)

/- A scan consumes only the working copy. Its cost is in row and target bit lengths. -/
theorem run_scan (row : List ℕ) (x : List Bool) (q : ℕ) (found v : Bool) :
    RunLe prog (6 * (bitEncode row).length + (3 * q.size + 10) * row.length + 1)
      ⟨some (.loop found), v, st x (bitEncode row) [] (encodeNat q)⟩
      ⟨some (.done (found || decide (q ∈ row))), false, st x [] [] (encodeNat q)⟩ := by
  induction row generalizing found v with
  | nil =>
    have e : (bitEncode ([] : List ℕ)) = [] := rfl
    simp only [e, List.length_nil, Nat.mul_zero, Nat.zero_add, List.not_mem_nil,
      decide_false, Bool.or_false]
    exact (Run.single rfl).le le_rfl
  | cons a row ih =>
    have first := element_run x (bitEncode row) a q found v
    have rest := ih (found || decide (q = a)) false
    have hr := first.trans rest
    have he : bitEncode (a :: row) = delimit (encodeNat a) ++ bitEncode row := rfl
    have hflag : (found || decide (q = a) || decide (q ∈ row)) =
        (found || decide (q ∈ a :: row)) := by
      simp [List.mem_cons, Bool.or_assoc]
    rw [hflag] at hr
    rw [he]
    exact hr.mono (by
      rw [List.length_append, length_delimit, length_encodeNat, List.length_cons, Nat.mul_succ]
      omega)

/- From an intact canonical row and query, answer membership, preserving both words and clearing
all private scratch. This is independent of the decoded number values except for target bit size. -/
theorem run (row : List ℕ) (q : ℕ) (v : Bool) :
    RunLe prog (8 * (bitEncode row).length + (3 * q.size + 10) * row.length + 3)
      ⟨some .copy, v, st (bitEncode row) [] [] (encodeNat q)⟩
      ⟨some (.done (decide (q ∈ row))), false, st (bitEncode row) [] [] (encodeNat q)⟩ := by
  let w := bitEncode row
  have hcopy := copy_run (M := prog) (a := K.source) (b := K.scan) (t := K.copyTmp)
    (first := .copy) (second := .restore) (next := .loop false)
    rfl rfl (by decide) (by decide) (by decide) (st w [] [] (encodeNat q)) v rfl
  have he : update (st w [] [] (encodeNat q)) .scan
      (st w [] [] (encodeNat q) .source ++ st w [] [] (encodeNat q) .scan) =
      st w w [] (encodeNat q) := by
    funext k
    cases k <;> simp [st]
  rw [he] at hcopy
  have hscan := run_scan row w q false false
  simp only [Bool.false_or] at hscan
  exact (hcopy.trans hscan).mono (by dsimp only [w, st]; omega)

end Cslib.Complexity.ClosestCanonicalMember
