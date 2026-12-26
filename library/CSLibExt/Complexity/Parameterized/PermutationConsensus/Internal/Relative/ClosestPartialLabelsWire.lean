/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestPatternWorklist
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestDummyLabels
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.SparsePermutationExtension
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationPaddedDistanceScan
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Tables.PermutationSupportList
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.AssignmentChildrenOrder

/-! # Closest Partial Labels Wire -/

@[expose] public section

namespace Cslib.Complexity.ClosestPartialLabels

open Equiv Equiv.Perm Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus.ClosestSearch
open PermutationOrbitMinimum (table unary)

/- Field order in the frozen node format. Only `slots` varies between child payloads. -/
inductive Field | pattern | targets | marker | realSize | slotSize | ambientSize | radius | slots
  deriving DecidableEq

/- Immutable framed fields, in their exact wire order. -/
def contextFields : List Field := [.pattern, .targets, .marker, .realSize, .slotSize,
  .ambientSize, .radius]

/- Raw contents of a canonical context field or packed slot table. -/
def fieldBits {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (p : Partial n k) : Field → List Bool
  | .pattern => table a
  | .targets => bitEncode (qs.map PermutationPaddedDistance.values)
  | .marker => bitEncode n
  | .realSize => List.replicate n true
  | .slotSize => List.replicate k true
  | .ambientSize => List.replicate (n+k) true
  | .radius => List.replicate rad true
  | .slots => bitEncode (packedSlots p)

/- The exact seven-frame immutable context in a partial-label worklist. -/
def context {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) : List Bool :=
  contextFields.flatMap fun f => delimit (fieldBits a rad qs (fun _ => none) f)

/- Exact node payload before the outer `DepthFirst` frame. -/
def wireNode {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (node : PatternNode n k) : List Bool :=
  context a rad qs ++ delimit (bitEncode (packedSlots node.2)) ++ List.replicate node.1 true

lemma context_eq_fields {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ)
    (qs : List (Perm (Fin n))) (p : Partial n k) :
    context a rad qs = contextFields.flatMap (fun f => delimit (fieldBits a rad qs p f)) := rfl

lemma wire_eq_fields {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n)))
    (node : PatternNode n k) : wireNode a rad qs node =
    ((contextFields ++ [Field.slots]).flatMap (fun f => delimit (fieldBits a rad qs node.2 f))) ++
      List.replicate node.1 true := by
  simp only [wireNode, context_eq_fields a rad qs node.2, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, fieldBits]

lemma context_eq_frames {n k : ℕ} (a : Perm (Fin k)) (rad : ℕ) (qs : List (Perm (Fin n))) :
    context a rad qs = delimit (table a) ++ delimit (bitEncode (qs.map
      PermutationPaddedDistance.values)) ++
      delimit (bitEncode n) ++ delimit (List.replicate n true) ++ delimit (List.replicate k true) ++
      delimit (List.replicate (n+k) true) ++ delimit (List.replicate rad true) := by
  simp [context, contextFields, fieldBits, List.append_assoc]

/- The graph of the slot labels is the injection used for sparse extension. -/
def injection {n k : ℕ} (p : Partial n k) (e : Fin k ↪ Fin n) (h : Compatible p e) : Fin k ↪ Fin
  (n+k) :=
  (labelEmbedding p e h).trans finSumFinEquiv.toEmbedding

lemma injection_code {n k : ℕ} (p : Partial n k) (e : Fin k ↪ Fin n) (h : Compatible p e) :
    bitEncode (dummyFill n 0 (packedSlots p)) =
      PermutationTableInverse.FindPosition.injectionTable (injection p e h) := by
  rw [dummyFill_packedSlots p e h]
  simp [PermutationTableInverse.FindPosition.injectionTable, PermutationTableCompose.encodeRow,
    List.map_ofFn, Function.comp_def, injection]

/- Sparse candidate in the ambient index ordering used by the padded scan. -/
noncomputable def candidate {n k : ℕ} (a : Perm (Fin k)) (p : Partial n k) (e : Fin k ↪ Fin n)
    (h : Compatible p e) : Perm (Fin (n+k)) := a.viaEmbedding (injection p e h)

private lemma via_trans_equiv {α β γ : Type*} (a : Perm α) (e : α ↪ β) (f : β ≃ γ) :
    (a.viaEmbedding e).viaEmbedding f.toEmbedding = a.viaEmbedding (e.trans f.toEmbedding) := by
  apply Equiv.ext
  intro z
  obtain ⟨y, rfl⟩ := f.surjective z
  change (a.viaEmbedding e).viaEmbedding f.toEmbedding (f.toEmbedding y) = _
  rw [viaEmbedding_apply]
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [viaEmbedding_apply]
    change _ = a.viaEmbedding (e.trans f.toEmbedding) ((e.trans f.toEmbedding) x)
    rw [viaEmbedding_apply]
    rfl
  · have hnot : f y ∉ Set.range (e.trans f.toEmbedding) := by
      rintro ⟨x, hx⟩
      exact hy ⟨x, f.injective hx⟩
    rw [viaEmbedding_apply_of_notMem _ _ _ hy, viaEmbedding_apply_of_notMem _ _ _ hnot]
    rfl

lemma padded_eq_extended {n k : ℕ} (q : Perm (Fin n)) :
    PermutationFixedPadding.padded q k =
      ((extendTarget q : Perm (Fin n ⊕ Fin k)).viaEmbedding finSumFinEquiv.toEmbedding) := by
  change q.viaEmbedding (Fin.castAddEmb k) =
    Equiv.Perm.viaEmbedding (Equiv.sumCongr q (Equiv.refl (Fin k))) finSumFinEquiv.toEmbedding
  rw [sumCongr_refl_eq_viaEmbedding, via_trans_equiv]
  congr 1

lemma distance_eq_tableCost {n k : ℕ} (a : Perm (Fin k)) (p : Partial n k)
    (e : Fin k ↪ Fin n) (h : Compatible p e) (q : Perm (Fin n)) :
    PermutationRelativeDistance.distance (candidate a p e h) (PermutationFixedPadding.padded q k) =
      tableCost a p (extendTarget q : Perm (Fin n ⊕ Fin k)) := by
  rw [tableCost_eq a p _ e h]
  unfold PermutationRelativeDistance.distance candidate injection assignmentCost
  rw [padded_eq_extended, ← via_trans_equiv]
  let F := (viaEmbeddingHom (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n+k)).toEmbedding)
  change moveCount ((F (a.viaEmbedding (labelEmbedding p e h)))⁻¹ * F (extendTarget q)) = _
  rw [← map_inv, ← map_mul]
  exact moveCount_viaEmbedding _ _

lemma firstFailing_eq_find {n k : ℕ} (a : Perm (Fin k)) (p : Partial n k)
    (e : Fin k ↪ Fin n) (h : Compatible p e) (qs : List (Perm (Fin n))) (rad : ℕ) :
    ((qs.map (fun q => (extendTarget q : Perm (Fin n ⊕ Fin k)))).find?
      (fun b => decide (rad < tableCost a p b))) =
    (PermutationPaddedDistanceScan.firstFailing k (candidate a p e h) qs rad).map extendTarget := by
  rw [List.find?_map]
  congr 1
  apply List.find?_congr rfl
  intro q _
  simp [PermutationPaddedDistance.accepts, ← distance_eq_tableCost a p e h q]
  by_cases hc : PermutationRelativeDistance.distance (candidate a p e h)
      (PermutationFixedPadding.padded q k) ≤ rad
  · simp [hc, Nat.not_lt_of_ge hc]
  · simp [hc, Nat.lt_of_not_ge hc]

lemma supportValues_extended {n k : ℕ} (q : Perm (Fin n)) :
    AssignmentChildren.supportValues (extendTarget q : Perm (Fin n ⊕ Fin k)) =
      PermutationSupportList.supportValues q := by
  simp only [AssignmentChildren.supportValues, PermutationSupportList.supportValues,
    Equiv.sumCongr_apply, Sum.map_inl]
  congr 1
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact not_congr ⟨Sum.inl.inj, congrArg Sum.inl⟩

lemma gap_eq {n k : ℕ} (p : Partial n k) :
    ClosestGapCheck.test n (packedSlots p) 0 = (fillIncreasing n (partialValues p) 0).isSome := by
  rw [ClosestGapCheck.test, readSlots_packedSlots]

end Cslib.Complexity.ClosestPartialLabels
