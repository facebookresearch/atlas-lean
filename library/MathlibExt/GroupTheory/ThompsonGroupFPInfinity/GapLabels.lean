/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.InverseFaces
public import MathlibExt.GroupTheory.ThompsonGroupFPInfinity.MorseOrder
public import Mathlib.Data.List.OfFn

/-!
# Gap coordinates for the group-ring cube labels

Taking successive gaps identifies strictly increasing `n`-tuples of naturals
with arbitrary length-`n` lists of naturals. In particular the combinatorial
matching can be applied to the actual basis of the cubical complex.
-/

@[expose] public section

namespace ThompsonCubical

/-- Convert increasing leaf indices, starting at lower bound `b`, into gaps. -/
def encode (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => (j - b) :: encode (j + 1) l

private theorem encode_length (b : ℕ) (l : List ℕ) : (encode b l).length = l.length := by
  induction l generalizing b <;> simp [encode, *]

private theorem decode_length (b : ℕ) (l : List ℕ) : (indices b l).length = l.length := by
  induction l generalizing b <;> simp [indices, *]

private theorem encode_indices (b : ℕ) (l : List ℕ) : encode b (indices b l) = l := by
  induction l generalizing b <;> simp [encode, indices, *]

private theorem indices_encode {b : ℕ} {l : List ℕ} (hs : l.Pairwise (· < ·))
    (hb : ∀ j ∈ l, b ≤ j) : indices b (encode b l) = l := by
  induction l generalizing b with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hj, ht⟩ := List.pairwise_cons.mp hs
    have hbj := hb j List.mem_cons_self
    simp only [encode, indices, Nat.add_sub_of_le hbj, List.cons.injEq, true_and]
    exact ih ht hj

private def listLabel (n : ℕ) (l : List ℕ) (hs : l.Pairwise (· < ·)) (hlen : l.length = n) :
    Label n := OrderEmbedding.ofStrictMono (fun i ↦ l[i.val]'(by omega)) (fun i j hij ↦
      List.pairwise_iff_get.mp hs ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)

private theorem listLabel_list (n : ℕ) (l : List ℕ) (hs : l.Pairwise (· < ·)) (hl : l.length = n) :
    List.ofFn (listLabel n l hs hl) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

/-- Read the gaps from a strictly increasing tuple. -/
def gapList {n : ℕ} (σ : Label n) : List ℕ := encode 0 (List.ofFn σ)

/-- A cube has one gap per direction. -/
theorem gapList_length {n : ℕ} (σ : Label n) : (gapList σ).length = n := by
  rw [gapList, encode_length, List.length_ofFn]

/-- The gap coordinates recover all original indices. -/
theorem indices_gapList {n : ℕ} (σ : Label n) : indices 0 (gapList σ) = List.ofFn σ :=
  indices_encode (List.pairwise_ofFn.mpr σ.strictMono) (fun _ _ ↦ Nat.zero_le _)

/-- Gaps distinguish cube labels of the same dimension. -/
theorem gapList_injective (n : ℕ) : Function.Injective (@gapList n) := by
  intro σ τ h
  have e := congrArg (indices 0) h
  rw [indices_gapList, indices_gapList] at e
  exact DFunLike.ext' (List.ofFn_injective e)

/-- Any length-`n` gap list occurs as the coordinates of an `n`-cube. -/
theorem exists_gapList {n : ℕ} (l : List ℕ) (hl : l.length = n) : ∃ σ : Label n, gapList σ = l := by
  let σ := listLabel n (indices 0 l) (indices_pairwise ..) ((decode_length ..).trans hl)
  refine ⟨σ, ?_⟩
  change encode 0 (List.ofFn (listLabel ..)) = l
  rw [listLabel_list, encode_indices]

/-- Decoding at any base index is injective. -/
theorem indices_injective (b : ℕ) : Function.Injective (indices b) :=
  Function.LeftInverse.injective (encode_indices b)

end ThompsonCubical
