/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.TurnstileStreamDefs

/-!
# Merging linear sketches and deleting one occurrence

The prefix promise controls when a stored state represents the matrix product.
The arithmetic is on decoded vectors over the sketch ring, with one seed throughout.
-/

namespace MathlibExt.Probability.Streaming

open scoped Matrix

variable {n s k M : ℕ} {R S : Type*} [CommRing S]

-- Appending signed updates adds their net change, even without a prefix bound.
private theorem frequencyVector_append (u v : List (Fin n × ℤ)) :
    frequencyVector (u ++ v) = frequencyVector u + frequencyVector v := by
  induction v using List.reverseRecOn with
  | nil => simp [frequencyVector]
  | append_singleton v a ih =>
    rw [← List.append_assoc]
    unfold frequencyVector at *
    rw [List.foldl_append, ih, List.foldl_append]
    funext i
    by_cases h : i = a.1 <;> simp [h, add_assoc]

/-- **Merging linear sketches with a common seed.** Let `L` be an `s`-bit linear sketch
with `k` rows over a commutative ring `S` and fix one seed `r`. Let `u` and `v` be signed
streams on `n` coordinates. Assume every prefix of each stream and of their concatenation
has all frequency coordinates between `-M` and `M`. Adding the decoded states gives the
matrix product for the sum `x` of their frequency vectors. Encoding this sum of sketches
gives exactly the state after reading the concatenation.

If both streams are insertion-only, each coordinate of `x` is the sum of the two occurrence
counts, and for every positive natural `p` its moment equals the frequency moment of the
concatenated stream of elements. These identities concern the input vector `x`. -/
public theorem LinearSketch.merge_correct (L : LinearSketch n R S s k M) (r : R)
    (u v : List (Fin n × ℤ)) (hu : IsTurnstileStream M u) (hv : IsTurnstileStream M v)
    (h : IsTurnstileStream M (u ++ v)) :
    let mem := fun (A : StreamingAlgorithm (Fin n × ℤ) R s) (w : List (Fin n × ℤ)) =>
      w.foldl (A.step r) (A.init r)
    let z := L.decode r (mem L.algo u) + L.decode r (mem L.algo v)
    let x := frequencyVector u + frequencyVector v
    L.encode z = mem L.algo (u ++ v) ∧ z = L.matrix r *ᵥ (fun i => (x i : S)) ∧
      (IsInsertionOnly u → IsInsertionOnly v →
        (∀ i, (x i : ℝ) = AMS.freq (u.map Prod.fst) i + AMS.freq (v.map Prod.fst) i) ∧
        ∀ p : ℕ, 0 < p → momentPow x p = (freqMoment p ((u ++ v).map Prod.fst) : ℝ)) := by
  intro mem z x
  have hz : z = L.matrix r *ᵥ (fun i => (x i : S)) := by
    unfold z mem x
    rw [L.decode_eq r u hu, L.decode_eq r v hv, ← Matrix.mulVec_add]
    simp [Pi.add_def]
  refine ⟨?_, hz, ?_⟩
  · unfold mem
    rw [hz, L.memory_eq r _ h, frequencyVector_append]
  · intro hu' hv'
    have hi : IsInsertionOnly (u ++ v) := fun a ha =>
      (List.mem_append.mp ha).elim (hu' a) (hv' a)
    unfold x
    constructor
    · intro i
      simp only [Pi.add_apply, Int.cast_add, (insertionOnly_correspondence (p := 1) u hu').1,
        (insertionOnly_correspondence (p := 1) v hv').1]
    · intro p _
      rw [← frequencyVector_append, (insertionOnly_correspondence (p := p) (u ++ v) hi).2.2]
      simp [freqMoment, AMS.freq, Real.rpow_natCast]

/-- **Deleting one occurrence from a linear sketch.** Fix a seed `r` of an `s`-bit
linear sketch `L` with `k` rows over a commutative ring `S`. Suppose the signed stream `u`
on `n` coordinates and its extension by a unit deletion at `i` both satisfy the prefix
bound `M`. Decoding the extended state subtracts the image of the `i`-th unit vector
from the decoded state of `u`. This includes deletions producing a negative frequency. -/
public theorem LinearSketch.decode_delete (L : LinearSketch n R S s k M) (r : R)
    (u : List (Fin n × ℤ)) (i : Fin n) (hu : IsTurnstileStream M u)
    (h : IsTurnstileStream M (u ++ [(i, -1)])) :
    L.decode r ((u ++ [(i, -1)]).foldl (L.algo.step r) (L.algo.init r)) =
      L.decode r (u.foldl (L.algo.step r) (L.algo.init r)) - L.matrix r *ᵥ Pi.single i 1 := by
  rw [L.decode_eq r _ h, L.decode_eq r _ hu, frequencyVector_append, ← Matrix.mulVec_sub]
  apply congrArg (L.matrix r).mulVec
  funext j
  by_cases he : j = i <;> simp [frequencyVector, he, sub_eq_add_neg]

end MathlibExt.Probability.Streaming
