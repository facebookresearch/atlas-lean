/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.PackedReach
public import Domains.Biology.Phylogenetics.FewReticulation.CachedSplits

/-!
# Packed three-reticulation census

Evaluate each incidence assignment using its four source masks and three closed rows. The
ordered split recurrence is unchanged; the finite-set sums are transported to six-bit words
before the individual certificates are checked.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalFast

open NormalCoreBlocks NormalForestCensus NormalCoreCensus

/-- Evaluate one incidence fibre with the three reachability rows shared. -/
def incidence (x : ℕ) (o : Owner 3) : ℕ :=
  if allMarks.all (fun m => o m != some m.1) then
    let d := fun i => source o (some i)
    if valid o then
      let value := tabulated x (banned o)
      value (source o none) * (value (d 0) * value (d 1) * value (d 2))
    else 0
  else 0

/-- Packing and sharing the rows preserves each fibre's exact weight. -/
theorem incidence_eq (x : ℕ) (o : Owner 3) : incidence x o = term x o := by
  have all : (allMarks.all (fun m => o m != some m.1)) = true ↔ ∀ m, o m ≠ some m.1 := by
    simp only [List.all_eq_true, bne_iff_ne]
    exact ⟨fun h m => h m (by decide +revert), fun h m _ => h m⟩
  simp only [incidence, term, all, valid_spec, tabulated_eq, optValue_eq, decode_source,
    banned_spec,
    Fintype.prod_option, Fin.prod_univ_three]

/-- Sum an incidence dimension in root-first order. -/
def sumSlots (f : S → ℕ) := f none + (f (some 0) + f (some 1) + f (some 2))

private theorem slots_eq (f : S → ℕ) : sumSlots f = ∑ i, f i := by
  simp [sumSlots, Fintype.sum_option, Fin.sum_univ_three]

/-- Fix four source slots and sum the last two. These small, independent fibres are useful
for the high-multiplicity root prefixes. -/
def slice (x : ℕ) (a b c d : S) := sumSlots fun e => sumSlots fun f =>
  incidence x (owner a b c d e f)

/-- Packed subcensus for three fixed source choices. -/
def prefixValue (x : ℕ) (a b c : S) := sumSlots (slice x a b c)

/-- The reference and packed prefix sums count exactly the same core assignments. -/
theorem prefix_eq (x : ℕ) (a b c : S) : prefixValue x a b c = block x a b c := by
  simp only [prefixValue, slice, slots_eq, incidence_eq, block]

/-- Certifying both values of the packed prefix certifies the reference prefix. -/
theorem prefix_certificate (a b c : S) {n w : ℕ}
    (h : (prefixValue 1 a b c, prefixValue 1000000 a b c) = (n, w)) :
    (block 1 a b c, block 1000000 a b c) = (n, w) := by
  simpa only [prefix_eq] using h

/-- Combine both census weights along one component choice using already certified subtotals. -/
theorem sumSlots_pair (f g : S → ℕ) {n₀ n₁ n₂ n₃ w₀ w₁ w₂ w₃ : ℕ}
    (h₀ : (f none, g none) = (n₀, w₀))
    (h₁ : (f (some 0), g (some 0)) = (n₁, w₁))
    (h₂ : (f (some 1), g (some 1)) = (n₂, w₂))
    (h₃ : (f (some 2), g (some 2)) = (n₃, w₃)) :
    (sumSlots f, sumSlots g) = (n₀ + (n₁ + n₂ + n₃), w₀ + (w₁ + w₂ + w₃)) := by
  apply Prod.ext
  · exact congrArg₂ Nat.add (Prod.mk.inj h₀).1
      (congrArg₂ Nat.add (congrArg₂ Nat.add (Prod.mk.inj h₁).1 (Prod.mk.inj h₂).1)
        (Prod.mk.inj h₃).1)
  · exact congrArg₂ Nat.add (Prod.mk.inj h₀).2
      (congrArg₂ Nat.add (congrArg₂ Nat.add (Prod.mk.inj h₁).2 (Prod.mk.inj h₂).2)
        (Prod.mk.inj h₃).2)

/-- Add the two weights of four disjoint fourth-slot fibres. The eight supplied numbers are
independently checked; this combination does not re-evaluate any fibre. -/
theorem collect_slices (a b c : S) {n₀ n₁ n₂ n₃ w₀ w₁ w₂ w₃ : ℕ}
    (h₀ : (slice 1 a b c none, slice 1000000 a b c none) = (n₀, w₀))
    (h₁ : (slice 1 a b c (some 0), slice 1000000 a b c (some 0)) = (n₁, w₁))
    (h₂ : (slice 1 a b c (some 1), slice 1000000 a b c (some 1)) = (n₂, w₂))
    (h₃ : (slice 1 a b c (some 2), slice 1000000 a b c (some 2)) = (n₃, w₃)) :
    (block 1 a b c, block 1000000 a b c) = (n₀ + (n₁ + n₂ + n₃), w₀ + (w₁ + w₂ + w₃)) := by
  exact prefix_certificate a b c (sumSlots_pair _ _ h₀ h₁ h₂ h₃)

end Domains.Biology.Phylogenetics.FewReticulation.NormalFast
