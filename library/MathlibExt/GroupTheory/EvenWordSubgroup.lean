/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Even words in the free product of involutions

Folding the factors onto a single copy of the group of order two records the parity of a
word. Its kernel is normal and preserved by arbitrary relabellings of the factors, so both
conjugation and relabelling restrict to endomorphisms of the even-word subgroup.
-/

@[expose] public section

open Monoid Multiplicative
open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)

/-- The free product of one cyclic group of order two for each positive integer. -/
abbrev InvolutionFreeProduct := CoprodI fun _ : ℕ+ => Multiplicative (ZMod 2)

namespace InvolutionFreeProduct

/-- The nonidentity element of the `i`th factor, included in the free product. -/
def letter (i : ℕ+) : InvolutionFreeProduct :=
  CoprodI.of (i := i) (ofAdd 1)

/-- The homomorphism identifying all factors with the same group of order two. -/
def parity : InvolutionFreeProduct →* Multiplicative (ZMod 2) :=
  CoprodI.lift fun _ => MonoidHom.id _

/-- The subgroup of products of an even number of letters, including the empty product. -/
def evenWords : Subgroup InvolutionFreeProduct := parity.ker

/-- The parity of a word counts its letters modulo two, without reducing it first. -/
theorem parity_prod_letter (w : List ℕ+) :
    parity (w.map letter).prod = ofAdd (w.length : ZMod 2) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, List.length_cons, Nat.cast_succ,
      add_comm, ofAdd_add]
    rfl

/-- An element belongs to `evenWords` precisely when some even-length list of indices
represents it. The indices need not be distinct. -/
theorem mem_evenWords_iff (x : InvolutionFreeProduct) :
    x ∈ evenWords ↔ ∃ w : List ℕ+, Even w.length ∧ (w.map letter).prod = x := by
  have hword : ∃ w : List ℕ+, (w.map letter).prod = x := by
    induction x using CoprodI.induction_left with
    | one => exact ⟨[], rfl⟩
    | @mul i m y ih =>
      obtain ⟨w, rfl⟩ := ih
      have h : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = ofAdd 1 := by decide
      rcases h m with rfl | rfl
      · exact ⟨w, by rw [map_one, one_mul]⟩
      · exact ⟨i :: w, rfl⟩
  rw [evenWords, MonoidHom.mem_ker]
  constructor
  · obtain ⟨w, rfl⟩ := hword
    rw [parity_prod_letter, ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]
    exact fun hw => ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rwa [parity_prod_letter, ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]

/-- Relabel the factors by `f`, allowing several factors to have the same image. -/
def relabel (f : ℕ+ → ℕ+) : InvolutionFreeProduct →* InvolutionFreeProduct :=
  CoprodI.lift fun i => CoprodI.of (M := fun _ : ℕ+ => Multiplicative (ZMod 2)) (i := f i)

/-- Relabelling sends the generator at `i` to the generator at `f i`. -/
@[simp] theorem relabel_letter (f : ℕ+ → ℕ+) (i : ℕ+) : relabel f (letter i) = letter (f i) := by
  simp [relabel, letter]

/-- Suppose every endomorphism of the even-word subgroup maps `H` into itself. Then the image
of `H` in the free product is normal, and relabelling the generators by any function on the
positive integers maps this image into itself.

Source: [N. Faroß and S. Volz, *Algorithmic problems in categories of partitions*, ISSAC 2025
(arXiv:2502.05373v1, Proposition 4.6, p. 14) (not read; unverified)][farossVolz2025partitions]. -/
theorem normal_and_relabel_of_fullyInvariant {H : Subgroup evenWords} (hH : IsFullyInvariant H) :
    (H.map evenWords.subtype).Normal ∧
      ∀ f : ℕ+ → ℕ+, (H.map evenWords.subtype).map (relabel f) ≤ H.map evenWords.subtype := by
  constructor
  · have : evenWords.Normal := by unfold evenWords; infer_instance
    have : H.Characteristic := Subgroup.characteristic_iff_map_le.mpr fun e => hH e.toMonoidHom
    infer_instance
  · intro f
    have hparity : parity.comp (relabel f) = parity := by
      ext i m
      simp [relabel, parity]
    let φ : evenWords →* evenWords :=
      ((relabel f).comp evenWords.subtype).codRestrict evenWords fun x => by
        change parity (relabel f x.val) = 1
        rw [← MonoidHom.comp_apply, hparity]
        exact x.property
    rw [Subgroup.map_map]
    have h := Subgroup.map_mono (f := evenWords.subtype) (hH φ)
    rw [Subgroup.map_map] at h
    exact h

end InvolutionFreeProduct
