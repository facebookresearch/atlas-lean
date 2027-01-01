/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Residual
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Data.Finset.Image

/-!
# Translation and reflection of integer point spectra

Translation shifts both endpoints of every ordered pair. Reflection also reverses the
endpoints; the new *positive* difference, not a signed difference in the old order, is
therefore unchanged. Both equalities below are of multisets.
-/

@[expose] public section
namespace Int.Turnpike
open Finset MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

open scoped Pointwise in
/-- **Translate every integer coordinate by the same offset.**

Source: translation operation on point sets, used here to normalize the turnpike input. -/
abbrev shift (c : ℤ) (P : Finset ℤ) := c +ᵥ P

/-- **Reflect every coordinate around the midpoint of `[0,W]`.** For a nonempty normalized
solution with `W` its diameter, this exchanges zero and `W`.

Source: finite-set reflection used by the reconstruction symmetry proof here. -/
def mirror (W : ℤ) (P : Finset ℤ) := P.image (fun x => W-x)

private def shiftPair (c : ℤ) : ℤ × ℤ ↪ ℤ × ℤ :=
  ⟨fun e => (c+e.1,c+e.2),by rintro ⟨a,b⟩ ⟨x,y⟩ h; obtain ⟨l,r⟩ := Prod.mk.inj h; congr <;> omega⟩
private def mirrorPair (W : ℤ) : ℤ × ℤ ↪ ℤ × ℤ :=
  ⟨fun e => (W-e.2,W-e.1),by rintro ⟨a,b⟩ ⟨x,y⟩ h; obtain ⟨l,r⟩ := Prod.mk.inj h; congr <;> omega⟩

private theorem inPairs {P : Finset ℤ} {a b : ℤ} : (a,b) ∈ pairs P ↔ a ∈ P ∧ b ∈ P ∧ a < b := by
  simp [pairs,and_assoc]

/-- **Translation preserves the entire pair-distance multiset.** The distances alone
cannot determine absolute position.

Source: proved here by translating every oriented endpoint pair. -/
theorem distances_shift (c : ℤ) (P : Finset ℤ) : distances (shift c P) = distances P := by
  have eq : pairs (shift c P) = (pairs P).map (shiftPair c) := by
    change pairs (P.image fun x => c + x) = _
    ext ⟨a,b⟩; rw [inPairs,mem_map]; constructor
    · rintro ⟨ha,hb,lt⟩; obtain ⟨x,hx,rfl⟩ := mem_image.mp ha; obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact ⟨(x,y),inPairs.mpr ⟨hx,hy,by omega⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,h,eq⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
      obtain ⟨hx,hy,lt⟩ := inPairs.mp h
      exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,by omega⟩
  simp only [distances_eq_map_pairs,eq,map_val,Multiset.map_map]; congr 1; funext ⟨a,b⟩
  change (c+b-(c+a)).toNat = (b-a).toNat; omega

/-- **Reflection preserves the entire pair-distance multiset.** Both multiplicity and
cardinality are retained; this does not imply that reflection explains every ambiguity.

Source: proved here by reversing and reflecting each oriented pair. -/
theorem distances_mirror (W : ℤ) (P : Finset ℤ) : distances (mirror W P) = distances P := by
  have eq : pairs (mirror W P) = (pairs P).map (mirrorPair W) := by
    ext ⟨a,b⟩; rw [inPairs,mem_map]; constructor
    · rintro ⟨ha,hb,lt⟩; obtain ⟨x,hx,rfl⟩ := mem_image.mp ha; obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact ⟨(y,x),inPairs.mpr ⟨hy,hx,by omega⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,h,eq⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq.symm
      obtain ⟨hx,hy,lt⟩ := inPairs.mp h
      exact ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hx,by omega⟩
  simp only [distances_eq_map_pairs,eq,map_val,Multiset.map_map]; congr 1; funext ⟨a,b⟩
  change (W-a-(W-b)).toNat = (b-a).toNat; omega

/-- **Reflection is its own inverse, even on the empty set.**

Source: involution of point-set reflection, proved here. -/
theorem mirror_twice (W : ℤ) (P : Finset ℤ) : mirror W (mirror W P) = P := by
  simp [mirror,Finset.image_image]

end Int.Turnpike
