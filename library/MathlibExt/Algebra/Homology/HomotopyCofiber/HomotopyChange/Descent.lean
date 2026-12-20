/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.HomotopyChange.Isomorphism

/-!
# Changing and composing cofiber descents

A descent consists of a target map and a specific nullhomotopy of its
composite with the defining map. Changing that defining map by h replaces
the nullhomotopy by h followed by the target map, then the original
nullhomotopy. Precomposing the descent with the cofiber isomorphism gives
exactly this new descent. This retains the actual nullhomotopy, which can
affect the chain map even when it does not affect its restriction.
Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v w

namespace HomologicalComplex.homotopyCofiber

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
variable {F G K L : HomologicalComplex C c} {φ ψ : F ⟶ G}
variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]

/-- A homotopy h from φ to ψ transports a nullhomotopy of `ψ ≫ α` to one of `φ ≫ α` by prepending h
postcomposed with α. The inverse prepends the reversed homotopy postcomposed with α. These two
operations are inverse bijections on the specified nullhomotopy data. Source: derived here. -/
def nullHomotopyChangeEquiv (h : Homotopy φ ψ) (α : G ⟶ K) :
    Homotopy (ψ ≫ α) 0 ≃ Homotopy (φ ≫ α) 0 where
  toFun k := (h.compRight α).trans k
  invFun k := (h.symm.compRight α).trans k
  left_inv k := by
    ext i j
    simp only [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.symm_hom,
      Preadditive.neg_comp]
    abel
  right_inv k := by
    ext i j
    simp only [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.symm_hom,
      Preadditive.neg_comp]
    abel

/-- Assume every degree has an incoming edge, `∀ j, ∃ i, c.Rel i j`. Precomposing a descent with
the cofiber change map transports exactly its chosen nullhomotopy. Source: derived here. -/
theorem homotopyChangeMap_desc (h : Homotopy φ ψ) (hc : ∀ j, ∃ i, c.Rel i j)
    (α : G ⟶ K) (k : Homotopy (ψ ≫ α) 0) :
    homotopyChangeMap h hc ≫ desc ψ α k = desc φ α (nullHomotopyChangeEquiv h α k) := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change inlX φ (c.next j) j hj ≫
        ((homotopyChangeMap h hc).f j ≫ (desc ψ α k).f j) = _
      rw [← Category.assoc, inlX_homotopyChangeMap, Preadditive.add_comp, Category.assoc,
        inrX_desc_f, inlX_desc_f, inlX_desc_f]
      rfl
    · change inrX φ j ≫ ((homotopyChangeMap h hc).f j ≫ (desc ψ α k).f j) = _
      rw [← Category.assoc, inrX_homotopyChangeMap, inrX_desc_f, inrX_desc_f]
  · apply ext_from_X' φ j hj
    change inrX φ j ≫ ((homotopyChangeMap h hc).f j ≫ (desc ψ α k).f j) = _
    rw [← Category.assoc, inrX_homotopyChangeMap, inrX_desc_f, inrX_desc_f]

/-- Postcomposing a descent postcomposes each component of its nullhomotopy.
Source: derived here. -/
theorem desc_postcomp (α : G ⟶ K) (h : Homotopy (φ ≫ α) 0) (u : K ⟶ L) :
    desc φ α h ≫ u = desc φ (α ≫ u)
      ((Homotopy.ofEq (Category.assoc φ α u).symm).trans
        ((h.compRight u).trans (Homotopy.ofEq (by simp)))) := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change inlX φ (c.next j) j hj ≫ ((desc φ α h).f j ≫ u.f j) = _
      rw [← Category.assoc, inlX_desc_f, inlX_desc_f]
      change h.hom (c.next j) j ≫ u.f j = 0 + (h.hom (c.next j) j ≫ u.f j + 0)
      simp only [add_zero, zero_add]
    · change inrX φ j ≫ ((desc φ α h).f j ≫ u.f j) = _
      rw [← Category.assoc, inrX_desc_f, inrX_desc_f]
      rfl
  · apply ext_from_X' φ j hj
    change inrX φ j ≫ ((desc φ α h).f j ≫ u.f j) = _
    rw [← Category.assoc, inrX_desc_f, inrX_desc_f]
    rfl

/-- Nullhomotopies of `φ ≫ α` and `φ ≫ β` combine to nullhomotope `φ ≫ (α + β)`. The endpoint
identifications contribute zero homotopy components. Source: derived here. -/
def addNullHomotopy {α β : G ⟶ K} (h : Homotopy (φ ≫ α) 0)
    (k : Homotopy (φ ≫ β) 0) : Homotopy (φ ≫ (α + β)) 0 :=
  (Homotopy.ofEq (by simp only [Preadditive.comp_add])).trans
    ((h.add k).trans (Homotopy.ofEq (by simp only [add_zero])))

omit [DecidableRel c.Rel] [HasHomotopyCofiber φ] in
/-- Addition of nullhomotopies adds their components, with no extra term.
Source: derived here. -/
theorem addNullHomotopy_hom {α β : G ⟶ K} (h : Homotopy (φ ≫ α) 0)
    (k : Homotopy (φ ≫ β) 0) (i j : ι) :
    (addNullHomotopy h k).hom i j = h.hom i j + k.hom i j := by
  change 0 + (h.hom i j + k.hom i j + 0) = h.hom i j + k.hom i j
  simp only [add_zero, zero_add]

/-- Native descent is additive in the target map and the chosen nullhomotopy.
Source: derived here. -/
theorem desc_add {α β : G ⟶ K} (h : Homotopy (φ ≫ α) 0) (k : Homotopy (φ ≫ β) 0) :
    desc φ α h + desc φ β k = desc φ (α + β) (addNullHomotopy h k) := by
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · change inlX φ (c.next j) j hj ≫ ((desc φ α h).f j + (desc φ β k).f j) = _
      rw [Preadditive.comp_add, inlX_desc_f, inlX_desc_f, inlX_desc_f, addNullHomotopy_hom]
    · change inrX φ j ≫ ((desc φ α h).f j + (desc φ β k).f j) = _
      rw [Preadditive.comp_add, inrX_desc_f, inrX_desc_f, inrX_desc_f]
      rfl
  · apply ext_from_X' φ j hj
    change inrX φ j ≫ ((desc φ α h).f j + (desc φ β k).f j) = _
    rw [Preadditive.comp_add, inrX_desc_f, inrX_desc_f, inrX_desc_f]
    rfl

/-- A descent is zero exactly when its target map and all nullhomotopy
components are zero. Source: derived here. -/
theorem desc_eq_zero_iff (α : G ⟶ K) (h : Homotopy (φ ≫ α) 0) :
    desc φ α h = 0 ↔ α = 0 ∧ ∀ i j, h.hom i j = 0 := by
  constructor
  · intro e
    refine ⟨?_, ?_⟩
    · have q := congrArg (fun f : homotopyCofiber φ ⟶ K => inr φ ≫ f) e
      simpa only [inr_desc, comp_zero] using q
    · intro i j
      by_cases hji : c.Rel j i
      · have q := congrArg (fun f : homotopyCofiber φ ⟶ K => inlX φ i j hji ≫ f.f j) e
        simpa only [inlX_desc_f, zero_f, comp_zero] using q
      · exact h.zero i j hji
  · rintro ⟨rfl, hh⟩
    ext j
    by_cases hj : c.Rel j (c.next j)
    · apply ext_from_X φ (c.next j) j hj
      · rw [inlX_desc_f, hh]
        simp only [zero_f, comp_zero]
      · rw [inrX_desc_f]
        simp only [zero_f, comp_zero]
    · apply ext_from_X' φ j hj
      rw [inrX_desc_f]
      simp only [zero_f, comp_zero]

end HomologicalComplex.homotopyCofiber
