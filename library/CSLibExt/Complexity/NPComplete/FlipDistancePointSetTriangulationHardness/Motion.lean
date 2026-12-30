/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.AccessHeight

/-!
# Changing one pair at an exposed hub

Descend from a fixed core toward the lifting for the selected pair. Expand this one
walk with either choice of paths. At the common destination change the path using
the near spokes. Reverse the second expansion to restore the exterior.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry Internal.Diameter

/-- Upper bound for processing one pair, including both core walks. -/
def price (n : ℕ) := 4 * span n + 2 * (coreBound n).choose 2

variable {n : ℕ} {I : Instance} {t : Coeff n} {M : Model t I} {w : Option (Fin n)}

namespace Core

/-- The drawing with every cap in its initial fan state for this exposure. -/
abbrev stage (C : Core M w) (G : Graph C.small) (b : Slot n → Bool) :=
  M.draw w (fun _ => initial n) b (G.map C.embed)

/-- Distinct labels for the cubic perturbation, taken from the full vertex list. -/
noncomputable def label (C : Core M w) (i : Fin C.small.1) : ℝ := (number n (C.vertex i)).val

/-- The label function is injective. -/
theorem label_inj (C : Core M w) : Function.Injective C.label := by
  intro i j h
  have he := (number n).injective (Fin.ext (Nat.cast_injective h))
  exact C.embed.injective (M.idx.symm.injective he)

/-- In a clean model, change one pair at its exposed hub and restore the initial
exterior, starting at any core triangulation containing the rim. -/
theorem change (ht : Clean t) (e : Slot n) (s : Bool) (C : Core M (some (pole e s)))
    {G : Graph C.small} (hg : IsTriangulation C.small G) (hr : C.rim ≤ G)
    {b c : Slot n → Bool} (h : ∀ f, f ≠ e → b f = c f) :
    Moves I (C.stage G b) (C.stage G c) (price n) := by
  have gp := M.gp ht C.three_full
  have hp := C.gp gp
  have hs := C.raised_support ht e s
  obtain ⟨v,hv⟩ := refine_exists hp C.label_inj (C.liftZ (raised t e s))
  have pr : Protected C.small v C.rim :=
    protect fun a b h => Low.refine hp (C.rim_low ht hs a b h) hv
  obtain ⟨H,hH,hf,hR,walk⟩ := (C.partition ht).descend_expand hp gp C.three hv.generic
    (hv.strict (C.strict hs)) pr hg hr
  have run (b) : Moves I (C.stage G b) (C.stage H b) ((coreBound n).choose 2) := by
    have h := walk _ (C.filling ht (fun _ => initial n) b hg hr)
    rw [C.expand_eq,C.expand_eq] at h
    obtain ⟨p,hl⟩ := h
    exact ⟨p,hl.trans (Nat.choose_le_choose _ C.size)⟩
  have tri (b) : IsTriangulation I (C.stage H b) := C.triangulation ht _ _ hH hR
  have join (b) : M.Joined e s (C.stage H b) := C.joined ht hH hv hf _ _
  have middle := M.zipper e (some (pole e s)) (fun _ => initial n) (H.map C.embed) s ht gp
    h (tri b) (tri c) (join b) (join c)
  obtain ⟨p,hl⟩ := ((run b).add middle).add (run c).reverse
  exact ⟨p,by unfold price; omega⟩

/-- In a clean model with either incident hub exposed, two drawings over the same
triangulated core containing its rim are within `price n` flips if their bits agree
away from `e`. -/
theorem change_at (ht : Clean t) (e : Slot n) {u : Fin n} (hu : u = e.lo ∨ u = e.hi)
    (C : Core M (some u)) {G : Graph C.small} (hg : IsTriangulation C.small G) (hr : C.rim ≤ G)
    {b c : Slot n → Bool} (h : ∀ f, f ≠ e → b f = c f) :
    Moves I (C.stage G b) (C.stage G c) (price n) := by
  rcases hu with rfl | rfl
  · exact Core.change ht e false C hg hr h
  · exact Core.change ht e true C hg hr h

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
