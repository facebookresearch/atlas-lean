/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Coefficients
import Mathlib.Tactic

/-!
# The Bockstein of a smash cochain
-/

public noncomputable section
open CategoryTheory HomologicalComplex
open MathlibExt.AlgebraicGeometry.MotivicBocksteinModels (modInjectionAdd)
namespace CellularCohomology.MooreSmash
variable (p n k j : ℕ) (hp : 0 < p)
local notation "K" => complex p n k (ZMod p)

abbrev cycle (x : Co (ZMod p) k j) : (K).cycles j :=
  (K).moduleCatCyclesMk x (j + 1) (by simp) (by rw [mod_d]; rfl)

lemma cycle_read (x : Co (ZMod p) k j) : (K).iCycles j (cycle p n k j x) = x :=
  (K).iCycles_moduleCatCyclesMk ..

abbrev beta := (row_exact p n k hp).δ j (j + 1) rfl

/-- **The Bockstein on a Moore smash power is the signed cell operator.**
For $p>0$, under the cellular coordinates modulo $p$, the connecting map from the
$p^2$ coefficient sequence takes $x$ to $Dx$ in the next degree. Thus in degree $kn+j$
the cohomology is the space of functions on the $j$-upper-cell words. For $k\ge1$ the two
output coordinates, by the first factor, are $(-1)^nDx_0$ and $x_0-(-1)^nDx_1$, with $x_1$
absent at $j=0$; the empty word at $k=0$ has no first factor.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310, with the Bockstein convention on printed p. 303. The same
coefficient calculation for nonprime positive moduli is derived here. -/
theorem beta_read (x : (K).homology j) :
    (modCoord p n k (j + 1)).hom (beta p n k j hp x) = diff n k j ((modCoord p n k j).hom x) := by
  obtain ⟨z, rfl⟩ := (K).moduleCat_homologyπ_surjective j x
  let a := (K).iCycles j z
  let t : Co (ZMod (p * p)) k j := fun i =>
    ((ZMod.castHom_surjective (dvd_mul_right p p)) (a i)).choose
  have ht : red p ∘ t = a := funext fun i =>
    ((ZMod.castHom_surjective (dvd_mul_right p p)) (a i)).choose_spec
  let b := cycle p n k (j + 1) (diff n k j a)
  have hb : (K).iCycles (j + 1) b = diff n k j a := cycle_read ..
  have h := (row_exact p n k hp).moduleCat_δ_homologyπ j (j + 1) rfl z t
    (show red p ∘ t = a from ht) b (by
      change modInjectionAdd p ∘ ((K).iCycles (j + 1) b) =
        (complex p n k (ZMod (p * p))).d j (j + 1) t
      rw [hb, ← ht, diff_natural, d_apply]; funext i; exact inc_red p _)
  change (modCoord p n k (j + 1)).hom (((row_exact p n k hp).δ j (j + 1) rfl).hom _) = _
  rw [h, mod_class, mod_class]; exact hb

end CellularCohomology.MooreSmash
