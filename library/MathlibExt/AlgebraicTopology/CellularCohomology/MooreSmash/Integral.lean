/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularCohomology.MooreSmash.Normal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# Integral cohomology and its marked residue coordinates
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CellularCohomology.MooreSmash
variable (p n k j : ℕ) (hp : 0 < p)
local notation "I" => complex p n (k + 1) ℤ

private lemma packed_closed (z : Co ℤ k j) :
    (I).d (j + 1) (j + 2) ((packed n k j).toIntLinearMap z) = 0 := by
  rw [d_apply]; change p • diff n (k + 1) (j + 1) (pack n k j z) = 0
  rw [closed_pack, nsmul_zero]

def integralClass : Co ℤ k j →ₗ[ℤ] (I).homology (j + 1) :=
  (I).moduleCatHomologyClass (m := j + 2) (by simp) _ (packed_closed p n k j)

lemma integralClass_cycle (z : Co ℤ k j) : integralClass p n k j z = (I).homologyπ (j + 1)
    ((I).moduleCatCyclesMk (pack n k j z) (j + 2) (by simp) (by
      rw [d_apply, closed_pack, nsmul_zero])) :=
  (I).moduleCatHomologyClass_apply _ _ (packed_closed p n k j) z

private lemma normalized (hp : 0 < p) {i : ℕ} {x : Co ℤ (k + 1) i} (h : (I).d i (i + 1) x = 0) :
    diff n (k + 1) i x = 0 := by
  rw [d_apply] at h; exact nsmul_right_injective hp.ne' (h.trans (nsmul_zero p).symm)

lemma integralClass_onto (hp : 0 < p) : Function.Surjective (integralClass p n k j) := by
  apply (I).moduleCatHomologyClass_surjective; intro x hx
  exact ⟨x ∘ Sum.inr, ((closed_iff n k j x).mp (normalized p n k hp hx)).symm⟩

lemma integralClass_zero (z : Co ℤ k j) : integralClass p n k j z = 0 ↔ ∀ a, (p : ℤ) ∣ z a := by
  rw [integralClass, moduleCatHomologyClass_eq_zero_iff _ _ _ _ (show
    (ComplexShape.up ℕ).prev (j + 1) = j by simp)]
  constructor
  · rintro ⟨y, h⟩ a; rw [d_apply] at h
    exact ⟨diff n (k + 1) j y (.inr a), (congrFun h (.inr a)).symm.trans (nsmul_eq_mul ..)⟩
  · intro h; let w : Co ℤ k j := fun a => (h a).choose
    have hw : p • w = z := funext fun a => (nsmul_eq_mul p (w a)).trans (h a).choose_spec.symm
    refine ⟨insertLower k j w, ?_⟩; rw [d_apply, diff_insert]
    exact (map_nsmul (packed n k j) p w).symm.trans (congrArg (packed n k j) hw)

private abbrev reduceWords : Co ℤ k j →+ Co (ZMod p) k j := (Int.castAddHom (ZMod p)).compLeft _

private lemma reduce_onto : Function.Surjective (reduceWords p k j) := by
  intro x; exact ⟨fun a => (ZMod.intCast_surjective (x a)).choose,
    funext fun a => (ZMod.intCast_surjective (x a)).choose_spec⟩

private lemma sameKernel :
    (integralClass p n k j).toAddMonoidHom.ker = (reduceWords p k j).ker := by
  ext z; change integralClass p n k j z = 0 ↔ reduceWords p k j z = 0
  rw [integralClass_zero]; constructor
  · exact fun h => funext fun a => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h a)
  · exact fun h a => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun h a)

/-- **The positive-excess integral cohomology of a Moore smash power is a residue group.**
For $k+1$ factors of lower degree $n>0$ and attaching degree $p>0$, reduced integral cohomology
in degree $(k + 1)n+j+1$ is one copy of $\mathbb Z/p$ for each choice of $j$ upper cells among
$k$ factors. The coordinate of a cocycle is its upper-first part reduced modulo $p$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.E, Exercise 3, printed p. 310. The marked residue description and its extension to positive
nonprime attaching degrees are derived here. -/
def integralCoord (hp : 0 < p) : (I).homology (j + 1) ≃+ Co (ZMod p) k j :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (integralClass_onto p n k j hp)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (sameKernel p n k j)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (reduce_onto p k j)))

lemma integral_read (z : Co ℤ k j) : integralCoord p n k j hp (integralClass p n k j z) =
    fun a => (z a : ZMod p) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (integralClass p n k j).toAddMonoidHom
    (integralClass_onto p n k j hp)
  let g := (QuotientAddGroup.quotientAddEquivOfEq (sameKernel p n k j)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (reduce_onto p k j))
  change g (e.symm (e (QuotientAddGroup.mk z))) = _
  rw [e.symm_apply_apply]; rfl

lemma bottom_zero (hp : 0 < p) : IsZero ((I).homology 0) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr; apply subsingleton_of_forall_eq 0; intro x
  obtain ⟨z, rfl⟩ := (I).moduleCat_homologyπ_surjective 0 x
  have hz := (closed_first n k _).mp (normalized p n k hp ((I).iCycles_d_apply 0 1 z))
  have e : z = 0 := (I).moduleCat_iCycles_injective 0 (hz.trans (map_zero _).symm)
  rw [e, map_zero]

end CellularCohomology.MooreSmash
