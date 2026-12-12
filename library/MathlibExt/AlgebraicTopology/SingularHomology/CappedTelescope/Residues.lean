/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.StagePair
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Integral residues at finite capped stages
-/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicTopology
namespace CappedTelescope

variable {n p : ℕ} (g : TopCat.sphere.{0} n ⟶ TopCat.sphere n) (hn : n ≠ 0)
abbrev R (i k : ℕ) := (pair g i).homology Z k
abbrev coord := sphereHomologyDiagonalIso Z n hn
abbrev pos (i : ℕ) := collapseIso g i n ≪≫ coord hn
abbrev mark (i : ℕ) : ℤ →+ R g i n := ((pos g hn i).inv ≫ (pair g i).homologyπ Z n).hom

variable (hp : p ≠ 0) (deg : (H n).map g = p • 𝟙 _)

include hp deg in
lemma mark_onto (i : ℕ) : Function.Surjective (mark g hn i) := by
  exact ((AddCommGrpCat.epi_iff_surjective _).mp (onto_rel g hn hp deg i n)).comp
    ((AddCommGrpCat.epi_iff_surjective (pos g hn i).inv).mp inferInstance)

include deg in
private lemma first_pos (i : ℕ) : (H n).map (finite g i).hom ≫ (pos g hn i).hom =
    p ^ i • (coord hn).hom := by
  rw [Iso.trans_hom, ← Category.assoc, first_action g p n deg,
    Preadditive.nsmul_comp, Category.id_comp]

include deg in
lemma mark_zero (i : ℕ) (a : ℤ) : mark g hn i a = 0 ↔ (p ^ i : ℤ) ∣ a := by
  have ex := (ShortComplex.ab_exact_iff _).mp ((pair g i).homology_exact₂ Z n)
  let e := pos g hn i
  have hr (z : (H n).obj (TopCat.sphere n)) :
      e.hom ((H n).map (finite g i).hom z) = (p ^ i : ℤ) * (coord hn).hom z := by
    have h := ConcreteCategory.congr_hom (first_pos g hn deg i) z
    exact h.trans (by change p ^ i • (coord hn).hom z = _; simp)
  constructor
  · intro ha; obtain ⟨z, hz⟩ := ex (e.inv a) ha
    refine ⟨(coord hn).hom z, ?_⟩
    exact (show e.hom (e.inv a) = a from ConcreteCategory.congr_hom e.inv_hom_id a).symm.trans
      ((congrArg e.hom hz).symm.trans (hr z))
  · rintro ⟨z, rfl⟩
    let b := (coord hn).inv z
    have h : e.inv ((p ^ i : ℤ) * z) = (H n).map (finite g i).hom b := by
      apply (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
      rw [hr, show (coord hn).hom b = z from ConcreteCategory.congr_hom (coord hn).inv_hom_id z]
      exact ConcreteCategory.congr_hom e.inv_hom_id _
    change (pair g i).homologyπ Z n (e.inv _) = 0
    rw [h]; exact ConcreteCategory.congr_hom ((pair g i).homologyMap_hom_homologyπ Z n) b

/-- **The finite uncapped telescope relative to its initial sphere has cyclic homology in
its sphere dimension.**
In a telescope of $i$ consecutive degree-$p$ maps of a positive-dimensional sphere,
relative integral homology modulo the first sphere is cyclic of order $p^i$. The isomorphism
from the residues uses the fundamental class in the last sphere as its generator. For $i=0$
the pair is a sphere relative to itself and the residue group is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the finite capped stages
at a prime. The marked relative calculation for arbitrary positive degree is derived here. -/
def residue (i : ℕ) : ZMod (p ^ i) ≃+ R g i n := by
  let m := mark g hn i
  let q := ZMod.lift (p ^ i) ⟨m, (mark_zero g hn deg i _).mpr (by simp)⟩
  have read (a : ℤ) : q (a : ZMod (p ^ i)) = m a := ZMod.lift_coe ..
  apply AddEquiv.ofBijective q; constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx; obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [read] at hx; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    simpa using (mark_zero g hn deg i a).mp hx
  · intro x; obtain ⟨a, ha⟩ := mark_onto g hn hp deg i x
    exact ⟨a, (read a).trans ha⟩

lemma residue_read (i : ℕ) (a : ℤ) : residue g hn hp deg i (a : ZMod (p ^ i)) = mark g hn i a := by
  let m := mark g hn i
  have h : m ((p ^ i : ℕ) : ℤ) = 0 := (mark_zero g hn deg i _).mpr (by simp)
  exact ZMod.lift_coe (p ^ i) ⟨m, h⟩ a

lemma quotient_natural {P Q : SSetPair.{0}} (u : P ⟶ Q) (k : ℕ) :
    P.homologyπ Z k ≫ SSetPair.homologyMap u Z k = SSet.homologyMap u.hom.right Z k ≫
      Q.homologyπ Z k := by
  let F := HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) k
  change F.map (P.chainComplexπ Z) ≫ F.map (SSetPair.chainComplexMap u Z) =
    F.map (SSet.chainComplexMap u.hom.right Z) ≫ F.map (Q.chainComplexπ Z)
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (((SSetPair.chainComplexFunctorπ _).app Z).naturality u).symm

include deg in
lemma mark_next (i : ℕ) (a : ℤ) : SSetPair.homologyMap (pairStep g i) Z n (mark g hn i a) =
    mark g hn (i + 1) (p * a) := by
  let u := (H n).map (extend g i).right
  have c : u ≫ (pos g hn (i + 1)).hom = p • (pos g hn i).hom := by
    change (H n).map _ ≫ (collapseIso g _ n).hom ≫ (coord hn).hom = _
    rw [collapseIso_hom, ← Category.assoc, ← Functor.map_comp, extend_collapse,
      Functor.map_comp, Category.assoc, deg, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, Iso.trans_hom, collapseIso_hom]
  have h : (pos g hn i).inv ≫ u = p • (pos g hn (i + 1)).inv := by
    rw [← cancel_mono (pos g hn (i + 1)).hom, Category.assoc, c,
      Preadditive.comp_nsmul, Iso.inv_hom_id, Preadditive.nsmul_comp, Iso.inv_hom_id]
  have he := ConcreteCategory.congr_hom (quotient_natural (pairStep g i) n) ((pos g hn i).inv a)
  apply he.trans; apply congrArg ((pair g (i + 1)).homologyπ Z n)
  have eq := ConcreteCategory.congr_hom h a
  exact eq.trans ((map_nsmul (pos g hn (i + 1)).inv.hom p a).symm.trans
    (congrArg (pos g hn (i + 1)).inv.hom (show p • a = (p : ℤ) * a by exact nsmul_eq_mul p a)))

end CappedTelescope
