/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Attachment
public import MathlibExt.AlgebraicTopology.SingularHomology.CappedTelescope.Phases
public import MathlibExt.Algebra.Homology.ExactColimits
public import MathlibExt.Topology.Category.TopCat.SpherePointed
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Filtered.Connected

/-!
# The homology of the capped telescope

The simplicial object is the sequential colimit of the finite capped attachments. Exactness of
filtered colimits of abelian groups lets us compute its homology from the stage maps.
-/

public noncomputable section
open CategoryTheory Limits AlgebraicTopology
namespace CappedTelescope

variable {S : TopCat.{0}} (f : S ⟶ S)

abbrev tower := Functor.ofSequence (next f)
abbrev model := colimit (tower f)
abbrev leg (i : ℕ) := colimit.ι (tower f) i
abbrev hom (k : ℕ) := SSet.homologyFunctor (C := AddCommGrpCat.{0}) Z k

private lemma preserves (k : ℕ) : PreservesColimitsOfShape ℕ (hom k) :=
  inferInstanceAs (PreservesColimitsOfShape ℕ ((SSet.chainComplexFunctor AddCommGrpCat.{0}).obj Z ⋙
    HomologicalComplex.homologyFunctor _ (.down ℕ) k))

private def limitH (k : ℕ) : IsColimit ((hom k).mapCocone (colimit.cocone (tower f))) := by
  have := preserves k; exact isColimitOfPreserves _ (colimit.isColimit _)

variable {n p : ℕ} (g : TopCat.sphere.{0} n ⟶ TopCat.sphere n) (hn : n ≠ 0)

local instance sphereNonempty (j : ℕ) : Nonempty (TopCat.sphere.{0} j) :=
  ⟨TopCat.sphereBasepoint j PUnit.unit⟩

include hn in
private lemma rel_zero (i : ℕ) : IsZero (R g i 0) := by
  have : PathConnectedSpace (TopCat.sphere.{0} n) := pathConnectedSpace_sphere n hn
  have eq := congrArg (H 0).map (first_collapse g i)
  rw [Functor.map_comp] at eq
  have h := TopCat.isIso_singularHomologyMap_zero_of_pathConnected (((End.of g) ^ i).asHom) Z
  have := collapseIsIso g i 0
  have hfirst : IsIso ((H 0).map (finite g i).hom) := IsIso.of_isIso_fac_right eq
  let P := pair g i
  have : Epi (SSet.homologyMap P.hom Z 0) := @IsIso.epi_of_iso _ _ _ _ _ hfirst
  apply IsZero.of_epi_eq_zero (P.homologyπ Z 0)
  rw [← cancel_epi (SSet.homologyMap P.hom Z 0), P.homologyMap_hom_homologyπ, comp_zero]

private def diskCoordinate (j : ℕ) : (H 0).obj (TopCat.sphere.{0} j).cone ≅ Z :=
  singularHomologyℤMapIso 0 _ (TopCat.conePoint _) (TopCat.coneContractingHomotopy _).symm
    (ContinuousMap.Homotopy.refl _) ≪≫ singularHomologyℤPUnitZeroIso

def zeroCoord (i : ℕ) : (sc g i).homology Z 0 ≅ Z := by
  have := disk_zero_iso g i (rel_zero g hn i)
  exact (asIso (SSet.homologyMap (disk g i) Z 0)).symm ≪≫ diskCoordinate n

private lemma read_disk (i : ℕ) : (hom 0).map (disk g i) ≫ (zeroCoord g hn i).hom =
    (diskCoordinate n).hom := by
  have := disk_zero_iso g i (rel_zero g hn i)
  exact IsIso.hom_inv_id_assoc (SSet.homologyMap (disk g i) Z 0) (diskCoordinate n).hom

private lemma zero_next (i : ℕ) : (hom 0).map (next g i) ≫ (zeroCoord g hn (i + 1)).hom =
    (zeroCoord g hn i).hom := by
  have : IsIso ((hom 0).map (disk g i)) := disk_zero_iso g i (rel_zero g hn i)
  apply (cancel_epi ((hom 0).map (disk g i))).mp
  erw [← Category.assoc, ← Functor.map_comp, disk_next, read_disk, read_disk]

/-- **Degree zero of the capped telescope.** Capping the initial positive-dimensional sphere
in the sequential simplicial telescope leaves one copy of the integers in degree zero.
The isomorphism is induced by the degree-zero coordinates of the contractible cap.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the connected capped Moore
space. The degree-zero identification for the simplicial model and any self-map is derived here. -/
def zeroth : (model g).homology Z 0 ≅ Z := by
  have : CategoryTheory.IsConnected ℕ := IsFiltered.isConnected ℕ
  let u : tower g ⋙ hom 0 ⟶ (Functor.const ℕ).obj Z := NatTrans.ofSequence
    (fun i => (zeroCoord g hn i).hom) (by
      intro i; rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]; exact
        (zero_next g hn i).trans (Category.comp_id _).symm)
  have _ (i : ℕ) : IsIso (u.app i) := inferInstanceAs (IsIso (zeroCoord g hn i).hom)
  have : IsIso u := NatIso.isIso_of_isIso_app u
  exact (limitH g 0).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    HasColimit.isoOfNatIso (asIso u) ≪≫ (colimit.isColimit _).coconePointUniqueUpToIso
      (isColimitConstCocone ℕ Z)

variable (hp : p ≠ 0) (deg : (H n).map g = p • 𝟙 _)

/-- **Residues give the absolute classes of a finite simplicial cap.** For $i$ degree-$p$
mapping cylinders on a positive-dimensional $n$-sphere, attach the singular set of the
initial sphere's cone. The resulting simplicial set has integral homology in degree $n$
isomorphic to the residues modulo $p^i$, with its coordinate induced from the last sphere.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the cyclic finite stages
at a prime. The coordinate in the simplicial attachment for any positive $p$ is derived here. -/
def atStage (i : ℕ) : ZMod (p ^ i) ≃+ ↥((sc g i).homology Z n) :=
  (residue g hn hp deg i).trans (capIso g i n hn).addCommGroupIsoToAddEquiv

/-- **Extending a capped prefix multiplies its marked residue by the degree.**
In degree $n>0$, the map on integral simplicial homology from the $i$th capped stage of
a degree-$p$ sphere self-map to the next sends the residue of $a$ modulo $p^i$ to that of
$pa$ modulo $p^{i+1}$. Both coordinates use the fundamental class of their last sphere.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the cyclic inclusions at a
prime. The marked formula for arbitrary positive degree in the simplicial model is derived here. -/
lemma atStage_next (i : ℕ) (a : ℤ) : (hom n).map (next g i) (atStage g hn hp deg i a) =
    atStage g hn hp deg (i + 1) (p * a : ℤ) := by
  have h := ConcreteCategory.congr_hom (capIso_next g i n hn) (mark g hn i a)
  change (hom n).map _ ((capIso g i n hn).hom (residue g hn hp deg i _)) =
    (capIso g (i + 1) n hn).hom (residue g hn hp deg (i + 1) _)
  rw [residue_read, residue_read, ← mark_next g hn deg]; exact h

include hn hp deg in
lemma stage_other (i k : ℕ) (hk : k ≠ 0) (hne : k ≠ n) : IsZero ((sc g i).homology Z k) := by
  have := onto_rel g hn hp deg i k
  have z := (isZero_sphereHomology_of_ne Z n k hk hne).of_iso (collapseIso g i k)
  exact (IsZero.of_epi ((pair g i).homologyπ Z k) z).of_iso (capIso g i k hk).symm

include hn hp deg in
theorem other (k : ℕ) (hk : k ≠ 0) (hne : k ≠ n) : IsZero ((model g).homology Z k) := by
  rw [IsZero.iff_id_eq_zero]; apply (limitH g k).hom_ext; intro i
  exact (stage_other g hn hp deg i k hk hne).eq_of_src _ _

variable [NeZero p]

private abbrev coordinates (i : ℕ) := (atStage g hn (NeZero.ne p) deg i).symm

include deg in
private lemma compat (i : ℕ) (a : ℤ) : coordinates g hn deg (i + 1)
    (((tower g ⋙ hom n).map (homOfLE (Nat.le_succ i))) ((coordinates g hn deg i).symm a)) =
      ((p * a : ℤ) : ZMod (p ^ (i + 1))) := by
  rw [Functor.comp_map, Functor.ofSequence_map_homOfLE_succ]
  exact (atStage g hn (NeZero.ne p) deg (i + 1)).symm_apply_eq.mpr
    (atStage_next g hn (NeZero.ne p) deg i a)

/-- **The circle coordinate on the homology of the capped simplicial telescope.**
Cap the first sphere in the simplicial telescope of a positive-degree endomorphism of a
positive-dimensional sphere. In the sphere dimension the integral homology is the subgroup of
$\mathbb R/\mathbb Z$ killed by powers of the degree $p$. For prime $p$ this is the Prüfer group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the Prüfer group at a prime.
The identification for simplicial caps, including nonprime positive degrees, is derived here. -/
def phaseIso : (model g).homology Z n ≅ AddCommGrpCat.of (Phase p) :=
  (limitH g n).coconePointUniqueUpToIso (phaseColimit p _ (coordinates g hn deg) (compat g hn deg))

/-- **Reading finite-stage classes in the capped telescope.** The degree-$n$ class marked by
$a$ at stage $i$ of the capped degree-$p$ telescope maps to the angle $a/p^i$ modulo one in
the circle coordinate on the homology of the full simplicial telescope.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Examples 3F.2 and 3F.4, printed pp. 311–312, for the cyclic
inclusions and their union at a prime. The marked simplicial formula is derived here. -/
theorem phaseIso_read (i : ℕ) (a : ℤ) :
    ((phaseIso g hn deg).hom ((hom n).map (leg g i) (atStage g hn (NeZero.ne p) deg i a))).val =
      (↑((a : ℝ) / (p : ℝ) ^ i) : UnitAddCircle) := by
  have eq := (limitH g n).comp_coconePointUniqueUpToIso_hom
    (phaseColimit p _ (coordinates g hn deg) (compat g hn deg)) i
  have h := ConcreteCategory.congr_hom eq (atStage g hn (NeZero.ne p) deg i a)
  apply (congrArg Subtype.val h).trans
  let e := atStage g hn (NeZero.ne p) deg i
  change (angle p i (e.symm (e a))).val = _
  rw [AddEquiv.symm_apply_apply, angle_int]

omit [NeZero p] in
/-- **Moore homology of the simplicial cap of a prime-degree sphere telescope.**
For a degree-$p$ self-map of an $n$-sphere, where $p$ is prime and $n>0$, the sequential
simplicial cap has integral homology equal, up to isomorphism, to $\mathbb Z$ in degree zero
and the Prüfer $p$-group in degree $n$, and zero in all other degrees. At finite stage $i$
the degree-$n$ group is cyclic of order $p^i$, with the same degree-zero and vanishing groups.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.F, Example 3F.4, printed p. 312, for the capped sphere telescope.
The formulation using simplicial pushouts of singular sets is derived here. -/
theorem prime_groups (prime : p.Prime) (degree : (H n).map g = p • 𝟙 _) (hn : n ≠ 0) :
    Nonempty ((model g).homology Z 0 ≅ Z) ∧
    Nonempty ((model g).homology Z n ≅ AddCommGrpCat.of (Phase p)) ∧
    (∀ k, k ≠ 0 → k ≠ n → IsZero ((model g).homology Z k)) ∧
    ∀ i, Nonempty ((sc g i).homology Z 0 ≅ Z) ∧
      Nonempty (ZMod (p ^ i) ≃+ ↥((sc g i).homology Z n)) ∧
      ∀ k, k ≠ 0 → k ≠ n → IsZero ((sc g i).homology Z k) := by
  have : NeZero p := ⟨prime.ne_zero⟩
  exact ⟨⟨zeroth g hn⟩, ⟨phaseIso g hn degree⟩, other g hn prime.ne_zero degree,
    fun i => ⟨⟨zeroCoord g hn i⟩, ⟨atStage g hn prime.ne_zero degree i⟩,
      stage_other g hn prime.ne_zero degree i⟩⟩

end CappedTelescope
