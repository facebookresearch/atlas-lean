/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
import Mathlib.FieldTheory.Perfect

/-!
# Principal open covers of perfect test algebras

For prime $p$, a test is a commutative $k$-algebra $R$ with $p = 0$ in $R$ and bijective
$p$-power map. This convention includes the zero ring. Principal localizations are again
tests. If finitely many elements generate the unit ideal of $R$, the map from $R$ to the
product of their principal localizations is faithfully flat.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.RelativeWittLoopTests
namespace MathlibExt.AlgebraicGeometry.RelativeWittPrincipalCovers
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [CommRing k] (R : PerfectAlgebra p k)

/-- **Frobenius after localization.** If $R$ is a perfect test algebra for the prime $p$ and
$a\in R$, then $x\mapsto x^p$ is bijective on $R[1/a]$, including when the localization is the
zero ring. This is a localization calculation for the perfect test algebras used by Zhu.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§0.1.3, pp. 2–3)][zhu2014affine]. -/
theorem perfectAway (a : R.obj) : Function.Bijective (fun x : Localization.Away a ↦ x ^ p) := by
  let S := Localization.Away a
  rcases subsingleton_or_nontrivial S with h | h
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
  have hR : Nontrivial R.obj := (algebraMap R.obj S).domain_nontrivial
  have charR : CharP R.obj p := (CharP.charP_iff_prime_eq_zero hp.out).mpr R.property.1
  have charS : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg (algebraMap R.obj S) R.property.1)
  have perf : PerfectRing R.obj p := ⟨R.property.2⟩
  let e := frobeniusEquiv R.obj p
  let j := algebraMap R.obj S
  let f := j.comp e.symm.toRingHom
  have hroot (x : R.obj) : e.symm x ^ p = x := e.apply_symm_apply x
  have hu : IsUnit (f a) := by
    apply isUnit_of_dvd_unit (dvd_pow_self (f a) hp.out.ne_zero)
    change IsUnit (j (e.symm a) ^ p)
    rw [← map_pow, hroot]
    exact IsLocalization.Away.algebraMap_isUnit a
  let g := IsLocalization.Away.lift (S := S) a hu
  have hg (x : R.obj) : g (j x) = j (e.symm x) := IsLocalization.Away.lift_eq a hu x
  have hgf : g.comp (frobenius S p) = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext x
    change g (j x ^ p) = j x
    rw [← map_pow, hg]
    exact congrArg j (e.symm_apply_apply x)
  have hfg : (frobenius S p).comp g = RingHom.id S := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    ext x
    change g (j x) ^ p = j x
    rw [hg, ← map_pow, hroot]
  have left : Function.LeftInverse g (frobenius S p) := RingHom.congr_fun hgf
  have right : Function.RightInverse g (frobenius S p) := RingHom.congr_fun hfg
  exact ⟨left.injective, right.surjective⟩

/-- **The test algebra on a principal open.** For $a$ in a perfect $k$-algebra $R$, equip
$R[1/a]$ with its induced $k$-algebra structure and bijective $p$-power map. This construction
makes the principal open $D(a)$ available as an affine test in Zhu's perfect-algebra setting.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§0.1.3, pp. 2–3)][zhu2014affine]. -/
def away (a : R.obj) : PerfectAlgebra p k :=
  ⟨CommAlgCat.of k (Localization.Away a),
    by simpa only [map_natCast, map_zero] using
      congrArg (algebraMap _ (Localization.Away a)) R.property.1,
    perfectAway R a⟩

/-- **Restriction to a principal open.** For $a\in R$, the localization homomorphism
$R\to R[1/a]$ is a morphism of perfect $k$-algebras. Here it supplies the restriction map
on affine tests; Zhu supplies the choice of perfect algebras as the test category.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(§0.1.3, pp. 2–3)][zhu2014affine]. -/
def awayMap (a : R.obj) : R ⟶ away R a :=
  ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R.obj (Localization.Away a)))

/-- **Faithful flatness of a finite principal cover.** If a finite subset $s$ generates the
unit ideal of a perfect test algebra $R$, then the product map $R\to\prod_{a\in s}R[1/a]$
is faithfully flat. This includes the empty cover of the zero ring. The flatness calculation
here gives a cover for the loop quotient; Zhu's torsor description motivates its use.

Source: [X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*
(Lemma 1.3, pp. 8–9)][zhu2014affine]. -/
theorem finite_cover (s : Finset R.obj) (hs : Ideal.span (s : Set R.obj) = ⊤) :
    (RingHom.pi fun i : s ↦ (awayMap R i.val).hom.hom.toRingHom).FaithfullyFlat := by
  classical
  change (algebraMap R.obj (∀ i : s, Localization.Away i.val)).FaithfullyFlat
  apply RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
  refine ⟨RingHom.flat_algebraMap_iff.mpr inferInstance, ?_⟩
  intro x
  obtain ⟨a, ha, hax⟩ : ∃ a ∈ s, a ∉ x.asIdeal := by
    by_contra! h
    exact x.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.mpr h))
  let i : s := ⟨a, ha⟩
  obtain ⟨y, hy⟩ :
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R.obj (Localization.Away a))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]; exact hax
  exact ⟨y.comap (Pi.evalRingHom _ i), hy⟩

end MathlibExt.AlgebraicGeometry.RelativeWittPrincipalCovers
