/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.TorOrders.Right
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Marking the cyclic coefficient in first Tor
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.LeftDerivedDelta
open scoped MonoidalCategory AddSubgroup
namespace ModuleCat.TorOrders
local notation "Z" => ModuleCat.of ℤ ℤ
local notation "T" => Tor (ModuleCat ℤ) 1
variable (n : ℕ) (A : ModuleCat.{0} ℤ)

private abbrev row : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk (n • 𝟙 Z)
  (ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap) (by
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    change ((n • (1 : ℤ) : ℤ) : ZMod n) = 0; simp)

private lemma row_exact (hn : 0 < n) : (row n).ShortExact where
  exact := (row n).moduleCat_exact_iff.mpr fun x hx => by
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp hx
    exact ⟨a, by change n • a = x; rw [nsmul_eq_mul, ← ha]⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr fun a b he => by
    change n • (a : ℤ) = n • (b : ℤ) at he
    exact nsmul_right_injective hn.ne' he
  epi_g := (ModuleCat.epi_iff_surjective _).mpr ZMod.intCast_surjective

def cyclicBoundary (hn : 0 < n) : ((T).obj A).obj (ModuleCat.of ℤ (ZMod n)) ⟶ A :=
  rightBoundary A (row_exact n hn) ≫ (ρ_ A).hom

lemma cyclic_injective (hn : 0 < n) : Function.Injective (cyclicBoundary n A hn) :=
  (ρ_ A).toLinearEquiv.injective.comp (right_injective A (row_exact n hn))

private lemma range_cyclic (hn : 0 < n) (a : A) :
    (∃ t, cyclicBoundary n A hn t = a) ↔ n • a = 0 := by
  let F := (tensoringLeft (ModuleCat.{0} ℤ)).obj A
  let u := F.leftDerivedZeroIsoSelf.app Z ≪≫ ρ_ A
  let d := LDdelta F 0 _ (row_exact n hn)
  let f := (F.leftDerived 0).map (row n).f
  have read (z) : f z = n • z := by
    change ((F.leftDerived 0).map (n • 𝟙 Z)) z = _
    rw [Functor.map_nsmul, (F.leftDerived 0).map_id]; rfl
  obtain ⟨w, ex⟩ := LDexact_A F 0 _ (row_exact n hn)
  constructor
  · rintro ⟨x, rfl⟩
    change n • u.hom (d x) = 0
    change n • u.hom.hom (d x) = 0
    rw [← map_nsmul, ← read]
    exact (congrArg u.hom (ConcreteCategory.congr_hom w x)).trans (map_zero _)
  · intro ha
    have hz : f (u.inv a) = 0 := (read _).trans ((map_nsmul u.inv.hom n a).symm.trans
      ((congrArg u.inv ha).trans (map_zero _)))
    obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (u.inv a) hz
    exact ⟨x, (congrArg u.hom hx).trans (u.toLinearEquiv.apply_symm_apply a)⟩

/-- **First Tor with a cyclic coefficient reads the subgroup killed by its modulus.**
For an abelian group $A$ and a positive integer $n$, the connecting map for the coefficient
sequence $0\to\mathbb Z\xrightarrow{n}\mathbb Z\to\mathbb Z/n\to0$ identifies
$\operatorname{Tor}^{\mathbb Z}_1(A,\mathbb Z/n)$ with $A[n]=\{a:na=0\}$. Thus a chosen
$n$-torsion element of $A$ determines a unique class, not just an abstract cyclic subgroup.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.A, Proposition 3A.5, printed pp. 265–266, for the cyclic Tor
calculation. The marked boundary is derived here for Exercise 6, printed p. 267. -/
def cyclicEquiv (hn : 0 < n) : ((T).obj A).obj (ModuleCat.of ℤ (ZMod n)) ≃+ A[n] :=
  let d := cyclicBoundary n A hn
  let t := d.hom.toAddMonoidHom.codRestrict A[n] fun x =>
    AddSubgroup.torsionBy.nsmul_iff.mpr ((range_cyclic n A hn _).mp ⟨x, rfl⟩)
  AddEquiv.ofBijective t ⟨fun _ _ e => cyclic_injective n A hn (congrArg Subtype.val e),
    fun a => by
      obtain ⟨x, hx⟩ := (range_cyclic n A hn a.val).mpr
        (AddSubgroup.torsionBy.nsmul_iff.mp a.property)
      exact ⟨x, Subtype.ext hx⟩⟩

lemma cyclicEquiv_val (hn : 0 < n) (x) : (cyclicEquiv n A hn x).val = cyclicBoundary n A hn x := by
  unfold cyclicEquiv; rfl

end ModuleCat.TorOrders
