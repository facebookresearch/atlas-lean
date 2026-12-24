/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import MathlibExt.RepresentationTheory.Homological.TateCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Finite defects do not change the cyclic Herbrand quotient

For two consecutive differentials, use the relative index of the image in the next kernel.
Passing through a finite kernel scales the even and odd indices by the same factor;
embedding the image with finite index has the same property. The identities also detect
finiteness, because the natural-number index is zero for an infinite quotient.
-/

noncomputable section
namespace MathlibExt.NumberTheory
open CategoryTheory TateCohomology Rep.FiniteCyclicGroup
private lemma sizeInf {A : Type*} [AddCommGroup A] (H K : AddSubgroup A) :
    Nat.card ↥(H ⊓ K) * H.relIndex K = Nat.card K := by
  simpa only [AddSubgroup.relIndex_bot_left,AddSubgroup.inf_relIndex_right] using
    AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup A) (H ⊓ K) K bot_le inf_le_right

private lemma smallKernel {A : Type*} [AddCommGroup A] (k : AddSubgroup A) (d : A →+ A)
    (I : AddSubgroup A) (hI : I ≤ d.ker) (hk : k ≤ k.comap d) :
    (I ⊔ k).relIndex (k.comap d) * Nat.card k =
      I.relIndex d.ker * Nat.card ↥(d.range ⊓ k) * Nat.card ↥(I ⊓ k) := by
  have le : d.ker ≤ k.comap d := fun a ha ↦ by
    change d a∈k; rw [show d a=0 from ha]; exact k.zero_mem
  have e1 := AddSubgroup.relIndex_mul_relIndex I (I ⊔ k) (k.comap d)
    le_sup_left (sup_le (hI.trans le) hk)
  have e2 := AddSubgroup.relIndex_mul_relIndex I d.ker (k.comap d) hI le
  rw [AddSubgroup.relIndex_sup_left] at e1
  rw [AddSubgroup.relIndex_ker,AddSubgroup.map_comap_eq] at e2
  rw [←sizeInf I k]; calc
    _ = (I.relIndex k * (I ⊔ k).relIndex (k.comap d)) * Nat.card ↥(I ⊓ k) := by ring
    _ = _ := by rw [e1,←e2]

private lemma smallCokernel {B : Type*} [AddCommGroup B] (R : AddSubgroup B) (n : B →+ B)
    (Z : AddSubgroup B) (hZ : n.range ≤ Z) (stable : R.map n ≤ R) :
    (R.map n).relIndex (Z ⊓ R) * R.relIndex Z * R.relIndex n.ker =
      n.range.relIndex Z * R.index := by
  have le := AddSubgroup.map_le_range n R
  have e1 := AddSubgroup.relIndex_mul_relIndex (R.map n) (Z ⊓ R) Z
    (le_inf (le.trans hZ) stable) inf_le_left
  have e2 := AddSubgroup.relIndex_mul_relIndex (R.map n) n.range Z le hZ
  have mapI : (R.map n).relIndex n.range=(R ⊔ n.ker).index := by
    rw [←AddSubgroup.map_top,AddSubgroup.relIndex_map_map]; simp
  have e3 := AddSubgroup.relIndex_mul_index (show R ≤ R ⊔ n.ker from le_sup_left)
  rw [AddSubgroup.inf_relIndex_left] at e1
  rw [AddSubgroup.relIndex_sup_left] at e3
  rw [e1,←e2,mapI,←e3]; ring

private lemma compare {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (d n : A →+ A) (D N : B →+ B) (cd : D.comp f = f.comp d) (cn : N.comp f = f.comp n)
    (hA : n.range ≤ d.ker) (hB : N.range ≤ D.ker) :
    n.range.relIndex d.ker * Nat.card ↥(d.range ⊓ f.ker) * Nat.card ↥(n.range ⊓ f.ker) *
      f.range.relIndex D.ker * f.range.relIndex N.ker =
      N.range.relIndex D.ker * f.range.index * Nat.card f.ker := by
  have kerD : D.ker.comap f=f.ker.comap d := by
    ext x; exact (congrArg (· = 0) (DFunLike.congr_fun cd x)).to_iff
  have stab : f.ker ≤ f.ker.comap d := by
    intro x hx; change f (d x)=0
    rw [← (show D (f x)=f (d x) from DFunLike.congr_fun cd x),show f x=0 from hx,map_zero]
  have img : f.range.map N=n.range.map f := by
    rw [←AddMonoidHom.range_comp,cn,AddMonoidHom.range_comp]
  have first := smallKernel f.ker d n.range hA stab
  have second := smallCokernel f.range N D.ker hB (img ▸ AddSubgroup.map_le_range f _)
  let mid := (n.range.map f).relIndex (D.ker ⊓ f.range)
  have midA : mid=(n.range ⊔ f.ker).relIndex (f.ker.comap d) := by
    dsimp only [mid]
    rw [show D.ker ⊓ f.range=(D.ker.comap f).map f by rw [AddSubgroup.map_comap_eq,inf_comm],
      AddSubgroup.relIndex_map_map,kerD,sup_eq_left.mpr stab]
  rw [img] at second
  rw [←first,←midA,←second]; ring

private lemma homCard {R : Type*} [CommRing R] (S : ShortComplex (ModuleCat R)) :
    Nat.card S.homology = S.f.hom.range.toAddSubgroup.relIndex S.g.hom.ker.toAddSubgroup := by
  rw [Nat.card_congr S.moduleCatHomologyIso.toLinearEquiv.toEquiv]
  change Nat.card (S.g.hom.ker ⧸ S.moduleCatToCycles.range) = _
  have eq : S.moduleCatToCycles.range.toAddSubgroup =
      S.f.hom.range.toAddSubgroup.addSubgroupOf S.g.hom.ker.toAddSubgroup := by
    ext x; exact ⟨fun ⟨y,h⟩ ↦ ⟨y,congrArg Subtype.val h⟩,fun ⟨y,h⟩ ↦ ⟨y,Subtype.ext h⟩⟩
  exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq eq).toEquiv

private lemma tateSizes {G : Type} [CommGroup G] [Fintype G] (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (A : Rep ℤ G) :
    let d := (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap.toAddMonoidHom
    let n := A.norm.asHom.hom.toLinearMap.toAddMonoidHom
    Nat.card (tateCohomology A 0) = n.range.relIndex d.ker ∧
      Nat.card (tateCohomology A (-1)) = d.range.relIndex n.ker := by
  have cyc : IsCyclic G := ⟨g,hg⟩
  obtain ⟨even⟩ := nonempty_periodicityIso A 0
  obtain ⟨odd⟩ := nonempty_periodicityIso A (-1)
  let e := even ≪≫ (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 2).app A ≪≫
    groupCohomologyIsoEven A g hg 2 (by decide)
  let o := odd ≪≫ (TateCohomology.isoGroupCohomology (R := ℤ) (G := G) 1).app A ≪≫
    groupCohomologyIsoOdd A g hg 1 (by decide)
  exact ⟨(Nat.card_congr e.toLinearEquiv.toEquiv).trans (homCard _),
    (Nat.card_congr o.toLinearEquiv.toEquiv).trans (homCard _)⟩

/-- **The cyclic Herbrand quotient is preserved by finite kernel and cokernel.**
If either quotient is defined, so is the other. The map need not be invertible, and its
source and target need not be finite abelian groups.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, bonus lecture 23,
Lemma 23.47, p. 17, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes23.pdf>. -/
public theorem cyclic_herbrand_quotient_invariant_under_finite_kernel_and_cokernel
    {G : Type} [Group G] [Fintype G] [IsCyclic G] {A B : Rep ℤ G} (φ : A ⟶ B)
    (hk : Finite φ.hom.toLinearMap.ker) (hc : Finite (B.V ⧸ φ.hom.toLinearMap.range)) :
    (HerbrandFinite A ↔ HerbrandFinite B) ∧ ∀ (a : HerbrandFinite A) (b : HerbrandFinite B),
      herbrandQuotient A a = herbrandQuotient B b := by
  classical
  let cg : CommGroup G := IsCyclic.commGroup
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  let f := φ.hom.toLinearMap.toAddMonoidHom
  let d (X : Rep ℤ G) := (Rep.applyAsHom X g - 𝟙 X).hom.toLinearMap.toAddMonoidHom
  let n (X : Rep ℤ G) := X.norm.asHom.hom.toLinearMap.toAddMonoidHom
  have cd : (d B).comp f=f.comp (d A) := by
    ext x; change B.ρ g (φ.hom x) - φ.hom x = φ.hom (A.ρ g x - x)
    rw [map_sub,Rep.hom_comm_apply]
  have cn : (n B).comp f=f.comp (n A) := by
    ext x; exact congrArg (fun k : A ⟶ B ↦ k.hom x) (Rep.norm_comm φ)
  have dn (X : Rep ℤ G) : (n X).range ≤ (d X).ker := by
    rintro _ ⟨x,rfl⟩; exact congrArg (fun k : ModuleCat.of ℤ X.V ⟶ ModuleCat.of ℤ X.V ↦ k x)
      (normHomCompSub X g).zero
  have nd (X : Rep ℤ G) : (d X).range ≤ (n X).ker := by
    rintro _ ⟨x,rfl⟩; exact congrArg (fun k : ModuleCat.of ℤ X.V ⟶ ModuleCat.of ℤ X.V ↦ k x)
      (subCompNormHom X g).zero
  have eq0 := compare f (d A) (n A) (d B) (n B) cd cn (dn A) (dn B)
  have eq1 := compare f (n A) (d A) (n B) (d B) cn cd (nd A) (nd B)
  let c := Nat.card ↥((d A).range ⊓ f.ker) * Nat.card ↥((n A).range ⊓ f.ker) *
    f.range.relIndex (d B).ker * f.range.relIndex (n B).ker
  let k := f.range.index * Nat.card f.ker
  have rangeI : f.range.index ≠ 0 := @Nat.card_pos _ _ hc |>.ne'
  have kernelI : Nat.card f.ker ≠ 0 := @Nat.card_pos _ _ hk |>.ne'
  have posH (H : AddSubgroup A.V) : Nat.card ↥(H ⊓ f.ker) ≠ 0 := by
    have finK : Finite f.ker := hk
    have hfin : Finite ↥(H ⊓ f.ker) := Finite.of_injective
      (AddSubgroup.inclusion (show H ⊓ f.ker ≤ f.ker from inf_le_right))
      (AddSubgroup.inclusion_injective _)
    exact Nat.card_pos.ne'
  have posR (H : AddSubgroup B.V) : f.range.relIndex H ≠ 0 := by
    exact ne_zero_of_dvd_ne_zero rangeI (AddSubgroup.relIndex_dvd_index_of_normal _ _)
  have c0 : c≠0 := by
    dsimp [c]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (posH _) (posH _)) (posR _)) (posR _)
  have k0 : k≠0 := mul_ne_zero rangeI kernelI
  have sA := tateSizes g hg A; have sB := tateSizes g hg B
  have H0 : Nat.card (tateCohomology A 0)*c=Nat.card (tateCohomology B 0)*k := by
    rw [sA.1,sB.1]; dsimp [c,k]; linarith only [eq0]
  have H1 : Nat.card (tateCohomology A (-1))*c=Nat.card (tateCohomology B (-1))*k := by
    rw [sA.2,sB.2]; dsimp [c,k]; linarith only [eq1]
  constructor
  · change (Finite _ ∧ Finite _) ↔ (Finite _ ∧ Finite _)
    have bridge (X Y : Type) [Nonempty X] [Nonempty Y] (h : Nat.card X*c=Nat.card Y*k) :
        Finite X ↔ Finite Y := by
      have iff : Nat.card X≠0 ↔ Nat.card Y≠0 := by simpa [c0,k0] using (congrArg (· ≠ 0) h).to_iff
      exact ⟨fun _ ↦ Nat.finite_of_card_ne_zero (iff.mp Nat.card_pos.ne'),
        fun _ ↦ Nat.finite_of_card_ne_zero (iff.mpr Nat.card_pos.ne')⟩
    exact and_congr (bridge (tateCohomology A 0) (tateCohomology B 0) H0)
      (bridge (tateCohomology A (-1)) (tateCohomology B (-1)) H1)
  · intro a b; rw [herbrandQuotient_eq,herbrandQuotient_eq,div_eq_div_iff]
    · have H : Nat.card (tateCohomology A 0) * Nat.card (tateCohomology B (-1)) =
          Nat.card (tateCohomology B 0) * Nat.card (tateCohomology A (-1)) := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero k0)
        calc _ = Nat.card (tateCohomology A 0)*(Nat.card (tateCohomology B (-1))*k) := by ring
             _ = Nat.card (tateCohomology A (-1))*(Nat.card (tateCohomology A 0)*c) := by
               rw [←H1]; ring
             _ = _ := by rw [H0]; ring
      exact_mod_cast H
    · exact_mod_cast (show 0<Nat.card (tateCohomology A (-1)) from @Nat.card_pos _ _ a.2).ne'
    · exact_mod_cast (show 0<Nat.card (tateCohomology B (-1)) from @Nat.card_pos _ _ b.2).ne'

end MathlibExt.NumberTheory
end
