/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Category.Grp.Abelian
import MathlibExt.GroupTheory.FiniteAbelian.Torsion
import MathlibExt.Algebra.Module.PIDProjectiveSubmodule
import MathlibExt.Algebra.Homology.ShortComplex.CyclesImage
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Module.PID
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence

/-! # Integral cohomology and the torsion in adjacent homology groups -/

noncomputable section

open CategoryTheory Limits Abelian AddCommGrpCat HomologicalComplex Opposite

universe w

namespace HomologicalComplex.IntegralCohomology

local notation "torA" => AddCommGroup.torsion

local notation "co" => (fun K : ChainComplex AddCommGrpCat.{0} ℕ ↦
  Functor.obj (homCochainComplexFunctor AddCommGrpCat (of ℤ)) (op K))

local notation "Z" => AddCommGrpCat.of ℤ

private abbrev tor (M : Type) [AddCommGroup M] := Submodule.torsion ℤ M

private instance ftTor (A : Type) [AddCommGroup A] [Module.Finite ℤ A] : Finite (torA A) := by
  let _ := Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ A)
  exact AddCommGroup.finite_torsion_of_fg A

private def dualFreeModel (M : AddCommGrpCat.{0}) [Module.Finite ℤ M] : (M ⟶ Z) ≃+ (M ⧸ tor M) := by
  classical
  let P := tor M
  have hf : Function.Bijective P.mkQ.dualMap :=
    ⟨LinearMap.dualMap_injective_of_surjective P.mkQ_surjective, fun g ↦ ⟨P.liftQ g fun x ⟨a, ha⟩ ↦
      (smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).mp
        ((map_smul g (a : ℤ) x).symm.trans ((congrArg g ha).trans (map_zero g))), rfl⟩⟩
  let b := Module.Free.chooseBasis ℤ (M ⧸ P)
  let _ := Module.Finite.finite_basis b
  exact homAddEquiv.trans ((addMonoidHomLequivInt ℤ).toAddEquiv.trans
    ((LinearEquiv.ofBijective _ hf).symm.toAddEquiv.trans b.toDualEquiv.symm.toAddEquiv))

/-- **Integral characters of a finitely generated group.**

The integral dual of a finitely generated abelian group is isomorphic to its quotient by
torsion. The choice of an identification with that quotient is not natural.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, discussion preceding Corollary 3.3, printed p. 196. -/
public def dualEquivFreeQuotient (M : AddCommGrpCat.{0}) [Module.Finite ℤ M] :
    (M ⟶ Z) ≃+ (M ⧸ AddCommGroup.torsion M) :=
  (dualFreeModel M).trans (QuotientAddGroup.quotientAddEquivOfEq Submodule.torsion_int)

section

variable [HasExt.{w} AddCommGrpCat.{0}]

private abbrev extF := (extFunctor (C := AddCommGrpCat.{0}) 1) ⋙ (evaluation _ _).obj Z

private def pullIso {M N : AddCommGrpCat.{0}} (e : N ≅ M) : Ext.{w} M Z 1 ≃+ Ext.{w} N Z 1 :=
  ((extF.{w}).mapIso e.op).addCommGroupIsoToAddEquiv

private def finiteExt (M : Type) [AddCommGroup M] [Finite M] : Ext.{w} (of M) Z 1 ≃+ M := by
  classical
  apply Nonempty.some
  obtain ⟨ι, hι, n, hn, ⟨a⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' M
  let B (i : ι) := of (ZMod (n i))
  let e := a.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i ↦ ZMod (n i))).toAddEquiv
  let j : biproduct B ≅ of M := biproductIsoPi B ≪≫ e.symm.toAddCommGrpIso
  let cyc (i : ι) : Ext.{w} (B i) Z 1 ≃+ ZMod (n i) := by
    refine (extOneZModEquivQuotient (n i) (by have := hn i; omega) Z).trans ?_
    change (ℤ ⧸ (nsmulAddMonoidHom (α := ℤ) (n i)).range) ≃+ ZMod (n i)
    rw [Int.range_nsmulAddMonoidHom]
    exact Int.quotientZMultiplesEquivZMod (n i)
  refine ⟨?_⟩
  exact (pullIso j).trans ((Ext.biproductAddEquiv (biproduct.isBilimit B) Z 1).trans
    ((AddEquiv.piCongrRight cyc).trans e.symm))

private def torsSeq (M : AddCommGrpCat.{0}) : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (ofHom (tor M).subtype.toAddMonoidHom) (ofHom (tor M).mkQ.toAddMonoidHom) (by
    apply ConcreteCategory.hom_ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero _).mpr x.property)

omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma torsSES (M : AddCommGrpCat.{0}) : (torsSeq M).ShortExact where
  exact := (torsSeq M).ab_exact_iff.mpr
    (fun x hx ↦ ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).mp hx⟩, rfl⟩)
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr (tor M).injective_subtype
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr (tor M).mkQ_surjective

private def extTorsModel (M : AddCommGrpCat.{0}) [Module.Finite ℤ M] : Ext.{w} M Z 1 ≃+ tor M := by
  let S := torsSeq M
  have : Projective S.X₃ := by
    change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ (M ⧸ tor M)))
    infer_instance
  let f := (Ext.mk₀ S.f).precomp Z (zero_add 1)
  have hf : Function.Bijective f := by
    constructor
    · apply f.ker_eq_bot_iff.mp
      apply (AddSubgroup.eq_bot_iff_forall _).mpr
      intro x hx
      obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ (torsSES M) Z x hx
      rw [Ext.eq_zero_of_projective y, Ext.comp_zero]
    · intro x
      exact Ext.contravariant_sequence_exact₁ (torsSES M) Z x rfl (Ext.eq_zero_of_projective _)
  letI : Finite (tor M) := Finite.of_equiv _
    (AddEquiv.addSubgroupCongr (@Submodule.torsion_int M _)).symm.toEquiv
  exact (AddEquiv.ofBijective f hf).trans (finiteExt.{w} (tor M))

/-- **Integral extensions of a finitely generated group.**

The first extension group of a finitely generated abelian group by the integers is
noncanonically isomorphic to its torsion subgroup.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, discussion preceding Corollary 3.3, printed p. 196. -/
public def extEquivTorsion (M : AddCommGrpCat.{0}) [Module.Finite ℤ M] :
    Ext.{w} M Z 1 ≃+ AddCommGroup.torsion M :=
  (extTorsModel M).trans (AddEquiv.addSubgroupCongr Submodule.torsion_int)

omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma projective_of_mono {P Q : AddCommGrpCat.{0}} (f : P ⟶ Q) [Mono f] [Projective Q] :
    Projective P := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let _ : Projective (ModuleCat.of ℤ Q) :=
    (F.asEquivalence.map_projective_iff _).mp (inferInstanceAs (Projective Q))
  let L := f.hom.toIntLinearMap
  let _ : Module.Projective ℤ Q := (ModuleCat.of ℤ Q).projective_of_module_projective
  let _ : Module.Projective ℤ L.range := Module.Projective.submodule_of_isPrincipalIdealRing L.range
  let _ : Module.Projective ℤ P := Module.Projective.of_equiv'
    (LinearEquiv.ofInjective L ((AddCommGrpCat.mono_iff_injective f).mp inferInstance)).symm
  exact (F.asEquivalence.map_projective_iff (ModuleCat.of ℤ P)).mpr inferInstance

private def retraction (s : ShortComplex AddCommGrpCat.{0}) [Projective s.X₃] :
    s.cyclesImageSES.Splitting :=
  let _ := projective_of_mono (Abelian.image.ι s.g)
  s.cyclesImageSESSplitting

private abbrev up (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) := K.sc' (n + 2) (n + 1) n

private abbrev lo (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :=
  K.sc' (n + 1) n ((ComplexShape.down ℕ).next n)

private abbrev cs (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) := (co K).sc' n (n + 1) (n + 2)

omit [HasExt.{w} AddCommGrpCat.{0}] in
/-- For a short complex $X_1 \to X_2 \to X_3$ of abelian groups with $X_3$ projective, the first
map followed by the chosen retraction onto cycles is the canonical map from $X_1$ to cycles. -/
private lemma f_retraction (s : ShortComplex AddCommGrpCat.{0}) [Projective s.X₃] :
    s.f ≫ (retraction s).r = s.toCycles := by
  rw [← s.toCycles_i]
  exact (Category.assoc _ _ _).trans
    ((congrArg (s.toCycles ≫ ·) (retraction s).f_r).trans (Category.comp_id _))

private def restrictCocycle (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ)
    (z : (cs K n).g.hom.ker) : (up K n).homology ⟶ Z := by
  let s := up K n
  exact s.descHomology (s.iCycles ≫ z.val)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ z.val) s.toCycles_i).trans z.property))

omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma π_restrictCocycle (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ)
    (z : (cs K n).g.hom.ker) :
    (up K n).homologyπ ≫ restrictCocycle K n z = (up K n).iCycles ≫ z.val :=
  ShortComplex.π_descHomology ..

private def coords (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)] (n : ℕ) :
    (cs K n).g.hom.ker →+ ((up K n).homology ⟶ Z) × Ext.{w} (lo K n).homology Z 1 := by
  let s := up K n
  let t := lo K n
  let _ : Projective s.X₃ := inferInstanceAs (Projective (K.X n))
  let q : Abelian.image t.f ⟶ s.X₂ := (retraction s).s
  let conn := (t.imageCyclesHomologySES_shortExact.extClass.precomp Z (add_zero 1)).comp
    Ext.addEquiv₀.symm.toAddMonoidHom
  refine AddMonoidHom.mk' (fun z ↦ (restrictCocycle K n z, conn (q ≫ z.val))) ?_
  intro a b
  apply Prod.ext
  · apply (cancel_epi s.homologyπ).mp
    change _ ≫ restrictCocycle K n (a + b) = _ ≫ (restrictCocycle K n a + restrictCocycle K n b)
    rw [Preadditive.comp_add, π_restrictCocycle, π_restrictCocycle, π_restrictCocycle]
    exact Preadditive.comp_add ..
  · have he : q ≫ ((a.val : s.X₂ ⟶ Z) + b.val) = q ≫ a.val + q ≫ b.val := Preadditive.comp_add ..
    exact (congrArg conn he).trans (map_add conn _ _)

set_option backward.isDefEq.respectTransparency false in
private lemma coordinates_ker_surjective (K : ChainComplex AddCommGrpCat.{0} ℕ)
    [∀ i, Projective (K.X i)] (n : ℕ) :
    (coords.{w} K n).ker = (cs K n).abToCycles.range ∧ Function.Surjective (coords.{w} K n) := by
  let s := up K n
  let t := lo K n
  let _ : Projective s.X₃ := inferInstanceAs (Projective (K.X n))
  let _ : Projective t.X₃ := inferInstanceAs (Projective (K.X _))
  let _ : Projective t.X₂ := inferInstanceAs (Projective (K.X n))
  let _ : Projective t.imageCyclesHomologySES.X₂ := projective_of_mono t.iCycles
  let r : s.X₂ ⟶ s.cycles := (retraction s).r
  let d : s.X₂ ⟶ Abelian.image t.f := Abelian.factorThruImage t.f
  let q : Abelian.image t.f ⟶ s.X₂ := (retraction s).s
  have hr : s.iCycles ≫ r = 𝟙 _ := (retraction s).f_r
  have hq : q ≫ d = 𝟙 _ := (retraction s).s_g
  have hqt : q ≫ t.f = Abelian.image.ι t.f := by simpa [d] using hq =≫ Abelian.image.ι t.f
  have hqr : q ≫ r = 0 := (retraction s).s_r
  have hsum : r ≫ s.iCycles + d ≫ q = 𝟙 _ := (retraction s).id
  have hz : s.iCycles ≫ d = 0 := s.cyclesImageSES.zero
  let conn (b : Abelian.image t.f ⟶ Z) :=
    t.imageCyclesHomologySES_shortExact.extClass.comp (Ext.mk₀ b) (add_zero 1)
  have cn (z : (cs K n).g.hom.ker) : coords.{w} K n z =
      (restrictCocycle K n z, conn (q ≫ z.val)) := rfl
  have cn0 (b : Abelian.image t.f ⟶ Z) : conn b = (0 : Ext.{w} t.homology Z 1) ↔
      ∃ a : t.cycles ⟶ Z, t.boundaryCyclesMap ≫ a = b :=
    t.imageCyclesHomologySES_shortExact.extClass_comp_mk₀_eq_zero_iff b
  constructor
  · ext z
    change coords K n z = (0 : (_ × Ext.{w} _ _ 1)) ↔ ∃ a : t.X₂ ⟶ Z, (cs K n).abToCycles a = z
    constructor
    · intro h
      rw [cn] at h
      obtain ⟨a, ha⟩ := (cn0 _).mp (congrArg Prod.snd h)
      refine ⟨(retraction t).r ≫ a, Subtype.ext ?_⟩
      have aux : s.iCycles ≫ z.val = 0 := by
        rw [← π_restrictCocycle, show restrictCocycle K n z = 0 from congrArg Prod.fst h, comp_zero]
      have hh := congrArg (· ≫ z.val) hsum
      simp only [Preadditive.add_comp, Category.assoc, aux, comp_zero, zero_add,
        Category.id_comp] at hh
      change t.f ≫ (retraction t).r ≫ a = z.val
      rw [reassoc_of% (f_retraction t), ← t.factorThruImage_boundaryCyclesMap_assoc, ha]
      exact hh
    · rintro ⟨a, rfl⟩
      rw [cn]
      apply Prod.ext
      · apply (cancel_epi s.homologyπ).mp
        rw [π_restrictCocycle]
        change s.iCycles ≫ s.g ≫ a = s.homologyπ ≫ (0 : s.homology ⟶ Z)
        rw [s.iCycles_g_assoc, zero_comp, comp_zero]
      · refine (cn0 _).mpr ⟨t.iCycles ≫ a, ?_⟩
        change t.boundaryCyclesMap ≫ t.iCycles ≫ a = q ≫ t.f ≫ a
        rw [t.boundaryCyclesMap_i_assoc, reassoc_of% hqt]
  · rintro ⟨a, e⟩
    obtain ⟨γ, hγ⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
      (t.imageCyclesHomologySES_shortExact.extPresentationSequence_epi Z) e
    obtain ⟨b, rfl⟩ := Ext.addEquiv₀.symm.surjective γ
    let v : s.X₂ ⟶ Z := r ≫ s.homologyπ ≫ a + d ≫ b
    have closed : s.f ≫ v = 0 := by
      rw [Preadditive.comp_add, reassoc_of% (f_retraction s), s.toCycles_comp_homologyπ_assoc,
        ← s.toCycles_i_assoc, reassoc_of% hz, zero_comp, zero_comp, comp_zero, zero_add]
    refine ⟨⟨v, closed⟩, ?_⟩
    rw [cn]
    apply Prod.ext
    · apply (cancel_epi s.homologyπ).mp
      rw [π_restrictCocycle]
      change s.iCycles ≫ (r ≫ s.homologyπ ≫ a + d ≫ b) = _
      rw [Preadditive.comp_add, reassoc_of% hr, reassoc_of% hz, zero_comp, add_zero]
    · change conn (q ≫ (r ≫ s.homologyπ ≫ a + d ≫ b)) = e
      rw [Preadditive.comp_add, reassoc_of% hqr, reassoc_of% hq, zero_comp, zero_add]
      exact hγ

private def previousHomologyIso (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :
    K.homology n ≅ (lo K n).homology :=
  K.homologyIsoSc' (n + 1) n _ (by simp) rfl

private def successorHomologyIso (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :
    K.homology (n + 1) ≅ (up K n).homology :=
  K.homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)

private def dualMove {M N : AddCommGrpCat.{0}} (e : M ≅ N) : (N ⟶ Z) ≃+ (M ⟶ Z) :=
  ((preadditiveYoneda.obj Z).mapIso e.op).addCommGroupIsoToAddEquiv

private def quotientModel (K : ChainComplex AddCommGrpCat.{0} ℕ) (n : ℕ) :=
  (co K).homologyIsoSc' n (n + 1) (n + 2) (by simp) (by simp) ≪≫ (cs K n).abHomologyIso

/-- For a nonnegative chain complex $K$ of projective abelian groups, integral cocycles in degree
$n + 1$ modulo coboundaries are isomorphic to $\operatorname{Hom}(H, \mathbb Z) \times
\operatorname{Ext}^1(H', \mathbb Z)$, where $H$ is the homology of $K_{n+2} \to K_{n+1} \to K_n$
and $H'$ is the homology at $K_n$ of $K$. -/
private def cocycleClasses (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)]
    (n : ℕ) : ((cs K n).g.hom.ker ⧸ (cs K n).abToCycles.range) ≃+
      ((up K n).homology ⟶ Z) × Ext.{w} (lo K n).homology Z 1 :=
  let h := coordinates_ker_surjective.{w} K n
  (QuotientAddGroup.quotientAddEquivOfEq h.1.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ h.2)

private def splitUniversalCoefficient (K : ChainComplex AddCommGrpCat.{0} ℕ)
    [∀ i, Projective (K.X i)] (n : ℕ) :
    (co K).homology (n + 1) ≃+ ((K.homology (n + 1) ⟶ Z) × Ext.{w} (K.homology n) Z 1) :=
  (quotientModel K n).addCommGroupIsoToAddEquiv.trans ((cocycleClasses.{w} K n).trans
    ((dualMove (successorHomologyIso K n)).prodCongr (pullIso (previousHomologyIso K n))))

/-- **Integral cohomology from adjacent finitely generated homology groups.**

For a chain complex of projective abelian groups, integral cohomology in degree $n + 1$
is isomorphic to the free quotient of homology in that degree times the torsion of
homology in degree $n$, if both groups are finitely generated. The splitting is not natural.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, Corollary 3.3, printed p. 196, for free abelian chain groups;
projective abelian groups are free. -/
public def decomposition (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)] (n : ℕ)
    [Module.Finite ℤ (K.homology (n + 1))] [Module.Finite ℤ (K.homology n)] :
    (co K).homology (n + 1) ≃+
      (K.homology (n + 1) ⧸ AddCommGroup.torsion (K.homology (n + 1))) ×
        AddCommGroup.torsion (K.homology n) := by
  letI := HasExt.standard AddCommGrpCat.{0}
  exact (splitUniversalCoefficient.{1} K n).trans
    ((dualEquivFreeQuotient _).prodCongr (extEquivTorsion.{1} _))

private def lower (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)] (n : ℕ)
    [Module.Finite ℤ (K.homology n)] :
    (co K).homology (n + 1) ≃+ (K.homology (n + 1) ⟶ Z) × torA (K.homology n) :=
  letI := HasExt.standard AddCommGrpCat.{0}
  (splitUniversalCoefficient.{1} K n).trans ((AddEquiv.refl _).prodCongr (extEquivTorsion.{1} _))

private def quotientDual {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    [IsAddTorsionFree B] [Finite T] (e : A ≃+ B × T) : (A ⧸ torA A) ≃+ B := by
  let f := (AddMonoidHom.fst B T).comp e.toAddMonoidHom
  have hk : torA A = f.ker := by
    ext x
    exact (e.injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom)).symm.trans
      (IsOfFinAddOrder.prod_iff.trans ((and_iff_left (isOfFinAddOrder_of_finite _)).trans
        (isOfFinAddOrder_iff_eq_zero _)))
  exact (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f (fun x ↦
      ⟨e.symm (x, 0), congrArg Prod.fst (e.apply_symm_apply (x, 0))⟩))

omit [HasExt.{w} AddCommGrpCat.{0}] in
private lemma quotientDual_mk {A B T : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    [IsAddTorsionFree B] [Finite T] (e : A ≃+ B × T) (x : A) :
    quotientDual e (QuotientAddGroup.mk x) = (e x).1 := rfl

private instance tfHom (A : AddCommGrpCat.{0}) : IsAddTorsionFree (A ⟶ Z) :=
  Function.Injective.isAddTorsionFree
    ((AddMonoidHom.coeFn A ℤ).comp (homAddEquiv (M := A) (N := Z)).toAddMonoidHom)
    (DFunLike.coe_injective.comp homAddEquiv.injective)

private def onTors {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) :
    torA A ≃+ torA B :=
  (e.addSubgroupMap (torA A)).trans (AddEquiv.addSubgroupCongr e.map_torsion)

private def kernelTors {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [IsAddTorsionFree A] [Finite B] : torA (A × B) ≃+ B where
  toFun x := x.val.2
  invFun b := ⟨(0, b), IsOfFinAddOrder.prod_iff.mpr
    ⟨IsOfFinAddOrder.zero, isOfFinAddOrder_of_finite b⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · exact ((isOfFinAddOrder_iff_eq_zero _).mp (IsOfFinAddOrder.prod_iff.mp x.property).1).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- **Torsion shifts up one degree in integral cohomology.**

For a nonnegative complex of projective abelian groups, the torsion subgroup of integral
cohomology in degree $n + 1$ is isomorphic to the torsion subgroup of homology in degree $n$
if that lower homology group is finitely generated.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, derived from Theorem 3.2 and the discussion before
Corollary 3.3, printed pp. 195–196. -/
public def torsionShift (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)] (n : ℕ)
    [Module.Finite ℤ (K.homology n)] :
    torA ((co K).homology (n + 1)) ≃+ torA (K.homology n) := by
  exact (onTors (lower K n)).trans kernelTors

/-- **Cohomology modulo torsion evaluates on integral homology.**

For a nonnegative complex of projective abelian groups, evaluation identifies integral
cohomology modulo torsion in degree $n + 1$ with the full integral dual of homology in
that degree, assuming finite generation only in degree $n$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, Theorem 3.2, printed p. 195, and the computation of the
extension term on p. 196; the quotient identification is derived here. -/
public def evaluationModTorsion (K : ChainComplex AddCommGrpCat.{0} ℕ)
    [∀ i, Projective (K.X i)] (n : ℕ) [Module.Finite ℤ (K.homology n)] :
    ((co K).homology (n + 1) ⧸ torA ((co K).homology (n + 1))) ≃+ (K.homology (n + 1) ⟶ Z) :=
  quotientDual (lower K n)
end

private lemma eval_read (K : ChainComplex AddCommGrpCat.{0} ℕ) [∀ i, Projective (K.X i)] (n : ℕ)
    [Module.Finite ℤ (K.homology n)]
    (z : (cs K n).g.hom.ker) :
    evaluationModTorsion K n
      (QuotientAddGroup.mk ((quotientModel K n).inv
        (QuotientAddGroup.mk (s := (cs K n).abToCycles.range) z))) =
      (successorHomologyIso K n).hom ≫ restrictCocycle K n z := by
  let q := QuotientAddGroup.mk (s := (cs K n).abToCycles.range) z
  rw [show evaluationModTorsion K n _ = _ from quotientDual_mk (lower K n) _]
  let _ : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard _
  change (successorHomologyIso K n).hom ≫ (cocycleClasses.{1} K n
    ((quotientModel K n).hom ((quotientModel K n).inv q))).1 = _
  rw [show (quotientModel K n).hom ((quotientModel K n).inv q) = q from
    ConcreteCategory.congr_hom (quotientModel K n).inv_hom_id q]
  rfl

/-- **Evaluation modulo torsion on a cocycle and a cycle.**

For a nonnegative complex of projective abelian groups with finitely generated homology in
degree $n$, the quotient isomorphism in degree $n + 1$ evaluates a class on a homology
class by applying its representing integer-valued cocycle to the representing cycle.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, evaluation map preceding Theorem 3.2, printed pp. 191–192;
the formula on the quotient by torsion is derived here. -/
public theorem evaluationModTorsion_apply (K : ChainComplex AddCommGrpCat.{0} ℕ)
    [∀ i, Projective (K.X i)] (n : ℕ) [Module.Finite ℤ (K.homology n)]
    (z : (co K).cycles (n + 1)) (x : K.cycles (n + 1)) :
    (evaluationModTorsion K n (QuotientAddGroup.mk ((co K).homologyπ (n + 1) z)))
        (K.homologyπ (n + 1) x) =
      (show K.X (n + 1) ⟶ Z from (co K).iCycles (n + 1) z) (K.iCycles (n + 1) x) := by
  let S := cs K n
  let C := co K
  let u := C.cyclesIsoSc' n (n + 1) (n + 2) (by simp) (by simp)
  let φ := S.abCyclesIso.hom (u.hom z)
  have hπ : C.homologyπ (n + 1) ≫ (quotientModel K n).hom =
      u.hom ≫ S.abCyclesIso.hom ≫ S.abLeftHomologyData.π :=
    (C.π_homologyIsoSc'_hom_assoc ..).trans
      (congrArg (u.hom ≫ ·) S.abLeftHomologyData.homologyπ_comp_homologyIso_hom)
  have hrep : C.homologyπ (n + 1) z =
      (quotientModel K n).inv (QuotientAddGroup.mk (s := S.abToCycles.range) φ) :=
    (ConcreteCategory.congr_hom (quotientModel K n).hom_inv_id _).symm.trans
      (congrArg (quotientModel K n).inv (ConcreteCategory.congr_hom hπ z))
  have hx : K.homologyπ (n + 1) ≫ (successorHomologyIso K n).hom ≫ restrictCocycle K n φ =
      K.iCycles (n + 1) ≫ φ.val := by
    rw [successorHomologyIso, K.π_homologyIsoSc'_hom_assoc, π_restrictCocycle]
    exact K.cyclesIsoSc'_hom_iCycles_assoc ..
  have hφ : φ.val = C.iCycles (n + 1) z :=
    (ConcreteCategory.congr_hom S.abLeftHomologyData.cyclesIso_hom_comp_i (u.hom z)).trans
      (ConcreteCategory.congr_hom (C.cyclesIsoSc'_hom_iCycles ..) z)
  rw [hrep, eval_read]
  exact (ConcreteCategory.congr_hom hx x).trans
    (congrArg (fun f : K.X (n + 1) ⟶ Z ↦ f (K.iCycles (n + 1) x)) hφ)

/-- **Degree-zero integral cohomology of a chain complex.**

Zeroth integral cohomology of a nonnegative chain complex of abelian groups is isomorphic to
the torsion-free quotient of its zeroth homology if that group is finitely generated.
No projectivity assumption on the chain groups is needed in this degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §3.1, Corollary 3.3, printed p. 196, for free chain groups;
the weaker hypotheses in degree zero are derived here. -/
public def decompositionZero (K : ChainComplex AddCommGrpCat.{0} ℕ)
    [Module.Finite ℤ (K.homology 0)] :
    (co K).homology 0 ≃+ (K.homology 0 ⧸ AddCommGroup.torsion (K.homology 0)) := by
  let C := co K
  let S := C.sc' 0 0 1
  let e := C.isoHomologyπ₀.symm ≪≫ C.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫ S.abCyclesIso
  let q := K.pOpcycles 0
  let f : (K.opcycles 0 ⟶ Z) →+ S.g.hom.ker :=
    AddMonoidHom.mk' (fun a ↦ ⟨q ≫ a, show K.d 1 0 ≫ q ≫ a = 0 by simp [q]⟩)
      (fun a b ↦ Subtype.ext (Preadditive.comp_add ..))
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact (cancel_epi q).mp (congrArg Subtype.val h)
    · intro z
      refine ⟨K.descOpcycles z.val 1 (by simp) z.property, Subtype.ext ?_⟩
      exact K.p_descOpcycles z.val 1 (by simp) z.property
  exact e.addCommGroupIsoToAddEquiv.trans ((AddEquiv.ofBijective f hf).symm.trans
    ((dualMove K.isoHomologyι₀).trans (dualEquivFreeQuotient _)))

end HomologicalComplex.IntegralCohomology
