/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import MathlibExt.CategoryTheory.Functor.Derived.FunctorialResolutionChoiceComparison

/-!
# Nonzero model maps from two actual scalar resolutions

Let \(R=\mathbb Z/6\) and \(C\) be its module category. Use the native identity
localizer for the isomorphism property, with the identity coefficient functor
and any actual localization \(L\) of that property. Multiplication by five
and the identity give two natural resolution choices, because \(5^2=1\) in \(R\).

Their canonical model-choice map is the original multiplication-by-five map.
It is nonzero and differs from the identity on the rank-one free module.
The two opposite choices satisfy the actual cocycle identity. Transporting
the original scalar-two and scalar-three endomorphisms through these choices
gives scalar four and scalar three, respectively; both are nonzero.

Every model isomorphism is obtained from the native derivability and actual
resolution maps. The coefficient ring here has six elements. No particular
right-derived comparison isomorphism or scalar-model outcome is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ScalarFiveResolutionChoices

private abbrev R := ZMod 6
private abbrev C := ModuleCat.{0} R
private abbrev U : C ⥤ C := 𝟭 C
private abbrev W : MorphismProperty C := MorphismProperty.isomorphisms C
private abbrev Φ : LocalizerMorphism W W := LocalizerMorphism.id W

local instance : W.ContainsIdentities := by
  constructor
  intro M
  change IsIso (𝟙 M)
  infer_instance

private theorem id_derives : Φ.Derives U := by
  intro M N f hf
  change IsIso f
  exact hf

private abbrev u₁ : 𝟭 C ⟶ U ⋙ Φ.functor := U.rightUnitor.inv
private abbrev u₅ : 𝟭 C ⟶ U ⋙ Φ.functor := (5 : ℕ) • u₁
private abbrev ν₅ : U ⋙ Φ.functor ⟶ U ⋙ Φ.functor :=
  (5 : ℕ) • 𝟙 (U ⋙ Φ.functor)
private abbrev rankOne : C := ModuleCat.of R R

private theorem five_isUnit : IsUnit (5 : R) := by
  refine ⟨⟨5, 5, ?_, ?_⟩, rfl⟩ <;> decide

private theorem hu₁ : ∀ M : C, W (u₁.app M) := by
  intro M
  change IsIso (U.rightUnitor.inv.app M)
  infer_instance

private theorem hu₅ : ∀ M : C, W (u₅.app M) := by
  intro M
  change IsIso ((5 : ℕ) • 𝟙 M)
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (fun x : M => (5 : ℕ) • x)
  have hb : Function.Bijective (fun x : M => ((5 : ℕ) : R) • x) :=
    five_isUnit.smul_bijective
  simpa only [Nat.cast_smul_eq_nsmul] using hb

universe uD vD

variable {D : Type uD} [Category.{vD} D] (L : C ⥤ D) [L.IsLocalization W]

private theorem five_lift : ∀ M : C,
    L.map (u₅.app M) ≫ L.map (ν₅.app M) = L.map (u₁.app M) := by
  intro M
  have hsource : u₅.app M ≫ ν₅.app M = u₁.app M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (5 : ℕ) • ((5 : ℕ) • (x : M)) = x
    simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
      show (5 : R) * (5 : R) = 1 by decide, one_smul]
  rw [← L.map_comp, hsource]

/-- **The actual scalar-five model choice.** Scalar five and the identity
are two natural isomorphism-valued resolutions. Their model functors have the
canonical choice isomorphism given by native right-derivability.

**Hypotheses.** \(R=\mathbb Z/6\), the native identity localizer and identity
coefficient functor are used, and \(L\) is any localization of isomorphisms.

**Local data.** Put \(R=\mathbb Z/6\), and let \(C\) be its module category
in carrier universe zero. Set \(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\) and
\(\Phi=\mathrm{id}_W\), with underlying functor \(\Phi_{\rm fun}=\mathrm{Id}_C\).
Let \(L:C\to D\) be any localization of \(W\) into an arbitrary category \(D\).
Write \(\mathcal M=U\circ\Phi_{\rm fun}\circ U\). The canonical identity
resolution is \(u_1:\mathrm{Id}_C\Rightarrow\Phi_{\rm fun}\circ U\);
\(u_5=5u_1\) and \(\nu_5=5\mathrm{Id}_{\Phi_{\rm fun}\circ U}\). The result is
\(\chi_5=\chi(u_5,u_1):\mathcal M\cong\mathcal M\).

Source: derived here. -/
def scalarFiveModelChoice : ((U ⋙ Φ.functor) ⋙ U) ≅ ((U ⋙ Φ.functor) ⋙ U) :=
  Functor.totalRightDerivedFunctorialResolutionChoiceIso Φ U L id_derives U U
    u₅ hu₅ u₁ hu₁

/-- **The canonical choice map is the actual scalar map.** Its forward
natural transformation equals multiplication by five on the model functor.
The actual lift satisfies its resolution square before and after localization.

**Hypotheses.** The coefficient ring is \(R=\mathbb Z/6\), with the two
displayed natural resolutions and the native identity derivability structure.

**Local data.** \(R=\mathbb Z/6\), \(C=\operatorname{Mod}^{0}_R\),
\(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\), \(\Phi=\mathrm{id}_W\), and its
underlying functor is \(\Phi_{\rm fun}=\mathrm{Id}_C\). An arbitrary \(L:C\to D\)
localizes \(W\). Put \(\mathcal M=U\circ\Phi_{\rm fun}\circ U\),
\(u_1:\mathrm{Id}_C\Rightarrow\Phi_{\rm fun}\circ U\) the canonical identity
resolution, \(u_5=5u_1\), \(\nu_5=5\mathrm{Id}_{\Phi_{\rm fun}\circ U}\),
and \(\chi_5=\chi(u_5,u_1):\mathcal M\cong\mathcal M\). The asserted equality
is \(\chi_5.\mathrm{hom}=U(\nu_5):\mathcal M\Rightarrow\mathcal M\), meaning
\((\chi_5)_M=U(\nu_{5,M})\) at every \(R\)-module \(M\).

Source: derived here. -/
theorem scalarFiveModelChoice_hom : (scalarFiveModelChoice L).hom =
    Functor.whiskerRight ν₅ U := by
  exact Functor.totalRightDerivedFunctorialResolutionChoiceIso_hom_eq_whiskerRight
    Φ U L id_derives U U u₅ hu₅ u₁ hu₁ ν₅ (five_lift L)

/-- **The choice map is nonzero.** The rank-one free module and its element
one witness a nonzero component of the actual canonical choice transformation.

**Hypotheses.** The coefficient ring is \(R=\mathbb Z/6\); the actual
resolutions are scalar five and the identity, with \(L\) as above.

**Local data.** \(R=\mathbb Z/6\), \(C=\operatorname{Mod}^{0}_R\),
\(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\), and \(\Phi=\mathrm{id}_W\) with
underlying \(\Phi_{\rm fun}=\mathrm{Id}_C\). An arbitrary \(L:C\to D\) localizes \(W\).
Put \(\mathcal M=U\circ\Phi_{\rm fun}\circ U\), let \(u_1\) be the canonical
identity resolution \(\mathrm{Id}_C\Rightarrow\Phi_{\rm fun}\circ U\), and set
\(u_5=5u_1\), \(\nu_5=5\mathrm{Id}_{\Phi_{\rm fun}\circ U}\),
\(\chi_5=\chi(u_5,u_1):\mathcal M\cong\mathcal M\). The assertion is
\(\chi_5.\mathrm{hom}\ne0\). On the actual rank-one module \(R\), its value at
one is \(5\ne0\), with the component identified as \(U(\nu_{5,R})\).

Source: derived here. -/
theorem scalarFiveModelChoice_nonzero : (scalarFiveModelChoice L).hom ≠ 0 := by
  rw [scalarFiveModelChoice_hom L]
  intro h
  have hc := NatTrans.congr_app h rankOne
  have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) hc
  change (5 : ℕ) • (1 : R) = 0 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (5 : R) ≠ 0) hx

/-- **The choice map differs from the identity.** Its component at the
rank-one free module sends one to five, while the identity sends one to one.

**Hypotheses.** The coefficient ring is \(R=\mathbb Z/6\), with the same
actual native model choices. Five is distinct from one in this ring.

**Local data.** \(R=\mathbb Z/6\), \(C=\operatorname{Mod}^{0}_R\),
\(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\), \(\Phi=\mathrm{id}_W\) with
underlying \(\Phi_{\rm fun}=\mathrm{Id}_C\), and an arbitrary \(L:C\to D\)
localizing \(W\). Set \(\mathcal M=U\circ\Phi_{\rm fun}\circ U\); the canonical
identity resolution is \(u_1:\mathrm{Id}_C\Rightarrow\Phi_{\rm fun}\circ U\).
Put \(u_5=5u_1\), \(\nu_5=5\mathrm{Id}_{\Phi_{\rm fun}\circ U}\) and
\(\chi_5=\chi(u_5,u_1):\mathcal M\cong\mathcal M\). The result is
\(\chi_5.\mathrm{hom}\ne\mathrm{Id}_{\mathcal M}\): at the actual module \(R\),
\(U(\nu_{5,R}))\) sends one to \(5\ne1\).

Source: derived here. -/
theorem scalarFiveModelChoice_not_identity :
    (scalarFiveModelChoice L).hom ≠ 𝟙 ((U ⋙ Φ.functor) ⋙ U) := by
  rw [scalarFiveModelChoice_hom L]
  intro h
  have hc := NatTrans.congr_app h rankOne
  have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) hc
  change (5 : ℕ) • (1 : R) = 1 at hx
  rw [nsmul_eq_mul, mul_one] at hx
  exact (by decide : (5 : R) ≠ 1) hx

/-- **The opposite choices give the actual cocycle.** Composing the choice
from scalar five to the identity with the reverse choice gives the identity
natural isomorphism of the model functor.

**Hypotheses.** The two actual resolutions have isomorphism components, and
the native identity localizer derives the identity coefficient functor.

**Local data.** \(R=\mathbb Z/6\), \(C=\operatorname{Mod}^{0}_R\),
\(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\), \(\Phi=\mathrm{id}_W\) with
underlying \(\Phi_{\rm fun}=\mathrm{Id}_C\), and arbitrary \(L:C\to D\)
localizing \(W\). Put \(\mathcal M=U\circ\Phi_{\rm fun}\circ U\). Let \(u_1\)
be the canonical identity resolution and \(u_5=5u_1\). Write
\(\nu_5=5\mathrm{Id}_{\Phi_{\rm fun}\circ U}\) and
\(\chi_5=\chi(u_5,u_1):\mathcal M\cong\mathcal M\). The assertion is
\(\chi(u_1,u_5)\circ\chi_5=\mathrm{Id}_{\mathcal M}\), with both actual
opposite-resolution choice maps retained.

Source: derived here. -/
theorem scalarFiveModelChoice_cocycle :
    scalarFiveModelChoice L ≪≫
        Functor.totalRightDerivedFunctorialResolutionChoiceIso Φ U L id_derives U U
          u₁ hu₁ u₅ hu₅ = Iso.refl ((U ⋙ Φ.functor) ⋙ U) := by
  calc
    scalarFiveModelChoice L ≪≫
        Functor.totalRightDerivedFunctorialResolutionChoiceIso Φ U L id_derives U U
          u₁ hu₁ u₅ hu₅ =
      Functor.totalRightDerivedFunctorialResolutionChoiceIso Φ U L id_derives U U
        u₅ hu₅ u₅ hu₅ := by
      exact Functor.totalRightDerivedFunctorialResolutionChoiceIso_cocycle
        Φ U L id_derives U U U u₅ hu₅ u₁ hu₁ u₅ hu₅
    _ = Iso.refl ((U ⋙ Φ.functor) ⋙ U) := by
      exact Functor.totalRightDerivedFunctorialResolutionChoiceIso_self
        Φ U L id_derives U u₅ hu₅

private abbrev scalarTransport (k : ℕ) : rankOne ⟶ rankOne :=
  Functor.totalRightDerivedResolutionTransport Φ U L id_derives rankOne rankOne
    (u₅.app rankOne) (hu₅ rankOne) (u₁.app rankOne) (hu₁ rankOne)
    ((k : ℕ) • 𝟙 rankOne)

/-- **Original scalar-two/three maps have concrete model transports.**
Through the two actual resolutions, scalar two is transported to scalar four
and scalar three to scalar three. The native maps and their order are retained.

**Hypotheses.** \(R=\mathbb Z/6\); the resolution components are scalar five
and identity, and \(L\) localizes the actual isomorphism property.

**Local data.** \(R=\mathbb Z/6\), \(C=\operatorname{Mod}^{0}_R\),
\(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\), \(\Phi=\mathrm{id}_W\) with
underlying identity functor, and arbitrary \(L:C\to D\) localizing \(W\).
Let \(u_1\) be the canonical identity resolution and \(u_5=5u_1\). Write
\(R U:D\to C\) for the native total right-derived functor, and
\(c_{j,R}:R\to R U(L(R))\) for the actual comparison along \(u_{j,R}\),
\(j=1,5\), on the rank-one module \(R\). For \(k\in\mathbb N\), define
\(\tau_k=c_{1,R}^{-1}\circ R U(L(k\,\mathrm{id}_R))\circ c_{5,R}:R\to R\).
The result is \(\tau_2=4\,\mathrm{id}_R\) and \(\tau_3=3\,\mathrm{id}_R\).

Source: derived here. -/
theorem scalarModelTransports :
    scalarTransport L 2 = (4 : ℕ) • 𝟙 rankOne ∧
      scalarTransport L 3 = (3 : ℕ) • 𝟙 rankOne := by
  constructor
  · have hs : u₅.app rankOne ≫ ((4 : ℕ) • 𝟙 rankOne) =
        ((2 : ℕ) • 𝟙 rankOne) ≫ u₁.app rankOne := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (4 : ℕ) • ((5 : ℕ) • (x : R)) = (2 : ℕ) • x
      simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
        show (4 : R) * (5 : R) = 2 by decide]
    have hloc : L.map (u₅.app rankOne) ≫ L.map ((4 : ℕ) • 𝟙 rankOne) =
        L.map ((2 : ℕ) • 𝟙 rankOne) ≫ L.map (u₁.app rankOne) := by
      rw [← L.map_comp, ← L.map_comp, hs]
    exact Functor.totalRightDerivedResolutionTransport_eq_map_of_localized_square
      Φ U L id_derives rankOne rankOne (u₅.app rankOne) (hu₅ rankOne)
      (u₁.app rankOne) (hu₁ rankOne) ((2 : ℕ) • 𝟙 rankOne)
      ((4 : ℕ) • 𝟙 rankOne) hloc
  · have hs : u₅.app rankOne ≫ ((3 : ℕ) • 𝟙 rankOne) =
        ((3 : ℕ) • 𝟙 rankOne) ≫ u₁.app rankOne := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change (3 : ℕ) • ((5 : ℕ) • (x : R)) = (3 : ℕ) • x
      simp only [← Nat.cast_smul_eq_nsmul (R := R), smul_smul,
        show (3 : R) * (5 : R) = 3 by decide]
    have hloc : L.map (u₅.app rankOne) ≫ L.map ((3 : ℕ) • 𝟙 rankOne) =
        L.map ((3 : ℕ) • 𝟙 rankOne) ≫ L.map (u₁.app rankOne) := by
      rw [← L.map_comp, ← L.map_comp, hs]
    exact Functor.totalRightDerivedResolutionTransport_eq_map_of_localized_square
      Φ U L id_derives rankOne rankOne (u₅.app rankOne) (hu₅ rankOne)
      (u₁.app rankOne) (hu₁ rankOne) ((3 : ℕ) • 𝟙 rankOne)
      ((3 : ℕ) • 𝟙 rankOne) hloc

/-- **Both transported coefficient maps are nonzero.** On the rank-one
free module their values at one are four and three, respectively.

**Hypotheses.** The ring is \(R=\mathbb Z/6\), with the same actual native
resolution choices. Four and three are nonzero in this ring.

**Local data.** \(R=\mathbb Z/6\), \(C=\operatorname{Mod}^{0}_R\),
\(U=\mathrm{Id}_C\), \(W=\mathrm{Iso}(C)\), \(\Phi=\mathrm{id}_W\) with
underlying identity functor, and arbitrary \(L:C\to D\) localizing \(W\).
The actual resolutions are the canonical identity \(u_1\) and \(u_5=5u_1\).
Let \(R U:D\to C\) be the native total right-derived functor and
\(c_{j,R}:R\to R U(L(R))\) its comparison along \(u_{j,R}\), \(j=1,5\).
Put \(\tau_k=c_{1,R}^{-1}\circ R U(L(k\,\mathrm{id}_R))\circ c_{5,R}:R\to R\).
The assertion is \(\tau_2\ne0\) and \(\tau_3\ne0\), with actual values at one
\(\tau_2(1)=4\ne0\) and \(\tau_3(1)=3\ne0\).

Source: derived here. -/
theorem scalarModelTransports_nonzero : scalarTransport L 2 ≠ 0 ∧
    scalarTransport L 3 ≠ 0 := by
  constructor
  · rw [(scalarModelTransports L).1]
    intro h
    have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) h
    change (4 : ℕ) • (1 : R) = 0 at hx
    rw [nsmul_eq_mul, mul_one] at hx
    exact (by decide : (4 : R) ≠ 0) hx
  · rw [(scalarModelTransports L).2]
    intro h
    have hx := congrArg (fun f : rankOne ⟶ rankOne => f.hom (1 : R)) h
    change (3 : ℕ) • (1 : R) = 0 at hx
    rw [nsmul_eq_mul, mul_one] at hx
    exact (by decide : (3 : R) ≠ 0) hx

end MathlibExtTest.ScalarFiveResolutionChoices
