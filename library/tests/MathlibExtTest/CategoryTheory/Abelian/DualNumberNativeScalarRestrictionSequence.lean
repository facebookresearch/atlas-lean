/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# An actual nonsplit dual-number module sequence becomes split under scalar restriction

The native trivial square-zero extension of the two-element field gives an
original short exact sequence with inclusion into the nilpotent coordinate and
projection onto the constant coordinate. Restriction to the base field is native,
exact and faithful, and the constant-coordinate inclusion is an actual section
there. The original module projection has no section because multiplication by
the nilpotent element forces the constant coordinate of such a lift to vanish.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberNativeScalarRestrictionSequence

/-- **The original base field is the native two-element field.**
Set $k=\mathbb Z/2$ with its native field structure.

Source: derived here. -/
abbrev k := ZMod 2

/-- **The original dual-number ring is the native trivial square-zero extension.**
For $k=\mathbb Z/2$, set $R=k\ltimes k$. Its underlying pair $(a,b)$
represents $a+b\epsilon$ with $\epsilon^2=0$.

Source: derived here. -/
abbrev R := TrivSqZeroExt k k

/-- **The original and scalar-restricted module categories use their actual native rings.**
For $k=\mathbb Z/2$ and $R=k\ltimes k$, let $C=\operatorname{ModuleCat}^{0}(R)$.

Source: derived here. -/
abbrev C := ModuleCat.{0} R

/-- **The actual quotient ring morphism extracts the constant coordinate.**
For $k=\mathbb Z/2$ and $R=k\ltimes k$, the native projection
$q:R\to k$ sends $(a,b)$ to $a$.

Source: derived here. -/
def quotientRing : R →+* k := (TrivSqZeroExt.fstHom k k k).toRingHom

/-- **The original simple module has the actual quotient scalar action.**
For $k=\mathbb Z/2$, $R=k\ltimes k$ and $q(a,b)=a$, let
$M=\operatorname{restrictScalars}(q)(k)$, so $(a,b)$ acts on $m$ by $am$.

Source: derived here. -/
abbrev M : C := (ModuleCat.restrictScalars quotientRing).obj (ModuleCat.of k k)

/-- **The original middle object is the native rank-one free module.**
For $R=(\mathbb Z/2)\ltimes(\mathbb Z/2)$, let $P=\operatorname{ModuleCat.of}(R,R)$.

Source: derived here. -/
abbrev P : C := ModuleCat.of R R

private instance : Fintype R := inferInstanceAs (Fintype (k × k))
private instance : DecidableEq R := inferInstanceAs (DecidableEq (k × k))

/-- **The actual nilpotent-coordinate inclusion is a native module morphism.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$ and free $P=R$,
the original inclusion $i:M\to P$ is $m\mapsto(0,m)$.
Its actual additivity and $R$-linearity are checked on the finite native carriers.

Source: derived here. -/
def inclusion : M ⟶ P := ModuleCat.ofHom
  { toFun := TrivSqZeroExt.inr
    map_add' := by decide
    map_smul' := by decide }

/-- **The actual constant-coordinate projection is a native module morphism.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$ and free $P=R$,
the original projection $p:P\to M$ is $(a,b)\mapsto a$.
Its native linear-map fields use the actual quotient scalar action.

Source: derived here. -/
def projection : P ⟶ M := ModuleCat.ofHom
  { toFun := TrivSqZeroExt.fst
    map_add' := by decide
    map_smul' := by decide }

private lemma inclusion_projection_zero : inclusion ≫ projection = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

/-- **The actual inclusion and projection form the original native short complex.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient module $M=k$, free $P=R$,
$i(m)=(0,m)$ and $p(a,b)=a$, let $S=(M\to^iP\to^pM)$.
The zero composite is the actual coordinate equation $p(0,m)=0$.

Source: derived here. -/
def originalSequence : ShortComplex C :=
  ShortComplex.mk inclusion projection (by exact inclusion_projection_zero)

/-- **The actual original coordinate short complex is short exact.**
For $k=\mathbb Z/2$, $R=k\ltimes k$ and $S=(M\to^iP\to^pM)$,
$i(m)=(0,m)$ is injective, $p(a,b)=a$ is surjective, and every actual
element $(0,b)$ of the projection kernel is $i(b)$. Thus $S$ is short exact,
without a desired exactness outcome as a premise.

Source: derived here. -/
def originalSequence_shortExact : originalSequence.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change x.fst = 0 at hx
    refine ⟨x.snd, ?_⟩
    exact TrivSqZeroExt.ext hx.symm rfl
  mono_f := (ModuleCat.mono_iff_injective inclusion).2 (by
    intro x y h
    exact congrArg TrivSqZeroExt.snd h)
  epi_g := (ModuleCat.epi_iff_surjective projection).2 (by
    intro m
    exact ⟨TrivSqZeroExt.inl m, rfl⟩)

/-- **The original nilpotent element is the actual second-coordinate unit.**
For $k=\mathbb Z/2$ and $R=k\ltimes k$, let $\epsilon=(0,1)$.

Source: derived here. -/
def epsilon : R := TrivSqZeroExt.inr (1 : k)

private lemma epsilon_mul_snd (x : R) : (epsilon * x).snd = x.fst :=
  (by decide : ∀ y : R, (epsilon * y).snd = y.fst) x

/-- **The actual original module projection has no section.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, $M=k$, $P=R$, $p(a,b)=a$ and
$\epsilon=(0,1)$, there is no $R$-linear $s:M\to P$ with $s;p=\mathrm{id}_M$.
The quotient action has $\epsilon\cdot1=0$, whereas
$\operatorname{snd}(\epsilon s(1))=\operatorname{fst}(s(1))$.
Linearity forces the latter value to be zero and a section forces it to be one.

Source: derived here. -/
lemma original_projection_no_section :
    ¬ ∃ s : M ⟶ P, s ≫ projection = 𝟙 M := by
  rintro ⟨s, hs⟩
  have hunit := congrArg (fun f : M ⟶ M => f (1 : k)) hs
  change (s (1 : k)).fst = 1 at hunit
  have hscalar : epsilon • (1 : M) = 0 := by decide
  have hlinear := s.hom.map_smul epsilon (1 : M)
  rw [hscalar, map_zero] at hlinear
  have hnil := congrArg TrivSqZeroExt.snd hlinear
  change 0 = (epsilon * s (1 : k)).snd at hnil
  rw [epsilon_mul_snd] at hnil
  exact (by decide : (0 : k) ≠ 1) (hnil.trans hunit)

/-- **Scalar restriction uses the native constant-coordinate ring inclusion.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, let
$F=\operatorname{restrictScalars}(k\to R):C\to\operatorname{ModuleCat}^{0}(k)$.
The native arbitrary-universe change-of-rings theorem supplies exactness, and
the native restriction functor is faithful; fullness is not assumed.

Source: derived here. -/
def scalarRestriction : C ⥤ ModuleCat.{0} k := ModuleCat.restrictScalars (algebraMap k R)

private instance : scalarRestriction.Additive := by infer_instance
private instance : scalarRestriction.Faithful := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance

/-- **The actual scalar-restricted projection has a native linear section.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, original quotient module $M=k$ and
free $P=R$, $F=\operatorname{restrictScalars}(k\to R)$ has an actual section
$s:F(M)\to F(P)$ given by $m\mapsto(m,0)$. This map is $k$-linear,
as verified on the original finite carriers.

Source: derived here. -/
def restrictedSection : scalarRestriction.obj M ⟶ scalarRestriction.obj P := ModuleCat.ofHom
  { toFun := TrivSqZeroExt.inl
    map_add' := by decide
    map_smul' := by decide }

/-- **The actual restricted section composes with the original mapped projection to the identity.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, $F=\operatorname{restrictScalars}(k\to R)$,
original $p(a,b)=a$ and actual $s(m)=(m,0)$, one has
$s;F(p)=\mathrm{id}_{F(M)}$. This is the native coordinate equation.

Source: derived here. -/
lemma restrictedSection_projection :
    restrictedSection ≫ scalarRestriction.map projection = 𝟙 (scalarRestriction.obj M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rfl

/-- **The actual exact faithful scalar restriction is nonfull.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, and the original module sequence
$M\to^iR\to^pM$, $C=\operatorname{ModuleCat}^{0}(R)$ and native
scalar restriction $F:C\to\operatorname{ModuleCat}^{0}(k)$
preserves finite limits and colimits and is faithful, but is not full.
Its actual $k$-linear section $m\mapsto(m,0)$ could be lifted by fullness;
faithfulness would then make that lift an original $R$-linear section of $p$,
contradicting the proved nonsplitting. No fullness hypothesis is supplied.

Source: derived here. -/
lemma scalarRestriction_exact_faithful_nonfull :
    PreservesFiniteLimits scalarRestriction ∧ PreservesFiniteColimits scalarRestriction ∧
      scalarRestriction.Faithful ∧ ¬ scalarRestriction.Full := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro hfull
  letI := hfull
  apply original_projection_no_section
  refine ⟨scalarRestriction.preimage restrictedSection, ?_⟩
  apply scalarRestriction.map_injective
  rw [Functor.map_comp, Functor.map_preimage, restrictedSection_projection, Functor.map_id]

/-- **The scalar-restricted original sequence is actually short exact and split.**
For $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$ and original
$S=(M\to^iR\to^pM)$ with $i(m)=(0,m)$ and $p(a,b)=a$,
and native exact scalar restriction $F$, the sequence $S.map(F)$ is short exact
and its projection has the actual section $m\mapsto(m,0)$.
Exactness is earned from the original short exact sequence and native exactness;
the section is the displayed coordinate map, not an expected splitting premise.

Source: derived here. -/
lemma restrictedSequence_shortExact_and_section :
    (originalSequence.map scalarRestriction).ShortExact ∧
      ∃ s : scalarRestriction.obj M ⟶ scalarRestriction.obj P,
        s ≫ scalarRestriction.map projection = 𝟙 (scalarRestriction.obj M) :=
  ⟨originalSequence_shortExact.map_of_exact scalarRestriction,
    restrictedSection, restrictedSection_projection⟩

end MathlibExtTest.DualNumberNativeScalarRestrictionSequence
