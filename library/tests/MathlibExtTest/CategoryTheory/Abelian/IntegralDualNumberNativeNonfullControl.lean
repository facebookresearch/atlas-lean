/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeRestrictedBasis

/-!
# Actual integral scalar restriction is faithful and nonfull

The original coefficient forgets the square-zero ring action. An actual
integer-linear off-diagonal endomorphism of the restricted regular module does
not commute with epsilon multiplication, so it cannot be the image of an
original ring-linear map. This gives a native nonfull control independently of
the local free-target unit retraction.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeNonfullControl

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction

/-- **The actual restricted off-diagonal map reads the second coordinate into the first.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and native integer restriction $F$.
The actual integer-linear $\theta:FP\to FP$ is $\theta(a,b)=(b,0)$.
The original restricted integer action scales both coordinates, which proves
linearity. This map is not supplied as the image of an original ring map.

Source: derived here. -/
def offDiagonal : F.obj P ⟶ F.obj P := ModuleCat.ofHom
  { toFun := fun x => (⟨x.snd, 0⟩ : R)
    map_add' _ _ := rfl
    map_smul' n x := by
      apply TrivSqZeroExt.ext
      · change (algebraMap ℤ R n * x).snd = n * x.snd
        change n * x.snd + 0 * x.fst = n * x.snd
        simp
      · change (0 : ℤ) = n * 0
        simp }

/-- **The opposite actual restricted off-diagonal map reads the first coordinate into the second.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$ and native integer restriction $F$.
The actual integer-linear $\psi:FP\to FP$ is $\psi(a,b)=(0,a)$.
Both original coordinates carry the actual restricted integer action, so this is
a native restricted-module morphism with its explicit original values.

Source: derived here. -/
def oppositeOffDiagonal : F.obj P ⟶ F.obj P := ModuleCat.ofHom
  { toFun := fun x => (⟨0, x.fst⟩ : R)
    map_add' _ _ := rfl
    map_smul' n x := by
      apply TrivSqZeroExt.ext
      · change (0 : ℤ) = n * 0
        simp
      · change (algebraMap ℤ R n * x).fst = n * x.fst
        rfl }

/-- **The two actual restricted off-diagonal maps do not commute.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native integer restriction $F$,
$\theta(a,b)=(b,0)$ and $\psi(a,b)=(0,a)$.
The original restricted-module endomorphisms satisfy $\theta;\psi\ne\psi;\theta$.
On the actual original ring unit, the first composite is zero and the second is
one, so equality would force $0=1$ in the integral first coordinate.

Source: derived here. -/
lemma offDiagonal_noncommuting : offDiagonal ≫ oppositeOffDiagonal ≠
    oppositeOffDiagonal ≫ offDiagonal := by
  intro h
  have hx := congrArg (fun a : F.obj P ⟶ F.obj P => (a.hom (1 : R)).fst) h
  change (0 : ℤ) = 1 at hx
  exact zero_ne_one hx

/-- **The actual restricted off-diagonal map has nonzero kernel and is not invertible.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, regular $P=R$, native integer restriction $F$
and actual $\theta(a,b)=(b,0)$.
The original unit $1=(1,0)$ is nonzero and satisfies $\theta(1)=0$.
An inverse would make the native module map injective and force $1=0$.
The control uses the actual original element, not a supplied noninvertibility premise.

Source: derived here. -/
lemma offDiagonal_not_isIso : ¬ IsIso offDiagonal := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective offDiagonal).1 (by infer_instance)
  have hz : offDiagonal (1 : R) = offDiagonal (0 : R) := by rfl
  have hzero : (1 : R) = 0 := hi hz
  exact one_ne_zero hzero

/-- **The actual restricted off-diagonal map cannot be an original ring-linear image.**
Fix $R=\mathbb Z\ltimes\mathbb Z$, $\varepsilon=(0,1)$, regular $P=R$ and
native integer restriction $F$.
No original $R$-linear $f:P\to P$ satisfies $F(f)=\theta$, where
$\theta(a,b)=(b,0)$. Original linearity would give $f(\varepsilon)=\varepsilon f(1)$.
The actual restricted formula instead gives $\theta(\varepsilon)=1$ and
$\theta(1)=0$, a contradiction in the original ring.

Source: derived here. -/
lemma offDiagonal_not_original_image : ¬ ∃ f : P ⟶ P, F.map f = offDiagonal := by
  rintro ⟨f, hf⟩
  have hε : f.hom epsilon = (1 : R) := by
    have h := congrArg (fun a : F.obj P ⟶ F.obj P => a.hom epsilon) hf
    exact h
  have h1 : f.hom (1 : R) = 0 := by
    have h := congrArg (fun a : F.obj P ⟶ F.obj P => a.hom (1 : R)) hf
    exact h
  have h := f.hom.map_smul epsilon (1 : R)
  change f.hom (epsilon * 1) = epsilon * f.hom (1 : R) at h
  rw [mul_one, hε, h1, mul_zero] at h
  exact one_ne_zero h

/-- **The actual native integer restriction is not full.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and actual native integer restriction
$F:\operatorname{ModuleCat}^{0}(R)\to\operatorname{ModuleCat}^{0}(\mathbb Z)$.
Fullness would provide an original preimage of the actual off-diagonal map
$\theta(a,b)=(b,0)$, contradicting its proved original epsilon-action obstruction.
No nonfull outcome or expected Hom computation is an input assumption.

Source: derived here. -/
lemma integerRestriction_not_full : ¬ F.Full := by
  intro h
  letI := h
  exact offDiagonal_not_original_image ⟨F.preimage offDiagonal, F.map_preimage offDiagonal⟩

end MathlibExtTest.IntegralDualNumberNativeNonfullControl
