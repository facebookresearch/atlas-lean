/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodProjectionObstructionNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoZeroModel
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialIdentityWordRefinement
public import MathlibExtTest.CategoryTheory.Limits.Shapes.PeriodRefinementProjectionControls
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual limit-norm and reverse-kernel obstructions over the integers

A zero original left module gives a proved zero left limit. The native
word kernel chart constructs an actual map from the right module into the
original chosen limit, split by its original degree-zero second coordinate.
The endpoint operator is identity on this actual limit, so its twofold norm
is multiplication by two. A nonzero multiplication-by-three map over
`ZMod 6` lies in its kernel; the integral degree-zero coordinate proves
that its equation with the chosen image of one has no solution.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Limits.PeriodicGeneral
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement

universe uR vM

namespace MathlibExtTest.NativePeriodLimitNormObstructions

section ZeroSource

variable {R : Type uR} [Ring R] (N : ModuleCat.{vM} R) (d : ℕ) (hd : 0 < d)

local notation "M₀" => (0 : ModuleCat.{vM} R)
local notation "w₀" => (fun _ : Fin d => (0 : N ⟶ M₀))
local notation "A₀" => finiteTower M₀ N (0 : M₀ ⟶ M₀) d hd w₀
local notation "θ₀" => wordLimitEnd M₀ N (0 : M₀ ⟶ M₀) (𝟙 N) d hd w₀
  (by intro i; simp)

/-- **The original right-module inclusion has zero left coordinate.**
For an arbitrary ring `R` and module `N`, the actual native module map
\[
 b_N:N\longrightarrow 0\times N,\qquad x\longmapsto(0,x)
\]
uses the original middle module of the zero-left word tower.

Source: the native ModuleCat linear-map constructor. -/
def zeroWordPairInclusion : N ⟶ PeriodTwo.middle M₀ N :=
  ModuleCat.ofHom {
    toFun := fun x => (0, x)
    map_add' := by intro x y; exact Prod.ext (by simp) rfl
    map_smul' := by intro a x; exact Prod.ext (by simp) rfl }

/-- **The actual native kernel chart lifts the original right module into the limit.**
For a ring `R`, module `N` and positive period `d`, let `A₀` be the
original finite word tower with left module zero, both left maps zero and
right endpoint identity. Its actual left limit is zero, so the existing
native chart constructs
\[
 b_N;E^{-1}:N\longrightarrow\lim A_0.
\]
Here `b_N` is first lifted to the native word kernel. Its kernel condition
holds because the relation has the zero module as target.

Source: native kernel.lift and the earned finiteLimitNativeKernelIso. -/
def zeroWordLimitProbe : N ⟶ limit A₀ :=
  kernel.lift (finiteRelation M₀ N (0 : M₀ ⟶ M₀) d w₀)
      (zeroWordPairInclusion N) (by
        exact (isZero_zero (C := ModuleCat.{vM} R)).eq_of_tgt _ _) ≫
    (finiteLimitNativeKernelIso M₀ N (0 : M₀ ⟶ M₀) d hd w₀
      (PeriodTwo.zeroLeftLimit_isZero M₀)).inv

/-- **The original degree-zero second coordinate reads the actual chosen limit.**
For a ring `R`, module `N` and positive zero-left period `d`, put
\[
 r_N=\pi_0;\operatorname{second}:\lim A_0\longrightarrow N.
\]
Both arrows are the original native chosen-limit and module projections.

Source: native limit.π and the published second module projection. -/
def zeroWordLimitReadout : limit A₀ ⟶ N :=
  limit.π A₀ (op 0) ≫ PeriodTwo.second M₀ N

/-- **The actual limit probe retains its original zero-left module pair.**
For a ring `R`, module `N` and positive zero-left period `d`,
\[
 b_N E^{-1}\pi_0=b_N:N\longrightarrow0\times N.
\]
The native inverse chart and kernel inclusion supply this original
degree-zero characteristic, with no assumed limit model.

Source: the native inverse chart projection and kernel lift equation. -/
theorem zeroWordLimitProbe_π_zero :
    zeroWordLimitProbe N d hd ≫ limit.π A₀ (op 0) = zeroWordPairInclusion N := by
  unfold zeroWordLimitProbe
  rw [Category.assoc, finiteLimitNativeKernelIso_inv_π_zero, kernel.lift_ι]

/-- **The actual native limit contains the original right module as a retract.**
For a ring `R`, module `N` and positive zero-left period `d`,
\[
 \operatorname{probe}_N r_N=1_N.
\]
The proof uses the actual degree-zero coordinate, rather than an expected
limit isomorphism or recovery formula.

Source: zeroWordLimitProbe_π_zero and the original pair/second definitions. -/
theorem zeroWordLimitProbe_retraction :
    zeroWordLimitProbe N d hd ≫ zeroWordLimitReadout N d hd = 𝟙 N := by
  change zeroWordLimitProbe N d hd ≫ (limit.π A₀ (op 0) ≫ PeriodTwo.second M₀ N) = _
  calc
    _ = (zeroWordLimitProbe N d hd ≫ limit.π A₀ (op 0)) ≫
        PeriodTwo.second M₀ N := (Category.assoc _ _ _).symm
    _ = zeroWordPairInclusion N ≫ PeriodTwo.second M₀ N := by rw [zeroWordLimitProbe_π_zero]
    _ = 𝟙 N := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl

/-- **The original endpoint operator is identity on the zero-left word tower.**
For a ring `R`, module `N` and positive period `d`, the pair operator
`0 × id_N` is the actual identity on every original middle module, since
its first module is zero. Hence
\[
 \theta_{A_0}=1_{A_0}.
\]
No identity-operator or comparison hypothesis is supplied.

Source: native natural-transformation and module-map extensionality. -/
theorem zeroWordEndpointTowerEnd_id :
    wordEndpointTowerEnd M₀ N (0 : M₀ ⟶ M₀) (𝟙 N) d hd w₀
      (by intro i; simp) = 𝟙 A₀ := by
  apply NatTrans.ext
  funext j
  change PeriodTwo.pairMap (0 : M₀ ⟶ M₀) (𝟙 N) = 𝟙 (PeriodTwo.middle M₀ N)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hf : PeriodTwo.first M₀ N = 0 :=
    (isZero_zero (C := ModuleCat.{vM} R)).eq_of_tgt _ _
  have hz := congrArg (fun f : PeriodTwo.middle M₀ N ⟶ M₀ => f.hom z) hf
  change z.1 = 0 at hz
  exact Prod.ext hz.symm rfl

/-- **The actual original chosen-limit endpoint operator is identity.**
For a ring `R`, module `N` and positive zero-left period `d`,
\[
 L\theta_{A_0}=1_{\lim A_0}.
\]
This follows by applying the native limit functor to the original tower
operator identity, retaining the chosen limit object.

Source: zeroWordEndpointTowerEnd_id and native lim.map_id. -/
theorem zeroWordLimitEnd_id : θ₀ = 𝟙 (limit A₀) := by
  change lim.map (wordEndpointTowerEnd M₀ N (0 : M₀ ⟶ M₀) (𝟙 N) d hd w₀
    (by intro i; simp)) = _
  rw [zeroWordEndpointTowerEnd_id]
  exact (lim : (ℕᵒᵖ ⥤ ModuleCat.{vM} R) ⥤ ModuleCat.{vM} R).map_id A₀

/-- **Every twofold norm is the actual scalar-two map of the chosen limit.**
For a ring `R`, module `N`, positive zero-left period `d`, and any
exponent `e : ℕ`,
\[
 N_{e,2}(L\theta_{A_0})=2\,1_{\lim A_0}.
\]
The preceding actual operator identity and published native identity norm
calculation prove this, without a scalar-norm outcome premise.

Source: zeroWordLimitEnd_id and normMap_identity_two. -/
theorem zeroWordLimitNorm_two (e : ℕ) : normMap θ₀ e 2 = (2 : ℕ) • 𝟙 (limit A₀) := by
  rw [zeroWordLimitEnd_id]
  exact normMap_identity_two (limit A₀) e

end ZeroSource

section ModSix

open MathlibExtTest.PeriodRefinementProjectionControls (Q two three)

local notation "M₀" => (0 : ModuleCat.{0} ℤ)
local notation "w₆" => (fun _ : Fin 2 => (0 : Q ⟶ M₀))
local notation "A₆" => finiteTower M₀ Q (0 : M₀ ⟶ M₀) 2 (by decide) w₆
local notation "θ₆" => wordLimitEnd M₀ Q (0 : M₀ ⟶ M₀) (𝟙 Q) 2 (by decide) w₆
  (by intro i; simp)
local notation "P₆" => refinementKernelProjection M₀ Q (0 : M₀ ⟶ M₀) (𝟙 Q)
  2 (by decide) w₆ (by intro i; simp) 2

/-- **A nonzero scalar-three map enters the actual zero-left chosen limit.**
For `R = ℤ`, `Q = ZMod 6`, positive period two and the original zero-left
word tower, the actual morphism is
\[
 a_6=3\,1_Q;\operatorname{probe}_Q:Q\longrightarrow\lim A_6.
\]
The source scalar is the already proved nonzero original module map.

Source: the original scalar-three map and actual native limit probe. -/
def threeLimitWitness : Q ⟶ limit A₆ := three ≫ zeroWordLimitProbe Q 2 (by decide)

/-- **The actual scalar-three limit witness is nonzero.**
For the original integer-module period-two model with `Q = ZMod 6`,
\[
 a_6\ne0.
\]
Postcomposition with the actual original-coordinate retraction recovers the
published nonzero scalar-three map on `Q`.

Source: zeroWordLimitProbe_retraction and the genuine scalar-three witness. -/
theorem threeLimitWitness_ne_zero : threeLimitWitness ≠ 0 := by
  intro h
  apply MathlibExtTest.PeriodRefinementProjectionControls.three_ne_zero
  have hh := congrArg (fun f : Q ⟶ limit A₆ => f ≫ zeroWordLimitReadout Q 2 (by decide)) h
  simpa only [threeLimitWitness, Category.assoc, zeroWordLimitProbe_retraction,
    Category.comp_id, zero_comp] using hh

/-- **The actual twofold chosen-limit norm kills the nonzero scalar-three witness.**
For `R = ℤ`, `Q = ZMod 6` and the original zero-left period-two tower,
\[
 a_6N_{2,2}(L\theta_6)=0.
\]
The actual norm is scalar two; the original nonzero scalar three is
annihilated because `3 ≫ 2 = 0` on the same module `Q`.

Source: the native chosen-limit norm formula and original scalar composition. -/
theorem threeLimitWitness_norm_zero : threeLimitWitness ≫ normMap θ₆ 2 2 = 0 := by
  have ht : (2 : ℕ) • three = 0 := by
    simpa only [two, comp_nsmul, Category.comp_id] using
      MathlibExtTest.PeriodRefinementProjectionControls.three_comp_two_zero
  rw [zeroWordLimitNorm_two Q 2 (by decide) 2]
  change (three ≫ zeroWordLimitProbe Q 2 (by decide)) ≫ (2 : ℕ) • 𝟙 (limit A₆) = 0
  rw [comp_nsmul, Category.comp_id, ← nsmul_comp, ht, zero_comp]

/-- **The actual chosen-limit norm is nonmonic over the six-element module.**
For the original integer-module zero-left period-two model,
\[
 \neg\operatorname{Mono}(N_{2,2}(L\theta_6)).
\]
The preceding actual nonzero morphism from `ZMod 6` gives its original
cancellation witness; no abstract failure or expected kernel is supplied.

Source: native mono cancellation with threeLimitWitness. -/
theorem modSix_limit_norm_not_mono : ¬ Mono (normMap θ₆ 2 2) := by
  intro h
  letI : Mono (normMap θ₆ 2 2) := h
  apply threeLimitWitness_ne_zero
  apply (cancel_mono (normMap θ₆ 2 2)).1
  rw [threeLimitWitness_norm_zero, zero_comp]

/-- **The actual reverse kernel projection is nonmonic with proved zero left limit.**
For `R = ℤ`, right module `ZMod 6`, positive period and repetition two,
and the original zero-left word data,
\[
 \neg\operatorname{Mono}(P_6).
\]
The native left limit is actually zero; the derived projection/norm
criterion carries the genuine scalar-three witness to this reverse map.

Source: refinementKernelProjection_mono_iff_limitNorm and the actual norm failure. -/
theorem modSix_kernel_projection_not_mono : ¬ Mono P₆ := by
  intro h
  apply modSix_limit_norm_not_mono
  exact (refinementKernelProjection_mono_iff_limitNorm M₀ Q (0 : M₀ ⟶ M₀) (𝟙 Q)
    2 (by decide) w₆ (by intro i; simp) 2 (by decide)
      (PeriodTwo.zeroLeftLimit_isZero M₀)).1 h

/-- **The native reverse-projection kernel has an actual nonzero module-map witness.**
For the same integer-module `ZMod 6` period-two model,
\[
 \exists b:Q\longrightarrow\ker P_6,\quad b\ne0.
\]
Lift the actual scalar-three witness to the chosen-limit norm kernel, then
use the inverse earned native kernel comparison to obtain this original map.

Source: kernel.lift and refinementProjectionKernelLimitNormIso.inv. -/
theorem modSix_kernel_projection_nonzero_witness :
    ∃ b : Q ⟶ kernel P₆, b ≠ 0 := by
  let a : Q ⟶ kernel (normMap θ₆ 2 2) :=
    kernel.lift _ threeLimitWitness threeLimitWitness_norm_zero
  have ha : a ≠ 0 := by
    intro h
    apply threeLimitWitness_ne_zero
    have hh := congrArg (fun f : Q ⟶ kernel (normMap θ₆ 2 2) =>
      f ≫ kernel.ι (normMap θ₆ 2 2)) h
    simpa only [a, kernel.lift_ι, zero_comp] using hh
  let e := refinementProjectionKernelLimitNormIso M₀ Q (0 : M₀ ⟶ M₀) (𝟙 Q)
    2 (by decide) w₆ (by intro i; simp) 2 (by decide)
      (PeriodTwo.zeroLeftLimit_isZero M₀)
  refine ⟨a ≫ e.inv, ?_⟩
  intro h
  apply ha
  have hh := congrArg (fun f : Q ⟶ kernel P₆ => f ≫ e.hom) h
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using hh

/-- **The genuine nonflat coefficient retains the actual new kernel obstruction.**
For `R = ℤ`, right module `ZMod 6` and the original zero-left period-two
model, `ZMod 6` is nonflat, `P₆` is nonmonic, and its native kernel has
the preceding nonzero original module-map witness.

Source: the published integral nonflatness and actual chosen-limit norm/kernel witnesses. -/
theorem modSix_nonflat_native_kernel_control :
    ¬ Module.Flat ℤ (ZMod 6) ∧ ¬ Mono P₆ ∧ ∃ b : Q ⟶ kernel P₆, b ≠ 0 :=
  ⟨MathlibExtTest.PeriodRefinementProjectionControls.modSix_not_flat,
    modSix_kernel_projection_not_mono, modSix_kernel_projection_nonzero_witness⟩

end ModSix

section Integer

local notation "Z" => ModuleCat.of ℤ ℤ
local notation "M₀" => (0 : ModuleCat.{0} ℤ)
local notation "wℤ" => (fun _ : Fin 2 => (0 : Z ⟶ M₀))
local notation "Aℤ" => finiteTower M₀ Z (0 : M₀ ⟶ M₀) 2 (by decide) wℤ
local notation "θℤ" => wordLimitEnd M₀ Z (0 : M₀ ⟶ M₀) (𝟙 Z) 2 (by decide) wℤ
  (by intro i; simp)
local notation "Pℤ" => refinementKernelProjection M₀ Z (0 : M₀ ⟶ M₀) (𝟙 Z)
  2 (by decide) wℤ (by intro i; simp) 2

/-- **The actual integral chosen-limit norm cannot divide its original probe of one.**
For right module `ℤ`, positive zero-left period and repetition two,
\[
 \neg\exists x\in\lim A_{\mathbb Z},\quad
 N_{2,2}(L\theta_{\mathbb Z})(x)=\operatorname{probe}_{\mathbb Z}(1).
\]
The actual degree-zero second readout would give `2y = 1` in `ℤ`.
This is a concrete original norm equation, not an assumed cokernel obstruction.

Source: the native scalar norm and actual limit-probe retraction. -/
theorem integer_limit_norm_no_half :
    ¬ ∃ x : limit Aℤ, (normMap θℤ 2 2).hom x =
      (zeroWordLimitProbe Z 2 (by decide)).hom (1 : ℤ) := by
  rintro ⟨x, hx⟩
  rw [zeroWordLimitNorm_two Z 2 (by decide) 2] at hx
  change (2 : ℕ) • x = (zeroWordLimitProbe Z 2 (by decide)).hom (1 : ℤ) at hx
  have h := congrArg (zeroWordLimitReadout Z 2 (by decide)).hom hx
  have hr := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ))
    (zeroWordLimitProbe_retraction Z 2 (by decide))
  change (zeroWordLimitReadout Z 2 (by decide)).hom
    ((zeroWordLimitProbe Z 2 (by decide)).hom (1 : ℤ)) = 1 at hr
  rw [map_nsmul, hr, nsmul_eq_mul] at h
  omega

/-- **The actual integral chosen-limit norm is not surjective.**
For the original integer right-module zero-left period-two tower,
\[
 \neg\operatorname{Surjective}(N_{2,2}(L\theta_{\mathbb Z})).
\]
The actual probe of one is the missing original limit value from the
preceding primitive equation.

Source: integer_limit_norm_no_half. -/
theorem integer_limit_norm_not_surjective :
    ¬ Function.Surjective (normMap θℤ 2 2).hom := by
  intro h
  obtain ⟨x, hx⟩ := h ((zeroWordLimitProbe Z 2 (by decide)).hom (1 : ℤ))
  exact integer_limit_norm_no_half ⟨x, hx⟩

/-- **The actual integral chosen-limit norm is nonepic.**
For the original integer zero-left period-two model,
\[
 \neg\operatorname{Epi}(N_{2,2}(L\theta_{\mathbb Z})).
\]
Native ModuleCat epimorphisms are surjective on their original carrier maps,
so the actual unsolved probe-of-one equation gives the cancellation obstruction.

Source: native ModuleCat.epi_iff_surjective and the explicit integral witness. -/
theorem integer_limit_norm_not_epi : ¬ Epi (normMap θℤ 2 2) := by
  intro h
  exact integer_limit_norm_not_surjective ((ModuleCat.epi_iff_surjective _).1 h)

/-- **The actual integral reverse kernel projection is nonepic.**
For `R = ℤ`, right module `ℤ`, positive period and repetition two, and
the original zero-left word data,
\[
 \neg\operatorname{Epi}(P_{\mathbb Z}).
\]
The native left limit is proved zero; the earned norm criterion carries
the actual integral missing-preimage witness to this original reverse map.

Source: refinementKernelProjection_epi_iff_limitNorm and the integral norm equation. -/
theorem integer_kernel_projection_not_epi : ¬ Epi Pℤ := by
  intro h
  apply integer_limit_norm_not_epi
  exact (refinementKernelProjection_epi_iff_limitNorm M₀ Z (0 : M₀ ⟶ M₀) (𝟙 Z)
    2 (by decide) wℤ (by intro i; simp) 2 (by decide)
      (PeriodTwo.zeroLeftLimit_isZero M₀)).1 h

end Integer

end MathlibExtTest.NativePeriodLimitNormObstructions
