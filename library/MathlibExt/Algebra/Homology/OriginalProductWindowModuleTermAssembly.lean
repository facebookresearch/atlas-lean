/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalCochainTailBandProjectionCoordinates
public import MathlibExt.Algebra.Homology.CompatibleWindowCycleAssemblyCriterion
public import MathlibExt.LinearAlgebra.CompatibleFiniteBandCoordinates
public import MathlibExt.Algebra.Homology.CountableProductBandQuotient
public import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Original product-window terms assemble to original tail cycles

Let $K$ be the given cochain complex of $R$-modules, with its original product
charts $\chi_n:K^n\cong\prod_iX_{n,i}$ and triangular differentials. Fix the
original cutoff $p$. The tail $T$ is the actual kernel of the original prefix
projection; $W_r$ is the actual band complex on $[p,p+r+1)$. The maps $q_r$ and
$W_{r+1}\to W_r$ are the original native band projection and restriction.

The computed tail-term chart and native module-product comparison identify the
actual terms with their absolute product tuples. The original finite-band
projection and restriction retain those same coordinates. Consequently any
compatible family of actual window terms assembles to an original tail term,
and the original window projections jointly detect zero. The native cochain
squares then make an assembled family of window cycles an original tail cycle.
This statement concerns compatible cycle representatives; it does not provide
such representatives for a family of window homology or image classes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uR uM

namespace HomologicalComplex

variable {R : Type uR} [Ring R]
  (K : CochainComplex (ModuleCat.{uM} R) ℤ)
  (X : ℤ → ℕ → ModuleCat.{uM} R) [∀ n, HasProduct (X n)]
  (χ : ∀ n, K.X n ≅ ∏ᶜ X n)
  (b : ∀ n m i, X n i ⟶ X m i)
  (a : ∀ n m i, (j : Fin i) → X n j.val ⟶ X m i)
  (hrow : ∀ n m i, K.d n m ≫ (χ m).hom ≫ Pi.π (X m) i =
    (χ n).hom ≫ (Pi.π (X n) i ≫ b n m i +
      ∑ j : Fin i, Pi.π (X n) j.val ≫ a n m i j))
  (p : ℕ)

local notation "pr" => countableProductPrefixProjection K X χ b a hrow p
local notation "T" => kernel pr
local notation "A" n => fun i : {i : ℕ // p ≤ i} => X n i.val
local notation "B" r n => fun i : Pi.finiteBandIndex p (p + r + 1) => X n i.val.val

local instance originalTailTermProduct (n : ℤ) : HasProduct (A n) :=
  Pi.originalProductTailCoordinatesHasProduct (X n) p

/-- **The actual original window system.** Its depth-$r$ complex is the original
band $W_r$ on absolute indices $p\le i<p+r+1$.

Source: derived here. -/
abbrev originalProductWindowSystem (r : ℕ) : CochainComplex (ModuleCat.{uM} R) ℤ :=
  countableProductBand K X χ b a hrow p (p + r + 1)

local notation "W" => originalProductWindowSystem K X χ b a hrow p

/-- **The actual original window projection.** The map $q_r:T\to W_r$ is the
native projection from the original prefix-kernel tail to its original band.

Source: derived here. -/
abbrev originalProductWindowCut (r : ℕ) : T ⟶ W r :=
  countableProductBandProjection K X χ b a hrow p (p + r + 1)

/-- **The actual original consecutive window restriction.** Forget the upper
part of $W_{r+1}$ using the existing original band cochain map.

Source: derived here. -/
def originalProductWindowBond (r : ℕ) : W (r + 1) ⟶ W r :=
  countableProductBandRestriction K X χ b a hrow p (p + r + 1)
    (p + (r + 1) + 1) (by omega)

local notation "q" => originalProductWindowCut K X χ b a hrow p
local notation "bond" => originalProductWindowBond K X χ b a hrow p

/-- **The actual original tail term as an absolute module tuple.** Compose the
earned original cochain-tail coordinate chart with Mathlib's module-product
comparison. No comparison object or map is an input.

Source: derived here. -/
def originalProductTailTermTupleIso (n : ℤ) :
    T.X n ≅ ModuleCat.of R (∀ i : {i : ℕ // p ≤ i}, X n i.val) :=
  originalCochainTailTermCoordinateIso K X χ b a hrow p n ≪≫ ModuleCat.piIsoPi (A n)

/-- **The actual original window term as a native band tuple.** Mathlib's
module-product comparison reads precisely the original finite band factors.

Source: derived here. -/
def originalProductWindowTermTupleIso (r : ℕ) (n : ℤ) :
    (W r).X n ≅ ModuleCat.of R (∀ i : Pi.finiteBandIndex p (p + r + 1), X n i.val.val) :=
  ModuleCat.piIsoPi (B r n)

/-- **The original tail tuple retains the earned absolute coordinate.** Its
$i$th tuple projection is the original tail-term chart followed by coordinate
$i\ge p$.

Source: derived here. -/
@[reassoc]
lemma originalProductTailTermTupleIso_hom_projection (n : ℤ) (i : {i : ℕ // p ≤ i}) :
    (originalProductTailTermTupleIso K X χ b a hrow p n).hom ≫
        ModuleCat.ofHom (LinearMap.proj i) =
      (originalCochainTailTermCoordinateIso K X χ b a hrow p n).hom ≫ Pi.π (A n) i := by
  rw [originalProductTailTermTupleIso, Iso.trans_hom, Category.assoc,
    ModuleCat.piIsoPi_hom_ker_subtype]

/-- **The original window tuple retains the original finite product coordinate.**
Its tuple projection is the same native band-product projection.

Source: derived here. -/
@[reassoc]
lemma originalProductWindowTermTupleIso_hom_projection
    (r : ℕ) (n : ℤ) (i : Pi.finiteBandIndex p (p + r + 1)) :
    (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom ≫
        ModuleCat.ofHom (LinearMap.proj i) = Pi.π (B r n) i :=
  ModuleCat.piIsoPi_hom_ker_subtype (B r n) i

/-- **Actual original window projection is tuple restriction.** For an original
tail term $z$, the actual $q_r(z)$ has exactly the absolute coordinates of $z$
in the original band $[p,p+r+1)$.

Source: derived here. -/
lemma originalProductWindowCut_tuple (r : ℕ) (n : ℤ) (z : T.X n) :
    (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom ((q r).f n z) =
      LinearMap.actualFiniteBandProjection (fun i => X n i) p r
        ((originalProductTailTermTupleIso K X χ b a hrow p n).hom z) := by
  funext i
  have h := congrArg (fun f : T.X n ⟶ X n i.val.val => f.hom z)
    (show (q r).f n ≫ (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom ≫
          ModuleCat.ofHom (LinearMap.proj i) =
        (originalProductTailTermTupleIso K X χ b a hrow p n).hom ≫
          ModuleCat.ofHom (LinearMap.proj ⟨i.val.val, i.property⟩) from by
      calc
        _ = (q r).f n ≫ Pi.π (B r n) i := by
          rw [originalProductWindowTermTupleIso_hom_projection]
        _ = (originalCochainTailTermCoordinateIso K X χ b a hrow p n).hom ≫
            Pi.π (A n) ⟨i.val.val, i.property⟩ := by
          rw [originalCochainBandProjection_coordinate_chart, Category.assoc,
            originalAbsoluteTailFiniteBandProjection_π]
        _ = _ :=
          (originalProductTailTermTupleIso_hom_projection K X χ b a hrow p n
            ⟨i.val.val, i.property⟩).symm)
  exact h

/-- **Actual original consecutive restriction retains tuple coordinates.** The
native cochain map $W_{r+1}\to W_r$ becomes the original restriction of absolute
finite-band tuples.

Source: derived here. -/
lemma originalProductWindowBond_tuple (r : ℕ) (n : ℤ) (w : (W (r + 1)).X n) :
    (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom ((bond r).f n w) =
      LinearMap.actualFiniteBandRestriction (fun i => X n i) p r
        ((originalProductWindowTermTupleIso K X χ b a hrow p (r + 1) n).hom w) := by
  funext i
  have h := congrArg (fun f : (W (r + 1)).X n ⟶ X n i.val.val => f.hom w)
    (show (bond r).f n ≫ (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom ≫
          ModuleCat.ofHom (LinearMap.proj i) =
        (originalProductWindowTermTupleIso K X χ b a hrow p (r + 1) n).hom ≫
          ModuleCat.ofHom (LinearMap.proj ⟨⟨i.val.val, by omega⟩, i.property⟩) from by
      calc
        _ = (bond r).f n ≫ Pi.π (B r n) i := by
          exact congrArg (fun f => (bond r).f n ≫ f)
            (originalProductWindowTermTupleIso_hom_projection K X χ b a hrow p r n i)
        _ = Pi.π (B (r + 1) n) ⟨⟨i.val.val, by omega⟩, i.property⟩ := by
          change Pi.finiteBandRestriction p (p + r + 1) (X n) (p + (r + 1) + 1)
              (by omega) ≫ Pi.π (B r n) i = _
          rw [Pi.finiteBandRestriction_π]
        _ = _ := (originalProductWindowTermTupleIso_hom_projection K X χ b a hrow p
          (r + 1) n ⟨⟨i.val.val, by omega⟩, i.property⟩).symm)
  exact h

/-- **Compatible actual window terms assemble to an original tail term.** Read
the actual window terms through their computed module tuples, assemble their
original absolute coordinates, and apply the inverse earned tail-term chart.
Every original finite window value is retained.

Source: derived here. -/
lemma originalProductWindowTerms_assemble (n : ℤ) (x : ∀ r, (W r).X n)
    (hx : CompatibleWindowTermValues W bond n x) :
    ∃ z : T.X n, ∀ r, (q r).f n z = x r := by
  let y : ∀ r, ∀ i : Pi.finiteBandIndex p (p + r + 1), X n i.val.val :=
    fun r => (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom (x r)
  have hy : LinearMap.CompatibleActualBands (fun i => X n i) p y := by
    intro r
    change LinearMap.actualFiniteBandRestriction (fun i => X n i) p r
        ((originalProductWindowTermTupleIso K X χ b a hrow p (r + 1) n).hom (x (r + 1))) =
      (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom (x r)
    rw [← originalProductWindowBond_tuple, hx r]
  let t := LinearMap.assembleActualBands (fun i => X n i) p y
  let e := originalProductTailTermTupleIso K X χ b a hrow p n
  let z : T.X n := e.inv t
  have hz : e.hom z = t := e.toLinearEquiv.apply_symm_apply t
  refine ⟨z, ?_⟩
  intro r
  apply (originalProductWindowTermTupleIso K X χ b a hrow p r n).toLinearEquiv.injective
  change (originalProductWindowTermTupleIso K X χ b a hrow p r n).hom ((q r).f n z) = y r
  rw [originalProductWindowCut_tuple]
  change LinearMap.actualFiniteBandProjection (fun i => X n i) p r (e.hom z) = y r
  rw [hz]
  exact LinearMap.assembleActualBands_projection (fun i => X n i) p y hy r

/-- **Actual original window terms jointly detect zero.** If all original band
projections of an original tail term vanish, its computed absolute tuple has
all finite-band projections zero and hence is zero.

Source: derived here. -/
lemma originalProductWindowTerms_jointly_zero (n : ℤ) (z : T.X n)
    (hz : ∀ r, (q r).f n z = 0) : z = 0 := by
  apply (originalProductTailTermTupleIso K X χ b a hrow p n).toLinearEquiv.injective
  change (originalProductTailTermTupleIso K X χ b a hrow p n).hom z =
    (originalProductTailTermTupleIso K X χ b a hrow p n).hom 0
  rw [map_zero]
  apply LinearMap.actualFiniteBands_jointly_zero (fun i => X n i) p
  intro r
  rw [← originalProductWindowCut_tuple, hz r, map_zero]

/-- **Actual compatible original window cycles lift to original tail cycles.**
The proved original term assembly and next-degree zero detection satisfy the
native cochain criterion. All original finite-window cycle values are retained.
No homology representative or infinity identification is an input or conclusion.

Source: derived here. -/
lemma compatibleOriginalProductWindowCycles_lift
    (n : ℤ) (w : ∀ r, originalModuleCycles (W r) n)
    (hw : ∀ r, (bond r).f n (w (r + 1)).val = (w r).val) :
    ∃ z : originalModuleCycles T n, ∀ r, (q r).f n z.val = (w r).val :=
  compatibleWindowCycles_lift_of_originalTermAssembly T W q bond n
    (originalProductWindowTerms_assemble K X χ b a hrow p n)
    (originalProductWindowTerms_jointly_zero K X χ b a hrow p
      ((ComplexShape.up ℤ).next n)) w hw

end HomologicalComplex
