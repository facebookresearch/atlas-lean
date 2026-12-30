/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.PencilKernelAction
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section

/-!
# Cyclic families in arbitrary noncoprime rank and degree
-/

namespace MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurveVectorBundles
open MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.StableBundleModuli

open MathlibExt.AlgebraicGeometry.PrimeToEllAlterations (genericFieldMap)

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (.of k))}
  [IsProperCurve C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
  {n r : ℕ} {d : ℤ} {ζ : k}

omit [IsAlgClosed k] [CharZero k] in
private theorem noetherian_product (C B : Over (Spec (.of k))) [IsProperCurve C.hom]
    [LocallyOfFiniteType B.hom] : IsLocallyNoetherian (prod C B).left := by
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  exact LocallyOfFiniteType.isLocallyNoetherian
    ((Over.prodLeftIsoPullback C B).hom ≫ pullback.snd C.hom B.hom)

omit [IsAlgClosed k] [CharZero k] in
private theorem over_mem {B B' : Over (Spec (.of k))} (C : Over (Spec (.of k)))
    (g : B' ⟶ B) {W : B.left.Opens} (h : ∀ x, g.left x ∈ W) (x : (prod C B').left) :
    (prod.map (𝟙 C) g).left x ∈ (prod.snd : prod C B ⟶ B).left ⁻¹ᵁ W := by
  change ((prod.map (𝟙 C) g).left ≫ (prod.snd : prod C B ⟶ B).left) x ∈ W
  rw [← Over.comp_left, prod.map_snd]
  exact h _

omit [CharZero k] in
private theorem cyclic_of_pencil [NeZero n] (hn : 1 < n) (hr : 0 < r)
    {p : PlaneRing k} {W : (affineOver k (PlaneRing k)).left.Opens}
    (U : ParameterOpen n ζ p W) (hz : ζ ^ n = 1) {M N : C.left.Modules} (F : Five M N)
    [IsIntegral (prod C U.base).left]
    [Epi (familyMap (C := C) F ((planeParams k).comp U.g) n ζ)]
    (h : IsStableFamily C U.base (n * r) (Nat.mul_pos (zero_lt_one.trans hn) hr) (n * d)
      (kernel (familyMap (C := C) F ((planeParams k).comp U.g) n ζ))) :
    Nonempty (CyclicStableFamily C (n * r) (Nat.mul_pos (zero_lt_one.trans hn) hr) (n * d)) := by
  let D := (planeParams k).comp U.g
  obtain ⟨e, he⟩ := kernel_symmetry (C := C) F D U.σ U.unit U.fix U.scale hz U.period h.2.2.1
  let t := (prod.map (𝟙 C) U.σ).left
  have hgen : ∀ V : (prod C U.base).left.Opens, Nonempty V → genImage t ∈ V :=
    genImage_mem_of_iterHom t (n := n - 1) (by
      rw [Nat.sub_add_cancel (NeZero.pos n)]
      exact period_product C U.σ U.period)
  obtain ⟨x, hx⟩ := exists_isClosed_singleton_of_isProperCurve C.hom
  obtain ⟨x0, -⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k C.hom x hx
  exact ⟨{ n := n
           one_lt := hn
           T := U.base
           pic_trivial := U.pic
           E := kernel (familyMap (C := C) F D n ζ)
           stable := h
           σ := U.σ
           e := e
           W := ⊤
           preimage_eq := rfl
           c := onProduct C U.base D.u
           iterate_eq := fun V _ hV ↦ he V hV
           φ := (genericFieldMap t (genImage_eq t hgen)).hom
           φ_germ := generic_action t hgen
           mem := trivial
           noNorm := noNorm_product (C := C) U.σ x0 hgen D.u U.noNorm }⟩

-- Every expanding presentation gives a cyclic stable family after multiplying the rank and
-- prescribed degree by any integer `n > 1`.
private theorem cyclic_of_presentation [Algebra k C.left.functionField]
    {hf : algebraMap k C.left.functionField = kK C.hom} {T : PointCharts C.left}
    (P : T.Presentation C.hom hf r d) (hn : 1 < n) (hr : 0 < r) :
    Nonempty (CyclicStableFamily C (n * r) (Nat.mul_pos (zero_lt_one.trans hn) hr) (n * d)) := by
  have hn' := zero_lt_one.trans hn
  have : NeZero n := ⟨hn'.ne'⟩
  have : NeZero (n : k) := ⟨Nat.cast_ne_zero.mpr hn'.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  obtain ⟨p, hp, hstrong⟩ := P.open_expansion hr hn hζ
  let j := P.q - (P.m : ℤ)
  obtain ⟨W, hw, he⟩ := exists_open_both (C := C) (P.five P.q) (P.five j)
    (P.generates P.q) (P.generates j) (P.transition.twist_bundle ((P.q : ℤ) + P.q))
    (P.transition.twist_bundle (j + P.q)) n ζ
  obtain ⟨U⟩ := exists_parameterOpen hn hζ.pow_eq_one (hζ.ne_zero hn'.ne') p hp W hw
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : IsIntegral (prod C U.base).left := isIntegral_prod C U.base
  have : IsLocallyNoetherian (prod C U.base).left := noetherian_product C U.base
  let D := (planeParams k).comp U.g
  have h₁ : Epi (familyMap (C := C) (P.five P.q) D n ζ) :=
    epi_family_of_open (C := C) _ (planeParams k) n ζ U.g
      (fun x ↦ (he (over_mem C U.g U.mem x)).1)
  have h₂ : Epi (familyMap (C := C) (P.five j) D n ζ) :=
    epi_family_of_open (C := C) _ (planeParams k) n ζ U.g
      (fun x ↦ (he (over_mem C U.g U.mem x)).2)
  exact cyclic_of_pencil (C := C) hn hr U hζ.pow_eq_one (P.five j)
    (stable_family (C := C) P hr hn' D ζ (fun x ↦ hstrong _ _ (U.good x)))

-- On a smooth proper integral curve of genus at least three over an algebraically closed field of
-- characteristic zero, there is a cyclic stable family of rank `r` and degree `d` whenever `r > 0`
-- and `gcd(r, d) > 1`.
theorem nonempty_cyclic_of_gcd (C : Over (Spec (.of k))) [IsProperCurve C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] (hg : 3 ≤ genus C.hom)
    (r : ℕ) (hr : 0 < r) (d : ℤ) (h : 1 < Nat.gcd r d.natAbs) :
    Nonempty (CyclicStableFamily C r hr d) := by
  let n := Nat.gcd r d.natAbs
  have hn : 1 < n := h
  have hend : n = Nat.gcd r d.natAbs := rfl
  obtain ⟨l, hl⟩ : n ∣ r := Nat.gcd_dvd_left _ _
  obtain ⟨e, he⟩ : (n : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hl' : 0 < l := Nat.pos_of_ne_zero fun hz ↦ by rw [hz, mul_zero] at hl; omega
  have hc : l.gcd e.natAbs = 1 := by
    have h₁ := hend
    rw [hl, he, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at h₁
    exact Nat.eq_of_mul_eq_mul_left (zero_lt_one.trans hn) (h₁.symm.trans (Nat.mul_one n).symm)
  let := (kK C.hom).toAlgebra
  obtain ⟨T⟩ := exists_pointCharts C.hom
  obtain ⟨P⟩ := T.nonempty_presentation C.hom rfl hg l hl' e hc
  have hc' := cyclic_of_presentation (C := C) P hn hl'
  exact (show ∀ (r' : ℕ) (hr' : 0 < r') (d' : ℤ), n * l = r' → (n : ℤ) * e = d' →
    Nonempty (CyclicStableFamily C r' hr' d') from by
      rintro _ _ _ rfl rfl
      exact hc') r hr d hl.symm he.symm

end MathlibExt.AlgebraicGeometry.UniversalBundleObstruction.Internal
