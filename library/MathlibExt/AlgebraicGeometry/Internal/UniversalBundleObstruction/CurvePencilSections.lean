/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurvePointSections

@[expose] public noncomputable section

/-!
# Pencils in two affine charts of a smooth proper curve
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.LinearAlgebra.SectionPencil.Internal

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsProperCurve f] [SmoothOfRelativeDimension 1 f] (T : PointCharts X)
  [Algebra k X.functionField] (hf : algebraMap k X.functionField = kK f)

private theorem divide_regular {W : X.Opens} {u v : X.functionField}
    (h : IsRegularOn W (u * v)) (hu : IsRegularOn W u⁻¹) (h0 : u ≠ 0) : IsRegularOn W v := by
  have := hu.mul h
  rwa [inv_mul_cancel_left₀ h0] at this

omit [IsAlgClosed k] [IsProperCurve f] [SmoothOfRelativeDimension 1 f] in
private theorem base_of_not_mem {m : ℕ} {b : X.functionField}
    (hb : b ∈ T.space f hf (m + 1)) (hne : b ∉ T.space f hf m) :
    BasePointFree (T.rings f hf) (T.τ ^ (m + 1)) b := by
  have hA : IsRegularOn T.U (T.τ ^ (m + 1) * b) := hb.2
  have hu : Nonempty T.U := ⟨⟨_, T.left⟩⟩
  let a := hA.rep hu
  have heq : ratFun T.left a = T.τ ^ (m + 1) * b := hA.germ_rep hu
  have hx : T.x ∈ X.basicOpen a := by
    rw [X.mem_basicOpen a T.x T.left]
    by_contra h0
    have h1 := isRegularOn_of_mem_maximalIdeal T.left T.unit T.span T.ne hu a (fun _ ↦ h0)
    change IsRegularOn (T.U ⊓ T.U) (T.τ⁻¹ * ratFun T.left a) at h1
    rw [inf_idem, heq, pow_succ', mul_assoc, inv_mul_cancel_left₀ T.ne] at h1
    exact hne ⟨hb.1, h1⟩
  have ha : ratFun T.left a ≠ 0 := by
    intro h0
    have hz : a = 0 := X.germToFunctionField_injective T.U (h0.trans (map_zero _).symm)
    rw [hz, X.basicOpen_zero] at hx
    exact hx
  refine ⟨isRegularOn_pow_of T.reg _, hb, ?_⟩
  intro z hz hbz
  have h1 : IsRegularOn T.U (T.τ ^ (m + 1) * z) := hz
  have h2 : IsRegularOn T.U (ratFun T.left a * z) := by rw [heq, mul_assoc]; exact hbz
  apply IsRegularOn.of_locally
  intro y hy
  by_cases he : y = T.x
  · exact ⟨X.basicOpen a, X.basicOpen_le a, he.symm ▸ hx,
      divide_regular (h2.mono (X.basicOpen_le a))
      (isRegularOn_ratFun_inv T.left a) ha⟩
  · refine ⟨X.basicOpen T.t, X.basicOpen_le T.t, T.unit y hy he,
      divide_regular (h1.mono (X.basicOpen_le T.t)) ?_ (pow_ne_zero _ T.ne)⟩
    rw [← inv_pow]
    exact isRegularOn_pow_of (isRegularOn_ratFun_inv T.left T.t) _

-- In the nonspecial range there is a function with exactly the required pole.
private theorem exists_base (m : ℕ) (hm : Module.finrank k (cohomology f (T.line m) 1) = 0)
    (hm' : Module.finrank k (cohomology f (T.line (m + 1)) 1) = 0) :
    ∃ b, BasePointFree (T.rings f hf) (T.τ ^ (m + 1)) b := by
  have h1 := T.dim_space f hf m hm
  have h2 := T.dim_space f hf _ hm'
  have := T.space_finite f hf m
  have hlt : ¬ T.space f hf (m + 1) ≤ T.space f hf m := by
    intro h
    have := Submodule.finrank_mono h
    omega
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hlt
  exact ⟨b, T.base_of_not_mem f hf hb hb'⟩

private theorem good_of_base {m h : ℕ} {b : X.functionField}
    (hb : BasePointFree (T.rings f hf) (T.τ ^ m) b)
    (hm : Module.finrank k (cohomology f (T.line m) 1) = 0)
    (hd : (h : ℤ) = (m : ℤ) + 1 - genus f) :
    GoodLine (T.rings f hf) (T.τ ^ m) h := by
  refine ⟨pow_ne_zero _ T.ne, hb.integral, ?_, ?_, (T.scalar_vanishing_iff f hf m).mp hm,
    finite_sectionEquiv f hf (T.line_transition m).bundle, ?_⟩
  · rw [← inv_pow]
    exact isRegularOn_pow_of T.reg_inv m
  · intro z hz
    apply hb.base
    · simpa only [mul_one] using hz 1 (T.rings f hf).B.one_mem
        (by rw [mul_one]; exact hb.integral)
    · rw [← mul_assoc]
      exact hz b hb.sec.1 hb.sec.2
  · have hh := T.dim_space f hf m hm
    rw [← (T.spaceEquiv f hf m).finrank_eq] at hh
    exact_mod_cast hh.trans hd.symm

-- In genus at least three there are two independent obstruction classes in some one-point pencil.
theorem exists_scalarPencil (hg : 3 ≤ genus f) :
    ∃ (q : ℕ) (b c d e : X.functionField), ScalarPencil (T.rings f hf) (T.τ ^ q) b c d e := by
  obtain ⟨N, hN⟩ := T.line_vanishing f
  let m := N + 1
  obtain ⟨c, hc⟩ := T.exists_base f hf N (hN N le_rfl) (hN _ (by omega))
  obtain ⟨b, hb⟩ := T.exists_base f hf (m + N) (hN _ (by omega)) (hN _ (by omega))
  have hpow : T.τ ^ m * T.τ ^ m = T.τ ^ (m + m) := (pow_add _ _ _).symm
  rw [show m + N + 1 = m + m by omega, ← hpow] at hb
  have hfin := T.space_finite f hf m
  have hfin' : FiniteDimensional k ((T.rings f hf).scalars (T.τ ^ m * T.τ ^ m)) := by
    rw [hpow]; exact T.space_finite f hf _
  have h1 := T.dim_space f hf m (hN _ (by omega))
  have h2 := T.dim_space f hf (m + m) (hN _ (by omega))
  refine ⟨m + m, b, c, ?_⟩
  rw [← hpow]
  apply scalarPencil_of_dim hb hc
  rw [hpow]
  change 2 * Module.finrank k (T.space f hf m) + 2 ≤ Module.finrank k (T.space f hf (m + m))
  omega

private theorem corner (hg : 3 ≤ genus f) (m : ℕ) :
    let C := T.rings f hf
    ∀ p ∈ ({T.τ ^ (m + 1), T.τ ^ (m + 2)} : Set X.functionField),
      ∀ q ∈ ({T.τ ^ (m + 1), T.τ ^ (m + 2)} : Set X.functionField),
        ∃ g ∈ C.C, ∀ y ∈ C.B, ∀ z ∈ C.A, p * y + g ≠ q * z := by
  have h1 : Module.finrank k (cohomology f (T.line 1) 1) ≠ 0 := by
    have := T.chi_line f 1
    omega
  rw [Ne, T.scalar_vanishing_iff f hf 1] at h1
  push Not at h1
  obtain ⟨u, hu, hu'⟩ := h1
  let C := T.rings f hf
  have ht : T.τ ∈ C.A := T.reg
  have hban (y) (hy : y ∈ C.B) : u + T.τ * y ∉ C.A := by
    simpa only [pow_one] using hu' y hy
  intro _ p hp q hq
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ ({m, m + 1} : Set ℕ), p = T.τ ^ (i + 1) := by
    rcases hp with h | h
    · exact ⟨m, by simp, h⟩
    · exact ⟨m + 1, by simp, h⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j ≥ i, q = T.τ ^ j := by
    have : i = m ∨ i = m + 1 := hi
    rcases hq with h | h
    · exact ⟨m + 1, by omega, h⟩
    · exact ⟨m + 2, by omega, h⟩
  refine ⟨T.τ ^ i * u, C.C.mul_mem (C.C.pow_mem (C.left ht) i) hu, fun y hy z hz he ↦ ?_⟩
  apply hban y hy
  have he' : u + T.τ * y = T.τ ^ (j - i) * z := by
    apply mul_left_cancel₀ (pow_ne_zero i T.ne)
    rw [mul_add, ← mul_assoc, ← pow_succ, add_comm, he, ← mul_assoc, ← pow_add,
      Nat.add_sub_of_le hj]
  rw [he']
  exact C.A.mul_mem (C.A.pow_mem ht _) hz

-- On a smooth proper integral curve of genus `g ≥ 3` over an algebraically closed field, let
-- `0 ≤ s ≤ r` with `gcd(r, s) = 1`. There are arbitrarily large `m ≥ g` for which some flagged
-- `r × r` chart matrix, with flag scalars in `{τ ^ m, τ ^ (m + 1)}`, has an expanding space of
-- sections of dimension `(m + 1 - g) r + s`.
theorem exists_expanding (hg : 3 ≤ genus f) {r s : ℕ} (hs : s ≤ r) (hc : r.gcd s = 1)
    (L : ℕ) : ∃ m ≥ L, ∃ A : Matrix (Fin r) (Fin r) X.functionField,
      Flagged (T.rings f hf) {T.τ ^ m,
        T.τ ^ (m + 1)} A ((m + 1 - genus f) * r + s) ∧ genus f ≤ m := by
  obtain ⟨N, hN⟩ := T.line_vanishing f
  let m := N + L + genus f
  obtain ⟨b, hb⟩ := T.exists_base f hf m (hN _ (by omega)) (hN _ (by omega))
  obtain ⟨c, hc'⟩ := T.exists_base f hf (m + 1) (hN _ (by omega)) (hN _ (by omega))
  let h := m + 1 + 1 - genus f
  have h1 := T.good_of_base f hf (h := h) hb (hN _ (by omega)) (by omega)
  have h2 := T.good_of_base f hf (h := h + 1) hc' (hN _ (by omega)) (by omega)
  obtain ⟨A, hA⟩ := exists_flagged h1 h2 (T.corner f hf hg m) hs hc
  exact ⟨m + 1, by omega, A, hA, by omega⟩

omit [IsAlgClosed k] [IsProperCurve f] [SmoothOfRelativeDimension 1 f] in
-- The matrix of generated charts and its inverse are regular on the overlap.
theorem transition_of_generated {r : ℕ} {M : Matrix (Fin r) (Fin r) X.functionField}
    (h : Generated (T.rings f hf) M) : T.Transition M := ⟨h.entries, h.inverse⟩

omit [SmoothOfRelativeDimension 1 f] in
-- A generated chart has degree given by its space of sections and the genus.
theorem degree_of_generated {r : ℕ} {M : Matrix (Fin r) (Fin r) X.functionField}
    (h : Generated (T.rings f hf) M) (hM : IsVectorBundle (gluedSheaf T.U T.V M) r) :
    bundleDegree f _ r hM = (Module.finrank k ((T.rings f hf).sections M) : ℤ) -
      r * (1 - (genus f : ℤ)) := by
  obtain ⟨N, _, hmn, hN⟩ := h.inverse
  have hz := (chart_vanishing_iff f hf T.affineU T.affineV T.sup T.overlap hM N hmn
    h.entries hN).mpr h.acyclic
  rw [bundleDegree, hz, Nat.cast_zero, sub_zero, finrank_cohomology_zero_structureModule,
    Nat.cast_one, rings, finrank_sectionEquiv]
  rfl

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal.PointCharts
