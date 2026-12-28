/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Combinatorics.CanonicalLineInterlacing
public import MathlibExt.Combinatorics.CanonicalLineModelRootAsymptotic
public import MathlibExt.Combinatorics.CanonicalLineRealInterlacing
public import MathlibExt.Combinatorics.Enumerative.OrdinaryEhrhartCount
public import Mathlib
public import MathlibExt.Combinatorics.CanonicalLineEhrhartPBasisCanonicalLineProperties
public import MathlibExt.Combinatorics.CanonicalLineEhrhartSortedClParametersAreSnn
public import MathlibExt.Combinatorics.CanonicalLineEhrhartClParameterBoundedByPBasisRoot
public import MathlibExt.Combinatorics.CanonicalLineEhrhartClspanSubsetClspanPBasisZero
public import MathlibExt.Combinatorics.CanonicalLineEhrhartEhrhartRootClassicalBounds
public import MathlibExt.Combinatorics.WeightedProjectiveSimplexReflexive
import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPWeightedSimplexHStarFormula
import MathlibExt.Geometry.LatticePointEnumerator

/-!
# Ehrhart CL-spans of reflexive polytopes in dimension at most nine

For a natural number `d ≤ 9` and a reflexive lattice polytope `P` in `ℝ ^ d`, the CL-span of the
Ehrhart polynomial of `P` is contained in the CL-span of the Ehrhart polynomial of the standard
reflexive simplex, whose vertices are the standard basis vectors and the vector with all
coordinates `-1`.

## Main definitions

* `MetaMathlibExt.standardReflexiveSimplexVertices`: the vertices of the standard reflexive
  simplex.

## Main results

* `MetaMathlibExt.clspan_ehrhart_subset_standardReflexiveSimplex`: for `d ≤ 9`, if the convex hull
  of a finite set of integer points is reflexive, `E` counts the lattice points of its dilates and
  `E'` those of the dilates of the standard reflexive simplex, then `clspan E ⊆ clspan E'`.

## Proof

Move the interior lattice point of `P` to the origin. The interior-point characterization of
reflexivity makes the gauge of `P` integral on lattice points. Let `A` be the set of lattice points
of gauge one. A generic choice of weights on `A` and the simplex method give a complete simplicial
fan whose rays are the points of `A` and on whose cones the gauge is linear.

Fix a generic vector. The half-open decomposition of the fan that it defines gives the h-numbers
`g` of the fan, and the half-open parallelepipeds of the cones give the h-star coefficients `h` of
`P`. Replacing the generic vector by its negative shows that both sequences are symmetric. Moreover
`1 ≤ g j ≤ h j` for `j ≤ d`, `g 0 = h 0 = 1`, and `g 1 = h 1` when `d ≥ 1`. The h-numbers of the
link of every face are positive as well; for faces with `d - 4` rays, a double count gives
`∑ r, g r * (d - r).choose 4 ≤ ∑ r, g r * (r.choose 2 * (d - r).choose 2)` when `d ≥ 4`.

All h-star coefficients of the standard reflexive simplex equal one. On the canonical line at
height `T`, both Ehrhart polynomials are, up to a common factor, real polynomials in `T ^ 2`, and
their difference is `∑ j, (h j - 1) * q j` over `1 ≤ j ≤ d / 2`, with `q j` the value of the
symmetric basis polynomial with index `j`. For `d ≤ 1` the sum is empty. For `2 ≤ d ≤ 9`, the
explicit polynomials `q j` show that this difference is nonnegative to the right of a point where
the polynomial of the simplex is not positive; for `d ≥ 6` this uses the displayed inequality.
Since the polynomial of the simplex is positive for large arguments, the height of every root of
the first polynomial on the canonical line is at most, in absolute value, the height of such a root
of the second one, and the roots of the second one on that line are symmetric about the real axis.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 4 (not read; unverified).
-/

namespace MetaMathlibExt

open scoped BigOperators
open Filter Polynomial Set

@[expose] public noncomputable section

/-- **Vertices of the standard reflexive simplex.** For a natural number $d$, this is the finite
set of integer points $\{e_1, \dots, e_d, (-1, \dots, -1)\} \subseteq \mathbb{Z}^d$, where
$e_1, \dots, e_d$ are the standard basis vectors of $\mathbb{Z}^d$, so that
$(-1, \dots, -1) = -(e_1 + \dots + e_d)$. These points are the vertices of the standard
reflexive simplex $\Delta^d_{\mathrm{sr}}$.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Section 2.2 (definition of `Δᵈ_sr`).
-/
public def standardReflexiveSimplexVertices (d : ℕ) : Finset (Fin d → ℤ) :=
  insert (fun _ => -1) (Finset.univ.image fun i : Fin d => Pi.single i 1)

/-- The numerical relations between the h-star coefficients `h` of a reflexive polytope of
dimension `d` and the h-numbers `g` of a triangulation of its boundary by all its boundary lattice
points. -/
private structure Bounds (d : ℕ) (h g : ℕ → ℕ) : Prop where
  symm : ∀ j ≤ d, h (d - j) = h j
  zero : h 0 = 1
  one : 1 ≤ d → g 1 = h 1
  le : ∀ j, g j ≤ h j
  gsymm : ∀ j ≤ d, g (d - j) = g j
  gzero : g 0 = 1
  pos : ∀ j ≤ d, 1 ≤ g j
  key : 4 ≤ d → ∑ r ∈ Finset.range (d + 1), g r * (d - r).choose 4 ≤
    ∑ r ∈ Finset.range (d + 1), g r * (r.choose 2 * (d - r).choose 2)

section Fan

variable {d : ℕ}

/-- A finite set of vectors that is a basis of `ℝ ^ d`. -/
private def IsB (F : Finset (Fin d → ℝ)) : Prop :=
  LinearIndependent ℝ (fun v : F => (v : Fin d → ℝ)) ∧ F.card = d

open Classical in
/-- Coordinates in the basis `F`, extended by zero outside `F`. -/
private def co (F : Finset (Fin d → ℝ)) : (Fin d → ℝ) →ₗ[ℝ] ((Fin d → ℝ) → ℝ) :=
  if h : IsB F then
    LinearMap.pi fun v => if hv : v ∈ F then
      (Module.Basis.mk h.1 (by
        rw [h.1.span_eq_top_of_card_eq_finrank' (by simp [h.2])])).coord ⟨v, hv⟩ else 0
  else 0

private lemma co_sum {F : Finset (Fin d → ℝ)} (h : IsB F) (x : Fin d → ℝ) :
    ∑ v ∈ F, co F x v • v = x := by
  classical
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range fun v : F => (v : Fin d → ℝ)) := by
    rw [h.1.span_eq_top_of_card_eq_finrank' (by simp [h.2])]
  rw [← Finset.sum_coe_sort]
  conv_rhs => rw [← (Module.Basis.mk h.1 hs).sum_repr x]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [co, h]

private lemma co_notMem {F : Finset (Fin d → ℝ)} {v : Fin d → ℝ} (hv : v ∉ F)
    (x : Fin d → ℝ) : co F x v = 0 := by
  classical
  by_cases h : IsB F <;> simp [co, h, hv]

private lemma co_uniq {F : Finset (Fin d → ℝ)} (h : IsB F) (a : (Fin d → ℝ) → ℝ)
    {w : Fin d → ℝ} (hw : w ∈ F) : co F (∑ v ∈ F, a v • v) w = a w := by
  classical
  have key : ∑ v ∈ F, (co F (∑ v ∈ F, a v • v) v - a v) • v = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, co_sum h, sub_self]
  rw [← Finset.sum_coe_sort] at key
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h.1 _ key ⟨w, hw⟩)

private lemma co_self {F : Finset (Fin d → ℝ)} (h : IsB F) {v w : Fin d → ℝ} (hv : v ∈ F)
    (hw : w ∈ F) : co F v w = if v = w then 1 else 0 := by
  classical
  have := co_uniq h (fun u => if v = u then 1 else 0) hw
  simpa [ite_smul, hv] using this

/-- The linear functional with prescribed values `ω` on the basis `F`. -/
private def ell (F : Finset (Fin d → ℝ)) (ω : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ v ∈ F, co F x v * ω v

private lemma ell_sum (F : Finset (Fin d → ℝ)) (ω : (Fin d → ℝ) → ℝ)
    (S : Finset (Fin d → ℝ)) (a : (Fin d → ℝ) → ℝ) :
    ell F ω (∑ v ∈ S, a v • v) = ∑ v ∈ S, a v * ell F ω v := by
  simp only [ell, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring

private lemma ell_self {F : Finset (Fin d → ℝ)} (h : IsB F) (ω : (Fin d → ℝ) → ℝ)
    {v : Fin d → ℝ} (hv : v ∈ F) : ell F ω v = ω v := by
  classical
  rw [ell, Finset.sum_congr rfl fun w hw => by rw [co_self h hv hw]]
  simp [hv]

/-- A vector off every wall spanned by `d - 1` elements of a basis contained in `A`. -/
private def Gen (A : Finset (Fin d → ℝ)) (q : Fin d → ℝ) : Prop :=
  ∀ F ⊆ A, IsB F → ∀ v ∈ F, co F q v ≠ 0

/-- `x + ε q` has positive coordinates in the basis `F` for all small `ε > 0`. -/
private def Pos (F : Finset (Fin d → ℝ)) (x q : Fin d → ℝ) : Prop :=
  ∀ v ∈ F, 0 < co F x v ∨ (co F x v = 0 ∧ 0 < co F q v)

private lemma eventually_sign (a b : ℝ) : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
    (0 < a + ε * b ↔ 0 < a ∨ (a = 0 ∧ 0 < b)) ∧ (b ≠ 0 → a + ε * b ≠ 0) := by
  have hc : Tendsto (fun ε : ℝ => a + ε * b) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
    have : ContinuousAt (fun ε : ℝ => a + ε * b) 0 := by fun_prop
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · filter_upwards [hc.eventually_lt_const ha] with ε hε
    exact ⟨⟨fun h => absurd h hε.not_gt, by rintro (h | ⟨h, _⟩) <;> linarith⟩, fun _ => hε.ne⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    exact ⟨by simp [hε'], fun hb => by simpa using ⟨hε'.ne', hb⟩⟩
  · filter_upwards [hc.eventually_const_lt ha] with ε hε
    exact ⟨by simp [ha, hε], fun _ => hε.ne'⟩

private lemma exists_perturb (A : Finset (Fin d → ℝ)) {q : Fin d → ℝ} (hq : Gen A q)
    (x : Fin d → ℝ) : ∃ y, Gen A y ∧ ∀ F ⊆ A, ((∀ v ∈ F, 0 < co F y v) ↔ Pos F x q) := by
  have h : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ F ∈ A.powerset, ∀ v ∈ F,
      (0 < co F x v + ε * co F q v ↔ 0 < co F x v ∨ (co F x v = 0 ∧ 0 < co F q v)) ∧
        (co F q v ≠ 0 → co F x v + ε * co F q v ≠ 0) := by
    simp only [Filter.eventually_all_finset]
    exact fun F _ v _ => eventually_sign _ _
  obtain ⟨ε, hε⟩ := h.exists
  refine ⟨x + ε • q, fun F hF hB v hv => ?_, fun F hF => ?_⟩
  · simpa using (hε F (Finset.mem_powerset.mpr hF) v hv).2 (hq F hF hB v hv)
  · refine forall₂_congr fun v hv => ?_
    simpa using (hε F (Finset.mem_powerset.mpr hF) v hv).1

private lemma exists_mem_open_ne_zero {W ι : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W] (s : Finset ι)
    (f : ι → W →L[ℝ] ℝ) (hf : ∀ i ∈ s, f i ≠ 0) (U : Set W) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ q ∈ U, ∀ i ∈ s, f i q ≠ 0 := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
  | insert i s _ ih =>
    have hopen : IsOpen (U ∩ {x | f i x ≠ 0}) :=
      hU.inter (isOpen_ne_fun (f i).continuous continuous_const)
    have hnonempty : (U ∩ {x | f i x ≠ 0}).Nonempty := by
      obtain ⟨u, hu⟩ := hne
      obtain ⟨w, hw⟩ : ∃ w, f i w ≠ 0 := by
        by_contra! h
        exact hf i (Finset.mem_insert_self i s) (ContinuousLinearMap.ext h)
      have hc : Tendsto (fun ε : ℝ => u + ε • w) (nhdsWithin 0 (Set.Ioi 0)) (nhds u) := by
        have : ContinuousAt (fun ε : ℝ => u + ε • w) 0 := by fun_prop
        simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
      obtain ⟨ε, h1, h2⟩ := ((hc.eventually (hU.mem_nhds hu)).and
        (eventually_sign (f i u) (f i w))).exists
      exact ⟨u + ε • w, h1, by simpa using h2.2 hw⟩
    obtain ⟨q, hq, hq'⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) _ hopen hnonempty
    refine ⟨q, hq.1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    exacts [hq.2, hq' j hj]

private lemma isB_of_span {F : Finset (Fin d → ℝ)} (hc : F.card = d)
    (hs : ∀ x : Fin d → ℝ, ∃ a : (Fin d → ℝ) → ℝ, ∑ v ∈ F, a v • v = x) : IsB F := by
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) (by simp [hc]), hc⟩
  obtain ⟨a, rfl⟩ := hs x
  exact Submodule.sum_mem _ fun v hv =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)

/-- A conic Carathéodory lemma: every vector lies in the cone of a basis contained in `A`. -/
private lemma exists_feasible (A : Finset (Fin d → ℝ))
    (hA : ∀ x : Fin d → ℝ, ∃ a : (Fin d → ℝ) → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v • v = x)
    (x : Fin d → ℝ) : ∃ F ⊆ A, IsB F ∧ ∀ v ∈ F, 0 ≤ co F x v := by
  classical
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image (A.powerset.filter fun S =>
    ∃ a : (Fin d → ℝ) → ℝ, (∀ v ∈ S, 0 ≤ a v) ∧ ∑ v ∈ S, a v • v = x) Finset.card
    ⟨A, by simpa using hA x⟩
  obtain ⟨hSA, a, ha, hax⟩ := Finset.mem_filter.mp hS
  rw [Finset.mem_powerset] at hSA
  have hli : LinearIndepOn ℝ id (S : Set (Fin d → ℝ)) := by
    rw [linearIndepOn_finset_iff]
    by_contra! hcon
    obtain ⟨g, hg, i, hi, hgi⟩ := hcon
    obtain ⟨g, hg, i, hi, hgi⟩ : ∃ g : (Fin d → ℝ) → ℝ, ∑ v ∈ S, g v • v = 0 ∧
        ∃ i ∈ S, 0 < g i := by
      rcases lt_or_gt_of_ne hgi with h | h
      · exact ⟨fun v => -g v, by simpa using hg, i, hi, by simpa using h⟩
      · exact ⟨g, by simpa using hg, i, hi, h⟩
    obtain ⟨v₀, hv₀, hratio⟩ := Finset.exists_min_image (S.filter fun v => 0 < g v)
      (fun v => a v / g v) ⟨i, by simp [hi, hgi]⟩
    obtain ⟨hv₀S, hgv₀⟩ := Finset.mem_filter.mp hv₀
    have ht : 0 ≤ a v₀ / g v₀ := div_nonneg (ha v₀ hv₀S) hgv₀.le
    have hlt := Finset.card_erase_lt_of_mem hv₀S
    refine absurd (hmin (S.erase v₀) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset _ _).trans hSA), fun v => a v - a v₀ / g v₀ * g v, ?_, ?_⟩)) hlt.not_ge
    · intro v hv
      have hvS := Finset.mem_of_mem_erase hv
      rcases le_or_gt (g v) 0 with h | h
      · nlinarith [ha v hvS, mul_nonneg ht (neg_nonneg.mpr h)]
      · have := hratio v (by simp [hvS, h])
        rw [le_div_iff₀ h] at this
        linarith
    · rw [Finset.sum_erase _ (by simp [hgv₀.ne'])]
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hg, hax]
      simp
  obtain ⟨b, hbA, hSb, hspan, hb⟩ := exists_linearIndepOn_extension hli
    (Finset.coe_subset.mpr hSA)
  have hbF : ((A.filter (· ∈ b) : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = b := by
    ext v
    simpa using fun h => hbA h
  set F := A.filter (· ∈ b) with hF
  have hSF : S ⊆ F := Finset.coe_subset.mp (by rwa [hbF])
  have hFli : LinearIndependent ℝ (fun v : F => (v : Fin d → ℝ)) := by
    have : LinearIndepOn ℝ id (F : Set (Fin d → ℝ)) := by rwa [hbF]
    exact this
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range fun v : F => (v : Fin d → ℝ)) := by
    intro y _
    obtain ⟨c, _, rfl⟩ := hA y
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ?_
    have h1 : id v ∈ Submodule.span ℝ (id '' b) := hspan ⟨v, hv, rfl⟩
    have h2 : (Set.range fun v : F => (v : Fin d → ℝ)) = id '' b := by
      rw [Set.image_id, ← hbF]
      ext w
      simp
    rwa [h2]
  have hB : IsB F := ⟨hFli, by
    simpa using (Module.finrank_eq_card_basis (Module.Basis.mk hFli htop)).symm⟩
  refine ⟨F, Finset.filter_subset _ _, hB, fun v hv => ?_⟩
  have hx : ∑ v ∈ F, (if v ∈ S then a v else 0) • v = x := by
    simp only [ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSF, hax]
  rw [← hx, co_uniq hB _ hv]
  split_ifs with h
  exacts [ha v h, le_rfl]

/-- The simplex method: a generic vector lies in the cone of a basis that is optimal for `ω`. -/
private lemma exists_optimal (A : Finset (Fin d → ℝ))
    (hA : ∀ x : Fin d → ℝ, ∃ a : (Fin d → ℝ) → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v • v = x)
    {ω : (Fin d → ℝ) → ℝ} (hω : ∀ a ∈ A, 0 < ω a)
    (hgen : ∀ F ⊆ A, IsB F → ∀ a ∈ A, a ∉ F → ell F ω a ≠ ω a)
    {x : Fin d → ℝ} (hx : Gen A x) :
    ∃ F ⊆ A, IsB F ∧ (∀ a ∈ A, a ∉ F → ell F ω a < ω a) ∧ ∀ v ∈ F, 0 < co F x v := by
  classical
  obtain ⟨F₀, hF₀A, hF₀, hF₀x⟩ := exists_feasible A hA x
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image (A.powerset.filter fun F =>
    IsB F ∧ ∀ v ∈ F, 0 ≤ co F x v) (fun F => ell F ω x)
    ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF₀A, hF₀, hF₀x⟩⟩
  obtain ⟨hFA, hB, hpos⟩ := Finset.mem_filter.mp hF
  rw [Finset.mem_powerset] at hFA
  have hpos' : ∀ v ∈ F, 0 < co F x v := fun v hv =>
    lt_of_le_of_ne (hpos v hv) (hx F hFA hB v hv).symm
  refine ⟨F, hFA, hB, fun a ha haF => ?_, hpos'⟩
  by_contra hcon
  have hlt : ω a < ell F ω a := lt_of_le_of_ne (not_lt.mp hcon) (hgen F hFA hB a ha haF).symm
  obtain ⟨i, hi, hμi⟩ : ∃ i ∈ F, 0 < co F a i := by
    by_contra! h
    have : ell F ω a ≤ 0 := Finset.sum_nonpos fun v hv =>
      mul_nonpos_of_nonpos_of_nonneg (h v hv) (hω v (hFA hv)).le
    linarith [hω a ha]
  obtain ⟨v₀, hv₀, hratio⟩ := Finset.exists_min_image (F.filter fun v => 0 < co F a v)
    (fun v => co F x v / co F a v) ⟨i, by simp [hi, hμi]⟩
  obtain ⟨hv₀F, hμ⟩ := Finset.mem_filter.mp hv₀
  set t := co F x v₀ / co F a v₀ with ht_def
  have ht : 0 < t := div_pos (hpos' v₀ hv₀F) hμ
  have ht' : t * co F a v₀ = co F x v₀ := div_mul_cancel₀ _ hμ.ne'
  have haE : a ∉ F.erase v₀ := fun h => haF (Finset.mem_of_mem_erase h)
  have hcard : (insert a (F.erase v₀)).card = d := by
    rw [Finset.card_insert_of_notMem haE, Finset.card_erase_of_mem hv₀F, hB.2]
    have : 0 < d := hB.2 ▸ Finset.card_pos.mpr ⟨v₀, hv₀F⟩
    omega
  -- Rewrite a combination over `F` as a combination over the exchanged basis.
  have hsum : ∀ (c : (Fin d → ℝ) → ℝ) (s : ℝ), s * co F a v₀ = c v₀ →
      ∑ v ∈ insert a (F.erase v₀), (if v = a then s else c v - s * co F a v) • v =
        ∑ v ∈ F, c v • v := by
    intro c s hs
    have h1 : ∑ v ∈ F.erase v₀, (if v = a then s else c v - s * co F a v) • v =
        ∑ v ∈ F.erase v₀, (c v - s * co F a v) • v :=
      Finset.sum_congr rfl fun v hv => by rw [ite_eq_right (by rintro rfl; exact haE hv)]
    rw [Finset.sum_insert haE, ite_eq_left rfl, h1, Finset.sum_erase _ (by simp [hs])]
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, co_sum hB]
    abel
  have hB' : IsB (insert a (F.erase v₀)) := isB_of_span hcard fun y =>
    ⟨_, (hsum (co F y) (co F y v₀ / co F a v₀) (div_mul_cancel₀ _ hμ.ne')).trans (co_sum hB y)⟩
  have hx' := (hsum (co F x) t ht').trans (co_sum hB x)
  have hco : ∀ v ∈ insert a (F.erase v₀), co (insert a (F.erase v₀)) x v =
      if v = a then t else co F x v - t * co F a v := by
    intro v hv
    conv_lhs => rw [← hx']
    exact co_uniq hB' _ hv
  have hmem : insert a (F.erase v₀) ∈ A.powerset.filter fun F =>
      IsB F ∧ ∀ v ∈ F, 0 ≤ co F x v := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha
      ((Finset.erase_subset _ _).trans hFA)), hB', fun v hv => ?_⟩
    rw [hco v hv]
    split_ifs with h
    · exact ht.le
    · have hvF := Finset.mem_of_mem_erase (Finset.mem_of_mem_insert_of_ne hv h)
      rcases le_or_gt (co F a v) 0 with h' | h'
      · nlinarith [hpos v hvF, mul_nonneg ht.le (neg_nonneg.mpr h')]
      · have := hratio v (by simp [hvF, h'])
        rw [le_div_iff₀ h'] at this
        linarith
  have hcost : ell (insert a (F.erase v₀)) ω x = ell F ω x + t * (ω a - ell F ω a) := by
    have h1 : ∑ v ∈ F.erase v₀, co (insert a (F.erase v₀)) x v * ω v =
        ∑ v ∈ F.erase v₀, (co F x v - t * co F a v) * ω v :=
      Finset.sum_congr rfl fun v hv => by
        rw [hco v (Finset.mem_insert_of_mem hv), ite_eq_right (by rintro rfl; exact haE hv)]
    rw [ell, Finset.sum_insert haE, hco a (Finset.mem_insert_self _ _), ite_eq_left rfl, h1,
      Finset.sum_erase _ (by simp [ht'])]
    simp only [ell, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    ring
  have := hmin _ hmem
  simp only [hcost] at this
  nlinarith [mul_pos ht (sub_pos.mpr hlt)]

/-- Weights for which every element of `A` is a ray and every optimal basis spans a facet. -/
private lemma exists_weights (A : Finset (Fin d → ℝ))
    (hA : ∀ F ⊆ A, IsB F → ∀ a ∈ A, (∀ v ∈ F, 0 ≤ co F a v) → 1 ≤ ell F (fun _ => 1) a) :
    ∃ ω : (Fin d → ℝ) → ℝ, (∀ a ∈ A, 0 < ω a) ∧
      (∀ F ⊆ A, IsB F → ∀ a ∈ A, a ∉ F → ell F ω a ≠ ω a) ∧
      ∀ F ⊆ A, IsB F → ∀ a ∈ A, a ∉ F →
        (1 < ell F (fun _ => 1) a ∨ ∀ v ∈ F, 0 ≤ co F a v) → ω a < ell F ω a := by
  classical
  let f : Finset (Fin d → ℝ) × (Fin d → ℝ) → ((Fin d → ℝ) → ℝ) →L[ℝ] ℝ := fun p =>
    ∑ v ∈ p.1, co p.1 p.2 v • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) v -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) p.2
  have hf : ∀ p ω, f p ω = ell p.1 ω p.2 - ω p.2 := by
    intro p ω
    simp [f, ell, sum_apply]
  let s := (A.powerset ×ˢ A).filter fun p => IsB p.1 ∧ p.2 ∉ p.1
  have hs : ∀ p, p ∈ s ↔ (p.1 ⊆ A ∧ p.2 ∈ A) ∧ IsB p.1 ∧ p.2 ∉ p.1 := by
    intro p
    simp [s]
  let s' := s.filter fun p => 1 < ell p.1 (fun _ => 1) p.2 ∨ ∀ v ∈ p.1, 0 ≤ co p.1 p.2 v
  let U : Set ((Fin d → ℝ) → ℝ) := (⋂ a ∈ A, {ω | 0 < ω a}) ∩ ⋂ p ∈ s', {ω | 0 < f p ω}
  have hU : IsOpen U :=
    (isOpen_biInter_finset fun a _ => isOpen_lt continuous_const (continuous_apply a)).inter
      (isOpen_biInter_finset fun p _ => isOpen_lt continuous_const (f p).continuous)
  have hne : U.Nonempty := by
    have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ a ∈ A, 0 < 1 + ε * (a ⬝ᵥ a) := by
      rw [Filter.eventually_all_finset]
      exact fun a _ => (eventually_sign 1 (a ⬝ᵥ a)).mono fun ε hε => hε.1.mpr (.inl one_pos)
    have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ p ∈ s',
        0 < f p fun v => 1 + ε * (v ⬝ᵥ v) := by
      rw [Filter.eventually_all_finset]
      rintro ⟨F, a⟩ hp
      obtain ⟨hp, hcond⟩ := Finset.mem_filter.mp hp
      obtain ⟨⟨hFA, ha⟩, hB, haF⟩ := (hs _).mp hp
      simp only at hFA ha hB haF hcond
      refine (eventually_sign (ell F (fun _ => 1) a - 1)
        (ell F (fun v => v ⬝ᵥ v) a - a ⬝ᵥ a)).mono fun ε hε => ?_
      have hrw : f (F, a) (fun v => 1 + ε * (v ⬝ᵥ v)) = (ell F (fun _ => 1) a - 1) +
          ε * (ell F (fun v => v ⬝ᵥ v) a - a ⬝ᵥ a) := by
        simp only [hf, ell, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun v _ => mul_left_comm (co F a v) ε (v ⬝ᵥ v)]
        ring
      rw [hrw, hε.1]
      rcases hcond with h | h
      · exact .inl (by linarith)
      rcases (hA F hFA hB a ha h).lt_or_eq with h' | h'
      · exact .inl (by linarith)
      refine .inr ⟨by linarith, ?_⟩
      -- The squared length is strictly convex.
      have hvar : ell F (fun v => v ⬝ᵥ v) a - a ⬝ᵥ a =
          ∑ v ∈ F, co F a v * ((v - a) ⬝ᵥ (v - a)) := by
        have e1 : ∑ v ∈ F, co F a v * (v ⬝ᵥ a) = a ⬝ᵥ a := by
          conv_rhs => rw [← co_sum hB a, sum_dotProduct]
          simp only [smul_dotProduct, smul_eq_mul, co_sum hB]
        have e2 : ∀ v ∈ F, co F a v * ((v - a) ⬝ᵥ (v - a)) =
            co F a v * (v ⬝ᵥ v) - 2 * (co F a v * (v ⬝ᵥ a)) + co F a v * 1 * (a ⬝ᵥ a) := by
          intro v _
          rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm a v]
          ring
        rw [Finset.sum_congr rfl e2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, e1]
        simp only [ell] at h' ⊢
        rw [← h']
        ring
      have hsq : ∀ w : Fin d → ℝ, 0 ≤ w ⬝ᵥ w := fun w =>
        Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
      rw [hvar]
      refine Finset.sum_pos' (fun v hv => mul_nonneg (h v hv) (hsq _)) ?_
      obtain ⟨v, hv, hv0⟩ : ∃ v ∈ F, 0 < co F a v := by
        by_contra! hcon
        have : ell F (fun _ => 1) a ≤ 0 := by
          simpa [ell] using Finset.sum_nonpos hcon
        linarith
      refine ⟨v, hv, mul_pos hv0 (lt_of_le_of_ne (hsq _) fun h0 => ?_)⟩
      have := dotProduct_self_eq_zero.mp h0.symm
      exact haF (sub_eq_zero.mp this ▸ hv)
    obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
    exact ⟨fun v => 1 + ε * (v ⬝ᵥ v), Set.mem_iInter₂.mpr h1, Set.mem_iInter₂.mpr h2⟩
  obtain ⟨ω, hωU, hω⟩ := exists_mem_open_ne_zero s f (fun p hp h0 => by
    have h := hf p (fun v => if v = p.2 then 1 else 0)
    rw [h0, ell, Finset.sum_eq_zero fun v hv => by
      rw [ite_eq_right (by rintro rfl; exact ((hs p).mp hp).2.2 hv), mul_zero]] at h
    simp at h) U hU hne
  simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hωU
  refine ⟨ω, hωU.1, fun F hFA hB a ha haF h => ?_, fun F hFA hB a ha haF h => ?_⟩
  · exact hω (F, a) ((hs _).mpr ⟨⟨hFA, ha⟩, hB, haF⟩) (by rw [hf]; simp [h])
  · have := hωU.2 (F, a) (Finset.mem_filter.mpr ⟨(hs _).mpr ⟨⟨hFA, ha⟩, hB, haF⟩, h⟩)
    rw [hf] at this
    linarith

/-- A complete simplicial fan whose rays are the elements of `A`, the functional taking the value
one on the rays of a cone being at most one on `A`. -/
private structure IsFan (A : Finset (Fin d → ℝ)) (T : Finset (Finset (Fin d → ℝ))) : Prop where
  sub : ∀ F ∈ T, F ⊆ A
  isB : ∀ F ∈ T, IsB F
  le_one : ∀ F ∈ T, ∀ a ∈ A, ell F (fun _ => 1) a ≤ 1
  exists_pos : ∀ q, Gen A q → ∀ x, ∃ F ∈ T, Pos F x q
  coord_eq : ∀ F ∈ T, ∀ F' ∈ T, ∀ x, (∀ v ∈ F, 0 ≤ co F x v) → (∀ v ∈ F', 0 ≤ co F' x v) →
    ∀ v, co F x v = co F' x v
  cover : ∀ a ∈ A, ∃ F ∈ T, a ∈ F

private lemma Pos.nonneg {F : Finset (Fin d → ℝ)} {x q : Fin d → ℝ} (h : Pos F x q) :
    ∀ v ∈ F, 0 ≤ co F x v := fun v hv => by
  rcases h v hv with h | h
  exacts [h.le, h.1.ge]

private lemma exists_gen (A : Finset (Fin d → ℝ)) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ q ∈ U, Gen A q := by
  classical
  let s := (A.powerset.filter IsB).sigma fun F => F
  let f : (Σ _ : Finset (Fin d → ℝ), Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun p =>
    LinearMap.toContinuousLinearMap (LinearMap.proj p.2 ∘ₗ co p.1)
  obtain ⟨q, hq, h⟩ := exists_mem_open_ne_zero s f (fun p hp h0 => by
    simp only [s, Finset.mem_sigma, Finset.mem_filter] at hp
    have := congrArg (fun g => g p.2) h0
    simp [f, co_self hp.1.2 hp.2 hp.2] at this) U hU hne
  refine ⟨q, hq, fun F hF hB v hv => ?_⟩
  simpa [f] using h ⟨F, v⟩ (by simp [s, hF, hB, hv])

private lemma exists_fan (A : Finset (Fin d → ℝ))
    (hA : ∀ x : Fin d → ℝ, ∃ a : (Fin d → ℝ) → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v • v = x)
    (hA' : ∀ F ⊆ A, IsB F → ∀ a ∈ A, (∀ v ∈ F, 0 ≤ co F a v) → 1 ≤ ell F (fun _ => 1) a) :
    ∃ T, IsFan A T := by
  classical
  obtain ⟨ω, hω, hgen, hcov⟩ := exists_weights A hA'
  let T := A.powerset.filter fun F => IsB F ∧ ∀ a ∈ A, a ∉ F → ell F ω a < ω a
  have hT : ∀ F, F ∈ T ↔ F ⊆ A ∧ IsB F ∧ ∀ a ∈ A, a ∉ F → ell F ω a < ω a := by
    intro F
    simp [T]
  have hle : ∀ F ∈ T, ∀ a ∈ A, ell F ω a ≤ ω a := fun F hF a ha => by
    obtain ⟨_, hB, h⟩ := (hT F).mp hF
    by_cases haF : a ∈ F
    exacts [(ell_self hB ω haF).le, (h a ha haF).le]
  have hexp : ∀ F, IsB F → ∀ F' x, ell F' ω x = ∑ v ∈ F, co F x v * ell F' ω v := by
    intro F hB F' x
    conv_lhs => rw [← co_sum hB x, ell_sum]
  have hcost : ∀ F ∈ T, ∀ F' ∈ T, ∀ x, (∀ v ∈ F, 0 ≤ co F x v) → ell F' ω x ≤ ell F ω x := by
    intro F hF F' hF' x hx
    obtain ⟨hFA, hB, _⟩ := (hT F).mp hF
    rw [hexp F hB F' x]
    exact Finset.sum_le_sum fun v hv =>
      mul_le_mul_of_nonneg_left (hle F' hF' v (hFA hv)) (hx v hv)
  have hmem : ∀ F ∈ T, ∀ F' ∈ T, ∀ x, (∀ v ∈ F, 0 ≤ co F x v) → (∀ v ∈ F', 0 ≤ co F' x v) →
      ∀ v ∈ F, co F x v ≠ 0 → v ∈ F' := by
    intro F hF F' hF' x hx hx' v hv hv0
    obtain ⟨hFA, hB, _⟩ := (hT F).mp hF
    have heq : ell F' ω x = ell F ω x :=
      le_antisymm (hcost F hF F' hF' x hx) (hcost F' hF' F hF x hx')
    have hz : ∑ w ∈ F, co F x w * (ω w - ell F' ω w) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← hexp F hB F' x, heq]
      simp [ell]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw => mul_nonneg (hx w hw)
      (sub_nonneg.mpr (hle F' hF' w (hFA hw)))).mp hz v hv
    by_contra hvF'
    have := ((hT F').mp hF').2.2 v (hFA hv) hvF'
    rcases mul_eq_zero.mp h0 with h | h
    exacts [hv0 h, by linarith]
  have hex : ∀ q, Gen A q → ∀ x, ∃ F ∈ T, Pos F x q := by
    intro q hq x
    obtain ⟨y, hy, hpos⟩ := exists_perturb A hq x
    obtain ⟨F, hFA, hB, hopt, hFy⟩ := exists_optimal A hA hω hgen hy
    exact ⟨F, (hT F).mpr ⟨hFA, hB, hopt⟩, (hpos F hFA).mp hFy⟩
  refine ⟨T, fun F hF => ((hT F).mp hF).1, fun F hF => ((hT F).mp hF).2.1, fun F hF a ha => ?_,
    hex, fun F hF F' hF' x hx hx' v => ?_, fun a ha => ?_⟩
  · obtain ⟨hFA, hB, h⟩ := (hT F).mp hF
    by_cases haF : a ∈ F
    · exact (ell_self hB _ haF).le
    · by_contra! hcon
      exact lt_asymm (h a ha haF) (hcov F hFA hB a ha haF (.inl hcon))
  · by_cases hv : v ∈ F'
    · have hB := ((hT F).mp hF).2.1
      have hB' := ((hT F').mp hF').2.1
      have hx2 : ∑ w ∈ F', co F x w • w = x := by
        conv_rhs => rw [← co_sum hB x]
        have h1 : ∑ w ∈ F ∩ F', co F x w • w = ∑ w ∈ F, co F x w • w :=
          Finset.sum_subset Finset.inter_subset_left fun w hw hw' => by
            by_cases h0 : co F x w = 0
            · simp [h0]
            · exact absurd (Finset.mem_inter.mpr ⟨hw, hmem F hF F' hF' x hx hx' w hw h0⟩) hw'
        have h2 : ∑ w ∈ F ∩ F', co F x w • w = ∑ w ∈ F', co F x w • w :=
          Finset.sum_subset Finset.inter_subset_right fun w hw hw' => by
            rw [co_notMem (fun h => hw' (Finset.mem_inter.mpr ⟨h, hw⟩)), zero_smul]
        rw [← h2, h1]
      conv_rhs => rw [← hx2]
      exact (co_uniq hB' _ hv).symm
    · rw [co_notMem hv]
      by_contra h0
      have hvF : v ∈ F := by
        by_contra h
        exact h0 (co_notMem h x)
      exact hv (hmem F hF F' hF' x hx hx' v hvF h0)
  · obtain ⟨q, _, hq⟩ := exists_gen A Set.univ isOpen_univ ⟨0, trivial⟩
    obtain ⟨F, hF, hpos⟩ := hex q hq a
    obtain ⟨hFA, hB, h⟩ := (hT F).mp hF
    refine ⟨F, hF, ?_⟩
    by_contra haF
    exact lt_asymm (h a ha haF) (hcov F hFA hB a ha haF (.inr hpos.nonneg))

private lemma IsFan.eq_of_pos {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {x q : Fin d → ℝ} (hq : Gen A q) {F F' : Finset (Fin d → ℝ)} (hF : F ∈ T)
    (hF' : F' ∈ T) (h : Pos F x q) (h' : Pos F' x q) : F = F' := by
  obtain ⟨y, _, hy⟩ := exists_perturb A hq x
  have h1 := (hy F (hT.sub F hF)).mpr h
  have h2 := (hy F' (hT.sub F' hF')).mpr h'
  have h3 := hT.coord_eq F hF F' hF' y (fun v hv => (h1 v hv).le) fun v hv => (h2 v hv).le
  refine Finset.Subset.antisymm (fun v hv => ?_) fun v hv => ?_
  · by_contra hv'
    exact (h1 v hv).ne' ((h3 v).trans (co_notMem hv' y))
  · by_contra hv'
    exact (h2 v hv).ne' ((h3 v).symm.trans (co_notMem hv' y))

/-- The rays of `F` on which the generic vector `q` has a negative coordinate. -/
private def neg (q : Fin d → ℝ) (F : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  F.filter fun v => co F q v < 0

private lemma neg_subset (q : Fin d → ℝ) (F : Finset (Fin d → ℝ)) : neg q F ⊆ F :=
  Finset.filter_subset _ _

open Classical in
/-- The faces of the fan, as sets of rays. -/
private def faces (T : Finset (Finset (Fin d → ℝ))) : Finset (Finset (Fin d → ℝ)) :=
  T.biUnion Finset.powerset

private lemma mem_faces {T : Finset (Finset (Fin d → ℝ))} {H : Finset (Fin d → ℝ)} :
    H ∈ faces T ↔ ∃ F ∈ T, H ⊆ F := by
  simp [faces]

private lemma co_sum_subset {F H : Finset (Fin d → ℝ)} (hB : IsB F) (hH : H ⊆ F)
    {v : Fin d → ℝ} : co F (∑ w ∈ H, w) v = if v ∈ H then 1 else 0 := by
  classical
  by_cases hv : v ∈ F
  · have h := co_uniq hB (fun w => if w ∈ H then 1 else 0) hv
    simpa only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hH] using h
  · rw [co_notMem hv, ite_eq_right fun h => hv (hH h)]

/-- The half-open decomposition of the face poset: every face `H` lies in exactly one interval
from `neg q F` to `F`. -/
private lemma IsFan.exists_unique {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {H : Finset (Fin d → ℝ)} (hH : H ∈ faces T) :
    ∃! F, F ∈ T ∧ neg q F ⊆ H ∧ H ⊆ F := by
  classical
  obtain ⟨F₀, hF₀, hHF₀⟩ := mem_faces.mp hH
  have hiff : ∀ F ∈ T, Pos F (∑ w ∈ H, w) q ↔ neg q F ⊆ H ∧ H ⊆ F := by
    intro F hF
    have hB := hT.isB F hF
    constructor
    · intro h
      have hHF : H ⊆ F := by
        intro v hv
        by_contra hvF
        have := hT.coord_eq F hF F₀ hF₀ _ h.nonneg (fun w _ => by
          rw [co_sum_subset (hT.isB F₀ hF₀) hHF₀]; split_ifs <;> norm_num) v
        rw [co_notMem hvF, co_sum_subset (hT.isB F₀ hF₀) hHF₀, ite_eq_left hv] at this
        exact zero_ne_one this
      refine ⟨fun v hv => ?_, hHF⟩
      obtain ⟨hvF, hneg⟩ := Finset.mem_filter.mp hv
      by_contra hvH
      have := h v hvF
      rw [co_sum_subset hB hHF, ite_eq_right hvH] at this
      rcases this with h | h
      exacts [lt_irrefl _ h, lt_asymm h.2 hneg]
    · rintro ⟨hneg, hHF⟩ v hv
      rw [co_sum_subset hB hHF]
      by_cases hvH : v ∈ H
      · exact .inl (by simp [hvH])
      · refine .inr ⟨by simp [hvH], lt_of_le_of_ne (not_lt.mp fun h => hvH (hneg ?_))
          (hq F (hT.sub F hF) hB v hv).symm⟩
        exact Finset.mem_filter.mpr ⟨hv, h⟩
  obtain ⟨F, hF, hpos⟩ := hT.exists_pos q hq (∑ w ∈ H, w)
  refine ⟨F, ⟨hF, (hiff F hF).mp hpos⟩, ?_⟩
  rintro F' ⟨hF', hF'H⟩
  exact hT.eq_of_pos hq hF' hF ((hiff F' hF').mpr hF'H) hpos

/-- Counting faces with a property through the half-open decomposition. -/
private lemma IsFan.sum_faces {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin d → ℝ) → M) :
    ∑ H ∈ faces T, f H = ∑ F ∈ T, ∑ H ∈ Finset.Icc (neg q F) F, f H := by
  classical
  rw [Finset.sum_comm' (t' := faces T)
    (s' := fun H => T.filter fun F => neg q F ⊆ H ∧ H ⊆ F)]
  · refine Finset.sum_congr rfl fun H hH => ?_
    obtain ⟨F, hF, huniq⟩ := hT.exists_unique hq hH
    have : (T.filter fun F => neg q F ⊆ H ∧ H ⊆ F) = {F} := by
      ext F'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => huniq F' h, fun h => h ▸ hF⟩
    rw [this, Finset.sum_singleton]
  · intro F H
    simp only [Finset.mem_Icc, Finset.mem_filter, mem_faces]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, F, h.1, h.2.2⟩, fun h => h.1⟩

/-- The number of cones over the face `G` with `j` negative rays outside `G`. -/
private def linkH (T : Finset (Finset (Fin d → ℝ))) (q : Fin d → ℝ) (G : Finset (Fin d → ℝ))
    (j : ℕ) : ℕ := by
  classical
  exact (T.filter fun F => G ⊆ F ∧ (neg q F \ G).card = j).card

private lemma sum_Icc_pow {α : Type*} [DecidableEq α] {S F : Finset α} (h : S ⊆ F) :
    ∑ H ∈ Finset.Icc S F, (X - 1 : ℤ[X]) ^ (F.card - H.card) = X ^ (F.card - S.card) := by
  rw [Finset.Icc_eq_image_powerset h, Finset.sum_image fun a ha b hb hab => by
    have h1 := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ha)
    have h2 := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hb)
    simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using
      congrArg (· \ S) hab]
  have := Finset.sum_pow_mul_eq_add_pow (1 : ℤ[X]) (X - 1) (F \ S)
  rw [Finset.card_sdiff_of_subset h] at this
  rw [show (X : ℤ[X]) = 1 + (X - 1) by ring, ← this]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right
    (Finset.mem_powerset.mp ha)), one_pow, one_mul, Nat.sub_sub]
  ring

/-- The link numbers do not depend on the generic vector. -/
private lemma IsFan.linkH_eq {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q q' : Fin d → ℝ} (hq : Gen A q) (hq' : Gen A q')
    (G : Finset (Fin d → ℝ)) (j : ℕ) : linkH T q G j = linkH T q' G j := by
  classical
  have key : ∀ q, Gen A q → ∑ H ∈ faces T, (if G ⊆ H then (X - 1 : ℤ[X]) ^ (d - H.card) else 0) =
      ∑ F ∈ T.filter fun F => G ⊆ F, X ^ (d - (G.card + (neg q F \ G).card)) := by
    intro q hq
    rw [hT.sum_faces hq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hc := (hT.isB F hF).2
    split_ifs with hG
    · rw [← Finset.sum_filter]
      have : (Finset.Icc (neg q F) F).filter (fun H => G ⊆ H) = Finset.Icc (G ∪ neg q F) F := by
        ext H
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.union_subset_iff]
        tauto
      rw [this]
      have h := sum_Icc_pow (Finset.union_subset hG (neg_subset q F))
      rw [hc] at h
      rw [h, ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint
        Finset.disjoint_sdiff]
    · refine Finset.sum_eq_zero fun H hH => ite_eq_right fun h => hG ?_
      exact h.trans (Finset.mem_Icc.mp hH).2
  have hcoeff : ∀ q, (linkH T q G j : ℤ) =
      if G.card + j ≤ d then (∑ F ∈ T.filter fun F => G ⊆ F,
        (X : ℤ[X]) ^ (d - (G.card + (neg q F \ G).card))).coeff (d - (G.card + j)) else 0 := by
    intro q
    have hle : ∀ F ∈ T, G ⊆ F → G.card + (neg q F \ G).card ≤ d := by
      intro F hF hG
      calc G.card + (neg q F \ G).card = (G ∪ neg q F \ G).card :=
            (Finset.card_union_of_disjoint Finset.disjoint_sdiff).symm
        _ ≤ F.card := Finset.card_le_card (Finset.union_subset hG
            (Finset.sdiff_subset.trans (neg_subset q F)))
        _ = d := (hT.isB F hF).2
    split_ifs with hj
    · rw [finsetSum_coeff, linkH, ← Finset.filter_filter, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun F hF => ?_
      obtain ⟨hF, hG⟩ := Finset.mem_filter.mp hF
      have := hle F hF hG
      rw [coeff_X_pow]
      congr 1
      exact propext ⟨fun h => by rw [h], fun h => by omega⟩
    · rw [linkH, Finset.filter_eq_empty_iff.mpr, Finset.card_empty, Nat.cast_zero]
      rintro F hF ⟨hG, rfl⟩
      exact hj (hle F hF hG)
  exact_mod_cast (hcoeff q).trans ((by rw [← key q hq, ← key q' hq']) : _ = _) |>.trans
    (hcoeff q').symm

/-- Every link number in the admissible range is positive. -/
private lemma IsFan.linkH_pos {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {G : Finset (Fin d → ℝ)} (hG : G ∈ faces T)
    {j : ℕ} (hj : G.card + j ≤ d) : 1 ≤ linkH T q G j := by
  classical
  obtain ⟨F, hF, hGF⟩ := mem_faces.mp hG
  have hB := hT.isB F hF
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq
    (show j ≤ (F \ G).card by rw [Finset.card_sdiff_of_subset hGF, hB.2]; omega)
  let U : Set (Fin d → ℝ) := ⋂ v ∈ F, {x | if v ∈ J then co F x v < 0 else 0 < co F x v}
  have hcont : ∀ v, Continuous fun x => co F x v := fun v =>
    (LinearMap.proj v ∘ₗ co F).continuous_of_finiteDimensional
  have hU : IsOpen U := isOpen_biInter_finset fun v _ => by
    split_ifs
    exacts [isOpen_lt (hcont v) continuous_const, isOpen_lt continuous_const (hcont v)]
  have hne : U.Nonempty := by
    refine ⟨∑ v ∈ F, (if v ∈ J then (-1 : ℝ) else 1) • v, Set.mem_iInter₂.mpr fun v hv => ?_⟩
    change if v ∈ J then co F _ v < 0 else 0 < co F _ v
    rw [co_uniq hB (fun v => if v ∈ J then (-1 : ℝ) else 1) hv]
    split_ifs <;> norm_num
  obtain ⟨q', hq'U, hq'⟩ := exists_gen A U hU hne
  rw [hT.linkH_eq hq hq']
  refine Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hGF, ?_⟩⟩
  have hsign := fun v hv => Set.mem_iInter₂.mp hq'U v hv
  have : neg q' F = J := by
    ext v
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨hvF, hneg⟩ := Finset.mem_filter.mp hv
      by_contra hvJ
      have := hsign v hvF
      simp only [hvJ, ite_false, Set.mem_ofPred_eq] at this
      exact lt_asymm this hneg
    · have hvF := (Finset.mem_sdiff.mp (hJ hv)).1
      have := hsign v hvF
      simp only [hv, ite_true, Set.mem_ofPred_eq] at this
      exact Finset.mem_filter.mpr ⟨hvF, this⟩
  rw [this, Finset.sdiff_eq_self_of_disjoint, hJc]
  exact Finset.disjoint_left.mpr fun v hv => (Finset.mem_sdiff.mp (hJ hv)).2

/-- The number of cones with `r` negative rays. -/
private def fanH (T : Finset (Finset (Fin d → ℝ))) (q : Fin d → ℝ) (r : ℕ) : ℕ :=
  (T.filter fun F => (neg q F).card = r).card

private lemma linkH_empty (T : Finset (Finset (Fin d → ℝ))) (q : Fin d → ℝ) (r : ℕ) :
    linkH T q ∅ r = fanH T q r := by
  classical
  simp only [linkH, fanH, Finset.empty_subset, true_and, Finset.sdiff_empty]

private lemma IsFan.sum_fanH {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) (q : Fin d → ℝ) (f : ℕ → ℕ) :
    ∑ F ∈ T, f (neg q F).card = ∑ r ∈ Finset.range (d + 1), fanH T q r * f r := by
  classical
  have hmaps : ∀ F ∈ T, (neg q F).card ∈ Finset.range (d + 1) := fun F hF => by
    have := Finset.card_le_card (neg_subset q F)
    rw [(hT.isB F hF).2] at this
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl fun F hF => by rw [(Finset.mem_filter.mp hF).2], Finset.sum_const,
    smul_eq_mul, fanH]

private lemma card_faces {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {k : ℕ} (hk : k ≤ d) :
    ((faces T).filter fun H => H.card = k).card =
      ∑ r ∈ Finset.range (d + 1), fanH T q r * (d - r).choose (d - k) := by
  classical
  rw [← hT.sum_fanH q fun r => (d - r).choose (d - k), Finset.card_filter, hT.sum_faces hq]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hc := (hT.isB F hF).2
  have hch : (d - (neg q F).card).choose (d - k) =
      (Finset.powersetCard (d - k) (F \ neg q F)).card := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (neg_subset q F), hc]
  rw [← Finset.card_filter, hch]
  refine Finset.card_bij' (fun H _ => F \ H) (fun K _ => F \ K) ?_ ?_ ?_ ?_
  · intro H hH
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hH
    rw [Finset.mem_Icc] at h1
    rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset h1.2, h2, hc]
    exact ⟨Finset.sdiff_subset_sdiff subset_rfl h1.1, rfl⟩
  · intro K hK
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hK
    have hKF := h1.trans Finset.sdiff_subset
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨fun v hv => ?_, Finset.sdiff_subset⟩, ?_⟩
    · exact Finset.mem_sdiff.mpr ⟨neg_subset q F hv, fun h => (Finset.mem_sdiff.mp (h1 h)).2 hv⟩
    · rw [Finset.card_sdiff_of_subset hKF, h2, hc]
      omega
  · intro H hH
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_Icc.mp (Finset.mem_filter.mp hH).1).2
  · intro K hK
    exact Finset.sdiff_sdiff_eq_self
      ((Finset.mem_powersetCard.mp hK).1.trans Finset.sdiff_subset)

/-- Double counting of the pairs `G ⊆ F` with four rays outside `G`, two of them negative. -/
private lemma IsFan.key_ineq {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) (hd : 4 ≤ d) :
    ∑ r ∈ Finset.range (d + 1), fanH T q r * (d - r).choose 4 ≤
      ∑ r ∈ Finset.range (d + 1), fanH T q r * (r.choose 2 * (d - r).choose 2) := by
  classical
  have h1 := card_faces hT hq (Nat.sub_le d 4)
  rw [Nat.sub_sub_self hd] at h1
  rw [← h1, ← hT.sum_fanH q fun r => r.choose 2 * (d - r).choose 2]
  set Fk := (faces T).filter fun H => H.card = d - 4
  calc Fk.card = ∑ G ∈ Fk, 1 := by simp
    _ ≤ ∑ G ∈ Fk, linkH T q G 2 := Finset.sum_le_sum fun G hG => by
        obtain ⟨hG, hc⟩ := Finset.mem_filter.mp hG
        exact hT.linkH_pos hq hG (by omega)
    _ = ∑ F ∈ T, (Fk.filter fun G => G ⊆ F ∧ (neg q F \ G).card = 2).card := by
        simp only [linkH, Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun F hF => ?_
  have hc := (hT.isB F hF).2
  have hch : (neg q F).card.choose 2 * (d - (neg q F).card).choose 2 =
      (Finset.powersetCard 2 (neg q F) ×ˢ Finset.powersetCard 2 (F \ neg q F)).card := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (neg_subset q F), hc]
  rw [hch]
  refine Finset.card_le_card_of_injOn (fun G => (neg q F \ G, (F \ neg q F) \ G)) ?_ ?_
  · intro G hG
    obtain ⟨hG, hGF, h2⟩ := Finset.mem_filter.mp hG
    have hGc := (Finset.mem_filter.mp hG).2
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, h2⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩⟩
    have hu : F \ G = (neg q F \ G) ∪ ((F \ neg q F) \ G) := by
      rw [← Finset.union_sdiff_distrib, Finset.union_sdiff_of_subset (neg_subset q F)]
    have hdis : Disjoint (neg q F \ G) ((F \ neg q F) \ G) :=
      Finset.disjoint_sdiff.mono Finset.sdiff_subset Finset.sdiff_subset
    have h3 := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hdis, Finset.card_sdiff_of_subset hGF, h2, hGc, hc] at h3
    dsimp only
    omega
  · intro G hG G' hG' h
    have hGF := (Finset.mem_filter.mp hG).2.1
    have hGF' := (Finset.mem_filter.mp hG').2.1
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hu : ∀ G : Finset (Fin d → ℝ), F \ G = (neg q F \ G) ∪ ((F \ neg q F) \ G) := fun G => by
      rw [← Finset.union_sdiff_distrib, Finset.union_sdiff_of_subset (neg_subset q F)]
    rw [← Finset.sdiff_sdiff_eq_self hGF, ← Finset.sdiff_sdiff_eq_self hGF', hu G, hu G', h1, h2]

private lemma Gen.neg {A : Finset (Fin d → ℝ)} {q : Fin d → ℝ} (hq : Gen A q) : Gen A (-q) :=
  fun F hF hB v hv => by simpa using hq F hF hB v hv

private lemma neg_neg_eq {A : Finset (Fin d → ℝ)} {q : Fin d → ℝ} (hq : Gen A q)
    {F : Finset (Fin d → ℝ)} (hF : F ⊆ A) (hB : IsB F) : neg (-q) F = F \ neg q F := by
  classical
  ext v
  simp only [neg, Finset.mem_filter, Finset.mem_sdiff, map_neg, Pi.neg_apply, neg_lt_zero, not_and,
    not_lt]
  exact ⟨fun h => ⟨h.1, fun _ => h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne (h.2 h.1)
    (hq F hF hB v h.1).symm⟩⟩

private lemma IsFan.fanH_symm {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {r : ℕ} (hr : r ≤ d) :
    fanH T q (d - r) = fanH T q r := by
  classical
  rw [← linkH_empty T q r, hT.linkH_eq hq hq.neg, linkH_empty, fanH, fanH]
  congr 1
  refine Finset.filter_congr fun F hF => ?_
  have hc := (hT.isB F hF).2
  have hle := Finset.card_le_card (neg_subset q F)
  rw [neg_neg_eq hq (hT.sub F hF) (hT.isB F hF), Finset.card_sdiff_of_subset (neg_subset q F), hc]
  rw [hc] at hle
  omega

private lemma IsFan.fanH_pos {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {r : ℕ} (hr : r ≤ d) : 1 ≤ fanH T q r := by
  rw [← linkH_empty]
  obtain ⟨F, hF, _⟩ := hT.exists_pos q hq 0
  exact hT.linkH_pos hq (mem_faces.mpr ⟨F, hF, Finset.empty_subset _⟩) (by simpa using hr)

private lemma IsFan.fanH_zero {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) : fanH T q 0 = 1 := by
  classical
  have h := card_faces hT hq (Nat.zero_le d)
  rw [Finset.sum_eq_single 0 (fun r _ hr => by
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp ‹r ∈ _›; omega), mul_zero])
    (by simp)] at h
  have h1 : ((faces T).filter fun H => H.card = 0) = {∅} := by
    ext H
    obtain ⟨F, hF, _⟩ := hT.exists_pos q hq 0
    simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨mem_faces.mpr ⟨F, hF, h ▸ Finset.empty_subset _⟩, h⟩⟩
  rw [h1] at h
  simpa using h.symm

private lemma IsFan.fanH_one {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) (hd : 1 ≤ d) :
    A.card = d + fanH T q 1 := by
  classical
  have h := card_faces hT hq hd
  have h1 : ((faces T).filter fun H => H.card = 1) = A.image fun a => {a} := by
    ext H
    simp only [Finset.mem_filter, Finset.card_eq_one, Finset.mem_image, mem_faces]
    constructor
    · rintro ⟨⟨F, hF, hHF⟩, a, rfl⟩
      exact ⟨a, hT.sub F hF (hHF (Finset.mem_singleton_self a)), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨F, hF, haF⟩ := hT.cover a ha
      exact ⟨⟨F, hF, Finset.singleton_subset_iff.mpr haF⟩, a, rfl⟩
  rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective] at h
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [h, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp only [Nat.add_sub_cancel, Nat.sub_zero, zero_add, Nat.choose_self, mul_one,
      Nat.choose_succ_self_right, hT.fanH_zero hq]
    ring
  · intro r hr
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hr; omega), mul_zero]

/-- The half-open fundamental parallelepiped in `L`: coordinates in `[0, 1)` where `co F q v > 0`
and in `(0, 1]` where `co F q v < 0`. -/
private def box (L : Set (Fin d → ℝ)) (q : Fin d → ℝ) (F : Finset (Fin d → ℝ)) :
    Set (Fin d → ℝ) :=
  {x | x ∈ L ∧ ∀ v ∈ F, (0 < co F q v ∧ 0 ≤ co F x v ∧ co F x v < 1) ∨
    (co F q v < 0 ∧ 0 < co F x v ∧ co F x v ≤ 1)}

/-- The height of a point with respect to the facet spanned by `F`. -/
private def ht (F : Finset (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ := ell F (fun _ => 1) x

private lemma ht_eq (F : Finset (Fin d → ℝ)) (x : Fin d → ℝ) : ht F x = ∑ v ∈ F, co F x v := by
  simp [ht, ell]

private lemma ht_add (F : Finset (Fin d → ℝ)) (x y : Fin d → ℝ) :
    ht F (x + y) = ht F x + ht F y := by
  simp [ht_eq, Finset.sum_add_distrib]

private lemma ht_sub (F : Finset (Fin d → ℝ)) (x y : Fin d → ℝ) :
    ht F (x - y) = ht F x - ht F y := by
  simp [ht_eq, Finset.sum_sub_distrib]

/-- The combination of the rays of `F` with coefficients `k`. -/
private def comb (F : Finset (Fin d → ℝ)) (k : F → ℕ) : Fin d → ℝ :=
  ∑ v : F, k v • (v : Fin d → ℝ)

private lemma co_comb {F : Finset (Fin d → ℝ)} (hB : IsB F) (k : F → ℕ) (w : F) :
    co F (comb F k) w = k w := by
  classical
  have h := co_uniq hB (fun v => if h : v ∈ F then (k ⟨v, h⟩ : ℝ) else 0) w.2
  rw [← Finset.sum_coe_sort] at h
  simpa [comb, Nat.cast_smul_eq_nsmul] using h

private lemma ht_comb {F : Finset (Fin d → ℝ)} (hB : IsB F) (k : F → ℕ) :
    ht F (comb F k) = ((∑ v, k v : ℕ) : ℝ) := by
  rw [ht_eq, ← Finset.sum_coe_sort]
  push_cast
  exact Finset.sum_congr rfl fun v _ => co_comb hB k v

private lemma ht_box {L : Set (Fin d → ℝ)} {q : Fin d → ℝ} {F : Finset (Fin d → ℝ)}
    (hB : IsB F) {x : Fin d → ℝ} (hx : x ∈ box L q F) : 0 ≤ ht F x ∧ ht F x ≤ d := by
  rw [ht_eq]
  constructor
  · exact Finset.sum_nonneg fun v hv => by rcases hx.2 v hv with h | h; exacts [h.2.1, h.2.1.le]
  · calc ∑ v ∈ F, co F x v ≤ ∑ v ∈ F, (1 : ℝ) := Finset.sum_le_sum fun v hv => by
          rcases hx.2 v hv with h | h; exacts [h.2.2.le, h.2.2]
      _ = d := by simp [hB.2]

private lemma finite_tuples (F : Finset (Fin d → ℝ)) (n t : ℕ) :
    Finite {k : F → ℕ // n + ∑ v, k v ≤ t} :=
  ((Set.finite_Iic fun _ : F => t).subset (t := {k : F → ℕ | n + ∑ v, k v ≤ t}) fun k hk v => by
    have h1 := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    have h2 : n + ∑ v, k v ≤ t := hk
    change k v ≤ t
    omega).to_subtype

/-- Count of `k : F → ℕ` with `n + ∑ v, k v ≤ t` (zero when `t < n`). -/
private lemma card_tuples (F : Finset (Fin d → ℝ)) (n t : ℕ) (hn : n ≤ F.card) :
    Nat.card {k : F → ℕ // n + ∑ v, k v ≤ t} = (t + F.card - n).choose F.card := by
  classical
  rcases lt_or_ge t n with hlt | hle
  · have : IsEmpty {k : F → ℕ // n + ∑ v, k v ≤ t} := ⟨fun k => by have := k.2; omega⟩
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega)]
  have e : {k : F → ℕ // n + ∑ v, k v ≤ t} ≃
      (Finset.univ : Finset (Option F)).finsuppAntidiag (t - n) :=
    { toFun := fun k => ⟨Finsupp.equivFunOnFinite.symm
          (fun o => o.elim (t - n - ∑ v, k.1 v) k.1), by
          rw [Finset.mem_finsuppAntidiag]
          refine ⟨?_, by simp⟩
          simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Fintype.sum_option,
            Option.elim_none, Option.elim_some]
          have := k.2
          omega⟩
      invFun := fun f => ⟨fun v => f.1 (some v), by
          have := (Finset.mem_finsuppAntidiag.mp f.2).1
          rw [Fintype.sum_option] at this
          change n + ∑ v, f.1 (some v) ≤ t
          omega⟩
      left_inv := fun k => by ext; simp
      right_inv := fun f => by
        have := (Finset.mem_finsuppAntidiag.mp f.2).1
        rw [Fintype.sum_option] at this
        ext o
        rcases o with _ | v
        · simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim_none]
          exact Nat.sub_eq_of_eq_add this.symm
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_coe]
  rw [show F.card + 1 + (t - n) - 1 = (t - n) + F.card by omega, Nat.choose_symm_add,
    show t - n + F.card = t + F.card - n by omega]

/-- Decomposition of a half-open cone into translates of its half-open parallelepiped. -/
private lemma card_cone {F : Finset (Fin d → ℝ)} (hB : IsB F) {q : Fin d → ℝ}
    (hgen : ∀ v ∈ F, co F q v ≠ 0) (L : AddSubgroup (Fin d → ℝ)) (hFL : ∀ v ∈ F, v ∈ L)
    (hint : ∀ x ∈ L, (∀ v ∈ F, 0 ≤ co F x v) → ∃ n : ℕ, ht F x = n)
    (hfin : (box L q F).Finite) (t : ℕ) :
    {x : Fin d → ℝ | (x ∈ L ∧ Pos F x q) ∧ ht F x ≤ t}.ncard =
      ∑ b ∈ hfin.toFinset, (t + d - ⌊ht F b⌋₊).choose d := by
  classical
  have hbox : ∀ b ∈ box L q F, ((⌊ht F b⌋₊ : ℕ) : ℝ) = ht F b := by
    intro b hb
    obtain ⟨n, hn⟩ := hint b hb.1 fun v hv => by
      rcases hb.2 v hv with h | h; exacts [h.2.1, h.2.1.le]
    rw [hn, Nat.floor_natCast]
  have hkL : ∀ k : F → ℕ, comb F k ∈ L := fun k =>
    L.sum_mem fun v _ => L.nsmul_mem (hFL v v.2) _
  let g : (Σ b : hfin.toFinset, {k : F → ℕ // ⌊ht F b⌋₊ + ∑ v, k v ≤ t}) →
      {x : Fin d → ℝ | (x ∈ L ∧ Pos F x q) ∧ ht F x ≤ t} := fun p =>
    ⟨p.1 + comb F p.2.1, by
      have hb := hfin.mem_toFinset.mp p.1.2
      refine ⟨⟨L.add_mem hb.1 (hkL _), fun v hv => ?_⟩, ?_⟩
      · have hk := co_comb hB p.2.1 ⟨v, hv⟩
        have hk0 : (0 : ℝ) ≤ p.2.1 ⟨v, hv⟩ := Nat.cast_nonneg _
        rw [map_add, Pi.add_apply, hk]
        rcases hb.2 v hv with h | h
        · rcases (add_nonneg h.2.1 hk0).eq_or_lt with h0 | h0
          exacts [.inr ⟨h0.symm, h.1⟩, .inl h0]
        · exact .inl (by linarith [h.2.1])
      · have h1 := hbox _ hb
        have h2 : ((⌊ht F p.1⌋₊ + ∑ v, p.2.1 v : ℕ) : ℝ) ≤ t := Nat.cast_le.mpr p.2.2
        rw [Nat.cast_add, h1] at h2
        rwa [ht_add, ht_comb hB]⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨b, hb⟩, k, hk⟩ ⟨⟨b', hb'⟩, k', hk'⟩ h
      have hx : b + comb F k = b' + comb F k' := congrArg Subtype.val h
      have hbb := (hfin.mem_toFinset.mp hb).2
      have hbb' := (hfin.mem_toFinset.mp hb').2
      obtain rfl : k = k' := by
        funext v
        have h1 := congrFun (congrArg (co F) hx) v
        rw [map_add, map_add, Pi.add_apply, Pi.add_apply, co_comb hB, co_comb hB] at h1
        have h2 : (k v : ℝ) < k' v + 1 ∧ (k' v : ℝ) < k v + 1 := by
          rcases hbb v v.2 with h | h <;> rcases hbb' v v.2 with h' | h' <;>
            constructor <;> linarith [h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]
        have h3 : k v < k' v + 1 := by exact_mod_cast h2.1
        have h4 : k' v < k v + 1 := by exact_mod_cast h2.2
        omega
      obtain rfl : b = b' := add_right_cancel hx
      rfl
    · rintro ⟨x, ⟨hxL, hpos⟩, hxt⟩
      let k : F → ℕ := fun v => if 0 < co F q v then ⌊co F x v⌋₊ else ⌈co F x v⌉₊ - 1
      have hb : x - comb F k ∈ box L q F := by
        refine ⟨L.sub_mem hxL (hkL k), fun v hv => ?_⟩
        have hk := co_comb hB k ⟨v, hv⟩
        rw [map_sub, Pi.sub_apply, hk]
        rcases (hgen v hv).lt_or_gt with h | h
        · right
          have hx0 : 0 < co F x v := by
            rcases hpos v hv with h' | h'
            exacts [h', absurd h'.2 h.not_gt]
          have h1 : 1 ≤ ⌈co F x v⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
          have h2 : (k ⟨v, hv⟩ : ℝ) = (⌈co F x v⌉₊ : ℝ) - 1 := by
            simp only [k, h.not_gt, ite_false]
            push_cast [Nat.cast_sub h1]
            ring
          rw [h2]
          exact ⟨h, by linarith [Nat.ceil_lt_add_one hx0.le], by linarith [Nat.le_ceil (co F x v)]⟩
        · left
          have hx0 : 0 ≤ co F x v := hpos.nonneg v hv
          have h2 : (k ⟨v, hv⟩ : ℝ) = (⌊co F x v⌋₊ : ℝ) := by simp only [k, h, ite_true]
          rw [h2]
          exact ⟨h, by linarith [Nat.floor_le hx0], by linarith [Nat.lt_floor_add_one (co F x v)]⟩
      refine ⟨⟨⟨x - comb F k, hfin.mem_toFinset.mpr hb⟩, k, ?_⟩, ?_⟩
      · have h1 := hbox _ hb
        rw [ht_sub, ht_comb hB] at h1
        have h2 : ((⌊ht F (x - comb F k)⌋₊ + ∑ v, k v : ℕ) : ℝ) ≤ t := by
          rw [ht_sub, ht_comb hB, Nat.cast_add, h1]
          linarith
        exact_mod_cast h2
      · exact Subtype.ext (sub_add_cancel x _)
  have : ∀ b : hfin.toFinset, Finite {k : F → ℕ // ⌊ht F b⌋₊ + ∑ v, k v ≤ t} := fun b =>
    finite_tuples F _ t
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma,
    ← Finset.sum_coe_sort hfin.toFinset fun b => (t + d - ⌊ht F b⌋₊).choose d]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := hfin.mem_toFinset.mp b.2
  have hle : ⌊ht F b⌋₊ ≤ F.card := by
    have := (ht_box hB hb).2
    rw [← hbox _ hb] at this
    rw [hB.2]
    exact_mod_cast this
  have h := card_tuples F ⌊ht F b⌋₊ t hle
  simpa only [hB.2] using h

/-- The number of points at height `j` in the half-open parallelepipeds. -/
private def boxH (L : AddSubgroup (Fin d → ℝ)) (T : Finset (Finset (Fin d → ℝ))) (q : Fin d → ℝ)
    (j : ℕ) : ℕ :=
  ∑ F ∈ T, (box L q F ∩ {b | ht F b = j}).ncard

private lemma binomial_unique {n : ℕ} {h h' : ℕ → ℕ}
    (H : ∀ t : ℕ, ∑ j ∈ Finset.range (n + 1), h j * (t + n - j).choose n =
      ∑ j ∈ Finset.range (n + 1), h' j * (t + n - j).choose n) : ∀ j ≤ n, h j = h' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hsplit : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range (n + 1), f i * (j + n - i).choose n =
        ∑ i ∈ Finset.range j, f i * (j + n - i).choose n + f j := by
      intro f
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hj)),
        Finset.sum_range_succ, Nat.add_sub_cancel_left, Nat.choose_self, mul_one]
      intro i hi' hi
      rw [Finset.mem_range] at hi hi'
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    have := H j
    rw [hsplit, hsplit, Finset.sum_congr rfl fun i hi => by
      rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)]] at this
    exact Nat.add_left_cancel this

/-- A lattice and a family of dilates that are measured by the heights of the fan. -/
private structure IsGraded (A : Finset (Fin d → ℝ)) (T : Finset (Finset (Fin d → ℝ)))
    (L : AddSubgroup (Fin d → ℝ)) (D : ℕ → Set (Fin d → ℝ)) : Prop where
  mem : ∀ a ∈ A, a ∈ L
  integral : ∀ F ∈ T, ∀ x ∈ L, (∀ v ∈ F, 0 ≤ co F x v) → ∃ n : ℕ, ht F x = n
  dilate : ∀ F ∈ T, ∀ x ∈ L, (∀ v ∈ F, 0 ≤ co F x v) → ∀ t : ℕ, x ∈ D t ↔ ht F x ≤ t
  finite : ∀ t, ((L : Set (Fin d → ℝ)) ∩ D t).Finite

private lemma IsGraded.box_finite {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    {L : AddSubgroup (Fin d → ℝ)} {D : ℕ → Set (Fin d → ℝ)} (hG : IsGraded A T L D)
    (hT : IsFan A T) (q : Fin d → ℝ) {F : Finset (Fin d → ℝ)} (hF : F ∈ T) :
    (box L q F).Finite :=
  (hG.finite d).subset fun x hx => ⟨hx.1, (hG.dilate F hF x hx.1 (fun v hv => by
    rcases hx.2 v hv with h | h; exacts [h.2.1, h.2.1.le]) d).mpr (ht_box (hT.isB F hF) hx).2⟩

private lemma IsGraded.count {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    {L : AddSubgroup (Fin d → ℝ)} {D : ℕ → Set (Fin d → ℝ)} (hG : IsGraded A T L D)
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) (t : ℕ) :
    ((L : Set (Fin d → ℝ)) ∩ D t).ncard =
      ∑ j ∈ Finset.range (d + 1), boxH L T q j * (t + d - j).choose d := by
  classical
  have hS1 : ((L : Set (Fin d → ℝ)) ∩ D t).ncard =
      ∑ F ∈ T, {x : Fin d → ℝ | (x ∈ L ∧ Pos F x q) ∧ ht F x ≤ t}.ncard := by
    set S := (hG.finite t).toFinset with hSdef
    have h1 : ∀ F ∈ T, {x : Fin d → ℝ | (x ∈ L ∧ Pos F x q) ∧ ht F x ≤ t}.ncard =
        ∑ x ∈ S, if Pos F x q then 1 else 0 := by
      intro F hF
      rw [← Finset.card_filter, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp only [hSdef, Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Set.mem_inter_iff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨hx, hp⟩, hh⟩
        exact ⟨⟨hx, (hG.dilate F hF x hx hp.nonneg t).mpr hh⟩, hp⟩
      · rintro ⟨⟨hx, hh⟩, hp⟩
        exact ⟨⟨hx, hp⟩, (hG.dilate F hF x hx hp.nonneg t).mp hh⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Set.ncard_eq_toFinset_card _ (hG.finite t),
      Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨F, hF, hp⟩ := hT.exists_pos q hq x
    rw [Finset.sum_eq_single F (fun F' hF' hne => ite_eq_right fun hp' =>
      hne (hT.eq_of_pos hq hF' hF hp' hp)) (fun h => absurd hF h), ite_eq_left hp]
  rw [hS1]
  simp only [boxH, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hB := hT.isB F hF
  have hfin := hG.box_finite hT q hF
  rw [card_cone hB (hq F (hT.sub F hF) hB) L (fun v hv => hG.mem v (hT.sub F hF hv))
    (hG.integral F hF) hfin t]
  have hfl : ∀ b ∈ box L q F, ∀ j : ℕ, ⌊ht F b⌋₊ = j ↔ ht F b = j := by
    intro b hb j
    obtain ⟨n, hn⟩ := hG.integral F hF b hb.1 fun v hv => by
      rcases hb.2 v hv with h | h; exacts [h.2.1, h.2.1.le]
    rw [hn, Nat.floor_natCast, Nat.cast_inj]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1)) (g := fun b => ⌊ht F b⌋₊)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.mp hb).2], Finset.sum_const,
      smul_eq_mul, ← Set.ncard_coe_finset]
    congr 2
    ext b
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_congr_right fun hb => hfl b hb j
  · intro b hb
    have hb' := hfin.mem_toFinset.mp hb
    have h1 := (ht_box hB hb').2
    have h2 : ⌊ht F b⌋₊ ≤ d := Nat.floor_le_of_le h1
    exact Finset.mem_range.mpr (by omega)

private lemma IsGraded.boxH_symm {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    {L : AddSubgroup (Fin d → ℝ)} {D : ℕ → Set (Fin d → ℝ)} (hG : IsGraded A T L D)
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) {j : ℕ} (hj : j ≤ d) :
    boxH L T q (d - j) = boxH L T q j := by
  classical
  rw [binomial_unique (fun t => (hG.count hT hq t).symm.trans (hG.count hT hq.neg t)) (d - j)
    (Nat.sub_le _ _), boxH, boxH]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hB := hT.isB F hF
  have hs : ∀ v ∈ F, co F (∑ w ∈ F, w) v = 1 := fun v hv => by
    rw [co_sum_subset hB subset_rfl, ite_eq_left hv]
  have hts : ht F (∑ w ∈ F, w) = d := by
    rw [ht_eq, Finset.sum_congr rfl hs]
    simp [hB.2]
  have hsL : ∑ w ∈ F, w ∈ L := L.sum_mem fun v hv => hG.mem v (hT.sub F hF hv)
  have hmaps : ∀ (q : Fin d → ℝ) (i i' : ℕ), i + i' = d →
      ∀ b ∈ box L q F ∩ {b | ht F b = i}, ∑ w ∈ F, w - b ∈ box L (-q) F ∩ {b | ht F b = i'} := by
    rintro q i i' hi b ⟨hb, hbi⟩
    refine ⟨⟨L.sub_mem hsL hb.1, fun v hv => ?_⟩, ?_⟩
    · simp only [map_neg, map_sub, Pi.neg_apply, Pi.sub_apply, hs v hv, neg_pos, neg_lt_zero]
      rcases hb.2 v hv with h | h
      · exact .inr ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩
      · exact .inl ⟨h.1, by linarith [h.2.2], by linarith [h.2.1]⟩
    · change ht F b = i at hbi
      change ht F _ = i'
      rw [ht_sub, hts, hbi, ← hi]
      push_cast
      ring
  refine Set.ncard_congr (fun b _ => ∑ w ∈ F, w - b) ?_ ?_ ?_
  · intro b hb
    simpa using hmaps (-q) (d - j) j (by omega) b hb
  · intro a b _ _ h
    simpa using h
  · intro b hb
    exact ⟨_, hmaps q j (d - j) (by omega) b hb, by simp⟩

private lemma IsGraded.fanH_le_boxH {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    {L : AddSubgroup (Fin d → ℝ)} {D : ℕ → Set (Fin d → ℝ)} (hG : IsGraded A T L D)
    (hT : IsFan A T) {q : Fin d → ℝ} (hq : Gen A q) (r : ℕ) : fanH T q r ≤ boxH L T q r := by
  classical
  rw [fanH, Finset.card_filter, boxH]
  refine Finset.sum_le_sum fun F hF => ?_
  split_ifs with h
  swap
  · exact Nat.zero_le _
  have hB := hT.isB F hF
  have hsub := neg_subset q F
  refine (Set.ncard_pos ((hG.box_finite hT q hF).subset Set.inter_subset_left)).mpr
    ⟨∑ v ∈ neg q F, v, ⟨?_, ?_⟩, ?_⟩
  · exact L.sum_mem fun v hv => hG.mem v (hT.sub F hF (hsub hv))
  · intro v hv
    rw [co_sum_subset hB hsub]
    by_cases hn : v ∈ neg q F
    · exact .inr ⟨(Finset.mem_filter.mp hn).2, by simp [hn], by simp [hn]⟩
    · refine .inl ⟨lt_of_le_of_ne (not_lt.mp fun h' => hn (Finset.mem_filter.mpr ⟨hv, h'⟩))
        (hq F (hT.sub F hF) hB v hv).symm, by simp [hn], by simp [hn]⟩
  · change ht F _ = r
    rw [ht_eq, Finset.sum_congr rfl fun v _ => co_sum_subset hB hsub, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hsub, Finset.sum_const, h]
    simp

/-- The numerical consequences of a graded fan for the counting function of the dilates. -/
private lemma IsGraded.exists_hstar {A : Finset (Fin d → ℝ)} {T : Finset (Finset (Fin d → ℝ))}
    {L : AddSubgroup (Fin d → ℝ)} {D : ℕ → Set (Fin d → ℝ)} (hG : IsGraded A T L D)
    (hT : IsFan A T) (h0 : ((L : Set (Fin d → ℝ)) ∩ D 0).ncard = 1)
    (h1 : ((L : Set (Fin d → ℝ)) ∩ D 1).ncard = A.card + 1) :
    ∃ h g : ℕ → ℕ, (∀ t, ((L : Set (Fin d → ℝ)) ∩ D t).ncard =
        ∑ j ∈ Finset.range (d + 1), h j * (t + d - j).choose d) ∧
      Bounds d h g := by
  obtain ⟨q, _, hq⟩ := exists_gen A Set.univ isOpen_univ ⟨0, trivial⟩
  have hz : boxH L T q 0 = 1 := by
    rw [hG.count hT hq 0, Finset.sum_range_succ', Finset.sum_eq_zero fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hj; omega), mul_zero]] at h0
    simpa using h0
  refine ⟨boxH L T q, fanH T q, hG.count hT hq, fun j hj => hG.boxH_symm hT hq hj, hz, fun hd => ?_,
    hG.fanH_le_boxH hT hq, fun j hj => hT.fanH_symm hq hj, hT.fanH_zero hq,
    fun j hj => hT.fanH_pos hq hj, hT.key_ineq hq⟩
  have hA := hT.fanH_one hq hd
  rw [hG.count hT hq 1, ← Finset.sum_subset (Finset.range_subset_range.mpr
    (show 2 ≤ d + 1 by omega)) fun j hj' hj => by
      rw [Finset.mem_range] at hj hj'
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero],
    Finset.sum_range_succ, Finset.sum_range_one, hz, Nat.sub_zero, Nat.add_sub_cancel_left,
    Nat.choose_self, add_comm 1 d, Nat.choose_succ_self_right] at h1
  omega

/-- The numerical consequences of a gauge that is integral on a lattice and whose unit ball is
spanned by lattice points. -/
private lemma exists_hstar_of_gauge {L : AddSubgroup (Fin d → ℝ)} {ρ : (Fin d → ℝ) → ℝ}
    {A : Finset (Fin d → ℝ)} (hadd : ∀ x y, ρ (x + y) ≤ ρ x + ρ y)
    (hsmul : ∀ r : ℝ, 0 ≤ r → ∀ x, ρ (r • x) = r * ρ x)
    (hint : ∀ x ∈ L, ∃ n : ℕ, ρ x = n) (hA : ∀ x, x ∈ A ↔ x ∈ L ∧ ρ x = 1)
    (hspan : ∀ x, ∃ a : (Fin d → ℝ) → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v ≤ ρ x ∧
      ∑ v ∈ A, a v • v = x)
    (hfin : ∀ t : ℕ, ((L : Set (Fin d → ℝ)) ∩ {x | ρ x ≤ t}).Finite) :
    ∃ h g : ℕ → ℕ, (∀ t : ℕ, ((L : Set (Fin d → ℝ)) ∩ {x | ρ x ≤ t}).ncard =
        ∑ j ∈ Finset.range (d + 1), h j * (t + d - j).choose d) ∧
      Bounds d h g := by
  classical
  have h0 : ρ 0 = 0 := by simpa using hsmul 0 le_rfl 0
  have hsum : ∀ (S : Finset (Fin d → ℝ)) (a : (Fin d → ℝ) → ℝ), (∀ v ∈ S, 0 ≤ a v) → S ⊆ A →
      ρ (∑ v ∈ S, a v • v) ≤ ∑ v ∈ S, a v := by
    intro S a
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | insert v S hv ih =>
      intro ha hS
      rw [Finset.sum_insert hv, Finset.sum_insert hv]
      refine (hadd _ _).trans (add_le_add ?_ (ih (fun w hw => ha w (Finset.mem_insert_of_mem hw))
        ((Finset.subset_insert _ _).trans hS)))
      rw [hsmul _ (ha v (Finset.mem_insert_self _ _)),
        ((hA v).mp (hS (Finset.mem_insert_self _ _))).2, mul_one]
  have hcone : ∀ F ⊆ A, IsB F → ∀ x, (∀ v ∈ F, 0 ≤ co F x v) → ρ x ≤ ht F x := by
    intro F hF hB x hx
    have := hsum F (co F x) hx hF
    rwa [co_sum hB, ← ht_eq] at this
  obtain ⟨T, hT⟩ := exists_fan A (fun x => (hspan x).imp fun a h => ⟨h.1, h.2.2⟩)
    (fun F hF hB a ha hx => by
      exact ((hA a).mp ha).2.symm.le.trans (hcone F hF hB a hx))
  have heq : ∀ F ∈ T, ∀ x, (∀ v ∈ F, 0 ≤ co F x v) → ht F x = ρ x := by
    intro F hF x hx
    refine le_antisymm ?_ (hcone F (hT.sub F hF) (hT.isB F hF) x hx)
    obtain ⟨a, ha, hsa, hax⟩ := hspan x
    have h1 : ht F x = ∑ v ∈ A, a v * ht F v := by
      conv_lhs => rw [← hax]
      exact ell_sum F _ A a
    rw [h1]
    exact (Finset.sum_le_sum fun v hv =>
      mul_le_of_le_one_right (ha v hv) (hT.le_one F hF v hv)).trans hsa
  have hG : IsGraded A T L fun t => {x | ρ x ≤ t} :=
    { mem := fun a ha => ((hA a).mp ha).1
      integral := fun F hF x hx hpos => by
        rw [heq F hF x hpos]
        exact hint x hx
      dilate := fun F hF x _ hpos t => by
        rw [heq F hF x hpos]
        rfl
      finite := hfin }
  refine hG.exists_hstar hT ?_ ?_
  · have : (L : Set (Fin d → ℝ)) ∩ {x | ρ x ≤ (0 : ℕ)} = {0} := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Nat.cast_zero,
        Set.mem_singleton_iff]
      refine ⟨fun hx => ?_, fun hx => hx ▸ ⟨L.zero_mem, h0.le⟩⟩
      obtain ⟨a, ha, hsa, hax⟩ := hspan x
      have hz := (Finset.sum_eq_zero_iff_of_nonneg ha).mp
        (le_antisymm (hsa.trans hx.2) (Finset.sum_nonneg ha))
      rw [← hax]
      exact Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
    rw [this, Set.ncard_singleton]
  · have h0A : (0 : Fin d → ℝ) ∉ A := fun h => by
      have := ((hA 0).mp h).2
      rw [h0] at this
      exact zero_ne_one this
    have : (L : Set (Fin d → ℝ)) ∩ {x | ρ x ≤ (1 : ℕ)} = insert 0 (A : Set (Fin d → ℝ)) := by
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq, Nat.cast_one,
        Set.mem_insert_iff, hA]
      constructor
      · rintro ⟨hxL, hx⟩
        obtain ⟨n, hn⟩ := hint x hxL
        rw [hn] at hx
        have hn1 : n ≤ 1 := by exact_mod_cast hx
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
        · left
          obtain ⟨a, ha, hsa, hax⟩ := hspan x
          rw [hn, Nat.cast_zero] at hsa
          have hz := (Finset.sum_eq_zero_iff_of_nonneg ha).mp
            (le_antisymm hsa (Finset.sum_nonneg ha))
          rw [← hax]
          exact Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul]
        · exact .inr ⟨hxL, by rw [hn, Nat.cast_one]⟩
      · rintro (rfl | ⟨hxL, hx⟩)
        exacts [⟨L.zero_mem, h0.trans_le zero_le_one⟩, ⟨hxL, hx.le⟩]
    rw [this, Set.ncard_insert_of_notMem (by exact_mod_cast h0A) A.finite_toSet,
      Set.ncard_coe_finset]

end Fan
section Analysis

/-- The real polynomials `q_{d,j}` in `s = T ^ 2`: up to a power of `I` and of `T`, the value of
the symmetrized basis polynomial with indices `j` and `d - j` at `-1 / 2 + T * I`. -/
private def qq : ℕ → ℕ → ℝ → ℝ
  | 0, 0, _ => 1
  | 1, 0, _ => 2
  | 2, 0, s => 2 * s - 3 / 2
  | 2, 1, s => s + 1 / 4
  | 3, 0, s => 2 * s - 23 / 2
  | 3, 1, s => 2 * s + 1 / 2
  | 4, 0, s => 2 * s ^ 2 - 43 * s + 105 / 8
  | 4, 1, s => 2 * s ^ 2 - 7 * s - 15 / 8
  | 4, 2, s => s ^ 2 + 5 / 2 * s + 9 / 16
  | 5, 0, s => 2 * s ^ 2 - 115 * s + 1689 / 8
  | 5, 1, s => 2 * s ^ 2 - 35 * s - 71 / 8
  | 5, 2, s => 2 * s ^ 2 + 5 * s + 9 / 8
  | 6, 0, s => 2 * s ^ 3 - 505 / 2 * s ^ 2 + 12139 / 8 * s - 10395 / 32
  | 6, 1, s => 2 * s ^ 3 - 205 / 2 * s ^ 2 + 739 / 8 * s + 945 / 32
  | 6, 2, s => 2 * s ^ 3 - 25 / 2 * s ^ 2 - 341 / 8 * s - 315 / 32
  | 6, 3, s => s ^ 3 + 35 / 4 * s ^ 2 + 259 / 16 * s + 225 / 64
  | 7, 0, s => 2 * s ^ 3 - 973 / 2 * s ^ 2 + 57379 / 8 * s - 264207 / 32
  | 7, 1, s => 2 * s ^ 3 - 469 / 2 * s ^ 2 + 8659 / 8 * s + 9129 / 32
  | 7, 2, s => 2 * s ^ 3 - 133 / 2 * s ^ 2 - 1421 / 8 * s - 1287 / 32
  | 7, 3, s => 2 * s ^ 3 + 35 / 2 * s ^ 2 + 259 / 8 * s + 225 / 32
  | 8, 0, s => 2 * s ^ 4 - 854 * s ^ 3 + 104027 / 4 * s ^ 2 - 731043 / 8 * s + 2027025 / 128
  | 8, 1, s => 2 * s ^ 4 - 462 * s ^ 3 + 23667 / 4 * s ^ 2 - 21719 / 8 * s - 135135 / 128
  | 8, 2, s => 2 * s ^ 4 - 182 * s ^ 3 - 133 / 4 * s ^ 2 + 7821 / 8 * s + 31185 / 128
  | 8, 3, s => 2 * s ^ 4 - 14 * s ^ 3 - 973 / 4 * s ^ 2 - 4023 / 8 * s - 14175 / 128
  | 8, 4, s => s ^ 4 + 21 * s ^ 3 + 987 / 8 * s ^ 2 + 3229 / 16 * s + 11025 / 256
  | 9, 0, s => 2 * s ^ 4 - 1398 * s ^ 3 + 313467 / 4 * s ^ 2 - 5142611 / 8 * s + 71697105 / 128
  | 9, 1, s => 2 * s ^ 4 - 822 * s ^ 3 + 91707 / 4 * s ^ 2 - 471539 / 8 * s - 2071215 / 128
  | 9, 2, s => 2 * s ^ 4 - 390 * s ^ 3 + 10059 / 4 * s ^ 2 + 68245 / 8 * s + 252081 / 128
  | 9, 3, s => 2 * s ^ 4 - 102 * s ^ 3 - 4053 / 4 * s ^ 2 - 15419 / 8 * s - 53775 / 128
  | 9, 4, s => 2 * s ^ 4 + 42 * s ^ 3 + 987 / 4 * s ^ 2 + 3229 / 8 * s + 11025 / 128
  | _, _, _ => 0

private lemma pBasis_line {d j : ℕ} (hd : d ≤ 9) (hj : 2 * j ≤ d) (T : ℝ) :
    (pBasis d j).eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) =
      (-1) ^ (d / 2) * Complex.I ^ (d % 2) * (T : ℂ) ^ (d % 2) * (qq d j (T ^ 2) : ℂ) := by
  have hT : ((T : ℂ)) ^ 2 = -((T : ℂ) * Complex.I) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  rw [mul_assoc _ (_ ^ _) (_ ^ _), mul_comm (_ ^ _) ((T : ℂ) ^ _), ← mul_pow]
  suffices h : ∀ w s : ℂ, s = -w ^ 2 → ∀ r : ℝ, (r : ℂ) = s →
      (pBasis d j).eval (-(1 / 2 : ℂ) + w) = (-1) ^ (d / 2) * w ^ (d % 2) * (qq d j r : ℂ) from
    h _ _ hT _ (by push_cast; rfl)
  rintro w s rfl r hr
  have hj' : j ≤ 4 := by omega
  interval_cases d <;> interval_cases j <;> first
    | omega
    | (simp only [pBasis, bBasis, eval_mul, eval_one, eval_add, eval_X, eval_C,
        Finset.prod_range_succ, Finset.prod_range_zero, qq, Nat.reduceMul, Nat.reduceEqDiff,
        ite_true, ite_false, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub]
       push_cast
       try rw [hr]
       ring)

private lemma eval_line (d : ℕ) (hd : d ≤ 9) (h : ℕ → ℝ) (hsym : ∀ j ≤ d, h (d - j) = h j)
    (T : ℝ) :
    ∑ j ∈ Finset.range (d + 1), (h j : ℂ) *
        (bBasis d j).eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) =
      (-1) ^ (d / 2) * Complex.I ^ (d % 2) * (T : ℂ) ^ (d % 2) *
        ((∑ j ∈ Finset.range (d / 2 + 1), h j * qq d j (T ^ 2) : ℝ) : ℂ) := by
  have h1 : ∑ j ∈ Finset.range (d + 1), (h j : ℂ) *
      (bBasis d j).eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (d / 2 + 1), (h j : ℂ) *
        (pBasis d j).eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) := by
    have e : ∀ j, j ≤ d → d < 2 * j → h j = h (d - j) := fun j hj _ => by
      have := hsym (d - j) (Nat.sub_le _ _)
      rwa [Nat.sub_sub_self hj] at this
    clear hsym
    interval_cases d <;>
      simp (disch := norm_num) only [e, pBasis, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceEqDiff, ite_true,
        ite_false, eval_add] <;> ring
  rw [h1]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pBasis_line hd (by have := Finset.mem_range.mp hj; omega)]
  ring

/-- The linear programming step on the canonical line. -/
private lemma comb_nonneg {x₁ x₂ x₃ x₄ q₁ q₂ q₃ q₄ f₁ f₂ f₃ f₄ : ℝ} (hf : 0 < f₁) (hx₁ : 0 ≤ x₁)
    (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃) (hq₄ : 0 ≤ q₄)
    (h₂ : 0 ≤ f₁ * q₂ + f₂ * q₁) (h₃ : 0 ≤ f₁ * q₃ + f₃ * q₁) (h₄ : 0 ≤ f₁ * q₄ + f₄ * q₁)
    (hx : f₁ * x₁ ≤ f₂ * x₂ + f₃ * x₃ + f₄ * x₄) :
    0 ≤ x₁ * q₁ + x₂ * q₂ + x₃ * q₃ + x₄ * q₄ := by
  rcases le_total 0 q₁ with h | h
  · positivity
  · have e : f₁ * (x₁ * q₁ + x₂ * q₂ + x₃ * q₃ + x₄ * q₄) =
        x₂ * (f₁ * q₂ + f₂ * q₁) + x₃ * (f₁ * q₃ + f₃ * q₁) + x₄ * (f₁ * q₄ + f₄ * q₁) +
          -q₁ * (f₂ * x₂ + f₃ * x₃ + f₄ * x₄ - f₁ * x₁) := by ring
    refine nonneg_of_mul_nonneg_right (a := f₁) ?_ hf
    rw [e]
    have := mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hx)
    positivity

private lemma clspan_subset_of_real {E E' : ℂ[X]} {c K : ℂ} (hc : c ≠ 0) (e : ℕ)
    {φ ψ : ℝ → ℝ}
    (hE : ∀ T : ℝ, K * E.eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) =
      c * (T : ℂ) ^ e * (φ (T ^ 2) : ℂ))
    (hE' : ∀ T : ℝ, K * E'.eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) =
      c * (T : ℂ) ^ e * (ψ (T ^ 2) : ℂ)) (hK : K ≠ 0) (hψ : Continuous ψ)
    (hlarge : ∀ s, ∃ s' ≥ s, 0 < s' ∧ 0 < ψ s')
    (key : ∀ s ≥ 0, φ s = 0 → ∃ s' ≥ s, ψ s' ≤ 0) : clspan E ⊆ clspan E' := by
  have hne : E' ≠ 0 := by
    rintro rfl
    obtain ⟨s, _, hs, hs'⟩ := hlarge 0
    have := hE' (Real.sqrt s)
    rw [Real.sq_sqrt hs.le] at this
    simp [hc, hs'.ne', (Real.sqrt_pos.mpr hs).ne'] at this
  have hroot : ∀ T : ℝ, (T : ℂ) ^ e * (ψ (T ^ 2) : ℂ) = 0 →
      -(1 / 2 : ℂ) + (T : ℂ) * Complex.I ∈ {z | z ∈ E'.roots ∧ z ∈ canonicalLine} := by
    intro T hT
    refine ⟨(mem_roots hne).mpr ?_, by simp [canonicalLine]⟩
    have := hE' T
    rw [mul_assoc, hT, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hK
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro z ⟨hz, hzc⟩
  have hzT : z = -(1 / 2 : ℂ) + (z.im : ℂ) * Complex.I := by
    change z.re = -(1 / 2 : ℝ) at hzc
    apply Complex.ext <;> simp [hzc]
  have h0 : (z.im : ℂ) ^ e * (φ (z.im ^ 2) : ℂ) = 0 := by
    have := hE z.im
    rw [← hzT, (mem_roots'.mp hz).2.eq_zero, mul_zero, mul_assoc] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hc
  rcases mul_eq_zero.mp h0 with h | h
  · rw [hzT]
    exact subset_convexHull ℝ _ (hroot _ (by rw [h, zero_mul]))
  · obtain ⟨s₁, hs₁, hψ₁⟩ := key _ (sq_nonneg z.im) (by exact_mod_cast h)
    obtain ⟨s₂, hs₂, _, hψ₂⟩ := hlarge s₁
    obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc hs₂ hψ.continuousOn ⟨hψ₁, hψ₂.le⟩
    have hs0 : z.im ^ 2 ≤ s := hs₁.trans hs.1
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt ((sq_nonneg _).trans hs0)
    have hr₁ := hroot (Real.sqrt s) (by rw [hsq, hψs]; simp)
    have hr₂ := hroot (-Real.sqrt s) (by rw [neg_sq, hsq, hψs]; simp)
    have habs := abs_le.mp (Real.abs_le_sqrt hs0)
    set R := Real.sqrt s
    rcases (Real.sqrt_nonneg s).eq_or_lt with hR | hR
    · have : z.im = 0 := by
        change 0 = R at hR
        linarith [habs.1, habs.2]
      rw [hzT, this]
      change 0 = R at hR
      rw [← hR] at hr₁
      exact subset_convexHull ℝ _ hr₁
    · change 0 < R at hR
      have hcomb := convex_convexHull ℝ {z | z ∈ E'.roots ∧ z ∈ canonicalLine}
        (subset_convexHull ℝ _ hr₁) (subset_convexHull ℝ _ hr₂)
        (a := (R + z.im) / (2 * R)) (b := (R - z.im) / (2 * R))
        (div_nonneg (by linarith [habs.1]) (by linarith))
        (div_nonneg (by linarith [habs.2]) (by linarith)) (by field_simp; ring)
      change z ∈ convexHull ℝ {z | z ∈ E'.roots ∧ z ∈ canonicalLine}
      convert hcomb using 1
      conv_lhs => rw [hzT]
      have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      simp only [Complex.real_smul]
      push_cast
      field_simp
      ring

private lemma eval_bBasis_natCast {d j : ℕ} (hj : j ≤ d) (t : ℕ) :
    (bBasis d j).eval (t : ℂ) = (d.factorial : ℂ) * ((t + d - j).choose d : ℕ) := by
  have h := descPochhammer_eval_eq_descFactorial ℂ (t + d - j) d
  rw [descPochhammer_eval_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul] at h
  rw [← h, bBasis, eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_add, eval_X, eval_C, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- A polynomial with the values of a binomial sum is the corresponding combination of the basis
polynomials. -/
private lemma factorial_mul_eq {d : ℕ} {E : ℂ[X]} {h : ℕ → ℕ}
    (hE : ∀ t : ℕ, E.eval (t : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), h j * (t + d - j).choose d : ℕ) : ℂ)) :
    C (d.factorial : ℂ) * E = ∑ j ∈ Finset.range (d + 1), C (h j : ℂ) * bBasis d j := by
  refine eq_of_infinite_eval_eq _ _ ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono ?_)
  rintro _ ⟨t, rfl⟩
  change eval _ _ = eval _ _
  rw [eval_mul, eval_C, hE, eval_finsetSum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, eval_bBasis_natCast (by have := Finset.mem_range.mp hj; omega)]
  ring

/-- Every coefficient `h j` in the admissible range is at least one. -/
private lemma Bounds.excess_nonneg {d : ℕ} {h g : ℕ → ℕ} (H : Bounds d h g) {j : ℕ} (hj : j ≤ d) :
    (0 : ℝ) ≤ h j - 1 := by
  have : (1 : ℝ) ≤ h j := by exact_mod_cast (H.pos j hj).trans (H.le j)
  linarith

private lemma Bounds.cast_le {d : ℕ} {h g : ℕ → ℕ} (H : Bounds d h g) (j : ℕ) :
    (g j : ℝ) ≤ h j := by exact_mod_cast H.le j

/-- To the right of `r` where `∑ q_{d,j} ≤ 0` (or `r ≤ 0`), the weighted sum of correction terms
`∑ (h (j + 1) - 1) * qq d (j + 1) (r + u)` is nonnegative for all `u ≥ 0`. -/
private def Correction (d : ℕ) (h : ℕ → ℕ) : Prop :=
  ∃ r : ℝ, (r ≤ 0 ∨ ∑ j ∈ Finset.range (d / 2 + 1), qq d j r ≤ 0) ∧ ∀ u, 0 ≤ u →
    0 ≤ ∑ j ∈ Finset.range (d / 2), ((h (j + 1) : ℝ) - 1) * qq d (j + 1) (r + u)

private lemma Bounds.correction_low {d : ℕ} (hd : d ≤ 5) {h g : ℕ → ℕ} (H : Bounds d h g) :
    Correction d h := by
  have hx : ∀ j, j ≤ d → (0 : ℝ) ≤ h j - 1 := fun j hj => H.excess_nonneg hj
  interval_cases d
  · refine ⟨0, .inl le_rfl, fun u hu => ?_⟩
    simp
  · refine ⟨0, .inl le_rfl, fun u hu => ?_⟩
    simp
  · refine ⟨13 / 32, .inr ?_, fun u hu => ?_⟩
    · norm_num [Finset.sum_range_succ, qq]
    have q1 : 0 ≤ qq 2 1 (13 / 32 + u) := by
      simp only [qq]
      positivity
    simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact mul_nonneg (hx 1 (by norm_num)) q1
  · refine ⟨5 / 2, .inr ?_, fun u hu => ?_⟩
    · norm_num [Finset.sum_range_succ, qq]
    have q1 : 0 ≤ qq 3 1 (5 / 2 + u) := by
      simp only [qq]
      positivity
    simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    exact mul_nonneg (hx 1 (by norm_num)) q1
  · refine ⟨9, .inr ?_, fun u hu => ?_⟩
    · norm_num [Finset.sum_range_succ, qq]
    have q1 : 0 ≤ qq 4 1 (9 + u) := by
      simp only [qq]
      ring_nf
      positivity
    have q2 : 0 ≤ qq 4 2 (9 + u) := by
      simp only [qq]
      ring_nf
      positivity
    simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    linarith [mul_nonneg (hx 1 (by norm_num)) q1, mul_nonneg (hx 2 (by norm_num)) q2]
  · refine ⟨45 / 2, .inr ?_, fun u hu => ?_⟩
    · norm_num [Finset.sum_range_succ, qq]
    have q1 : 0 ≤ qq 5 1 (45 / 2 + u) := by
      simp only [qq]
      ring_nf
      positivity
    have q2 : 0 ≤ qq 5 2 (45 / 2 + u) := by
      simp only [qq]
      ring_nf
      positivity
    simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
    linarith [mul_nonneg (hx 1 (by norm_num)) q1, mul_nonneg (hx 2 (by norm_num)) q2]

private lemma Bounds.correction_six {h g : ℕ → ℕ} (H : Bounds 6 h g) : Correction 6 h := by
  refine ⟨46, .inr ?_, fun u hu => ?_⟩
  · norm_num [Finset.sum_range_succ, qq]
  have q2 : 0 ≤ qq 6 2 (46 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have q3 : 0 ≤ qq 6 3 (46 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c2 : 0 ≤ 5 * qq 6 2 (46 + u) + 11 * qq 6 1 (46 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c3 : 0 ≤ 5 * qq 6 3 (46 + u) + 9 * qq 6 1 (46 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have k := H.key (by norm_num)
  have s0 : g 6 = g 0 := H.gsymm 0 (by norm_num)
  have s1 : g 5 = g 1 := H.gsymm 1 (by norm_num)
  have s2 : g 4 = g 2 := H.gsymm 2 (by norm_num)
  have g0 := H.gzero
  have g1 := H.one (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.choose] at k
  have k' : 15 + 5 * h 1 ≤ 11 * g 2 + 9 * g 3 := by omega
  have k'' : (15 : ℝ) + 5 * h 1 ≤ 11 * g 2 + 9 * g 3 := by exact_mod_cast k'
  have := comb_nonneg (f₁ := 5) (f₂ := 11) (f₃ := 9) (f₄ := 0) (x₄ := 0) (q₄ := 0) (by norm_num)
    (H.excess_nonneg (j := 1) (by norm_num)) (H.excess_nonneg (j := 2) (by norm_num))
    (H.excess_nonneg (j := 3) (by norm_num)) le_rfl q2 q3 le_rfl c2 c3 (by norm_num)
    (by linarith [H.cast_le 2, H.cast_le 3])
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith

private lemma Bounds.correction_seven {h g : ℕ → ℕ} (H : Bounds 7 h g) : Correction 7 h := by
  refine ⟨84, .inr ?_, fun u hu => ?_⟩
  · norm_num [Finset.sum_range_succ, qq]
  have q2 : 0 ≤ qq 7 2 (84 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have q3 : 0 ≤ qq 7 3 (84 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c2 : 0 ≤ 15 * qq 7 2 (84 + u) + 15 * qq 7 1 (84 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c3 : 0 ≤ 15 * qq 7 3 (84 + u) + 35 * qq 7 1 (84 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have k := H.key (by norm_num)
  have s0 : g 7 = g 0 := H.gsymm 0 (by norm_num)
  have s1 : g 6 = g 1 := H.gsymm 1 (by norm_num)
  have s2 : g 5 = g 2 := H.gsymm 2 (by norm_num)
  have s3 : g 4 = g 3 := H.gsymm 3 (by norm_num)
  have g0 := H.gzero
  have g1 := H.one (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.choose] at k
  have k' : 35 + 15 * h 1 ≤ 15 * g 2 + 35 * g 3 := by omega
  have k'' : (35 : ℝ) + 15 * h 1 ≤ 15 * g 2 + 35 * g 3 := by exact_mod_cast k'
  have := comb_nonneg (f₁ := 15) (f₂ := 15) (f₃ := 35) (f₄ := 0) (x₄ := 0) (q₄ := 0) (by norm_num)
    (H.excess_nonneg (j := 1) (by norm_num)) (H.excess_nonneg (j := 2) (by norm_num))
    (H.excess_nonneg (j := 3) (by norm_num)) le_rfl q2 q3 le_rfl c2 c3 (by norm_num)
    (by linarith [H.cast_le 2, H.cast_le 3])
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith

private lemma Bounds.correction_eight {h g : ℕ → ℕ} (H : Bounds 8 h g) : Correction 8 h := by
  refine ⟨141, .inr ?_, fun u hu => ?_⟩
  · norm_num [Finset.sum_range_succ, qq]
  have q2 : 0 ≤ qq 8 2 (141 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have q3 : 0 ≤ qq 8 3 (141 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have q4 : 0 ≤ qq 8 4 (141 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c2 : 0 ≤ 35 * qq 8 2 (141 + u) + 15 * qq 8 1 (141 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c3 : 0 ≤ 35 * qq 8 3 (141 + u) + 55 * qq 8 1 (141 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c4 : 0 ≤ 35 * qq 8 4 (141 + u) + 35 * qq 8 1 (141 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have k := H.key (by norm_num)
  have s0 : g 8 = g 0 := H.gsymm 0 (by norm_num)
  have s1 : g 7 = g 1 := H.gsymm 1 (by norm_num)
  have s2 : g 6 = g 2 := H.gsymm 2 (by norm_num)
  have s3 : g 5 = g 3 := H.gsymm 3 (by norm_num)
  have g0 := H.gzero
  have g1 := H.one (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.choose] at k
  have k' : 70 + 35 * h 1 ≤ 15 * g 2 + 55 * g 3 + 35 * g 4 := by omega
  have k'' : (70 : ℝ) + 35 * h 1 ≤ 15 * g 2 + 55 * g 3 + 35 * g 4 := by exact_mod_cast k'
  have := comb_nonneg (f₁ := 35) (f₂ := 15) (f₃ := 55) (f₄ := 35) (by norm_num)
    (H.excess_nonneg (j := 1) (by norm_num)) (H.excess_nonneg (j := 2) (by norm_num))
    (H.excess_nonneg (j := 3) (by norm_num)) (H.excess_nonneg (j := 4) (by norm_num))
    q2 q3 q4 c2 c3 c4
    (by linarith [H.cast_le 2, H.cast_le 3, H.cast_le 4])
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith

private lemma Bounds.correction_nine {h g : ℕ → ℕ} (H : Bounds 9 h g) : Correction 9 h := by
  refine ⟨443 / 2, .inr ?_, fun u hu => ?_⟩
  · norm_num [Finset.sum_range_succ, qq]
  have q2 : 0 ≤ qq 9 2 (443 / 2 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have q3 : 0 ≤ qq 9 3 (443 / 2 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have q4 : 0 ≤ qq 9 4 (443 / 2 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c2 : 0 ≤ 70 * qq 9 2 (443 / 2 + u) + 7 * qq 9 1 (443 / 2 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c3 : 0 ≤ 70 * qq 9 3 (443 / 2 + u) + 75 * qq 9 1 (443 / 2 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have c4 : 0 ≤ 70 * qq 9 4 (443 / 2 + u) + 114 * qq 9 1 (443 / 2 + u) := by
    simp only [qq]
    ring_nf
    positivity
  have k := H.key (by norm_num)
  have s0 : g 9 = g 0 := H.gsymm 0 (by norm_num)
  have s1 : g 8 = g 1 := H.gsymm 1 (by norm_num)
  have s2 : g 7 = g 2 := H.gsymm 2 (by norm_num)
  have s3 : g 6 = g 3 := H.gsymm 3 (by norm_num)
  have s4 : g 5 = g 4 := H.gsymm 4 (by norm_num)
  have g0 := H.gzero
  have g1 := H.one (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.choose] at k
  have k' : 126 + 70 * h 1 ≤ 7 * g 2 + 75 * g 3 + 114 * g 4 := by omega
  have k'' : (126 : ℝ) + 70 * h 1 ≤ 7 * g 2 + 75 * g 3 + 114 * g 4 := by exact_mod_cast k'
  have := comb_nonneg (f₁ := 70) (f₂ := 7) (f₃ := 75) (f₄ := 114) (by norm_num)
    (H.excess_nonneg (j := 1) (by norm_num)) (H.excess_nonneg (j := 2) (by norm_num))
    (H.excess_nonneg (j := 3) (by norm_num)) (H.excess_nonneg (j := 4) (by norm_num))
    q2 q3 q4 c2 c3 c4
    (by linarith [H.cast_le 2, H.cast_le 3, H.cast_le 4])
  simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd]
  linarith

private lemma Bounds.correction {d : ℕ} (hd : d ≤ 9) {h g : ℕ → ℕ} (H : Bounds d h g) :
    Correction d h := by
  by_cases h5 : d ≤ 5
  · exact H.correction_low h5
  · obtain rfl | rfl | rfl | rfl : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
    exacts [H.correction_six, H.correction_seven, H.correction_eight, H.correction_nine]

private lemma exists_large (d : ℕ) (hd : d ≤ 9) (s : ℝ) :
    ∃ s' ≥ s, 0 < s' ∧ 0 < ∑ j ∈ Finset.range (d / 2 + 1), qq d j s' := by
  refine ⟨700 + max s 0, by linarith [le_max_left s 0], by positivity, ?_⟩
  have hu : 0 ≤ max s 0 := le_max_right s 0
  generalize max s 0 = u at hu
  interval_cases d <;>
    · simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, qq, Nat.reduceAdd]
      ring_nf
      positivity

/-- The analytic half: the inclusion of the spans from the numerical relations. -/
private lemma Bounds.clspan_subset {d : ℕ} (hd : d ≤ 9) {h g : ℕ → ℕ} (H : Bounds d h g)
    {E E' : ℂ[X]} (hE : ∀ t : ℕ, E.eval (t : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), h j * (t + d - j).choose d : ℕ) : ℂ))
    (hE' : ∀ t : ℕ, E'.eval (t : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), 1 * (t + d - j).choose d : ℕ) : ℂ)) :
    clspan E ⊆ clspan E' := by
  have line : ∀ {E : ℂ[X]} {h : ℕ → ℕ}, (∀ j ≤ d, h (d - j) = h j) → (∀ t : ℕ, E.eval (t : ℂ) =
      ((∑ j ∈ Finset.range (d + 1), h j * (t + d - j).choose d : ℕ) : ℂ)) → ∀ T : ℝ,
      (d.factorial : ℂ) * E.eval (-(1 / 2 : ℂ) + (T : ℂ) * Complex.I) =
        (-1) ^ (d / 2) * Complex.I ^ (d % 2) * (T : ℂ) ^ (d % 2) *
          ((∑ j ∈ Finset.range (d / 2 + 1), (h j : ℝ) * qq d j (T ^ 2) : ℝ) : ℂ) := by
    intro E h hs hE T
    rw [← eval_line d hd (fun j => (h j : ℝ)) (fun j hj => by rw [hs j hj]) T, ← eval_C_mul,
      factorial_mul_eq hE, eval_finsetSum]
    simp only [eval_mul, eval_C, Complex.ofReal_natCast]
  obtain ⟨r, hr, hcorr⟩ := H.correction hd
  refine clspan_subset_of_real (K := (d.factorial : ℂ)) (e := d % 2)
    (c := (-1) ^ (d / 2) * Complex.I ^ (d % 2))
    (φ := fun s => ∑ j ∈ Finset.range (d / 2 + 1), (h j : ℝ) * qq d j s)
    (ψ := fun s => ∑ j ∈ Finset.range (d / 2 + 1), qq d j s)
    (by simp) (line H.symm hE) (fun T => ?_) (by exact_mod_cast d.factorial_ne_zero) ?_
    (exists_large d hd) fun s hs hφ => ?_
  · simpa using line (h := fun _ => 1) (fun _ _ => rfl) hE' T
  · interval_cases d <;>
      · simp only [Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero, qq, Nat.reduceAdd]
        fun_prop
  · by_cases hrs : r ≤ s
    · refine ⟨s, le_rfl, ?_⟩
      have h1 := hcorr (s - r) (sub_nonneg.mpr hrs)
      rw [add_sub_cancel] at h1
      have h2 : ∑ j ∈ Finset.range (d / 2 + 1), (h j : ℝ) * qq d j s =
          ∑ j ∈ Finset.range (d / 2 + 1), qq d j s +
            ∑ j ∈ Finset.range (d / 2), ((h (j + 1) : ℝ) - 1) * qq d (j + 1) s := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', H.zero]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Nat.cast_one]
        ring
      linarith
    · rcases hr with hr | hr
      · exact absurd (hr.trans hs) hrs
      · exact ⟨r, (not_le.mp hrs).le, hr⟩

end Analysis
section Lattice

open scoped Pointwise

variable {d : ℕ}

/-- The lattice of integer points, as an additive subgroup of `ℝ ^ d`. -/
private def intLattice (d : ℕ) : AddSubgroup (Fin d → ℝ) :=
  (LatticePointEnumerator.stdLattice d).toAddSubgroup

private lemma mem_intLattice {x : Fin d → ℝ} :
    x ∈ intLattice d ↔ ∃ z : Fin d → ℤ, latticePointToReal z = x := by
  change x ∈ LatticePointEnumerator.stdLattice d ↔ _
  rw [LatticePointEnumerator.mem_stdLattice_iff, Classical.skolem]
  exact exists_congr fun z => funext_iff.symm

/-- The gauge of a reflexive lattice polytope (centred at its interior lattice point) is integral
on the lattice, and its unit ball is the convex hull of `{0}` and lattice points of gauge one. -/
private lemma exists_gauge {V : Finset (Fin d → ℤ)} (hP : IsReflexive (latticePolytope V)) :
    ∃ (ρ : (Fin d → ℝ) → ℝ) (A : Finset (Fin d → ℝ)), (∀ x y, ρ (x + y) ≤ ρ x + ρ y) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ x, ρ (r • x) = r * ρ x) ∧ (∀ x ∈ intLattice d, ∃ n : ℕ, ρ x = n) ∧
      (∀ x, x ∈ A ↔ x ∈ intLattice d ∧ ρ x = 1) ∧
      (∀ x, ∃ a : (Fin d → ℝ) → ℝ, (∀ v ∈ A, 0 ≤ a v) ∧ ∑ v ∈ A, a v ≤ ρ x ∧
        ∑ v ∈ A, a v • v = x) ∧
      (∀ t : ℕ, ((intLattice d : Set (Fin d → ℝ)) ∩ {x | ρ x ≤ t}).Finite) ∧
      ∀ t : ℕ, ehrhart (latticePolytope V) t =
        ((intLattice d : Set (Fin d → ℝ)) ∩ {x | ρ x ≤ t}).ncard := by
  classical
  obtain ⟨c, hc, hrefl⟩ := hP
  have hVP : ∀ v ∈ V, latticePointToReal v ∈ latticePolytope V := fun v hv =>
    subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have hmin : ∀ {S : Set (Fin d → ℝ)}, Convex ℝ S → (∀ v ∈ V, latticePointToReal v ∈ S) →
      latticePolytope V ⊆ S := by
    intro S hS h
    refine convexHull_min ?_ hS
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  have hconv : Convex ℝ (latticePolytope V) := convex_convexHull ℝ _
  have hcomp : IsCompact (latticePolytope V) := by
    rw [latticePolytope]
    exact (V.finite_toSet.image _).isCompact_convexHull ℝ
  generalize latticePolytope V = P at *
  set c' : Fin d → ℝ := latticePointToReal c with hc'
  have hcint : c' ∈ interior P := hc
  let Q : Set (Fin d → ℝ) := (fun x => c' + x) ⁻¹' P
  have hQconv : Convex ℝ Q := hconv.translate_preimage_right c'
  have hQcomp : IsCompact Q := (Homeomorph.addLeft c').isCompact_preimage.mpr hcomp
  have hQint : interior Q = (fun x => c' + x) ⁻¹' interior P :=
    ((Homeomorph.addLeft c').preimage_interior P).symm
  have hQ0 : Q ∈ nhds 0 := mem_interior_iff_mem_nhds.mp (by
    rw [hQint, Set.mem_preimage, add_zero]
    exact hcint)
  have habs : Absorbent ℝ Q := absorbent_nhds_zero hQ0
  have hvn : Bornology.IsVonNBounded ℝ Q :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr hQcomp.isBounded
  have hle1 : ∀ x, gauge Q x ≤ 1 ↔ c' + x ∈ P := fun x => by
    rw [gauge_le_one_iff_mem_closure hQconv hQ0, hQcomp.isClosed.closure_eq]
    rfl
  have hlt1 : ∀ x, gauge Q x < 1 ↔ c' + x ∈ interior P := fun x => by
    rw [gauge_lt_one_iff_mem_interior hQconv hQ0, hQint]
    rfl
  have hsm : ∀ r : ℝ, 0 ≤ r → ∀ x, gauge Q (r • x) = r * gauge Q x := fun r hr x => by
    rw [gauge_smul_of_nonneg hr, smul_eq_mul]
  have hz : ∀ x, gauge Q x ≤ 0 → x = 0 := fun x hx =>
    by_contra fun h => hx.not_gt ((gauge_pos habs hvn).mpr h)
  have hdil : ∀ t : ℕ, polytopeDilate t P = (t : ℝ) • P := fun t => by
    ext x
    exact exists_congr fun y => and_congr_right fun _ => eq_comm
  have hshift : ∀ t : ℕ, 1 ≤ t → ∀ x : Fin d → ℝ, (t : ℝ)⁻¹ • (x + (t : ℝ) • c') =
      c' + (t : ℝ)⁻¹ • x := fun t ht x => by
    have : (t : ℝ) ≠ 0 := by positivity
    rw [smul_add, inv_smul_smul₀ this, add_comm]
  have hmem : ∀ (t : ℕ) (x : Fin d → ℝ),
      x + (t : ℝ) • c' ∈ polytopeDilate t P ↔ gauge Q x ≤ t := by
    intro t x
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [Nat.cast_zero, zero_smul, add_zero]
      constructor
      · rintro ⟨y, _, rfl⟩
        have : (fun i => ((0 : ℕ) : ℝ) * y i) = 0 := by
          funext i
          simp
        rw [this, gauge_zero]
      · intro h
        exact ⟨c', interior_subset hcint, by
          funext i
          simp [hz x h]⟩
    · have ht0 : (0 : ℝ) < t := by positivity
      rw [hdil, Set.mem_smul_set_iff_inv_smul_mem₀ ht0.ne', hshift t ht, ← hle1,
        hsm _ (inv_nonneg.mpr ht0.le), inv_mul_le_iff₀ ht0, mul_one]
  have hmemint : ∀ (t : ℕ), 1 ≤ t → ∀ x : Fin d → ℝ, gauge Q x < t →
      x + (t : ℝ) • c' ∈ interior (polytopeDilate t P) := by
    intro t ht x hx
    have ht0 : (0 : ℝ) < t := by positivity
    rwa [hdil, interior_smul₀ ht0.ne', Set.mem_smul_set_iff_inv_smul_mem₀ ht0.ne', hshift t ht,
      ← hlt1, hsm _ (inv_nonneg.mpr ht0.le), inv_mul_lt_iff₀ ht0, mul_one]
  have hcast : ∀ (z : Fin d → ℤ) (t : ℕ), latticePointToReal (fun i => z i + t * c i) =
      latticePointToReal z + (t : ℝ) • c' := fun z t => by
    funext i
    simp [latticePointToReal, hc']
  have hint : ∀ x ∈ intLattice d, ∃ n : ℕ, gauge Q x = n := by
    intro x hx
    obtain ⟨z, rfl⟩ := mem_intLattice.mp hx
    refine ⟨⌈gauge Q (latticePointToReal z)⌉₊, le_antisymm (Nat.le_ceil _) ?_⟩
    by_contra! hlt
    set n := ⌈gauge Q (latticePointToReal z)⌉₊ with hn
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := (gauge_nonneg _).trans_lt hlt
      exact_mod_cast this
    have h1 := hmemint n hn1 _ hlt
    rw [← hcast] at h1
    obtain ⟨y, hy, hzy⟩ := (hrefl n hn1 _).mp h1
    have hyz : y = fun i => z i + ((n - 1 : ℕ) : ℤ) * c i := by
      funext i
      have := congrFun hzy i
      push_cast [Nat.cast_sub hn1]
      linarith
    have h2 : gauge Q (latticePointToReal z) ≤ (n - 1 : ℕ) := by
      rw [← hmem, ← hcast, ← hyz]
      exact hy
    have := Nat.ceil_le.mpr h2
    omega
  have hfin : ∀ t : ℕ, ((intLattice d : Set (Fin d → ℝ)) ∩ {x | gauge Q x ≤ t}).Finite := by
    intro t
    refine (LatticePointEnumerator.finite_latticePointSet d Q (t + 1) hQcomp.isBounded).subset ?_
    rintro x ⟨hxL, hx⟩
    change gauge Q x ≤ t at hx
    have ht0 : (0 : ℝ) < t + 1 := by positivity
    refine ⟨(Set.mem_smul_set_iff_inv_smul_mem₀ ht0.ne' _ _).mpr ((hle1 _).mp ?_), hxL⟩
    rw [hsm _ (inv_nonneg.mpr ht0.le), inv_mul_le_iff₀ ht0]
    linarith
  let A := (hfin 1).toFinset.filter fun x => gauge Q x = 1
  have hA : ∀ x, x ∈ A ↔ x ∈ intLattice d ∧ gauge Q x = 1 := by
    intro x
    simp only [A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_ofPred_eq, Nat.cast_one]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩⟩
  have hVL : ∀ v : Fin d → ℤ, latticePointToReal v ∈ intLattice d := fun v =>
    mem_intLattice.mpr ⟨v, rfl⟩
  have hhull : ∀ x, c' + x ∈ P → x ∈ convexHull ℝ ((insert 0 A : Finset _) : Set (Fin d → ℝ)) := by
    intro x hx
    have := hmin ((convex_convexHull ℝ ((insert 0 A : Finset _) : Set (Fin d → ℝ))
      ).translate_preimage_right (-c')) (fun v hv => ?_) hx
    · simpa using this
    refine subset_convexHull ℝ _ ?_
    have hu : -c' + latticePointToReal v ∈ intLattice d := add_mem (neg_mem (hVL c)) (hVL v)
    obtain ⟨n, hn⟩ := hint _ hu
    have h1 : gauge Q (-c' + latticePointToReal v) ≤ 1 := (hle1 _).mpr (by simpa using hVP v hv)
    have hn1 : n ≤ 1 := by
      rw [hn] at h1
      exact_mod_cast h1
    rw [Finset.mem_coe, Finset.mem_insert, hA]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn1 with rfl | rfl
    · exact .inl (hz _ (by simp [hn]))
    · exact .inr ⟨hu, by simp [hn]⟩
  refine ⟨gauge Q, A, gauge_add_le hQconv habs, hsm, hint, hA, fun x => ?_, hfin, fun t => ?_⟩
  · rcases (gauge_nonneg x : 0 ≤ gauge Q x).eq_or_lt with h0 | hpos
    · exact ⟨0, by simp, by simp [← h0], by simp [hz x h0.ge]⟩
    have h1 : c' + (gauge Q x)⁻¹ • x ∈ P := (hle1 _).mp (by
      rw [hsm _ (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
    obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp (hhull _ h1)
    have h0A : (0 : Fin d → ℝ) ∉ A := fun h => by simpa [gauge_zero] using ((hA 0).mp h).2
    rw [Finset.sum_insert h0A] at hw1 hwx
    rw [smul_zero, zero_add] at hwx
    refine ⟨fun v => gauge Q x * w v,
      fun v hv => mul_nonneg hpos.le (hw v (Finset.mem_insert_of_mem hv)), ?_, ?_⟩
    · rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hpos.le (by linarith [hw 0 (Finset.mem_insert_self _ _)])
    · simp only [mul_smul, ← Finset.smul_sum, hwx]
      exact smul_inv_smul₀ hpos.ne' x
  · have hinj : Function.Injective fun z : Fin d → ℤ => latticePointToReal z - (t : ℝ) • c' := by
      intro z z' h
      funext i
      have := congrFun (sub_left_inj.mp h) i
      exact Int.cast_injective this
    rw [ehrhart, ← Set.ncard_image_of_injective _ hinj]
    congr 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨sub_mem (hVL z) ?_, (hmem t _).mp (by rwa [sub_add_cancel])⟩
      rw [Nat.cast_smul_eq_nsmul]
      exact nsmul_mem (hVL c) t
    · rintro ⟨hxL, hx⟩
      obtain ⟨z, rfl⟩ := mem_intLattice.mp hxL
      refine ⟨fun i => z i + t * c i, ?_, ?_⟩
      · change latticePointToReal (fun i => z i + t * c i) ∈ polytopeDilate t P
        rw [hcast]
        exact (hmem t _).mpr hx
      · dsimp only
        rw [hcast, add_sub_cancel_right]

/-- For a set containing an integer point, the count through rational points is the count of the
integer points of the real dilate. -/
private lemma ordinaryEhrhartCount_eq (P : Set (Fin d → ℝ)) {c : Fin d → ℤ}
    (hc : latticePointToReal c ∈ P) (k : ℕ) :
    ordinaryEhrhartCount d {x : Fin d → ℚ | (fun i => (x i : ℝ)) ∈ P} k = ehrhart P k := by
  have hinj : Function.Injective fun (z : Fin d → ℤ) (i : Fin d) => (z i : ℚ) := fun z z' h =>
    funext fun i => Int.cast_injective (congrFun h i)
  rw [ehrhart, ← Set.ncard_image_of_injective _ hinj, ordinaryEhrhartCount]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, z, hz⟩
    refine ⟨z, ⟨fun i => (x i : ℝ), hx, funext fun i => ?_⟩, hz⟩
    have h : (z i : ℚ) = k * x i := congrFun hz i
    change ((z i : ℤ) : ℝ) = k * ((x i : ℚ) : ℝ)
    exact_mod_cast h
  · rintro ⟨z, ⟨y, hy, hzy⟩, rfl⟩
    refine ⟨?_, z, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hc' : (fun i => (c i : ℝ)) ∈ P := hc
      refine ⟨fun i => (c i : ℚ), by simpa using hc', funext fun i => ?_⟩
      have := congrFun hzy i
      simp only [Nat.cast_zero, zero_mul, Int.cast_eq_zero] at this
      simp [this]
    · have hk0 : (k : ℝ) ≠ 0 := by positivity
      refine ⟨fun i => (z i : ℚ) / k, ?_, funext fun i => ?_⟩
      · have : (fun i => (((z i : ℚ) / k : ℚ) : ℝ)) = y := funext fun i => by
          have := congrFun hzy i
          push_cast
          rw [this, mul_div_cancel_left₀ _ hk0]
        change (fun i => (((z i : ℚ) / k : ℚ) : ℝ)) ∈ P
        rwa [this]
      · have hk1 : (k : ℚ) ≠ 0 := by positivity
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_div_cancel₀ _ hk1

/-- The lattice points of the dilates of the simplex with all weights equal to one. -/
private lemma ehrhart_weightedSimplex_one (q : List ℕ) (hq : ∀ a ∈ q, a = 1) (t : ℕ) :
    ehrhart (weightedSimplex fun _ : Fin q.length => 1) t =
      ∑ j ∈ Finset.range (q.length + 1), (t + q.length - j).choose q.length := by
  have hget : q.get = fun _ => 1 := funext fun i => hq _ (List.get_mem q i)
  have hsum : q.sum = q.length := by
    rw [List.eq_replicate_of_mem hq]
    simp
  have hw : ∀ b ∈ Finset.range (q.length + 1), weightStatistic q b = b := by
    intro b hb
    have hb' := Finset.mem_range.mp hb
    rw [weightStatistic, List.sum_eq_zero, Nat.sub_zero]
    intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    rw [hq w hw, hsum, one_mul]
    exact Nat.div_eq_of_lt (by omega)
  have h := weightedSimplex_hStar_formula q fun a ha => (hq a ha).ge
  rw [IsHStarPolynomial, weightedSimplexList, hget, Fintype.card_fin, hStarFormula, hsum,
    Finset.sum_congr rfl fun b hb => by rw [hw b hb]] at h
  have h1 := congrArg (· * PowerSeries.mk fun n => ((q.length + n).choose q.length : ℤ)) h
  rw [mul_assoc, mul_comm (_ ^ _), PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one] at h1
  have h2 := congrArg (PowerSeries.coeff t) h1
  rw [PowerSeries.coeff_mk, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
    Finset.sum_mul, map_sum] at h2
  zify
  rw [h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs with h
  · rw [show q.length + (t - j) = t + q.length - j by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma latticePolytope_standard (d : ℕ) :
    latticePolytope (standardReflexiveSimplexVertices d) = weightedSimplex fun _ : Fin d => 1 := by
  rw [latticePolytope, weightedSimplex]
  congr 1
  have h1 : latticePointToReal (fun _ : Fin d => (-1 : ℤ)) = fun _ => -((1 : ℕ) : ℝ) := by
    funext i
    simp [latticePointToReal]
  have h2 : ∀ i : Fin d, latticePointToReal (Pi.single i 1) = Pi.single i (1 : ℝ) := by
    intro i
    funext j
    by_cases h : j = i
    · subst h
      simp [latticePointToReal]
    · simp [latticePointToReal, h]
  rw [standardReflexiveSimplexVertices, Finset.coe_insert, Set.image_insert_eq, h1,
    Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp, Set.union_singleton]
  congr 2
  exact funext h2

private lemma ehrhart_standard (d t : ℕ) :
    ehrhart (latticePolytope (standardReflexiveSimplexVertices d)) t =
      ∑ j ∈ Finset.range (d + 1), 1 * (t + d - j).choose d := by
  have h := ehrhart_weightedSimplex_one (List.replicate d 1)
    (fun a ha => List.eq_of_mem_replicate ha) t
  rw [List.length_replicate] at h
  simpa only [latticePolytope_standard, one_mul] using h

end Lattice

/-- **Ehrhart CL-spans of reflexive polytopes in dimension at most 9.** Let $d \le 9$, let
$P \subseteq \mathbb{R}^d$ be the convex hull of a finite set of integer points, and suppose
that $P$ is reflexive. Let $\Delta^d_{sr}$ be the standard reflexive simplex, with vertices
$e_1, \dots, e_d$ and $-(e_1 + \cdots + e_d)$. Let $E$ and $E'$ be complex polynomials such
that, for every natural number $k$, $E(k)$ is the number of integer points of $kP$ and $E'(k)$
is the number of integer points of $k\Delta^d_{sr}$. Then
$\operatorname{clspan} E \subseteq \operatorname{clspan} E'$.

Reflexivity is Hibi's interior-point characterization, up to a lattice translation, which does
not change the Ehrhart polynomial.

Source: Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*,
INTEGERS 25 (2025), Article A68, Proposition 4.
-/
public theorem clspan_ehrhart_subset_standardReflexiveSimplex {d : ℕ} (hd : d ≤ 9)
    (vertices : Finset (Fin d → ℤ)) (hP : IsReflexive (latticePolytope vertices))
    (E E' : Polynomial ℂ)
    (hE : EhrhartCounts vertices E) (hE' : EhrhartCounts (standardReflexiveSimplexVertices d) E') :
    clspan E ⊆ clspan E' := by
  obtain ⟨c, hc, -⟩ := id hP
  obtain ⟨ρ, A, hadd, hsmul, hint, hA, hspan, hfin, hcount⟩ := exists_gauge hP
  obtain ⟨h, g, hh, H⟩ := exists_hstar_of_gauge hadd hsmul hint hA hspan hfin
  have h0 : latticePointToReal (fun _ : Fin d => (-1 : ℤ)) ∈
      latticePolytope (standardReflexiveSimplexVertices d) :=
    subset_convexHull ℝ _ ⟨_, by simp [standardReflexiveSimplexVertices], rfl⟩
  refine H.clspan_subset hd (fun t => ?_) fun t => ?_
  · rw [hE t, ordinaryEhrhartCount_eq _ (interior_subset hc), hcount, hh]
  · rw [hE' t, ordinaryEhrhartCount_eq _ h0, ehrhart_standard]

end

end MetaMathlibExt
