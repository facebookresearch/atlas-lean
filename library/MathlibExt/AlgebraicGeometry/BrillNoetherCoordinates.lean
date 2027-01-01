/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.BrillNoetherResidual
import Mathlib.Tactic

@[expose] public noncomputable section

/-!
# Effective divisors as rank loci

On a smooth proper integral curve of positive genus with constant global functions and a point
condition, the section spaces cut out by effective lattices of degree `e` in a sufficiently positive
section space are exactly the subspaces of codimension `e` that satisfy a bound on a multiplication
rank. The file defines projection charts on such loci and their coordinate rings, reduces
`ShortSecant` to two dimension estimates, and evaluates sections at marked points.
-/

open CurveAdeles.IsAdelic.Internal (finite_ker_coker)

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

private theorem principal_mul (V : Submodule k K) (b : J) (x : Kˣ) (h : x.val ∈ V) :
    space hf (principal hf x * b) ≤ V * space hf b := by
  intro z hz
  have ht : (x⁻¹ : Kˣ).val * z ∈ space hf b := by
    intro y
    rw [← mul_assoc]; exact hz y
  exact (Units.mul_inv_cancel_left x z) ▸ Submodule.mul_mem_mul h ht

variable [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f]

-- Saturation of a nonzero space of rational sections by the auxiliary twist.
private theorem saturate (P : Condition hf) (hg : 0 < genus f) (m b : J)
    (hb : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b)
    (V : Submodule k K) (hV : V ≤ space hf m) (hV0 : V ≠ ⊥) :
    ∃ a : J, Below hf a m ∧ 0 ≤ deg hf a ∧ V ≤ space hf a ∧
      V * space hf b = space hf (a * b) := by
  classical
  let ok (a : J) := Below hf a m ∧ 0 ≤ deg hf a ∧ space hf (a * b) ≤ V * space hf b
  have exists_ok : ∃ n : ℕ, ∃ a : J, ok a ∧ (deg hf m - deg hf a).toNat = n := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    exact ⟨_, principal hf (Units.mk0 x hx0),
      ⟨hV hx, (deg_principal hf _).ge, principal_mul hf V b _ hx⟩, rfl⟩
  obtain ⟨a, ⟨ha, ha0, hmul⟩, hmin⟩ := Nat.find_spec exists_ok
  have hsat : V ≤ space hf a := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    let u := Units.mk0 x hx0
    let d := principal hf u
    obtain ⟨c, hc⟩ := exists_join hf a d
    have hd : deg hf d = 0 := deg_principal hf u
    have hcm := Join.below hf hc ha (show Below hf d m from hV hx)
    have hle := deg_mono hf hcm
    have hac := deg_mono hf hc.left
    have hc0 : ok c := by
      refine ⟨hcm, ha0.trans hac, ?_⟩
      rw [← Join.span hf P hg (Join.mul hf hc b) (by simp only [deg_product]; omega)]
      exact sup_le hmul (principal_mul hf V b u hx)
    have hle' := Nat.find_min' exists_ok (m := (deg hf m - deg hf c).toNat) ⟨c, hc0, rfl⟩
    rw [space_eq_of_below hf hc.left (by omega)]
    exact hc.right
  refine ⟨a, ha, ha0, hsat, le_antisymm ?_ hmul⟩
  exact Submodule.mul_le.mpr fun _ hx _ hy ↦ space_mul hf (hsat hx) hy

-- Multiplication-rank criterion under the stated degree bounds.
theorem hilbert_test (P : Condition hf) (hg : 0 < genus f) (m b : J) (e : ℕ)
    (hm : 3 * (genus f : ℤ) + e ≤ deg hf m)
    (hb : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b) (V : Submodule k K)
    (hV : V ≤ space hf m) (hd : finrank k V + e = finrank k (space hf m)) :
    finrank k (V * space hf b) + e ≤ finrank k (space hf (m * b)) ↔
      ∃ a : J, Below hf a m ∧ deg hf a = deg hf m - e ∧ V = space hf a := by
  have hdim := high hf P hg m (by omega)
  have hdim' := high hf P hg (m * b) (by rw [deg_product]; omega)
  rw [deg_product] at hdim'
  have hV0 : V ≠ ⊥ := by intro he; rw [he, finrank_bot] at hd; omega
  obtain ⟨a, ha, ha0, hsub, hprod⟩ := saturate hf P hg m b hb V hV hV0
  have hda := high hf P hg (a * b) (by rw [deg_product]; omega)
  rw [deg_product] at hda
  constructor
  · intro h
    rw [hprod] at h
    have := finite_space hf a
    have hle := Submodule.finrank_mono hsub
    have hpos : 0 < hZero hf a := by rw [← dim_space]; omega
    obtain ⟨c, hc, he, hz, -⟩ := effective_representative hf a hpos
    have hform := principalRank_formula hf c hc
    rw [hz, he, ← dim_space] at hform
    have hfull := high hf P hg a (by omega)
    exact ⟨a, ha, by omega, Submodule.eq_of_le_of_finrank_le hsub (by omega)⟩
  · rintro ⟨d, hd', hdeg, rfl⟩
    have hdb := high hf P hg (d * b) (by rw [deg_product]; omega)
    rw [deg_product] at hdb
    have := finite_space hf (d * b)
    have hm' : space hf d * space hf b ≤ space hf (d * b) :=
      Submodule.mul_le.mpr fun _ hx _ hy ↦ space_mul hf hx hy
    have := Submodule.finrank_mono hm'
    omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "A" => adeles O
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- A rational function congruent to a local generator along the effective lattice `d`.
private def Frame (s d : J) (z : K) : Prop := ∀ x, d.val.val x * (1 - s.inv.val x * z) ∈ O x

-- Testing membership after multiplication by a frame along a divisor.
private theorem frame_test {s d a : J} {z y : K} (ht : Frame hf s d z) (hy : y ∈ space hf a)
    (hz : z ∈ space hf s) :
    z * y ∈ space hf (s * a / d) ↔ y ∈ space hf (a / d) := by
  constructor
  · intro h x
    have h1 := mul_mem (ht x) (hy x)
    have h2 := h x
    change d.val.val x * (a.inv.val x * s.inv.val x) * (z * y) ∈ O x at h2
    change d.val.val x * a.inv.val x * y ∈ O x
    convert add_mem h1 h2 using 1
    ring
  · intro h
    rw [mul_div_assoc]
    exact space_mul hf hz h

variable [IsProperCurve f] [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f]
local notation "H" => isAdelic_localRings hf
local notation "T" => adelicMap (IsAdelic.finite_notMem H)
local notation "ι" => constants (IsAdelic.finite_notMem H)
local notation "B" => LinearMap.range (AlgHom.toLinearMap ι)

-- Surjectivity in the high-degree range of the residual dimension formula.
private theorem high_surj (P : Condition hf) (hg : 0 < genus f) (a : J)
    (ha : 2 * (genus f : ℤ) - 2 < deg hf a) : Function.Surjective (T a.val) := by
  obtain ⟨c, hc, hdual⟩ := residual hf P hg
  have h0 := hZero_neg hf (a := c / a) (by rw [deg_quotient, hc]; omega)
  rw [hdual] at h0
  have : Module.Finite k (obstruction hf a) := (finite_ker_coker (H) a).2
  have := Module.finrank_zero_iff.mp h0
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp this)

-- Interpolation modulo the effective lattice under the displayed degree condition.
private theorem interpolate (P : Condition hf) (hg : 0 < genus f) (s d : J) (hd : ContainsUnit hf d)
    (hs : 2 * (genus f : ℤ) - 2 < deg hf s - deg hf d) (w : ∀ x, O x) :
    ∃ z ∈ space hf s, ∀ x, d.val.val x * ((w x).val - s.inv.val x * z) ∈ O x := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨u, hu⟩ := high_surj hf P hg (s / d) (by rwa [deg_quotient])
    ((B).mkQ (s.val * integralAdele w))
  have hq : (B).mkQ (s.val * integralAdele w) =
      (B).mkQ ((s / d).val * integralAdele u) := hu.symm
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (B)).mp hq
  change (ι) z = s.val * integralAdele w - (s / d).val * integralAdele u at hz
  have eq (x : X) : s.inv.val x * z = (w x).val - d.inv.val x * (u x).val := by
    have e : z = s.val.val x * (w x).val - s.val.val x * d.inv.val x * (u x).val :=
      congrArg (fun t : A ↦ t.val x) hz
    rw [e, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, coord_inv, one_mul, one_mul]
  refine ⟨z, ?_, ?_⟩
  · intro x
    rw [eq, ← hv]
    exact sub_mem (w x).property (mul_mem (v x).property (u x).property)
  · intro x
    rw [eq, sub_sub_cancel, ← mul_assoc, mul_comm (d.val.val x), coord_inv, one_mul]
    exact (u x).property

-- A frame from a sufficiently positive series along the given effective lattice.
private theorem frame_exists (P : Condition hf) (hg : 0 < genus f) (s d : J)
    (hd : ContainsUnit hf d)
    (hs : 2 * (genus f : ℤ) - 2 < deg hf s - deg hf d) :
    ∃ z ∈ space hf s, Frame hf s d z := interpolate hf P hg s d hd hs 1

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- Multiplication by a nonzero function sends the section space to the space for the
-- corresponding principal translate.
private theorem scaled (u : Kˣ) (a : J) :
    (space hf a).map (LinearMap.mulLeft k u.val) = space hf (principal hf u * a) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩ x
    change (a.inv.val x * (u⁻¹ : Kˣ).val) * (u.val * y) ∈ O x
    rw [mul_assoc, Units.inv_mul_cancel_left]; exact hy x
  · intro hz
    refine ⟨(u⁻¹ : Kˣ).val * z, fun x ↦ ?_, Units.mul_inv_cancel_left u z⟩
    rw [← mul_assoc]; exact hz x

-- Lattice domination composes.
omit [IsProperCurve f] in
theorem below_trans {a b c : J} (h : Below hf a b) (h' : Below hf b c) : Below hf a c := by
  intro x
  have t := mul_mem (h' x) (h x)
  rwa [mul_assoc, ← mul_assoc (b.val.val x), mul_comm (b.val.val x), coord_inv, one_mul] at t

variable [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f]

-- Recovering lattice containment when the source has degree at least `3g`, for positive genus.
theorem below_of_section_le (P : Condition hf) (hg : 0 < genus f) {a b : J}
    (ha : 3 * (genus f : ℤ) ≤ deg hf a) (h : space hf a ≤ space hf b) : Below hf a b := by
  obtain ⟨c, hc⟩ := exists_join hf a b
  let d := a * b / c
  have hd : space hf a ≤ space hf d := le_trans (le_inf le_rfl h) (Join.inter hf hc)
  have := finite_space hf d
  have hi := Submodule.finrank_mono hd
  have hda := high hf P hg a (by omega)
  have hpos : 0 < hZero hf d := by rw [← dim_space]; omega
  obtain ⟨z, hz, hdeg, h0, -⟩ := effective_representative hf d hpos
  have hr := principalRank_formula hf z hz
  rw [hdeg, h0, ← dim_space] at hr
  have hdd := high hf P hg d (by omega)
  have hdc : deg hf d = deg hf a + deg hf b - deg hf c := by
    rw [show d = a * b / c from rfl, deg_quotient, deg_product]
  have := deg_mono hf hc.right
  exact below_trans hf hc.left (below_rev hf hc.right (by omega))

-- Identification of the multiplier space in the stated high-degree range.
private theorem mult_space (P : Condition hf) (hg : 0 < genus f) (a m : J)
    (ha : 3 * (genus f : ℤ) ≤ deg hf a) :
    (space hf m / space hf a) = space hf (m / a) := by
  ext z
  constructor
  · intro hz
    by_cases h : z = 0
    · rw [h]; exact zero_mem _
    let u := Units.mk0 z h
    have he : space hf (principal hf u * a) ≤ space hf m := by
      rw [← scaled]
      rintro _ ⟨y, hy, rfl⟩; exact hz y hy
    have hin := below_of_section_le hf P hg (by rw [deg_product, deg_principal]; omega) he
    intro x
    change a.val.val x * m.inv.val x * z ∈ O x
    rw [mul_comm (a.val.val x), mul_assoc, mul_comm (a.val.val x)]
    exact hin x
  · intro hz y hy
    simpa only [div_mul_cancel] using space_mul hf hz hy

-- The rank and codimension test for the effective-divisor model.
private def Hilbert (m b : J) (e : ℕ) (V : Submodule k K) : Prop :=
  V ≤ space hf m ∧ finrank k V + e = finrank k (space hf m) ∧
    finrank k (V * space hf b) + e ≤ finrank k (space hf (m * b))

-- Identification of the multiplication locus with effective representatives under the degree
-- bounds.
private theorem hilbert_iff (P : Condition hf) (hg : 0 < genus f) (m b : J) (e : ℕ)
    (hm : 3 * (genus f : ℤ) + e ≤ deg hf m)
    (hb : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b) (V : Submodule k K) :
    Hilbert hf m b e V ↔ ∃ d : J, ContainsUnit hf d ∧ deg hf d = e ∧ V = space hf (m / d) := by
  constructor
  · rintro ⟨hV, hd, ht⟩
    obtain ⟨a, ha, hda, rfl⟩ := (hilbert_test hf P hg m b e hm hb V hV hd).mp ht
    refine ⟨m / a, ⟨fun x ↦ ⟨_, ha x⟩, ?_⟩, by rw [deg_quotient]; omega, by rw [div_div_cancel]⟩
    exact Subtype.ext (funext fun _ ↦ mul_comm _ _)
  · rintro ⟨d, ⟨z, hz⟩, hd, rfl⟩
    have hle : Below hf (m / d) m := by
      intro x
      change m.inv.val x * (m.val.val x * d.inv.val x) ∈ O x
      rw [← mul_assoc, coord_inv, one_mul, ← hz]; exact (z x).property
    have hdim : finrank k (space hf (m / d)) + e = finrank k (space hf m) := by
      have h1 := high hf P hg (m / d) (by rw [deg_quotient]; omega)
      have h2 := high hf P hg m (by omega)
      rw [deg_quotient] at h1; omega
    exact ⟨space_mono hf hle, hdim,
      (hilbert_test hf P hg m b e hm hb _ (space_mono hf hle) hdim).mpr
        ⟨m / d, hle, by rw [deg_quotient, hd], rfl⟩⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

-- Evaluation by multiplication, modulo a fixed subspace.
def eval (U V : Submodule k F) (z : F) : U →ₗ[k] F ⧸ V :=
  V.mkQ ∘ₗ LinearMap.mulLeft k z ∘ₗ U.subtype

private theorem eval_nullity (U V W : Submodule k F) (z : F) (h : W ≤ U)
    (hw : ∀ x ∈ U, z * x ∈ V ↔ x ∈ W) [Module.Finite k U] :
    finrank k (eval U V z).range + finrank k W = finrank k U := by
  have he : (eval U V z).ker = W.comap U.subtype := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).trans (hw _ x.property)
  have hr := (eval U V z).finrank_range_add_finrank_ker
  rw [he, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at hr
  exact hr

private theorem eval_image (U V : Submodule k F) (z : F) :
    (eval U V z).range = (V ⊔ U.map (LinearMap.mulLeft k z)).map V.mkQ := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨z * t.val, Submodule.mem_sup_right (show z * t.val ∈ U.map (LinearMap.mulLeft k z) from
      ⟨_, t.property, rfl⟩), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [map_add, show V.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha, zero_add]
    rfl

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

omit [IsProperCurve f] in
private theorem sub {d : J} (hd : ContainsUnit hf d) (a : J) :
    space hf (a / d) ≤ space hf a := by
  obtain ⟨z, hz⟩ := hd
  apply space_mono hf
  intro x
  change a.inv.val x * (a.val.val x * d.inv.val x) ∈ O x
  rw [← mul_assoc, coord_inv, one_mul, ← hz]; exact (z x).property

omit [IsProperCurve f] in
private theorem mul_sub {a m : J} {z : K} (hz : z ∈ space hf (m / a)) :
    (space hf a).map (LinearMap.mulLeft k z) ≤ space hf m := by
  rintro _ ⟨x, hx, rfl⟩
  simpa only [div_mul_cancel, LinearMap.mulLeft_apply] using space_mul hf hz hx

variable [HasConstantGlobalSections f] [SmoothOfRelativeDimension 1 f]

-- Spanning the product series under the two degree bounds.
theorem full_mul (P : Condition hf) (hg : 0 < genus f) {m b : J}
    (hm : 3 * (genus f : ℤ) ≤ deg hf m)
    (hb : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b) :
    space hf m * space hf b = space hf (m * b) := by
  have hdim := high hf P hg m (by omega)
  have h0 : space hf m ≠ ⊥ := by intro he; rw [he, finrank_bot] at hdim; omega
  obtain ⟨a, ha, -, hs, he⟩ := saturate hf P hg m b hb (space hf m) le_rfl h0
  have hma := below_of_section_le hf P hg hm hs
  have hdeg := le_antisymm (deg_mono hf ha) (deg_mono hf hma)
  have hm' : Below hf (m * b) (a * b) := by
    intro x
    change (b.inv.val x * a.inv.val x) * (m.val.val x * b.val.val x) ∈ O x
    rw [mul_comm (b.inv.val x), mul_mul_mul_comm, coord_inv, mul_one]
    exact hma x
  rw [he]
  exact (space_eq_of_below hf hm' (by rw [deg_product, deg_product, hdeg])).symm

-- Surjectivity condition on a multiplication chart.
private def Chart (m b c : J) (V : Submodule k K) (z : K) : Prop :=
  z ∈ space hf (m / c) ∧ V * space hf b ⊔
    (space hf (c * b)).map (LinearMap.mulLeft k z) = space hf (m * b)

-- Existence of a multiplication chart at a point of the effective-divisor locus under the twist
-- bounds.
private theorem chart_exists (P : Condition hf) (hg : 0 < genus f) (m b c d : J)
    (hd : ContainsUnit hf d) (hde : 0 ≤ deg hf d) (hc : deg hf c = 2 * (genus f : ℤ) - 2)
    (hm : 4 * (genus f : ℤ) + deg hf d ≤ deg hf m)
    (hb : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b) :
    ∃ z, Chart hf m b c (space hf (m / d)) z := by
  obtain ⟨z, hz, hframe⟩ := frame_exists hf P hg (m / c) d hd (by rw [deg_quotient]; omega)
  refine ⟨z, hz, ?_⟩
  rw [full_mul hf P hg (by rw [deg_quotient]; omega) (by rw [deg_quotient]; omega),
    div_mul_eq_mul_div]
  let w := space hf (m * b / d)
  let u := space hf (c * b)
  let v := space hf (m * b)
  have hw : w ≤ v := sub hf hd _
  have hu : u.map (LinearMap.mulLeft k z) ≤ v :=
    mul_sub hf (a := c * b) (m := m * b) (by rw [mul_div_mul_right_eq_div]; exact hz)
  have := finite_space hf (c * b)
  have := finite_space hf (m * b)
  have he (x : K) (hx : x ∈ u) : z * x ∈ w ↔ x ∈ space hf (c * b / d) := by
    have ht := frame_test hf hframe hx hz
    rw [← mul_assoc, div_mul_cancel] at ht; exact ht
  have hr := eval_nullity u w _ z (sub hf hd _) he
  have hr' := eval_nullity v w _ 1 hw (by intro x _; rw [one_mul])
  have hu' := high hf P hg (c * b) (by rw [deg_product]; omega)
  have hv' := high hf P hg (m * b) (by rw [deg_product]; omega)
  have hc' := high hf P hg (c * b / d) (by rw [deg_quotient, deg_product]; omega)
  have hm' := high hf P hg (m * b / d) (by rw [deg_quotient, deg_product]; omega)
  rw [deg_quotient, deg_product] at hc' hm'
  rw [deg_product] at hu' hv'
  have hrank : finrank k (eval v w 1).range ≤ finrank k (eval u w z).range := by
    change (finrank k u : ℤ) = _ at hu'
    change (finrank k v : ℤ) = _ at hv'
    change (finrank k w : ℤ) = _ at hm'
    omega
  rw [eval_image, eval_image, LinearMap.mulLeft_one, Submodule.map_id, sup_eq_right.mpr hw] at hrank
  have : Module.Finite k (v.map w.mkQ) := by
    have hv : Module.Finite k v := finite_space hf _
    exact Module.Finite.map v w.mkQ
  have heq := Submodule.eq_of_le_of_finrank_le (Submodule.map_mono (f := w.mkQ)
    (sup_le hw hu)) hrank
  apply le_antisymm (sup_le hw hu)
  intro x hx
  have hx' : w.mkQ x ∈ (w ⊔ u.map (LinearMap.mulLeft k z)).map w.mkQ := by
    rw [heq]; exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyx⟩ := hx'
  have hxy : x - y ∈ w := (Submodule.Quotient.eq w).mp hyx.symm
  exact (sub_add_cancel x y) ▸ add_mem (Submodule.mem_sup_left hxy) hy

-- The membership test on the specified multiplication chart.
private theorem chart_test (P : Condition hf) (hg : 0 < genus f) (m b c d : J)
    (hde : 0 ≤ deg hf d) (hm : 4 * (genus f : ℤ) + deg hf d ≤ deg hf m)
    (hb : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b) {z : K}
    (hz : Chart hf m b c (space hf (m / d)) z) {x : K} (hx : x ∈ space hf c) :
    z * x ∈ space hf (m / d) ↔ x ∈ space hf (c / d) := by
  constructor
  · intro h
    rw [← show (m * b * c / d) / (m * b) = c / d by rw [div_right_comm, mul_div_cancel_left],
      ← mult_space hf P hg _ _ (by rw [deg_product]; omega)]
    intro y hy
    have hchart := hz.2
    rw [full_mul hf P hg (by rw [deg_quotient]; omega) (by rw [deg_quotient]; omega),
      div_mul_eq_mul_div] at hchart
    rw [← hchart] at hy
    obtain ⟨y₁, h₁, _, ⟨t, ht, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    rw [mul_add, LinearMap.mulLeft_apply, ← mul_assoc x z, mul_comm x z]
    refine add_mem ?_ ?_
    · simpa only [mul_comm c, div_mul_eq_mul_div] using space_mul hf hx h₁
    · simpa only [div_mul_eq_mul_div, mul_comm c b, ← mul_assoc] using space_mul hf h ht
  · intro h
    have he := space_mul hf hz.1 h
    rw [← mul_div_assoc, div_mul_cancel] at he
    exact he

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {F : Type u} [Field F] [Algebra k F]

-- The closed multiplication conditions on subspaces of codimension `e` in `M`.
def Divisors (M B : Submodule k F) (e : ℕ) : Set (Submodule k F) :=
  {V | V ≤ M ∧ finrank k V + e = finrank k M ∧ finrank k (V * B) + e ≤ finrank k (M * B)}

-- Subspaces in the divisor locus with multiplier dimension at least `r + 1`.
def SeriesLocus (M B : Submodule k F) (e r : ℕ) : Set (Submodule k F) :=
  {V | V ∈ Divisors M B e ∧ r + 1 ≤ finrank k (M / V)}

-- The spanning condition on `z`: the sum of `V * B` and the multiple of `N` by `z` is `M * B`.
def MultiplicationChart (M B N V : Submodule k F) (z : F) : Prop :=
  V * B ⊔ N.map (LinearMap.mulLeft k z) = M * B

-- Local charts with the sum of the evaluation rank and multiplier dimension equal to `e + 1`.
def LocalEvaluation (M B C N R : Submodule k F) (e : ℕ) : Prop :=
  ∀ V ∈ Divisors M B e,
    (∃ z ∈ R, MultiplicationChart M B N V z) ∧
    ∀ z ∈ R, MultiplicationChart M B N V z →
      finrank k (eval C V z).range + finrank k (M / V) = e + 1

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] [HasConstantGlobalSections f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- Parameters for the two large twists and residual differential.
structure Twists (e : ℕ) (m b c : J) : Prop where
  genus_pos : 0 < genus f
  very_positive : 4 * (genus f : ℤ) + e ≤ deg hf m
  pencil_bound : ((2 * genus f * e : ℕ) : ℤ) + 2 * (genus f : ℤ) ≤ deg hf m
  auxiliary : 2 * (genus f : ℤ) - 2 + deg hf m < deg hf b
  canonical : deg hf c = 2 * (genus f : ℤ) - 2
  dual : ∀ d : J, hZero hf (c / d) = finrank k (obstruction hf d)

variable [SmoothOfRelativeDimension 1 f]

private theorem twists (P : Condition hf) (hg : 0 < genus f) (e : ℕ) :
    ∃ m b c, Twists hf e m b c := by
  obtain ⟨c, hc, hdual⟩ := residual hf P hg
  have ht (n : ℕ) : deg hf (P.t⁻¹ ^ n) = n := by
    have h : ((isAdelic_localRings hf).degree P.t).toAdd = -1 := deg_t hf P
    simp [deg, h]
  let N := 2 * genus f * e
  refine ⟨P.t⁻¹ ^ (4 * genus f + e + N), P.t⁻¹ ^ (6 * genus f + e + N), c, hg,
    ?_, ?_, ?_, hc, hdual⟩ <;> simp only [ht] <;> unfold N <;> omega

variable {m b c d : (adeles (localRings hf))ˣ} {e : ℕ}

omit [SmoothOfRelativeDimension 1 f] in
private theorem dim_canonical (h : Twists hf e m b c) : finrank k (space hf c) = genus f := by
  have h1 := h.dual 1
  rw [div_one] at h1
  exact (dim_space hf c).trans (h1.trans (obstruction_dim hf))

private theorem mul_eq (P : Condition hf) (h : Twists hf e m b c) :
    space hf m * space hf b = space hf (m * b) := by
  have hm := h.very_positive
  exact full_mul hf P h.genus_pos (by omega) h.auxiliary

private theorem divisors_eq (P : Condition hf) (h : Twists hf e m b c) (V : Submodule k K) :
    V ∈ Divisors (space hf m) (space hf b) e ↔
      ∃ d : J, ContainsUnit hf d ∧ deg hf d = e ∧ V = space hf (m / d) := by
  have hm := h.very_positive
  change (V ≤ space hf m ∧ finrank k V + e = finrank k (space hf m) ∧
    finrank k (V * space hf b) + e ≤ finrank k (space hf m * space hf b)) ↔ _
  rw [mul_eq hf P h]
  exact hilbert_iff hf P h.genus_pos m b e (by omega) h.auxiliary V

private theorem multiplier_eq (P : Condition hf) (h : Twists hf e m b c) (hd : deg hf d = e)
    (a : J) : (space hf (m * a) / space hf (m / d)) = space hf (d * a) := by
  have hm := h.very_positive
  rw [mult_space hf P h.genus_pos _ _ (by rw [deg_quotient]; omega)]
  rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left, mul_comm]

-- Local evaluation for twists satisfying `Twists`.
theorem local_evaluation (P : Condition hf) (h : Twists hf e m b c) :
    LocalEvaluation (space hf m) (space hf b) (space hf c) (space hf (c * b))
      (space hf (m / c)) e := by
  intro V hV
  obtain ⟨a, ha, hd, rfl⟩ := (divisors_eq hf P h V).mp hV
  have hm := h.very_positive
  have hg := h.genus_pos
  have hchart := chart_exists hf P hg m b c a ha (by omega) h.canonical (by omega) h.auxiliary
  simp only [MultiplicationChart, mul_eq hf P h]
  refine ⟨hchart, fun z hz he ↦ ?_⟩
  have hker : (eval (space hf c) (space hf (m / a)) z).ker =
      (space hf (c / a)).comap (space hf c).subtype := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero _).trans (chart_test hf P hg m b c a (by omega)
      (by omega) h.auxiliary ⟨hz, he⟩ x.property)
  have hsub : space hf (c / a) ≤ space hf c := by
    obtain ⟨u, hu⟩ := ha
    apply space_mono hf
    intro x
    change c.inv.val x * (c.val.val x * a.inv.val x) ∈ O x
    rw [← mul_assoc, coord_inv, one_mul, ← hu]; exact (u x).property
  have := finite_space hf c
  have ht := (eval (space hf c) (space hf (m / a)) z).finrank_range_add_finrank_ker
  rw [hker, (Submodule.comapSubtypeEquivOfLe hsub).finrank_eq, dim_canonical hf h,
    dim_space, h.dual] at ht
  have hc := multiplier_eq hf P h hd 1
  rw [mul_one, mul_one] at hc
  have hr := rr hf a
  rw [hc, dim_space]
  omega

section Dimension

variable {E : Type u} [AddCommGroup E] [Module k E]

-- The graph chart with a fixed complementary subspace `D`. A point is the projection onto `D`
-- along a subspace in `Y`.
def Projections (Y : Set (Submodule k E)) (M D : Submodule k E) :=
  {p : M →ₗ[k] D | (∀ v : M, ∀ w : D, v.val = w.val → p v = w) ∧ p.ker.map M.subtype ∈ Y}

-- The affine coordinate algebra of the projection chart on the given set.
def chartRing (Y : Set (Submodule k E)) (M D : Submodule k E) :
    Subalgebra k (Projections Y M D → k) :=
  Algebra.adjoin k {g | ∃ x : M, ∃ l : D →ₗ[k] k, g = fun p ↦ l (p.val x)}

-- A lower bound on the Krull dimension of the chart ring.
def Large (Y : Set (Submodule k E)) (M D : Submodule k E) (n : ℕ) : Prop :=
  (n : WithBot ℕ∞) ≤ ringKrullDim (chartRing Y M D)

end Dimension

-- Incidence dimensions to be checked for the high-degree Grassmannian model.
def DimensionEstimates (P : Condition hf) : Prop :=
  ∀ e r : ℕ, 1 ≤ r → e ≤ genus f → (r + 1) ^ 2 ≤ genus f →
  ∀ m b c : J, Twists hf e m b c →
  let M := space hf m
  let B' := space hf b
  let H' := space hf (m * P.t)
  let Y := SeriesLocus M B' e r
  LocalEvaluation M B' (space hf c) (space hf (c * b)) (space hf (m / c)) e →
  Y.Nonempty → (∀ V ∈ Y, finrank k (M / V) = r + 1) →
  (∃ D : Submodule k K, D ≤ M ∧ finrank k D = e ∧ Large Y M D (e - r * (genus f - e + r))) ∧
  ((∀ V ∈ Y, finrank k (H' / V) = r) →
    ∀ (D : Submodule k K), D ≤ M → finrank k D = e → ∀ n, Large Y M D n → n ≤ 2 * r)

-- The short secant estimate from the two bounds in `DimensionEstimates`.
theorem secant_of_dimensions (P : Condition hf) (h : DimensionEstimates hf P) (q : ℕ) :
    ShortSecant hf P q := by
  intro e r hr _ he hg hne hfree
  obtain ⟨m, b, c, hT⟩ := twists hf P (by nlinarith : 0 < genus f) e
  let M := space hf m
  let Y := SeriesLocus M (space hf b) e r
  have hmult {a : J} (ha : deg hf a = e) : (M / space hf (m / a)) = space hf a := by
    have eq := multiplier_eq hf P hT ha 1
    rw [mul_one, mul_one] at eq; exact eq
  have hn : Y.Nonempty := by
    obtain ⟨a, ha, hd, hu⟩ := hne
    refine ⟨space hf (m / a), (divisors_eq hf P hT _).mpr ⟨a, ha, hd, rfl⟩, ?_⟩
    rw [hmult hd, dim_space]
    have := principalRank_formula hf a ha
    omega
  have hfam (V : Submodule k K) (hV : V ∈ Y) : finrank k (M / V) = r + 1 ∧
      finrank k (space hf (m * P.t) / V) = r := by
    obtain ⟨a, ha, hd, rfl⟩ := (divisors_eq hf P hT V).mp hV.1
    have hu : r + 1 ≤ finrank k (M / space hf (m / a)) := hV.2
    rw [hmult hd, dim_space] at hu
    have := principalRank_formula hf a ha
    obtain ⟨h₁, h₂⟩ := hfree a ha hd (by omega)
    rw [hmult hd, multiplier_eq hf P hT hd P.t, dim_space, dim_space]
    exact ⟨by omega, h₂⟩
  obtain ⟨⟨D, hD, hd, hlarge⟩, hbound⟩ := h e r hr he hg m b c hT (local_evaluation hf P hT) hn
    (fun V hV ↦ (hfam V hV).1)
  have := hbound (fun V hV ↦ (hfam V hV).2) D hD hd _ hlarge
  omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "O" => localRings hf
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- Points with nonfield stalks.
abbrev Ordinary (X : Scheme.{u}) := {x : X // ¬ IsField (X.presheaf.stalk x)}

-- Evaluation after division by the given local generator.
def value {x : X} (p : Mark hf x) (a : J) : space hf a →ₗ[k] k :=
  p.residue.toLinearMap ∘ₗ ((LinearMap.mulLeft k (a.inv.val x)) ∘ₗ
    (space hf a).subtype).codRestrict (O x).toSubmodule (fun z ↦ z.property x)

-- Evaluation is the residue of the scaled rational function.
theorem value_apply {x : X} (p : Mark hf x) (a : J) (z : space hf a) :
    value hf p a z = p.residue ⟨_, z.property x⟩ := rfl

-- Vanishing is the extra lattice condition at the marked point.
theorem value_zero {x : X} (p : Mark hf x) (a : J) (z : space hf a) :
    value hf p a z = 0 ↔ z.val ∈ space hf (a * p.t) := by
  rw [value_apply, p.vanishes]
  have h₁ (y : X) : (p.c y).val * p.t.inv.val y = 1 := by
    have h : (p.c y).val = p.t.val.val y := congrArg (fun t ↦ t.val y) p.integral.symm
    rw [h, mul_comm, coord_inv]
  constructor
  · rintro ⟨w, hw⟩ y
    change (p.t.inv.val y * a.inv.val y) * z.val ∈ O y
    rw [mul_assoc]
    by_cases he : y = x
    · subst y
      have hz : a.inv.val x * z.val = (p.c x).val * w.val := congrArg Subtype.val hw
      rw [hz, ← mul_assoc, mul_comm (p.t.inv.val x), h₁, one_mul]; exact w.property
    · have h := h₁ y
      rw [p.away y he, Subalgebra.coe_one, one_mul] at h
      rw [h, one_mul]; exact z.property y
  · intro hz
    have h : p.t.inv.val x * (a.inv.val x * z.val) ∈ O x := by
      rw [← mul_assoc]; exact hz x
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    change a.inv.val x * z.val = (p.c x).val * (p.t.inv.val x * (a.inv.val x * z.val))
    rw [← mul_assoc, h₁, one_mul]

-- Products of rational functions have the product of the two evaluations.
theorem value_mul {x : X} (p : Mark hf x) (a b : J) (z : space hf a) (w : space hf b) :
    value hf p (a * b) ⟨z.val * w.val, space_mul hf z.property w.property⟩ =
      value hf p a z * value hf p b w := by
  rw [value_apply, value_apply, value_apply, ← map_mul]
  apply congrArg p.residue
  apply Subtype.ext
  change (b.inv.val x * a.inv.val x) * (z.val * w.val) =
    (a.inv.val x * z.val) * (b.inv.val x * w.val)
  rw [mul_comm (b.inv.val x), mul_mul_mul_comm]

variable [IsProperCurve f]

include f in
omit [Algebra k X.functionField] in
-- Infinitely many points with nonfield stalks on a proper integral curve.
theorem ordinary_infinite : Infinite (Ordinary X) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hne : ¬ Subsingleton X := by
    intro h
    have hh := topologicalKrullDim_zero_of_discreteTopology X
    rw [IsProperCurve.topologicalKrullDim_eq_one f] at hh
    exact absurd hh (by decide)
  have hc : (closedPoints X).Infinite := by
    intro h
    have := JacobsonSpace.discreteTopology h
    have hh := topologicalKrullDim_zero_of_discreteTopology X
    rw [IsProperCurve.topologicalKrullDim_eq_one f] at hh
    exact absurd hh (by decide)
  change Infinite ↥{x : X | ¬ IsField (X.presheaf.stalk x)}
  apply Set.infinite_coe_iff.mpr
  refine Set.Infinite.mono ?_ hc
  intro x hx h
  let := h.toField
  have hsub : Subsingleton (Spec (X.presheaf.stalk x)) := by
    refine ⟨fun p q ↦ PrimeSpectrum.ext ?_⟩
    exact ((Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top).trans
      ((Ideal.eq_bot_or_top _).resolve_right q.isPrime.ne_top).symm
  have hr : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact genericPoint_specializes _
  obtain ⟨y, hy⟩ := hr
  rw [Subsingleton.elim y (IsLocalRing.closedPoint _), Scheme.fromSpecStalk_closedPoint] at hy
  have hcl := (mem_closedPoints_iff.mp hx).closure_eq
  rw [hy, genericPoint_closure] at hcl
  have hall (y : X) : y = genericPoint X := by
    change y ∈ ({genericPoint X} : Set X)
    rw [← hcl]; exact Set.mem_univ y
  exact hne ⟨fun y z ↦ (hall y).trans (hall z).symm⟩

-- Finiteness of the vanishing set for a nonzero section, with the specified marks.
theorem value_finite (p : ∀ x : Ordinary X, Mark hf x.val) (a : J) (z : space hf a)
    (hz : z.val ≠ 0) : {x | value hf (p x) a z = 0}.Finite := by
  let u := a.val * constants (isAdelic_localRings hf).finite_notMem z.val⁻¹
  have hs := (mem_adeles.mp u.property).preimage
    (show Set.InjOn (Subtype.val : Ordinary X → X) _ from Subtype.val_injective.injOn)
  refine hs.subset fun x hx hu ↦ ?_
  have he : (⟨_, z.property x.val⟩ : O x.val) * ⟨_, hu⟩ = 1 := by
    refine Subtype.ext ?_
    change a.inv.val x.val * z.val * (a.val.val x.val * z.val⁻¹) = 1
    rw [mul_mul_mul_comm, coord_inv, one_mul, mul_inv_cancel₀ hz]
  have h := congrArg (p x).residue he
  rw [map_mul, map_one, ← value_apply, hx, zero_mul] at h
  exact zero_ne_one h

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
