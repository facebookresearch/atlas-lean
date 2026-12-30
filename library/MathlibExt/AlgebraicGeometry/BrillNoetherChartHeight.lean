/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import MathlibExt.AlgebraicGeometry.BrillNoetherCoordinates
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic

@[expose] public noncomputable section

/-!
# Height of the effective-divisor charts

Moving one point condition at a time gives chains of primes at the evaluation points of a projection
chart. For twists satisfying `Twists` on a smooth proper integral curve over an algebraically closed
field, every evaluation point of a chart of the locus of effective divisors of degree `e` has height
at least `e`.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u
variable {k E : Type u} [Field k] [AddCommGroup E] [Module k E]
  {M D U : Submodule k E}

section Kernel

variable {G : Type u} [AddCommGroup G] [Module k G]

-- The kernel of a linear map from a subspace, viewed in the ambient space.
def plane (p : M →ₗ[k] G) : Submodule k E := p.ker.map M.subtype

-- Kernel membership after inclusion into the ambient module.
theorem mem_plane (p : M →ₗ[k] G) (x : M) : x.val ∈ plane p ↔ p x = 0 := by
  constructor
  · rintro ⟨y, hy, he⟩
    have e : y = x := Subtype.ext he
    exact e ▸ LinearMap.mem_ker.mp hy
  · intro h
    exact ⟨x, h, rfl⟩

end Kernel

-- Split projection onto `D` inside `M`.
def SplitsOn (p : M →ₗ[k] D) : Prop := ∀ v : M, ∀ w : D, v.val = w.val → p v = w

-- Subtracting the projection gives a vector in its kernel.
theorem remainder_mem (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p) (v : M) :
    v.val - (p v).val ∈ plane p := by
  let w : M := ⟨_, hD (p v).property⟩
  exact (mem_plane p (v - w)).mpr (by rw [map_sub, hp w (p v) rfl, sub_self])

-- The remainder in the specified subspace `U`.
private def remMap (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p) (hU : plane p ≤ U) : M →ₗ[k] U :=
  (M.subtype - D.subtype ∘ₗ p).codRestrict U (fun v ↦ hU (remainder_mem hD p hp v))

private theorem rem_val (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p)
    (hU : plane p ≤ U) (v : M) :
    (remMap hD p hp hU v).val = v.val - (p v).val := rfl

-- A vector in the complement and in `U` with nonzero value under `φ`.
private theorem pivot_exists (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p) (hu : U ≤ M)
    (φ : U →ₗ[k] k) (he : plane p = plane φ) (hne : U ≠ plane p) :
    ∃ z : U, ∃ d : D, z.val = d.val ∧ φ z ≠ 0 := by
  have hv : plane p ≤ U := by
    rw [he]
    rintro _ ⟨w, _, rfl⟩
    exact w.property
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp
    (show ¬ (U : Set E) ⊆ plane p from fun h ↦ hne (le_antisymm h hv))
  let v : M := ⟨x, hu hx⟩
  have hr := remainder_mem hD p hp v
  have hz : (p v).val ∈ U := by
    have hx' : v.val ∈ U := hx
    simpa only [sub_sub_cancel] using U.sub_mem hx' (hv hr)
  refine ⟨⟨_, hz⟩, p v, rfl, fun h ↦ hx' ?_⟩
  have hd : (p v).val ∈ plane p := by
    rw [he]; exact (mem_plane φ ⟨_, hz⟩).mpr h
  change v.val ∈ plane p
  simpa only [sub_add_cancel] using (plane p).add_mem hr hd

-- Rank-one change of a projection when just one point condition varies.
private def tilt (p : M →ₗ[k] D) (r : M →ₗ[k] U) (z : U) (d : D) (ψ : U →ₗ[k] k) : M →ₗ[k] D :=
  p + ((ψ z)⁻¹ • (ψ ∘ₗ r)).smulRight d

private theorem tilt_apply (p : M →ₗ[k] D) (r : M →ₗ[k] U) (z : U) (d : D)
    (ψ : U →ₗ[k] k) (v : M) :
    tilt p r z d ψ v = p v + (ψ (r v) / ψ z) • d := by
  simp [tilt, div_eq_mul_inv, mul_comm]

-- Splitting of the perturbed projection under the stated normalization.
private theorem tilt_splits (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p)
    (hU : plane p ≤ U) (z : U) (d : D) (ψ : U →ₗ[k] k) :
    SplitsOn (tilt p (remMap hD p hp hU) z d ψ) := by
  intro v w hv
  have he : remMap hD p hp hU v = 0 := by
    apply Subtype.ext
    rw [rem_val, hp v w hv, hv, sub_self]; rfl
  rw [tilt_apply, he, map_zero, zero_div, zero_smul, add_zero, hp v w hv]

-- The rank-one formula recovers the starting projection at the starting functional.
private theorem tilt_at_origin (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p)
    (hU : plane p ≤ U) (z : U) (d : D) (φ : U →ₗ[k] k) (he : plane p = plane φ) :
    tilt p (remMap hD p hp hU) z d φ = p := by
  ext v
  have hr : φ (remMap hD p hp hU v) = 0 := by
    apply (mem_plane φ _).mp
    rw [← he, rem_val]; exact remainder_mem hD p hp v
  rw [tilt_apply, hr, zero_div, zero_smul, add_zero]

-- Identification of the perturbed kernel with the prescribed hyperplane.
private theorem tilt_plane (hD : D ≤ M) (p : M →ₗ[k] D) (hp : SplitsOn p)
    (hU : plane p ≤ U) (hu : U ≤ M) (z : U) (d : D) (hd : z.val = d.val)
    (φ : U →ₗ[k] k) (he : plane p = plane φ) (hφ : φ z ≠ 0)
    (ψ : U →ₗ[k] k) (hψ : ψ z ≠ 0) :
    plane (tilt p (remMap hD p hp hU) z d ψ) = plane ψ := by
  let r := remMap hD p hp hU
  let q := tilt p r z d ψ
  have hv (v : M) (α : k) (ha : p v = α • d) :
      (r v + α • z).val = v.val := by
    change (r v).val + α • z.val = v.val
    rw [show (r v).val = v.val - (p v).val from rfl, ha, hd]
    exact sub_add_cancel _ _
  apply le_antisymm
  · rintro _ ⟨v, h, rfl⟩
    let t := ψ (r v) / ψ z
    have hq : q v = 0 := h
    have ha : p v = (-t) • d := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ((tilt_apply p r z d ψ v).symm.trans hq)
    refine ⟨r v + (-t) • z, ?_, hv v _ ha⟩
    change ψ (r v + (-t) • z) = 0
    rw [map_add, map_smul, smul_eq_mul, neg_mul,
      show t * ψ z = ψ (r v) from div_mul_cancel₀ _ hψ, add_neg_cancel]
  · rintro _ ⟨w, h, rfl⟩
    let v : M := ⟨w.val, hu w.property⟩
    let z' : M := ⟨z.val, hu z.property⟩
    let α := φ w / φ z
    have hα : φ (w - α • z) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, show α * φ z = φ w from div_mul_cancel₀ _ hφ, sub_self]
    have h0 : p (v - α • z') = 0 := by
      apply (mem_plane p _).mp
      rw [he]; exact (mem_plane φ (w - α • z)).mpr hα
    have ha : p v = α • d := by
      rw [map_sub, map_smul, hp z' d hd] at h0
      exact sub_eq_zero.mp h0
    have eq : r v + α • z = w := Subtype.ext (hv v α ha)
    have h1 : ψ (r v) / ψ z = -α := by
      have h2 : ψ (r v + α • z) = 0 := eq.symm ▸ (show ψ w = 0 from h)
      rw [map_add, map_smul, smul_eq_mul] at h2
      rw [div_eq_iff hψ, neg_mul]; exact eq_neg_of_add_eq_zero_left h2
    refine ⟨v, ?_, rfl⟩
    change q v = 0
    rw [show q v = _ from tilt_apply p r z d ψ v, ha, h1, neg_smul, add_neg_cancel]

section Vary

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)}
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))
  (pts : ∀ y : Ordinary X, Mark hf y.val)

local notation "J" => (adeles (localRings hf))ˣ
local notation "K" => X.functionField

private def ratioAlgebra {Z : Type u} (S : Set (Ordinary X)) (q : Ordinary X → Z) :
    Subalgebra k (Z → k) where
  carrier := {g | ∃ (a : J) (u v : space hf a), ∀ y ∈ S,
    value hf (pts y) a v ≠ 0 ∧ g (q y) * value hf (pts y) a v = value hf (pts y) a u}
  algebraMap_mem' c := by
    let v : space hf 1 := ⟨1, fun x ↦ by change (1 : K) * 1 ∈ localRings hf x; simp⟩
    refine ⟨1, c • v, v, fun y _ ↦ ⟨?_, ?_⟩⟩
    · have he : value hf (pts y) 1 v = 1 := by
        rw [value_apply, ← (pts y).residue.map_one]
        exact congrArg (pts y).residue (Subtype.ext (one_mul (1 : K)))
      rw [he]; exact one_ne_zero
    · change c * _ = _
      rw [map_smul, smul_eq_mul]
  add_mem' := by
    rintro g h ⟨a, u, v, ha⟩ ⟨b, s, t, hb⟩
    let w : space hf (a * b) := ⟨u.val * t.val, space_mul hf u.property t.property⟩
    let w' : space hf (a * b) := ⟨v.val * s.val, space_mul hf v.property s.property⟩
    refine ⟨a * b, w + w', ⟨_, space_mul hf v.property t.property⟩, fun y hy ↦ ?_⟩
    obtain ⟨hv, hu⟩ := ha y hy
    obtain ⟨ht, hs⟩ := hb y hy
    dsimp only [w, w']
    rw [map_add, value_mul, value_mul, value_mul, Pi.add_apply, ← hu, ← hs]
    exact ⟨mul_ne_zero hv ht, by ring⟩
  mul_mem' := by
    rintro g h ⟨a, u, v, ha⟩ ⟨b, s, t, hb⟩
    refine ⟨a * b, ⟨_, space_mul hf u.property s.property⟩,
      ⟨_, space_mul hf v.property t.property⟩, fun y hy ↦ ?_⟩
    obtain ⟨hv, hu⟩ := ha y hy
    obtain ⟨ht, hs⟩ := hb y hy
    rw [value_mul, value_mul, Pi.mul_apply, ← hu, ← hs]
    exact ⟨mul_ne_zero hv ht, by ring⟩

variable [IsProperCurve f]

private theorem tilted_open {Y : Set (Submodule k K)} {L B : Submodule k K} {a : J}
    (p : Projections Y L B) (r : L →ₗ[k] space hf a) (z : space hf a) (d : B)
    (q : Ordinary X → Projections Y L B)
    (h : ∀ y, value hf (pts y) a z ≠ 0 →
      (q y).val = tilt p.val r z d (value hf (pts y) a))
    (x : Ordinary X) (hx : value hf (pts x) a z ≠ 0) (ho : q x = p)
    (g : chartRing Y L B) (hg : g.val p ≠ 0) : {y | g.val (q y) = 0}.Finite := by
  let S := {y | value hf (pts y) a z ≠ 0}
  have hadj : chartRing Y L B ≤ ratioAlgebra hf pts S q := by
    apply Algebra.adjoin_le
    rintro _ ⟨v, l, rfl⟩
    refine ⟨a, l (p.val v) • z + l d • r v, z, fun y hy ↦ ⟨hy, ?_⟩⟩
    change l ((q y).val v) * _ = _
    rw [h y hy, tilt_apply, map_add, map_smul, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change value hf (pts y) a z ≠ 0 at hy
    field_simp
  obtain ⟨b, u, v, hb⟩ := hadj g.property
  obtain ⟨hv, he⟩ := hb x hx
  rw [ho] at he
  have hu : u.val ≠ 0 := by
    intro h0
    rw [show u = 0 from Subtype.ext h0, map_zero] at he
    exact mul_ne_zero hg hv he
  have hz : z.val ≠ 0 := by
    intro h0
    rw [show z = 0 from Subtype.ext h0, map_zero] at hx
    exact hx rfl
  refine ((value_finite hf pts a z hz).union (value_finite hf pts b u hu)).subset ?_
  intro y hy
  by_cases ht : value hf (pts y) a z = 0
  · exact Or.inl ht
  · have hye := (hb y ht).2
    rw [show g.val (q y) = 0 from hy, zero_mul] at hye
    exact Or.inr hye.symm

-- Moving one point condition off the indicated subspace while preserving nonvanishing of the chart
-- polynomial.
private theorem vary_hyperplane {Y : Set (Submodule k K)} {L B W : Submodule k K} (hB : B ≤ L)
    (a : J) (ha : space hf a ≤ L) (x : Ordinary X) (p : Projections Y L B)
    (hp : plane p.val = plane (value hf (pts x) a))
    (hw : plane p.val ≤ W) (hne : ¬space hf a ≤ W) (hpos : plane p.val ≠ ⊥)
    (hY : ∀ y, plane (value hf (pts y) a) ∈ Y)
    (g : chartRing Y L B) (hg : g.val p ≠ 0) :
    ∃ (y : Ordinary X) (p' : Projections Y L B), plane p'.val = plane (value hf (pts y) a) ∧
      ¬plane p'.val ≤ W ∧ g.val p' ≠ 0 := by
  classical
  let V := space hf a
  let l := fun y ↦ value hf (pts y) a
  have hV : plane p.val ≤ V := by
    rw [hp]; rintro _ ⟨v, _, rfl⟩; exact v.property
  obtain ⟨z, d, hd, hx⟩ := pivot_exists hB p.val p.property.1 ha (l x) hp
    (fun he ↦ hne (he.symm ▸ hw))
  have hz : z.val ∉ W := by
    intro hz
    apply hne
    intro t ht
    let v : V := ⟨t, ht⟩
    let β := l x v / l x z
    have hβ : l x (v - β • z) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, show β * l x z = l x v from div_mul_cancel₀ _ hx,
        sub_self]
    have h1 : v.val - β • z.val ∈ W := by
      apply hw
      rw [hp]; exact (mem_plane (l x) (v - β • z)).mpr hβ
    change v.val ∈ W
    simpa only [sub_add_cancel] using W.add_mem h1 (W.smul_mem β hz)
  let r := remMap hB p.val p.property.1 hV
  let q (y : Ordinary X) : Projections Y L B :=
    if hy : l y z ≠ 0 then
      ⟨tilt p.val r z d (l y), tilt_splits hB p.val p.property.1 hV z d (l y), by
        change plane (tilt p.val r z d (l y)) ∈ Y
        rw [show plane (tilt p.val r z d (l y)) = plane (l y) from
          tilt_plane hB p.val p.property.1 hV ha z d hd (l x) hp hx (l y) hy]
        exact hY y⟩
    else p
  have hq (y : Ordinary X) (hy : l y z ≠ 0) : (q y).val = tilt p.val r z d (l y) := by
    dsimp only [q]; rw [dite_eq_left hy]
  have hqx : q x = p := Subtype.ext ((hq x hx).trans
    (tilt_at_origin hB p.val p.property.1 hV z d (l x) hp))
  have hfinite := tilted_open hf pts p r z d q hq x hx hqx g hg
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  let w : V := ⟨u, hV hu⟩
  have hwfin := value_finite hf pts a w hu0
  have hzfin := value_finite hf pts a z (fun h0 ↦ hz (by rw [h0]; exact zero_mem _))
  have : Infinite (Ordinary X) := ordinary_infinite (f := f)
  obtain ⟨y, hy⟩ := ((hfinite.union hwfin).union hzfin).exists_notMem
  have hyz : l y z ≠ 0 := fun he ↦ hy (Or.inr he)
  have hyw : l y w ≠ 0 := fun he ↦ hy (Or.inl (Or.inr he))
  have hqy : plane (q y).val = plane (l y) := by
    rw [hq y hyz]
    exact tilt_plane hB p.val p.property.1 hV ha z d hd (l x) hp hx (l y) hyz
  refine ⟨y, q y, hqy, ?_, fun h0 ↦ hy (Or.inl (Or.inl h0))⟩
  rw [hqy]
  intro hle
  let β := l y w / l y z
  have hβ : β ≠ 0 := div_ne_zero hyw hyz
  have hker : l y (w - β • z) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, show β * l y z = l y w from div_mul_cancel₀ _ hyz,
      sub_self]
  have hmem : w.val - β • z.val ∈ W := hle ((mem_plane (l y) (w - β • z)).mpr hker)
  have hmul := W.sub_mem (show w.val ∈ W from hw hu) hmem
  rw [sub_sub_cancel] at hmul
  exact hz (by simpa only [inv_smul_smul₀ hβ] using W.smul_mem β⁻¹ hmul)

end Vary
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
local notation "J" => (adeles O)ˣ
local notation "K" => X.functionField

-- Lattice containment is unchanged by a common translation.
private theorem below_mul (a b c : J) : Below hf (a * c) (b * c) ↔ Below hf a b := by
  unfold Below
  apply forall_congr'
  intro x
  change (c.inv.val x * b.inv.val x) * (a.val.val x * c.val.val x) ∈ O x ↔ _
  rw [mul_comm (c.inv.val x), mul_mul_mul_comm, coord_inv, mul_one]

-- A point condition gives a sublattice.
theorem shorten (a : J) (p : Condition hf) : Below hf (a * p.t) a := by
  intro x
  change a.inv.val x * (a.val.val x * p.t.val.val x) ∈ O x
  rw [← mul_assoc, coord_inv, one_mul, p.integral]
  exact (p.c x).property

-- Cutting a complete series at a point gives exactly the series of the shorter lattice.
private theorem cut (a : J) {x : X} (p : Mark hf x) :
    plane (value hf p a) = space hf (a * p.t) := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact (value_zero hf p a v).mp hv
  · intro w hw
    let v : space hf a := ⟨w, space_mono hf (shorten hf a p.toCondition) hw⟩
    exact ⟨v, (value_zero hf p a v).mpr hw, rfl⟩

private theorem ordinary_of_missing (x : X) (u : K) (hu : u ∉ O x) :
    ¬ IsField (X.presheaf.stalk x) := by
  intro h
  let := h.toField
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := X.presheaf.stalk x) u
  exact hu ⟨a / b, map_div₀ _ _ _⟩

private theorem nonunit_coord (a b : J) (x : X) (h : b.inv.val x * a.val.val x ∈ O x)
    (hn : a.inv.val x * b.val.val x ∉ O x) : ¬ IsUnit (⟨_, h⟩ : O x) := by
  rintro ⟨v, hv⟩
  have he : b.inv.val x * a.val.val x * (a.inv.val x * b.val.val x) = 1 := by
    rw [mul_assoc, ← mul_assoc (a.val.val x), mul_comm (a.val.val x), coord_inv,
      one_mul, coord_inv]
  have he' : b.inv.val x * a.val.val x * v.inv.val = 1 := by
    have e : v.val.val * v.inv.val = 1 := congrArg Subtype.val v.val_inv
    rw [hv] at e; exact e
  have h0 := left_ne_zero_of_mul (show b.inv.val x * a.val.val x * v.inv.val ≠ 0 by
    rw [he']; exact one_ne_zero)
  exact hn ((mul_left_cancel₀ h0 (he'.trans he.symm)) ▸ v.inv.property)

private theorem coord_divisible (x : X) (p : Mark hf x) (u : O x) (hu : ¬IsUnit u) :
    p.c x ∣ u := by
  let φ := algebraMap (X.presheaf.stalk x) X.functionField
  have : IsLocalRing (O x) := IsLocalRing.of_surjective' φ.rangeRestrict φ.rangeRestrict_surjective
  have hsur : Function.Surjective p.residue.toRingHom := fun c ↦
    ⟨algebraMap k (O x) c, (p.residue.commutes c).trans (Algebra.algebraMap_self_apply c)⟩
  apply (p.vanishes u).mp
  change u ∈ RingHom.ker p.residue.toRingHom
  rw [IsLocalRing.ker_eq_maximalIdeal _ hsur]
  exact hu

variable [IsProperCurve f] [HasConstantGlobalSections f]
  (pts : ∀ x : Ordinary X, Mark hf x.val)

-- A one-step cut in a nested pair with strictly different degrees.
theorem find_cut {a b : (adeles (localRings hf))ˣ} (h : Below hf a b)
    (hd : deg hf a < deg hf b) : ∃ x : Ordinary X, Below hf a (b * (pts x).t) := by
  have hn : ¬ Below hf b a := fun hb ↦ hd.not_ge (deg_mono hf hb)
  unfold Below at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  let y : Ordinary X := ⟨x, ordinary_of_missing hf x _ hx⟩
  let p := pts y
  refine ⟨y, fun t ↦ ?_⟩
  change (p.t.inv.val t * b.inv.val t) * a.val.val t ∈ O t
  rw [mul_assoc]
  have h1 : p.t.inv.val t * (p.c t).val = 1 := by
    change p.t.inv.val t * (integralAdele p.c).val t = 1
    rw [← p.integral, coord_inv]
  by_cases ht : t = x
  · subst t
    obtain ⟨v, hv⟩ := coord_divisible hf x p _ (nonunit_coord hf a b x (h x) hx)
    have hv' : b.inv.val x * a.val.val x = (p.c x).val * v.val := congrArg Subtype.val hv
    rw [hv', ← mul_assoc, h1, one_mul]; exact v.property
  · rw [p.away t ht, Subalgebra.coe_one, mul_one] at h1
    rw [h1, one_mul]; exact h t

-- A flag of point conditions realizing the degree difference of nested lattices, with the same
-- final section space as the lower lattice.
private theorem flag {a b : (adeles (localRings hf))ˣ} (h : Below hf a b) (n : ℕ)
    (hd : deg hf b - deg hf a = n) :
    ∃ L : ℕ → J, L 0 = b ∧ space hf (L n) = space hf a ∧
      (∀ i < n, ∃ x : Ordinary X, L (i + 1) = L i * (pts x).t) ∧
      ∀ i ≤ n, deg hf (L i) = deg hf b - i := by
  induction n generalizing b with
  | zero =>
    exact ⟨fun _ ↦ b, rfl, (space_eq_of_below hf h (by omega)).symm,
      fun i hi ↦ by omega, fun i hi ↦ by simp [show i = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := find_cut hf pts h (by omega)
    have he : deg hf (b * (pts x).t) = deg hf b - 1 := by
      rw [deg_product, deg_t]; omega
    obtain ⟨L, hL, hf', hs, hd'⟩ := ih hx (by omega)
    refine ⟨fun i ↦ Nat.casesOn i b L, rfl, hf', ?_, ?_⟩
    · rintro (_|i) hi
      · exact ⟨x, hL⟩
      · exact hs i (by omega)
    · rintro (_|i) hi
      · simp
      · change deg hf (L i) = _
        rw [hd' i (by omega)]; omega

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open scoped ENat

universe u
variable {R k Y : Type u} [CommRing R] [Field k]
  (v : Y → R →+* k)

-- Polynomials vanishing on a set of points.
private def van (S : Set Y) : Ideal R := ⨅ y ∈ S, RingHom.ker (v y)

private theorem mem_van {S : Set Y} {a : R} : a ∈ van v S ↔ ∀ y ∈ S, v y a = 0 := by
  simp [van, RingHom.mem_ker]

-- The equations vanishing on the subset distinguish all ambient points outside it.
private def RelativeClosed (A B : Set Y) : Prop :=
  ∀ y ∈ A, y ∉ B → ∃ a ∈ van v B, v y a ≠ 0

-- Every principal open meeting `B` meets `A` outside `B`.
private def CanMove (A B : Set Y) : Prop :=
  ∀ y ∈ B, ∀ a, v y a ≠ 0 → ∃ x ∈ A, x ∉ B ∧ v x a ≠ 0

private theorem avoid_finite (p : Ideal R) [p.IsPrime] (s : Set (Ideal R)) (hs : s.Finite)
    (h : ∀ q ∈ s, ¬ q ≤ p) : ∃ x ∉ p, ∀ q ∈ s, x ∈ q := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, Ideal.one_notMem _, by simp⟩
  | @insert a s hnot hs ih =>
    obtain ⟨x, hx, hx'⟩ := ih (fun q hq ↦ h q (Set.mem_insert_of_mem _ hq))
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp (show ¬ (a : Set R) ⊆ p from
      h a (Set.mem_insert _ _))
    refine ⟨x * y, fun he ↦ (Ideal.IsPrime.mem_or_mem inferInstance he).elim hx hy', ?_⟩
    rintro q (rfl|hq)
    · exact q.mul_mem_left _ hy
    · exact q.mul_mem_right _ (hx' _ hq)

-- A strict prime inclusion in a Noetherian ring from the relative closedness and movement
-- conditions.
private theorem move_prime [IsNoetherianRing R] {A B : Set Y} (hc : RelativeClosed v A B)
    (hm : CanMove v A B) (p : Ideal R) [p.IsPrime] (hp : van v B ≤ p) :
    ∃ q : Ideal R, q.IsPrime ∧ van v A ≤ q ∧ q < p := by
  by_contra! hn
  let S := {q ∈ (van v A).minimalPrimes | ¬ q ≤ p}
  have hs : S.Finite := (van v A).finite_minimalPrimes_of_isNoetherianRing.subset
    (fun _ h ↦ h.1)
  obtain ⟨a, ha, ha'⟩ := avoid_finite p S hs (fun _ h ↦ h.2)
  have hnz : ¬ ∀ y ∈ B, v y a = 0 := fun h ↦ ha (hp ((mem_van v).mpr h))
  push Not at hnz
  obtain ⟨y, hy, hy'⟩ := hnz
  obtain ⟨x, hx, hxb, hxa⟩ := hm y hy a hy'
  have hker : van v A ≤ RingHom.ker (v x) := iInf₂_le x hx
  have : (RingHom.ker (v x)).IsPrime := RingHom.ker_isPrime (v x)
  obtain ⟨q, hq, hq'⟩ := Ideal.exists_minimalPrimes_le hker
  have hqp : ¬q ≤ p := by
    intro h
    have h' : q = p := eq_of_le_of_not_lt h (hn q hq.isPrime hq.le)
    obtain ⟨t, ht, ht'⟩ := hc x hx hxb
    exact ht' (RingHom.mem_ker.mp (hq' (h'.symm ▸ hp ht)))
  exact hxa (RingHom.mem_ker.mp (hq' (ha' q ⟨hq, hqp⟩)))

-- Height estimate in a Noetherian ring along a flag satisfying the relative closedness and
-- movement conditions.
private theorem flag_height [IsNoetherianRing R] (D : ℕ → Set Y) (e : ℕ)
    (hc : ∀ i < e, RelativeClosed v (D i) (D (i + 1)))
    (hm : ∀ i < e, CanMove v (D i) (D (i + 1)))
    (p : Ideal R) [p.IsPrime] (hp : van v (D e) ≤ p) : (e : ℕ∞) ≤ p.height := by
  induction e generalizing p with
  | zero => exact bot_le
  | succ e ih =>
    obtain ⟨q, hq, hq', hqp⟩ := move_prime v (hc e (by omega)) (hm e (by omega)) p hp
    have h := ih (fun i hi ↦ hc i (by omega)) (fun i hi ↦ hm i (by omega)) q hq'
    rw [Nat.cast_succ]
    exact (add_le_add_left h _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hqp)

-- A flag through an evaluation point, satisfying the relative closedness and movement conditions,
-- gives a height bound at that point of a Noetherian ring.
private theorem flag_height_at [IsNoetherianRing R] (D : ℕ → Set Y) (e : ℕ)
    (hc : ∀ i < e, RelativeClosed v (D i) (D (i + 1)))
    (hm : ∀ i < e, CanMove v (D i) (D (i + 1)))
    (p : Y) (hp : p ∈ D e) : (e : ℕ∞) ≤ (RingHom.ker (v p)).height := by
  have := RingHom.ker_isPrime (v p)
  apply flag_height v D e hc hm
  exact iInf₂_le p hp

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open Module

universe u
variable {k E : Type u} [Field k] [AddCommGroup E] [Module k E]
  {Y : Set (Submodule k E)} {M D : Submodule k E}

-- Evaluation of regular coordinates in a projection chart.
def atPoint (p : Projections Y M D) : chartRing Y M D →+* k :=
  ((Pi.evalAlgHom k _ p).comp (chartRing Y M D).val).toRingHom

-- Finite generation of a projection chart ring for finite-dimensional `M` and `D`.
theorem chart_finite (Y : Set (Submodule k E)) (M D : Submodule k E)
    [Module.Finite k M] [Module.Finite k D] : Algebra.FiniteType k (chartRing Y M D) := by
  let s := {g : Projections Y M D → k | ∃ x : M, ∃ l : D →ₗ[k] k, g = fun p ↦ l (p.val x)}
  let T : Dual k (M →ₗ[k] D) →ₗ[k] (Projections Y M D → k) :=
    { toFun := fun l p ↦ l p.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span k s ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, l, rfl⟩
    let ev : (M →ₗ[k] D) →ₗ[k] D :=
      { toFun := fun p ↦ p x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨l ∘ₗ ev, rfl⟩
  have := Module.Finite.range T
  have : Module.Finite k (Submodule.span k s) := Module.Finite.of_injective
    (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  obtain ⟨t, ht⟩ := (Submodule.FG.of_finite (N := Submodule.span k s))
  have e : chartRing Y M D = Algebra.adjoin k (↑t : Set (Projections Y M D → k)) := by
    change Algebra.adjoin k s = _
    rw [← Algebra.adjoin_span k (s := s), ← ht, Algebra.adjoin_span]
  rw [e]; exact Algebra.FiniteType.adjoin_of_finite t.finite_toSet

-- The subspace is required to lie in a fixed linear subspace.
private def inside (Y : Set (Submodule k E)) (M D W : Submodule k E) : Set (Projections Y M D) :=
  {p | plane p.val ≤ W}

-- Containment in a fixed subspace is closed in projection coordinates.
private theorem inside_closed (hD : D ≤ M) (U W : Submodule k E) :
    RelativeClosed atPoint (inside Y M D U) (inside Y M D W) := by
  intro p _ hp
  obtain ⟨v, hv, hv'⟩ := Set.not_subset.mp (show ¬(plane p.val : Set E) ⊆ W from hp)
  obtain ⟨l, h₂, h₁⟩ := Submodule.exists_le_ker_of_notMem hv'
  obtain ⟨x, hx, rfl⟩ := hv
  let g : chartRing Y M D :=
    ⟨fun q ↦ l (q.val x).val, Algebra.subset_adjoin ⟨x, l ∘ₗ D.subtype, rfl⟩⟩
  let z : chartRing Y M D := algebraMap k _ (l x.val) - g
  refine ⟨z, ?_, ?_⟩
  · apply Ideal.mem_iInf.mpr
    intro q
    apply Ideal.mem_iInf.mpr
    intro hq
    change l x.val - l (q.val x).val = 0
    rw [← map_sub]; exact h₁ (hq (remainder_mem hD q.val q.property.1 x))
  · change l x.val - l (p.val x).val ≠ 0
    rw [show p.val x = 0 from hx, Submodule.coe_zero, map_zero, sub_zero]
    exact h₂

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] [HasConstantGlobalSections f]
  [SmoothOfRelativeDimension 1 f]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))
  (pts : ∀ x : Ordinary X, Mark hf x.val)

local notation "J" => (adeles (localRings hf))ˣ
local notation "K" => X.functionField

variable {m b c : (adeles (localRings hf))ˣ} {e : ℕ}

-- Lattice representatives for the rank locus under the twist hypotheses.
theorem divisor_form (P : Condition hf) (h : Twists hf e m b c) (V : Submodule k K) :
    V ∈ Divisors (space hf m) (space hf b) e ↔
      ∃ a : J, Below hf a m ∧ deg hf a = deg hf m - e ∧ V = space hf a := by
  let hg := h.genus_pos
  have hm := h.very_positive
  change (V ≤ space hf m ∧ finrank k V + e = finrank k (space hf m) ∧
    finrank k (V * space hf b) + e ≤ finrank k (space hf m * space hf b)) ↔ _
  rw [full_mul hf P hg (by omega) h.auxiliary]
  constructor
  · rintro ⟨hle, hd, hr⟩
    exact (hilbert_test hf P hg m b e (by omega) h.auxiliary V hle hd).mp hr
  · rintro ⟨a, ha, hd, rfl⟩
    have hdim : finrank k (space hf a) + e = finrank k (space hf m) := by
      have := high hf P hg a (by omega)
      have := high hf P hg m (by omega)
      omega
    exact ⟨space_mono hf ha, hdim, (hilbert_test hf P hg m b e (by omega)
      h.auxiliary _ (space_mono hf ha) hdim).mpr ⟨a, ha, hd, rfl⟩⟩

private theorem single_move (P : Condition hf) (h : Twists hf e m b c)
    (D : Submodule k K) (hD : D ≤ space hf m) (x : Ordinary X) (n : J)
    (hn : Below hf n m)
    (p : Projections (Divisors (space hf m) (space hf b) e) (space hf m) D)
    (hp : plane p.val ≤ space hf (n * (pts x).t))
    (hp' : ¬plane p.val ≤ space hf (n * (pts x).t * (pts x).t))
    (g : chartRing (Divisors (space hf m) (space hf b) e) (space hf m) D)
    (hg : g.val p ≠ 0) :
    ∃ q : Projections (Divisors (space hf m) (space hf b) e) (space hf m) D,
      plane q.val ≤ space hf n ∧ ¬plane q.val ≤ space hf (n * (pts x).t) ∧ g.val q ≠ 0 := by
  have hm := h.very_positive
  have hgen := h.genus_pos
  obtain ⟨a, ha, hdeg, he⟩ := (divisor_form hf P h (plane p.val)).mp p.property.2
  let t := (pts x).t
  have hle : Below hf (a / t) n := by
    apply (below_mul hf _ _ t).mp
    rw [div_mul_cancel]
    apply below_of_section_le hf P hgen (by omega)
    rw [← he]; exact hp
  have hne : ¬space hf (a / t) ≤ space hf (n * t) := by
    intro he'
    have hdt : deg hf (a / t) = deg hf a + 1 := by
      rw [deg_quotient, show deg hf t = -1 from deg_t hf (pts x).toCondition]; omega
    have hlt := (below_mul hf _ _ t).mpr (below_of_section_le hf P hgen (by omega) he')
    rw [div_mul_cancel] at hlt
    apply hp'; rw [he]; exact space_mono hf hlt
  have hpos : plane p.val ≠ ⊥ := by
    rw [he]
    intro he'
    have hh := high hf P hgen a (by omega)
    rw [he', finrank_bot] at hh; omega
  have hs (y : Ordinary X) : plane (value hf (pts y) (a / t)) ∈
      Divisors (space hf m) (space hf b) e := by
    apply (divisor_form hf P h _).mpr
    refine ⟨_, below_trans hf (shorten hf _ (pts y).toCondition) (below_trans hf hle hn),
      ?_, cut hf _ _⟩
    rw [deg_product, deg_quotient, deg_t hf (pts y).toCondition, deg_t hf (pts x).toCondition]
    omega
  have hcut : plane p.val = plane (value hf (pts x) (a / t)) := by
    rw [he, cut, show a / t * (pts x).t = a from div_mul_cancel _ _]
  obtain ⟨y, q, hy, hy', hg'⟩ := vary_hyperplane hf pts hD (a / t)
    (space_mono hf (below_trans hf hle hn)) x p hcut hp hne hpos hs g hg
  refine ⟨q, ?_, hy', hg'⟩
  rw [hy, cut]
  exact space_mono hf (below_trans hf (shorten hf _ (pts y).toCondition) hle)

private theorem move_all (P : Condition hf) (h : Twists hf e m b c)
    (D : Submodule k K) (hD : D ≤ space hf m) (x : Ordinary X) (n : J)
    (hn : Below hf n m) :
    let Y := Divisors (space hf m) (space hf b) e
    CanMove atPoint (inside Y (space hf m) D (space hf n))
      (inside Y (space hf m) D (space hf (n * (pts x).t))) := by
  intro Y p hp g hg
  have h₀ : plane p.val ≤ space hf (n * (pts x).t) := hp
  have h₁ : g.val p ≠ 0 := hg
  have hm := h.very_positive
  obtain ⟨a, _, hdeg, he⟩ := (divisor_form hf P h (plane p.val)).mp p.property.2
  have hsmall : deg hf a ≤ deg hf n - 1 := by
    have hl := below_of_section_le hf P h.genus_pos (a := a) (b := n * (pts x).t)
      (by omega) (he ▸ h₀)
    have ht := deg_mono hf hl
    rw [deg_product, deg_t] at ht; omega
  by_cases hm' : plane p.val ≤ space hf (n * (pts x).t * (pts x).t)
  · obtain ⟨q, hq, hq', hg'⟩ := move_all P h D hD x (n * (pts x).t)
      (below_trans hf (shorten hf _ (pts x).toCondition) hn) p hm' g hg
    exact single_move hf pts P h D hD x n hn q hq hq' g hg'
  · exact single_move hf pts P h D hD x n hn p hp hm' g hg
termination_by (deg hf n + e - deg hf m).toNat
decreasing_by rw [deg_product, deg_t]; omega

private theorem chart_height {Y : Set (Submodule k E)} {M D : Submodule k E}
    [Module.Finite k M] (hD : D ≤ M) (p : Projections Y M D) (L : ℕ → Submodule k E)
    (n : ℕ) (he : plane p.val ≤ L n)
    (hmove : ∀ i < n, CanMove atPoint (inside Y M D (L i)) (inside Y M D (L (i + 1)))) :
    (n : ℕ∞) ≤ (RingHom.ker (atPoint p)).height := by
  have : Module.Finite k D := Module.Finite.of_injective _ (Submodule.inclusion_injective hD)
  have := chart_finite Y M D
  have := Algebra.FiniteType.isNoetherianRing k (chartRing Y M D)
  exact flag_height_at (R := chartRing Y M D) (k := k) (Y := Projections Y M D)
    atPoint (fun i ↦ inside Y M D (L i)) n
    (fun i _ ↦ inside_closed (Y := Y) hD (L i) (L (i + 1))) hmove p he

-- The height bound at an evaluation point of the effective-divisor chart for twists satisfying
-- `Twists` on a smooth curve over an algebraically closed field.
theorem divisor_height [IsAlgClosed k] (P : Condition hf) (h : Twists hf e m b c)
    (D : Submodule k K) (hD : D ≤ space hf m)
    (p : Projections (Divisors (space hf m) (space hf b) e) (space hf m) D) :
    (e : ℕ∞) ≤ (RingHom.ker (atPoint p)).height := by
  let Y := Divisors (space hf m) (space hf b) e
  let pts : ∀ x : Ordinary X, Mark hf x.val := fun x ↦ (mark_exists hf _ x.property).some
  obtain ⟨a, ha, hdeg, he⟩ := (divisor_form hf P h (plane p.val)).mp p.property.2
  obtain ⟨L, hl, hend, hstep, -⟩ := flag hf pts ha e (by omega)
  have hle (i : ℕ) (hi : i ≤ e) : Below hf (L i) m := by
    induction i with
    | zero => rw [hl]; exact fun x ↦ by rw [coord_inv]; exact one_mem _
    | succ i ih =>
      obtain ⟨x, hx⟩ := hstep i hi
      rw [hx]; exact below_trans hf (shorten hf _ (pts x).toCondition) (ih (by omega))
  have := finite_space hf m
  refine chart_height hD p (fun i ↦ space hf (L i)) e ?_ ?_
  · rw [hend, he]
  · intro i hi
    obtain ⟨x, hx⟩ := hstep i hi
    rw [hx]; exact move_all hf pts P h D hD x (L i) (hle i hi.le)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
