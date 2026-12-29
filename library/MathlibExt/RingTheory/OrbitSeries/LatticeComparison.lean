/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.FrameLattices
import Mathlib.Tactic.Ring

/-!
# Comparison on successive prime layers

Enlarge a frame's two spans by taking inverse images under multiplication by invariant
polynomials. Each layer is annihilated by one orbit product. On that layer a second frame
compares the spans up to subquotients killed by a relatively prime multiplier. The second
frame may change from layer to layer.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

open MvPolynomial GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "K" => ZMod p
local notation "S" => MvPolynomial (Fin n) (ZMod p)
local notation "T" => (fixedRing G)
local notation "H" => homogeneousSubmodule (Fin n) (ZMod p)

/-- The span of homogeneous substitution columns intersected with the space of tuples
whose entries are all homogeneous of degree `m`. -/
def columnPiece (G : Subgroup (GL (Fin n) (ZMod p))) (m : ℕ) : Submodule K (G → S) :=
  rowPiece G m ⊓ (columnSpan G).restrictScalars K

namespace Frame

variable [Fintype G] [DecidableEq G]

private def lower (b : Frame G) (t : fixedRing G) (m : ℕ) : Submodule K S :=
  H m ⊓ (b.base.restrictScalars K).comap (LinearMap.mulLeft K t.val)

private def upper (b : Frame G) (t : fixedRing G) (m : ℕ) : Submodule K (G → S) :=
  columnPiece G m ⊓ (b.rows.restrictScalars K).comap (Algebra.lsmul K K (G → S) t.val)

private def image (b c : Frame G) (t : fixedRing G) (m : ℕ) : Submodule K (G → S) :=
  (shiftedPi c.d (b.lower t) m).map c.compareMap

private theorem lower_mono (b : Frame G) (f t : fixedRing G) : b.lower t ≤ b.lower (f * t) := by
  intro m v hv
  refine ⟨hv.1, ?_⟩
  change f.val * t.val * v ∈ b.base
  rw [mul_assoc]
  exact b.base.smul_mem f hv.2

private theorem upper_mono (b : Frame G) (f t : fixedRing G) : b.upper t ≤ b.upper (f * t) := by
  intro m v hv
  refine ⟨hv.1, ?_⟩
  change (f.val * t.val) • v ∈ b.rows
  rw [mul_smul]
  exact b.rows.smul_mem f.val hv.2

private theorem lower_act (b : Frame G) (t : fixedRing G) :
    SetLike.GradedSMul (fixedPiece G) (b.lower t) := by
  constructor
  intro i j f v hf hv
  refine ⟨IsHomogeneous.mul (φ := f.val) (ψ := v) hf hv.1, ?_⟩
  change t.val * (f.val * v) ∈ b.base
  rw [mul_left_comm]
  exact b.base.smul_mem f hv.2

private theorem upper_act (b : Frame G) (t : fixedRing G) :
    SetLike.GradedSMul (fixedPiece G) (b.upper t) := by
  constructor
  intro i j f v hf hv
  refine ⟨⟨row_smul (a := f.val) hf hv.1.1, (columnSpan G).smul_mem f.val hv.1.2⟩, ?_⟩
  change t.val • f.val • v ∈ b.rows
  rw [smul_comm]
  exact b.rows.smul_mem f.val hv.2

private theorem lower_kill (b : Frame G) (t : fixedRing G) {f : fixedRing G} {r : ℕ}
    (hf : f ∈ fixedPiece G r) : Sends f r (b.lower (f * t)) (b.lower t) := by
  intro m v hv
  refine ⟨IsHomogeneous.mul (φ := f.val) (ψ := v) hf hv.1, ?_⟩
  change t.val * (f.val * v) ∈ b.base
  rw [mul_left_comm, ← mul_assoc]
  exact hv.2

private theorem upper_kill (b : Frame G) (t : fixedRing G) {f : fixedRing G} {r : ℕ}
    (hf : f ∈ fixedPiece G r) : Sends f r (b.upper (f * t)) (b.upper t) := by
  intro m v hv
  refine ⟨⟨row_smul (a := f.val) hf hv.1.1, (columnSpan G).smul_mem f.val hv.1.2⟩, ?_⟩
  change t.val • f.val • v ∈ b.rows
  rw [smul_comm, ← mul_smul]
  exact hv.2

private theorem mem_shift_lower (b c : Frame G) (t : fixedRing G) {m : ℕ} {v : G → S} :
    v ∈ shiftedPi c.d (b.lower t) m ↔
      c.compareMap v ∈ rowPiece G m ∧ ∀ j, t.val * v j ∈ b.base := by
  rw [c.compare_mem]
  constructor
  · intro hv
    refine ⟨shiftedPi_mono _ (show b.lower t ≤ H from fun _ => inf_le_left) m hv, fun j => ?_⟩
    have he := mem_shiftedPi.mp hv j
    split at he
    · exact he.2
    · rw [he, mul_zero]; exact b.base.zero_mem
  · rintro ⟨hm, hb⟩
    apply mem_shiftedPi.mpr
    intro j
    have he := mem_shiftedPi.mp hm j
    split at he <;> simp only [*, ↓reduceIte]
    exact ⟨he, hb j⟩

private theorem image_le (b c : Frame G) (t : fixedRing G) : b.image c t ≤ b.upper t := by
  intro m v hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨hm, ht⟩ := (b.mem_shift_lower c t).mp hu
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · change c.compareMap u ∈ columnSpan G
    rw [c.compare_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (column_mem _ _)
  · change t • c.compareMap u ∈ b.rows
    rw [← c.compare_smul]
    exact c.compare_base b ht

private theorem image_mono (b c : Frame G) (f t : fixedRing G) :
    b.image c t ≤ b.image c (f * t) := by
  exact fun m => Submodule.map_mono (shiftedPi_mono _ (b.lower_mono f t) m)

private theorem image_send (b c : Frame G) (s t : fixedRing G) {f : fixedRing G} {r : ℕ}
    (hf : f ∈ fixedPiece G r) (he : ∀ v : S, s.val * v ∈ b.base → t.val * (f.val * v) ∈ b.base) :
    Sends f r (b.image c s) (b.image c t) := by
  intro m v hv
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨hm, hs⟩ := (b.mem_shift_lower c s).mp hu
  refine ⟨f • u, (b.mem_shift_lower c t).mpr ⟨?_, fun j => he _ (hs j)⟩, c.compare_smul f u⟩
  rw [c.compare_smul]
  exact row_smul (a := f.val) hf hm

private theorem image_act (b c : Frame G) (t : fixedRing G) :
    SetLike.GradedSMul (fixedPiece G) (b.image c t) := by
  constructor
  intro r m f v hf hv
  apply b.image_send c t t hf _ m v hv
  intro u hu
  rw [mul_left_comm]
  exact b.base.smul_mem f hu

private theorem upper_image (b c : Frame G) (t : fixedRing G) {γ : fixedRing G} {d : ℕ}
    (hγ : γ ∈ fixedPiece G d) (clear : c.Clears γ.val) :
    Sends γ d (b.upper t) (b.image c t) := by
  intro m v hv
  obtain ⟨u, hu⟩ := c.lift_all γ.property clear hv.1.2
  refine ⟨u, (b.mem_shift_lower c t).mpr ⟨?_, ?_⟩, hu⟩
  · rw [hu]; exact row_smul (a := γ.val) hγ hv.1.1
  · obtain ⟨w, hw, he⟩ := c.lift_rows b γ.property clear (v := t.val • v) hv.2
    have eq : t • u = w := by
      apply c.compare_injective
      rw [c.compare_smul, hu, he, Subalgebra.smul_def, smul_comm]
    intro j
    change (t • u) j ∈ b.base
    rw [eq]; exact hw j

private theorem layer {k : ℕ} (data : ScalarData (fixedPiece G) (k + 1))
    (b : Frame G) (t : fixedRing G) {u : S} (hp : Prime u) (hu : u.IsHomogeneous u.totalDegree) :
    let f : fixedRing G := ⟨orbitNorm G u, orbitNorm_mem G u⟩
    ∃ e, PoleJet (hilbert (b.lower (f * t)) - hilbert (b.lower t)) (k + 1) 0 e ∧
      PoleJet (hilbert (b.upper (f * t)) - hilbert (b.upper t)) (k + 1) 0 (Fintype.card G * e) := by
  let _ := (finite_fixedRing G).1
  let _ := (finite_fixedRing G).2
  let _ := Algebra.FiniteType.isNoetherianRing K (fixedRing G)
  let f : fixedRing G := ⟨orbitNorm G u, orbitNorm_mem G u⟩
  have hf : f ∈ fixedPiece G (Fintype.card G * u.totalDegree) := orbitNorm_homogeneous G hu
  have fn : f.val ≠ 0 := orbitNorm_ne_zero G hp.ne_zero
  have fn' : f ≠ 0 := fun e => fn (congrArg Subtype.val e)
  have lo : b.lower (f * t) ≤ H := fun _ => inf_le_left
  have ind := (poly_independent p n).mono lo
  have fin (j : ℕ) : FiniteDimensional K (b.lower (f * t) j) := by
    have := poly_finite p n j
    exact Submodule.finiteDimensional_of_le (lo j)
  obtain ⟨e, he⟩ := data.torsion ind fin (b.lower_mono f t) (b.lower_act _) (b.lower_act _)
    hf fn' (b.lower_kill t hf)
  refine ⟨e, he, ?_⟩
  obtain ⟨c, a, d, ha, hd, hi, hr, hc⟩ := exists_clear_frame G hp
  let γ : fixedRing G := ⟨a, hi⟩
  have hγ : γ ∈ fixedPiece G d := hd
  have hγ' : γ ≠ 0 := fun e => ha (congrArg Subtype.val e)
  have up : b.upper (f * t) ≤ rowPiece G := fun j v hv => hv.1.1
  have finR (j : ℕ) : FiniteDimensional K (b.upper (f * t) j) := by
    have : FiniteDimensional K (rowPiece G j) :=
      finite_shiftedPi (0 : G → ℕ) (fun m => poly_finite p n m) j
    exact Submodule.finiteDimensional_of_le (up j)
  have hkill : Sends f (Fintype.card G * u.totalDegree) (b.image c (f * t)) (b.image c t) := by
    apply b.image_send c _ _ hf
    intro v hv
    rw [mul_left_comm, ← mul_assoc]; exact hv
  refine data.compare ((independent_pi G (poly_independent p n)).mono up) finR
    (b.upper_mono f t) (b.image_mono c f t) (b.image_le c t) (b.image_le c (f * t))
    (b.upper_act _) (b.upper_act _) (b.image_act c _) (b.image_act c _)
    hf fn' (b.upper_kill t hf) hkill hγ hγ' (b.upper_image c _ hγ hc)
    (b.upper_image c _ hγ hc) (fixed_regular fn hr) ?_
  unfold image
  rw [hilbert_map _ c.compare_injective, hilbert_map _ c.compare_injective]
  exact he.shiftedPi_sub c.d fin (b.lower_mono f t)

private theorem layers {k : ℕ} (data : ScalarData (fixedPiece G) (k + 1))
    (b : Frame G) (x : S) (hx : x ≠ 0) (hd : x.IsHomogeneous x.totalDegree) :
    ∃ (t : fixedRing G) (e : ℚ), x ∣ t.val ∧
      PoleJet (hilbert (b.lower t) - hilbert (b.lower 1)) (k + 1) 0 e ∧
      PoleJet (hilbert (b.upper t) - hilbert (b.upper 1)) (k + 1) 0 (Fintype.card G * e) := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hx rfl).elim
  | h₂ a ha => exact ⟨1, 0, ha.dvd, by rw [sub_self]; exact PoleJet.zero _,
      by rw [sub_self, mul_zero]; exact PoleJet.zero _⟩
  | h₃ a u ha hu ih =>
    have h₁ := homogeneous_of_dvd hd hx (dvd_mul_left a u)
    have h₂ := homogeneous_of_dvd hd hx (dvd_mul_right u a)
    obtain ⟨t, e, ht, hl, hr⟩ := ih ha h₁
    obtain ⟨z, hz, hw⟩ := layer data b t hu h₂
    let f : fixedRing G := ⟨orbitNorm G u, orbitNorm_mem G u⟩
    refine ⟨f * t, z + e, mul_dvd_mul (dvd_orbitNorm G u) ht, ?_, ?_⟩
    · simpa only [sub_add_sub_cancel, add_zero] using hz.add hl
    · rw [mul_add]
      simpa only [sub_add_sub_cancel, add_zero] using hw.add hr

private theorem lower_full (b : Frame G) {t : fixedRing G}
    (h : (orbitMatrix b.b).det ∣ t.val) : b.lower t = H := by
  have hc : b.Clears t.val := fun _ _ => dvd_mul_of_dvd_left h _
  apply le_antisymm (fun _ => inf_le_left)
  intro m v hv
  exact ⟨hv, (Submodule.mem_span_range_iff_exists_fun (fixedRing G)).mpr
    (b.express t.property hc v)⟩

private theorem upper_full (b : Frame G) {t : fixedRing G}
    (h : (orbitMatrix b.b).det ∣ t.val) : b.upper t = columnPiece G := by
  apply le_antisymm (fun _ => inf_le_left)
  intro m v hv
  refine ⟨hv, (b.mem_rows).mpr ?_⟩
  obtain ⟨a, ha⟩ := h
  refine ⟨a • (orbitMatrix b.b).cramer v, ?_⟩
  change (orbitMatrix b.b).mulVec _ = t.val • v
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, ← mul_smul, ha, mul_comm]

private theorem lower_series (b : Frame G) :
    hilbert (b.lower 1) = ∑ j, PowerSeries.X ^ b.d j * poincareSeries G := by
  let ι : S →ₗ[K] (G → S) := LinearMap.pi fun _ => LinearMap.id
  have inj : Function.Injective ι := fun _ _ e => congrFun e 1
  have hc (w : G → fixedRing G) : b.compareMap (fun j => (w j).val) = ι (∑ j, w j • b.b j) := by
    rw [b.compare_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext g
    change b.b i * substBy g (w i).val = (w i).val * b.b i
    rw [mem_fixedRing.mp (w i).property g, mul_comm]
  have eq : (fun m => (b.lower 1 m).map ι) =
      fun m => (shiftedPi b.d (invariantComponent G) m).map b.compareMap := by
    funext m
    ext v : 1
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hm : x ∈ H m := hx.1
      have he : (1 : S) * x ∈ b.base := hx.2
      rw [one_mul] at he
      obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (fixedRing G)).mp he
      refine ⟨fun j => (w j).val, ?_, hc w⟩
      have ht : (fun j => (w j).val) ∈ shiftedPi b.d H m := by
        rw [← b.compare_mem, hc]
        exact mem_rowPiece.mpr fun _ => hm
      apply mem_shiftedPi.mpr
      intro j
      have h := mem_shiftedPi.mp ht j
      split at h
      · rename_i hj
        rw [ite_eq_left hj]
        exact mem_invariantComponent.mpr ⟨h, (w j).property⟩
      · rename_i hj
        rw [ite_eq_right hj]; exact h
    · rintro ⟨u, hu, rfl⟩
      have hf (j : G) : u j ∈ fixedRing G := by
        have h := mem_shiftedPi.mp hu j
        split at h
        · exact (mem_invariantComponent.mp h).2
        · rw [h]; exact Subalgebra.zero_mem _
      let w (j : G) : fixedRing G := ⟨u j, hf j⟩
      have h : u ∈ shiftedPi b.d H m := shiftedPi_mono _
        (show invariantComponent G ≤ H from fun _ => inf_le_left) m hu
      have ht := b.compare_mem.mpr h
      have he : b.compareMap u = ι (∑ j, w j • b.b j) := hc w
      rw [he] at ht
      refine ⟨_, ⟨mem_rowPiece.mp ht 1, ?_⟩, he.symm⟩
      change (1 : S) * (∑ j, w j • b.b j) ∈ b.base
      rw [one_mul]
      exact (Submodule.mem_span_range_iff_exists_fun (fixedRing G)).mpr ⟨w, rfl⟩
  have fin (m : ℕ) : FiniteDimensional K (invariantComponent G m) := by
    have := poly_finite p n m
    exact Submodule.finiteDimensional_of_le (show invariantComponent G m ≤ H m from inf_le_left)
  rw [← hilbert_map (b.lower 1) inj, eq, hilbert_map _ b.compare_injective,
    hilbert_shiftedPi b.d fin]
  rfl

private theorem upper_series (b : Frame G) :
    hilbert (b.upper 1) = ∑ j, PowerSeries.X ^ b.d j * hilbert H := by
  have hrows : b.rows ≤ columnSpan G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact column_mem _ _
  have eq : b.upper 1 = fun m => (shiftedPi b.d H m).map b.combine := by
    funext m
    ext v : 1
    constructor
    · intro hv
      have he : (1 : S) • v ∈ b.rows := hv.2
      rw [one_smul] at he
      obtain ⟨u, rfl⟩ := b.mem_rows.mp he
      exact ⟨u, b.combine_mem.mp hv.1.1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have he : b.combine u ∈ b.rows := b.mem_rows.mpr ⟨u, rfl⟩
      refine ⟨⟨b.combine_mem.mpr hu, hrows he⟩, ?_⟩
      exact b.rows.smul_mem (1 : S) he
  rw [eq, hilbert_map _ b.combine_injective, hilbert_shiftedPi _ (fun m => poly_finite p n m)]

/-- For a matrix subgroup `G` over the prime field, assume `ScalarData (fixedPiece G) (k + 1)`.
For each homogeneous frame there exists a common `e` such that at exponent `k + 1` both
series differences have leading coefficient zero. The polynomial ring modulo the invariant
span of the frame inputs has second coefficient `e`, and the column span modulo the frame
columns has second coefficient `|G| * e`. -/
theorem comparison {k : ℕ} (data : ScalarData (fixedPiece G) (k + 1)) (b : Frame G) :
    ∃ e, PoleJet (hilbert H - ∑ j, PowerSeries.X ^ b.d j * poincareSeries G) (k + 1) 0 e ∧
      PoleJet (hilbert (columnPiece G) - ∑ j, PowerSeries.X ^ b.d j * hilbert H)
        (k + 1) 0 (Fintype.card G * e) := by
  have hom := orbit_det_homogeneous b.hom
  obtain ⟨t, e, h, h₁, h₂⟩ := layers data b _ b.regular (by
    rw [hom.totalDegree b.regular]; exact hom)
  rw [b.lower_full h, b.lower_series] at h₁
  rw [b.upper_full h, b.upper_series] at h₂
  exact ⟨e, h₁, h₂⟩

end Frame

end MathlibExt.OrbitSeries
