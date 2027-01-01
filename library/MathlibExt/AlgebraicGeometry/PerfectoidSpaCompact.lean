/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.CompleteHuberPairModels
import MathlibExt.RingTheory.UniformTatePair

/-!
# Compact opens on the adic spectrum of a uniform Tate pair

The space of continuous valuations that are at most one on the plus ring is quasicompact, and maps
of pairs pull quasicompact open subsets back to quasicompact ones.
-/

noncomputable section

namespace MathlibExt.RingTheory.CompleteHuberPairModels

open Filter TopologicalSpace ValuativeRel
open scoped Topology
open MathlibExt.AlgebraicGeometry.AffineAdicSpectra

variable {P : HuberPair}

@[instance_reducible] private def ultraRel (l : Ultrafilter P.Space) : ValuativeRel P.ring where
  vle a b := ∀ᶠ v : P.Space in (l : Filter P.Space), v.1.relation.vle a b
  vle_total a b := Ultrafilter.eventually_or.mp (Eventually.of_forall fun v ↦
    v.1.relation.vle_total a b)
  vle_trans h h' := (h.and h').mono fun v ⟨ha, hb⟩ ↦ v.1.relation.vle_trans ha hb
  vle_add h h' := (h.and h').mono fun v ⟨ha, hb⟩ ↦ v.1.relation.vle_add ha hb
  mul_vle_mul_left h z := h.mono fun v hv ↦ v.1.relation.mul_vle_mul_left hv z
  vle_mul_cancel h h' := ((Ultrafilter.eventually_not.mpr h).and h').mono fun v ⟨ha, hb⟩ ↦
    v.1.relation.vle_mul_cancel ha hb
  not_vle_one_zero h := by obtain ⟨v, hv⟩ := h.exists; exact v.1.relation.not_vle_one_zero hv
  vle_mul_comm := Eventually.of_forall fun v ↦ v.1.relation.vle_mul_comm

/-- At every point, a nonzero value is at least the value of some unit. -/
public theorem HuberPair.exists_unit_vle (P : HuberPair) (v : P.Space) {b : P.ring}
    (h : ¬v.1.relation.vle b 0) : ∃ u : P.ringˣ, v.1.relation.vle (u : P.ring) b := by
  obtain ⟨n, hn⟩ := P.parameter_nilpotent.exists_pow_mem_of_mem_nhds
    ((v.2.1 b).mem_nhds h)
  let _ := v.1.relation
  exact ⟨P.parameter ^ n, by simpa only [Units.val_pow_eq_pow_val] using (show _ <ᵥ b from hn).vle⟩

/-- A topologically nilpotent element is less than one at every point. -/
public theorem HuberPair.not_one_vle (P : HuberPair) {t : P.ring} (ht : IsTopologicallyNilpotent t)
    (v : P.Space) : ¬v.1.relation.vle 1 t := by
  let _ := v.1.relation
  intro h
  obtain ⟨n, hn⟩ := ht.exists_pow_mem_of_mem_nhds
    ((v.2.1 1).mem_nhds v.1.relation.not_vle_one_zero)
  exact (show _ <ᵥ (1 : P.ring) from hn) (by simpa only [one_pow] using pow_vle_pow h n)

/-- The parameter is less than one at every point. -/
public theorem HuberPair.parameter_vlt_one (P : HuberPair) (v : P.Space) :
    ¬v.1.relation.vle 1 P.parameter := P.not_one_vle P.parameter_nilpotent v

private lemma unit_pos {R : Type} [CommRing R] [ValuativeRel R] (u : Rˣ) :
    0 <ᵥ (u : R) := by
  intro h
  have e := mul_vle_mul_left h (↑u⁻¹ : R)
  exact not_vle_one_zero (by simpa using e)

private def Visible {R : Type} [CommRing R] [ValuativeRel R] (a : R) : Prop :=
  ∃ u : Rˣ, (u : R) ≤ᵥ a

section
variable {R : Type} [CommRing R] [ValuativeRel R] {a b : R}

private lemma Visible.mono (ha : Visible a) (h : a ≤ᵥ b) : Visible b := by
  obtain ⟨u, hu⟩ := ha
  exact ⟨u, hu.trans h⟩

private lemma Visible.mul (ha : Visible a) (hb : Visible b) : Visible (a * b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u * v, mul_vle_mul hu hv⟩

private lemma Visible.pos (ha : Visible a) : 0 <ᵥ a := by
  obtain ⟨u, hu⟩ := ha
  exact (unit_pos u).trans_vle hu

private lemma Visible.of_mul (h : ∀ x : R, ∃ u : Rˣ, x ≤ᵥ (u : R))
    (hab : Visible (a * b)) : Visible a := by
  obtain ⟨v, hv⟩ := h b
  obtain ⟨u, hu⟩ := hab.mono (mul_vle_mul_right hv a)
  exact ⟨u * v⁻¹, by simpa [mul_assoc] using mul_vle_mul_left hu (↑v⁻¹ : R)⟩

@[instance_reducible]
private def cutRel (h : ∀ x : R, ∃ u : Rˣ, x ≤ᵥ (u : R)) : ValuativeRel R where
  vle x y := Visible x → x ≤ᵥ y
  vle_total x y := (vle_total x y).imp (fun h _ ↦ h) (fun h _ ↦ h)
  vle_trans h₁ h₂ hx := (h₁ hx).trans (h₂ (hx.mono (h₁ hx)))
  vle_add {x y z} h₁ h₂ hxy := by
    rcases vle_add_cases x y with e | e
    · exact e.trans (h₁ (hxy.mono e))
    · exact e.trans (h₂ (hxy.mono e))
  mul_vle_mul_left h₁ z hxz := mul_vle_mul_left (h₁ (Visible.of_mul h hxz)) z
  vle_mul_cancel {x y z} h₁ h₂ hx := by
    have hz : Visible z := by by_contra hn; exact h₁ fun h ↦ (hn h).elim
    exact vle_mul_cancel hz.pos (h₂ (hx.mul hz))
  not_vle_one_zero h₁ := not_vle_one_zero (h₁ ⟨1, vle_refl _⟩)
  vle_mul_comm _ := vle_mul_comm

end

private lemma bound_by_unit [ValuativeRel P.ring]
    (hb : ∀ a ∈ P.plus, a ≤ᵥ (1 : P.ring)) (x : P.ring) :
    ∃ u : P.ringˣ, x ≤ᵥ (u : P.ring) := by
  obtain ⟨n, hn⟩ := (P.eventually_pow_mul_mem P.parameter_nilpotent x).exists
  let u := P.parameter ^ n
  have e : x * (u : P.ring) ≤ᵥ 1 := hb _ (by simpa [u, mul_comm] using hn)
  exact ⟨u⁻¹, by simpa [mul_assoc] using mul_vle_mul_left e (↑u⁻¹ : P.ring)⟩

private lemma ball_open [ValuativeRel P.ring] (hb : ∀ a ∈ P.plus, a ≤ᵥ (1 : P.ring))
    {s : P.ringˣ} (hs : (s : P.ring) <ᵥ 1) (b : P.ring) (hb' : Visible b) :
    IsOpen {a : P.ring | a <ᵥ b} := by
  obtain ⟨u, hu⟩ := hb'
  let w := s * u
  have hw : (w : P.ring) <ᵥ b := by
    apply vlt.trans_vle _ hu
    simpa only [w, Units.val_mul, one_mul] using mul_vlt_mul_left (unit_pos u) hs
  refine isOpen_iff_mem_nhds.mpr fun a ha ↦ ?_
  let t : P.ring → P.ring := fun y ↦ (y - a) * (↑w⁻¹ : P.ring)
  have ht : Continuous t := (continuous_id.sub continuous_const).mul continuous_const
  refine Filter.mem_of_superset ((P.plus_open.preimage ht).mem_nhds (x := a)
    (by simp [t])) ?_
  intro y hy
  have hy' : y - a ≤ᵥ (w : P.ring) := by
    simpa [t, mul_assoc] using mul_vle_mul_left (hb (t y) hy) (w : P.ring)
  change a <ᵥ b at ha
  change y <ᵥ b
  rw [← sub_add_cancel y a]
  exact (vle_add_cases _ _).elim (fun h ↦ h.trans_vlt (hy'.trans_vlt hw))
    (fun h ↦ h.trans_vlt ha)

private def cutPoint (v : ValuativeRel P.ring) (hb : ∀ a ∈ P.plus, v.vle a 1) {s : P.ringˣ}
    (hs : ¬v.vle 1 s) : P.Space := by
  let _ := v
  refine ⟨⟨cutRel (bound_by_unit hb)⟩, ?_, fun a ha _ ↦ hb a ha⟩
  intro b
  change IsOpen {a : P.ring | ¬ (Visible b → b ≤ᵥ a)}
  by_cases hv : Visible b
  · simp only [hv, true_implies]
    exact ball_open hb hs b hv
  · simp [hv]

-- A valuation that is at most one on the plus ring and less than one at some unit becomes a point
-- of the adic spectrum once the values smaller than those of all units are replaced by zero.
/-- A valuation with `plus ≤ 1` and a unit below one gives a point, negligible values made zero. -/
public theorem HuberPair.exists_space_vle_iff (P : HuberPair) (v : ValuativeRel P.ring)
    (hb : ∀ a ∈ P.plus, v.vle a 1) {s : P.ringˣ} (hs : ¬v.vle 1 s) :
    ∃ w : P.Space, ∀ a b : P.ring,
      w.1.relation.vle a b ↔ ((∃ u : P.ringˣ, v.vle u a) → v.vle a b) :=
  ⟨cutPoint v hb hs, fun _ _ ↦ Iff.rfl⟩

-- A valuation that is at most one on the plus ring and less than one at some unit is a point of the
-- adic spectrum when each of its nonzero values is at least the value of a unit.
/-- A valuation with `plus ≤ 1`, a unit below one and units below each nonzero value is a point. -/
public theorem HuberPair.exists_space_eq (P : HuberPair) (v : ValuativeRel P.ring)
    (hb : ∀ a ∈ P.plus, v.vle a 1) {s : P.ringˣ} (hs : ¬v.vle 1 s)
    (h : ∀ a, ¬v.vle a 0 → ∃ u : P.ringˣ, v.vle u a) : ∃ w : P.Space, w.1 = ⟨v⟩ := by
  obtain ⟨w, hw⟩ := P.exists_space_vle_iff v hb hs
  refine ⟨w, Spectrum.ext (ValuativeRel.ext (funext fun a ↦ funext fun b ↦ propext
    ((hw a b).trans ⟨fun h' ↦ ?_, fun h' _ ↦ h'⟩)))⟩
  by_cases ha : v.vle a 0
  · exact v.vle_trans ha (zero_vle b)
  · exact h' (h a ha)

private def limitPoint (l : Ultrafilter P.Space) : P.Space :=
  cutPoint (ultraRel l) (fun a ha ↦ Eventually.of_forall fun v : P.Space ↦ v.2.2 a ha)
    (Ultrafilter.eventually_not.mp (Eventually.of_forall P.parameter_vlt_one))

/-- A filter tends to `x` exactly when it contains every basic comparison set around `x`. -/
public theorem HuberPair.le_nhds_iff (P : HuberPair) (l : Filter P.Space) (x : P.Space) :
    l ≤ 𝓝 x ↔ ∀ a b : P.ring, x.1 ∈ basicOpen a b →
      ∀ᶠ v in l, v.1 ∈ basicOpen a b := by
  rw [nhds_subtype, ← Filter.map_le_iff_le_comap]
  change Tendsto Subtype.val l (@nhds _ (generateFrom {U | ∃ a b : P.ring,
    U = basicOpen a b}) x.1) ↔ _
  rw [tendsto_nhds_generateFrom_iff]
  exact ⟨fun h a b ↦ h _ ⟨a, b, rfl⟩, by rintro h _ ⟨a,b,rfl⟩; exact h a b⟩

private lemma le_nhds_limitPoint (l : Ultrafilter P.Space) :
    (l : Filter P.Space) ≤ 𝓝 (limitPoint l) := by
  let _ := ultraRel l
  rw [P.le_nhds_iff]
  intro a b h
  change (Visible a → a ≤ᵥ b) ∧ ¬ (Visible b → b ≤ᵥ 0) at h
  have hb : Visible b := by by_contra hn; exact h.2 fun h ↦ (hn h).elim
  have hab : a ≤ᵥ b := (vle_total a b).elim id (fun hba ↦ h.1 (hb.mono hba))
  have hba : ∀ᶠ v : P.Space in (l : Filter P.Space), v.1.relation.vle a b := hab
  exact hba.and (Ultrafilter.eventually_not.mpr hb.pos)

private lemma specialize_image_limit {Q : HuberPair} (f : RingMap P Q) (l : Ultrafilter Q.Space)
    (x : P.Space) (hx : Filter.map f.spa (l : Filter Q.Space) ≤ 𝓝 x) :
    𝓝 (f.spa (limitPoint l)) ≤ 𝓝 x := by
  let _ := ultraRel l
  rw [P.le_nhds_iff] at hx ⊢
  intro a b hab
  have e : f.hom a ≤ᵥ f.hom b :=
    (show ∀ᶠ v : Q.Space in (l : Filter Q.Space), (f.spa v).1 ∈ basicOpen a b from
      hx a b hab).mono fun _ h ↦ h.1
  obtain ⟨u, hu⟩ := P.exists_unit_vle x hab.2
  have eu : f.hom (u : P.ring) ≤ᵥ f.hom b :=
    (show ∀ᶠ v : Q.Space in (l : Filter Q.Space), (f.spa v).1 ∈ basicOpen (u : P.ring) b from
      hx _ _ ⟨hu, hab.2⟩).mono fun _ h ↦ h.1
  have hb : Visible (f.hom b) := ⟨Units.map f.hom.toMonoidHom u, eu⟩
  have ho : IsOpen (basicOpen a b) := isOpen_generateFrom_of_mem ⟨a, b, rfl⟩
  apply (ho.preimage continuous_subtype_val).mem_nhds
  change (Visible (f.hom a) → f.hom a ≤ᵥ f.hom b) ∧
    ¬ (Visible (f.hom b) → f.hom b ≤ᵥ f.hom 0)
  rw [map_zero]
  exact ⟨fun _ ↦ e, fun h ↦ hb.pos (h hb)⟩

/-- The adic spectrum of a uniform Tate pair is compact. -/
public theorem HuberPair.isCompact_space (P : HuberPair) : IsCompact (Set.univ : Set P.Space) :=
  isCompact_iff_ultrafilter_le_nhds'.2 fun l _ ↦ ⟨limitPoint l, trivial, le_nhds_limitPoint l⟩

/-- Inverse images of compact open sets under maps of adic spectra are compact. -/
public theorem RingMap.isCompact_preimage_spa {Q : HuberPair} (f : RingMap P Q)
    {W : Set P.Space} (ho : IsOpen W) (hc : IsCompact W) : IsCompact (f.spa ⁻¹' W) := by
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun l hl ↦ ?_
  obtain ⟨x, hx, h⟩ := hc.ultrafilter_le_nhds' (l.map f.spa) hl
  have hm := specialize_image_limit f l x h (ho.mem_nhds hx)
  exact ⟨limitPoint l, (show f.spa (limitPoint l) ∈ W from mem_of_mem_nhds hm),
    le_nhds_limitPoint l⟩

end MathlibExt.RingTheory.CompleteHuberPairModels
