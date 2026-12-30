/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Residual

/-!
# Diagonals in a point stabilizer

Suppose simple projections of order at most `m` separate the derived subgroup
of a finite group. We intersect a subgroup with one conjugate so that every
simple projection of order `m` whose support is not contained in the original
subgroup has proper image on the intersection.
-/

namespace DistinguishingSet

open Function Subgroup

variable {G H : Type} [Group G] [Group H] {m : ℕ}

private theorem full_of_support (p : SimpleProjection G) [Finite H] (f : G →* H)
    (hc : Nat.card H ≤ Nat.card p.S) (h : ¬ p.support ≤ f.ker) :
    Surjective f ∧ f.ker = p.proj.ker := by
  have hk := (p.le_kernel_or_support_le f.ker).resolve_right h
  have hkr : f.rangeRestrict.ker ≤ p.proj.ker := by rw [MonoidHom.ker_rangeRestrict]; exact hk
  let t := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨p.proj, hkr⟩
  have ht : ∀ x, t (f.rangeRestrict x) = p.proj x := fun x =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ (rightInverse_surjInv _) ⟨p.proj, hkr⟩ x
  have hs : Surjective t := by
    intro y
    obtain ⟨x, rfl⟩ := p.onto y
    exact ⟨_, ht x⟩
  have hle := f.range.card_le_card_group
  have he := hle.antisymm (hc.trans (Nat.card_le_card_of_surjective t hs))
  refine ⟨MonoidHom.range_eq_top.mp (f.range.card_eq_iff_eq_top.mp he), le_antisymm hk ?_⟩
  intro x hx
  rw [← MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker]
  apply (hs.bijective_of_nat_card_le (hle.trans hc)).injective
  rw [ht, map_one]
  exact hx

variable [Finite G]

/-- If simple projections of order at most `m` detect the derived subgroup of
`H`, an embedding of a finite group with a perfect simple quotient of order
`m` projects onto some such quotient of `H` of order `m`. -/
public theorem DetectsDerived.full_projection (h : DetectsDerived m H) (f : G →* H)
    (hf : Injective f) (p : SimpleProjection G) (hp : Nat.card p.S = m) :
    ∃ q : SimpleProjection H, Nat.card q.S = m ∧ Surjective (q.proj.comp f) := by
  obtain ⟨s, hs⟩ := exists_ne (1 : p.S)
  obtain ⟨x, hx, he⟩ := p.map_support.ge (mem_top s)
  by_contra hn
  have ht : f x = 1 := by
    have hm := (map_commutator_eq f).le (mem_map_of_mem f (p.support_le_derived hx))
    refine h _ (commutator_mono le_top le_top hm) fun q hq => ?_
    by_contra hne
    let g := q.proj.comp f
    have hg : ¬ p.support ≤ g.ker := fun hle => hne (hle hx)
    obtain ⟨ho, hk⟩ := full_of_support p g (hq.trans hp.ge) hg
    have hc : Nat.card q.S = Nat.card p.S := by
      have e := (QuotientGroup.quotientKerEquivOfSurjective g ho).symm.trans
        ((QuotientGroup.quotientMulEquivOfEq hk).trans
          (QuotientGroup.quotientKerEquivOfSurjective p.proj p.onto))
      exact Nat.card_congr e.toEquiv
    exact hn ⟨q, hc.trans hp, ho⟩
  exact hs (he.symm.trans ((congrArg p.proj (hf (ht.trans (map_one f).symm))).trans (map_one _)))

-- Choose one ambient kernel for each restriction to B. The prescribed element
-- belongs to precisely the chosen kernels among all simple projections.
private theorem representatives (B : Subgroup G) :
    ∃ a : G, ∀ p : SimpleProjection G, ∃ q : SimpleProjection G,
      (q.proj.comp B.subtype).ker = (p.proj.comp B.subtype).ker ∧ q.proj a = 1 ∧
      ∀ r : SimpleProjection G, (r.proj.comp B.subtype).ker = (p.proj.comp B.subtype).ker →
        r.proj a = 1 → r.proj.ker = q.proj.ker := by
  classical
  have pick (L : Subgroup B) : ∃ K : Subgroup G, (∃ p : SimpleProjection G,
      (p.proj.comp B.subtype).ker = L) → ∃ q : SimpleProjection G,
      (q.proj.comp B.subtype).ker = L ∧ q.proj.ker = K := by
    by_cases h : ∃ p : SimpleProjection G, (p.proj.comp B.subtype).ker = L
    · obtain ⟨p, hp⟩ := h
      exact ⟨p.proj.ker, fun _ => ⟨p, hp, rfl⟩⟩
    · exact ⟨⊤, fun he => (h he).elim⟩
  choose k hk using pick
  have values (K : Subgroup G) : ∃ x : G, K ≠ ⊤ → (x ∈ K ↔ K = k (K.comap B.subtype)) := by
    by_cases he : K = k (K.comap B.subtype)
    · exact ⟨1, fun _ => iff_of_true K.one_mem he⟩
    by_cases ht : K = ⊤
    · exact ⟨1, fun h => (h ht).elim⟩
    have h : ∃ x : G, x ∉ K := by
      by_contra! hn
      exact ht (top_unique fun x _ => hn x)
    obtain ⟨x, hx⟩ := h
    exact ⟨x, fun _ => iff_of_false hx he⟩
  choose w hw using values
  obtain ⟨a, _, ha⟩ := SimpleProjection.prescribe ⊤ w
  have good (p : SimpleProjection G) : p.proj a = 1 ↔
      p.proj.ker = k (p.proj.comp B.subtype).ker := by
    have ht : p.proj.ker ≠ ⊤ := by
      obtain ⟨s, hs⟩ := exists_ne (1 : p.S)
      obtain ⟨x, rfl⟩ := p.onto s
      exact fun he => hs (show x ∈ p.proj.ker from he.ge (mem_top _))
    rw [ha p le_top, ← MonoidHom.mem_ker]
    exact hw _ ht
  refine ⟨a, fun p => ?_⟩
  obtain ⟨q, hq, he⟩ := hk _ ⟨p, rfl⟩
  refine ⟨q, hq, (good q).mpr (by rw [hq, he]), fun r hr ha => ?_⟩
  rw [(good r).mp ha, hr, he]

omit [Finite G] in
private theorem linked_trivial (B : Subgroup G) (a : G) (p q : SimpleProjection G)
    (he : (q.proj.comp B.subtype).ker = (p.proj.comp B.subtype).ker) (hq : q.proj a = 1)
    (h : ∀ s : p.S, ∃ x ∈ B, a⁻¹ * x * a ∈ B ∧ p.proj x = s) : p.proj a = 1 := by
  have hc : p.proj a ∈ center p.S := by
    apply mem_center_iff.mpr
    intro s
    obtain ⟨x, hx, hc, rfl⟩ := h s
    let y : B := ⟨a⁻¹ * x * a * x⁻¹, B.mul_mem hc (B.inv_mem hx)⟩
    have hy : y ∈ (q.proj.comp B.subtype).ker := by
      change q.proj (a⁻¹ * x * a * x⁻¹) = 1
      simp [hq]
    have hp : p.proj (a⁻¹ * x * a * x⁻¹) = 1 := he.le hy
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv, mul_assoc,
      inv_mul_eq_iff_eq_mul] at hp
    exact hp
  rcases Normal.eq_bot_or_eq_top (center p.S) with hb | ht
  · exact mem_bot.mp (hb.le hc)
  · exact (top_ne_bot (p.derived.symm.trans
      ((commutator_eq_bot_iff_center_eq_top _).mpr ht))).elim

omit [Finite G] in
private theorem trivial_of_link (B : Subgroup G) (a : G) (p q : SimpleProjection G)
    (he : (q.proj.comp B.subtype).ker = (p.proj.comp B.subtype).ker)
    (hq : Surjective (q.proj.comp B.subtype)) (hp : p.proj a = 1)
    (h : ∀ s : p.S, ∃ x ∈ B, a⁻¹ * x * a ∈ B ∧ p.proj x = s) : q.proj a = 1 := by
  refine linked_trivial B a q p he.symm hp fun s => ?_
  obtain ⟨y, rfl⟩ := hq s
  obtain ⟨x, hx, hc, heq⟩ := h (p.proj y)
  refine ⟨x, hx, hc, ?_⟩
  have hm : (⟨x, hx⟩ : B) * y⁻¹ ∈ (p.proj.comp B.subtype).ker := by
    change p.proj (x * (y : G)⁻¹) = 1
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  have ht : q.proj (x * (y : G)⁻¹) = 1 := he.ge hm
  rwa [map_mul, map_inv, mul_inv_eq_one] at ht

/-- Suppose simple projections of order at most `m` detect the derived subgroup
of a finite group. For any subgroup `B` there is an element `a` such that every
simple projection of order `m` mapping `B ∩ aBa⁻¹` onto its target has support
contained in `B`. -/
public theorem DetectsDerived.break_diagonals (hd : DetectsDerived m G) (B : Subgroup G) :
    ∃ a : G, ∀ p : SimpleProjection G, Nat.card p.S = m →
      (∀ s : p.S, ∃ x ∈ B, a⁻¹ * x * a ∈ B ∧ p.proj x = s) → p.support ≤ B := by
  obtain ⟨a, ha⟩ := representatives B
  refine ⟨a, fun p hp h => ?_⟩
  obtain ⟨r, hr, hra, huniq⟩ := ha p
  have hpa := linked_trivial B a p r hr hra h
  have honto : Surjective (p.proj.comp B.subtype) := by
    intro s
    obtain ⟨x, hx, _, he⟩ := h s
    exact ⟨⟨x, hx⟩, he⟩
  let b : SimpleProjection B := ⟨p.S, p.derived, p.proj.comp B.subtype, honto⟩
  -- A second coordinate seeing b's support would have the same restricted
  -- kernel, so both coordinates would have to be the chosen representative.
  have hiso (q : SimpleProjection G) (hq : Nat.card q.S ≤ m) (hne : p.proj.ker ≠ q.proj.ker) :
      b.support ≤ (q.proj.comp B.subtype).ker := by
    by_contra hn
    obtain ⟨ho, he⟩ := full_of_support b _ (hq.trans hp.ge) hn
    have hqa := trivial_of_link B a p q he ho hpa h
    exact hne ((huniq p rfl hpa).trans (huniq q he hqa).symm)
  intro y hy
  obtain ⟨z, hz, he⟩ := b.map_support.ge (mem_top (p.proj y))
  suffices y * (z : G)⁻¹ = 1 from (mul_inv_eq_one.mp this).symm ▸ z.property
  have hm := B.map_subtype_commutator.le (mem_map_of_mem B.subtype (b.support_le_derived hz))
  have hz' : (z : G) ∈ commutator G := commutator_mono le_top le_top hm
  refine hd _ ((commutator G).mul_mem (p.support_le_derived hy) ((commutator G).inv_mem hz')) ?_
  intro q hq
  by_cases hk : p.proj.ker = q.proj.ker
  · rw [← MonoidHom.mem_ker, ← hk, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact he.symm
  · have hzy : q.proj z = 1 := hiso q hq hk hz
    have hyy : q.proj y = 1 := p.support_le_other q hk hy
    rw [map_mul, map_inv, hzy, hyy, inv_one, one_mul]

end DistinguishingSet
