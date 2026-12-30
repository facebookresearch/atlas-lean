/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.ShortElements
import Mathlib.NumberTheory.NumberField.House
import Mathlib.Tactic.Choose

/-!
# Packing conjugate boxes

Reduce the box modulo a rational integer to count it. Reduction modulo four
also controls the ratio between two nested boxes. Pigeonholing the integral
products with the conjugate gives many translations of exactly one length.
-/

open NumberField Module Finset
open scoped ComplexConjugate

namespace NumberField.RadicalTower

variable {K : Type} [Field K] [NumberField K]

private noncomputable def box (K : Type) [Field K] [NumberField K] (R : ℝ) : Finset (𝓞 K) :=
  ((Embeddings.finite_of_norm_le K ℂ R).preimage RingOfIntegers.coe_injective.injOn).toFinset

private theorem mem_box {R : ℝ} {x : 𝓞 K} : x ∈ box K R ↔ ∀ σ : K →+* ℂ, ‖σ x‖ ≤ R := by
  rw [box, Set.Finite.mem_toFinset]
  exact and_iff_right x.isIntegral_coe

private theorem quotient_card (m : ℕ) (hm : 0 < m) :
    ∃ _ : Fintype (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}),
      Fintype.card (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) = m ^ finrank ℚ K := by
  let I := Ideal.span {(m : 𝓞 K)}
  have hi : I.absNorm = m ^ finrank ℚ K := by rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp (by rw [hi]; positivity)
  let := Fintype.ofFinite (𝓞 K ⧸ I)
  exact ⟨inferInstance, by rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard]; exact hi⟩

private theorem difference {x y z : 𝓞 K} {R : ℝ} (hx : x ∈ box K R) (hy : y ∈ box K R)
    {m : ℕ} (he : x - y = m * z) (σ : K →+* ℂ) : (m : ℝ) * ‖σ z‖ ≤ 2 * R := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  have h := congrArg f he
  rw [map_sub, map_mul, map_natCast] at h
  change (m : ℝ) * ‖f z‖ ≤ _
  rw [← Complex.norm_natCast, ← norm_mul, ← h, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (mem_box.mp hx σ) (mem_box.mp hy σ))

private theorem box_card (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R)
    {m : ℕ} (hm : 2 * R < m) : (box K R).card ≤ m ^ finrank ℚ K := by
  have hm' : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  obtain ⟨_, he⟩ := quotient_card (K := K) m hm'
  rw [← he, ← card_univ]
  apply card_le_card_of_injOn (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 K)}))
    (fun _ _ ↦ mem_univ _)
  intro x hx y hy hxy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)
  by_cases h : z = 0
  · exact sub_eq_zero.mp (by rw [hz, h, mul_zero])
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm h
  have hl := difference hx hy hz σ
  exact (hm.not_ge ((le_mul_of_one_le_right (Nat.cast_nonneg _) hσ).trans hl)).elim

private theorem box_double (K : Type) [Field K] [NumberField K] (R : ℝ) :
    (box K (2 * R)).card ≤ (box K R).card * 4 ^ finrank ℚ K := by
  classical
  obtain ⟨_, he⟩ := quotient_card (K := K) 4 (by decide)
  let q := Ideal.Quotient.mk (Ideal.span {((4 : ℕ) : 𝓞 K)})
  rw [← he, ← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := q) (fun _ _ ↦ mem_univ _) _
  intro b _
  let F := (box K (2 * R)).filter fun x ↦ q x = b
  change F.card ≤ _
  rcases F.eq_empty_or_nonempty with hF | ⟨y, hy⟩
  · simp [hF]
  have hex (x) (hx : x ∈ F) : ∃ z, x - y = ((4 : ℕ) : 𝓞 K) * z := by
    apply Ideal.mem_span_singleton.mp
    exact Ideal.Quotient.eq.mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  choose! z hz using hex
  apply card_le_card_of_injOn z
  · intro x hx
    apply mem_box.mpr
    intro σ
    have h := difference (mem_filter.mp hx).1 (mem_filter.mp hy).1 (hz x hx) σ
    norm_num at h
    linarith
  · intro x hx x' hx' he'
    apply sub_left_injective (b := y)
    change x - y = x' - y
    rw [hz x hx, hz x' hx', he']

private theorem box_absolute (K : Type) [Field K] [NumberField K] {R : ℝ} (hr : 0 ≤ R) :
    ((box K (2 * R)).card : ℝ) ≤ (4 * R + 1) ^ finrank ℚ K := by
  have h := box_card K (R := 2 * R) (by positivity) (m := ⌊4 * R⌋₊ + 1) (by
    push_cast
    linarith [Nat.lt_floor_add_one (4 * R)])
  calc
    _ ≤ ((⌊4 * R⌋₊ : ℝ) + 1) ^ finrank ℚ K := by exact_mod_cast h
    _ ≤ _ := by gcongr; exact Nat.floor_le (by positivity)

private theorem product_box {B M : ℕ} (hm : 0 < M) (c : K ≃+* K) {x y : 𝓞 K}
    (hx : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 4 * B * Real.sqrt M)
    (he : x * RingOfIntegers.mapRingEquiv c x = M * y) : y ∈ box K (16 * (B : ℝ) ^ 2) := by
  apply mem_box.mpr
  intro σ
  have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) he.symm
  simp only [RingHom.comp_apply, map_mul, map_natCast, RingOfIntegers.mapRingEquiv_apply] at h
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < M by positivity)
  calc
    _ = ‖σ x‖ * ‖(σ.comp c.toRingHom) x‖ := by
      rw [← Complex.norm_natCast, ← norm_mul, h, norm_mul]; rfl
    _ ≤ (4 * B * Real.sqrt M) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hx _) (hx _) (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

private theorem common_norm {B M : ℕ} (hm : 0 < M) (hb : 0 < B)
    (σ : K →+* ℂ) (c : K ≃+* K) (hc : ∀ x, σ (c x) = conj (σ x)) (V : Finset (𝓞 K))
    (hv : V.Nonempty) (hx : ∀ x ∈ V, x ≠ 0 ∧ (∀ φ : K →+* ℂ, ‖φ x‖ ≤ 4 * B * Real.sqrt M) ∧
      (M : 𝓞 K) ∣ x * RingOfIntegers.mapRingEquiv c x) :
    ∃ (W : Finset (𝓞 K)) (d : ℝ), 0 < d ∧ W ⊆ box K (4 * B * Real.sqrt M) ∧
      V.card ≤ W.card * (33 * B ^ 2) ^ finrank ℚ K ∧ ∀ w ∈ W, ‖σ w‖ = d := by
  classical
  choose! y hy using fun x h ↦ (hx x h).2.2
  let T := V.image y
  let W := fun z ↦ V.filter fun x ↦ y x = z
  obtain ⟨z, hz, hmax⟩ := exists_max_image T (fun z ↦ (W z).card) (hv.image y)
  have ht : T ⊆ box K (16 * (B : ℝ) ^ 2) := by
    intro a ha
    obtain ⟨x, h, rfl⟩ := mem_image.mp ha
    exact product_box hm c (hx x h).2.1 (hy x h)
  have hsize : T.card ≤ (33 * B ^ 2) ^ finrank ℚ K := by
    apply (card_le_card ht).trans
    apply box_card K (by positivity)
    push_cast
    nlinarith [show (0 : ℝ) < B by positivity]
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  refine ⟨W (y a), ‖σ a‖, norm_pos_iff.mpr ((map_ne_zero σ).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr (hx a ha).1)), ?_, ?_, ?_⟩
  · exact fun x h ↦ mem_box.mpr (hx x (mem_filter.mp h).1).2.1
  · apply le_trans (card_le_mul_card_image_of_maps_to (f := y) (t := T)
      (fun _ h ↦ mem_image_of_mem y h) _ hmax)
    exact Nat.mul_le_mul_left _ hsize
  · intro x h
    obtain ⟨hx', he⟩ := mem_filter.mp h
    have hp := hy x hx'
    rw [he, ← hy a ha] at hp
    have hh := congrArg (σ.comp (algebraMap (𝓞 K) K)) hp
    simp only [RingHom.comp_apply, map_mul, RingOfIntegers.mapRingEquiv_apply, hc,
      Complex.mul_conj, Complex.ofReal_inj] at hh
    rw [Complex.norm_def, Complex.norm_def, hh]

/-- Suppose `K` has degree `N`, its absolute discriminant is at most `B ^ N`, and a field
automorphism `c` acts as conjugation at the embedding `σ`. For positive integers `B,M`,
suppose `c` pairs the distinct maximal ideals in a factorization of `(M)`, each of norm at
least two, with `S` listing one member per pair. There are finite sets `A,C,W` of integers
of `K` and a length `d > 0` with `A` nonempty, `A ⊆ C`, `A+W ⊆ C`, and every `σ w` of length
`d` for `w ∈ W`. Moreover `#C ≤ #A * 4^N`, `#C ≤ (16B√M+1)^N`, and `#W * (132B³)^N ≥ 2 ^ #S`. -/
public theorem translation_boxes {B M : ℕ} (hm : 0 < M) (hb : 0 < B)
    (hd : (discr K).natAbs ≤ B ^ finrank ℚ K) (σ : K →+* ℂ) (c : K ≃+* K)
    (hc : ∀ x, σ (c x) = conj (σ x)) (S : Finset (Ideal (𝓞 K)))
    (hs : ∀ P ∈ S, P.IsMaximal ∧ 2 ≤ P.absNorm ∧ Ideal.comap (RingOfIntegers.mapRingEquiv c) P ∉ S)
    (he : (∏ P ∈ S, P * Ideal.comap (RingOfIntegers.mapRingEquiv c) P) =
      Ideal.span {(M : 𝓞 K)}) :
    ∃ (A C W : Finset (𝓞 K)) (d : ℝ), 0 < d ∧ A.Nonempty ∧ A ⊆ C ∧
      (∀ a ∈ A, ∀ w ∈ W, a + w ∈ C) ∧ (∀ w ∈ W, ‖σ w‖ = d) ∧
      C.card ≤ A.card * 4 ^ finrank ℚ K ∧
      (C.card : ℝ) ≤ (16 * B * Real.sqrt M + 1) ^ finrank ℚ K ∧
      2 ^ S.card ≤ W.card * (132 * B ^ 3) ^ finrank ℚ K := by
  have hi : Function.Involutive (RingOfIntegers.mapRingEquiv c) := by
    intro x
    apply RingOfIntegers.ext
    rw [RingOfIntegers.mapRingEquiv_apply, RingOfIntegers.mapRingEquiv_apply]
    apply σ.injective
    rw [hc, hc, starRingEnd_self_apply]
  obtain ⟨V, hv, hx⟩ := many_short hm hb hd _ hi S hs he
  have hne : V.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, zero_mul] at hv
    exact (not_lt_of_ge hv) (by positivity)
  obtain ⟨W, d, hd', hw, hw', hn⟩ := common_norm hm hb σ c hc V hne hx
  let R := 4 * (B : ℝ) * Real.sqrt M
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨box K R, box K (2 * R), W, d, hd', ⟨0, mem_box.mpr (fun φ ↦ by simpa using hr)⟩,
    ?_, ?_, hn, box_double K R, ?_, ?_⟩
  · intro x h
    exact mem_box.mpr fun φ ↦ le_trans (mem_box.mp h φ) (by linarith)
  · intro a ha w hw''
    apply mem_box.mpr
    intro φ
    rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_add, two_mul]
    exact (norm_add_le _ _).trans (add_le_add (mem_box.mp ha φ) (mem_box.mp (hw hw'') φ))
  · rw [show 16 * (B : ℝ) * Real.sqrt M = 4 * R by unfold R; ring]
    exact box_absolute K hr
  · apply hv.trans
    apply le_trans (Nat.mul_le_mul_right _ hw')
    rw [mul_assoc, ← mul_pow, show 33 * B ^ 2 * (4 * B) = 132 * B ^ 3 by ring]

end NumberField.RadicalTower
