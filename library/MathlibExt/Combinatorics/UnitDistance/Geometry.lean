/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.Geometry.Metric

/-!
# Unit distances from algebraic integers of constant absolute value
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace UnitDistanceConstruction.Internal

/- Packing bound. If every conjugate of every element of a finite set `S` of algebraic
integers of a number field `K` has absolute value at most `R`, and `m > 2R`, then `S` has at most
`m ^ [K : ℚ]` elements. -/
private theorem card_le_pow_of_forall_norm_le {K : Type*} [Field K] [NumberField K]
    (S : Finset (𝓞 K)) {R : ℝ} {m : ℕ} (hm : 2 * R < m)
    (hS : ∀ x ∈ S, ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ R) : #S ≤ m ^ finrank ℚ K := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  obtain ⟨φ₀⟩ : Nonempty (K →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]; exact Module.finrank_pos
  have : Nonempty (K →ₐ[ℚ] ℂ) := ⟨φ₀.toRatAlgHom⟩
  have hR : 0 ≤ R := (norm_nonneg _).trans (hS x₀ hx₀ φ₀)
  have hm0 : (0 : ℝ) < m := by linarith
  set I : Ideal (𝓞 K) := Ideal.span {(m : 𝓞 K)} with hI
  have hinj : Set.InjOn (Ideal.Quotient.mk I) (S : Set (𝓞 K)) := by
    intro x hx y hy hxy
    rw [Ideal.Quotient.eq, hI, Ideal.mem_span_singleton] at hxy
    obtain ⟨z, hz⟩ := hxy
    by_contra hne
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hne
      rw [mul_zero, sub_eq_zero] at hz
      exact hz
    have hxyz : ((x : K) - (y : K)) = (m : K) * (z : K) := by
      have := congrArg (fun t : 𝓞 K => (t : K)) hz
      simpa using this
    have hlt : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z : K)‖ ≤ 2 * R / m := by
      intro σ
      have h1 : ‖σ ((x : K) - (y : K))‖ ≤ 2 * R := by
        rw [map_sub]
        calc ‖σ x - σ y‖ ≤ ‖σ (x : K)‖ + ‖σ (y : K)‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add (hS x hx σ.toRingHom) (hS y hy σ.toRingHom)
          _ = 2 * R := by ring
      rw [hxyz, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
      rw [le_div_iff₀ hm0]
      linarith [mul_comm (m : ℝ) ‖σ z‖]
    have hN : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz0
    have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hN
    have h2 : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (z : K)‖ := by
      have := Algebra.norm_eq_prod_embeddings ℚ ℂ (z : K)
      rw [← Algebra.coe_norm_int] at this
      have h' := congrArg norm this
      rw [norm_prod] at h'
      rw [← h']
      simp
    have h3 : ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (z : K)‖ ≤ (2 * R / m) ^ (Fintype.card (K →ₐ[ℚ] ℂ)) := by
      calc _ ≤ ∏ _σ : K →ₐ[ℚ] ℂ, (2 * R / m) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => hlt σ)
        _ = _ := by rw [Finset.prod_const, Finset.card_univ]
    have h4 : (2 * R / m) ^ (Fintype.card (K →ₐ[ℚ] ℂ)) < 1 :=
      pow_lt_one₀ (by positivity) ((div_lt_one hm0).mpr hm) Fintype.card_ne_zero
    linarith
  have hcard : Nat.card (𝓞 K ⧸ I) = m ^ finrank ℚ K := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hI, Ideal.absNorm_span_singleton]
    rw [show ((m : 𝓞 K)) = algebraMap ℤ (𝓞 K) (m : ℤ) by simp, Algebra.norm_algebraMap,
      RingOfIntegers.rank]
    simp
  have hm' : 0 < m := by exact_mod_cast hm0
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have := Fintype.ofFinite (𝓞 K ⧸ I)
  calc #S = #(S.image (Ideal.Quotient.mk I)) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (𝓞 K ⧸ I) := Finset.card_le_univ _
    _ = Nat.card (𝓞 K ⧸ I) := Nat.card_eq_fintype_card.symm
    _ = m ^ finrank ℚ K := hcard

/- Number fields of unbounded degree, each with exponentially many algebraic integers all of whose
conjugates have the same absolute value `Q`. -/
def ManyUnimodularIntegers : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∃ Q : ℝ, 0 < Q ∧ ∀ N : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (A : Finset (𝓞 K)), N ≤ finrank ℚ K ∧ c ^ finrank ℚ K ≤ #A ∧
      ∀ a ∈ A, ∀ φ : K →+* ℂ, ‖φ (a : K)‖ = Q

open Classical in
/- The sums of `k` elements of `A ∪ {0}`. -/
noncomputable def sumChain {K : Type*} [Field K] (A : Finset (𝓞 K)) : ℕ → Finset (𝓞 K)
  | 0 => {0}
  | k + 1 => sumChain A k + insert 0 A

theorem mem_sumChain_succ {K : Type*} [Field K] (A : Finset (𝓞 K)) (k : ℕ) (x : 𝓞 K) :
    x ∈ sumChain A (k + 1) ↔ ∃ y ∈ sumChain A k, ∃ a, (a = 0 ∨ a ∈ A) ∧ y + a = x := by
  simp only [sumChain, Finset.mem_add, Finset.mem_insert]

private theorem sumChain_subset_succ {K : Type*} [Field K] (A : Finset (𝓞 K)) (k : ℕ) :
    sumChain A k ⊆ sumChain A (k + 1) := fun x hx =>
  (mem_sumChain_succ A k x).2 ⟨x, hx, 0, Or.inl rfl, add_zero x⟩

theorem add_mem_sumChain_succ {K : Type*} [Field K] {A : Finset (𝓞 K)} {k : ℕ} {x a : 𝓞 K}
    (hx : x ∈ sumChain A k) (ha : a ∈ A) : x + a ∈ sumChain A (k + 1) :=
  (mem_sumChain_succ A k _).2 ⟨x, hx, a, Or.inr ha, rfl⟩

theorem subset_sumChain_one {K : Type*} [Field K] (A : Finset (𝓞 K)) : A ⊆ sumChain A 1 :=
  fun a ha => (mem_sumChain_succ A 0 a).2
    ⟨0, by simp [sumChain], a, Or.inr ha, zero_add a⟩

private theorem norm_le_of_mem_sumChain {K : Type*} [Field K] {A : Finset (𝓞 K)} {Q : ℝ} (hQ :
    0 ≤ Q)
    (hA : ∀ a ∈ A, ∀ φ : K →+* ℂ, ‖φ (a : K)‖ = Q) :
    ∀ k : ℕ, ∀ x ∈ sumChain A k, ∀ φ : K →+* ℂ, ‖φ (x : K)‖ ≤ k * Q
  | 0 => by
    intro x hx φ
    have : x = 0 := by simpa [sumChain] using hx
    simp [this]
  | k + 1 => by
    intro x hx φ
    obtain ⟨y, hy, a, ha, rfl⟩ := (mem_sumChain_succ A k x).1 hx
    have hy' := norm_le_of_mem_sumChain hQ hA k y hy φ
    have ha' : ‖φ (a : K)‖ ≤ Q := by
      rcases ha with rfl | ha
      · simpa using hQ
      · exact (hA a ha φ).le
    calc ‖φ ((y + a : 𝓞 K) : K)‖ = ‖φ (y : K) + φ (a : K)‖ := by simp
      _ ≤ ‖φ (y : K)‖ + ‖φ (a : K)‖ := norm_add_le _ _
      _ ≤ k * Q + Q := add_le_add hy' ha'
      _ = ((k + 1 : ℕ) : ℝ) * Q := by push_cast; ring

/- Counting unit distances along translations. -/
private theorem card_mul_card_div_two_le_unitDistNum {E : Type*} [MetricSpace E] [DecidableEq E]
    {α : Type*} [AddGroup α] (X Y A : Finset α) (f : α → E) (hf : Function.Injective f)
    (hXY : X ⊆ Y) (hXA : ∀ x ∈ X, ∀ a ∈ A, x + a ∈ Y)
    (hdist : ∀ x ∈ X, ∀ a ∈ A, dist (f x) (f (x + a)) = 1) :
    #X * #A / 2 ≤ unitDistNum (Y.image f) := by
  classical
  unfold unitDistNum distanceMultiplicity
  apply Nat.div_le_div_right
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => (f p.1, f (p.1 + p.2))) ?_ ?_
  · intro p hp
    have hp' := Finset.mem_product.mp hp
    have hd := hdist _ hp'.1 _ hp'.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
      ⟨Finset.mem_image_of_mem f (hXY hp'.1), Finset.mem_image_of_mem f (hXA _ hp'.1 _ hp'.2),
        ?_⟩, hd⟩
    intro heq
    have heq' : f p.1 = f (p.1 + p.2) := heq
    rw [heq', dist_self] at hd
    exact zero_ne_one hd
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    have h1 := hf hpq.1
    have h2 := hf hpq.2
    rw [h1] at h2
    exact Prod.ext h1 (add_left_cancel h2)

/- From unimodular integers to unit distances. -/
theorem exists_unitDist_of_manyUnimodularIntegers (h : ManyUnimodularIntegers) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))),
      N ≤ n ∧ P.card = n ∧ (n : ℝ) ^ (1 + δ) ≤ (unitDistNum P : ℝ) := by
  classical
  obtain ⟨c, hc, Q, hQ, hK⟩ := h
  set s : ℝ := Real.sqrt c with hs_def
  have hs : 1 < s := by
    rw [hs_def, Real.lt_sqrt zero_le_one]
    simpa using hc
  have hsc : s ^ 2 = c := Real.sq_sqrt (by linarith)
  obtain ⟨K₀, hK₀1, hK₀⟩ : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ 2 * K₀ * Q + 1 < s ^ (K₀ + 1) := by
    have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hs
    have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * Q + 1) by positivity))
    obtain ⟨j, hj⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨j, hj.2, ?_⟩
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.2
    have hspos : 0 < s ^ j := by positivity
    have h1 := hj.1
    rw [pow_one, div_lt_div_iff₀ hspos (by positivity)] at h1
    calc 2 * (j : ℝ) * Q + 1 ≤ j * (2 * Q + 1) := by nlinarith
      _ < s ^ j := by linarith
      _ ≤ s ^ (j + 1) := pow_le_pow_right₀ hs.le (Nat.le_succ j)
  set M : ℝ := 2 * K₀ * Q + 1 with hM_def
  have hK₀1' : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK₀1
  have hM : 1 < M := by rw [hM_def]; nlinarith
  set δ₀ : ℝ := Real.log s / Real.log M with hδ₀_def
  have hδ₀ : 0 < δ₀ := div_pos (Real.log_pos hs) (Real.log_pos hM)
  have hMδ : M ^ δ₀ = s := by
    rw [Real.rpow_def_of_pos (by linarith), hδ₀_def, mul_div_cancel₀ _ (Real.log_pos hM).ne',
      Real.exp_log (by linarith)]
  refine ⟨δ₀ / 2, by positivity, fun N => ?_⟩
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (max (N : ℝ) ((3 : ℝ) ^ (2 / δ₀))) hc
  obtain ⟨K, _, _, A, hn, hcA, hA⟩ := hK N₁
  set n := finrank ℚ K with hn_def
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hcn : max (N : ℝ) ((3 : ℝ) ^ (2 / δ₀)) < c ^ n :=
    lt_of_lt_of_le hN₁ (pow_le_pow_right₀ hc.le hn)
  have hA2 : s ^ (2 * n) ≤ #A := by rw [pow_mul, hsc]; exact hcA
  set B := sumChain A with hB_def
  have hBcard : ∀ k : ℕ, (#(B k) : ℝ) ≤ (2 * k * Q + 1) ^ n := by
    intro k
    have hlt : 2 * (k * Q) < ((⌊2 * (k * Q)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h1 := card_le_pow_of_forall_norm_le (B k) hlt (norm_le_of_mem_sumChain hQ.le hA k)
    calc (#(B k) : ℝ) ≤ ((⌊2 * (k * Q)⌋₊ + 1 : ℕ) : ℝ) ^ n := by exact_mod_cast h1
      _ ≤ (2 * k * Q + 1) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        have := Nat.floor_le (show 0 ≤ 2 * ((k : ℝ) * Q) by positivity)
        linarith
  have hB1 : (#A : ℝ) ≤ #(B 1) := by exact_mod_cast Finset.card_le_card (subset_sumChain_one A)
  obtain ⟨k, hk1, hkK, hk⟩ :
      ∃ k, 1 ≤ k ∧ k < K₀ ∧ (#(B (k + 1)) : ℝ) * s ^ n ≤ #(B k) * #A := by
    by_contra hcon
    push Not at hcon
    have hgrow : ∀ j, j + 1 ≤ K₀ → (#A : ℝ) * s ^ (n * j) ≤ #(B (j + 1)) := by
      intro j
      induction j with
      | zero => intro _; simpa using hB1
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        have hstep := hcon (j + 1) (by omega) (by omega)
        have hsn : 0 < s ^ n := by positivity
        have hmid : (#(B (j + 1)) : ℝ) * s ^ n ≤ #(B (j + 1 + 1)) := by
          have h3 : (#(B (j + 1)) : ℝ) * s ^ n * s ^ n ≤ #(B (j + 1 + 1)) * s ^ n := by
            calc (#(B (j + 1)) : ℝ) * s ^ n * s ^ n = #(B (j + 1)) * s ^ (2 * n) := by ring
              _ ≤ #(B (j + 1)) * #A := by gcongr
              _ ≤ #(B (j + 1 + 1)) * s ^ n := hstep.le
          exact le_of_mul_le_mul_right h3 hsn
        calc (#A : ℝ) * s ^ (n * (j + 1)) = #A * s ^ (n * j) * s ^ n := by ring
          _ ≤ #(B (j + 1)) * s ^ n := by gcongr
          _ ≤ #(B (j + 1 + 1)) := hmid
    have h1 := hgrow (K₀ - 1) (by omega)
    rw [show K₀ - 1 + 1 = K₀ by omega] at h1
    have h2 := hBcard K₀
    have h3 : M ^ n < (s ^ (K₀ + 1)) ^ n := pow_lt_pow_left₀ hK₀ (by linarith) (by omega)
    have h4 : (s ^ (K₀ + 1)) ^ n ≤ #A * s ^ (n * (K₀ - 1)) := by
      calc (s ^ (K₀ + 1)) ^ n = s ^ (2 * n) * s ^ (n * (K₀ - 1)) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            obtain ⟨r, rfl⟩ : ∃ r, K₀ = r + 1 := ⟨K₀ - 1, by omega⟩
            simp only [Nat.add_sub_cancel]
            ring
        _ ≤ #A * s ^ (n * (K₀ - 1)) := by gcongr
    linarith
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := by
    rw [← Fintype.card_pos_iff, NumberField.Embeddings.card]; exact Module.finrank_pos
  set e := Complex.orthonormalBasisOneI.repr with he
  set f : 𝓞 K → EuclideanSpace ℝ (Fin 2) := fun x => e (σ (x : K) / Q) with hf_def
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hf : Function.Injective f := by
    intro x y hxy
    have h1 : σ (x : K) / Q = σ (y : K) / Q := e.injective hxy
    rw [div_left_inj₀ hQ'] at h1
    exact RingOfIntegers.coe_injective (σ.injective h1)
  have hdist : ∀ x ∈ B k, ∀ a ∈ A, dist (f x) (f (x + a)) = 1 := by
    intro x _ a ha
    simp only [hf_def, LinearIsometryEquiv.dist_map, Complex.dist_eq]
    have : σ (x : K) / Q - σ ((x + a : 𝓞 K) : K) / Q = -(σ (a : K) / Q) := by
      push_cast
      rw [map_add]
      ring
    rw [this, norm_neg, norm_div, hA a ha σ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hQ, div_self hQ.ne']
  have hU := card_mul_card_div_two_le_unitDistNum (B k) (B (k + 1)) A f hf
    (sumChain_subset_succ A k) (fun x hx a ha => add_mem_sumChain_succ hx ha) hdist
  set P := (B (k + 1)).image f with hP_def
  have hPcard : #P = #(B (k + 1)) := Finset.card_image_of_injective _ hf
  have hBmono : ∀ j, #(B 1) ≤ #(B (j + 1)) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (Finset.card_le_card (sumChain_subset_succ A (j + 1)))
  have hpA : (#A : ℝ) ≤ #P := by
    rw [hPcard]
    exact hB1.trans (by exact_mod_cast hBmono k)
  refine ⟨#P, P, ?_, rfl, ?_⟩
  · have : (N : ℝ) < #P := by
      calc (N : ℝ) ≤ max (N : ℝ) ((3 : ℝ) ^ (2 / δ₀)) := le_max_left _ _
        _ < c ^ n := hcn
        _ ≤ #A := hcA
        _ ≤ #P := hpA
    exact_mod_cast this.le
  · set p : ℝ := (#P : ℝ) with hp_def
    have hp3 : (3 : ℝ) ^ (2 / δ₀) < p :=
      ((le_max_right _ _).trans_lt hcn).trans_le (hcA.trans hpA)
    have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp3
    have hpM : p ≤ M ^ n := by
      rw [hp_def, hPcard]
      refine (hBcard (k + 1)).trans (pow_le_pow_left₀ (by positivity) ?_ n)
      rw [hM_def]
      have : ((k + 1 : ℕ) : ℝ) ≤ K₀ := by exact_mod_cast hkK
      nlinarith
    have hpδ : p ^ δ₀ ≤ s ^ n := by
      calc p ^ δ₀ ≤ (M ^ n) ^ δ₀ := Real.rpow_le_rpow hp0.le hpM hδ₀.le
        _ = (M ^ δ₀) ^ n := (Real.rpow_pow_comm (by linarith) δ₀ n).symm
        _ = s ^ n := by rw [hMδ]
    have hp3' : 3 < p ^ (δ₀ / 2) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hp3 (show 0 < δ₀ / 2 by positivity)
      rwa [← Real.rpow_mul (by norm_num), show 2 / δ₀ * (δ₀ / 2) = 1 by field_simp,
        Real.rpow_one] at h1
    have hX1 : 1 ≤ p ^ (1 + δ₀ / 2) := Real.one_le_rpow (by
      have : (1 : ℝ) ≤ 3 ^ (2 / δ₀) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith) (by positivity)
    have hsplit : p ^ (1 + δ₀) = p ^ (1 + δ₀ / 2) * p ^ (δ₀ / 2) := by
      rw [← Real.rpow_add hp0]; ring_nf
    have hsplit2 : p ^ (1 + δ₀) = p * p ^ δ₀ := by
      rw [Real.rpow_add hp0, Real.rpow_one]
    have hkey : 3 * p ^ (1 + δ₀ / 2) ≤ (#(B k) : ℝ) * #A := by
      calc 3 * p ^ (1 + δ₀ / 2) ≤ p ^ (δ₀ / 2) * p ^ (1 + δ₀ / 2) := by gcongr
        _ = p * p ^ δ₀ := by rw [mul_comm, ← hsplit, hsplit2]
        _ ≤ p * s ^ n := by gcongr
        _ = (#(B (k + 1)) : ℝ) * s ^ n := by rw [hp_def, hPcard]
        _ ≤ #(B k) * #A := hk
    have hdiv : ((#(B k) * #A : ℕ) : ℝ) ≤ 2 * ((#(B k) * #A / 2 : ℕ) : ℝ) + 1 := by
      have h1 := Nat.div_add_mod (#(B k) * #A) 2
      have h2 := Nat.mod_lt (#(B k) * #A) (show 0 < 2 by norm_num)
      have h3 : ((#(B k) * #A % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp h2
      have h4 : ((#(B k) * #A : ℕ) : ℝ) =
          2 * ((#(B k) * #A / 2 : ℕ) : ℝ) + ((#(B k) * #A % 2 : ℕ) : ℝ) := by
        exact_mod_cast h1.symm
      linarith
    have hU' : ((#(B k) * #A / 2 : ℕ) : ℝ) ≤ (unitDistNum P : ℝ) := by exact_mod_cast hU
    push_cast at hdiv
    linarith

end UnitDistanceConstruction.Internal
