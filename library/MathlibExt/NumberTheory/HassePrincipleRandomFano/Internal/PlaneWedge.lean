/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneBasic
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Cross
public import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiSecondTheorem
public import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant

/-!
# A Gram determinant bound for primitive points without short independent relations
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open Finset Matrix RealInnerProductSpace

variable {n : ℕ}

/-- Points with `n` independent integer relations of length at most `K`. -/
def BalP (K : ℝ) (x : Fin (n + 1) → ℤ) : Prop :=
  ∃ ℓ : Fin n → Fin (n + 1) → ℤ, LinearIndependent ℝ (fun j => iv (ℓ j)) ∧
    ∀ j, ⟪iv (ℓ j), iv x⟫ = 0 ∧ ‖iv (ℓ j)‖ ≤ K

/-- Real linear independence of the embedded integer vectors implies real linear independence of
their coordinatewise casts. -/
lemma linIndep_cast_of_iv {k : ℕ} {t : Fin k → Fin (n + 1) → ℤ}
    (h : LinearIndependent ℝ (fun j => iv (t j))) :
    LinearIndependent ℝ (fun j i => (t j i : ℝ)) := by
  have := h.map' (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext j i
  simp [iv_apply, WithLp.linearEquiv_apply]

private lemma linIndep_iv_of_cast {k : ℕ} {t : Fin k → Fin (n + 1) → ℤ}
    (h : LinearIndependent ℝ (fun j => (Int.cast ∘ t j : Fin (n + 1) → ℝ))) :
    LinearIndependent ℝ (fun j => iv (t j)) := by
  have := h.map' (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext j
  rfl

private lemma norm_iv_sq (y : Fin (n + 1) → ℤ) : ‖iv y‖ ^ 2 = ∑ i, (y i : ℝ) * y i := by
  rw [← real_inner_self_eq_norm_sq, inner_iv]

/-- The matrix of the quadratic form `|v|² + C (v · X)²`. -/
private noncomputable def wForm (X : Fin (n + 1) → ℝ) (C : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 + replicateCol (Fin 1) (C • X) * replicateRow (Fin 1) X

private lemma wForm_apply (X : Fin (n + 1) → ℝ) (C : ℝ) (v : Fin (n + 1) → ℝ) :
    v ⬝ᵥ wForm X C *ᵥ v = (∑ i, v i * v i) + C * (∑ i, v i * X i) ^ 2 := by
  simp only [wForm, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec]
  have h1 : replicateRow (Fin 1) X *ᵥ v = fun _ => ∑ i, X i * v i := by
    funext j; simp [Matrix.mulVec, dotProduct]
  rw [h1]
  have h2 : replicateCol (Fin 1) (C • X) *ᵥ (fun _ : Fin 1 => ∑ i, X i * v i) =
      fun i => C * X i * ∑ j, X j * v j := by
    funext i; simp [Matrix.mulVec, dotProduct]
  rw [h2]
  simp only [dotProduct]
  congr 1
  have e : ∑ j, X j * v j = ∑ j, v j * X j := Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, sq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma wForm_posDef (X : Fin (n + 1) → ℝ) {C : ℝ} (hC : 0 ≤ C) : (wForm X C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [wForm, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_replicateRow,
      Matrix.conjTranspose_replicateCol]
    congr 1
    ext i j
    simp [Matrix.mul_apply, mul_comm, mul_left_comm]
  · have hv' : 0 < ∑ i, v i * v i := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv (funext fun i => h i)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i))
    have := wForm_apply X C v
    simp only [star_trivial] at *
    rw [this]
    positivity

private lemma wForm_det (X : Fin (n + 1) → ℝ) (C : ℝ) :
    (wForm X C).det = 1 + C * ∑ i, X i * X i := by
  rw [wForm]
  refine (det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (C • X) X).trans ?_
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma cross_cast {k : ℕ} (u : Fin k → Fin (k + 1) → ℤ) (i : Fin (k + 1)) :
    ((FanoCross.cross u i : ℤ) : ℝ) = FanoCross.cross (fun a b => (u a b : ℝ)) i := by
  unfold FanoCross.cross
  rw [show ((Matrix.det (FanoCross.withLast u (Pi.single i 1)) : ℤ) : ℝ) =
    (Int.castRingHom ℝ) (Matrix.det (FanoCross.withLast u (Pi.single i 1))) from rfl,
    RingHom.map_det]
  congr 1
  ext r j
  refine Fin.lastCases ?_ (fun r => ?_) r
  · simp [FanoCross.withLast, Pi.single_apply]
  · simp [FanoCross.withLast]

/-- For `K > 0`, a primitive `x` in dimension `m + 2` without `m + 1` independent integer relations
of length at most `K` admits an integer vector `z` with
`0 < G (iv x) (iv z) ≤ 2 (m + 2)^(m + 2) |x|² / K²`. -/
theorem exists_wedge_small {m : ℕ} {x : Fin (m + 2) → ℤ} (hx : Prim x) {K : ℝ}
    (hK : 0 < K) (hnb : ¬ BalP K x) :
    ∃ z : Fin (m + 2) → ℤ, 0 < G (iv x) (iv z) ∧
      G (iv x) (iv z) ≤ 2 * ((m + 2 : ℕ) : ℝ) ^ (m + 2) * ‖iv x‖ ^ 2 / K ^ 2 := by
  classical
  set X : Fin (m + 2) → ℝ := fun i => (x i : ℝ)
  set P := ∑ i, X i * X i
  have hx0 := prim_ne hx
  have hP1 : 1 ≤ P := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
    have h1 : (1 : ℝ) ≤ X i * X i := by
      have : (1 : ℤ) ≤ x i * x i := by nlinarith [mul_self_pos.mpr hi]
      simp only [X]; exact_mod_cast this
    exact h1.trans (Finset.single_le_sum (f := fun j => X j * X j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i))
  set C := P + 1
  have hC : 0 < C := by linarith
  set Y := wForm X C
  have hY : Y.PosDef := wForm_posDef X hC.le
  obtain ⟨v, hv⟩ := Matrix.exists_isGreedyMinima hY
  set V : Fin (m + 2) → Fin (m + 2) → ℝ := fun k => (Int.cast ∘ v k : Fin (m + 2) → ℝ)
  set lam : Fin (m + 2) → ℝ := fun k => V k ⬝ᵥ Y *ᵥ V k
  have hlam : ∀ k, lam k = (∑ i, V k i * V k i) + C * (∑ i, V k i * X i) ^ 2 :=
    fun k => wForm_apply X C (V k)
  have hdot : ∀ k, (∑ i, V k i * X i) = ((∑ i, v k i * x i : ℤ) : ℝ) := fun k => by
    push_cast; rfl
  obtain ⟨t, htli0, htr0⟩ := trivial_relations hx0
  have htli : LinearIndependent ℝ (fun j i => (t j i : ℝ)) := linIndep_cast_of_iv htli0
  have htr : ∀ j, ∑ i, t j i * x i = 0 ∧ ∑ i, (t j i : ℝ) * t j i ≤ ∑ i, (x i : ℝ) * x i := by
    intro j
    obtain ⟨h1, h2⟩ := htr0 j
    refine ⟨?_, ?_⟩
    · rw [inner_iv_int] at h1; exact_mod_cast h1
    · rw [← norm_iv_sq, ← norm_iv_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hrel : ∀ k : Fin (m + 2), k.val < m + 1 → ∑ i, v k i * x i = 0 := by
    intro k hk
    by_contra hne
    have hge : C ≤ lam k := by
      rw [hlam, hdot]
      have : (1 : ℝ) ≤ ((∑ i, v k i * x i : ℤ) : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ (∑ i, v k i * x i) ^ 2 := by nlinarith [sq_pos_of_ne_zero hne]
        exact_mod_cast this
      nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_self_nonneg (V k i)]
    obtain ⟨j, hj⟩ : ∃ j, (Int.cast ∘ t j : Fin (m + 2) → ℝ) ∉
        Submodule.span ℝ ((fun i => (Int.cast ∘ v i : Fin (m + 2) → ℝ)) '' Set.Iio k) := by
      by_contra hall; push Not at hall
      have hle : Submodule.span ℝ (Set.range fun j => (Int.cast ∘ t j : Fin (m + 2) → ℝ)) ≤
          Submodule.span ℝ ((fun i => (Int.cast ∘ v i : Fin (m + 2) → ℝ)) '' Set.Iio k) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hall)
      have h1 := finrank_span_eq_card htli
      have h2 : Module.finrank ℝ (Submodule.span ℝ
          ((fun i => (Int.cast ∘ v i : Fin (m + 2) → ℝ)) '' Set.Iio k)) ≤ k.val := by
        rw [Set.image_eq_range]
        have := finrank_range_le_card (R := ℝ)
          (fun i : Set.Iio k => (Int.cast ∘ v i : Fin (m + 2) → ℝ))
        simpa [Set.finrank] using this
      have h3 := Submodule.finrank_mono hle
      have h1' : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j => (Int.cast ∘ t j :
          Fin (m + 2) → ℝ))) = m + 1 := by
        have e : (fun j => (Int.cast ∘ t j : Fin (m + 2) → ℝ)) = fun j i => (t j i : ℝ) := rfl
        rw [e, h1, Fintype.card_fin]
      omega
    have hle := hv.le_of_notMem_span k (t j) hj
    have htj : (Int.cast ∘ t j : Fin (m + 2) → ℝ) ⬝ᵥ Y *ᵥ (Int.cast ∘ t j) ≤ P := by
      rw [wForm_apply]
      have h0 : ∑ i, (Int.cast ∘ t j : Fin (m + 2) → ℝ) i * X i = 0 := by
        have := (htr j).1
        simp only [Function.comp_apply, X]; exact_mod_cast this
      rw [h0]; simpa using (htr j).2
    have : lam k ≤ P := hle.trans htj
    linarith
  -- the relation vectors: the first `m + 1` minima
  have hli := hv.linearIndependent
  have hrelR : ∀ k : Fin (m + 2), k.val < m + 1 → ∑ i, V k i * X i = 0 := fun k hk => by
    rw [hdot, hrel k hk]; simp
  have hlamR : ∀ k : Fin (m + 2), k.val < m + 1 → lam k = ∑ i, V k i * V k i := fun k hk => by
    rw [hlam, hrelR k hk]; ring
  -- the last minimum is not a relation
  have hlast : ∑ i, v (Fin.last (m + 1)) i * x i ≠ 0 := by
    intro h0
    apply hv.notMem_span (Fin.last (m + 1))
    let φ : (Fin (m + 2) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun c => ∑ i, c i * X i
        map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r a => by simp [Finset.mul_sum, mul_assoc] }
    set S := Submodule.span ℝ ((fun i => (Int.cast ∘ v i : Fin (m + 2) → ℝ)) ''
      Set.Iio (Fin.last (m + 1)))
    have hSle : S ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact hrelR k (by simpa [Fin.lt_def] using hk)
    have hφ : Function.Surjective φ := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
      intro r
      refine ⟨Pi.single i (r / X i), ?_⟩
      have hXi : X i ≠ 0 := by simp only [X]; exact_mod_cast hi
      simp [φ, Pi.single_apply, hXi]
    have hker : Module.finrank ℝ (LinearMap.ker φ) = m + 1 := by
      have := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.mpr hφ, finrank_top, Module.finrank_self,
        Module.finrank_fin_fun] at this
      omega
    have hS : Module.finrank ℝ S = m + 1 := by
      have hIio : (fun i => (Int.cast ∘ v i : Fin (m + 2) → ℝ)) '' Set.Iio (Fin.last (m + 1)) =
          Set.range fun j : Fin (m + 1) => (Int.cast ∘ v j.castSucc : Fin (m + 2) → ℝ) := by
        ext y; constructor
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k.castPred (Fin.ne_last_of_lt hk), by simp⟩
        · rintro ⟨j, rfl⟩
          exact ⟨j.castSucc, Fin.castSucc_lt_last j, rfl⟩
      change Module.finrank ℝ (Submodule.span ℝ ((fun i => (Int.cast ∘ v i : Fin (m + 2) → ℝ)) ''
        Set.Iio (Fin.last (m + 1)))) = m + 1
      have hli' : LinearIndependent ℝ (fun j : Fin (m + 1) =>
          (Int.cast ∘ v j.castSucc : Fin (m + 2) → ℝ)) := hli.comp _ (Fin.castSucc_injective _)
      rw [hIio, finrank_span_eq_card hli', Fintype.card_fin]
    have heq : S = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq hSle (by rw [hS, hker])
    rw [heq, LinearMap.mem_ker]
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, X]
    exact_mod_cast h0
  have hlamlast : C ≤ lam (Fin.last (m + 1)) := by
    rw [hlam, hdot]
    have : (1 : ℝ) ≤ ((∑ i, v (Fin.last (m + 1)) i * x i : ℤ) : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ (∑ i, v (Fin.last (m + 1)) i * x i) ^ 2 := by
        nlinarith [sq_pos_of_ne_zero hlast]
      exact_mod_cast this
    nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      mul_self_nonneg (V (Fin.last (m + 1)) i)]
  -- the `(m+1)`-th minimum is long
  set km : Fin (m + 2) := (Fin.last m).castSucc
  have hkm : km.val < m + 1 := by simp [km]
  have hlong : K ^ 2 < lam km := by
    by_contra hle; push Not at hle
    apply hnb
    refine ⟨fun j => v j.castSucc, linIndep_iv_of_cast (hli.comp _ (Fin.castSucc_injective _)),
      fun j => ⟨?_, ?_⟩⟩
    · rw [inner_iv_int, hrel j.castSucc (by have := j.isLt; simp only [Fin.val_castSucc]; omega)]
      simp
    · have hmono : lam j.castSucc ≤ lam km := hv.monotone (by
        simp only [km, Fin.le_def, Fin.val_castSucc, Fin.val_last]; omega)
      rw [hlamR j.castSucc (by have := j.isLt; simp only [Fin.val_castSucc]; omega)] at hmono
      have hsq : ‖iv (v j.castSucc)‖ ^ 2 ≤ K ^ 2 := by
        rw [norm_iv_sq]
        have : ∑ i, ((v j.castSucc i : ℤ) : ℝ) * (v j.castSucc i : ℝ) =
            ∑ i, V j.castSucc i * V j.castSucc i := by simp only [V, Function.comp_apply]
        rw [this]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hK.le (by norm_num : 2 ≠ 0)).mp hsq
  -- Minkowski's second theorem
  have hmink := hv.prod_le_pow_mul_det hY
  rw [wForm_det] at hmink
  have hpos : ∀ k, 0 < lam k := fun k => hv.pos hY k
  -- the short relations `w`
  set w : Fin m → Fin (m + 2) → ℝ := fun j => V j.castSucc.castSucc
  have hw : LinearIndependent ℝ w :=
    hli.comp _ ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  have hwx : ∀ j, ∑ i, w j i * X i = 0 := fun j =>
    hrelR _ (by have := j.isLt; simp only [Fin.val_castSucc]; omega)
  have hprod : (∏ j : Fin m, lam j.castSucc.castSucc) * lam km * lam (Fin.last (m + 1)) =
      ∏ k, lam k := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  have hP0 : P ≠ 0 := by linarith
  have hsmall : ∏ j : Fin m, lam j.castSucc.castSucc ≤
      ((m + 2 : ℕ) : ℝ) ^ (m + 2) * (1 + C * P) / (K ^ 2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 0 ≤ ∏ j : Fin m, lam j.castSucc.castSucc :=
      Finset.prod_nonneg fun j _ => (hpos _).le
    calc (∏ j : Fin m, lam j.castSucc.castSucc) * (K ^ 2 * C) ≤
        (∏ j : Fin m, lam j.castSucc.castSucc) * (lam km * lam (Fin.last (m + 1))) := by
          have := mul_le_mul hlong.le hlamlast hC.le (hpos km).le
          exact mul_le_mul_of_nonneg_left this h1
      _ = ∏ k, lam k := by rw [← hprod]; ring
      _ ≤ _ := hmink
  -- Hadamard
  have hgram_le : (FanoCross.gramMat w).det ≤ ∏ j : Fin m, lam j.castSucc.castSucc := by
    have hpsd : (FanoCross.gramMat w).PosSemidef := by
      have : FanoCross.gramMat w = (Matrix.of w) * (Matrix.of w)ᴴ := by
        ext i j; simp [FanoCross.gramMat, Matrix.mul_apply]
      rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
    refine (hpsd.det_le_prod_diag).trans (le_of_eq ?_)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hlamR _ (by have := j.isLt; simp only [Fin.val_castSucc]; omega)]
    simp [FanoCross.gramMat, w]
  -- the cross product
  obtain ⟨x', hx'⟩ := prim_bezout hx
  set uZ : Fin (m + 1) → Fin (m + 2) → ℤ := Fin.lastCases x' fun j => v j.castSucc.castSucc
  set z := FanoCross.cross uZ
  have hzcast : (fun i => (z i : ℝ)) = FanoCross.cross (Fin.lastCases (fun i => (x' i : ℝ)) w) := by
    funext i
    rw [cross_cast]
    congr 1
    funext a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · simp [uZ]
    · simp [uZ, w, V]
  have hxx' : ∑ i, X i * (x' i : ℝ) = 1 := by
    have h1 : (∑ i, x i * x' i) = 1 := by
      rw [← hx']; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [X]; exact_mod_cast h1
  have hgc := FanoCross.gram_cross w X (fun i => (x' i : ℝ)) hwx hxx' hw
  rw [← hzcast] at hgc
  have hgram_eq : G (iv x) (iv z) = (FanoCross.gramMat w).det := by
    rw [← hgc]
    simp only [G, inner_iv, X, sq]
  have hGpos := FanoCross.gramMat_det_pos w X (by linarith) hwx hw
  refine ⟨z, by rw [hgram_eq]; exact hGpos, ?_⟩
  rw [hgram_eq]
  refine hgram_le.trans (hsmall.trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hCP : 1 + C * P ≤ 2 * C * P := by nlinarith
  have : ((m + 2 : ℕ) : ℝ) ^ (m + 2) * (1 + C * P) * K ^ 2 ≤
      2 * ((m + 2 : ℕ) : ℝ) ^ (m + 2) * P * (K ^ 2 * C) := by
    have h0 : 0 ≤ ((m + 2 : ℕ) : ℝ) ^ (m + 2) * K ^ 2 := by positivity
    nlinarith
  rw [norm_iv_sq]
  simpa [P, X] using this

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
