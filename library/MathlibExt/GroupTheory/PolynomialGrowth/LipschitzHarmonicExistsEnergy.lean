/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowth.LipschitzHarmonicExistsFolner

/-!
# Approximately harmonic functions of bounded gradient

Let `P` be a finite generating family of an infinite group `G` of polynomial growth, with `k`
signed letters, averaging operator `M` and lazy random walk operator `T = (1 + M) / 2` on `ℓ²(G)`.
We construct, for every `ε > 0`, a function `h : G → ℝ` with `|h (x s) - h x| ≤ 2 k`,
`|Δh| ≤ ε` and `h 1 - h s₀ ≥ 2` for some signed letter `s₀`. Pointwise limits of such functions as
`ε` tends to zero are nonconstant Lipschitz harmonic functions.

The construction adapts T. Tao, "A proof of Gromov's theorem", What's new (blog), 2010, §2. Choose
`K ∈ ℕ` with `K > 64 k³ / ε²`. Start from an almost invariant unit vector `F` (`K ‖F - M F‖ ≤ 1/4`)
and an `N ≥ K` with `‖T^N F‖² ≤ 1/4`. The vector `u = ∑_{j < N} T^{2j} F` has `‖u - M u‖ ≤ 4` and
energy `⟪u - M u, u⟫ ≥ K / 2`. After normalizing the energy to `1`, the Dirichlet identity
`∑ₛ ‖u - R_s u‖² = 2 k ⟪u - M u, u⟫` bounds every `‖u - R_s u‖²` by `2 k` and gives a letter `s₀`
with `‖u - R_{s₀} u‖² ≥ 2`. The convolution `h x = ⟪u - R_{s₀} u, R_x u⟫` is then the required
function, since `R_x` is an isometry.

## Main results

* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.sum_norm_sub_rightTranslate_sq`: the
  Dirichlet identity.
* `MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk.exists_approx_harmonic`: approximately
  harmonic functions of bounded gradient with a fixed gap along one edge.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk

open Group Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {G ι : Type*} [Group G]

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a symmetric operator `A` and `m + n = 2 p`, `⟪A^m u, A^n u⟫ = ‖A^p u‖²`. -/
private theorem inner_pow_apply_pow_apply {A : E →L[ℝ] E} (hA : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    {m n p : ℕ} (h : m + n = p + p) (u : E) : ⟪(A ^ m) u, (A ^ n) u⟫ = ‖(A ^ p) u‖ ^ 2 := by
  rw [inner_pow_apply_left hA, ← real_inner_self_eq_norm_sq, inner_pow_apply_left hA]
  congr 1
  have h1 : (A ^ m) ((A ^ n) u) = (A ^ (m + n)) u := by rw [pow_add]; rfl
  have h2 : (A ^ p) ((A ^ p) u) = (A ^ (p + p)) u := by rw [pow_add]; rfl
  rw [h1, h2, h]

end Operator

variable [Fintype ι] (P : Generators G ι)

/-- **Energy from slow decay.** Let `T` be the lazy random walk operator. If `F` is a unit vector
with `K ‖F - M F‖ ≤ 1/4` and `‖T^N F‖² ≤ 1/4` for some `N ≥ K`, then `u = ∑_{j < N} T^{2j} F`
satisfies `‖u - M u‖ ≤ 4` while its energy `⟪u - M u, u⟫` is at least `K / 2`. -/
private theorem exists_energy_ge {F : L2 G} (hF : ‖F‖ = 1) {K N : ℕ} (hKN : K ≤ N)
    (hδ : K * ‖F - avgOp P F‖ ≤ 1 / 4) (hN : ‖(lazyOp P ^ N) F‖ ^ 2 ≤ 1 / 4) :
    ∃ u : L2 G, ‖u - avgOp P u‖ ≤ 4 ∧ (K : ℝ) / 2 ≤ ⟪u - avgOp P u, u⟫ := by
  set T := lazyOp P with hTdef
  set δ := ‖F - avgOp P F‖ with hδdef
  have hT1 : ∀ u, ‖T u‖ ≤ ‖u‖ := norm_lazyOp_apply_le P
  have hsymm : ∀ u v, ⟪T u, v⟫ = ⟪u, T v⟫ := inner_lazyOp_left P
  set a : ℕ → ℝ := fun j => ‖(T ^ j) F‖ ^ 2 with hadef
  have ha_anti : ∀ {i j}, i ≤ j → a j ≤ a i := fun hij => by
    simp only [hadef]
    gcongr
    exact norm_pow_apply_le_of_le hT1 hij F
  have ha_le : ∀ j, a j ≤ 1 := fun j => by
    simp only [hadef]
    have := norm_pow_apply_le hT1 j F
    rw [hF] at this
    have := norm_nonneg ((T ^ j) F)
    nlinarith
  -- consecutive terms differ by at most `δ`
  have hstep : ∀ j, a j - a (j + 1) ≤ δ := by
    intro j
    have hx := norm_pow_apply_le hT1 j F
    have hy := norm_pow_apply_le hT1 (j + 1) F
    rw [hF] at hx hy
    have hdiff : ‖(T ^ j) F‖ - ‖(T ^ (j + 1)) F‖ ≤ δ / 2 := by
      have h1 : (T ^ (j + 1)) F = (T ^ j) (T F) := by rw [pow_succ]; rfl
      have h2 : (T ^ j) F - (T ^ (j + 1)) F = (T ^ j) (F - T F) := by rw [h1, map_sub]
      have h3 : ‖F - T F‖ = δ / 2 := by
        rw [sub_lazyOp_apply, norm_smul, hδdef]; norm_num; ring
      calc ‖(T ^ j) F‖ - ‖(T ^ (j + 1)) F‖ ≤ ‖(T ^ j) F - (T ^ (j + 1)) F‖ :=
            norm_sub_norm_le _ _
        _ = ‖(T ^ j) (F - T F)‖ := by rw [h2]
        _ ≤ ‖F - T F‖ := norm_pow_apply_le hT1 j _
        _ = δ / 2 := h3
    have hmono := ha_anti (Nat.le_succ j)
    simp only [hadef] at hmono ⊢
    have hx0 := norm_nonneg ((T ^ j) F)
    have hy0 := norm_nonneg ((T ^ (j + 1)) F)
    have hδ0 : 0 ≤ δ := norm_nonneg _
    nlinarith
  have hlow : ∀ j, 1 - j * δ ≤ a j := by
    intro j
    induction j with
    | zero => simp [hadef, hF]
    | succ j ih =>
      have := hstep j
      push_cast
      linarith
  -- the vector `u`
  set Q := T ^ 2 with hQdef
  set u := ∑ j ∈ Finset.range N, (Q ^ j) F with hudef
  have hQpow : ∀ j, Q ^ j = T ^ (2 * j) := fun j => by rw [hQdef, ← pow_mul]
  have hQu : u - Q u = F - (Q ^ N) F := by
    have : Q u = ∑ j ∈ Finset.range N, (Q ^ (j + 1)) F := by
      rw [hudef, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      rfl
    rw [this, hudef, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_sub' (fun j => (Q ^ j) F) N]
    simp
  -- energy of `u` for `Q`
  have hEQ : ⟪u - Q u, u⟫ = ∑ j ∈ Finset.range N, (a j - a (N + j)) := by
    rw [hQu, hudef, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sub_left, hQpow, hQpow]
    have e1 : ⟪F, (T ^ (2 * j)) F⟫ = a j := by
      have := inner_pow_apply_pow_apply hsymm (m := 0) (n := 2 * j) (p := j) (by ring) F
      simpa using this
    have e2 : ⟪(T ^ (2 * N)) F, (T ^ (2 * j)) F⟫ = a (N + j) :=
      inner_pow_apply_pow_apply hsymm (by ring) F
    rw [e1, e2]
  have hEQ_ge : (K : ℝ) / 2 ≤ ⟪u - Q u, u⟫ := by
    rw [hEQ]
    have hnn : ∀ j ∈ Finset.range N, 0 ≤ a j - a (N + j) := fun j _ => by
      have := ha_anti (show j ≤ N + j by omega); linarith
    calc (K : ℝ) / 2 = ∑ _j ∈ Finset.range K, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Finset.range K, (a j - a (N + j)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjK : (j : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hj).le
          have h1 := hlow j
          have h2 := ha_anti (show N ≤ N + j by omega)
          have hδ0 : 0 ≤ δ := norm_nonneg _
          have : (j : ℝ) * δ ≤ K * δ := mul_le_mul_of_nonneg_right hjK hδ0
          linarith
      _ ≤ ∑ j ∈ Finset.range N, (a j - a (N + j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKN)
            fun j hj _ => hnn j hj
  -- comparison of the energies for `Q` and for `M`
  set M := avgOp P with hMdef
  have hTu : T u = (2⁻¹ : ℝ) • (u + M u) := lazyOp_apply P u
  have hQu' : Q u = T (T u) := by rw [hQdef, pow_two]; rfl
  have hEcomp : ⟪u - Q u, u⟫ ≤ ⟪u - M u, u⟫ := by
    have e : ⟪u - Q u, u⟫ = ‖u‖ ^ 2 - ‖T u‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hQu', hsymm (T u) u,
        real_inner_self_eq_norm_sq]
    rw [e, hTu, norm_smul, mul_pow, norm_add_sq_real, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm]
    have h2 : ‖(2⁻¹ : ℝ)‖ ^ 2 = 4⁻¹ := by norm_num
    rw [h2]
    have := norm_sub_sq_real u (M u)
    have := sq_nonneg ‖u - M u‖
    have := real_inner_comm u (M u)
    linarith
  -- the norm bound
  set w := u - T u with hwdef
  have hw2 : u - M u = (2 : ℝ) • w := by
    rw [hwdef, sub_lazyOp_apply, smul_smul, hMdef]; norm_num
  have hwTw : u - Q u = w + T w := by
    rw [hQu', hwdef, map_sub]; abel
  have hwle : ‖w‖ ≤ 2 := by
    have h1 : ‖w‖ ^ 2 ≤ ‖w + T w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_comm]
      have := inner_lazyOp_self_nonneg P w
      have := sq_nonneg ‖T w‖
      linarith
    have h2 : ‖w + T w‖ ≤ 2 := by
      rw [← hwTw, hQu]
      have := norm_pow_apply_le hT1 (2 * N) F
      rw [← hQpow] at this
      calc ‖F - (Q ^ N) F‖ ≤ ‖F‖ + ‖(Q ^ N) F‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [hF] at this ⊢; linarith
    have := norm_nonneg (w + T w)
    nlinarith [norm_nonneg w]
  refine ⟨u, ?_, hEQ_ge.trans hEcomp⟩
  rw [hw2, norm_smul]
  norm_num
  linarith

/-- `∑ₛ R_s u = k • M u`, where `k` is the number of signed letters. -/
private theorem sum_rightTranslate_eq (hk : 0 < Fintype.card (ι × Bool)) (u : L2 G) :
    ∑ s : ι × Bool, rightTranslate (letter P s) u =
      (Fintype.card (ι × Bool) : ℝ) • avgOp P u := by
  have hk' : (Fintype.card (ι × Bool) : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [avgOp_apply', smul_smul, mul_inv_cancel₀ hk', one_smul]

/-- **Dirichlet identity.** `∑ₛ ‖u - R_s u‖² = 2 k ⟪u - M u, u⟫`, where `k` is the number of
signed letters. -/
theorem sum_norm_sub_rightTranslate_sq (hk : 0 < Fintype.card (ι × Bool)) (u : L2 G) :
    ∑ s : ι × Bool, ‖u - rightTranslate (letter P s) u‖ ^ 2 =
      2 * Fintype.card (ι × Bool) * ⟪u - avgOp P u, u⟫ := by
  have h : ∀ s : ι × Bool, ‖u - rightTranslate (letter P s) u‖ ^ 2 =
      2 * ‖u‖ ^ 2 - 2 * ⟪u, rightTranslate (letter P s) u⟫ := fun s => by
    rw [norm_sub_sq_real, LinearIsometry.norm_map]; ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← inner_sum, sum_rightTranslate_eq P hk, real_inner_smul_right,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Approximately harmonic functions.** If `G` is infinite and `P` has polynomial growth, then
for every `ε > 0` there are a signed letter `s₀` and a function `h : G → ℝ` whose differences along
the edges of the Cayley graph are at most `2 k` in absolute value (`k` the number of signed
letters), whose Laplacian has absolute value at most `ε` at every point, and with
`h 1 - h s₀ ≥ 2`. -/
theorem exists_approx_harmonic [Infinite G] [Nonempty ι] (hP : P.HasPolynomialGrowth) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (s₀ : ι × Bool) (h : G → ℝ),
      (∀ x s, |h (x * letter P s) - h x| ≤ 2 * (Fintype.card (ι × Bool) : ℝ)) ∧
      (∀ x, |laplacian P h x| ≤ ε) ∧ 2 ≤ h 1 - h (letter P s₀) := by
  set k : ℝ := (Fintype.card (ι × Bool) : ℝ) with hkdef
  have hkn : 0 < Fintype.card (ι × Bool) := Fintype.card_pos
  have hk : 0 < k := Nat.cast_pos.mpr hkn
  obtain ⟨K, hK⟩ := exists_nat_gt (64 * k ^ 3 / ε ^ 2)
  have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨F, hF1, hFδ⟩ := exists_norm_sub_avgOp_le hP (δ := 1 / (4 * K)) (by positivity)
  have hδ : K * ‖F - avgOp P F‖ ≤ 1 / 4 := by
    calc (K : ℝ) * ‖F - avgOp P F‖ ≤ K * (1 / (4 * K)) := by gcongr
      _ = 1 / 4 := by field_simp
  obtain ⟨N, hN, hNK⟩ := ((tendsto_norm_lazyOp_pow_sq P F).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num))).and (eventually_ge_atTop K)
    |>.exists
  obtain ⟨u, hu4, huE⟩ := exists_energy_ge P hF1 hNK hδ hN
  set M := avgOp P with hMdef
  set A := ⟪u - M u, u⟫ with hAdef
  have hA : 0 < A := lt_of_lt_of_le (by positivity) huE
  set c : ℝ := (Real.sqrt A)⁻¹ with hcdef
  have hc2 : c ^ 2 = A⁻¹ := by rw [hcdef, inv_pow, Real.sq_sqrt hA.le]
  set Ĝ : L2 G := c • u with hĜdef
  have hGM : Ĝ - M Ĝ = c • (u - M u) := by rw [hĜdef, map_smul, smul_sub]
  have hE1 : ⟪Ĝ - M Ĝ, Ĝ⟫ = 1 := by
    rw [hGM, hĜdef, real_inner_smul_left, real_inner_smul_right, ← hAdef, ← mul_assoc, ← sq,
      hc2, inv_mul_cancel₀ hA.ne']
  have hsmall : ‖Ĝ - M Ĝ‖ ^ 2 ≤ 32 / K := by
    rw [hGM, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2]
    have h16 : ‖u - M u‖ ^ 2 ≤ 16 := by
      have := norm_nonneg (u - M u); nlinarith
    calc A⁻¹ * ‖u - M u‖ ^ 2 ≤ A⁻¹ * 16 := by gcongr
      _ ≤ ((K : ℝ) / 2)⁻¹ * 16 := by gcongr
      _ = 32 / K := by field_simp; ring
  have hDir := sum_norm_sub_rightTranslate_sq P hkn Ĝ
  rw [← hMdef, hE1, mul_one] at hDir
  set d : ι × Bool → ℝ := fun s => ‖Ĝ - rightTranslate (letter P s) Ĝ‖ ^ 2 with hddef
  have hd_le : ∀ s, d s ≤ 2 * k := fun s => by
    rw [← hDir]
    exact Finset.single_le_sum (f := d) (fun t _ => by positivity) (Finset.mem_univ s)
  obtain ⟨s₀, -, hs₀⟩ : ∃ s₀ ∈ (Finset.univ : Finset (ι × Bool)), (2 : ℝ) ≤ d s₀ := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [hddef]
    rw [hDir]
    ring_nf
    rfl
  set a : L2 G := Ĝ - rightTranslate (letter P s₀) Ĝ with hadef
  have ha2 : ‖a‖ ^ 2 ≤ 2 * k := hd_le s₀
  refine ⟨s₀, fun x => ⟪a, rightTranslate x Ĝ⟫, ?_, ?_, ?_⟩
  · intro x s
    have e : ⟪a, rightTranslate (x * letter P s) Ĝ⟫ - ⟪a, rightTranslate x Ĝ⟫ =
        ⟪a, rightTranslate x (rightTranslate (letter P s) Ĝ - Ĝ)⟫ := by
      rw [rightTranslate_mul, map_sub, inner_sub_right]
    simp only
    rw [e]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [LinearIsometry.norm_map, norm_sub_rev (rightTranslate (letter P s) Ĝ) Ĝ]
    have hb := hd_le s
    simp only [hddef] at hb
    nlinarith [sq_nonneg (‖a‖ - ‖Ĝ - rightTranslate (letter P s) Ĝ‖), norm_nonneg a,
      norm_nonneg (Ĝ - rightTranslate (letter P s) Ĝ)]
  · intro x
    have e : laplacian P (fun x => ⟪a, rightTranslate x Ĝ⟫) x =
        ⟪a, rightTranslate x (k • (M Ĝ - Ĝ))⟫ := by
      have hs : ∑ s : ι × Bool, (rightTranslate (letter P s) Ĝ - Ĝ) = k • (M Ĝ - Ĝ) := by
        rw [Finset.sum_sub_distrib, sum_rightTranslate_eq P hkn, Finset.sum_const,
          Finset.card_univ, smul_sub, hkdef]
        simp only [Nat.cast_smul_eq_nsmul, hMdef]
      rw [← hs, map_sum, inner_sum, laplacian]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [rightTranslate_mul, map_sub, inner_sub_right]
    rw [e]
    have hb : |⟪a, rightTranslate x (k • (M Ĝ - Ĝ))⟫| ≤ ‖a‖ * (k * ‖M Ĝ - Ĝ‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [LinearIsometry.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    have hsq : (‖a‖ * (k * ‖M Ĝ - Ĝ‖)) ^ 2 ≤ ε ^ 2 := by
      have h1 : ‖M Ĝ - Ĝ‖ ^ 2 ≤ 32 / K := by rw [norm_sub_rev]; exact hsmall
      have h2 : (‖a‖ * (k * ‖M Ĝ - Ĝ‖)) ^ 2 = ‖a‖ ^ 2 * k ^ 2 * ‖M Ĝ - Ĝ‖ ^ 2 := by ring
      rw [h2]
      calc ‖a‖ ^ 2 * k ^ 2 * ‖M Ĝ - Ĝ‖ ^ 2 ≤ (2 * k) * k ^ 2 * (32 / K) := by gcongr
        _ = 64 * k ^ 3 / K := by ring
        _ ≤ ε ^ 2 := by
          rw [div_le_iff₀ hK0]
          rw [div_lt_iff₀ (by positivity)] at hK
          linarith
    have hnn : 0 ≤ ‖a‖ * (k * ‖M Ĝ - Ĝ‖) := by positivity
    exact hb.trans ((sq_le_sq₀ hnn hε.le).mp hsq)
  · simp only
    rw [rightTranslate_one, ← inner_sub_right, ← hadef, real_inner_self_eq_norm_sq]
    exact hs₀

end MathlibExt.GroupTheory.PolynomialGrowth.RandomWalk
