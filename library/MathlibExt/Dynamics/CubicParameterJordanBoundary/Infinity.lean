/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Cluster
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Continuation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# Local coordinates at infinity
-/

@[expose] public section

/-!
## The inverse Boettcher coordinate at infinity

In the coordinate `X = 1 / z` the cubic map is `X ^ 3 / (1 + lam * X)`. The inverse coordinate `X`
conjugates it to the cube map.
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The escaping set of `cub lam`. -/
def escSet (lam : ℂ) : Set ℂ := {z | ∃ n : ℕ, ‖lam‖ + 2 < ‖(cub lam)^[n] z‖}

theorem isOpen_escPairs : IsOpen {q : ℂ × ℂ | q.2 ∈ escSet q.1} := by
  have : {q : ℂ × ℂ | q.2 ∈ escSet q.1} =
      ⋃ n : ℕ, {q : ℂ × ℂ | ‖q.1‖ + 2 < ‖(cub q.1)^[n] q.2‖} := by
    ext q; simp [escSet]
  rw [this]
  exact isOpen_iUnion fun n =>
    isOpen_lt (by fun_prop) (differentiable_uncurry_iterate n).continuous.norm

/- `X` is the reciprocal of the inverse Boettcher coordinate of `cub lam` at infinity on the disc
of radius `r`. -/
structure IsInfCoord (lam : ℂ) (r : ℝ) (X : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ X (ball 0 r)
  zero : X 0 = 0
  deriv_zero : deriv X 0 = 1
  ne_zero : ∀ u ∈ ball (0 : ℂ) r, u ≠ 0 → X u ≠ 0
  conj : ∀ u ∈ ball (0 : ℂ) r, u ≠ 0 → cub lam (X u)⁻¹ = (X (u ^ 3))⁻¹

theorem cube_mem_ball {r : ℝ} (hr : r ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) :
    u ^ 3 ∈ ball (0 : ℂ) r := by
  rw [mem_ball_zero_iff] at hu ⊢
  rw [norm_pow]
  calc ‖u‖ ^ 3 ≤ ‖u‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by norm_num)
    _ < r := hu

theorem tendsto_pow_three_pow {u : ℂ} (hu : ‖u‖ < 1) :
    Tendsto (fun n : ℕ => u ^ 3 ^ n) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hu).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

namespace IsInfCoord

variable {lam : ℂ} {r : ℝ} {X : ℂ → ℂ}

theorem mono (h : IsInfCoord lam r X) {s : ℝ} (hs : s ≤ r) : IsInfCoord lam s X :=
  ⟨h.diff.mono (ball_subset_ball hs), h.zero, h.deriv_zero,
    fun u hu => h.ne_zero u (ball_subset_ball hs hu), fun u hu => h.conj u (ball_subset_ball hs hu)⟩

theorem hasDerivAt (h : IsInfCoord lam r X) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) :
    HasDerivAt X (deriv X u) u :=
  ((h.diff u hu).differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt

theorem iterate (h : IsInfCoord lam r X) (hr : r ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r)
    (h0 : u ≠ 0) (n : ℕ) : (cub lam)^[n] (X u)⁻¹ = (X (u ^ 3 ^ n))⁻¹ := by
  let s := {z ∈ ball (0 : ℂ) r | z ≠ 0}
  have hs : MapsTo (fun z : ℂ => z ^ 3) s s := fun _ hz =>
    ⟨cube_mem_ball hr hz.1, pow_ne_zero 3 hz.2⟩
  have he := iterate_on (φ := fun z => (X z)⁻¹) (g := cub lam) hs
    (fun z hz => (h.conj z hz.1 hz.2).symm) (show u ∈ s from ⟨hu, h0⟩) n
  rw [pow_iterate] at he
  exact he.symm

theorem mem_escSet (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r ≤ 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) r) (h0 : u ≠ 0) : (X u)⁻¹ ∈ escSet lam := by
  have hu1 : ‖u‖ < 1 := by rw [mem_ball_zero_iff] at hu; linarith
  have hc := ((h.hasDerivAt (mem_ball_self hr0)).continuousAt.tendsto.comp
    (tendsto_pow_three_pow hu1)).norm
  rw [h.zero, norm_zero] at hc
  obtain ⟨n, hn⟩ := (hc.eventually (gt_mem_nhds
    (show (0 : ℝ) < (‖lam‖ + 2)⁻¹ by positivity))).exists
  refine ⟨n, ?_⟩
  rw [h.iterate hr hu h0, norm_inv]
  have h1 : 0 < ‖X (u ^ 3 ^ n)‖ :=
    norm_pos_iff.2 (h.ne_zero _ (pow_pow_mem_ball three_ne_zero hr hu n) (pow_ne_zero _ h0))
  exact (lt_inv_comm₀ h1 (by positivity)).1 hn

/- The derivative of the functional equation, in polynomial form. -/
theorem poly_eq (h : IsInfCoord lam r X) (hr : r ≤ 1) {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) :
    X (u ^ 3) * (1 + lam * X u) = X u ^ 3 := by
  rcases eq_or_ne u 0 with rfl | h0
  · simp [h.zero]
  · have h1 := h.conj u hu h0
    have h2 := h.ne_zero u hu h0
    have h3 := h.ne_zero _ (cube_mem_ball hr hu) (pow_ne_zero 3 h0)
    unfold cub at h1
    field_simp at h1
    linear_combination h1

theorem deriv_ne_zero (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r ≤ 1) {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) r) : deriv X u ≠ 0 ∧ (u ≠ 0 → (X u)⁻¹ ≠ crit lam) := by
  -- the derivative of the functional equation
  have hdc : ∀ x ∈ ball (0 : ℂ) r, deriv X (x ^ 3) * (3 * x ^ 2) * (1 + lam * X x) =
      deriv X x * (3 * X x ^ 2 - lam * X (x ^ 3)) := by
    intro x hx
    have h1 : HasDerivAt (fun y => X (y ^ 3)) (deriv X (x ^ 3) * (3 * x ^ 2)) x := by
      have h3 : HasDerivAt (fun y : ℂ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      exact HasDerivAt.comp (h₂ := X) (h := fun y : ℂ => y ^ 3) x
        (h.hasDerivAt (cube_mem_ball hr hx)) h3
    have h2 := h.hasDerivAt hx
    have h4 := h1.mul ((h2.const_mul lam).const_add 1)
    have h5 := h2.pow 3
    have h6 := h4.unique (h5.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using h.poly_eq hr hy))
    push_cast at h6
    linear_combination h6
  have h1X : ∀ x ∈ ball (0 : ℂ) r, x ≠ 0 → 1 + lam * X x ≠ 0 := by
    intro x hx hx0 h2
    have h3 := h.poly_eq hr hx
    rw [h2, mul_zero] at h3
    exact pow_ne_zero 3 (h.ne_zero x hx hx0) h3.symm
  have hstep : ∀ x ∈ ball (0 : ℂ) r, x ≠ 0 → deriv X (x ^ 3) ≠ 0 →
      deriv X x ≠ 0 ∧ 3 * X x ^ 2 - lam * X (x ^ 3) ≠ 0 := by
    intro x hx hx0 h2
    have h3 := hdc x hx
    have h4 : deriv X (x ^ 3) * (3 * x ^ 2) * (1 + lam * X x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 (mul_ne_zero three_ne_zero (pow_ne_zero 2 hx0))) (h1X x hx hx0)
    rw [h3] at h4
    exact ⟨left_ne_zero_of_mul h4, right_ne_zero_of_mul h4⟩
  have hd : deriv X u ≠ 0 := by
    have hc : ContinuousAt (deriv X) 0 :=
      ((h.diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))).deriv).continuousAt
    have h0 : deriv X 0 ≠ 0 := by rw [h.deriv_zero]; exact one_ne_zero
    rcases eq_or_ne u 0 with rfl | hu0
    · exact h0
    have hu1 : ‖u‖ < 1 := by rw [mem_ball_zero_iff] at hu; linarith
    obtain ⟨n, hn⟩ := ((tendsto_pow_three_pow hu1).eventually (hc.eventually_ne h0)).exists
    have key : ∀ k, k ≤ n → deriv X (u ^ 3 ^ (n - k)) ≠ 0 := by
      intro k
      induction k with
      | zero => intro _; simpa using hn
      | succ k ih =>
        intro hk
        refine (hstep _ (pow_pow_mem_ball three_ne_zero hr hu _) (pow_ne_zero _ hu0) ?_).1
        rw [← pow_mul, ← pow_succ, show n - (k + 1) + 1 = n - k by omega]
        exact ih (by omega)
    simpa using key n le_rfl
  refine ⟨hd, fun hu0 hcr => ?_⟩
  have h3 : deriv X (u ^ 3) ≠ 0 := by
    -- apply the first part at the cube
    have hc : ContinuousAt (deriv X) 0 :=
      ((h.diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))).deriv).continuousAt
    have h0 : deriv X 0 ≠ 0 := by rw [h.deriv_zero]; exact one_ne_zero
    have hu1 : ‖u‖ < 1 := by rw [mem_ball_zero_iff] at hu; linarith
    obtain ⟨n, hn, hn1⟩ := (((tendsto_pow_three_pow hu1).eventually (hc.eventually_ne h0)).and
      (eventually_ge_atTop 1)).exists
    have key : ∀ k, k ≤ n - 1 → deriv X (u ^ 3 ^ (n - k)) ≠ 0 := by
      intro k
      induction k with
      | zero => intro _; simpa using hn
      | succ k ih =>
        intro hk
        refine (hstep _ (pow_pow_mem_ball three_ne_zero hr hu _) (pow_ne_zero _ hu0) ?_).1
        rw [← pow_mul, ← pow_succ, show n - (k + 1) + 1 = n - k by omega]
        exact ih (by omega)
    have := key (n - 1) le_rfl
    rwa [show n - (n - 1) = 1 by omega, pow_one] at this
  have h4 := (hstep u hu hu0 h3).2
  have h5 := h.ne_zero u hu hu0
  have h6 := h.poly_eq hr hu
  have h7 : 1 + lam * X u ≠ 0 := h1X u hu hu0
  -- the critical relation
  have h8 : (3 : ℂ) = -(2 * lam * X u) := by
    have h9 : (1 : ℂ) = crit lam * X u := by rw [← hcr, inv_mul_cancel₀ h5]
    unfold crit at h9; linear_combination 3 * h9
  apply h4
  have h10 : lam * X (u ^ 3) * (1 + lam * X u) = lam * X u ^ 3 := by rw [mul_assoc, h6]
  have h11 : (3 * X u ^ 2 - lam * X (u ^ 3)) * (1 + lam * X u) = 0 := by
    linear_combination -h10 + X u ^ 2 * h8
  exact (mul_eq_zero.1 h11).resolve_right h7

end IsInfCoord

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Injectivity, local existence and uniqueness of the inverse coordinate at infinity
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

namespace IsInfCoord

variable {lam : ℂ} {r : ℝ} {X : ℂ → ℂ}

theorem injOn (h : IsInfCoord lam r X) (hr0 : 0 < r) (hr : r ≤ 1) : InjOn X (ball 0 r) := by
  have hstr : ∀ x ∈ ball (0 : ℂ) r, ∃ V ∈ 𝓝 x, InjOn X V := fun x hx => by
    have h1 : HasStrictDerivAt X (deriv X x) x :=
      (h.diff.analyticAt (isOpen_ball.mem_nhds hx)).hasStrictDerivAt
    let e := (h1.hasStrictFDerivAt_equiv (h.deriv_ne_zero hr0 hr hx).1).toOpenPartialHomeomorph X
    exact ⟨e.source, e.open_source.mem_nhds
      (h1.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source, e.injOn⟩
  obtain ⟨V, hV, hVi⟩ := hstr 0 (mem_ball_self hr0)
  obtain ⟨δ', hδ', hs⟩ := Metric.mem_nhds_iff.1 hV
  set δ := min δ' r with hδdef
  have hδ : 0 < δ := lt_min hδ' hr0
  have hδr : δ ≤ r := min_le_right _ _
  have hinj : InjOn X (ball 0 δ) := hVi.mono ((ball_subset_ball (min_le_left _ _)).trans hs)
  -- rotations by a cube root of unity
  have hrot : ∀ ω : ℂ, ω ^ 3 = 1 → ω ≠ 1 → ∀ u ∈ ball (0 : ℂ) r, u ≠ 0 → X u ≠ X (ω * u) := by
    intro ω hω3 hω1
    have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω3 (by norm_num)
    have hω0 : ω ≠ 0 := by rintro rfl; simp at hωn
    set A : Set ℂ := {u | u ∈ ball (0 : ℂ) r ∧ u ≠ 0} with hA
    have hAc : IsPreconnected A := isPreconnected_punctured_ball r
    have hAo : IsOpen A := isOpen_ball.inter isOpen_ne
    have hωb : ∀ u ∈ ball (0 : ℂ) r, ω * u ∈ ball (0 : ℂ) r := fun u hu => by
      rw [mem_ball_zero_iff] at hu ⊢; rwa [norm_mul, hωn, one_mul]
    have hcn : ∀ u ∈ A, ContinuousAt (fun x => X (ω * x)) u := fun u hu =>
      ContinuousAt.comp (g := X) (f := fun x : ℂ => ω * x)
        (h.hasDerivAt (hωb u hu.1)).continuousAt (by fun_prop)
    have hop1 : IsOpen {u | u ∈ A ∧ X u ≠ X (ω * u)} := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨hu, hne⟩
      have h2 : ∀ᶠ x in 𝓝 u, X x ≠ X (ω * x) :=
        ((h.hasDerivAt hu.1).continuousAt.prodMk (hcn u hu)).eventually
          ((isClosed_diagonal (X := ℂ)).isOpen_compl.mem_nhds hne)
      filter_upwards [hAo.mem_nhds hu, h2] with x hx hx' using ⟨hx, hx'⟩
    have hop2 : IsOpen {u | u ∈ A ∧ X u = X (ω * u)} := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨hu, he⟩
      -- the reciprocals are close to a point at which `cub lam` is locally injective
      have hXu := h.ne_zero u hu.1 hu.2
      have hd : deriv (cub lam) (X u)⁻¹ ≠ 0 := by
        rw [Ne, deriv_cub_eq_zero_iff, not_or]
        exact ⟨inv_ne_zero hXu, (h.deriv_ne_zero hr0 hr hu.1).2 hu.2⟩
      have h1 : HasStrictDerivAt (cub lam) (deriv (cub lam) (X u)⁻¹) (X u)⁻¹ :=
        ((differentiable_cub lam).analyticAt _).hasStrictDerivAt
      let e := (h1.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph (cub lam)
      have he1 : e.source ∈ 𝓝 (X u)⁻¹ := e.open_source.mem_nhds
        (h1.hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
      have hc1 : ContinuousAt (fun x => (X x)⁻¹) u := (h.hasDerivAt hu.1).continuousAt.inv₀ hXu
      have hc2 : ContinuousAt (fun x => (X (ω * x))⁻¹) u := (hcn u hu).inv₀ (he ▸ hXu)
      have he2 : e.source ∈ 𝓝 (X (ω * u))⁻¹ := he ▸ he1
      filter_upwards [hAo.mem_nhds hu, hc1.preimage_mem_nhds he1, hc2.preimage_mem_nhds he2]
        with x hx hx1 hx2
      refine ⟨hx, inv_injective (e.injOn hx1 hx2 ?_)⟩
      change cub lam (X x)⁻¹ = cub lam (X (ω * x))⁻¹
      rw [h.conj _ hx.1 hx.2, h.conj _ (hωb x hx.1) (mul_ne_zero hω0 hx.2), mul_pow, hω3, one_mul]
    have hsub : A ⊆ {u | u ∈ A ∧ X u ≠ X (ω * u)} := by
      refine hAc.subset_left_of_subset_union hop1 hop2 ?_ ?_ ?_
      · rw [Set.disjoint_left]
        rintro x ⟨-, h1⟩ ⟨-, h2⟩
        exact h1 h2
      · intro x hx
        by_cases hxe : X x = X (ω * x)
        · exact Or.inr ⟨hx, hxe⟩
        · exact Or.inl ⟨hx, hxe⟩
      · have hm : ((δ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) δ := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          linarith
        have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : δ / 2 ≠ 0)
        have hmA : ((δ / 2 : ℝ) : ℂ) ∈ A := ⟨ball_subset_ball hδr hm, hne⟩
        refine ⟨_, hmA, hmA, fun he => hω1 ?_⟩
        have h1 := hinj hm (by
          rw [mem_ball_zero_iff] at hm ⊢; rwa [norm_mul, hωn, one_mul]) he
        exact (mul_right_cancel₀ hne (by rw [one_mul]; exact h1)).symm
    exact fun u hu hu0 => (hsub ⟨hu, hu0⟩).2
  have hstep : ∀ n : ℕ, ∀ u₁ ∈ ball (0 : ℂ) r, ∀ u₂ ∈ ball (0 : ℂ) r, u₁ ≠ 0 → u₂ ≠ 0 →
      X u₁ = X u₂ → u₁ ^ 3 ^ n = u₂ ^ 3 ^ n → u₁ = u₂ := by
    intro n
    induction n with
    | zero => intro u₁ _ u₂ _ _ _ _ h2; simpa using h2
    | succ n ih =>
      intro u₁ h₁ u₂ h₂ h10 h20 he hp
      have h3 : u₁ ^ 3 = u₂ ^ 3 := by
        refine ih _ (cube_mem_ball hr h₁) _ (cube_mem_ball hr h₂) (pow_ne_zero 3 h10)
          (pow_ne_zero 3 h20) ?_ ?_
        · refine inv_injective ?_
          rw [← h.conj _ h₁ h10, ← h.conj _ h₂ h20, he]
        · rw [← pow_mul, ← pow_mul, ← pow_succ', hp]
      by_contra hne
      refine hrot (u₂ / u₁) (by rw [div_pow, h3, div_self (pow_ne_zero 3 h20)])
        (fun h4 => hne ((div_eq_one_iff_eq h10).1 h4).symm) u₁ h₁ h10 ?_
      rw [div_mul_cancel₀ _ h10]; exact he
  intro u₁ h₁ u₂ h₂ he
  by_cases h10 : u₁ = 0
  · by_contra hne
    have h20 : u₂ ≠ 0 := fun h0 => hne (by rw [h10, h0])
    exact h.ne_zero u₂ h₂ h20 (by rw [← he, h10, h.zero])
  by_cases h20 : u₂ = 0
  · exact absurd (by rw [he, h20, h.zero]) (h.ne_zero u₁ h₁ h10)
  have hlim : ∀ u ∈ ball (0 : ℂ) r, ∀ᶠ n : ℕ in atTop, u ^ 3 ^ n ∈ ball (0 : ℂ) δ := by
    intro u hu
    have h1 : ‖u‖ < 1 := by rw [mem_ball_zero_iff] at hu; linarith
    exact (tendsto_pow_three_pow h1).eventually (ball_mem_nhds _ hδ)
  obtain ⟨n, hn₁, hn₂⟩ := ((hlim u₁ h₁).and (hlim u₂ h₂)).exists
  refine hstep n u₁ h₁ u₂ h₂ h10 h20 he (hinj hn₁ hn₂ (inv_injective ?_))
  rw [← h.iterate hr h₁ h10, ← h.iterate hr h₂ h20, he]

end IsInfCoord

/- The coordinate at infinity, as a function of `X = 1 / z`. -/
noncomputable def EInf (lam X : ℂ) : ℂ := bCoord 3 hInf lam X

/- The points at which `EInf lam` is given by the product formula. -/
def nearInf (lam : ℂ) : Set ℂ := {X | (lam, X) ∈ domInf}

theorem isOpen_nearInf (lam : ℂ) : IsOpen (nearInf lam) :=
  isBDomain_inf.isOpen.preimage (Continuous.prodMk_right lam)

theorem zero_mem_nearInf (lam : ℂ) : (0 : ℂ) ∈ nearInf lam := by constructor <;> simp

theorem differentiableOn_EInf (lam : ℂ) : DifferentiableOn ℂ (EInf lam) (nearInf lam) :=
  isBDomain_inf.differentiableOn_bCoord (isOpen_nearInf lam) (a := fun _ => lam)
    (w := fun z => z) (differentiableOn_const _) (by fun_prop) fun _ hz => hz

@[simp] theorem EInf_zero (lam : ℂ) : EInf lam 0 = 0 := by simp [EInf, bCoord]

theorem bLog_hInf_zero (lam : ℂ) : bLog 3 hInf lam 0 = 0 := by
  have h1 : ∀ n : ℕ, (bMap 3 hInf lam)^[n] 0 = 0 := fun n =>
    Function.iterate_fixed (by simp [bMap]) n
  simp [bLog, h1, hInf]

theorem hasDerivAt_EInf (lam : ℂ) : HasDerivAt (EInf lam) 1 0 := by
  have h1 : DifferentiableOn ℂ (fun z => bLog 3 hInf lam z) (nearInf lam) :=
    isBDomain_inf.differentiableOn_bLog (isOpen_nearInf lam) (a := fun _ => lam)
      (w := fun z => z) (differentiableOn_const _) (by fun_prop) fun _ hz => hz
  have h2 := ((h1 0 (zero_mem_nearInf lam)).differentiableAt
    ((isOpen_nearInf lam).mem_nhds (zero_mem_nearInf lam))).hasDerivAt.cexp
  refine ((hasDerivAt_id (0 : ℂ)).mul h2).congr_deriv ?_
  simp [bLog_hInf_zero]

theorem EInf_cube {lam X Y : ℂ} (hX : X ∈ nearInf lam) (hX0 : X ≠ 0)
    (h : cub lam X⁻¹ = Y⁻¹) : EInf lam Y = EInf lam X ^ 3 := by
  have h1 : (lam, (X⁻¹)⁻¹) ∈ domInf := by rw [inv_inv]; exact hX
  have h2 := bMap_hInf (inv_ne_zero hX0) h1
  rw [inv_inv, h, inv_inv] at h2
  rw [EInf, ← h2, isBDomain_inf.bCoord_bMap hX]; rfl

/- The inverse coordinate inverts `EInf` near `0`. -/
theorem IsInfCoord.EInf_comp {lam : ℂ} {r : ℝ} (hr0 : 0 < r) {X : ℂ → ℂ}
    (h : IsInfCoord lam r X) : ∀ᶠ u in 𝓝 (0 : ℂ), EInf lam (X u) = u := by
  have hX : HasDerivAt X 1 0 := h.deriv_zero ▸ h.hasDerivAt (mem_ball_self hr0)
  have hXan : AnalyticAt ℂ X 0 := h.diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
  set g : ℂ → ℂ := fun u => EInf lam (X u) with hg
  have hEan : AnalyticAt ℂ (EInf lam) (X 0) := by
    rw [h.zero]
    exact (differentiableOn_EInf lam).analyticAt
      ((isOpen_nearInf lam).mem_nhds (zero_mem_nearInf lam))
  have hgan : AnalyticAt ℂ g 0 := hEan.comp hXan
  have hg0 : g 0 = 0 := by simp [hg, h.zero]
  have hgd : HasDerivAt g 1 0 := by
    have h1 : HasDerivAt (EInf lam) 1 (X 0) := by rw [h.zero]; exact hasDerivAt_EInf lam
    have h2 := h1.comp (0 : ℂ) hX
    rwa [mul_one] at h2
  set w : ℂ → ℂ := dslope g 0 with hw
  have hwan : AnalyticAt ℂ w 0 := by
    obtain ⟨p, hp⟩ := hgan
    exact ⟨_, hp.dslope_fslope⟩
  have hw0 : w 0 = 1 := by rw [hw, dslope_same]; exact hgd.deriv
  have hgw : ∀ u, g u = u * w u := fun u => by
    have := sub_smul_dslope g 0 u
    rw [hg0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  set v : ℂ → ℂ := fun u => Complex.log (w u) with hv
  have hv0 : v 0 = 0 := by simp [hv, hw0]
  have hwc : ContinuousAt w 0 := hwan.continuousAt
  have hvc : ContinuousAt v 0 := hwc.clog (by rw [hw0]; exact Complex.one_mem_slitPlane)
  have hconj : ∀ᶠ u in 𝓝 (0 : ℂ), u ≠ 0 → g (u ^ 3) = g u ^ 3 := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), X u ∈ nearInf lam :=
      hX.continuousAt.eventually ((isOpen_nearInf lam).mem_nhds (by
        rw [h.zero]; exact zero_mem_nearInf lam))
    filter_upwards [h1, ball_mem_nhds (0 : ℂ) hr0] with u h2 h3 h4
    exact EInf_cube h2 (h.ne_zero u h3 h4) (h.conj u h3 h4)
  have hwsq : ∀ᶠ u in 𝓝 (0 : ℂ), w (u ^ 3) = w u ^ 3 := by
    filter_upwards [hconj] with u h1
    rcases eq_or_ne u 0 with rfl | h0
    · simp [hw0]
    · have h2 := h1 h0
      rw [hgw, hgw, mul_pow] at h2
      exact mul_left_cancel₀ (pow_ne_zero 3 h0) h2
  have hvsq : ∀ᶠ u in 𝓝 (0 : ℂ), v (u ^ 3) = 3 * v u := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ‖v u‖ < 1 :=
      hvc.norm.eventually (isOpen_Iio.mem_nhds (show ‖v 0‖ ∈ Iio (1 : ℝ) by simp [hv0]))
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), w u ≠ 0 := hwc.eventually_ne (by rw [hw0]; exact one_ne_zero)
    filter_upwards [hwsq, h1, h2] with u h3 h4 h5
    simp only [hv] at h4 ⊢
    rw [h3]
    have h6 : w u ^ 3 = Complex.exp (3 * Complex.log (w u)) := by
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_log h5]
    have h7 := (Complex.abs_im_le_norm (Complex.log (w u))).trans_lt h4
    rw [abs_lt] at h7
    rw [h6, Complex.log_exp]
    · simp; linarith [Real.pi_gt_three]
    · simp; linarith [Real.pi_gt_three]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hvsq
  have hv00 : ∀ u ∈ ball (0 : ℂ) (min δ 1), v u = 0 := by
    intro u hu
    have h1 : ∀ n : ℕ, v (u ^ 3 ^ n) = 3 ^ n * v u := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, hball _ (ball_subset_ball (min_le_left _ _)
          (pow_pow_mem_ball three_ne_zero (min_le_right _ _) hu n)), ih]; ring
    have h2 : Tendsto (fun n : ℕ => v (u ^ 3 ^ n)) atTop (𝓝 0) := by
      have h3 : ‖u‖ < 1 := by
        rw [mem_ball_zero_iff] at hu; exact hu.trans_le (min_le_right _ _)
      have h4 := hvc.tendsto.comp (tendsto_pow_three_pow h3)
      rwa [hv0] at h4
    have h5 : ∀ n : ℕ, ‖v u‖ ≤ ‖v (u ^ 3 ^ n)‖ := fun n => by
      rw [h1, norm_mul, norm_pow, Complex.norm_ofNat]
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)
      nlinarith [norm_nonneg (v u)]
    have h6 := ge_of_tendsto' h2.norm h5
    rw [norm_zero] at h6
    exact norm_le_zero_iff.1 h6
  have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), w u ≠ 0 := hwc.eventually_ne (by rw [hw0]; exact one_ne_zero)
  filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hδ one_pos), h2] with u h3 h4
  have h5 := hv00 u h3
  have h6 : w u = 1 := by rw [← Complex.exp_log h4]; simp only [hv] at h5; rw [h5, Complex.exp_zero]
  change g u = u
  rw [hgw, h6, mul_one]

private theorem EInf_strict (lam : ℂ) : HasStrictDerivAt (EInf lam) 1 0 := by
  have h1 := ((differentiableOn_EInf lam).analyticAt
    ((isOpen_nearInf lam).mem_nhds (zero_mem_nearInf lam))).hasStrictDerivAt
  rwa [(hasDerivAt_EInf lam).deriv] at h1

/- Two inverse coordinates on the same disc agree. -/
theorem IsInfCoord.eqOn {lam : ℂ} {r : ℝ} (hr0 : 0 < r) {X₁ X₂ : ℂ → ℂ}
    (h₁ : IsInfCoord lam r X₁) (h₂ : IsInfCoord lam r X₂) : EqOn X₁ X₂ (ball 0 r) := by
  let e := ((EInf_strict lam).hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
    (EInf lam)
  have he : e.source ∈ 𝓝 (0 : ℂ) := e.open_source.mem_nhds
    ((EInf_strict lam).hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
  have hc₁ := (h₁.hasDerivAt (mem_ball_self hr0)).continuousAt
  have hc₂ := (h₂.hasDerivAt (mem_ball_self hr0)).continuousAt
  have hev : X₁ =ᶠ[𝓝 0] X₂ := by
    filter_upwards [h₁.EInf_comp hr0, h₂.EInf_comp hr0,
      hc₁.eventually (by rw [h₁.zero]; exact he), hc₂.eventually (by rw [h₂.zero]; exact he)]
      with u a1 a2 a3 a4
    exact e.injOn a3 a4 (a1.trans a2.symm)
  exact (h₁.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (h₂.diff.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr0) hev

/- Local existence of the inverse coordinate at infinity. -/
theorem exists_isInfCoord (lam : ℂ) : ∃ r X, 0 < r ∧ r < 1 ∧ IsInfCoord lam r X := by
  let e := ((EInf_strict lam).hasStrictFDerivAt_equiv one_ne_zero).toOpenPartialHomeomorph
    (EInf lam)
  have he : e.source ∈ 𝓝 (0 : ℂ) := e.open_source.mem_nhds
    ((EInf_strict lam).hasStrictFDerivAt_equiv _).mem_toOpenPartialHomeomorph_source
  obtain ⟨ε₀, hε₀, hsub₀⟩ := Metric.mem_nhds_iff.1 (inter_mem he
    ((isOpen_nearInf lam).mem_nhds (zero_mem_nearInf lam)))
  set ε := min ε₀ (‖lam‖ + 2)⁻¹ with hεd
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hsub : ball (0 : ℂ) ε ⊆ e.source ∩ nearInf lam :=
    (ball_subset_ball (min_le_left _ _)).trans hsub₀
  -- the disc is mapped into itself
  have hinv : ∀ x ∈ ball (0 : ℂ) ε, x ≠ 0 → (cub lam x⁻¹)⁻¹ ∈ ball (0 : ℂ) ε ∧
      cub lam x⁻¹ ≠ 0 := fun x hx hx0 => by
    rw [mem_ball_zero_iff] at hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : ‖lam‖ + 2 ≤ ‖x⁻¹‖ := by
      rw [norm_inv]
      exact (le_inv_comm₀ hxp (by positivity)).1 (hx.le.trans (min_le_right _ _))
    have h2 := two_mul_norm_le_norm_cub h1
    have h3 : ‖x⁻¹‖ ≤ ‖cub lam x⁻¹‖ := by linarith [norm_nonneg x⁻¹]
    have h4 : 0 < ‖x⁻¹‖ := norm_pos_iff.2 (inv_ne_zero hx0)
    refine ⟨?_, norm_pos_iff.1 (h4.trans_le h3)⟩
    rw [mem_ball_zero_iff, norm_inv]
    have h5 := inv_anti₀ h4 h3
    rw [norm_inv x, inv_inv] at h5
    exact h5.trans_lt hx
  have hd : DifferentiableOn ℂ (EInf lam) (ball 0 ε) :=
    (differentiableOn_EInf lam).mono fun z hz => (hsub hz).2
  have hinj : InjOn (EInf lam) (ball 0 ε) := e.injOn.mono fun z hz => (hsub hz).1
  have himg := Complex.isOpen_image_of_injOn isOpen_ball hd hinj
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 himg 0 ⟨0, mem_ball_self hε, EInf_zero lam⟩
  set X := Function.invFunOn (EInf lam) (ball 0 ε) with hX
  have hXm : ∀ u ∈ ball (0 : ℂ) r, X u ∈ ball (0 : ℂ) ε ∧ EInf lam (X u) = u := fun u hu =>
    ⟨Function.invFunOn_mem (hrs hu), Function.invFunOn_eq (hrs hu)⟩
  have hXl : ∀ z ∈ ball (0 : ℂ) ε, X (EInf lam z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hne : ∀ u ∈ ball (0 : ℂ) r, u ≠ 0 → X u ≠ 0 := fun u hu hu0 h0 => by
    have := (hXm u hu).2
    rw [h0, EInf_zero] at this; exact hu0 this.symm
  refine ⟨min r (1 / 2), X, lt_min hr (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    ?_, ?_, ?_, fun u hu => hne u (ball_subset_ball (min_le_left _ _) hu), ?_⟩
  · intro u hu
    obtain ⟨h1, h2⟩ := hXm u (ball_subset_ball (min_le_left _ _) hu)
    have h3 := Complex.hasDerivAt_invFunOn isOpen_ball hd hinj h1
    rw [h2] at h3
    exact h3.differentiableAt.differentiableWithinAt
  · simpa using hXl 0 (mem_ball_self hε)
  · have h3 := Complex.hasDerivAt_invFunOn isOpen_ball hd hinj (mem_ball_self hε)
    rw [EInf_zero, (hasDerivAt_EInf lam).deriv, inv_one] at h3
    exact h3.deriv
  · intro u hu hu0
    have hu' := ball_subset_ball (min_le_left _ _) hu
    obtain ⟨h1, h2⟩ := hXm u hu'
    obtain ⟨h3, h4⟩ := hinv _ h1 (hne u hu' hu0)
    have h5 : EInf lam (cub lam (X u)⁻¹)⁻¹ = u ^ 3 := by
      rw [EInf_cube (hsub h1).2 (hne u hu' hu0) (inv_inv _).symm, h2]
    rw [← h5, hXl _ h3, inv_inv]

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
