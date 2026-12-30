/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The bootstrap in Heath-Brown's large values estimate

This file contains the combinatorial heart of the proof of Heath-Brown's bound for double sums
of Dirichlet polynomials over difference sets
([Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
(not read; unverified)), stated for an abstract function $A$ on the positive integers.
In the application $A(L) = S(L)/L$, where
$S(L) = \sum_{t_1, t_2 \in \mathcal T} |\sum_{L \le n \le 2L} n^{i(t_1 - t_2)}|^2$, and
$R = |\mathcal T|$. The hypotheses, each with a loss $\kappa$, are:

* the mean value bound $A(L) \le \kappa R (T + L)$ and the trivial bound $A(1) \le \kappa R^2$;
* monotonicity in the length (from dilations): $A(K)$ is at most $\kappa (A(L'') + A(2L''))$
  for some $L'' \in [L'/2, L']$, for every $L' \ge K$;
* squaring: $A(Q)^2 \le \kappa R^2 (A(Q^2) + A(2Q^2))$;
* reflection (from Poisson summation and the approximate functional equation):
  $A(L) \le \kappa (RL + \max_{K \le Y/L} A(K))$ when $5L/4 \le T$.

From these we deduce $A(L) \le C \kappa^7 (R^2 + RL + Z\, Y/T)$ for every $L \ge 1$, whenever
$Z^4 \ge R^5 T^2$. The proof runs in three steps: a self-improving bound
$A(L) \lesssim RL + R^2$ for $L^3 \ge 4Y^2$ (by downward induction on $L$), the bound
$A(L) \lesssim RL + R^2 + R^{3/2} Y/L$ for all $L$, and an optimization of the length at
$L^4 \approx R T^2$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (Theorem 1.6)][guth2024largevalues], who credit the theorem to Heath-Brown
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

-- The hypotheses of the bootstrap, bundled.
private structure BootHyp (A : ℕ → ℝ) (R T Y κ : ℝ) : Prop where
  one_le_R : 1 ≤ R
  R_le : R ≤ 2 * T
  one_le_T : 1 ≤ T
  T_le_Y : T ≤ Y
  one_le_κ : 1 ≤ κ
  nonneg : ∀ L : ℕ, 1 ≤ L → 0 ≤ A L
  at_one : A 1 ≤ κ * R ^ 2
  meanValue : ∀ L : ℕ, 1 ≤ L → A L ≤ κ * R * (T + L)
  mono : ∀ K L' : ℕ, 1 ≤ K → K ≤ L' → (L' : ℝ) ≤ 64 * Y ^ 3 →
    ∃ L'' : ℕ, L' ≤ 2 * L'' ∧ L'' ≤ L' ∧ A K ≤ κ * (A L'' + A (2 * L''))
  square : ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ 2 * Y →
    A Q ^ 2 ≤ κ * R ^ 2 * (A (Q * Q) + A (2 * (Q * Q)))
  reflect : ∀ L : ℕ, 2 ≤ L → 5 * (L : ℝ) / 4 ≤ T → ∀ β : ℝ,
    (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Y / L → A K ≤ β) → A L ≤ κ * (R * L + β)

variable {A : ℕ → ℝ} {R T Y κ : ℝ}

-- Lifting a length to the range `[L'/2, 2L']`.
private lemma BootHyp.lift (h : BootHyp A R T Y κ) {P L' : ℕ} (hP : 1 ≤ P) (hPL : P ≤ L')
    (hL' : (L' : ℝ) ≤ 64 * Y ^ 3) {B : ℝ}
    (hB : ∀ m : ℕ, L' ≤ 2 * m → m ≤ 2 * L' → A m ≤ B) : A P ≤ 2 * κ * B := by
  obtain ⟨L'', h1, h2, h3⟩ := h.mono P L' hP hPL hL'
  have e1 := hB L'' h1 (by omega)
  have e2 := hB (2 * L'') (by omega) (by omega)
  have hκ := h.one_le_κ
  calc A P ≤ κ * (A L'' + A (2 * L'')) := h3
    _ ≤ κ * (B + B) := by gcongr
    _ = 2 * κ * B := by ring

-- The range where the mean value bound suffices.
private lemma BootHyp.mv_case (h : BootHyp A R T Y κ) {L : ℕ} (hL : 1 ≤ L)
    (hc : T < 5 * (L : ℝ) / 4) : A L ≤ 3 * κ * R * L := by
  have h1 := h.meanValue L hL
  have hκR : 0 ≤ κ * R := mul_nonneg (by linarith [h.one_le_κ]) (by linarith [h.one_le_R])
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  calc A L ≤ κ * R * (T + L) := h1
    _ ≤ κ * R * (3 * L) := mul_le_mul_of_nonneg_left (by linarith) hκR
    _ = 3 * κ * R * L := by ring

/-- Under `BootHyp`, if `1 ≤ L` and `T < 5L/4`, the mean value estimate gives the
large-range bound `A L ≤ 144κ⁶(RL + R²)`. -/
private lemma BootHyp.mv_large (h : BootHyp A R T Y κ) {L : ℕ} (hL : 1 ≤ L)
    (hc : T < 5 * (L : ℝ) / 4) : A L ≤ 144 * κ ^ 6 * (R * L + R ^ 2) := by
  have hR := h.one_le_R
  have hκ := h.one_le_κ
  have hκ6 : κ ≤ κ ^ 6 := le_self_pow₀ hκ (by norm_num)
  have hRL : 0 ≤ R * L := by positivity
  linarith only [h.mv_case hL hc, mul_le_mul_of_nonneg_right hκ6 hRL,
    show 0 ≤ κ ^ 6 * (R * L) by positivity, show 0 ≤ κ ^ 6 * R ^ 2 by positivity]

/-- Under `BootHyp`, take `2 ≤ L` with `5L/4 ≤ T` and `(Y/L)² ≤ X ≤ 16Y³`. Suppose
`A m ≤ 144κ⁶(Rm + R²)` for every `m ≥ ⌊2X⌋₊`. If `RL ≤ B` and `R²(RX + R²) ≤ B²`,
reflection and squaring give `A L ≤ 144κ⁶B`. -/
private lemma BootHyp.reflect_of_large (h : BootHyp A R T Y κ) {L : ℕ} {X B : ℝ}
    (hL : 2 ≤ L) (hc : 5 * (L : ℝ) / 4 ≤ T) (hX : X ∈ Set.Icc ((Y / L) ^ 2) (16 * Y ^ 3))
    (hlarge : ∀ m : ℕ, ⌊2 * X⌋₊ ≤ m → A m ≤ 144 * κ ^ 6 * (R * m + R ^ 2))
    (hB : R * L ≤ B) (hsq : R ^ 2 * (R * X + R ^ 2) ≤ B ^ 2) :
    A L ≤ 144 * κ ^ 6 * B := by
  have hR := h.one_le_R
  have hκ := h.one_le_κ
  have hY := h.one_le_T.trans h.T_le_Y
  have hX0 := (sq_nonneg _).trans hX.1
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  -- Lift both squared lengths to the same interval, where the large-range bound applies.
  set N := ⌊2 * X⌋₊
  have hN : (N : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  have hNY : ((2 * N : ℕ) : ℝ) ≤ 64 * Y ^ 3 := by push_cast; linarith [hX.2]
  have lift_bound (P : ℕ) (hP : 1 ≤ P) (hPN : P ≤ N) :
      A P ≤ 16 * κ * (144 * κ ^ 6) * (R * X + R ^ 2) := by
    have hlift := h.lift hP (show P ≤ 2 * N by omega) hNY
      (B := 144 * κ ^ 6 * (R * (8 * X) + R ^ 2)) (fun m hm₁ hm₂ => by
        have hm : (m : ℝ) ≤ 4 * N := by exact_mod_cast (show m ≤ 4 * N by omega)
        refine (hlarge m (by omega)).trans ?_
        gcongr
        linarith)
    linarith only [hlift, show 0 ≤ κ * κ ^ 6 * R ^ 2 by positivity]
  refine le_trans (h.reflect L hL hc (68 * κ ^ 4 * B) ?_) ?_
  · intro K hK hKY
    have hKY' : (K : ℝ) ≤ 2 * Y := by
      have := div_le_self (show 0 ≤ Y by linarith) (show (1 : ℝ) ≤ L by linarith)
      linarith
    have hKN : 2 * (K * K) ≤ N := by
      apply Nat.le_floor
      push_cast
      rw [← sq]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) hKY 2).trans hX.1)
        (by norm_num)
    have hKK := Nat.mul_pos hK hK
    have e₁ := lift_bound (K * K) hKK (by omega)
    have e₂ := lift_bound (2 * (K * K)) (by omega) hKN
    apply (sq_le_sq₀ (h.nonneg K hK) (by positivity)).mp
    calc A K ^ 2 ≤ κ * R ^ 2 * (A (K * K) + A (2 * (K * K))) := h.square K hK hKY'
      _ ≤ κ * R ^ 2 * (2 * (16 * κ * (144 * κ ^ 6) * (R * X + R ^ 2))) :=
          mul_le_mul_of_nonneg_left ((add_le_add e₁ e₂).trans_eq (two_mul _).symm) (by positivity)
      _ = 4608 * κ ^ 8 * (R ^ 2 * (R * X + R ^ 2)) := by ring
      _ ≤ 4608 * κ ^ 8 * B ^ 2 := by gcongr
      _ ≤ (68 * κ ^ 4 * B) ^ 2 := by linarith only [show 0 ≤ κ ^ 8 * B ^ 2 by positivity]
  · have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ hκ (by decide : 6 ≠ 0)) hB0
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by decide : 5 ≤ 6)) hB0
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hB (show 0 ≤ κ by positivity),
      show 0 ≤ κ ^ 6 * B by positivity]

/-! ### Step 1: the large range -/

-- The inductive step of the large range.
private lemma BootHyp.step6_refl (h : BootHyp A R T Y κ) {L0 L : ℕ}
    (hL0 : 4 * Y ^ 2 ≤ (L0 : ℝ) ^ 3) (hL : L0 ≤ L) (hL2 : 2 ≤ L) (hc : 5 * (L : ℝ) / 4 ≤ T)
    (ih : ∀ m : ℕ, L < m → A m ≤ 144 * κ ^ 6 * (R * m + R ^ 2)) :
    A L ≤ 144 * κ ^ 6 * (R * L + R ^ 2) := by
  have hR := h.one_le_R
  have hY := h.one_le_T.trans h.T_le_Y
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hL3 : 4 * Y ^ 2 ≤ (L : ℝ) ^ 3 :=
    hL0.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hL) 3)
  refine h.reflect_of_large (X := L) hL2 hc ⟨?_, ?_⟩ ?_ (le_add_of_nonneg_right (sq_nonneg R)) ?_
  · rw [div_pow, div_le_iff₀ (by positivity)]
    linarith [sq_nonneg Y]
  · linarith [h.T_le_Y, le_self_pow₀ hY (by decide : 3 ≠ 0)]
  · intro m hm
    have h2L : 2 * L ≤ ⌊2 * (L : ℝ)⌋₊ := Nat.le_floor (by push_cast; exact le_rfl)
    exact ih m (by omega)
  · rw [sq (R * L + R ^ 2)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

-- The large range: lengths `L` with `L ^ 3 ≥ 4 Y ^ 2`.
private lemma BootHyp.step6 (h : BootHyp A R T Y κ) {L0 : ℕ} (hL0 : 4 * Y ^ 2 ≤ (L0 : ℝ) ^ 3) :
    ∀ L : ℕ, L0 ≤ L → A L ≤ 144 * κ ^ 6 * (R * L + R ^ 2) := by
  have hL02 : 2 ≤ L0 := by
    by_contra hc
    push Not at hc
    have h1 : (L0 : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hc
    have h2 : (L0 : ℝ) ^ 3 ≤ 1 := pow_le_one₀ (Nat.cast_nonneg _) h1
    have h3 : 1 ≤ Y ^ 2 := one_le_pow₀ (h.one_le_T.trans h.T_le_Y)
    linarith
  have key : ∀ n : ℕ, ∀ L : ℕ, L0 ≤ L → ⌊T⌋₊ < L + n →
      A L ≤ 144 * κ ^ 6 * (R * L + R ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro L hL hlt
      refine h.mv_large (by omega) ?_
      have hTL : T < L := Nat.lt_of_floor_lt hlt
      linarith [Nat.cast_nonneg (α := ℝ) L]
    | succ n ih =>
      intro L hL hlt
      by_cases hc : 5 * (L : ℝ) / 4 ≤ T
      · exact h.step6_refl hL0 hL (by omega) hc fun m hm => ih m (by omega) (by omega)
      · exact h.mv_large (by omega) (not_le.mp hc)
  exact fun L hL => key (⌊T⌋₊ + 1) L hL (by omega)

/-! ### Step 2: all lengths -/

-- For small lengths, choose `X = 16 (Y/L)²` so that `⌊2X⌋₊` reaches the large range.
private lemma BootHyp.step7_refl (h : BootHyp A R T Y κ) {L0 L : ℕ}
    (hL0 : 4 * Y ^ 2 ≤ (L0 : ℝ) ^ 3) (hL0' : (L0 : ℝ) ^ 3 ≤ 32 * Y ^ 2) (hL : L < L0)
    (hL2 : 2 ≤ L) (hc : 5 * (L : ℝ) / 4 ≤ T) :
    A L ≤ 2000 * κ ^ 6 * (R * L + R ^ 2 + R * Real.sqrt R * (Y / L)) := by
  have hR := h.one_le_R
  have hκ := h.one_le_κ
  have hY := h.one_le_T.trans h.T_le_Y
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hYL : 0 ≤ Y / L := by positivity
  have hL0X : (L0 : ℝ) ≤ 2 * (16 * (Y / L) ^ 2) := by
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hLL0 : (L : ℝ) ≤ L0 := by exact_mod_cast hL.le
    calc (L0 : ℝ) * (L : ℝ) ^ 2 ≤ (L0 : ℝ) * (L0 : ℝ) ^ 2 := by gcongr
      _ ≤ 2 * (16 * Y ^ 2) := by linarith
  have hX : 16 * (Y / L) ^ 2 ≤ 16 * Y ^ 3 := by
    have hdiv : Y / L ≤ Y := div_le_self (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hYL hdiv 2).trans
      (pow_le_pow_right₀ hY (by decide : 2 ≤ 3))) (by norm_num)
  have hsq : R ^ 2 * (R * (16 * (Y / L) ^ 2) + R ^ 2) ≤
      (R * L + R ^ 2 + 4 * (R * Real.sqrt R * (Y / L))) ^ 2 := by
    calc R ^ 2 * (R * (16 * (Y / L) ^ 2) + R ^ 2) =
          (R ^ 2) ^ 2 + (4 * (R * Real.sqrt R * (Y / L))) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            ring
      _ ≤ (R ^ 2 + 4 * (R * Real.sqrt R * (Y / L))) ^ 2 := by
          rw [add_sq]
          gcongr
          exact le_add_of_nonneg_right (by positivity)
      _ ≤ (R * L + R ^ 2 + 4 * (R * Real.sqrt R * (Y / L))) ^ 2 := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  have hA := h.reflect_of_large hL2 hc ⟨by linarith [sq_nonneg (Y / L)], hX⟩
    (fun m hm => h.step6 hL0 m ((Nat.le_floor hL0X).trans hm))
    (by linarith [sq_nonneg R, show 0 ≤ R * Real.sqrt R * (Y / L) by positivity]) hsq
  linarith only [hA, show 0 ≤ κ ^ 6 * (R * L + R ^ 2) by positivity,
    show 0 ≤ κ ^ 6 * (R * Real.sqrt R * (Y / L)) by positivity]

-- All lengths: `A L ≲ R L + R ^ 2 + R ^ {3/2} Y / L`.
private lemma BootHyp.step7 (h : BootHyp A R T Y κ) {L0 : ℕ}
    (hL0 : 4 * Y ^ 2 ≤ (L0 : ℝ) ^ 3) (hL0' : (L0 : ℝ) ^ 3 ≤ 32 * Y ^ 2) :
    ∀ L : ℕ, 1 ≤ L → A L ≤ 2000 * κ ^ 6 * (R * L + R ^ 2 + R * Real.sqrt R * (Y / L)) := by
  intro L hL
  have hR := h.one_le_R
  have hT := h.one_le_T
  have hTY := h.T_le_Y
  have hκ := h.one_le_κ
  have hκ6 : κ ≤ κ ^ 6 := le_self_pow₀ hκ (by norm_num)
  have extend (hA : A L ≤ 144 * κ ^ 6 * (R * L + R ^ 2)) :
      A L ≤ 2000 * κ ^ 6 * (R * L + R ^ 2 + R * Real.sqrt R * (Y / L)) := by
    have hY : 0 ≤ Y := by linarith
    linarith only [hA, show 0 ≤ κ ^ 6 * (R * L + R ^ 2) by positivity,
      show 0 ≤ κ ^ 6 * (R * Real.sqrt R * (Y / L)) by positivity]
  by_cases hL0L : L0 ≤ L
  · exact extend (h.step6 hL0 L hL0L)
  push Not at hL0L
  by_cases hc : 5 * (L : ℝ) / 4 ≤ T
  · by_cases hL1 : L = 1
    · subst hL1
      have h1 := h.at_one
      have hY0 : 0 ≤ Y := by linarith
      have : κ * R ^ 2 ≤ κ ^ 6 * R ^ 2 := mul_le_mul_of_nonneg_right hκ6 (sq_nonneg R)
      have : 0 ≤ κ ^ 6 * R := by positivity
      have : 0 ≤ κ ^ 6 * (R * Real.sqrt R * Y) := by positivity
      have : 0 ≤ κ ^ 6 * R ^ 2 := by positivity
      simp only [Nat.cast_one, mul_one, div_one]
      linarith
    · exact h.step7_refl hL0 hL0' hL0L (by omega) hc
  · exact extend (h.mv_large hL (not_le.mp hc))

/-! ### Step 3: optimizing the length -/

-- The term `R ^ {3/2} Y / L` is at most `Z Y / T` once `L ^ 4 ≥ R T ^ 2`.
private lemma rpow_term_le {R T Y Z L : ℝ} (hR : 1 ≤ R) (hT : 1 ≤ T) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hZ4 : R ^ 5 * T ^ 2 ≤ Z ^ 4) (hL : 0 < L) (hL4 : R * T ^ 2 ≤ L ^ 4) :
    R * Real.sqrt R * (Y / L) ≤ Z * (Y / T) := by
  have hsR := Real.sqrt_nonneg R
  have hsR2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
  have key : R * Real.sqrt R * T ≤ Z * L := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
    have e : (R * Real.sqrt R * T) ^ 4 = R ^ 6 * T ^ 4 := by
      have : Real.sqrt R ^ 4 = R ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hsR2]
      calc (R * Real.sqrt R * T) ^ 4 = R ^ 4 * Real.sqrt R ^ 4 * T ^ 4 := by ring
        _ = R ^ 6 * T ^ 4 := by rw [this]; ring
    rw [e, mul_pow]
    have h1 : 0 ≤ R * T ^ 2 := by positivity
    calc R ^ 6 * T ^ 4 = (R ^ 5 * T ^ 2) * (R * T ^ 2) := by ring
      _ ≤ Z ^ 4 * L ^ 4 := mul_le_mul hZ4 hL4 h1 (by positivity)
  have hT0 : 0 < T := by linarith
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hL hT0]
  have := mul_le_mul_of_nonneg_left key hY
  linarith

-- All lengths, optimized.
private lemma BootHyp.step8 (h : BootHyp A R T Y κ) {L0 Ls : ℕ} {Z : ℝ}
    (hL0 : 4 * Y ^ 2 ≤ (L0 : ℝ) ^ 3) (hL0' : (L0 : ℝ) ^ 3 ≤ 32 * Y ^ 2) (hZ : 0 ≤ Z)
    (hZ4 : R ^ 5 * T ^ 2 ≤ Z ^ 4) (hLs1 : 1 ≤ Ls) (hLs : R * T ^ 2 ≤ (Ls : ℝ) ^ 4)
    (hLs' : (Ls : ℝ) ^ 4 ≤ 16 * (R * T ^ 2)) :
    ∀ L : ℕ, 1 ≤ L → A L ≤ 24000 * κ ^ 7 * (R ^ 2 + R * L + Z * (Y / T)) := by
  intro L hL
  have hR := h.one_le_R
  have hT := h.one_le_T
  have hTY := h.T_le_Y
  have hκ := h.one_le_κ
  have hRT := h.R_le
  have hY0 : 0 ≤ Y := by linarith
  have h7 := h.step7 hL0 hL0'
  have hYT : 1 ≤ Y / T := by rw [le_div_iff₀ (by linarith)]; linarith
  have hZYT : Z ≤ Z * (Y / T) := le_mul_of_one_le_right hZ hYT
  have hRL0 : 0 ≤ R * L := by positivity
  have hZY0 : 0 ≤ Z * (Y / T) := by positivity
  have hκ6 : (0 : ℝ) ≤ κ ^ 6 := by positivity
  have hκ7 : κ ^ 6 ≤ κ ^ 7 := by
    rw [pow_succ]
    exact le_mul_of_one_le_right hκ6 hκ
  have hLs1r : (1 : ℝ) ≤ Ls := by exact_mod_cast hLs1
  -- `R Ls ≤ 2 Z`
  have hRLs : R * Ls ≤ 2 * Z := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp ?_
    calc (R * Ls) ^ 4 = R ^ 4 * (Ls : ℝ) ^ 4 := by ring
      _ ≤ R ^ 4 * (16 * (R * T ^ 2)) := by gcongr
      _ = 16 * (R ^ 5 * T ^ 2) := by ring
      _ ≤ 16 * Z ^ 4 := by gcongr
      _ = (2 * Z) ^ 4 := by ring
  by_cases hLL : Ls ≤ L
  · have h1 := h7 L hL
    have hL4 : R * T ^ 2 ≤ (L : ℝ) ^ 4 :=
      hLs.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLL) 4)
    have h2 := rpow_term_le hR hT hY0 hZ hZ4 (by positivity) hL4
    have h3 : A L ≤ 2000 * κ ^ 6 * (R * L + R ^ 2 + Z * (Y / T)) :=
      h1.trans (by gcongr)
    have h4 : 0 ≤ R ^ 2 + R * L + Z * (Y / T) := by positivity
    have h5 : κ ^ 6 * (R ^ 2 + R * L + Z * (Y / T)) ≤ κ ^ 7 * (R ^ 2 + R * L + Z * (Y / T)) :=
      mul_le_mul_of_nonneg_right hκ7 h4
    have h6 : 0 ≤ κ ^ 7 * (R ^ 2 + R * L + Z * (Y / T)) := by positivity
    linarith
  · push Not at hLL
    have hLsY : (Ls : ℝ) ≤ 64 * Y ^ 3 := by
      have e1 : (Ls : ℝ) ≤ (Ls : ℝ) ^ 4 := by
        have := pow_le_pow_right₀ hLs1r (show 1 ≤ 4 by norm_num)
        simpa using this
      have e2 : T ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by linarith) hTY 3
      have e3 : R * T ^ 2 ≤ 2 * T * T ^ 2 := mul_le_mul_of_nonneg_right hRT (by positivity)
      have e4 : 0 ≤ Y ^ 3 := by positivity
      linarith
    have hlift := h.lift hL hLL.le hLsY (B := 2000 * κ ^ 6 * (R ^ 2 + 6 * (Z * (Y / T))))
      (fun m hm1 hm2 => by
        have hm1' : 1 ≤ m := by omega
        have hmr : (Ls : ℝ) ≤ 2 * m := by exact_mod_cast hm1
        have hmr' : (m : ℝ) ≤ 2 * Ls := by exact_mod_cast hm2
        have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1'
        have e1 := h7 m hm1'
        have e2 : R * Real.sqrt R * (Y / m) ≤ 2 * (R * Real.sqrt R * (Y / Ls)) := by
          have hYm : Y / m ≤ 2 * (Y / Ls) := by
            rw [mul_div_assoc', div_le_div_iff₀ hm0 (by positivity)]
            have := mul_le_mul_of_nonneg_left hmr hY0
            linarith
          have hRs : 0 ≤ R * Real.sqrt R := by positivity
          have := mul_le_mul_of_nonneg_left hYm hRs
          linarith
        have e3 := rpow_term_le hR hT hY0 hZ hZ4 (by positivity) hLs
        have e4 : R * m ≤ 4 * (Z * (Y / T)) := by
          have : R * m ≤ R * (2 * Ls) := mul_le_mul_of_nonneg_left hmr' (by linarith)
          linarith
        refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith)
    have h4 : 0 ≤ R ^ 2 + R * L + Z * (Y / T) := by positivity
    have h5 : 0 ≤ R ^ 2 + 6 * (Z * (Y / T)) := by positivity
    have h6 : 0 ≤ κ ^ 7 * R ^ 2 := by positivity
    have h7 : 0 ≤ κ ^ 7 * (R * L) := by positivity
    calc A L ≤ 2 * κ * (2000 * κ ^ 6 * (R ^ 2 + 6 * (Z * (Y / T)))) := hlift
      _ ≤ 24000 * κ ^ 7 * (R ^ 2 + R * L + Z * (Y / T)) := by linarith

-- A natural number whose `k`-th power lies in `[x, 2 ^ k x]`.
private lemma exists_nat_pow_mem {x : ℝ} (hx : 1 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n : ℕ, 1 ≤ n ∧ x ≤ (n : ℝ) ^ k ∧ (n : ℝ) ^ k ≤ 2 ^ k * x := by
  have hex : ∃ n : ℕ, x ≤ (n : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := exists_nat_ge x
    refine ⟨n, hn.trans ?_⟩
    have : (1 : ℝ) ≤ n := by linarith
    simpa using pow_le_pow_right₀ this hk
  classical
  set n := Nat.find hex with hn
  have hspec : x ≤ (n : ℝ) ^ k := Nat.find_spec hex
  have hn1 : 1 ≤ n := by
    by_contra hc
    push Not at hc
    have : n = 0 := by omega
    rw [this, Nat.cast_zero, zero_pow (by omega)] at hspec
    linarith
  refine ⟨n, hn1, hspec, ?_⟩
  by_cases hn2 : n = 1
  · rw [hn2, Nat.cast_one, one_pow]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    exact hx.trans (le_mul_of_one_le_left (by linarith) this)
  · have hmin : ¬ x ≤ ((n - 1 : ℕ) : ℝ) ^ k := Nat.find_min hex (by omega)
    push Not at hmin
    have hle : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast this
    calc (n : ℝ) ^ k ≤ (2 * ((n - 1 : ℕ) : ℝ)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle k
      _ = 2 ^ k * ((n - 1 : ℕ) : ℝ) ^ k := by ring
      _ ≤ 2 ^ k * x := by gcongr

/-- **Heath-Brown's bootstrap.** Let $A$ be a real function on the positive integers and let
$R, T, Y, \kappa, Z$ be reals with $1 \le R \le 2T$, $1 \le T \le Y$, $\kappa \ge 1$, $Z \ge 0$
and $Z^4 \ge R^5 T^2$. Suppose that $A \ge 0$, $A(1) \le \kappa R^2$,
$A(L) \le \kappa R (T + L)$ for all $L$; that for $1 \le K \le L' \le 64 Y^3$ there is
$L'' \in [L'/2, L']$ with $A(K) \le \kappa (A(L'') + A(2L''))$; that
$A(Q)^2 \le \kappa R^2 (A(Q^2) + A(2Q^2))$ for $1 \le Q \le 2Y$; and that for $L \ge 2$ with
$5L/4 \le T$ and every $\beta$ bounding $A$ on $[1, Y/L]$, $A(L) \le \kappa (RL + \beta)$.
Then $A(L) \le 24000\, \kappa^7 (R^2 + RL + Z\, Y/T)$ for every $L \ge 1$. -/
public theorem bootstrap_bound {A : ℕ → ℝ} {R T Y κ Z : ℝ} (hR : 1 ≤ R) (hRT : R ≤ 2 * T)
    (hT : 1 ≤ T) (hTY : T ≤ Y) (hκ : 1 ≤ κ) (hZ : 0 ≤ Z) (hZ4 : R ^ 5 * T ^ 2 ≤ Z ^ 4)
    (hA0 : ∀ L : ℕ, 1 ≤ L → 0 ≤ A L) (hA1 : A 1 ≤ κ * R ^ 2)
    (hMV : ∀ L : ℕ, 1 ≤ L → A L ≤ κ * R * (T + L))
    (hMono : ∀ K L' : ℕ, 1 ≤ K → K ≤ L' → (L' : ℝ) ≤ 64 * Y ^ 3 →
      ∃ L'' : ℕ, L' ≤ 2 * L'' ∧ L'' ≤ L' ∧ A K ≤ κ * (A L'' + A (2 * L'')))
    (hSq : ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ 2 * Y →
      A Q ^ 2 ≤ κ * R ^ 2 * (A (Q * Q) + A (2 * (Q * Q))))
    (hRefl : ∀ L : ℕ, 2 ≤ L → 5 * (L : ℝ) / 4 ≤ T → ∀ β : ℝ,
      (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ Y / L → A K ≤ β) → A L ≤ κ * (R * L + β)) :
    ∀ L : ℕ, 1 ≤ L → A L ≤ 24000 * κ ^ 7 * (R ^ 2 + R * L + Z * (Y / T)) := by
  have h : BootHyp A R T Y κ := ⟨hR, hRT, hT, hTY, hκ, hA0, hA1, hMV, hMono, hSq, hRefl⟩
  have hY : 1 ≤ 4 * Y ^ 2 := by
    have : 1 ≤ Y ^ 2 := one_le_pow₀ (by linarith)
    linarith
  obtain ⟨L0, _, hL0, hL0'⟩ := exists_nat_pow_mem hY (k := 3) (by norm_num)
  have hRT2 : 1 ≤ R * T ^ 2 := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hT)
  obtain ⟨Ls, hLs1, hLs, hLs'⟩ := exists_nat_pow_mem hRT2 (k := 4) (by norm_num)
  refine h.step8 hL0 ?_ hZ hZ4 hLs1 hLs ?_
  · linarith
  · linarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
