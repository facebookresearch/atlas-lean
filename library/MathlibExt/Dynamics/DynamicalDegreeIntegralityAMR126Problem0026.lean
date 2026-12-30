/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import MathlibExt.RingTheory.AlgebraicIndependent.Jacobian
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A nonintegral dynamical degree over ℚ

The theorem `integralityConjecture_refuted` gives a counterexample to the Bellon–Viallet
integrality conjecture. The map on ℙ³ is represented by four forms of degree 396. Its
Jacobian determinant at the all-ones point certifies dominance.

An integer orbit determines weights for a recurrence with real parameter δ. Compactness
gives a δ between 101 and 202 for which the remainders grow at most as fast as 2ⁿ.
Long intervals where the orbit is negative force a transformed remainder to grow by δ
at every step. A number field norm estimate rules this out if δ is an algebraic integer.

For each prime polynomial we track differences of multiplicities in the iterated tuple.
A weighted sum over these primes equals 6δⁿ. Comparing it with the multiplicities in a
tuple of least degree bounds `ratDeg` between δⁿ / 5 and 48δⁿ. Taking nth roots gives
the required limit.


## Attribution
Source: R. Benedetto, P. Ingram, R. Jones, M. Manes, J. H. Silverman, T. J. Tucker, Current trends
and open problems in arithmetic dynamics, Bull. Amer. Math. Soc. 56 (2019), 611-685,
arXiv:1806.04980, section 'Dynamical Degrees of Rational Maps', Conjecture (Integrality Conjecture),
Conjecture 13.17 of the published version. UnsolvedMath record UM-00800403 (`AMR-126-0026`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Dynamics.DynamicalDegreeIntegralityAMR126Problem0026Wanted

open Filter Topology

/-- The composite `F ∘ G` of two tuples of polynomials in `N + 1` variables (substitute `G` into
each component of `F`); for homogeneous tuples this is a lift of the composite rational map. -/
noncomputable def compTuple {N : ℕ} (F G : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) :
    Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ :=
  fun i => MvPolynomial.bind₁ G (F i)

/-- The `n`-fold composite `F ∘ ⋯ ∘ F` (the identity tuple for `n = 0`). -/
noncomputable def iterTuple {N : ℕ} (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) (n : ℕ) :
    Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ :=
  (compTuple F)^[n] MvPolynomial.X

/-- The degree of the rational map of `ℙᴺ` represented by the tuple `G`: the least `e` such that a
nonzero tuple of degree-`e` forms is proportional to `G` (`Hᵢ Gⱼ = Hⱼ Gᵢ`). For a nonzero tuple of
forms of a common degree this is the common degree of the components of `G` after removing their
common factor. When no such `e` exists, as for `G = (X₀ + 1, 1)` with `N = 1`, the value is `0`,
the infimum of the empty set in `ℕ`. -/
noncomputable def ratDeg {N : ℕ} (G : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) : ℕ :=
  sInf {e | ∃ H : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ, H ≠ 0 ∧
    (∀ i, (H i).IsHomogeneous e) ∧ ∀ i j, H i * G j = H j * G i}

/-- `F` defines a dominant rational self-map of `ℙᴺ` over `ℚ`: its components are forms of a
common degree and are algebraically independent (the cone map `𝔸ᴺ⁺¹ → 𝔸ᴺ⁺¹` is dominant). -/
def IsDominantRationalSelfMap {N : ℕ} (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ) : Prop :=
  (∃ d : ℕ, ∀ i, (F i).IsHomogeneous d) ∧ AlgebraicIndependent ℚ F

/-- Integrality Conjecture (Bellon–Viallet): the dynamical degree
`δ_f = lim_n deg(fⁿ)^(1/n)` of every dominant rational self-map `f` of `ℙᴺ` is an algebraic
integer. -/
def integralityConjecture : Prop :=
  ∀ (N : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℚ), IsDominantRationalSelfMap F →
    ∀ δ : ℝ, Tendsto (fun n : ℕ => (ratDeg (iterTuple F n) : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 δ) →
      IsIntegral ℤ δ

open NumberField

-- Each nonzero algebraic integer has absolute norm at least one. Bounding all other
-- conjugates gives an exponential lower bound for the positive real value of u n.
private theorem gap_bound {δ A B C : ℝ} {u : ℕ → ℝ} {a b : ℕ → ℤ}
    (hd : 4 ≤ δ) (hc : 1 ≤ C)
    (hu : ∀ n, 0 < u n ∧ u n ≤ C * 2 ^ n)
    (ha : ∀ n, |(a n : ℝ)| ≤ C * 2 ^ n)
    (hb : ∀ n, |(b n : ℝ)| ≤ C * 2 ^ n)
    (step : ∀ n, u (n + 1) = δ * u n + A * a n + B * b n)
    (hi : IsIntegral ℤ δ) (hiA : IsIntegral ℤ A) (hiB : IsIntegral ℤ B)
    (hiu : IsIntegral ℤ (u 0)) :
    ∃ k : ℕ, ∀ n : ℕ, u (n + k * (n + 1)) ≠ δ ^ (k * (n + 1)) * u n := by
  let S : Set ℝ := {δ, A, B, u 0}
  have hS : S.Finite := by simp [S]
  let instLocalAuto1 : Fintype S := hS.fintype
  let K := IntermediateField.adjoin ℚ S
  have hInt : ∀ x ∈ S, IsIntegral ℤ x := by
    simp [S, hi, hiA, hiB, hiu]
  let instLocalAuto2 : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (hInt x hx).tower_top
  let instLocalAuto3 : NumberField K := {}
  let f : K →+* ℝ := K.val.toRingHom
  have liftInt : ∀ x ∈ S, ∃ y : K, f y = x ∧ IsIntegral ℤ y := by
    intro x hx
    refine ⟨⟨x, IntermediateField.subset_adjoin ℚ S hx⟩, rfl, ?_⟩
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp (hInt x hx)
  obtain ⟨d, ed, id'⟩ := liftInt δ (by simp [S])
  obtain ⟨p, ep, ip⟩ := liftInt A (by simp [S])
  obtain ⟨q, eq, iq⟩ := liftInt B (by simp [S])
  obtain ⟨z, ez, iz⟩ := liftInt (u 0) (by simp [S])
  let D := 2 + C + house z + house d + house p + house q
  have hD : 2 ≤ D := by
    dsimp [D]
    linarith [house_nonneg z, house_nonneg d, house_nonneg p, house_nonneg q]
  have hD' : 0 < D := by linarith
  have hC : 0 < C := by linarith
  have bound (n : ℕ) : C * 2 ^ n ≤ D ^ (n + 1) := by
    rw [pow_succ']
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by norm_num) hD _) (by positivity) hD'.le
    dsimp [D]
    linarith [house_nonneg z, house_nonneg d, house_nonneg p, house_nonneg q]
  have liftSeq (n : ℕ) : ∃ y : K, f y = u n ∧ IsIntegral ℤ y ∧ house y ≤ D ^ (n + 1) := by
    induction n with
    | zero =>
      refine ⟨z, ez, iz, ?_⟩
      rw [zero_add, pow_one]
      dsimp [D]
      linarith [house_nonneg d, house_nonneg p, house_nonneg q]
    | succ n ih =>
      obtain ⟨y, ey, iy, hy⟩ := ih
      refine ⟨d * y + p * a n + q * b n, ?_,
        ((id'.mul iy).add (ip.mul (isIntegral_intCast _))).add (iq.mul (isIntegral_intCast _)), ?_⟩
      · rw [step, map_add, map_add, map_mul, map_mul, map_mul, map_intCast, map_intCast,
          ed, ep, eq, ey]
      have hmul (v w : K) (hw : house w ≤ D ^ (n + 1)) :
          house (v * w) ≤ house v * D ^ (n + 1) :=
        (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left hw (house_nonneg _))
      have cast (i : ℤ) (h : |(i : ℝ)| ≤ C * 2 ^ n) : house (i : K) ≤ D ^ (n + 1) := by
        rw [house_intCast, Int.cast_abs]
        exact h.trans (bound n)
      refine (house_add_le _ _).trans ((add_le_add ((house_add_le _ _).trans
        (add_le_add (hmul d y hy) (hmul p _ (cast _ (ha n))))) (hmul q _ (cast _ (hb n)))).trans ?_)
      rw [← add_mul, ← add_mul, pow_succ' D (n + 1)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [D]
      linarith [house_nonneg z]
  let r := Module.finrank ℚ K - 1
  have lower (n : ℕ) : 1 ≤ u n * (D ^ r) ^ (n + 1) := by
    obtain ⟨y, ey, iy, hy⟩ := liftSeq n
    let w : 𝓞 K := ⟨y, iy⟩
    have hw : w ≠ 0 := by
      intro h
      have e : y = 0 := congrArg (fun v : 𝓞 K => (v : K)) h
      rw [e, map_zero] at ey
      exact (hu n).1.ne ey
    have hn := (Algebra.norm_ne_zero_iff_of_basis (RingOfIntegers.basis K)).mpr hw
    have hn' : 1 ≤ ‖Algebra.norm ℚ (w : K)‖ := by
      rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs]
      exact_mod_cast Int.one_le_abs hn
    have h := hn'.trans (norm_norm_le_norm_mul_house_pow y (Complex.ofRealHom.comp f))
    rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs,
      ey, abs_of_pos (hu n).1] at h
    rw [← pow_mul, mul_comm r, pow_mul]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (house_nonneg _) hy _) (hu n).1.le)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * C * D ^ r) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, fun n e => ?_⟩
  let m := k * (n + 1)
  have big : (2 * C * D ^ r) ^ (n + 1) < (2 : ℝ) ^ m := by
    rw [show m = k * (n + 1) from rfl, pow_mul]
    exact pow_lt_pow_left₀ hk (by positivity) (Nat.succ_ne_zero n)
  have small : C * 2 ^ n * (D ^ r) ^ (n + 1) < u n * 2 ^ m * (D ^ r) ^ (n + 1) := by
    calc
      _ ≤ (2 * C * D ^ r) ^ (n + 1) := by
        rw [mul_pow, mul_pow, pow_succ (2 : ℝ), pow_succ C]
        have h1 := one_le_pow₀ hc (n := n)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h2 : 1 ≤ 2 * C ^ n := by linarith
        convert mul_le_mul_of_nonneg_left h2 (show 0 ≤ C * 2 ^ n by positivity) using 1 <;> ring
      _ < 2 ^ m := big
      _ ≤ _ := by
        rw [mul_right_comm (u n)]
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right (lower n) (show 0 ≤ (2 : ℝ) ^ m by positivity))
  have h := lt_of_mul_lt_mul_right small (by positivity)
  have h' : C * 2 ^ (n + m) < u (n + m) := by
    rw [pow_add, ← mul_assoc, e]
    calc
      _ < u n * 2 ^ m * 2 ^ m := mul_lt_mul_of_pos_right h (by positivity)
      _ = 4 ^ m * u n := by rw [mul_assoc, ← mul_pow, mul_comm]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd _) (hu n).1.le
  exact h'.not_ge (hu _).2

private def scale (n : ℕ) : ℤ := 2 ^ n

-- Above the moving threshold the next value is large and negative. Below zero
-- each step adds just three, producing the long intervals used in the norm argument.
private def orbit : ℕ → ℤ
  | 0 => 1
  | n + 1 => orbit n + 3 + 3 * max (orbit n) 0 - 18 * max (orbit n - 48 * scale n) 0

private lemma scale_succ (n : ℕ) : scale (n + 1) = 2 * scale n := pow_succ' _ _

private lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private lemma scale_mono {i j : ℕ} (h : i ≤ j) : scale i ≤ scale j :=
  pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) h

private lemma scale_dichotomy (i j : ℕ) :
    scale i ≤ 32 * scale j ∨ 64 * scale j ≤ scale i := by
  rcases le_or_gt i (j + 5) with h | h
  · left
    have hh := scale_mono h
    simp only [scale, pow_add] at hh ⊢
    linarith
  · right
    have hh := scale_mono (show j + 6 ≤ i by omega)
    simp only [scale, pow_add] at hh ⊢
    linarith

private lemma orbit_bounds (n : ℕ) :
    orbit n % 3 = 1 ∧ -16 * scale n < orbit n ∧ orbit n + 1 ≤ 64 * scale n ∧
    (0 < orbit n → ∃ i, orbit n + 1 = scale i) := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide, fun _ => ⟨1, by decide⟩⟩
  | succ n ih =>
    obtain ⟨hr, hl, hu, hp⟩ := ih
    have hs := scale_pos n
    rw [orbit, scale_succ]
    refine ⟨by omega, ?_⟩
    by_cases hx : 0 < orbit n
    · obtain ⟨i, hi⟩ := hp hx
      rcases scale_dichotomy i n with h | h
      · refine ⟨by omega, by omega, fun _ => ⟨i + 2, ?_⟩⟩
        rw [scale_succ, scale_succ]
        omega
      · have hn : 5 ≤ n := by
          by_contra! hlt
          interval_cases n <;> norm_num [orbit, scale] at hu hi h ⊢ <;> omega
        have h32 : 32 ≤ scale n := scale_mono hn
        exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, fun _ => ⟨1, by have : scale 1 = 2 := rfl; omega⟩⟩

private lemma orbit_rise (n : ℕ) (h : orbit n < 48 * scale n) :
    orbit (n + 1) = orbit n + 3 + 3 * max (orbit n) 0 := by
  rw [orbit]
  omega

private lemma orbit_hits (m : ℕ) : ∃ n ≥ m, 48 * scale n < orbit n := by
  by_contra! h
  have step (n : ℕ) (hn : m ≤ n) :
      orbit (n + 1) = orbit n + 3 + 3 * max (orbit n) 0 :=
    orbit_rise n (by have := (orbit_bounds n).1; have := h n hn; omega)
  have rise (j : ℕ) : orbit m + 3 * j ≤ orbit (m + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, step _ (by omega)]
      omega
  let l := m + (orbit m).natAbs + 1
  have hml : m ≤ l := by dsimp [l]; omega
  have pos : 0 < orbit l := by
    have hh := rise ((orbit m).natAbs + 1)
    rw [← Nat.add_assoc] at hh
    dsimp [l]
    omega
  have fast (j : ℕ) : scale j * scale j ≤ orbit (l + j) := by
    induction j with
    | zero => simpa [scale] using (show 1 ≤ orbit l by omega)
    | succ j ih =>
      rw [← Nat.add_assoc, step _ (by omega), scale_succ]
      nlinarith [le_max_left (orbit (l + j)) (0 : ℤ)]
  have hh := (fast (l + 6)).trans (h _ (by omega))
  simp only [scale, pow_add] at hh
  nlinarith [show (0 : ℤ) < (2 ^ l) ^ 2 by positivity]

private lemma orbit_gaps (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ j < k * (n + 1), orbit (n + j) < 0 := by
  obtain ⟨t, ht, hit⟩ := orbit_hits (k + 5)
  have quadratic (i : ℕ) (hi : 5 ≤ i) : (i : ℤ) * i ≤ scale i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [scale_succ]
      push_cast
      nlinarith [show (5 : ℤ) ≤ i by omega]
  have big : (k : ℤ) * (t + 2) ≤ 2 * scale t := by
    nlinarith [quadratic t (by omega), show (k : ℤ) + 5 ≤ t by omega]
  have hs : 32 ≤ scale t := scale_mono (by omega : 5 ≤ t)
  have crash : orbit (t + 1) = 17 - 32 * scale t := by
    obtain ⟨-, -, hu, hp⟩ := orbit_bounds t
    obtain ⟨i, hi⟩ := hp (by omega)
    have hh := scale_dichotomy i t
    rw [orbit]
    omega
  refine ⟨t + 1, by omega, ?_⟩
  have coast (j : ℕ) (hj : j ≤ k * (t + 1 + 1)) :
      orbit (t + 1 + j) = 17 - 32 * scale t + 3 * j ∧ orbit (t + 1 + j) < 0 := by
    have hj' : (j : ℤ) ≤ 2 * scale t := by
      apply le_trans _ big
      exact_mod_cast hj
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; omega
    | succ j ih =>
      obtain ⟨he, hn⟩ := ih (by omega) (by omega)
      rw [← Nat.add_assoc, orbit_rise _ (by have := scale_pos (t + 1 + j); omega)]
      omega
  exact fun j hj => (coast j hj.le).2

private def weight (n : ℕ) : ℝ :=
  (↑(48 * scale n + 2 * orbit n + max (orbit n - 48 * scale n) 0 +
    (if n = 0 then 51 else 0) : ℤ) : ℝ)

private lemma weight_zero : weight 0 = 101 := by norm_num [weight, scale, orbit]

private lemma weight_bounds (n : ℕ) : 0 < weight n ∧ weight n ≤ 192 * 2 ^ n := by
  rcases n with _ | n
  · rw [weight_zero]
    norm_num
  · obtain ⟨-, hl, hu, -⟩ := orbit_bounds (n + 1)
    have hs := scale_pos (n + 1)
    unfold weight
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    norm_cast
    unfold scale at *
    push_cast
    omega

private noncomputable def rem (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => δ * rem δ n - weight n

private lemma exists_base :
    ∃ δ ∈ Set.Icc (101 : ℝ) 202, ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n) := by
  let I (n : ℕ) := Set.Icc (101 : ℝ) 202 ∩
    (fun δ => rem δ n) ⁻¹' Set.Icc (0 : ℝ) (2 * 2 ^ n)
  have cont (n : ℕ) : Continuous (fun δ => rem δ n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact (continuous_id.mul ih).sub continuous_const
  have closed (n : ℕ) : IsClosed (I n) :=
    isClosed_Icc.inter (isClosed_Icc.preimage (cont n))
  have nest (n : ℕ) : I (n + 1) ⊆ I n := by
    rintro δ ⟨hd, h⟩
    change rem δ (n + 1) ∈ Set.Icc _ _ at h
    rw [Set.mem_Icc, rem, pow_succ] at h
    obtain ⟨hl, hu⟩ := weight_bounds n
    refine ⟨hd, ?_⟩
    have hd' := hd.1
    change (101 : ℝ) ≤ δ at hd'
    constructor
    · change 0 ≤ rem δ n
      nlinarith
    · change rem δ n ≤ 2 * 2 ^ n
      nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
  have small (n : ℕ) : rem 101 (n + 1) ≤ 0 := by
    induction n with
    | zero => norm_num [rem, weight_zero]
    | succ n ih =>
      rw [rem]
      linarith [(weight_bounds (n + 1)).1]
  have large (n : ℕ) : 2 ^ n ≤ rem 202 n := by
    induction n with
    | zero => simp [rem]
    | succ n ih =>
      rw [rem, pow_succ]
      linarith [(weight_bounds n).2, show (0 : ℝ) < 2 ^ n by positivity]
  have ne (n : ℕ) : (I n).Nonempty := by
    have hh : 0 ≤ rem 202 (n + 1) := le_trans (by positivity) (large _)
    obtain ⟨δ, hd, he⟩ := intermediate_value_Icc (by norm_num : (101 : ℝ) ≤ 202)
      (cont (n + 1)).continuousOn (show 0 ∈ Set.Icc _ _ from ⟨small n, hh⟩)
    refine ⟨δ, nest n ⟨hd, ?_⟩⟩
    change rem δ (n + 1) ∈ Set.Icc _ _
    change rem δ (n + 1) = 0 at he
    rw [he]
    exact ⟨le_rfl, by positivity⟩
  obtain ⟨δ, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    I nest ne (isCompact_Icc.inter_right (isClosed_Icc.preimage (cont 0))) closed
  exact ⟨δ, (Set.mem_iInter.mp h 0).1, fun n => (Set.mem_iInter.mp h n).2⟩

private lemma positive_tail {δ C : ℝ} {u : ℕ → ℝ} (hd : 4 ≤ δ)
    (hb : ∀ n, -(C * 2 ^ n) ≤ u n)
    (step : ∀ n, u (n + 1) ≤ δ * u n)
    (strict : ∀ n, ∃ m ≥ n, u (m + 1) < δ * u m) (n : ℕ) : 0 < u n := by
  have it (i j : ℕ) : u (i + j) ≤ δ ^ j * u i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  by_contra! h
  obtain ⟨m, hm, hx⟩ := strict n
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hd' : 0 < δ := by linarith
  have neg : u (n + l + 1) < 0 := hx.trans_le (mul_nonpos_of_nonneg_of_nonpos hd'.le
    ((it n l).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)))
  let i := n + l + 1
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C * 2 ^ i / -u i) (by norm_num : (1 : ℝ) < 2)
  have hs := (div_lt_iff₀ (show 0 < -u i by exact neg_pos.mpr neg)).mp hj
  have hh := (hb (i + j)).trans ((it i j).trans
    (mul_le_mul_of_nonpos_right (pow_le_pow_left₀ (by norm_num) hd j) neg.le))
  rw [pow_add, show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num] at hh
  linarith [mul_lt_mul_of_pos_right hs (show (0 : ℝ) < 2 ^ j by positivity)]

set_option maxHeartbeats 1000000 in
-- Expanding the recurrence and clearing its two geometric terms takes extra ring reductions.
private lemma base_not_integral {δ : ℝ} (hd : 101 ≤ δ)
    (hr : ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n)) : ¬ IsIntegral ℤ δ := by
  intro hi
  let P := (δ - 2) * (δ - 1)
  let R := P * (δ - 1)
  let T := (δ - 1) ^ 2
  let u (n : ℕ) := R * rem δ (n + 1) - T * 48 * 2 ^ (n + 1) -
    2 * P * (orbit (n + 1) : ℝ) - 6 * (δ - 2)
  let a (n : ℕ) := max (orbit (n + 1)) 0
  let b (n : ℕ) := max (orbit (n + 1) - 48 * scale (n + 1)) 0
  let A := -(6 * P)
  let B := -((δ - 37) * P)
  have step (n : ℕ) : u (n + 1) = δ * u n + A * a n + B * b n := by
    dsimp only [u, R, T, A, B, P, a, b]
    rw [rem, orbit, weight]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, scale]
    push_cast
    rw [pow_succ _ (n + 1)]
    ring
  have hp : 0 < P := mul_pos (by linarith) (by linarith)
  have hR : 0 < R := mul_pos hp (by linarith)
  have hT : 0 ≤ T := sq_nonneg _
  have hA : A < 0 := neg_neg_of_pos (by positivity)
  have hB : B < 0 := neg_neg_of_pos (mul_pos (by linarith) hp)
  have na (n : ℕ) : 0 ≤ (a n : ℝ) := Int.cast_nonneg (le_max_right _ _)
  have nb (n : ℕ) : 0 ≤ (b n : ℝ) := Int.cast_nonneg (le_max_right _ _)
  let C := 128 + R * 4 + T * 96 + 256 * P + 6 * (δ - 2)
  have hc : 128 ≤ C := by unfold C; linarith
  have aux (n : ℕ) : |(orbit (n + 1) : ℝ)| ≤ 128 * 2 ^ n := by
    obtain ⟨-, hl, hu, -⟩ := orbit_bounds (n + 1)
    rw [scale_succ] at hl hu
    have hs := scale_pos n
    have hh : |orbit (n + 1)| ≤ 128 * scale n := by rw [abs_le]; omega
    unfold scale at hh
    exact_mod_cast hh
  have bd (n : ℕ) : -(C * 2 ^ n) ≤ u n ∧ u n ≤ C * 2 ^ n := by
    have h := hr (n + 1)
    rw [Set.mem_Icc, pow_succ] at h
    obtain ⟨hl, hu⟩ := abs_le.mp (aux n)
    have hs := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
    dsimp only [u, C]
    rw [pow_succ]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 hR.le,
      mul_le_mul_of_nonneg_left h.2 hR.le, mul_le_mul_of_nonneg_left hl hp.le,
      mul_le_mul_of_nonneg_left hu hp.le, mul_le_mul_of_nonneg_left hs hT,
      mul_le_mul_of_nonneg_left hs hR.le, mul_le_mul_of_nonneg_left hs
        (show 0 ≤ δ - 2 by linarith), hs, hd, hR, hT]
  have pos (n : ℕ) : 0 < u n := by
    refine positive_tail (by linarith : 4 ≤ δ) (fun i => (bd i).1) ?_ ?_ n
    · intro i
      rw [step]
      linarith [mul_nonpos_of_nonpos_of_nonneg hA.le (na i),
        mul_nonpos_of_nonpos_of_nonneg hB.le (nb i)]
    · intro i
      obtain ⟨m, hm, hit⟩ := orbit_hits (i + 1)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      change 48 * scale (j + 1) < orbit (j + 1) at hit
      have hj : 0 < (a j : ℝ) := by
        apply Int.cast_pos.mpr
        dsimp [a]
        have := scale_pos (j + 1)
        omega
      refine ⟨j, by omega, ?_⟩
      rw [step]
      linarith [mul_neg_of_neg_of_pos hA hj, mul_nonpos_of_nonpos_of_nonneg hB.le (nb j)]
  have ha (n : ℕ) : |(a n : ℝ)| ≤ C * 2 ^ n := by
    rw [abs_of_nonneg (na n)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (show 0 ≤ (2 : ℝ) ^ n by positivity))
    simp only [a, Int.cast_max, Int.cast_zero]
    exact max_le (abs_le.mp (aux n)).2 (by positivity)
  have hb (n : ℕ) : |(b n : ℝ)| ≤ C * 2 ^ n := by
    rw [abs_of_nonneg (nb n)]
    have h := ha n
    rw [abs_of_nonneg (na n)] at h
    refine le_trans (Int.cast_le.mpr ?_) h
    dsimp [a, b]
    have := scale_pos (n + 1)
    omega
  have int (i : ℤ) : IsIntegral ℤ (i : ℝ) := isIntegral_intCast i
  have int' (i : ℕ) : IsIntegral ℤ (i : ℝ) := by exact_mod_cast int i
  have iP : IsIntegral ℤ P := (hi.sub (int' 2)).mul (hi.sub isIntegral_one)
  have iA : IsIntegral ℤ A := ((int' 6).mul iP).neg
  have iB : IsIntegral ℤ B := ((hi.sub (int' 37)).mul iP).neg
  have iu : IsIntegral ℤ (u 0) := by
    dsimp only [u, R, T]
    rw [rem, rem, weight_zero]
    exact ((((iP.mul (hi.sub isIntegral_one)).mul
      ((hi.mul isIntegral_one).sub (int' 101))).sub
      ((((hi.sub isIntegral_one).pow 2).mul (int' 48)).mul ((int' 2).pow 1))).sub
      (((int' 2).mul iP).mul (int _))).sub ((int' 6).mul (hi.sub (int' 2)))
  obtain ⟨k, hk⟩ := gap_bound (by linarith : 4 ≤ δ) (by linarith : 1 ≤ C)
    (fun n => ⟨pos n, (bd n).2⟩) ha hb step hi iA iB iu
  obtain ⟨n, hn, gap⟩ := orbit_gaps k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have run (l : ℕ) (hl : l ≤ k * (j + 1)) : u (j + l) = δ ^ l * u j := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h := gap l (by nlinarith)
      rw [show j.succ + l = j + l + 1 by omega] at h
      have ha' : a (j + l) = 0 := max_eq_right h.le
      have hb' : b (j + l) = 0 := max_eq_right (by have := scale_pos (j + l + 1); omega)
      rw [← Nat.add_assoc, step, ih (by omega), ha', hb', pow_succ']
      simp [mul_assoc]
  exact hk j (run _ le_rfl)

open MvPolynomial

private abbrev Poly := MvPolynomial (Fin 4) ℚ
private abbrev Tuple := Fin 4 → Poly

private noncomputable def bin (G : Tuple) :=
  (G 0 * G 3) ^ 3 + (G 1 * G 2) ^ 3

private noncomputable def term (G : Tuple) :=
  G 0 * G 1 ^ 2 * G 2 * G 3 ^ 2

private noncomputable def left (G : Tuple) := bin G - term G
private noncomputable def right (G : Tuple) := left G - (term G + term G)

private noncomputable def advance (G : Tuple) : Tuple :=
  ![left G ^ 52 * right G ^ 14,
    G 0 ^ 14 * G 1 ^ 36 * G 2 ^ 17 * G 3 ^ 35 * right G ^ 45 * bin G * left G ^ 3,
    G 0 ^ 14 * G 1 ^ 35 * G 2 ^ 19 * G 3 ^ 34 * left G ^ 48 * bin G,
    G 0 ^ 14 * G 1 ^ 35 * G 2 ^ 17 * G 3 ^ 36 * right G ^ 48 * bin G]

private lemma homogeneous_advance {d : ℕ} {G : Tuple} (h : ∀ i, (G i).IsHomogeneous d) :
    ∀ i, (advance G i).IsHomogeneous (396 * d) := by
  have hp := (((h 0).mul (h 3)).pow 3).add (((h 1).mul (h 2)).pow 3)
  have he := (((h 0).mul ((h 1).pow 2)).mul (h 2)).mul ((h 3).pow 2)
  have hP : (bin G).IsHomogeneous (6 * d) := by convert hp using 1 <;> first | rfl | ring
  have hE : (term G).IsHomogeneous (6 * d) := by convert he using 1 <;> first | rfl | ring
  have hL : (left G).IsHomogeneous (6 * d) := hP.sub hE
  have hR : (right G).IsHomogeneous (6 * d) := hL.sub (hE.add hE)
  intro i
  fin_cases i
  · convert (hL.pow 52).mul (hR.pow 14) using 1 <;> first | rfl | ring
  · convert (((((((h 0).pow 14).mul ((h 1).pow 36)).mul ((h 2).pow 17)).mul
      ((h 3).pow 35)).mul (hR.pow 45)).mul hP).mul (hL.pow 3) using 1 <;> first | rfl | ring
  · convert ((((((h 0).pow 14).mul ((h 1).pow 35)).mul ((h 2).pow 19)).mul
      ((h 3).pow 34)).mul (hL.pow 48)).mul hP using 1 <;> first | rfl | ring
  · convert ((((((h 0).pow 14).mul ((h 1).pow 35)).mul ((h 2).pow 17)).mul
      ((h 3).pow 36)).mul (hR.pow 48)).mul hP using 1 <;> first | rfl | ring

set_option maxHeartbeats 2000000 in
-- Compute the sixteen entries separately before expanding the determinant.
private lemma dominant : IsDominantRationalSelfMap (N := 3) (advance X) := by
  refine ⟨⟨396 * 1, homogeneous_advance (isHomogeneous_X ℚ)⟩, ?_⟩
  apply AlgebraicIndependent.of_eval_jacobian_det_ne_zero _ (fun _ => 1)
  rw [RingHom.map_det]
  have mat : ((eval fun _ => 1).mapMatrix (RegularFunction.Jacobian (advance X))) =
      !![(104 : ℚ), 94, 104, 94; -43, -351, -49, -349;
         223, 169, 233, 167; 31, 361, 37, 363] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [RingHom.mapMatrix_apply, advance,
        left, right, bin, term, pderiv_pow, pderiv_mul, pderiv_X]
  rw [mat, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]

private lemma next_tuple (G : Tuple) : compTuple (N := 3) (advance X) G = advance G := by
  funext i
  fin_cases i <;> simp [compTuple, advance, right, left, bin, term]

private noncomputable def ord (p f : Poly) : ℤ := multiplicity p f

private lemma ord_mul {p f g : Poly} (hp : Prime p) (hf : f ≠ 0) (hg : g ≠ 0) :
    ord p (f * g) = ord p f + ord p g := by
  unfold ord
  rw [multiplicity_mul hp (hp.finiteMultiplicity_iff_ne_zero.mpr (mul_ne_zero hf hg)),
    Nat.cast_add]

private lemma ord_pow {p : Poly} (hp : Prime p) (f : Poly) (k : ℕ) :
    ord p (f ^ k) = k * ord p f := by
  unfold ord
  rw [multiplicity_pow hp, Nat.cast_mul]

private lemma ord_triangle {p f g h : Poly} (hp : Prime p) (hh : h ≠ 0)
    (sum : f + g = h) : min (ord p f) (ord p g) ≤ ord p h := by
  unfold ord
  rw [← Nat.cast_min, Nat.cast_le]
  apply (hp.finiteMultiplicity_iff_ne_zero.mpr hh).le_multiplicity_of_pow_dvd
  rw [← sum]
  exact dvd_add ((pow_dvd_pow p (min_le_left _ _)).trans (pow_multiplicity_dvd _ _))
    ((pow_dvd_pow p (min_le_right _ _)).trans (pow_multiplicity_dvd _ _))

private lemma triangle {p f g h : Poly} (hp : Prime p) (hf : f ≠ 0) (hg : g ≠ 0)
    (hh : h ≠ 0) (sum : f + g = h) :
    min (ord p f) (ord p g) ≤ ord p h ∧ min (ord p h) (ord p g) ≤ ord p f ∧
      min (ord p h) (ord p f) ≤ ord p g := by
  have neg (v : Poly) : ord p (-v) = ord p v := by simp [ord]
  refine ⟨ord_triangle hp hh sum, ?_, ?_⟩
  · rw [← neg g]
    exact ord_triangle hp hf (by rw [← sum]; ring)
  · rw [← neg f]
    exact ord_triangle hp hg (by rw [← sum]; ring)

private lemma ord_int {p : Poly} (hp : Prime p) (i : ℕ) (hi : i ≠ 0) (f : Poly) (hf : f ≠ 0) :
    ord p (i * f) = ord p f := by
  have h : IsUnit (i : Poly) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hi : (i : ℚ) ≠ 0)).map
      (C : ℚ →+* Poly)
  rw [ord_mul hp h.ne_zero hf]
  have hn : ¬ p ∣ (i : Poly) := fun d => hp.not_isUnit (isUnit_of_dvd_unit d h)
  simp [ord, multiplicity_eq_zero_of_not_dvd hn]

private def Good (G : Tuple) : Prop := ∀ i, G i ≠ 0

private noncomputable def seq (n : ℕ) : Tuple := iterTuple (N := 3) (advance X) n

private lemma seq_succ (n : ℕ) : seq (n + 1) = advance (seq n) := by
  unfold seq iterTuple
  rw [Function.iterate_succ_apply', next_tuple]

private lemma good_seq (n : ℕ) : Good (seq n) := by
  have ai : AlgebraicIndependent ℚ (seq n) := by
    induction n with
    | zero => exact MvPolynomial.algebraicIndependent_X _ _
    | succ n ih =>
      rw [seq_succ, ← next_tuple]
      have h : Function.Injective (bind₁ (seq n)) := by rw [← aeval_eq_bind₁]; exact ih
      exact dominant.2.map' h
  intro i
  exact ai.ne_zero i

private noncomputable def xv (p : Poly) (G : Tuple) :=
  ord p (G 0) + ord p (G 3) - ord p (G 1) - ord p (G 2)
private noncomputable def tv (p : Poly) (G : Tuple) := ord p (G 1) - ord p (G 3)
private noncomputable def mv (p : Poly) (G : Tuple) := ord p (G 2) - ord p (G 3)
private noncomputable def refOrd (p : Poly) (G : Tuple) := 3 * (ord p (G 0) + ord p (G 3))
private noncomputable def lv (p : Poly) (G : Tuple) := ord p (left G) - refOrd p G
private noncomputable def rv (p : Poly) (G : Tuple) := ord p (right G) - refOrd p G
private noncomputable def pv (p : Poly) (G : Tuple) := ord p (bin G) - refOrd p G

private lemma aux_good {G : Tuple} (h : Good (advance G)) :
    bin G ≠ 0 ∧ left G ≠ 0 ∧ right G ≠ 0 := by
  have h0 := h 0
  have h3 := h 3
  refine ⟨?_, ?_, ?_⟩
  · intro he
    simp [advance, he] at h3
  · intro he
    simp [advance, he] at h0
  · intro he
    simp [advance, he] at h0

-- For three nonzero polynomials with one equal to the sum of the other two,
-- the minimum of their orders occurs at least twice.
private def Ties (x m c l r : ℤ) : Prop :=
  let e := -2*x-m
  (min 0 (-3*x) ≤ c ∧ min c 0 ≤ -3*x ∧ min c (-3*x) ≤ 0) ∧
  (min c e ≤ l ∧ min l e ≤ c ∧ min l c ≤ e) ∧
  (min c e ≤ r ∧ min r e ≤ c ∧ min r c ≤ e) ∧ min l r ≤ e

private lemma ties {p : Poly} {G : Tuple} (hp : Prime p) (h : Good G)
    (ha : Good (advance G)) : Ties (xv p G) (mv p G) (pv p G) (lv p G) (rv p G) := by
  obtain ⟨hc, hl, hr⟩ := aux_good ha
  have he : term G ≠ 0 := by simp [term, h _]
  have ht := triangle hp (pow_ne_zero 3 (mul_ne_zero (h 0) (h 3)))
    (pow_ne_zero 3 (mul_ne_zero (h 1) (h 2))) hc rfl
  have ht' := triangle hp hl he hc (sub_add_cancel _ _)
  have ht'' := triangle hp hr (mul_ne_zero (by norm_num : (3 : Poly) ≠ 0) he)
    hc (by unfold right left; ring)
  have hs := triangle hp hr (mul_ne_zero (by norm_num : (2 : Poly) ≠ 0) he)
    hl (by unfold right; ring)
  have h2 := ord_int hp 2 (by decide) (term G) he
  have h3 := ord_int hp 3 (by decide) (term G) he
  norm_num at h2 h3
  rw [h2] at hs
  rw [h3] at ht''
  have heq : ord p (term G) = refOrd p G - 2*xv p G - mv p G := by
    simp only [term, refOrd, xv, mv, ord_mul hp (h _) (pow_ne_zero _ (h _)),
      ord_mul hp (mul_ne_zero (h _) (pow_ne_zero _ (h _))) (h _),
      ord_mul hp (mul_ne_zero (mul_ne_zero (h _) (pow_ne_zero _ (h _))) (h _))
        (pow_ne_zero _ (h _)), ord_pow hp]
    push_cast
    ring
  simp only [ord_pow hp, ord_mul hp (h _) (h _)] at ht
  norm_num at ht
  unfold Ties xv mv pv lv rv refOrd
  unfold refOrd xv mv at heq
  dsimp only
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩, by omega⟩

private lemma transport {p : Poly} {G : Tuple} (hp : Prime p) (h : Good G)
    (ha : Good (advance G)) :
    xv p (advance G) = 37*xv p G + tv p G + 18*mv p G + lv p G + 17*rv p G - pv p G ∧
    tv p (advance G) = tv p G + 3*(lv p G - rv p G) ∧
    mv p (advance G) = 2*mv p G + 48*(lv p G - rv p G) := by
  obtain ⟨hc, hl, hr⟩ := aux_good ha
  have h01 := mul_ne_zero (pow_ne_zero 14 (h 0)) (pow_ne_zero 36 (h 1))
  have h02 := mul_ne_zero (pow_ne_zero 14 (h 0)) (pow_ne_zero 35 (h 1))
  have e00 := mul_ne_zero h01 (pow_ne_zero 17 (h 2))
  have e01 := mul_ne_zero e00 (pow_ne_zero 35 (h 3))
  have e02 := mul_ne_zero e01 (pow_ne_zero 45 hr)
  have e03 := mul_ne_zero e02 hc
  have e10 := mul_ne_zero h02 (pow_ne_zero 19 (h 2))
  have e11 := mul_ne_zero e10 (pow_ne_zero 34 (h 3))
  have e12 := mul_ne_zero e11 (pow_ne_zero 48 hl)
  have e20 := mul_ne_zero h02 (pow_ne_zero 17 (h 2))
  have e21 := mul_ne_zero e20 (pow_ne_zero 36 (h 3))
  have e22 := mul_ne_zero e21 (pow_ne_zero 48 hr)
  simp only [xv, tv, mv, lv, rv, pv, refOrd, advance,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [ord_pow hp,
    ord_mul hp (pow_ne_zero 52 hl) (pow_ne_zero 14 hr),
    ord_mul hp (pow_ne_zero 14 (h 0)) (pow_ne_zero 36 (h 1)),
    ord_mul hp (pow_ne_zero 14 (h 0)) (pow_ne_zero 35 (h 1)),
    ord_mul hp h01 (pow_ne_zero 17 (h 2)),
    ord_mul hp e00 (pow_ne_zero 35 (h 3)),
    ord_mul hp e01 (pow_ne_zero 45 hr),
    ord_mul hp e02 hc,
    ord_mul hp e03 (pow_ne_zero 3 hl),
    ord_mul hp h02 (pow_ne_zero 19 (h 2)),
    ord_mul hp e10 (pow_ne_zero 34 (h 3)),
    ord_mul hp e11 (pow_ne_zero 48 hl),
    ord_mul hp e12 hc,
    ord_mul hp h02 (pow_ne_zero 17 (h 2)),
    ord_mul hp e20 (pow_ne_zero 36 (h 3)),
    ord_mul hp e21 (pow_ne_zero 48 hr),
    ord_mul hp e22 hc]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

open UniqueFactorizationMonoid

private noncomputable def charge (δ : ℝ) (i : ℕ) : ℝ :=
  δ * rem δ i - if i = 0 then 51 else 0

-- The first three cases are the origin, a region with zero future contribution,
-- and a region which enters it in one step. Only the last case follows the orbit.
private def Phase (δ : ℝ) (x t m : ℤ) (v : ℝ) : Prop :=
  (x = 0 ∧ t = 0 ∧ m = 0 ∧ v = 0) ∨
  (x < 0 ∧ x + t ≤ 0 ∧ x + m ≤ 0 ∧ x + t + m ≤ 0 ∧ v = 0) ∨
  (0 < x ∧ t ≤ 0 ∧ m ≤ 0 ∧ v = 3 * x) ∨
  ∃ (a : ℤ) (i : ℕ), 0 < a ∧ x = a * orbit i ∧ t = 3 * a ∧
    m = 48 * (a * scale i) ∧ v = a * charge δ i

private lemma orbit_step {a c l r : ℤ} {i : ℕ} (ha : 0 < a)
    (h : Ties (a * orbit i) (48 * (a * scale i)) c l r) :
    l = r ∧
    l = -(2 * (a * orbit i) + 48 * (a * scale i) + a * max (orbit i - 48 * scale i) 0) ∧
    37 * (a * orbit i) + 3 * a + 18 * (48 * (a * scale i)) + l + 17 * r - c =
      a * orbit (i + 1) := by
  obtain ⟨hr, hl, -, -⟩ := orbit_bounds i
  have hn : orbit i ≠ 0 := by omega
  have hm : orbit i ≠ 48 * scale i := by omega
  have hs := mul_pos ha (scale_pos i)
  have hh := mul_lt_mul_of_pos_left hl ha
  rw [mul_left_comm] at hh
  unfold Ties at h
  dsimp only at h
  rw [orbit, mul_sub a (_ + _) _, mul_add, mul_add, mul_left_comm a 3,
    mul_left_comm a 18, mul_max_of_nonneg _ _ ha.le, mul_max_of_nonneg _ _ ha.le,
    mul_sub, mul_left_comm a 48, mul_zero, mul_comm a 3]
  have h1 := mul_ne_zero ha.ne' hn
  have h2 := mul_ne_zero ha.ne' (sub_ne_zero.mpr hm)
  rw [mul_sub, mul_left_comm] at h2
  omega

private lemma phase_step {δ v : ℝ} {x t m c l r : ℤ} (hv : Phase δ x t m v)
    (h : Ties x m c l r) :
    Phase δ (37*x + t + 18*m + l + 17*r - c) (t + 3*(l-r)) (2*m + 48*(l-r))
      (δ * v + (δ - 51) * l + 51 * r) := by
  rcases hv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hx, ht, hm, htm, rfl⟩ | ⟨hx, ht, hm, rfl⟩ |
    ⟨a, i, ha, rfl, rfl, rfl, rfl⟩
  · unfold Ties at h
    dsimp only at h
    by_cases hl : 0 < l
    · obtain ⟨rfl, rfl⟩ : c = 0 ∧ r = 0 := by omega
      refine Or.inr (Or.inr (Or.inr ⟨l, 0, hl, ?_, by omega, ?_, ?_⟩))
      · simp [orbit]
      · simp [scale]
      · simp [charge, rem]
        ring
    by_cases hr : 0 < r
    · obtain ⟨rfl, rfl⟩ : c = 0 ∧ l = 0 := by omega
      refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩))
      push_cast
      ring
    obtain ⟨rfl, rfl⟩ : l = 0 ∧ r = 0 := by omega
    by_cases hc : c = 0
    · exact Or.inl ⟨by omega, by omega, by omega, by simp⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by simp⟩)
  · unfold Ties at h
    dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ : c = 0 ∧ l = 0 ∧ r = 0 := by omega
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by simp⟩)
  · unfold Ties at h
    dsimp only at h
    obtain ⟨rfl, rfl, rfl⟩ : c = -3*x ∧ l = -3*x ∧ r = -3*x := by omega
    refine Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, ?_⟩)
    push_cast
    ring
  · obtain ⟨hl, he, hx⟩ := orbit_step ha h
    refine Or.inr (Or.inr (Or.inr ⟨a, i + 1, ha, hx, by omega, ?_, ?_⟩))
    · rw [hl, scale_succ]
      ring
    · rw [← hl, he]
      unfold charge
      rw [rem]
      simp only [weight, Nat.succ_ne_zero, ↓reduceIte]
      by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> push_cast <;> ring

private noncomputable instance instNormPoly : StrongNormalizationMonoid Poly :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

private abbrev Factor := {p : Poly // Prime p ∧ normalize p = p}

private lemma degree_unit {f : Poly} (hf : IsUnit f) : f.totalDegree = 0 := by
  obtain ⟨g, hg⟩ := hf.dvd (a := (1 : Poly))
  have h := totalDegree_mul_of_isDomain hf.ne_zero (show g ≠ 0 by
    intro e
    simp [e] at hg)
  rw [← hg, totalDegree_one] at h
  omega

private lemma ord_prime (p : Factor) {q : Poly} (hq : Prime q) :
    ord p.val q = if p.val = normalize q then 1 else 0 := by
  simp [ord, multiplicity_eq_count_normalizedFactors p.property.1.irreducible,
    normalizedFactors_irreducible hq.irreducible, p.property.2, Multiset.count_singleton]

private noncomputable def mass (s : Finset Factor) (v : Factor → ℝ) : ℝ :=
  ∑ p ∈ s, (p.val.totalDegree : ℝ) * v p

-- The finite sets are ordered by inclusion. Once they contain the prime factors
-- of f, the sum of multiplicities weighted by total degree is constant.
private lemma mass_ord {f : Poly} (hf : f ≠ 0) :
    ∀ᶠ s : Finset Factor in atTop, mass s (fun p => ord p.val f) = f.totalDegree := by
  classical
  induction f using induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ f hu =>
    have hz (p : Factor) : ord p.val f = 0 := by
      have nd : ¬p.val ∣ f := fun h => p.property.1.not_isUnit (isUnit_of_dvd_unit h hu)
      simp [ord, multiplicity_eq_zero_of_not_dvd nd]
    exact Eventually.of_forall fun s => by simp [mass, hz, degree_unit hu]
  | h₃ f q hne hq ih =>
    let r : Factor := ⟨normalize q, prime_normalize_iff.mpr hq, normalize_idem q⟩
    have hd : r.val.totalDegree = q.totalDegree := by
      obtain ⟨u, hu⟩ := associated_normalize q
      change (normalize q).totalDegree = _
      rw [← hu, totalDegree_mul_of_isDomain hq.ne_zero u.isUnit.ne_zero, degree_unit u.isUnit,
        add_zero]
    filter_upwards [ih hne, eventually_ge_atTop ({r} : Finset Factor)] with s hs hr
    have hm : r ∈ s := hr (Finset.mem_singleton_self _)
    have ho (p : Factor) : ord p.val (q * f) = (if p = r then 1 else 0) + ord p.val f := by
      rw [ord_mul p.property.1 hq.ne_zero hne, ord_prime p hq]
      simp only [Subtype.ext_iff, r]
    unfold mass at hs ⊢
    simp only [ho, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_add,
      Finset.sum_add_distrib, hs, totalDegree_mul_of_isDomain hq.ne_zero hne, Nat.cast_add]
    simp [hm, hd]

private lemma project_mul {g : Poly} {d : ℕ} (hg : g.IsHomogeneous d)
    (f : Poly) (k : ℕ) (hk : k ≤ f.totalDegree) :
    homogeneousComponent (k + d) (f * g) = homogeneousComponent k f * g := by
  conv_lhs => rw [← sum_homogeneousComponent f, Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous k f).mul hg),
      ite_eq_left rfl]
  · intro j _ h
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j f).mul hg),
      ite_eq_right (by omega)]

-- A common prime would give a smaller representative. After division we project
-- every quotient onto the same homogeneous degree to preserve proportionality.
private lemma reduced {G : Tuple} (hg : Good G) {d : ℕ} (hd : ∀ i, (G i).IsHomogeneous d) :
    ∃ H : Tuple, Good H ∧ (∀ i, (H i).IsHomogeneous (ratDeg (N := 3) G)) ∧
      (∀ i j, H i * G j = H j * G i) ∧ ∀ p : Factor, ∃ i, ord p.val (H i) = 0 := by
  let D : Set ℕ := {e | ∃ H : Tuple, H ≠ 0 ∧
    (∀ i, (H i).IsHomogeneous e) ∧ ∀ i j, H i * G j = H j * G i}
  have ne : D.Nonempty := ⟨d, G, fun h => hg 0 (congrFun h 0), hd, fun _ _ => mul_comm _ _⟩
  obtain ⟨H, hn, hh, he⟩ := Nat.sInf_mem ne
  have good : Good H := by
    intro i hi
    apply hn
    funext j
    apply mul_right_cancel₀ (hg i)
    rw [he, hi, Pi.zero_apply, zero_mul, zero_mul]
  refine ⟨H, good, hh, he, fun p => ?_⟩
  by_contra! h
  have dvd (i : Fin 4) : p.val ∣ H i := by
    by_contra hnd
    exact h i (by simp [ord, multiplicity_eq_zero_of_not_dvd hnd])
  choose K hK using dvd
  have kn (i) : K i ≠ 0 := by
    intro e
    apply good i
    rw [hK, e, mul_zero]
  have dk (i) : p.val.totalDegree + (K i).totalDegree = sInf D := by
    rw [← totalDegree_mul_of_isDomain p.property.1.ne_zero (kn i), ← hK]
    exact (hh i).totalDegree (good i)
  have dp : 0 < p.val.totalDegree := by
    by_contra! h0
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    have hc : p.val.coeff 0 ≠ 0 := by
      intro hz
      exact p.property.1.ne_zero (e.trans (by rw [hz, map_zero]))
    apply p.property.1.not_isUnit
    rw [e]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have lt : (K 0).totalDegree < sInf D := by have := dk 0; omega
  obtain ⟨k, hk, hnz⟩ : ∃ k ≤ (K 0).totalDegree, homogeneousComponent k (K 0) ≠ 0 := by
    by_contra! hz
    apply kn 0
    rw [← sum_homogeneousComponent (K 0)]
    exact Finset.sum_eq_zero fun j hj => hz _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hk' (i) : k ≤ (K i).totalDegree := by have := dk i; have := dk 0; omega
  apply (lt_of_le_of_lt hk lt).not_ge
  apply Nat.sInf_le (s := D)
  refine ⟨fun i => homogeneousComponent k (K i), fun e => hnz (congrFun e 0),
    fun _ => homogeneousComponent_isHomogeneous _ _, fun i j => ?_⟩
  have e := he i j
  rw [hK, hK, mul_assoc, mul_assoc] at e
  rw [← project_mul (hd j) _ _ (hk' i), ← project_mul (hd i) _ _ (hk' j),
    mul_left_cancel₀ p.property.1.ne_zero e]

-- The terms involving lv and rv sum to zero when weighted by prime degrees.
-- Their coefficients make the local recurrence agree with the four cases of Phase.
private noncomputable def potential (δ : ℝ) (p : Factor) : ℕ → ℝ
  | 0 => 3 * ((ord p.val (X 0) : ℝ) + ord p.val (X 3))
  | n + 1 => δ * potential δ p n + (δ - 51) * lv p.val (seq n) + 51 * rv p.val (seq n)

private lemma ord_nonneg (p f : Poly) : 0 ≤ ord p f := Int.natCast_nonneg _

private lemma phase_zero (δ : ℝ) (p : Factor) :
    Phase δ (xv p.val X) (tv p.val X) (mv p.val X) (potential δ p 0) := by
  have unique (i j : Fin 4) (hi : ord p.val (X i) ≠ 0) (hne : i ≠ j) :
      ord p.val (X j) = 0 := by
    have dvd : p.val ∣ X i := by
      by_contra h
      exact hi (by simp [ord, multiplicity_eq_zero_of_not_dvd h])
    have nd : ¬p.val ∣ X j := fun h => hne (X_dvd_X.mp
      ((p.property.1.irreducible.associated_of_dvd prime_X.irreducible dvd).dvd'.trans h))
    simp [ord, multiplicity_eq_zero_of_not_dvd nd]
  unfold xv tv mv
  rw [potential]
  have nn (i : Fin 4) := ord_nonneg p.val (X i)
  by_cases h0 : ord p.val (X 0) ≠ 0
  · rw [unique 0 1 h0 (by decide), unique 0 2 h0 (by decide), unique 0 3 h0 (by decide)]
    have := nn 0
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by simp⟩))
  by_cases h3 : ord p.val (X 3) ≠ 0
  · rw [unique 3 0 h3 (by decide), unique 3 1 h3 (by decide), unique 3 2 h3 (by decide)]
    have := nn 3
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by simp⟩))
  rw [not_ne_iff.mp h0, not_ne_iff.mp h3]
  have := nn 1
  have := nn 2
  by_cases hz : ord p.val (X 1) + ord p.val (X 2) = 0
  · exact Or.inl ⟨by omega, by omega, by omega, by simp⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by simp⟩)

private lemma phase_seq (δ : ℝ) (p : Factor) (n : ℕ) :
    Phase δ (xv p.val (seq n)) (tv p.val (seq n)) (mv p.val (seq n)) (potential δ p n) := by
  induction n with
  | zero => exact phase_zero δ p
  | succ n ih =>
    have ha := good_seq (n + 1)
    rw [seq_succ] at ha
    obtain ⟨hx, ht, hm⟩ := transport p.property.1 (good_seq n) ha
    rw [seq_succ, hx, ht, hm, potential]
    exact phase_step ih (ties p.property.1 (good_seq n) ha)

private lemma charge_bounds {δ : ℝ} (hd : δ ∈ Set.Icc (101 : ℝ) 202)
    (hr : ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n)) (i : ℕ) :
    16 * (scale i : ℝ) ≤ charge δ i ∧ charge δ i ≤ 404 * (scale i : ℝ) := by
  have hh := (hr (i + 1)).1
  change 0 ≤ rem δ (i + 1) at hh
  rw [rem] at hh
  have hw : 16 * (scale i : ℝ) + (if i = 0 then 51 else 0) ≤ weight i := by
    have hi := (orbit_bounds i).2.1
    unfold weight
    split <;> norm_cast <;> omega
  have hu : rem δ i ≤ 2 * (scale i : ℝ) := by
    simpa only [scale, Int.cast_pow, Int.cast_ofNat] using (hr i).2
  have h := mul_le_mul hd.2 hu (hr i).1 (by norm_num)
  unfold charge
  constructor
  · linarith
  · split <;> linarith

private lemma phase_bounds {δ v : ℝ} (hd : δ ∈ Set.Icc (101 : ℝ) 202)
    (hr : ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n))
    {x t m : ℤ} (h : Phase δ x t m v) :
    0 ≤ v ∧ (x + t : ℤ) ≤ (8 : ℝ) * v ∧ (x + m : ℤ) ≤ (8 : ℝ) * v ∧
    (x + t + m : ℤ) ≤ (8 : ℝ) * v ∧
    v ≤ 10 * ((max x 0 : ℤ) + (max m 0 : ℤ) : ℝ) := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hx, ht, hm, htm, rfl⟩ | ⟨hx, ht, hm, rfl⟩ |
    ⟨a, i, ha, rfl, rfl, rfl, rfl⟩
  · norm_num
  · rw [mul_zero]
    refine ⟨le_rfl, by exact_mod_cast ht, by exact_mod_cast hm, by exact_mod_cast htm, ?_⟩
    exact mul_nonneg (by norm_num)
      (add_nonneg (Int.cast_nonneg (le_max_right _ _)) (Int.cast_nonneg (le_max_right _ _)))
  · rw [max_eq_left hx.le, max_eq_right hm]
    push_cast
    have h1 : (0 : ℝ) < x := by exact_mod_cast hx
    have h2 : (t : ℝ) ≤ 0 := by exact_mod_cast ht
    have h3 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    constructor <;> [linarith; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith]
  · have hs : 1 ≤ scale i := scale_pos i
    have hp := mul_pos ha (scale_pos i)
    have ha' := mul_le_mul_of_nonneg_left hs ha.le
    have hu := mul_le_mul_of_nonneg_left (orbit_bounds i).2.2.1 ha.le
    rw [mul_add, mul_left_comm a 64] at hu
    have haR : (0 : ℝ) ≤ a := Int.cast_nonneg ha.le
    have h1 := mul_le_mul_of_nonneg_left (charge_bounds hd hr i).1 haR
    have h2 := mul_le_mul_of_nonneg_left (charge_bounds hd hr i).2 haR
    have up (z : ℤ) (hz : z ≤ 128 * (a * scale i)) : (z : ℝ) ≤ 8 * (a * charge δ i) := by
      have h3 : (z : ℝ) ≤ 128 * (a * (scale i : ℝ)) := by exact_mod_cast hz
      linarith
    refine ⟨?_, up _ (by omega), up _ (by omega), up _ (by omega), ?_⟩
    · have h3 : (0 : ℝ) ≤ a * (scale i : ℝ) := by exact_mod_cast hp.le
      linarith
    · have h3 : 404 * (a * scale i) ≤ 10 * (max (a * orbit i) 0 + max (48 * (a * scale i)) 0) :=
        by omega
      calc
        _ ≤ 404 * (a * (scale i : ℝ)) := by linarith
        _ ≤ _ := by exact_mod_cast h3

private lemma seq_forms (n : ℕ) : ∀ i, (seq n i).IsHomogeneous (396 ^ n) := by
  induction n with
  | zero => exact isHomogeneous_X ℚ
  | succ n ih =>
    rw [seq_succ, pow_succ']
    exact homogeneous_advance ih

private lemma mass_forms {f : Poly} {d : ℕ} (hf : f ≠ 0) (hd : f.IsHomogeneous d) :
    ∀ᶠ s : Finset Factor in atTop, mass s (fun p => ord p.val f) = d := by
  rw [← hd.totalDegree hf]
  exact mass_ord hf

private lemma mass_add (s : Finset Factor) (f g : Factor → ℝ) :
    mass s (fun p => f p + g p) = mass s f + mass s g := by
  simp only [mass, mul_add, Finset.sum_add_distrib]

private lemma mass_sub (s : Finset Factor) (f g : Factor → ℝ) :
    mass s (fun p => f p - g p) = mass s f - mass s g := by
  simp only [mass, mul_sub, Finset.sum_sub_distrib]

private lemma mass_mul (s : Finset Factor) (c : ℝ) (f : Factor → ℝ) :
    mass s (fun p => c * f p) = c * mass s f := by
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma mass_seq (δ : ℝ) (n : ℕ) :
    ∀ᶠ s : Finset Factor in atTop, mass s (fun p => potential δ p n) = 6 * δ ^ n := by
  induction n with
  | zero =>
    filter_upwards [mass_ord (X_ne_zero 0 : (X 0 : Poly) ≠ 0),
      mass_ord (X_ne_zero 3 : (X 3 : Poly) ≠ 0)] with s h0 h3
    simp only [potential, mass_mul, mass_add, h0, h3, totalDegree_X]
    norm_num
  | succ n ih =>
    have h := seq_forms n
    have hP := (((h 0).mul (h 3)).pow 3).add (((h 1).mul (h 2)).pow 3)
    have hE := (((h 0).mul ((h 1).pow 2)).mul (h 2)).mul ((h 3).pow 2)
    have he : (term (seq n)).IsHomogeneous ((396 ^ n + 396 ^ n) * 3) := by
      convert hE using 1 <;> first | rfl | ring
    have hl : (left (seq n)).IsHomogeneous ((396 ^ n + 396 ^ n) * 3) := by
      exact hP.sub he
    have hr := hl.sub (he.add he)
    have ha := good_seq (n + 1)
    rw [seq_succ] at ha
    obtain ⟨-, bl, br⟩ := aux_good ha
    filter_upwards [ih, mass_forms bl hl, mass_forms br hr, mass_forms (good_seq n 0) (h 0),
      mass_forms (good_seq n 3) (h 3)] with s hs sl sr s0 s3
    simp only [potential, lv, rv, refOrd, Int.cast_sub, Int.cast_mul, Int.cast_add,
      Int.cast_ofNat, mass_add, mass_mul, mass_sub, hs, sl, sr, s0, s3]
    push_cast
    ring

private lemma local_bounds {δ : ℝ} (hd : δ ∈ Set.Icc (101 : ℝ) 202)
    (hr : ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n)) (n : ℕ)
    {H : Tuple} (hh : Good H) (he : ∀ i j, H i * seq n j = H j * seq n i)
    (p : Factor) (hz : ∃ i, ord p.val (H i) = 0) :
    (ord p.val (H 0) : ℝ) ≤ 8 * potential δ p n ∧
    potential δ p n ≤ 10 * ((ord p.val (H 0) : ℝ) + ord p.val (H 2) + ord p.val (H 3)) := by
  have eq (i : Fin 4) : ord p.val (H i) + ord p.val (seq n 3) =
      ord p.val (H 3) + ord p.val (seq n i) := by
    rw [← ord_mul p.property.1 (hh i) (good_seq n 3), he,
      ord_mul p.property.1 (hh 3) (good_seq n i)]
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  obtain ⟨hv, ht, hm, htm, hu⟩ := phase_bounds hd hr (phase_seq δ p n)
  unfold xv tv mv at htm
  unfold xv tv at ht
  unfold xv mv at hm
  constructor
  · obtain ⟨i, hi⟩ := hz
    fin_cases i
    · change ord p.val (H 0) = 0 at hi
      rw [hi, Int.cast_zero]
      exact mul_nonneg (by norm_num) hv
    · change ord p.val (H 1) = 0 at hi
      exact le_trans (Int.cast_le.mpr (by omega)) hm
    · change ord p.val (H 2) = 0 at hi
      exact le_trans (Int.cast_le.mpr (by omega)) ht
    · change ord p.val (H 3) = 0 at hi
      exact le_trans (Int.cast_le.mpr (by omega)) htm
  · apply hu.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h0 := ord_nonneg p.val (H 0)
    have h1 := ord_nonneg p.val (H 1)
    have h2 := ord_nonneg p.val (H 2)
    have h3 := ord_nonneg p.val (H 3)
    unfold xv mv
    norm_cast
    omega

private lemma mass_mono (s : Finset Factor) {f g : Factor → ℝ} (h : ∀ p, f p ≤ g p) :
    mass s f ≤ mass s g :=
  Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p) (Nat.cast_nonneg _)

private lemma degree_bounds {δ : ℝ} (hd : δ ∈ Set.Icc (101 : ℝ) 202)
    (hr : ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n)) (n : ℕ) :
    (1 / 5 : ℝ) * δ ^ n ≤ ratDeg (N := 3) (seq n) ∧
    (ratDeg (N := 3) (seq n) : ℝ) ≤ 48 * δ ^ n := by
  obtain ⟨H, hh, hf, he, hz⟩ := reduced (good_seq n) (seq_forms n)
  obtain ⟨s, hs, h0, h2, h3⟩ := ((mass_seq δ n).and ((mass_forms (hh 0) (hf 0)).and
    ((mass_forms (hh 2) (hf 2)).and (mass_forms (hh 3) (hf 3))))).exists
  have h (p : Factor) := local_bounds hd hr n hh he p (hz p)
  have hl := mass_mono s (fun p => (h p).1)
  have hu := mass_mono s (fun p => (h p).2)
  rw [mass_mul, h0, hs] at hl
  rw [mass_mul, mass_add, mass_add, hs, h0, h2, h3] at hu
  constructor <;> linarith

private lemma growth {δ : ℝ} (hd : δ ∈ Set.Icc (101 : ℝ) 202)
    (hr : ∀ n, rem δ n ∈ Set.Icc (0 : ℝ) (2 * 2 ^ n)) :
    Tendsto (fun n : ℕ => (ratDeg (N := 3) (seq n) : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 δ) := by
  have hδ : 0 ≤ δ := le_trans (by norm_num) hd.1
  have aux (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => (c * δ ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 δ) := by
    have h := (tendsto_const_nhds (x := c)).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl hc.ne')
    rw [Real.rpow_zero] at h
    have hm := h.mul_const δ
    rw [one_mul] at hm
    apply hm.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.mul_rpow hc.le (pow_nonneg hδ n), one_div,
      Real.pow_rpow_inv_natCast hδ hn.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (aux (1 / 5) (by norm_num))
    (aux 48 (by norm_num)) ?_ ?_
  · intro n
    exact Real.rpow_le_rpow (by positivity) (degree_bounds hd hr n).1 (by positivity)
  · intro n
    exact Real.rpow_le_rpow (by positivity) (degree_bounds hd hr n).2 (by positivity)

/--
Resolved false: Bell, Diller and Jonsson give a dominant rational self-map of ℙ² (over any field of
characteristic not two, in particular over ℚ) whose dynamical degree is transcendental, hence not an
algebraic integer. Source: R. Benedetto, P. Ingram, R. Jones, M. Manes, J. H. Silverman, T. J.
Tucker, Current trends and open problems in arithmetic dynamics, Bull. Amer. Math. Soc. 56 (2019),
611-685, arXiv:1806.04980, section 'Dynamical Degrees of Rational Maps', Conjecture (Integrality
Conjecture), Conjecture 13.17 of the published version; resolution: J. P. Bell, J. Diller, M.
Jonsson, A transcendental dynamical degree, Acta Math. 225 (2020), 193-225, arXiv:1907.00675, Main
Theorem: for every field k of characteristic ≠ 2 there is a dominant rational map f : ℙ²_k ⇢ ℙ²_k
whose dynamical degree is transcendental; the introduction identifies the question as [BIJMST19,
Conjecture 13.17], https://arxiv.org/abs/1907.00675.
-/
public theorem integralityConjecture_refuted : ¬ integralityConjecture
    := by
  intro h
  obtain ⟨δ, hd, hr⟩ := exists_base
  exact base_not_integral hd.1 hr (h 3 (advance X) dominant δ (growth hd hr))

end MathlibExt.Dynamics.DynamicalDegreeIntegralityAMR126Problem0026Wanted
