/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.CubicMainTerms
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.GramPoisson
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ThreeTailExpansionAux
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ThreeTailExpansionAuxCancel
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ThreeTailExpansionAuxSmooth
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import Mathlib.Analysis.PSeries

/-!
# The expansion of $S_3$

This file proves the expansion of $S_3$ of [Guth and Maynard, *New large value estimates for
Dirichlet polynomials* (Proposition 7.2)][guth2024largevalues]: for a
$T^{\varepsilon}$-separated set $W$ in an interval of length $T$ with $T^{3/4} \le N \le T$,
there are dyadic scales $1 \le M_1 \le M$ with $MN \le T$ such that
$$|S_3| \lessapprox \frac{N^2}{M} \sum_{M_1 \le |m_1| \le 2M_1}\
\sum_{M/8 \le |m_2|, |m_3| \le 8M} \tilde I_m + O(T^{-100}).$$

The proof starts from the Fourier expansion $S_3 = \sum_{m \in (\mathbb Z \setminus 0)^3} I_m$.

* Terms with some $|m_i| N > T$ are negligible: the phase of $\hat h_t(m_i N)$, $|t| \le T$, has
  derivative of size $\asymp |m_i| N$, so $\hat h_t(m_i N) = O_j((|m_i| N)^{-j})$.
* $I_m$ is invariant under cyclic permutations of $m$, so up to a factor $3$ we may assume that
  $|m_1| \le |m_2|, |m_3|$.
* For such $m$ the cancellation within the integrals $I_m$ bounds $|I_m|$ by a double integral
  over $|m_1 v_1 + m_2 v_2 + m_3| \le T^{\eta'}/N$. This region is empty unless $|m_2|$ and
  $|m_3|$ are comparable to the dyadic scale $M$ of $\max(|m_2|, |m_3|)$, and then it is a thin
  neighbourhood of a curve, bounded by $\frac{\sqrt 2}{MN} \tilde I_{(m_1, -m_2, m_3)}$.
* Grouping the terms by the dyadic scales of $|m_1|$ and of $\max(|m_2|, |m_3|)$ and keeping
  the largest of the $O((\log T)^2)$ groups gives the result.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex MeasureTheory
open scoped FourierTransform

/-! ### Elementary facts -/

private theorem mem_intAnnulus {m : ℤ} {a b : ℝ} (h1 : a ≤ |(m : ℝ)|) (h2 : |(m : ℝ)| ≤ b) :
    m ∈ intAnnulus a b := by
  simp only [intAnnulus, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, h1, h2⟩
  · have h3 : -(m : ℝ) ≤ ⌈b⌉ := ((neg_le_abs _).trans h2).trans (Int.le_ceil b)
    have : -m ≤ ⌈b⌉ := by exact_mod_cast h3
    linarith
  · have h3 : (m : ℝ) ≤ ⌈b⌉ := ((le_abs_self _).trans h2).trans (Int.le_ceil b)
    exact_mod_cast h3

private theorem smoothedTripleIntegral_nonneg (W : Finset ℝ) (H B : ℝ) (m₁ m₂ m₃ : ℤ) :
    0 ≤ smoothedTripleIntegral W H B m₁ m₂ m₃ :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

-- The terms `I_m` are invariant under cyclic permutations of `m`.
private theorem cubicFourierTerm_rotate (N : ℕ) (W : Finset ℝ) (m₁ m₂ m₃ : ℤ) :
    cubicFourierTerm N W m₂ m₃ m₁ = cubicFourierTerm N W m₁ m₂ m₃ := by
  unfold cubicFourierTerm
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  ring

private theorem card_le_two_mul'' {W : Finset ℝ} {T T₀ ε : ℝ} (hT : 1 ≤ T) (hε : 0 < ε)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W (T ^ ε)) :
    (W.card : ℝ) ≤ 2 * T := by
  have h1 : Separated W 1 := fun s hs t ht hst =>
    (Real.one_le_rpow hT hε.le).trans (hsep s hs t ht hst)
  have := card_le_add_one_of_separated (by linarith) hW h1
  linarith

/-! ### Cyclic reduction -/

-- The nonzero integers of absolute value at most `K`.
private def nzBox (K : ℕ) : Finset ℤ := (Finset.Icc (-(K : ℤ)) K).filter (· ≠ 0)

private theorem mem_nzBox {K : ℕ} {m : ℤ} : m ∈ nzBox K ↔ m ≠ 0 ∧ m.natAbs ≤ K := by
  simp only [nzBox, Finset.mem_filter, Finset.mem_Icc]
  omega

-- The coordinate with the smallest absolute value comes first.
private def MinFirst (m : ℤ × ℤ × ℤ) : Prop :=
  m.1.natAbs ≤ m.2.1.natAbs ∧ m.1.natAbs ≤ m.2.2.natAbs

private instance : DecidablePred MinFirst := fun _ => instDecidableAnd

private theorem sum_rotate (K : ℕ) (f : ℤ × ℤ × ℤ → ℝ) :
    ∑ m ∈ nzBox K ×ˢ nzBox K ×ˢ nzBox K, f (m.2.1, m.2.2, m.1) =
      ∑ m ∈ nzBox K ×ˢ nzBox K ×ˢ nzBox K, f m := by
  refine Finset.sum_nbij' (fun m => (m.2.1, m.2.2, m.1)) (fun m => (m.2.2, m.1, m.2.1))
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro m hm
    simp only [Finset.mem_product] at hm ⊢
    tauto
  · intro m hm
    simp only [Finset.mem_product] at hm ⊢
    tauto
  · intro m _
    rfl
  · intro m _
    rfl

-- Up to a factor `3`, the sum of `|I_m|` is over `m` whose first coordinate is the smallest.
private theorem sum_norm_le_three_mul (N : ℕ) (W : Finset ℝ) (K : ℕ) :
    ∑ m ∈ nzBox K ×ˢ nzBox K ×ˢ nzBox K, ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖ ≤
      3 * ∑ m ∈ (nzBox K ×ˢ nzBox K ×ˢ nzBox K).filter MinFirst,
        ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖ := by
  set F := nzBox K ×ˢ nzBox K ×ˢ nzBox K
  set φ : ℤ × ℤ × ℤ → ℝ := fun m => ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖ with hφ
  set h : ℤ × ℤ × ℤ → ℝ := fun m => if MinFirst m then φ m else 0 with hh
  have hrot1 : ∀ m : ℤ × ℤ × ℤ, φ (m.2.1, m.2.2, m.1) = φ m := fun m => by
    simp only [hφ, cubicFourierTerm_rotate]
  have hpt : ∀ m : ℤ × ℤ × ℤ,
      φ m ≤ h m + h (m.2.1, m.2.2, m.1) + h (m.2.2, m.1, m.2.1) := by
    intro m
    have h0 : ∀ x, 0 ≤ h x := fun x => by
      simp only [hh]
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    have hr2 : φ (m.2.2, m.1, m.2.1) = φ m := by
      rw [show (m.2.2, m.1, m.2.1) = ((m.2.1, m.2.2, m.1).2.1, (m.2.1, m.2.2, m.1).2.2,
        (m.2.1, m.2.2, m.1).1) from rfl, hrot1, hrot1]
    by_cases h1 : MinFirst m
    · have : h m = φ m := by simp [hh, h1]
      linarith [h0 (m.2.1, m.2.2, m.1), h0 (m.2.2, m.1, m.2.1)]
    by_cases h2 : MinFirst (m.2.1, m.2.2, m.1)
    · have : h (m.2.1, m.2.2, m.1) = φ m := by
        simp only [hh, h2, ite_true]
        exact hrot1 m
      linarith [h0 m, h0 (m.2.2, m.1, m.2.1)]
    have h3 : MinFirst (m.2.2, m.1, m.2.1) := by
      simp only [MinFirst] at h1 h2 ⊢
      omega
    have : h (m.2.2, m.1, m.2.1) = φ m := by
      simp only [hh, h3, ite_true]
      exact hr2
    linarith [h0 m, h0 (m.2.1, m.2.2, m.1)]
  calc ∑ m ∈ F, φ m
      ≤ ∑ m ∈ F, (h m + h (m.2.1, m.2.2, m.1) + h (m.2.2, m.1, m.2.1)) :=
        Finset.sum_le_sum fun m _ => hpt m
    _ = 3 * ∑ m ∈ F, h m := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_rotate K h,
          show (∑ m ∈ F, h (m.2.2, m.1, m.2.1)) =
            ∑ m ∈ F, (fun x : ℤ × ℤ × ℤ => h (x.2.1, x.2.2, x.1)) (m.2.1, m.2.2, m.1) from rfl,
          sum_rotate K (fun x : ℤ × ℤ × ℤ => h (x.2.1, x.2.2, x.1)), sum_rotate K h]
        ring
    _ = 3 * ∑ m ∈ F.filter MinFirst, φ m := by
        rw [Finset.sum_filter]

/-! ### The terms with a large frequency -/

-- Trivial bound for a triple sum from a bound on each term.
private theorem norm_sum_sum_sum_le' {W : Finset ℝ} {F : ℝ → ℝ → ℝ → ℂ} {B : ℝ}
    (hB : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∀ t₃ ∈ W, ‖F t₁ t₂ t₃‖ ≤ B) :
    ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, F t₁ t₂ t₃‖ ≤ (W.card : ℝ) ^ 3 * B := by
  calc ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, F t₁ t₂ t₃‖
      ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, ‖F t₁ t₂ t₃‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun t₂ _ => norm_sum_le _ _)
    _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, B :=
        Finset.sum_le_sum fun t₁ h₁ => Finset.sum_le_sum fun t₂ h₂ =>
          Finset.sum_le_sum fun t₃ h₃ => hB t₁ h₁ t₂ h₂ t₃ h₃
    _ = (W.card : ℝ) ^ 3 * B := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

private theorem mul_mul_le {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : x ≤ X) (h2 : y ≤ Y) (h3 : z ≤ Z) : x * y * z ≤ X * Y * Z :=
  mul_le_mul (mul_le_mul h1 h2 hy (hx.trans h1)) h3 hz
    (mul_nonneg (hx.trans h1) (hy.trans h2))

-- Decay of `ĥ_s(mN)` for `|s| ≤ T`: always `≪ T² m⁻²`, and `≪ T^{-110} m⁻²` when `|m| N > T`.
private theorem exists_factor_bounds : ∃ P₀ Q₀ : ℝ, 0 ≤ P₀ ∧ 0 ≤ Q₀ ∧
    ∀ (N : ℕ) (T s : ℝ) (m : ℤ), 1 ≤ N → 1 ≤ T → |s| ≤ T → m ≠ 0 →
      ‖𝓕 (hFun s) (m * N)‖ ≤ P₀ * T ^ 2 / (m : ℝ) ^ 2 ∧
      (T < |(m : ℝ)| * N → ‖𝓕 (hFun s) (m * N)‖ ≤ Q₀ / T ^ 110 / (m : ℝ) ^ 2) := by
  obtain ⟨K₂, hK₂⟩ := fourier_hFun_decay_freq 2
  obtain ⟨K', hK'⟩ := exists_bound_fourier_hFun_of_abs_le 112
  refine ⟨4 * max K₂ 0, max K' 0, by positivity, le_max_right _ _,
    fun N T s m hN hT hs hm => ⟨?_, fun hlarge => ?_⟩⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hm2]
    have h1 := hK₂ s (m * N)
    have h2 : (m : ℝ) ^ 2 ≤ |(m : ℝ) * N| ^ 2 := by
      rw [abs_mul, Nat.abs_cast, mul_pow, sq_abs]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hN1)
    have h3 : (1 + |s|) ^ 2 ≤ 4 * T ^ 2 := by nlinarith [abs_nonneg s]
    calc ‖𝓕 (hFun s) (m * N)‖ * (m : ℝ) ^ 2
        ≤ ‖𝓕 (hFun s) (m * N)‖ * |(m : ℝ) * N| ^ 2 := by gcongr
      _ ≤ K₂ * (1 + |s|) ^ 2 := h1
      _ ≤ max K₂ 0 * (4 * T ^ 2) := by gcongr; exact le_max_left _ _
      _ = 4 * max K₂ 0 * T ^ 2 := by ring
  · have hT0 : 0 < T := by linarith
    have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
    rw [div_div, le_div_iff₀ (by positivity)]
    have hξ : |s| ≤ |(m : ℝ) * N| := by
      rw [abs_mul, Nat.abs_cast]
      linarith
    have h1 := hK' s (m * N) hξ
    have h2 : T ^ 110 * (m : ℝ) ^ 2 ≤ |(m : ℝ) * N| ^ 112 := by
      rw [show 112 = 110 + 2 from rfl, pow_add]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hx : T ≤ |(m : ℝ) * N| := by rw [abs_mul, Nat.abs_cast]; linarith
      have hy : (m : ℝ) ^ 2 ≤ |(m : ℝ) * N| ^ 2 := by
        rw [abs_mul, Nat.abs_cast, mul_pow, sq_abs]
        exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hN1)
      exact mul_le_mul (pow_le_pow_left₀ hT0.le hx 110) hy hm2.le (by positivity)
    calc ‖𝓕 (hFun s) (m * N)‖ * (T ^ 110 * (m : ℝ) ^ 2)
        ≤ ‖𝓕 (hFun s) (m * N)‖ * |(m : ℝ) * N| ^ 112 := by gcongr
      _ ≤ K' := h1
      _ ≤ max K' 0 := le_max_left _ _

-- Triples of nonzero integers.
private abbrev NZ3 : Type := {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0} × {m : ℤ // m ≠ 0}

-- The summable weight `m₁⁻² m₂⁻² m₃⁻²` on triples of nonzero integers.
private def tripleWeight (m : NZ3) : ℝ :=
  1 / ((m.1 : ℤ) : ℝ) ^ 2 * (1 / ((m.2.1 : ℤ) : ℝ) ^ 2 * (1 / ((m.2.2 : ℤ) : ℝ) ^ 2))

private theorem summable_tripleWeight : Summable tripleWeight := by
  have h : Summable fun m : {m : ℤ // m ≠ 0} => 1 / ((m : ℤ) : ℝ) ^ 2 :=
    (Real.summable_one_div_int_pow.mpr one_lt_two).subtype _
  have h0 : 0 ≤ fun m : {m : ℤ // m ≠ 0} => 1 / ((m : ℤ) : ℝ) ^ 2 := fun m => by positivity
  exact h.mul_of_nonneg (h.mul_of_nonneg h h0 h0) h0 fun x => mul_nonneg (h0 x.1) (h0 x.2)

private theorem tripleWeight_nonneg (m : NZ3) : 0 ≤ tripleWeight m := by
  unfold tripleWeight
  positivity

-- The expansion of `S_3`, up to the terms with a large frequency.
private theorem exists_tail_bound : ∃ A : ℝ, ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ),
    1 ≤ N → (N : ℝ) ≤ T → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → (W.card : ℝ) ≤ 2 * T →
    ‖cubicPiece3 N W‖ ≤ ∑ m ∈ nzBox ⌊T / N⌋₊ ×ˢ nzBox ⌊T / N⌋₊ ×ˢ nzBox ⌊T / N⌋₊,
      ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖ + A * T ^ (-100 : ℝ) := by
  obtain ⟨P₀, Q₀, hP₀, hQ₀, hb⟩ := exists_factor_bounds
  refine ⟨8 * P₀ ^ 2 * Q₀ * ∑' m, tripleWeight m, fun N T T₀ W hN hNT hW hcard => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  set K := ⌊T / N⌋₊ with hK
  set F := nzBox K ×ˢ nzBox K ×ˢ nzBox K with hF
  obtain ⟨hsum, hS⟩ := cubicTailExpansion N W hN
  set e : NZ3 → ℤ × ℤ × ℤ :=
    fun m => ((m.1 : ℤ), (m.2.1 : ℤ), (m.2.2 : ℤ)) with he_def
  have he : Set.InjOn e (e ⁻¹' ↑F) := by
    intro x _ y _ hxy
    simp only [he_def, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  set Fι := F.preimage e he with hFι
  have hfin : ∑ m ∈ Fι, cubicFourierTerm N W (e m).1 (e m).2.1 (e m).2.2 =
      ∑ x ∈ F, cubicFourierTerm N W x.1 x.2.1 x.2.2 := by
    refine Finset.sum_preimage e F he (fun x => cubicFourierTerm N W x.1 x.2.1 x.2.2) ?_
    intro x hx hnr
    exfalso
    simp only [hF, Finset.mem_product, mem_nzBox] at hx
    exact hnr ⟨(⟨x.1, hx.1.1⟩, ⟨x.2.1, hx.2.1.1⟩, ⟨x.2.2, hx.2.2.1⟩), rfl⟩
  -- The bound for the terms outside `F`.
  have hpt : ∀ x : ↥((Fι : Set NZ3)ᶜ),
      ‖cubicFourierTerm N W x.val.1 x.val.2.1 x.val.2.2‖ ≤
        8 * P₀ ^ 2 * Q₀ * T ^ (-100 : ℝ) * tripleWeight x.val := by
    rintro ⟨m, hm⟩
    have hmF : e m ∉ F := fun h => hm (Finset.mem_preimage.mpr h)
    have hlarge : ∀ n : {m : ℤ // m ≠ 0}, K < (n : ℤ).natAbs → T < |((n : ℤ) : ℝ)| * N := by
      intro n hn
      have h1 : T / N < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (K : ℝ) + 1 ≤ ((n : ℤ).natAbs : ℝ) := by exact_mod_cast hn
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      rw [div_lt_iff₀ (by positivity)] at h1
      nlinarith
    have hP : ∀ s : ℝ, |s| ≤ T → ∀ n : {m : ℤ // m ≠ 0},
        ‖𝓕 (hFun s) ((n : ℤ) * N)‖ ≤ P₀ * T ^ 2 / ((n : ℤ) : ℝ) ^ 2 := fun s hs n =>
      (hb N T s n hN hT1 hs n.2).1
    have hQ : ∀ s : ℝ, |s| ≤ T → ∀ n : {m : ℤ // m ≠ 0}, K < (n : ℤ).natAbs →
        ‖𝓕 (hFun s) ((n : ℤ) * N)‖ ≤ Q₀ / T ^ 110 / ((n : ℤ) : ℝ) ^ 2 := fun s hs n hn =>
      (hb N T s n hN hT1 hs n.2).2 (hlarge n hn)
    have hdiff : ∀ t ∈ W, ∀ t' ∈ W, |t - t'| ≤ T := fun t ht t' ht' => by
      obtain ⟨h1, h2⟩ := hW t ht
      obtain ⟨h3, h4⟩ := hW t' ht'
      rw [abs_le]
      constructor <;> linarith
    have hbig : K < (m.1 : ℤ).natAbs ∨ K < (m.2.1 : ℤ).natAbs ∨ K < (m.2.2 : ℤ).natAbs := by
      by_contra hc
      push Not at hc
      exact hmF (by
        simp only [hF, he_def, Finset.mem_product, mem_nzBox]
        exact ⟨⟨m.1.2, hc.1⟩, ⟨m.2.1.2, hc.2.1⟩, ⟨m.2.2.2, hc.2.2⟩⟩)
    set D := P₀ * T ^ 2 / ((m.1 : ℤ) : ℝ) ^ 2 * (P₀ * T ^ 2 / ((m.2.1 : ℤ) : ℝ) ^ 2) *
      (P₀ * T ^ 2 / ((m.2.2 : ℤ) : ℝ) ^ 2) * (Q₀ / T ^ 110 / (P₀ * T ^ 2)) with hD
    have hterm : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∀ t₃ ∈ W,
        ‖𝓕 (hFun (t₁ - t₂)) ((m.1 : ℤ) * N) * 𝓕 (hFun (t₂ - t₃)) ((m.2.1 : ℤ) * N) *
          𝓕 (hFun (t₃ - t₁)) ((m.2.2 : ℤ) * N)‖ ≤
        Q₀ / T ^ 110 * (P₀ * T ^ 2) ^ 2 * tripleWeight m := by
      intro t₁ h₁ t₂ h₂ t₃ h₃
      rw [norm_mul, norm_mul]
      have e12 := hdiff t₁ h₁ t₂ h₂
      have e23 := hdiff t₂ h₂ t₃ h₃
      have e31 := hdiff t₃ h₃ t₁ h₁
      have hm1 : (0 : ℝ) < ((m.1 : ℤ) : ℝ) ^ 2 := by have := m.1.2; positivity
      have hm2 : (0 : ℝ) < ((m.2.1 : ℤ) : ℝ) ^ 2 := by have := m.2.1.2; positivity
      have hm3 : (0 : ℝ) < ((m.2.2 : ℤ) : ℝ) ^ 2 := by have := m.2.2.2; positivity
      have hw : tripleWeight m = 1 / ((m.1 : ℤ) : ℝ) ^ 2 * (1 / ((m.2.1 : ℤ) : ℝ) ^ 2 *
          (1 / ((m.2.2 : ℤ) : ℝ) ^ 2)) := rfl
      rcases hbig with h | h | h
      · calc _ ≤ Q₀ / T ^ 110 / ((m.1 : ℤ) : ℝ) ^ 2 * (P₀ * T ^ 2 / ((m.2.1 : ℤ) : ℝ) ^ 2) *
              (P₀ * T ^ 2 / ((m.2.2 : ℤ) : ℝ) ^ 2) :=
              mul_mul_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
                (hQ _ e12 m.1 h) (hP _ e23 m.2.1) (hP _ e31 m.2.2)
          _ = _ := by rw [hw]; field_simp
      · calc _ ≤ P₀ * T ^ 2 / ((m.1 : ℤ) : ℝ) ^ 2 * (Q₀ / T ^ 110 / ((m.2.1 : ℤ) : ℝ) ^ 2) *
              (P₀ * T ^ 2 / ((m.2.2 : ℤ) : ℝ) ^ 2) :=
              mul_mul_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
                (hP _ e12 m.1) (hQ _ e23 m.2.1 h) (hP _ e31 m.2.2)
          _ = _ := by rw [hw]; field_simp
      · calc _ ≤ P₀ * T ^ 2 / ((m.1 : ℤ) : ℝ) ^ 2 * (P₀ * T ^ 2 / ((m.2.1 : ℤ) : ℝ) ^ 2) *
              (Q₀ / T ^ 110 / ((m.2.2 : ℤ) : ℝ) ^ 2) :=
              mul_mul_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
                (hP _ e12 m.1) (hP _ e23 m.2.1) (hQ _ e31 m.2.2 h)
          _ = _ := by rw [hw]; field_simp
    have hsumt := norm_sum_sum_sum_le' hterm
    change ‖cubicFourierTerm N W (m.1 : ℤ) (m.2.1 : ℤ) (m.2.2 : ℤ)‖ ≤ _
    rw [cubicFourierTerm, norm_mul, norm_pow, Complex.norm_natCast]
    have hw0 := tripleWeight_nonneg m
    have hpow : (T : ℝ) ^ 10 / T ^ 110 = T ^ (-100 : ℝ) := by
      rw [Real.rpow_neg hT0.le, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    calc (N : ℝ) ^ 3 * ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W, 𝓕 (hFun (t₁ - t₂)) ((m.1 : ℤ) * N) *
          𝓕 (hFun (t₂ - t₃)) ((m.2.1 : ℤ) * N) * 𝓕 (hFun (t₃ - t₁)) ((m.2.2 : ℤ) * N)‖
        ≤ T ^ 3 * ((2 * T) ^ 3 * (Q₀ / T ^ 110 * (P₀ * T ^ 2) ^ 2 * tripleWeight m)) := by
          gcongr
          exact hsumt.trans (by gcongr)
      _ = 8 * P₀ ^ 2 * Q₀ * (T ^ 10 / T ^ 110) * tripleWeight m := by
          field_simp
          ring
      _ = 8 * P₀ ^ 2 * Q₀ * T ^ (-100 : ℝ) * tripleWeight m := by rw [hpow]
  have hsumc : Summable fun x : ↥((Fι : Set NZ3)ᶜ) =>
      ‖cubicFourierTerm N W x.val.1 x.val.2.1 x.val.2.2‖ := hsum.subtype _
  have hsumw : Summable fun x : ↥((Fι : Set NZ3)ᶜ) =>
      8 * P₀ ^ 2 * Q₀ * T ^ (-100 : ℝ) * tripleWeight x.val :=
    (summable_tripleWeight.subtype _).mul_left _
  have htail : ‖∑' x : ↥((Fι : Set NZ3)ᶜ), cubicFourierTerm N W x.val.1 x.val.2.1 x.val.2.2‖ ≤
      8 * P₀ ^ 2 * Q₀ * (∑' m, tripleWeight m) * T ^ (-100 : ℝ) := by
    refine (norm_tsum_le_tsum_norm hsumc).trans ?_
    refine (Summable.tsum_le_tsum hpt hsumc hsumw).trans ?_
    rw [tsum_mul_left]
    have := Summable.tsum_subtype_le tripleWeight ((Fι : Set NZ3)ᶜ) tripleWeight_nonneg
      summable_tripleWeight
    have hc0 : 0 ≤ 8 * P₀ ^ 2 * Q₀ * T ^ (-100 : ℝ) := by positivity
    calc 8 * P₀ ^ 2 * Q₀ * T ^ (-100 : ℝ) * ∑' x : ↥((Fι : Set NZ3)ᶜ), tripleWeight x
        ≤ 8 * P₀ ^ 2 * Q₀ * T ^ (-100 : ℝ) * ∑' m, tripleWeight m := by gcongr
      _ = _ := by ring
  rw [hS, ← (hsum.of_norm).sum_add_tsum_compl (s := Fι)]
  refine (norm_add_le _ _).trans (add_le_add ?_ htail)
  have : ∑ x ∈ Fι, cubicFourierTerm N W (x.1 : ℤ) (x.2.1 : ℤ) (x.2.2 : ℤ) =
      ∑ x ∈ F, cubicFourierTerm N W x.1 x.2.1 x.2.2 := hfin
  rw [this]
  exact norm_sum_le _ _

/-! ### Comparable frequencies and thin neighbourhoods of curves -/

private theorem natAbs_cast (m : ℤ) : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

-- The dyadic scale of `max(|m₂|, |m₃|)`.
private def scaleM (m : ℤ × ℤ × ℤ) : ℕ := 2 ^ Nat.log 2 (max m.2.1.natAbs m.2.2.natAbs)

-- Both `|m₂|` and `|m₃|` are at least `M/8`, where `M` is the dyadic scale of their maximum.
private def Comparable (m : ℤ × ℤ × ℤ) : Prop :=
  scaleM m ≤ 8 * m.2.1.natAbs ∧ scaleM m ≤ 8 * m.2.2.natAbs

private instance : DecidablePred Comparable := fun _ => instDecidableAnd

private theorem scaleM_le (m : ℤ × ℤ × ℤ) (h : m.2.1 ≠ 0) :
    scaleM m ≤ max m.2.1.natAbs m.2.2.natAbs :=
  Nat.pow_log_le_self 2 (by have := Int.natAbs_pos.mpr h; omega)

private theorem lt_two_mul_scaleM (m : ℤ × ℤ × ℤ) :
    max m.2.1.natAbs m.2.2.natAbs < 2 * scaleM m := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (max m.2.1.natAbs m.2.2.natAbs)
  rw [pow_succ] at this
  unfold scaleM
  linarith

-- Away from comparable frequencies the region `|m₁ v₁ + m₂ v₂ + m₃| ≤ δ`, `δ ≤ 1`, misses
-- `[1/2, 2]²`.
private theorem doubleIntegral_eq_zero (W : Finset ℝ) {m : ℤ × ℤ × ℤ} (h1 : m.1 ≠ 0)
    (h2 : m.2.1 ≠ 0) (h3 : m.2.2 ≠ 0) (hmin : MinFirst m) (hnc : ¬ Comparable m) {δ : ℝ}
    (hδ : δ ≤ 1) :
    ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m.1 : ℝ) * v₁ + m.2.1 * v₂ + m.2.2| ≤ δ then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) = 0 := by
  have hle := scaleM_le m h2
  have hlt := lt_two_mul_scaleM m
  obtain ⟨hm12, hm13⟩ := hmin
  have ha1 := Int.natAbs_pos.mpr h1
  have ha2 := Int.natAbs_pos.mpr h2
  have ha3 := Int.natAbs_pos.mpr h3
  have hfar : ∀ v₁ ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ v₂ ∈ Set.Icc (1 / 2 : ℝ) 2,
      1 < |(m.1 : ℝ) * v₁ + m.2.1 * v₂ + m.2.2| := by
    intro v₁ hv₁ v₂ hv₂
    obtain ⟨hv₁a, hv₁b⟩ := hv₁
    obtain ⟨hv₂a, hv₂b⟩ := hv₂
    set x : ℝ := (m.1 : ℝ) * v₁
    set y : ℝ := (m.2.1 : ℝ) * v₂
    set z : ℝ := (m.2.2 : ℝ)
    have hx : |x| = |(m.1 : ℝ)| * v₁ := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < v₁ by linarith)]
    have hy : |y| = |(m.2.1 : ℝ)| * v₂ := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < v₂ by linarith)]
    have hz : |z| ≤ |x + y + z| + |x| + |y| := by
      have := abs_add_three (x + y + z) (-x) (-y)
      rw [abs_neg, abs_neg, show x + y + z + -x + -y = z by ring] at this
      exact this
    have hy' : |y| ≤ |x + y + z| + |x| + |z| := by
      have := abs_add_three (x + y + z) (-x) (-z)
      rw [abs_neg, abs_neg, show x + y + z + -x + -z = y by ring] at this
      exact this
    have c1 := natAbs_cast m.1
    have c2 := natAbs_cast m.2.1
    have c3 := natAbs_cast m.2.2
    have r12 : |(m.1 : ℝ)| ≤ |(m.2.1 : ℝ)| := by rw [← c1, ← c2]; exact_mod_cast hm12
    have r13 : |(m.1 : ℝ)| ≤ |(m.2.2 : ℝ)| := by rw [← c1, ← c3]; exact_mod_cast hm13
    have r2 : (1 : ℝ) ≤ |(m.2.1 : ℝ)| := by rw [← c2]; exact_mod_cast ha2
    have r3 : (1 : ℝ) ≤ |(m.2.2 : ℝ)| := by rw [← c3]; exact_mod_cast ha3
    simp only [Comparable, not_and_or, not_le] at hnc
    rcases hnc with hc | hc
    · -- `|m₂| < M/8`, so `|m₃| ≥ M > 8 |m₂|`.
      have h3big : 8 * m.2.1.natAbs + 1 ≤ m.2.2.natAbs := by
        rcases le_total m.2.1.natAbs m.2.2.natAbs with h | h
        · rw [max_eq_right h] at hle
          omega
        · rw [max_eq_left h] at hle
          omega
      have r : 8 * |(m.2.1 : ℝ)| + 1 ≤ |(m.2.2 : ℝ)| := by
        rw [← c2, ← c3]
        exact_mod_cast h3big
      have hzz : |z| = |(m.2.2 : ℝ)| := rfl
      nlinarith
    · -- `|m₃| < M/8`, so `|m₂| ≥ M > 8 |m₃|`.
      have h2big : 8 * m.2.2.natAbs + 1 ≤ m.2.1.natAbs := by
        rcases le_total m.2.1.natAbs m.2.2.natAbs with h | h
        · rw [max_eq_right h] at hle
          omega
        · rw [max_eq_left h] at hle
          omega
      have r : 8 * |(m.2.2 : ℝ)| + 1 ≤ |(m.2.1 : ℝ)| := by
        rw [← c2, ← c3]
        exact_mod_cast h2big
      have hzz : |z| = |(m.2.2 : ℝ)| := rfl
      nlinarith
  have hzero : ∀ v₁ ∈ Set.uIcc (1 / 2 : ℝ) 2, ∫ v₂ in (1 / 2 : ℝ)..2,
      (if |(m.1 : ℝ) * v₁ + m.2.1 * v₂ + m.2.2| ≤ δ then
        ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) = 0 := by
    intro v₁ hv₁
    rw [Set.uIcc_of_le (by norm_num)] at hv₁
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun v₂ hv₂ => ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by norm_num)] at hv₂
    have := hfar v₁ hv₁ v₂ hv₂
    simp only
    split_ifs with hh
    · exact absurd hh (by linarith)
    · rfl
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) hzero, intervalIntegral.integral_zero]

-- For comparable frequencies the double integral is bounded by `√2/(MN) Ĩ`.
private theorem doubleIntegral_le_of_comparable (W : Finset ℝ) {m : ℤ × ℤ × ℤ} (h2 : m.2.1 ≠ 0)
    (hc : Comparable m) {N : ℕ} (hN : 1 ≤ N) {T η η' : ℝ} (hT : 1 ≤ T)
    (h16 : 16 * T ^ η' ≤ T ^ η) :
    ∫ v₁ in (1 / 2 : ℝ)..2, ∫ v₂ in (1 / 2 : ℝ)..2,
        (if |(m.1 : ℝ) * v₁ + m.2.1 * v₂ + m.2.2| ≤ T ^ η' / N then
          ‖expSum W v₁‖ * ‖expSum W (v₂ / v₁)‖ * ‖expSum W v₂‖ else 0) ≤
      Real.sqrt 2 / (scaleM m * N) *
        smoothedTripleIntegral W (T ^ η) (scaleM m * N) m.1 (-m.2.1) m.2.2 := by
  have hT0 : 0 < T := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM : (1 : ℝ) ≤ scaleM m := by
    have : 1 ≤ scaleM m := Nat.one_le_two_pow
    exact_mod_cast this
  have ha2 : (scaleM m : ℝ) / 8 ≤ |(m.2.1 : ℝ)| := by
    rw [← natAbs_cast, div_le_iff₀ (by norm_num)]
    have := hc.1
    have : (scaleM m : ℝ) ≤ 8 * (m.2.1.natAbs : ℝ) := by exact_mod_cast this
    linarith
  have habs : 0 < |(m.2.1 : ℝ)| := abs_pos.mpr (by exact_mod_cast h2)
  refine doubleIntegral_le_smoothedTripleIntegral W (by positivity) (by positivity) m.1 m.2.1
    m.2.2 h2 ?_
  -- `2 δ / |m₂| ≤ 16 δ / M ≤ T^η / (MN)`.
  have hδ0 : 0 ≤ T ^ η' / N := by positivity
  calc 2 * (T ^ η' / N / |(m.2.1 : ℝ)|) ≤ 2 * (T ^ η' / N / ((scaleM m : ℝ) / 8)) := by
        gcongr
    _ = 16 * T ^ η' / (scaleM m * N) := by
        field_simp
        ring
    _ ≤ T ^ η / (scaleM m * N) := by gcongr

/-! ### Dyadic grouping -/

-- The bound for one term with comparable frequencies, weighted by the dyadic scale.
private def compTerm (W : Finset ℝ) (N : ℕ) (H : ℝ) (m : ℤ × ℤ × ℤ) : ℝ :=
  if Comparable m then (N : ℝ) ^ 2 / scaleM m *
    smoothedTripleIntegral W H (scaleM m * N) m.1 (-m.2.1) m.2.2 else 0

-- The terms at the dyadic scales `(2^{k₁}, 2^k)`.
private def dyadicGroup (W : Finset ℝ) (N : ℕ) (H : ℝ) (q : ℕ × ℕ) : ℝ :=
  (N : ℝ) ^ 2 / ((2 ^ q.2 : ℕ) : ℝ) *
    ∑ m₁ ∈ intAnnulus ((2 ^ q.1 : ℕ) : ℝ) (2 * ((2 ^ q.1 : ℕ) : ℝ)),
      ∑ m₂ ∈ intAnnulus (((2 ^ q.2 : ℕ) : ℝ) / 8) (8 * ((2 ^ q.2 : ℕ) : ℝ)),
        ∑ m₃ ∈ intAnnulus (((2 ^ q.2 : ℕ) : ℝ) / 8) (8 * ((2 ^ q.2 : ℕ) : ℝ)),
          smoothedTripleIntegral W H (((2 ^ q.2 : ℕ) : ℝ) * N) m₁ m₂ m₃

private theorem dyadicGroup_nonneg (W : Finset ℝ) (N : ℕ) (H : ℝ) (q : ℕ × ℕ) :
    0 ≤ dyadicGroup W N H q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => smoothedTripleIntegral_nonneg _ _ _ _ _ _)

-- The pairs of dyadic exponents `k₁ ≤ k ≤ L`.
private def dyadicPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).filter fun q => q.1 ≤ q.2

private theorem sum_compTerm_le (W : Finset ℝ) (N : ℕ) (H : ℝ) (K : ℕ) :
    ∑ m ∈ (nzBox K ×ˢ nzBox K ×ˢ nzBox K).filter MinFirst, compTerm W N H m ≤
      ∑ q ∈ dyadicPairs (Nat.log 2 K), dyadicGroup W N H q := by
  set F' := (nzBox K ×ˢ nzBox K ×ˢ nzBox K).filter MinFirst with hF'
  set κ : ℤ × ℤ × ℤ → ℕ × ℕ := fun m =>
    (Nat.log 2 m.1.natAbs, Nat.log 2 (max m.2.1.natAbs m.2.2.natAbs)) with hκ
  have hmem : ∀ m ∈ F', (m.1 ≠ 0 ∧ m.1.natAbs ≤ K) ∧ (m.2.1 ≠ 0 ∧ m.2.1.natAbs ≤ K) ∧
      (m.2.2 ≠ 0 ∧ m.2.2.natAbs ≤ K) ∧ MinFirst m := by
    intro m hm
    simp only [hF', Finset.mem_filter, Finset.mem_product, mem_nzBox] at hm
    exact ⟨hm.1.1, hm.1.2.1, hm.1.2.2, hm.2⟩
  have hmaps : ∀ m ∈ F', κ m ∈ dyadicPairs (Nat.log 2 K) := by
    intro m hm
    obtain ⟨⟨-, -⟩, ⟨-, h2K⟩, ⟨-, h3K⟩, hmin⟩ := hmem m hm
    simp only [dyadicPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hκ]
    have hk : Nat.log 2 (max m.2.1.natAbs m.2.2.natAbs) ≤ Nat.log 2 K :=
      Nat.log_mono_right (max_le h2K h3K)
    have hk1 : Nat.log 2 m.1.natAbs ≤ Nat.log 2 (max m.2.1.natAbs m.2.2.natAbs) :=
      Nat.log_mono_right (le_max_of_le_left hmin.1)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun q _ => ?_
  set s := F'.filter fun m => κ m = q with hs
  set c : ℝ := (N : ℝ) ^ 2 / ((2 ^ q.2 : ℕ) : ℝ) with hc
  set φ : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun m => (m.1, -m.2.1, m.2.2) with hφ
  set Ĩ : ℤ × ℤ × ℤ → ℝ := fun x =>
    smoothedTripleIntegral W H (((2 ^ q.2 : ℕ) : ℝ) * N) x.1 x.2.1 x.2.2 with hĨ
  have hscale : ∀ m ∈ s, scaleM m = 2 ^ q.2 := fun m hm => by
    have := (Finset.mem_filter.mp hm).2
    rw [scaleM, ← this]
  have h1 : ∑ m ∈ s, compTerm W N H m = ∑ m ∈ s.filter Comparable, c * Ĩ (φ m) := by
    rw [Finset.sum_filter (p := Comparable)]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [compTerm, hc, hĨ, hφ, hscale m hm]
  have hinj : Set.InjOn φ ↑(s.filter Comparable) := by
    intro x _ y _ hxy
    simp only [hφ, Prod.mk.injEq, neg_inj] at hxy
    exact Prod.ext hxy.1 (Prod.ext hxy.2.1 hxy.2.2)
  set A₁ := intAnnulus ((2 ^ q.1 : ℕ) : ℝ) (2 * ((2 ^ q.1 : ℕ) : ℝ)) with hA₁
  set A := intAnnulus (((2 ^ q.2 : ℕ) : ℝ) / 8) (8 * ((2 ^ q.2 : ℕ) : ℝ)) with hA
  have hsub : (s.filter Comparable).image φ ⊆ A₁ ×ˢ A ×ˢ A := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hms, hcomp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmF, hκq⟩ := Finset.mem_filter.mp hms
    obtain ⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, -⟩ := hmem m hmF
    have hq1 : q.1 = Nat.log 2 m.1.natAbs := by rw [← hκq]
    have hsc := hscale m hms
    have hle := scaleM_le m h2
    have hlt := lt_two_mul_scaleM m
    have hp1 := Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr h1)
    have hp1' := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) m.1.natAbs
    rw [← hq1] at hp1 hp1'
    rw [pow_succ] at hp1'
    rw [hsc] at hle hlt
    have hc1 := hcomp.1
    have hc2 := hcomp.2
    rw [hsc] at hc1 hc2
    simp only [hφ, Finset.mem_product]
    refine ⟨mem_intAnnulus ?_ ?_, mem_intAnnulus ?_ ?_, mem_intAnnulus ?_ ?_⟩
    · rw [← natAbs_cast]
      exact_mod_cast hp1
    · rw [← natAbs_cast]
      have : m.1.natAbs ≤ 2 * 2 ^ q.1 := by omega
      exact_mod_cast this
    · rw [Int.cast_neg, abs_neg, ← natAbs_cast, div_le_iff₀ (by norm_num)]
      have : 2 ^ q.2 ≤ 8 * m.2.1.natAbs := hc1
      have : ((2 ^ q.2 : ℕ) : ℝ) ≤ 8 * (m.2.1.natAbs : ℝ) := by exact_mod_cast this
      linarith
    · rw [Int.cast_neg, abs_neg, ← natAbs_cast]
      have : m.2.1.natAbs ≤ 8 * 2 ^ q.2 := by
        have := le_max_left m.2.1.natAbs m.2.2.natAbs
        omega
      exact_mod_cast this
    · rw [← natAbs_cast, div_le_iff₀ (by norm_num)]
      have : 2 ^ q.2 ≤ 8 * m.2.2.natAbs := hc2
      have : ((2 ^ q.2 : ℕ) : ℝ) ≤ 8 * (m.2.2.natAbs : ℝ) := by exact_mod_cast this
      linarith
    · rw [← natAbs_cast]
      have : m.2.2.natAbs ≤ 8 * 2 ^ q.2 := by
        have := le_max_right m.2.1.natAbs m.2.2.natAbs
        omega
      exact_mod_cast this
  have hĨ0 : ∀ x, 0 ≤ Ĩ x := fun x => smoothedTripleIntegral_nonneg _ _ _ _ _ _
  rw [h1, ← Finset.mul_sum, ← Finset.sum_image (g := φ) (f := Ĩ) hinj]
  calc c * ∑ x ∈ (s.filter Comparable).image φ, Ĩ x ≤ c * ∑ x ∈ A₁ ×ˢ A ×ˢ A, Ĩ x := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hĨ0 x) (by positivity)
    _ = dyadicGroup W N H q := by
        rw [dyadicGroup, Finset.sum_product]
        congr 1
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.sum_product]

-- Keeping the largest group.
private theorem exists_le_card_mul (W : Finset ℝ) (N : ℕ) (H : ℝ) (L : ℕ) :
    ∃ q ∈ dyadicPairs L, ∑ q' ∈ dyadicPairs L, dyadicGroup W N H q' ≤
      ((L : ℝ) + 1) ^ 2 * dyadicGroup W N H q := by
  have hne : (dyadicPairs L).Nonempty := ⟨(0, 0), by simp [dyadicPairs]⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (dyadicPairs L) (dyadicGroup W N H) hne
  refine ⟨q, hq, ?_⟩
  have hcard : ((dyadicPairs L).card : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
    have : (dyadicPairs L).card ≤ (L + 1) ^ 2 := by
      calc (dyadicPairs L).card ≤ (Finset.range (L + 1) ×ˢ Finset.range (L + 1)).card :=
            Finset.card_filter_le _ _
        _ = (L + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
    exact_mod_cast this
  calc ∑ q' ∈ dyadicPairs L, dyadicGroup W N H q'
      ≤ (dyadicPairs L).card • dyadicGroup W N H q := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = ((dyadicPairs L).card : ℝ) * dyadicGroup W N H q := nsmul_eq_mul _ _
    _ ≤ ((L : ℝ) + 1) ^ 2 * dyadicGroup W N H q :=
        mul_le_mul_of_nonneg_right hcard (dyadicGroup_nonneg _ _ _ _)

-- The number of dyadic scales is `≪_η T^{η/2}`.
private theorem exists_log_bound {η : ℝ} (hη : 0 < η) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (T : ℝ) (K : ℕ), 1 ≤ T → (K : ℝ) ≤ T → ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ c * T ^ η := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(2 / (η * Real.log 2) + 1) ^ 2, by positivity, fun T K hT hK => ?_⟩
  have hT0 : 0 < T := by linarith
  have hTe : 1 ≤ T ^ (η / 2) := Real.one_le_rpow hT (by positivity)
  have hL : (Nat.log 2 K : ℝ) ≤ 2 / (η * Real.log 2) * T ^ (η / 2) := by
    rcases Nat.eq_zero_or_pos K with rfl | hKpos
    · simp only [Nat.log_zero_right, CharP.cast_eq_zero]
      positivity
    · have h2L : (2 : ℝ) ^ (Nat.log 2 K) ≤ T := by
        have := Nat.pow_log_le_self 2 hKpos.ne'
        calc (2 : ℝ) ^ (Nat.log 2 K) = ((2 ^ Nat.log 2 K : ℕ) : ℝ) := by push_cast; ring
          _ ≤ K := by exact_mod_cast this
          _ ≤ T := hK
      have hlog : (Nat.log 2 K : ℝ) * Real.log 2 ≤ Real.log T := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) h2L
      have hlogT : Real.log T ≤ T ^ (η / 2) / (η / 2) :=
        Real.log_le_rpow_div hT0.le (by positivity)
      calc (Nat.log 2 K : ℝ) = Nat.log 2 K * Real.log 2 / Real.log 2 := by field_simp
        _ ≤ Real.log T / Real.log 2 := by gcongr
        _ ≤ T ^ (η / 2) / (η / 2) / Real.log 2 := by gcongr
        _ = 2 / (η * Real.log 2) * T ^ (η / 2) := by field_simp
  have h1 : (Nat.log 2 K : ℝ) + 1 ≤ (2 / (η * Real.log 2) + 1) * T ^ (η / 2) := by
    nlinarith
  calc ((Nat.log 2 K : ℝ) + 1) ^ 2 ≤ ((2 / (η * Real.log 2) + 1) * T ^ (η / 2)) ^ 2 := by
        gcongr
    _ = (2 / (η * Real.log 2) + 1) ^ 2 * T ^ η := by
        rw [mul_pow, ← Real.rpow_natCast (T ^ (η / 2)), ← Real.rpow_mul hT0.le]
        norm_num

-- The trivial bound `|S_3| ≪ T^6`.
private theorem exists_small_bound : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ (N : ℕ) (W : Finset ℝ) (T : ℝ),
    1 ≤ N → (N : ℝ) ≤ T → (W.card : ℝ) ≤ 2 * T → ‖cubicPiece3 N W‖ ≤ 8 * A₀ ^ 3 * T ^ 6 := by
  obtain ⟨C, hC⟩ := norm_tsum_fourier_hFun_ne_zero_le 0
  refine ⟨max C 0, le_max_right _ _, fun N W T hN hNT hcard => ?_⟩
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hg : ∀ t : ℝ, ‖gramTail N t‖ ≤ N * max C 0 := fun t => by
    have h := hC N hN t
    simp only [pow_zero, mul_one] at h
    rw [gramTail, norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (h.trans (le_max_left _ _)) hN0
  have hterm : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∀ t₃ ∈ W,
      ‖gramTail N (t₁ - t₂) * gramTail N (t₂ - t₃) * gramTail N (t₃ - t₁)‖ ≤
        (N * max C 0) * (N * max C 0) * (N * max C 0) := by
    intro t₁ _ t₂ _ t₃ _
    rw [norm_mul, norm_mul]
    exact mul_mul_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hg _) (hg _) (hg _)
  have h := norm_sum_sum_sum_le' hterm
  rw [cubicPiece3, tripleSum]
  have hA : 0 ≤ max C 0 := le_max_right _ _
  have hT0 : 0 ≤ T := hN0.trans hNT
  calc _ ≤ (W.card : ℝ) ^ 3 * ((N * max C 0) * (N * max C 0) * (N * max C 0)) := h
    _ ≤ (2 * T) ^ 3 * ((T * max C 0) * (T * max C 0) * (T * max C 0)) := by gcongr
    _ = 8 * max C 0 ^ 3 * T ^ 6 := by ring

private theorem card_nzBox_le (K : ℕ) : ((nzBox K).card : ℝ) ≤ 2 * K + 1 := by
  have h : (nzBox K).card ≤ (Finset.Icc (-(K : ℤ)) K).card := Finset.card_filter_le _ _
  rw [Int.card_Icc] at h
  have : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast] at h
  exact_mod_cast h

/-! ### The expansion -/

/-- **Expansion of $S_3$.** Proposition 7.2 of Guth and Maynard in the following form, with the
range $M \lessapprox T/N$ of the paper replaced by $MN \le T$. For all
$\varepsilon, \eta > 0$ there is $C$ such that for natural $N \ge 1$, real $T$ with
$T^{3/4} \le N \le T$ and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated, there are natural numbers $1 \le M_1 \le M$ with $MN \le T$ such
that
$$|S_3| \le C T^{\eta} \frac{N^2}{M} \sum_{M_1 \le |m_1| \le 2M_1}\
\sum_{M/8 \le |m_2|, |m_3| \le 8M} \tilde I_m + C T^{-100},$$
where $\tilde I_m$ is built from the smoothed exponential sum $\tilde R$ of width $T^{\eta}$
and scale $MN$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 7.2)][guth2024largevalues]. -/
public theorem threeTailExpansionBound : ThreeTailExpansionBound := by
  intro ε hε η hη
  set η' : ℝ := min (η / 2) (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min (by linarith) (by norm_num)
  obtain ⟨C₁, hC₁4, hC₁⟩ := norm_cubicFourierTerm_le ε hε η' hη'0
  obtain ⟨A, hA⟩ := exists_tail_bound
  obtain ⟨A₀, hA₀0, hA₀⟩ := exists_small_bound
  obtain ⟨c, hc0, hc⟩ := exists_log_bound hη
  set T₁ : ℝ := (16 : ℝ) ^ (2 / η) with hT₁
  have hT₁1 : 1 ≤ T₁ := Real.one_le_rpow (by norm_num) (by positivity)
  set C : ℝ := max (max (3 * Real.sqrt 2 * C₁ * c) (81 * C₁ + max A 0))
    (8 * A₀ ^ 3 * T₁ ^ 106) with hC
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C, fun N T T₀ W hN hNT hT34 hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hcard := card_le_two_mul'' hT1 hε hW hsep
  have hTp : 0 ≤ T ^ (-100 : ℝ) := by positivity
  have hTη : 0 ≤ T ^ η := by positivity
  by_cases hsmall : T ^ (η / 2) < 16
  · -- Small `T`: the trivial bound.
    refine ⟨1, 1, le_rfl, le_rfl, by simpa using hNT, ?_⟩
    have hTT₁ : T ≤ T₁ := by
      have := Real.rpow_lt_rpow (by positivity) hsmall (show 0 < 2 / η by positivity)
      rw [← Real.rpow_mul hT0.le, show η / 2 * (2 / η) = 1 by field_simp, Real.rpow_one] at this
      exact this.le
    have h6 : T ^ 6 ≤ T₁ ^ 106 * T ^ (-100 : ℝ) := by
      have : T ^ 6 = T ^ 106 * T ^ (-100 : ℝ) := by
        rw [Real.rpow_neg hT0.le, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        field_simp
      rw [this]
      gcongr
    have hsum0 : 0 ≤ ∑ m₁ ∈ intAnnulus ((1 : ℕ) : ℝ) (2 * ((1 : ℕ) : ℝ)),
        ∑ m₂ ∈ intAnnulus (((1 : ℕ) : ℝ) / 8) (8 * ((1 : ℕ) : ℝ)),
          ∑ m₃ ∈ intAnnulus (((1 : ℕ) : ℝ) / 8) (8 * ((1 : ℕ) : ℝ)),
            smoothedTripleIntegral W (T ^ η) (((1 : ℕ) : ℝ) * N) m₁ m₂ m₃ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => smoothedTripleIntegral_nonneg _ _ _ _ _ _
    have hmain : 0 ≤ C * T ^ η * ((N : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) *
        ∑ m₁ ∈ intAnnulus ((1 : ℕ) : ℝ) (2 * ((1 : ℕ) : ℝ)),
          ∑ m₂ ∈ intAnnulus (((1 : ℕ) : ℝ) / 8) (8 * ((1 : ℕ) : ℝ)),
            ∑ m₃ ∈ intAnnulus (((1 : ℕ) : ℝ) / 8) (8 * ((1 : ℕ) : ℝ)),
              smoothedTripleIntegral W (T ^ η) (((1 : ℕ) : ℝ) * N) m₁ m₂ m₃ := by
      positivity
    have hbound : ‖cubicPiece3 N W‖ ≤ C * T ^ (-100 : ℝ) :=
      calc ‖cubicPiece3 N W‖ ≤ 8 * A₀ ^ 3 * T ^ 6 := hA₀ N W T hN hNT hcard
        _ ≤ 8 * A₀ ^ 3 * (T₁ ^ 106 * T ^ (-100 : ℝ)) := by gcongr
        _ = 8 * A₀ ^ 3 * T₁ ^ 106 * T ^ (-100 : ℝ) := by ring
        _ ≤ C * T ^ (-100 : ℝ) := by gcongr; exact le_max_right _ _
    linarith
  push Not at hsmall
  -- Large `T`.
  have h16 : 16 * T ^ η' ≤ T ^ η := by
    have h1 : T ^ η' ≤ T ^ (η / 2) := Real.rpow_le_rpow_of_exponent_le hT1 (min_le_left _ _)
    have h2 : T ^ η = T ^ (η / 2) * T ^ (η / 2) := by
      rw [← Real.rpow_add hT0]
      ring_nf
    have h3 : 0 ≤ T ^ η' := by positivity
    nlinarith
  have hδ1 : T ^ η' / N ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc T ^ η' ≤ T ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le hT1 ((min_le_right _ _).trans (by norm_num))
      _ ≤ N := hT34
  set K := ⌊T / N⌋₊ with hK
  have hK1 : 1 ≤ K := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith)
  have hKT : (K : ℝ) * N ≤ T := by
    have := Nat.floor_le (show 0 ≤ T / N by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have hKT' : (K : ℝ) ≤ T := le_trans (le_mul_of_one_le_right (by positivity) hN1) hKT
  set F := nzBox K ×ˢ nzBox K ×ˢ nzBox K with hF
  set F' := F.filter MinFirst with hF'
  -- The bound for each term.
  have hterm : ∀ m ∈ F', ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖ ≤
      Real.sqrt 2 * C₁ * compTerm W N (T ^ η) m + C₁ * T ^ (-200 : ℝ) := by
    intro m hm
    simp only [hF', hF, Finset.mem_filter, Finset.mem_product, mem_nzBox] at hm
    obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩⟩, hmin⟩ := hm
    have hI := hC₁ N T T₀ W m.1 m.2.1 m.2.2 hN hNT hW hsep
    by_cases hcomp : Comparable m
    · have hX := doubleIntegral_le_of_comparable W h2 hcomp hN hT1 h16
      have hct : compTerm W N (T ^ η) m = (N : ℝ) ^ 2 / scaleM m *
          smoothedTripleIntegral W (T ^ η) (scaleM m * N) m.1 (-m.2.1) m.2.2 := by
        simp [compTerm, hcomp]
      rw [hct]
      have hM : (0 : ℝ) < scaleM m := by
        have : 0 < scaleM m := Nat.two_pow_pos _
        exact_mod_cast this
      have hN0 : (0 : ℝ) < N := by positivity
      calc ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖
          ≤ C₁ * (N : ℝ) ^ 3 * (Real.sqrt 2 / (scaleM m * N) *
              smoothedTripleIntegral W (T ^ η) (scaleM m * N) m.1 (-m.2.1) m.2.2) +
            C₁ * T ^ (-200 : ℝ) := by
            refine hI.trans ?_
            gcongr
        _ = Real.sqrt 2 * C₁ * ((N : ℝ) ^ 2 / scaleM m *
              smoothedTripleIntegral W (T ^ η) (scaleM m * N) m.1 (-m.2.1) m.2.2) +
            C₁ * T ^ (-200 : ℝ) := by
            field_simp
    · have hX := doubleIntegral_eq_zero W h1 h2 h3 hmin hcomp hδ1
      have hct : compTerm W N (T ^ η) m = 0 := by simp [compTerm, hcomp]
      rw [hct, mul_zero, zero_add]
      rw [hX, mul_zero, zero_add] at hI
      exact hI
  -- Summing.
  have hF'card : (F'.card : ℝ) ≤ 27 * T ^ 3 := by
    have h1 : (F'.card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (F.card : ℝ) = ((nzBox K).card : ℝ) ^ 3 := by
      rw [hF, Finset.card_product, Finset.card_product]
      push_cast
      ring
    have h3 := card_nzBox_le K
    have h4 : 2 * (K : ℝ) + 1 ≤ 3 * T := by linarith
    calc (F'.card : ℝ) ≤ ((nzBox K).card : ℝ) ^ 3 := h1.trans h2.le
      _ ≤ (3 * T) ^ 3 := by gcongr; exact h3.trans h4
      _ = 27 * T ^ 3 := by ring
  have hsumI : ∑ m ∈ F', ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖ ≤
      Real.sqrt 2 * C₁ * ∑ m ∈ F', compTerm W N (T ^ η) m +
        F'.card * (C₁ * T ^ (-200 : ℝ)) := by
    calc ∑ m ∈ F', ‖cubicFourierTerm N W m.1 m.2.1 m.2.2‖
        ≤ ∑ m ∈ F', (Real.sqrt 2 * C₁ * compTerm W N (T ^ η) m + C₁ * T ^ (-200 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hgroup := sum_compTerm_le W N (T ^ η) K
  obtain ⟨q, hq, hmax⟩ := exists_le_card_mul W N (T ^ η) (Nat.log 2 K)
  have hlog := hc T K hT1 hKT'
  simp only [dyadicPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
  obtain ⟨⟨-, hq2⟩, hq12⟩ := hq
  have hMK : 2 ^ q.2 ≤ K :=
    (Nat.pow_le_pow_right two_pos (by omega : q.2 ≤ Nat.log 2 K)).trans
      (Nat.pow_log_le_self 2 (by omega))
  refine ⟨2 ^ q.1, 2 ^ q.2, Nat.one_le_two_pow, Nat.pow_le_pow_right two_pos hq12, ?_, ?_⟩
  · calc ((2 ^ q.2 : ℕ) : ℝ) * N ≤ K * N := by gcongr
      _ ≤ T := hKT
  · set G := dyadicGroup W N (T ^ η) q with hG
    have hG0 : 0 ≤ G := dyadicGroup_nonneg _ _ _ _
    have hGeq : C * T ^ η * ((N : ℝ) ^ 2 / ((2 ^ q.2 : ℕ) : ℝ)) *
        ∑ m₁ ∈ intAnnulus ((2 ^ q.1 : ℕ) : ℝ) (2 * ((2 ^ q.1 : ℕ) : ℝ)),
          ∑ m₂ ∈ intAnnulus (((2 ^ q.2 : ℕ) : ℝ) / 8) (8 * ((2 ^ q.2 : ℕ) : ℝ)),
            ∑ m₃ ∈ intAnnulus (((2 ^ q.2 : ℕ) : ℝ) / 8) (8 * ((2 ^ q.2 : ℕ) : ℝ)),
              smoothedTripleIntegral W (T ^ η) (((2 ^ q.2 : ℕ) : ℝ) * N) m₁ m₂ m₃ =
        C * T ^ η * G := by
      rw [hG, dyadicGroup]
      ring
    rw [hGeq]
    have hcomp0 : 0 ≤ ∑ m ∈ F', compTerm W N (T ^ η) m :=
      Finset.sum_nonneg fun m _ => by
        unfold compTerm
        split_ifs
        · exact mul_nonneg (by positivity) (smoothedTripleIntegral_nonneg _ _ _ _ _ _)
        · exact le_rfl
    have hT3 : T ^ 3 * T ^ (-200 : ℝ) ≤ T ^ (-100 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hC₁0 : 0 ≤ C₁ := by linarith
    have hT200 : 0 ≤ T ^ (-200 : ℝ) := by positivity
    -- `Σ_{F'} compTerm ≤ (L + 1)² G ≤ c T^η G`.
    have hcompG : ∑ m ∈ F', compTerm W N (T ^ η) m ≤ c * T ^ η * G :=
      hgroup.trans (hmax.trans (by
        calc ((Nat.log 2 K : ℝ) + 1) ^ 2 * G ≤ c * T ^ η * G := by gcongr
          _ = c * T ^ η * G := rfl))
    have hA' : A ≤ max A 0 := le_max_left _ _
    have hCa : 3 * Real.sqrt 2 * C₁ * c ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hCb : 81 * C₁ + max A 0 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hS := hA N T T₀ W hN hNT hW hcard
    have h3 := sum_norm_le_three_mul N W K
    calc ‖cubicPiece3 N W‖
        ≤ 3 * (Real.sqrt 2 * C₁ * ∑ m ∈ F', compTerm W N (T ^ η) m +
            F'.card * (C₁ * T ^ (-200 : ℝ))) + A * T ^ (-100 : ℝ) := by
          refine hS.trans ?_
          gcongr
          exact h3.trans (by gcongr)
      _ ≤ 3 * (Real.sqrt 2 * C₁ * (c * T ^ η * G) + 27 * T ^ 3 * (C₁ * T ^ (-200 : ℝ))) +
            max A 0 * T ^ (-100 : ℝ) := by
          gcongr
      _ = 3 * Real.sqrt 2 * C₁ * c * (T ^ η * G) + 81 * C₁ * (T ^ 3 * T ^ (-200 : ℝ)) +
            max A 0 * T ^ (-100 : ℝ) := by ring
      _ ≤ C * (T ^ η * G) + 81 * C₁ * T ^ (-100 : ℝ) + max A 0 * T ^ (-100 : ℝ) := by
          gcongr
      _ = C * (T ^ η * G) + (81 * C₁ + max A 0) * T ^ (-100 : ℝ) := by ring
      _ ≤ C * (T ^ η * G) + C * T ^ (-100 : ℝ) := by gcongr
      _ = C * T ^ η * G + C * T ^ (-100 : ℝ) := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
