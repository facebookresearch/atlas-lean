/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.QuotientPhase

/-!
# Sums on a short interval of factors

Cauchy–Schwarz reduces a bilinear sum to diagonal and off-diagonal
correlations. On a product strip each pair in a short interval of
factors has a common interval of complementary factors. This remains
true after imposing a lower bound on the difference of the factors.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

/-- For a complex array `F` on the finite rectangle `u × v`, suppose its column correlations
have norm at most `D` on the diagonal and at most `B ≥ 0` off the diagonal. Then the squared
norm of the sum of the row sums weighted by `A` is at most the sum of `‖A i‖²` over `u` times
`v.card * D + v.card² * B`, by `Finset.sum_mul_sq_le_sq_mul_sq`. -/
theorem packet_cs {α β : Type*} (u : Finset α) (v : Finset β) (F : α → β → ℂ)
    (A : α → ℂ) (D B : ℝ) (diag : ∀ j ∈ v, ‖∑ i ∈ u, F i j * star (F i j)‖ ≤ D)
    (off : ∀ j ∈ v, ∀ k ∈ v, j ≠ k → ‖∑ i ∈ u, F i j * star (F i k)‖ ≤ B)
    (hb : 0 ≤ B) :
    ‖∑ i ∈ u, A i * ∑ j ∈ v, F i j‖ ^ 2 ≤
      (∑ i ∈ u, ‖A i‖ ^ 2) * (v.card * D + v.card ^ 2 * B) := by
  classical
  have he (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * star x := by
    rw [Complex.sq_norm, ← Complex.mul_conj]; rfl
  have hh : ((∑ i ∈ u, ‖∑ j ∈ v, F i j‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ v, ∑ k ∈ v, ∑ i ∈ u, F i j * star (F i k) := by
    rw [Complex.ofReal_sum]
    simp_rw [he, star_sum, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _; exact sum_comm
  have hsq : (∑ i ∈ u, ‖∑ j ∈ v, F i j‖ ^ 2) ≤ (v.card : ℝ) * D + (v.card : ℝ) ^ 2 * B := by
    have hr := congrArg norm hh
    rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hr
    rw [hr]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ j ∈ v, ∑ k ∈ v, ((if j = k then D else 0) + B) := by
        apply sum_le_sum; intro j hj
        apply (norm_sum_le _ _).trans
        apply sum_le_sum; intro k hk
        by_cases h : j = k
        · subst k; simp only [ite_true]; exact (diag j hj).trans (le_add_of_nonneg_right hb)
        · simpa [h] using off j hj k hk h
      _ = _ := by simp [sum_add_distrib, sum_ite_eq, sq]; ring
  have step : ‖∑ i ∈ u, A i * ∑ j ∈ v, F i j‖ ≤ ∑ i ∈ u, ‖A i‖ * ‖∑ j ∈ v, F i j‖ := by
    simpa only [norm_mul] using norm_sum_le u (fun i => A i * ∑ j ∈ v, F i j)
  exact (pow_le_pow_left₀ (norm_nonneg _) step 2).trans ((sum_mul_sq_le_sq_mul_sq u _ _).trans
    (mul_le_mul_of_nonneg_left hsq (sum_nonneg fun _ _ => sq_nonneg _)))

/-- A finite integer interval in `(X, X L²]`, possibly empty. -/
structure Strip (X L : ℝ) (s : Finset ℕ) : Prop where
  /-- Interval property. -/
  interval : Set.OrdConnected (s : Set ℕ)
  /-- Product bounds. -/
  bounds : ∀ n ∈ s, X < n ∧ (n : ℝ) ≤ X * L ^ 2

variable {X L h : ℝ} {s : Finset ℕ}

/-- A reciprocal character on the product strip, retaining only
complementary factors `t ≥ d + i`. -/
def entry (s : Finset ℕ) (X h : ℝ) (i d t : ℕ) : ℂ :=
  if d * t ∈ s ∧ d + i ≤ t then (𝐞 (h * X ^ 2 / (d * (t : ℝ))) : ℂ) else 0

private lemma correlation_lt (hs : Strip X L s) {u : Finset ℕ}
    (hu : Set.OrdConnected (u : Set ℕ)) (i : ℕ)
    {D R : ℝ} (hl : 1 ≤ L) (hlr : L ≤ R)
    (hr : 42 ≤ R) (hx : R ^ 34 ≤ X) (hd : 0 < D)
    (hD : D ≤ R * √X) (hh : 1 ≤ h) (hh' : h ≤ R)
    {d e : ℕ} (hd₁ : D ≤ d) (he₂ : (e : ℝ) ≤ 2 * D)
    (hde : d < e) (hg : (e : ℝ) - d ≤ R) :
    ‖∑ t ∈ u, entry s X h i d t * star (entry s X h i e t)‖ ≤ X / D / R := by
  let P (b t : ℕ) := b * t ∈ s ∧ b + i ≤ t
  let v := u.filter fun t => P d t ∧ P e t
  have hv : Set.OrdConnected (v : Set ℕ) := by
    refine ⟨?_⟩
    intro a ha b hb t ht
    rw [mem_coe, mem_filter] at ha hb ⊢
    have aux (k : ℕ) (l : P k a) (r : P k b) : P k t :=
      ⟨hs.interval.out l.1 r.1 ⟨Nat.mul_le_mul_left k ht.1, Nat.mul_le_mul_left k ht.2⟩,
        l.2.trans ht.1⟩
    exact ⟨hu.out ha.1 hb.1 ht, aux d ha.2.1 hb.2.1, aux e ha.2.2 hb.2.2⟩
  have ht (t : ℕ) (ht : t ∈ v) : X < (d : ℝ) * t ∧ (d : ℝ) * t ≤ X * R ^ 2 := by
    have H := hs.bounds _ (mem_filter.mp ht).2.1.1
    rw [Nat.cast_mul] at H
    have hX : 0 ≤ X := le_trans (by positivity) hx
    exact ⟨H.1, H.2.trans (by gcongr)⟩
  refine le_trans (le_of_eq (congrArg norm ?_))
    (packet_correlation hv hr hx hd hD hh hh' hd₁ he₂ hde hg ht)
  rw [show v = u.filter (fun t => P d t ∧ P e t) from rfl, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  unfold P entry
  split_ifs <;> simp_all only [star_zero, zero_mul, mul_zero, and_self, and_true, and_false,
    not_true_eq_false]

private lemma weighted_pair {a b : ℂ} {u : Finset ℕ} {f g : ℕ → ℂ} {B : ℝ}
    (ha : ‖a‖ ≤ L) (hb : ‖b‖ ≤ L) (ht : ‖∑ t ∈ u, f t * star (g t)‖ ≤ B) :
    ‖∑ t ∈ u, (a * f t) * star (b * g t)‖ ≤ L ^ 2 * B := by
  simp_rw [star_mul, show ∀ t, a * f t * (star (g t) * star b) =
    a * star b * (f t * star (g t)) from fun _ => by ring]
  rw [← mul_sum, norm_mul, norm_mul, norm_star, sq]
  have := (norm_nonneg _).trans ha
  have := (norm_nonneg _).trans ht
  gcongr

/-- Cauchy–Schwarz on a short packet of factors in `[D,D+R]` with at most
`R` terms on a strip in `(X,X L²]`. The complementary interval has at most `(X/D)L²` terms. Both
weights are bounded in norm by `L ≥ 2` on their respective sets. Assume `42 ≤ R`, `L ≤ R`,
`R^34 ≤ X`, `R ≤ D ≤ R √X` and `1 ≤ h ≤ R`. For every natural shift `i` the weighted sum of
`entry s X h i d t` over the packet and complementary interval has norm at most `(X/D) L^5 √R`. -/
theorem short_packet (hs : Strip X L s) {u v : Finset ℕ}
    (hu : Set.OrdConnected (u : Set ℕ)) (i : ℕ)
    {D R : ℝ} (hl : 2 ≤ L) (hlr : L ≤ R)
    (hr : 42 ≤ R) (hx : R ^ 34 ≤ X) (hd : R ≤ D)
    (hD : D ≤ R * √X) (hh : 1 ≤ h) (hh' : h ≤ R)
    (hv : ∀ d ∈ v, D ≤ d ∧ (d : ℝ) ≤ D + R)
    (hvc : (v.card : ℝ) ≤ R) (huc : (u.card : ℝ) ≤ X / D * L ^ 2)
    {A B : ℕ → ℂ} (ha : ∀ t ∈ u, ‖A t‖ ≤ L) (hb : ∀ d ∈ v, ‖B d‖ ≤ L) :
    ‖∑ t ∈ u, A t * ∑ d ∈ v, B d * entry s X h i d t‖ ≤ X / D * L ^ 5 * √R := by
  have hl₀ : 0 < L := by linarith
  have hr₀ : 0 < R := by linarith
  have hd₀ := hr₀.trans_le hd
  have hx₀ := lt_of_lt_of_le (by positivity : 0 < R ^ 34) hx
  let Z := X / D
  have hz : 0 < Z := by unfold Z; positivity
  let F (t d : ℕ) := B d * entry s X h i d t
  have diag (d : ℕ) (hmem : d ∈ v) : ‖∑ t ∈ u, F t d * star (F t d)‖ ≤ Z * L ^ 4 := by
    calc
      _ ≤ ∑ _t ∈ u, L ^ 2 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
        rw [norm_mul, norm_star, ← sq]
        unfold F entry
        split
        · rw [norm_mul, Circle.norm_coe, mul_one]
          gcongr
          exact hb d hmem
        · simp [sq_nonneg]
      _ = (u.card : ℝ) * L ^ 2 := by simp
      _ ≤ Z * L ^ 2 * L ^ 2 := by gcongr
      _ = _ := by ring
  have off (d e : ℕ) (h₁ : d ∈ v) (h₂ : e ∈ v) (hlt : d < e) :
      ‖∑ t ∈ u, F t d * star (F t e)‖ ≤ L ^ 2 * (Z / R) := by
    have hd' := (hv d h₁).1
    have he' := (hv e h₂).2
    exact weighted_pair (hb d h₁) (hb e h₂) (correlation_lt hs hu i (by linarith)
      hlr hr hx hd₀ hD hh hh' hd' (by linarith) hlt (by linarith))
  have off' (d : ℕ) (h₁ : d ∈ v) (e : ℕ) (h₂ : e ∈ v) (hne : d ≠ e) :
      ‖∑ t ∈ u, F t d * star (F t e)‖ ≤ L ^ 2 * (Z / R) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact off d e h₁ h₂ hlt
    rw [← norm_star, star_sum]
    simp only [star_mul, star_star]
    exact off e d h₂ h₁ hgt
  have hA : ∑ t ∈ u, ‖A t‖ ^ 2 ≤ Z * L ^ 4 := by
    calc
      _ ≤ ∑ _t ∈ u, L ^ 2 := sum_le_sum fun t ht => by gcongr; exact ha t ht
      _ = (u.card : ℝ) * L ^ 2 := by simp
      _ ≤ Z * L ^ 2 * L ^ 2 := by gcongr
      _ = _ := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  refine (packet_cs u v F A _ _ diag off' (by positivity)).trans ?_
  change _ ≤ (Z * L ^ 5 * √R) ^ 2
  calc
    _ ≤ Z * L ^ 4 * (R * (Z * L ^ 4) + R ^ 2 * (L ^ 2 * (Z / R))) := by gcongr
    _ = Z ^ 2 * R * L ^ 6 * (L ^ 2 + 1) := by field_simp
    _ ≤ Z ^ 2 * R * L ^ 6 * L ^ 4 := by
      have h2 : 2 ≤ L ^ 2 := by nlinarith
      gcongr
      nlinarith [sq_nonneg (L ^ 2 - 2)]
    _ = _ := by rw [mul_pow, Real.sq_sqrt hr₀.le]; ring

end MathlibExt.NumberTheory.QuotientPrimeStrip
