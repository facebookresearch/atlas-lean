/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.WeightGain
import MathlibExt.NumberTheory.GapCover.PrimeBoxSieve
import Mathlib.Tactic

/-!
# Normalization and the exceptional set of primes

An energy bound for every sufficiently large subset of the targets gives
a bound on the number with too little weight. The interval estimate gives
a uniform upper bound on each row after normalization.
-/

open Finset Real Filter
open Nat.SquareInterval (density density_pos)

namespace MathlibExt.NumberTheory.GapCover

noncomputable section

variable {k w R y : ℕ} {P Q : Finset ℕ} {δ G M : ℝ}

/-- Sum over `p ∈ P` and shift indices `j` of the weights at `q - h j * p`, using truncated
natural subtraction. -/
@[expose] public def score (P : Finset ℕ) (h : Fin k → ℕ) (b : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j, b p (q - h j * p)

/-- Nonnegative weights at most `B`, with mass at most one half on
`[1,y]` for every step in `P`. At most a fraction `δ` of `Q` has
score strictly below `T`. -/
public structure WeightedBox (P Q : Finset ℕ) (h : Fin k → ℕ) (y : ℕ)
    (B T δ : ℝ) (b : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ p n, 0 ≤ b p n
  bound : ∀ p n, b p n ≤ B
  row : ∀ p ∈ P, ∑ n ∈ Icc 1 y, b p n ≤ 1 / 2
  bad : (#{q ∈ Q | score P h b q < T} : ℝ) ≤ δ * Q.card

private lemma few_low_scores {h : Fin k → ℕ} {b : ℕ → ℕ → ℝ} {T : ℝ}
    (hδ : 0 < δ) (hl : ∀ A ⊆ Q, δ * Q.card < (A.card : ℝ) →
      (A.card : ℝ) * T ≤ ∑ q ∈ A, score P h b q) :
    (#{q ∈ Q | score P h b q < T} : ℝ) ≤ δ * Q.card := by
  let A := {q ∈ Q | score P h b q < T}
  by_contra! hbad
  have hpos : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) hbad
  have hne := card_pos.mp (show 0 < A.card by exact_mod_cast hpos)
  have ht : ∑ q ∈ A, score P h b q < ∑ _ ∈ A, T :=
    sum_lt_sum_of_nonempty hne (fun q hq => (mem_filter.mp hq).2)
  rw [sum_const, nsmul_eq_mul] at ht
  exact ht.not_ge (hl A (filter_subset _ _) hbad)

variable {L : Type} [Fintype L] {a : L → ℝ} {U : L → gapPrimes w R → Finset (Fin k)}

private lemma normalized (H : GainData w R k a U G M)
    (hδ : 0 < δ) (hy : 0 < y) (hR : 1 < R) (hw : 1 ≤ R * density w)
    (F : ℕ → ℕ → ℝ) (hf : ∀ p n, 0 ≤ F p n) (hbound : ∀ p n, F p n ≤ (R : ℝ) ^ 5)
    (hr : ∀ p ∈ P, ∑ n ∈ Icc 1 y, F p n ≤
      4 * y * density w * mixMass (fun i => i.val) a U ∅)
    (hl : ∀ A ⊆ Q, δ * Q.card < (A.card : ℝ) → ∀ j, M * (A.card * (P.card : ℝ) / 8) ≤
      ∑ q ∈ A, ∑ p ∈ P, F p (q - offsets w k j * p)) :
    ∃ b, WeightedBox P Q (offsets w k) y ((R : ℝ) ^ 6 / y)
      (G * log R * P.card / (64 * y)) δ b := by
  let X := mixMass (fun i => i.val) a U ∅
  have hx : 1 ≤ X := H.ordinary
  have hx' : 0 < X := by linarith
  have hu := density_pos w
  let N := 8 * y * density w * X
  have hn : 0 < N := by unfold N; positivity
  refine ⟨fun p n => F p n / N, fun p n => div_nonneg (hf p n) hn.le, ?_, ?_, ?_⟩
  · intro p n
    apply (div_le_div_of_nonneg_right (hbound _ _) hn.le).trans
    have h : 1 ≤ R * density w * X := one_le_mul_of_one_le_of_one_le hw hx
    have hR' : 0 < R := by omega
    unfold N
    field_simp
    linarith
  · intro p hp
    rw [← sum_div, div_le_iff₀ hn]
    exact (hr p hp).trans_eq (by unfold N X; ring)
  · apply few_low_scores hδ
    intro A hA hsize
    simp only [score, ← sum_div]
    rw [le_div_iff₀ hn]
    simp only [sum_comm (s := P) (t := univ), sum_comm (s := A) (t := univ)]
    have he := sum_le_sum (s := univ) (fun j _ => hl A hA hsize j)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
    refine le_trans ?_ he
    have h := mul_le_mul_of_nonneg_right H.gain (by positivity : 0 ≤ (A.card : ℝ) * P.card / 8)
    unfold N X
    field_simp
    linarith

private lemma normalized_gain (H : GainData w R k a U G M)
    (hs : ShiftData (fun i : gapPrimes w R => i.val) R (offsets w k))
    (hδ : 0 < δ) (hy : 0 < y) (hw : 1 ≤ R * density w)
    (herr : primorial w * (R : ℝ) ^ 9 ≤ y * density w)
    (hP : ∀ p ∈ P, p.Prime ∧ R ^ 2 < p) (hQ : ∀ q ∈ Q, q.Prime ∧ R ^ 2 < q ∧ w < q)
    (hq : ∀ q ∈ Q, ∀ p ∈ P, ∀ j, offsets w k j * p ≤ q)
    (hD : ∀ A ⊆ Q, ∀ D : Finset ℕ, (∀ f ∈ D, w < f ∧ f ≤ R ^ 2) →
      ∑ f ∈ D, (√(exactEnergy f A) * √(exactEnergy f P)) / √f ≤
        δ * Q.card * P.card / 16) :
    ∃ b, WeightedBox P Q (offsets w k) y ((R : ℝ) ^ 6 / y)
      (G * log R * P.card / (64 * y)) δ b := by
  let r := fun p : gapPrimes w R => p.val
  have h (p : gapPrimes w R) := mem_gapPrimes.mp p.property
  let : ∀ i, Fact (r i).Prime := fun i => ⟨(h i).1⟩
  let : NeZero (primorial w) := ⟨primorial_ne_zero _⟩
  have hc (n : ℕ) (hn : n.Prime) (hn' : R ^ 2 < n) (i : gapPrimes w R) : n.Coprime (r i) := by
    refine (Nat.coprime_primes hn (h i).1).mpr (ne_of_gt ?_)
    exact lt_of_le_of_lt ((h i).2.2.trans (Nat.le_self_pow (by decide) R)) hn'
  have hP' := fun p hp => hc p (hP p hp).1 (hP p hp).2
  refine normalized H hδ hy hs.cutoff hw (rowWeight r a U R (primorial w) (offsets w k))
    (fun p n => rowWeight_nonneg ..) ?_ ?_ ?_
  · intro p n
    refine (rowWeight_le hs H.nonneg U (primorial w) p n).trans ?_
    exact (mul_le_mul_of_nonneg_right H.total (by positivity : 0 ≤ (R : ℝ) ^ 4)).trans_eq
      (by ring)
  · intro p hp
    rw [show Icc 1 y = Ico 1 (y + 1) by ext; simp, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    refine (sum_rowWeight_le hs H.nonneg U (primorial w)
      (fun i => (prime_coprime_primorial (h i).1 (h i).2.1).symm) p y (hP' p hp)).trans ?_
    have he := mul_le_mul_of_nonneg_left H.total
      (by positivity : 0 ≤ 2 * (primorial w : ℝ) * (R : ℝ) ^ 8)
    have hu := density_pos w
    have h₁ := mul_le_mul_of_nonneg_left H.ordinary (by positivity : 0 ≤ y * density w)
    rw [← density_eq_totient_div_primorial]
    linarith
  · intro A hA hsize j
    have hu := fun q (hqa : q ∈ A) => hQ q (hA hqa)
    refine le_trans ?_ (le_sum_rowWeight hs H.nonneg U (primorial w) P A j
      (dvd_mul_left _ _) (fun q hqa => prime_coprime_primorial (hu q hqa).1 (hu q hqa).2.2)
      hP' (fun q hqa => hc q (hu q hqa).1 (hu q hqa).2.1)
      (fun q hqa p hp => hq q (hA hqa) p hp j) w (fun i => (h i).2.1)
      _ (by positivity) (hD A hA) (by rw [H.mass]; exact H.cost j))
    rw [H.mass]
    apply mul_le_mul_of_nonneg_left _ H.pos.le
    linarith [mul_le_mul_of_nonneg_right hsize.le (Nat.cast_nonneg (α := ℝ) P.card)]

private lemma density_sqrt {A : Finset ℕ} {x : ℕ} {K z : ℝ} (hK : 0 < K)
    (hz : 0 < z) (hx : (x : ℝ) ≤ K ^ 2 * z * P.card) (hA : A ⊆ P) :
    √(x * (A.card : ℝ) / z) ≤ K * P.card := by
  rw [sqrt_le_iff]
  refine ⟨by positivity, (div_le_iff₀ hz).mpr ?_⟩
  have he : (A.card : ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card hA)
  exact (mul_le_mul hx he (by positivity) (by positivity)).trans_eq (by ring)

private lemma norm_error {R y : ℕ} (hR : 1 < R) (hW : primorial w ≤ R)
    (hw : 1 ≤ R * density w) (hy : R ^ 11 ≤ y) :
    primorial w * (R : ℝ) ^ 9 ≤ y * density w := by
  have hu := density_pos w
  calc
    _ ≤ (R : ℝ) * (R : ℝ) ^ 9 := by gcongr
    _ ≤ (R : ℝ) ^ 11 * density w := by
      linarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (R : ℝ) ^ 10)]
    _ ≤ _ := by gcongr; exact_mod_cast hy

/-- Let the desired gain `G`, exceptional fraction `δ` and density parameter
`K` be positive. There exist fixed positive `k,w` such that for all sufficiently
large `R`, the following holds. Take prime samples `P ⊆ (R²,x]` and
`Q ⊆ (max w R²,y]` with `x,y ≥ R¹¹`, `x + 1 ≤ K² log (R² + 1) |P|` and
`y + 1 ≤ K² log (R² + 1) |Q|`. If each target is at least every primorial offset
`offsets w k j` times every step, there exist nonnegative weights at most `R⁶/y`
with row masses on `[1,y]` at most one half for each step in `P` and scores
at least `G log R |P| / (64 y)` outside at most the fraction `δ` of `Q`. -/
public theorem weighted_box {K : ℝ} (hG : 0 < G) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ k w : ℕ, 0 < k ∧ 0 < w ∧ ∀ᶠ R : ℕ in atTop, ∀ (x y : ℕ) (P Q : Finset ℕ),
      R ^ 11 ≤ x → R ^ 11 ≤ y →
      (∀ p ∈ P, p.Prime ∧ R ^ 2 < p ∧ p ≤ x) →
      (∀ q ∈ Q, q.Prime ∧ R ^ 2 < q ∧ w < q ∧ q ≤ y) →
      ((x : ℝ) + 1 ≤ K ^ 2 * log ((R : ℝ) ^ 2 + 1) * P.card) →
      ((y : ℝ) + 1 ≤ K ^ 2 * log ((R : ℝ) ^ 2 + 1) * Q.card) →
      (∀ q ∈ Q, ∀ p ∈ P, ∀ j, offsets w k j * p ≤ q) →
      ∃ b, WeightedBox P Q (offsets w k) y ((R : ℝ) ^ 6 / y)
        (G * log R * P.card / (64 * y)) δ b := by
  obtain ⟨m, k, _, hk, hgain⟩ := weight_gain hG
  obtain ⟨z, hz⟩ := ratio_energy_tail (δ / (16 * K ^ 2)) (by positivity)
  obtain ⟨w, hw, hwz, hw'⟩ := (hgain.and ((eventually_ge_atTop z).and
    (eventually_gt_atTop 0))).exists
  refine ⟨k, w, hk, hw', ?_⟩
  have hu := density_pos w
  filter_upwards [hw, eventually_ge_atTop (primorial w), eventually_ge_atTop 6,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1 / density w))] with R hs hW hR hR' x y P Q hx hy hp hq hP hQ hh
  obtain ⟨hs, U, M, H⟩ := hs
  have h₀ := hs.cutoff
  have h₁ : 0 < R := by omega
  have h₂ := (div_le_iff₀ hu).mp hR'
  refine normalized_gain H hs hδ (lt_of_lt_of_le (by positivity) hy) h₂
    (norm_error h₀ hW h₂ hy) (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩)
    (fun q h => ⟨(hq q h).1, (hq q h).2.1, (hq q h).2.2.1⟩) hh ?_
  intro A hA D hD
  have hr : (R ^ 2) ^ 4 ≤ R ^ 11 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right h₁ (by decide)
  have hz' : 6 ≤ R ^ 2 := hR.trans (Nat.le_self_pow (by decide) R)
  have he := hz (R ^ 2) (x + 1) (y + 1) D P A hz' ((hr.trans hx).trans (Nat.le_succ _))
    ((hr.trans hy).trans (Nat.le_succ _)) (fun f hf => ⟨hwz.trans_lt (hD f hf).1, (hD f hf).2⟩)
    (fun p h => mem_range.mpr (Nat.lt_succ_of_le (hp p h).2.2))
    (fun q h => mem_range.mpr (Nat.lt_succ_of_le (hq q (hA h)).2.2.2))
    (fun p h => ⟨(hp p h).1, (hp p h).2.1⟩)
    (fun q h => ⟨(hq q (hA h)).1, (hq q (hA h)).2.1⟩)
  have hl : 0 < log ((R : ℝ) ^ 2 + 1) := log_pos (by simp only [lt_add_iff_pos_left]; positivity)
  have ht := density_sqrt (x := x + 1) hK hl (by simpa using hP) (Subset.refl P)
  have ht' := density_sqrt (x := y + 1) hK hl (by simpa using hQ) hA
  rw [Nat.cast_pow] at he
  exact he.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) ht'
    (by positivity) (by positivity)).trans_eq (by field_simp))

end

end MathlibExt.NumberTheory.GapCover
