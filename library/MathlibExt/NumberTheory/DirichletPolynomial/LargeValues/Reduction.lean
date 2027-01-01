/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.LittleO
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Statements
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ExpSumMomentsAux
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Weight

/-!
# Reduction of the Guth–Maynard large values estimate to the key proposition

This file carries out the reduction of Section 3 of
[Guth and Maynard, *New large value estimates for Dirichlet polynomials* (§3)][guth2024largevalues].
It proves two implications.

* The key proposition, which bounds $N^{6\varepsilon/5}$-separated sets in an interval of
  length $N^{6/5}$, implies the smoothed large values estimate in the middle range
  $\sigma \in [7/10, 8/10]$: pass to a $T^{\eta}$-separated subset, which costs a factor
  $2T^{\eta} + 1$, and cut $[T_0, T_0 + T]$ into at most $T/N^{6/5} + 1$ intervals of length
  $N^{6/5}$.
* The mean value theorem, the Montgomery–Halász–Huxley estimate and the smoothed estimate
  imply the large values estimate
  $R \le T^{o(1)} (N^2 V^{-2} + N^{18/5} V^{-4} + T N^{12/5} V^{-4})$. The mean value theorem
  covers $T \le 2N$ and $V \le 4N^{7/10}$, the Huxley estimate covers $V \ge N^{4/5}$, and in
  the remaining range the polynomial splits into two pieces on each of which the smooth
  weight at a suitable scale equals $1$. Bounded $N$ is covered by the trivial bound
  $R \le T + 1$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex

-- The bound of the large values estimate, with the negative powers of $V$ written as quotients.
private theorem bound_eq (N : ℕ) (V T : ℝ) :
    (N : ℝ) ^ 2 * V ^ (- 2 : ℤ) + (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (- 4 : ℤ) +
        T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (- 4 : ℤ) =
      (N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 +
        T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4 := by
  simp only [zpow_neg, zpow_ofNat, div_eq_mul_inv]

/-! ### Separated sets -/

private theorem separated_mono {W U : Finset ℝ} {δ δ' : ℝ} (hW : Separated W δ) (hU : U ⊆ W)
    (hδ : δ' ≤ δ) : Separated U δ' :=
  fun s hs t ht hst => hδ.trans (hW s (hU hs) t (hU ht) hst)

-- Sparsification: a $1$-separated set $W$ contains an $L$-separated subset $W'$ with
-- $|W| \le (2L + 1)|W'|$. Take $W'$ of maximal size; every point of $W$ lies within $L$ of
-- $W'$, and each point of $W'$ has at most $2L + 1$ points of $W$ that close.
private theorem exists_separated_subset {W : Finset ℝ} (hsep : Separated W 1) {L : ℝ}
    (hL : 0 < L) : ∃ W' ⊆ W, Separated W' L ∧ (W.card : ℝ) ≤ (2 * L + 1) * W'.card := by
  classical
  obtain ⟨W', hW'mem, hmax⟩ := Finset.exists_max_image
    (W.powerset.filter fun U => Separated U L) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [Separated]⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hW'mem
  obtain ⟨hW'W, hW'sep⟩ := hW'mem
  refine ⟨W', hW'W, hW'sep, ?_⟩
  have hnear : ∀ w ∈ W, ∃ w' ∈ W', |w - w'| < L := by
    intro w hw
    by_contra hcon
    push Not at hcon
    have hwn : w ∉ W' := fun hw' => by
      have := hcon w hw'
      rw [sub_self, abs_zero] at this
      linarith
    have hins : insert w W' ∈ W.powerset.filter fun U => Separated U L := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hw hW'W, ?_⟩
      intro s hs t ht hst
      rw [Finset.mem_insert] at hs ht
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · exact absurd rfl hst
      · exact hcon t ht
      · rw [abs_sub_comm]
        exact hcon s hs
      · exact hW'sep s hs t ht hst
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hwn] at this
    omega
  have hsub : W ⊆ W'.biUnion fun w' => W.filter fun w => |w - w'| < L := by
    intro w hw
    obtain ⟨w', hw', hd⟩ := hnear w hw
    exact Finset.mem_biUnion.2 ⟨w', hw', Finset.mem_filter.2 ⟨hw, hd⟩⟩
  have h1 : (W.card : ℝ) ≤ ∑ w' ∈ W', ((W.filter fun w => |w - w'| < L).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine h1.trans ?_
  calc ∑ w' ∈ W', ((W.filter fun w => |w - w'| < L).card : ℝ)
      ≤ W'.card • (2 * L + 1) := by
        refine Finset.sum_le_card_nsmul _ _ _ fun w' _ => ?_
        have := card_le_add_one_of_separated (a := w' - L) (L := 2 * L) (by linarith)
          (fun w hw => by
            have hd := (Finset.mem_filter.1 hw).2
            rw [abs_lt] at hd
            constructor <;> linarith)
          (separated_mono hsep (Finset.filter_subset (fun w => |w - w'| < L) W) le_rfl)
        exact this
    _ = (2 * L + 1) * W'.card := by rw [nsmul_eq_mul, mul_comm]

-- Cutting: a set in $[T_0, T_0 + T]$ whose parts in intervals of length $L$ have at most $B$
-- points has at most $(T/L + 1) B$ points.
private theorem card_le_of_pieces {W : Finset ℝ} {T₀ T L B : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T))
    (hB : ∀ U ⊆ W, ∀ s, (∀ t ∈ U, t ∈ Set.Icc s (s + L)) → (U.card : ℝ) ≤ B) :
    (W.card : ℝ) ≤ (T / L + 1) * B := by
  classical
  have hB0 : 0 ≤ B := by simpa using hB ∅ (Finset.empty_subset _) 0 (by simp)
  set piece : ℕ → Finset ℝ := fun k =>
    W.filter fun t => t ∈ Set.Icc (T₀ + k * L) (T₀ + k * L + L) with hpiece
  have hsub : W ⊆ (Finset.range (⌊T / L⌋₊ + 1)).biUnion piece := by
    intro t ht
    obtain ⟨h1, h2⟩ := hW t ht
    have hx : 0 ≤ (t - T₀) / L := div_nonneg (by linarith) hL.le
    have hk1 : (⌊(t - T₀) / L⌋₊ : ℝ) ≤ (t - T₀) / L := Nat.floor_le hx
    have hk2 : (t - T₀) / L < ⌊(t - T₀) / L⌋₊ + 1 := Nat.lt_floor_add_one _
    refine Finset.mem_biUnion.2 ⟨⌊(t - T₀) / L⌋₊, ?_, Finset.mem_filter.2 ⟨ht, ?_, ?_⟩⟩
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hL.le)))
    · rw [le_div_iff₀ hL] at hk1
      linarith
    · rw [div_lt_iff₀ hL] at hk2
      linarith
  calc (W.card : ℝ) ≤ ∑ k ∈ Finset.range (⌊T / L⌋₊ + 1), ((piece k).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (⌊T / L⌋₊ + 1), B :=
        Finset.sum_le_sum fun k _ =>
          hB _ (Finset.filter_subset _ _) _ fun t ht => (Finset.mem_filter.1 ht).2
    _ = ((⌊T / L⌋₊ + 1 : ℕ) : ℝ) * B := by simp
    _ ≤ (T / L + 1) * B := by
        gcongr
        push_cast
        linarith [Nat.floor_le (div_nonneg hT hL.le)]

/-! ### From the key proposition to the smoothed estimate -/

/-- **Smoothed large values estimate from the key proposition.** Assume the key proposition
of Guth–Maynard: for $\varepsilon, \delta > 0$, a $1$-bounded sequence $(a_n)$ and
$\sigma \in [7/10, 8/10]$, an $N^{6\varepsilon/5}$-separated set of points in an interval of
length $N^{6/5}$ at which the smoothed polynomial $D_N$ has size at least $N^{\sigma}$ has at
most $C N^{6/5} N^{(12 - 20\sigma)/5 + \delta}$ elements. Then for every $\varepsilon > 0$
there is $C$ such that, for $\sigma \in [7/10, 8/10]$, $1 \le N \le T$ and a sequence $(a_n)$
with $|a_n| \le 1$, every $1$-separated finite set $W$ in an interval of length $T$ on which
$|D_N| \ge N^{\sigma}$ satisfies
$|W| \le C T^{\varepsilon} (N^{18/5 - 4\sigma} + T N^{12/5 - 4\sigma})$. -/
public theorem smoothedBound_of_keyPropBound (h : KeyPropBound) : SmoothedBound := by
  intro ε hε
  obtain ⟨C, hC⟩ := h (5 * (ε / 2) / 6) (by positivity) (ε / 2) (by positivity)
  refine ⟨6 * max C 0, fun N a σ T₀ T W hN hNT hσ ha hW hsep hlarge => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hC' : 0 ≤ max C 0 := le_max_right _ _
  set L := T ^ (ε / 2) with hL
  have hL1 : 1 ≤ L := Real.one_le_rpow hT1 (by positivity)
  set X := (N : ℝ) ^ ((18 : ℝ) / 5 - 4 * σ) with hX
  set Y := (N : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ) with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  obtain ⟨W', hW'W, hW'sep, hcard⟩ := exists_separated_subset hsep (by linarith : 0 < L)
  -- The key proposition bounds every part of $W'$ in an interval of length $N^{6/5}$.
  have hkey : ∀ U ⊆ W', ∀ s, (∀ t ∈ U, t ∈ Set.Icc s (s + (N : ℝ) ^ ((6 : ℝ) / 5))) →
      (U.card : ℝ) ≤ max C 0 * X * L := by
    intro U hU s hUs
    have hNL : (N : ℝ) ^ (ε / 2) ≤ L := Real.rpow_le_rpow hN0.le hNT (by positivity)
    have hsepU : Separated U ((N : ℝ) ^ (6 * (5 * (ε / 2) / 6) / 5)) := by
      refine separated_mono hW'sep hU ?_
      rw [show 6 * (5 * (ε / 2) / 6) / 5 = ε / 2 by ring]
      exact hNL
    have hb := hC N a σ s U hN hσ ha hUs hsepU fun t ht => hlarge t (hW'W (hU ht))
    have hexp : (N : ℝ) ^ ((6 : ℝ) / 5) * (N : ℝ) ^ ((12 - 20 * σ) / 5 + ε / 2) =
        X * (N : ℝ) ^ (ε / 2) := by
      rw [hX, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
      congr 1
      ring
    calc (U.card : ℝ)
        ≤ C * (N : ℝ) ^ ((6 : ℝ) / 5) * (N : ℝ) ^ ((12 - 20 * σ) / 5 + ε / 2) := hb
      _ ≤ max C 0 * ((N : ℝ) ^ ((6 : ℝ) / 5) * (N : ℝ) ^ ((12 - 20 * σ) / 5 + ε / 2)) := by
        rw [← mul_assoc]
        gcongr
        exact le_max_left _ _
      _ = max C 0 * X * (N : ℝ) ^ (ε / 2) := by rw [hexp, mul_assoc]
      _ ≤ max C 0 * X * L := by gcongr
  -- Hence $|W'| \le 2 \max(C, 0) L (X + T Y)$.
  have hW' : (W'.card : ℝ) ≤ 2 * max C 0 * L * (X + T * Y) := by
    rcases le_or_gt T ((N : ℝ) ^ ((6 : ℝ) / 5)) with hTN | hTN
    · have h1 := hkey W' le_rfl T₀ fun t ht =>
        ⟨(hW t (hW'W ht)).1, (hW t (hW'W ht)).2.trans (by linarith)⟩
      have h2 : 0 ≤ max C 0 * L * (T * Y) := by positivity
      have h3 : 0 ≤ max C 0 * X * L := by positivity
      nlinarith
    · have hP : (0 : ℝ) < (N : ℝ) ^ ((6 : ℝ) / 5) := by positivity
      have h1 := card_le_of_pieces hT0.le hP (fun t ht => hW t (hW'W ht)) hkey
      have hXY : X = (N : ℝ) ^ ((6 : ℝ) / 5) * Y := by
        rw [hX, hY, ← Real.rpow_add hN0]
        congr 1
        ring
      have h2 : T / (N : ℝ) ^ ((6 : ℝ) / 5) + 1 ≤ 2 * (T / (N : ℝ) ^ ((6 : ℝ) / 5)) := by
        have : 1 ≤ T / (N : ℝ) ^ ((6 : ℝ) / 5) := by
          rw [le_div_iff₀ hP]
          linarith
        linarith
      calc (W'.card : ℝ) ≤ (T / (N : ℝ) ^ ((6 : ℝ) / 5) + 1) * (max C 0 * X * L) := h1
        _ ≤ 2 * (T / (N : ℝ) ^ ((6 : ℝ) / 5)) * (max C 0 * X * L) := by
          gcongr
        _ = 2 * max C 0 * L * (T * Y) := by
          rw [hXY]
          field_simp
        _ ≤ 2 * max C 0 * L * (X + T * Y) := by
          gcongr
          linarith
  -- Combine: $|W| \le (2L + 1)|W'| \le 3L|W'|$ and $L^2 = T^{\varepsilon}$.
  have hLL : L * L = T ^ ε := by
    rw [hL, ← Real.rpow_add hT0]
    congr 1
    ring
  calc (W.card : ℝ) ≤ (2 * L + 1) * W'.card := hcard
    _ ≤ (3 * L) * (2 * max C 0 * L * (X + T * Y)) := by
      gcongr
      linarith
    _ = 6 * max C 0 * (L * L) * (X + T * Y) := by ring
    _ = 6 * max C 0 * T ^ ε * (X + T * Y) := by rw [hLL]

/-! ### Elementary facts about Dirichlet polynomials -/

-- The Dirichlet polynomial $\sum_{N \le n \le 2N} b_n n^{it}$.
private def dpoly (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)

-- The coefficients $b_n 1_{n \in P}$.
private def pieceCoeff (P : Finset ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ P then b n else 0

private theorem norm_pieceCoeff_le {P : Finset ℕ} {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (n : ℕ) :
    ‖pieceCoeff P b n‖ ≤ 1 := by
  unfold pieceCoeff
  split_ifs
  · exact hb n
  · simp

private theorem norm_natCast_cpow_I_mul {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (I * t)‖ = 1 := by
  rw [norm_natCast_cpow_of_pos hn]
  simp

private theorem card_Icc_two_mul (N : ℕ) : ((Finset.Icc N (2 * N)).card : ℝ) = N + 1 := by
  rw [Nat.card_Icc, show 2 * N + 1 - N = N + 1 by omega]
  push_cast
  ring

-- A Dirichlet polynomial with $1$-bounded coefficients has size at most $N + 1$.
private theorem norm_dpoly_le {N : ℕ} (hN : 1 ≤ N) {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1)
    (t : ℝ) : ‖dpoly N b t‖ ≤ N + 1 := by
  calc ‖dpoly N b t‖ ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖b n * (n : ℂ) ^ (I * t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc N (2 * N), (1 : ℝ) := Finset.sum_le_sum fun n hn => by
        have : 0 < n := by have := (Finset.mem_Icc.1 hn).1; omega
        rw [norm_mul, norm_natCast_cpow_I_mul this, mul_one]
        exact hb n
    _ = N + 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_two_mul]

-- On a set $P$ of $n$ with $6M/5 \le n \le 9M/5$ the weight $w(n/M)$ equals $1$, so the
-- smoothed polynomial at scale $M$ with coefficients $b_n 1_{n \in P}$ is the sum over $P$.
private theorem smoothedPoly_pieceCoeff {M : ℕ} (hM : 0 < M) (b : ℕ → ℂ) {P : Finset ℕ}
    (hP : ∀ n ∈ P, 6 * M ≤ 5 * n ∧ 5 * n ≤ 9 * M) (t : ℝ) :
    smoothedPoly M (pieceCoeff P b) t = ∑ n ∈ P, b n * (n : ℂ) ^ (I * t) := by
  have hsub : P ⊆ Finset.Icc M (2 * M) := fun n hn => by
    obtain ⟨h1, h2⟩ := hP n hn
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  rw [smoothedPoly, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := hP n hn
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have h1' : (6 : ℝ) * M ≤ 5 * n := by exact_mod_cast h1
    have h2' : (5 : ℝ) * n ≤ 9 * M := by exact_mod_cast h2
    have hw : weight ((n : ℝ) / M) = 1 := by
      refine weight_eq_one ⟨?_, ?_⟩
      · rw [le_div_iff₀ hM']
        linarith
      · rw [div_le_iff₀ hM']
        linarith
    simp [pieceCoeff, hn, hw]
  · intro n _ hn
    simp [pieceCoeff, hn]

private theorem rpow_sq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [mul_comm, Real.rpow_mul hx, Real.rpow_two]

/-! ### The cases of the large values estimate -/

-- The mean value theorem at $1$-separated points: $|W| V^2 \le C (T + N)(N + 1)$.
private theorem meanValue_card (hMV : MeanValueBound) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (b : ℕ → ℂ) (V T : ℝ) (W : Finset ℝ), 1 ≤ N → 1 ≤ T → (∀ n, ‖b n‖ ≤ 1) →
      (∀ t ∈ W, t ∈ Set.Icc 0 T) → Separated W 1 → (∀ t ∈ W, V ≤ ‖dpoly N b t‖) → 0 ≤ V →
      (W.card : ℝ) * V ^ 2 ≤ C * (T + N) * (N + 1) := by
  obtain ⟨C, hC⟩ := hMV
  refine ⟨max C 0, le_max_right _ _, fun N b V T W hN hT hb hW hsep hlarge hV => ?_⟩
  have h := hC N b 0 T W hN hT (by simpa using hW) hsep
  have hsq : ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ^ 2 ≤ N + 1 := by
    calc ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ^ 2 ≤ ∑ n ∈ Finset.Icc N (2 * N), (1 : ℝ) :=
          Finset.sum_le_sum fun n _ => pow_le_one₀ (norm_nonneg _) (hb n)
      _ = N + 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Icc_two_mul]
  have hsq0 : 0 ≤ ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hlow : (W.card : ℝ) * V ^ 2 ≤
      ∑ t ∈ W, ‖∑ n ∈ Finset.Icc N (2 * N), b n * (n : ℂ) ^ (I * t)‖ ^ 2 := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun t ht => pow_le_pow_left₀ hV (hlarge t ht) 2
  have hTN : 0 ≤ T + N := by positivity
  calc (W.card : ℝ) * V ^ 2
      ≤ C * (T + N) * ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ^ 2 := hlow.trans h
    _ ≤ max C 0 * (T + N) * ∑ n ∈ Finset.Icc N (2 * N), ‖b n‖ ^ 2 := by
      gcongr
      exact le_max_left _ _
    _ ≤ max C 0 * (T + N) * (N + 1) := by gcongr

-- The Huxley estimate when $V \ge N^{4/5}$: then $T N^4 V^{-6} \le T N^{12/5} V^{-4}$.
private theorem huxley_card (hH : HuxleyBound) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ → ℂ) (N : ℕ) (V T : ℝ) (W : Finset ℝ), (∀ n, ‖b n‖ ≤ 1) → 1 ≤ N →
      (N : ℝ) ≤ T → (N : ℝ) ^ (4 / 5 : ℝ) ≤ V →
      (∀ t ∈ W, t ∈ Set.Icc 0 T) → Separated W 1 → (∀ t ∈ W, V ≤ ‖dpoly N b t‖) →
      (W.card : ℝ) ≤ C * T ^ ε * ((N : ℝ) ^ 2 / V ^ 2 + T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4) := by
  obtain ⟨C, hC⟩ := hH ε hε
  refine ⟨max C 0, le_max_right _ _, fun b N V T W hb hN hNT hV hW hsep hlarge => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hT0 : 0 < T := lt_of_lt_of_le hN0 hNT
  have h := hC N b V T W hN hNT hV0 hb hW hsep hlarge
  have h85 : (N : ℝ) ^ (8 / 5 : ℝ) ≤ V ^ 2 := by
    calc (N : ℝ) ^ (8 / 5 : ℝ) = ((N : ℝ) ^ (4 / 5 : ℝ)) ^ 2 := by
          rw [rpow_sq hN0.le]
          norm_num
      _ ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) hV 2
  have h4 : (N : ℝ) ^ 4 = (N : ℝ) ^ (12 / 5 : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_add hN0]
    norm_num
  have hkey : T * (N : ℝ) ^ 4 * V ^ (-6 : ℤ) ≤ T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4 := by
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      h4]
    calc T * ((N : ℝ) ^ (12 / 5 : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ)) * V ^ 4
        = (T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ 4) * (N : ℝ) ^ (8 / 5 : ℝ) := by ring
      _ ≤ (T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ 4) * V ^ 2 := by gcongr
      _ = T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ 6 := by ring
  have hkey2 : (N : ℝ) ^ 2 * V ^ (-2 : ℤ) = (N : ℝ) ^ 2 / V ^ 2 := by
    rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hpos : 0 ≤ (N : ℝ) ^ 2 * V ^ (-2 : ℤ) + T * (N : ℝ) ^ 4 * V ^ (-6 : ℤ) := by
    positivity
  calc (W.card : ℝ)
      ≤ C * T ^ ε * ((N : ℝ) ^ 2 * V ^ (-2 : ℤ) + T * (N : ℝ) ^ 4 * V ^ (-6 : ℤ)) := h
    _ ≤ max C 0 * T ^ ε * ((N : ℝ) ^ 2 * V ^ (-2 : ℤ) + T * (N : ℝ) ^ 4 * V ^ (-6 : ℤ)) := by
      gcongr
      exact le_max_left _ _
    _ ≤ max C 0 * T ^ ε * ((N : ℝ) ^ 2 / V ^ 2 + T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4) := by
      rw [hkey2]
      gcongr

-- The middle range $4 N^{7/10} \le V \le N^{4/5}$, $2N < T$, $N \ge 17$: split $[N, 2N]$ at
-- $9M_1/5$ with $M_1 = \lfloor 5N/6 \rfloor$, and use the scales $M_1$ and
-- $M_2 = \lceil 10N/9 \rceil$, on whose pieces the smooth weight equals $1$.
private theorem middle_card (hS : SmoothedBound) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : ℕ → ℂ) (N : ℕ) (V T : ℝ) (W : Finset ℝ), (∀ n, ‖b n‖ ≤ 1) → 17 ≤ N →
      2 * (N : ℝ) < T → 4 * (N : ℝ) ^ (7 / 10 : ℝ) ≤ V → V ≤ (N : ℝ) ^ (4 / 5 : ℝ) →
      (∀ t ∈ W, t ∈ Set.Icc 0 T) → Separated W 1 → (∀ t ∈ W, V ≤ ‖dpoly N b t‖) →
      (W.card : ℝ) ≤ C * T ^ ε *
        ((N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 + T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4) := by
  classical
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨512 * max C 0, by positivity,
    fun b N V T W hb hN hNT hV1 hV2 hW hsep hlarge => ?_⟩
  have hN0 : (0 : ℝ) < N := by
    have : (17 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hT0 : 0 < T := by linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  set B := (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 + T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4 with hB
  -- A piece at a scale $M \asymp N$ on which $|D_M| \ge V/2$.
  have hpiece : ∀ (M : ℕ) (P : Finset ℕ), N ≤ 2 * M → M ≤ 2 * N → ∀ U ⊆ W,
      (∀ t ∈ U, V / 2 ≤ ‖smoothedPoly M (pieceCoeff P b) t‖) →
      (U.card : ℝ) ≤ 256 * max C 0 * T ^ ε * B := by
    intro M P hM1 hM2 U hUW hU
    have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast (show 9 ≤ M by omega)
    have hM0 : (0 : ℝ) < M := by linarith
    have hMge : (N : ℝ) / 2 ≤ M := by
      have : (N : ℝ) ≤ 2 * M := by exact_mod_cast hM1
      linarith
    have hMle : (M : ℝ) ≤ 2 * N := by exact_mod_cast hM2
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    set σ := Real.log (V / 2) / Real.log M with hσ
    have hMσ : (M : ℝ) ^ σ = V / 2 := by
      rw [Real.rpow_def_of_pos hM0, hσ, mul_div_cancel₀ _ hlogM.ne',
        Real.exp_log (by positivity)]
    have h2a : (2 : ℝ) ^ (7 / 10 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (7 / 10 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h2b : (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (4 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hlow : (M : ℝ) ^ (7 / 10 : ℝ) ≤ V / 2 := by
      calc (M : ℝ) ^ (7 / 10 : ℝ) ≤ (2 * N) ^ (7 / 10 : ℝ) :=
            Real.rpow_le_rpow hM0.le hMle (by norm_num)
        _ = 2 ^ (7 / 10 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ) := Real.mul_rpow (by norm_num) hN0.le
        _ ≤ 2 * (N : ℝ) ^ (7 / 10 : ℝ) := by gcongr
        _ ≤ V / 2 := by linarith
    have hup : V / 2 ≤ (M : ℝ) ^ (4 / 5 : ℝ) := by
      calc V / 2 ≤ (N : ℝ) ^ (4 / 5 : ℝ) / 2 := by linarith
        _ ≤ (N : ℝ) ^ (4 / 5 : ℝ) / 2 ^ (4 / 5 : ℝ) := by gcongr
        _ = ((N : ℝ) / 2) ^ (4 / 5 : ℝ) := (Real.div_rpow hN0.le (by norm_num) _).symm
        _ ≤ (M : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hMge (by norm_num)
    have hσmem : σ ∈ Set.Icc (7 / 10 : ℝ) (8 / 10) := by
      constructor
      · rw [hσ, le_div_iff₀ hlogM, ← Real.log_rpow hM0]
        exact Real.log_le_log (by positivity) hlow
      · rw [hσ, div_le_iff₀ hlogM, show (8 / 10 : ℝ) = 4 / 5 by norm_num, ← Real.log_rpow hM0]
        exact Real.log_le_log (by positivity) hup
    have h := hC M (pieceCoeff P b) σ 0 T U (by omega) (by linarith) hσmem
      (norm_pieceCoeff_le hb) (fun t ht => by simpa using hW t (hUW ht))
      (separated_mono hsep hUW le_rfl) (fun t ht => by rw [hMσ]; exact hU t ht)
    -- $M^{x - 4\sigma} = M^x (V/2)^{-4} \le 256 N^x V^{-4}$ for $0 \le x \le 4$.
    have hconv : ∀ x : ℝ, 0 ≤ x → x ≤ 4 → (M : ℝ) ^ (x - 4 * σ) ≤ 256 * (N : ℝ) ^ x / V ^ 4 := by
      intro x hx0 hx4
      have hpow : (M : ℝ) ^ (4 * σ) = V ^ 4 / 16 := by
        rw [show 4 * σ = σ * (4 : ℕ) by push_cast; ring, Real.rpow_mul hM0.le, hMσ,
          Real.rpow_natCast]
        ring
      have hMx : (M : ℝ) ^ x ≤ 16 * (N : ℝ) ^ x := by
        calc (M : ℝ) ^ x ≤ (2 * N) ^ x := Real.rpow_le_rpow hM0.le hMle hx0
          _ = 2 ^ x * (N : ℝ) ^ x := Real.mul_rpow (by norm_num) hN0.le
          _ ≤ 2 ^ (4 : ℝ) * (N : ℝ) ^ x :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx4)
              (by positivity)
          _ = 16 * (N : ℝ) ^ x := by norm_num
      rw [Real.rpow_sub hM0, hpow, div_div_eq_mul_div, mul_comm _ (16 : ℝ)]
      calc 16 * (M : ℝ) ^ x / V ^ 4 ≤ 16 * (16 * (N : ℝ) ^ x) / V ^ 4 := by gcongr
        _ = 256 * (N : ℝ) ^ x / V ^ 4 := by ring
    have hx1 := hconv (18 / 5) (by norm_num) (by norm_num)
    have hx2 := hconv (12 / 5) (by norm_num) (by norm_num)
    have hTε : 0 ≤ T ^ ε := by positivity
    have hS0 : 0 ≤ (M : ℝ) ^ ((18 : ℝ) / 5 - 4 * σ) + T * (M : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ) := by
      positivity
    calc (U.card : ℝ)
        ≤ C * T ^ ε * ((M : ℝ) ^ ((18 : ℝ) / 5 - 4 * σ) +
            T * (M : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ)) := h
      _ ≤ max C 0 * T ^ ε * ((M : ℝ) ^ ((18 : ℝ) / 5 - 4 * σ) +
            T * (M : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ)) := by
        gcongr
        exact le_max_left _ _
      _ ≤ max C 0 * T ^ ε * (256 * (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 +
            T * (256 * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4)) := by
        gcongr
      _ = 256 * max C 0 * T ^ ε * B := by
        rw [hB]
        ring
  -- The two pieces.
  set M₁ := 5 * N / 6 with hM₁
  set M₂ := (10 * N + 8) / 9 with hM₂
  set P₁ := (Finset.Icc N (2 * N)).filter fun n => 5 * n ≤ 9 * M₁ with hP₁
  set P₂ := (Finset.Icc N (2 * N)).filter fun n => ¬ 5 * n ≤ 9 * M₁ with hP₂
  have hP₁' : ∀ n ∈ P₁, 6 * M₁ ≤ 5 * n ∧ 5 * n ≤ 9 * M₁ := by
    intro n hn
    simp only [hP₁, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  have hP₂' : ∀ n ∈ P₂, 6 * M₂ ≤ 5 * n ∧ 5 * n ≤ 9 * M₂ := by
    intro n hn
    simp only [hP₂, Finset.mem_filter, Finset.mem_Icc] at hn
    omega
  set U₁ := W.filter fun t => V / 2 ≤ ‖smoothedPoly M₁ (pieceCoeff P₁ b) t‖ with hU₁
  set U₂ := W.filter fun t => V / 2 ≤ ‖smoothedPoly M₂ (pieceCoeff P₂ b) t‖ with hU₂
  have hcov : W ⊆ U₁ ∪ U₂ := by
    intro t ht
    have hsplit : dpoly N b t = smoothedPoly M₁ (pieceCoeff P₁ b) t +
        smoothedPoly M₂ (pieceCoeff P₂ b) t := by
      rw [smoothedPoly_pieceCoeff (by omega) b hP₁', smoothedPoly_pieceCoeff (by omega) b hP₂',
        hP₁, hP₂, Finset.sum_filter_add_sum_filter_not]
      rfl
    have h := (hlarge t ht).trans (hsplit ▸ norm_add_le _ _)
    rw [Finset.mem_union, hU₁, hU₂, Finset.mem_filter, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    linarith [hcon.1 ht, hcon.2 ht]
  have h1 := hpiece M₁ P₁ (by omega) (by omega) U₁ (Finset.filter_subset _ _)
    fun t ht => (Finset.mem_filter.1 ht).2
  have h2 := hpiece M₂ P₂ (by omega) (by omega) U₂ (Finset.filter_subset _ _)
    fun t ht => (Finset.mem_filter.1 ht).2
  calc (W.card : ℝ) ≤ ((U₁ ∪ U₂).card : ℝ) := by exact_mod_cast Finset.card_le_card hcov
    _ ≤ (U₁.card : ℝ) + U₂.card := by exact_mod_cast Finset.card_union_le _ _
    _ ≤ 256 * max C 0 * T ^ ε * B + 256 * max C 0 * T ^ ε * B := add_le_add h1 h2
    _ = 512 * max C 0 * T ^ ε * B := by ring

-- For every $\varepsilon > 0$, $|W| \le K T^{\varepsilon} (N^2 V^{-2} + N^{18/5} V^{-4} +
-- T N^{12/5} V^{-4})$ for every $1$-separated $W \subseteq [0, T]$ of large values.
private theorem card_le_main (hMV : MeanValueBound) (hH : HuxleyBound) (hS : SmoothedBound)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ T > (1 : ℝ), ∀ (b : ℕ → ℂ), (∀ n, ‖b n‖ ≤ 1) →
      ∀ (N : ℕ) (V : ℝ) (W : Finset ℝ), 1 ≤ N → 0 < V → (∀ t ∈ W, t ∈ Set.Icc 0 T) →
      Separated W 1 → (∀ t ∈ W, V ≤ ‖dpoly N b t‖) →
      (W.card : ℝ) ≤ K * T ^ ε * ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 +
        T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4) := by
  obtain ⟨CM, hCM0, hCM⟩ := meanValue_card hMV
  obtain ⟨CH, hCH0, hCH⟩ := huxley_card hH hε
  obtain ⟨CS, hCS0, hCS⟩ := middle_card hS hε
  refine ⟨2 * 17 ^ 4 + 70 * CM + CH + CS, fun T hT b hb N V W hN hV hW hsep hlarge => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0 : 0 < T := by linarith
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT.le hε.le
  set B₁ := (N : ℝ) ^ 2 / V ^ 2 with hB₁
  set B₂ := (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 with hB₂
  set B₃ := T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4 with hB₃
  have h1 : 0 ≤ B₁ := by positivity
  have h2 : 0 ≤ B₂ := by positivity
  have h3 : 0 ≤ B₃ := by positivity
  set K := 2 * 17 ^ 4 + 70 * CM + CH + CS with hK
  have hfin : ∀ A X : ℝ, 0 ≤ A → A ≤ K → 0 ≤ X → X ≤ B₁ + B₂ + B₃ →
      (W.card : ℝ) ≤ A * T ^ ε * X → (W.card : ℝ) ≤ K * T ^ ε * (B₁ + B₂ + B₃) := by
    intro A X hA hAK hX hXB h
    refine h.trans ?_
    have : 0 ≤ T ^ ε := by positivity
    gcongr
  have hfin' : ∀ A X : ℝ, 0 ≤ A → A ≤ K → 0 ≤ X → X ≤ B₁ + B₂ + B₃ →
      (W.card : ℝ) ≤ A * X → (W.card : ℝ) ≤ K * T ^ ε * (B₁ + B₂ + B₃) := by
    intro A X hA hAK hX hXB h
    refine hfin A X hA hAK hX hXB (h.trans ?_)
    have := mul_le_mul_of_nonneg_left hTε (mul_nonneg hA hX)
    calc A * X = A * X * 1 := by ring
      _ ≤ A * X * T ^ ε := this
      _ = A * T ^ ε * X := by ring
  rcases W.eq_empty_or_nonempty with hWe | ⟨t₀, ht₀⟩
  · rw [hWe, Finset.card_empty, Nat.cast_zero]
    positivity
  have hVN : V ≤ N + 1 := (hlarge t₀ ht₀).trans (norm_dpoly_le hN hb t₀)
  rcases le_or_gt N 16 with hNs | hNb
  · -- Bounded $N$: the trivial bound $|W| \le T + 1$.
    have hcard : (W.card : ℝ) ≤ T + 1 :=
      card_le_add_one_of_separated (a := 0) hT0.le (by simpa using hW) hsep
    refine hfin' (2 * 17 ^ 4) B₃ (by norm_num) (by linarith) h3 (by linarith) ?_
    have hN16 : (N : ℝ) ≤ 16 := by exact_mod_cast hNs
    have hV17 : V ^ 4 ≤ 17 ^ 4 := pow_le_pow_left₀ hV.le (by linarith) 4
    have hN125 : 1 ≤ (N : ℝ) ^ (12 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hTB : T ≤ 17 ^ 4 * B₃ := by
      rw [hB₃, mul_div_assoc', le_div_iff₀ (by positivity)]
      have : T * V ^ 4 ≤ T * 17 ^ 4 := mul_le_mul_of_nonneg_left hV17 hT0.le
      have : T * 17 ^ 4 ≤ T * 17 ^ 4 * (N : ℝ) ^ (12 / 5 : ℝ) :=
        le_mul_of_one_le_right (by positivity) hN125
      linarith
    linarith
  have hN17 : 17 ≤ N := by omega
  rcases le_or_gt T (2 * N) with hTN | hTN
  · -- $T \le 2N$: the mean value theorem.
    have h := hCM N b V T W hN hT.le hb hW hsep hlarge hV.le
    refine hfin' (6 * CM) B₁ (by positivity) (by linarith) h1 (by linarith) ?_
    have hA : (T + N) * (N + 1) ≤ 6 * (N : ℝ) ^ 2 := by
      calc (T + N) * (N + 1) ≤ (3 * N) * (2 * N) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = 6 * (N : ℝ) ^ 2 := by ring
    have hB : CM * (T + N) * (N + 1) ≤ 6 * CM * (N : ℝ) ^ 2 := by
      calc CM * (T + N) * (N + 1) = CM * ((T + N) * (N + 1)) := by ring
        _ ≤ CM * (6 * (N : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA hCM0
        _ = 6 * CM * (N : ℝ) ^ 2 := by ring
    rw [hB₁, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  rcases le_or_gt V (4 * (N : ℝ) ^ (7 / 10 : ℝ)) with hVs | hVs
  · -- $V \le 4 N^{7/10}$: the mean value theorem.
    have h := hCM N b V T W hN hT.le hb hW hsep hlarge hV.le
    refine hfin' (64 * CM) B₃ (by positivity) (by linarith) h3 (by linarith) ?_
    have hV2 : V ^ 2 ≤ 16 * (N : ℝ) ^ (7 / 5 : ℝ) := by
      calc V ^ 2 ≤ (4 * (N : ℝ) ^ (7 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ hV.le hVs 2
        _ = 16 * (N : ℝ) ^ (7 / 5 : ℝ) := by
          rw [mul_pow, rpow_sq hN0.le]
          norm_num
    have hN125 : (N : ℝ) ^ (12 / 5 : ℝ) = N * (N : ℝ) ^ (7 / 5 : ℝ) := by
      rw [show (12 / 5 : ℝ) = 1 + 7 / 5 by norm_num, Real.rpow_add hN0, Real.rpow_one]
    have hA : (T + N) * (N + 1) ≤ 4 * T * N := by
      calc (T + N) * (N + 1) ≤ (2 * T) * (2 * N) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        _ = 4 * T * N := by ring
    have hcV : (W.card : ℝ) * V ^ 2 ≤ 4 * CM * T * N := by
      calc (W.card : ℝ) * V ^ 2 ≤ CM * (T + N) * (N + 1) := h
        _ = CM * ((T + N) * (N + 1)) := by ring
        _ ≤ CM * (4 * T * N) := mul_le_mul_of_nonneg_left hA hCM0
        _ = 4 * CM * T * N := by ring
    rw [hB₃, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc (W.card : ℝ) * V ^ 4 = ((W.card : ℝ) * V ^ 2) * V ^ 2 := by ring
      _ ≤ (4 * CM * T * N) * (16 * (N : ℝ) ^ (7 / 5 : ℝ)) := by
        gcongr
      _ = 64 * CM * (T * (N : ℝ) ^ (12 / 5 : ℝ)) := by
        rw [hN125]
        ring
  rcases le_or_gt ((N : ℝ) ^ (4 / 5 : ℝ)) V with hVl | hVl
  · -- $V \ge N^{4/5}$: the Huxley estimate.
    have h := hCH b N V T W hb hN (by linarith) hVl hW hsep hlarge
    exact hfin CH (B₁ + B₃) hCH0 (by linarith) (by positivity) (by linarith) h
  · -- The middle range: the smoothed estimate.
    have h := hCS b N V T W hb hN17 hTN hVs.le hVl.le hW hsep hlarge
    exact hfin CS (B₂ + B₃) hCS0 (by linarith) (by positivity) (by linarith) h

/-- **Guth–Maynard large values estimate from the three intermediate estimates.** Assume the
mean value theorem at well-spaced points, the Montgomery–Halász–Huxley large values estimate
and the smoothed large values estimate in the middle range. Then there is a function $o$ with
$o(T) \to 0$ as $T \to \infty$ such that the following holds. Let $(b_n)$ be complex numbers
with $|b_n| \le 1$, let $N \ge 1$ and $R$ be natural numbers, let $V > 0$ and $T > 1$ be real,
and let $t_1, \dots, t_R \in [0, T]$ with $|t_r - t_s| \ge 1$ for $r \ne s$ and
$|\sum_{N \le n \le 2N} b_n n^{i t_r}| \ge V$ for every $r$. Then
$R \le T^{o(T)} (N^2 V^{-2} + N^{18/5} V^{-4} + T N^{12/5} V^{-4})$.

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Theorem 1.1, and its reduction to Proposition 3.1 in §3)][guth2024largevalues]. -/
public theorem largeValues_of_bounds (hMV : MeanValueBound) (hH : HuxleyBound)
    (hS : SmoothedBound) :
    ∃ o : ℝ → ℝ, o =o[Filter.atTop] (1 : ℝ → ℝ) ∧
    ∀ (b : ℕ → ℂ) (_hb : ∀ n, ‖b n‖ ≤ 1) (N : ℕ) (V : ℝ) (T : ℝ) (R : ℕ) (t : Fin R → ℝ),
    N > 0 → V > 0 → T > 1 →
    (∀ i j, i ≠ j → |t i - t j| ≥ 1) → (∀ i, t i ∈ Set.Icc 0 T) →
    (∀ r, ‖∑ n ∈ Finset.Icc N (2 * N), b n * n ^ (I * t r)‖ ≥ V) →
    R ≤ T ^ (o T) * (N ^ 2 * V ^ (- 2 : ℤ) + N ^ (18 / 5 : ℝ) * V ^ (- 4 : ℤ) +
      T * N ^ (12 / 5 : ℝ) * V ^ (- 4 : ℤ)) := by
  classical
  obtain ⟨o, ho, hQ⟩ := exists_isLittleO_of_forall_pos
    (Q := fun T c => 1 < T → ∀ (b : ℕ → ℂ), (∀ n, ‖b n‖ ≤ 1) → ∀ (N : ℕ) (V : ℝ)
      (W : Finset ℝ), 1 ≤ N → 0 < V → (∀ t ∈ W, t ∈ Set.Icc 0 T) → Separated W 1 →
      (∀ t ∈ W, V ≤ ‖dpoly N b t‖) → (W.card : ℝ) ≤ c * ((N : ℝ) ^ 2 / V ^ 2 +
        (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 + T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4))
    (fun T c c' hc hcc' hT b hb N V W hN hV hW hsep hlarge =>
      (hc hT b hb N V W hN hV hW hsep hlarge).trans
        (mul_le_mul_of_nonneg_right hcc' (by
          have : 0 ≤ T := by linarith
          positivity)))
    (fun ε hε => by
      obtain ⟨K, hK⟩ := card_le_main hMV hH hS hε
      exact ⟨K, fun T hT _ b hb N V W hN hV hW hsep hlarge =>
        hK T hT b hb N V W hN hV hW hsep hlarge⟩)
  refine ⟨o, ho, fun b hb N V T R t hN hV hT hsep hI hlarge => ?_⟩
  have hinj : Function.Injective t := fun i j hij => by
    by_contra hne
    have := hsep i j hne
    rw [hij, sub_self, abs_zero] at this
    linarith
  have hcard : (Finset.univ.image t).card = R := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h := hQ T hT hT b hb N V (Finset.univ.image t) hN hV ?_ ?_ ?_
  · rw [hcard] at h
    rw [bound_eq]
    exact h
  · intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact hI i
  · intro s hs u hu hsu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact hsep i j fun h => hsu (h ▸ rfl)
  · intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact hlarge i

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
