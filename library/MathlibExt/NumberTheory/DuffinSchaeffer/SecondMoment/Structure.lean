/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Defs
public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Bilinear
public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Decay
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The structure of a minimal counterexample (Proposition 2.1)

Following M. Hauke-Treuer, S. Vazquez and A. Walker (*Proving the Duffin–Schaeffer conjecture
without GCD graphs*, arXiv:2404.15123v2, Section 3), we deduce Proposition 2.1
(`MinimalCounterexampleStructure`) from the bilinear upper bound (their Lemma 3.1,
`BilinearStatement`) and the decay lemma (their Lemma 3.2, `DecayStatement`):

* for each prime $p \in \mathcal{P}$, the $p$-adic valuations of the pairs of a counterexample
  concentrate near a diagonal point $(k_p, k_p)$, and $p > p_0$;
* a union bound over the primes (with $\sum_{p > p_0} p^{-5/4}$ small) leaves a subset
  $\mathcal{E}^*$ of at least half the weight on which
  $|\nu_p(v) - k_p| + |\nu_p(w) - k_p| \le 1$ for every prime $p$;
* a minimal subset of $\mathcal{E}^*$ that is still a near counterexample is combinatorially
  structured.

## Main results

* `minimalCounterexampleStructure_of`: Lemmas 3.1 and 3.2 imply Proposition 2.1.
* `minimalCounterexampleStructure`: Proposition 2.1 (`MinimalCounterexampleStructure`).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

section Weights

variable {ψ θ : ℕ → ℝ}

/-- Splitting a sum over pairs according to two `range n`-valued labels. -/
private lemma sum_fiber2 (E : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ) (g1 g2 : ℕ × ℕ → ℕ) (n : ℕ)
    (h : ∀ e ∈ E, g1 e < n ∧ g2 e < n) :
    ∑ i ∈ range n, ∑ j ∈ range n, ∑ e ∈ E.filter (fun e ↦ g1 e = i ∧ g2 e = j), f e =
      ∑ e ∈ E, f e := by
  rw [← sum_product' (f := fun i j ↦ ∑ e ∈ E.filter (fun e ↦ g1 e = i ∧ g2 e = j), f e)]
  rw [← sum_fiberwise_of_maps_to (g := fun e ↦ (g1 e, g2 e)) (t := range n ×ˢ range n)
    (fun e he ↦ by simpa [mem_product] using h e he) f]
  refine sum_congr rfl fun ij _ ↦ sum_congr (filter_congr fun e _ ↦ ?_) fun _ _ ↦ rfl
  simp [Prod.ext_iff]

/-- Splitting a sum over a finite set according to a `range n`-valued label. -/
private lemma sum_fiber1 (V : Finset ℕ) (f : ℕ → ℝ) (g : ℕ → ℕ) (n : ℕ)
    (h : ∀ v ∈ V, g v < n) :
    ∑ i ∈ range n, ∑ v ∈ V.filter (fun v ↦ g v = i), f v = ∑ v ∈ V, f v :=
  sum_fiberwise_of_maps_to (fun v hv ↦ mem_range.2 (h v hv)) f

end Weights

/-- The distance $|a - b|$ written with truncated subtraction, as an integer. -/
private lemma natDist_cast (a b : ℕ) : ((a - b + (b - a) : ℕ) : ℤ) = |(a : ℤ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

/-- **The removal inequality** behind property (2) of Proposition 2.1. If
$K (XY)^{3/4} < \mu$ and $GX < \frac34\mu$, then removing a vertex of weight $w \le X$ whose
neighbourhood has weight $G$ keeps the near-counterexample inequality:
$K (X_f Y_f)^{3/4} < \mu - wG$ whenever $X_f \le X - w$ and $Y_f \le Y$. -/
private lemma removal_ineq {K μ X Y Xf Yf w G : ℝ} (hK : 0 ≤ K) (hX : 0 < X) (hY : 0 ≤ Y)
    (hw0 : 0 ≤ w) (hwX : w ≤ X) (hXf0 : 0 ≤ Xf) (hXf : Xf ≤ X - w) (hYf0 : 0 ≤ Yf)
    (hYf : Yf ≤ Y) (h1 : K * (X * Y) ^ (3 / 4 : ℝ) < μ) (h2 : G * X < 3 / 4 * μ) :
    K * (Xf * Yf) ^ (3 / 4 : ℝ) < μ - w * G := by
  set u := w / X with hu
  have hu0 : 0 ≤ u := div_nonneg hw0 hX.le
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hX]; exact hwX
  -- `w G ≤ (3/4) μ u`
  have hwG : w * G ≤ 3 / 4 * μ * u := by
    have hG : G ≤ 3 / 4 * μ / X := by rw [le_div_iff₀ hX]; exact h2.le
    calc w * G ≤ w * (3 / 4 * μ / X) := mul_le_mul_of_nonneg_left hG hw0
      _ = 3 / 4 * μ * u := by rw [hu]; field_simp
  -- `(Xf Yf)^{3/4} ≤ (1 - 3u/4) (X Y)^{3/4}`
  have hXY0 : 0 ≤ X * Y := mul_nonneg hX.le hY
  have hbase : Xf * Yf ≤ (1 - u) * (X * Y) := by
    have : (1 - u) * (X * Y) = (X - w) * Y := by rw [hu]; field_simp
    rw [this]
    exact mul_le_mul hXf hYf hYf0 (by linarith)
  have hbern : (1 - u) ^ (3 / 4 : ℝ) ≤ 1 - 3 / 4 * u := by
    have := rpow_one_add_le_one_add_mul_self (s := -u) (by linarith) (p := 3 / 4)
      (by norm_num) (by norm_num)
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpow : (Xf * Yf) ^ (3 / 4 : ℝ) ≤ (1 - 3 / 4 * u) * (X * Y) ^ (3 / 4 : ℝ) := by
    calc (Xf * Yf) ^ (3 / 4 : ℝ) ≤ ((1 - u) * (X * Y)) ^ (3 / 4 : ℝ) :=
          rpow_le_rpow (mul_nonneg hXf0 hYf0) hbase (by norm_num)
      _ = (1 - u) ^ (3 / 4 : ℝ) * (X * Y) ^ (3 / 4 : ℝ) :=
          mul_rpow (by linarith) hXY0
      _ ≤ (1 - 3 / 4 * u) * (X * Y) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hbern (rpow_nonneg hXY0 _)
  have hpos : 0 < 1 - 3 / 4 * u := by linarith
  calc K * (Xf * Yf) ^ (3 / 4 : ℝ) ≤ K * ((1 - 3 / 4 * u) * (X * Y) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hK
    _ = (1 - 3 / 4 * u) * (K * (X * Y) ^ (3 / 4 : ℝ)) := by ring
    _ < (1 - 3 / 4 * u) * μ := mul_lt_mul_of_pos_left h1 hpos
    _ ≤ μ - w * G := by linarith

/-- The body of `DecayStatement` for given constants $A$, $\lambda_0$. -/
private def DecayProp (A lam0 : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : ℕ → ℝ) (m : ℕ → ℕ → ℝ) (c₁ lam : ℝ),
    (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → (∀ i j, 0 ≤ m i j) →
    ∑ i ∈ range n, a i = 1 → ∑ j ∈ range n, b j = 1 →
    ∑ i ∈ range n, ∑ j ∈ range n, m i j = 1 →
    0 < lam → lam < 1 → c₁ ≤ 1 →
    (∀ i < n, ∀ j < n, m i j ≤
      c₁ * lam ^ (i - j + (j - i)) * (a i * b j * (if i = j then 1 else exp 1)) ^ (3 / 4 : ℝ)) →
    1 ≤ c₁ * (1 + 2 * exp 1 * lam / (1 - lam)) ∧
    (lam ≤ lam0 → ∃ k < n,
      ∑ i ∈ range n, ∑ j ∈ range n,
        (if 2 ≤ (i - k + (k - i)) + (j - k + (k - j)) then m i j else 0) ≤
        A * (lam ^ 6 + lam ^ 5))

/-- The distance $|\nu_p(v) - k| + |\nu_p(w) - k|$ of a pair from the diagonal point $(k, k)$. -/
private def distSum (p k : ℕ) (e : ℕ × ℕ) : ℕ :=
  (e.1.factorization p - k + (k - e.1.factorization p)) +
    (e.2.factorization p - k + (k - e.2.factorization p))

/-- $(p^{-1/4})^4 = 1/p$. -/
private lemma lam_pow_four (p : ℕ) : ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 = 1 / p := by
  rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p)]
  norm_num [rpow_neg_one]

/-- $(p^{-1/4})^d = p^{-d/4}$. -/
private lemma lam_pow (p d : ℕ) :
    ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ d = (p : ℝ) ^ (-(d : ℝ) / 4) := by
  rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg p)]
  congr 1
  ring

/-- **One prime of a counterexample** (Hauke-Treuer–Vazquez–Walker, proof of Proposition 2.1). For a
counterexample satisfying the minimality hypothesis and a prime $p \in \mathcal{P}$, the bilinear
bound and the decay lemma give $p > p_0$ and, when $p^{-1/4} \le \lambda_0$, a $k$ such that the
pairs with $|\nu_p(v) - k| + |\nu_p(w) - k| \ge 2$ carry weight at most
$A(\lambda^6 + \lambda^5)\mu(\mathcal{E})$, $\lambda = p^{-1/4}$. -/
private lemma per_prime {A lam0 : ℝ} (hdec : DecayProp A lam0) (hbil : BilinearStatement)
    {p0 : ℕ} {ψ θ : ℕ → ℝ} {V W : Finset ℕ} {t C : ℝ} {E : Finset (ℕ × ℕ)}
    (hA : Admissible ψ θ V W t C E) (hsm : SmallerHold 1000 p0 V W t)
    (hR : (1000 : ℝ) ^ boundExponent p0 V W *
        (measV ψ V * measV θ W * exp (-(C * t))) ^ (3 / 4 : ℝ) <
      measE ψ θ E)
    {p : ℕ} (hp : p ∈ primesOf V W) :
    p0 < p ∧ ((p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ lam0 → ∃ k : ℕ,
      measE ψ θ (E.filter fun e ↦ 2 ≤ distSum p k e) ≤
        measE ψ θ E * (A * (((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 6 + ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 5))) := by
  classical
  have hψ := hA.ψ_nonneg
  have hθ := hA.θ_nonneg
  have hpp : p.Prime := by
    obtain ⟨a, -, ha⟩ := mem_biUnion.1 hp
    exact Nat.prime_of_mem_primeFactors ha
  set X := measV ψ V with hXdef
  set Y := measV θ W with hYdef
  set μE := measE ψ θ E with hμEdef
  set P := boundExponent p0 V W with hPdef
  set R := (1000 : ℝ) ^ P * (X * Y * exp (-(C * t))) ^ (3 / 4 : ℝ) with hRdef
  have hX0 : 0 ≤ X := measV_nonneg hψ V
  have hY0 : 0 ≤ Y := measV_nonneg hθ W
  have hR0 : 0 ≤ R :=
    mul_nonneg (by positivity) (rpow_nonneg (mul_nonneg (mul_nonneg hX0 hY0) (exp_pos _).le) _)
  have hμE : 0 < μE := lt_of_le_of_lt hR0 hR
  have hμle : μE ≤ X * Y := measE_le_mul_of_subset hψ hθ hA.subset
  have hX : 0 < X := by
    rcases eq_or_lt_of_le hX0 with h | h
    · rw [← h, zero_mul] at hμle; linarith
    · exact h
  have hY : 0 < Y := by
    rcases eq_or_lt_of_le hY0 with h | h
    · rw [← h, mul_zero] at hμle; linarith
    · exact h
  have hXne : X ≠ 0 := hX.ne'
  have hYne : Y ≠ 0 := hY.ne'
  -- the range of valuations
  set n := (V ∪ W).sup id + 1 with hn
  have hval : ∀ x ∈ V ∪ W, x.factorization p < n := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rcases mem_union.1 hx with h | h
      · exact fun h0 ↦ hA.zero_notMem_V (h0 ▸ h)
      · exact fun h0 ↦ hA.zero_notMem_W (h0 ▸ h)
    have h1 := Nat.factorization_lt p hx0
    have h2 : x ≤ (V ∪ W).sup id := le_sup (f := id) hx
    omega
  have hEval : ∀ e ∈ E, e.1.factorization p < n ∧ e.2.factorization p < n := by
    intro e he
    have := mem_product.1 (hA.subset he)
    exact ⟨hval _ (mem_union_left _ this.1), hval _ (mem_union_right _ this.2)⟩
  -- the probability vectors and the measure
  set a : ℕ → ℝ := fun i ↦ measV ψ (V.filter fun v ↦ v.factorization p = i) / X with ha
  set b : ℕ → ℝ := fun j ↦ measV θ (W.filter fun w ↦ w.factorization p = j) / Y with hb
  set mE : ℕ → ℕ → Finset (ℕ × ℕ) := fun i j ↦
    E.filter fun e ↦ e.1.factorization p = i ∧ e.2.factorization p = j with hmE
  set m : ℕ → ℕ → ℝ := fun i j ↦ measE ψ θ (mE i j) / μE with hm
  set lam : ℝ := (p : ℝ) ^ (-(1 / 4 : ℝ)) with hlam
  set c₁ : ℝ := if p ≤ p0 then 1 / 1000 else 1 with hc₁def
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg (measV_nonneg hψ _) hX.le
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ div_nonneg (measV_nonneg hθ _) hY.le
  have hm0 : ∀ i j, 0 ≤ m i j := fun i j ↦ div_nonneg (measE_nonneg hψ hθ _) hμE.le
  have ha1 : ∑ i ∈ range n, a i = 1 := by
    simp only [ha]
    rw [← sum_div]
    have : ∑ i ∈ range n, measV ψ (V.filter fun v ↦ v.factorization p = i) = X := by
      simp only [measV, hXdef]
      exact sum_fiber1 V (phiWeight ψ) (fun v ↦ v.factorization p) n
        (fun v hv ↦ hval v (mem_union_left _ hv))
    rw [this, div_self hX.ne']
  have hb1 : ∑ j ∈ range n, b j = 1 := by
    simp only [hb]
    rw [← sum_div]
    have : ∑ j ∈ range n, measV θ (W.filter fun w ↦ w.factorization p = j) = Y := by
      simp only [measV, hYdef]
      exact sum_fiber1 W (phiWeight θ) (fun w ↦ w.factorization p) n
        (fun w hw ↦ hval w (mem_union_right _ hw))
    rw [this, div_self hY.ne']
  have hm1 : ∑ i ∈ range n, ∑ j ∈ range n, m i j = 1 := by
    simp only [hm]
    simp_rw [← sum_div]
    have : ∑ i ∈ range n, ∑ j ∈ range n, measE ψ θ (mE i j) = μE := by
      simp only [measE, hmE, hμEdef]
      exact sum_fiber2 E (fun e ↦ phiWeight ψ e.1 * phiWeight θ e.2) (fun e ↦ e.1.factorization p)
        (fun e ↦ e.2.factorization p) n hEval
    rw [this, div_self hμE.ne']
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hlam0 : 0 < lam := rpow_pos_of_pos (by linarith) _
  have hlam4 : lam ^ 4 ≤ 1 / 2 := by
    rw [hlam, lam_pow_four]
    exact one_div_le_one_div_of_le (by norm_num) hp2
  have hlam1 : lam < 1 := by
    by_contra h
    push Not at h
    have : (1 : ℝ) ≤ lam ^ 4 := one_le_pow₀ h
    linarith
  have hc₁ : c₁ ≤ 1 := by rw [hc₁def]; split_ifs <;> norm_num
  have hP1 : p ≤ p0 → 1 ≤ P := fun h ↦ by
    have : p0 ≤ P := Nat.le_add_right _ _
    have := hpp.two_le
    omega
  have hpowP : (1000 : ℝ) ^ (P - if p ≤ p0 then 1 else 0) = c₁ * 1000 ^ P := by
    rw [hc₁def]
    split_ifs with h
    · have h1 := hP1 h
      rw [show P = (P - 1) + 1 from (Nat.sub_add_cancel h1).symm, Nat.add_sub_cancel, pow_succ]
      ring
    · simp
  -- the bilinear bound in normalised form
  have hbound : ∀ i < n, ∀ j < n, m i j ≤
      c₁ * lam ^ (i - j + (j - i)) * (a i * b j * (if i = j then 1 else exp 1)) ^ (3 / 4 : ℝ) := by
    intro i _ j _
    have hbij := hbil 1000 p0 ψ θ V W t C E (by norm_num) hA hsm p hp i j
    set d := i - j + (j - i) with hd
    set Z := (a i * b j * (if i = j then 1 else exp 1)) ^ (3 / 4 : ℝ) with hZ
    have hite0 : (0 : ℝ) ≤ if i = j then 1 else exp 1 := by split_ifs <;> positivity
    have hZ0 : 0 ≤ Z := rpow_nonneg (mul_nonneg (mul_nonneg (ha0 i) (hb0 j)) hite0) _
    have hsplit : measV ψ (V.filter fun v ↦ v.factorization p = i) *
        measV θ (W.filter fun w ↦ w.factorization p = j) * exp (-(C * t)) *
        (if i = j then 1 else exp 1) =
        (X * Y * exp (-(C * t))) * (a i * b j * (if i = j then 1 else exp 1)) := by
      simp only [ha, hb]
      field_simp
    rw [hsplit, mul_rpow (mul_nonneg (mul_nonneg hX0 hY0) (exp_pos _).le)
      (mul_nonneg (mul_nonneg (ha0 i) (hb0 j)) hite0),
      hpowP, ← lam_pow p d] at hbij
    have hcl : 0 ≤ c₁ * lam ^ d * Z :=
      mul_nonneg (mul_nonneg (by rw [hc₁def]; split_ifs <;> norm_num) (pow_nonneg hlam0.le _)) hZ0
    have key : measE ψ θ (mE i j) ≤ c₁ * lam ^ d * Z * μE := by
      calc measE ψ θ (mE i j) ≤ c₁ * 1000 ^ P * lam ^ d *
            ((X * Y * exp (-(C * t))) ^ (3 / 4 : ℝ) * Z) := hbij
        _ = c₁ * lam ^ d * Z * R := by rw [hRdef]; ring
        _ ≤ c₁ * lam ^ d * Z * μE := mul_le_mul_of_nonneg_left hR.le hcl
    simp only [hm]
    rw [div_le_iff₀ hμE]
    exact key
  obtain ⟨h1, h2⟩ := hdec n a b m c₁ lam ha0 hb0 hm0 ha1 hb1 hm1 hlam0 hlam1 hc₁ hbound
  -- `p > p0`
  have hgt : p0 < p := by
    by_contra hle
    push Not at hle
    have hc : c₁ = 1 / 1000 := by rw [hc₁def, ite_eq_left hle]
    rw [hc] at h1
    have hl : lam ≤ 17 / 20 := by
      by_contra h
      push Not at h
      have : (17 / 20 : ℝ) ^ 4 < lam ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      norm_num at this
      linarith
    have hfrac : lam / (1 - lam) ≤ 17 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have he : exp 1 < 3 := exp_one_lt_three
    have : 2 * exp 1 * lam / (1 - lam) ≤ 34 := by
      rw [mul_div_assoc]
      calc 2 * exp 1 * (lam / (1 - lam)) ≤ 2 * 3 * (17 / 3) := by
            apply mul_le_mul (by linarith) hfrac (div_nonneg hlam0.le (by linarith))
              (by norm_num)
        _ = 34 := by norm_num
    linarith
  refine ⟨hgt, fun hl ↦ ?_⟩
  obtain ⟨k, -, hoff⟩ := h2 hl
  refine ⟨k, ?_⟩
  -- the weight of the bad pairs is `μE` times the off-concentration sum
  have hbad : measE ψ θ (E.filter fun e ↦ 2 ≤ distSum p k e) =
      μE * ∑ i ∈ range n, ∑ j ∈ range n,
        (if 2 ≤ (i - k + (k - i)) + (j - k + (k - j)) then m i j else 0) := by
    rw [measE, sum_filter, ← sum_fiber2 E
      (fun e ↦ if 2 ≤ distSum p k e then phiWeight ψ e.1 * phiWeight θ e.2 else 0)
      (fun e ↦ e.1.factorization p) (fun e ↦ e.2.factorization p) n hEval, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hfib : ∀ e ∈ E.filter (fun e ↦ e.1.factorization p = i ∧ e.2.factorization p = j),
        (if 2 ≤ distSum p k e then phiWeight ψ e.1 * phiWeight θ e.2 else 0) =
        (if 2 ≤ (i - k + (k - i)) + (j - k + (k - j)) then phiWeight ψ e.1 * phiWeight θ e.2
          else 0) := by
      intro e he
      obtain ⟨-, h1, h2⟩ := mem_filter.1 he
      simp only [distSum, h1, h2]
    rw [sum_congr rfl hfib]
    split_ifs with hc
    · simp only [hm, hmE, measE]
      rw [mul_comm, div_mul_cancel₀ _ hμE.ne']
    · simp
  rw [hbad]
  exact mul_le_mul_of_nonneg_left hoff hμE.le

/-- **Proposition 2.1 from Lemmas 3.1 and 3.2** (Hauke-Treuer–Vazquez–Walker, Section 3). If
`DecayStatement` and `BilinearStatement` hold, then so does `MinimalCounterexampleStructure`. -/
theorem minimalCounterexampleStructure_of (hdec : DecayStatement) (hbil : BilinearStatement) :
    MinimalCounterexampleStructure := by
  classical
  obtain ⟨A, lam0, hlam0, hdec⟩ := hdec
  have hdec' : DecayProp A lam0 := hdec
  set A' := max A 1 with hA'
  have hA'1 : 1 ≤ A' := le_max_right _ _
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
    summable_nat_rpow.2 (by norm_num)
  have hδ : (0 : ℝ) < 1 / (8 * A') := div_pos one_pos (by linarith)
  obtain ⟨s, hs⟩ := hsum.vanishing (Iio_mem_nhds hδ)
  obtain ⟨M, hM⟩ := exists_nat_gt (lam0⁻¹ ^ 4)
  refine ⟨max (s.sup id) M, ?_⟩
  intro p0 hp0 ψ θ V W t C E hA hsm hnot
  have hψ := hA.ψ_nonneg
  have hθ := hA.θ_nonneg
  set X := measV ψ V with hXdef
  set Y := measV θ W with hYdef
  set μE := measE ψ θ E with hμEdef
  set P := boundExponent p0 V W with hPdef
  set R := (1000 : ℝ) ^ P * (X * Y * exp (-(C * t))) ^ (3 / 4 : ℝ) with hRdef
  have hR : R < μE := lt_of_not_ge hnot
  have hX0 : 0 ≤ X := measV_nonneg hψ V
  have hY0 : 0 ≤ Y := measV_nonneg hθ W
  have hR0 : 0 ≤ R :=
    mul_nonneg (by positivity) (rpow_nonneg (mul_nonneg (mul_nonneg hX0 hY0) (exp_pos _).le) _)
  have hμE : 0 < μE := lt_of_le_of_lt hR0 hR
  set Ps := primesOf V W with hPs
  -- every prime of `Ps` is larger than `p0`, and has a concentration point
  have hgt : ∀ p ∈ Ps, p0 < p := fun p hp ↦ (per_prime hdec' hbil hA hsm hR hp).1
  have hlam_small : ∀ p ∈ Ps, (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ lam0 := by
    intro p hp
    have hpM : (M : ℝ) < p := by
      have : M < p := lt_of_le_of_lt (le_trans (le_max_right _ _) hp0) (hgt p hp)
      exact_mod_cast this
    have hp1 : (0 : ℝ) < p := lt_of_le_of_lt (Nat.cast_nonneg M) hpM
    have h4 : ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 ≤ lam0 ^ 4 := by
      rw [lam_pow_four]
      have : lam0⁻¹ ^ 4 < p := lt_trans hM hpM
      rw [inv_pow] at this
      rw [one_div]
      have h40 : 0 < lam0 ^ 4 := pow_pos hlam0 4
      rw [inv_le_comm₀ hp1 h40]
      exact this.le
    exact le_of_pow_le_pow_left₀ (by norm_num) hlam0.le h4
  have hex : ∀ p ∈ Ps, ∃ k : ℕ,
      measE ψ θ (E.filter fun e ↦ 2 ≤ distSum p k e) ≤
        μE * (2 * A' * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro p hp
    obtain ⟨k, hk⟩ := (per_prime hdec' hbil hA hsm hR hp).2 (hlam_small p hp)
    refine ⟨k, hk.trans (mul_le_mul_of_nonneg_left ?_ hμE.le)⟩
    have hp1 : (0 : ℝ) < p := by
      have := hgt p hp
      exact_mod_cast (show 0 < p by omega)
    have h5 : ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 5 = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [lam_pow p 5]; norm_num
    set lam := (p : ℝ) ^ (-(1 / 4 : ℝ))
    have hl0 : 0 ≤ lam := (rpow_pos_of_pos hp1 _).le
    have hl1 : lam ≤ 1 := rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (show 1 ≤ p by have := hgt p hp; omega)) (by norm_num)
    have h65 : lam ^ 6 ≤ lam ^ 5 := pow_le_pow_of_le_one hl0 hl1 (by norm_num)
    rw [← h5]
    have hl5 : 0 ≤ lam ^ 5 := pow_nonneg hl0 5
    calc A * (lam ^ 6 + lam ^ 5) ≤ A' * (lam ^ 6 + lam ^ 5) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [pow_nonneg hl0 6])
      _ ≤ A' * (2 * lam ^ 5) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 2 * A' * lam ^ 5 := by ring
  choose! k hk using hex
  -- the structured subset `E*`
  set Es := E.filter fun e ↦ ∀ p ∈ Ps, ¬ 2 ≤ distSum p (k p) e with hEs
  have hEsE : Es ⊆ E := filter_subset _ _
  -- the weight lost is small
  have htail : ∑ p ∈ Ps, (p : ℝ) ^ (-(5 / 4 : ℝ)) < 1 / (8 * A') := by
    have hdisj : Disjoint Ps s := by
      rw [disjoint_left]
      intro p hp hps
      have h1 : p ≤ s.sup id := le_sup (f := id) hps
      have h2 := hgt p hp
      have h3 : s.sup id ≤ p0 := le_trans (le_max_left _ _) hp0
      omega
    exact hs Ps hdisj
  have hlost : measE ψ θ (E.filter fun e ↦ ¬ ∀ p ∈ Ps, ¬ 2 ≤ distSum p (k p) e) ≤ μE / 4 := by
    have hF : ∀ e : ℕ × ℕ, 0 ≤ phiWeight ψ e.1 * phiWeight θ e.2 := fun e ↦
      mul_nonneg (phiWeight_nonneg hψ _) (phiWeight_nonneg hθ _)
    calc measE ψ θ (E.filter fun e ↦ ¬ ∀ p ∈ Ps, ¬ 2 ≤ distSum p (k p) e)
        ≤ ∑ p ∈ Ps, measE ψ θ (E.filter fun e ↦ 2 ≤ distSum p (k p) e) := by
          simp only [measE]
          rw [sum_filter]
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_le_sum fun e _ ↦ ?_
          by_cases h : ∀ p ∈ Ps, ¬ 2 ≤ distSum p (k p) e
          · rw [ite_eq_right (not_not.2 h)]
            exact sum_nonneg fun q _ ↦ by split_ifs <;> simp [hF e]
          · rw [ite_eq_left h]
            push Not at h
            obtain ⟨p, hp, hbp⟩ := h
            calc phiWeight ψ e.1 * phiWeight θ e.2 =
                (if 2 ≤ distSum p (k p) e then phiWeight ψ e.1 * phiWeight θ e.2 else 0) := by
                  rw [ite_eq_left hbp]
              _ ≤ ∑ q ∈ Ps,
                  (if 2 ≤ distSum q (k q) e then phiWeight ψ e.1 * phiWeight θ e.2 else 0) :=
                  single_le_sum
                    (f := fun q ↦
                      if 2 ≤ distSum q (k q) e then phiWeight ψ e.1 * phiWeight θ e.2 else 0)
                    (fun q _ ↦ by split_ifs <;> simp [hF e]) hp
      _ ≤ ∑ p ∈ Ps, μE * (2 * A' * (p : ℝ) ^ (-(5 / 4 : ℝ))) :=
          sum_le_sum fun p hp ↦ hk p hp
      _ = μE * (2 * A') * ∑ p ∈ Ps, (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ ↦ ?_; ring
      _ ≤ μE * (2 * A') * (1 / (8 * A')) :=
          mul_le_mul_of_nonneg_left htail.le (mul_nonneg hμE.le (by linarith))
      _ = μE / 4 := by
          have : A' ≠ 0 := by linarith
          field_simp
          ring
  have hEs_big : μE / 2 < measE ψ θ Es := by
    have hsplit : measE ψ θ Es +
        measE ψ θ (E.filter fun e ↦ ¬ ∀ p ∈ Ps, ¬ 2 ≤ distSum p (k p) e) = μE := by
      simp only [measE, hEs, hμEdef]
      exact sum_filter_add_sum_filter_not _ _ _
    linarith
  -- `E*` is a near counterexample
  have hprop1_mono :
      ∀ F ⊆ E, μE / 2 < measE ψ θ F → IsNearCounterexample 1000 p0 ψ θ V W t C F := by
    intro F hF hFbig
    unfold IsNearCounterexample
    have hFV : F.image Prod.fst ⊆ V := by
      intro v hv
      obtain ⟨e, he, rfl⟩ := mem_image.1 hv
      exact (mem_product.1 (hA.subset (hF he))).1
    have hFW : F.image Prod.snd ⊆ W := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := mem_image.1 hw
      exact (mem_product.1 (hA.subset (hF he))).2
    have hle : (measV ψ (F.image Prod.fst) * measV θ (F.image Prod.snd) * exp (-(C * t))) ^
        (3 / 4 : ℝ) ≤ (X * Y * exp (-(C * t))) ^ (3 / 4 : ℝ) := by
      apply rpow_le_rpow (mul_nonneg (mul_nonneg (measV_nonneg hψ _) (measV_nonneg hθ _))
        (exp_pos _).le) _ (by norm_num)
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      exact mul_le_mul (measV_mono hψ hFV) (measV_mono hθ hFW) (measV_nonneg hθ _) hX0
    calc 1 / 2 * (1000 : ℝ) ^ P * (measV ψ (F.image Prod.fst) * measV θ (F.image Prod.snd) *
          exp (-(C * t))) ^ (3 / 4 : ℝ) = 1 / 2 * ((1000 : ℝ) ^ P *
          (measV ψ (F.image Prod.fst) * measV θ (F.image Prod.snd) *
          exp (-(C * t))) ^ (3 / 4 : ℝ)) := by ring
      _ ≤ 1 / 2 * R := by
          rw [hRdef]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity))
            (by norm_num)
      _ < μE / 2 := by linarith
      _ < measE ψ θ F := hFbig
  -- property (3) for subsets of `E*`
  set N := ∏ p ∈ Ps, p ^ k p with hN
  have hPsprime : ∀ p ∈ Ps, p.Prime := by
    intro p hp
    obtain ⟨a, -, ha⟩ := mem_biUnion.1 hp
    exact Nat.prime_of_mem_primeFactors ha
  have hNfac : ∀ q, N.factorization q = if q ∈ Ps then k q else 0 := by
    intro q
    rw [hN, Nat.factorization_prod (fun p hp ↦ pow_ne_zero _ (hPsprime p hp).ne_zero)]
    rw [Finset.sum_apply']
    rw [sum_congr rfl fun p hp ↦ by rw [(hPsprime p hp).factorization_pow]]
    simp [Finsupp.single_apply]
  have hNpos : 0 < N := by
    rw [hN]
    exact prod_pos fun p hp ↦ pow_pos (hPsprime p hp).pos _
  have hprop3 : ∀ F ⊆ Es, IsArithmeticallyStructured F := by
    intro F hF
    refine ⟨N, hNpos, fun e he q hq ↦ ?_⟩
    have heEs := hF he
    have heE := hEsE heEs
    obtain ⟨hv, hw⟩ := mem_product.1 (hA.subset heE)
    by_cases hqPs : q ∈ Ps
    · rw [hNfac q, ite_eq_left hqPs]
      have hgood := (mem_filter.1 heEs).2 q hqPs
      simp only [distSum, not_le] at hgood
      rw [← natDist_cast, ← natDist_cast]
      omega
    · rw [hNfac q, ite_eq_right hqPs]
      have h1 : e.1.factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        apply hqPs
        refine mem_biUnion.2 ⟨e.1, mem_union_left _ hv, ?_⟩
        exact Nat.mem_primeFactors.2 ⟨hq, hdvd, fun h0 ↦ hA.zero_notMem_V (h0 ▸ hv)⟩
      have h2 : e.2.factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        apply hqPs
        refine mem_biUnion.2 ⟨e.2, mem_union_right _ hw, ?_⟩
        exact Nat.mem_primeFactors.2 ⟨hq, hdvd, fun h0 ↦ hA.zero_notMem_W (h0 ▸ hw)⟩
      simp [h1, h2]
  -- a minimal near counterexample inside `E*`
  set S := Es.powerset.filter fun F ↦ IsNearCounterexample 1000 p0 ψ θ V W t C F with hS
  have hEsS : Es ∈ S := mem_filter.2 ⟨mem_powerset_self _, hprop1_mono Es hEsE hEs_big⟩
  obtain ⟨E', hE'S, hmin⟩ := S.exists_min_image Finset.card ⟨Es, hEsS⟩
  obtain ⟨hE'Es, hE'1⟩ := mem_filter.1 hE'S
  have hE'Es : E' ⊆ Es := mem_powerset.1 hE'Es
  have hE'E : E' ⊆ E := hE'Es.trans hEsE
  refine ⟨E', hE'E, hE'1, ?_, hprop3 E' hE'Es⟩
  -- property (2) by minimality
  have hK0 : (0 : ℝ) ≤ 1 / 2 * 1000 ^ P := by positivity
  set X' := measV ψ (E'.image Prod.fst) with hX'
  set Y' := measV θ (E'.image Prod.snd) with hY'
  set μ' := measE ψ θ E' with hμ'
  have hX'0 : 0 ≤ X' := measV_nonneg hψ _
  have hY'0 : 0 ≤ Y' := measV_nonneg hθ _
  have hμ'pos : 0 < μ' := by
    have h := hE'1
    unfold IsNearCounterexample at h
    refine lt_of_le_of_lt ?_ h
    exact mul_nonneg hK0 (rpow_nonneg (mul_nonneg (mul_nonneg (measV_nonneg hψ _)
      (measV_nonneg hθ _)) (exp_pos _).le) _)
  have hμ'le : μ' ≤ X' * Y' := by
    apply measE_le_mul_of_subset hψ hθ
    intro e he
    exact mem_product.2 ⟨mem_image_of_mem _ he, mem_image_of_mem _ he⟩
  have hX'pos : 0 < X' := by
    rcases eq_or_lt_of_le hX'0 with h | h
    · rw [← h, zero_mul] at hμ'le; linarith
    · exact h
  have hY'pos : 0 < Y' := by
    rcases eq_or_lt_of_le hY'0 with h | h
    · rw [← h, mul_zero] at hμ'le; linarith
    · exact h
  have hexp0 : 0 < exp (-(C * t)) := exp_pos _
  -- removing a subset that is still a near counterexample contradicts minimality
  have hsmaller : ∀ F ⊆ E', F ≠ E' → ¬ IsNearCounterexample 1000 p0 ψ θ V W t C F := by
    intro F hF hne h1F
    have hFS : F ∈ S := mem_filter.2 ⟨mem_powerset.2 (hF.trans hE'Es), h1F⟩
    have := hmin F hFS
    have hlt : F.card < E'.card := card_lt_card (ssubset_of_subset_of_ne hF hne)
    omega
  constructor
  · intro v hv
    by_contra hlt
    push Not at hlt
    set F := E'.filter fun e ↦ ¬ e.1 = v with hF
    have hFsub : F ⊆ E' := filter_subset _ _
    have hFne : F ≠ E' := by
      obtain ⟨e, he, hev⟩ := mem_image.1 hv
      intro hFE
      have : e ∈ F := hFE ▸ he
      exact (mem_filter.1 this).2 hev
    apply hsmaller F hFsub hFne
    set Γ := (E'.filter fun e ↦ e.1 = v).image Prod.snd with hΓ
    have hfib : measE ψ θ (E'.filter fun e ↦ e.1 = v) = phiWeight ψ v * measV θ Γ := by
      rw [measE, measV, hΓ, sum_image, mul_sum]
      · refine sum_congr rfl fun e he ↦ ?_
        rw [(mem_filter.1 he).2]
      · intro x hx y hy hxy
        exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) hxy
    have hμF : measE ψ θ F = μ' - phiWeight ψ v * measV θ Γ := by
      rw [← hfib, hμ', measE, measE, measE]
      rw [← sum_filter_add_sum_filter_not E' (fun e ↦ e.1 = v)]
      ring
    have hXF : measV ψ (F.image Prod.fst) ≤ X' - phiWeight ψ v := by
      rw [show X' = ∑ x ∈ E'.image Prod.fst, phiWeight ψ x from rfl, ← sum_erase_eq_sub hv]
      apply measV_mono hψ
      intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      obtain ⟨he', hev⟩ := mem_filter.1 he
      exact mem_erase.2 ⟨hev, mem_image_of_mem _ he'⟩
    have hYF : measV θ (F.image Prod.snd) ≤ Y' :=
      measV_mono hθ (image_subset_image hFsub)
    have hwv : phiWeight ψ v ≤ X' := single_le_sum (fun x _ ↦ phiWeight_nonneg hψ x) hv
    unfold IsNearCounterexample at hE'1 ⊢
    rw [hμF]
    have h1 : 1 / 2 * (1000 : ℝ) ^ P * (X' * (Y' * exp (-(C * t)))) ^ (3 / 4 : ℝ) < μ' := by
      rw [← mul_assoc]; exact hE'1
    have h2 : measV θ Γ * X' < 3 / 4 * μ' := hlt
    have := removal_ineq hK0 hX'pos (mul_nonneg hY'0 hexp0.le) (phiWeight_nonneg hψ v) hwv
      (measV_nonneg hψ _) hXF (mul_nonneg (measV_nonneg hθ _) hexp0.le)
      (mul_le_mul_of_nonneg_right hYF hexp0.le) h1 h2
    rw [← mul_assoc] at this
    exact this
  · intro w hw
    by_contra hlt
    push Not at hlt
    set F := E'.filter fun e ↦ ¬ e.2 = w with hF
    have hFsub : F ⊆ E' := filter_subset _ _
    have hFne : F ≠ E' := by
      obtain ⟨e, he, hew⟩ := mem_image.1 hw
      intro hFE
      have : e ∈ F := hFE ▸ he
      exact (mem_filter.1 this).2 hew
    apply hsmaller F hFsub hFne
    set Γ := (E'.filter fun e ↦ e.2 = w).image Prod.fst with hΓ
    have hfib : measE ψ θ (E'.filter fun e ↦ e.2 = w) = phiWeight θ w * measV ψ Γ := by
      rw [measE, measV, hΓ, sum_image, mul_sum]
      · refine sum_congr rfl fun e he ↦ ?_
        rw [(mem_filter.1 he).2]
        ring
      · intro x hx y hy hxy
        exact Prod.ext hxy ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    have hμF : measE ψ θ F = μ' - phiWeight θ w * measV ψ Γ := by
      rw [← hfib, hμ', measE, measE, measE]
      rw [← sum_filter_add_sum_filter_not E' (fun e ↦ e.2 = w)]
      ring
    have hYF : measV θ (F.image Prod.snd) ≤ Y' - phiWeight θ w := by
      rw [show Y' = ∑ x ∈ E'.image Prod.snd, phiWeight θ x from rfl, ← sum_erase_eq_sub hw]
      apply measV_mono hθ
      intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      obtain ⟨he', hew⟩ := mem_filter.1 he
      exact mem_erase.2 ⟨hew, mem_image_of_mem _ he'⟩
    have hXF : measV ψ (F.image Prod.fst) ≤ X' :=
      measV_mono hψ (image_subset_image hFsub)
    have hww : phiWeight θ w ≤ Y' := single_le_sum (fun x _ ↦ phiWeight_nonneg hθ x) hw
    unfold IsNearCounterexample at hE'1 ⊢
    rw [hμF]
    have h1 : 1 / 2 * (1000 : ℝ) ^ P * (Y' * (X' * exp (-(C * t)))) ^ (3 / 4 : ℝ) < μ' := by
      have : Y' * (X' * exp (-(C * t))) = X' * Y' * exp (-(C * t)) := by ring
      rw [this]; exact hE'1
    have h2 : measV ψ Γ * Y' < 3 / 4 * μ' := hlt
    have := removal_ineq hK0 hY'pos (mul_nonneg hX'0 hexp0.le) (phiWeight_nonneg hθ w) hww
      (measV_nonneg hθ _) hYF (mul_nonneg (measV_nonneg hψ _) hexp0.le)
      (mul_le_mul_of_nonneg_right hXF hexp0.le) h1 h2
    have heq : measV θ (F.image Prod.snd) * (measV ψ (F.image Prod.fst) * exp (-(C * t))) =
        measV ψ (F.image Prod.fst) * measV θ (F.image Prod.snd) * exp (-(C * t)) := by ring
    rw [heq] at this
    exact this

/-- **Proposition 2.1** (structure of a minimal counterexample, Hauke-Treuer–Vazquez–Walker). For
all large $p_0$, an admissible instance satisfying the minimality hypothesis but not the bound (1.9)
contains a subset $\mathcal{E}'$ with properties (1), (2) and (3). -/
theorem minimalCounterexampleStructure : MinimalCounterexampleStructure :=
  minimalCounterexampleStructure_of decayStatement bilinearStatement

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
