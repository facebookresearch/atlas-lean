/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.ShortcodeSpectrum
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Fourier expansion of shortcode functions

The transpose of the character table is the character table with domain and codomain exchanged.
Orthogonality in that direction gives Fourier inversion, including the normalizing constant.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset DiscreteConvolution

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)
local notation "HomV" p:arg q:arg => (Vec p →ₗ[𝔽₂] Vec q)

private noncomputable local instance instFintypeHomVec (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

private lemma hom_card (p q : ℕ) : Fintype.card (HomV p q) = 2 ^ (p * q) := by
  rw [Fintype.card_congr ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).symm.toEquiv]
  simp [← pow_mul, Nat.mul_comm]

private lemma sign_zero_one (x y : 𝔽₂) :
    (if x + y = 0 then (1 : ℝ) else -1) =
      (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
  have h : ∀ z : 𝔽₂, z = 0 ∨ z = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> norm_num
  decide

private noncomputable def traceChar {p q : ℕ} (X : HomV q p) : AddChar (HomV p q) ℝ where
  toFun := traceSign X
  map_zero_eq_one' := by simp [traceSign]
  map_add_eq_mul' T U := by simp only [traceSign, comp_add, map_add]; exact sign_zero_one _ _

private lemma traceChar_eq_zero {p q : ℕ} {X : HomV q p} : traceChar X = 0 ↔ X = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro b
    funext i
    let a : Vec p →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj i
    have he : X.comp (a.smulRight b) = a.smulRight (X b) := by ext x; simp
    have hx := congrArg (fun ψ : AddChar (HomV p q) ℝ ↦ ψ (a.smulRight b)) h
    change (if trace 𝔽₂ (Vec p) (X.comp (a.smulRight b)) = 0 then (1 : ℝ) else -1) = 1 at hx
    rw [he, trace_smulRight] at hx
    by_contra hne
    change (X b) i ≠ 0 at hne
    change (if (X b) i = 0 then (1 : ℝ) else -1) = 1 at hx
    norm_num [hne] at hx
  · rintro rfl
    ext T
    change traceSign 0 T = 1
    simp [traceSign]

open Classical in
private lemma traceSign_orth {p q : ℕ} (X Y : HomV q p) :
    ∑ T : HomV p q, traceSign X T * traceSign Y T = if X = Y then (2 : ℝ) ^ (p * q) else 0 := by
  classical
  have hsub : ∀ x y : 𝔽₂, x - y = x + y := by decide
  have hprod (T : HomV p q) : traceSign X T * traceSign Y T = traceChar (X - Y) T := by
    change _ = traceSign (X - Y) T
    simp only [traceSign, sub_comp, map_sub, hsub]
    exact (sign_zero_one _ _).symm
  simp only [hprod, AddChar.sum_eq_ite, traceChar_eq_zero, sub_eq_zero, hom_card, Nat.cast_pow,
    Nat.cast_ofNat]

/-- **Fourier coefficient on binary linear maps.** For a real function $f$ on maps
$T:\mathbb F_2^p\to\mathbb F_2^q$ and a reverse map $X$, its coefficient at $X$ is the uniform
average of $f(T)(-1)^{\operatorname{tr}(XT)}$ over all $2^{pq}$ maps $T$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21)][ellis2022linear]. -/
noncomputable def shortcodeCoeff {p q : ℕ} (f : HomV p q → ℝ) (X : HomV q p) : ℝ :=
  (∑ᶠ T, f T * traceSign X T) / 2 ^ (p * q)

private lemma traceSign_swap {p q : ℕ} (X : HomV q p) (T : HomV p q) :
    traceSign X T = traceSign T X := by
  simp only [traceSign, trace_comp_comm' (R := 𝔽₂) T X]

/-- **Fourier inversion on binary linear maps.** Every real function on the linear maps
$T:\mathbb F_2^p\to\mathbb F_2^q$ is recovered pointwise by summing its uniform Fourier
coefficient at each $X:\mathbb F_2^q\to\mathbb F_2^p$ times $(-1)^{\operatorname{tr}(XT)}$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21)][ellis2022linear]. -/
theorem shortcode_fourier_inversion {p q : ℕ} (f : HomV p q → ℝ) (T : HomV p q) :
    (∑ᶠ X, shortcodeCoeff f X * traceSign X T) = f T := by
  classical
  have hpair (B : HomV p q) : ∑ X : HomV q p, traceSign X B * traceSign X T =
      if B = T then (2 : ℝ) ^ (p * q) else 0 := by
    simpa only [traceSign_swap (T := B), traceSign_swap (T := T), Nat.mul_comm q p] using
      traceSign_orth B T
  simp only [shortcodeCoeff, finsum_eq_sum_of_fintype, div_mul_eq_mul_div, ← Finset.sum_div,
    Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, hpair, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', mul_div_cancel_right₀]

private lemma corr_series {p q : ℕ} (f : HomV p q → ℝ) (c : HomV q p → ℝ) :
    (∑ T, f T * ∑ X, c X * traceSign X T) / 2 ^ (p * q) = ∑ X, c X * shortcodeCoeff f X := by
  classical
  simp only [shortcodeCoeff, finsum_eq_sum_of_fintype, ← mul_div_assoc, Finset.mul_sum,
    ← Finset.sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro X _
  exact sum_congr rfl fun T _ ↦ mul_left_comm _ _ _

/-- **Parseval identity for the binary shortcode Fourier transform.** The uniform mean of $f^2$
on the linear maps from $\mathbb F_2^p$ to $\mathbb F_2^q$ equals the sum of the squares of its
Fourier coefficients over maps in the reverse direction, for every real function $f$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21)][ellis2022linear]. -/
theorem shortcode_parseval {p q : ℕ} (f : HomV p q → ℝ) :
    (∑ᶠ T, (f T) ^ 2) / 2 ^ (p * q) = ∑ᶠ X : HomV q p, (shortcodeCoeff f X) ^ 2 := by
  have hinv (T : HomV p q) := shortcode_fourier_inversion f T
  simp only [finsum_eq_sum_of_fintype] at hinv ⊢
  simpa only [hinv, sq] using corr_series f (shortcodeCoeff f)

private lemma walk_series {p q : ℕ} (f : HomV p q → ℝ) (T : HomV p q) :
    shortcodeWalk f T = ∑ X : HomV q p,
      (rankOneMultiplier p q (finrank 𝔽₂ (range X)) * shortcodeCoeff f X) * traceSign X T := by
  classical
  have hinv (H : {H : HomV p q // finrank 𝔽₂ (range H) = 1}) :=
    (shortcode_fourier_inversion f (T + H.val)).symm
  simp only [finsum_eq_sum_of_fintype] at hinv
  rw [shortcodeWalk, finsum_eq_sum_of_fintype]
  simp_rw [hinv]
  rw [sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro X _
  rw [← Finset.mul_sum, mul_div_assoc, ← finsum_eq_sum_of_fintype]
  change shortcodeCoeff f X * shortcodeWalk (traceSign X) T = _
  rw [shortcodeWalk_traceSign]
  ring

/-- **Shortcode walk correlation by frequency rank.** For every real function $f$ on maps
$T:\mathbb F_2^p\to\mathbb F_2^q$, let $Kf$ average over rank-one moves from $T$, giving zero
when there are no moves. The uniform mean of $f(T)Kf(T)$ equals the sum over reverse maps $X$
of the binary rank-one multiplier at $\operatorname{rank}X$ times $\widehat f(X)^2$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (proof of Theorem 69)][ellis2022linear]. -/
theorem shortcode_walk_correlation {p q : ℕ} (f : HomV p q → ℝ) :
    (∑ᶠ T, f T * shortcodeWalk f T) / 2 ^ (p * q) =
      ∑ᶠ X : HomV q p, rankOneMultiplier p q (finrank 𝔽₂ (range X)) * (shortcodeCoeff f X) ^ 2 := by
  simp only [finsum_eq_sum_of_fintype, walk_series]
  simpa only [sq, mul_assoc] using corr_series f
    (fun X ↦ rankOneMultiplier p q (finrank 𝔽₂ (range X)) * shortcodeCoeff f X)

open Classical in
/-- **Nonconstant low-rank weight of a shortcode function.** For a real function $f$ on
binary linear maps $\mathbb F_2^p\to\mathbb F_2^q$ and a natural cutoff $D$, this is the sum
of $\widehat f(X)^2$ over nonzero reverse maps of rank at most $D$. The sum is zero for $D=0$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Theorem 69, excluding rank zero)][ellis2022linear]. -/
noncomputable def lowRankWeight {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) : ℝ :=
  ∑ᶠ X : HomV q p, if X ≠ 0 ∧ finrank 𝔽₂ (range X) ≤ D then (shortcodeCoeff f X) ^ 2 else 0

open Classical in
private lemma weight_majorant {p q : ℕ} (f : HomV p q → ℝ) (X : HomV q p) (D : ℕ) :
    rankOneMultiplier p q (finrank 𝔽₂ (range X)) * (shortcodeCoeff f X) ^ 2 ≤
      (if X = 0 then (shortcodeCoeff f 0) ^ 2 else 0) +
      (if X ≠ 0 ∧ finrank 𝔽₂ (range X) ≤ D then (shortcodeCoeff f X) ^ 2 else 0) +
      (1 / (2 : ℝ) ^ (D + 1)) * (shortcodeCoeff f X) ^ 2 := by
  classical
  let d := finrank 𝔽₂ (range X)
  have hd : d ≤ q := by
    have hr := X.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at hr
    dsimp [d]
    omega
  have hle := rankOneMultiplier_le p q d hd
  have hunit : rankOneMultiplier p q d ≤ 1 :=
    hle.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have hu := mul_le_mul_of_nonneg_right hunit (sq_nonneg (shortcodeCoeff f X))
  have hpos : 0 ≤ (1 / (2 : ℝ) ^ (D + 1)) * (shortcodeCoeff f X) ^ 2 := by positivity
  change rankOneMultiplier p q d * _ ≤ (if X = 0 then _ else _) +
    (if X ≠ 0 ∧ d ≤ D then _ else _) + _
  have huv := hu.trans (le_add_of_nonneg_right hpos)
  by_cases hX : X = 0
  · simpa [hX] using huv
  · by_cases hD : d ≤ D
    · simpa [hX, hD] using huv
    · have htail : rankOneMultiplier p q d ≤ 1 / (2 : ℝ) ^ (D + 1) := by
        apply hle.trans
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      simpa [hX, hD] using mul_le_mul_of_nonneg_right htail (sq_nonneg (shortcodeCoeff f X))

/-- **Low-rank weight forced by shortcode retention.** Let $f$ take only the values $0,1$ on
linear maps from $\mathbb F_2^p$ to $\mathbb F_2^q$, let $\mu$ be its uniform mean, and let
$K$ be the normalized rank-one walk (zero if there are no moves). If the uniform mean of
$fKf$ is at least $\eta\mu$, then for every natural $D$ the sum of squared Fourier coefficients
on nonzero ranks at most $D$ is at least $\mu(\eta-\mu-2^{-(D+1)})$. No division by $\mu$ is
needed, so this also applies to the empty set.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Theorem 69; cutoff derived here)][ellis2022linear]. -/
theorem lowRankWeight_ge_of_retention {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) (η : ℝ)
    (hf : ∀ T, f T = 0 ∨ f T = 1)
    (hη : η * shortcodeCoeff f 0 ≤ (∑ᶠ T, f T * shortcodeWalk f T) / 2 ^ (p * q)) :
    shortcodeCoeff f 0 * (η - shortcodeCoeff f 0 - 1 / 2 ^ (D + 1)) ≤ lowRankWeight f D := by
  classical
  have hs (T : HomV p q) : f T ^ 2 = f T := by rcases hf T with h | h <;> simp [h]
  have he : (∑ X : HomV q p, (shortcodeCoeff f X) ^ 2) = shortcodeCoeff f 0 := by
    have hp := (shortcode_parseval f).symm
    simp only [hs, finsum_eq_sum_of_fintype] at hp
    rw [hp, shortcodeCoeff]
    simp [finsum_eq_sum_of_fintype, traceSign]
  rw [shortcode_walk_correlation, finsum_eq_sum_of_fintype] at hη
  have hsum := sum_le_sum (s := univ) (fun X _ ↦ weight_majorant f X D)
  simp only [sum_add_distrib, ← Finset.mul_sum, he] at hsum
  have hzero : (∑ X : HomV q p, if X = 0 then (shortcodeCoeff f 0) ^ 2 else 0) =
      (shortcodeCoeff f 0) ^ 2 := by simp
  rw [hzero] at hsum
  rw [lowRankWeight, finsum_eq_sum_of_fintype]
  linarith [hη.trans hsum]

open Classical in
/-- **Low-rank Fourier projection.** For a real function on the binary linear maps
$\mathbb F_2^p\to\mathbb F_2^q$, retain precisely the Fourier terms indexed by reverse maps
of rank at most $D$, including the zero frequency.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Theorem 5 and Corollary 21)][ellis2022linear]. -/
noncomputable def shortcodeLowProjection {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) (T : HomV p q) : ℝ :=
  ∑ᶠ X : HomV q p, (if finrank 𝔽₂ (range X) ≤ D then shortcodeCoeff f X else 0) * traceSign X T

private lemma coeff_series {p q : ℕ} (c : HomV q p → ℝ) (Y : HomV q p) :
    shortcodeCoeff (fun T ↦ ∑ X, c X * traceSign X T) Y = c Y := by
  classical
  simp only [shortcodeCoeff, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, traceSign_orth, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', mul_div_cancel_right₀]

private lemma projection_pair {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) :
    (∑ᶠ T, f T * shortcodeLowProjection f D T) / 2 ^ (p * q) =
      (∑ᶠ T, (shortcodeLowProjection f D T) ^ 2) / 2 ^ (p * q) := by
  classical
  let c (X : HomV q p) := if finrank 𝔽₂ (range X) ≤ D then shortcodeCoeff f X else 0
  have he (T : HomV p q) : shortcodeLowProjection f D T = ∑ X, c X * traceSign X T :=
    finsum_eq_sum_of_fintype _
  have hc (X : HomV q p) : shortcodeCoeff (shortcodeLowProjection f D) X = c X := by
    simpa only [funext he] using coeff_series c X
  rw [shortcode_parseval]
  simp only [finsum_eq_sum_of_fintype, he, corr_series, hc]
  exact sum_congr rfl fun X _ ↦ by by_cases h : finrank 𝔽₂ (range X) ≤ D <;> simp [c, h, sq]

private lemma lowRankWeight_le_sq_projection {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) :
    lowRankWeight f D ≤ (∑ᶠ T, (shortcodeLowProjection f D T) ^ 2) / 2 ^ (p * q) := by
  classical
  rw [← projection_pair, lowRankWeight]
  simp only [shortcodeLowProjection, finsum_eq_sum_of_fintype, corr_series]
  apply sum_le_sum
  intro X _
  by_cases hd : finrank 𝔽₂ (range X) ≤ D <;> by_cases hz : X = 0 <;>
    simp [hd, hz, sq, mul_self_nonneg]

private lemma indicator_pairing_fourth {I : Type*} [Fintype I] (f g : I → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) :
    (∑ i, f i * g i) ^ 4 ≤ (∑ i, f i) ^ 3 * ∑ i, (g i) ^ 4 := by
  have h0 (i : I) : 0 ≤ f i := by rcases hf i with h | h <;> simp [h]
  have h2 (i : I) : (f i) ^ 2 = f i := by rcases hf i with h | h <;> simp [h]
  have cs (u : I → ℝ) : (∑ i, f i * u i) ^ 2 ≤ (∑ i, f i) * ∑ i, f i * (u i) ^ 2 := by
    have hu (i : I) : f i * (f i * u i) = f i * u i := by rcases hf i with h | h <;> simp [h]
    simpa only [hu, mul_pow, h2] using sum_mul_sq_le_sq_mul_sq univ f (fun i ↦ f i * u i)
  have hsecond := cs (fun i ↦ (g i) ^ 2)
  simp only [← pow_mul] at hsecond
  have hsum : 0 ≤ ∑ i, f i := sum_nonneg fun i _ ↦ h0 i
  have hlast : (∑ i, f i * (g i) ^ 4) ≤ ∑ i, (g i) ^ 4 := by
    apply sum_le_sum
    intro i _
    rcases hf i with h | h
    · rw [h, zero_mul]
      positivity
    · simp [h]
  calc
    _ = ((∑ i, f i * g i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, f i) * ∑ i, f i * (g i) ^ 2) ^ 2 := by
      exact pow_le_pow_left₀ (sq_nonneg _) (cs g) _
    _ = (∑ i, f i) ^ 2 * (∑ i, f i * (g i) ^ 2) ^ 2 := by rw [mul_pow]
    _ ≤ (∑ i, f i) ^ 2 * ((∑ i, f i) * ∑ i, (g i) ^ 4) := by
      gcongr
      exact hsecond.trans (mul_le_mul_of_nonneg_left hlast hsum)
    _ = _ := by ring

/-- **Fourth-moment control of low-rank weight.** Let $f$ be an indicator on binary maps
$\mathbb F_2^p\to\mathbb F_2^q$, with uniform density $\mu$. Write $g$ for its projection to
ranks at most $D$, and $w$ for the squared Fourier weight on nonzero ranks at most $D$.
Then $w^4\le\mu^3\mathbb E[g^4]$, including when $\mu=0$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 66; cutoff form derived here)][ellis2022linear]. -/
theorem lowRankWeight_fourth_le {p q : ℕ} (f : HomV p q → ℝ) (hf : ∀ T, f T = 0 ∨ f T = 1)
    (D : ℕ) : lowRankWeight f D ^ 4 ≤ shortcodeCoeff f 0 ^ 3 *
      ((∑ᶠ T, (shortcodeLowProjection f D T) ^ 4) / 2 ^ (p * q)) := by
  classical
  let g := shortcodeLowProjection f D
  have hw : 0 ≤ lowRankWeight f D := by
    rw [lowRankWeight, finsum_eq_sum_of_fintype]
    exact sum_nonneg fun X _ ↦ by split <;> positivity
  apply (pow_le_pow_left₀ hw (lowRankWeight_le_sq_projection f D) 4).trans
  rw [← projection_pair]
  change ((∑ᶠ T, f T * g T) / (2 : ℝ) ^ (p * q)) ^ 4 ≤ _
  have hμ : shortcodeCoeff f 0 = (∑ T, f T) / 2 ^ (p * q) := by
    simp [shortcodeCoeff, traceSign, finsum_eq_sum_of_fintype]
  simp only [hμ, finsum_eq_sum_of_fintype, div_pow, div_mul_div_comm]
  rw [← pow_succ]
  exact div_le_div_of_nonneg_right (indicator_pairing_fourth f g hf) (by positivity)

private lemma sq_projection_le_mean {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ)
    (hf : ∀ T, f T = 0 ∨ f T = 1) :
    (∑ᶠ T, (shortcodeLowProjection f D T) ^ 2) / 2 ^ (p * q) ≤ shortcodeCoeff f 0 := by
  classical
  have hs (T : HomV p q) : (f T) ^ 2 = f T := by rcases hf T with h | h <;> simp [h]
  have hm : shortcodeCoeff f 0 = (∑ᶠ T, (f T) ^ 2) / 2 ^ (p * q) := by
    simp [hs, shortcodeCoeff, traceSign]
  rw [← projection_pair, hm, shortcode_parseval]
  simp only [shortcodeLowProjection, finsum_eq_sum_of_fintype, corr_series]
  exact sum_le_sum fun X _ ↦ by split <;> simp [sq, mul_self_nonneg]

/-- **Low-rank consequence of a restriction-sensitive fourth-moment estimate.** Let $f$ be
an indicator on binary maps $\mathbb F_2^p\to\mathbb F_2^q$, of density $\mu$. Write $g$ for
its projection to ranks at most $D$. If $B\ge0$ and $\mathbb E[g^4]\le B\mathbb E[g^2]$, then
the squared Fourier weight $w$ on nonzero ranks at most $D$ satisfies $w^4\le B\mu^4$. This
implication does not assume, or assert, a bound on $B$ from restriction densities.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollaries 66 and 67; cutoff form)][ellis2022linear]. -/
theorem lowRankWeight_le_of_fourth_moment {p q : ℕ} (f : HomV p q → ℝ)
    (hf : ∀ T, f T = 0 ∨ f T = 1) (D : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hfour : (∑ᶠ T, (shortcodeLowProjection f D T) ^ 4) / 2 ^ (p * q) ≤
      B * ((∑ᶠ T, (shortcodeLowProjection f D T) ^ 2) / 2 ^ (p * q))) :
    lowRankWeight f D ^ 4 ≤ B * (shortcodeCoeff f 0) ^ 4 := by
  have hμ : 0 ≤ shortcodeCoeff f 0 := by
    simp only [shortcodeCoeff, finsum_eq_sum_of_fintype, traceSign, zero_comp, map_zero,
      ↓reduceIte, mul_one]
    exact div_nonneg (sum_nonneg fun T _ ↦ by rcases hf T with h | h <;> simp [h]) (by positivity)
  have hb := hfour.trans (mul_le_mul_of_nonneg_left (sq_projection_le_mean f D hf) hB)
  calc
    _ ≤ _ := lowRankWeight_fourth_le f hf D
    _ ≤ (shortcodeCoeff f 0) ^ 3 * (B * shortcodeCoeff f 0) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hμ _)
    _ = _ := by ring

/-- **Character law for the trace sign.** For a reverse map $X$ and binary linear maps $T,U$
between the same two coordinate spaces, $\chi_X(T+U)=\chi_X(T)\chi_X(U)$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Proposition 20)][ellis2022linear]. -/
theorem traceSign_add {p q : ℕ} (X : HomV q p) (T U : HomV p q) :
    traceSign X (T + U) = traceSign X T * traceSign X U :=
  (traceChar X).map_add_eq_mul T U

open Classical in
/-- **Fourier coefficient of a reindexed character sum.** Let $I$ be a finite index set, with
weights $c_i\in\mathbb R$ and reverse frequencies $Y_i:\mathbb F_2^q\to\mathbb F_2^p$.
In $\sum_i c_i\chi_{Y_i}$ the Fourier coefficient at $X$ equals $\sum_{i:Y_i=X}c_i$;
repeated frequencies are allowed and an empty sum has value zero.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21; reindexing derived here)][ellis2022linear]. -/
theorem shortcodeCoeff_reindex {p q : ℕ} {I : Type*} [Finite I] (c : I → ℝ) (Y : I → HomV q p)
    (X : HomV q p) : shortcodeCoeff (fun T ↦ ∑ᶠ i, c i * traceSign (Y i) T) X =
      ∑ᶠ i, if Y i = X then c i else 0 := by
  classical
  let instI := Fintype.ofFinite I
  simp only [shortcodeCoeff, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum, traceSign_orth, mul_ite, mul_zero, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  split <;> simp

open Classical in
/-- **Fourier coefficients after a rank cutoff.** For a real function $f$ on binary linear
maps and a cutoff $D$, the coefficient at a reverse map $X$ is unchanged if
$\operatorname{rank}X\le D$ and is zero otherwise.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21 and Theorem 5)][ellis2022linear]. -/
theorem shortcodeCoeff_lowProjection {p q : ℕ} (f : HomV p q → ℝ) (D : ℕ) (X : HomV q p) :
    shortcodeCoeff (shortcodeLowProjection f D) X =
      if finrank 𝔽₂ (range X) ≤ D then shortcodeCoeff f X else 0 := by
  classical
  let c (Y : HomV q p) := if finrank 𝔽₂ (range Y) ≤ D then shortcodeCoeff f Y else 0
  have he (T : HomV p q) : shortcodeLowProjection f D T = ∑ Y, c Y * traceSign Y T :=
    finsum_eq_sum_of_fintype _
  rw [funext he]
  exact coeff_series c X

/-- **Frequency self-convolution.** For a real array $c$ indexed by binary linear maps, its
discrete self-convolution at $X$ is $\sum_Y c(Y)c(X-Y)$, with no normalization on this frequency
sum.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5, before Lemma 47)][ellis2022linear]. -/
theorem addRingConvolution_self_apply {p q : ℕ} (c : HomV p q → ℝ) (X : HomV p q) :
    addRingConvolution c c X = ∑ᶠ Y, c Y * c (X - Y) := by
  let e : HomV p q ≃ addFiber X :=
    { toFun := fun Y ↦ ⟨(Y, X - Y), mem_addFiber.mpr (add_sub_cancel Y X)⟩
      invFun := fun z ↦ z.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext
        (Prod.ext rfl (sub_eq_of_eq_add' (mem_addFiber.mp z.property).symm)) }
  rw [addRingConvolution_apply, ← e.tsum_eq, tsum_eq_finsum (Set.toFinite _)]
  rfl

/-- **Squaring is self-convolution on frequencies.** For a real function $f$ on binary linear
maps, the Fourier coefficient of $f^2$ at $X$ is $\sum_Y\widehat f(Y)\widehat f(X-Y)$,
where the coefficients use the uniform mean on the original space.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§5, before Lemma 47)][ellis2022linear]. -/
theorem shortcodeCoeff_sq {p q : ℕ} (f : HomV p q → ℝ) (X : HomV q p) :
    shortcodeCoeff (fun T ↦ f T ^ 2) X =
      addRingConvolution (shortcodeCoeff f) (shortcodeCoeff f) X := by
  classical
  let c := shortcodeCoeff f
  have hsign (A B : HomV q p) (T : HomV p q) :
      traceSign (A + B) T = traceSign A T * traceSign B T := by
    rw [traceSign_swap (A + B) T, traceSign_add, traceSign_swap T A, traceSign_swap T B]
  have he (T : HomV p q) : f T ^ 2 = ∑ᶠ z : HomV q p × HomV q p,
      (c z.1 * c z.2) * traceSign (z.1 + z.2) T := by
    conv_lhs => rw [← shortcode_fourier_inversion f T, finsum_eq_sum_of_fintype, sq, sum_mul_sum]
    rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro B _
    rw [hsign]; dsimp only [c]; ring
  rw [funext he, shortcodeCoeff_reindex]
  simp only [addRingConvolution_self_apply, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro A _
  have eqv (B : HomV q p) : A + B = X ↔ B = X - A := by rw [eq_sub_iff_add_eq, add_comm B A]
  simp [eqv, c]

/-- **Fourier synthesis on binary linear maps.** A real array $c$ on reverse maps specifies the
function $T\mapsto\sum_X c(X)\chi_X(T)$ on the forward maps, with no additional scalar factor.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21)][ellis2022linear]. -/
noncomputable def frequencySeries {p q : ℕ} (c : HomV q p → ℝ) (T : HomV p q) : ℝ :=
  ∑ᶠ X, c X * traceSign X T

/-- **Analysis after synthesis.** The uniform Fourier coefficients of the binary shortcode
series with real coefficient array $c$ recover $c$ at every reverse frequency.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Corollary 21)][ellis2022linear]. -/
theorem shortcodeCoeff_frequencySeries {p q : ℕ} (c : HomV q p → ℝ) :
    shortcodeCoeff (frequencySeries c) = c := by
  have hh (T : HomV p q) : frequencySeries c T = ∑ X, c X * traceSign X T :=
    finsum_eq_sum_of_fintype _
  funext X
  rw [funext hh]
  exact coeff_series c X

/-- **Pure rank component.** The degree-$d$ component of a real binary shortcode function
retains only frequencies of rank exactly $d$, giving zero if there are no such frequencies.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§3.3, Fourier degree)][ellis2022linear]. -/
noncomputable def rankLayer {p q : ℕ} (f : HomV p q → ℝ) (d : ℕ) : HomV p q → ℝ :=
  frequencySeries fun X ↦ if finrank 𝔽₂ (range X) = d then shortcodeCoeff f X else 0

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
