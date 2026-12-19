/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.AjtaiRelaxedBinding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-case norm bounds for folding lattice witnesses

Without norm reduction, this module establishes the single-fold bound
$\|w_1 + c \cdot w_2\|_\infty \le (1 + \gamma) B$, the exponential upper bound
$(1 + \gamma)^k B$ for binary-tree folding, and the linear upper bound $(1 + k \gamma) B$
for folding in fresh bounded witnesses, together with their strict budget consequences
below a threshold $\beta$.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and
Its Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257,
Section 1 (contributions).
-/

@[expose] public section

open Polynomial
open scoped NNReal

namespace Cslib.Crypto.Protocols.LatticeFolding

private lemma coeff_norm_nonneg {f : ℤ[X]} (hf : f.Monic) (a : AdjoinRoot f) :
    0 ≤ AdjoinRoot.coeffSupNorm hf a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [AdjoinRoot.coeffSupNorm_mk]
  exact norm_nonneg _

private lemma centered_coeff {q : ℕ} (p : (ZMod q)[X]) (i : ℕ) :
    (p.sum fun k c => monomial k c.valMinAbs).coeff i = (p.coeff i).valMinAbs := by
  classical
  rw [coeff_sum]
  simp only [sum_def, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    simp [h]

private lemma centered_cast_norm_le {q : ℕ} [NeZero q] (z : ℤ) :
    ‖(z : ZMod q).valMinAbs‖ ≤ ‖z‖ := by
  have h := ZMod.natAbs_min_of_le_div_two q (z : ZMod q).valMinAbs z
    (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  rw [Int.norm_eq_abs, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast (show |(z : ZMod q).valMinAbs| ≤ |z| from by
    simpa only [Int.abs_eq_natAbs, Nat.cast_le] using h)

private lemma centered_map_norm_le {q : ℕ} [NeZero q] {f : ℤ[X]} (hf : f.Monic)
    (a : AdjoinRoot f) :
    AdjoinRoot.coeffSupNorm hf
        (AdjoinRoot.centeredLift hf (AdjoinRoot.map (Int.castRingHom (ZMod q)) f _ dvd_rfl a)) ≤
      AdjoinRoot.coeffSupNorm hf a := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
  have hm : AdjoinRoot.map (Int.castRingHom (ZMod q)) f _ dvd_rfl (AdjoinRoot.mk f p) =
      AdjoinRoot.mk (f.map (Int.castRingHom (ZMod q))) (p.map (Int.castRingHom (ZMod q))) := by
    simp only [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
      ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  rw [hm, AdjoinRoot.centeredLift_mk, ← map_modByMonic _ hf]
  let r := p %ₘ f
  let s := (r.map (Int.castRingHom (ZMod q))).sum fun k c => monomial k c.valMinAbs
  have hs : s.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, degree_lt_iff_coeff_zero]
    intro i hi
    rw [centered_coeff, coeff_map]
    have hr : r.coeff i = 0 := by
      apply coeff_eq_zero_of_degree_lt
      exact (degree_modByMonic_lt p hf).trans_le (by
        rw [degree_eq_natDegree hf.ne_zero]
        exact_mod_cast hi)
    simp [hr]
  rw [AdjoinRoot.coeffSupNorm_mk, AdjoinRoot.coeffSupNorm_mk,
    (modByMonic_eq_self_iff hf).2 hs]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  rw [centered_coeff, coeff_map]
  exact (centered_cast_norm_le _).trans
    (norm_le_pi_norm (fun i : Fin f.natDegree => (p %ₘ f).coeff i) i)

private noncomputable def ajtaiReduce {q j : ℕ} :
    AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) →+* AjtaiRing q j :=
  AdjoinRoot.map (Int.castRingHom (ZMod q)) (X ^ (2 ^ j) + 1)
    (X ^ (2 ^ j) + 1) (by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact dvd_rfl)

private lemma centered_roundtrip {q : ℕ} {f : ℤ[X]} (hf : f.Monic)
    {g : (ZMod q)[X]} (hfg : f.map (Int.castRingHom (ZMod q)) = g) (a : AdjoinRoot g) :
    AdjoinRoot.map (Int.castRingHom (ZMod q)) f g (by rw [hfg])
      (AdjoinRoot.centeredLift hf (Eq.mp (congrArg AdjoinRoot hfg.symm) a)) = a := by
  subst g
  exact AdjoinRoot.map_centeredLift hf a

private lemma centered_map_norm_le' {q : ℕ} [NeZero q] {f : ℤ[X]} (hf : f.Monic)
    {g : (ZMod q)[X]} (hfg : f.map (Int.castRingHom (ZMod q)) = g) (a : AdjoinRoot f) :
    AdjoinRoot.coeffSupNorm hf (AdjoinRoot.centeredLift hf
      (Eq.mp (congrArg AdjoinRoot hfg.symm)
        (AdjoinRoot.map (Int.castRingHom (ZMod q)) f g (by rw [hfg]) a))) ≤
      AdjoinRoot.coeffSupNorm hf a := by
  subst g
  exact centered_map_norm_le hf a

set_option backward.isDefEq.respectTransparency false in
private lemma reduce_lift {q j : ℕ} (a : AjtaiRing q j) :
    ajtaiReduce (ajtaiLift a) = a := by
  unfold ajtaiReduce ajtaiLift
  exact centered_roundtrip (q := q) (f := (X ^ (2 ^ j) + 1 : ℤ[X]))
    (g := (X ^ (2 ^ j) + 1 : (ZMod q)[X])) (ajtaiMonic j)
    (by simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]) a

set_option backward.isDefEq.respectTransparency false in
private lemma lift_reduce_norm_le {q j : ℕ} [NeZero q]
    (a : AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X])) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (ajtaiReduce (q := q) a)) ≤
      AdjoinRoot.coeffSupNorm (ajtaiMonic j) a := by
  have hfg : (X ^ (2 ^ j) + 1 : ℤ[X]).map (Int.castRingHom (ZMod q)) =
      (X ^ (2 ^ j) + 1 : (ZMod q)[X]) := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  exact centered_map_norm_le' (q := q) (ajtaiMonic j) hfg a

private lemma coordinate_norm_le {q j m : ℕ} (w : Fin m → AjtaiRing q j) (i : Fin m) :
    AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i)) ≤ ajtaiVectorNorm w := by
  apply (Real.le_coe_toNNReal _).trans
  exact_mod_cast (Finset.le_sup (f := fun i =>
    (AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i))).toNNReal) (Finset.mem_univ i))

private lemma vector_norm_le {q j m : ℕ} (w : Fin m → AjtaiRing q j) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ i, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w i)) ≤ K) :
    ajtaiVectorNorm w ≤ K := by
  rw [ajtaiVectorNorm, ← Real.coe_toNNReal K hK]
  exact_mod_cast (Finset.sup_le fun i _ => Real.toNNReal_le_toNNReal (h i))

/-- Single-fold vector norm bound: `‖w₁ + c • w₂‖∞ ≤ B₁ + γ * B₂` when `‖w₁‖∞ ≤ B₁`,
`‖w₂‖∞ ≤ B₂`, and `‖c‖op ≤ γ`. -/
private lemma singleFold_norm_le {q j m : ℕ} [NeZero q]
    (B₁ B₂ γ : ℝ) (hB₁ : 0 ≤ B₁) (hγ : 0 ≤ γ)
    (w₁ w₂ : Fin m → AjtaiRing q j)
    (hw₁ : ajtaiVectorNorm w₁ ≤ B₁) (hw₂ : ajtaiVectorNorm w₂ ≤ B₂)
    (c : AjtaiRing q j) (hc : AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift c) ≤ γ) :
    ajtaiVectorNorm (w₁ + c • w₂) ≤ B₁ + γ * B₂ := by
  have hB₂ : 0 ≤ B₂ := (NNReal.coe_nonneg _).trans hw₂
  apply vector_norm_le _ _ (add_nonneg hB₁ (mul_nonneg hγ hB₂))
  intro i
  let lifted := ajtaiLift (w₁ i) + ajtaiLift c * ajtaiLift (w₂ i)
  have hr : ajtaiReduce lifted = (w₁ + c • w₂) i := by
    simp only [lifted, map_add, map_mul, reduce_lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w₁ i)) ≤ B₁ :=
    (coordinate_norm_le w₁ i).trans hw₁
  have h2 : AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w₂ i)) ≤ B₂ :=
    (coordinate_norm_le w₂ i).trans hw₂
  calc
    AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift ((w₁ + c • w₂) i))
      ≤ AdjoinRoot.coeffSupNorm (ajtaiMonic j) lifted := by
        rw [← hr]
        exact lift_reduce_norm_le lifted
    _ ≤ AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w₁ i)) +
          AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift c) *
            AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (w₂ i)) :=
        AdjoinRoot.coeffSupNorm_add_mul_le (ajtaiMonic j) _ _ _
    _ ≤ B₁ + γ * B₂ :=
        add_le_add h1 (mul_le_mul hc h2 (coeff_norm_nonneg _ _) hγ)

/-- **Worst-case norm bounds for folding lattice witnesses under operator-norm bounds.** Let
$q > 0$, $j, m \in \mathbb{N}$, $B \ge 0$, and $\gamma \ge 0$, and let $\mathcal{C}$ be a finite
set of challenges in $(\mathbb{Z}/q\mathbb{Z})[X]/(X^{2^j}+1)$ whose lifted multiplication
operator norms are all at most $\gamma$; $\mathcal{C}$ need not be a strong sampling set. Vector
norms are `ajtaiVectorNorm`, the maximum coefficient norm of the centered lifts.

1. If $w_1$ and $w_2$ have norm at most $B$ and $c \in \mathcal{C}$, then $w_1 + c \cdot w_2$ has
   norm at most $(1 + \gamma) B$.
2. If every leaf $W(0, n)$ has norm at most $B$ and
   $W(i + 1, n) = W(i, 2n) + c_{\mathrm{lev}}(i, n) \cdot W(i, 2n + 1)$ with every
   $c_{\mathrm{lev}}(i, n) \in \mathcal{C}$, then every $W(k, n)$ has norm at most
   $(1 + \gamma)^k B$.
3. If $w_{\mathrm{step}}(0)$ and every $v(i)$ have norm at most $B$ and
   $w_{\mathrm{step}}(i + 1) = w_{\mathrm{step}}(i) + c_{\mathrm{step}}(i) \cdot v(i)$ with every
   $c_{\mathrm{step}}(i) \in \mathcal{C}$, then every $w_{\mathrm{step}}(k)$ has norm at most
   $(1 + k\gamma) B$.
4. If $(1 + \gamma)^k B < \beta$, then every $W(i, n)$ with $i \le k$ has norm strictly below
   $\beta$, and if $(1 + k\gamma) B < \beta$, then every $w_{\mathrm{step}}(i)$ with $i \le k$
   has norm strictly below $\beta$.

Source: derived here. -/
theorem foldingWitnessNormBounds_of_opNorm {q j m : ℕ} (hq : 0 < q)
    (𝒞 : Finset (AjtaiRing q j))
    (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (h𝒞short : ∀ c ∈ 𝒞,
      AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift c) ≤ γ)
    (w₁ w₂ : Fin m → AjtaiRing q j)
    (hw₁ : ajtaiVectorNorm w₁ ≤ B) (hw₂ : ajtaiVectorNorm w₂ ≤ B)
    (c : AjtaiRing q j) (hc : c ∈ 𝒞)
    (W : ℕ → ℕ → (Fin m → AjtaiRing q j))
    (cLev : ℕ → ℕ → AjtaiRing q j)
    (hW0 : ∀ n, ajtaiVectorNorm (W 0 n) ≤ B)
    (hcLev : ∀ i n, cLev i n ∈ 𝒞)
    (hLev : ∀ i n, W (i + 1) n = W i (2 * n) + cLev i n • W i (2 * n + 1))
    (wStep v : ℕ → Fin m → AjtaiRing q j) (cStep : ℕ → AjtaiRing q j)
    (hwStep0 : ajtaiVectorNorm (wStep 0) ≤ B)
    (hv : ∀ i, ajtaiVectorNorm (v i) ≤ B)
    (hcStep : ∀ i, cStep i ∈ 𝒞)
    (hStep : ∀ i, wStep (i + 1) = wStep i + cStep i • v i)
    (β : ℝ) :
    ajtaiVectorNorm (w₁ + c • w₂) ≤ (1 + γ) * B
      ∧ (∀ k n : ℕ, ajtaiVectorNorm (W k n) ≤ (1 + γ) ^ k * B)
      ∧ (∀ k : ℕ, ajtaiVectorNorm (wStep k) ≤ (1 + (k : ℝ) * γ) * B)
      ∧ (∀ k : ℕ, (1 + γ) ^ k * B < β →
        ∀ i ≤ k, ∀ n, ajtaiVectorNorm (W i n) < β)
      ∧ (∀ k : ℕ, (1 + (k : ℝ) * γ) * B < β →
        ∀ i ≤ k, ajtaiVectorNorm (wStep i) < β) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hone : ajtaiVectorNorm (w₁ + c • w₂) ≤ (1 + γ) * B := by
    have h := singleFold_norm_le B B γ hB hγ w₁ w₂ hw₁ hw₂ c (h𝒞short c hc)
    linarith
  have htree : ∀ k n : ℕ, ajtaiVectorNorm (W k n) ≤ (1 + γ) ^ k * B := by
    intro k
    induction k with
    | zero =>
      intro n
      simpa using hW0 n
    | succ k ih =>
      intro n
      rw [hLev k n]
      have hBk : 0 ≤ (1 + γ) ^ k * B := mul_nonneg (pow_nonneg (by linarith) k) hB
      have h := singleFold_norm_le ((1 + γ) ^ k * B) ((1 + γ) ^ k * B) γ hBk hγ
        (W k (2 * n)) (W k (2 * n + 1)) (ih (2 * n)) (ih (2 * n + 1))
        (cLev k n) (h𝒞short _ (hcLev k n))
      calc
        ajtaiVectorNorm (W k (2 * n) + cLev k n • W k (2 * n + 1))
          ≤ (1 + γ) ^ k * B + γ * ((1 + γ) ^ k * B) := h
        _ = (1 + γ) ^ (k + 1) * B := by ring
  have hlin : ∀ k : ℕ, ajtaiVectorNorm (wStep k) ≤ (1 + (k : ℝ) * γ) * B := by
    intro k
    induction k with
    | zero =>
      simpa using hwStep0
    | succ k ih =>
      rw [hStep k]
      have hBk : 0 ≤ (1 + (k : ℝ) * γ) * B :=
        mul_nonneg (by positivity) hB
      have h := singleFold_norm_le ((1 + (k : ℝ) * γ) * B) B γ hBk hγ
        (wStep k) (v k) ih (hv k) (cStep k) (h𝒞short _ (hcStep k))
      calc
        ajtaiVectorNorm (wStep k + cStep k • v k)
          ≤ (1 + (k : ℝ) * γ) * B + γ * B := h
        _ = (1 + ((k + 1 : ℕ) : ℝ) * γ) * B := by push_cast; ring
  refine ⟨hone, htree, hlin, ?_, ?_⟩
  · intro k hk i hik n
    have hpow : (1 + γ) ^ i ≤ (1 + γ) ^ k :=
      pow_le_pow_right₀ (by linarith) hik
    calc
      ajtaiVectorNorm (W i n) ≤ (1 + γ) ^ i * B := htree i n
      _ ≤ (1 + γ) ^ k * B := mul_le_mul_of_nonneg_right hpow hB
      _ < β := hk
  · intro k hk i hik
    have hmul : 1 + (i : ℝ) * γ ≤ 1 + (k : ℝ) * γ := by
      have hi : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
      nlinarith
    calc
      ajtaiVectorNorm (wStep i) ≤ (1 + (i : ℝ) * γ) * B := hlin i
      _ ≤ (1 + (k : ℝ) * γ) * B := mul_le_mul_of_nonneg_right hmul hB
      _ < β := hk

/-- **Worst-case norm bounds for folding lattice witnesses without norm reduction.**
Let `𝒞` be a strong sampling set in `(ZMod q)[X]/(X^(2^j) + 1)` with `0 < q`, let
`B ≥ 0` bound the centered coefficient norms of the initial witnesses, and let each
challenge's lifted multiplication operator norm be at most `γ ≥ 0`. One fold has
norm at most `(1 + γ) * B`. A binary folding tree `W`, whose leaves are bounded by
`B` and whose parents fold their two children, has norm at most `(1 + γ)^k * B`
at every node of level `k`. Accumulating a running witness with fresh witnesses
bounded by `B` has norm at most `(1 + k * γ) * B` after `k` steps.

If the corresponding budget at `k` is strictly below `β`, every tree node at every
level `i ≤ k`, respectively every accumulated witness at every step `i ≤ k`, has
norm strictly below `β`. These are sufficient norm-range guarantees; actual norms
can be smaller. Their binding interpretation requires the parameterized Module-SIS
setting of `ajtaiRelaxedBinding`.

Norms are `ajtaiVectorNorm`, the maximum coefficient norm of the centered lifts.
The positive modulus allows the centered-lift norm comparison. Strong sampling requires the
difference of any two distinct challenges to be a unit. The norm bound on each individual
challenge is a separate hypothesis. Folding takes place in the modular ring before centering.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and
Its Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257,
Section 1 (contributions). -/
theorem foldingWitnessNormBounds {q j m : ℕ} (hq : 0 < q)
    (𝒞 : Finset (AjtaiRing q j)) (_h𝒞 : IsStrongSamplingSet 𝒞)
    (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (h𝒞short : ∀ c ∈ 𝒞,
      AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift c) ≤ γ)
    (w₁ w₂ : Fin m → AjtaiRing q j)
    (hw₁ : ajtaiVectorNorm w₁ ≤ B) (hw₂ : ajtaiVectorNorm w₂ ≤ B)
    (c : AjtaiRing q j) (hc : c ∈ 𝒞)
    (W : ℕ → ℕ → (Fin m → AjtaiRing q j))
    (cLev : ℕ → ℕ → AjtaiRing q j)
    (hW0 : ∀ n, ajtaiVectorNorm (W 0 n) ≤ B)
    (hcLev : ∀ i n, cLev i n ∈ 𝒞)
    (hLev : ∀ i n, W (i + 1) n = W i (2 * n) + cLev i n • W i (2 * n + 1))
    (wStep v : ℕ → Fin m → AjtaiRing q j) (cStep : ℕ → AjtaiRing q j)
    (hwStep0 : ajtaiVectorNorm (wStep 0) ≤ B)
    (hv : ∀ i, ajtaiVectorNorm (v i) ≤ B)
    (hcStep : ∀ i, cStep i ∈ 𝒞)
    (hStep : ∀ i, wStep (i + 1) = wStep i + cStep i • v i)
    (β : ℝ) :
    ajtaiVectorNorm (w₁ + c • w₂) ≤ (1 + γ) * B
      ∧ (∀ k n : ℕ, ajtaiVectorNorm (W k n) ≤ (1 + γ) ^ k * B)
      ∧ (∀ k : ℕ, ajtaiVectorNorm (wStep k) ≤ (1 + (k : ℝ) * γ) * B)
      ∧ (∀ k : ℕ, (1 + γ) ^ k * B < β →
        ∀ i ≤ k, ∀ n, ajtaiVectorNorm (W i n) < β)
      ∧ (∀ k : ℕ, (1 + (k : ℝ) * γ) * B < β →
        ∀ i ≤ k, ajtaiVectorNorm (wStep i) < β) :=
  foldingWitnessNormBounds_of_opNorm hq 𝒞 B γ hB hγ h𝒞short w₁ w₂ hw₁ hw₂ c hc
    W cLev hW0 hcLev hLev wStep v cStep hwStep0 hv hcStep hStep β

end Cslib.Crypto.Protocols.LatticeFolding

end
