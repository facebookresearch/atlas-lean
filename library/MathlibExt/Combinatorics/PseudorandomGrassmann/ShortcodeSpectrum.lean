/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.RankOneWalk
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic.Linarith

/-!
# Trace characters and the binary rank-one walk

We sum first over all functionals and vectors, then remove pairs in which either factor
vanishes. The removal matters even when the character is nonconstant.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset

local notation "𝔽₂" => ZMod 2
local notation "Vec" n:arg => (Fin n → 𝔽₂)
local notation "DualV" n:arg => (Vec n →ₗ[𝔽₂] 𝔽₂)

private def binarySign : AddChar 𝔽₂ ℝ where
  toFun z := if z = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have h : ∀ z : 𝔽₂, z = 0 ∨ z = 1 := by decide
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> norm_num
    decide

/-- **Binary trace character.** For a linear map $X:\mathbb F_2^m\to\mathbb F_2^\ell$,
the character at $T:\mathbb F_2^\ell\to\mathbb F_2^m$ is the real sign equal to $1$ if
$\operatorname{tr}(XT)=0$ and to $-1$ otherwise.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§1, Fourier characters after Theorem 5)][ellis2022linear]. -/
noncomputable def traceSign {ℓ m : ℕ} (X : Vec m →ₗ[𝔽₂] Vec ℓ) (T : Vec ℓ →ₗ[𝔽₂] Vec m) : ℝ :=
  if trace 𝔽₂ (Vec ℓ) (X.comp T) = 0 then 1 else -1

private noncomputable local instance instFintypeDualVec (ℓ : ℕ) : Fintype (DualV ℓ) :=
  Fintype.ofEquiv (Vec ℓ) ((Pi.basisFun 𝔽₂ (Fin ℓ)).constr (M' := 𝔽₂) 𝔽₂).toEquiv

private lemma dual_card (ℓ : ℕ) : Fintype.card (DualV ℓ) = 2 ^ ℓ := by
  simpa using (Fintype.card_congr ((Pi.basisFun 𝔽₂ (Fin ℓ)).constr (M' := 𝔽₂) 𝔽₂).symm.toEquiv)

private lemma sum_eval (ℓ : ℕ) (z : Vec ℓ) :
    ∑ a : DualV ℓ, binarySign (a z) = if z = 0 then (2 : ℝ) ^ ℓ else 0 := by
  classical
  by_cases hz : z = 0
  · subst z
    simp [dual_card]
  · obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by by_contra! he; exact hz (funext he)
    let χ := binarySign.compAddMonoidHom (((applyₗ (R := 𝔽₂) (M₂ := 𝔽₂)) z).toAddMonoidHom)
    have hχ : χ ≠ 0 := by
      intro he
      have bad := congrArg (fun ψ : AddChar (DualV ℓ) ℝ ↦ ψ (LinearMap.proj i)) he
      change (if z i = 0 then (1 : ℝ) else -1) = 1 at bad
      norm_num [hi] at bad
    simp only [hz, ↓reduceIte]
    change ∑ a, χ a = 0
    simp [χ.sum_eq_ite, hχ]

private lemma sum_all_factors {ℓ m : ℕ} (X : Vec m →ₗ[𝔽₂] Vec ℓ) :
    ∑ b : Vec m, ∑ a : DualV ℓ, binarySign (a (X b)) =
      (2 : ℝ) ^ (m - finrank 𝔽₂ (range X)) * 2 ^ ℓ := by
  classical
  have hd := X.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at hd
  have hk : Fintype.card (ker X) = 2 ^ (m - finrank 𝔽₂ (range X)) := by
    rw [Module.card_fintype (finBasis 𝔽₂ (ker X)), ZMod.card, Fintype.card_fin,
      show finrank 𝔽₂ (ker X) = m - finrank 𝔽₂ (range X) by omega]
  simp_rw [sum_eval]
  calc
    _ = (∑ b : Vec m, if b ∈ ker X then (1 : ℝ) else 0) * 2 ^ ℓ := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun b _ ↦ by by_cases h : X b = 0 <;> simp [mem_ker, h]
    _ = _ := by
      rw [sum_boole, ← Fintype.card_subtype, hk, Nat.cast_pow, Nat.cast_ofNat]

private lemma sum_ne_zero {I : Type*} [Zero I] [Fintype I] [DecidableEq I] (f : I → ℝ) :
    ∑ i : {i : I // i ≠ 0}, f i = (∑ i, f i) - f 0 := by
  classical
  rw [← Finset.sum_subtype (univ.erase 0) (fun i ↦ by simp), eq_sub_iff_add_eq]
  exact sum_erase_add _ _ (mem_univ 0)

open Classical in
private lemma sum_nonzero_factors {ℓ m : ℕ} (X : Vec m →ₗ[𝔽₂] Vec ℓ) :
    ∑ p : ({a : DualV ℓ // a ≠ 0} × {b : Vec m // b ≠ 0}), binarySign (p.1.val (X p.2.val)) =
      (2 : ℝ) ^ (m - finrank 𝔽₂ (range X)) * 2 ^ ℓ - 2 ^ ℓ - 2 ^ m + 1 := by
  classical
  rw [Fintype.sum_prod_type, sum_comm]
  have innerSum (b : Vec m) := sum_ne_zero (fun a : DualV ℓ ↦ binarySign (a (X b)))
  rw [sum_ne_zero (fun b : Vec m ↦ ∑ a : {a : DualV ℓ // a ≠ 0}, binarySign (a.val (X b)))]
  simp_rw [innerSum]
  simp only [LinearMap.zero_apply, map_zero, AddChar.map_zero_eq_one, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, dual_card, sum_all_factors]
  ring

private lemma traceSign_step {ℓ m : ℕ} (X : Vec m →ₗ[𝔽₂] Vec ℓ) (T : Vec ℓ →ₗ[𝔽₂] Vec m)
    (a : DualV ℓ) (b : Vec m) :
    traceSign X (T + a.smulRight b) = traceSign X T * binarySign (a (X b)) := by
  have he : X.comp (a.smulRight b) = a.smulRight (X b) := by ext x; simp
  change binarySign (trace 𝔽₂ (Vec ℓ) (X.comp (T + a.smulRight b))) = _
  rw [comp_add, map_add, AddChar.map_add_eq_mul, he, trace_smulRight]
  rfl

/-- **Normalized shortcode walk.** For a real function $f$ on linear maps from
$\mathbb F_2^\ell$ to $\mathbb F_2^m$, the walk at $T$ averages $f(T+H)$ over all maps $H$
of rank one. With no rank-one maps the value is zero.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemma 68, definition of the walk)][ellis2022linear]. -/
noncomputable def shortcodeWalk {ℓ m : ℕ} (f : (Vec ℓ →ₗ[𝔽₂] Vec m) → ℝ)
    (T : Vec ℓ →ₗ[𝔽₂] Vec m) : ℝ :=
  (∑ᶠ H : {H : Vec ℓ →ₗ[𝔽₂] Vec m // finrank 𝔽₂ (range H) = 1}, f (T + H.val)) /
    Nat.card {H : Vec ℓ →ₗ[𝔽₂] Vec m // finrank 𝔽₂ (range H) = 1}

/-- **Binary rank-one walk multiplier.** For positive dimensions $\ell,m$ and frequency rank
$d\le\min(\ell,m)$, the multiplier is $(2^{m-d}2^\ell-2^\ell-2^m+1)/((2^\ell-1)(2^m-1))$.
The formula uses truncated subtraction in $m-d$ for arbitrary $d$ and gives zero if either
dimension vanishes.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemma 68; finite count derived here)][ellis2022linear]. -/
noncomputable def rankOneMultiplier (ℓ m d : ℕ) : ℝ :=
  ((2 : ℝ) ^ (m - d) * 2 ^ ℓ - 2 ^ ℓ - 2 ^ m + 1) / ((2 ^ ℓ - 1) * (2 ^ m - 1))

/-- **Action of the rank-one walk on a trace character.** If $X:\mathbb F_2^m\to\mathbb F_2^\ell$
has rank $d$, the normalized average of $(-1)^{\operatorname{tr}(X(T+H))}$ over rank-one
$H$ is $(-1)^{\operatorname{tr}(XT)}$ times
$(2^{m-d}2^\ell-2^\ell-2^m+1)/((2^\ell-1)(2^m-1))$ for every $T$. Both sides are zero when
there are no rank-one steps.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemma 68; finite count derived here)][ellis2022linear]. -/
theorem shortcodeWalk_traceSign {ℓ m : ℕ} (X : Vec m →ₗ[𝔽₂] Vec ℓ) (T : Vec ℓ →ₗ[𝔽₂] Vec m) :
    shortcodeWalk (traceSign X) T =
      traceSign X T * rankOneMultiplier ℓ m (finrank 𝔽₂ (range X)) := by
  classical
  let E := rankOneFactorsEquiv ℓ m
  let instMoves := Fintype.ofEquiv _ E
  have hc : Nat.card {H : Vec ℓ →ₗ[𝔽₂] Vec m // finrank 𝔽₂ (range H) = 1} =
      (2 ^ ℓ - 1) * (2 ^ m - 1) := by
    rw [Nat.card_congr E.symm, Nat.card_eq_fintype_card, Fintype.card_prod]
    simp [Fintype.card_subtype_compl, dual_card]
  rw [shortcodeWalk, finsum_eq_sum_of_fintype, ← E.sum_comp, hc, rankOneMultiplier,
    ← mul_div_assoc]
  change (∑ p : ({a : DualV ℓ // a ≠ 0} × {b : Vec m // b ≠ 0}),
    traceSign X (T + p.1.val.smulRight p.2.val)) / _ = _
  simp_rw [traceSign_step, ← Finset.mul_sum, sum_nonzero_factors]
  rw [Nat.cast_mul, Nat.cast_pred (by positivity), Nat.cast_pred (by positivity)]
  push_cast
  rfl

/-- **Exponential upper bound on a rank multiplier.** For nonnegative $\ell,m,d$ with
$d\le m$, the binary rank-one multiplier at $d$ is at most $1/2^d$. This is a one-sided
bound and also holds under the zero-walk convention when either dimension vanishes.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Theorem 69; finite bound derived here)][ellis2022linear]. -/
theorem rankOneMultiplier_le (ℓ m d : ℕ) (hd : d ≤ m) :
    rankOneMultiplier ℓ m d ≤ 1 / (2 : ℝ) ^ d := by
  rcases ℓ with _ | ℓ
  · simp [rankOneMultiplier]
  rcases m with _ | m
  · simp [rankOneMultiplier]
  have hl : (1 : ℝ) < 2 ^ (ℓ + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hm : (1 : ℝ) < 2 ^ (m + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have ht : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have he : (2 : ℝ) ^ (m + 1 - d) * 2 ^ d = 2 ^ (m + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hd]
  rw [rankOneMultiplier, div_le_div_iff₀ (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hm))
    (by positivity)]
  nlinarith [congrArg (fun s : ℝ ↦ s * 2 ^ (ℓ + 1)) he,
    mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (2 : ℝ) ^ (ℓ + 1) + 2 ^ (m + 1) - 1 by linarith)]

private lemma sign_on_step {p q : ℕ} (X : Vec q →ₗ[𝔽₂] Vec p) (a : DualV p) (b : Vec q) :
    traceSign X (a.smulRight b) = binarySign (a (X b)) := by
  simpa [traceSign] using traceSign_step X 0 a b

open Classical in
private lemma add_bias_image {p q : ℕ} (X : Vec q →ₗ[𝔽₂] Vec p) (v : Vec p) :
    (∑ b : Vec q, ∑ a : DualV p, binarySign (a v) * binarySign (a (X b))) =
      if v ∈ range X then (2 : ℝ) ^ (q - finrank 𝔽₂ (range X)) * 2 ^ p else 0 := by
  classical
  have he (a : DualV p) (b : Vec q) : binarySign (a v) * binarySign (a (X b)) =
      binarySign (a (X b + v)) := by rw [map_add, AddChar.map_add_eq_mul, mul_comm]
  simp_rw [he]
  by_cases hv : v ∈ range X
  · obtain ⟨c, rfl⟩ := hv
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn (X.mem_range_self c)).elim)]
    have shift := Equiv.sum_comp (Equiv.addRight c)
      (fun b : Vec q ↦ ∑ a : DualV p, binarySign (a (X b)))
    simpa [map_add] using shift.trans (sum_all_factors X)
  · simp only [hv, ↓reduceIte]
    apply sum_eq_zero
    intro b _
    rw [sum_eval]
    have hn : X b + v ≠ 0 := fun he ↦ hv ⟨-b, by rw [map_neg, eq_neg_of_add_eq_zero_right he]⟩
    simp [hn]

open Classical in
private lemma add_bias_ann {p q : ℕ} (X : Vec q →ₗ[𝔽₂] Vec p) (φ : DualV q) :
    (∑ b : Vec q, ∑ a : DualV p, binarySign (φ b) * binarySign (a (X b))) =
      if ker X ≤ ker φ then (2 : ℝ) ^ (q - finrank 𝔽₂ (range X)) * 2 ^ p else 0 := by
  classical
  let h (b : Vec q) := binarySign (φ b) * ∑ a : DualV p, binarySign (a (X b))
  simp_rw [← Finset.mul_sum]
  by_cases he : ker X ≤ ker φ
  · simp only [he, ↓reduceIte]
    rw [← sum_all_factors X]
    apply sum_congr rfl
    intro b _
    by_cases hb : X b = 0
    · simp [show φ b = 0 from he hb]
    · simp [sum_eval, hb]
  · simp only [he, ↓reduceIte]
    obtain ⟨b₀, hb, hphi⟩ := IsConcreteLE.not_le_iff_exists.mp he
    have hneg (b : Vec q) : h (b + b₀) = -h b := by
      have hm : binarySign (φ b₀) = -1 := by
        change (if φ b₀ = 0 then (1 : ℝ) else -1) = -1
        simp only [show φ b₀ ≠ 0 from hphi, ↓reduceIte]
      simp [h, map_add, AddChar.map_add_eq_mul, hm, show X b₀ = 0 from hb]
    have hshift := Equiv.sum_comp (Equiv.addRight b₀) h
    change (∑ b, h (b + b₀)) = ∑ b, h b at hshift
    simp only [hneg, sum_neg_distrib] at hshift
    change ∑ b, h b = 0
    linarith

/-- **One-direction bias on rank-one samples.** A vector mark $v$ gives weight two to a pair
$(a,b)$ if $a(v)\ne0$, zero otherwise. A covector mark $u$ instead tests $u(b)\ne0$. These
weights are defined on all pairs, including pairs with a zero factor.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemmas 43 and 44, binary form)][ellis2022linear]. -/
noncomputable def directionWeight {p q : ℕ} (j : Vec p ⊕ DualV q) (z : DualV p × Vec q) : ℝ :=
  match j with
  | .inl v => if z.1 v = 0 then 0 else 2
  | .inr u => if u z.2 = 0 then 0 else 2

open Classical in
/-- **Binary multiplier of a one-direction average.** Average the trace sign at the step
$x\mapsto a(x)b$ over all uniform pairs $(a,b)$, weighted by the one-direction bias. For a
vector $v$ the result is zero if $v\in\operatorname{im}X$, and $2^{-\operatorname{rank}X}$
otherwise. For a covector $u$ it is zero if $u$ vanishes on $\ker X$, and the same reciprocal
power of two otherwise. The formulas also apply to zero directions.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Lemmas 43 and 44, binary form)][ellis2022linear]. -/
theorem directionWeight_multiplier {p q : ℕ} (j : Vec p ⊕ DualV q) (X : Vec q →ₗ[𝔽₂] Vec p) :
    (∑ᶠ z : DualV p × Vec q, directionWeight j z * traceSign X (z.1.smulRight z.2)) /
        2 ^ (p + q) =
      (if (match j with | .inl v => v ∈ range X | .inr u => ker X ≤ ker u) then 0
        else 1 / (2 : ℝ) ^ finrank 𝔽₂ (range X)) := by
  classical
  let test (a : DualV p) (b : Vec q) := match j with | .inl v => a v | .inr u => u b
  have hw (a : DualV p) (b : Vec q) : directionWeight j (a,b) = 1 - binarySign (test a b) := by
    have hs (z : 𝔽₂) : (if z = 0 then (0 : ℝ) else 2) = 1 - binarySign z := by
      by_cases hz : z = 0 <;> norm_num [binarySign, hz]
    cases j with
    | inl v => exact hs (a v)
    | inr u => exact hs (u b)
  have hratio : ((2 : ℝ) ^ (q - finrank 𝔽₂ (range X)) * 2 ^ p) / 2 ^ (p + q) =
      1 / 2 ^ finrank 𝔽₂ (range X) := by
    have hd := X.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at hd
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul, ← pow_add, ← pow_add, show q - finrank 𝔽₂ (range X) + p +
      finrank 𝔽₂ (range X) = p + q by omega]
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, sum_comm]
  simp only [hw, sign_on_step, sub_mul, one_mul, sum_sub_distrib, sum_all_factors]
  cases j with
  | inl v =>
    dsimp only [test]
    rw [add_bias_image]
    by_cases hv : v ∈ range X <;> simp [hv, hratio]
  | inr u =>
    dsimp only [test]
    rw [add_bias_ann]
    by_cases hu : ker X ≤ ker u <;> simp [hu, hratio]

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
