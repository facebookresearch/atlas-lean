/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PseudorandomGrassmann.ExpansionCriterion
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Restriction globality in coordinates

A surjection and an injection give coordinates on a quotient and a subspace. Their affine
pullbacks compose, so each order spent on the first restriction is deducted from the budget
for the second.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann

open Module LinearMap Finset
open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local notation "Vec " n:arg => (Fin n → 𝔽₂)
local notation "HomV" => fun (p q : ℕ) ↦ (Vec p →ₗ[𝔽₂] Vec q)

/-- **Uniform moment on binary maps.** The $j$th raw moment of a real function $f$ on linear
maps $\mathbb F_2^p\to\mathbb F_2^q$ is the mean of $f(T)^j$ over all $2^{pq}$ maps.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (uniform measure before Proposition 20)][ellis2022linear]. -/
noncomputable def homMoment {p q : ℕ} (j : ℕ) (f : HomV p q → ℝ) : ℝ :=
  (∑ᶠ T, f T ^ j) / 2 ^ (p * q)

/-- **Coordinate form of an affine restriction.** Given binary linear maps $\pi:V\to U$,
$i:B\to W$ and $T:V\to W$, the pullback of a function $f$ on maps $V\to W$ sends $H:U\to B$
to $f(T+iH\pi)$. No rank condition is required to define the pullback.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (restrictions before Theorem 5)][ellis2022linear]. -/
def affinePull {p q u b : ℕ} (π : HomV p u) (i : HomV b q) (T : HomV p q) (f : HomV p q → ℝ)
    (H : HomV u b) := f (T + i.comp (H.comp π))

/-- **Global square-mean bound in arbitrary restriction coordinates.** For a function on binary
maps $V\to W$, the uniform square mean on each affine restriction $H\mapsto T+iH\pi$ is at
most $\delta$ whenever $\pi:V\to U$ is surjective, $i:B\to W$ injective, and
$\dim V-\dim U+\dim W-\dim B\le d$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Definition 62, in coordinates)][ellis2022linear]. -/
def CoordGlobal {p q : ℕ} (f : HomV p q → ℝ) (d : ℕ) (δ : ℝ) : Prop :=
  ∀ (u b : ℕ) (π : HomV p u) (i : HomV b q) (T : HomV p q),
    Function.Surjective π → Function.Injective i → p - u + (q - b) ≤ d →
      homMoment 2 (affinePull π i T f) ≤ δ

/-- **Moments as finite expectations.** The $j$th raw moment of a real function on binary
linear maps equals its finite uniform expectation of $f(T)^j$, for any enumeration.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (uniform measure before Proposition 20)][ellis2022linear]. -/
theorem homMoment_eq_expect {p q : ℕ} [Fintype (HomV p q)] (j : ℕ) (f : HomV p q → ℝ) :
    homMoment j f = 𝔼 T, f T ^ j := by
  have hc := Fintype.card_congr ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).symm.toEquiv
  rw [homMoment, finsum_eq_sum_of_fintype, Fintype.expect_eq_sum_div_card, hc]
  simp [← pow_mul, Nat.mul_comm]

/-- **Subspace restrictions control coordinate restrictions.** A binary shortcode function
whose affine restrictions of order at most $d$ have square mean at most $\delta$ obeys the same
bound in every surjective and injective parametrization of such a restriction.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Definition 62, coordinate form)][ellis2022linear]. -/
theorem RestrictionGlobal.coordGlobal {p q d : ℕ} {f : HomV p q → ℝ} {δ : ℝ}
    (h : RestrictionGlobal f d δ) : CoordGlobal f d δ := by
  classical
  intro u b π i T hπ hi hr
  let instMaps := Fintype.ofEquiv (Fin u → Vec b) ((Pi.basisFun 𝔽₂ (Fin u)).constr 𝔽₂).toEquiv
  let e := π.quotKerEquivOfSurjective hπ
  let t := LinearEquiv.ofInjective i hi
  let E : HomV u b ≃ₗ[𝔽₂] ((Vec p ⧸ ker π) →ₗ[𝔽₂] range i) := e.symm.arrowCongr t
  let instMaps' := Fintype.ofEquiv _ E.toEquiv
  have hker := π.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hπ, finrank_top, finrank_fin_fun, finrank_fin_fun] at hker
  have hb : finrank 𝔽₂ (range i) = b := (finrank_range_of_inj hi).trans (finrank_fin_fun 𝔽₂)
  have hy := h (ker π) (range i) T (by omega)
  rw [homMoment_eq_expect]
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Fintype.expect_eq_sum_div_card] at hy
  apply le_trans _ hy
  apply le_of_eq (Fintype.expect_equiv E.toEquiv _ _ ?_)
  intro H
  have he : restrictionMap (ker π) (range i) T (E H) = T + i.comp (H.comp π) := by
    apply LinearMap.ext
    intro x
    change T x + i (H (e ((ker π).mkQ x))) = _
    rw [show e ((ker π).mkQ x) = π x from π.quotKerEquivOfSurjective_apply_mk hπ x]
    rfl
  exact congrArg (fun L ↦ f L ^ 2) he.symm

private lemma dims {p q : ℕ} (π : HomV p q) (h : Function.Surjective π) : q ≤ p := by
  have hr := π.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr h, finrank_top, finrank_fin_fun, finrank_fin_fun] at hr
  omega

private lemma dimi {p q : ℕ} (i : HomV p q) (h : Function.Injective i) : p ≤ q := by
  have hr := (range i).finrank_le
  rwa [finrank_range_of_inj h, finrank_fin_fun, finrank_fin_fun] at hr

/-- **Nesting affine restrictions spends their combined order.** Suppose all restrictions
of a binary shortcode function $f$ of order at most $D$ have square mean at most $\delta$.
After a restriction $H\mapsto T+iH\pi$ of order $s$ with $\pi$ surjective and $i$ injective,
the resulting function has the same bound for all further restrictions of order at most $d$
provided $s+d\le D$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§7.2, proof of Lemma 64)][ellis2022linear]. -/
theorem CoordGlobal.restrict {p q u b D d : ℕ} {f : HomV p q → ℝ} {δ : ℝ}
    (h : CoordGlobal f D δ) (π : HomV p u) (i : HomV b q) (T : HomV p q)
    (hπ : Function.Surjective π) (hi : Function.Injective i) (hc : p - u + (q - b) + d ≤ D) :
    CoordGlobal (affinePull π i T f) d δ := by
  intro n m σ j S hσ hj hr
  have hu := dims π hπ
  have hn := dims σ hσ
  have hb := dimi i hi
  have hm := dimi j hj
  have he := h n m (σ.comp π) (i.comp j) (T + i.comp (S.comp π))
    (hσ.comp hπ) (hi.comp hj) (by omega)
  have hfun : affinePull σ j S (affinePull π i T f) =
      affinePull (σ.comp π) (i.comp j) (T + i.comp (S.comp π)) f := by
    funext H
    simp [affinePull, add_comp, comp_add, comp_assoc, add_assoc]
  rw [hfun]
  exact he

private noncomputable local instance instCoordinateMaps (p q : ℕ) : Fintype (HomV p q) :=
  Fintype.ofEquiv (Fin p → Vec q) ((Pi.basisFun 𝔽₂ (Fin p)).constr (M' := Vec q) 𝔽₂).toEquiv

/-- **Weighted average of translates.** For a finite index type, real weights $w_s$, and
linear-map shifts $A_s$, form the function $T\mapsto\mathbb E_s[w_s f(T+A_s)]$.
The mean is zero for an empty index type.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§7.2, translates in Lemma 64)][ellis2022linear]. -/
noncomputable def weightedTranslate {p q : ℕ} {I : Type*} [Fintype I] (w : I → ℝ) (A : I → HomV p q)
    (f : HomV p q → ℝ) (T : HomV p q) : ℝ := 𝔼 s, w s * f (T + A s)

/-- **Globality under weighted translations.** If a real binary shortcode function has
restriction square means at most $\delta$ through order $d$, averaging its translates with
weights $w_s$ over a finite nonempty index type preserves the order and bounds the new square
means by $K\delta$, provided $0\le K$ and $\mathbb E_s[w_s^2]\le K$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§7.2, Lemma 64; weighted form)][ellis2022linear]. -/
theorem CoordGlobal.weighted_translate {p q d : ℕ} {δ K : ℝ} {f : HomV p q → ℝ}
    (hf : CoordGlobal f d δ) {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ) (A : I → HomV p q)
    (hK : 0 ≤ K) (hw : (𝔼 s, (w s) ^ 2) ≤ K) :
    CoordGlobal (weightedTranslate w A f) d (K * δ) := by
  intro u b π i T hπ hi hr
  rw [homMoment_eq_expect]
  let F (H : HomV u b) (s : I) := f ((T + i.comp (H.comp π)) + A s)
  have hy (s : I) : (𝔼 H : HomV u b, (F H s) ^ 2) ≤ δ := by
    have hh := hf u b π i (T + A s) hπ hi hr
    rwa [homMoment_eq_expect, show (fun H ↦ affinePull π i (T + A s) f H ^ 2) =
      (fun H ↦ (F H s) ^ 2) by funext H; simp [affinePull, F, add_right_comm]] at hh
  change (𝔼 H : HomV u b, (𝔼 s, w s * F H s) ^ 2) ≤ K * δ
  calc
    _ ≤ 𝔼 H : HomV u b, K * 𝔼 s : I, (F H s) ^ 2 := by
      apply expect_le_expect
      intro H _
      apply (expect_mul_sq_le_sq_mul_sq univ w (F H)).trans
      exact mul_le_mul_of_nonneg_right hw (expect_nonneg fun s _ ↦ sq_nonneg _)
    _ ≤ K * δ := by
      rw [← mul_expect, expect_comm]
      exact mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun s _ ↦ hy s) hK

/-- **Fourier multiplier of a weighted translation average.** For a finite index type of
shifts $A_s$ with real weights $w_s$, averaging $w_s f(T+A_s)$ multiplies the Fourier coefficient
at $X$ by $\mathbb E_s[w_s\chi_X(A_s)]$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (Proposition 20; weighted form)][ellis2022linear]. -/
theorem shortcodeCoeff_weightedTranslate {p q : ℕ} {I : Type*} [Fintype I] (w : I → ℝ)
    (A : I → HomV p q) (f : HomV p q → ℝ) (X : HomV q p) :
    shortcodeCoeff (weightedTranslate w A f) X =
      (𝔼 s, w s * traceSign X (A s)) * shortcodeCoeff f X := by
  let c (Y : HomV q p) := (𝔼 s, w s * traceSign Y (A s)) * shortcodeCoeff f Y
  have hfun : weightedTranslate w A f = frequencySeries c := by
    funext T
    have hi (s : I) := (shortcode_fourier_inversion f (T + A s)).symm
    simp only [finsum_eq_sum_of_fintype, traceSign_add] at hi
    simp only [weightedTranslate, hi, Finset.mul_sum, frequencySeries, finsum_eq_sum_of_fintype]
    rw [expect_sum_comm]
    apply sum_congr rfl
    intro Y _
    dsimp only [c]
    rw [expect_mul, expect_mul]
    exact expect_congr rfl fun s _ ↦ by ring
  rw [hfun, shortcodeCoeff_frequencySeries]

/-- **Globality of a difference.** If two functions on the same binary map space have
restriction square means bounded by $a$ and $b$ through order $d$, then $f-tg$ has square
means bounded by $2(a+t^2 b)$ through that order, for every real scalar $t$.

Source: [D. Ellis, G. Kindler and N. Lifshitz, *An analogue of Bonami's Lemma for functions on
spaces of linear maps, and 2-2 Games* (§7.2, proof of Lemma 64)][ellis2022linear]. -/
theorem CoordGlobal.sub_scaled {p q d : ℕ} {a b : ℝ} {f g : HomV p q → ℝ}
    (hf : CoordGlobal f d a) (hg : CoordGlobal g d b) (t : ℝ) :
    CoordGlobal (fun T ↦ f T - t * g T) d (2 * (a + t ^ 2 * b)) := by
  intro u v π i T hπ hi hr
  have h1 := hf u v π i T hπ hi hr
  have h2 := hg u v π i T hπ hi hr
  rw [homMoment_eq_expect] at h1 h2 ⊢
  let F := affinePull π i T f
  let G := affinePull π i T g
  change (𝔼 H, (F H - t * G H) ^ 2) ≤ _
  calc
    _ ≤ 𝔼 H, 2 * (F H ^ 2 + t ^ 2 * G H ^ 2) := by
      exact expect_le_expect fun H _ ↦ by nlinarith [sq_nonneg (F H + t * G H)]
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib, ← mul_expect]
      gcongr

end MathlibExt.Combinatorics.PseudorandomGrassmannWanted.PseudorandomGrassmann
