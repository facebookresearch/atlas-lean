/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCPTheorem.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinur's preprocessing and walk-check graph powering

Implements Dinur's combinatorial preprocessing (degree reduction via expander clouds,
expanderization with two copies of an explicit expander, and half lazy self-loops) and computable
graph powering `powerCSP`, and proves a walk-check gap amplification bound parameterized by an
abstract `ExpanderFamily`.

In `powerCSP`, each `t`-step walk constraint (`walkEdge`) checks the `t` edges traversed along its
walk using radius-`t` neighborhood labels. The soundness theorem `powerCSP_sound` proves a
self-contained walk-check variant of Dinur's gap amplification bound (`min ampCap
(ampConst E * (Nat.sqrt t : ℚ) * δ)` for `t ≥ 4096`) sufficient for the PCP theorem; it does not
prove the separate `dinur_graph_powering` statement in `WantedExt`.

## Main definitions

* `preDeg`, `preVarMult`, `ballCap`: explicit size and degree parameters for preprocessing and
  graph powering.
* `preprocess`: computable degree reduction, expanderization, and lazy self-loop augmentation of a
  `RawCSP16` instance into a regular rotation-map constraint graph.
* `powerCSP`: computable `t`-step graph powering mapping `RawCSP16` to
  `PoweredCSP (ballCap E t) t`.
* `ampConst`, `ampCap`, `ampMinT`: gap amplification constants (`ampConst E` depends only on `E`,
  while `ampCap` and `ampMinT` are universal constants).

## Main theorems

* `powerCSP_wellFormed`: well-formedness of `powerCSP E G t`.
* `powerCSP_size_bound`: linear vertex bound and `d^t` edge bound for `powerCSP E G t`.
* `powerCSP_complete`: completeness of graph powering.
* `powerCSP_sound`: walk-check graph powering gap amplification bound.

## References

* [I. Dinur, *The PCP theorem by gap amplification* (Lemmas 3.1–3.3; Proposition 2.4; Lemma 3.5 and
  its proof in §5)][dinur2005pcp]: preprocessing, and gap amplification by graph powering, proved
  here for a walk-check variant.
-/

@[expose] public section

namespace Cslib.Complexity.PCPTheorem

open Finset Matrix
open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RotationMap
open MathlibExt.Combinatorics.SpectralExpander

/-! ### Section 1: Regular rotation-map CSPs and spectral lemmas -/

/-- **A regular rotation-map binary constraint graph over `Fin 16`.** Every vertex `v < numVars`
has `deg` half-edges indexed by `p < deg`, paired by an involution `rot` with compatible symmetric
constraints `pred`. -/
structure RegCSP where
  /-- Number of vertices. -/
  numVars : ℕ
  /-- Regular degree. -/
  deg : ℕ
  /-- Positive vertex count. -/
  numVars_pos : 0 < numVars
  /-- Positive degree. -/
  deg_pos : 0 < deg
  /-- Concrete `ℕ`-indexed rotation map. -/
  rot : ℕ → ℕ → ℕ × ℕ
  /-- Range preservation of the rotation map. -/
  rot_lt : ∀ v p, v < numVars → p < deg → (rot v p).1 < numVars ∧ (rot v p).2 < deg
  /-- Involution property of the rotation map. -/
  rot_inv : ∀ v p, v < numVars → p < deg → rot (rot v p).1 (rot v p).2 = (v, p)
  /-- Binary constraint attached to each half-edge. -/
  pred : ℕ → ℕ → Fin 16 → Fin 16 → Bool
  /-- Compatibility of constraints with half-edge reversal. -/
  pred_symm : ∀ v p a b, v < numVars → p < deg →
    pred (rot v p).1 (rot v p).2 b a = pred v p a b

/-- **Typed rotation map underlying a `RegCSP`.** -/
def RegCSP.toRotMap (R : RegCSP) : RotationMap (Fin R.numVars) (Fin R.deg) where
  rot x :=
    ⟨⟨(R.rot x.1.val x.2.val).1, (R.rot_lt _ _ x.1.isLt x.2.isLt).1⟩,
      ⟨(R.rot x.1.val x.2.val).2, (R.rot_lt _ _ x.1.isLt x.2.isLt).2⟩⟩
  rot_rot x := by
    obtain ⟨⟨v, hv⟩, ⟨p, hp⟩⟩ := x
    have h := R.rot_inv v p hv hp
    ext <;> simp [h]

/-- **Number of directed half-edges violated by an assignment `σ`.** -/
def RegCSP.unsatHalfEdges (R : RegCSP) (σ : ℕ → Fin 16) : ℕ :=
  (Finset.univ.filter fun x : Fin R.numVars × Fin R.deg =>
    !(R.pred x.1.val x.2.val (σ x.1.val) (σ (R.rot x.1.val x.2.val).1))).card

/-- **Fraction of directed half-edges violated by `σ`.** -/
def RegCSP.unsatFrac (R : RegCSP) (σ : ℕ → Fin 16) : ℚ :=
  (R.unsatHalfEdges σ : ℚ) / ((R.numVars * R.deg : ℕ) : ℚ)

private lemma dot_self_nonneg {V : Type*} [Fintype V] (x : V → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma abs_dotProduct_le_sqrt {V : Type*} [Fintype V] (x y : V → ℝ) :
    |x ⬝ᵥ y| ≤ √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have h' : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by simpa [dotProduct, sq] using h
  rw [← Real.sqrt_mul (dot_self_nonneg x)]
  exact Real.abs_le_sqrt h'

private lemma isSpectralBound_add {V : Type*} [Fintype V] {A B : Matrix V V ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hA : IsSpectralBound A c₁) (hB : IsSpectralBound B c₂) :
    IsSpectralBound (A + B) (c₁ + c₂) := by
  intro x hx
  set u := A *ᵥ x
  set w := B *ᵥ x
  have hu := hA x hx
  have hw := hB x hx
  have hsqrt_u : √(u ⬝ᵥ u) ≤ c₁ * √(x ⬝ᵥ x) := by
    calc √(u ⬝ᵥ u) ≤ √(c₁ ^ 2 * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hu
      _ = c₁ * √(x ⬝ᵥ x) := by rw [Real.sqrt_mul (sq_nonneg c₁), Real.sqrt_sq hc₁]
  have hsqrt_w : √(w ⬝ᵥ w) ≤ c₂ * √(x ⬝ᵥ x) := by
    calc √(w ⬝ᵥ w) ≤ √(c₂ ^ 2 * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hw
      _ = c₂ * √(x ⬝ᵥ x) := by rw [Real.sqrt_mul (sq_nonneg c₂), Real.sqrt_sq hc₂]
  have hcross : u ⬝ᵥ w ≤ c₁ * c₂ * (x ⬝ᵥ x) := by
    calc u ⬝ᵥ w ≤ |u ⬝ᵥ w| := le_abs_self _
      _ ≤ √(u ⬝ᵥ u) * √(w ⬝ᵥ w) := abs_dotProduct_le_sqrt u w
      _ ≤ (c₁ * √(x ⬝ᵥ x)) * (c₂ * √(x ⬝ᵥ x)) :=
          mul_le_mul hsqrt_u hsqrt_w (Real.sqrt_nonneg _) (by positivity)
      _ = c₁ * c₂ * (√(x ⬝ᵥ x) * √(x ⬝ᵥ x)) := by ring
      _ = c₁ * c₂ * (x ⬝ᵥ x) := by rw [Real.mul_self_sqrt (dot_self_nonneg x)]
  have hexp : ((A + B) *ᵥ x) ⬝ᵥ ((A + B) *ᵥ x) = u ⬝ᵥ u + 2 * (u ⬝ᵥ w) + w ⬝ᵥ w := by
    rw [Matrix.add_mulVec, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm w u]
    ring
  rw [hexp]
  nlinarith

private lemma isSpectralBound_smul {V : Type*} [Fintype V] {A : Matrix V V ℝ} {a c : ℝ}
    (_ha : 0 ≤ a) (hA : IsSpectralBound A c) :
    IsSpectralBound (a • A) (a * c) := by
  intro x hx
  have h := hA x hx
  rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  calc a * (a * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x))) = a ^ 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by ring
    _ ≤ a ^ 2 * (c ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    _ = (a * c) ^ 2 * (x ⬝ᵥ x) := by ring

private lemma isSpectralBound_one {V : Type*} [Fintype V] [DecidableEq V] :
    IsSpectralBound (1 : Matrix V V ℝ) 1 := by
  intro x _
  simp

private lemma isSpectralBound_mono {V : Type*} [Fintype V] {A : Matrix V V ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hle : c₁ ≤ c₂) (hA : IsSpectralBound A c₁) :
    IsSpectralBound A c₂ := by
  intro x hx
  calc (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c₁ ^ 2 * (x ⬝ᵥ x) := hA x hx
    _ ≤ c₂ ^ 2 * (x ⬝ᵥ x) :=
        mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hle) (dot_self_nonneg x)

private lemma sum_mulVec_eq_zero {V : Type*} [Fintype V] {A : Matrix V V ℝ} {d : ℝ}
    (hA : Aᵀ = A) (hrow : A *ᵥ (1 : V → ℝ) = d • (1 : V → ℝ)) {x : V → ℝ}
    (hx : ∑ i, x i = 0) : ∑ i, (A *ᵥ x) i = 0 := by
  have h1 : ∑ i, (A *ᵥ x) i = (1 : V → ℝ) ⬝ᵥ (A *ᵥ x) := by simp [dotProduct]
  rw [h1, dotProduct_mulVec, ← mulVec_transpose, hA, hrow, smul_dotProduct, one_dotProduct,
    hx, smul_zero]

private lemma isSpectralBound_pow {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    {lam : ℝ} (hM : Mᵀ = M) (hrow : M *ᵥ (1 : V → ℝ) = (1 : V → ℝ))
    (_hlam : 0 ≤ lam) (hsp : IsSpectralBound M lam) (k : ℕ) :
    IsSpectralBound (M ^ k) (lam ^ k) := by
  induction k with
  | zero =>
    simpa using (isSpectralBound_one (V := V))
  | succ k ih =>
    intro x hx
    have hrow1 : M *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by simpa using hrow
    have hsum : ∀ n, ∑ i, ((M ^ n) *ᵥ x) i = 0 := by
      intro n
      induction n with
      | zero => simpa using hx
      | succ n ihn =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        exact sum_mulVec_eq_zero hM hrow1 ihn
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc (M *ᵥ ((M ^ k) *ᵥ x)) ⬝ᵥ (M *ᵥ ((M ^ k) *ᵥ x))
        ≤ lam ^ 2 * (((M ^ k) *ᵥ x) ⬝ᵥ ((M ^ k) *ᵥ x)) := hsp _ (hsum k)
      _ ≤ lam ^ 2 * ((lam ^ k) ^ 2 * (x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left (ih x hx) (sq_nonneg lam)
      _ = (lam ^ (k + 1)) ^ 2 * (x ⬝ᵥ x) := by ring

private lemma matrix_pow_transpose {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : Mᵀ = M) (k : ℕ) : (M ^ k)ᵀ = M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [pow_succ']
    rw [Matrix.transpose_mul, ih, hM, ← pow_succ]

private lemma matrix_pow_mulVec_one {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hrow : M *ᵥ (1 : V → ℝ) = (1 : V → ℝ)) (k : ℕ) :
    (M ^ k) *ᵥ (1 : V → ℝ) = (1 : V → ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hrow]

private lemma dotProduct_pow_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} {lam : ℝ} (hM : Mᵀ = M) (hrow : M *ᵥ (1 : V → ℝ) = (1 : V → ℝ))
    (hlam : 0 ≤ lam) (hsp : IsSpectralBound M lam) (k : ℕ) (g : V → ℝ)
    (hg0 : ∀ v, 0 ≤ g v) (hg1 : ∀ v, g v ≤ 1) :
    g ⬝ᵥ ((M ^ k) *ᵥ g) ≤
      (∑ v, g v) ^ 2 / Fintype.card V + lam ^ k * ∑ v, g v := by
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  set μ : ℝ := (∑ v, g v) / N
  set gPerp : V → ℝ := fun v => g v - μ
  have hgPerp_sum : ∑ v, gPerp v = 0 := by
    simp only [gPerp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
    field_simp
    ring
  have hg_eq : g = gPerp + μ • (1 : V → ℝ) := by
    funext v; simp [gPerp]
  have hMk_row : (M ^ k) *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    simpa using matrix_pow_mulVec_one hrow k
  have hMk_T : (M ^ k)ᵀ = M ^ k := matrix_pow_transpose hM k
  have hMk_sum : ∑ v, ((M ^ k) *ᵥ gPerp) v = 0 :=
    sum_mulVec_eq_zero hMk_T hMk_row hgPerp_sum
  have hone_Mk : (1 : V → ℝ) ⬝ᵥ ((M ^ k) *ᵥ gPerp) = 0 := by
    simpa [dotProduct] using hMk_sum
  have hgPerp_one : gPerp ⬝ᵥ (1 : V → ℝ) = 0 := by
    simpa [dotProduct] using hgPerp_sum
  have hdecomp : g ⬝ᵥ ((M ^ k) *ᵥ g) = gPerp ⬝ᵥ ((M ^ k) *ᵥ gPerp) + N * μ ^ 2 := by
    rw [hg_eq, Matrix.mulVec_add, Matrix.mulVec_smul, matrix_pow_mulVec_one hrow k,
      dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hone_Mk, hgPerp_one]
    have h11 : (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = N := by simp [dotProduct, N]
    rw [h11]
    ring
  have hperp_sq : gPerp ⬝ᵥ gPerp ≤ ∑ v, g v := by
    have h1 : gPerp ⬝ᵥ gPerp = g ⬝ᵥ g - N * μ ^ 2 := by
      have hterm : ∀ v, gPerp v * gPerp v = g v * g v - 2 * μ * g v + μ ^ 2 := fun v => by
        simp only [gPerp]; ring
      rw [dotProduct, Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      have hsum_g : ∑ v, g v = N * μ := by simp only [μ]; field_simp
      rw [hsum_g]
      change g ⬝ᵥ g - 2 * μ * (N * μ) + N * μ ^ 2 = g ⬝ᵥ g - N * μ ^ 2
      ring
    have h2 : g ⬝ᵥ g ≤ ∑ v, g v := by
      unfold dotProduct
      refine Finset.sum_le_sum fun v _ => ?_
      nlinarith [hg0 v, hg1 v]
    have h3 : 0 ≤ N * μ ^ 2 := by positivity
    linarith
  have hsp_k := isSpectralBound_pow hM hrow hlam hsp k gPerp hgPerp_sum
  have hbound : gPerp ⬝ᵥ ((M ^ k) *ᵥ gPerp) ≤ lam ^ k * (gPerp ⬝ᵥ gPerp) := by
    have hsqrt : √(((M ^ k) *ᵥ gPerp) ⬝ᵥ ((M ^ k) *ᵥ gPerp)) ≤ lam ^ k * √(gPerp ⬝ᵥ gPerp) := by
      calc √(((M ^ k) *ᵥ gPerp) ⬝ᵥ ((M ^ k) *ᵥ gPerp))
          ≤ √((lam ^ k) ^ 2 * (gPerp ⬝ᵥ gPerp)) := Real.sqrt_le_sqrt hsp_k
        _ = lam ^ k * √(gPerp ⬝ᵥ gPerp) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hlam k)]
    calc gPerp ⬝ᵥ ((M ^ k) *ᵥ gPerp)
        ≤ |gPerp ⬝ᵥ ((M ^ k) *ᵥ gPerp)| := le_abs_self _
      _ ≤ √(gPerp ⬝ᵥ gPerp) * √(((M ^ k) *ᵥ gPerp) ⬝ᵥ ((M ^ k) *ᵥ gPerp)) :=
          abs_dotProduct_le_sqrt _ _
      _ ≤ √(gPerp ⬝ᵥ gPerp) * (lam ^ k * √(gPerp ⬝ᵥ gPerp)) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = lam ^ k * (√(gPerp ⬝ᵥ gPerp) * √(gPerp ⬝ᵥ gPerp)) := by ring
      _ = lam ^ k * (gPerp ⬝ᵥ gPerp) := by rw [Real.mul_self_sqrt (dot_self_nonneg gPerp)]
  have hNmu : N * μ ^ 2 = (∑ v, g v) ^ 2 / N := by
    simp only [μ]; field_simp
  rw [hdecomp, hNmu]
  have hmul : lam ^ k * (gPerp ⬝ᵥ gPerp) ≤ lam ^ k * ∑ v, g v :=
    mul_le_mul_of_nonneg_left hperp_sq (pow_nonneg hlam k)
  linarith

private lemma rotMap_cut_eq_indicator_dotProduct {V L : Type*} [Fintype V] [Fintype L]
    [DecidableEq V] (G : RotationMap V L) (S T : Finset V) :
    ((Finset.univ.filter fun p : V × L => p.1 ∈ S ∧ (G.rot p).1 ∈ T).card : ℝ) =
      EndpointMapMultigraph.indicator S ⬝ᵥ (G.adjMatrix *ᵥ EndpointMapMultigraph.indicator T) := by
  classical
  simp only [dotProduct, RotationMap.adjMatrix_mulVec_apply, Finset.mul_sum,
    ← Fintype.sum_prod_type', Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : (G.rot p).1 ∈ T <;>
    simp [EndpointMapMultigraph.indicator, h1, h2]

private lemma rotMap_cut_lower_bound {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V]
    [Nonempty V] {G : RotationMap V L} {lam : ℝ} (hG : G.IsNDLambdaGraph lam) (S : Finset V) :
    (1 - lam) * (Fintype.card L : ℝ) * (S.card : ℝ) * ((Sᶜ).card : ℝ) / Fintype.card V ≤
      ((Finset.univ.filter fun p : V × L => p.1 ∈ S ∧ (G.rot p).1 ∈ Sᶜ).card : ℝ) := by
  obtain ⟨hlam, hb⟩ := hG
  set N : ℝ := (Fintype.card V : ℝ)
  have hNpos : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have hST : (S.card : ℝ) + ((Sᶜ).card : ℝ) = N := by
    unfold N
    exact_mod_cast Finset.card_add_card_compl S
  have h1S : 1 - (S.card : ℝ) / N = (Sᶜ).card / N := by field_simp; linarith
  have h1T : 1 - ((Sᶜ).card : ℝ) / N = S.card / N := by field_simp; linarith
  have hmain := abs_indicator_dotProduct_mulVec_sub_le G.adjMatrix_transpose
    (by positivity : (0 : ℝ) ≤ (Fintype.card L : ℝ) * lam) G.adjMatrix_mulVec_one hb S Sᶜ
  rw [← rotMap_cut_eq_indicator_dotProduct] at hmain
  have hsq : √((S.card : ℝ) * (1 - S.card / N)) * √(((Sᶜ).card : ℝ) * (1 - (Sᶜ).card / N)) =
      (S.card : ℝ) * (Sᶜ).card / N := by
    rw [h1S, h1T]
    have harg1 : (S.card : ℝ) * ((Sᶜ).card / N) = (S.card : ℝ) * (Sᶜ).card / N := by ring
    have harg2 : ((Sᶜ).card : ℝ) * (S.card / N) = (S.card : ℝ) * (Sᶜ).card / N := by ring
    rw [harg1, harg2, Real.mul_self_sqrt (by positivity)]
  have hlow := (abs_le.mp hmain).1
  have hlow' : (Fintype.card L : ℝ) * S.card * (Sᶜ).card / N -
      (Fintype.card L : ℝ) * lam * ((S.card : ℝ) * (Sᶜ).card / N) ≤
      ((Finset.univ.filter fun p : V × L => p.1 ∈ S ∧ (G.rot p).1 ∈ Sᶜ).card : ℝ) := by
    have hmul : (Fintype.card L : ℝ) * lam * √((S.card : ℝ) * (1 - S.card / N)) *
        √(((Sᶜ).card : ℝ) * (1 - (Sᶜ).card / N)) =
        (Fintype.card L : ℝ) * lam * ((S.card : ℝ) * (Sᶜ).card / N) := by
      rw [mul_assoc, hsq]
    linarith
  have hfactor : (1 - lam) * (Fintype.card L : ℝ) * S.card * (Sᶜ).card / N =
      (Fintype.card L : ℝ) * S.card * (Sᶜ).card / N -
      (Fintype.card L : ℝ) * lam * ((S.card : ℝ) * (Sᶜ).card / N) := by ring
  linarith

private lemma cloud_viol_ge (E : ExpanderFamily) (lvl : ℕ) (f : Fin (E.size lvl) → Fin 16) :
    ∃ cStar : Fin 16,
      (∀ c : Fin 16, (Finset.univ.filter fun j => f j = c).card ≤
        (Finset.univ.filter fun j => f j = cStar).card) ∧
      (3 / 10 : ℝ) * (E.deg : ℝ) *
        ((Finset.univ.filter fun j => f j ≠ cStar).card : ℝ) ≤
        ((Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          f p.1 ≠ f ((E.graph lvl).rot p).1).card : ℝ) := by
  have hne : (Finset.univ : Finset (Fin 16)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨cStar, _, hcMax⟩ :=
    Finset.exists_max_image Finset.univ (fun c => (Finset.univ.filter fun j => f j = c).card) hne
  refine ⟨cStar, fun c => hcMax c (Finset.mem_univ c), ?_⟩
  have hVpos : 0 < E.size lvl := by
    unfold ExpanderFamily.size
    have := E.base_ge_two
    positivity
  have : Nonempty (Fin (E.size lvl)) := ⟨⟨0, hVpos⟩⟩
  set N : ℝ := (Fintype.card (Fin (E.size lvl)) : ℝ)
  have hNpos : 0 < N := by
    unfold N
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin (E.size lvl)))
  set a : Fin 16 → ℕ := fun c => (Finset.univ.filter fun j => f j = c).card
  set Sstar : Finset (Fin (E.size lvl)) := Finset.univ.filter fun j => f j ≠ cStar
  by_cases hmaj : N ≤ 2 * (a cStar : ℝ)
  · have hcompl : Sstarᶜ = Finset.univ.filter fun j => f j = cStar := by
      ext j; simp [Sstar]
    have hcard_compl : (Sstarᶜ).card = a cStar := by rw [hcompl]
    have hcut := rotMap_cut_lower_bound (E.isExpander lvl) Sstar
    have hsub : (Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          p.1 ∈ Sstar ∧ ((E.graph lvl).rot p).1 ∈ Sstarᶜ) ⊆
        Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          f p.1 ≠ f ((E.graph lvl).rot p).1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcompl, Sstar] at hp ⊢
      rw [hp.2]; exact hp.1
    have hcard_le : ((Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          p.1 ∈ Sstar ∧ ((E.graph lvl).rot p).1 ∈ Sstarᶜ).card : ℝ) ≤
        ((Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          f p.1 ≠ f ((E.graph lvl).rot p).1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hfrac : (1 / 2 : ℝ) ≤ (a cStar : ℝ) / N := by
      rw [div_le_div_iff₀ (by norm_num) hNpos]; linarith
    have hstep : (3 / 10 : ℝ) * (E.deg : ℝ) * (Sstar.card : ℝ) ≤
        (1 - 2 / 5 : ℝ) * (Fintype.card (Fin E.deg) : ℝ) * (Sstar.card : ℝ) *
          ((Sstarᶜ).card : ℝ) / N := by
      rw [hcard_compl, Fintype.card_fin]
      have : (1 - 2 / 5 : ℝ) * (E.deg : ℝ) * (Sstar.card : ℝ) * (a cStar : ℝ) / N =
          (3 / 5 : ℝ) * (E.deg : ℝ) * (Sstar.card : ℝ) * ((a cStar : ℝ) / N) := by ring
      rw [this]
      have hnn : 0 ≤ (3 / 5 : ℝ) * (E.deg : ℝ) * (Sstar.card : ℝ) := by positivity
      nlinarith
    exact le_trans hstep (le_trans hcut hcard_le)
  · push Not at hmaj
    have hpart : (Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          f p.1 ≠ f ((E.graph lvl).rot p).1).card =
        ∑ c : Fin 16, (Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          p.1 ∈ (Finset.univ.filter fun j => f j = c) ∧
          ((E.graph lvl).rot p).1 ∈ (Finset.univ.filter fun j => f j = c)ᶜ).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_compl]
        constructor
        · intro hne'; exact ⟨f p.1, rfl, hne'.symm⟩
        · rintro ⟨c, hc1, hc2⟩; rw [hc1]; exact Ne.symm hc2
      · intro c₁ _ c₂ _ hne'
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne' (h1.1.symm.trans h2.1)
    have hsum_a : ∑ c : Fin 16, (a c : ℝ) = N := by
      have hnat : ∑ c : Fin 16, a c = Fintype.card (Fin (E.size lvl)) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp
        · intro c₁ _ c₂ _ hne'
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne' (h1.symm.trans h2)
      change ∑ c : Fin 16, (a c : ℝ) = (Fintype.card (Fin (E.size lvl)) : ℝ)
      exact_mod_cast hnat
    have hminor_le : (Sstar.card : ℝ) ≤ N := by
      change (Sstar.card : ℝ) ≤ (Fintype.card (Fin (E.size lvl)) : ℝ)
      exact_mod_cast Finset.card_le_univ Sstar
    have hterm : ∀ c : Fin 16, (3 / 10 : ℝ) * (E.deg : ℝ) * (a c : ℝ) ≤
        ((Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
          p.1 ∈ (Finset.univ.filter fun j => f j = c) ∧
          ((E.graph lvl).rot p).1 ∈ (Finset.univ.filter fun j => f j = c)ᶜ).card : ℝ) := by
      intro c
      set Sc := Finset.univ.filter fun j => f j = c
      have hcut := rotMap_cut_lower_bound (E.isExpander lvl) Sc
      have hca : (a c : ℝ) ≤ (a cStar : ℝ) := by exact_mod_cast hcMax c (Finset.mem_univ c)
      have hSc_compl : (Sc.card : ℝ) + ((Scᶜ).card : ℝ) = N := by
        unfold N
        exact_mod_cast Finset.card_add_card_compl Sc
      have hfrac : (1 / 2 : ℝ) ≤ ((Scᶜ).card : ℝ) / N := by
        rw [div_le_div_iff₀ (by norm_num) hNpos]
        have hSc_eq : (Sc.card : ℝ) = (a c : ℝ) := rfl
        linarith
      have hstep : (3 / 10 : ℝ) * (E.deg : ℝ) * (a c : ℝ) ≤
          (1 - 2 / 5 : ℝ) * (Fintype.card (Fin E.deg) : ℝ) * (Sc.card : ℝ) *
            ((Scᶜ).card : ℝ) / N := by
        rw [Fintype.card_fin]
        have hSc_eq : (Sc.card : ℝ) = (a c : ℝ) := rfl
        rw [hSc_eq]
        have hre : (1 - 2 / 5 : ℝ) * (E.deg : ℝ) * (a c : ℝ) * ((Scᶜ).card : ℝ) / N =
            (3 / 5 : ℝ) * (E.deg : ℝ) * (a c : ℝ) * (((Scᶜ).card : ℝ) / N) := by ring
        rw [hre]
        have hnn : 0 ≤ (3 / 5 : ℝ) * (E.deg : ℝ) * (a c : ℝ) := by positivity
        have hm := mul_le_mul_of_nonneg_left hfrac hnn
        linarith
      exact le_trans hstep hcut
    calc (3 / 10 : ℝ) * (E.deg : ℝ) * (Sstar.card : ℝ)
        ≤ (3 / 10 : ℝ) * (E.deg : ℝ) * N := by
          exact mul_le_mul_of_nonneg_left hminor_le (by positivity)
      _ = ∑ c : Fin 16, (3 / 10 : ℝ) * (E.deg : ℝ) * (a c : ℝ) := by
          rw [← Finset.mul_sum, hsum_a]
      _ ≤ ∑ c : Fin 16, ((Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
            p.1 ∈ (Finset.univ.filter fun j => f j = c) ∧
            ((E.graph lvl).rot p).1 ∈ (Finset.univ.filter fun j => f j = c)ᶜ).card : ℝ) :=
          Finset.sum_le_sum fun c _ => hterm c
      _ = ((Finset.univ.filter fun p : Fin (E.size lvl) × Fin E.deg =>
            f p.1 ≠ f ((E.graph lvl).rot p).1).card : ℝ) := by
          rw [hpart, Nat.cast_sum]

/-! ### Section 2: Preprocessing (degree reduction, expanderization, lazy self-loops) -/

/-- **Helper computing the smallest expander level covering `k`.** -/
def levelOfFrom (b k lvl : ℕ) : ℕ → ℕ
  | 0 => lvl
  | fuel + 1 => if k ≤ b ^ (lvl + 1) then lvl else levelOfFrom b k (lvl + 1) fuel

/-- **Smallest level `lvl` of `E` with `k ≤ E.size lvl`.** -/
def levelOf (E : ExpanderFamily) (k : ℕ) : ℕ :=
  levelOfFrom E.base k 0 k

private lemma levelOfFrom_ge (b k lvl fuel : ℕ) (h : k ≤ b ^ (lvl + 1 + fuel)) :
    k ≤ b ^ (levelOfFrom b k lvl fuel + 1) := by
  induction fuel generalizing lvl with
  | zero => simpa [levelOfFrom] using h
  | succ fuel ih =>
    simp only [levelOfFrom]
    split_ifs with hk
    · exact hk
    · exact ih (lvl + 1) (by convert h using 2; omega)

private lemma levelOfFrom_min (b k lvl fuel : ℕ) (h : lvl = 0 ∨ b ^ lvl < k) :
    levelOfFrom b k lvl fuel = 0 ∨ b ^ (levelOfFrom b k lvl fuel) < k := by
  induction fuel generalizing lvl with
  | zero => simpa [levelOfFrom] using h
  | succ fuel ih =>
    simp only [levelOfFrom]
    split_ifs with hk
    · exact h
    · exact ih (lvl + 1) (Or.inr (Nat.lt_of_not_ge hk))

private lemma le_pow_succ_of_ge_two (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : k ≤ b ^ (k + 1) := by
  calc k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ b ^ (k + 1) := Nat.pow_le_pow_left hb (k + 1)

/-- **Every `k` is bounded by `E.size (levelOf E k)`.** -/
lemma le_size_levelOf (E : ExpanderFamily) (k : ℕ) : k ≤ E.size (levelOf E k) := by
  unfold ExpanderFamily.size levelOf
  exact levelOfFrom_ge E.base k 0 k
    (by rw [zero_add, add_comm]; exact le_pow_succ_of_ge_two E.base E.base_ge_two k)

private lemma size_levelOf_le (E : ExpanderFamily) {k : ℕ} (hk : 0 < k) :
    E.size (levelOf E k) ≤ E.base * k := by
  rcases levelOfFrom_min E.base k 0 k (Or.inl rfl) with h0 | hlt
  · change E.base ^ (levelOf E k + 1) ≤ E.base * k
    rw [levelOf, h0, zero_add, pow_one]
    exact Nat.le_mul_of_pos_right E.base hk
  · change E.base ^ (levelOf E k + 1) ≤ E.base * k
    rw [pow_succ']
    exact Nat.mul_le_mul_left E.base (Nat.le_of_lt hlt)

/-- **Regular degree of the preprocessed constraint graph.** Equal to `2 * (3 * E.deg + 1)`:
`E.deg + 1` edges from degree reduction, `2 * E.deg` from two expander copies, and `3 * E.deg + 1`
lazy self-loops. -/
def preDeg (E : ExpanderFamily) : ℕ :=
  2 * (3 * E.deg + 1)

/-- **Vertex count multiplier of preprocessing.** A well-formed input with `m > 0` edges produces
at most `preVarMult E * m` preprocessed variables. -/
def preVarMult (E : ExpanderFamily) : ℕ :=
  2 * E.base ^ 2

/-- **Soundness preservation factor of preprocessing.** -/
def preSoundConst (E : ExpanderFamily) : ℚ :=
  3 / (40 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1))

/-- **Positivity of `preDeg`.** -/
theorem preDeg_pos (E : ExpanderFamily) : 0 < preDeg E := by
  unfold preDeg; omega

/-- **Positivity of `preVarMult`.** -/
theorem preVarMult_pos (E : ExpanderFamily) : 0 < preVarMult E := by
  unfold preVarMult
  have := E.base_ge_two
  positivity

/-- **Positivity of `preSoundConst`.** -/
theorem preSoundConst_pos (E : ExpanderFamily) : 0 < preSoundConst E := by
  unfold preSoundConst
  have hb : (0 : ℚ) < E.base := by exact_mod_cast (by have := E.base_ge_two; omega : 0 < E.base)
  have hd : (0 : ℚ) < E.deg := by exact_mod_cast E.deg_pos
  positivity

/-- **Computable well-formedness check for `RawCSP16`.** -/
def RawCSP16.checkWF (G : RawCSP16) : Bool :=
  G.edges.all fun e => decide (e.u < G.numVars ∧ e.v < G.numVars)

/-- **Boolean well-formedness check agrees with `RawCSP16.WellFormed`.** -/
lemma checkWF_eq_true_iff (G : RawCSP16) : G.checkWF = true ↔ G.WellFormed := by
  simp [RawCSP16.checkWF, RawCSP16.WellFormed]

/-- **Endpoint vertex of the `idx`-th half-edge incidence of `G`.** -/
def incVertex (G : RawCSP16) (idx : ℕ) : ℕ :=
  match G.edges[idx / 2]? with
  | none => 0
  | some e => if idx % 2 = 0 then e.u else e.v

/-- **Opposite half-edge index paired with `idx`.** -/
def incPartner (idx : ℕ) : ℕ :=
  if idx % 2 = 0 then idx + 1 else idx - 1

/-- **Constraint predicate attached to the `idx`-th half-edge incidence of `G`.** -/
def incPred (G : RawCSP16) (idx : ℕ) : Fin 16 → Fin 16 → Bool :=
  match G.edges[idx / 2]? with
  | none => fun _ _ => true
  | some e => if idx % 2 = 0 then e.pred else fun a b => e.pred b a

private lemma incPartner_lt {m idx : ℕ} (h : idx < 2 * m) : incPartner idx < 2 * m := by
  unfold incPartner; split_ifs <;> omega

private lemma incPartner_invol (idx : ℕ) : incPartner (incPartner idx) = idx := by
  unfold incPartner; split_ifs <;> omega

private lemma incPartner_div_two (idx : ℕ) : incPartner idx / 2 = idx / 2 := by
  unfold incPartner; split_ifs <;> omega

private lemma incPred_partner (G : RawCSP16) (idx : ℕ) (a b : Fin 16) :
    incPred G (incPartner idx) b a = incPred G idx a b := by
  unfold incPred
  rw [incPartner_div_two]
  cases G.edges[idx / 2]? with
  | none => rfl
  | some e =>
    unfold incPartner
    split_ifs <;> first | rfl | omega

private lemma incVertex_lt {G : RawCSP16} (hG : G.WellFormed) {idx : ℕ}
    (hidx : idx < 2 * G.edges.length) : incVertex G idx < G.numVars := by
  unfold incVertex
  have hdiv : idx / 2 < G.edges.length := by omega
  rw [List.getElem?_eq_getElem hdiv]
  have hmem : G.edges[idx / 2] ∈ G.edges := List.getElem_mem hdiv
  have hw := hG _ hmem
  split_ifs
  · exact hw.1
  · exact hw.2

/-- **Ordered list of half-edge incidence indices touching vertex `x`.** -/
def incList (G : RawCSP16) (x : ℕ) : List ℕ :=
  (List.range (2 * G.edges.length)).filter fun idx => decide (incVertex G idx = x)

/-- **Total incidence degree of vertex `x` in `G`.** -/
def vertDeg (G : RawCSP16) (x : ℕ) : ℕ :=
  (incList G x).length

private lemma incList_nodup (G : RawCSP16) (x : ℕ) : (incList G x).Nodup :=
  (List.nodup_range).filter _

private lemma mem_incList_iff (G : RawCSP16) (x idx : ℕ) :
    idx ∈ incList G x ↔ idx < 2 * G.edges.length ∧ incVertex G idx = x := by
  simp [incList]

private lemma sum_vertDeg {G : RawCSP16} (hG : G.WellFormed) :
    ∑ x ∈ Finset.range G.numVars, vertDeg G x = 2 * G.edges.length := by
  have hcard : ∀ x, vertDeg G x =
      ((Finset.range (2 * G.edges.length)).filter fun idx => incVertex G idx = x).card := by
    intro x
    unfold vertDeg
    rw [← List.toFinset_card_of_nodup (incList_nodup G x)]
    congr 1
    ext idx
    simp [incList]
  simp_rw [hcard]
  rw [← Finset.card_biUnion]
  · have hunion : (Finset.range G.numVars).biUnion
        (fun x => (Finset.range (2 * G.edges.length)).filter fun idx => incVertex G idx = x) =
        Finset.range (2 * G.edges.length) := by
      ext idx
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hlt, _⟩; exact hlt
      · intro hlt; exact ⟨incVertex G idx, incVertex_lt hG hlt, hlt, rfl⟩
    rw [hunion, Finset.card_range]
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro idx hx hy
    simp only [Finset.mem_filter] at hx hy
    exact hxy (hx.2.symm.trans hy.2)

/-- **Expander cloud size allocated to vertex `x` during degree reduction.** -/
def cloudSize (E : ExpanderFamily) (G : RawCSP16) (x : ℕ) : ℕ :=
  if vertDeg G x = 0 then 0 else E.size (levelOf E (vertDeg G x))

/-- **Prefix sum of cloud sizes before vertex `x`.** -/
def cloudOffset (E : ExpanderFamily) (G : RawCSP16) (x : ℕ) : ℕ :=
  ((List.range x).map (cloudSize E G)).sum

private lemma cloudOffset_succ (E : ExpanderFamily) (G : RawCSP16) (x : ℕ) :
    cloudOffset E G (x + 1) = cloudOffset E G x + cloudSize E G x := by
  simp [cloudOffset, List.range_succ]

private lemma cloudOffset_eq_sum (E : ExpanderFamily) (G : RawCSP16) (n : ℕ) :
    cloudOffset E G n = ∑ x ∈ Finset.range n, cloudSize E G x := by
  induction n with
  | zero => simp [cloudOffset]
  | succ n ih => rw [cloudOffset_succ, ih, Finset.sum_range_succ]

private lemma cloudOffset_mono (E : ExpanderFamily) (G : RawCSP16) {x y : ℕ} (h : x ≤ y) :
    cloudOffset E G x ≤ cloudOffset E G y := by
  rw [cloudOffset_eq_sum, cloudOffset_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- **Decompose a degree-reduced vertex index `v` into `(cloud, localIndex)`.** -/
def findCloud (E : ExpanderFamily) (G : RawCSP16) (v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if cloudOffset E G n ≤ v then (n, v - cloudOffset E G n)
    else findCloud E G v n

private lemma findCloud_spec (E : ExpanderFamily) (G : RawCSP16) (v n : ℕ)
    (hv : v < cloudOffset E G n) :
    (findCloud E G v n).1 < n ∧
    (findCloud E G v n).2 < cloudSize E G (findCloud E G v n).1 ∧
    cloudOffset E G (findCloud E G v n).1 + (findCloud E G v n).2 = v := by
  induction n with
  | zero => simp [cloudOffset] at hv
  | succ n ih =>
    simp only [findCloud]
    split_ifs with hle
    · rw [cloudOffset_succ] at hv
      dsimp only
      exact ⟨Nat.lt_succ_self n, by omega, by omega⟩
    · have hv' : v < cloudOffset E G n := Nat.lt_of_not_ge hle
      obtain ⟨h1, h2, h3⟩ := ih hv'
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

private lemma findCloud_offset (E : ExpanderFamily) (G : RawCSP16) (n x j : ℕ)
    (hx : x < n) (hj : j < cloudSize E G x) :
    findCloud E G (cloudOffset E G x + j) n = (x, j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [findCloud]
    by_cases hxn : x = n
    · subst hxn
      simp only [Nat.le_add_right, ite_true]
      ext <;> simp
    · have hxlt : x < n := by omega
      have hlt : cloudOffset E G x + j < cloudOffset E G n := by
        calc cloudOffset E G x + j < cloudOffset E G x + cloudSize E G x := Nat.add_lt_add_left hj _
          _ = cloudOffset E G (x + 1) := (cloudOffset_succ E G x).symm
          _ ≤ cloudOffset E G n := cloudOffset_mono E G (Nat.succ_le_of_lt hxlt)
      simp only [Nat.not_le_of_lt hlt, ite_false]
      exact ih hxlt

private lemma vertDeg_pos_of_cloudSize_pos {E : ExpanderFamily} {G : RawCSP16} {x : ℕ}
    (h : 0 < cloudSize E G x) : 0 < vertDeg G x := by
  unfold cloudSize at h
  split_ifs at h with h0
  · omega
  · exact Nat.pos_of_ne_zero h0

private lemma cloudSize_eq_of_deg_pos (E : ExpanderFamily) (G : RawCSP16) {x : ℕ}
    (h : 0 < vertDeg G x) : cloudSize E G x = E.size (levelOf E (vertDeg G x)) := by
  unfold cloudSize
  simp only [Nat.ne_of_gt h, ite_false]

private lemma vertDeg_le_cloudSize (E : ExpanderFamily) (G : RawCSP16) (x : ℕ) :
    vertDeg G x ≤ cloudSize E G x := by
  unfold cloudSize
  split_ifs with h0
  · omega
  · exact le_size_levelOf E (vertDeg G x)

private lemma cloudSize_le_base_mul_deg (E : ExpanderFamily) (G : RawCSP16) (x : ℕ) :
    cloudSize E G x ≤ E.base * vertDeg G x := by
  unfold cloudSize
  split_ifs with h0
  · simp
  · exact size_levelOf_le E (Nat.pos_of_ne_zero h0)

/-- **Nonempty well-formed instances have positive degree-reduced vertex count.** -/
lemma degRedNumVars_pos {E : ExpanderFamily} {G : RawCSP16}
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    0 < cloudOffset E G G.numVars := by
  rw [cloudOffset_eq_sum]
  have hsum := sum_vertDeg hG
  have hle : ∑ x ∈ Finset.range G.numVars, vertDeg G x ≤
      ∑ x ∈ Finset.range G.numVars, cloudSize E G x :=
    Finset.sum_le_sum fun x _ => vertDeg_le_cloudSize E G x
  omega

private lemma degRedNumVars_le {E : ExpanderFamily} {G : RawCSP16} (hG : G.WellFormed) :
    cloudOffset E G G.numVars ≤ 2 * E.base * G.edges.length := by
  rw [cloudOffset_eq_sum]
  calc ∑ x ∈ Finset.range G.numVars, cloudSize E G x
      ≤ ∑ x ∈ Finset.range G.numVars, E.base * vertDeg G x :=
        Finset.sum_le_sum fun x _ => cloudSize_le_base_mul_deg E G x
    _ = E.base * ∑ x ∈ Finset.range G.numVars, vertDeg G x := by rw [← Finset.mul_sum]
    _ = E.base * (2 * G.edges.length) := by rw [sum_vertDeg hG]
    _ = 2 * E.base * G.edges.length := by ring

/-- **Rotation map of the degree-reduced graph `G₁`.** -/
def degRedRot (E : ExpanderFamily) (G : RawCSP16) (v p : ℕ) : ℕ × ℕ :=
  let xj := findCloud E G v G.numVars
  let x := xj.1
  let j := xj.2
  if p < E.deg then
    let r := E.rot (levelOf E (vertDeg G x)) j p
    (cloudOffset E G x + r.1, r.2)
  else
    match (incList G x)[j]? with
    | some idx =>
      let idx' := incPartner idx
      let x' := incVertex G idx'
      let j' := (incList G x').idxOf idx'
      (cloudOffset E G x' + j', E.deg)
    | none => (v, E.deg)

/-- **Constraint predicate of the degree-reduced graph `G₁`.** -/
def degRedPred (E : ExpanderFamily) (G : RawCSP16) (v p : ℕ) :
    Fin 16 → Fin 16 → Bool :=
  let xj := findCloud E G v G.numVars
  let x := xj.1
  let j := xj.2
  if p < E.deg then
    fun a b => decide (a = b)
  else
    match (incList G x)[j]? with
    | some idx => incPred G idx
    | none => fun _ _ => true

/-- **Range preservation of `degRedRot`.** -/
lemma degRedRot_lt {E : ExpanderFamily} {G : RawCSP16} (hG : G.WellFormed)
    {v : ℕ} (p : ℕ) (hv : v < cloudOffset E G G.numVars) :
    (degRedRot E G v p).1 < cloudOffset E G G.numVars ∧ (degRedRot E G v p).2 < E.deg + 1 := by
  unfold degRedRot
  obtain ⟨hx, hj, hsum⟩ := findCloud_spec E G v G.numVars hv
  set x := (findCloud E G v G.numVars).1
  set j := (findCloud E G v G.numVars).2
  split_ifs with hpd
  · have hdeg : 0 < vertDeg G x :=
      vertDeg_pos_of_cloudSize_pos (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    have hcs : cloudSize E G x = E.size (levelOf E (vertDeg G x)) :=
      cloudSize_eq_of_deg_pos E G hdeg
    have hj' : j < E.base ^ (levelOf E (vertDeg G x) + 1) := by
      simpa [hcs, ExpanderFamily.size] using hj
    obtain ⟨hr1, hr2⟩ := E.rot_lt (levelOf E (vertDeg G x)) j p hj' hpd
    have hr1' : (E.rot (levelOf E (vertDeg G x)) j p).1 < cloudSize E G x := by
      simpa [hcs, ExpanderFamily.size] using hr1
    have hlt : cloudOffset E G x + (E.rot (levelOf E (vertDeg G x)) j p).1 <
        cloudOffset E G G.numVars := by
      calc cloudOffset E G x + (E.rot (levelOf E (vertDeg G x)) j p).1
          < cloudOffset E G x + cloudSize E G x := Nat.add_lt_add_left hr1' _
        _ = cloudOffset E G (x + 1) := (cloudOffset_succ E G x).symm
        _ ≤ cloudOffset E G G.numVars := cloudOffset_mono E G (Nat.succ_le_of_lt hx)
    exact ⟨hlt, Nat.lt_succ_of_lt hr2⟩
  · change (match (incList G x)[j]? with
      | some idx => (cloudOffset E G (incVertex G (incPartner idx)) +
          (incList G (incVertex G (incPartner idx))).idxOf (incPartner idx), E.deg)
      | none => (v, E.deg)).1 < cloudOffset E G G.numVars ∧
      (match (incList G x)[j]? with
      | some idx => (cloudOffset E G (incVertex G (incPartner idx)) +
          (incList G (incVertex G (incPartner idx))).idxOf (incPartner idx), E.deg)
      | none => (v, E.deg)).2 < E.deg + 1
    cases hget : (incList G x)[j]? with
    | none => exact ⟨hv, Nat.lt_succ_self E.deg⟩
    | some idx =>
      have hmem : idx ∈ incList G x := List.mem_of_getElem? hget
      have hidx_lt : idx < 2 * G.edges.length := ((mem_incList_iff G x idx).mp hmem).1
      set idx' := incPartner idx
      have hidx'_lt : idx' < 2 * G.edges.length := incPartner_lt hidx_lt
      set x' := incVertex G idx'
      have hx' : x' < G.numVars := incVertex_lt hG hidx'_lt
      have hmem' : idx' ∈ incList G x' := (mem_incList_iff G x' idx').mpr ⟨hidx'_lt, rfl⟩
      have hj'_lt : (incList G x').idxOf idx' < cloudSize E G x' :=
        Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem') (vertDeg_le_cloudSize E G x')
      have hlt : cloudOffset E G x' + (incList G x').idxOf idx' < cloudOffset E G G.numVars := by
        calc cloudOffset E G x' + (incList G x').idxOf idx'
            < cloudOffset E G x' + cloudSize E G x' := Nat.add_lt_add_left hj'_lt _
          _ = cloudOffset E G (x' + 1) := (cloudOffset_succ E G x').symm
          _ ≤ cloudOffset E G G.numVars := cloudOffset_mono E G (Nat.succ_le_of_lt hx')
      exact ⟨hlt, Nat.lt_succ_self E.deg⟩

/-- **Involution property of `degRedRot`.** -/
lemma degRedRot_inv {E : ExpanderFamily} {G : RawCSP16} (hG : G.WellFormed)
    {v p : ℕ} (hv : v < cloudOffset E G G.numVars) (hp : p < E.deg + 1) :
    degRedRot E G (degRedRot E G v p).1 (degRedRot E G v p).2 = (v, p) := by
  obtain ⟨hx, hj, hsum⟩ := findCloud_spec E G v G.numVars hv
  set x := (findCloud E G v G.numVars).1
  set j := (findCloud E G v G.numVars).2
  by_cases hpd : p < E.deg
  · have hdeg : 0 < vertDeg G x :=
      vertDeg_pos_of_cloudSize_pos (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    have hcs : cloudSize E G x = E.size (levelOf E (vertDeg G x)) :=
      cloudSize_eq_of_deg_pos E G hdeg
    have hj' : j < E.base ^ (levelOf E (vertDeg G x) + 1) := by
      simpa [hcs, ExpanderFamily.size] using hj
    obtain ⟨hr1, hr2⟩ := E.rot_lt (levelOf E (vertDeg G x)) j p hj' hpd
    have hr1' : (E.rot (levelOf E (vertDeg G x)) j p).1 < cloudSize E G x := by
      simpa [hcs, ExpanderFamily.size] using hr1
    have hstep : degRedRot E G v p =
        (cloudOffset E G x + (E.rot (levelOf E (vertDeg G x)) j p).1,
          (E.rot (levelOf E (vertDeg G x)) j p).2) := by
      simp only [degRedRot, hpd, ite_true, x, j]
    rw [hstep]
    simp only [degRedRot, findCloud_offset E G G.numVars x _ hx hr1', hr2, ite_true,
      E.rot_inv (levelOf E (vertDeg G x)) j p hj' hpd, hsum]
  · have hpeq : p = E.deg := by omega
    subst hpeq
    cases hget : (incList G x)[j]? with
    | none =>
      have hstep : degRedRot E G v E.deg = (v, E.deg) := by
        simp only [degRedRot, lt_irrefl, ite_false, x, j, hget]
      rw [hstep]
      exact hstep
    | some idx =>
      have hmem : idx ∈ incList G x := List.mem_of_getElem? hget
      have hidx_spec := (mem_incList_iff G x idx).mp hmem
      have hj_lt_deg : j < (incList G x).length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      have hget_val : (incList G x)[j] = idx := by
        rw [List.getElem?_eq_getElem hj_lt_deg] at hget
        exact Option.some.inj hget
      set idx' := incPartner idx
      have hidx'_lt : idx' < 2 * G.edges.length := incPartner_lt hidx_spec.1
      set x' := incVertex G idx'
      have hx' : x' < G.numVars := incVertex_lt hG hidx'_lt
      have hmem' : idx' ∈ incList G x' := (mem_incList_iff G x' idx').mpr ⟨hidx'_lt, rfl⟩
      set j' := (incList G x').idxOf idx'
      have hj'_lt_deg : j' < (incList G x').length := List.idxOf_lt_length_of_mem hmem'
      have hj'_lt_cs : j' < cloudSize E G x' :=
        Nat.lt_of_lt_of_le hj'_lt_deg (vertDeg_le_cloudSize E G x')
      have hstep : degRedRot E G v E.deg = (cloudOffset E G x' + j', E.deg) := by
        simp only [degRedRot, lt_irrefl, ite_false, x, j, hget, idx', x', j']
      rw [hstep]
      have hget' : (incList G x')[j']? = some idx' := by
        rw [List.getElem?_eq_getElem hj'_lt_deg, List.getElem_idxOf]
      have hidx_back : (incList G x).idxOf idx = j := by
        rw [← hget_val]
        exact List.Nodup.idxOf_getElem (incList_nodup G x) j hj_lt_deg
      simp only [degRedRot, lt_irrefl, ite_false]
      rw [findCloud_offset E G G.numVars x' j' hx' hj'_lt_cs, hget']
      dsimp only
      rw [incPartner_invol, hidx_spec.2, hidx_back, hsum]

/-- **Symmetry of `degRedPred` under half-edge reversal.** -/
lemma degRedPred_symm {E : ExpanderFamily} {G : RawCSP16} (hG : G.WellFormed)
    {v p : ℕ} (hv : v < cloudOffset E G G.numVars) (hp : p < E.deg + 1) (a b : Fin 16) :
    degRedPred E G (degRedRot E G v p).1 (degRedRot E G v p).2 b a = degRedPred E G v p a b := by
  obtain ⟨hx, hj, _⟩ := findCloud_spec E G v G.numVars hv
  set x := (findCloud E G v G.numVars).1
  set j := (findCloud E G v G.numVars).2
  by_cases hpd : p < E.deg
  · have hdeg : 0 < vertDeg G x :=
      vertDeg_pos_of_cloudSize_pos (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
    have hcs : cloudSize E G x = E.size (levelOf E (vertDeg G x)) :=
      cloudSize_eq_of_deg_pos E G hdeg
    have hj' : j < E.base ^ (levelOf E (vertDeg G x) + 1) := by
      simpa [hcs, ExpanderFamily.size] using hj
    obtain ⟨hr1, hr2⟩ := E.rot_lt (levelOf E (vertDeg G x)) j p hj' hpd
    have hr1' : (E.rot (levelOf E (vertDeg G x)) j p).1 < cloudSize E G x := by
      simpa [hcs, ExpanderFamily.size] using hr1
    have hstep : degRedRot E G v p =
        (cloudOffset E G x + (E.rot (levelOf E (vertDeg G x)) j p).1,
          (E.rot (levelOf E (vertDeg G x)) j p).2) := by
      simp only [degRedRot, hpd, ite_true, x, j]
    rw [hstep]
    simp only [degRedPred, findCloud_offset E G G.numVars x _ hx hr1', hr2, hpd, ite_true]
    exact decide_eq_decide.mpr eq_comm
  · have hpeq : p = E.deg := by omega
    subst hpeq
    cases hget : (incList G x)[j]? with
    | none =>
      have hstep : degRedRot E G v E.deg = (v, E.deg) := by
        simp only [degRedRot, lt_irrefl, ite_false, x, j, hget]
      rw [hstep]
      simp only [degRedPred, lt_irrefl, ite_false, x, j, hget]
    | some idx =>
      have hmem : idx ∈ incList G x := List.mem_of_getElem? hget
      have hidx_lt : idx < 2 * G.edges.length := ((mem_incList_iff G x idx).mp hmem).1
      set idx' := incPartner idx
      have hidx'_lt : idx' < 2 * G.edges.length := incPartner_lt hidx_lt
      set x' := incVertex G idx'
      have hx' : x' < G.numVars := incVertex_lt hG hidx'_lt
      have hmem' : idx' ∈ incList G x' := (mem_incList_iff G x' idx').mpr ⟨hidx'_lt, rfl⟩
      set j' := (incList G x').idxOf idx'
      have hj'_lt_deg : j' < (incList G x').length := List.idxOf_lt_length_of_mem hmem'
      have hj'_lt_cs : j' < cloudSize E G x' :=
        Nat.lt_of_lt_of_le hj'_lt_deg (vertDeg_le_cloudSize E G x')
      have hstep : degRedRot E G v E.deg = (cloudOffset E G x' + j', E.deg) := by
        simp only [degRedRot, lt_irrefl, ite_false, x, j, hget, idx', x', j']
      rw [hstep]
      have hget' : (incList G x')[j']? = some idx' := by
        rw [List.getElem?_eq_getElem hj'_lt_deg, List.getElem_idxOf]
      simp only [degRedPred, findCloud_offset E G G.numVars x' j' hx' hj'_lt_cs,
        lt_irrefl, ite_false, hget', x, j, hget, idx']
      exact incPred_partner G idx a b

/-- **Dummy trivial `RegCSP` used only on malformed or empty inputs.** -/
def trivialPreCSP (E : ExpanderFamily) : RegCSP where
  numVars := 1
  deg := preDeg E
  numVars_pos := Nat.one_pos
  deg_pos := preDeg_pos E
  rot v p := (v, p)
  rot_lt _ _ hv hp := ⟨hv, hp⟩
  rot_inv _ _ _ _ := rfl
  pred _ _ _ _ := true
  pred_symm _ _ _ _ _ _ := rfl

/-- **Preprocessed regular constraint graph for a valid nonempty `RawCSP16`.** -/
def preprocessValid (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) : RegCSP where
  numVars := E.size (levelOf E (cloudOffset E G G.numVars))
  deg := preDeg E
  numVars_pos := Nat.lt_of_lt_of_le (degRedNumVars_pos (E := E) hG hm)
    (le_size_levelOf E (cloudOffset E G G.numVars))
  deg_pos := preDeg_pos E
  rot v p :=
    if p < E.deg + 1 then
      if v < cloudOffset E G G.numVars then degRedRot E G v p else (v, p)
    else if p < E.deg + 1 + E.deg then
      let r := E.rot (levelOf E (cloudOffset E G G.numVars)) v (p - (E.deg + 1))
      (r.1, E.deg + 1 + r.2)
    else if p < 3 * E.deg + 1 then
      let r := E.rot (levelOf E (cloudOffset E G G.numVars)) v (p - (E.deg + 1 + E.deg))
      (r.1, E.deg + 1 + E.deg + r.2)
    else
      (v, p)
  rot_lt v p hv hp := by
    have hn12 : cloudOffset E G G.numVars ≤ E.size (levelOf E (cloudOffset E G G.numVars)) :=
      le_size_levelOf E (cloudOffset E G G.numVars)
    have hpre : preDeg E = 2 * (3 * E.deg + 1) := rfl
    by_cases h1 : p < E.deg + 1
    · simp only [h1, ite_true]
      by_cases hv1 : v < cloudOffset E G G.numVars
      · simp only [hv1, ite_true]
        obtain ⟨ha, hb⟩ := degRedRot_lt hG p hv1
        exact ⟨Nat.lt_of_lt_of_le ha hn12, by omega⟩
      · simp only [hv1, ite_false]
        exact ⟨hv, hp⟩
    · by_cases h2 : p < E.deg + 1 + E.deg
      · simp only [h1, h2, ite_false, ite_true]
        obtain ⟨ha, hb⟩ := E.rot_lt (levelOf E (cloudOffset E G G.numVars)) v
          (p - (E.deg + 1)) hv (by omega)
        exact ⟨ha, by omega⟩
      · by_cases h3 : p < 3 * E.deg + 1
        · simp only [h1, h2, h3, ite_false, ite_true]
          obtain ⟨ha, hb⟩ := E.rot_lt (levelOf E (cloudOffset E G G.numVars)) v
            (p - (E.deg + 1 + E.deg)) hv (by omega)
          exact ⟨ha, by omega⟩
        · simp only [h1, h2, h3, ite_false]
          exact ⟨hv, hp⟩
  rot_inv v p hv _hp := by
    by_cases h1 : p < E.deg + 1
    · by_cases hv1 : v < cloudOffset E G G.numVars
      · simp only [h1, hv1, ite_true]
        obtain ⟨ha, hb⟩ := degRedRot_lt hG p hv1
        simp only [hb, ha, ite_true]
        exact degRedRot_inv hG hv1 h1
      · simp only [h1, hv1, ite_true, ite_false]
    · by_cases h2 : p < E.deg + 1 + E.deg
      · simp only [h1, h2, ite_false, ite_true]
        have hsub : p - (E.deg + 1) < E.deg := by omega
        obtain ⟨_, hb⟩ := E.rot_lt (levelOf E (cloudOffset E G G.numVars)) v
          (p - (E.deg + 1)) hv hsub
        have hc1 : ¬ E.deg + 1 + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
            (p - (E.deg + 1))).2 < E.deg + 1 := by omega
        have hc2 : E.deg + 1 + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
            (p - (E.deg + 1))).2 < E.deg + 1 + E.deg := by omega
        simp only [hc1, hc2, ite_false, ite_true, Nat.add_sub_cancel_left]
        rw [E.rot_inv (levelOf E (cloudOffset E G G.numVars)) v (p - (E.deg + 1)) hv hsub]
        exact Prod.ext rfl (by omega)
      · by_cases h3 : p < 3 * E.deg + 1
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hsub : p - (E.deg + 1 + E.deg) < E.deg := by omega
          obtain ⟨_, hb⟩ := E.rot_lt (levelOf E (cloudOffset E G G.numVars)) v
            (p - (E.deg + 1 + E.deg)) hv hsub
          have hc1 : ¬ E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
              (p - (E.deg + 1 + E.deg))).2 < E.deg + 1 := by omega
          have hc2 : ¬ E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
              (p - (E.deg + 1 + E.deg))).2 < E.deg + 1 + E.deg := by omega
          have hc3 : E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
              (p - (E.deg + 1 + E.deg))).2 < 3 * E.deg + 1 := by omega
          simp only [hc1, hc2, hc3, ite_false, ite_true, Nat.add_sub_cancel_left]
          rw [E.rot_inv (levelOf E (cloudOffset E G G.numVars)) v
            (p - (E.deg + 1 + E.deg)) hv hsub]
          exact Prod.ext rfl (by omega)
        · simp only [h1, h2, h3, ite_false]
  pred v p :=
    if p < E.deg + 1 then
      if v < cloudOffset E G G.numVars then degRedPred E G v p else fun _ _ => true
    else fun _ _ => true
  pred_symm v p a b hv _hp := by
    by_cases h1 : p < E.deg + 1
    · by_cases hv1 : v < cloudOffset E G G.numVars
      · simp only [h1, hv1, ite_true]
        obtain ⟨ha, hb⟩ := degRedRot_lt hG p hv1
        simp only [hb, ha, ite_true]
        exact degRedPred_symm hG hv1 h1 a b
      · simp only [h1, hv1, ite_true, ite_false]
    · by_cases h2 : p < E.deg + 1 + E.deg
      · simp only [h1, h2, ite_false, ite_true]
        have hc1 : ¬ E.deg + 1 + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
            (p - (E.deg + 1))).2 < E.deg + 1 := by omega
        simp only [hc1, ite_false]
      · by_cases h3 : p < 3 * E.deg + 1
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hc1 : ¬ E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) v
              (p - (E.deg + 1 + E.deg))).2 < E.deg + 1 := by omega
          simp only [hc1, ite_false]
        · simp only [h1, h2, h3, ite_false]

/-- **Computable Dinur preprocessing.** Turns any `RawCSP16` into a `(preDeg E)`-regular lazy
expander `RegCSP` by degree reduction into `E`-expander clouds, padding to a power of `E.base`,
superimposing two copies of `E.graph`, and adding half lazy self-loops. -/
def preprocess (E : ExpanderFamily) (G : RawCSP16) : RegCSP :=
  if h : G.checkWF = true ∧ 0 < G.edges.length then
    preprocessValid E G ((checkWF_eq_true_iff G).mp h.1) h.2
  else
    trivialPreCSP E

private lemma preprocess_eq_valid (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    preprocess E G = preprocessValid E G hG hm := by
  unfold preprocess
  simp [(checkWF_eq_true_iff G).mpr hG, hm]

/-- **Degree of `preprocess E G` equals `preDeg E`.** -/
theorem preprocess_deg (E : ExpanderFamily) (G : RawCSP16) :
    (preprocess E G).deg = preDeg E := by
  by_cases h : G.checkWF = true ∧ 0 < G.edges.length
  · simp [preprocess, h, preprocessValid]
  · simp [preprocess, h, trivialPreCSP]

/-- **Linear vertex bound for `preprocess E G`.** -/
theorem preprocess_numVars_le (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    (preprocess E G).numVars ≤ preVarMult E * G.edges.length := by
  rw [preprocess_eq_valid E G hG hm]
  change E.size (levelOf E (cloudOffset E G G.numVars)) ≤ 2 * E.base ^ 2 * G.edges.length
  calc E.size (levelOf E (cloudOffset E G G.numVars))
      ≤ E.base * cloudOffset E G G.numVars := size_levelOf_le E (degRedNumVars_pos hG hm)
    _ ≤ E.base * (2 * E.base * G.edges.length) := Nat.mul_le_mul_left E.base (degRedNumVars_le hG)
    _ = 2 * E.base ^ 2 * G.edges.length := by ring

/-- **Completeness of preprocessing.** If `G` is satisfiable, then `preprocess E G` has an
assignment with zero violated half-edges. -/
theorem preprocess_complete (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (hsat : G.Satisfiable) :
    ∃ σ : ℕ → Fin 16, (preprocess E G).unsatHalfEdges σ = 0 := by
  obtain ⟨σ, hσ⟩ := hsat
  have hsat_all : ∀ e ∈ G.edges, e.sat σ = true := by
    intro e he
    by_contra hne
    have hfalse : e.sat σ = false := Bool.eq_false_iff.mpr hne
    have hmem : e ∈ G.edges.filter (fun e => !e.sat σ) :=
      List.mem_filter.mpr ⟨he, by simp [hfalse]⟩
    have hpos : 0 < (G.edges.filter fun e => !e.sat σ).length := List.length_pos_of_mem hmem
    unfold RawCSP16.unsatCount at hσ
    omega
  rw [preprocess_eq_valid E G hG hm]
  refine ⟨fun v => if v < cloudOffset E G G.numVars then σ (findCloud E G v G.numVars).1 else 0, ?_⟩
  unfold RegCSP.unsatHalfEdges
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨⟨v, hv⟩, ⟨p, hp⟩⟩ _
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  simp only [preprocessValid]
  by_cases h1 : p < E.deg + 1
  · by_cases hv1 : v < cloudOffset E G G.numVars
    · simp only [h1, hv1, ite_true]
      obtain ⟨hx, hj, _⟩ := findCloud_spec E G v G.numVars hv1
      obtain ⟨hrot1, _⟩ := degRedRot_lt hG p hv1
      simp only [hrot1, ite_true]
      unfold degRedPred degRedRot
      split_ifs with hpd
      · have hdeg : 0 < vertDeg G (findCloud E G v G.numVars).1 :=
          vertDeg_pos_of_cloudSize_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
        have hcs := cloudSize_eq_of_deg_pos E G hdeg
        have hj' : (findCloud E G v G.numVars).2 <
            E.base ^ (levelOf E (vertDeg G (findCloud E G v G.numVars).1) + 1) := by
          simpa [hcs, ExpanderFamily.size] using hj
        have hr1 := (E.rot_lt _ _ _ hj' hpd).1
        have hr1' : (E.rot (levelOf E (vertDeg G (findCloud E G v G.numVars).1))
            (findCloud E G v G.numVars).2 p).1 < cloudSize E G (findCloud E G v G.numVars).1 := by
          simpa [hcs, ExpanderFamily.size] using hr1
        rw [findCloud_offset E G G.numVars _ _ hx hr1']
        simp
      · cases hget : (incList G (findCloud E G v G.numVars).1)[(findCloud E G v G.numVars).2]? with
        | none => rfl
        | some idx =>
          have hmem : idx ∈ incList G (findCloud E G v G.numVars).1 := List.mem_of_getElem? hget
          have hidx_spec := (mem_incList_iff G _ idx).mp hmem
          set idx' := incPartner idx
          have hidx'_lt : idx' < 2 * G.edges.length := incPartner_lt hidx_spec.1
          set x' := incVertex G idx'
          have hx' : x' < G.numVars := incVertex_lt hG hidx'_lt
          have hmem' : idx' ∈ incList G x' := (mem_incList_iff G x' idx').mpr ⟨hidx'_lt, rfl⟩
          have hj'_lt : (incList G x').idxOf idx' < cloudSize E G x' :=
            Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem') (vertDeg_le_cloudSize E G x')
          dsimp only
          rw [hget]
          dsimp only
          rw [findCloud_offset E G G.numVars x' _ hx' hj'_lt]
          have hdiv : idx / 2 < G.edges.length := by omega
          have he := hsat_all G.edges[idx / 2] (List.getElem_mem hdiv)
          unfold Edge16.sat at he
          unfold incPred incVertex at *
          have hdiv' : idx' / 2 = idx / 2 := incPartner_div_two idx
          rw [List.getElem?_eq_getElem hdiv]
          have hidx_v : (findCloud E G v G.numVars).1 =
              if idx % 2 = 0 then G.edges[idx / 2].u else G.edges[idx / 2].v := by
            rw [← hidx_spec.2, List.getElem?_eq_getElem hdiv]
          have hx'_v : x' = if idx' % 2 = 0 then G.edges[idx / 2].u else G.edges[idx / 2].v := by
            change (match G.edges[idx' / 2]? with
              | none => 0
              | some e => if idx' % 2 = 0 then e.u else e.v) = _
            rw [hdiv', List.getElem?_eq_getElem hdiv]
          rw [hidx_v, hx'_v]
          by_cases heven : idx % 2 = 0
          · have hodd : idx' % 2 ≠ 0 := by unfold idx' incPartner; simp [heven]; omega
            simp [heven, hodd, he]
          · have heven' : idx' % 2 = 0 := by unfold idx' incPartner; simp [heven]; omega
            simp [heven, heven', he]
    · simp only [h1, hv1, ite_true, ite_false]
  · simp only [h1, ite_false]

/-- **Soundness of preprocessing.** For any assignment `τ` to `preprocess E G`, there exists an
assignment `σ` to `G` whose violation fraction is bounded above by `unsatFrac τ / preSoundConst E`.
-/
theorem preprocess_sound (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (τ : ℕ → Fin 16) :
    ∃ σ : ℕ → Fin 16, preSoundConst E * G.unsatFracOf σ ≤ (preprocess E G).unsatFrac τ := by
  classical
  rw [preprocess_eq_valid E G hG hm]
  set R := preprocessValid E G hG hm
  set n1 := cloudOffset E G G.numVars
  set n2 := R.numVars
  have hn12 : n1 ≤ n2 := le_size_levelOf E n1
  -- For each active original vertex `x`, pick a plurality label `σ x` on cloud `x`.
  have hcloud : ∀ x : ℕ, ∃ c : Fin 16,
      ∀ hdeg : 0 < vertDeg G x,
        (3 / 10 : ℝ) * (E.deg : ℝ) *
          ((Finset.univ.filter fun j : Fin (E.size (levelOf E (vertDeg G x))) =>
            τ (cloudOffset E G x + j.val) ≠ c).card : ℝ) ≤
          ((Finset.univ.filter fun p : Fin (E.size (levelOf E (vertDeg G x))) × Fin E.deg =>
            τ (cloudOffset E G x + p.1.val) ≠
              τ (cloudOffset E G x + ((E.graph (levelOf E (vertDeg G x))).rot p).1.val)).card :
            ℝ) := by
    intro x
    by_cases hdeg : 0 < vertDeg G x
    · obtain ⟨cStar, _, hbound⟩ :=
        cloud_viol_ge E (levelOf E (vertDeg G x)) (fun j => τ (cloudOffset E G x + j.val))
      exact ⟨cStar, fun _ => hbound⟩
    · exact ⟨0, fun h => absurd h hdeg⟩
  choose σ hσ using hcloud
  refine ⟨σ, ?_⟩
  -- Minority cloud vertices under `τ` relative to `σ`.
  set minorSet : Finset (Fin n1) :=
    Finset.univ.filter fun v : Fin n1 => τ v.val ≠ σ (findCloud E G v.val G.numVars).1
  set violIntra : Finset (Fin n2 × Fin R.deg) :=
    Finset.univ.filter fun x =>
      x.1.val < n1 ∧ x.2.val < E.deg ∧
        !(R.pred x.1.val x.2.val (τ x.1.val) (τ (R.rot x.1.val x.2.val).1))
  set violCross : Finset (Fin n2 × Fin R.deg) :=
    Finset.univ.filter fun x =>
      x.1.val < n1 ∧ x.2.val = E.deg ∧
        !(R.pred x.1.val x.2.val (τ x.1.val) (τ (R.rot x.1.val x.2.val).1))
  -- Intra-cloud and cross violated half-edges are disjoint subsets of all violated half-edges.
  have hviol_split : (violIntra.card : ℝ) + (violCross.card : ℝ) ≤ (R.unsatHalfEdges τ : ℝ) := by
    have hdisj : Disjoint violIntra violCross := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [violIntra, violCross, Finset.mem_filter] at h1 h2
      omega
    have hsub : violIntra ∪ violCross ⊆
        Finset.univ.filter fun x : Fin n2 × Fin R.deg =>
          !(R.pred x.1.val x.2.val (τ x.1.val) (τ (R.rot x.1.val x.2.val).1)) := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · simp only [violIntra, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
        exact h1.2.2
      · simp only [violCross, Finset.mem_filter, Finset.mem_univ, true_and] at h2 ⊢
        exact h2.2.2
    have hnat : violIntra.card + violCross.card ≤ R.unsatHalfEdges τ := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  -- Step 1: `(3 / 10) * minorSet.card ≤ violIntra.card` via per-cloud expansion.
  have hminor_decomp : (minorSet.card : ℝ) =
      ∑ x ∈ (Finset.range G.numVars).filter (fun x => 0 < vertDeg G x),
        ((Finset.univ.filter fun j : Fin (E.size (levelOf E (vertDeg G x))) =>
          τ (cloudOffset E G x + j.val) ≠ σ x).card : ℝ) := by
    suffices hnat : minorSet.card =
        ∑ x ∈ (Finset.range G.numVars).filter (fun x => 0 < vertDeg G x),
          (Finset.univ.filter fun j : Fin (E.size (levelOf E (vertDeg G x))) =>
            τ (cloudOffset E G x + j.val) ≠ σ x).card by
      exact_mod_cast hnat
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun v : Fin n1 => (findCloud E G v.val G.numVars).1)
      (t := (Finset.range G.numVars).filter (fun x => 0 < vertDeg G x))]
    · refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      have hcs : cloudSize E G x = E.size (levelOf E (vertDeg G x)) :=
        cloudSize_eq_of_deg_pos E G hx.2
      refine Finset.card_bij
        (fun v hv => ⟨(findCloud E G v.val G.numVars).2, by
          simp only [Finset.mem_filter] at hv
          have hsp := findCloud_spec E G v.val G.numVars v.isLt
          rw [hv.2] at hsp
          simpa [hcs] using hsp.2.1⟩) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, minorSet] at hv ⊢
        have hsp := findCloud_spec E G v.val G.numVars v.isLt
        rw [hv.2] at hsp
        rw [hsp.2.2, ← hv.2]
        exact hv.1
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_filter] at hv₁ hv₂
        have hsp1 := findCloud_spec E G v₁.val G.numVars v₁.isLt
        have hsp2 := findCloud_spec E G v₂.val G.numVars v₂.isLt
        have hj : (findCloud E G v₁.val G.numVars).2 = (findCloud E G v₂.val G.numVars).2 :=
          congrArg Fin.val heq
        ext
        rw [← hsp1.2.2, ← hsp2.2.2, hv₁.2, hv₂.2, hj]
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj_cs : j.val < cloudSize E G x := by simp [hcs]
        have hv_lt : cloudOffset E G x + j.val < n1 := by
          calc cloudOffset E G x + j.val < cloudOffset E G x + cloudSize E G x :=
                Nat.add_lt_add_left hj_cs _
            _ = cloudOffset E G (x + 1) := (cloudOffset_succ E G x).symm
            _ ≤ n1 := cloudOffset_mono E G (Nat.succ_le_of_lt hx.1)
        refine ⟨⟨cloudOffset E G x + j.val, hv_lt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, minorSet,
            findCloud_offset E G G.numVars x j.val hx.1 hj_cs]
          exact ⟨hj, trivial⟩
        · ext
          simp [findCloud_offset E G G.numVars x j.val hx.1 hj_cs]
    · intro v _
      have hsp := findCloud_spec E G v.val G.numVars v.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.1,
        vertDeg_pos_of_cloudSize_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.2.1)⟩
  have hintra_decomp :
      ∑ x ∈ (Finset.range G.numVars).filter (fun x => 0 < vertDeg G x),
        ((Finset.univ.filter fun p : Fin (E.size (levelOf E (vertDeg G x))) × Fin E.deg =>
          τ (cloudOffset E G x + p.1.val) ≠
            τ (cloudOffset E G x + ((E.graph (levelOf E (vertDeg G x))).rot p).1.val)).card : ℝ) ≤
      (violIntra.card : ℝ) := by
    suffices hnat :
        ∑ x ∈ (Finset.range G.numVars).filter (fun x => 0 < vertDeg G x),
          (Finset.univ.filter fun p : Fin (E.size (levelOf E (vertDeg G x))) × Fin E.deg =>
            τ (cloudOffset E G x + p.1.val) ≠
              τ (cloudOffset E G x + ((E.graph (levelOf E (vertDeg G x))).rot p).1.val)).card ≤
        violIntra.card by
      exact_mod_cast hnat
    have hcard_eq : violIntra.card =
        ∑ x ∈ (Finset.range G.numVars).filter (fun x => 0 < vertDeg G x),
          (violIntra.filter fun vp => (findCloud E G vp.1.val G.numVars).1 = x).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun vp : Fin n2 × Fin R.deg => (findCloud E G vp.1.val G.numVars).1)]
      intro vp hvp
      have hv1 : vp.1.val < n1 := (Finset.mem_filter.mp hvp).2.1
      have hsp := findCloud_spec E G vp.1.val G.numVars hv1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsp.1,
        vertDeg_pos_of_cloudSize_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hsp.2.1)⟩
    rw [hcard_eq]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hcs : cloudSize E G x = E.size (levelOf E (vertDeg G x)) :=
      cloudSize_eq_of_deg_pos E G hx.2
    refine Finset.card_le_card_of_injOn
      (fun p => (⟨cloudOffset E G x + p.1.val, by
        have hj_cs : p.1.val < cloudSize E G x := by simp [hcs]
        have h1 : cloudOffset E G x + p.1.val < n1 := by
          calc cloudOffset E G x + p.1.val < cloudOffset E G x + cloudSize E G x :=
                Nat.add_lt_add_left hj_cs _
            _ = cloudOffset E G (x + 1) := (cloudOffset_succ E G x).symm
            _ ≤ n1 := cloudOffset_mono E G (Nat.succ_le_of_lt hx.1)
        exact Nat.lt_of_lt_of_le h1 hn12⟩,
      ⟨p.2.val, by
        change p.2.val < preDeg E
        unfold preDeg; have := p.2.isLt; omega⟩)) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hj_cs : p.1.val < cloudSize E G x := by simp [hcs]
      have hv1 : cloudOffset E G x + p.1.val < n1 := by
        calc cloudOffset E G x + p.1.val < cloudOffset E G x + cloudSize E G x :=
              Nat.add_lt_add_left hj_cs _
          _ = cloudOffset E G (x + 1) := (cloudOffset_succ E G x).symm
          _ ≤ n1 := cloudOffset_mono E G (Nat.succ_le_of_lt hx.1)
      have hfc := findCloud_offset E G G.numVars x p.1.val hx.1 hj_cs
      have hrot_eq : ((E.graph (levelOf E (vertDeg G x))).rot p).1.val =
          (E.rot (levelOf E (vertDeg G x)) p.1.val p.2.val).1 :=
        (E.graph_rot_eq (levelOf E (vertDeg G x)) p.1 p.2).1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, violIntra, hfc]
      refine ⟨⟨hv1, p.2.isLt, ?_⟩, trivial⟩
      have hp1 : p.2.val < E.deg + 1 := Nat.lt_succ_of_lt p.2.isLt
      have hv1' : cloudOffset E G x + p.1.val < cloudOffset E G G.numVars := hv1
      change !(R.pred (cloudOffset E G x + p.1.val) p.2.val (τ (cloudOffset E G x + p.1.val))
        (τ (R.rot (cloudOffset E G x + p.1.val) p.2.val).1)) = true
      simp only [R, preprocessValid, hp1, hv1', ite_true, degRedPred, degRedRot, hfc, p.2.isLt,
        Bool.not_eq_true', decide_eq_false_iff_not]
      rw [← hrot_eq]
      simp [hp]
    · intro p₁ _ p₂ _ heq
      have h1 : cloudOffset E G x + p₁.1.val = cloudOffset E G x + p₂.1.val :=
        congrArg (fun z => z.1.val) heq
      have h2 : p₁.2.val = p₂.2.val := congrArg (fun z => z.2.val) heq
      ext
      · omega
      · exact h2
  have hminor_le_intra : (3 / 10 : ℝ) * (minorSet.card : ℝ) ≤ (violIntra.card : ℝ) := by
    have hdeg_ge : (1 : ℝ) ≤ (E.deg : ℝ) := by exact_mod_cast E.deg_pos
    have hsum_le : (3 / 10 : ℝ) * (E.deg : ℝ) * (minorSet.card : ℝ) ≤ (violIntra.card : ℝ) := by
      rw [hminor_decomp, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun x hx => ?_) hintra_decomp
      exact hσ x (Finset.mem_filter.mp hx).2
    have hnn : 0 ≤ (3 / 10 : ℝ) * (minorSet.card : ℝ) := by positivity
    nlinarith
  -- Step 2: `G.unsatCount σ ≤ minorSet.card + violCross.card`.
  have hunsat_le : (G.unsatCount σ : ℝ) ≤ (minorSet.card : ℝ) + (violCross.card : ℝ) := by
    suffices hnat : G.unsatCount σ ≤ minorSet.card + violCross.card by exact_mod_cast hnat
    set badEdges : Finset (Fin G.edges.length) :=
      Finset.univ.filter fun eIdx => !(G.edges[eIdx.val]).sat σ
    have hcount_eq : G.unsatCount σ = badEdges.card := by
      unfold RawCSP16.unsatCount
      have hmap : G.edges = (List.finRange G.edges.length).map fun i => G.edges[i.val] :=
        (List.map_getElem_finRange G.edges).symm
      have hfin : (G.edges.filter fun e => !e.sat σ).length =
          ((List.finRange G.edges.length).filter fun i => !(G.edges[i.val]).sat σ).length := by
        conv_lhs => rw [hmap, List.filter_map, List.length_map]
        rfl
      rw [hfin, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext i; simp [badEdges]
    rw [hcount_eq]
    -- Map each incidence `idx < 2 * m` injectively to its port vertex in `Fin n1`.
    let portV (idx : ℕ) (hidx : idx < 2 * G.edges.length) : Fin n1 :=
      let x := incVertex G idx
      let j := (incList G x).idxOf idx
      ⟨cloudOffset E G x + j, by
        have hx : x < G.numVars := incVertex_lt hG hidx
        have hmem : idx ∈ incList G x := (mem_incList_iff G x idx).mpr ⟨hidx, rfl⟩
        have hj : j < cloudSize E G x :=
          Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) (vertDeg_le_cloudSize E G x)
        calc cloudOffset E G x + j < cloudOffset E G x + cloudSize E G x :=
              Nat.add_lt_add_left hj _
          _ = cloudOffset E G (x + 1) := (cloudOffset_succ E G x).symm
          _ ≤ n1 := cloudOffset_mono E G (Nat.succ_le_of_lt hx)⟩
    have hportV_fc : ∀ idx (hidx : idx < 2 * G.edges.length),
        findCloud E G (portV idx hidx).val G.numVars =
          (incVertex G idx, (incList G (incVertex G idx)).idxOf idx) := by
      intro idx hidx
      have hx : incVertex G idx < G.numVars := incVertex_lt hG hidx
      have hmem : idx ∈ incList G (incVertex G idx) :=
        (mem_incList_iff G _ idx).mpr ⟨hidx, rfl⟩
      have hj : (incList G (incVertex G idx)).idxOf idx < cloudSize E G (incVertex G idx) :=
        Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hmem) (vertDeg_le_cloudSize E G _)
      exact findCloud_offset E G G.numVars _ _ hx hj
    have hportV_inj : ∀ i₁ (hi₁ : i₁ < 2 * G.edges.length) i₂ (hi₂ : i₂ < 2 * G.edges.length),
        portV i₁ hi₁ = portV i₂ hi₂ → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hfc1 := hportV_fc i₁ hi₁
      have hfc2 := hportV_fc i₂ hi₂
      rw [heq] at hfc1
      have hpair : (incVertex G i₁, (incList G (incVertex G i₁)).idxOf i₁) =
          (incVertex G i₂, (incList G (incVertex G i₂)).idxOf i₂) := hfc1.symm.trans hfc2
      have hx : incVertex G i₁ = incVertex G i₂ := congrArg Prod.fst hpair
      have hj : (incList G (incVertex G i₁)).idxOf i₁ =
          (incList G (incVertex G i₂)).idxOf i₂ := congrArg Prod.snd hpair
      have hmem1 : i₁ ∈ incList G (incVertex G i₁) := (mem_incList_iff G _ i₁).mpr ⟨hi₁, rfl⟩
      have hmem2 : i₂ ∈ incList G (incVertex G i₂) := (mem_incList_iff G _ i₂).mpr ⟨hi₂, rfl⟩
      have hopt : (incList G (incVertex G i₁))[(incList G (incVertex G i₁)).idxOf i₁]? =
          (incList G (incVertex G i₂))[(incList G (incVertex G i₂)).idxOf i₂]? := by
        rw [hj, hx]
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem1),
        List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem2),
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem1),
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem2)] at hopt
      exact Option.some.inj hopt
    -- Split `badEdges` into `badU`, `badV` (disagree with `σ`) and `badC` (both agree).
    set badU := badEdges.filter fun eIdx =>
      τ (portV (2 * eIdx.val) (by omega)).val ≠ σ (G.edges[eIdx.val]).u
    set badV := (badEdges \ badU).filter fun eIdx =>
      τ (portV (2 * eIdx.val + 1) (by omega)).val ≠ σ (G.edges[eIdx.val]).v
    set badC := (badEdges \ badU) \ badV
    have hbad_split : badEdges.card = (badU.card + badV.card) + badC.card := by
      have hsub1 : badU ⊆ badEdges := Finset.filter_subset _ _
      have hsub2 : badV ⊆ badEdges \ badU := Finset.filter_subset _ _
      have h1 : badEdges.card = badU.card + (badEdges \ badU).card :=
        (Finset.card_sdiff_add_card_eq_card hsub1).symm.trans (add_comm _ _)
      have h2 : (badEdges \ badU).card = badV.card + badC.card :=
        (Finset.card_sdiff_add_card_eq_card hsub2).symm.trans (add_comm _ _)
      omega
    have hUV_le : badU.card + badV.card ≤ minorSet.card := by
      set imgU : Finset (Fin n1) := badU.image fun eIdx => portV (2 * eIdx.val) (by omega)
      set imgV : Finset (Fin n1) := badV.image fun eIdx => portV (2 * eIdx.val + 1) (by omega)
      have hcardU : imgU.card = badU.card :=
        Finset.card_image_of_injective _ fun a b hab =>
          Fin.ext (by have := hportV_inj (2 * a.val) (by omega) (2 * b.val) (by omega) hab; omega)
      have hcardV : imgV.card = badV.card :=
        Finset.card_image_of_injective _ fun a b hab =>
          Fin.ext (by
            have := hportV_inj (2 * a.val + 1) (by omega) (2 * b.val + 1) (by omega) hab
            omega)
      have hdisjUV : Disjoint imgU imgV := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨b, _, hb⟩
        have := hportV_inj (2 * a.val) (by omega) (2 * b.val + 1) (by omega) hb.symm
        omega
      have hsubUV : imgU ∪ imgV ⊆ minorSet := by
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨eIdx, he, rfl⟩
          simp only [badU, Finset.mem_filter] at he
          simp only [minorSet, Finset.mem_filter, Finset.mem_univ, true_and, hportV_fc]
          have hinc : incVertex G (2 * eIdx.val) = G.edges[eIdx.val].u := by
            simp [incVertex]
          rw [hinc]
          exact he.2
        · rcases Finset.mem_image.mp h2 with ⟨eIdx, he, rfl⟩
          simp only [badV, Finset.mem_filter] at he
          simp only [minorSet, Finset.mem_filter, Finset.mem_univ, true_and, hportV_fc]
          have hinc : incVertex G (2 * eIdx.val + 1) = G.edges[eIdx.val].v := by
            have hdiv : (2 * eIdx.val + 1) / 2 = eIdx.val := by omega
            simp [incVertex, hdiv]
          rw [hinc]
          exact he.2
      rw [← hcardU, ← hcardV, ← Finset.card_union_of_disjoint hdisjUV]
      exact Finset.card_le_card hsubUV
    have hC_le : badC.card ≤ violCross.card := by
      refine Finset.card_le_card_of_injOn
        (fun eIdx => (⟨(portV (2 * eIdx.val) (by omega)).val,
          Nat.lt_of_lt_of_le (portV (2 * eIdx.val) (by omega)).isLt hn12⟩,
        ⟨E.deg, by change E.deg < preDeg E; unfold preDeg; omega⟩)) ?_ ?_
      · intro eIdx he
        simp only [Finset.mem_coe, badC, badV, badU, Finset.mem_sdiff, Finset.mem_filter,
          not_and, not_not] at he
        have he_bad : !(G.edges[eIdx.val]).sat σ = true := (Finset.mem_filter.mp he.1.1).2
        have hτu : τ (portV (2 * eIdx.val) (by omega)).val = σ (G.edges[eIdx.val]).u :=
          he.1.2 he.1.1
        have hτv : τ (portV (2 * eIdx.val + 1) (by omega)).val = σ (G.edges[eIdx.val]).v :=
          he.2 he.1
        set idxU := 2 * eIdx.val
        have hidxU : idxU < 2 * G.edges.length := by omega
        set idxV := 2 * eIdx.val + 1
        have hidxV : idxV < 2 * G.edges.length := by omega
        have hfcU := hportV_fc idxU hidxU
        have hincU : incVertex G idxU = G.edges[eIdx.val].u := by
          simp [incVertex, idxU]
        have hmemU : idxU ∈ incList G (incVertex G idxU) :=
          (mem_incList_iff G _ idxU).mpr ⟨hidxU, rfl⟩
        have hgetU : (incList G (incVertex G idxU))[(incList G (incVertex G idxU)).idxOf idxU]? =
            some idxU := by
          rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmemU), List.getElem_idxOf]
        have hpartU : incPartner idxU = idxV := by unfold incPartner idxU idxV; simp
        have hpredU : incPred G idxU = (G.edges[eIdx.val]).pred := by
          simp [incPred, idxU]
        simp only [Finset.mem_coe, violCross, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(portV idxU hidxU).isLt, ?_⟩
        change !(R.pred (portV idxU hidxU).val E.deg (τ (portV idxU hidxU).val)
          (τ (R.rot (portV idxU hidxU).val E.deg).1)) = true
        have hEd : E.deg < E.deg + 1 := Nat.lt_succ_self E.deg
        have hport_lt : (portV idxU hidxU).val < cloudOffset E G G.numVars :=
          (portV idxU hidxU).isLt
        simp only [R, preprocessValid, hEd, hport_lt, ite_true, degRedPred,
          degRedRot, hfcU, lt_irrefl, ite_false, hgetU, hpartU, hpredU]
        change !((G.edges[eIdx.val]).pred (τ (portV idxU hidxU).val)
          (τ (portV idxV hidxV).val)) = true
        rw [hτu, hτv]
        exact he_bad
      · intro a _ b _ heq
        have hv : portV (2 * a.val) (by omega) = portV (2 * b.val) (by omega) := by
          ext; exact congrArg (fun z => z.1.val) heq
        have := hportV_inj (2 * a.val) (by omega) (2 * b.val) (by omega) hv
        exact Fin.ext (by omega)
    omega
  -- Combine Steps 1 & 2 and divide by `R.numVars * preDeg E`.
  have hreal_bound : (3 / 10 : ℝ) * (G.unsatCount σ : ℝ) ≤ (R.unsatHalfEdges τ : ℝ) := by
    nlinarith
  have hq_bound : (3 / 10 : ℚ) * (G.unsatCount σ : ℚ) ≤ (R.unsatHalfEdges τ : ℚ) := by
    have hcast : (((3 / 10 : ℚ) * (G.unsatCount σ : ℚ) : ℚ) : ℝ) ≤
        ((R.unsatHalfEdges τ : ℚ) : ℝ) := by
      push_cast
      exact hreal_bound
    exact_mod_cast hcast
  have hn2_le : (n2 : ℚ) ≤ (2 * (E.base : ℚ) ^ 2) * (G.edges.length : ℚ) := by
    have hnat : n2 ≤ preVarMult E * G.edges.length := by
      have := preprocess_numVars_le E G hG hm
      rwa [preprocess_eq_valid E G hG hm] at this
    exact_mod_cast hnat
  have hm_pos : (0 : ℚ) < (G.edges.length : ℚ) := by exact_mod_cast hm
  have hdeg_pos : (0 : ℚ) < (preDeg E : ℚ) := by exact_mod_cast preDeg_pos E
  have hn2_pos : (0 : ℚ) < (n2 : ℚ) := by exact_mod_cast R.numVars_pos
  have hne_empty : G.edges.isEmpty = false := by
    cases h : G.edges with
    | nil => simp [h] at hm
    | cons _ _ => rfl
  unfold RawCSP16.unsatFracOf RegCSP.unsatFrac preSoundConst
  simp only [hne_empty, Bool.false_eq_true, ite_false]
  have hRdeg : (R.deg : ℚ) = (preDeg E : ℚ) := rfl
  have hpre_eq : (preDeg E : ℚ) = 2 * (3 * (E.deg : ℚ) + 1) := by
    unfold preDeg; push_cast; ring
  have hb_pos : (0 : ℚ) < (E.base : ℚ) := by
    exact_mod_cast (by have := E.base_ge_two; omega : 0 < E.base)
  have hd_pos : (0 : ℚ) < 3 * (E.deg : ℚ) + 1 := by
    have : (0 : ℚ) < (E.deg : ℚ) := by exact_mod_cast E.deg_pos
    linarith
  have hdenom_pos : (0 : ℚ) < ((n2 * R.deg : ℕ) : ℚ) := by
    push_cast; rw [hRdeg]; positivity
  rw [le_div_iff₀ hdenom_pos]
  have hdenom_le : ((n2 * R.deg : ℕ) : ℚ) ≤
      (4 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1)) * (G.edges.length : ℚ) := by
    push_cast
    rw [hRdeg, hpre_eq]
    nlinarith
  have hmul_le :
      3 / (40 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1)) *
        ((G.unsatCount σ : ℚ) / (G.edges.length : ℚ)) * ((n2 * R.deg : ℕ) : ℚ) ≤
      (3 / 10 : ℚ) * (G.unsatCount σ : ℚ) := by
    have hcoeff_nn : 0 ≤ 3 / (40 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1)) *
        ((G.unsatCount σ : ℚ) / (G.edges.length : ℚ)) := by positivity
    calc 3 / (40 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1)) *
          ((G.unsatCount σ : ℚ) / (G.edges.length : ℚ)) * ((n2 * R.deg : ℕ) : ℚ)
        ≤ 3 / (40 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1)) *
          ((G.unsatCount σ : ℚ) / (G.edges.length : ℚ)) *
          ((4 * (E.base : ℚ) ^ 2 * (3 * (E.deg : ℚ) + 1)) * (G.edges.length : ℚ)) :=
          mul_le_mul_of_nonneg_left hdenom_le hcoeff_nn
      _ = (3 / 10 : ℚ) * (G.unsatCount σ : ℚ) := by field_simp; ring
  exact le_trans hmul_le hq_bound

/-- **Padded degree-reduced rotation map on `Fin n2` of degree `E.deg + 1`.** -/
private def padDegRedRotMap (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    RotationMap (Fin (preprocessValid E G hG hm).numVars) (Fin (E.deg + 1)) where
  rot x :=
    if hv : x.1.val < cloudOffset E G G.numVars then
      let r := degRedRot E G x.1.val x.2.val
      ⟨⟨r.1, Nat.lt_of_lt_of_le (degRedRot_lt hG x.2.val hv).1
          (le_size_levelOf E (cloudOffset E G G.numVars))⟩,
        ⟨r.2, (degRedRot_lt hG x.2.val hv).2⟩⟩
    else x
  rot_rot x := by
    obtain ⟨v, p⟩ := x
    by_cases hv : v.val < cloudOffset E G G.numVars
    · simp only [hv, dite_true]
      have hr := degRedRot_lt hG p.val hv
      simp only [hr.1, dite_true]
      have hinv := degRedRot_inv hG hv p.isLt
      ext <;> simp [hinv]
    · simp [hv]

/-- **Non-lazy base rotation map on `Fin n2` of degree `3 * E.deg + 1`.** -/
private def basePreRotMap (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    RotationMap (Fin (preprocessValid E G hG hm).numVars) (Fin (3 * E.deg + 1)) where
  rot x :=
    if h1 : x.2.val < E.deg + 1 then
      if hv : x.1.val < cloudOffset E G G.numVars then
        ⟨⟨(degRedRot E G x.1.val x.2.val).1,
            Nat.lt_of_lt_of_le (degRedRot_lt hG x.2.val hv).1
              (le_size_levelOf E (cloudOffset E G G.numVars))⟩,
          ⟨(degRedRot E G x.1.val x.2.val).2,
            Nat.lt_of_lt_of_le (degRedRot_lt hG x.2.val hv).2 (by omega)⟩⟩
      else x
    else if h2 : x.2.val < E.deg + 1 + E.deg then
      ⟨⟨(E.rot (levelOf E (cloudOffset E G G.numVars)) x.1.val (x.2.val - (E.deg + 1))).1,
          (E.rot_lt _ x.1.val (x.2.val - (E.deg + 1)) x.1.isLt (by omega)).1⟩,
        ⟨E.deg + 1 +
            (E.rot (levelOf E (cloudOffset E G G.numVars)) x.1.val (x.2.val - (E.deg + 1))).2,
          by
            have := (E.rot_lt (levelOf E (cloudOffset E G G.numVars)) x.1.val
              (x.2.val - (E.deg + 1)) x.1.isLt (by omega)).2
            omega⟩⟩
    else
      ⟨⟨(E.rot (levelOf E (cloudOffset E G G.numVars)) x.1.val
            (x.2.val - (E.deg + 1 + E.deg))).1,
          (E.rot_lt _ x.1.val (x.2.val - (E.deg + 1 + E.deg)) x.1.isLt
            (by have := x.2.isLt; omega)).1⟩,
        ⟨E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) x.1.val
            (x.2.val - (E.deg + 1 + E.deg))).2,
          by
            have := (E.rot_lt (levelOf E (cloudOffset E G G.numVars)) x.1.val
              (x.2.val - (E.deg + 1 + E.deg)) x.1.isLt (by have := x.2.isLt; omega)).2
            omega⟩⟩
  rot_rot x := by
    obtain ⟨v, p⟩ := x
    by_cases h1 : p.val < E.deg + 1
    · by_cases hv : v.val < cloudOffset E G G.numVars
      · simp only [h1, hv, dite_true]
        have hr := degRedRot_lt hG p.val hv
        simp only [hr.1, hr.2, dite_true]
        have hinv := degRedRot_inv hG hv h1
        ext <;> simp [hinv]
      · simp [h1, hv]
    · by_cases h2 : p.val < E.deg + 1 + E.deg
      · simp only [h1, h2, dite_false, dite_true]
        have hr := E.rot_lt (levelOf E (cloudOffset E G G.numVars)) v.val
          (p.val - (E.deg + 1)) v.isLt (by omega)
        have hc1 : ¬ E.deg + 1 + (E.rot (levelOf E (cloudOffset E G G.numVars)) v.val
            (p.val - (E.deg + 1))).2 < E.deg + 1 := by omega
        have hc2 : E.deg + 1 + (E.rot (levelOf E (cloudOffset E G G.numVars)) v.val
            (p.val - (E.deg + 1))).2 < E.deg + 1 + E.deg := by omega
        simp only [hc1, hc2, dite_false, dite_true, Nat.add_sub_cancel_left]
        have hinv := E.rot_inv (levelOf E (cloudOffset E G G.numVars)) v.val
          (p.val - (E.deg + 1)) v.isLt (by omega)
        ext
        · simp [hinv]
        · simp [hinv]; omega
      · simp only [h1, h2, dite_false]
        have hp_sub : p.val - (E.deg + 1 + E.deg) < E.deg := by have := p.isLt; omega
        have hr := E.rot_lt (levelOf E (cloudOffset E G G.numVars)) v.val
          (p.val - (E.deg + 1 + E.deg)) v.isLt hp_sub
        have hc1 : ¬ E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) v.val
            (p.val - (E.deg + 1 + E.deg))).2 < E.deg + 1 := by omega
        have hc2 : ¬ E.deg + 1 + E.deg + (E.rot (levelOf E (cloudOffset E G G.numVars)) v.val
            (p.val - (E.deg + 1 + E.deg))).2 < E.deg + 1 + E.deg := by omega
        simp only [hc1, hc2, dite_false, Nat.add_sub_cancel_left]
        have hinv := E.rot_inv (levelOf E (cloudOffset E G G.numVars)) v.val
          (p.val - (E.deg + 1 + E.deg)) v.isLt hp_sub
        ext
        · simp [hinv]
        · simp [hinv]; omega

private noncomputable def expAdjAtPre (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    Matrix (Fin (preprocessValid E G hG hm).numVars)
      (Fin (preprocessValid E G hG hm).numVars) ℝ :=
  (E.graph (levelOf E (cloudOffset E G G.numVars))).adjMatrix

private lemma basePreRotMap_adjMatrix (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    (basePreRotMap E G hG hm).adjMatrix =
      (padDegRedRotMap E G hG hm).adjMatrix +
        (2 : ℝ) • expAdjAtPre E G hG hm := by
  classical
  set n1 := cloudOffset E G G.numVars
  set lvl := levelOf E n1
  set d1 := E.deg + 1
  set d2 := 3 * E.deg + 1
  funext v w
  let v' : Fin (E.size lvl) := v
  let w' : Fin (E.size lvl) := w
  have hrhs : ((padDegRedRotMap E G hG hm).adjMatrix + (2 : ℝ) • expAdjAtPre E G hG hm) v w =
      (padDegRedRotMap E G hG hm).adjMatrix v w + 2 * (E.graph lvl).adjMatrix v' w' := rfl
  rw [hrhs]
  simp only [RotationMap.adjMatrix]
  have hsplit : (Finset.univ.filter fun i : Fin d2 =>
        ((basePreRotMap E G hG hm).rot (v, i)).1 = w).card =
      (Finset.univ.filter fun i : Fin d1 => ((padDegRedRotMap E G hG hm).rot (v, i)).1 = w).card +
      (Finset.univ.filter fun i : Fin E.deg => ((E.graph lvl).rot (v', i)).1 = w').card +
      (Finset.univ.filter fun i : Fin E.deg => ((E.graph lvl).rot (v', i)).1 = w').card := by
    set S := Finset.univ.filter fun i : Fin d2 => ((basePreRotMap E G hG hm).rot (v, i)).1 = w
    set S0 := S.filter fun i => i.val < d1
    set S1 := S.filter fun i => d1 ≤ i.val ∧ i.val < d1 + E.deg
    set S2 := S.filter fun i => d1 + E.deg ≤ i.val
    have hU : S = S0 ∪ S1 ∪ S2 := by
      ext i
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases h1 : i.val < d1
        · exact Or.inl (Or.inl ⟨hi, h1⟩)
        · by_cases h2 : i.val < d1 + E.deg
          · exact Or.inl (Or.inr ⟨hi, by omega, h2⟩)
          · exact Or.inr ⟨hi, by omega⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have hd01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S0, S1, Finset.mem_filter] at h1 h2; omega
    have hd012 : Disjoint (S0 ∪ S1) S2 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hU, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01]
    have hc0 : S0.card = (Finset.univ.filter fun i : Fin d1 =>
        ((padDegRedRotMap E G hG hm).rot (v, i)).1 = w).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have h1 : i.val < E.deg + 1 := hi.2
        have hval := congrArg Fin.val hi.1
        apply Fin.ext
        by_cases hv : v.val < cloudOffset E G G.numVars
        · simp only [basePreRotMap, h1, hv, dite_true] at hval
          simp only [padDegRedRotMap, hv, dite_true]
          exact hval
        · simp only [basePreRotMap, h1, hv, dite_true, dite_false] at hval
          simp only [padDegRedRotMap, hv, dite_false]
          exact hval
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val, by omega⟩, ?_, by ext; rfl⟩
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, i.isLt⟩
        have hval := congrArg Fin.val hi
        have h1 : i.val < E.deg + 1 := i.isLt
        apply Fin.ext
        by_cases hv : v.val < cloudOffset E G G.numVars
        · simp only [padDegRedRotMap, hv, dite_true] at hval
          simp only [basePreRotMap, h1, hv, dite_true]
          exact hval
        · simp only [padDegRedRotMap, hv, dite_false] at hval
          simp only [basePreRotMap, h1, hv, dite_true, dite_false]
          exact hval
    have hc1 : S1.card = (Finset.univ.filter fun i : Fin E.deg =>
        ((E.graph lvl).rot (v', i)).1 = w').card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - d1, by
        have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have h1 : ¬ i.val < E.deg + 1 := by omega
        have h2 : i.val < E.deg + 1 + E.deg := hi.2.2
        have hval := congrArg Fin.val hi.1
        simp only [basePreRotMap, h1, h2, dite_false, dite_true] at hval
        apply Fin.ext
        rw [(E.graph_rot_eq lvl v' ⟨i.val - d1, by omega⟩).1]
        exact hval
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - d1 = b.val - d1 := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨d1 + i.val, by omega⟩, ?_, by ext; simp⟩
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ¬ d1 + i.val < E.deg + 1 := by omega
        have h2 : d1 + i.val < E.deg + 1 + E.deg := by omega
        refine ⟨?_, by omega, h2⟩
        have hval := congrArg Fin.val hi
        rw [(E.graph_rot_eq lvl v' i).1] at hval
        apply Fin.ext
        simp only [basePreRotMap, h1, h2, dite_false, dite_true, d1, Nat.add_sub_cancel_left]
        exact hval
    have hc2 : S2.card = (Finset.univ.filter fun i : Fin E.deg =>
        ((E.graph lvl).rot (v', i)).1 = w').card := by
      refine Finset.card_bij (fun i hi => ⟨i.val - (d1 + E.deg), by
        have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩) ?_ ?_ ?_
      · intro i hi
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have h1 : ¬ i.val < E.deg + 1 := by omega
        have h2 : ¬ i.val < E.deg + 1 + E.deg := by omega
        have hval := congrArg Fin.val hi.1
        simp only [basePreRotMap, h1, h2, dite_false] at hval
        apply Fin.ext
        rw [(E.graph_rot_eq lvl v' ⟨i.val - (d1 + E.deg), by have := i.isLt; omega⟩).1]
        exact hval
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - (d1 + E.deg) = b.val - (d1 + E.deg) := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨d1 + E.deg + i.val, by omega⟩, ?_, by ext; simp⟩
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ¬ d1 + E.deg + i.val < E.deg + 1 := by omega
        have h2 : ¬ d1 + E.deg + i.val < E.deg + 1 + E.deg := by omega
        refine ⟨?_, by omega⟩
        have hval := congrArg Fin.val hi
        rw [(E.graph_rot_eq lvl v' i).1] at hval
        apply Fin.ext
        simp only [basePreRotMap, h1, h2, dite_false, d1, Nat.add_sub_cancel_left]
        exact hval
    rw [hc0, hc1, hc2]
  rw [hsplit]
  push_cast
  ring

private lemma preprocessValid_adjMatrix (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    (preprocessValid E G hG hm).toRotMap.adjMatrix =
      (basePreRotMap E G hG hm).adjMatrix +
        ((3 * E.deg + 1 : ℕ) : ℝ) •
          (1 : Matrix (Fin (preprocessValid E G hG hm).numVars)
            (Fin (preprocessValid E G hG hm).numVars) ℝ) := by
  set n1 := cloudOffset E G G.numVars
  set lvl := levelOf E n1
  set d1 := E.deg + 1
  set d2 := 3 * E.deg + 1
  funext v w
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RotationMap.adjMatrix,
    Matrix.one_apply]
  have hsplit : (Finset.univ.filter fun i : Fin (preprocessValid E G hG hm).deg =>
        ((preprocessValid E G hG hm).toRotMap.rot (v, i)).1 = w).card =
      (Finset.univ.filter fun i : Fin d2 => ((basePreRotMap E G hG hm).rot (v, i)).1 = w).card +
      (if v = w then d2 else 0) := by
    set S := Finset.univ.filter fun i : Fin (preprocessValid E G hG hm).deg =>
      ((preprocessValid E G hG hm).toRotMap.rot (v, i)).1 = w
    set S0 := S.filter fun i => i.val < d2
    set S1 := S.filter fun i => d2 ≤ i.val
    have hU : S = S0 ∪ S1 := by
      ext i
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        by_cases h : i.val < d2
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S0, S1, Finset.mem_filter] at h1 h2; omega
    rw [hU, Finset.card_union_of_disjoint hdisj]
    have hc0 : S0.card = (Finset.univ.filter fun i : Fin d2 =>
        ((basePreRotMap E G hG hm).rot (v, i)).1 = w).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hlt : i.val < 3 * E.deg + 1 := hi.2
        have hval := congrArg Fin.val hi.1
        apply Fin.ext
        by_cases h1 : i.val < E.deg + 1
        · by_cases hv : v.val < cloudOffset E G G.numVars
          · simp only [preprocessValid, RegCSP.toRotMap, h1, hv, ite_true] at hval
            simp only [basePreRotMap, h1, hv, dite_true]
            exact hval
          · simp only [preprocessValid, RegCSP.toRotMap, h1, hv, ite_true, ite_false] at hval
            simp only [basePreRotMap, h1, hv, dite_true, dite_false]
            exact hval
        · by_cases h2 : i.val < E.deg + 1 + E.deg
          · simp only [preprocessValid, RegCSP.toRotMap, h1, h2, ite_false, ite_true] at hval
            simp only [basePreRotMap, h1, h2, dite_false, dite_true]
            exact hval
          · simp only [preprocessValid, RegCSP.toRotMap, h1, h2, hlt, ite_false, ite_true] at hval
            simp only [basePreRotMap, h1, h2, dite_false]
            exact hval
      · intro a _ b _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val, by change i.val < preDeg E; unfold preDeg; have := i.isLt; omega⟩, ?_,
          by ext; rfl⟩
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, i.isLt⟩
        have hval := congrArg Fin.val hi
        have hlt : i.val < 3 * E.deg + 1 := i.isLt
        apply Fin.ext
        by_cases h1 : i.val < E.deg + 1
        · by_cases hv : v.val < cloudOffset E G G.numVars
          · simp only [basePreRotMap, h1, hv, dite_true] at hval
            simp only [preprocessValid, RegCSP.toRotMap, h1, hv, ite_true]
            exact hval
          · simp only [basePreRotMap, h1, hv, dite_true, dite_false] at hval
            simp only [preprocessValid, RegCSP.toRotMap, h1, hv, ite_true, ite_false]
            exact hval
        · by_cases h2 : i.val < E.deg + 1 + E.deg
          · simp only [basePreRotMap, h1, h2, dite_false, dite_true] at hval
            simp only [preprocessValid, RegCSP.toRotMap, h1, h2, ite_false, ite_true]
            exact hval
          · simp only [basePreRotMap, h1, h2, dite_false] at hval
            simp only [preprocessValid, RegCSP.toRotMap, h1, h2, hlt, ite_false, ite_true]
            exact hval
    have hc1 : S1.card = if v = w then d2 else 0 := by
      by_cases hvw : v = w
      · subst hvw
        simp only [ite_true]
        rw [show d2 = (Finset.univ : Finset (Fin d2)).card by simp]
        refine Finset.card_bij (fun i hi => ⟨i.val - d2, by
          have hlo := (Finset.mem_filter.mp hi).2
          have hhi : i.val < preDeg E := i.isLt
          unfold preDeg at hhi
          omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv : a.val - d2 = b.val - d2 := Fin.mk.inj h
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨d2 + i.val, by
            change d2 + i.val < preDeg E; unfold preDeg; have := i.isLt; omega⟩, ?_, by ext; simp⟩
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : ¬ d2 + i.val < E.deg + 1 := by omega
          have h2 : ¬ d2 + i.val < E.deg + 1 + E.deg := by omega
          have h3 : ¬ d2 + i.val < 3 * E.deg + 1 := by omega
          refine ⟨?_, by omega⟩
          apply Fin.ext
          simp only [preprocessValid, RegCSP.toRotMap, h1, h2, h3, ite_false]
      · simp only [hvw, ite_false]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have h1 : ¬ i.val < E.deg + 1 := by omega
        have h2 : ¬ i.val < E.deg + 1 + E.deg := by omega
        have h3 : ¬ i.val < 3 * E.deg + 1 := by omega
        have hval := congrArg Fin.val hi.1
        simp only [preprocessValid, RegCSP.toRotMap, h1, h2, h3, ite_false] at hval
        exact hvw (Fin.ext hval)
    rw [hc0, hc1]
  rw [hsplit]
  unfold d2
  split_ifs <;> push_cast <;> ring

/-- **Normalised random-walk matrix `A / d` of a `RegCSP`.** -/
private noncomputable def walkMatrix (R : RegCSP) : Matrix (Fin R.numVars) (Fin R.numVars) ℝ :=
  (1 / (R.deg : ℝ)) • R.toRotMap.adjMatrix

private lemma preprocessValid_walkMatrix_decomp (E : ExpanderFamily) (G : RawCSP16)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    ∃ Mbase : Matrix (Fin (preprocessValid E G hG hm).numVars)
      (Fin (preprocessValid E G hG hm).numVars) ℝ,
      walkMatrix (preprocessValid E G hG hm) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin (preprocessValid E G hG hm).numVars)
          (Fin (preprocessValid E G hG hm).numVars) ℝ) + (1 / 2 : ℝ) • Mbase ∧
      (walkMatrix (preprocessValid E G hG hm))ᵀ = walkMatrix (preprocessValid E G hG hm) ∧
      walkMatrix (preprocessValid E G hG hm) *ᵥ (1 : Fin (preprocessValid E G hG hm).numVars → ℝ) =
        (1 : Fin (preprocessValid E G hG hm).numVars → ℝ) ∧
      (∀ u v, 0 ≤ Mbase u v) ∧
      Mbase *ᵥ (1 : Fin (preprocessValid E G hG hm).numVars → ℝ) =
        (1 : Fin (preprocessValid E G hG hm).numVars → ℝ) ∧
      IsSpectralBound (walkMatrix (preprocessValid E G hG hm)) (17 / 20) := by
  classical
  set d2 : ℕ := 3 * E.deg + 1
  let Mbase : Matrix (Fin (preprocessValid E G hG hm).numVars)
      (Fin (preprocessValid E G hG hm).numVars) ℝ :=
    (1 / (d2 : ℝ)) • (basePreRotMap E G hG hm).adjMatrix
  have hd2_pos : (0 : ℝ) < (d2 : ℝ) := by positivity
  have hRdeg : ((preprocessValid E G hG hm).deg : ℝ) = 2 * (d2 : ℝ) := by
    change (preDeg E : ℝ) = 2 * (d2 : ℝ)
    unfold preDeg d2; push_cast; ring
  refine ⟨Mbase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v w
    have hadj := congrFun (congrFun (preprocessValid_adjMatrix E G hG hm) v) w
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hadj
    change (1 / ((preprocessValid E G hG hm).deg : ℝ)) *
        (preprocessValid E G hG hm).toRotMap.adjMatrix v w =
      (1 / 2 : ℝ) * (1 : Matrix (Fin (preprocessValid E G hG hm).numVars)
        (Fin (preprocessValid E G hG hm).numVars) ℝ) v w +
      (1 / 2 : ℝ) * ((1 / (d2 : ℝ)) * (basePreRotMap E G hG hm).adjMatrix v w)
    rw [hadj, hRdeg]
    field_simp
    ring
  · unfold walkMatrix
    rw [Matrix.transpose_smul, RotationMap.adjMatrix_transpose]
  · unfold walkMatrix
    rw [Matrix.smul_mulVec, RotationMap.adjMatrix_mulVec_one, Fintype.card_fin]
    ext v
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, hRdeg]
    field_simp
  · intro u v
    dsimp only [Mbase]
    simp only [Matrix.smul_apply, smul_eq_mul, RotationMap.adjMatrix]
    positivity
  · have hrow := (basePreRotMap E G hG hm).adjMatrix_mulVec_one
    dsimp only [Mbase]
    rw [Matrix.smul_mulVec, hrow, Fintype.card_fin]
    ext v
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, d2]
    field_simp
  · have hsp_pad : IsSpectralBound (padDegRedRotMap E G hG hm).adjMatrix (E.deg + 1 : ℝ) := by
      have h := (RotationMap.isNDLambdaGraph_one (padDegRedRotMap E G hG hm)).2
      simpa [Fintype.card_fin] using h
    have hsp_exp : IsSpectralBound (expAdjAtPre E G hG hm) ((E.deg : ℝ) * (2 / 5)) := by
      have h := (E.isExpander (levelOf E (cloudOffset E G G.numVars))).2
      rw [Fintype.card_fin] at h
      exact h
    have hsp_2exp := isSpectralBound_smul (by norm_num : (0 : ℝ) ≤ 2) hsp_exp
    have hsp_base1 := isSpectralBound_add (by positivity) (by positivity) hsp_pad hsp_2exp
    rw [← basePreRotMap_adjMatrix E G hG hm] at hsp_base1
    have hdeg_ge : (1 : ℝ) ≤ (E.deg : ℝ) := by exact_mod_cast E.deg_pos
    have hbase_le : (E.deg : ℝ) + 1 + 2 * ((E.deg : ℝ) * (2 / 5)) ≤ (7 / 10 : ℝ) * (d2 : ℝ) := by
      have hd2_cast : (d2 : ℝ) = 3 * (E.deg : ℝ) + 1 := by unfold d2; push_cast; ring
      rw [hd2_cast]; linarith
    have hsp_base := isSpectralBound_mono (by positivity) hbase_le hsp_base1
    have hsp_id := isSpectralBound_smul (by positivity : (0 : ℝ) ≤ (d2 : ℝ))
      (isSpectralBound_one (V := Fin (preprocessValid E G hG hm).numVars))
    have hsp_adj := isSpectralBound_add (by positivity) (by positivity) hsp_base hsp_id
    rw [← preprocessValid_adjMatrix E G hG hm] at hsp_adj
    have hsp_M := isSpectralBound_smul
      (by positivity : (0 : ℝ) ≤ 1 / ((preprocessValid E G hG hm).deg : ℝ)) hsp_adj
    have hconst : (1 / ((preprocessValid E G hG hm).deg : ℝ)) *
        ((7 / 10 : ℝ) * (d2 : ℝ) + (d2 : ℝ) * 1) = 17 / 20 := by
      rw [hRdeg]; field_simp; ring
    rwa [hconst] at hsp_M

/-! ### Section 3: Binomial total variation and lazy random-walk distance -/

/-- **Symmetric binomial probability mass `C(m, j) / 2^m`.** -/
noncomputable def binomProb (m j : ℕ) : ℝ :=
  (Nat.choose m j : ℝ) / (2 : ℝ) ^ m

private lemma central_binom_succ_eq (r : ℕ) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
    have h := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
    simpa [show 2 * r + 1 - r = r + 1 by omega] using h
  have h2 : Nat.choose (2 * (r + 1)) (r + 1) = 2 * Nat.choose (2 * r + 1) r := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
    ring
  have h3 : (r + 1) * Nat.choose (2 * r + 1) (r + 1) = (2 * r + 1) * Nat.choose (2 * r) r := by
    have hstep := Nat.choose_succ_right_eq (2 * r) r
    have hsub : 2 * r - r = r := by omega
    rw [hsub] at hstep
    rw [Nat.choose_succ_succ]
    linarith
  rw [hsym] at h3
  rw [h2]
  linarith

private lemma central_binom_sq_le (r : ℕ) :
    (2 * r + 1) * (Nat.choose (2 * r) r) ^ 2 ≤ 4 ^ (2 * r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 0 < (r + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hrec := central_binom_succ_eq r
    calc (r + 1) ^ 2 * ((2 * (r + 1) + 1) * (Nat.choose (2 * (r + 1)) (r + 1)) ^ 2)
        = (2 * r + 3) * ((r + 1) * Nat.choose (2 * (r + 1)) (r + 1)) ^ 2 := by ring
      _ = (2 * r + 3) * (2 * (2 * r + 1) * Nat.choose (2 * r) r) ^ 2 := by rw [hrec]
      _ = 4 * ((2 * r + 3) * (2 * r + 1)) * ((2 * r + 1) * (Nat.choose (2 * r) r) ^ 2) := by ring
      _ ≤ 4 * (4 * (r + 1) ^ 2) * 4 ^ (2 * r) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul_left 4 ?_) ih
          nlinarith
      _ = (r + 1) ^ 2 * 4 ^ (2 * (r + 1)) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring

/-- **Central binomial probability bound `C(2r, r) / 4^r ≤ 1 / √(2r + 1)`.** -/
private theorem central_binom_bound (r : ℕ) :
    (Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r ≤ 1 / √((2 * r + 1 : ℕ) : ℝ) := by
  have hsqrt_pos : (0 : ℝ) < √((2 * r + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hsqrt_pos]
  have hnn : 0 ≤ ((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) * √((2 * r + 1 : ℕ) : ℝ) := by
    positivity
  have hsq : (((Nat.choose (2 * r) r : ℝ) / (4 : ℝ) ^ r) * √((2 * r + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, ← pow_mul]
    have hnat : ((2 * r + 1 : ℕ) : ℝ) * (Nat.choose (2 * r) r : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 * r) := by
      exact_mod_cast central_binom_sq_le r
    have hpow : ((4 : ℝ) ^ (r * 2)) = (4 : ℝ) ^ (2 * r) := by rw [mul_comm]
    rw [hpow, one_pow, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma binomProb_mid_le (m : ℕ) :
    binomProb m (m / 2) ≤ 1 / √((m : ℝ) + 1) := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hdiv : 2 * r / 2 = r := by omega
    rw [hdiv]
    unfold binomProb
    have hpow : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
      rw [pow_mul]; norm_num
    rw [hpow]
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using central_binom_bound r
  · have hdiv : (2 * r + 1) / 2 = r := by omega
    rw [hdiv]
    have hsym : Nat.choose (2 * r + 1) (r + 1) = Nat.choose (2 * r + 1) r := by
      have h := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
      simpa [show 2 * r + 1 - r = r + 1 by omega] using h
    have h2 : Nat.choose (2 * (r + 1)) (r + 1) = 2 * Nat.choose (2 * r + 1) r := by
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.choose_succ_succ, hsym]
      ring
    have heq : binomProb (2 * r + 1) r =
        (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) / (4 : ℝ) ^ (r + 1) := by
      unfold binomProb
      rw [h2]
      push_cast
      have hpow : (4 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ (2 * r + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (r + 1) = (2 * r + 1) + 1 by omega, pow_succ']
      rw [hpow]
      field_simp
    rw [heq]
    calc (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) / (4 : ℝ) ^ (r + 1)
        ≤ 1 / √((2 * (r + 1) + 1 : ℕ) : ℝ) := central_binom_bound (r + 1)
      _ ≤ 1 / √(((2 * r + 1 : ℕ) : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
          push_cast; linarith

private lemma choose_mono_left_half {m j : ℕ} (hj : j < m / 2) :
    Nat.choose m j ≤ Nat.choose m (j + 1) := by
  have h := Nat.choose_succ_right_eq m j
  have hle : j + 1 ≤ m - j := by omega
  have hmul : Nat.choose m j * (j + 1) ≤ Nat.choose m (j + 1) * (j + 1) := by
    rw [h]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

private lemma choose_anti_right_half {m j : ℕ} (hj : m / 2 ≤ j) :
    Nat.choose m (j + 1) ≤ Nat.choose m j := by
  by_cases hjm : m ≤ j
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  · have h := Nat.choose_succ_right_eq m j
    have hle : m - j ≤ j + 1 := by omega
    have hmul : Nat.choose m (j + 1) * (j + 1) ≤ Nat.choose m j * (j + 1) := by
      rw [h]
      exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos j)

private lemma binomProb_zero_of_gt {m j : ℕ} (h : m < j) : binomProb m j = 0 := by
  simp [binomProb, Nat.choose_eq_zero_of_lt h]

private lemma binomProb_step_l1 (m N : ℕ) (hN : m + 1 ≤ N) :
    ∑ j ∈ Finset.range (N + 1), |binomProb (m + 1) j - binomProb m j| = binomProb m (m / 2) := by
  have htrim : ∑ j ∈ Finset.range (N + 1), |binomProb (m + 1) j - binomProb m j| =
      ∑ j ∈ Finset.range (m + 2), |binomProb (m + 1) j - binomProb m j| := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    rw [binomProb_zero_of_gt (by omega), binomProb_zero_of_gt (by omega)]
    simp
  rw [htrim, Finset.sum_range_succ']
  have h0 : |binomProb (m + 1) 0 - binomProb m 0| = (1 / 2 : ℝ) * binomProb m 0 := by
    unfold binomProb
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_succ']
    have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hneg : 1 / (2 * (2 : ℝ) ^ m) - 1 / (2 : ℝ) ^ m = -(1 / 2 * (1 / (2 : ℝ) ^ m)) := by
      field_simp; ring
    rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
  have hsucc : ∀ k, |binomProb (m + 1) (k + 1) - binomProb m (k + 1)| =
      (1 / 2 : ℝ) * |binomProb m k - binomProb m (k + 1)| := by
    intro k
    have hrec : binomProb (m + 1) (k + 1) - binomProb m (k + 1) =
        (1 / 2 : ℝ) * (binomProb m k - binomProb m (k + 1)) := by
      unfold binomProb
      rw [Nat.choose_succ_succ, pow_succ']
      push_cast
      field_simp
      ring
    rw [hrec, abs_mul, abs_of_nonneg (by norm_num)]
  simp_rw [hsucc]
  rw [h0, ← Finset.mul_sum]
  set h := m / 2
  have hh_le : h ≤ m + 1 := by omega
  have hsplit : m + 1 = h + (m + 1 - h) := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  have hleft : ∑ k ∈ Finset.range h, |binomProb m k - binomProb m (k + 1)| =
      binomProb m h - binomProb m 0 := by
    have heq : ∀ k ∈ Finset.range h,
        |binomProb m k - binomProb m (k + 1)| = binomProb m (k + 1) - binomProb m k := by
      intro k hk
      have hle : binomProb m k ≤ binomProb m (k + 1) := by
        unfold binomProb
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast choose_mono_left_half (Finset.mem_range.mp hk)) (by positivity)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [Finset.sum_congr rfl heq, Finset.sum_range_sub (fun k => binomProb m k)]
  have hright : ∑ j ∈ Finset.range (m + 1 - h),
      |binomProb m (h + j) - binomProb m (h + j + 1)| = binomProb m h := by
    have heq : ∀ j ∈ Finset.range (m + 1 - h),
        |binomProb m (h + j) - binomProb m (h + j + 1)| =
          binomProb m (h + j) - binomProb m (h + (j + 1)) := by
      intro j _
      have hle : binomProb m (h + j + 1) ≤ binomProb m (h + j) := by
        unfold binomProb
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast choose_anti_right_half (show m / 2 ≤ h + j by omega)) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr hle), add_assoc]
    rw [Finset.sum_congr rfl heq, Finset.sum_range_sub' (fun j => binomProb m (h + j))]
    rw [add_zero, show h + (m + 1 - h) = m + 1 by omega, binomProb_zero_of_gt (Nat.lt_succ_self m),
      sub_zero]
  rw [hleft, hright]
  ring

/-- **Binomial L1 total-variation bound.** The L1 distance between `Bin(k, 1/2)` and `Bin(k', 1/2)`
is at most `|k - k'| / √(min k k' + 1)`. -/
private theorem binom_l1_le (k k' : ℕ) :
    ∑ j ∈ Finset.range (max k k' + 1), |binomProb k j - binomProb k' j| ≤
      |(k : ℝ) - (k' : ℝ)| / √(((min k k' : ℕ) : ℝ) + 1) := by
  suffices hle : ∀ a d : ℕ,
      ∑ j ∈ Finset.range (a + d + 1), |binomProb a j - binomProb (a + d) j| ≤
        (d : ℝ) / √((a : ℝ) + 1) by
    rcases le_total k k' with h | h
    · have hmax : max k k' = k + (k' - k) := by omega
      have hmin : min k k' = k := Nat.min_eq_left h
      have hsub : |(k : ℝ) - (k' : ℝ)| = ((k' - k : ℕ) : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
      rw [hmax, hmin, hsub]
      simpa [Nat.add_sub_of_le h] using hle k (k' - k)
    · have hmax : max k k' = k' + (k - k') := by omega
      have hmin : min k k' = k' := Nat.min_eq_right h
      have hsub : |(k : ℝ) - (k' : ℝ)| = ((k - k' : ℕ) : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_sub h]
      rw [hmax, hmin, hsub]
      have hsym : ∀ j, |binomProb k j - binomProb k' j| = |binomProb k' j - binomProb k j| :=
        fun j => abs_sub_comm _ _
      simp_rw [hsym]
      simpa [Nat.add_sub_of_le h] using hle k' (k - k')
  intro a d
  induction d with
  | zero => simp
  | succ d ih =>
    have htri : ∀ j, |binomProb a j - binomProb (a + (d + 1)) j| ≤
        |binomProb a j - binomProb (a + d) j| +
          |binomProb (a + d + 1) j - binomProb (a + d) j| := by
      intro j
      have : binomProb a j - binomProb (a + (d + 1)) j =
          (binomProb a j - binomProb (a + d) j) -
            (binomProb (a + d + 1) j - binomProb (a + d) j) := by
        rw [add_assoc]; ring
      rw [this]
      exact abs_sub _ _
    have hsum1 : ∑ j ∈ Finset.range (a + (d + 1) + 1), |binomProb a j - binomProb (a + d) j| =
        ∑ j ∈ Finset.range (a + d + 1), |binomProb a j - binomProb (a + d) j| := by
      rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega, Finset.sum_range_succ,
        binomProb_zero_of_gt (by omega), binomProb_zero_of_gt (by omega)]
      simp
    have hsum2 : ∑ j ∈ Finset.range (a + (d + 1) + 1),
        |binomProb (a + d + 1) j - binomProb (a + d) j| = binomProb (a + d) ((a + d) / 2) := by
      rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega]
      exact binomProb_step_l1 (a + d) (a + d + 1) le_rfl
    have hstep : binomProb (a + d) ((a + d) / 2) ≤ 1 / √((a : ℝ) + 1) := by
      calc binomProb (a + d) ((a + d) / 2)
          ≤ 1 / √(((a + d : ℕ) : ℝ) + 1) := binomProb_mid_le (a + d)
        _ ≤ 1 / √((a : ℝ) + 1) := by
            refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
            push_cast; linarith
    calc ∑ j ∈ Finset.range (a + (d + 1) + 1), |binomProb a j - binomProb (a + (d + 1)) j|
        ≤ ∑ j ∈ Finset.range (a + (d + 1) + 1),
            (|binomProb a j - binomProb (a + d) j| +
              |binomProb (a + d + 1) j - binomProb (a + d) j|) :=
          Finset.sum_le_sum fun j _ => htri j
      _ = (∑ j ∈ Finset.range (a + d + 1), |binomProb a j - binomProb (a + d) j|) +
            binomProb (a + d) ((a + d) / 2) := by rw [Finset.sum_add_distrib, hsum1, hsum2]
      _ ≤ (d : ℝ) / √((a : ℝ) + 1) + 1 / √((a : ℝ) + 1) := add_le_add ih hstep
      _ = ((d + 1 : ℕ) : ℝ) / √((a : ℝ) + 1) := by push_cast; ring

private lemma stoch_mulVec_bounds {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hnn : ∀ u v, 0 ≤ P u v) (hrow : P *ᵥ (1 : V → ℝ) = (1 : V → ℝ)) {f : V → ℝ}
    (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1) (k : ℕ) :
    ∀ u, 0 ≤ ((P ^ k) *ᵥ f) u ∧ ((P ^ k) *ᵥ f) u ≤ 1 := by
  induction k with
  | zero => intro u; simpa using ⟨hf0 u, hf1 u⟩
  | succ k ih =>
    intro u
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hrow_u : ∑ v, P u v = 1 := by
      have := congrFun hrow u
      simpa [mulVec, dotProduct] using this
    constructor
    · simp only [mulVec, dotProduct]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (hnn u v) (ih v).1
    · simp only [mulVec, dotProduct]
      calc ∑ v, P u v * ((P ^ k) *ᵥ f) v
          ≤ ∑ v, P u v * 1 :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ih v).2 (hnn u v)
        _ = 1 := by simpa using hrow_u

private lemma lazy_pow_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    {M Mbase : Matrix V V ℝ} (hM : M = (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + (1 / 2 : ℝ) • Mbase)
    (k : ℕ) :
    M ^ k = ∑ j ∈ Finset.range (k + 1), binomProb k j • Mbase ^ j := by
  have hcomm : Commute ((1 / 2 : ℝ) • Mbase) ((1 / 2 : ℝ) • (1 : Matrix V V ℝ)) := by
    exact (Commute.one_right Mbase).smul_left (1 / 2 : ℝ) |>.smul_right (1 / 2 : ℝ)
  have hM' : M = (1 / 2 : ℝ) • Mbase + (1 / 2 : ℝ) • (1 : Matrix V V ℝ) := by
    rw [hM, add_comm]
  rw [hM', hcomm.add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hcast : ((Nat.choose k j : ℕ) : Matrix V V ℝ) =
      (Nat.choose k j : ℝ) • (1 : Matrix V V ℝ) := by
    rw [← nsmul_one, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_pow, smul_pow, one_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hcast,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
  congr 1
  unfold binomProb
  have hpow : (1 / 2 : ℝ) ^ (k - j) * (1 / 2 : ℝ) ^ j = 1 / (2 : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj_le, one_div, inv_pow, one_div]
  calc (1 / 2 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (1 / 2 : ℝ) ^ j
      = ((1 / 2 : ℝ) ^ (k - j) * (1 / 2 : ℝ) ^ j) * (Nat.choose k j : ℝ) := by ring
    _ = (Nat.choose k j : ℝ) / (2 : ℝ) ^ k := by rw [hpow]; ring

/-- **Lazy random-walk total variation bound.** For a half-lazy walk matrix
`M = (1/2) I + (1/2) Mbase`, the `k`-step and `k'`-step distributions differ on any `[0, 1]`-valued
function by at most `|k - k'| / √(min k k' + 1)`. -/
private theorem lazyWalk_tv_le {V : Type*} [Fintype V] [DecidableEq V]
    {M Mbase : Matrix V V ℝ} (hM : M = (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + (1 / 2 : ℝ) • Mbase)
    (hnn : ∀ u v, 0 ≤ Mbase u v) (hrow : Mbase *ᵥ (1 : V → ℝ) = (1 : V → ℝ))
    {f : V → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf1 : ∀ v, f v ≤ 1) (u : V) (k k' : ℕ) :
    |((M ^ k) *ᵥ f) u - ((M ^ k') *ᵥ f) u| ≤
      |(k : ℝ) - (k' : ℝ)| / √(((min k k' : ℕ) : ℝ) + 1) := by
  have hexpand : ∀ n, n ≤ max k k' →
      ((M ^ n) *ᵥ f) u =
        ∑ j ∈ Finset.range (max k k' + 1), binomProb n j * ((Mbase ^ j) *ᵥ f) u := by
    intro n hn
    rw [lazy_pow_eq_sum hM n]
    have hmul : (∑ j ∈ Finset.range (n + 1), binomProb n j • Mbase ^ j) *ᵥ f =
        ∑ j ∈ Finset.range (n + 1), binomProb n j • ((Mbase ^ j) *ᵥ f) := by
      simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [hmul, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hnot
    simp only [Finset.mem_range, not_lt] at hnot
    rw [binomProb_zero_of_gt (by omega), zero_mul]
  rw [hexpand k (le_max_left k k'), hexpand k' (le_max_right k k'), ← Finset.sum_sub_distrib]
  have hsub : ∀ j, binomProb k j * ((Mbase ^ j) *ᵥ f) u - binomProb k' j * ((Mbase ^ j) *ᵥ f) u =
      (binomProb k j - binomProb k' j) * ((Mbase ^ j) *ᵥ f) u := fun j => by ring
  simp_rw [hsub]
  calc |∑ j ∈ Finset.range (max k k' + 1), (binomProb k j - binomProb k' j) * ((Mbase ^ j) *ᵥ f) u|
      ≤ ∑ j ∈ Finset.range (max k k' + 1),
          |(binomProb k j - binomProb k' j) * ((Mbase ^ j) *ᵥ f) u| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (max k k' + 1), |binomProb k j - binomProb k' j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hb := stoch_mulVec_bounds hnn hrow hf0 hf1 j u
        rw [abs_of_nonneg hb.1]
        exact mul_le_of_le_one_right (abs_nonneg _) hb.2
    _ ≤ |(k : ℝ) - (k' : ℝ)| / √(((min k k' : ℕ) : ℝ) + 1) := binom_l1_le k k'

/-! ### Section 4: Computable graph powering, size bounds, and completeness -/

/-- **Explicit upper bound on the `t`-ball size of a preprocessed graph.** -/
def ballCap (E : ExpanderFamily) (t : ℕ) : ℕ :=
  (preDeg E + 1) ^ t

/-- **Positivity of `ballCap`.** -/
theorem ballCap_pos (E : ExpanderFamily) (t : ℕ) : 0 < ballCap E t :=
  Nat.pow_pos (Nat.succ_pos (preDeg E))

/-- **Remove duplicate natural numbers from a list while preserving membership.** -/
def dedupNat : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
    let rest := dedupNat xs
    if x ∈ rest then rest else x :: rest

private lemma dedupNat_length_le (l : List ℕ) : (dedupNat l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split_ifs
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

private lemma mem_dedupNat (l : List ℕ) (a : ℕ) : a ∈ dedupNat l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    simp only [dedupNat]
    split_ifs with hmem
    · simp only [ih, List.mem_cons]
      constructor
      · intro ha; exact Or.inr ha
      · rintro (rfl | ha)
        · exact ih.mp hmem
        · exact ha
    · simp [ih]

/-- **Deterministic enumeration of vertices reachable from `v` in at most `k` steps.** -/
def ballWalks (R : RegCSP) (v : ℕ) : ℕ → List ℕ
  | 0 => [v]
  | k + 1 => v :: (ballWalks R v k).flatMap fun u =>
      (List.range R.deg).map fun p => (R.rot u p).1

/-- **Deduplicated deterministic `t`-ball around vertex `v`.** -/
def ballList (R : RegCSP) (v t : ℕ) : List ℕ :=
  dedupNat (ballWalks R v t)

/-- **Canonical position of vertex `u` in the `t`-ball around `v`.** -/
def ballPos (R : RegCSP) (B : ℕ) (hB : 0 < B) (v t u : ℕ) : Fin B :=
  let idx := (ballList R v t).idxOf u
  if h : idx < B then ⟨idx, h⟩ else ⟨0, hB⟩

private lemma ballWalks_length_le (R : RegCSP) (v k : ℕ) :
    (ballWalks R v k).length ≤ (R.deg + 1) ^ k := by
  induction k with
  | zero => simp [ballWalks]
  | succ k ih =>
    simp only [ballWalks, List.length_cons]
    have hfm : ((ballWalks R v k).flatMap fun u =>
        (List.range R.deg).map fun p => (R.rot u p).1).length =
        (ballWalks R v k).length * R.deg :=
      length_flatMap_const _ _ R.deg fun u _ => by simp
    rw [hfm]
    have h1 : 1 ≤ (R.deg + 1) ^ k := Nat.one_le_pow k (R.deg + 1) (Nat.succ_pos R.deg)
    calc (ballWalks R v k).length * R.deg + 1
        ≤ (R.deg + 1) ^ k * R.deg + (R.deg + 1) ^ k := by
          exact Nat.add_le_add (Nat.mul_le_mul_right R.deg ih) h1
      _ = (R.deg + 1) ^ (k + 1) := by rw [pow_succ]; ring

private lemma ballList_length_le (R : RegCSP) (v t : ℕ) :
    (ballList R v t).length ≤ (R.deg + 1) ^ t :=
  Nat.le_trans (dedupNat_length_le _) (ballWalks_length_le R v t)

private lemma mem_ballList_iff (R : RegCSP) (v t u : ℕ) :
    u ∈ ballList R v t ↔ u ∈ ballWalks R v t :=
  mem_dedupNat _ u

private lemma self_mem_ballWalks (R : RegCSP) (v k : ℕ) : v ∈ ballWalks R v k := by
  cases k <;> simp [ballWalks]

private lemma ballWalks_step (R : RegCSP) (v k u p : ℕ)
    (hu : u ∈ ballWalks R v k) (hp : p < R.deg) :
    (R.rot u p).1 ∈ ballWalks R v (k + 1) := by
  simp only [ballWalks, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr ⟨u, hu, p, hp, rfl⟩

private lemma mem_ballWalks_succ (R : RegCSP) (v k u : ℕ) :
    u ∈ ballWalks R v (k + 1) ↔
      u = v ∨ ∃ w ∈ ballWalks R v k, ∃ p < R.deg, (R.rot w p).1 = u := by
  simp [ballWalks]

private lemma ballWalks_mono (R : RegCSP) (v : ℕ) :
    ∀ k u, u ∈ ballWalks R v k → u ∈ ballWalks R v (k + 1)
  | 0, u, hu => by
    simp only [ballWalks, List.mem_singleton] at hu
    rw [hu]
    exact self_mem_ballWalks R v 1
  | k + 1, u, hu => by
    rw [mem_ballWalks_succ] at hu ⊢
    rcases hu with rfl | ⟨w, hw, p, hp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w, ballWalks_mono R v k w hw, p, hp, rfl⟩

private lemma ballWalks_mono_le (R : RegCSP) (v : ℕ) {k t : ℕ} (hkt : k ≤ t) {u : ℕ}
    (hu : u ∈ ballWalks R v k) : u ∈ ballWalks R v t := by
  induction hkt with
  | refl => exact hu
  | step _ ih => exact ballWalks_mono R v _ u ih

private lemma ballList_getElem?_ballPos (R : RegCSP) (B : ℕ) (hB : 0 < B) {t : ℕ}
    (hcap : (R.deg + 1) ^ t ≤ B) (v u : ℕ) (hu : u ∈ ballList R v t) :
    (ballList R v t)[(ballPos R B hB v t u).val]? = some u := by
  have hidx_lt : (ballList R v t).idxOf u < (ballList R v t).length :=
    List.idxOf_lt_length_of_mem hu
  have hidx_B : (ballList R v t).idxOf u < B :=
    Nat.lt_of_lt_of_le hidx_lt (Nat.le_trans (ballList_length_le R v t) hcap)
  have hval : (ballPos R B hB v t u).val = (ballList R v t).idxOf u := by
    unfold ballPos; simp [hidx_B]
  rw [hval, List.getElem?_eq_getElem hidx_lt, List.getElem_idxOf]

/-- **Deterministic duplicate-free enumeration of all functions `Fin t → Fin d`.** -/
def allFinFuncs (d : ℕ) : (t : ℕ) → List (Fin t → Fin d)
  | 0 => [Fin.elim0]
  | t + 1 => (List.finRange d).flatMap fun p =>
      (allFinFuncs d t).map fun f => Fin.cons p f

private lemma allFinFuncs_length (d t : ℕ) : (allFinFuncs d t).length = d ^ t := by
  induction t with
  | zero => simp [allFinFuncs]
  | succ t ih =>
    simp only [allFinFuncs]
    rw [length_flatMap_const _ _ (d ^ t) (fun _ _ => by simp [ih]), List.length_finRange, pow_succ']

private lemma mem_allFinFuncs (d t : ℕ) (f : Fin t → Fin d) : f ∈ allFinFuncs d t := by
  induction t with
  | zero =>
    simp only [allFinFuncs, List.mem_singleton]
    funext i; exact i.elim0
  | succ t ih =>
    simp only [allFinFuncs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨f 0, Fin.tail f, ih (Fin.tail f), ?_⟩
    funext i
    refine Fin.cases (by simp) (fun j => by simp [Fin.tail]) i

private lemma allFinFuncs_nodup (d t : ℕ) : (allFinFuncs d t).Nodup := by
  induction t with
  | zero => simp [allFinFuncs]
  | succ t ih =>
    simp only [allFinFuncs, List.nodup_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · exact ih.map fun f g h => by
        funext i
        have := congrFun h i.succ
        simpa using this
    · refine (List.nodup_finRange d).pairwise_of_forall_ne fun p _ q _ hpq => ?_
      rw [Function.onFun, List.disjoint_left]
      intro f hf1 hf2
      rcases List.mem_map.mp hf1 with ⟨g1, _, rfl⟩
      rcases List.mem_map.mp hf2 with ⟨g2, _, h⟩
      have := congrFun h 0
      simp only [Fin.cons_zero] at this
      exact hpq this.symm

/-- **The `k`-th vertex along a `t`-step walk `(v0, steps)` in `R`.** -/
def walkVert (R : RegCSP) (v0 : ℕ) {t : ℕ} (steps : Fin t → Fin R.deg) :
    (k : ℕ) → k ≤ t → ℕ
  | 0, _ => v0
  | k + 1, hk => (R.rot (walkVert R v0 steps k (Nat.le_of_succ_le hk)) (steps ⟨k, hk⟩).val).1

private lemma walkVert_lt (R : RegCSP) {v0 t : ℕ} (hv0 : v0 < R.numVars)
    (steps : Fin t → Fin R.deg) (k : ℕ) (hk : k ≤ t) :
    walkVert R v0 steps k hk < R.numVars := by
  induction k with
  | zero => exact hv0
  | succ k ih =>
    exact (R.rot_lt _ _ (ih (Nat.le_of_succ_le hk)) (steps ⟨k, hk⟩).isLt).1

private lemma walkVert_mem_ballWalks_start (R : RegCSP) (v0 : ℕ) {t : ℕ}
    (steps : Fin t → Fin R.deg) (k : ℕ) (hk : k ≤ t) :
    walkVert R v0 steps k hk ∈ ballWalks R v0 k := by
  induction k with
  | zero => exact self_mem_ballWalks R v0 0
  | succ k ih =>
    exact ballWalks_step R v0 k _ _ (ih (Nat.le_of_succ_le hk)) (steps ⟨k, hk⟩).isLt

private lemma walkVert_mem_ballWalks_end (R : RegCSP) {v0 t : ℕ} (hv0 : v0 < R.numVars)
    (steps : Fin t → Fin R.deg) :
    ∀ d k (hk : k ≤ t), t - k = d →
      walkVert R v0 steps k hk ∈ ballWalks R (walkVert R v0 steps t le_rfl) d
  | 0, k, hk, hd => by
    have hkt : k = t := by omega
    subst hkt
    exact self_mem_ballWalks R _ 0
  | d + 1, k, hk, hd => by
    have hk1 : k + 1 ≤ t := by omega
    have hih := walkVert_mem_ballWalks_end R hv0 steps d (k + 1) hk1 (by omega)
    set vk := walkVert R v0 steps k hk
    set pk := (steps ⟨k, hk1⟩).val
    have hvk_lt : vk < R.numVars := walkVert_lt R hv0 steps k hk
    have hpk_lt : pk < R.deg := (steps ⟨k, hk1⟩).isLt
    set q := (R.rot vk pk).2
    have hq_lt : q < R.deg := (R.rot_lt vk pk hvk_lt hpk_lt).2
    have hinv : (R.rot (walkVert R v0 steps (k + 1) hk1) q).1 = vk := by
      change (R.rot (R.rot vk pk).1 (R.rot vk pk).2).1 = vk
      rw [R.rot_inv vk pk hvk_lt hpk_lt]
    rw [← hinv]
    exact ballWalks_step R _ d _ q hih hq_lt

/-- **Powered constraint edge induced by a `t`-step walk `(v0, steps)`.** -/
def walkEdge (R : RegCSP) (B : ℕ) (hB : 0 < B) (t : ℕ)
    (v0 : Fin R.numVars) (steps : Fin t → Fin R.deg) : PoweredEdge B t :=
  let u := v0.val
  let v := walkVert R u steps t le_rfl
  { u := u
    v := v
    checks := fun i =>
      let vi := walkVert R u steps i.val (Nat.le_of_lt i.isLt)
      let vi1 := walkVert R u steps (i.val + 1) i.isLt
      { posU := ballPos R B hB u t vi
        posV := ballPos R B hB v t vi1
        pred := R.pred vi (steps i).val } }

/-- **Computable Dinur graph powering.** Given an expander family `E`, a `RawCSP16` instance `G`,
and a walk length `t`, preprocesses `G` and emits one `PoweredEdge (ballCap E t) t` per `t`-step
walk of `preprocess E G`. -/
def powerCSP (E : ExpanderFamily) (G : RawCSP16) (t : ℕ) : PoweredCSP (ballCap E t) t :=
  let R := preprocess E G
  let hB : 0 < ballCap E t := ballCap_pos E t
  { numVars := R.numVars
    edges :=
      (List.finRange R.numVars).flatMap fun v0 =>
        (allFinFuncs R.deg t).map fun steps => walkEdge R (ballCap E t) hB t v0 steps }

/-- **Well-formedness of `powerCSP E G t`.** -/
theorem powerCSP_wellFormed (E : ExpanderFamily) (G : RawCSP16) (t : ℕ) :
    (powerCSP E G t).WellFormed := by
  intro e he
  simp only [powerCSP, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
  rcases he with ⟨v0, steps, _, rfl⟩
  exact ⟨v0.isLt, walkVert_lt (preprocess E G) v0.isLt steps t le_rfl⟩

private lemma powerCSP_edges_length (E : ExpanderFamily) (G : RawCSP16) (t : ℕ) :
    (powerCSP E G t).edges.length = (preprocess E G).numVars * (preDeg E) ^ t := by
  simp only [powerCSP]
  rw [length_flatMap_const _ _ ((preprocess E G).deg ^ t)
    (fun _ _ => by rw [List.length_map, allFinFuncs_length]), List.length_finRange, preprocess_deg]

/-- **Size bounds for `powerCSP E G t`.** -/
theorem powerCSP_size_bound (E : ExpanderFamily) (G : RawCSP16) (t : ℕ)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) :
    (powerCSP E G t).numVars ≤ preVarMult E * G.edges.length ∧
    (powerCSP E G t).edges.length ≤ preVarMult E * (preDeg E) ^ t * G.edges.length ∧
    0 < (powerCSP E G t).edges.length := by
  have hvars : (preprocess E G).numVars ≤ preVarMult E * G.edges.length :=
    preprocess_numVars_le E G hG hm
  refine ⟨hvars, ?_, ?_⟩
  · rw [powerCSP_edges_length]
    calc (preprocess E G).numVars * (preDeg E) ^ t
        ≤ (preVarMult E * G.edges.length) * (preDeg E) ^ t :=
          Nat.mul_le_mul_right ((preDeg E) ^ t) hvars
      _ = preVarMult E * (preDeg E) ^ t * G.edges.length := by ring
  · rw [powerCSP_edges_length]
    exact Nat.mul_pos (preprocess E G).numVars_pos (Nat.pow_pos (preDeg_pos E))

/-- **Completeness of graph powering.** If `G` is satisfiable, then `powerCSP E G t` is
satisfiable. -/
theorem powerCSP_complete (E : ExpanderFamily) (G : RawCSP16) (t : ℕ)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (hsat : G.Satisfiable) :
    (powerCSP E G t).Satisfiable := by
  obtain ⟨σ, hσ⟩ := preprocess_complete E G hG hm hsat
  set R := preprocess E G
  have hsat_all : ∀ (v : Fin R.numVars) (p : Fin R.deg),
      R.pred v.val p.val (σ v.val) (σ (R.rot v.val p.val).1) = true := by
    intro v p
    unfold RegCSP.unsatHalfEdges at hσ
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hσ
    have hnot := hσ (Finset.mem_univ (v, p))
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at hnot
    exact hnot
  have hcap : (R.deg + 1) ^ t ≤ ballCap E t := by
    unfold ballCap; rw [show R.deg = preDeg E from preprocess_deg E G]
  let A : ℕ → Fin (ballCap E t) → Fin 16 := fun v idx =>
    match (ballList R v t)[idx.val]? with
    | some w => σ w
    | none => 0
  refine ⟨A, ?_⟩
  unfold PoweredCSP.unsatCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false]
  simp only [powerCSP, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at he
  rcases he with ⟨v0, steps, _, rfl⟩
  unfold PoweredEdge.sat
  rw [List.all_eq_true]
  intro i _
  change R.pred (walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt)) (steps i).val
    (A v0.val (ballPos R (ballCap E t) (ballCap_pos E t) v0.val t
      (walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt))))
    (A (walkVert R v0.val steps t le_rfl) (ballPos R (ballCap E t) (ballCap_pos E t)
      (walkVert R v0.val steps t le_rfl) t
      (walkVert R v0.val steps (i.val + 1) i.isLt))) = true
  have hmemU : walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt) ∈ ballList R v0.val t := by
    rw [mem_ballList_iff]
    exact ballWalks_mono_le R v0.val (Nat.le_of_lt i.isLt)
      (walkVert_mem_ballWalks_start R v0.val steps i.val (Nat.le_of_lt i.isLt))
  have hmemV : walkVert R v0.val steps (i.val + 1) i.isLt ∈
      ballList R (walkVert R v0.val steps t le_rfl) t := by
    rw [mem_ballList_iff]
    exact ballWalks_mono_le R (walkVert R v0.val steps t le_rfl) (Nat.sub_le t (i.val + 1))
      (walkVert_mem_ballWalks_end R v0.isLt steps (t - (i.val + 1)) (i.val + 1) i.isLt rfl)
  have hAU : A v0.val (ballPos R (ballCap E t) (ballCap_pos E t) v0.val t
      (walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt))) =
      σ (walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt)) := by
    dsimp only [A]
    rw [ballList_getElem?_ballPos R (ballCap E t) (ballCap_pos E t) hcap _ _ hmemU]
  have hAV : A (walkVert R v0.val steps t le_rfl) (ballPos R (ballCap E t) (ballCap_pos E t)
      (walkVert R v0.val steps t le_rfl) t
      (walkVert R v0.val steps (i.val + 1) i.isLt)) =
      σ (walkVert R v0.val steps (i.val + 1) i.isLt) := by
    dsimp only [A]
    rw [ballList_getElem?_ballPos R (ballCap E t) (ballCap_pos E t) hcap _ _ hmemV]
  rw [hAU, hAV]
  have hvi_lt : walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt) < R.numVars :=
    walkVert_lt R v0.isLt steps i.val (Nat.le_of_lt i.isLt)
  exact hsat_all ⟨walkVert R v0.val steps i.val (Nat.le_of_lt i.isLt), hvi_lt⟩ (steps i)

/-! ### Section 5: Walk bijections, marginals, and Dinur's gap amplification soundness -/

/-- **Universal gap amplification cap constant (`1 / 2 ^ 24`).** -/
def ampCap : ℚ :=
  1 / 16777216

/-- **Gap amplification slope constant (depends only on `E`).** -/
def ampConst (E : ExpanderFamily) : ℚ :=
  preSoundConst E / 2147483648

/-- **Minimum walk length threshold for walk-check graph powering amplification.** -/
def ampMinT : ℕ :=
  4096

/-- **Positivity of `ampCap`.** -/
theorem ampCap_pos : 0 < ampCap := by
  unfold ampCap; norm_num

/-- **Positivity of `ampConst`.** -/
theorem ampConst_pos (E : ExpanderFamily) : 0 < ampConst E := by
  unfold ampConst
  have := preSoundConst_pos E
  positivity

private def walkVertFin (R : RegCSP) (v0 : Fin R.numVars) {t : ℕ}
    (steps : Fin t → Fin R.deg) : (k : ℕ) → k ≤ t → Fin R.numVars
  | 0, _ => v0
  | k + 1, hk =>
    (R.toRotMap.rot (walkVertFin R v0 steps k (Nat.le_of_succ_le hk), steps ⟨k, hk⟩)).1

private def walkEndFin (R : RegCSP) (v0 : Fin R.numVars) {k : ℕ}
    (steps : Fin k → Fin R.deg) : Fin R.numVars :=
  walkVertFin R v0 steps k le_rfl

private lemma walkVertFin_val (R : RegCSP) (v0 : Fin R.numVars) {t : ℕ}
    (steps : Fin t → Fin R.deg) (k : ℕ) (hk : k ≤ t) :
    (walkVertFin R v0 steps k hk).val = walkVert R v0.val steps k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkVertFin, walkVert, RegCSP.toRotMap]
    rw [ih (Nat.le_of_succ_le hk)]

private lemma walkVertFin_cons (R : RegCSP) (v0 : Fin R.numVars) {t : ℕ}
    (p : Fin R.deg) (s : Fin t → Fin R.deg) (k : ℕ) (hk : k + 1 ≤ t + 1) :
    walkVertFin R v0 (Fin.cons p s) (k + 1) hk =
      walkVertFin R (R.toRotMap.rot (v0, p)).1 s k (Nat.le_of_succ_le_succ hk) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [walkVertFin]
    conv_rhs => rw [walkVertFin]
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

private lemma walkEndFin_cons (R : RegCSP) (v0 : Fin R.numVars) {k : ℕ}
    (p : Fin R.deg) (s : Fin k → Fin R.deg) :
    walkEndFin R v0 (Fin.cons p s) = walkEndFin R (R.toRotMap.rot (v0, p)).1 s :=
  walkVertFin_cons R v0 p s k le_rfl

private lemma walkVertFin_snoc_le (R : RegCSP) (v0 : Fin R.numVars) {n : ℕ}
    (s : Fin n → Fin R.deg) (p : Fin R.deg) (k : ℕ) (hk : k ≤ n) :
    walkVertFin R v0 (Fin.snoc s p) k (Nat.le_succ_of_le hk) = walkVertFin R v0 s k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkVertFin]
    rw [ih (Nat.le_of_succ_le hk)]
    have hidx : (⟨k, Nat.le_succ_of_le hk⟩ : Fin (n + 1)) = (⟨k, hk⟩ : Fin n).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]

private lemma walkEndFin_snoc (R : RegCSP) (v0 : Fin R.numVars) {n : ℕ}
    (s : Fin n → Fin R.deg) (p : Fin R.deg) :
    walkEndFin R v0 (Fin.snoc s p) = (R.toRotMap.rot (walkEndFin R v0 s, p)).1 := by
  unfold walkEndFin
  simp only [walkVertFin, walkVertFin_snoc_le R v0 s p n le_rfl]
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hlast, Fin.snoc_last]

private def finAppendEquiv (α : Type*) (a b : ℕ) :
    (Fin a → α) × (Fin b → α) ≃ (Fin (a + b) → α) where
  toFun p := Fin.addCases p.1 p.2
  invFun f := (fun i => f (Fin.castAdd b i), fun j => f (Fin.natAdd a j))
  left_inv p := by
    ext i <;> simp
  right_inv f := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> simp

private lemma walkVertFin_addCases_left (R : RegCSP) (v0 : Fin R.numVars) {a b : ℕ}
    (s₁ : Fin a → Fin R.deg) (s₂ : Fin b → Fin R.deg) (k : ℕ) (hk : k ≤ a) :
    walkVertFin R v0 (Fin.addCases s₁ s₂) k (Nat.le_trans hk (Nat.le_add_right a b)) =
      walkVertFin R v0 s₁ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkVertFin]
    rw [ih (Nat.le_of_succ_le hk)]
    have hidx : (⟨k, Nat.le_trans hk (Nat.le_add_right a b)⟩ : Fin (a + b)) =
        Fin.castAdd b ⟨k, hk⟩ := rfl
    rw [hidx, Fin.addCases_left]

private lemma walkVertFin_addCases_right (R : RegCSP) (v0 : Fin R.numVars) {a b : ℕ}
    (s₁ : Fin a → Fin R.deg) (s₂ : Fin b → Fin R.deg) (k : ℕ) (hk : k ≤ b) :
    walkVertFin R v0 (Fin.addCases s₁ s₂) (a + k) (Nat.add_le_add_left hk a) =
      walkVertFin R (walkEndFin R v0 s₁) s₂ k hk := by
  induction k with
  | zero => exact walkVertFin_addCases_left R v0 s₁ s₂ a le_rfl
  | succ k ih =>
    have hstep : walkVertFin R v0 (Fin.addCases s₁ s₂) (a + (k + 1)) (Nat.add_le_add_left hk a) =
        (R.toRotMap.rot (walkVertFin R v0 (Fin.addCases s₁ s₂) (a + k)
          (Nat.add_le_add_left (Nat.le_of_succ_le hk) a),
          Fin.addCases s₁ s₂ ⟨a + k, Nat.add_le_add_left hk a⟩)).1 := rfl
    rw [hstep, ih (Nat.le_of_succ_le hk)]
    have hidx : (⟨a + k, Nat.add_le_add_left hk a⟩ : Fin (a + b)) = Fin.natAdd a ⟨k, hk⟩ := rfl
    rw [hidx, Fin.addCases_right]
    rfl

private lemma walkEndFin_addCases (R : RegCSP) (v0 : Fin R.numVars) {a b : ℕ}
    (s₁ : Fin a → Fin R.deg) (s₂ : Fin b → Fin R.deg) :
    walkEndFin R v0 (Fin.addCases s₁ s₂) = walkEndFin R (walkEndFin R v0 s₁) s₂ :=
  walkVertFin_addCases_right R v0 s₁ s₂ b le_rfl

private def walkRev (R : RegCSP) :
    (k : ℕ) → Fin R.numVars × (Fin k → Fin R.deg) → Fin R.numVars × (Fin k → Fin R.deg)
  | 0, (v, _) => (v, Fin.elim0)
  | k + 1, (v, s) =>
    let step0 := R.toRotMap.rot (v, s 0)
    let rest := walkRev R k (step0.1, Fin.tail s)
    (rest.1, Fin.snoc rest.2 step0.2)

private lemma walkRev_fst (R : RegCSP) (k : ℕ) (v : Fin R.numVars) (s : Fin k → Fin R.deg) :
    (walkRev R k (v, s)).1 = walkEndFin R v s := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [walkRev, ih]
    have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
    conv_rhs => rw [hs, walkEndFin_cons]

private lemma walkRev_snoc (R : RegCSP) (k : ℕ) (v : Fin R.numVars)
    (s : Fin k → Fin R.deg) (p : Fin R.deg) :
    walkRev R (k + 1) (v, Fin.snoc s p) =
      let mid := walkRev R k (v, s)
      let last := R.toRotMap.rot (mid.1, p)
      (last.1, Fin.cons last.2 mid.2) := by
  induction k generalizing v with
  | zero =>
    simp only [walkRev]
    have h0 : (Fin.snoc s p : Fin 1 → Fin R.deg) 0 = p := by
      have : (0 : Fin 1) = Fin.last 0 := rfl
      rw [this, Fin.snoc_last]
    rw [h0]
    refine Prod.ext rfl ?_
    dsimp only
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h0' : (0 : Fin 1) = Fin.last 0 := rfl
    rw [Fin.cons_zero, h0', Fin.snoc_last]
  | succ k ih =>
    have h0 : (Fin.snoc s p : Fin (k + 2) → Fin R.deg) 0 = s 0 := by
      have : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [this, Fin.snoc_castSucc]
    have htail : Fin.tail (Fin.snoc s p : Fin (k + 2) → Fin R.deg) = Fin.snoc (Fin.tail s) p := by
      funext i
      simp only [Fin.tail]
      refine Fin.lastCases ?_ ?_ i
      · have h1 : (Fin.last k).succ = Fin.last (k + 1) := rfl
        rw [h1, Fin.snoc_last, Fin.snoc_last]
      · intro j
        have h1 : j.castSucc.succ = j.succ.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
    conv_lhs => rw [walkRev]
    dsimp only
    rw [h0, htail, ih]
    conv_rhs => rw [walkRev]
    dsimp only
    refine Prod.ext rfl ?_
    dsimp only
    funext i
    refine Fin.lastCases ?_ ?_ i
    · have hlast : Fin.last (k + 1) = (Fin.last k).succ := rfl
      rw [Fin.snoc_last, hlast, Fin.cons_succ, Fin.snoc_last]
    · intro j
      rw [Fin.snoc_castSucc]
      refine Fin.cases ?_ ?_ j
      · have h0' : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
        rw [h0', Fin.cons_zero, Fin.cons_zero]
      · intro m
        have hm : m.succ.castSucc = m.castSucc.succ := rfl
        rw [hm, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

private lemma walkRev_involutive (R : RegCSP) (k : ℕ) :
    Function.Involutive (walkRev R k) := by
  induction k with
  | zero =>
    intro ⟨v, s⟩
    refine Prod.ext rfl ?_
    funext i; exact i.elim0
  | succ k ih =>
    intro ⟨v, s⟩
    conv_lhs => arg 3; simp only [walkRev]
    rw [walkRev_snoc, ih]
    simp only [R.toRotMap.rot_rot]
    exact Prod.ext rfl (Fin.cons_self_tail s)

private def walkRevEquiv (R : RegCSP) (k : ℕ) :
    (Fin R.numVars × (Fin k → Fin R.deg)) ≃ (Fin R.numVars × (Fin k → Fin R.deg)) where
  toFun := walkRev R k
  invFun := walkRev R k
  left_inv := walkRev_involutive R k
  right_inv := walkRev_involutive R k

private lemma walkEndFin_walkRev (R : RegCSP) (k : ℕ) (v : Fin R.numVars)
    (s : Fin k → Fin R.deg) :
    walkEndFin R (walkRev R k (v, s)).1 (walkRev R k (v, s)).2 = v := by
  rw [← walkRev_fst, walkRev_involutive]

private lemma walkMatrix_pow_mulVec (R : RegCSP) (f : Fin R.numVars → ℝ)
    (u : Fin R.numVars) (k : ℕ) :
    ((walkMatrix R ^ k) *ᵥ f) u =
      (1 / (R.deg : ℝ) ^ k) * ∑ s : Fin k → Fin R.deg, f (walkEndFin R u s) := by
  induction k generalizing u with
  | zero =>
    simp [walkEndFin, walkVertFin]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hM : (walkMatrix R *ᵥ ((walkMatrix R ^ k) *ᵥ f)) u =
        (1 / (R.deg : ℝ)) *
          ∑ p : Fin R.deg, ((walkMatrix R ^ k) *ᵥ f) (R.toRotMap.rot (u, p)).1 := by
      unfold walkMatrix
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RotationMap.adjMatrix_mulVec_apply]
    rw [hM]
    simp_rw [ih]
    rw [← Finset.mul_sum, ← mul_assoc]
    have hcoeff : (1 / (R.deg : ℝ)) * (1 / (R.deg : ℝ) ^ k) = 1 / (R.deg : ℝ) ^ (k + 1) := by
      rw [pow_succ']; ring
    rw [hcoeff]
    congr 1
    rw [← Fintype.sum_prod_type',
      ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => Fin R.deg)]
    refine Finset.sum_congr rfl fun ps _ => ?_
    simp only [Fin.consEquiv_apply, walkEndFin_cons]

private lemma walk_single_marginal (R : RegCSP) (t : ℕ) (i : Fin t)
    (Φ : Fin R.numVars → (Fin R.numVars × Fin R.deg) → Fin R.numVars → ℝ) :
    ∑ w : Fin R.numVars × (Fin t → Fin R.deg),
        Φ w.1 (walkVertFin R w.1 w.2 i.val (Nat.le_of_lt i.isLt), w.2 i)
          (walkEndFin R w.1 w.2) =
      ∑ e : Fin R.numVars × Fin R.deg,
        ∑ back : Fin i.val → Fin R.deg,
          ∑ fwd : Fin (t - 1 - i.val) → Fin R.deg,
            Φ (walkEndFin R e.1 back) e (walkEndFin R (R.toRotMap.rot e).1 fwd) := by
  obtain ⟨a, ha⟩ := i
  generalize hb : t - 1 - a = b
  have ht : a + (b + 1) = t := by omega
  subst ht
  dsimp only
  let e1 : (Fin R.numVars × (Fin (a + (b + 1)) → Fin R.deg)) ≃
      (Fin R.numVars × (Fin a → Fin R.deg)) × (Fin (b + 1) → Fin R.deg) :=
    ((Equiv.refl _).prodCongr (finAppendEquiv (Fin R.deg) a (b + 1)).symm).trans
      (Equiv.prodAssoc _ _ _).symm
  let e2 : ((Fin R.numVars × (Fin a → Fin R.deg)) × (Fin (b + 1) → Fin R.deg)) ≃
      (Fin R.numVars × (Fin a → Fin R.deg)) × (Fin R.deg × (Fin b → Fin R.deg)) :=
    (walkRevEquiv R a).prodCongr (Fin.consEquiv fun _ : Fin (b + 1) => Fin R.deg).symm
  let e3 : ((Fin R.numVars × (Fin a → Fin R.deg)) × (Fin R.deg × (Fin b → Fin R.deg))) ≃
      (Fin R.numVars × Fin R.deg) × (Fin a → Fin R.deg) × (Fin b → Fin R.deg) :=
    { toFun := fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))
      invFun := fun y => ((y.1.1, y.2.1), (y.1.2, y.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqv := (e1.trans e2).trans e3
  rw [← Equiv.sum_comp eqv.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun back _ => Finset.sum_congr rfl fun fwd _ => ?_
  have hsymm : eqv.symm (e, back, fwd) =
      ((walkRev R a (e.1, back)).1,
        Fin.addCases (walkRev R a (e.1, back)).2 (Fin.cons e.2 fwd)) := rfl
  rw [hsymm]
  dsimp only
  have hv0 : (walkRev R a (e.1, back)).1 = walkEndFin R e.1 back := walkRev_fst R a e.1 back
  have hvi : walkVertFin R (walkRev R a (e.1, back)).1
      (Fin.addCases (walkRev R a (e.1, back)).2 (Fin.cons e.2 fwd)) a
      (Nat.le_of_lt ha) = e.1 := by
    rw [walkVertFin_addCases_left R _ _ _ a le_rfl]
    exact walkEndFin_walkRev R a e.1 back
  have hpi : Fin.addCases (walkRev R a (e.1, back)).2 (Fin.cons e.2 fwd) ⟨a, ha⟩ = e.2 := by
    have hidx : (⟨a, ha⟩ : Fin (a + (b + 1))) = Fin.natAdd a (0 : Fin (b + 1)) := by
      ext; simp
    rw [hidx, Fin.addCases_right, Fin.cons_zero]
  have hvt : walkEndFin R (walkRev R a (e.1, back)).1
      (Fin.addCases (walkRev R a (e.1, back)).2 (Fin.cons e.2 fwd)) =
      walkEndFin R (R.toRotMap.rot e).1 fwd := by
    rw [walkEndFin_addCases, walkEndFin_walkRev, walkEndFin_cons]
  rw [hvi, hpi, hvt, hv0]

private lemma walk_pair_marginal (R : RegCSP) (t : ℕ) (i j : Fin t) (hij : i.val < j.val)
    (F : Finset (Fin R.numVars × Fin R.deg))
    (hFsym : ∀ e, e ∈ F ↔ R.toRotMap.rot e ∈ F) :
    let g : Fin R.numVars → ℝ := fun u =>
      ((Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F).card : ℝ) / (R.deg : ℝ)
    ((Finset.univ.filter fun w : Fin R.numVars × (Fin t → Fin R.deg) =>
        (walkVertFin R w.1 w.2 i.val (Nat.le_of_lt i.isLt), w.2 i) ∈ F ∧
        (walkVertFin R w.1 w.2 j.val (Nat.le_of_lt j.isLt), w.2 j) ∈ F).card : ℝ) =
      (R.deg : ℝ) ^ t * (g ⬝ᵥ ((walkMatrix R ^ (j.val - 1 - i.val)) *ᵥ g)) := by
  classical
  obtain ⟨a, ha⟩ := i
  obtain ⟨jval, hj⟩ := j
  dsimp only at hij ⊢
  generalize hk : jval - 1 - a = k
  generalize hc : t - 1 - jval = c
  have hj_eq : a + 1 + k = jval := by omega
  have ht_eq : a + ((k + (c + 1)) + 1) = t := by omega
  subst hj_eq
  subst ht_eq
  set g : Fin R.numVars → ℝ := fun u =>
    ((Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F).card : ℝ) / (R.deg : ℝ)
  -- Construct the bijection splitting a walk at positions `a` and `a + 1 + k`.
  let eSplit : (Fin (a + ((k + (c + 1)) + 1)) → Fin R.deg) ≃
      (Fin a → Fin R.deg) × Fin R.deg × (Fin k → Fin R.deg) × Fin R.deg × (Fin c → Fin R.deg) :=
    (finAppendEquiv (Fin R.deg) a ((k + (c + 1)) + 1)).symm.trans
      ((Equiv.refl _).prodCongr
        ((Fin.consEquiv fun _ : Fin ((k + (c + 1)) + 1) => Fin R.deg).symm.trans
        ((Equiv.refl _).prodCongr
          ((finAppendEquiv (Fin R.deg) k (c + 1)).symm.trans
          ((Equiv.refl _).prodCongr
            (Fin.consEquiv fun _ : Fin (c + 1) => Fin R.deg).symm)))))
  let eWalk : (Fin R.numVars × (Fin (a + ((k + (c + 1)) + 1)) → Fin R.deg)) ≃
      ((Fin R.numVars × Fin R.deg) × (Fin k → Fin R.deg) × Fin R.deg) ×
      ((Fin a → Fin R.deg) × (Fin c → Fin R.deg)) :=
    { toFun := fun ⟨v0, s⟩ =>
        let ⟨sL, pi, mid, pj, tail⟩ := eSplit s
        let ⟨va, back⟩ := walkRev R a (v0, sL)
        let uq := R.toRotMap.rot (va, pi)
        ((uq, mid, pj), (back, tail))
      invFun := fun ⟨⟨uq, mid, pj⟩, ⟨back, tail⟩⟩ =>
        let vp := R.toRotMap.rot uq
        let ⟨v0, sL⟩ := walkRev R a (vp.1, back)
        (v0, eSplit.symm (sL, vp.2, mid, pj, tail))
      left_inv := fun ⟨v0, s⟩ => by
        dsimp only
        have hinv := walkRev_involutive R a (v0, (eSplit s).1)
        simp only [R.toRotMap.rot_rot, hinv, Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨uq, mid, pj⟩, ⟨back, tail⟩⟩ => by
        dsimp only
        have hinv := walkRev_involutive R a ((R.toRotMap.rot uq).1, back)
        simp only [Equiv.apply_symm_apply, hinv, R.toRotMap.rot_rot] }
  rw [Finset.card_filter, Nat.cast_sum, ← Equiv.sum_comp eWalk.symm]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  -- Evaluate the predicate on `eWalk.symm ((uq, mid, pj), (back, tail))`.
  have heval : ∀ (u : Fin R.numVars) (q : Fin R.deg) (mid : Fin k → Fin R.deg) (pj : Fin R.deg)
      (back : Fin a → Fin R.deg) (tail : Fin c → Fin R.deg),
      let w := eWalk.symm (((u, q), mid, pj), (back, tail))
      ((walkVertFin R w.1 w.2 a (Nat.le_of_lt ha), w.2 ⟨a, ha⟩) ∈ F ∧
       (walkVertFin R w.1 w.2 (a + 1 + k) (Nat.le_of_lt hj), w.2 ⟨a + 1 + k, hj⟩) ∈ F) ↔
      ((u, q) ∈ F ∧ (walkEndFin R u mid, pj) ∈ F) := by
    intro u q mid pj back tail
    set vp := R.toRotMap.rot (u, q)
    set rev := walkRev R a (vp.1, back)
    let s1 : Fin (c + 1) → Fin R.deg := Fin.cons pj tail
    let s2 : Fin (k + (c + 1)) → Fin R.deg := Fin.addCases mid s1
    let s3 : Fin ((k + (c + 1)) + 1) → Fin R.deg := Fin.cons vp.2 s2
    let sAll : Fin (a + ((k + (c + 1)) + 1)) → Fin R.deg := Fin.addCases rev.2 s3
    have hw_eq : eWalk.symm (((u, q), mid, pj), (back, tail)) = (rev.1, sAll) := rfl
    dsimp only
    rw [hw_eq]
    dsimp only
    have hva : walkVertFin R rev.1 sAll a (Nat.le_of_lt ha) = vp.1 := by
      dsimp only [sAll]
      rw [walkVertFin_addCases_left R _ _ _ a le_rfl]
      exact walkEndFin_walkRev R a vp.1 back
    have hpa : sAll ⟨a, ha⟩ = vp.2 := by
      dsimp only [sAll, s3]
      have hidx : (⟨a, ha⟩ : Fin (a + ((k + (c + 1)) + 1))) =
          Fin.natAdd a (0 : Fin ((k + (c + 1)) + 1)) := by ext; simp
      rw [hidx, Fin.addCases_right, Fin.cons_zero]
    have hstep1 : walkVertFin R rev.1 sAll (a + 1) (by omega) = u := by
      have hstep : walkVertFin R rev.1 sAll (a + 1) (by omega) =
          (R.toRotMap.rot (walkVertFin R rev.1 sAll a (Nat.le_of_lt ha), sAll ⟨a, ha⟩)).1 := rfl
      rw [hstep, hva, hpa]
      simp [vp, R.toRotMap.rot_rot]
    have hvj : walkVertFin R rev.1 sAll (a + 1 + k) (Nat.le_of_lt hj) = walkEndFin R u mid := by
      have hmid_step : ∀ m (hm : m ≤ k),
          walkVertFin R rev.1 sAll (a + 1 + m) (by omega) = walkVertFin R u mid m hm := by
        intro m hm
        induction m with
        | zero => exact hstep1
        | succ m ihm =>
          have h1 : walkVertFin R rev.1 sAll (a + 1 + (m + 1)) (by omega) =
              (R.toRotMap.rot (walkVertFin R rev.1 sAll (a + 1 + m) (by omega),
                sAll ⟨a + 1 + m, by omega⟩)).1 := rfl
          rw [h1, ihm (Nat.le_of_succ_le hm)]
          have hs_eq : sAll ⟨a + 1 + m, by omega⟩ = mid ⟨m, hm⟩ := by
            dsimp only [sAll, s3, s2]
            have hidx1 : (⟨a + 1 + m, by omega⟩ : Fin (a + ((k + (c + 1)) + 1))) =
                Fin.natAdd a (⟨m, by omega⟩ : Fin (k + (c + 1))).succ := by
              ext; simp; omega
            rw [hidx1, Fin.addCases_right, Fin.cons_succ]
            have hidx2 : (⟨m, by omega⟩ : Fin (k + (c + 1))) = Fin.castAdd (c + 1) ⟨m, hm⟩ := rfl
            rw [hidx2, Fin.addCases_left]
          rw [hs_eq]
          rfl
      exact hmid_step k le_rfl
    have hpj : sAll ⟨a + 1 + k, hj⟩ = pj := by
      dsimp only [sAll, s3, s2, s1]
      have hidx1 : (⟨a + 1 + k, hj⟩ : Fin (a + ((k + (c + 1)) + 1))) =
          Fin.natAdd a (Fin.natAdd k (0 : Fin (c + 1))).succ := by
        ext; simp; omega
      rw [hidx1, Fin.addCases_right, Fin.cons_succ, Fin.addCases_right, Fin.cons_zero]
    rw [hva, hpa, hvj, hpj]
    have hrot_iff : (vp.1, vp.2) ∈ F ↔ (u, q) ∈ F := by
      simpa [vp] using (hFsym (u, q)).symm
    exact and_congr_left' hrot_iff
  have hrew : ∀ u q mid pj back tail,
      (if (walkVertFin R (eWalk.symm (((u, q), mid, pj), (back, tail))).1
          (eWalk.symm (((u, q), mid, pj), (back, tail))).2 a (Nat.le_of_lt ha),
          (eWalk.symm (((u, q), mid, pj), (back, tail))).2 ⟨a, ha⟩) ∈ F ∧
          (walkVertFin R (eWalk.symm (((u, q), mid, pj), (back, tail))).1
          (eWalk.symm (((u, q), mid, pj), (back, tail))).2 (a + 1 + k) (Nat.le_of_lt hj),
          (eWalk.symm (((u, q), mid, pj), (back, tail))).2 ⟨a + 1 + k, hj⟩) ∈ F
        then (1 : ℝ) else 0) =
      (if (u, q) ∈ F then (1 : ℝ) else 0) *
        (if (walkEndFin R u mid, pj) ∈ F then (1 : ℝ) else 0) := by
    intro u q mid pj back tail
    rw [if_congr (heval u q mid pj back tail) rfl rfl]
    by_cases h1 : (u, q) ∈ F <;> by_cases h2 : (walkEndFin R u mid, pj) ∈ F <;> simp [h1, h2]
  simp_rw [hrew]
  -- Sum out `back` and `tail` (independent constants), then `q`, `pj`, `mid`, `u`.
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  have hd_pos : (0 : ℝ) < (R.deg : ℝ) := by exact_mod_cast R.deg_pos
  have hsum_q : ∀ u : Fin R.numVars,
      ∑ q : Fin R.deg, (if (u, q) ∈ F then (1 : ℝ) else 0) = (R.deg : ℝ) * g u := by
    intro u
    unfold g
    rw [Finset.sum_boole, mul_div_cancel₀ _ (ne_of_gt hd_pos)]
  have hinner :
      ∑ u : Fin R.numVars, ∑ q : Fin R.deg, ∑ mid : Fin k → Fin R.deg, ∑ pj : Fin R.deg,
        (R.deg : ℝ) ^ a * ((R.deg : ℝ) ^ c *
          ((if (u, q) ∈ F then (1 : ℝ) else 0) * (if (walkEndFin R u mid, pj) ∈ F then 1 else 0))) =
      (R.deg : ℝ) ^ (a + ((k + (c + 1)) + 1)) * (g ⬝ᵥ ((walkMatrix R ^ k) *ᵥ g)) := by
    have h1 : ∀ (u : Fin R.numVars) (q : Fin R.deg) (mid : Fin k → Fin R.deg),
        ∑ pj : Fin R.deg, (R.deg : ℝ) ^ a * ((R.deg : ℝ) ^ c *
          ((if (u, q) ∈ F then (1 : ℝ) else 0) * (if (walkEndFin R u mid, pj) ∈ F then 1 else 0))) =
        (R.deg : ℝ) ^ a * (R.deg : ℝ) ^ c * (if (u, q) ∈ F then (1 : ℝ) else 0) *
          ((R.deg : ℝ) * g (walkEndFin R u mid)) := by
      intro u q mid
      rw [← hsum_q (walkEndFin R u mid), Finset.mul_sum]
      refine Finset.sum_congr rfl fun pj _ => by ring
    have h2 : ∀ u q,
        ∑ mid : Fin k → Fin R.deg,
          (R.deg : ℝ) ^ a * (R.deg : ℝ) ^ c * (if (u, q) ∈ F then (1 : ℝ) else 0) *
            ((R.deg : ℝ) * g (walkEndFin R u mid)) =
        (R.deg : ℝ) ^ a * (R.deg : ℝ) ^ c * (R.deg : ℝ) * (R.deg : ℝ) ^ k *
          ((walkMatrix R ^ k) *ᵥ g) u * (if (u, q) ∈ F then (1 : ℝ) else 0) := by
      intro u q
      have hmid : ∑ mid : Fin k → Fin R.deg, g (walkEndFin R u mid) =
          (R.deg : ℝ) ^ k * ((walkMatrix R ^ k) *ᵥ g) u := by
        rw [walkMatrix_pow_mulVec, ← mul_assoc,
          mul_one_div_cancel (pow_ne_zero k (ne_of_gt hd_pos)), one_mul]
      calc _ = ((R.deg : ℝ) ^ a * (R.deg : ℝ) ^ c * (if (u, q) ∈ F then (1 : ℝ) else 0) *
              (R.deg : ℝ)) * ∑ mid : Fin k → Fin R.deg, g (walkEndFin R u mid) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mid _ => by ring
        _ = _ := by rw [hmid]; ring
    have h3 : ∀ u,
        ∑ q : Fin R.deg,
          (R.deg : ℝ) ^ a * (R.deg : ℝ) ^ c * (R.deg : ℝ) * (R.deg : ℝ) ^ k *
            ((walkMatrix R ^ k) *ᵥ g) u * (if (u, q) ∈ F then (1 : ℝ) else 0) =
        (R.deg : ℝ) ^ (a + ((k + (c + 1)) + 1)) * (g u * ((walkMatrix R ^ k) *ᵥ g) u) := by
      intro u
      rw [← Finset.mul_sum, hsum_q u]
      have hpow : (R.deg : ℝ) ^ (a + ((k + (c + 1)) + 1)) =
          (R.deg : ℝ) ^ a * (R.deg : ℝ) ^ c * (R.deg : ℝ) * (R.deg : ℝ) * (R.deg : ℝ) ^ k := by
        simp only [pow_add, pow_one]; ring
      rw [hpow]; ring
    simp_rw [h1, h2, h3, ← Finset.mul_sum]
    rfl
  exact hinner

private lemma paley_zygmund_finset {Ω : Type*} [Fintype Ω] (Z : Ω → ℝ) (hZ : ∀ w, 0 ≤ Z w) :
    (∑ w, Z w) ^ 2 ≤
      (∑ w, Z w ^ 2) * ((Finset.univ.filter fun w => 0 < Z w).card : ℝ) := by
  classical
  set S := Finset.univ.filter fun w => 0 < Z w
  have hsum : ∑ w, Z w = ∑ w ∈ S, Z w * 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun w _ => (mul_one _).symm
    · intro w _ hnot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      linarith [hZ w]
  rw [hsum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S Z (fun _ => (1 : ℝ))
  have hS_sq : ∑ w ∈ S, Z w ^ 2 ≤ ∑ w, Z w ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg (Z w)
  have hcard : ∑ _w ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
  rw [hcard] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_right hS_sq (Nat.cast_nonneg _))

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos, geom_sum_mul_neg]
  have : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

private lemma powerCSP_unsatCount_eq_card (E : ExpanderFamily) (G : RawCSP16) (t : ℕ)
    (A : ℕ → Fin (ballCap E t) → Fin 16) :
    (powerCSP E G t).unsatCount A =
      (Finset.univ.filter fun
        w : Fin (preprocess E G).numVars × (Fin t → Fin (preprocess E G).deg) =>
        !(walkEdge (preprocess E G) (ballCap E t) (ballCap_pos E t) t w.1 w.2).sat A).card := by
  classical
  set R := preprocess E G
  set P : PoweredEdge (ballCap E t) t → Bool := fun e => !e.sat A
  have hfilter : ((powerCSP E G t).edges.filter P).length =
      ∑ v0 : Fin R.numVars,
        ((allFinFuncs R.deg t).filter fun s =>
          P (walkEdge R (ballCap E t) (ballCap_pos E t) t v0 s)).length := by
    change (((List.finRange R.numVars).flatMap fun v0 =>
      (allFinFuncs R.deg t).map fun s =>
        walkEdge R (ballCap E t) (ballCap_pos E t) t v0 s).filter P).length = _
    rw [List.filter_flatMap, List.length_flatMap]
    have hmap : ∀ l : List (Fin R.numVars),
        (l.map fun v0 => (((allFinFuncs R.deg t).map fun s =>
          walkEdge R (ballCap E t) (ballCap_pos E t) t v0 s).filter P).length).sum =
        (l.map fun v0 => ((allFinFuncs R.deg t).filter fun s =>
          P (walkEdge R (ballCap E t) (ballCap_pos E t) t v0 s)).length).sum := by
      intro l
      congr 1
      refine List.map_congr_left fun v0 _ => ?_
      rw [List.filter_map, List.length_map]
      rfl
    rw [hmap, ← List.sum_toFinset _ (List.nodup_finRange R.numVars)]
    congr 1; ext v0; simp
  -- Rewrite each inner list filter length as a `Finset` card.
  have hinner : ∀ v0 : Fin R.numVars,
      ((allFinFuncs R.deg t).filter fun s =>
        P (walkEdge R (ballCap E t) (ballCap_pos E t) t v0 s)).length =
      (Finset.univ.filter fun s : Fin t → Fin R.deg =>
        P (walkEdge R (ballCap E t) (ballCap_pos E t) t v0 s) = true).card := by
    intro v0
    rw [← List.toFinset_card_of_nodup ((allFinFuncs_nodup R.deg t).filter _)]
    congr 1
    ext s
    simp [mem_allFinFuncs]
  unfold PoweredCSP.unsatCount
  change ((powerCSP E G t).edges.filter P).length = _
  rw [hfilter]
  simp_rw [hinner]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v0 _ => ?_
  rw [Finset.card_filter]

/-- **Walk-check graph powering gap amplification bound.** For any `ExpanderFamily` `E`,
well-formed nonempty `RawCSP16` instance `G`, walk length `t ≥ ampMinT`, and `0 ≤ δ`, if `G` is at
least `δ`-unsatisfiable, then `powerCSP E G t` (whose `walkEdge` constraints check all `t` edges
along each walk against radius-`t` neighborhood labels) is at least
`min ampCap (ampConst E * (Nat.sqrt t : ℚ) * δ)`-unsatisfiable.

This proves a self-contained walk-check variant of Dinur's gap amplification lemma sufficient for
`pcp_theorem`; it does not prove `dinur_graph_powering`. -/
theorem powerCSP_sound (E : ExpanderFamily) (G : RawCSP16) (t : ℕ) (δ : ℚ)
    (hG : G.WellFormed) (hm : 0 < G.edges.length) (ht : ampMinT ≤ t) (hδ : 0 ≤ δ)
    (hunsat : G.UnsatAtLeast δ) :
    (powerCSP E G t).UnsatAtLeast (min ampCap (ampConst E * (Nat.sqrt t : ℚ) * δ)) := by
  classical
  intro A
  set R := preprocessValid E G hG hm
  have hpre_eq : preprocess E G = R := preprocess_eq_valid E G hG hm
  have hNpos : 0 < R.numVars := R.numVars_pos
  have : Nonempty (Fin R.numVars) := ⟨⟨0, hNpos⟩⟩
  have hNposR : (0 : ℝ) < (R.numVars : ℝ) := by exact_mod_cast hNpos
  have hdposR : (0 : ℝ) < (R.deg : ℝ) := by exact_mod_cast R.deg_pos
  have hNd_pos : (0 : ℝ) < (R.numVars : ℝ) * (R.deg : ℝ) ^ t := by positivity
  obtain ⟨Mbase, hM_eq, hM_T, hM_row, hMbase_nn, hMbase_row, hM_sp⟩ :=
    preprocessValid_walkMatrix_decomp E G hG hm
  set M := walkMatrix R
  -- Local-view opinion of vertex `w` about vertex `u`.
  let opinion : Fin R.numVars → Fin R.numVars → Fin 16 :=
    fun w u => A w.val (ballPos R (ballCap E t) (ballCap_pos E t) w.val t u.val)
  -- Window parameters: midpoint `r = t / 2`, window width `L = Nat.sqrt t / 64`.
  set r : ℕ := t / 2
  set L : ℕ := Nat.sqrt t / 64
  have ht_ge : 4096 ≤ t := ht
  have hsqrt_ge : 64 ≤ Nat.sqrt t := Nat.le_sqrt.mpr (by omega)
  have hL_pos : 1 ≤ L := by omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hsqrt_le : Nat.sqrt t ≤ 128 * L := by omega
  have hL_sq_t : 4096 * L ^ 2 ≤ t := by
    have h1 : 64 * L ≤ Nat.sqrt t := by omega
    have h2 : (Nat.sqrt t) ^ 2 ≤ t := by simpa [sq] using Nat.sqrt_le t
    nlinarith
  have hL_sq_r : 2048 * L ^ 2 ≤ r := by omega
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have hrL_le_t : r + L ≤ t := by omega
  have h1024 : 1024 * L ^ 2 ≤ r - L + 1 := by omega
  -- Plurality assignment `σFin` over `r`-step lazy walks.
  let indOp : Fin R.numVars → Fin 16 → Fin R.numVars → ℝ :=
    fun u c w => if opinion w u = c then 1 else 0
  have hplurality : ∀ u : Fin R.numVars, ∃ cStar : Fin 16,
      (1 / 16 : ℝ) ≤ ((M ^ r) *ᵥ indOp u cStar) u := by
    intro u
    have hne : (Finset.univ : Finset (Fin 16)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨cStar, _, hcMax⟩ :=
      Finset.exists_max_image Finset.univ (fun c : Fin 16 => ((M ^ r) *ᵥ indOp u c) u) hne
    refine ⟨cStar, ?_⟩
    have hsum_ind : (∑ c : Fin 16, indOp u c) = (1 : Fin R.numVars → ℝ) := by
      funext w
      simp [indOp]
    have hsum_one : ∑ c : Fin 16, ((M ^ r) *ᵥ indOp u c) u = 1 := by
      have hlin : (∑ c : Fin 16, ((M ^ r) *ᵥ indOp u c)) =
          (M ^ r) *ᵥ (∑ c : Fin 16, indOp u c) := by
        ext v
        simp only [Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
      have h1 := congrFun hlin u
      rw [Finset.sum_apply] at h1
      rw [h1, hsum_ind, matrix_pow_mulVec_one hM_row r]
      rfl
    have hsum_le : ∑ c : Fin 16, ((M ^ r) *ᵥ indOp u c) u ≤
        ∑ _c : Fin 16, ((M ^ r) *ᵥ indOp u cStar) u :=
      Finset.sum_le_sum fun c _ => hcMax c (Finset.mem_univ c)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    push_cast at hsum_le
    linarith
  choose σFin hσFin using hplurality
  let σ : ℕ → Fin 16 := fun v => if hv : v < R.numVars then σFin ⟨v, hv⟩ else 0
  -- Violated half-edges `F` under `σ`, and preprocessing soundness lower bound on `μ`.
  set F : Finset (Fin R.numVars × Fin R.deg) :=
    Finset.univ.filter fun e =>
      !(R.pred e.1.val e.2.val (σ e.1.val) (σ (R.rot e.1.val e.2.val).1))
  have hFsym : ∀ e : Fin R.numVars × Fin R.deg, e ∈ F ↔ R.toRotMap.rot e ∈ F := by
    intro ⟨u, p⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, RegCSP.toRotMap]
    have hinv := R.rot_inv u.val p.val u.isLt p.isLt
    have hsym := R.pred_symm u.val p.val (σ u.val) (σ (R.rot u.val p.val).1) u.isLt p.isLt
    rw [hinv, hsym]
  set μ : ℝ := (F.card : ℝ) / ((R.numVars : ℝ) * (R.deg : ℝ))
  have hμ_nn : 0 ≤ μ := by positivity
  have hμ_ge : (preSoundConst E : ℝ) * (δ : ℝ) ≤ μ := by
    obtain ⟨σG, hσG⟩ := preprocess_sound E G hG hm σ
    have h1 : preSoundConst E * δ ≤ (preprocess E G).unsatFrac σ :=
      le_trans (mul_le_mul_of_nonneg_left (hunsat σG) (le_of_lt (preSoundConst_pos E))) hσG
    rw [hpre_eq] at h1
    have h1R : (preSoundConst E : ℝ) * (δ : ℝ) ≤ (R.unsatFrac σ : ℝ) := by exact_mod_cast h1
    have hfrac_eq : (R.unsatFrac σ : ℝ) = μ := by
      unfold RegCSP.unsatFrac RegCSP.unsatHalfEdges μ
      push_cast
      rfl
    rwa [hfrac_eq] at h1R
  -- Define step indicators `X`, `Y` and window sum `Z` over `idx : Fin L`.
  let stepOf : Fin L → Fin t := fun idx => ⟨r + idx.val, by have := idx.isLt; omega⟩
  let X : Fin L → (Fin R.numVars × (Fin t → Fin R.deg)) → ℝ := fun idx w =>
    let vi := walkVertFin R w.1 w.2 (r + idx.val) (by have := idx.isLt; omega)
    let vi1 := walkVertFin R w.1 w.2 (r + idx.val + 1) (by have := idx.isLt; omega)
    if (vi, w.2 (stepOf idx)) ∈ F ∧ opinion w.1 vi = σFin vi ∧
        opinion (walkEndFin R w.1 w.2) vi1 = σFin vi1 then 1 else 0
  let Y : Fin L → (Fin R.numVars × (Fin t → Fin R.deg)) → ℝ := fun idx w =>
    let vi := walkVertFin R w.1 w.2 (r + idx.val) (by have := idx.isLt; omega)
    if (vi, w.2 (stepOf idx)) ∈ F then 1 else 0
  let Z : (Fin R.numVars × (Fin t → Fin R.deg)) → ℝ := fun w => ∑ idx : Fin L, X idx w
  have hX_nn : ∀ idx w, 0 ≤ X idx w := fun idx w => by
    dsimp only [X]; split_ifs <;> norm_num
  have hX_le_Y : ∀ idx w, X idx w ≤ Y idx w := fun idx w => by
    dsimp only [X, Y]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · norm_num
    · exact le_rfl
  have hZ_nn : ∀ w, 0 ≤ Z w := fun w => Finset.sum_nonneg fun idx _ => hX_nn idx w
  -- Step 1: Any walk with `0 < Z w` violates its powered edge under `A`.
  have hZ_unsat : ((Finset.univ.filter fun w => 0 < Z w).card : ℝ) ≤
      ((powerCSP E G t).unsatCount A : ℝ) := by
    suffices hnat : (Finset.univ.filter fun w => 0 < Z w).card ≤ (powerCSP E G t).unsatCount A by
      exact_mod_cast hnat
    rw [powerCSP_unsatCount_eq_card]
    have hcard_eq : (Finset.univ.filter fun
          w : Fin (preprocess E G).numVars × (Fin t → Fin (preprocess E G).deg) =>
          !(walkEdge (preprocess E G) (ballCap E t) (ballCap_pos E t) t w.1 w.2).sat A).card =
        (Finset.univ.filter fun w : Fin R.numVars × (Fin t → Fin R.deg) =>
          !(walkEdge R (ballCap E t) (ballCap_pos E t) t w.1 w.2).sat A).card := by
      generalize hpre_gen : preprocess E G = R' at hpre_eq ⊢
      subst hpre_eq
      rfl
    rw [hcard_eq]
    refine Finset.card_le_card fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hex : ∃ idx : Fin L, 0 < X idx w := by
      by_contra hall
      push Not at hall
      have hzero : Z w ≤ 0 := Finset.sum_nonpos fun idx _ => hall idx
      linarith
    obtain ⟨idx, hidx⟩ := hex
    have hri_le : r + idx.val ≤ t := by have := idx.isLt; omega
    have hri1_le : r + idx.val + 1 ≤ t := by have := idx.isLt; omega
    have hcond : (walkVertFin R w.1 w.2 (r + idx.val) hri_le, w.2 (stepOf idx)) ∈ F ∧
        opinion w.1 (walkVertFin R w.1 w.2 (r + idx.val) hri_le) =
          σFin (walkVertFin R w.1 w.2 (r + idx.val) hri_le) ∧
        opinion (walkEndFin R w.1 w.2) (walkVertFin R w.1 w.2 (r + idx.val + 1) hri1_le) =
          σFin (walkVertFin R w.1 w.2 (r + idx.val + 1) hri1_le) := by
      dsimp only [X] at hidx
      split_ifs at hidx with hc
      · exact hc
      · linarith
    set vi := walkVertFin R w.1 w.2 (r + idx.val) hri_le
    set vi1 := walkVertFin R w.1 w.2 (r + idx.val + 1) hri1_le
    have hvi1_eq : vi1.val = (R.rot vi.val (w.2 (stepOf idx)).val).1 := rfl
    have hF_mem : !(R.pred vi.val (w.2 (stepOf idx)).val (σ vi.val)
        (σ (R.rot vi.val (w.2 (stepOf idx)).val).1)) = true :=
      (Finset.mem_filter.mp hcond.1).2
    have hσ1 : σ vi.val = σFin vi := by simp [σ, vi.isLt]
    have hσ2 : σ (R.rot vi.val (w.2 (stepOf idx)).val).1 = σFin vi1 := by
      rw [← hvi1_eq]; simp [σ, vi1.isLt]
    rw [hσ1, hσ2, ← hcond.2.1, ← hcond.2.2] at hF_mem
    have hpred_false : R.pred vi.val (w.2 (stepOf idx)).val (opinion w.1 vi)
        (opinion (walkEndFin R w.1 w.2) vi1) = false := by
      simpa using hF_mem
    -- Show `walkEdge ... sat A = false` because check `stepOf idx` fails.
    suffices hsat_false : (walkEdge R (ballCap E t) (ballCap_pos E t) t w.1 w.2).sat A = false by
      simp [hsat_false]
    unfold PoweredEdge.sat
    rw [List.all_eq_false]
    refine ⟨stepOf idx, List.mem_finRange (stepOf idx), ?_⟩
    rw [Bool.not_eq_true]
    have hv0_val : walkVert R w.1.val w.2 (r + idx.val) hri_le = vi.val :=
      (walkVertFin_val R w.1 w.2 (r + idx.val) hri_le).symm
    have hv1_val : walkVert R w.1.val w.2 (r + idx.val + 1) hri1_le = vi1.val :=
      (walkVertFin_val R w.1 w.2 (r + idx.val + 1) hri1_le).symm
    have hvt_val : walkVert R w.1.val w.2 t le_rfl = (walkEndFin R w.1 w.2).val :=
      (walkVertFin_val R w.1 w.2 t le_rfl).symm
    change R.pred (walkVert R w.1.val w.2 (r + idx.val) hri_le) (w.2 (stepOf idx)).val
      (A w.1.val (ballPos R (ballCap E t) (ballCap_pos E t) w.1.val t
        (walkVert R w.1.val w.2 (r + idx.val) hri_le)))
      (A (walkVert R w.1.val w.2 t le_rfl) (ballPos R (ballCap E t) (ballCap_pos E t)
        (walkVert R w.1.val w.2 t le_rfl) t
        (walkVert R w.1.val w.2 (r + idx.val + 1) hri1_le))) = false
    rw [hv0_val, hv1_val, hvt_val]
    exact hpred_false
  -- Step 2: First moment lower bound via `walk_single_marginal` and `lazyWalk_tv_le`.
  have hTV_bound : ∀ k : ℕ, r - L ≤ k → k ≤ r + L →
      ∀ u : Fin R.numVars, (1 / 32 : ℝ) ≤ ((M ^ k) *ᵥ indOp u (σFin u)) u := by
    intro k hk1 hk2 u
    have htv := lazyWalk_tv_le hM_eq hMbase_nn hMbase_row
      (f := indOp u (σFin u))
      (fun w => by dsimp only [indOp]; split_ifs <;> norm_num)
      (fun w => by dsimp only [indOp]; split_ifs <;> norm_num) u k r
    have hdiff : |(k : ℝ) - (r : ℝ)| ≤ (L : ℝ) := by
      rw [abs_le]
      constructor
      · have : (r : ℝ) - (L : ℝ) ≤ (k : ℝ) := by
          have : r ≤ k + L := by omega
          have hR : (r : ℝ) ≤ (k : ℝ) + (L : ℝ) := by exact_mod_cast this
          linarith
        linarith
      · have hR : (k : ℝ) ≤ (r : ℝ) + (L : ℝ) := by exact_mod_cast hk2
        linarith
    have hmin_ge : 1024 * L ^ 2 ≤ min k r + 1 := by
      have : r - L ≤ min k r := le_min hk1 (Nat.sub_le r L)
      omega
    have hsqrt_ge_32L : 32 * (L : ℝ) ≤ √(((min k r : ℕ) : ℝ) + 1) := by
      have hsq : (32 * (L : ℝ)) ^ 2 ≤ ((min k r : ℕ) : ℝ) + 1 := by
        have hR : ((1024 * L ^ 2 : ℕ) : ℝ) ≤ ((min k r + 1 : ℕ) : ℝ) := by exact_mod_cast hmin_ge
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
        linarith
      calc 32 * (L : ℝ) = √((32 * (L : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(((min k r : ℕ) : ℝ) + 1) := Real.sqrt_le_sqrt hsq
    have hdiv_le : |(k : ℝ) - (r : ℝ)| / √(((min k r : ℕ) : ℝ) + 1) ≤ (1 / 32 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc |(k : ℝ) - (r : ℝ)| ≤ (L : ℝ) := hdiff
        _ = (1 / 32 : ℝ) * (32 * (L : ℝ)) := by ring
        _ ≤ (1 / 32 : ℝ) * √(((min k r : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsqrt_ge_32L (by norm_num)
    have hlow := (abs_le.mp (le_trans htv hdiv_le)).1
    have hpl := hσFin u
    linarith
  have hX_sum_ge : ∀ idx : Fin L,
      ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((1 / 1024 : ℝ) * μ) ≤ ∑ w, X idx w := by
    intro idx
    let Φ : Fin R.numVars → (Fin R.numVars × Fin R.deg) → Fin R.numVars → ℝ :=
      fun v0 e vt =>
        if e ∈ F ∧ opinion v0 e.1 = σFin e.1 ∧
            opinion vt (R.toRotMap.rot e).1 = σFin (R.toRotMap.rot e).1
        then 1 else 0
    have hX_eq : ∀ w, X idx w =
        Φ w.1 (walkVertFin R w.1 w.2 (stepOf idx).val (Nat.le_of_lt (stepOf idx).isLt),
          w.2 (stepOf idx)) (walkEndFin R w.1 w.2) := fun w => rfl
    simp_rw [hX_eq]
    rw [walk_single_marginal R t (stepOf idx) Φ]
    have hfactor : ∀ e : Fin R.numVars × Fin R.deg,
        ∑ back : Fin (stepOf idx).val → Fin R.deg,
          ∑ fwd : Fin (t - 1 - (stepOf idx).val) → Fin R.deg,
            Φ (walkEndFin R e.1 back) e (walkEndFin R (R.toRotMap.rot e).1 fwd) =
        (if e ∈ F then (1 : ℝ) else 0) *
          ((R.deg : ℝ) ^ (stepOf idx).val * ((M ^ (stepOf idx).val) *ᵥ indOp e.1 (σFin e.1)) e.1) *
          ((R.deg : ℝ) ^ (t - 1 - (stepOf idx).val) *
            ((M ^ (t - 1 - (stepOf idx).val)) *ᵥ
              indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)) (R.toRotMap.rot e).1) := by
      intro e
      have hterm : ∀ (back : Fin (stepOf idx).val → Fin R.deg)
          (fwd : Fin (t - 1 - (stepOf idx).val) → Fin R.deg),
          Φ (walkEndFin R e.1 back) e (walkEndFin R (R.toRotMap.rot e).1 fwd) =
          (if e ∈ F then (1 : ℝ) else 0) *
            indOp e.1 (σFin e.1) (walkEndFin R e.1 back) *
            indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)
              (walkEndFin R (R.toRotMap.rot e).1 fwd) := by
        intro back fwd
        dsimp only [Φ, indOp]
        by_cases h1 : e ∈ F <;>
          by_cases h2 : opinion (walkEndFin R e.1 back) e.1 = σFin e.1 <;>
          by_cases h3 : opinion (walkEndFin R (R.toRotMap.rot e).1 fwd) (R.toRotMap.rot e).1 =
            σFin (R.toRotMap.rot e).1 <;>
          simp [h1, h2, h3]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hback : ∑ back : Fin (stepOf idx).val → Fin R.deg,
            indOp e.1 (σFin e.1) (walkEndFin R e.1 back) =
          (R.deg : ℝ) ^ (stepOf idx).val *
            ((M ^ (stepOf idx).val) *ᵥ indOp e.1 (σFin e.1)) e.1 := by
        rw [walkMatrix_pow_mulVec, ← mul_assoc,
          mul_one_div_cancel (pow_ne_zero _ (ne_of_gt hdposR)), one_mul]
      have hfwd : ∑ fwd : Fin (t - 1 - (stepOf idx).val) → Fin R.deg,
            indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)
              (walkEndFin R (R.toRotMap.rot e).1 fwd) =
          (R.deg : ℝ) ^ (t - 1 - (stepOf idx).val) *
            ((M ^ (t - 1 - (stepOf idx).val)) *ᵥ
              indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)) (R.toRotMap.rot e).1 := by
        rw [walkMatrix_pow_mulVec, ← mul_assoc,
          mul_one_div_cancel (pow_ne_zero _ (ne_of_gt hdposR)), one_mul]
      rw [← Finset.mul_sum, hback, hfwd]
    simp_rw [hfactor]
    have hi_lo : r - L ≤ (stepOf idx).val := by change r - L ≤ r + idx.val; omega
    have hi_hi : (stepOf idx).val ≤ r + L := by
      change r + idx.val ≤ r + L; have := idx.isLt; omega
    have hk2_lo : r - L ≤ t - 1 - (stepOf idx).val := by
      change r - L ≤ t - 1 - (r + idx.val); have := idx.isLt; omega
    have hk2_hi : t - 1 - (stepOf idx).val ≤ r + L := by
      change t - 1 - (r + idx.val) ≤ r + L; have := idx.isLt; omega
    have hpow_d : (R.deg : ℝ) ^ (stepOf idx).val * (R.deg : ℝ) ^ (t - 1 - (stepOf idx).val) =
        (R.deg : ℝ) ^ (t - 1) := by
      rw [← pow_add]
      congr 1
      change (r + idx.val) + (t - 1 - (r + idx.val)) = t - 1
      have := idx.isLt; omega
    have hper_e : ∀ e : Fin R.numVars × Fin R.deg,
        (if e ∈ F then (1 : ℝ) else 0) * ((R.deg : ℝ) ^ (t - 1) * (1 / 1024 : ℝ)) ≤
        (if e ∈ F then (1 : ℝ) else 0) *
          ((R.deg : ℝ) ^ (stepOf idx).val * ((M ^ (stepOf idx).val) *ᵥ indOp e.1 (σFin e.1)) e.1) *
          ((R.deg : ℝ) ^ (t - 1 - (stepOf idx).val) *
            ((M ^ (t - 1 - (stepOf idx).val)) *ᵥ
              indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)) (R.toRotMap.rot e).1) := by
      intro e
      have h1 := hTV_bound (stepOf idx).val hi_lo hi_hi e.1
      have h2 := hTV_bound (t - 1 - (stepOf idx).val) hk2_lo hk2_hi (R.toRotMap.rot e).1
      have hprod : (1 / 1024 : ℝ) ≤
          ((M ^ (stepOf idx).val) *ᵥ indOp e.1 (σFin e.1)) e.1 *
          ((M ^ (t - 1 - (stepOf idx).val)) *ᵥ
            indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)) (R.toRotMap.rot e).1 := by
        nlinarith
      have hrearr :
          (if e ∈ F then (1 : ℝ) else 0) *
            ((R.deg : ℝ) ^ (stepOf idx).val *
              ((M ^ (stepOf idx).val) *ᵥ indOp e.1 (σFin e.1)) e.1) *
            ((R.deg : ℝ) ^ (t - 1 - (stepOf idx).val) *
              ((M ^ (t - 1 - (stepOf idx).val)) *ᵥ
                indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1)) (R.toRotMap.rot e).1) =
          (if e ∈ F then (1 : ℝ) else 0) *
            ((R.deg : ℝ) ^ (t - 1) *
              (((M ^ (stepOf idx).val) *ᵥ indOp e.1 (σFin e.1)) e.1 *
                ((M ^ (t - 1 - (stepOf idx).val)) *ᵥ
                  indOp (R.toRotMap.rot e).1 (σFin (R.toRotMap.rot e).1))
                  (R.toRotMap.rot e).1)) := by
        rw [← hpow_d]; ring
      rw [hrearr]
      have hnn1 : 0 ≤ (if e ∈ F then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hnn2 : 0 ≤ (R.deg : ℝ) ^ (t - 1) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hnn2) hnn1
    calc ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((1 / 1024 : ℝ) * μ)
        = (F.card : ℝ) * ((R.deg : ℝ) ^ (t - 1) * (1 / 1024 : ℝ)) := by
          have ht_pow : (R.deg : ℝ) ^ t = (R.deg : ℝ) ^ (t - 1) * (R.deg : ℝ) := by
            conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
          have hNd_ne : (R.numVars : ℝ) * (R.deg : ℝ) ≠ 0 := by positivity
          unfold μ
          rw [ht_pow]
          calc ((R.numVars : ℝ) * ((R.deg : ℝ) ^ (t - 1) * (R.deg : ℝ))) *
                ((1 / 1024 : ℝ) * ((F.card : ℝ) / ((R.numVars : ℝ) * (R.deg : ℝ))))
              = (((R.numVars : ℝ) * (R.deg : ℝ)) *
                  ((F.card : ℝ) * ((R.deg : ℝ) ^ (t - 1) * (1 / 1024 : ℝ)))) /
                ((R.numVars : ℝ) * (R.deg : ℝ)) := by ring
            _ = (F.card : ℝ) * ((R.deg : ℝ) ^ (t - 1) * (1 / 1024 : ℝ)) :=
                mul_div_cancel_left₀ _ hNd_ne
      _ = ∑ e : Fin R.numVars × Fin R.deg,
            (if e ∈ F then (1 : ℝ) else 0) * ((R.deg : ℝ) ^ (t - 1) * (1 / 1024 : ℝ)) := by
          rw [← Finset.sum_mul, Finset.sum_boole]
          congr 1
          have hFu : (Finset.univ.filter fun e : Fin R.numVars × Fin R.deg => e ∈ F) = F := by
            ext e; simp
          rw [hFu]
      _ ≤ _ := Finset.sum_le_sum fun e _ => hper_e e
  have hZ_sum_ge : ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((1 / 1024 : ℝ) * (L : ℝ) * μ) ≤
      ∑ w, Z w := by
    have hswap : ∑ w, Z w = ∑ idx : Fin L, ∑ w, X idx w := Finset.sum_comm
    rw [hswap]
    calc ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((1 / 1024 : ℝ) * (L : ℝ) * μ)
        = ∑ _idx : Fin L, ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((1 / 1024 : ℝ) * μ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ idx : Fin L, ∑ w, X idx w := Finset.sum_le_sum fun idx _ => hX_sum_ge idx
  -- Step 3: Second moment upper bound via `walk_pair_marginal` and spectral mixing.
  set g : Fin R.numVars → ℝ := fun u =>
    ((Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F).card : ℝ) / (R.deg : ℝ)
  have hg0 : ∀ u, 0 ≤ g u := fun u => div_nonneg (Nat.cast_nonneg _) (le_of_lt hdposR)
  have hg1 : ∀ u, g u ≤ 1 := fun u => by
    unfold g
    rw [div_le_one hdposR]
    have hle : (Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F).card ≤ R.deg := by
      simpa [Fintype.card_fin] using
        Finset.card_le_univ (Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F)
    exact_mod_cast hle
  have hg_sum : ∑ u, g u = (R.numVars : ℝ) * μ := by
    have hcard_F : (F.card : ℝ) =
        ∑ u : Fin R.numVars, ((Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F).card : ℝ) := by
      have hnat : F.card =
          ∑ u : Fin R.numVars, (Finset.univ.filter fun p : Fin R.deg => (u, p) ∈ F).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rw [← he.2]; exact he.1
        · intro a ha b hb h
          simp only [Finset.mem_filter] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) h
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨(u, p), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
      exact_mod_cast hnat
    unfold g μ
    rw [← Finset.sum_div, ← hcard_F, mul_div_assoc', mul_div_mul_left _ _ (ne_of_gt hNposR)]
  have hY_diag : ∀ a : Fin L, ∑ w, Y a w * Y a w = (R.numVars : ℝ) * (R.deg : ℝ) ^ t * μ := by
    intro a
    have hsq : ∀ w, Y a w * Y a w = Y a w := fun w => by dsimp only [Y]; split_ifs <;> norm_num
    simp_rw [hsq]
    let Ψ : Fin R.numVars → (Fin R.numVars × Fin R.deg) → Fin R.numVars → ℝ :=
      fun _ e _ => if e ∈ F then 1 else 0
    have hY_eq : ∀ w, Y a w =
        Ψ w.1 (walkVertFin R w.1 w.2 (stepOf a).val (Nat.le_of_lt (stepOf a).isLt),
          w.2 (stepOf a)) (walkEndFin R w.1 w.2) := fun w => rfl
    simp_rw [hY_eq]
    rw [walk_single_marginal R t (stepOf a) Ψ]
    simp only [Ψ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_pow]
    rw [Finset.sum_boole]
    have hF_univ :
        (Finset.univ.filter fun e : Fin R.numVars × Fin R.deg => e ∈ F).card = F.card := by
      congr 1; ext e; simp
    rw [hF_univ]
    have hpow : (R.deg : ℝ) ^ (stepOf a).val * (R.deg : ℝ) ^ (t - 1 - (stepOf a).val) *
        (R.deg : ℝ) = (R.deg : ℝ) ^ t := by
      rw [← pow_add, ← pow_succ]
      congr 1
      change (r + a.val) + (t - 1 - (r + a.val)) + 1 = t
      have := a.isLt; omega
    have hNd_ne : (R.numVars : ℝ) * (R.deg : ℝ) ≠ 0 := by positivity
    unfold μ
    rw [← hpow]
    calc (R.deg : ℝ) ^ (stepOf a).val * ((R.deg : ℝ) ^ (t - 1 - (stepOf a).val) * (F.card : ℝ))
        = (((R.numVars : ℝ) * (R.deg : ℝ)) *
            ((R.deg : ℝ) ^ (stepOf a).val * ((R.deg : ℝ) ^ (t - 1 - (stepOf a).val) *
              (F.card : ℝ)))) / ((R.numVars : ℝ) * (R.deg : ℝ)) :=
          (mul_div_cancel_left₀ _ hNd_ne).symm
      _ = (R.numVars : ℝ) *
            ((R.deg : ℝ) ^ (stepOf a).val * (R.deg : ℝ) ^ (t - 1 - (stepOf a).val) *
              (R.deg : ℝ)) * ((F.card : ℝ) / ((R.numVars : ℝ) * (R.deg : ℝ))) := by ring
  have hY_pair : ∀ a b : Fin L, a.val < b.val →
      ∑ w, Y a w * Y b w ≤
        (R.numVars : ℝ) * (R.deg : ℝ) ^ t * (μ ^ 2 + (17 / 20 : ℝ) ^ (b.val - 1 - a.val) * μ) := by
    intro a b hab
    have hprod : ∑ w, Y a w * Y b w =
        ((Finset.univ.filter fun w : Fin R.numVars × (Fin t → Fin R.deg) =>
          (walkVertFin R w.1 w.2 (stepOf a).val (Nat.le_of_lt (stepOf a).isLt),
            w.2 (stepOf a)) ∈ F ∧
          (walkVertFin R w.1 w.2 (stepOf b).val (Nat.le_of_lt (stepOf b).isLt),
            w.2 (stepOf b)) ∈ F).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [Y, stepOf]
      by_cases h1 : (walkVertFin R w.1 w.2 (r + a.val) (by have := a.isLt; omega),
          w.2 ⟨r + a.val, by have := a.isLt; omega⟩) ∈ F <;>
        by_cases h2 : (walkVertFin R w.1 w.2 (r + b.val) (by have := b.isLt; omega),
          w.2 ⟨r + b.val, by have := b.isLt; omega⟩) ∈ F <;>
        simp [h1, h2]
    rw [hprod]
    have hstep_lt : (stepOf a).val < (stepOf b).val := by
      change r + a.val < r + b.val; omega
    have hpm := walk_pair_marginal R t (stepOf a) (stepOf b) hstep_lt F hFsym
    have hsub : (stepOf b).val - 1 - (stepOf a).val = b.val - 1 - a.val := by
      change (r + b.val) - 1 - (r + a.val) = b.val - 1 - a.val; omega
    rw [hsub] at hpm
    rw [hpm]
    have hdot := dotProduct_pow_le hM_T hM_row (by norm_num : (0 : ℝ) ≤ 17 / 20) hM_sp
      (b.val - 1 - a.val) g hg0 hg1
    rw [hg_sum, Fintype.card_fin] at hdot
    have hsimp : ((R.numVars : ℝ) * μ) ^ 2 / (R.numVars : ℝ) +
        (17 / 20 : ℝ) ^ (b.val - 1 - a.val) * ((R.numVars : ℝ) * μ) =
        (R.numVars : ℝ) * (μ ^ 2 + (17 / 20 : ℝ) ^ (b.val - 1 - a.val) * μ) := by
      have hdiv : ((R.numVars : ℝ) * μ) ^ 2 / (R.numVars : ℝ) = (R.numVars : ℝ) * μ ^ 2 := by
        rw [mul_pow, sq (R.numVars : ℝ), mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt hNposR)]
      rw [hdiv]; ring
    rw [hsimp] at hdot
    calc (R.deg : ℝ) ^ t * (g ⬝ᵥ ((M ^ (b.val - 1 - a.val)) *ᵥ g))
        ≤ (R.deg : ℝ) ^ t * ((R.numVars : ℝ) * (μ ^ 2 + (17 / 20 : ℝ) ^ (b.val - 1 - a.val) * μ)) :=
          mul_le_mul_of_nonneg_left hdot (by positivity)
      _ = (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
            (μ ^ 2 + (17 / 20 : ℝ) ^ (b.val - 1 - a.val) * μ) := by ring
  have hgeom_upper : ∀ a : Fin L,
      ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
        (17 / 20 : ℝ) ^ (b.val - 1 - a.val) ≤ 20 / 3 := by
    intro a
    have hinj : ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
          (17 / 20 : ℝ) ^ (b.val - 1 - a.val) ≤
        ∑ k ∈ Finset.range L, (17 / 20 : ℝ) ^ k := by
      set img := (Finset.univ.filter (fun b : Fin L => a.val < b.val)).image
        (fun b : Fin L => b.val - 1 - a.val)
      have heq : ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
            (17 / 20 : ℝ) ^ (b.val - 1 - a.val) =
          ∑ k ∈ img, (17 / 20 : ℝ) ^ k := by
        symm
        refine Finset.sum_image fun b₁ hb₁ b₂ hb₂ heq => ?_
        have h1 := (Finset.mem_filter.mp hb₁).2
        have h2 := (Finset.mem_filter.mp hb₂).2
        ext; omega
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
      simp only [Finset.mem_range]
      have := b.isLt; omega
    have hg := geom_sum_le_inv_one_sub (r := (17 / 20 : ℝ)) (by norm_num) (by norm_num) L
    have h203 : (1 : ℝ) / (1 - 17 / 20) = 20 / 3 := by norm_num
    rw [h203] at hg
    exact le_trans hinj hg
  have hZ_sq_le : ∑ w, Z w ^ 2 ≤
      ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * ((L : ℝ) * μ) + ((L : ℝ) * μ) ^ 2) := by
    have hpoint : ∀ w, Z w ^ 2 ≤ (∑ idx : Fin L, Y idx w) ^ 2 := by
      intro w
      have h1 : Z w ≤ ∑ idx : Fin L, Y idx w :=
        Finset.sum_le_sum fun idx _ => hX_le_Y idx w
      have h0 : 0 ≤ Z w := hZ_nn w
      nlinarith
    have hexpand : ∑ w, (∑ idx : Fin L, Y idx w) ^ 2 =
        ∑ a : Fin L, ∑ b : Fin L, ∑ w, Y a w * Y b w := by
      have hsq : ∀ w, (∑ idx : Fin L, Y idx w) ^ 2 =
          ∑ a : Fin L, ∑ b : Fin L, Y a w * Y b w := fun w => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have hsplit_ab : ∀ a : Fin L,
        ∑ b : Fin L, ∑ w, Y a w * Y b w =
          (∑ w, Y a w * Y a w) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val), ∑ w, Y a w * Y b w) +
          (∑ b ∈ Finset.univ.filter (fun b : Fin L => b.val < a.val), ∑ w, Y a w * Y b w) := by
      intro a
      set Slt := Finset.univ.filter (fun b : Fin L => a.val < b.val)
      set Sgt := Finset.univ.filter (fun b : Fin L => b.val < a.val)
      have hU : (Finset.univ : Finset (Fin L)) = {a} ∪ Slt ∪ Sgt := by
        ext b
        simp only [Slt, Sgt, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy a.val b.val with h | h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Fin.ext h.symm))
        · exact Or.inr h
      have hd1 : Disjoint ({a} : Finset (Fin L)) Slt := by
        rw [Finset.disjoint_left]; intro b h1 h2
        simp only [Finset.mem_singleton] at h1; subst h1
        exact lt_irrefl _ (Finset.mem_filter.mp h2).2
      have hd2 : Disjoint ({a} ∪ Slt) Sgt := by
        rw [Finset.disjoint_left]; intro b h1 h2
        have hlt := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h1a | h1b
        · simp only [Finset.mem_singleton] at h1a; subst h1a; exact lt_irrefl _ hlt
        · exact lt_asymm (Finset.mem_filter.mp h1b).2 hlt
      conv_lhs => rw [hU]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    have hsum_gt_eq :
        ∑ a : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L => b.val < a.val),
          ∑ w, Y a w * Y b w =
        ∑ b : Fin L, ∑ a ∈ Finset.univ.filter (fun a : Fin L => b.val < a.val),
          ∑ w, Y b w * Y a w := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun w _ => mul_comm _ _
      · rfl
    have hupper_sum :
        ∑ a : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
          ∑ w, Y a w * Y b w ≤
        (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
          (((L : ℝ) ^ 2 / 2) * μ ^ 2 + (20 / 3 : ℝ) * ((L : ℝ) * μ)) := by
      have hterm : ∀ a : Fin L,
          ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val), ∑ w, Y a w * Y b w ≤
          (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
            (((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) * μ ^ 2 +
              (20 / 3 : ℝ) * μ) := by
        intro a
        calc ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val), ∑ w, Y a w * Y b w
            ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
                (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
                  (μ ^ 2 + (17 / 20 : ℝ) ^ (b.val - 1 - a.val) * μ) :=
              Finset.sum_le_sum fun b hb => hY_pair a b (Finset.mem_filter.mp hb).2
          _ = (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
                (((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) * μ ^ 2 +
                  (∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
                    (17 / 20 : ℝ) ^ (b.val - 1 - a.val)) * μ) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                ← Finset.sum_mul]
          _ ≤ (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
                (((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) * μ ^ 2 +
                  (20 / 3 : ℝ) * μ) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hNd_pos)
              have := mul_le_mul_of_nonneg_right (hgeom_upper a) hμ_nn
              linarith
      have hcard_pairs :
          ∑ a : Fin L, ((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) ≤
            (L : ℝ) ^ 2 / 2 := by
        have hnat : 2 * ∑ a : Fin L, (Finset.univ.filter (fun b : Fin L => a.val < b.val)).card ≤
            L * L := by
          have h1 : ∑ a : Fin L, (Finset.univ.filter (fun b : Fin L => a.val < b.val)).card =
              ∑ a : Fin L, (Finset.univ.filter (fun b : Fin L => b.val < a.val)).card := by
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
          have h2 : ∑ a : Fin L, ((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card +
                (Finset.univ.filter (fun b : Fin L => b.val < a.val)).card) ≤
              ∑ _a : Fin L, L := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hdisj : Disjoint (Finset.univ.filter (fun b : Fin L => a.val < b.val))
                (Finset.univ.filter (fun b : Fin L => b.val < a.val)) := by
              rw [Finset.disjoint_left]; intro b hb1 hb2
              exact lt_asymm (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
            rw [← Finset.card_union_of_disjoint hdisj]
            exact le_trans (Finset.card_le_univ _) (by simp)
          rw [Finset.sum_add_distrib, ← h1] at h2
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
          omega
        have hR : 2 * ∑ a : Fin L,
            ((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) ≤ (L : ℝ) ^ 2 := by
          have hR' : (2 : ℝ) * ∑ a : Fin L,
              ((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) ≤
              (L : ℝ) * (L : ℝ) := by exact_mod_cast hnat
          linarith [sq (L : ℝ)]
        linarith
      calc ∑ a : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
              ∑ w, Y a w * Y b w
          ≤ ∑ a : Fin L, (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
              (((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ) * μ ^ 2 +
                (20 / 3 : ℝ) * μ) := Finset.sum_le_sum fun a _ => hterm a
        _ = (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
              ((∑ a : Fin L, ((Finset.univ.filter (fun b : Fin L => a.val < b.val)).card : ℝ)) *
                μ ^ 2 + (20 / 3 : ℝ) * ((L : ℝ) * μ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (R.numVars : ℝ) * (R.deg : ℝ) ^ t *
              (((L : ℝ) ^ 2 / 2) * μ ^ 2 + (20 / 3 : ℝ) * ((L : ℝ) * μ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hNd_pos)
            have := mul_le_mul_of_nonneg_right hcard_pairs (sq_nonneg μ)
            linarith
    have hdiag_sum : ∑ a : Fin L, ∑ w, Y a w * Y a w =
        (R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ) := by
      simp_rw [hY_diag]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    calc ∑ w, Z w ^ 2
        ≤ ∑ w, (∑ idx : Fin L, Y idx w) ^ 2 := Finset.sum_le_sum fun w _ => hpoint w
      _ = ∑ a : Fin L, ∑ b : Fin L, ∑ w, Y a w * Y b w := hexpand
      _ = (∑ a : Fin L, ∑ w, Y a w * Y a w) +
          (∑ a : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
            ∑ w, Y a w * Y b w) +
          (∑ a : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L => b.val < a.val),
            ∑ w, Y a w * Y b w) := by
          simp_rw [hsplit_ab, Finset.sum_add_distrib]
      _ = (R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ) +
          2 * (∑ a : Fin L, ∑ b ∈ Finset.univ.filter (fun b : Fin L => a.val < b.val),
            ∑ w, Y a w * Y b w) := by
          rw [hdiag_sum, hsum_gt_eq]; ring
      _ ≤ (R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ) +
          2 * ((R.numVars : ℝ) * (R.deg : ℝ) ^ t *
            (((L : ℝ) ^ 2 / 2) * μ ^ 2 + (20 / 3 : ℝ) * ((L : ℝ) * μ))) := by
          linarith
      _ ≤ ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * ((L : ℝ) * μ) + ((L : ℝ) * μ) ^ 2) := by
          have hnn : 0 ≤ (R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ) :=
            mul_nonneg (le_of_lt hNd_pos) (mul_nonneg (Nat.cast_nonneg _) hμ_nn)
          have hlhs : (R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ) +
              2 * ((R.numVars : ℝ) * (R.deg : ℝ) ^ t *
                (((L : ℝ) ^ 2 / 2) * μ ^ 2 + (20 / 3 : ℝ) * ((L : ℝ) * μ))) =
              (43 / 3 : ℝ) * ((R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ)) +
              ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((L : ℝ) * μ) ^ 2 := by ring
          have hrhs : ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) *
                (15 * ((L : ℝ) * μ) + ((L : ℝ) * μ) ^ 2) =
              15 * ((R.numVars : ℝ) * (R.deg : ℝ) ^ t * ((L : ℝ) * μ)) +
              ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((L : ℝ) * μ) ^ 2 := by ring
          rw [hlhs, hrhs]
          linarith
  -- Step 4: Paley-Zygmund and conversion back to `ℚ`.
  have hpz := paley_zygmund_finset Z hZ_nn
  set x : ℝ := (L : ℝ) * μ
  have hx_nn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hμ_nn
  set P : ℝ := ((powerCSP E G t).unsatCount A : ℝ) / ((R.numVars : ℝ) * (R.deg : ℝ) ^ t)
  have hP_nn : 0 ≤ P := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNd_pos)
  have hpz_num : (x / 1024) ^ 2 ≤ (15 * x + x ^ 2) * P := by
    have h1 : (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (x / 1024)) ^ 2 ≤ (∑ w, Z w) ^ 2 := by
      have hlhs : ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (x / 1024) ≤ ∑ w, Z w := by
        have heq : ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (x / 1024) =
            ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * ((1 / 1024 : ℝ) * (L : ℝ) * μ) := by
          dsimp only [x]; ring
        rw [heq]
        exact hZ_sum_ge
      exact pow_le_pow_left₀ (mul_nonneg (le_of_lt hNd_pos) (div_nonneg hx_nn (by norm_num)))
        hlhs 2
    have h2 : (∑ w, Z w ^ 2) * ((Finset.univ.filter fun w => 0 < Z w).card : ℝ) ≤
        (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * x + x ^ 2)) *
          ((powerCSP E G t).unsatCount A : ℝ) :=
      mul_le_mul hZ_sq_le hZ_unsat (Nat.cast_nonneg _)
        (mul_nonneg (le_of_lt hNd_pos)
          (add_nonneg (mul_nonneg (by norm_num) hx_nn) (sq_nonneg x)))
    have h3 : (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (x / 1024)) ^ 2 ≤
        (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * x + x ^ 2)) *
          ((powerCSP E G t).unsatCount A : ℝ) :=
      le_trans h1 (le_trans hpz h2)
    have hmul : (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) ^ 2) * (x / 1024) ^ 2 ≤
        (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) ^ 2) * ((15 * x + x ^ 2) * P) := by
      have hrhs : (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) ^ 2) * ((15 * x + x ^ 2) * P) =
          (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * x + x ^ 2)) *
            ((powerCSP E G t).unsatCount A : ℝ) := by
        unfold P
        calc (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) ^ 2) *
              ((15 * x + x ^ 2) *
                (((powerCSP E G t).unsatCount A : ℝ) / ((R.numVars : ℝ) * (R.deg : ℝ) ^ t)))
            = (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) *
                ((((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * x + x ^ 2)) *
                  ((powerCSP E G t).unsatCount A : ℝ))) /
              ((R.numVars : ℝ) * (R.deg : ℝ) ^ t) := by ring
          _ = (((R.numVars : ℝ) * (R.deg : ℝ) ^ t) * (15 * x + x ^ 2)) *
                ((powerCSP E G t).unsatCount A : ℝ) :=
              mul_div_cancel_left₀ _ (ne_of_gt hNd_pos)
      rw [hrhs, ← mul_pow]
      exact h3
    exact le_of_mul_le_mul_left hmul (pow_pos hNd_pos 2)
  have hP_ge : min (1 / 16777216 : ℝ) (x / 16777216) ≤ P := by
    by_cases hx0 : x = 0
    · rw [hx0, zero_div, min_eq_right (by norm_num)]
      exact hP_nn
    · have hx_pos : 0 < x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
      by_cases hx1 : x ≤ 1
      · refine le_trans (min_le_right _ _) ?_
        have hsq_le : x ^ 2 ≤ x := by
          have := mul_le_mul_of_nonneg_left hx1 hx_nn
          simpa [sq] using this
        have hden : 15 * x + x ^ 2 ≤ 16 * x := by linarith
        have hstep : (x / 1024) ^ 2 ≤ (16 * x) * P :=
          le_trans hpz_num (mul_le_mul_of_nonneg_right hden hP_nn)
        have heq_lhs : (16 * x) * (x / 16777216) = (x / 1024) ^ 2 := by ring
        rw [← heq_lhs] at hstep
        exact le_of_mul_le_mul_left hstep (mul_pos (by norm_num) hx_pos)
      · push Not at hx1
        refine le_trans (min_le_left _ _) ?_
        have hx_le_sq : x ≤ x ^ 2 := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hx1) hx_nn
          simpa [sq] using this
        have hden : 15 * x + x ^ 2 ≤ 16 * x ^ 2 := by linarith
        have hstep : (x / 1024) ^ 2 ≤ (16 * x ^ 2) * P :=
          le_trans hpz_num (mul_le_mul_of_nonneg_right hden hP_nn)
        have heq_lhs : (16 * x ^ 2) * (1 / 16777216) = (x / 1024) ^ 2 := by ring
        rw [← heq_lhs] at hstep
        exact le_of_mul_le_mul_left hstep (mul_pos (by norm_num) (pow_pos hx_pos 2))
  -- Relate `x / 16777216` to `ampConst E * Nat.sqrt t * δ`, and `P` to `unsatFracOf A`.
  have hx_ge_target : ((ampConst E : ℝ) * (Nat.sqrt t : ℝ) * (δ : ℝ)) ≤ x / 16777216 := by
    have hL_ge : (Nat.sqrt t : ℝ) / 128 ≤ (L : ℝ) := by
      have hR : (Nat.sqrt t : ℝ) ≤ 128 * (L : ℝ) := by exact_mod_cast hsqrt_le
      linarith
    have hδR : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
    have hc_pos : (0 : ℝ) < (preSoundConst E : ℝ) := by exact_mod_cast preSoundConst_pos E
    have hprod : ((Nat.sqrt t : ℝ) / 128) * ((preSoundConst E : ℝ) * (δ : ℝ)) ≤ (L : ℝ) * μ :=
      mul_le_mul hL_ge hμ_ge (mul_nonneg (le_of_lt hc_pos) hδR) (Nat.cast_nonneg _)
    have hamp : (ampConst E : ℝ) = (preSoundConst E : ℝ) / 2147483648 := by
      unfold ampConst; push_cast; rfl
    rw [hamp]
    have hrearr : (preSoundConst E : ℝ) / 2147483648 * (Nat.sqrt t : ℝ) * (δ : ℝ) =
        (((Nat.sqrt t : ℝ) / 128) * ((preSoundConst E : ℝ) * (δ : ℝ))) / 16777216 := by ring
    rw [hrearr]
    exact div_le_div_of_nonneg_right hprod (by norm_num)
  have hP_eq_frac : P = ((powerCSP E G t).unsatFracOf A : ℝ) := by
    have hlen_pos : 0 < (powerCSP E G t).edges.length := (powerCSP_size_bound E G t hG hm).2.2
    have hne : (powerCSP E G t).edges.isEmpty = false := by
      cases h : (powerCSP E G t).edges with
      | nil => simp [h] at hlen_pos
      | cons _ _ => rfl
    unfold PoweredCSP.unsatFracOf
    simp only [hne, Bool.false_eq_true, ite_false]
    have hlen_eq : ((powerCSP E G t).edges.length : ℝ) = (R.numVars : ℝ) * (R.deg : ℝ) ^ t := by
      rw [powerCSP_edges_length E G t, hpre_eq]
      have hdeg : R.deg = preDeg E := by rw [← hpre_eq, preprocess_deg]
      rw [hdeg]
      push_cast
      rfl
    unfold P
    push_cast
    rw [hlen_eq]
  have hfinal_real : (min ampCap (ampConst E * (Nat.sqrt t : ℚ) * δ) : ℝ) ≤
      ((powerCSP E G t).unsatFracOf A : ℝ) := by
    rw [← hP_eq_frac]
    push_cast
    have hcap : (ampCap : ℝ) = (1 / 16777216 : ℝ) := by unfold ampCap; push_cast; rfl
    rw [hcap]
    exact le_trans (min_le_min le_rfl hx_ge_target) hP_ge
  exact_mod_cast hfinal_real

end Cslib.Complexity.PCPTheorem
