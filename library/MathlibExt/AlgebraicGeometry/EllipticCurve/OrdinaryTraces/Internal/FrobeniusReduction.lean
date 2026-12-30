/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces.Internal.TorusMultiplication
public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointTransport
import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangePoint

/-!
# Frobenius traces from a good model of a quadratic lattice

Internal helpers for `MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces`. Let the lattice
of a period pair be `ℤ + ℤ α` with `α ^ 2 - t α + p ^ a = 0`, where `0 < a`, `t ^ 2 ≤ 4 * p ^ a`,
and `p ∤ t` or `t = 0` and `a = 1`. If its `j`-invariant is that of an elliptic curve over a
valuation subring `O` of `ℂ` with a local map to an algebraically closed field `K` of
characteristic `p`, then for each finite field `F` with `p ^ a` elements and each map `F → K`, the
integer `t` or `-t` is the Frobenius trace of an elliptic curve over `F`.
-/

noncomputable section

namespace MetaMathlibExt.OrdinaryTraces.Internal

/-! ### Frobenius reduction of a quadratic lattice action -/

section Pure

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {O : ValuationSubring ℂ} {K : Type*} [Field K] {r : O →+* K}
  {L : PeriodPair} {W : WeierstrassCurve O} {T : TorusParam L (W.map O.subtype)}
  {p a q : ℕ} {α γ : ℂ} {t : ℤ}

private structure PurePair (r : O →+* K) (T : TorusParam L (W.map O.subtype))
    (α : ℂ) (q : ℕ) where
  A : O[X]
  B : O[X]
  f : Represents T α q (A.map O.subtype) (B.map O.subtype)
  b : K
  c : K
  hc : c ≠ 0
  redA : A.map r = X ^ q + C b
  redB : B.map r = C c
  comm₁ : homComp 4 ((W.map r).Φ 2) (A.map r) (B.map r) =
    homComp q (A.map r) ((W.map r).Φ 2) ((W.map r).ΨSq 2)
  comm₂ : homComp 4 ((W.map r).ΨSq 2) (A.map r) (B.map r) =
    homComp q (B.map r) ((W.map r).Φ 2) ((W.map r).ΨSq 2)

namespace PurePair

variable [IsAlgClosed K] [W.IsElliptic]
  {A B P Q : O[X]}

private lemma of_shape (f : Represents T α q (A.map O.subtype) (B.map O.subtype))
    (g : Represents T γ q (P.map O.subtype) (Q.map O.subtype)) (he : γ * α = q)
    (hs : ∃ b c : K, A.map r = X ^ q + C b ∧ B.map r = C c) : Nonempty (PurePair r T α q) := by
  obtain ⟨b, c, h₁, h₂⟩ := hs
  have hc : c ≠ 0 := by
    intro hh
    have h := f.reduce_coprime r g he
    rw [h₂, hh, C_0, isCoprime_zero_right] at h
    have hd := natDegree_eq_zero_of_isUnit h
    rw [(xPair_map r f.toXPair).num] at hd
    exact f.pos.ne' hd
  obtain ⟨hu, hv⟩ := f.reduce_commute r g he
  exact ⟨⟨A, B, f, b, c, hc, h₁, h₂, hu, hv⟩⟩

omit [W.IsElliptic] in
private lemma neg_action (f : Represents T α q (A.map O.subtype) (B.map O.subtype)) :
    Represents T (-α) q (A.map O.subtype) (B.map O.subtype) := by
  refine ⟨f.toXPair, fun z hz => ?_, ?_⟩
  · rw [neg_mul]; exact L.lattice.neg_mem (f.stable _ hz)
  · intro z hz hx
    rw [neg_mul, Submodule.neg_mem_iff] at hx
    rw [f.formula z hz hx, neg_mul, TorusParam.x, TorusParam.x, TorusParam.x,
      L.weierstrassP_neg]

variable [hp : Fact p.Prime] [CharP K p]

private lemma composite (ha : 0 < a)
    (f : Represents T α (p ^ a) (A.map O.subtype) (B.map O.subtype))
    (g : Represents T γ (p ^ a) (P.map O.subtype) (Q.map O.subtype))
    (he : γ * α = (↑(p ^ a : ℕ) : ℂ)) (hQ : (Q.map r).coeff (p ^ a - 1) ≠ 0) :
    Nonempty (PurePair r T α (p ^ a)) := by
  have he' := (mul_comm α γ).trans he
  obtain ⟨hu, hv⟩ := g.reduce_composite r f he'
  exact of_shape f g he (XPair.purely_inseparable_of_composite (xPair_map r g.toXPair)
    (g.reduce_coprime r f he') (xPair_map r f.toXPair) (f.reduce_coprime r g he)
    (W.map r) hu hv ha hQ)

private lemma ordinary (r : O →+* K) (ha : 0 < a)
    (f : Represents T α (p ^ a) (A.map O.subtype) (B.map O.subtype))
    (g : Represents T γ (p ^ a) (P.map O.subtype) (Q.map O.subtype))
    (he : γ * α = (↑(p ^ a : ℕ) : ℂ)) (ht : α + γ = t) (hnt : ¬(p : ℤ) ∣ t)
    (hb : O.subtype (B.coeff (p ^ a - 1)) = α ^ 2)
    (hq : O.subtype (Q.coeff (p ^ a - 1)) = γ ^ 2) :
    Nonempty (PurePair r T α (p ^ a)) ∨ Nonempty (PurePair r T γ (p ^ a)) := by
  by_cases h : (Q.map r).coeff (p ^ a - 1) = 0
  · right
    apply composite ha g f ((mul_comm _ _).trans he)
    intro h'
    have ht' : (t : O) ^ 2 = B.coeff (p ^ a - 1) + Q.coeff (p ^ a - 1) + 2 * (p : O) ^ a := by
      apply O.subtype_injective
      rw [map_add, map_add, hb, hq, map_mul, map_pow, map_pow, map_natCast, map_intCast,
        map_ofNat, ← ht, ← Nat.cast_pow, ← he]
      ring
    have h0 := congrArg r ht'
    rw [coeff_map] at h h'
    rw [map_add, map_add, h, h', map_mul, map_pow, map_pow, map_natCast, map_intCast,
      CharP.cast_eq_zero K p, zero_pow ha.ne', mul_zero, add_zero, add_zero] at h0
    exact hnt ((CharP.intCast_eq_zero_iff K p t).1 ((pow_eq_zero_iff two_ne_zero).1 h0))
  · exact Or.inl (composite ha f g he h)

private lemma coeff_top (b : O[X]) (hl : (b.map O.subtype).leadingCoeff = α ^ 2)
    (hd : (b.map O.subtype).natDegree = q - 1) : O.subtype (b.coeff (q - 1)) = α ^ 2 := by
  rw [← coeff_map, ← hd, ← leadingCoeff, hl]

private lemma exists_of_pair (r : O →+* K) [IsLocalHom r] (ha : 0 < a)
    (T : TorusParam L (W.map O.subtype))
    (f : TorusScalar L α (p ^ a)) (g : TorusScalar L γ (p ^ a))
    (he : γ * α = (↑(p ^ a : ℕ) : ℂ)) (ht : α + γ = t)
    (hc : ¬(p : ℤ) ∣ t ∨ (t = 0 ∧ a = 1)) :
    Nonempty (PurePair r T α (p ^ a)) ∨ Nonempty (PurePair r T γ (p ^ a)) := by
  obtain ⟨A, B, h, hl, hd⟩ := Represents.exists_pair T f
  obtain ⟨P, Q, h', hl', hd'⟩ := Represents.exists_pair T g
  obtain ⟨u, v, rfl, rfl⟩ := h.integral r h' he
  obtain ⟨w, x, rfl, rfl⟩ := h'.integral r h ((mul_comm _ _).trans he)
  rcases hc with hc | ⟨rfl, rfl⟩
  · exact ordinary r ha h h' he ht hc (coeff_top v hl hd) (coeff_top x hl' hd')
  · left
    rw [Int.cast_zero, add_eq_zero_iff_neg_eq] at ht
    subst γ
    rw [pow_one] at h he ⊢
    have hg := neg_action h
    obtain ⟨hu, hv⟩ := h.reduce_composite r hg he
    exact of_shape h hg he (XPair.purely_inseparable_of_square (xPair_map r h.toXPair)
      (h.reduce_coprime r hg he) (W.map r) hu hv)

end PurePair

end Pure

/-! ### Descent of the abscissa and a Weierstrass equation -/

section Descent

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {K F : Type*} [Field K] [Field F] {O : ValuationSubring ℂ} {r : O →+* K}
  {L : PeriodPair} {W : WeierstrassCurve O} {T : TorusParam L (W.map O.subtype)}
  {p a q : ℕ} {α : ℂ}

namespace PurePair

private lemma homEval_pure {R : Type*} [Field R] (x y b c : R) :
    homEval q (X ^ q + C b) x y = x ^ q + b * y ^ q ∧ homEval q (C c) x y = c * y ^ q := by
  unfold homEval
  simp only [coeff_add, coeff_X_pow, coeff_C, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq']

private lemma doubles (U : PurePair r T α q) (x y : K)
    (he : x ^ q + U.b = y * U.c) :
    ((W.map r).Φ 2).eval y * U.c ^ 4 = (((W.map r).Φ 2).eval x) ^ q +
      U.b * (((W.map r).ΨSq 2).eval x) ^ q ∧
    ((W.map r).ΨSq 2).eval y * U.c ^ 4 = U.c * (((W.map r).ΨSq 2).eval x) ^ q := by
  have h₁ := congrArg (eval x) U.comm₁
  have h₂ := congrArg (eval x) U.comm₂
  have h := homEval_pure (q := q) (((W.map r).Φ 2).eval x)
    (((W.map r).ΨSq 2).eval x) U.b U.c
  have hm : XPair 4 ((W.map r).Φ 2) ((W.map r).ΨSq 2) := XPair.mulBy (W.map r) (n := 2) two_pos
  simp only [U.redA, U.redB, eval_homComp, eval_add, eval_pow, eval_X, eval_C, he,
    homEval_mul _ hm.num.le, homEval_mul _ hm.den.le, h.1, h.2] at h₁ h₂
  exact ⟨h₁, h₂⟩

private lemma psi_scale (E : WeierstrassCurve K) (D : VariableChange K) (x : K) :
    ((↑D.u : K) ^ 2) ^ 3 * ((D • E).ΨSq 2).eval x =
      (E.ΨSq 2).eval ((↑D.u : K) ^ 2 * x + D.r) := by
  simp only [ΨSq_two, Ψ₂Sq, eval_add, eval_mul, eval_C, eval_X, eval_pow, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma phi_scale (E : WeierstrassCurve K) (D : VariableChange K) (x : K) :
    ((↑D.u : K) ^ 2) ^ 4 * ((D • E).Φ 2).eval x +
        D.r * ((↑D.u : K) ^ 2) ^ 3 * ((D • E).ΨSq 2).eval x =
      (E.Φ 2).eval ((↑D.u : K) ^ 2 * x + D.r) := by
  simp only [Φ_two, ΨSq_two, Ψ₂Sq, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow,
    variableChange_b₂, variableChange_b₄, variableChange_b₆, variableChange_b₈,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma scale_arith [Fact p.Prime] [CharP K p] {c b d w e f g h : K}
    (hw : w ^ p ^ a = w * c) (hd : d ^ p ^ a + b = d * c) (hc : c ≠ 0) (hw0 : w ≠ 0)
    (he : (w ^ 4 * e + d * w ^ 3 * f) * c ^ 4 = (w ^ 4 * g + d * w ^ 3 * h) ^ p ^ a +
      b * (w ^ 3 * h) ^ p ^ a) (hf : w ^ 3 * f * c ^ 4 = c * (w ^ 3 * h) ^ p ^ a) :
    e = g ^ p ^ a ∧ f = h ^ p ^ a := by
  let σ := iterateFrobenius K p a
  have hw' : σ w = w * c := hw
  have hd' : σ d = d * c - b := eq_sub_of_add_eq hd
  change _ = σ _ + b * σ _ at he
  change _ = c * σ _ at hf
  simp only [map_add, map_mul, map_pow, hw', hd'] at he hf
  have hf' : f = σ h := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hw0) (pow_ne_zero 4 hc))
    linear_combination hf
  refine ⟨?_, hf'⟩
  change e = σ g
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hw0) (pow_ne_zero 4 hc))
  rw [hf'] at he
  linear_combination he

private lemma eval_fixed [Fact p.Prime] [CharP K p] (U : PurePair r T α (p ^ a))
    (D : VariableChange K) (hw : ((↑D.u : K) ^ 2) ^ p ^ a = (↑D.u : K) ^ 2 * U.c)
    (hd : D.r ^ p ^ a + U.b = D.r * U.c) (x : K) :
    ((D • W.map r).Φ 2).eval (x ^ p ^ a) = ((D • W.map r).Φ 2).eval x ^ p ^ a ∧
    ((D • W.map r).ΨSq 2).eval (x ^ p ^ a) = ((D • W.map r).ΨSq 2).eval x ^ p ^ a := by
  apply scale_arith hw hd U.hc (pow_ne_zero _ (Units.ne_zero _))
  · rw [phi_scale, phi_scale, psi_scale]
    exact (U.doubles _ _ (by
      rw [add_pow_char_pow, mul_pow, hw]; linear_combination hd)).1
  · rw [psi_scale, psi_scale]
    exact (U.doubles _ _ (by
      rw [add_pow_char_pow, mul_pow, hw]; linear_combination hd)).2

end PurePair

namespace PurePair

private lemma polynomial_fixed [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (P : K[X]) (h : ∀ x : K, P.eval (x ^ p ^ a) = P.eval x ^ p ^ a) :
    P.map (iterateFrobenius K p a) = P := by
  apply Polynomial.funext
  intro x
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos a)
  rw [← iterateFrobenius_def, eval_map_apply, iterateFrobenius_def, iterateFrobenius_def, h]

private lemma b_fixed [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (U : PurePair r T α (p ^ a)) (D : VariableChange K)
    (hw : ((↑D.u : K) ^ 2) ^ p ^ a = (↑D.u : K) ^ 2 * U.c)
    (hd : D.r ^ p ^ a + U.b = D.r * U.c) :
    let E := D • W.map r
    let σ := iterateFrobenius K p a
    σ E.b₂ = E.b₂ ∧ σ E.b₄ = E.b₄ ∧ σ E.b₆ = E.b₆ ∧ σ E.b₈ = E.b₈ := by
  let E := D • W.map r
  let σ := iterateFrobenius K p a
  have hΦ : (E.Φ 2).map σ = E.Φ 2 := polynomial_fixed _ fun x => (U.eval_fixed D hw hd x).1
  have hΨ : (E.ΨSq 2).map σ = E.ΨSq 2 := polynomial_fixed _ fun x => (U.eval_fixed D hw hd x).2
  have h₂ := congrArg (fun P : K[X] => P.coeff 2) hΨ
  have h₄ := congrArg (fun P : K[X] => P.coeff 2) hΦ
  have h₆ := congrArg (eval 0) hΨ
  have h₈ := congrArg (eval 0) hΦ
  simp only [coeff_map, ΨSq_two, Ψ₂Sq, Φ_two, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
    coeff_X, coeff_C] at h₂ h₄
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h₂
  · simpa using h₄
  · simpa [Ψ₂Sq] using h₆
  · simpa [Φ_two] using h₈

private lemma reduced_eqn (E : WeierstrassCurve K) [IsAlgClosed K] :
    ∃ D : VariableChange K, D.u = 1 ∧ D.r = 0 ∧
      (((2 : K) ≠ 0 ∧ (D • E).a₁ = 0 ∧ (D • E).a₃ = 0) ∨
      ((2 : K) = 0 ∧ (D • E).a₂ = 0 ∧
        (((D • E).a₁ ≠ 0 ∧ (D • E).a₄ = 0) ∨ ((D • E).a₁ = 0 ∧ (D • E).a₆ = 0)))) := by
  by_cases h : (2 : K) = 0
  · have aux (b d : K) : ∃ s : K, d - s * b - s ^ 2 = 0 := by
      let f : K[X] := X ^ 2 + C b * X - C d
      have hh : f.natDegree = 2 := by
        unfold f
        rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
        rw [natDegree_X_pow]; exact (natDegree_C_mul_le ..).trans_lt (by simp)
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root f (by
        intro he; rw [natDegree, he] at hh; exact absurd hh (by decide))
      rw [IsRoot.def] at hs
      simp only [f, eval_sub, eval_add, eval_C, eval_mul, eval_pow, eval_X] at hs
      exact ⟨s, by linear_combination -hs⟩
    obtain ⟨s, hs⟩ := aux E.a₁ E.a₂
    by_cases h1 : E.a₁ = 0
    · obtain ⟨t, ht⟩ := aux E.a₃ E.a₆
      refine ⟨⟨1, 0, s, t⟩, rfl, rfl, Or.inr ⟨h, ?_, Or.inr ⟨?_, ?_⟩⟩⟩
      · simpa [variableChange_a₂] using hs
      · simp [variableChange_a₁, h1, h]
      · simpa [variableChange_a₆] using ht
    · refine ⟨⟨1, 0, s, (E.a₄ - s * E.a₃) / E.a₁⟩, rfl, rfl, Or.inr ⟨h, ?_, Or.inl ⟨?_, ?_⟩⟩⟩
      · simpa [variableChange_a₂] using hs
      · simpa [variableChange_a₁, h] using h1
      · simp [variableChange_a₄, h, div_mul_cancel₀ _ h1]
  · refine ⟨⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩, rfl, rfl, Or.inl ⟨h, ?_, ?_⟩⟩
    · simp [variableChange_a₁, mul_div_cancel₀ _ h]
    · simp [variableChange_a₃, mul_div_cancel₀ _ h]

private lemma fixed_of_b (σ : K →+* K) (E : WeierstrassCurve K)
    (hb : σ E.b₂ = E.b₂ ∧ σ E.b₄ = E.b₄ ∧ σ E.b₆ = E.b₆ ∧ σ E.b₈ = E.b₈)
    (h : ((2 : K) ≠ 0 ∧ E.a₁ = 0 ∧ E.a₃ = 0) ∨
      ((2 : K) = 0 ∧ E.a₂ = 0 ∧ ((E.a₁ ≠ 0 ∧ E.a₄ = 0) ∨ (E.a₁ = 0 ∧ E.a₆ = 0)))) :
    E.map σ = E := by
  obtain ⟨h2, h4, h6, h8⟩ := hb
  rcases h with ⟨h, h₁, h₃⟩ | ⟨h, h₂, h'⟩
  · have h4' : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h
    simp only [b₂, b₄, b₆, h₁, h₃, zero_pow two_ne_zero, zero_mul, zero_add, add_zero,
      map_mul, map_ofNat, mul_right_inj' h4', mul_right_inj' h] at h2 h4 h6
    ext <;> simp [h₁, h₃, h2, h4, h6]
  have hs (x : K) (hx : σ (x ^ 2) = x ^ 2) : σ x = x := by
    rw [map_pow, sq_eq_sq_iff_eq_or_eq_neg] at hx
    have he : -x = x := neg_eq_iff_add_eq_zero.2 (by rw [← two_mul, h, zero_mul])
    exact hx.elim id (fun hy => hy.trans he)
  have hz : (4 : K) = 0 := by rw [show (4 : K) = 2 * 2 by norm_num, h, mul_zero]
  have ha := hs E.a₁ (by simpa [b₂, h₂] using h2)
  have hc := hs E.a₃ (by simpa [b₆, hz] using h6)
  rcases h' with ⟨hne, h₄⟩ | ⟨h₁, h₆⟩
  · have he : σ E.a₆ = E.a₆ := by
      simpa [b₈, h₂, h₄, ha, mul_right_inj' (pow_ne_zero 2 hne)] using h8
    ext <;> simp [h₂, h₄, ha, hc, he]
  · have he := hs E.a₄ (by simpa [b₈, h₁, h₂, h₆, map_pow] using h8)
    ext <;> simp [h₁, h₂, h₆, hc, he]

end PurePair

private lemma pow_card_descent [Finite F] (i : F →+* K) (t : K) (ht : t ^ Nat.card F = t) :
    ∃ u : F, i u = t := by
  have hne : (X ^ Nat.card F - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_X_pow, natDegree_X] at this
    exact (Finite.one_lt_card (α := F)).ne' this
  exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot hne (i := i) (x := t) (by
    rw [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X, eval_sub, eval_pow, eval_X,
      ht, sub_self])

namespace PurePair

variable [IsAlgClosed K] [hp : Fact p.Prime] [CharP K p] [Finite F]

private lemma exists_change (U : PurePair r T α (p ^ a)) (hq : 1 < p ^ a) :
    ∃ D : VariableChange K, ((↑D.u : K) ^ 2) ^ p ^ a = (↑D.u : K) ^ 2 * U.c ∧
      D.r ^ p ^ a + U.b = D.r * U.c ∧
      (D • W.map r).map (iterateFrobenius K p a) = D • W.map r := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq U.c (Nat.sub_pos_of_lt hq)
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.sub_pos_of_lt hq).ne'] at hw
    exact U.hc hw.symm
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have hu0 : u ≠ 0 := fun e => hw0 (by rw [← hu, e, zero_pow two_ne_zero])
  let H : K[X] := X ^ p ^ a + C U.b - C U.c * X
  have hh : H.natDegree = p ^ a := by
    have he : (X ^ p ^ a + C U.b).natDegree = p ^ a := by rw [natDegree_add_C, natDegree_X_pow]
    unfold H
    rw [natDegree_sub_eq_left_of_natDegree_lt, he]
    exact (natDegree_C_mul_le _ _).trans_lt (by rw [he, natDegree_X]; exact hq)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_root H (by
    intro h
    rw [natDegree, h] at hh
    exact (pow_pos hp.out.pos a).ne' hh.symm)
  change H.eval d = 0 at hd
  rw [show H = X ^ p ^ a + C U.b - C U.c * X from rfl, eval_sub, eval_add, eval_pow,
    eval_mul, eval_C, eval_C, eval_X, sub_eq_zero, mul_comm U.c] at hd
  let D₀ : VariableChange K := ⟨Units.mk0 u hu0, d, 0, 0⟩
  obtain ⟨D₁, h₁, h₂, hred⟩ := reduced_eqn (D₀ • W.map r)
  let D := D₁ * D₀
  have he : ((↑D.u : K) ^ 2) ^ p ^ a = (↑D.u : K) ^ 2 * U.c := by
    simp only [D, VariableChange.mul_def, h₁, one_mul, D₀, Units.val_mk0, hu]
    rw [← hw, ← pow_succ', Nat.sub_add_cancel hq.le]
  have he' : D.r ^ p ^ a + U.b = D.r * U.c := by
    simpa only [D, VariableChange.mul_def, h₂, zero_mul, zero_add, D₀] using hd
  refine ⟨D, he, he', fixed_of_b _ _ (U.b_fixed D he he') ?_⟩
  rw [show D = D₁ * D₀ from rfl, mul_smul]
  exact hred

omit [IsAlgClosed K] in
private lemma curve_of_fixed (i : F →+* K) (hq : Nat.card F = p ^ a)
    (E : WeierstrassCurve K) (he : E.map (iterateFrobenius K p a) = E) :
    ∃ V : WeierstrassCurve F, V.map i = E := by
  have hx (x : K) (h : iterateFrobenius K p a x = x) : ∃ z : F, i z = x :=
    pow_card_descent i x (by rw [hq]; exact h)
  obtain ⟨b, hb⟩ := hx E.a₁ (congrArg WeierstrassCurve.a₁ he)
  obtain ⟨c, hc⟩ := hx E.a₂ (congrArg WeierstrassCurve.a₂ he)
  obtain ⟨d, hd⟩ := hx E.a₃ (congrArg WeierstrassCurve.a₃ he)
  obtain ⟨e, he'⟩ := hx E.a₄ (congrArg WeierstrassCurve.a₄ he)
  obtain ⟨f, hf⟩ := hx E.a₆ (congrArg WeierstrassCurve.a₆ he)
  exact ⟨⟨b,c,d,e,f⟩, by ext <;> simp [hb, hc, hd, he', hf]⟩

private theorem descend (U : PurePair r T α (p ^ a)) [W.IsElliptic]
    (i : F →+* K) (hq : Nat.card F = p ^ a) :
    ∃ (V : WeierstrassCurve F) (D : VariableChange K), V.IsElliptic ∧ V.map i = D • W.map r ∧
      ((↑D.u : K) ^ 2) ^ p ^ a = (↑D.u : K) ^ 2 * U.c ∧ D.r ^ p ^ a + U.b = D.r * U.c := by
  obtain ⟨D, he, hd, hf⟩ := U.exists_change (by rw [← hq]; exact Finite.one_lt_card)
  obtain ⟨V, hv⟩ := curve_of_fixed i hq _ hf
  refine ⟨V, D, ?_, hv, he, hd⟩
  have h : IsUnit (V.map i).Δ := by rw [hv]; exact isUnit_Δ _
  rw [map_Δ, isUnit_iff_ne_zero, map_ne_zero_iff i i.injective] at h
  exact ⟨isUnit_iff_ne_zero.2 h⟩

end PurePair

end Descent

/-! ### Fixed abscissas under reduction -/

section Fixed

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {K F : Type*} [Field K] [Field F] {O : ValuationSubring ℂ} {r : O →+* K}
  {L : PeriodPair} {W : WeierstrassCurve O} {T : TorusParam L (W.map O.subtype)}
  {p a q : ℕ} {α : ℂ}

/-- A complex root of a polynomial over `O` with unit leading coefficient lies in `O`. -/
public lemma root_lift {P : O[X]} (h : IsUnit P.leadingCoeff) {x : ℂ}
    (he : (P.map O.subtype).eval x = 0) : ∃ z : O, O.subtype z = x := by
  apply (IsIntegrallyClosed.isIntegral_iff (R := O) (x := x)).1
  refine ⟨_, monic_of_isUnit_leadingCoeff_inv_smul h, ?_⟩
  have h' : aeval x P = 0 := by rw [aeval_def]; rwa [eval_map] at he
  rw [← aeval_def, Units.smul_def, map_smul, h', smul_zero]

private lemma root_lift_injective {P : O[X]} {x y : O}
    (hx : (P.map O.subtype).eval (O.subtype x) = 0)
    (hy : (P.map O.subtype).eval (O.subtype y) = 0)
    (hd : (derivative (P.map r)).eval (r x) ≠ 0) (he : r x = r y) : x = y := by
  rw [eval_map_apply, map_eq_zero_iff O.subtype O.subtype_injective] at hx hy
  by_contra hxy
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (show P.IsRoot x from hx)
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at hy
  have he' := hy.resolve_left (sub_ne_zero.2 (Ne.symm hxy))
  apply hd
  rw [hQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, derivative_mul, eval_add,
    eval_mul, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
    he, eval_map_apply, he', map_zero, mul_zero]

namespace PurePair

private def fixedPoly (U : PurePair r T α q) : O[X] := U.A - X * U.B

private lemma fixedPoly_map (U : PurePair r T α q) :
    U.fixedPoly.map r = X ^ q + C U.b - X * C U.c := by
  rw [fixedPoly, Polynomial.map_sub, Polynomial.map_mul, map_X, U.redA, U.redB]

private lemma fixedPoly_unit [IsLocalHom r] (U : PurePair r T α q) (hq : 1 < q) :
    IsUnit U.fixedPoly.leadingCoeff := by
  have hA := U.f.num
  have hB := U.f.den
  rw [natDegree_map_eq_of_injective O.subtype_injective] at hA hB
  have hl : U.fixedPoly.natDegree ≤ q := by
    refine (natDegree_sub_le ..).trans (max_le hA.le (natDegree_mul_le.trans ?_))
    rw [natDegree_X]; omega
  have he : r (U.fixedPoly.coeff q) = 1 := by
    rw [← coeff_map, fixedPoly_map, coeff_sub, coeff_add, coeff_X_pow, coeff_C,
      mul_comm (X : K[X]) (C U.c), coeff_C_mul, coeff_X]
    simp [show q ≠ 0 by omega, show 1 ≠ q by omega]
  have hh : U.fixedPoly.natDegree = q := by
    refine le_antisymm hl (le_natDegree_of_ne_zero ?_)
    intro hh
    rw [hh, map_zero] at he
    exact zero_ne_one he
  rw [← isUnit_map_iff r, leadingCoeff, hh, he]
  exact isUnit_one

private lemma fixedPoly_deriv [CharP K p] (ha : 0 < a)
    (U : PurePair r T α (p ^ a)) (x : K) : (derivative (U.fixedPoly.map r)).eval x ≠ 0 := by
  rw [fixedPoly_map, derivative_sub, derivative_add, derivative_X_pow, derivative_C,
    derivative_mul, derivative_X, derivative_C, Nat.cast_pow, CharP.cast_eq_zero K p,
    zero_pow ha.ne', C_0, zero_mul, add_zero, one_mul, mul_zero, add_zero,
    zero_sub, eval_neg, eval_C]
  exact neg_ne_zero.2 U.hc

private lemma fixed_eval (U : PurePair r T α q) {z : ℂ} (hz : z ∉ L.lattice)
    (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z) :
    (U.fixedPoly.map O.subtype).eval (T.x z) = 0 := by
  have hn : α * z ∉ L.lattice := by
    intro he
    have h := T.zero _ he
    rcases hs with h' | h'
    · exact hz (T.eq_zero.1 (h'.symm.trans h))
    · exact hz (T.eq_zero.1 (neg_eq_zero.1 (h'.symm.trans h)))
  have hx : T.x (α * z) = T.x z := by
    apply (T.x_eq hn hz).2
    rw [← T.eq_zero, ← T.eq_zero, map_sub, map_add, sub_eq_zero, add_eq_zero_iff_eq_neg]
    rcases hs with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  rw [fixedPoly, Polynomial.map_sub, Polynomial.map_mul, map_X, eval_sub, eval_mul, eval_X,
    U.f.formula z hz hn, hx, sub_self]

private lemma integral_fixed [IsLocalHom r] (U : PurePair r T α q) (hq : 1 < q)
    {z : ℂ} (hz : z ∉ L.lattice) (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z) :
    ∃ x : O, O.subtype x = T.x z := root_lift (U.fixedPoly_unit hq) (U.fixed_eval hz hs)

private lemma fixed_inj [CharP K p] (U : PurePair r T α (p ^ a)) (ha : 0 < a)
    {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z)
    (hs' : T.Φ (α * w) = T.Φ w ∨ T.Φ (α * w) = -T.Φ w)
    {x y : O} (hx : O.subtype x = T.x z) (hy : O.subtype y = T.x w) (he : r x = r y) :
    T.x z = T.x w := by
  have h : x = y := root_lift_injective (P := U.fixedPoly) (by rw [hx]; exact U.fixed_eval hz hs)
    (by rw [hy]; exact U.fixed_eval hw hs') (U.fixedPoly_deriv ha _) he
  rw [← hx, ← hy, h]

end PurePair

private def absc {E : WeierstrassCurve K} (P : E.toAffine.Point) : K := P.xRep 0

@[simp]
private lemma absc_some {E : WeierstrassCurve K} {x y : K} (h : E.toAffine.Nonsingular x y) :
    absc (Point.some x y h) = x := rfl

@[simp] private lemma absc_neg {E : WeierstrassCurve K} (P : E.toAffine.Point) :
    absc (-P) = absc P := by rw [absc, Point.xRep_neg, absc]

private lemma sign_of_absc {E : WeierstrassCurve K} {P Q : E.toAffine.Point}
    (hp : P ≠ 0) (hq : Q ≠ 0) (he : absc P = absc Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v h' => exact Point.X_eq_iff.1 he

private lemma integral_y {x : O} {y : ℂ}
    (h : (W.map O.subtype).toAffine.Equation (O.subtype x) y) : ∃ v : O, O.subtype v = y := by
  let f : O[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
  have hm : f.Monic := by
    have hh : (C (W.a₁ * x + W.a₃) * X).natDegree < (X ^ 2 : O[X]).natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by simp)
    unfold f
    rw [Monic, leadingCoeff_sub_of_degree_lt, add_comm, leadingCoeff_add_of_degree_lt
      (degree_lt_degree hh), (monic_X_pow _).leadingCoeff]
    apply degree_lt_degree
    rw [natDegree_C, natDegree_add_eq_left_of_natDegree_lt hh, natDegree_X_pow]
    decide
  apply root_lift (P := f) (by rw [hm.leadingCoeff]; exact isUnit_one)
  rw [equation_iff] at h
  simp only [f, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul,
    map_pow, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆] at h ⊢
  linear_combination h

namespace TorusParam

variable [W.IsElliptic]

private lemma specialises {z : ℂ} (hz : z ∉ L.lattice) {x : O}
    (hx : O.subtype x = T.x z) : ∃ y : O, ∃ h : W.toAffine.Equation x y,
    T.Φ z = Point.some (O.subtype x) (O.subtype y)
      ((W.map O.subtype).toAffine.equation_iff_nonsingular.1 (h.map O.subtype)) := by
  obtain ⟨v, hv, he⟩ := T.some z hz
  have hv' : (W.map O.subtype).toAffine.Equation (O.subtype x) v := by rw [hx]; exact hv.1
  obtain ⟨y, rfl⟩ := integral_y hv'
  have h := (W.toAffine.map_equation O.subtype_injective x y).1 hv'
  refine ⟨y, h, ?_⟩
  rw [he, Point.some.injEq]
  exact ⟨hx.symm, rfl⟩

open scoped Classical in
private def red (T : TorusParam L (W.map O.subtype)) (r : O →+* K) (z : ℂ) :
    (W.map r).toAffine.Point :=
  if hz : z ∉ L.lattice then
    if hx : ∃ x : O, O.subtype x = T.x z then
      let h := specialises hz hx.choose_spec
      Point.some (r hx.choose) (r h.choose)
        ((W.map r).toAffine.equation_iff_nonsingular.1 (h.choose_spec.choose.map r))
    else 0
  else 0

private lemma red_zero (T : TorusParam L (W.map O.subtype)) (r : O →+* K)
    {z : ℂ} (hz : z ∈ L.lattice) : T.red r z = 0 := by simp [red, hz]

private lemma red_spec (T : TorusParam L (W.map O.subtype)) (r : O →+* K)
    {z : ℂ} (hz : z ∉ L.lattice) {x : O} (hx : O.subtype x = T.x z) :
    ∃ y : O, ∃ h : W.toAffine.Equation x y,
      T.Φ z = Point.some (O.subtype x) (O.subtype y)
        ((W.map O.subtype).toAffine.equation_iff_nonsingular.1 (h.map O.subtype)) ∧
      T.red r z = Point.some (r x) (r y)
        ((W.map r).toAffine.equation_iff_nonsingular.1 (h.map r)) := by
  classical
  have hh : ∃ x : O, O.subtype x = T.x z := ⟨x, hx⟩
  have he : x = hh.choose := O.subtype_injective (hx.trans hh.choose_spec.symm)
  subst x
  let h := specialises hz hh.choose_spec
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  rw [red, dite_eq_left hz, dite_eq_left hh]

private lemma red_some (T : TorusParam L (W.map O.subtype)) (r : O →+* K)
    {z : ℂ} {x y : O} {h : W.toAffine.Equation x y}
    (he : T.Φ z = Point.some (O.subtype x) (O.subtype y)
      ((W.map O.subtype).toAffine.equation_iff_nonsingular.1 (h.map O.subtype))) :
    T.red r z = Point.some (r x) (r y)
        ((W.map r).toAffine.equation_iff_nonsingular.1 (h.map r)) := by
  have hz : z ∉ L.lattice := fun h => Point.some_ne_zero _ (he.symm.trans (T.zero z h))
  obtain ⟨v, hv, he'⟩ := T.some z hz
  have hx : O.subtype x = T.x z := (Point.some.inj (he.symm.trans he')).1
  obtain ⟨v', hv', he'', hr⟩ := T.red_spec r hz hx
  obtain rfl := O.subtype_injective (Point.some.inj (he.symm.trans he'')).2
  exact hr

end TorusParam

namespace TorusParam

variable [W.IsElliptic]

private lemma red_ne_zero_iff (T : TorusParam L (W.map O.subtype)) (r : O →+* K) {z : ℂ} :
    T.red r z ≠ 0 ↔ z ∉ L.lattice ∧ ∃ x : O, O.subtype x = T.x z := by
  constructor
  · intro h
    have hz : z ∉ L.lattice := fun he => h (T.red_zero r he)
    refine ⟨hz, by_contradiction fun he => h ?_⟩
    rw [red, dite_eq_left hz, dite_eq_right he]
  · rintro ⟨hz, x, hx⟩
    obtain ⟨y, h, -, he⟩ := T.red_spec r hz hx
    rw [he]
    exact Point.some_ne_zero _

private lemma red_absc (T : TorusParam L (W.map O.subtype)) (r : O →+* K)
    {z : ℂ} (hz : z ∉ L.lattice) {x : O} (hx : O.subtype x = T.x z) :
    absc (T.red r z) = r x := by
  obtain ⟨y, h, -, he⟩ := T.red_spec r hz hx
  rw [he, absc_some]

private lemma red_congr (T : TorusParam L (W.map O.subtype)) (r : O →+* K)
    {z w : ℂ} (hz : T.red r z ≠ 0) (h : T.Φ w = T.Φ z) : T.red r w = T.red r z := by
  obtain ⟨hz', x, hx⟩ := (T.red_ne_zero_iff r).1 hz
  obtain ⟨y, hy, he, he'⟩ := T.red_spec r hz' hx
  rw [he', T.red_some r (h := hy) (h.trans he)]

private lemma red_neg_of_eq (T : TorusParam L (W.map O.subtype)) (r : O →+* K)
    {z w : ℂ} (hz : T.red r z ≠ 0) (h : T.Φ w = -T.Φ z) : T.red r w = -T.red r z := by
  obtain ⟨hz', x, hx⟩ := (T.red_ne_zero_iff r).1 hz
  obtain ⟨y, hy, he, he'⟩ := T.red_spec r hz' hx
  have hn := (W.toAffine.equation_neg x y).2 hy
  have hh : T.Φ w = Point.some (O.subtype x) (O.subtype (W.toAffine.negY x y))
      ((W.map O.subtype).toAffine.equation_iff_nonsingular.1 (hn.map O.subtype)) := by
    rw [h, he, Point.neg_some, Point.some.injEq]
    exact ⟨rfl, W.toAffine.map_negY O.subtype x y⟩
  rw [he', T.red_some r (h := hn) hh, Point.neg_some, Point.some.injEq]
  exact ⟨rfl, (W.toAffine.map_negY r x y).symm⟩

omit [W.IsElliptic] in
private lemma slope_lift {x₁ y₁ x₂ y₂ s : O} (h : s * (x₁ - x₂) = y₁ - y₂)
    (k : O →+* K) (hx : k x₁ ≠ k x₂) [DecidableEq K] :
    (W.map k).toAffine.slope (k x₁) (k x₂) (k y₁) (k y₂) = k s := by
  rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx), ← map_sub, ← map_sub, ← map_mul, h]

private lemma red_add [IsLocalHom r] [DecidableEq K] (T : TorusParam L (W.map O.subtype))
    {z w : ℂ} (hz : T.red r z ≠ 0) (hw : T.red r w ≠ 0)
    (hne : absc (T.red r z) ≠ absc (T.red r w)) :
    T.red r (z + w) = T.red r z + T.red r w := by
  obtain ⟨hz', x, hx⟩ := (T.red_ne_zero_iff r).1 hz
  obtain ⟨hw', u, hu⟩ := (T.red_ne_zero_iff r).1 hw
  obtain ⟨y, hy, he, he'⟩ := T.red_spec r hz' hx
  obtain ⟨v, hv, hf, hf'⟩ := T.red_spec r hw' hu
  rw [he', hf', absc_some, absc_some] at hne
  have hunit : IsUnit (x - u) := (isUnit_map_iff r _).1 (by
    rw [map_sub]; exact isUnit_iff_ne_zero.2 (sub_ne_zero.mpr hne))
  obtain ⟨s, hs⟩ : x - u ∣ y - v := hunit.dvd
  have hs' : s * (x - u) = y - v := (mul_comm ..).trans hs.symm
  have hx' : O.subtype x ≠ O.subtype u := fun e => hne (congrArg r (O.subtype_injective e))
  let a := W.toAffine.addX x u s
  let b := W.toAffine.addY x u y s
  have h₁ : ∃ h, T.Φ (z + w) = Point.some (O.subtype a) (O.subtype b) h := by
    rw [map_add, he, hf, Point.add_of_X_ne hx']
    suffices ∀ {i j : ℂ} (h : (W.map O.subtype).toAffine.Nonsingular i j), i = O.subtype a →
        j = O.subtype b → ∃ h', Point.some i j h = Point.some (O.subtype a) (O.subtype b) h' by
      apply this
      · rw [slope_lift hs' _ hx']; exact W.toAffine.map_addX _ _ _ _
      · rw [slope_lift hs' _ hx']; exact W.toAffine.map_addY _ _ _ _ _
    rintro _ _ h rfl rfl
    exact ⟨h, rfl⟩
  obtain ⟨h, hh⟩ := h₁
  have hh' := (W.toAffine.map_equation O.subtype_injective a b).1 h.1
  rw [T.red_some r (h := hh') hh, he', hf', Point.add_of_X_ne hne, Point.some.injEq,
    slope_lift hs' _ hne]
  exact ⟨(W.toAffine.map_addX _ _ _ _).symm, (W.toAffine.map_addY _ _ _ _ _).symm⟩

end TorusParam

namespace PurePair

variable [W.IsElliptic] [IsLocalHom r]

private lemma red_vanish (U : PurePair r T α q) (hq : 1 < q) {z : ℂ}
    (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z) :
    T.red r z = 0 ↔ T.Φ z = 0 := by
  rw [T.eq_zero]
  exact ⟨fun he => by_contradiction fun hz => (T.red_ne_zero_iff r).2
    ⟨hz, U.integral_fixed hq hz hs⟩ he, T.red_zero r⟩

private lemma red_neq [IsAlgClosed K] (U : PurePair r T α q)
    (hq : 1 < q) {z : ℂ} (hz : z ∉ L.lattice)
    (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z) (hne : T.Φ z ≠ -T.Φ z) :
    T.red r z ≠ -T.red r z := by
  classical
  have hz' : (2 : ℂ) * z ∉ L.lattice := by
    rw [← T.eq_zero, two_mul, map_add, add_eq_zero_iff_eq_neg]
    exact hne
  have hs' : T.Φ (α * (2 * z)) = T.Φ (2 * z) ∨ T.Φ (α * (2 * z)) = -T.Φ (2 * z) := by
    rw [two_mul, mul_add, map_add, map_add]
    rcases hs with h | h
    · left; rw [h]
    · right; rw [h, neg_add_rev]
  obtain ⟨x, hx⟩ := U.integral_fixed hq hz hs
  obtain ⟨y, hy⟩ := U.integral_fixed hq hz' hs'
  have he : (W.Φ 2).eval x = y * (W.ΨSq 2).eval x := by
    apply O.subtype_injective
    rw [map_mul, ← eval_map_apply, ← eval_map_apply, ← map_Φ, ← map_ΨSq, hx, hy]
    exact (Represents.mulBy T (n := 2) two_pos).formula z hz hz'
  have he' := congrArg r he
  rw [map_mul, ← eval_map_apply, ← eval_map_apply, ← map_Φ, ← map_ΨSq] at he'
  obtain ⟨v, hv, -, h⟩ := T.red_spec r hz hx
  intro hneg
  have hx' : 2 • T.red r z = 0 := by rw [two_nsmul, add_eq_zero_iff_eq_neg]; exact hneg
  have key : ∀ {x₁ y₁ : K} (H : (W.map r).toAffine.Nonsingular x₁ y₁),
      (2 : ℕ) • Point.some x₁ y₁ H = 0 ↔ ((W.map r).ΨSq (2 : ℕ)).eval x₁ = 0 := by
    intro x₁ y₁ H
    rw [← (W.map r).evalEval_ψ_sq H.1 ((2 : ℕ) : ℤ), pow_eq_zero_iff two_ne_zero,
      ← Point.smul_some_eq_zero_iff (W.map r) H, natCast_zsmul]
  rw [h, key, Nat.cast_ofNat] at hx'
  rw [hx', mul_zero] at he'
  have hc : IsCoprime ((W.map r).Φ (2 : ℕ)) ((W.map r).ΨSq (2 : ℕ)) :=
    (W.map r).isCoprime_Φ_ΨSq (K := K) (n := 2) two_pos
  have hq : ((W.map r).ΨSq (2 : ℕ)).eval (r x) ≠ 0 :=
    (Polynomial.aeval_ne_zero_of_isCoprime hc (r x)).resolve_left (fun hn => hn he')
  exact hq hx'

private lemma reduction_injective [IsAlgClosed K] [CharP K p]
    (U : PurePair r T α (p ^ a)) (ha : 0 < a) (hq : 1 < p ^ a) {z w : ℂ}
    (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z)
    (hs' : T.Φ (α * w) = T.Φ w ∨ T.Φ (α * w) = -T.Φ w)
    (he : T.red r z = T.red r w) : T.Φ z = T.Φ w := by
  classical
  by_cases h : T.red r z = 0
  · exact ((U.red_vanish hq hs).1 h).trans ((U.red_vanish hq hs').1 (he.symm.trans h)).symm
  obtain ⟨hz, x, hx⟩ := (T.red_ne_zero_iff r).1 h
  obtain ⟨hw, y, hy⟩ := (T.red_ne_zero_iff r).1 (he ▸ h : T.red r w ≠ 0)
  have hxy : r x = r y := by rw [← T.red_absc r hz hx, ← T.red_absc r hw hy, he]
  have he' := (T.x_eq hz hw).1 (U.fixed_inj ha hz hw hs hs' hx hy hxy)
  rw [← T.eq_zero, ← T.eq_zero, map_sub, map_add, sub_eq_zero, add_eq_zero_iff_eq_neg] at he'
  rcases he' with h' | h'
  · exact h'.symm
  · have hr := he.trans (T.red_neg_of_eq r h h')
    have hneg : T.Φ z = -T.Φ z := by_contradiction fun hh => U.red_neq hq hz hs hh hr
    exact hneg.trans h'.symm

end PurePair

end Fixed

/-! ### Frobenius signs of the two kernels -/

section Signs

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {K F : Type*} [Field K] [Field F] {O : ValuationSubring ℂ} {r : O →+* K}
  {L : PeriodPair} {W : WeierstrassCurve O} {T : TorusParam L (W.map O.subtype)}
  {p a q : ℕ} {α : ℂ}

namespace PurePair

variable [W.IsElliptic] [DecidableEq K]

private lemma compare (U : PurePair r T α q)
    (τ : (W.map r).toAffine.Point →+ (W.map r).toAffine.Point) (ht : Function.Injective τ)
    (hτ : ∀ P ≠ 0, absc P ^ q + U.b = absc (τ P) * U.c)
    {z : ℂ} (hz : T.red r z ≠ 0) (hz' : T.red r (α * z) ≠ 0) :
    τ (T.red r z) = T.red r (α * z) ∨ τ (T.red r z) = -T.red r (α * z) := by
  obtain ⟨h₁, x, hx⟩ := (T.red_ne_zero_iff r).1 hz
  obtain ⟨h₂, y, hy⟩ := (T.red_ne_zero_iff r).1 hz'
  have he : U.A.eval x = y * U.B.eval x := by
    apply O.subtype_injective
    rw [map_mul, ← eval_map_apply, ← eval_map_apply, hx, hy, U.f.formula _ h₁ h₂]
  have hr := congrArg r he
  rw [map_mul, ← eval_map_apply, ← eval_map_apply, U.redA, U.redB, eval_add, eval_pow,
    eval_X, eval_C, eval_C] at hr
  refine sign_of_absc (fun h => hz (ht (h.trans (map_zero τ).symm))) hz' ?_
  apply mul_right_cancel₀ U.hc
  rw [← hτ _ hz, T.red_absc r h₁ hx, T.red_absc r h₂ hy, hr]

omit [DecidableEq K] in
private lemma red_sign (T : TorusParam L (W.map O.subtype)) (r : O →+* K) {z : ℂ}
    (hz : T.red r z ≠ 0) (h : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z) :
    T.red r (α * z) = T.red r z ∨ T.red r (α * z) = -T.red r z :=
  h.imp (T.red_congr r hz) (T.red_neg_of_eq r hz)

private lemma distinct_sum {E : WeierstrassCurve K} {P Q : E.toAffine.Point}
    (h : absc P ≠ absc Q) : P + Q ≠ 0 := by
  rw [Ne, add_eq_zero_iff_eq_neg]
  exact fun he => h (by rw [he, absc_neg])

private lemma compare_pair [IsLocalHom r] (U : PurePair r T α q)
    (τ : (W.map r).toAffine.Point →+ (W.map r).toAffine.Point) (ht : Function.Injective τ)
    (hτ : ∀ P ≠ 0, absc P ^ q + U.b = absc (τ P) * U.c)
    {z w : ℂ} (hz : T.red r z ≠ 0) (hw : T.red r w ≠ 0)
    (hs : T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z)
    (hs' : T.Φ (α * w) = T.Φ w ∨ T.Φ (α * w) = -T.Φ w)
    (hne : absc (T.red r z) ≠ absc (T.red r w))
    (h : τ (T.red r z) ≠ T.red r (α * z)) (g : τ (T.red r w) ≠ -T.red r (α * w)) : False := by
  have hz' := red_sign T r hz hs
  have hw' := red_sign T r hw hs'
  have hx : T.red r (α * z) ≠ 0 := by rcases hz' with e | e <;> simp [e, hz]
  have hy : T.red r (α * w) ≠ 0 := by rcases hw' with e | e <;> simp [e, hw]
  have hne' : absc (T.red r (α * z)) ≠ absc (T.red r (α * w)) := by
    rcases hz' with e | e <;> rcases hw' with f | f <;> simpa only [e, f, absc_neg] using hne
  have he := (U.compare τ ht hτ hz hx).resolve_left h
  have hf := (U.compare τ ht hτ hw hy).resolve_right g
  have h₁ := T.red_add hz hw hne
  have h₂ := T.red_add hx hy hne'
  have hh := U.compare τ ht hτ (z := z + w) (by rw [h₁]; exact distinct_sum hne)
    (by rw [mul_add, h₂]; exact distinct_sum hne')
  rw [h₁, mul_add, h₂, map_add] at hh
  rcases hh with hh | hh
  · exact h (add_right_cancel (hh.trans (by rw [hf])))
  · rw [neg_add, ← he] at hh
    exact g (add_left_cancel hh)

private theorem common_sign [IsLocalHom r] [CharP K p]
    (U : PurePair r T α (p ^ a)) (ha : 0 < a) (hq : 1 < p ^ a)
    (τ : (W.map r).toAffine.Point →+ (W.map r).toAffine.Point) (ht : Function.Injective τ)
    (hτ : ∀ P ≠ 0, absc P ^ p ^ a + U.b = absc (τ P) * U.c) :
    (∀ z, T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z → τ (T.red r z) = T.red r (α * z)) ∨
    (∀ z, T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z → τ (T.red r z) = -T.red r (α * z)) := by
  by_contra! hh
  obtain ⟨⟨z, hs, h⟩, ⟨w, hs', g⟩⟩ := hh
  have h0 (u : ℂ) (hu : T.red r u = 0)
      (he : T.Φ (α * u) = T.Φ u ∨ T.Φ (α * u) = -T.Φ u) : T.red r (α * u) = 0 := by
    rw [(U.red_vanish hq he).1 hu, neg_zero, or_self] at he
    exact T.red_zero r (T.eq_zero.1 he)
  have hz : T.red r z ≠ 0 := fun e => h (by rw [h0 z e hs, e, map_zero])
  have hw : T.red r w ≠ 0 := fun e => g (by rw [h0 w e hs', e, map_zero, neg_zero])
  by_cases hn : absc (T.red r z) = absc (T.red r w)
  · obtain ⟨hz', x, hx⟩ := (T.red_ne_zero_iff r).1 hz
    obtain ⟨hw', y, hy⟩ := (T.red_ne_zero_iff r).1 hw
    rw [T.red_absc r hz' hx, T.red_absc r hw' hy] at hn
    have e := (T.x_eq hz' hw').1 (U.fixed_inj ha hz' hw' hs hs' hx hy hn)
    have hwz : T.red r (α * z) ≠ 0 := by
      rcases red_sign T r hz hs with e | e <;> simp [e, hz]
    have hg := (U.compare τ ht hτ hw (by
      rcases red_sign T r hw hs' with e | e <;> simp [e, hw])).resolve_right g
    rcases e with e | e
    · have e' := U.f.stable _ e
      rw [mul_sub, ← T.eq_zero, map_sub, sub_eq_zero] at e'
      rw [← T.eq_zero, map_sub, sub_eq_zero] at e
      exact h (by rw [← T.red_congr r hz e, hg, T.red_congr r hwz e'])
    · have e' := U.f.stable _ e
      rw [mul_add, ← T.eq_zero, map_add, add_eq_zero_iff_eq_neg] at e'
      rw [← T.eq_zero, map_add, add_eq_zero_iff_eq_neg] at e
      rw [T.red_neg_of_eq r hz e, T.red_neg_of_eq r hwz e', map_neg, neg_inj] at hg
      exact h hg
  · exact U.compare_pair τ ht hτ hz hw hs hs' hn h g

end PurePair

private def withSign {G : Type*} [Neg G] (b : Bool) (x : G) : G := if b then x else -x

private def Eigen {G : Type*} [AddGroup G] (τ : G →+ G) (b : Bool) :=
  {P : G // τ P = withSign b P}

private lemma kernel_rep {n : ℕ} {ξ : ℂ} (h : TorusScalar L ξ n) (i : Fin n) :
    ξ * ((i.val : ℂ) / ξ) ∈ L.lattice := by
  exact (h.preimage _).2 ⟨i.val, Finset.mem_range.2 i.isLt, by simp⟩

private lemma kernel_injective {n : ℕ} {ξ : ℂ} (h : TorusScalar L ξ n)
    (T : TorusParam L (W.map O.subtype)) :
    Function.Injective (fun i : Fin n => T.Φ ((i.val : ℂ) / ξ)) := by
  intro i j he
  have hm : (i.val : ℂ) / ξ - (j.val : ℂ) / ξ ∈ L.lattice := by
    rw [← T.eq_zero, map_sub, sub_eq_zero]; exact he
  rw [← sub_div] at hm
  have hd : (n : ℤ) ∣ (i.val : ℤ) - j.val := (h.period _).1 (by push_cast; exact hm)
  apply Fin.ext
  by_contra hij
  rcases lt_or_gt_of_ne hij with hl | hl
  · have := Int.le_of_dvd (by omega : 0 < (j.val : ℤ) - i.val) (by
      rw [← neg_sub]; exact dvd_neg.2 hd : (n : ℤ) ∣ (j.val : ℤ) - i.val)
    omega
  · have := Int.le_of_dvd (by omega : 0 < (i.val : ℤ) - j.val) hd
    omega

namespace PurePair

variable [W.IsElliptic] [DecidableEq K] [IsAlgClosed K] [IsLocalHom r] [CharP K p]

private lemma eigen_lower (U : PurePair r T α (p ^ a)) (ha : 0 < a) (hq : 1 < p ^ a)
    (τ : (W.map r).toAffine.Point →+ (W.map r).toAffine.Point)
    (hf : ∀ b, Finite (Eigen τ b)) {n : ℕ} {ξ : ℂ} (h : TorusScalar L ξ n)
    (b : Bool) (hs : ∀ z, ξ * z ∈ L.lattice →
      (T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z) ∧ τ (T.red r z) = withSign b (T.red r z)) :
    n ≤ Nat.card (Eigen τ b) := by
  let f : Fin n → Eigen τ b := fun i =>
    ⟨T.red r ((i.val : ℂ) / ξ), (hs _ (kernel_rep h i)).2⟩
  have hi : Function.Injective f := by
    intro i j he
    apply kernel_injective h T
    exact U.reduction_injective ha hq (hs _ (kernel_rep h i)).1 (hs _ (kernel_rep h j)).1
      (congrArg (fun x : Eigen τ b => x.val) he)
  have := hf b
  simpa using Nat.card_le_card_of_injective f hi

private theorem lower_bounds (U : PurePair r T α (p ^ a)) (ha : 0 < a) (hq : 1 < p ^ a)
    (τ : (W.map r).toAffine.Point →+ (W.map r).toAffine.Point) (ht : Function.Injective τ)
    (hτ : ∀ P ≠ 0, absc P ^ p ^ a + U.b = absc (τ P) * U.c)
    (hf : ∀ b, Finite (Eigen τ b)) {m n : ℕ}
    (hm : TorusScalar L (α - 1) m) (hn : TorusScalar L (α + 1) n) :
    ∃ b : Bool, m ≤ Nat.card (Eigen τ b) ∧ n ≤ Nat.card (Eigen τ (!b)) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ z, T.Φ (α * z) = T.Φ z ∨ T.Φ (α * z) = -T.Φ z →
      τ (T.red r z) = withSign b (T.red r (α * z)) := by
    rcases U.common_sign ha hq τ ht hτ with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨b, U.eigen_lower ha hq τ hf hm b ?_, U.eigen_lower ha hq τ hf hn (!b) ?_⟩
  · intro z hz
    rw [sub_mul, one_mul, ← T.eq_zero, map_sub, sub_eq_zero] at hz
    refine ⟨Or.inl hz, ?_⟩
    by_cases he : T.red r z = 0
    · rw [he, map_zero]; simp [withSign]
    rw [hb z (Or.inl hz), T.red_congr r he hz]
  · intro z hz
    rw [add_mul, one_mul, ← T.eq_zero, map_add, add_eq_zero_iff_eq_neg] at hz
    refine ⟨Or.inr hz, ?_⟩
    by_cases he : T.red r z = 0
    · rw [he, map_zero]; simp [withSign]
    rw [hb z (Or.inr hz), T.red_neg_of_eq r he hz]
    cases b <;> simp [withSign]

end PurePair

end Signs

/-! ### Counting Frobenius eigenspaces -/

section Lattice

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable {K F : Type*} [Field K] [Field F] {O : ValuationSubring ℂ} {r : O →+* K}
  {L : PeriodPair} {W : WeierstrassCurve O} {T : TorusParam L (W.map O.subtype)}
  {p a q : ℕ} {α : ℂ}

section Count

variable {G : Type*} [AddCommGroup G] {τ : G →+ G}

private lemma encode_eigen {J : Type*} (idx : (Σ b : Bool, Eigen τ b) → J)
    (he : ∀ x y, idx x = idx y → x.2.val = y.2.val ∨ x.2.val = -y.2.val) :
    ∃ f : (Σ b : Bool, Eigen τ b) → J × Bool, Function.Injective f := by
  classical
  let H := Σ b : Bool, Eigen τ b
  let p : H → G := fun x => x.2.val
  have hex (i : J) : ∃ z : G, ∀ x : H, idx x = i → p x = z ∨ p x = -z := by
    by_cases h : ∃ x, idx x = i
    · obtain ⟨y, rfl⟩ := h
      exact ⟨p y, fun x => he x y⟩
    exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  choose base hb using hex
  let tag (x : H) := if p x = -p x then x.1 else decide (p x = base (idx x))
  have hsame (x y : H) (hp : p x = p y) (ht : tag x = tag y) : x = y := by
    have hi : x.1 = y.1 := by
      by_cases h : p x = -p x
      · have h' : p y = -p y := hp ▸ h
        unfold tag at ht
        rwa [ite_eq_left h, ite_eq_left h'] at ht
      have hx : τ (p x) = withSign x.1 (p x) := x.2.property
      have hy : τ (p y) = withSign y.1 (p y) := y.2.property
      rw [← hp, hx] at hy
      cases e1 : x.1 <;> cases e2 : y.1 <;> simp [withSign, e1, e2, h, Ne.symm h] at hy ⊢
    rcases x with ⟨b, x⟩
    rcases y with ⟨c, y⟩
    change b = c at hi
    subst c
    exact congrArg (Sigma.mk b) (Subtype.ext hp)
  refine ⟨fun x => (idx x, tag x), ?_⟩
  intro x y e
  obtain ⟨hi, ht⟩ := Prod.mk.inj e
  refine hsame x y ?_ ht
  rcases (show p x = p y ∨ p x = -p y from he x y hi) with h | h
  · exact h
  by_contra hn
  have hx : p x ≠ -p x := by rw [h, neg_neg]; exact (show -p y ≠ p y from h ▸ hn)
  have hy : p y ≠ -p y := fun h' => hn (h.trans h'.symm)
  have hiff : p x = base (idx x) ↔ p y = base (idx x) := by
    simpa [tag, hx, hy, ← hi] using ht
  rcases hb (idx x) x rfl with e | e
  · exact hn (e.trans (hiff.1 e).symm)
  · have he' : p y = base (idx x) := neg_injective (h.symm.trans e)
    exact hn ((hiff.2 he').trans he'.symm)

private lemma eigen_bound {J : Type*} [Finite J] (idx : (Σ b : Bool, Eigen τ b) → J)
    (he : ∀ x y, idx x = idx y → x.2.val = y.2.val ∨ x.2.val = -y.2.val) :
    (∀ b, Finite (Eigen τ b)) ∧
      Nat.card (Eigen τ true) + Nat.card (Eigen τ false) ≤ 2 * Nat.card J := by
  obtain ⟨f, hf⟩ := encode_eigen idx he
  have : Finite (Σ b : Bool, Eigen τ b) := Finite.of_injective f hf
  have hh (b : Bool) : Finite (Eigen τ b) := Finite.of_injective (Sigma.mk b) sigma_mk_injective
  refine ⟨hh, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sigma, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Fintype.sum_bool, mul_comm] at h
  exact h

end Count

section Frobenius

variable [Finite F] [DecidableEq K] [hp : Fact p.Prime] [CharP K p]
  (V : WeierstrassCurve F) (i : F →+* K)

omit [DecidableEq K] in
private lemma pow_base (i : F →+* K) (x : F) : i x ^ Nat.card F = i x := by
  have := Fintype.ofFinite F
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma exists_frob (hq : Nat.card F = p ^ a) :
    ∃ τ : (V.map i).toAffine.Point →+ (V.map i).toAffine.Point, Function.Injective τ ∧
      ∀ (x y : K) (h : (V.map i).toAffine.Nonsingular x y),
        ∃ h', τ (Point.some x y h) = Point.some (x ^ Nat.card F) (y ^ Nat.card F) h' := by
  let σ := iterateFrobenius K p a
  have hσ (x : K) : σ x = x ^ Nat.card F := by rw [hq]; rfl
  have he : (V.map i).map σ = V.map i := by
    ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, hσ, pow_base]
  let f := mapPoint (W₀ := V.map i) σ
  let e := pointAddEquivOfEq he
  refine ⟨e.toAddMonoidHom.comp f, e.injective.comp (mapPoint_injective σ), ?_⟩
  intro x y h
  change ∃ h', e (f (Point.some x y h)) = Point.some _ _ h'
  rw [← hσ, ← hσ]
  exact ⟨_, pointAddEquivOfEq_some he ((V.map i).toAffine.map_nonsingular σ.injective x y |>.2 h)⟩

private lemma frob_count (τ : (V.map i).toAffine.Point →+ (V.map i).toAffine.Point)
    (hs : ∀ (x y : K) (h : (V.map i).toAffine.Nonsingular x y),
        ∃ h', τ (Point.some x y h) = Point.some (x ^ Nat.card F) (y ^ Nat.card F) h') :
    Nat.card (Eigen τ true) = Nat.card V.toAffine.Point := by
  classical
  let f := mapPoint (W₀ := V) i
  have hh (P : V.toAffine.Point) : τ (f P) = withSign true (f P) := by
    change τ (f P) = f P
    cases P with
    | zero => exact (map_zero τ)
    | some x y h =>
      obtain ⟨h', he⟩ := hs _ _ ((V.toAffine.map_nonsingular i.injective x y).2 h)
      change τ (Point.some (i x) (i y) ((V.toAffine.map_nonsingular i.injective x y).2 h)) =
        Point.some (i x) (i y) ((V.toAffine.map_nonsingular i.injective x y).2 h)
      rw [he, Point.some.injEq]
      exact ⟨pow_base i _, pow_base i _⟩
  let g : V.toAffine.Point → Eigen τ true := fun P => ⟨f P, hh P⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective g ?_)
  constructor
  · intro P Q h
    exact mapPoint_injective (W₀ := V) i (congrArg (fun R : Eigen τ true => R.val) h)
  · rintro ⟨P, hP⟩
    change τ P = P at hP
    cases P with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y h =>
      obtain ⟨h', he⟩ := hs x y h
      obtain ⟨hx, hy⟩ := Point.some.inj (he.symm.trans hP)
      obtain ⟨x, rfl⟩ := pow_card_descent i x hx
      obtain ⟨y, rfl⟩ := pow_card_descent i y hy
      exact ⟨Point.some x y ((V.toAffine.map_nonsingular i.injective x y).1 h), Subtype.ext rfl⟩

private lemma frob_sizes (τ : (V.map i).toAffine.Point →+ (V.map i).toAffine.Point)
    (hs : ∀ P ≠ 0, absc (τ P) = (absc P) ^ Nat.card F) :
    (∀ b, Finite (Eigen τ b)) ∧ Nat.card (Eigen τ true) + Nat.card (Eigen τ false) ≤
      2 * (Nat.card F + 1) := by
  have h (x : Σ b : Bool, Eigen τ b) : ∃ y : Option F,
      (y = none ∧ x.2.val = 0) ∨ (∃ v, y = some v ∧ x.2.val ≠ 0 ∧ absc x.2.val = i v) := by
    by_cases hz : x.2.val = 0
    · exact ⟨none, Or.inl ⟨rfl, hz⟩⟩
    have he := (hs _ hz).symm
    rw [x.2.property] at he
    have hf : absc x.2.val ^ Nat.card F = absc x.2.val := by
      rw [he]; unfold withSign; split <;> simp
    obtain ⟨v, hv⟩ := pow_card_descent i _ hf
    exact ⟨some v, Or.inr ⟨v, rfl, hz, hv.symm⟩⟩
  choose idx hidx using h
  have hh (x y : Σ b : Bool, Eigen τ b) (he : idx x = idx y) :
      x.2.val = y.2.val ∨ x.2.val = -y.2.val := by
    rcases hidx x with ⟨hx, hxp⟩ | ⟨v, hx, hxp, hv⟩ <;>
      rcases hidx y with ⟨hy, hyp⟩ | ⟨w, hy, hyp, hw⟩ <;> rw [hx, hy] at he
    · exact Or.inl (hxp.trans hyp.symm)
    · contradiction
    · contradiction
    · exact sign_of_absc hxp hyp (by rw [hv, hw, Option.some.inj he])
  have : Nat.card (Option F) = Nat.card F + 1 := by
    let _ := Fintype.ofFinite F
    simp [Nat.card_eq_fintype_card]
  rw [← this]
  exact eigen_bound idx hh

end Frobenius

private lemma conjugate_eigen {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (f : G →+ G) (τ : H →+ H) (he : ∀ P, τ (e P) = e (f P)) (b : Bool) :
    Nonempty (Eigen τ b ≃ Eigen f b) := by
  refine ⟨(Equiv.subtypeEquiv e.toEquiv ?_).symm⟩
  intro P
  change f P = withSign b P ↔ τ (e P) = withSign b (e P)
  rw [he, ← e.injective.eq_iff (a := f P)]
  cases b <;> simp [withSign]

private lemma variable_equiv [DecidableEq K] (V E : WeierstrassCurve K) (D : VariableChange K)
    (he : V = D • E) :
    ∃ e : V.toAffine.Point ≃+ E.toAffine.Point,
      ∀ P ≠ 0, absc (e P) = (↑D.u : K) ^ 2 * absc P + D.r := by
  subst V
  refine ⟨Point.variableChangeAddEquiv D E, fun P hP => ?_⟩
  cases P with
  | zero => exact (hP rfl).elim
  | some x y h => rw [Point.variableChangeAddEquiv_some, absc_some, absc_some]; rfl

namespace PurePair

variable [IsAlgClosed K] [IsLocalHom r] [W.IsElliptic] [hp : Fact p.Prime] [CharP K p]
  [Finite F]

private lemma count_bound (U : PurePair r T α (p ^ a)) (ha : 0 < a)
    (i : F →+* K) (hq : Nat.card F = p ^ a) (V : WeierstrassCurve F) (D : VariableChange K)
    (hv : V.map i = D • W.map r) (hu : ((↑D.u : K) ^ 2) ^ p ^ a = (↑D.u : K) ^ 2 * U.c)
    (hd : D.r ^ p ^ a + U.b = D.r * U.c)
    {m n : ℕ} (hm : TorusScalar L (α - 1) m) (hn : TorusScalar L (α + 1) n) :
    ∃ u v : ℕ, u + v ≤ 2 * (Nat.card F + 1) ∧ Nat.card V.toAffine.Point = u ∧
      ((m ≤ u ∧ n ≤ v) ∨ (m ≤ v ∧ n ≤ u)) := by
  classical
  obtain ⟨e, he⟩ := variable_equiv _ _ D hv
  obtain ⟨f, hf, hxy⟩ := exists_frob V i hq
  let τ := (e.toAddMonoidHom.comp f).comp e.symm.toAddMonoidHom
  have hi : Function.Injective τ := e.injective.comp (hf.comp e.symm.injective)
  have hτ (P) : τ (e P) = e (f P) := by simp [τ]
  have hx (P : (V.map i).toAffine.Point) (hP : P ≠ 0) : absc (f P) = (absc P) ^ Nat.card F := by
    cases P with
    | zero => exact (hP rfl).elim
    | some x y h => obtain ⟨h', hy⟩ := hxy x y h; rw [hy, absc_some, absc_some]
  have hτ' : ∀ P ≠ 0, absc P ^ p ^ a + U.b = absc (τ P) * U.c := by
    intro P hP
    obtain ⟨R, rfl⟩ := e.surjective P
    have hR : R ≠ 0 := fun h => hP (by rw [h, map_zero])
    have hR' : f R ≠ 0 := fun h => hR (hf (h.trans (map_zero f).symm))
    rw [hτ, he R hR, he _ hR', hx R hR, hq, add_pow_char_pow, mul_pow, hu]
    linear_combination hd
  have hcard := frob_count V i f hxy
  obtain ⟨hfin, hbound⟩ := frob_sizes V i f hx
  have heig (b) := (conjugate_eigen e f τ hτ b).some
  have ht (b) : Finite (Eigen τ b) := Finite.of_injective (heig b) (heig b).injective
  obtain ⟨b, h₁, h₂⟩ := U.lower_bounds ha (by rw [← hq]; exact Finite.one_lt_card) τ hi hτ' ht hm hn
  rw [Nat.card_congr (heig _)] at h₁ h₂
  refine ⟨_, _, hbound, hcard.symm, ?_⟩
  cases b
  · exact Or.inr ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩

private lemma realise (U : PurePair r T α (p ^ a)) (ha : 0 < a)
    (i : F →+* K) (hq : Nat.card F = p ^ a) {m n : ℕ}
    (hm : TorusScalar L (α - 1) m) (hn : TorusScalar L (α + 1) n)
    {t : ℤ} (hm' : (m : ℤ) = p ^ a + 1 - t) (hn' : (n : ℤ) = p ^ a + 1 + t) :
    ∃ V : WeierstrassCurve F, V.IsElliptic ∧
      (V.toAffine.frobeniusTrace = t ∨ V.toAffine.frobeniusTrace = -t) := by
  classical
  obtain ⟨V, D, hV, he, hu, hd⟩ := U.descend i hq
  obtain ⟨u, v, hh, hc, h⟩ := U.count_bound ha i hq V D he hu hd hm hn
  refine ⟨V, hV, ?_⟩
  rw [frobeniusTrace_eq, hc, hq, Nat.cast_pow]
  rw [hq] at hh
  rw [← Nat.cast_pow] at hm' hn' ⊢
  omega

end PurePair

section Lattice

variable [Finite F] [IsAlgClosed K] [Fact p.Prime] [CharP K p] [W.IsElliptic]
  {t : ℤ} [IsLocalHom r]

private lemma quadratic_scalar_case (U : PurePair r T α (p ^ a)) (ha : 0 < a)
    (i : F →+* K) (hq : Nat.card F = p ^ a) (h : QuadraticBasis L α)
    (he : α ^ 2 - (t : ℂ) * α + (p : ℂ) ^ a = 0)
    (h₁ : 0 < (p : ℤ) ^ a + 1 - t) (h₂ : 0 < (p : ℤ) ^ a + 1 + t) :
    ∃ V : WeierstrassCurve F, V.IsElliptic ∧
      (V.toAffine.frobeniusTrace = t ∨ V.toAffine.frobeniusTrace = -t) := by
  let m := ((p : ℤ) ^ a + 1 - t).toNat
  let n := ((p : ℤ) ^ a + 1 + t).toNat
  have hm : (m : ℤ) = (p : ℤ) ^ a + 1 - t := Int.toNat_of_nonneg h₁.le
  have hn : (n : ℤ) = (p : ℤ) ^ a + 1 + t := Int.toNat_of_nonneg h₂.le
  refine U.realise ha i hq ?_ ?_ hm hn
  · have h' : QuadraticBasis L (α - 1) := by simpa using h.sub_int 1
    apply h'.torusScalar (t := t - 2) (by omega)
    have h'' : (m : ℂ) = (p : ℂ) ^ a + 1 - t := by exact_mod_cast hm
    rw [h'']; push_cast; linear_combination he
  · have h' : QuadraticBasis L (α + 1) := by simpa using h.sub_int (-1)
    apply h'.torusScalar (t := t + 2) (by omega)
    have h'' : (n : ℂ) = (p : ℂ) ^ a + 1 + t := by exact_mod_cast hn
    rw [h'']; push_cast; linear_combination he

/-- If the lattice `ℤ + ℤ α`, with `α ^ 2 - t α + p ^ a = 0`, `t ^ 2 ≤ 4 p ^ a` and `p ∤ t` or
`t = 0`, `a = 1`, has the `j`-invariant of an elliptic curve over `O` with good reduction in
characteristic `p`, then `t` or `-t` is a Frobenius trace over `F`. -/
public theorem trace_of_integral_model (r : O →+* K) [IsLocalHom r] (ha : 0 < a)
    (i : F →+* K) (hq : Nat.card F = p ^ a) (h : QuadraticBasis L α)
    (he : α ^ 2 - (t : ℂ) * α + (p : ℂ) ^ a = 0)
    (hb : t ^ 2 ≤ 4 * (p : ℤ) ^ a) (hc : ¬(p : ℤ) ∣ t ∨ (t = 0 ∧ a = 1))
    (hj : (W.map O.subtype).j = L.jInvariant) :
    ∃ V : WeierstrassCurve F, V.IsElliptic ∧
      (V.toAffine.frobeniusTrace = t ∨ V.toAffine.frobeniusTrace = -t) := by
  have hq' : 1 < (p : ℤ) ^ a := by
    exact_mod_cast (show 1 < p ^ a by rw [← hq]; exact Finite.one_lt_card)
  have h₁ : 0 < (p : ℤ) ^ a + 1 - t := by nlinarith [sq_nonneg (t - 2)]
  have h₂ : 0 < (p : ℤ) ^ a + 1 + t := by nlinarith [sq_nonneg (t + 2)]
  let γ := (t : ℂ) - α
  have he' : γ ^ 2 - (t : ℂ) * γ + (p : ℂ) ^ a = 0 := by unfold γ; linear_combination he
  have hprod : γ * α = (↑(p ^ a : ℕ) : ℂ) := by unfold γ; push_cast; linear_combination -he
  have ht : α + γ = t := by unfold γ; ring
  have h' := h.int_sub t
  have hp := pow_pos (Fact.out : p.Prime).pos a
  obtain ⟨T⟩ := TorusParam.nonempty_of_j_eq hj
  rcases PurePair.exists_of_pair r ha T (h.torusScalar (t := t) hp (by push_cast; exact he))
      (h'.torusScalar (t := t) hp (by push_cast; exact he')) hprod ht hc with ⟨⟨U⟩⟩ | ⟨⟨U⟩⟩
  · exact quadratic_scalar_case U ha i hq h he h₁ h₂
  · exact quadratic_scalar_case U ha i hq h' he' h₁ h₂

end Lattice

end Lattice

end MetaMathlibExt.OrdinaryTraces.Internal
