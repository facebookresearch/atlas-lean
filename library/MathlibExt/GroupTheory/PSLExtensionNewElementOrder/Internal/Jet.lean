/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Vanishing under graded translations

Over an infinite field, `vanishing` concerns a uniformly degree-bounded family `P` of polynomials
indexed by a monoid, with root maps sending zero to the identity. It uses generation by simple
factors, a conjugation formula for their translates, and polynomial dependence along the resulting
words. Graded translation identities on a nonempty finite parameter set and simple right-translate
degrees below its size propagate `P 1 = 0` to the whole family.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet

open Polynomial

variable {K : Type} [Field K] [Infinite K]

omit [Field K] [Infinite K] in
private lemma prod_divides {R : Type} [CommRing R] [IsDomain R] (s : Finset K)
    (f : K → R) (hi : Function.Injective f) (P : R[X])
    (h : ∀ a ∈ s, P.eval (f a) = 0) : (∏ a ∈ s, (X - C (f a))) ∣ P := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr (show IsRoot P (f a) from h a (by simp)))
    rw [Finset.prod_insert ha, hQ]
    apply mul_dvd_mul_left
    apply ih
    intro b hb
    have h' := h b (Finset.mem_insert_of_mem hb)
    rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at h'
    exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr (hi.ne (by exact fun h => ha (h ▸ hb))))

omit [Infinite K] in
private lemma swap_eval (P : K[X][X]) (x y : K) :
    (Bivariate.swap P).evalEval x y = P.evalEval y x := by
  rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval y x]
  exact Bivariate.aevalAeval_swap x y P

omit [Infinite K] in
private lemma reflect_eval {D : ℕ} {P : K[X][X]} (h : P.natDegree ≤ D)
    (x z : K) (hz : z ≠ 0) : (reflect D P).evalEval x z * (z⁻¹) ^ D = P.evalEval x z⁻¹ := by
  let : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (evalRingHom x) (z⁻¹) D P h
  rwa [invOf_eq_inv, inv_inv, eval₂_evalRingHom] at he

private theorem scaled {d D : ℕ} (hd : 0 < d) (s : Finset K) (P : K[X][X]) (h : P.natDegree ≤ D)
    (hp : ∀ a ∈ s, ∀ z : K, z ≠ 0 → P.evalEval (a * z ^ d) z⁻¹ = P.evalEval 0 z⁻¹) :
    X ^ s.card ∣ P.coeff D - C ((P.coeff D).eval 0) := by
  let Q := Bivariate.swap (reflect D P)
  let f (a : K) := C a * X^d
  have hf : Function.Injective f := fun a b he =>
    C_injective (mul_right_cancel₀ (pow_ne_zero d X_ne_zero) he)
  have hz (a : K) (ha : a ∈ s) : (Q - C (Q.eval 0)).eval (f a) = 0 := by
    rw [eval_sub, eval_C, sub_eq_zero]
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro z hz
    have hz' : z ≠ 0 := hz.2
    change (Q.eval (f a)).eval z = (Q.eval 0).eval z
    have he (t : K[X]) : (Q.eval t).eval z = Q.evalEval z (t.eval z) := by
      rw [← eval₂_evalRingHom]
      exact (eval₂_at_apply (p := Q) (evalRingHom z) t).symm
    rw [he, he, eval_zero, show (f a).eval z = a * z^d by simp [f]]
    unfold Q
    rw [swap_eval, swap_eval]
    apply mul_right_cancel₀ (pow_ne_zero D (inv_ne_zero hz'))
    rw [reflect_eval h _ _ hz', reflect_eval h _ _ hz', hp a ha _ hz']
  have hdvd := Polynomial.map_dvd (evalRingHom (0 : K)) (prod_divides s f hf _ hz)
  have hm : Q.map (evalRingHom 0) = P.coeff D := by
    apply Polynomial.funext
    intro t
    rw [map_evalRingHom_eval]
    unfold Q
    rw [swap_eval, ← map_evalRingHom_eval, ← coeff_zero_eq_eval_zero, coeff_map,
      coeff_reflect, revAt_le (Nat.zero_le D), Nat.sub_zero]
    rfl
  have hc : (evalRingHom (0 : K)) (Q.eval 0) = (P.coeff D).eval 0 := by
    rw [← hm, eval_zero_map]
  simpa [Polynomial.map_prod, f, hd.ne', hm, hc] using hdvd

private lemma degree_of_eval {D : ℕ} (P : K[X][X])
    (h : ∀ t : K, (P.map (evalRingHom t)).natDegree ≤ D) : P.natDegree ≤ D := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  apply Polynomial.funext
  intro t
  have ht := natDegree_le_iff_coeff_eq_zero.mp (h t) i hi
  rw [coeff_map] at ht
  rw [eval_zero]; exact ht

private lemma diagonal {q : ℕ} (P : K[X][X]) (c : K)
    (h : ∀ t : K, X ^ q ∣ P.map (evalRingHom t)) :
    ∃ W : K[X], X ^ q ∣ W ∧ ∀ t, W.eval t = P.evalEval t (c * t) := by
  have h' : X ^ q ∣ P := by
    rw [X_pow_dvd_iff]
    intro i hi
    apply Polynomial.funext
    intro t
    have ht := X_pow_dvd_iff.mp (h t) i hi
    rw [coeff_map] at ht
    rw [eval_zero]; exact ht
  refine ⟨P.eval (C c * X), ?_, ?_⟩
  · have hv := eval_dvd (x := C c * X) h'
    rw [eval_pow, eval_X, mul_pow] at hv
    exact dvd_trans (dvd_mul_left _ _) hv
  intro t
  have he := (eval₂_at_apply (p := P) (evalRingHom t) (C c * X)).symm
  rw [eval₂_evalRingHom] at he
  simpa using he

variable {G I : Type} [Monoid G]

/-- A path obtained by multiplying the given one-parameter factors at scaled parameters. -/
noncomputable def walk (x : I → K → G) (w : List (I × K)) (t : K) : G :=
  (w.map fun a => x a.1 (a.2 * t)).prod

/-- Over an infinite field, under the stated normalization, generation, conjugation, polynomial
dependence and uniform degree bound, graded translation identities on a nonempty finite grid and
simple right-translate degrees below its size propagate `P 1 = 0` to every index. -/
theorem vanishing (s : Finset K) (hs : 0 < s.card)
    (x : I → K → G) (x0 : ∀ i, x i 0 = 1) (simple : I → Prop)
    (gen : ∀ H : G → K, H 1 = 0 → (∀ g i, simple i → ∀ t, H (g * x i t) = H g) → ∀ g, H g = 0)
    (conj : ∀ g i, simple i → ∃ w : List (I × K), ∀ t, g * x i t = walk x w t * g)
    (P : G → K[X]) (bounded : ∃ D, ∀ g, (P g).natDegree ≤ D)
    (base : P 1 = 0)
    (left : ∀ g i, ∃ Q : K[X][X], ∀ t, Q.map (evalRingHom t) = P (x i t * g))
    (regular : ∀ g i w, ∃ Q : K[X][X][X], ∀ t a,
      Q.map (evalEvalRingHom t a) = P (x i a * (walk x w t * g)))
    (period : ∀ i, ∃ d : ℕ, 0 < d ∧ ∀ g a, a ∈ s → ∀ z : K, z ≠ 0 →
       (P (x i (a * z ^ d) * g)).eval z⁻¹ = (P g).eval z⁻¹)
    (right : ∀ g i, simple i → ∃ Q : K[X][X], (∀ t, Q.map (evalRingHom t) = P (g * x i t)) ∧
      ∀ z, ∃ R : K[X], R.natDegree < s.card ∧ ∀ t, R.eval t = (P (g * x i t)).eval z) :
    ∀ g, P g = 0 := by
  classical
  have kill (D : ℕ) (hD : ∀ g, (P g).natDegree ≤ D) : ∀ g, (P g).coeff D = 0 := by
    let H (g : G) := (P g).coeff D
    have basic (i : I) (g : G) : ∃ T : K[X], X ^ s.card ∣ T ∧
        ∀ a, T.eval a = H (x i a * g) - H g := by
      obtain ⟨d,hd,hper⟩ := period i
      obtain ⟨Q,hQ⟩ := left g i
      have hb : Q.natDegree ≤ D := degree_of_eval Q (fun t => by rw [hQ]; apply hD)
      have hc (a : K) : (Q.coeff D).eval a = H (x i a * g) := by
        unfold H; rw [← hQ, coeff_map]; rfl
      refine ⟨_,scaled hd s Q hb ?_,?_⟩
      · intro a ha z hz
        rw [← map_evalRingHom_eval, ← map_evalRingHom_eval, hQ, hQ, x0, one_mul]
        exact hper _ _ ha _ hz
      intro a
      rw [eval_sub, eval_C, hc, hc, x0, one_mul]
    have path (g : G) (w : List (I × K)) : ∃ T : K[X], X ^ s.card ∣ T ∧
        ∀ t, T.eval t = H (walk x w t * g) - H g := by
      induction w with
      | nil => exact ⟨0, dvd_zero _, by simp [walk]⟩
      | cons a w ih =>
        obtain ⟨T,hT,hT'⟩ := ih
        obtain ⟨Q,hQ⟩ := regular g a.1 w
        let R := Q.coeff D
        have hR (t u : K) : R.evalEval t u = H (x a.1 u * (walk x w t * g)) := by
          unfold H; rw [← hQ, coeff_map]; rfl
        let L := R - C (R.eval 0)
        have hL (t u : K) : L.evalEval t u = H (x a.1 u * (walk x w t * g)) -
            H (walk x w t * g) := by
          unfold L
          rw [evalEval_sub, evalEval_C, hR]
          have h₀ := hR t 0
          rw [← map_evalRingHom_eval, eval_zero_map, x0, one_mul] at h₀
          rw [← h₀]; rfl
        have hm (t : K) : X ^ s.card ∣ L.map (evalRingHom t) := by
          obtain ⟨Z,hZ,hZ'⟩ := basic a.1 (walk x w t * g)
          have he : L.map (evalRingHom t) = Z := by
            apply Polynomial.funext; intro u; rw [map_evalRingHom_eval, hL, hZ']
          rwa [he]
        obtain ⟨W,hW,hW'⟩ := diagonal L a.2 hm
        refine ⟨W+T, dvd_add hW hT, ?_⟩
        intro t
        rw [eval_add, hW', hT', hL, sub_add_sub_cancel]
        simp only [walk, List.map_cons, List.prod_cons, mul_assoc]
    apply gen H (by simp [H, base])
    intro g i hi t
    obtain ⟨w,hw⟩ := conj g i hi
    obtain ⟨T,hT,hT'⟩ := path g w
    obtain ⟨Q,hQ,hR⟩ := right g i hi
    have hb : (Bivariate.swap Q).natDegree ≤ s.card - 1 := by
      apply degree_of_eval
      intro z
      obtain ⟨R,hr,hr'⟩ := hR z
      have he : (Bivariate.swap Q).map (evalRingHom z) = R := by
        apply Polynomial.funext; intro u
        rw [map_evalRingHom_eval, swap_eval, ← map_evalRingHom_eval, hQ, hr']
      rw [he]; omega
    have hcoeff (j : ℕ) (hj : s.card ≤ j) : (Q.coeff D).coeff j = 0 := by
      have he : (Q.coeff D).coeff j = ((Bivariate.swap Q).coeff j).coeff D := by
        clear hQ hR hb
        induction Q using Polynomial.induction_on' with
        | add p q hp hq => simp only [coeff_add, map_add, hp, hq]
        | monomial n p =>
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
          | monomial m a =>
            rw [Bivariate.swap_monomial_monomial]
            by_cases hn : n = D <;> by_cases hm : m = j <;>
              simp [coeff_monomial, hn, hm]
      rw [he, coeff_eq_zero_of_natDegree_lt (show (Bivariate.swap Q).natDegree < j by omega),
        coeff_zero]
    have he : T = Q.coeff D - C (H g) := by
      apply Polynomial.funext; intro a
      rw [eval_sub, eval_C, hT', ← hw]
      unfold H; rw [← hQ, coeff_map]; rfl
    have hzero : T = 0 := by
      ext j
      by_cases hj : j < s.card
      · rw [X_pow_dvd_iff.mp hT j hj, coeff_zero]
      rw [he, coeff_sub, hcoeff j (not_lt.mp hj), coeff_C, ite_eq_right
        (by omega), sub_zero, coeff_zero]
    have hv := hT' t
    rw [hzero, eval_zero, ← hw] at hv
    exact sub_eq_zero.mp hv.symm
  obtain ⟨D,hD⟩ := bounded
  induction D with
  | zero =>
    intro g
    ext j
    rw [coeff_zero]
    rcases j.eq_zero_or_pos with rfl | hj
    · exact kill 0 hD g
    exact coeff_eq_zero_of_natDegree_lt ((hD g).trans_lt hj)
  | succ D ih =>
    apply ih
    intro g
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with h | h
    · subst j; exact kill _ hD g
    exact coeff_eq_zero_of_natDegree_lt ((hD g).trans_lt h)

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet
