/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedMullerLocalDecoding
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Local list decoding of Reed–Muller codes

Sample a base point and a direction independently, allowing the zero direction. The
second moment bounds the contribution from lines with at most `D` agreements. On a
nonconstant line with more than `D` agreements, the true restriction is on the list;
at most `D - d` parameters can give ambiguous advice. Rescaling the direction counts
each pair of points equally often without changing the chart of a nonconstant line.

For a selected root `P`, factor out `Y - P` before lifting. The constant term of the
translated cofactor gives the divisor in each Newton correction.
-/

namespace Cslib.CodingTheory.ReedMuller

open Polynomial Finset

section

variable {F : Type*} [Field F] {m d D : ℕ}

/-! ### Simple roots and coefficient lifting -/

-- At the advice point, the cofactor of Y - P is the derivative. After translation,
-- every approximation with the given constant coefficient sees this same value.
private lemma shifted_cofactor (R : F[X][X]) (P A : F[X]) (t b : F)
    (hb : P.eval t = b) (hA : A.eval 0 = b) :
    ((R.map (taylorAlgHom t).toRingHom).eval A).eval 0 =
      (((X - C P) * R).derivative.eval (C b)).eval t := by
  have he : (evalRingHom 0).comp (taylorAlgHom t).toRingHom = evalRingHom t := by
    apply RingHom.ext
    intro f
    change (taylor t f).eval 0 = f.eval t
    rw [taylor_eval, zero_add]
  have hc : ((R.map (taylorAlgHom t).toRingHom).eval A).eval 0 =
      (R.eval (C b)).eval t := by
    change evalRingHom 0 _ = evalRingHom t _
    rw [← eval₂_at_apply, ← eval₂_at_apply, eval₂_map, he]
    change R.eval₂ _ (A.eval 0) = R.eval₂ _ ((C b).eval t)
    rw [hA, eval_C]
  rw [hc, derivative_mul, derivative_sub, derivative_X, derivative_C]
  simp [eval_mul, eval_add, eval_sub, hb]

private lemma hensel_error (B : F[X][X]) (P : F[X]) (t b : F)
    (hroot : B.IsRoot P) (hb : P.eval t = b)
    (hs : (B.derivative.eval (C b)).eval t ≠ 0) (n : ℕ) :
    X ^ (n + 1) ∣ henselApprox B t b n - taylor t P ∧
    (henselApprox B t b n).natDegree ≤ n := by
  induction n with
  | zero => simp [henselApprox, X_dvd_iff, taylor_coeff_zero, hb]
  | succ n ih =>
    let A := henselApprox B t b n
    let δ := (B.derivative.eval (C b)).eval t
    obtain ⟨⟨W, hW⟩, hdeg⟩ := ih
    change A - taylor t P = X ^ (n + 1) * W at hW
    have hA : A.eval 0 = b := by
      have h := congrArg (eval 0) hW
      simpa [eval_sub, eval_mul, eval_pow, taylor_eval, hb, sub_eq_zero] using h
    have hstep : ((B.map (taylorAlgHom t).toRingHom).eval A).coeff (n + 1) / δ =
        W.eval 0 := by
      apply (div_eq_iff hs).2
      obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hroot
      rw [hR, ← shifted_cofactor R P A t b hb hA, Polynomial.map_mul, Polynomial.map_sub,
        map_X, map_C, eval_mul, eval_sub, eval_X, eval_C]
      change ((A - taylor t P) * _).coeff (n + 1) = _
      rw [hW, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_eval_zero, eval_mul]
    rw [henselApprox]
    dsimp only
    rw [hstep]
    constructor
    · rw [sub_right_comm, hW, mul_comm (C _), ← mul_sub, pow_succ]
      exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp [coeff_zero_eq_eval_zero]))
    · exact (natDegree_sub_le _ _).trans (max_le (hdeg.trans (Nat.le_succ _))
        ((natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le))

variable [Fintype F]

private lemma recover_advice {B : F[X][X]} {y : F → F} {P : F[X]} {t b : F}
    (hB : B ≠ 0) (hsel : adviceCandidate d D y B t b = some P)
    (hs : (B.derivative.eval (C b)).eval t ≠ 0) :
    (∀ n : ℕ, X ^ (n + 1) ∣ (B.map (taylorAlgHom t).toRingHom).eval
        (henselApprox B t b n)) ∧
    henselApprox B t b d = taylor t P ∧
    ∀ u : F, (henselApprox B t b d).eval (u - t) = P.eval u := by
  classical
  have hp : P ∈ sudanCandidates d D y B ∧ P.eval t = b := by
    unfold adviceCandidate at hsel
    split at hsel
    · rename_i h
      rw [← Option.some.inj hsel]
      exact (Classical.choose_spec h).1
    · contradiction
  obtain ⟨hP, hb⟩ := hp
  simp only [sudanCandidates, mem_filter, Multiset.mem_toFinset, mem_roots hB] at hP
  have he := hensel_error B P t b hP.1 hb hs
  have heq : henselApprox B t b d = taylor t P := by
    apply sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt (he d).1 _)
    rw [natDegree_X_pow]
    exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le (he d).2
      (by rw [natDegree_taylor]; exact hP.2.1)))
  refine ⟨fun n => ?_, heq, fun u => by rw [heq, taylor_eval_sub]⟩
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hP.1
  conv_rhs => rhs; rw [hR, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
  rw [eval_mul, eval_sub, eval_X, eval_C]
  exact dvd_mul_of_dvd_left (he n).1 _

end

section

variable {F : Type*} [Field F] {m d D : ℕ}

/-! ### Restriction to the prescribed affine chart -/

private lemma chart_restriction (e : F →ᵃ[F] (Fin m → F)) (p : MvPolynomial (Fin m) F)
    (hp : p.totalDegree ≤ d) :
    ∃ P : F[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = MvPolynomial.eval (e t) p := by
  let L (i : Fin m) := X * C (e.linear 1 i) + C (e 0 i)
  have hL (i) : (L i).natDegree ≤ 1 := by
    unfold L
    rw [mul_comm]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  refine ⟨MvPolynomial.aeval L p, by simpa using MvPolynomial.aeval_natDegree_le p hp L hL, ?_⟩
  intro t
  have he : e t = t • e.linear 1 + e 0 := by
    rw [← map_smul]
    simpa using e.map_vadd 0 t
  suffices (evalRingHom t).comp (MvPolynomial.aeval L).toRingHom = MvPolynomial.eval (e t)
      from RingHom.congr_fun this p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [algebraMap_eq]
  · intro i
    simpa [L, eval_add, eval_mul, he] using mul_comm (e.linear 1 i) t

variable [Fintype F] [DecidableEq F]

private lemma candidate_of_agreement {y : F → F} {P : F[X]} {B : F[X][X]}
    (hB : B ≠ 0) (hw : GuruswamiSudan.WeightedDegLE d D B)
    (hr : ∀ t, GuruswamiSudan.HasRootMult B t (y t) 1)
    (hp : P.natDegree ≤ d) (ha : D < #{t | P.eval t = y t}) :
    P ∈ sudanCandidates d D y B := by
  classical
  let e := (Fintype.equivFin F).symm
  have he : #{i | P.eval (e i) = y (e i)} = #{t | P.eval t = y t} := by
    rw [card_filter, card_filter]
    exact Equiv.sum_comp e (fun t => if P.eval t = y t then (1 : ℕ) else 0)
  have hroot : B.eval P = 0 := GuruswamiSudan.eval_eq_zero_of_agree e.injective hw
    (y := y ∘ e) (fun i => hr (e i)) hp (by simpa only [Function.comp_apply, he, mul_one])
  simp only [sudanCandidates, mem_filter, Multiset.mem_toFinset, mem_roots hB]
  refine ⟨hroot, hp, ?_⟩
  convert ha using 1
  congr 2

-- Every other candidate costs at most d parameters. The true candidate itself
-- accounts for one factor in the list-size bound, saving exactly d.
omit [DecidableEq F] in
private lemma exceptional_advice {y : F → F} {P : F[X]} {B : F[X][X]}
    (hd : 1 ≤ d) (hB : B ≠ 0) (hw : GuruswamiSudan.WeightedDegLE d D B)
    (hp : P ∈ sudanCandidates d D y B) :
    ∃ E : Finset F, E.card + d ≤ D ∧
      ∀ t ∉ E, adviceCandidate d D y B t (P.eval t) = some P := by
  classical
  let S := sudanCandidates d D y B
  have hs (R) (hr : R ∈ S) : B.IsRoot R ∧ R.natDegree ≤ d := by
    simp only [S, sudanCandidates, mem_filter, Multiset.mem_toFinset, mem_roots hB] at hr
    exact ⟨hr.1, hr.2.1⟩
  have hsize : S.card * d ≤ D := (Nat.le_div_iff_mul_le hd).mp
    (GuruswamiSudan.card_le_div_of_dvd hd hB hw S fun R hr => dvd_iff_isRoot.mpr (hs R hr).1)
  let rootsOf := fun R : F[X] => (R - P).roots.toFinset
  refine ⟨(S.erase P).biUnion rootsOf, ?_, ?_⟩
  · have hb : ((S.erase P).biUnion rootsOf).card ≤ (S.erase P).card * d := by
      refine card_biUnion_le.trans ?_
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun R hr => (Multiset.toFinset_card_le _).trans ?_
      exact (card_roots' _).trans ((natDegree_sub_le _ _).trans
        (max_le (hs R (mem_of_mem_erase hr)).2 (hs P hp).2))
    have hc : (S.erase P).card * d + d = S.card * d := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,
        card_erase_add_one (show P ∈ S from hp)]
    exact (Nat.add_le_add_right hb _).trans (hc.le.trans hsize)
  · intro t ht
    have uniq (R) (hr : R ∈ S ∧ R.eval t = P.eval t) : R = P := by
      by_contra hne
      apply ht
      refine mem_biUnion.mpr ⟨R, mem_erase.mpr ⟨hne, hr.1⟩, ?_⟩
      unfold rootsOf
      rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr hne)]
      exact show (R - P).eval t = 0 by rw [eval_sub, hr.2, sub_self]
    have hu : ∃! R, R ∈ S ∧ R.eval t = P.eval t := ⟨P, ⟨hp, rfl⟩, uniq⟩
    unfold adviceCandidate
    rw [dite_eq_left hu, uniq _ (Classical.choose_spec hu).1]

private lemma same_line (x v : Fin m → F) {r : F} (hr : r ≠ 0) :
    linePoints m x (x + r • v) = univ.image (fun t : F => x + t • v) := by
  ext z
  simp only [linePoints, mem_image, mem_univ, true_and, AffineMap.lineMap_apply,
    vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * r, add_comm _ _⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t / r, by rw [div_mul_cancel₀ _ hr, add_comm]⟩

private lemma good_line_errors (hd : 1 ≤ d)
    (chart : Finset (Fin m → F) → (F →ᵃ[F] (Fin m → F)))
    (interpolate : (F → F) → F[X][X])
    (hchart : ∀ x z : Fin m → F, x ≠ z →
      Function.Injective (chart (linePoints m x z)) ∧
      univ.image (chart (linePoints m x z)) = linePoints m x z)
    (hinterpolate : ∀ y : F → F, interpolate y ≠ 0 ∧
      GuruswamiSudan.WeightedDegLE d D (interpolate y) ∧
      ∀ t : F, GuruswamiSudan.HasRootMult (interpolate y) t (y t) 1)
    (g : (Fin m → F) → F) (p : MvPolynomial (Fin m) F) (hp : p.totalDegree ≤ d)
    (x v : Fin m → F) (hv : v ≠ 0)
    (ha : D < #{t : F | MvPolynomial.eval (x + t • v) p = g (x + t • v)}) :
    #{t ∈ univ.erase (0 : F) | localDecode m d D chart interpolate g x (x + t • v)
      (MvPolynomial.eval (x + t • v) p) ≠ some (MvPolynomial.eval x p)} + d ≤ D := by
  let l (t : F) := x + t • v
  let e := chart (univ.image l)
  have hinj : Function.Injective l := by
    intro s t h
    have hst : (s - t) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hst).resolve_right hv)
  have hne (r : F) (hr : r ≠ 0) : x ≠ l r := by
    rw [show x = l 0 by simp [l]]
    exact fun h => hr (hinj h.symm)
  have hc : Function.Injective e ∧ univ.image e = univ.image l := by
    have h := hchart x (x + (1 : F) • v) (hne 1 one_ne_zero)
    rw [same_line x v one_ne_zero] at h
    exact h
  have hparam (t : F) : e (Function.invFun e (l t)) = l t := by
    apply Function.invFun_eq
    have hmem : l t ∈ univ.image e := hc.2.symm ▸ mem_image_of_mem l (mem_univ t)
    obtain ⟨s, _, hs⟩ := mem_image.mp hmem
    exact ⟨s, hs⟩
  obtain ⟨P, hP, he⟩ := chart_restriction e p hp
  let y := g ∘ e
  have hy : D < #{t | P.eval t = y t} := by
    let A (w : Fin m → F) := MvPolynomial.eval w p = g w
    have eq : #{t | A (e t)} = #{t | A (l t)} := by
      have h := congrArg (fun T => (T.filter A).card) hc.2
      simpa only [filter_image, card_image_of_injective _ hc.1,
        card_image_of_injective _ hinj] using h
    simp only [he, y, Function.comp_apply]
    exact eq.symm ▸ ha
  obtain ⟨hB, hw, hr⟩ := hinterpolate y
  obtain ⟨E, hE, hgood⟩ := exceptional_advice hd hB hw
    (candidate_of_agreement hB hw hr hP hy)
  refine le_trans (Nat.add_le_add_right ?_ d) hE
  apply card_le_card_of_injOn (fun t => Function.invFun e (l t))
  · intro t ht
    obtain ⟨ht, hfail⟩ := mem_filter.mp ht
    have ht0 := (mem_erase.mp ht).1
    by_contra h
    apply hfail
    have hg := hgood _ h
    rw [he, hparam] at hg
    unfold localDecode
    rw [ite_eq_right (hne t ht0), same_line x v ht0]
    change (adviceCandidate d D y (interpolate y) (Function.invFun e (l t))
      (MvPolynomial.eval (l t) p)).map _ = _
    have hx : e (Function.invFun e x) = x := by simpa [l] using hparam 0
    rw [hg, Option.map_some]
    exact congrArg some ((he _).trans (by rw [hx]))
  · intro s _ t _ h
    apply hinj
    rw [← hparam s, ← hparam t]
    exact congrArg e h

end

section

variable {F : Type*} [Field F] [Fintype F] {m d D : ℕ}

/-! ### Second moment for random affine lines -/

-- Include the zero direction. For distinct parameters the two evaluations are then
-- independent: first translate the base point by s • v, then scale v by t - s.
private lemma line_covariance [DecidableEq F] (f : (Fin m → F) → ℚ) (hf : ∑ x, f x = 0) (s t : F) :
    ∑ v : Fin m → F, ∑ x : Fin m → F, f (x + s • v) * f (x + t • v) =
      if s = t then (Fintype.card (Fin m → F) : ℚ) * ∑ x, f x ^ 2 else 0 := by
  by_cases h : s = t
  · subst t
    simp only [← sq, ↓reduceIte]
    have aux (v : Fin m → F) : ∑ x, f (x + s • v) ^ 2 = ∑ x, f x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (s • v)) (fun x => f x ^ 2)
    simp only [aux, sum_const, card_univ, nsmul_eq_mul]
  rw [ite_eq_right h]
  calc
    _ = ∑ v : Fin m → F, ∑ x, f x * f (x + (t - s) • v) := by
      refine sum_congr rfl fun v _ => Fintype.sum_equiv (Equiv.addRight (s • v)) _ _ ?_
      intro x
      change _ = f (x + s • v) * f (x + s • v + (t - s) • v)
      rw [sub_smul, add_assoc, add_sub_cancel]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro x _
      rw [← Finset.mul_sum]
      have ha : (∑ v : Fin m → F, f (x + (t - s) • v)) = ∑ y, f y :=
        ((Equiv.smulRight (sub_ne_zero.mpr (Ne.symm h))).trans (Equiv.addLeft x)).sum_comp f
      rw [ha, hf, mul_zero]

private lemma centered_line_sq (f : (Fin m → F) → ℚ) (hf : ∑ x, f x = 0) :
    ∑ v : Fin m → F, ∑ x : Fin m → F, (∑ t : F, f (x + t • v)) ^ 2 =
      (Fintype.card F : ℚ) * ((Fintype.card (Fin m → F) : ℚ) * ∑ x, f x ^ 2) := by
  classical
  simp only [sq, sum_mul_sum]
  calc
    _ = ∑ s : F, ∑ t : F, ∑ v : Fin m → F, ∑ x : Fin m → F,
        f (x + s • v) * f (x + t • v) := by
      simp_rw [sum_comm (s := (univ : Finset (Fin m → F))) (t := (univ : Finset F))]
    _ = _ := by simp [line_covariance f hf, sq]

private lemma line_variance (A : (Fin m → F) → Prop) [DecidablePred A] (a : ℕ)
    (ha : (univ.filter A).card = a) :
    let q : ℚ := Fintype.card F
    let Q : ℚ := (Fintype.card F : ℚ) ^ m
    ∑ v : Fin m → F, ∑ x : Fin m → F,
        ((#{t : F | A (x + t • v)} : ℚ) - q * a / Q) ^ 2 = q * a * (Q - a) := by
  intro q Q
  have hQ : 0 < Q := by unfold Q; positivity
  have hc : (Fintype.card (Fin m → F) : ℚ) = Q := by simp [Q]
  let I : (Fin m → F) → ℚ := fun x => if A x then 1 else 0
  have hI : ∑ x, I x = (a : ℚ) := by rw [← ha]; exact sum_boole _ _
  let f := fun x => I x - a / Q
  have hf : ∑ x, f x = 0 := by
    simp only [f, sum_sub_distrib, hI, sum_const, card_univ, nsmul_eq_mul, hc]
    field_simp
    ring
  have hsq : ∑ x, f x ^ 2 = (a : ℚ) - a ^ 2 / Q := by
    have h2 (x) : I x ^ 2 = I x := by simp [I, apply_ite (· ^ 2)]
    simp only [f, sub_sq, h2, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hI, sum_const, card_univ, nsmul_eq_mul, hc]
    field_simp
    ring
  have ht (x v : Fin m → F) : (∑ t : F, f (x + t • v)) =
      (#{t : F | A (x + t • v)} : ℚ) - q * a / Q := by
    simp only [f, I, sum_sub_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul,
      q, mul_div_assoc]
  simp_rw [← ht]
  rw [centered_line_sq f hf, hsq, hc]
  unfold q
  field_simp

variable [DecidableEq F]

/-! ### Averaging over advice points -/

-- Fix x and rescale a direction by each nonzero parameter. For each parameter
-- the advice point runs through the entire space, including x once.
private lemma advice_sum (bad : (Fin m → F) → (Fin m → F) → Prop) [DecidableRel bad] :
    ∑ v : Fin m → F, ∑ x : Fin m → F,
      (#{r ∈ univ.erase (0 : F) | bad x (x + r • v)} : ℚ) =
    ((Fintype.card F : ℚ) - 1) * ∑ z, (#{x | bad x z} : ℚ) := by
  have hc : ((univ.erase (0 : F)).card : ℚ) = Fintype.card F - (1 : ℚ) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (Fintype.card_pos), Nat.cast_one]
  simp_rw [← sum_boole]
  rw [sum_comm, sum_comm (f := fun z x => if bad x z then (1 : ℚ) else 0), Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm, ← hc, ← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro r hr
  exact Equiv.sum_comp ((Equiv.smulRight (mem_erase.mp hr).1).trans (Equiv.addLeft x))
    (fun z => if bad x z then (1 : ℚ) else 0)

private lemma local_penalty {q μ : ℚ} (hq : 1 < q) (hdD : d ≤ D) (hμ : D < μ)
    (n k : ℕ) (hmax : k ≤ q - 1) (hgood : D < n → k + d ≤ D) :
    (k : ℚ) ≤ (q - 1) * (((n : ℚ) - μ) ^ 2 / (μ - D) ^ 2) + ((D : ℚ) - d) := by
  have hp := sub_pos.mpr hμ
  have hpq := sub_pos.mpr hq
  by_cases hn : D < n
  · have hk : (k : ℚ) + d ≤ D := by exact_mod_cast hgood hn
    exact (le_sub_iff_add_le.mpr hk).trans (le_add_of_nonneg_left (by positivity))
  · have hn' : (n : ℚ) ≤ D := by exact_mod_cast le_of_not_gt hn
    have hb : 1 ≤ ((n : ℚ) - μ) ^ 2 / (μ - D) ^ 2 := by
      rw [one_le_div (by positivity), ← neg_sq ((n : ℚ) - μ), neg_sub]
      exact pow_le_pow_left₀ hp.le (sub_le_sub_left hn' _) _
    have hdd : (d : ℚ) ≤ D := by exact_mod_cast hdD
    exact hmax.trans ((le_mul_of_one_le_right hpq.le hb).trans
      (le_add_of_nonneg_right (sub_nonneg.mpr hdd)))

private lemma average_advice (A : (Fin m → F) → Prop) [DecidablePred A] (a : ℕ)
    (ha : (univ.filter A).card = a) (hdD : d ≤ D) (hDq : D < Fintype.card F)
    (bad : (Fin m → F) → (Fin m → F) → Prop) [DecidableRel bad]
    (hgood : ∀ x v : Fin m → F, D < #{t : F | A (x + t • v)} →
      #{r ∈ univ.erase (0 : F) | bad x (x + r • v)} + d ≤ D) :
    let q : ℚ := Fintype.card F
    let Q : ℚ := (Fintype.card F : ℚ) ^ m
    let μ := q * a / Q
    D < μ → ∃ z, (#{x | bad x z} : ℚ) ≤
      1 + 1 / Q * (q * a * (Q - 1) / (μ - D) ^ 2 + Q * (Q - 1) * (D - d : ℚ) / (q - 1)) := by
  intro q Q μ hμ
  have hQ : 0 < Q := by unfold Q; positivity
  have hc : (Fintype.card (Fin m → F) : ℚ) = Q := by simp [Q]
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := F))
  have hq' := sub_pos.mpr hq
  have ha' : 1 ≤ (a : ℚ) := by
    suffices 0 < a by exact_mod_cast this
    by_contra! h
    have : μ = 0 := by simp [μ, Nat.eq_zero_of_le_zero h]
    exact (not_lt_of_ge (Nat.cast_nonneg D)) (this ▸ hμ)
  let N (x v : Fin m → F) := #{t : F | A (x + t • v)}
  let K (x v : Fin m → F) := #{r ∈ univ.erase (0 : F) | bad x (x + r • v)}
  have hk (x v) : (K x v : ℚ) ≤ q - 1 := by
    have h := card_filter_le (univ.erase (0 : F)) (fun r => bad x (x + r • v))
    rw [card_erase_of_mem (mem_univ _), card_univ] at h
    have h' : K x v + 1 ≤ Fintype.card F := by unfold K; omega
    rw [le_sub_iff_add_le]
    unfold q
    exact_mod_cast h'
  have hsum : (q - 1) * ∑ z, (#{x | bad x z} : ℚ) ≤
      (q - 1) * (q * a * (Q - a) / (μ - D) ^ 2) + Q * (Q * ((D : ℚ) - d)) := by
    calc
      _ = ∑ v, ∑ x, (K x v : ℚ) := (advice_sum bad).symm
      _ ≤ ∑ v, ∑ x, ((q - 1) * (((N x v : ℚ) - μ) ^ 2 / (μ - D) ^ 2) +
          ((D : ℚ) - d)) := by
        exact sum_le_sum fun v _ => sum_le_sum fun x _ =>
          local_penalty hq hdD hμ _ _ (hk x v) (hgood x v)
      _ = _ := by
        have hvar : ∑ v, ∑ x, ((N x v : ℚ) - μ) ^ 2 = q * a * (Q - a) :=
          line_variance A a ha
        simp only [sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul,
          hvar, sum_const, nsmul_eq_mul, card_univ, hc]
  let bound := 1 + 1 / Q * (q * a * (Q - 1) / (μ - D) ^ 2 +
    Q * (Q - 1) * (D - d : ℚ) / (q - 1))
  have htotal : ∑ z, (#{x | bad x z} : ℚ) ≤ ∑ _z : Fin m → F, bound := by
    rw [sum_const, card_univ, nsmul_eq_mul, hc]
    apply le_of_mul_le_mul_left _ hq'
    refine hsum.trans ?_
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left ha' Q) (show 0 ≤ q * a by positivity))
      (sq_nonneg (μ - D))) hq'.le
    have h2 : (D : ℚ) - d ≤ q - 1 := by
      have : (D : ℚ) + 1 ≤ q := by unfold q; exact_mod_cast Nat.succ_le_of_lt hDq
      linarith [Nat.cast_nonneg (α := ℚ) d]
    unfold bound
    rw [mul_add Q, mul_one, ← mul_assoc Q (1 / Q), mul_one_div, div_self hQ.ne', one_mul,
      mul_add, mul_add, mul_div_cancel₀ _ hq'.ne']
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hQ.le]
  obtain ⟨z, _, hz⟩ := exists_le_of_sum_le univ_nonempty htotal
  exact ⟨z, hz⟩

-- If D < d all the admissible monomials are pure powers of X.
private lemma weight_le_threshold {q : ℕ} (hDq : D < q)
    (hcount : q < ((range (D + 1) ×ˢ range (D + 1)).filter
      fun ij : ℕ × ℕ => ij.1 + d * ij.2 ≤ D).card) : d ≤ D := by
  by_contra! h
  apply hcount.not_ge
  calc
    _ ≤ ((range (D + 1)) ×ˢ ({0} : Finset ℕ)).card := by
      apply card_le_card
      rintro ⟨i, j⟩ hij
      obtain ⟨hij, hdeg⟩ := mem_filter.mp hij
      refine mem_product.mpr ⟨(mem_product.mp hij).1, mem_singleton.mpr ?_⟩
      change i + d * j ≤ D at hdeg
      change j = 0
      by_contra hj
      have : d ≤ d * j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj)
      omega
    _ ≤ q := by simpa using hDq

end

public section

set_option linter.unusedVariables false in
/-- **Local list decoding of Reed–Muller codes along lines with advice.** For every fixed
family of affine charts and every Sudan interpolation procedure satisfying `hchart` and
`hinterpolate`, every received word and degree-at-most-`d` polynomial with `a` agreements
has an advice point $z$ such that `localDecode` with advice $p(z)$ fails to return $p(x)$
at no more than $1 + \frac{1}{Q}\bigl(\frac{q a (Q-1)}{(\mu - D)^2} +
\frac{Q(Q-1)(D-d)}{q-1}\bigr)$ points $x$, where $q = |F|$, $Q = q^m$ and $\mu = q a / Q$
when `1 ≤ d`, `D < q`, there are more than
`q` monomials of `(1,d)`-weighted degree at most `D`, and `D < q*a/q^m`. Failure and
ambiguous advice count as errors; at the advice point the decoder returns the advice
directly. All fractions and differences in the bound are rational. The finite-field
assumption supplies `q ≥ 2`; no positive-dimension assumption is needed. The list uses
the strict agreement threshold `D < agreements`. Candidate divisibility follows from
the Guruswami–Sudan root-finding lemma applied to the interpolation specifications.

For every such interpolation procedure and any selected candidate whose advice root of the
interpolant is simple, coefficient-wise Newton–Hensel iteration lifts the advice modulo
successive powers of `X`, recovers the translated candidate after `d` steps, and computes
its value at every line parameter using only field arithmetic and polynomial coefficients,
without finding roots.

Sources: M. Sudan, L. Trevisan, S. Vadhan, "Pseudorandom Generators without the XOR Lemma",
Journal of Computer and System Sciences (2001) (not read; unverified); M. Sudan,
"Decoding of Reed Solomon Codes beyond the Error-Correction Bound", Journal of Complexity
(1997) (not read; unverified); V. Guruswami, M. Sudan,
"Improved Decoding of Reed–Solomon and Algebraic-Geometry Codes", IEEE Transactions on
Information Theory (1999) (not read; unverified). -/
theorem localListDecodingAlongLines {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (m d D : ℕ) (hd : 1 ≤ d) (hDq : D < Fintype.card F)
    (hmonomials : Fintype.card F <
      ((range (D + 1) ×ˢ range (D + 1)).filter
        fun ij : ℕ × ℕ => ij.1 + d * ij.2 ≤ D).card)
    (chart : Finset (Fin m → F) → (F →ᵃ[F] (Fin m → F)))
    (interpolate : (F → F) → F[X][X])
    (hchart : ∀ x z : Fin m → F, x ≠ z →
      Function.Injective (chart (linePoints m x z)) ∧
      univ.image (chart (linePoints m x z)) = linePoints m x z)
    (hinterpolate : ∀ y : F → F, interpolate y ≠ 0 ∧
      GuruswamiSudan.WeightedDegLE d D (interpolate y) ∧
      ∀ t : F, GuruswamiSudan.HasRootMult (interpolate y) t (y t) 1) :
    (∀ (g : (Fin m → F) → F) (p : MvPolynomial (Fin m) F) (a : ℕ),
      ∀ (hdegree : p.totalDegree ≤ d)
        (hagree :
          (univ.filter fun x : Fin m → F => MvPolynomial.eval x p = g x).card = a),
      let q : ℚ := Fintype.card F
      let Q : ℚ := (Fintype.card F : ℚ) ^ m
      let mu : ℚ := q * a / Q
      ∀ (hmu : (D : ℚ) < mu),
      ∃ z : Fin m → F,
        ((univ.filter fun x : Fin m → F =>
          localDecode m d D chart interpolate g x z (MvPolynomial.eval z p) ≠
            some (MvPolynomial.eval x p)).card : ℚ) ≤
          1 + (1 / Q) *
            (q * a * (Q - 1) / (mu - D) ^ 2 +
              Q * (Q - 1) * ((D : ℚ) - (d : ℚ)) / (q - 1))) ∧
    (∀ (y : F → F) (t b : F) (P : F[X]),
      ∀ (hselected : adviceCandidate d D y (interpolate y) t b = some P)
        (hsimple : (((interpolate y).derivative.eval (C b)).eval t) ≠ 0),
      (∀ n : ℕ, X ^ (n + 1) ∣
        ((interpolate y).map (taylorAlgHom t).toRingHom).eval
          (henselApprox (interpolate y) t b n)) ∧
      henselApprox (interpolate y) t b d = taylor t P ∧
      ∀ u : F, (henselApprox (interpolate y) t b d).eval (u - t) = P.eval u) := by
  constructor
  · intro g p a hp ha q Q mu hmu
    have hdD := weight_le_threshold hDq hmonomials
    refine average_advice (fun x => MvPolynomial.eval x p = g x) a ha hdD hDq
      (fun x z => localDecode m d D chart interpolate g x z (MvPolynomial.eval z p) ≠
        some (MvPolynomial.eval x p)) ?_ hmu
    intro x v h
    by_cases hv : v = 0
    · subst v
      simpa [localDecode] using hdD
    exact good_line_errors hd chart interpolate hchart hinterpolate g p hp x v hv h
  · intro y t b P hsel hs
    exact recover_advice (hinterpolate y).1 hsel hs

end

end Cslib.CodingTheory.ReedMuller
