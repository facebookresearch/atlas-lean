/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Two-center interpolation for polynomial phases

The positive Taylor coefficients at two points, with the constant coefficient at zero,
determine a polynomial of bounded degree over the residue field. We lift those coordinates,
not the coefficients of a polynomial of bounded degree: a subgroup of available phases can
contain lifts of arbitrarily high degree.
-/

open Polynomial

noncomputable section

namespace VinogradovMeanValue

variable {p a b : ℕ} [Fact p.Prime]

private lemma derivative_dvd_of_jets (x : ZMod p) (f : (ZMod p)[X])
    (hx : ∀ i < a, (taylor x f).coeff (i + 1) = 0) :
    (X - C x) ^ a ∣ derivative f := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro i hi
  change (taylor x (derivative f)).coeff i = 0
  rw [taylor_derivative, coeff_derivative, hx i hi, zero_mul]

private lemma jets_kernel (x y : ZMod p) (hxy : x ≠ y) (hp : a + b < p) (f : (ZMod p)[X])
    (hd : f.natDegree ≤ a + b) (h₀ : f.coeff 0 = 0)
    (hx : ∀ i < a, (taylor x f).coeff (i + 1) = 0)
    (hy : ∀ i < b, (taylor y f).coeff (i + 1) = 0) : f = 0 := by
  have hc := isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy))
  have hdiv := hc.pow.mul_dvd (derivative_dvd_of_jets x f hx) (derivative_dvd_of_jets y f hy)
  -- The two multiplicities add to more than the degree of any nonzero derivative.
  have hder : derivative f = 0 := by
    by_contra hn
    have de := natDegree_le_of_dvd hdiv hn
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) (pow_ne_zero _ (X_sub_C_ne_zero y)),
      natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one] at de
    have hpos : f.natDegree ≠ 0 := by
      intro h
      have : f = 0 := by simpa [h₀] using eq_C_of_natDegree_eq_zero h
      simp [this] at hn
    exact (natDegree_derivative_lt hpos).not_ge (hd.trans de)
  -- In positive characteristic the degree bound is essential here.
  ext i
  rw [coeff_zero]
  cases i with
  | zero => exact h₀
  | succ i =>
    by_cases hi : f.natDegree < i + 1
    · exact coeff_eq_zero_of_natDegree_lt hi
    have he := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i) hder
    simp only [coeff_derivative, coeff_zero, ← Nat.cast_succ] at he
    refine (mul_eq_zero.mp he).resolve_right ?_
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private def jets {R : Type*} [CommRing R] (x y : R) (a b : ℕ) (f : R[X])
    (i : Fin (a + b + 1)) : R :=
  if i.val = 0 then f.coeff 0 else if i.val ≤ a then (taylor x f).coeff i.val
  else (taylor y f).coeff (i.val - a)

private lemma interpolate (x y : ZMod p) (hxy : x ≠ y) (hp : a + b < p)
    (w : Fin (a + b + 1) → ZMod p) :
    ∃ f : (ZMod p)[X], f.natDegree ≤ a + b ∧ jets x y a b f = w := by
  let E := (degreeLTEquiv (ZMod p) (a + b + 1)).symm
  have deg (u) : (E u).val.natDegree ≤ a + b := by
    by_cases h : (E u).val = 0
    · simp [h]
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp (E u).property))
  let T := fun u ↦ jets x y a b (E u).val
  have hinj : Function.Injective T := by
    intro u v huv
    have he : (E u).val = (E v).val := by
      apply sub_eq_zero.mp
      apply jets_kernel x y hxy hp
      · exact (natDegree_sub_le _ _).trans (max_le (deg u) (deg v))
      · simpa [T, jets, coeff_sub, sub_eq_zero] using congrFun huv ⟨0, by omega⟩
      · intro i hi
        simpa [T, jets, map_sub, coeff_sub, sub_eq_zero, show i + 1 ≤ a by omega]
          using congrFun huv ⟨i + 1, by omega⟩
      · intro i hi
        simpa [T, jets, map_sub, coeff_sub, sub_eq_zero, show ¬ a + i + 1 ≤ a by omega,
          show a + i + 1 - a = i + 1 by omega] using congrFun huv ⟨a + i + 1, by omega⟩
    exact E.injective (Subtype.ext he)
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective hinj w
  exact ⟨_, deg u, hu⟩

private lemma lift_coordinates {ι : Type*} (q : ℤ) (S : AddSubgroup ℤ[X])
    (T : ℤ[X] →+ (ι → ℤ)) (hs : ∀ w : ι → ℤ, ∃ f ∈ S, ∀ i, q ∣ T f i - w i)
    (m : ℕ) (w : ι → ℤ) : ∃ f ∈ S, ∀ i, q ^ m ∣ T f i - w i := by
  induction m with
  | zero => exact ⟨0, S.zero_mem, fun i ↦ by simp⟩
  | succ m ih =>
    obtain ⟨f, hf, he⟩ := ih
    choose e he' using he
    obtain ⟨g, hg, hd⟩ := hs e
    refine ⟨f - q ^ m • g, S.sub_mem hf (S.zsmul_mem hg _), fun i ↦ ?_⟩
    rw [map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id,
      sub_right_comm, he' i, ← mul_sub, pow_succ]
    exact mul_dvd_mul dvd_rfl (dvd_sub_comm.mp (hd i))

/-- If the reductions of an additive subgroup of integral polynomials contain all polynomials
of degree at most `a + b < p`, with `p` prime, one can prescribe the Taylor coefficients of
orders `1` through `a` at `c` and `1` through `b` at `d` modulo any `p ^ m`, provided the
centers are distinct modulo `p`. -/
public theorem lift_jets (S : AddSubgroup ℤ[X]) (hp : a + b < p)
    (hs : ∀ f : (ZMod p)[X], f.natDegree ≤ a + b →
      ∃ Q ∈ S, Q.map (Int.castRingHom (ZMod p)) = f)
    (c d : ℤ) (hne : (c : ZMod p) ≠ d) (m : ℕ) (u v : ℕ → ℤ) :
    ∃ Q ∈ S, (∀ i, 1 ≤ i → i ≤ a → (p : ℤ) ^ m ∣ (taylor c Q).coeff i - u i) ∧
      ∀ i, 1 ≤ i → i ≤ b → (p : ℤ) ^ m ∣ (taylor d Q).coeff i - v i := by
  let T : ℤ[X] →+ (Fin (a + b + 1) → ℤ) :=
    { toFun := jets c d a b
      map_zero' := by ext i; simp [jets]
      map_add' := by
        intro f g
        ext i
        simp only [jets, Pi.add_apply]
        split_ifs <;> simp }
  have mod_p (w : Fin (a + b + 1) → ℤ) : ∃ Q ∈ S, ∀ i, (p : ℤ) ∣ T Q i - w i := by
    obtain ⟨f, hf, hw⟩ := interpolate c d hne hp (fun i ↦ w i)
    obtain ⟨Q, hQ, rfl⟩ := hs f hf
    refine ⟨Q, hQ, fun i ↦ ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    change ((jets c d a b Q i : ℤ) : ZMod p) = _
    refine Eq.trans ?_ (congrFun hw i)
    have ht (z : ℤ) (n : ℕ) : ((taylor z Q).coeff n : ZMod p) =
        (taylor (z : ZMod p) (Q.map (Int.castRingHom (ZMod p)))).coeff n := by
      simpa only [coeff_map, Int.coe_castRingHom] using
        congrArg (fun P : (ZMod p)[X] ↦ P.coeff n) (map_taylor Q z (Int.castRingHom (ZMod p)))
    unfold jets
    split_ifs
    · rw [coeff_map]; rfl
    · exact ht _ _
    · exact ht _ _
  obtain ⟨Q, hQ, h⟩ := lift_coordinates p S T mod_p m
    (fun i ↦ if i.val ≤ a then u i.val else v (i.val - a))
  refine ⟨Q, hQ, ?_, ?_⟩
  · intro i hi hia
    simpa [T, jets, hia, show i ≠ 0 by omega] using h ⟨i, by omega⟩
  · intro i hi hib
    simpa [T, jets, show ¬ a + i ≤ a by omega, show i ≠ 0 by omega]
      using h ⟨a + i, by omega⟩

private def expansion (Q : ℤ[X]) (c t : ℤ) :=
  (taylor c Q).comp (C t * X) - C (Q.eval c)

private lemma expansion_eval (Q : ℤ[X]) (c t z : ℤ) :
    (expansion Q c t).eval z = Q.eval (t * z + c) - Q.eval c := by
  simp [expansion, eval_comp, taylor_eval]

private lemma normalize {j m : ℕ} (Q : ℤ[X]) (c : ℤ) (ha : 0 < a) (hj : 0 < j)
    (hm : a * j < m) (hq : ∀ i, 1 ≤ i → i ≤ j →
      (p : ℤ) ^ m ∣ (taylor c Q).coeff i - (if i = j then 1 else 0)) :
    ∃ R : ℤ[X], R.map (Int.castRingHom (ZMod p)) = X ^ j ∧
      ∀ z, Q.eval ((p : ℤ) ^ a * z + c) = Q.eval c + (p : ℤ) ^ (a * j) * R.eval z := by
  -- Divide a polynomial difference rather than performing integer division at each point.
  have hd : C ((p : ℤ) ^ (a * j + 1)) ∣
      expansion Q c ((p : ℤ) ^ a) - C ((p : ℤ) ^ (a * j)) * X ^ j := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, expansion, coeff_sub, comp_C_mul_X_coeff,
      ← pow_mul, coeff_C]
    by_cases hi : i = 0
    · subst i
      simp [taylor_coeff_zero, hj.ne]
    rw [ite_eq_right hi, sub_zero]
    by_cases hij : i ≤ j
    · have h := (pow_dvd_pow (p : ℤ) hm).trans (hq i (by omega) hij)
      by_cases he : i = j
      · subst i
        rw [ite_eq_left rfl, mul_one, ← sub_one_mul]
        exact dvd_mul_of_dvd_left (by simpa using h) _
      · rw [ite_eq_right he, mul_zero, sub_zero]
        exact dvd_mul_of_dvd_left (by simpa [he] using h) _
    · rw [ite_eq_right (by omega : i ≠ j), mul_zero, sub_zero]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.mul_lt_mul_of_pos_left
        (lt_of_not_ge hij) ha)) _
  obtain ⟨W, hW⟩ := hd
  refine ⟨X ^ j + C (p : ℤ) * W, ?_, fun z ↦ ?_⟩
  · simp
  have h := congrArg (fun P : ℤ[X] ↦ P.eval z) hW
  simp only [eval_sub, expansion_eval, eval_mul, eval_C, eval_pow, eval_X, pow_succ] at h
  rw [eval_add, eval_pow, eval_X, eval_mul, eval_C]
  linear_combination h

omit [Fact p.Prime] in
private lemma flat {m L : ℕ} (Q : ℤ[X]) (d : ℤ) (hL : L ≤ m) (hb : L ≤ (b + 1) * a)
    (hq : ∀ i, 1 ≤ i → i ≤ b → (p : ℤ) ^ m ∣ (taylor d Q).coeff i) (z : ℤ) :
    (p : ℤ) ^ L ∣ Q.eval ((p : ℤ) ^ a * z + d) - Q.eval d := by
  have hd : C ((p : ℤ) ^ L) ∣ expansion Q d ((p : ℤ) ^ a) := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [expansion, coeff_sub, comp_C_mul_X_coeff, ← pow_mul, coeff_C]
    by_cases hi : i = 0
    · simp [hi, taylor_coeff_zero]
    rw [ite_eq_right hi, sub_zero]
    by_cases hib : i ≤ b
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ hL).trans (hq i (by omega) hib)) _
    · rw [mul_comm a i]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (hb.trans
        (Nat.mul_le_mul_right a (lt_of_not_ge hib)))) _
  obtain ⟨W, hW⟩ := hd
  rw [← expansion_eval, hW, eval_mul, eval_C]
  exact dvd_mul_right _ _

/-- Suppose a subgroup covers degrees up to `l + b < p` modulo the prime `p` and `c,d`
are distinct modulo `p`. For `1 ≤ j ≤ l` and `a ≥ 1`, some member on the progression
`c + p ^ a z` differs from its value at `c` by `p ^ (a * j)` times a polynomial reducing
to `X ^ j`. On `d + p ^ e z` it is constant modulo `p ^ L` if `L ≤ (b + 1) * e`. -/
public theorem rescaling_polynomial {l j e L : ℕ} (S : AddSubgroup ℤ[X]) (hp : l + b < p)
    (hs : ∀ f : (ZMod p)[X], f.natDegree ≤ l + b →
      ∃ Q ∈ S, Q.map (Int.castRingHom (ZMod p)) = f)
    (c d : ℤ) (hne : (c : ZMod p) ≠ d) (ha : 0 < a) (hj : 0 < j) (hjl : j ≤ l)
    (hL : L ≤ (b + 1) * e) :
    ∃ Q ∈ S, ∃ R : ℤ[X], R.map (Int.castRingHom (ZMod p)) = X ^ j ∧
      (∀ z, Q.eval ((p : ℤ) ^ a * z + c) = Q.eval c + (p : ℤ) ^ (a * j) * R.eval z) ∧
      ∀ z, (p : ℤ) ^ L ∣ Q.eval ((p : ℤ) ^ e * z + d) - Q.eval d := by
  let m := max L (a * j + 1)
  obtain ⟨Q, hQ, hc, hd⟩ := lift_jets S hp hs c d hne m
    (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0)
  obtain ⟨R, hR, h⟩ := normalize Q c ha hj (le_max_right L (a * j + 1))
    (fun i hi hij ↦ hc i hi (hij.trans hjl))
  exact ⟨Q, hQ, R, hR, h, flat Q d (le_max_left _ _) hL (by simpa using hd)⟩

end VinogradovMeanValue
