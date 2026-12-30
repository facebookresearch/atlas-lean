/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-!
# Auxiliary polynomial for a power fiber

A simple zero at the origin separates the lowest degrees of the summands.
The Hasse derivatives on a fiber satisfy constraints of much lower degree.
-/

open Polynomial Finset

namespace MetaMathlibExt.FiniteFieldLine

variable {F : Type} [Field F]

private lemma hasse_dvd (f g : F[X]) (c j : ℕ) :
    f ^ c ∣ f ^ j * hasseDeriv j (g * f ^ c) := by
  induction c generalizing j with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, ← mul_assoc g, hasseDeriv_mul, mul_sum]
    refine dvd_sum fun ij hij => ?_
    have he : ij.1 + ij.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← he, pow_add, mul_mul_mul_comm]
    refine mul_dvd_mul (ih ij.1) ?_
    by_cases h : ij.2 = 0
    · simp [h, hasseDeriv_zero]
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ h) _

private lemma hasse_quotient {f : F[X]} (hf : f ≠ 0) (a c j : ℕ) :
    ∃ u : F[X], u.natDegree ≤ a + j * f.natDegree ∧
      f ^ j * hasseDeriv j (X ^ a * f ^ c) = f ^ c * u := by
  obtain ⟨u, he⟩ := hasse_dvd f (X ^ a) c j
  refine ⟨u, ?_, he⟩
  by_cases hu : u = 0
  · simp [hu]
  have hd := natDegree_mul_le (p := f ^ j) (q := hasseDeriv j (X ^ a * f ^ c))
  rw [he, natDegree_mul (pow_ne_zero _ hf) hu, natDegree_pow, natDegree_pow] at hd
  have ht := natDegree_hasseDeriv_le (X ^ a * f ^ c) j
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hf), natDegree_X_pow,
    natDegree_pow] at ht
  omega

variable [Fintype F]

private lemma freeze_pow (g : F[X]) (x : F) {j : ℕ} (hj : j < Fintype.card F) (b : ℕ) :
    (hasseDeriv j (g * X ^ (Fintype.card F * b))).eval x =
      (hasseDeriv j g).eval x * x ^ b := by
  let q := Fintype.card F
  have hx : (X + C x) ^ q = X ^ q + C x := by
    have h := map_add (FiniteField.frobeniusAlgHom F F[X]) X (algebraMap F F[X] x)
    rw [AlgHom.commutes] at h
    exact h
  have hd : X ^ q ∣ taylor x (g * X ^ (q * b)) - taylor x g * C (x ^ b) := by
    rw [taylor_mul, taylor_X_pow, pow_mul, hx, map_pow, ← mul_sub]
    apply dvd_mul_of_dvd_right
    have h := sub_dvd_pow_sub_pow (X ^ q + C x) (C x) b
    rw [add_sub_cancel_right] at h
    exact h
  have hc := X_pow_dvd_iff.mp hd j hj
  rw [coeff_sub, coeff_mul_C, taylor_coeff, taylor_coeff] at hc
  exact sub_eq_zero.mp hc

private lemma separation {Q E r B : ℕ} (h : E * r < Q) :
    Function.Injective (fun i : Fin E × Fin B × Fin r =>
      i.1.val + E * i.2.2.val + Q * i.2.1.val) := by
  rintro ⟨a, b, c⟩ ⟨x, y, z⟩ he
  dsimp only at he
  have bound (u : Fin E) (v : Fin r) : u.val + E * v.val < Q := by
    calc
      _ < E * (v.val + 1) := by rw [Nat.mul_succ, add_comm]; exact Nat.add_lt_add_left u.isLt _
      _ ≤ E * r := Nat.mul_le_mul_left _ v.isLt
      _ < Q := h
  have he' := congrArg (· % Q) he
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bound a c),
    Nat.mod_eq_of_lt (bound x z)] at he'
  rw [he'] at he
  have hb := Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) (Nat.add_left_cancel he))
  have he'' := congrArg (· % E) he'
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt x.isLt] at he''
  rw [he''] at he'
  have hc := Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < E) (Nat.add_left_cancel he'))
  rw [hb, hc, Fin.ext he'']

omit [Fintype F] in
private lemma constraints [Finite F] {I J : Type} [Fintype I] [Fintype J] {D : ℕ}
    (h : Fintype.card J * D < Fintype.card I) (u : J → I → F[X])
    (hu : ∀ j i, (u j i).natDegree < D) :
    ∃ c : I → F, c ≠ 0 ∧ ∀ j, ∑ i, C (c i) * u j i = 0 := by
  classical
  let := Fintype.ofFinite F
  let T (c : I → F) (j : J) := ∑ i, C (c i) * u j i
  let A (c : I → F) (a : J × Fin D) := (T c a.1).coeff a.2.val
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt A (by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card h)
  refine ⟨x - y, sub_ne_zero.mpr hne, fun j => ?_⟩
  change T (x - y) j = 0
  have ht : T (x - y) j = T x j - T y j := by
    simp only [T, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
  ext k
  by_cases hk : k < D
  · rw [ht, coeff_sub, coeff_zero]
    exact sub_eq_zero.mpr (congrFun he (j, ⟨k, hk⟩))
  · simp only [T, finsetSum_coeff, coeff_C_mul, coeff_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [coeff_eq_zero_of_natDegree_lt ((hu j i).trans_le (le_of_not_gt hk)), mul_zero]

/-- Over a finite field of size `Q`, let `f` have a simple zero at zero. If natural numbers
`E, r, B, M` satisfy `E r < Q`, `M ≤ Q` and `M (E + B + M deg f) < E B r`, then for each
`η ≠ 0` a nonzero polynomial of degree at most `E + Q B + Q deg f` vanishes to order at
least `M` at every solution of `f(x)^E = η`. -/
public lemma auxiliary {f : F[X]} (hf : f.natTrailingDegree = 1) {E r B M : ℕ}
    (her : E * r < Fintype.card F) (hm : M ≤ Fintype.card F)
    (hdim : M * (E + B + M * f.natDegree) < E * (B * r)) (η : F) (hη : η ≠ 0) :
    ∃ g : F[X], g ≠ 0 ∧ g.natDegree ≤ E + Fintype.card F * B + Fintype.card F * f.natDegree ∧
      ∀ x : F, f.eval x ^ E = η → M ≤ g.rootMultiplicity x := by
  classical
  let Q := Fintype.card F
  let I := Fin E × Fin B × Fin r
  let W (i : I) := (X ^ i.1.val * f ^ (E * i.2.2.val)) * X ^ (Q * i.2.1.val)
  let low (i : I) := i.1.val + E * i.2.2.val + Q * i.2.1.val
  have hfn : f ≠ 0 := by intro h; simp [h] at hf
  have hp (m : ℕ) : (f ^ m).natTrailingDegree = m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, natTrailingDegree_mul (pow_ne_zero _ hfn) hfn, ih, hf]
  have hn (i : I) : W i ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hfn)) (pow_ne_zero _ X_ne_zero)
  have hl (i : I) : (W i).natTrailingDegree = low i := by
    unfold W low
    rw [natTrailingDegree_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hfn))
      (pow_ne_zero _ X_ne_zero), natTrailingDegree_mul (pow_ne_zero _ X_ne_zero)
      (pow_ne_zero _ hfn), natTrailingDegree_X_pow, natTrailingDegree_X_pow, hp]
  choose u hu he using fun (j : Fin M) (i : I) =>
    hasse_quotient hfn i.1.val (E * i.2.2.val) j.val
  let A (j : Fin M) (i : I) := C (η ^ i.2.2.val) * (u j i * X ^ i.2.1.val)
  have hA (j : Fin M) (i : I) : (A j i).natDegree < E + B + M * f.natDegree := by
    refine (natDegree_C_mul_le _ _).trans_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_X_pow]
    have := hu j i
    have := Nat.mul_le_mul_right f.natDegree j.isLt.le
    omega
  obtain ⟨c, hc, hz⟩ := constraints (by simpa [I, mul_assoc] using hdim) A hA
  let g := ∑ i, C (c i) * W i
  have hg : g ≠ 0 := by
    obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun i => c i ≠ 0) low (by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
    have hz' : g.coeff (low i) ≠ 0 := by
      unfold g
      rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ _), coeff_C_mul, ← hl]
      · exact mul_ne_zero (mem_filter.mp hi).2 (trailingCoeff_ne_zero.mpr (hn i))
      · intro j _ hji
        rw [coeff_C_mul]
        by_cases hj : c j = 0
        · rw [hj, zero_mul]
        have hij : low i < low j := lt_of_le_of_ne
          (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)) ((separation her).ne hji.symm)
        rw [coeff_eq_zero_of_lt_natTrailingDegree (by rwa [hl] : low i < (W j).natTrailingDegree),
          mul_zero]
    intro h
    exact hz' (by rw [h, coeff_zero])
  refine ⟨g, hg, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro i _
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow, natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hfn),
      natDegree_X_pow, natDegree_pow]
    have hc' := Nat.mul_le_mul_right f.natDegree
      ((Nat.mul_le_mul_left E i.2.2.isLt.le).trans her.le)
    have hb := Nat.mul_le_mul_left Q i.2.1.isLt.le
    unfold Q at *
    omega
  intro x hx
  have hE : E ≠ 0 := by rintro rfl; simp at hdim
  have hx' : f.eval x ≠ 0 := fun h => hη (by rw [← hx, h, zero_pow hE])
  rw [le_rootMultiplicity_iff hg, X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
  intro j hj
  rw [taylor_coeff]
  apply mul_left_cancel₀ (pow_ne_zero j hx')
  rw [mul_zero]
  let k : Fin M := ⟨j, hj⟩
  have h0 := congrArg (eval x) (hz k)
  rw [eval_finsetSum, eval_zero] at h0
  refine Eq.trans ?_ h0
  unfold g
  rw [map_sum, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi := congrArg (eval x) (he k i)
  simp only [eval_mul, eval_pow, pow_mul (f.eval x), hx, k] at hi
  rw [C_mul', map_smul, eval_smul, smul_eq_mul]
  unfold W A
  rw [freeze_pow _ x (hj.trans_le hm), eval_mul, eval_C, eval_mul, eval_C, eval_mul, eval_pow,
    eval_X]
  linear_combination c i * x ^ i.2.1.val * hi

end MetaMathlibExt.FiniteFieldLine
