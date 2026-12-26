/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LorentzianPolynomials
import MathlibExt.Combinatorics.Matroid.StrongMason
import MathlibExt.Combinatorics.StableLorentzian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Directional derivatives of Lorentzian polynomials

Source: [P. Brändén and J. Huh, *Lorentzian polynomials* (arXiv:1902.03719v8,
Definition 2.6, p. 10 and Corollary 2.11, p. 13)][brandenhuh2024lorentzian].

Rather than use the theorem on nonnegative substitutions, we prove the closure property
directly by induction on the degree. An exchange in the
support may need a second exchange if the first one moves a unit into the coordinate
removed by differentiation. For the cubic case we apply the local-to-global theorem of
`MathlibExt.Combinatorics.Matroid.StrongMason` to the Hessians of the partial derivatives.
The exchange axiom supplies connectivity for positive directions, and a limit gives the
boundary directions.
-/

public section

namespace MathlibExt.Combinatorics.LorentzianToolboxWanted

open MvPolynomial Finsupp Filter UpperHalfPlane
open Matrix (mulVec)
open scoped Topology
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.StrongMasonWanted.Combinatorics.StrongMason

variable {n : ℕ}

private lemma directional_nn {p : MvPolynomial (Fin n) ℝ} (hp : NN p)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) : NN (∑ i, a i • pderiv i p) := by
  intro m
  simp only [coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (partial_nn hp i m)

private lemma directional_support {p : MvPolynomial (Fin n) ℝ} (hp : NN p)
    {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (m : Fin n →₀ ℕ) :
    m ∈ (∑ i, a i • pderiv i p : MvPolynomial (Fin n) ℝ).support ↔
      ∃ i, a i ≠ 0 ∧ m + single i 1 ∈ p.support := by
  simp only [← partial_mem]
  simp only [MvPolynomial.mem_support_iff, coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha i) (partial_nn hp i m)),
    Finset.mem_univ, forall_true_left, not_forall, mul_eq_zero, not_or]

private lemma directional_mconvex {J : Set (Fin n →₀ ℕ)} (hJ : IsMConvex J) (a : Fin n → ℝ) :
    IsMConvex {m | ∃ i, a i ≠ 0 ∧ m + single i 1 ∈ J} := by
  rintro α ⟨k, hk, hα⟩ β ⟨l, hl, hβ⟩ i hi
  let r := α - single i 1
  have hr : r + single i 1 = α := tsub_add_cancel_of_le (single_le_iff.mpr (by omega))
  have hri : β i ≤ r i := by simp only [r, tsub_apply, single_eq_same]; omega
  have deficit (j) (hj : r j < β j) : α j < β j := by
    have hne : i ≠ j := by rintro rfl; omega
    rw [← hr, Finsupp.add_apply, single_eq_of_ne hne.symm, add_zero]
    exact hj
  -- If we can replace i by l, the two lifted exponents now have l in common.
  have finish (h : r + single l 1 + single k 1 ∈ J) :
      ∃ j, α j < β j ∧ ∃ t, a t ≠ 0 ∧ r + single j 1 + single t 1 ∈ J := by
    by_cases hkb : r k < β k
    · exact ⟨k, deficit k hkb, l, hl, by rwa [add_right_comm]⟩
    obtain ⟨j, hj, hj'⟩ := hJ _ h _ hβ k (by simp only [Finsupp.add_apply, single_eq_same]; omega)
    simp only [Finsupp.add_apply] at hj
    rw [add_tsub_cancel_right, add_right_comm] at hj'
    exact ⟨j, deficit j (by omega), l, hl, hj'⟩
  by_cases hil : i = l
  · apply finish
    rwa [← hil, hr]
  obtain ⟨j, hj, hj'⟩ := hJ _ hα _ hβ i (by
    simp only [Finsupp.add_apply, single_eq_of_ne hil]; omega)
  rw [← hr, add_right_comm, add_tsub_cancel_right, add_right_comm] at hj'
  by_cases hjl : j = l
  · exact finish (hjl ▸ hj')
  · simp only [Finsupp.add_apply, single_eq_of_ne hjl] at hj
    exact ⟨j, by omega, k, hk, hj'⟩

-- Euler's identity in degrees one and two, keeping the coefficients real until evaluation.
private lemma linear_expansion {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous 1) :
    p = ∑ i, X i * C (p.coeff (single i 1)) := by
  refine (one_smul ℕ p).symm.trans (hp.sum_X_mul_pderiv.symm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => congrArg (X i * ·) ?_
  have h : (pderiv i p).IsHomogeneous 0 := hp.pderiv
  simpa [coeff_pderiv] using totalDegree_eq_zero_iff_eq_C.mp
    ((totalDegree_zero_iff_isHomogeneous _).mpr h)

private lemma stable_linear (p : H n 1) (hp : NN p.1) : IsStable p.1 := by
  by_cases h : p.1 = 0
  · exact Or.inl h
  right
  intro z hz
  have hpos := eval_pos_strict hp h (fun i => (z i).im_pos)
  rw [linear_expansion p.2] at hz hpos
  apply hpos.ne'
  have him := congrArg Complex.imAddGroupHom hz
  simpa [map_sum, Complex.mul_im, Function.comp_def] using him

private lemma hessian_entry (q : H n 2) (i j : Fin n) :
    q.hessian i j = (pderiv i q.1).coeff (single j 1) := by
  by_cases hij : i = j
  · subst j
    simp [H.hessian, coeff_pderiv, ← single_add, mul_comm, one_add_one_eq_two]
  · simp [H.hessian, coeff_pderiv, hij, single_eq_of_ne hij, add_comm]

private lemma hessian_symm (q : H n 2) (i j : Fin n) : q.hessian i j = q.hessian j i := by
  by_cases hij : i = j
  · rw [hij]
  · simp [H.hessian, hij, Ne.symm hij, add_comm]

private lemma quadratic_expansion (q : H n 2) :
    (2 : ℕ) • q.1 = ∑ i, X i * ∑ j, X j * C (q.hessian i j) := by
  rw [← q.2.sum_X_mul_pderiv]
  refine Finset.sum_congr rfl fun i _ => congrArg (X i * ·) ?_
  simp only [hessian_entry]
  exact linear_expansion q.2.pderiv

private lemma hessian_pos (q : H n 2) (hq : NN q.1) (hne : q.1 ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) : 0 < bil q.hessian x x := by
  have h := congrArg (eval x) (quadratic_expansion q)
  simp only [map_nsmul, map_sum, map_mul, eval_X, eval_C, mul_comm (x _) (q.hessian _ _)] at h
  have hp := eval_pos_strict hq hne hx
  simp only [bil, dotProduct, mulVec]
  rw [← h, two_smul]
  exact add_pos hp hp

private lemma quadratic_zero (q : H n 2) (x y : Fin n → ℝ) :
    aeval (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) q.1 = 0 ↔
      bil q.hessian x x = bil q.hessian y y ∧ bil q.hessian x y = 0 := by
  let z (i : Fin n) := (x i : ℂ) + (y i : ℂ) * Complex.I
  have expand : (2 : ℂ) * aeval z q.1 =
      (bil q.hessian x x - bil q.hessian y y : ℝ) +
        ((bil q.hessian x y + bil q.hessian y x : ℝ) : ℂ) * Complex.I := by
    have h := congrArg (aeval z) (quadratic_expansion q)
    rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat] at h
    simp only [map_sum, map_mul, aeval_X, aeval_C] at h
    rw [h]
    simp only [z, bil, dotProduct, mulVec, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap ℝ ℂ (q.hessian i j) = (q.hessian i j : ℂ) from rfl]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← mul_eq_zero_iff_left (show (2 : ℂ) ≠ 0 by norm_num), expand, bil_comm (hessian_symm q) y x]
  simp [Complex.ext_iff, Complex.mul_re, Complex.mul_im, sub_eq_zero, ← two_mul]

private lemma hyp_iff_stable (q : H n 2) (hq : NN q.1) : Hyp q.hessian ↔ IsStable q.1 := by
  by_cases he : q.1 = 0
  · refine ⟨fun _ => Or.inl he, fun _ u v hu => ?_⟩
    simp [bil, dotProduct, mulVec, H.hessian, he] at hu
  constructor
  · intro hh
    right
    intro z hz
    let x (i : Fin n) := (z i : ℂ).re
    let y (i : Fin n) := (z i : ℂ).im
    have hxy : (fun i => (x i : ℂ) + (y i : ℂ) * Complex.I) = ((↑) : ℍ → ℂ) ∘ z :=
      funext fun i => Complex.re_add_im _
    rw [← hxy, quadratic_zero] at hz
    obtain ⟨heq, horth⟩ := hz
    have hy := hessian_pos q hq he (x := y) (fun i => (z i).im_pos)
    have h := hh y x hy
    rw [bil_comm (hessian_symm q) y x, horth, heq] at h
    nlinarith
  · intro hs
    -- If the inequality fails, construct two Hessian-orthogonal vectors on which the
    -- quadratic form has the same positive value. Taking the second in the positive
    -- orthant gives a forbidden zero.
    let x : Fin n → ℝ := fun _ => 1
    have hx : ∀ i, 0 < x i := fun _ => zero_lt_one
    refine hyp_of_hyp_at (hessian_symm q) (hessian_pos q hq he hx) fun v => ?_
    by_contra! h
    let Δ := bil q.hessian x x * bil q.hessian v v - bil q.hessian x v ^ 2
    have hd : 0 < Δ := sub_pos.mpr h
    let w := bil q.hessian x x • v - bil q.hessian x v • x
    let y := Real.sqrt Δ • x
    have hy (i) : 0 < y i := mul_pos (Real.sqrt_pos_of_pos hd) (hx i)
    let z (i) : ℍ := ⟨(w i : ℂ) + (y i : ℂ) * Complex.I, by simpa using hy i⟩
    apply hs.resolve_left he z
    refine (quadratic_zero q w y).mpr ⟨?_, ?_⟩
    · have hyy : bil q.hessian y y = Δ * bil q.hessian x x := by
        rw [← Real.sq_sqrt hd.le, sq]
        simp [y, bil, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, mul_assoc]
      rw [hyy]
      dsimp only [w, Δ]
      rw [sub_smul_bil, bil_sub_smul, bil_sub_smul, bil_comm (hessian_symm q) v x]
      ring
    · have hw : bil q.hessian x w = 0 := by
        dsimp only [w]
        rw [bil_sub_smul, mul_comm, sub_self]
      rw [bil_comm (hessian_symm q) w y]
      simpa [y, bil, smul_dotProduct] using congrArg (Real.sqrt Δ * ·) hw

private noncomputable def cubicPartial (f : H n 3) (i : Fin n) : H n 2 :=
  ⟨pderiv i f.1, f.2.pderiv⟩

private noncomputable def cubicMatrix (f : H n 3) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j k => ∑ i, x i * (cubicPartial f i).hessian j k

private lemma cubic_swap (f : H n 3) (i j k : Fin n) :
    (cubicPartial f i).hessian j k = (cubicPartial f j).hessian i k := by
  rw [hessian_entry, hessian_entry]
  simp only [cubicPartial, pderiv_comm j i]

private lemma cubic_nonneg (f : H n 3) (hf : NN f.1) (i j k : Fin n) :
    0 ≤ (cubicPartial f i).hessian j k := by
  rw [hessian_entry]
  exact partial_nn (partial_nn hf i) j _

private lemma cubic_edge (f : H n 3) (hf : NN f.1) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (i j : Fin n) : 0 < cubicMatrix f x i j ↔
      ∃ k, single i 1 + single j 1 + single k 1 ∈ f.1.support := by
  unfold cubicMatrix
  rw [Finset.sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (hx k).le (cubic_nonneg f hf k i j))]
  simp only [Finset.mem_univ, true_and, mul_pos_iff_of_pos_left (hx _)]
  refine exists_congr fun k => ?_
  rw [lt_iff_le_and_ne, and_iff_right (cubic_nonneg f hf k i j), ne_comm,
    hessian_symm, hessian_entry, ← MvPolynomial.mem_support_iff, partial_mem]
  exact partial_mem f.1 k _

-- Every supported triple has a single colour. Two triples of different colours would
-- have disjoint supports, so a single exchange would produce a mixed triple.
private lemma cubic_connected (f : H n 3) (hf : f ∈ M n 3) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (w : Fin n → ℝ) (hw : ∀ i j, 0 < cubicMatrix f x i j → w i = w j) :
    ∃ r, ∀ i, (∃ j, 0 < cubicMatrix f x i j) → w i = r := by
  have edge (i j k) (h : single i 1 + single j 1 + single k 1 ∈ f.1.support) : w i = w j :=
    hw i j ((cubic_edge f hf.2 hx i j).2 ⟨k, h⟩)
  have colour (i j k) (h : single i 1 + single j 1 + single k 1 ∈ f.1.support) (t : Fin n)
      (ht : 0 < (single i 1 + single j 1 + single k 1 : Fin n →₀ ℕ) t) : w t = w i := by
    by_cases hi : i = t
    · rw [hi]
    by_cases hj : j = t
    · rw [← hj]; exact (edge i j k h).symm
    by_cases hk : k = t
    · rw [← hk]; exact (edge i k j (by rwa [add_right_comm])).symm
    simp [hi, hj, hk] at ht
  by_cases hn : ∃ i j, 0 < cubicMatrix f x i j
  · obtain ⟨u, v, huv⟩ := hn
    obtain ⟨s, hs⟩ := (cubic_edge f hf.2 hx u v).mp huv
    refine ⟨w u, ?_⟩
    rintro i ⟨j, hij⟩
    obtain ⟨k, hk⟩ := (cubic_edge f hf.2 hx i j).mp hij
    by_contra hne
    have h0 := Nat.eq_zero_of_not_pos (fun h => hne (colour u v s hs i h))
    obtain ⟨t, ht, ht'⟩ := hf.1 _ hk _ hs i (by rw [h0]; simp)
    rw [add_assoc, add_tsub_cancel_left] at ht'
    exact hne ((edge i j k hk).trans ((edge j t k (by rwa [add_right_comm])).trans
      (colour u v s hs t (Nat.zero_le _ |>.trans_lt ht))))
  · exact ⟨0, fun i hi => (hn ⟨i, hi⟩).elim⟩

private lemma cubic_hyp_pos (f : H n 3) (hf : f ∈ L n 3) {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    Hyp (cubicMatrix f x) := by
  refine hyp_of_local_of_connected (T := fun i => (cubicPartial f i).hessian) zero_lt_one hx
    ?_ ?_ (cubic_nonneg f hf.1.2) ?_ ?_ ?_ (cubic_connected f hf.1 hx)
  · exact fun i j => Finset.sum_congr rfl fun k _ => congrArg (x k * ·) (hessian_symm _ i j)
  · exact fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hx k).le (cubic_nonneg f hf.1.2 k i j)
  · intro i j; rw [one_mul]; rfl
  · intro i j
    rw [one_mul]
    exact Finset.sum_congr rfl fun k _ => congrArg (x k * ·) (cubic_swap f i k j)
  · exact fun i => (hyp_iff_stable (cubicPartial f i) (partial_nn hf.1.2 i)).mpr (hf.2 i).1

private lemma cubic_hyp (f : H n 3) (hf : f ∈ L n 3) {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Hyp (cubicMatrix f a) := by
  let B (t : ℝ) := cubicMatrix f (fun i => a i + t)
  have lim (u v) : Tendsto (fun t => bil (B t) u v) (𝓝[>] 0) (𝓝 (bil (cubicMatrix f a) u v)) := by
    have hc : Continuous (fun t => bil (B t) u v) := by
      simp only [bil, dotProduct, mulVec, B, cubicMatrix]
      fun_prop
    simpa [B] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  intro u v hu
  apply le_of_tendsto_of_tendsto ((lim u u).mul (lim v v)) ((lim u v).pow 2)
  filter_upwards [self_mem_nhdsWithin, (lim u u).eventually_const_lt hu] with t ht htu
  exact cubic_hyp_pos f hf (fun i => add_pos_of_nonneg_of_pos (ha i) ht) u v htu

/-- **Directional derivatives in nonnegative directions** (Brändén and Huh, *Lorentzian
polynomials*, Ann. of Math. 192 (2020), Corollary 2.11). If `f` lies in `L n (d + 1)` and
`a_1, …, a_n ≥ 0`, then `∑_i a_i ∂_i f` lies in `L n d`. -/
theorem mem_L_directional_derivative {n d : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (f : H n (d + 1)) (hf : f ∈ L n (d + 1)) (g : H n d)
    (hg : g.1 = ∑ i, a i • pderiv i f.1) : g ∈ L n d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hn : NN f.1 := by
      match d with
      | 0 | 1 => exact hf.2
      | _ + 2 => exact hf.1.2
    have hgn : NN g.1 := hg.symm ▸ directional_nn hn ha
    match d with
    | 0 =>
      refine ⟨?_, hgn⟩
      by_cases h : g.1 = 0
      · exact Or.inl h
      have he := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr g.2)
      have hc : g.1.coeff 0 ≠ 0 := by intro hh; apply h; rw [he, hh, map_zero]
      exact Or.inr fun z => by rw [he]; simpa using hc
    | 1 => exact ⟨stable_linear g hgn, hgn⟩
    | 2 =>
      refine ⟨(hyp_iff_stable g hgn).mp ?_, hgn⟩
      have he : g.hessian = cubicMatrix f a := by
        ext i j
        simp only [hessian_entry, hg, map_sum, Derivation.map_smul, coeff_sum, MvPolynomial.coeff_smul,
          smul_eq_mul, cubicMatrix]
        rfl
      rw [he]
      exact cubic_hyp f hf ha
    | d + 3 =>
      refine ⟨⟨?_, hgn⟩, fun i => ih (d + 2) (by omega) ⟨_, f.2.pderiv⟩ (hf.2 i) _ ?_⟩
      · have hs : (g.1.support : Set (Fin n →₀ ℕ)) =
            {m | ∃ i, a i ≠ 0 ∧ m + single i 1 ∈ f.1.support} := by
          ext m
          rw [hg]
          exact directional_support hn ha m
        rw [hs]
        exact directional_mconvex hf.1.1 a
      · simp only [hg, map_sum, Derivation.map_smul, pderiv_comm i]

end MathlibExt.Combinatorics.LorentzianToolboxWanted
