/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Zeros of the polar derivative of a complex polynomial -/

public noncomputable section
namespace Polynomial
open ComplexConjugate

/-- **The polar derivative of a complex polynomial.** For a polynomial $p$ of degree $n$ and a
pole $\alpha$, this is $n p(X)+(\alpha-X)p'(X)$.

Source: F. A. Fneish, *On Sendov's Conjecture*, M.S. thesis, American University of Beirut
(2025), [thesis](https://scholarworks.aub.edu.lb/items/4deb37f2-6d85-43ea-afd6-235ce2b1e6ce),
§3.1.1, Definition 3.1.1, p. 12. The zero-polynomial case is defined here to be zero.

See also A. Aziz, *A new proof of Laguerre's theorem about the zeros of polynomials*,
Bull. Austral. Math. Soc. 33 (1986). -/
@[expose] def polarDerivative (p : ℂ[X]) (α : ℂ) : ℂ[X] :=
  (p.natDegree : ℂ[X]) * p + (C α - X) * p.derivative

private lemma polar_coeff (p : ℂ[X]) (α : ℂ) (j : ℕ) :
    (p.polarDerivative α).coeff j = ((p.natDegree : ℂ) - j) * p.coeff j +
      α * ((j + 1 : ℕ) : ℂ) * p.coeff (j + 1) := by
  have coeffX : (X * p.derivative).coeff j = (j : ℂ) * p.coeff j := by
    cases j with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [polarDerivative, sub_mul, coeff_add, coeff_sub, ← C_eq_natCast, coeff_C_mul, coeff_C_mul,
    coeffX, coeff_derivative]; push_cast; ring

-- A nonempty multiset of points in a closed disk has its arithmetic mean in that disk.
private lemma mean_disk {ι : Type*} (s : Multiset ι) (f : ι → ℂ) (b v : ℂ) (R : ℝ)
    (pos : 0 < s.card) (each : ∀ x ∈ s, ‖f x - b‖ ≤ R)
    (mean : (s.map f).sum = (s.card : ℂ) * v) : ‖v - b‖ ≤ R := by
  have bound (t : Multiset ι) (ht : ∀ x ∈ t, ‖f x - b‖ ≤ R) :
      ‖(t.map f).sum - (t.card : ℂ) * b‖ ≤ (t.card : ℝ) * R := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      have ha := ht a (Multiset.mem_cons_self ..)
      have tail := ih (fun x hx ↦ ht x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      rw [show f a + (t.map f).sum - ((t.card : ℂ) * b + b) =
        (f a - b) + ((t.map f).sum - (t.card : ℂ) * b) by ring]
      exact (norm_add_le ..).trans (by linarith)
  have le := bound s each
  rw [mean, ← mul_sub, norm_mul, Complex.norm_natCast] at le
  exact le_of_mul_le_mul_left le (by exact_mod_cast pos)

-- Under z ↦ h/(w-z), the disk with center c and radius R becomes the disk with center
-- conj(w-c) and radius R, where h = ‖w-c‖²-R². This equivalence is only used away from w.
private lemma inverse_disk (A s : ℂ) (R : ℝ) (rpos : 0 ≤ R) (outside : R < ‖A‖)
    (ne : A - s ≠ 0) :
    ‖((‖A‖ ^ 2 - R ^ 2 : ℝ) : ℂ) / (A - s) - conj A‖ ≤ R ↔ ‖s‖ ≤ R := by
  have ident : ‖conj A * s - (R : ℂ) ^ 2‖ ^ 2 - R ^ 2 * ‖A - s‖ ^ 2 =
      (‖A‖ ^ 2 - R ^ 2) * (‖s‖ ^ 2 - R ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_pow]; ring
  have num : ((‖A‖ ^ 2 - R ^ 2 : ℝ) : ℂ) - conj A * (A - s) = conj A * s - (R : ℂ) ^ 2 := by
    push_cast; rw [mul_sub, Complex.conj_mul']; ring
  rw [div_sub' ne, mul_comm (A - s) (conj A), num, norm_div, div_le_iff₀ (norm_pos_iff.mpr ne)]
  have gap : 0 < ‖A‖ ^ 2 - R ^ 2 := sub_pos.mpr ((sq_lt_sq₀ rpos (norm_nonneg _)).mpr outside)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg rpos (norm_nonneg _)), mul_pow,
    ← sub_nonpos, ident, ← sq_le_sq₀ (norm_nonneg s) rpos]
  constructor
  · intro h; by_contra! gt; exact (not_lt_of_ge h) (mul_pos gap (sub_pos.mpr gt))
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos gap.le (sub_nonpos.mpr h)

private lemma polar_degree {p : ℂ[X]} {n : ℕ} (hd : p.natDegree = n + 1) (c α : ℂ) (R : ℝ)
    (roots : ∀ x ∈ p.roots, ‖x - c‖ ≤ R) (outside : R < ‖α - c‖) :
    (p.polarDerivative α).degree = (n : WithBot ℕ) := by
  have pn : p ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)
  have count := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have notmean : p.roots.sum ≠ ((n + 1 : ℕ) : ℂ) * α := by
    intro eq; apply (not_le_of_gt outside)
    apply mean_disk p.roots id c α R (by omega) roots
    simpa [← count, hd] using eq
  have next := (IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega), hd, Nat.add_sub_cancel] at next
  apply degree_eq_of_le_of_coeff_ne_zero
  · apply (degree_le_iff_coeff_zero _ _).mpr; intro j hj
    have gt : n < j := by exact_mod_cast hj
    rw [polar_coeff, hd, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j + 1 by omega)]
    rcases eq_or_lt_of_le (show n + 1 ≤ j by omega) with eq | lt
    · simp [← eq]
    · simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega)]
  · rw [polar_coeff, hd, next, ← hd, coeff_natDegree, hd]
    have lc := leadingCoeff_ne_zero.mpr pn
    convert mul_ne_zero lc (sub_ne_zero.mpr notmean.symm) using 1; push_cast; ring

/-- **Laguerre's closed-disk theorem for the polar derivative.** Let $p$ be a complex polynomial
of positive degree $n$ whose zeros all lie in $|z-c|\le R$. For a pole $\alpha$ with
$|\alpha-c|>R$, the polar derivative has degree exactly $n-1$ and all its zeros lie in the
same closed disk. Multiplicities are unrestricted, and the radius may be zero.

Source: F. A. Fneish, *On Sendov's Conjecture*, M.S. thesis, American University of Beirut
(2025), [thesis](https://scholarworks.aub.edu.lb/items/4deb37f2-6d85-43ea-afd6-235ce2b1e6ce),
§3.1, p. 11, and §3.1.3, Theorem 3.1.1, pp. 16–17, for Laguerre's zero-location theorem
(original not read), specialized to a closed disk. Exact degree under the exterior-pole
hypothesis and the zero-radius case are proved here.

See also A. Aziz, *A new proof of Laguerre's theorem about the zeros of polynomials*,
Bull. Austral. Math. Soc. 33 (1986). -/
theorem polarDerivative_degree_and_roots_in_disk (p : ℂ[X]) (c α : ℂ) (R : ℝ)
    (pos : 0 < p.natDegree) (rpos : 0 ≤ R) (roots : ∀ x ∈ p.roots, ‖x - c‖ ≤ R)
    (outside : R < ‖α - c‖) :
    (p.polarDerivative α).degree = ((p.natDegree - 1 : ℕ) : WithBot ℕ) ∧
      ∀ w ∈ (p.polarDerivative α).roots, ‖w - c‖ ≤ R := by
  obtain ⟨n, hd⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨by simpa [hd] using polar_degree hd c α R roots outside, ?_⟩
  intro w hw; by_contra! wo
  have pn : p ≠ 0 := ne_zero_of_natDegree_gt pos
  have pw : p.eval w ≠ 0 := fun e ↦ (not_le_of_gt wo) (roots w ((mem_roots pn).mpr e))
  have root := (isRoot_of_mem_roots hw).eq_zero
  simp only [polarDerivative, eval_add, eval_mul, eval_natCast, eval_sub, eval_C, eval_X] at root
  let N : ℂ := p.natDegree
  have n0 : N ≠ 0 := by dsimp [N]; exact_mod_cast pos.ne'
  have wa : w - α ≠ 0 := by
    intro e; have eq := sub_eq_zero.mp e; subst w
    exact (mul_ne_zero n0 pw) (by simpa only [sub_self, zero_mul, add_zero] using root)
  let S := p.roots
  have logd := (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum pw
  have balance : (S.map (fun t ↦ 1 / (w - t))).sum = N / (w - α) := by
    apply (eq_div_iff wa).mpr; apply mul_right_cancel₀ pw
    rw [logd] at root; change N * _ + _ * (_ * (S.map _).sum) = 0 at root
    linear_combination -root
  let h : ℂ := ((‖w - c‖ ^ 2 - R ^ 2 : ℝ) : ℂ)
  have geom (t : ℂ) (ne : w - t ≠ 0) : ‖h / (w - t) - conj (w - c)‖ ≤ R ↔ ‖t - c‖ ≤ R := by
    simpa [h] using inverse_disk (w - c) (t - c) R rpos wo (by simpa using ne)
  apply (not_le_of_gt outside); apply (geom α wa).mp
  apply mean_disk S (fun t ↦ h / (w - t)) (conj (w - c)) _ R
  · change 0 < p.roots.card; rwa [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  · intro t ht; apply (geom t ?_).mpr (roots t ht); exact sub_ne_zero.mpr fun eq ↦ pw
      ((isRoot_of_mem_roots (eq ▸ ht)).eq_zero)
  · simp_rw [show ∀ t, h / (w - t) = h * (1 / (w - t)) by intro t; ring]
    rw [Multiset.sum_map_mul_left, balance]; change _ = (p.roots.card : ℂ) * _
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]; dsimp [N]; ring

end Polynomial
