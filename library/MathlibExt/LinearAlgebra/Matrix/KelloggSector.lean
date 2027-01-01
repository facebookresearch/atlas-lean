/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kellogg's sector for matrices with positive principal minors

The coefficients of the characteristic polynomial of the negative matrix are sums of
principal minors. For $n\ge 2$ and nonzero $w$ with $|\arg w|\le\pi/n$, a common rotation
puts all terms evaluated at $w$ in the closed right half-plane and at least one in its
interior. Small positive scalar shifts of a signed cycle show sharpness.
-/

public section
namespace Matrix
namespace KelloggSector

open Finset Polynomial Complex

private noncomputable abbrev minor {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (s : Finset ι) :=
  (A.submatrix (Subtype.val : s → ι) Subtype.val).det

private lemma coeff_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (-A).charpoly.coeff (Fintype.card ι - k) = ∑ s ∈ univ.powersetCard k, minor A s := by
  rw [charpoly_coeff_eq_sum_minors _ _ hk, mul_sum]; apply sum_congr rfl; intro s hs
  have card := (mem_powersetCard.mp hs).2
  change (-1 : ℝ) ^ k * (-(A.submatrix (Subtype.val : s → ι) Subtype.val)).det = _
  rw [det_neg, Fintype.card_coe, card, ← mul_assoc, ← mul_pow]; simp [minor]

private lemma abs_arg_neg {z : ℂ} (hz : z ≠ 0) : |(-z).arg| = Real.pi - |z.arg| := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [arg_neg_eq_arg_add_pi_of_im_neg h, abs_of_neg (arg_neg_iff.mpr h),
      abs_of_nonneg (by linarith [neg_pi_lt_arg z] : 0 ≤ z.arg + Real.pi)]; ring
  · have real : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h)
    by_cases p : 0 ≤ z.re
    · have zp : 0 < z.re := lt_of_le_of_ne p (by intro e; apply hz; rw [real, ← e]; simp)
      rw [real, ← ofReal_neg, arg_ofReal_of_neg (neg_neg_of_pos zp), arg_ofReal_of_nonneg p]
      simp
    · rw [real, ← ofReal_neg, arg_ofReal_of_nonneg (by linarith),
        arg_ofReal_of_neg (lt_of_not_ge p)]
      simp
  · rw [arg_neg_eq_arg_sub_pi_of_im_pos h, abs_of_nonneg (arg_nonneg_iff.mpr h.le),
      abs_of_nonpos (by linarith [arg_le_pi z] : z.arg - Real.pi ≤ 0)]; ring

private lemma zero_exclusion {n : ℕ} (hn : 2 ≤ n) (p : ℝ[X]) (deg : p.natDegree = n)
    (pos : ∀ k ≤ n, 0 < p.coeff k) {w : ℂ} (zero : p.eval₂ (algebraMap ℝ ℂ) w = 0)
    (nw : w ≠ 0) : Real.pi / n < |w.arg| := by
  by_contra! small
  let c := (n : ℝ) / 2
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cn : 1 ≤ c := by dsimp [c]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
  have val : c * (Real.pi / n) = Real.pi / 2 := by dsimp [c]; field_simp
  let a (k : ℕ) := ((k : ℝ) - c) * w.arg
  have angle (k : ℕ) (hk : k ≤ n) : |a k| ≤ Real.pi / 2 := by
    rw [← val, abs_mul]; apply mul_le_mul _ small (abs_nonneg _) (by linarith)
    apply abs_le.mpr; dsimp [c]; constructor <;>
      linarith [show (k : ℝ) ≤ n by exact_mod_cast hk, Nat.cast_nonneg (α := ℝ) k]
  have inside : |a 1| < Real.pi / 2 := by
    dsimp [a]; rw [abs_mul, ← val]; push_cast
    calc |1 - c| * |w.arg| ≤ |1 - c| * (Real.pi / n) := by gcongr
         _ < _ := by gcongr; rw [abs_of_nonpos (by linarith : 1 - c ≤ 0)]; linarith
  let u := exp (((-c * w.arg : ℝ) : ℂ) * I)
  have rot (k : ℕ) : (((p.coeff k : ℂ) * w ^ k) * u).re =
      p.coeff k * ‖w‖ ^ k * Real.cos (a k) := by
    have polar : w ^ k = (‖w‖ ^ k : ℝ) * exp (((k * w.arg : ℝ) : ℂ) * I) := by
      calc w ^ k = ((‖w‖ : ℂ) * exp (w.arg * I)) ^ k := by rw [norm_mul_exp_arg_mul_I]
           _ = _ := by rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
    rw [polar]; dsimp only [u]; rw [mul_assoc, mul_assoc _ (exp _) (exp _), ← exp_add]
    have e : (((k * w.arg : ℝ) : ℂ) * I + ((-c * w.arg : ℝ) : ℂ) * I) = ((a k : ℝ) : ℂ) * I := by
      dsimp [a]; push_cast; ring
    rw [e, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re]; ring
  rw [eval₂_eq_sum_range, deg] at zero
  change (∑ i ∈ range (n + 1), (p.coeff i : ℂ) * w ^ i) = 0 at zero
  have total := congrArg (fun z : ℂ ↦ (z * u).re) zero
  change ((∑ i ∈ range (n + 1), (p.coeff i : ℂ) * w ^ i) * u).re = (0 * u).re at total
  simp only [sum_mul, re_sum, zero_mul, zero_re, rot] at total
  have strict : 0 < ∑ k ∈ range (n + 1), p.coeff k * ‖w‖ ^ k * Real.cos (a k) := by
    apply sum_pos'
    · intro k hk; have kn : k ≤ n := by simpa using mem_range.mp hk
      exact mul_nonneg (mul_nonneg (pos k kn).le (pow_nonneg (norm_nonneg _) _))
        (Real.cos_nonneg_of_mem_Icc (abs_le.mp (angle k kn)))
    · refine ⟨1, mem_range.mpr (by omega), mul_pos (mul_pos (pos 1 (by omega))
        (pow_pos (norm_pos_iff.mpr nw) _)) (Real.cos_pos_of_mem_Ioo (abs_lt.mp inside))⟩
  linarith

private lemma necessity {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (pos : ∀ s, 0 < minor A s) {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    z ≠ 0 ∧ |z.arg| < Real.pi - Real.pi / n := by
  let p := (-A).charpoly
  have deg : p.natDegree = n := by simp [p, charpoly_natDegree_eq_dim]
  have coeff (k) (hk : k ≤ n) : 0 < p.coeff k := by
    have e := coeff_neg A (n - k) (by simp)
    simp only [Fintype.card_fin, Nat.sub_sub_self hk] at e
    rw [show p.coeff k = _ from e]
    exact sum_pos (fun s _ ↦ pos s) (powersetCard_nonempty.mpr (by simp))
  have negs : -z ∈ spectrum ℂ ((-A).map (algebraMap ℝ ℂ)) := by
    rw [Matrix.map_neg _ (map_neg _) A, ← spectrum.neg_eq]; simpa using hz
  have root := mem_spectrum_iff_isRoot_charpoly.mp negs
  rw [charpoly_map, IsRoot.def, eval_map] at root
  have nz : z ≠ 0 := by
    intro e; subst z
    exact (coeff 0 (Nat.zero_le _)).ne' (by simpa [p] using root)
  have h := zero_exclusion hn p deg coeff root (neg_ne_zero.mpr nz)
  rw [abs_arg_neg nz] at h; exact ⟨nz, by linarith⟩


-- The cycle has one exceptional edge weight: its product cancels the sign of the cycle.
private def edge (n : ℕ) [NeZero n] (i : Fin n) : ℝ :=
  if i = (finRotate n).symm 0 then (-1) ^ (n - 1) else 1

private noncomputable def cycle (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (edge n) * (finRotate n).permMatrix ℝ

private lemma cycle_det (n : ℕ) [NeZero n] : (cycle n).det = 1 := by
  rw [cycle, det_mul, det_diagonal, det_permutation, sign_finRotate]
  simp [edge, ← mul_pow]

private lemma cycle_minor {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → Fin n) (inj : Function.Injective e) : 0 ≤ ((cycle n).submatrix e e).det := by
  classical
  rcases isEmpty_or_nonempty ι with empty | nonempty
  · simp
  by_cases onto : Function.Surjective e
  · let f := Equiv.ofBijective e ⟨inj, onto⟩
    rw [show ((cycle n).submatrix e e).det = (cycle n).det from det_submatrix_equiv_self f _,
      cycle_det]; norm_num
  have exit : ∃ i, finRotate n (e i) ∉ Set.range e := by
    by_contra! stays
    have closed : Set.MapsTo (finRotate n) (Set.range e) (Set.range e) := by
      rintro _ ⟨i, rfl⟩; exact stays i
    apply onto; intro j; let i := Classical.choice nonempty
    let k := j - e i
    have step := closed.iterate k.val (Set.mem_range_self i)
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply] at step
    simpa [k] using step
  obtain ⟨i, hi⟩ := exit
  rw [det_eq_zero_of_row_eq_zero i]
  intro j; have ne : finRotate n (e i) ≠ e j := fun h ↦ hi ⟨j, h.symm⟩
  rw [finRotate_apply] at ne
  simp [cycle, submatrix_apply, diagonal_mul, Equiv.Perm.permMatrix, ne]

private lemma shift_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : ∀ s, 0 ≤ minor B s) {t : ℝ} (ht : 0 < t) : 0 < (scalar ι t + B).det := by
  let p := (-B).charpoly
  have starts : (scalar ι t + B).det = p.eval t := by simp [p, eval_charpoly]
  rw [starts, eval_eq_sum_range]; apply sum_pos'
  · intro k hk; have hk' : k ≤ Fintype.card ι := by simpa [p, charpoly_natDegree_eq_dim] using hk
    have eq := coeff_neg B (Fintype.card ι - k) (Nat.sub_le ..)
    rw [Nat.sub_sub_self hk'] at eq
    exact mul_nonneg (eq ▸ sum_nonneg (fun i _ ↦ hB i)) (pow_nonneg ht.le k)
  · refine ⟨p.natDegree, by simp, ?_⟩
    rw [coeff_natDegree, show p.leadingCoeff = 1 from (-B).charpoly_monic, one_mul]
    exact pow_pos ht _

private lemma principal_shift {n : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t) (s : Finset (Fin n)) :
    0 < minor (scalar (Fin n) t + cycle n) s := by
  let B : Matrix s s ℝ := (cycle n).submatrix (Subtype.val : s → Fin n) Subtype.val
  have hs : ((scalar (Fin n) t + cycle n).submatrix (Subtype.val : s → Fin n) Subtype.val) =
      scalar s t + B := by
    change ((scalar (Fin n) t).submatrix (Subtype.val : s → Fin n) Subtype.val) + B = _
    exact congrArg (· + B) (submatrix_diagonal (fun _ ↦ t) _ Subtype.val_injective)
  unfold minor; rw [hs]; refine shift_pos B ?_ ht
  intro u; exact cycle_minor (fun j : u ↦ (j.val.val : Fin n))
    (Subtype.val_injective.comp Subtype.val_injective)

private lemma cycle_spec {n : ℕ} (hn : 2 ≤ n) [NeZero n] (t : ℝ) {z : ℂ}
    (root : z ^ n = (-1) ^ (n - 1)) :
    (t : ℂ) + z ∈ spectrum ℂ ((scalar (Fin n) t + cycle n).map (algebraMap ℝ ℂ)) := by
  have : Fact (1 < n) := ⟨by omega⟩
  let v (i : Fin n) := z ^ i.val
  have ev : ((cycle n).map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
    have cm : ((finRotate n).permMatrix ℝ).map (algebraMap ℝ ℂ) = (finRotate n).permMatrix ℂ := by
      ext i j; change (((finRotate n).toPEquiv.toMatrix i j : ℝ) : ℂ) = _
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
      split_ifs <;> norm_num
    rw [cycle, Matrix.map_mul (f := algebraMap ℝ ℂ), cm, ← mulVec_mulVec]
    ext i; rw [permMatrix_mulVec, diagonal_map (map_zero _), mulVec_diagonal]
    change ((edge n i : ℝ) : ℂ) * z ^ (finRotate n i).val = z * z ^ i.val
    by_cases last : i.val + 1 < n
    · have ne : i ≠ (finRotate n).symm 0 := by
        intro ei; have ret := (Equiv.eq_symm_apply _).mp ei
        have := congrArg Fin.val ret
        simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt last] at this
      rw [show edge n i = 1 by simp only [edge, ite_eq_right ne]]
      simp [finRotate_apply, Fin.val_add, Nat.mod_eq_of_lt last, pow_succ']
    · have e : i.val + 1 = n := by omega
      have ret : finRotate n i = 0 := by apply Fin.ext; simp [finRotate_apply, Fin.val_add, e]
      have special : i = (finRotate n).symm 0 := (Equiv.eq_symm_apply _).mpr ret
      rw [show edge n i = (-1) ^ (n - 1) by simp only [edge, ite_eq_left special],
        ret, ← pow_succ', e, root]
      simp
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine ⟨v, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h (0 : Fin n)), ?_⟩
  rw [sub_mulVec, sub_eq_zero, Matrix.map_add _ (map_add _), add_mulVec, ev]
  ext i; simp [scalar_apply, diagonal_map, mulVec_diagonal, add_mul]

private lemma phase {n : ℕ} (hn : 2 ≤ n) :
    let b := Real.pi - Real.pi / n
    let z := exp ((b : ℂ) * I)
    0 < b ∧ z.arg = b ∧ z ∈ slitPlane ∧ z ^ n = (-1) ^ (n - 1) := by
  intro b z
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lt : Real.pi / (n : ℝ) < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast hn)
  have bp : 0 < b := sub_pos.mpr lt
  have bt : b < Real.pi := sub_lt_self _ (div_pos Real.pi_pos np)
  refine ⟨bp, ?_, ?_, ?_⟩
  · rw [show z = exp ((b : ℂ) * I) from rfl, arg_exp_mul_I, toIocMod_eq_self]; constructor <;>
      linarith [Real.pi_pos]
  · exact Or.inr (show z.im ≠ 0 by rw [show z.im = Real.sin b from exp_ofReal_mul_I_im b];
                                     exact (Real.sin_pos_of_pos_of_lt_pi bp bt).ne')
  · change exp _ ^ n = _; rw [← exp_pi_mul_I, ← exp_nat_mul, ← exp_nat_mul]
    congr 1; dsimp [b]; push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    have nc : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp

end KelloggSector

open KelloggSector in
/-- **Kellogg's strict eigenvalue sector for real P-matrices.** If every principal minor of a
real $n\times n$ matrix is positive and $n\ge2$, then each complex eigenvalue $z$ is nonzero
and its principal argument satisfies $|\arg z|<\pi-\pi/n$.

Source: D. N. Munger and P. Paparella, *The converse of the Cowling–Obrechkoff–Thron theorem*,
Involve 18 (2025), 473–478, [DOI](https://doi.org/10.2140/involve.2025.18.473), read in
[arXiv:2303.12852v3](https://arxiv.org/pdf/2303.12852v3), §1, Theorem 1.1, (1), p. 1,
attributed there to Kellogg [4, Corollary 1] (not read). This is the necessary direction for
real matrices, expressed using the principal argument. -/
theorem abs_arg_lt_pi_sub_pi_div_of_pos_principalMinors {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ s : Finset (Fin n), 0 < (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det)
    {z : ℂ} (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    z ≠ 0 ∧ |z.arg| < Real.pi - Real.pi / n := necessity hn A hA hz

open KelloggSector Complex in
/-- **Sharp eigenvalue angle for real P-matrices of fixed order.** For $n\ge2$, the least upper
bound of $|\arg z|$ over eigenvalues of real $n\times n$ matrices with every principal minor
positive is $\pi-\pi/n$.

Source: D. N. Munger and P. Paparella, *The converse of the Cowling–Obrechkoff–Thron theorem*,
Involve 18 (2025), 473–478, [DOI](https://doi.org/10.2140/involve.2025.18.473), read in
[arXiv:2303.12852v3](https://arxiv.org/pdf/2303.12852v3), §1, Theorem 1.1, (1), p. 1,
for the open sector in the complex P-matrix characterization attributed to Kellogg [4,
Corollary 1] (not read). The supremum for real matrices is proved here. -/
theorem isLUB_abs_arg_eigenvalues_pos_principalMinors {n : ℕ} (hn : 2 ≤ n) :
    IsLUB {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ s : Finset (Fin n), 0 < (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det) ∧
      ∃ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), |z.arg| = r} (Real.pi - Real.pi / n) := by
  let : NeZero n := ⟨by omega⟩
  constructor
  · rintro r ⟨A, hA, z, hz, rfl⟩; exact (necessity hn A hA hz).2.le
  intro c upper
  let b := Real.pi - Real.pi / n
  let z := exp ((b : ℂ) * I)
  obtain ⟨bp, arg, hs, root⟩ := phase hn
  change z.arg = b at arg
  change z ∈ slitPlane at hs
  change 0 < b at bp
  have limit : ContinuousAt (fun t : ℝ ↦ |((t : ℂ) + z).arg|) 0 := by
    apply ContinuousAt.abs; apply ContinuousAt.comp (g := Complex.arg)
      (continuousAt_arg (by simpa using hs)); fun_prop
  have endpoint := limit.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hc : |((0 : ℂ) + z).arg| ≤ c := by
    apply le_of_tendsto endpoint
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact upper ⟨scalar (Fin n) t + cycle n, principal_shift ht,
      (t : ℂ) + z, cycle_spec hn t root, rfl⟩
  rw [zero_add, arg, abs_of_pos bp] at hc; exact hc

end Matrix
