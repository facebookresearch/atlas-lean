/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complex symmetry of finite nilpotent weighted shifts

The kernels of successive powers of a shift with no zero weights form a full flag.
An intertwining unitary must respect this flag; reversing the flag reverses the weights.
-/

open Finset
open scoped ComplexConjugate

namespace Matrix.PalindromicShift

variable {n : ℕ}

/-- **Finite nilpotent weighted shift.** For complex numbers $w_0,\ldots,w_{n-1}$, the shift
with weights $w$ is the $(n+1)\times(n+1)$ complex matrix, with rows and columns indexed by
$0,\ldots,n$, whose $(i,i+1)$ entry is $w_i$ for $i<n$ and whose other entries are $0$. In
particular its last row is zero.

Source: S. R. Garcia and W. R. Wogen, *Some new classes of complex symmetric operators*,
Transactions of the American Mathematical Society 362 (2010), no. 11, 6065–6077,
[DOI](https://doi.org/10.1090/S0002-9947-2010-05068-8), read in
[arXiv:0907.3761v1](https://arxiv.org/pdf/0907.3761v1#page=4), Example 1, (8), p. 4, which
uses this convention for two weights. The shift of arbitrary length is defined here. -/
@[expose] public def shift (w : Fin n → ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  of (Fin.lastCases 0 (fun i j ↦ if j = i.succ then w i else 0))

private abbrev M (k : ℕ) := Matrix (Fin k) (Fin k) ℂ

private lemma row (w : Fin n → ℂ) (i : Fin n) (j) :
    shift w i.castSucc j = if j = i.succ then w i else 0 := by simp [shift]

private lemma lastrow (w : Fin n → ℂ) (j) : shift w (Fin.last n) j = 0 := by simp [shift]

private lemma col_zero (w : Fin n → ℂ) (i) : shift w i 0 = 0 := by
  induction i using Fin.lastCases <;> simp [shift, Fin.succ_ne_zero, ne_comm]

private lemma col (w : Fin n → ℂ) (i) (j : Fin n) :
    shift w i j.succ = if i = j.castSucc then w j else 0 := by
  induction i using Fin.lastCases with
  | last => simp [lastrow, Fin.ne_of_gt (Fin.castSucc_lt_last j)]
  | cast i =>
    by_cases e : i = j
    · subst j; simp [row]
    · simp [row, e, Ne.symm e]

private lemma shift_mul (w : Fin n → ℂ) (X : M (n + 1)) (i : Fin n) (j) :
    (shift w * X) i.castSucc j = w i * X i.succ j := by simp [Matrix.mul_apply, row, ite_mul]

private lemma mul_shift (w : Fin n → ℂ) (X : M (n + 1)) (i) (j : Fin n) :
    (X * shift w) i j.succ = X i j.castSucc * w j := by simp [Matrix.mul_apply, col, mul_ite]

-- The entry recurrence is preservation of the kernel flag in the standard basis.
private lemma upper {v w : Fin n → ℂ} (hv : ∀ i, v i ≠ 0) (X : M (n + 1))
    (e : shift v * X = X * shift w) : ∀ j i : Fin (n + 1), j < i → X i j = 0 := by
  intro j; induction j using Fin.induction with
  | zero =>
    intro i; induction i using Fin.cases with
    | zero => simp
    | succ i =>
      intro _; have eq := congrArg (fun T : M (n + 1) ↦ T i.castSucc 0) e
      rw [shift_mul] at eq; simpa [Matrix.mul_apply, col_zero, hv] using eq
  | succ j ih =>
    intro i; induction i using Fin.cases with
    | zero => simp
    | succ i =>
      intro lt; have eq := congrArg (fun T : M (n + 1) ↦ T i.castSucc j.succ) e
      rw [shift_mul, mul_shift, ih i.castSucc (by exact_mod_cast Fin.succ_lt_succ_iff.mp lt),
        zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_left (hv i)

private abbrev sim (A B : M n) := ∃ U : unitaryGroup (Fin n) ℂ, A * U.val = U.val * B

private lemma sim_trans {A B C : M n} (ab : sim A B) (bc : sim B C) : sim A C := by
  obtain ⟨U, u⟩ := ab; obtain ⟨V, v⟩ := bc; refine ⟨U * V, ?_⟩
  change A * (U.val * V.val) = (U.val * V.val) * C
  rw [← Matrix.mul_assoc, u, Matrix.mul_assoc, v, Matrix.mul_assoc]

private lemma flip {A B : M n} (U : unitaryGroup (Fin n) ℂ) (e : A * U.val = U.val * B) :
    B * U.valᴴ = U.valᴴ * A := by
  calc _ = U.valᴴ * (U.val * B) * U.valᴴ := by
             rw [← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1, Matrix.one_mul]
       _ = _ := by
         rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2,
           Matrix.mul_one]

private lemma same_mod {v w : Fin n → ℂ} (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (h : sim (shift v) (shift w)) : ∀ i, ‖v i‖ = ‖w i‖ := by
  obtain ⟨U, e⟩ := h
  have up := upper hv U.val e; have low := upper hw U.valᴴ (flip U e)
  have off (i j) (ne : i ≠ j) : U.val i j = 0 := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have z := low i j lt; simpa only [conjTranspose_apply, star_eq_zero] using z
    · exact up j i gt
  have one (i) : ‖U.val i i‖ = 1 := by
    have eq := congrArg (fun T : M (n + 1) ↦ T i i) U.property.1
    change (U.valᴴ * U.val) i i = (1 : M (n + 1)) i i at eq
    rw [Matrix.mul_apply, sum_eq_single i] at eq
    · have z := congrArg norm eq
      simp only [norm_mul, conjTranspose_apply, norm_star, one_apply_eq, norm_one] at z
      nlinarith [norm_nonneg (U.val i i)]
    · intro j _ ne; simp [off j i ne]
    · simp
  intro i; have z := congrArg (fun T : M (n + 1) ↦ T i.castSucc i.succ) e
  rw [shift_mul, mul_shift] at z; simpa only [norm_mul, one, mul_one, one_mul] using congrArg norm z

private abbrev good (A : M n) := ∃ T : M n, T.IsSymm ∧ sim A T

private lemma good_iff (A : M n) :
    good A ↔ ∃ U : unitaryGroup (Fin n) ℂ, (U.valᴴ * A * U.val).IsSymm := by
  constructor
  · rintro ⟨T, ht, U, eq⟩; refine ⟨U, ?_⟩
    rwa [Matrix.mul_assoc, eq, ← Matrix.mul_assoc, show U.valᴴ * U.val = 1 from U.property.1,
      Matrix.one_mul]
  · rintro ⟨U, ht⟩; refine ⟨_, ht, U, ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2,
      Matrix.one_mul]

private lemma transposed {A : M n} (h : good A) : sim A Aᵀ := by
  obtain ⟨T, st, U, e⟩ := h; apply sim_trans ⟨U, e⟩; refine ⟨UnitaryGroup.transpose U, ?_⟩
  have g := congrArg Matrix.transpose e; rw [transpose_mul, transpose_mul, st.eq] at g; exact g.symm

private abbrev J (k : ℕ) := (@Fin.revPerm k).permMatrix ℂ

private lemma perm_props (σ : Equiv.Perm (Fin n)) (s : σ.symm = σ) :
    (σ.permMatrix ℂ)ᵀ = σ.permMatrix ℂ ∧ (σ.permMatrix ℂ)ᴴ = σ.permMatrix ℂ ∧
      σ.permMatrix ℂ * σ.permMatrix ℂ = 1 := by
  have e : σ⁻¹ = σ := s
  have sq : σ * σ = 1 := calc σ * σ = σ * σ⁻¹ := congrArg (σ * ·) e.symm
                              _ = 1 := mul_inv_cancel _
  exact ⟨by rw [transpose_permMatrix, e], by rw [conjTranspose_permMatrix, e],
    by rw [← permMatrix_mul, sq, permMatrix_one]⟩

private lemma conjugate_perm (σ : Equiv.Perm (Fin n)) (s : σ.symm = σ) (A : M n) :
    σ.permMatrix ℂ * A * σ.permMatrix ℂ = A.submatrix σ σ := by
  change σ.toPEquiv.toMatrix * A * σ.toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, s]; rfl

private lemma rev_shift (w : Fin n → ℂ) :
    (shift w)ᵀ.submatrix Fin.rev Fin.rev = shift (w ∘ Fin.rev) := by
  ext i j; change shift w j.rev i.rev = shift (w ∘ Fin.rev) i j
  induction i using Fin.lastCases with
  | last => simp [lastrow, col_zero]
  | cast i =>
    rw [Fin.rev_castSucc, col, row]; simp only [Function.comp_apply]; by_cases e : j = i.succ
    · subst j; simp [Fin.rev_succ]
    · have ne : j.rev ≠ i.rev.castSucc := fun v ↦ e (by
        simpa only [Fin.rev_rev, Fin.rev_castSucc] using congrArg Fin.rev v)
      simp [ne, e]

private lemma necessity (w : Fin n → ℂ) (nz : ∀ i, w i ≠ 0) (g : good (shift w)) :
    ∀ i, ‖w i‖ = ‖w i.rev‖ := by
  have h := perm_props (@Fin.revPerm (n + 1)) Fin.revPerm_symm
  let R : unitaryGroup (Fin (n + 1)) ℂ := ⟨J _, mem_unitaryGroup_iff'.mpr (by
    change (J _)ᴴ * J _ = 1; rw [h.2.1, h.2.2])⟩
  have v : J _ * (shift w)ᵀ * J _ = shift (w ∘ Fin.rev) :=
    (conjugate_perm _ Fin.revPerm_symm _).trans (rev_shift w)
  have b : sim (shift w)ᵀ (shift (w ∘ Fin.rev)) := by
    refine ⟨R, ?_⟩; change (shift w)ᵀ * J _ = J _ * shift _
    rw [← v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2.2, Matrix.one_mul]
  exact same_mod nz (fun i ↦ nz i.rev) (sim_trans (transposed g) b)

private lemma gauge (w : Fin n → ℂ) (nz : ∀ i, w i ≠ 0) :
    sim (shift w) (shift (fun i ↦ (‖w i‖ : ℂ))) := by
  let f : Fin (n + 1) → ℂ := Fin.induction 1 (fun i x ↦ x * ((‖w i‖ : ℂ) / w i))
  have z : f 0 = 1 := rfl
  have step (i : Fin n) : f i.succ = f i.castSucc * ((‖w i‖ : ℂ) / w i) := by simp [f]
  have normf (i) : ‖f i‖ = 1 := by
    induction i using Fin.induction with
    | zero => rw [z, norm_one]
    | succ i ih =>
      rw [step, norm_mul, norm_div, ih, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr (nz i))]
  have unit : diagonal f ∈ unitaryGroup (Fin (n + 1)) ℂ := by
    apply mem_unitaryGroup_iff'.mpr; change (diagonal f)ᴴ * diagonal f = 1
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one]; funext i
    change conj (f i) * f i = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, normf]; norm_num
  refine ⟨⟨diagonal f, unit⟩, ?_⟩; ext i j
  change (shift w * diagonal f) i j = (diagonal f * shift (fun k ↦ (‖w k‖ : ℂ))) i j
  rw [mul_diagonal, diagonal_mul]; induction i using Fin.lastCases with
  | last => simp [lastrow]
  | cast i =>
    rw [row, row]; split_ifs with eq
    · subst j; rw [step]; field_simp [nz i]
    · simp

-- For a reversal R, the explicit symmetric unitary K below has K² = R.
private lemma sym_basis (A R : M n) (rt : Rᵀ = R) (rh : Rᴴ = R) (rr : R * R = 1)
    (e : R * Aᵀ * R = A) : good A := by
  let a : ℂ := ⟨1 / 2, 1 / 2⟩; let b : ℂ := ⟨1 / 2, -1 / 2⟩
  let lin (x y : ℂ) := x • (1 : M n) + y • R
  have prod (x y z t : ℂ) : lin x y * lin z t = lin (x * z + y * t) (x * t + y * z) := by
    simp only [lin, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, rr, add_smul, mul_comm]; abel
  have kh : (lin a b)ᴴ = lin b a := by
    simp only [lin, conjTranspose_add, conjTranspose_smul, rh, conjTranspose_one]
    rw [show star a = b by apply Complex.ext <;> norm_num [a, b],
      show star b = a by apply Complex.ext <;> norm_num [a, b]]
  have kt (x y) : (lin x y)ᵀ = lin x y := by simp only [lin, transpose_add, transpose_smul,
    transpose_one, rt]
  have swapR (x y) : lin x y * R = lin y x := by simp [lin, Matrix.add_mul, rr, add_comm]
  have Rswap (x y) : R * lin x y = lin y x := by simp [lin, Matrix.mul_add, rr, add_comm]
  have h : (lin a b)ᴴ * lin a b = 1 := by
    rw [kh, prod, show b * a + a * b = 1 by apply Complex.ext <;>
      norm_num [a, b, Complex.mul_re, Complex.mul_im], show b * b + a * a = 0 by
        apply Complex.ext <;> norm_num [a, b, Complex.mul_re, Complex.mul_im]]; simp [lin]
  let U : unitaryGroup (Fin n) ℂ := ⟨lin a b, mem_unitaryGroup_iff'.mpr h⟩
  let T := lin b a * A * lin a b
  have aeq : Aᵀ = R * A * R := by
    conv_rhs => rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rr, Matrix.one_mul,
      Matrix.mul_assoc, rr, Matrix.mul_one]
  refine ⟨T, ?_, U, ?_⟩
  · change (lin b a * A * lin a b)ᵀ = _; rw [transpose_mul, transpose_mul, kt, kt, aeq]
    change lin a b * ((R * A * R) * lin b a) = lin b a * A * lin a b
    calc _ = (lin a b * R) * A * (R * lin b a) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [swapR, Rswap]
  · change A * U.val = U.val * (lin b a * A * U.val); rw [← kh]
    change A * U.val = U.val * (U.valᴴ * A * U.val)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show U.val * U.valᴴ = 1 from U.property.2,
      Matrix.one_mul]

private lemma perm_good (A : M n) (σ : Equiv.Perm (Fin n)) (s : σ.symm = σ)
    (e : Aᵀ.submatrix σ σ = A) : good A := by
  obtain ⟨t, h, sq⟩ := perm_props σ s
  exact sym_basis A _ t h sq ((conjugate_perm σ s Aᵀ).trans e)

private lemma suffices_palindrome (w : Fin n → ℂ) (nz : ∀ i, w i ≠ 0)
    (pal : ∀ i, ‖w i‖ = ‖w i.rev‖) : good (shift w) := by
  let v := fun i ↦ (‖w i‖ : ℂ)
  have h : good (shift v) := perm_good (shift v) Fin.revPerm Fin.revPerm_symm
    ((rev_shift v).trans (congrArg shift (funext fun i ↦ congrArg Complex.ofReal (pal i).symm)))
  obtain ⟨T, st, e⟩ := h; exact ⟨T, st, sim_trans (gauge w nz) e⟩

/-- **A shift with nonzero weights has a complex symmetric basis iff its moduli form a palindrome.**

Let $S$ be the finite nilpotent shift with nonzero complex weights $w_0,\ldots,w_{n-1}$, the
$(n+1)\times(n+1)$ matrix whose $(i,i+1)$ entry is $w_i$ and whose other entries are $0$.
There is an orthonormal basis in which the matrix of $S$ equals its ordinary transpose if
and only if $|w_i|=|w_{n-1-i}|$ for every $i$. The phases of the weights need not match.

Source: S. R. Garcia and W. R. Wogen, *Some new classes of complex symmetric operators*,
Transactions of the American Mathematical Society 362 (2010), no. 11, 6065–6077,
[DOI](https://doi.org/10.1090/S0002-9947-2010-05068-8), read in
[arXiv:0907.3761v1](https://arxiv.org/pdf/0907.3761v1#page=4), Example 1, (8), pp. 4–5.
The example treats two weights. The arbitrary-length criterion is derived here. -/
public theorem exists_symmetric_basis_iff (w : Fin n → ℂ) (nz : ∀ i, w i ≠ 0) :
    (∃ U : unitaryGroup (Fin (n + 1)) ℂ, (U.valᴴ * shift w * U.val).IsSymm) ↔
      ∀ i, ‖w i‖ = ‖w i.rev‖ :=
  (good_iff _).symm.trans ⟨necessity w nz, suffices_palindrome w nz⟩

/-- **A three-dimensional shift has a symmetric basis iff a weight vanishes or their moduli agree.**

The weights $a,b$ may be any complex numbers. The shift with weights $a,b$, the matrix
$\begin{pmatrix}0&a&0\\0&0&b\\0&0&0\end{pmatrix}$, has an orthonormal basis in which it is
symmetric exactly when $ab=0$ or $|a|=|b|$.

Source: S. R. Garcia and W. R. Wogen, *Some new classes of complex symmetric operators*,
Transactions of the American Mathematical Society 362 (2010), no. 11, 6065–6077,
[DOI](https://doi.org/10.1090/S0002-9947-2010-05068-8), read in
[arXiv:0907.3761v1](https://arxiv.org/pdf/0907.3761v1#page=4), Example 1, (8), pp. 4–5.
They use Corollary 1 for a vanishing weight and cite Garcia–Putinar [7, Example 4]
(not read; unverified) or Garcia [9, §2.2] (not read; unverified) for the Jordan block in the
equal nonzero modulus case. -/
public theorem two_weights_iff (a b : ℂ) :
    (∃ U : unitaryGroup (Fin 3) ℂ, (U.valᴴ * shift ![a, b] * U.val).IsSymm) ↔
      a * b = 0 ∨ ‖a‖ = ‖b‖ := by
  rw [← good_iff]; by_cases ha : a = 0
  · subst a; simp only [zero_mul, true_or, iff_true]
    apply perm_good _ (Equiv.swap 1 2) (Equiv.symm_swap ..)
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  by_cases hb : b = 0
  · subst b; simp only [mul_zero, true_or, iff_true]
    apply perm_good _ (Equiv.swap 0 1) (Equiv.symm_swap ..)
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have nz (i : Fin 2) : (![a, b] : Fin 2 → ℂ) i ≠ 0 := by fin_cases i <;> assumption
  constructor
  · intro h; exact Or.inr (necessity _ nz h 0)
  · rintro (ab | eq)
    · exact False.elim (mul_ne_zero ha hb ab)
    · apply suffices_palindrome _ nz; intro i; fin_cases i
      · exact eq
      · exact eq.symm

end Matrix.PalindromicShift
