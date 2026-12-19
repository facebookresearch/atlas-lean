/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.States.Mixed.TraceDistance
import Mathlib.Data.Fin.Tuple.Sort
import MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-!
# Closest incoherent state to a pure state

## i. Threshold on the amplitudes

Sort the amplitude magnitudes in decreasing order. A quadratic equation for each prefix
selects the last coordinate strictly above its own threshold. Coordinates tied at the
chosen threshold get zero probability in the optimal diagonal state.

## ii. Optimality and uniqueness

A pure projector minus a diagonal density matrix is nonpositive on the orthogonal
complement of the ket. Its trace norm is twice its top eigenvalue. For a non-basis ket, clipping
the magnitudes at the positive threshold gives a common Rayleigh witness and determines
the unique optimum. For a basis ket, use the zero trace-norm error directly.
-/

noncomputable section
open Matrix Finset HermitianMat
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder
namespace PhyslibExt.QuantumInfo.ClosestIncoherentState

variable {n : ℕ}
/-- A nonempty coordinate register; prefix indices denote the last included coordinate. -/
private abbrev I (n : ℕ) := Fin (n + 1)
/-- Sum of amplitudes in a prefix. -/
private abbrev s (x : I n → ℝ) (i : I n) := ∑ j ∈ Finset.Iic i, x j
/-- Squared mass beyond the prefix. -/
private abbrev m (x : I n → ℝ) (i : I n) := ∑ j ∈ (Finset.Iic i)ᶜ, x j ^ 2
/-- Number of included entries, as a real scalar. -/
private abbrev len (i : I n) : ℝ := (i.val : ℝ) + 1
/-- Coefficient of the linear term (with negative sign) in the prefix quadratic. -/
private abbrev p (x : I n → ℝ) (i : I n) := s x i ^ 2 - 1 - len i * m x i
-- For $s>0$ the value is the larger root of $\ell s z^2-pz-sm$ (quadratic (4) of the source).
/-- **Prefix threshold.** For a real vector $x$ and the prefix ending at index $i$ (starting
at zero), let $\ell=i+1$, $s=\sum_{j\le i}x_j$ and $m=\sum_{j>i}x_j^2$. With
$p=s^2-1-\ell m$, this is $(p+\sqrt{p^2+4\ell m s^2})/(2\ell s)$, and $0$ when $s=0$
(Lean's convention $a/0=0$).

Source: J. Chen, S. Grogan, N. Johnston, C.-K. Li and S. Plosker, *Quantifying the coherence
of pure quantum states*, Phys. Rev. A 94 (2016), 042313,
[DOI](https://doi.org/10.1103/PhysRevA.94.042313), read in
[arXiv:1601.06269v2, Theorem 1, (1), p. 3](https://arxiv.org/pdf/1601.06269v2#page=3). -/
@[expose] public def threshold (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  let s := ∑ j ∈ Finset.Iic i, x j
  let m := ∑ j ∈ (Finset.Iic i)ᶜ, x j ^ 2
  let l : ℝ := i.val + 1
  let p := s ^ 2 - 1 - l * m
  (p + Real.sqrt (p ^ 2 + 4 * l * m * s ^ 2)) / (2 * l * s)
/-- Quadratic (4); for $s>0$ the prefix threshold is its larger root. -/
private abbrev poly (x : I n → ℝ) (i : I n) (z : ℝ)
    := len i * s x i * z ^ 2 - p x i * z - s x i * m x i
private lemma sum_sq (x : I n → ℝ) (norm : ∑ j, x j ^ 2 = 1) (i : I n) :
    (∑ j ∈ Finset.Iic i, x j ^ 2) + m x i = 1 := (Finset.sum_add_sum_compl ..).trans norm
private lemma first_pos (x : I n → ℝ) (non : ∀ j, 0 ≤ x j) (ord : Antitone x) (norm
    : ∑ j, x j ^ 2 = 1) : 0 < x 0 := by
  by_contra! h; have z j : x j = 0 := le_antisymm ((ord (Fin.zero_le j)).trans h) (non j)
  simp [z] at norm
private lemma prefix_pos (x : I n → ℝ) (non : ∀ j, 0 ≤ x j) (h : 0 < x 0) (i : I n) : 0 < s x i :=
  h.trans_le (Finset.single_le_sum (fun j _ ↦ non j) (Finset.mem_Iic.mpr (Fin.zero_le i)))
private lemma roots (x : I n → ℝ) (i : I n) (sp : 0 < s x i) :
    0 ≤ threshold x i ∧ poly x i (threshold x i) = 0 ∧
    ∀ z : ℝ, 0 < z → (0 < poly x i z ↔ threshold x i < z) := by
  let a := len i * s x i; let b := p x i; let c := s x i * m x i
  have ap : 0 < a := mul_pos (by dsimp [len]; positivity) sp
  have cn : 0 ≤ c := mul_nonneg sp.le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  let D := Real.sqrt (b ^ 2 + 4 * a * c); have dn : 0 ≤ D := Real.sqrt_nonneg _
  have sq : D ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt (by positivity)
  have pos : -D ≤ b ∧ b ≤ D := by constructor <;> nlinarith [mul_nonneg ap.le cn]
  let q := (b + D) / (2 * a)
  have disc : b ^ 2 + 4 * len i * m x i * (s x i) ^ 2 = b ^ 2 + 4 * a * c := by dsimp [a, c]; ring
  have qid : threshold x i = q := by
    change (b + Real.sqrt (b ^ 2 + 4 * len i * m x i * (s x i) ^ 2)) / (2 * len i * s x i) = _
    rw [disc, mul_assoc 2 (len i)]
  rw [qid]; have qn : 0 ≤ q := div_nonneg (by linarith [pos.1]) (by positivity)
  have eq : 2 * a * q = b + D := by dsimp [q]; field_simp
  have eq2 : a * q ^ 2 - b * q - c = 0 := by
    have e : (2 * a * q - b) ^ 2 = D ^ 2 := by rw [show 2 * a * q - b = D by linarith]
    apply (mul_eq_zero.mp (show (4 * a) * (a * q ^ 2 - b * q - c) = 0 by nlinarith only [e,
      sq])).resolve_left (by positivity)
  refine ⟨qn, eq2, ?_⟩; intro z zp
  have plus : 0 < a * z + (a * q - b) := by nlinarith [mul_pos ap zp, pos.2]
  change 0 < a * z ^ 2 - b * z - c ↔ q < z
  rw [show a * z ^ 2 - b * z - c = (z - q) * (a * z + (a * q - b)) by nlinarith only [eq2],
    mul_pos_iff_of_pos_right plus, sub_pos]
private lemma first_good (x : I n → ℝ) (norm : ∑ j, x j ^ 2 = 1) (sp : 0 < x 0) :
    threshold x 0 < x 0 := by
  have s0 : s x 0 = x 0 := by simp [s]
  have mm : m x 0 = 1 - x 0 ^ 2 := by
    have e : (∑ j ∈ Finset.Iic (0 : I n), x j ^ 2) = x 0 ^ 2 := by simp
    linarith [sum_sq x norm 0]
  apply ((roots x 0 (s0 ▸ sp)).2.2 _ sp).1
  change 0 < len (0 : I n) * s x 0 * (x 0) ^ 2 - (s x 0 ^ 2 - 1 - len (0 : I n) * m x 0)
    * x 0 - s x 0 * m x 0
  rw [s0, mm]; simp [len]; nlinarith
private lemma step (x : I n → ℝ) (i j : I n) (h : j.val = i.val + 1)
    : poly x j (x j) = poly x i (x j) := by
  have ss : Finset.Iic j = insert j (Finset.Iic i) := by
    ext a
    simp only [Finset.mem_Iic, Finset.mem_insert]
    change a.val ≤ j.val ↔ a = j ∨ a.val ≤ i.val
    rw [Fin.ext_iff]
    omega
  have cc : (Finset.Iic i)ᶜ = insert j (Finset.Iic j)ᶜ := by
    ext a
    simp only [Finset.mem_compl, Finset.mem_Iic, Finset.mem_insert]
    rw [Fin.ext_iff]
    change ¬ a.val ≤ i.val ↔ a.val = j.val ∨ ¬ a.val ≤ j.val
    omega
  have ne : j ∉ Finset.Iic i := by rw [Finset.mem_Iic]; change ¬ j.val ≤ i.val; omega
  have ls : len j = len i + 1 := by simp [len, h]
  have s1 : s x j = x j + s x i := by simp only [s, ss, Finset.sum_insert ne]
  have m1 : m x i = x j ^ 2 + m x j := by
    simp only [m, cc, Finset.sum_insert (show j ∉ (Finset.Iic j)ᶜ by simp)]
  dsimp only [poly, p]; rw [ls, s1, m1]; ring
/-- Last index strictly above its own threshold; the set is nonempty for a sorted unit ket. -/
private def active (x : I n → ℝ) : I n :=
  let A := Finset.univ.filter (fun i ↦ threshold x i < x i)
  if h : A.Nonempty then A.max' h else 0
private lemma select (x : I n → ℝ) (non : ∀ j, 0 ≤ x j) (ord : Antitone x) (norm
    : ∑ j, x j ^ 2 = 1) :
    let i := active x; let q := threshold x i
    q < x i ∧ (∀ j, i < j → x j ≤ q) ∧ poly x i q = 0 ∧ 0 ≤ q := by
  let A := Finset.univ.filter (fun i ↦ threshold x i < x i)
  have sp := prefix_pos x non (first_pos x non ord norm)
  have mem0 : 0 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    first_good x norm (first_pos x non ord norm)⟩
  let i := A.max' ⟨0, mem0⟩; have hi := A.max'_mem ⟨0, mem0⟩
  have defI : active x = i := by
    change (if h : A.Nonempty then A.max' h else 0) = _
    rw [dite_eq_left ⟨0, mem0⟩]
  dsimp only; rw [defI]; have rt := roots x i (sp i)
  refine ⟨(Finset.mem_filter.mp hi).2, ?_, rt.2.1, rt.1⟩; intro j ij
  let l : I n := ⟨i.val + 1, by have a := j.isLt; change i.val < j.val at ij; omega⟩
  have il : i < l := by change i.val < i.val + 1; omega
  have lj : l ≤ j := by change i.val + 1 ≤ j.val; exact ij
  apply (ord lj).trans; by_contra! fail
  have zp : 0 < x l := rt.1.trans_lt fail
  -- At the next amplitude the two successive quadratic polynomials agree.
  have jump := step x i l rfl
  have good := ((roots x l (sp l)).2.2 _ zp).1 (jump ▸ (rt.2.2 _ zp).2 fail)
  exact (not_lt_of_ge (A.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, good⟩))) il

/-- Diagonal density state of an ordinary probability distribution. -/
private abbrev diag (d : ProbDistribution (I n)) := MState.ofClassical d
/-- Difference from a diagonal competitor. -/
private abbrev T (ψ : Ket (I n)) (d : ProbDistribution (I n)) := (MState.pure ψ).M - (diag d).M
/-- Largest ordered eigenvalue of the difference. -/
private abbrev top (ψ : Ket (I n)) (d : ProbDistribution (I n)) := (T ψ d).H.eigenvalues₀ 0
private lemma unitnorm (ψ : Ket (I n)) : star ψ.vec ⬝ᵥ ψ.vec = 1 := by
  have h := (MState.pure ψ).tr'
  change (vecMulVec ψ.vec (star ψ.vec)).trace = 1 at h
  rwa [trace_vecMulVec, dotProduct_comm] at h
open MathlibExt.Analysis.InnerProductSpace.CourantFischer in
/-- The ket complement has codimension one and all Rayleigh quotients there are nonpositive. -/
private lemma tail_nonpos (ψ : Ket (I n)) (d : ProbDistribution (I n)) (j
    : Fin (Fintype.card (I n))) (hj : j ≠ 0) :
    (T ψ d).H.eigenvalues₀ j ≤ 0 := by
  classical
  let A := T ψ d; let E := EuclideanSpace ℂ (I n); let V : E := WithLp.toLp 2 ψ.vec
  have hdim : Module.finrank ℂ E = Fintype.card (I n) := finrank_euclideanSpace
  have hk : 1 < Fintype.card (I n) := by have j0 : j.val ≠ 0 := fun e ↦ hj (Fin.ext e); omega
  let U := (Submodule.span ℂ {V})ᗮ
  have vn : V ≠ 0 := by
    intro z
    have h := congrArg WithLp.ofLp z
    change ψ.vec = 0 at h
    have p := unitnorm ψ
    rw [h] at p
    simp at p
  have uDim : Module.finrank ℂ U = Fintype.card (I n) - 1 := by
    have w := (Submodule.span ℂ {V}).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton vn, hdim] at w
    change _ + Module.finrank ℂ U = _ at w
    omega
  obtain ⟨x, hx, _, ub⟩ := exists_unit_ge_of_submodule
    (isSymmetric_toEuclideanLin_iff.mpr A.H) hdim hk U uDim
  have z : star ψ.vec ⬝ᵥ x.ofLp = 0 := by
    have e := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at e
    exact e
  have zero : (MState.pure ψ).m *ᵥ x.ofLp = 0 := by
    change vecMulVec ψ.vec (star ψ.vec) *ᵥ x.ofLp = 0
    rw [vecMulVec_mulVec, z]
    simp
  have le : rayleighForm A.mat.toEuclideanLin x ≤ 0 := by
    change (inner ℂ (A.mat.toEuclideanLin x) x).re ≤ 0
    rw [← Complex.conj_re, inner_conj_symm, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    change (star x.ofLp ⬝ᵥ (((MState.pure ψ).m - (diag d).m) *ᵥ x.ofLp)).re ≤ 0
    rw [Matrix.sub_mulVec, zero, zero_sub, dotProduct_neg, Complex.neg_re]
    exact neg_nonpos.mpr ((Complex.nonneg_iff.mp ((diag d).psd.dotProduct_mulVec_nonneg _)).1)
  have idx : (⟨1, hk⟩ : Fin (Fintype.card (I n))) ≤ j := by
    change 1 ≤ j.val
    exact Nat.pos_of_ne_zero (fun e ↦ hj (Fin.ext e))
  exact (A.H.eigenvalues₀_antitone idx).trans (ub.trans le)
private lemma norm_top (ψ : Ket (I n)) (d : ProbDistribution (I n))
    : (T ψ d).mat.traceNorm = 2 * top ψ d := by
  classical
  let A := T ψ d
  let e : Fin (Fintype.card (I n)) ≃ I n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := e 0; let f := A.H.eigenvalues
  have at0 : f i = top ψ d := by dsimp [f, i, IsHermitian.eigenvalues, e]; simp
  have tail (j) (h : j ≠ i) : f j ≤ 0 := tail_nonpos ψ d _
    (by intro eq; apply h; exact e.apply_symm_apply j ▸ congrArg e eq)
  have tr : ∑ j, f j = 0 := by
    rw [show (∑ j, f j) = A.trace from A.sum_eigenvalues_eq_trace]
    change (_ - _ : HermitianMat (I n) ℂ).trace = 0
    rw [HermitianMat.trace_sub, (MState.pure ψ).tr, (diag d).tr, sub_self]
  have head := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i); rw [tr] at head
  have tn := Finset.sum_nonpos (s := Finset.univ.erase i) (fun j hj ↦ tail j
    (Finset.ne_of_mem_erase hj))
  have pos : 0 ≤ f i := by linarith
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]; change ∑ j, |f j|=_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), abs_of_nonneg pos]
  rw [Finset.sum_congr rfl (fun j hj ↦ abs_of_nonpos (tail j (Finset.ne_of_mem_erase hj))),
    Finset.sum_neg_distrib, ← at0]
  linarith
private lemma top_bounds (ψ : Ket (I n)) (d : ProbDistribution (I n)) : T ψ d ≤ top ψ d • 1 := by
  apply HermitianMat.eigenvalues_le_imp_le_smul_one; intro i
  exact (T ψ d).H.eigenvalues₀_antitone (Fin.zero_le _)
private lemma eigen_top (ψ : Ket (I n)) (d : ProbDistribution (I n)) (v : I n → ℂ)
    (vn : v ≠ 0) (μ : ℝ) (mp : 0 < μ) (eq : (T ψ d).mat *ᵥ v = (μ : ℂ) • v) : top ψ d = μ := by
  let A := T ψ d
  have mem : μ ∈ spectrum ℝ A.mat := by
    apply (spectrum.algebraMap_mem_iff ℂ).mp
    rw [← Matrix.spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (show Module.End.HasEigenvector A.mat.toLin' (μ : ℂ) v
      from ⟨Module.End.mem_eigenspace_iff.mpr eq, vn⟩)).mem_spectrum
  rw [A.H.spectrum_real_eq_range_eigenvalues] at mem; obtain ⟨j, hj⟩ := mem
  let e : Fin (Fintype.card (I n)) ≃ I n := Fintype.equivOfCardEq (Fintype.card_fin _)
  change A.H.eigenvalues₀ (e.symm j) = μ at hj
  have z : e.symm j = 0 := by by_contra h; exact (not_le_of_gt mp) (hj ▸ tail_nonpos ψ d _ h)
  rwa [z] at hj

/-- Computational-basis probabilities, before packaging them with their normalization proof. -/
private abbrev weight (x : I n → ℝ) (i : I n) (j : I n) :=
  max (x j - threshold x i) 0 / (s x i - len i * threshold x i)
private lemma clipping (x : I n → ℝ) (non : ∀ j, 0 ≤ x j) (ord : Antitone x) (norm
    : ∑ j, x j ^ 2 = 1) :
    let i := active x
    let q := threshold x i
    let L := s x i - len i * q
    let μ := q * s x i + m x i
    0 < L ∧ μ * L = q ∧ (∑ j, weight x i j) = 1 ∧ (∑ j, x j * min (x j) q) = μ ∧
    ∀ j, weight x i j * min (x j) q = μ * (x j - min (x j) q) := by
  let i := active x; let q := threshold x i; let L := s x i - len i * q; let μ := q * s x i + m x i
  obtain ⟨gt, tail, root, qn⟩ := select x non ord norm
  change q < x i at gt; change ∀ j, i < j → x j ≤ q at tail
  have pref j (h : j ≤ i) : q < x j := gt.trans_le (ord h)
  have card : ((Finset.Iic i).card : ℝ) = len i := by rw [Fin.card_Iic]; simp [len]
  have sums : ∑ j ∈ Finset.Iic i, (x j - q) = L := by
    dsimp [L]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card]
  have pos : 0 < L := sums ▸ Finset.sum_pos (fun j hj ↦ sub_pos.mpr (pref j
    (Finset.mem_Iic.mp hj))) ⟨i, Finset.mem_Iic.mpr le_rfl⟩
  change len i * s x i * q ^ 2 - (s x i ^ 2 - 1 - len i * m x i) * q - s x i * m x i = 0 at root
  have bal : μ * L = q := by dsimp [μ, L]; nlinarith only [root]
  have normw : ∑ j, weight x i j = 1 := by
    change (∑ j, max (x j - q) 0 / L) = 1
    rw [← Finset.sum_div, ← Finset.sum_add_sum_compl (Finset.Iic i)]
    have e1 : ∑ j ∈ Finset.Iic i, max (x j - q) 0 = L := by
      rw [← sums]
      apply Finset.sum_congr rfl
      intro j hj
      exact max_eq_left (sub_nonneg.mpr (pref j (Finset.mem_Iic.mp hj)).le)
    have e2 : ∑ j ∈ (Finset.Iic i)ᶜ, max (x j - q) 0 = 0 := Finset.sum_eq_zero
      fun j hj ↦ max_eq_right (sub_nonpos.mpr (tail j (by simpa using hj)))
    rw [e1, e2, add_zero, div_self pos.ne']
  have xy : ∑ j, x j * min (x j) q = μ := by
    rw [← Finset.sum_add_sum_compl (Finset.Iic i)]
    dsimp only [μ, m, s]
    rw [mul_comm q, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl; intro j hj; rw [min_eq_right (pref j (Finset.mem_Iic.mp hj)).le]
    · apply Finset.sum_congr rfl; intro j hj; rw [min_eq_left (tail j (by simpa using hj)), pow_two]
  refine ⟨pos, bal, normw, xy, ?_⟩
  intro j
  change max (x j - q) 0 / L * min (x j) q = μ * (x j - min (x j) q)
  by_cases h : j ≤ i
  · have e : q ≤ x j := (pref j h).le
    rw [min_eq_right e, max_eq_left (sub_nonneg.mpr e)]
    field_simp
    linear_combination (x j - q) * (-bal)
  · rw [min_eq_left (tail j (lt_of_not_ge h)),
      max_eq_right (sub_nonpos.mpr (tail j (lt_of_not_ge h)))]
    ring
private lemma cut_pos (x : I n → ℝ) (non : ∀ j, 0 ≤ x j) (ord : Antitone x) (norm
    : ∑ j, x j ^ 2 = 1)
    (h : x 0 < 1) : 0 < threshold x (active x) := by
  let i := active x; let q := threshold x i; obtain ⟨_, _, _, qn⟩ := select x non ord norm
  change 0 ≤ q at qn; apply lt_of_le_of_ne qn; intro e; have z : q = 0 := e.symm
  obtain ⟨lp, bal, _, _, _⟩ := clipping x non ord norm
  change (q * s x i + m x i) * (s x i - len i * q) = q at bal
  change 0 < s x i - len i * q at lp
  rw [z, zero_mul, zero_add, mul_zero, sub_zero] at bal
  have sp := prefix_pos x non (first_pos x non ord norm) i
  have mz : m x i = 0 := (mul_eq_zero.mp bal).resolve_right sp.ne'
  have le : ∑ j ∈ Finset.Iic i, x j ^ 2 ≤ x 0 * s x i := by
    rw [s, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (ord (Fin.zero_le j)) (non j)
  have mass := sum_sq x norm i; rw [mz, add_zero] at mass; rw [mass] at le
  have large : 1 < s x i := by nlinarith [mul_pos (sub_pos.mpr h) sp]
  have pp : 0 < p x i := by
    dsimp [p]
    rw [mz]
    nlinarith [mul_pos (sub_pos.mpr large) (show 0 < s x i + 1 by linarith)]
  change (p x i + Real.sqrt ((p x i) ^ 2 + 4 * len i * m x i * (s x i) ^ 2)) / (2 * len i
    * s x i) = 0 at z
  exact (ne_of_gt (div_pos (add_pos_of_pos_of_nonneg pp (Real.sqrt_nonneg _)) (mul_pos
    (mul_pos (by norm_num) (by dsimp [len]; positivity)) sp))) z

/-- A ket with the given normalized real coordinates. -/
private def realKet (x : I n → ℝ) (norm : ∑ j, x j ^ 2 = 1) : Ket (I n) :=
  ⟨fun j ↦ (x j : ℂ), by simpa [Complex.sq_norm, Complex.normSq_ofReal, pow_two] using norm⟩
private lemma action (x v : I n → ℝ) (norm : ∑ j, x j ^ 2 = 1) (d : ProbDistribution (I n)) :
    (T (realKet x norm) d).mat *ᵥ (fun i ↦ (v i : ℂ))=
      fun i ↦ ((x i * (∑ j, x j * v j) - (d i : ℝ) * v i : ℝ) : ℂ) := by
  change (vecMulVec (fun j ↦ (x j : ℂ)) (star (fun j ↦ (x j : ℂ))) - Matrix.diagonal
    (fun j ↦ ((d j : ℝ) : ℂ))) *ᵥ _ = _
  rw [Matrix.sub_mulVec, vecMulVec_mulVec]; funext i; rw [Pi.sub_apply, Matrix.mulVec_diagonal]
  simp [dotProduct, Complex.ofReal_sum, RCLike.star_def, mul_comm]
private lemma spectral_certificate (x w : I n → ℝ) (norm : ∑ j, x j ^ 2 = 1)
    (D : ProbDistribution (I n)) (μ : ℝ) (mp : 0 < μ) (dot : ∑ j, x j * w j = μ)
    (eig : ∀ j, (D j : ℝ) * w j = μ * (x j - w j))
    (mass : ∀ d : ProbDistribution (I n), ∑ j, (d j : ℝ) * w j ^ 2 ≤ ∑ j, (D j : ℝ) * w j ^ 2)
    (nz : ∀ j, 0 < (D j : ℝ) → w j ≠ 0) :
    (T (realKet x norm) D).mat.traceNorm = 2 * μ ∧ ∀ d : ProbDistribution (I n),
    2 * μ ≤ (T (realKet x norm) d).mat.traceNorm ∧ ((T (realKet x norm) d).mat.traceNorm = 2
      * μ → d = D) := by
  let ψ := realKet x norm; let v := fun i ↦ (w i : ℂ); let Z := ∑ j, w j ^ 2
  have somew : ∃ i, w i ≠ 0 := by by_contra! h; simp [h] at dot; linarith
  obtain ⟨i, wi⟩ := somew
  have zp : 0 < Z := Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero wi⟩
  have vn : v ≠ 0 := by
    intro e; apply wi
    have h := congrFun e i
    change (w i : ℂ) = 0 at h; exact_mod_cast h
  have act (d : ProbDistribution (I n)) : (T ψ d).mat *ᵥ v = fun j ↦ ((x j * μ - (d j : ℝ)
    * w j : ℝ) : ℂ) := by
    rw [← dot]
    exact action x w norm d
  have exactv : (T ψ D).mat *ᵥ v = (μ : ℂ) • v := by
    rw [act]
    funext j
    change _ = (μ : ℂ) * (w j : ℂ)
    rw [← Complex.ofReal_mul]
    congr 1
    linarith [eig j]
  refine ⟨(norm_top ψ D).trans (by rw [eigen_top ψ D v vn μ mp exactv]), ?_⟩
  intro d; let L := top ψ d; let G := L • (1 : HermitianMat (I n) ℂ) - T ψ d
  have gp : G.mat.PosSemidef := HermitianMat.zero_le_iff.mp (sub_nonneg.mpr (top_bounds ψ d))
  have gv : G.mat *ᵥ v = fun j ↦ (((L - μ) * w j + ((d j : ℝ) - (D j : ℝ)) * w j : ℝ) : ℂ) := by
    change (L • (1 : Matrix (I n) (I n) ℂ) - (T ψ d).mat) *ᵥ v = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, act]
    funext j
    change (L : ℂ) * (w j : ℂ) - _ = _; push_cast
    exact_mod_cast (show L * w j - (x j * μ - (d j : ℝ) * w j) = (L - μ) * w j + ((d j : ℝ) -
      (D j : ℝ)) * w j by linarith [eig j])
  -- The candidate puts all its probability on maximal entries of the squared witness.
  let diff := (∑ j, (d j : ℝ) * w j ^ 2) - (∑ j, (D j : ℝ) * w j ^ 2)
  have form : star v ⬝ᵥ (G.mat *ᵥ v) = (((L - μ) * Z + diff : ℝ) : ℂ) := by
    rw [gv]
    dsimp only [diff, Z]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    change star (w j : ℂ) * _ = _
    rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    ring
  have pos := gp.dotProduct_mulVec_nonneg v
  rw [form] at pos
  have ge : 0 ≤ (L - μ) * Z + diff := (Complex.nonneg_iff.mp pos).1
  have dn : diff ≤ 0 := sub_nonpos.mpr (mass d)
  have bound : μ ≤ L := by by_contra! h; nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) zp]
  rw [norm_top]
  refine ⟨by linarith, ?_⟩
  intro e
  change 2 * L = 2 * μ at e
  have lEq : L = μ := by
    linarith
  have fz : star v ⬝ᵥ (G.mat *ᵥ v) = 0 := by
    rw [form, lEq]
    simp only [sub_self, zero_mul, zero_add]
    have z : diff = 0 := by
      rw [lEq] at ge
      linarith
    rw [z, Complex.ofReal_zero]
  -- Equality puts the same witness in the kernel of the competitor’s spectral slack.
  have kill := gp.dotProduct_mulVec_zero_iff.mp fz; rw [gv, lEq] at kill
  have entries (j) : (d j : ℝ) * w j = (D j : ℝ) * w j := by
    have z := congrFun kill j
    change (((μ - μ) * w j + ((d j : ℝ) - (D j : ℝ)) * w j : ℝ) : ℂ) = 0 at z
    norm_cast at z
    linarith
  have le (j) : (D j : ℝ) ≤ d j := by
    by_cases h : 0 < (D j : ℝ)
    · exact (mul_right_cancel₀ (nz j h) (entries j)).symm.le
    · exact (le_of_not_gt h).trans (d j).2.1
  apply ProbDistribution.ext; intro j; apply Subtype.ext
  have sum : ∑ l, ((d l : ℝ) - (D l : ℝ)) = 0 := by
    rw [sum_sub_distrib, d.normalized, D.normalized, sub_self]
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun l _ ↦ sub_nonneg.mpr (le l))).mp sum j (mem_univ j))

private lemma sorted_solution (x : I n → ℝ) (non : ∀ j, 0 ≤ x j) (ord : Antitone x)
    (norm : ∑ j, x j ^ 2 = 1) :
    let i := active x; let q := threshold x i; let μ := q * s x i + m x i
    ∃ D : ProbDistribution (I n), (∀ j, (D j : ℝ) = weight x i j) ∧
      (T (realKet x norm) D).mat.traceNorm = 2 * μ ∧ ∀ d : ProbDistribution (I n),
      2 * μ ≤ (T (realKet x norm) d).mat.traceNorm ∧ ((T (realKet x norm) d).mat.traceNorm = 2
        * μ → d = D) := by
  let i := active x
  let q := threshold x i
  let L := s x i - len i * q
  let μ := q * s x i + m x i
  let w j := min (x j) q
  obtain ⟨lp, bal, sw, xy, eig⟩ := clipping x non ord norm
  change 0 < L at lp; change μ * L = q at bal; change ∑ j, x j * w j = μ at xy
  obtain ⟨gt, tail, root, qn⟩ := select x non ord norm; change q < x i at gt; change 0 ≤ q at qn
  let D := ProbDistribution.mk' (weight x i) (fun j ↦ div_nonneg (le_max_right ..) lp.le) sw
  have dval j : (D j : ℝ) = max (x j - q) 0 / L := rfl
  refine ⟨D, fun _ ↦ rfl, ?_⟩
  by_cases basis : x 0 = 1
  · have other (j) (h : j ≠ 0) : x j = 0 := by
      have e := Finset.add_sum_erase Finset.univ (fun l ↦ x l ^ 2) (Finset.mem_univ (0 : I n))
      rw [norm, basis, _root_.one_pow] at e
      have z : ∑ l ∈ Finset.univ.erase 0, x l ^ 2 = 0 := by linarith
      have z2 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (x l))).mp z j
        (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      nlinarith [non j]
    have iz : i = 0 := by by_contra h; rw [other i h] at gt; linarith
    have ss : s x i = 1 := by simp [iz, s, basis]
    have mm : m x i = 0 := Finset.sum_eq_zero fun j hj ↦ by rw [other j
      (by intro eq; subst j; simp [iz] at hj), zero_pow (by decide : 2 ≠ 0)]
    have qz : q = 0 := by
      change (p x i + Real.sqrt (p x i ^ 2 + 4 * len i * m x i * (s x i) ^ 2)) / (2 * len i
        * s x i) = _
      simp [p, ss, mm]
    have l1 : L = 1 := by simp [L, qz, ss]
    have mz : μ = 0 := by simp [μ, qz, mm]
    have law j : (D j : ℝ) = x j := by rw [dval, qz, sub_zero, max_eq_left (non _), l1, div_one]
    have mat : (T (realKet x norm) D).mat = 0 := by
      ext a b; change (x a : ℂ) * star (x b : ℂ) - Matrix.diagonal (fun j ↦ ((D j : ℝ) : ℂ)) a b = 0
      by_cases a0 : a = 0 <;> by_cases b0 : b = 0 <;> simp_all [Matrix.diagonal_apply]
    change _ = 2 * μ ∧ ∀ d, 2 * μ ≤ _ ∧ (_ = 2 * μ → d = D)
    rw [mz, mul_zero, mat, Matrix.traceNorm_zero]
    refine ⟨rfl, fun d ↦ ⟨Matrix.traceNorm_nonneg _, ?_⟩⟩
    intro z; have same := (Matrix.traceNorm_zero_iff _).mp z
    change (MState.pure (realKet x norm)).m - (diag d).m = 0 at same
    change (MState.pure (realKet x norm)).m - (diag D).m = 0 at mat
    have eq := (sub_eq_zero.mp same).symm.trans (sub_eq_zero.mp mat)
    apply ProbDistribution.ext; intro j; apply Subtype.ext; have v := congrFun₂ eq j j
    change Matrix.diagonal (fun l ↦ ((d l : ℝ) : ℂ)) j j = Matrix.diagonal
      (fun l ↦ ((D l : ℝ) : ℂ)) j j at v
    simpa using v
  · have b1 : x 0 ≤ 1 := by
      have e := (Finset.single_le_sum (s := Finset.univ) (f := fun j ↦ x j ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ 0)).trans_eq norm
      nlinarith [non 0]
    have qp := cut_pos x non ord norm (lt_of_le_of_ne b1 basis); change 0 < q at qp
    have mp : 0 < μ := by
      by_contra! bad
      have z := mul_nonpos_of_nonpos_of_nonneg bad lp.le
      linarith
    have wn j : 0 ≤ w j := le_min (non j) qp.le
    have cap j : w j ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (wn j) (min_le_right _ _) 2
    have tight j : (D j : ℝ) * w j ^ 2 = (D j : ℝ) * q ^ 2 := by
      by_cases h : q ≤ x j
      · rw [show w j = q from min_eq_right h]
      · rw [dval, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), zero_div, zero_mul, zero_mul]
    apply spectral_certificate x w norm D μ mp xy eig
    · intro d
      calc
        (∑ j, (d j : ℝ) * w j ^ 2) ≤ ∑ j, (d j : ℝ) * q ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (cap j) (d j).2.1
        _ = ∑ j, (D j : ℝ) * w j ^ 2 := by
          simp_rw [tight, ← Finset.sum_mul, d.normalized, D.normalized]
    · intro j h
      have xj : q < x j := by
        by_contra! neg
        rw [dval, max_eq_right (sub_nonpos.mpr neg), zero_div] at h
        exact lt_irrefl _ h
      exact (show w j = q from min_eq_right xj.le) ▸ qp.ne'

/-- **Unhalved trace-norm distance to a diagonal state.** For a pure state $\psi$ and
probabilities $d$ in the fixed basis, this is
$\||\psi\rangle\langle\psi|-\operatorname{diag}(d)\|_1$,
the full Schatten one-norm rather than half of it.

Source: J. Chen, S. Grogan, N. Johnston, C.-K. Li and S. Plosker, *Quantifying the coherence
of pure quantum states*, Phys. Rev. A 94 (2016), 042313,
[DOI](https://doi.org/10.1103/PhysRevA.94.042313), read in
[arXiv:1601.06269v2, Proposition 2, p. 2](https://arxiv.org/pdf/1601.06269v2#page=2). -/
@[expose] public def diagonalError (ψ : Ket (Fin (n + 1))) (d : ProbDistribution (Fin (n + 1)))
    : ℝ :=
  ((MState.pure ψ).m - (MState.ofClassical d).m).traceNorm
/-- Phase equal to one on a zero coordinate. -/
private def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
private lemma polar (z : ℂ) : phase z * (‖z‖ : ℂ) = z ∧ ‖phase z‖ = 1 := by
  by_cases h : z = 0
  · simp [phase, h]
  · simp [phase, h, norm_ne_zero_iff.mpr h]
private lemma phase_perm (ψ : Ket (I n)) (e : Equiv.Perm (I n)) :
    let x := fun j ↦ ‖ψ.vec (e j)‖
    ∃ norm : ∑ j, x j ^ 2 = 1, ∀ d : ProbDistribution (I n),
      diagonalError ψ d = diagonalError (realKet x norm) (d.relabel e) := by
  let x := fun j ↦ ‖ψ.vec (e j)‖; let u := fun j ↦ phase (ψ.vec (e j))
  have norm : ∑ j, x j ^ 2 = 1 := (Equiv.sum_comp e (fun j ↦ ‖ψ.vec j‖ ^ 2)).trans ψ.normalized'
  refine ⟨norm, ?_⟩
  -- A monomial unitary restores the phases and the original order in a single conjugation.
  let U : Matrix (I n) (I n) ℂ := Matrix.of fun i j ↦ if e j = i then u j else 0
  have uu (j) : u j * star (u j) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, (polar _).2]
    norm_num
  have applyU (A : Matrix (I n) (I n) ℂ) (i j) : (U * A * Uᴴ) (e i) (e j) = u i * A i j
    * star (u j) := by
    simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, ite_mul]
  have un : U ∈ Matrix.unitaryGroup (I n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext a b
    obtain ⟨i, rfl⟩ := e.surjective a
    obtain ⟨j, rfl⟩ := e.surjective b
    have act := applyU (1 : Matrix (I n) (I n) ℂ) i j; rw [Matrix.mul_one] at act
    change (U * Uᴴ) _ _ = _; rw [act]; by_cases h : i = j
    · subst j; simpa using uu i
    · simp [h]
  intro d; let φ := realKet x norm; let D := d.relabel e
  have eq : (T ψ d).mat = U * (T φ D).mat * Uᴴ := by
    ext a b; obtain ⟨i, rfl⟩ := e.surjective a; obtain ⟨j, rfl⟩ := e.surjective b; rw [applyU]
    change ψ.vec (e i) * star (ψ.vec (e j)) - Matrix.diagonal
      (fun a ↦ ((d a : ℝ) : ℂ)) (e i) (e j) = u i * ((x i : ℂ)
      * star (x j : ℂ) - Matrix.diagonal (fun a ↦ ((D a : ℝ) : ℂ)) i j) * star (u j)
    have z (k) : u k * (x k : ℂ) = ψ.vec (e k) := (polar _).1
    rw [← z i, ← z j, star_mul']; by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      change _ = u i * ((x i : ℂ) * star (x i : ℂ) - ((d (e i) : ℝ) : ℂ)) * star (u i)
      linear_combination ((d (e i) : ℝ) : ℂ) * (uu i)
    · simp [h]; ring
  change (T ψ d).mat.traceNorm = (T φ D).mat.traceNorm; rw [eq]
  have iso : U.Isometry := Matrix.mem_unitaryGroup_iff'.mp un
  have iso' : @Matrix.Isometry _ _ ℂ _ (fun a b ↦ Classical.propDecidable (a = b)) _ _ U := by
    unfold Matrix.Isometry at *
    rw [iso]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [Matrix.traceNorm_isometry_right iso', Matrix.traceNorm_isometry_left iso']

/-- **Unique closest incoherent state to a pure state.** Write $x_1\ge\dots\ge x_{n+1}$ for
the magnitudes of the ket's amplitudes, put in decreasing order by the permutation $e$ (by
default the sorting permutation; any decreasing order is accepted). Take the longest prefix
whose last amplitude is strictly above its `threshold`. Let $k$ be its length, $s$ its
amplitude sum, $m$ the tail sum of squares and $q$ its threshold. Over probability vectors
$d$, the minimum of $\||\psi\rangle\langle\psi|-\operatorname{diag}(d)\|_1$ (the unhalved
trace norm) is $2(qs+m)$, attained exactly at the $D$ with $D_{e(j)}=\max(x_j-q,0)/(s-kq)$.
Zero amplitudes, ties and basis kets are allowed.

Source: J. Chen, S. Grogan, N. Johnston, C.-K. Li and S. Plosker, *Quantifying the coherence
of pure quantum states*, Phys. Rev. A 94 (2016), 042313,
[DOI](https://doi.org/10.1103/PhysRevA.94.042313), read in
[arXiv:1601.06269v2, Proposition 2, p. 2](https://arxiv.org/pdf/1601.06269v2#page=2),
[Theorem 1, (1)–(4), pp. 3–4](https://arxiv.org/pdf/1601.06269v2#page=3) and the
[uniqueness argument, p. 5](https://arxiv.org/pdf/1601.06269v2#page=5). The clipped
eigenvector and its supporting inequality are from the paper, which proves the theorem for
positive amplitudes and passes to zero amplitudes by continuity (p. 4). Optimality and
uniqueness with zero amplitudes, including basis kets, are proved here. -/
public theorem closest_diagonal (ψ : Ket (Fin (n + 1)))
    (e : Equiv.Perm (Fin (n + 1)) := Tuple.sortDesc (fun j ↦ ‖ψ.vec j‖))
    (ord : Antitone ((fun j ↦ ‖ψ.vec j‖) ∘ e) := by apply Tuple.antitone_sortDesc) :
    let x := fun j ↦ ‖ψ.vec (e j)‖
    ∃ k : Fin (n + 1), IsGreatest {l | threshold x l < x l} k ∧
      let q := threshold x k
      let s := ∑ j ∈ Finset.Iic k, x j
      let m := ∑ j ∈ (Finset.Iic k)ᶜ, x j ^ 2
      ∃ D : ProbDistribution (Fin (n + 1)), (∀ j,
        (D (e j) : ℝ) = max (x j - q) 0 / (s - (k.val + 1 : ℝ) * q)) ∧
        diagonalError ψ D = 2 * (q * s + m) ∧
        ∀ d : ProbDistribution (Fin (n + 1)), 2 * (q * s + m) ≤ diagonalError ψ d ∧
          (diagonalError ψ d = 2 * (q * s + m) ↔ d = D) := by
  let x := fun j ↦ ‖ψ.vec (e j)‖; obtain ⟨norm, transfer⟩ := phase_perm ψ e
  let i := active x; have good := (select x (fun j ↦ norm_nonneg _) ord norm).1
  have best : IsGreatest {l | threshold x l < x l} i := by
    refine ⟨good, ?_⟩; intro j hj; let A := Finset.univ.filter (fun l ↦ threshold x l < x l)
    have non : A.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, good⟩⟩
    change j ≤ (if h : A.Nonempty then A.max' h else 0)
    rw [dite_eq_left non]
    exact A.le_max' _ (Finset.mem_filter.mpr ⟨mem_univ _, hj⟩)
  refine ⟨i, best, ?_⟩
  obtain ⟨D, dw, hit, all⟩ := sorted_solution x (fun j ↦ norm_nonneg _) ord norm
  let dstar := D.relabel e.symm
  have back : dstar.relabel e = D := by
    apply ProbDistribution.ext
    intro j
    change D (e.symm (e j)) = D j
    rw [e.symm_apply_apply]
  have main : diagonalError ψ dstar = 2 * (threshold x i * s x i + m x i) := by
    rw [transfer, back]
    exact hit
  refine ⟨dstar, ?_, main, ?_⟩
  · intro j; change (D (e.symm (e j)) : ℝ) = weight x i j; rw [e.symm_apply_apply]; exact dw j
  · intro d; refine ⟨(all (d.relabel e)).1.trans_eq (transfer d).symm, ⟨?_, fun eq ↦ eq ▸ main⟩⟩
    intro eq; rw [transfer] at eq; have h := (all (d.relabel e)).2 eq
    apply ProbDistribution.ext
    intro j
    obtain ⟨l, rfl⟩ := e.surjective j
    have same := congrArg (fun p : ProbDistribution (I n) ↦ p l) h
    change d (e l) = D (e.symm (e l)); rw [e.symm_apply_apply]; exact same

end PhyslibExt.QuantumInfo.ClosestIncoherentState
