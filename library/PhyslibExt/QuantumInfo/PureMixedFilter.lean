/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.ForMathlib.HermitianMat.Proj

/-!
# Optimal unambiguous filtering of a pure state from a mixed state

## i. The feasible failure tradeoff

The two conclusive outcomes may never name the wrong state. Once the failure probability
on the pure input is fixed, the optimal failure on the mixed input is determined by one
overlap. The support of the mixed state limits the feasible interval.

## ii. The attained minimum

A positive residual effect gives the optimal three-outcome measurement for each feasible
parameter. Clipping the unconstrained minimizer selects between the two endpoints and the
interior measurement. Orthogonal supports permit perfect discrimination.
-/

noncomputable section
open Matrix HermitianMat Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder
namespace PhyslibExt.QuantumInfo.PureMixedFilter

variable {d : Type} [Fintype d] [DecidableEq d]
/-- Effects and states as Hermitian matrices. -/
private abbrev H (d : Type) := HermitianMat d ℂ
/-- Input pure-state projector. -/
private abbrev V (ψ : Ket d) := (MState.pure ψ).M
/-- The mixed input's support projector. -/
private abbrev P (ρ : MState d) := ρ.M.supportProj
/-- Complement of the mixed input's support. -/
private abbrev K (ρ : MState d) := ρ.M.kerProj
private lemma unitmean (σ : MState d) : inner ℝ (1 : H d) σ.M = 1 := by
  rw [HermitianMat.one_inner, σ.tr]
private lemma pair_zero (A B : H d) (hp : A.support ≤ B.ker) : B.mat * A.mat = 0 := by
  apply Matrix.toEuclideanLin.injective; ext x : 1
  rw [map_zero, Matrix.toLpLin_mul_same]; change B.mat.toEuclideanLin (A.mat.toEuclideanLin x) = 0
  exact hp (show A.mat.toEuclideanLin x ∈ A.support from ⟨x, rfl⟩)
omit [DecidableEq d] in
private lemma kill (A B : H d) (ha : 0 ≤ A) (hb : 0 ≤ B) (z : inner ℝ A B = 0) :
    B.mat * A.mat = 0 :=
  by classical exact pair_zero A B ((HermitianMat.inner_zero_iff ha hb).mp z)
omit [DecidableEq d] in
private lemma fromkill (A B : H d) (z : A.mat * B.mat = 0) : inner ℝ A B = 0 := by
  rw [HermitianMat.inner_eq_re_trace, z]; simp
omit [DecidableEq d] in
private lemma adjzero {A B : H d} (z : A.mat * B.mat = 0) : B.mat * A.mat = 0 := by
  simpa only [conjTranspose_mul, A.H.eq, B.H.eq, conjTranspose_zero] using
    congrArg Matrix.conjTranspose z
private lemma kn (ρ : MState d) : 0 ≤ K ρ := projector_nonneg _
private lemma pn (ρ : MState d) : 0 ≤ P ρ := projector_nonneg _
private lemma kp (ρ : MState d) : K ρ + P ρ = 1 := kerProj_add_supportProj _
private lemma nk (ρ : MState d) : K ρ = 1 - P ρ := eq_sub_of_add_eq (kp ρ)
private lemma kr (ρ : MState d) : (K ρ).mat * ρ.m = 0 := by
  apply pair_zero ρ.M (K ρ)
  rw [kerProj_ker]
private lemma ksupport (ρ : MState d) : (K ρ).support = ρ.M.ker := by
  rw [← ker_orthogonal_eq_support, kerProj_ker, support_orthogonal_eq_range]
private lemma proj_sq (ρ : MState d) : (K ρ).mat * (K ρ).mat = (K ρ).mat := by
  have z : (P ρ).mat * (K ρ).mat = 0 := pair_zero (K ρ) (P ρ) (by rw [ksupport, supportProj_ker])
  nth_rw 1 [nk ρ]; rw [mat_sub, mat_one, Matrix.sub_mul, Matrix.one_mul, z, sub_zero]
private lemma kbound (ρ : MState d) (A : H d) (ha : 0 ≤ A) (hb : A ≤ 1)
    (zero : inner ℝ A ρ.M = 0) : A ≤ K ρ := by
  have z : (P ρ).mat * A.mat = 0 :=
    pair_zero A (P ρ) (by rw [supportProj_ker]; exact (inner_zero_iff ha ρ.nonneg).mp zero)
  have ka : (K ρ).mat * A.mat = A.mat := by
    rw [nk, mat_sub, mat_one, Matrix.sub_mul, z, Matrix.one_mul, sub_zero]
  have ak : A.mat * (K ρ).mat = A.mat := by
    simpa only [conjTranspose_mul, A.H.eq, (K ρ).H.eq] using
      congrArg Matrix.conjTranspose ka
  have eq : A.conj (K ρ).mat = A := by
    ext1
    change (K ρ).mat * A.mat * (K ρ).matᴴ = A.mat
    rw [(K ρ).H.eq, ka, ak]
  have one : (1 : H d).conj (K ρ).mat = K ρ := by
    ext1
    change (K ρ).mat * 1 * (K ρ).matᴴ = _
    rw [Matrix.mul_one, (K ρ).H.eq, proj_sq]
  simpa only [eq, one] using HermitianMat.conj_mono (M := (K ρ).mat) hb
omit [DecidableEq d] in
/-- Squaring the positive root transports a rank-one trace bound back to the original effect. -/
private lemma sandwich_le (A F : H d) (ha : 0 ≤ A) (hf : 0 ≤ F) :
    A.conj F.mat ≤ inner ℝ F A • F := by
  classical
  let R := F.sqrt.mat; have herm : Rᴴ = R := F.sqrt.H.eq
  have sq : R * R = F.mat := HermitianMat.sqrt_sq hf
  have tr : (A.conj R).trace = inner ℝ F A := by
    rw [HermitianMat.trace_eq_re_trace, HermitianMat.inner_eq_re_trace]
    change (R * A.mat * Rᴴ).trace.re = _
    rw [herm, trace_mul_cycle, sq]
    rfl
  have ub := HermitianMat.conj_mono (M := R)
    (HermitianMat.le_trace_smul_one (HermitianMat.conj_nonneg R ha))
  rw [conj_conj, tr, sq] at ub
  have eq : (inner ℝ F A • (1 : H d)).conj R = inner ℝ F A • F := by
    ext1
    change R * (inner ℝ F A • (1 : Matrix d d ℂ)) * Rᴴ = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, herm, sq]
    rfl
  rwa [eq] at ub
omit [DecidableEq d] in
private lemma slide (A B F : H d) : inner ℝ (A.conj F.mat) B = inner ℝ A (B.conj F.mat) := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  simp only [conj_apply_mat, F.H.eq]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]
private lemma compress_pure (ψ : Ket d) (F : H d) :
    (V ψ).mat * F.mat * (V ψ).mat = (inner ℝ F (V ψ) : ℂ) • (V ψ).mat := by
  change vecMulVec ψ.vec (star ψ.vec) * F.mat * vecMulVec ψ.vec (star ψ.vec) = _
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec]
  have e := HermitianMat.inner_eq_trace_rc F (V ψ)
  change (inner ℝ F (V ψ) : ℂ) = (F.mat * vecMulVec ψ.vec (star ψ.vec)).trace at e
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec] at e
  rw [← e]
  ext i j
  change ψ.vec i * ((inner ℝ F (V ψ) : ℂ) * star (ψ.vec j)) = _
  change _ = (inner ℝ F (V ψ) : ℂ) * (ψ.vec i * star (ψ.vec j))
  ring
private lemma pure_sq (ψ : Ket d) (F : H d) :
    inner ℝ ((V ψ).conj F.mat) (V ψ) = (inner ℝ F (V ψ)) ^ 2 := by
  have id := compress_pure ψ F
  rw [HermitianMat.inner_eq_re_trace]; change (F.mat * (V ψ).mat * F.matᴴ * (V ψ).mat).trace.re = _
  rw [F.H.eq, Matrix.mul_assoc F.mat (V ψ).mat F.mat, Matrix.mul_assoc F.mat, id, Matrix.mul_smul,
    Matrix.trace_smul]
  have e := HermitianMat.inner_eq_trace_rc F (V ψ)
  change (inner ℝ F (V ψ) : ℂ) = (F.mat * (V ψ).mat).trace at e
  rw [← e]; simp [sq]

/-- **Attainable failure probabilities.** The two hypotheses are the known ket $\psi$ and
the density state $\rho$, with priors $\eta,1-\eta$. Outcomes zero and one declare the
pure and mixed input respectively and are forbidden on the wrong input. Outcome two is
inconclusive; its probability is averaged over the two priors.

Source: J. A. Bergou, U. Herzog and M. Hillery, *Optimal unambiguous filtering of a quantum
state: An instance in mixed state discrimination*, Phys. Rev. A 71 (2005), 042314,
[DOI](https://doi.org/10.1103/PhysRevA.71.042314), read in
[quant-ph/0504138v1, (4.1)–(4.4), p. 5](https://arxiv.org/pdf/quant-ph/0504138v1#page=5)
and [(5.1)–(5.2), p. 6](https://arxiv.org/pdf/quant-ph/0504138v1#page=6). -/
@[expose] public def filterFailures (ψ : Ket d) (ρ : MState d) (η : ℝ) : Set ℝ :=
  {z | ∃ E : POVM (Fin 3) d, E.measure ρ 0 = 0 ∧ E.measure (MState.pure ψ) 1 = 0 ∧
    z = η * (E.measure (MState.pure ψ) 2 : ℝ) + (1 - η) * (E.measure ρ 2 : ℝ)}
/-- **Clipped failure formula.** Write $r = \langle\psi|P_{\mathrm{supp}\,\rho}|\psi\rangle$
and $S=\langle\psi|\rho|\psi\rangle$. An orthogonal input gives zero. Otherwise clamp
$q=\sqrt{(1-\eta)S/\eta}$ to $[r,1]$ and evaluate $\eta q+(1-\eta)S/q$.

Source: Bergou, Herzog and Hillery, Phys. Rev. A 71 (2005), 042314,
[DOI](https://doi.org/10.1103/PhysRevA.71.042314), read in
[quant-ph/0504138v1, (3.8)–(3.10), p. 4](https://arxiv.org/pdf/quant-ph/0504138v1#page=4),
[(3.12)–(3.15), p. 5](https://arxiv.org/pdf/quant-ph/0504138v1#page=5) and
[(4.1)–(4.7), pp. 5–6](https://arxiv.org/pdf/quant-ph/0504138v1#page=6). -/
@[expose] public def filterValue (η r S : ℝ) : ℝ := if r = 0 then 0 else
  let q := max r (min 1 (Real.sqrt ((1 - η) * S / η)))
  η * q + (1 - η) * S / q
private lemma range_r (ρ : MState d) (ψ : Ket d) :
    0 ≤ inner ℝ (P ρ) (V ψ) ∧ inner ℝ (P ρ) (V ψ) ≤ 1 := by
  refine ⟨inner_ge_zero (pn ρ) (MState.pure ψ).nonneg, ?_⟩
  have h := inner_ge_zero (kn ρ) (MState.pure ψ).nonneg
  rw [nk, inner_sub_left, unitmean] at h
  linarith
private lemma fix_comp (A E : H d) (h : E.mat * A.mat = 0) : A.conj (1 - E).mat = A := by
  have z := adjzero h
  ext1
  change (1 - E.mat) * A.mat * (1 - E.mat)ᴴ = A.mat
  rw [Matrix.sub_mul, Matrix.one_mul, h, sub_zero, conjTranspose_sub, conjTranspose_one, E.H.eq,
    Matrix.mul_sub, Matrix.mul_one, z, sub_zero]
private lemma lower (ψ : Ket d) (ρ : MState d) (E : POVM (Fin 3) d)
    (za : E.measure ρ 0 = 0) (zb : E.measure (MState.pure ψ) 1 = 0) :
    inner ℝ (P ρ) (V ψ) ≤ (E.measure (MState.pure ψ) 2 : ℝ) ∧
    inner ℝ (V ψ) ρ.M ≤ (E.measure (MState.pure ψ) 2 : ℝ) * (E.measure ρ 2 : ℝ) := by
  let A := E.mats 0; let B := E.mats 1; let Hh := E.mats 2; let F := 1 - A
  have sum : A + B + Hh = 1 := by simpa only [Fin.sum_univ_three] using E.normalized
  have a0 : inner ℝ A ρ.M = 0 := congrArg (fun x : Prob ↦ (x : ℝ)) za
  have b0 : inner ℝ B (V ψ) = 0 := congrArg (fun x : Prob ↦ (x : ℝ)) zb
  have ale : A ≤ 1 := by
    rw [← sum]
    exact (le_add_of_nonneg_right (E.nonneg 1)).trans (le_add_of_nonneg_right (E.nonneg 2))
  have ak := kbound ρ A (E.nonneg 0) ale a0
  have qeq : inner ℝ Hh (V ψ) = 1 - inner ℝ A (V ψ) := by
    have e := congrArg (fun X : H d ↦ inner ℝ X (V ψ)) sum
    simp only [inner_add_left, unitmean, b0] at e; linarith
  have mono := HermitianMat.inner_mono (MState.pure ψ).nonneg ak
  rw [nk, inner_sub_right, HermitianMat.inner_one, (MState.pure ψ).tr, ← real_inner_comm (V ψ) A,
    ← real_inner_comm (V ψ) (P ρ)] at mono
  change inner ℝ (P ρ) (V ψ) ≤ inner ℝ Hh (V ψ) ∧
    inner ℝ (V ψ) ρ.M ≤ inner ℝ Hh (V ψ) * inner ℝ Hh ρ.M
  refine ⟨by linarith, ?_⟩
  have ar := adjzero (kill A ρ.M (E.nonneg 0) ρ.nonneg a0)
  have bv := adjzero (kill B (V ψ) (E.nonneg 1) (MState.pure ψ).nonneg b0)
  have hEq : Hh = F - B := by dsimp [F]; rw [← sum]; abel
  have lhs : Hh.mat * (V ψ).mat = F.mat * (V ψ).mat := by
    rw [hEq, mat_sub, Matrix.sub_mul, bv, sub_zero]
  have rhs : (V ψ).mat * Hh.mat = (V ψ).mat * F.mat := by
    simpa only [conjTranspose_mul, (V ψ).H.eq, Hh.H.eq, F.H.eq] using
      congrArg Matrix.conjTranspose lhs
  have same : (V ψ).conj Hh.mat = (V ψ).conj F.mat := by
    ext1
    change Hh.mat * (V ψ).mat * Hh.matᴴ = F.mat * (V ψ).mat * F.matᴴ
    rw [Hh.H.eq, F.H.eq, lhs, Matrix.mul_assoc, rhs, Matrix.mul_assoc]
  have c := HermitianMat.inner_mono ρ.nonneg
    (sandwich_le (V ψ) Hh (MState.pure ψ).nonneg (E.nonneg 2))
  rw [same, ← real_inner_comm ρ.M ((V ψ).conj F.mat), slide, fix_comp ρ.M A ar,
    HermitianMat.inner_smul_right, ← real_inner_comm ρ.M Hh] at c
  exact c

/-- A three-outcome measurement made from a conclusive pure effect and an inconclusive effect. -/
private def mkTest (A F J : H d) (ha : 0 ≤ A) (hj : 0 ≤ J)
    (hl : J ≤ F) (hf : F = 1 - A) : POVM (Fin 3) d where
  mats := ![A, F - J, J]
  nonneg i := by
    fin_cases i
    · exact ha
    · exact sub_nonneg.mpr hl
    · exact hj
  normalized := by rw [Fin.sum_univ_three]; change A + (F - J) + J = 1; rw [hf]; abel
private lemma endpoint_residual (ψ : Ket d) (A F : H d) (sqA : A.mat * A.mat = A.mat)
    (hF : F = 1 - A) (q : ℝ) (qp : 0 < q) (fv : inner ℝ F (V ψ) = q) :
    let J := q⁻¹ • (V ψ).conj F.mat
    (F - J).mat * (F - J).mat = (F - J).mat ∧ J.mat * J.mat = J.mat := by
  let C := F.mat * (V ψ).mat * F.mat
  have ff : F.mat * F.mat = F.mat := by
    rw [hF, mat_sub, mat_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, sqA, sub_self, sub_zero]
  have fc : F.mat * C = C := by dsimp [C]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ff]
  have cf : C * F.mat = C := by dsimp [C]; rw [Matrix.mul_assoc (F.mat * (V ψ).mat), ff]
  have cc : C * C = (q : ℂ) • C := by
    calc _ = F.mat * ((V ψ).mat * (F.mat * F.mat) * (V ψ).mat) * F.mat := by
           simp only [C, Matrix.mul_assoc]
         _ = _ := by rw [ff, compress_pure, fv, Matrix.mul_smul, Matrix.smul_mul]
  let J := q⁻¹ • (V ψ).conj F.mat
  have j : J.mat = ((q : ℂ)⁻¹) • C := by
    change q⁻¹ • (F.mat * (V ψ).mat * F.matᴴ) = _
    rw [F.H.eq, ← Complex.ofReal_inv]
    rfl
  have fj : F.mat * J.mat = J.mat := by rw [j, Matrix.mul_smul, fc]
  have jf : J.mat * F.mat = J.mat := by rw [j, Matrix.smul_mul, cf]
  have jj : J.mat * J.mat = J.mat := by
    rw [j, Matrix.smul_mul, Matrix.mul_smul, cc, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast qp.ne'), mul_one]
  refine ⟨?_, jj⟩
  change (F.mat - J.mat) * (F.mat - J.mat) = F.mat - J.mat
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ff, fj, jf, jj, sub_self, sub_zero]

/-- **Sharp conditional failure tradeoff.** For $r\le q\le 1$ with $q>0$, an unambiguous
measurement has conditional failures $q$ and $S/q$ on the pure and mixed inputs. At $q=r$
or $q=1$ its three effects can all be projections. Here $r$ is the squared support overlap
and $S$ is the expectation of the mixed density matrix on the pure input.

Source: Bergou, Herzog and Hillery, Phys. Rev. A 71 (2005), 042314,
[DOI](https://doi.org/10.1103/PhysRevA.71.042314), read in
[quant-ph/0504138v1, (3.5)–(3.10), p. 4](https://arxiv.org/pdf/quant-ph/0504138v1#page=4)
and [(3.12)–(3.15), (4.1)–(4.4), p. 5](https://arxiv.org/pdf/quant-ph/0504138v1#page=5).
The residual-effect construction is proved here. -/
public theorem conditional_filter (ψ : Ket d) (ρ : MState d) (q : ℝ)
    (qr : inner ℝ ρ.M.supportProj (MState.pure ψ).M ≤ q) (qu : q ≤ 1) (qp : 0 < q) :
    ∃ E : POVM (Fin 3) d, E.measure ρ 0 = 0 ∧ E.measure (MState.pure ψ) 1 = 0 ∧
      (E.measure (MState.pure ψ) 2 : ℝ) = q ∧
      (E.measure ρ 2 : ℝ) = inner ℝ (MState.pure ψ).M ρ.M / q ∧
      (q = 1 ∨ q = inner ℝ ρ.M.supportProj (MState.pure ψ).M →
        ∀ i, (E.mats i).mat * (E.mats i).mat = (E.mats i).mat) := by
  let r := inner ℝ (P ρ) (V ψ)
  let t := if r = 1 then 0 else (1 - q) / (1 - r)
  let A := t • K ρ
  let F := 1 - A
  obtain ⟨_, ru⟩ := range_r ρ ψ; change r ≤ 1 at ru; change r ≤ q at qr
  have tn : 0 ≤ t := by
    dsimp [t]; split_ifs
    · exact le_rfl
    · exact div_nonneg (by linarith) (by linarith)
  have tu : t ≤ 1 := by
    by_cases e : r = 1
    · simp [t, e]
    · rw [show t = (1 - q) / (1 - r) from ite_eq_right e]
      exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne ru e))).mpr (by linarith)
  have prod : t * (1 - r) = 1 - q := by
    by_cases e : r = 1
    · have z : q = 1 := by linarith
      simp [e, z]
    · rw [show t = (1 - q) / (1 - r) from ite_eq_right e]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm e))
  have ha : 0 ≤ A := smul_nonneg tn (kn ρ)
  have ak : A ≤ K ρ := (smul_le_smul_of_nonneg_right tu (kn ρ)).trans_eq (one_smul ℝ _)
  have ku : K ρ ≤ 1 := by rw [nk]; exact sub_le_self _ (pn ρ)
  have hf : 0 ≤ F := sub_nonneg.mpr (ak.trans ku)
  have ar : A.mat * ρ.m = 0 := by
    change (t • (K ρ).mat) * ρ.m = 0
    rw [Matrix.smul_mul, kr, smul_zero]
  have av : inner ℝ A (V ψ) = 1 - q := by
    change inner ℝ (t • K ρ) (V ψ) = _
    rw [HermitianMat.inner_smul_left, nk, inner_sub_left, unitmean]
    exact prod
  have fv : inner ℝ F (V ψ) = q := by
    rw [show F = 1 - A from rfl, inner_sub_left, unitmean, av]; ring
  let J := q⁻¹ • (V ψ).conj F.mat
  have jn : 0 ≤ J := smul_nonneg (inv_nonneg.mpr qp.le) (conj_nonneg _ (MState.pure ψ).nonneg)
  have jl : J ≤ F := by
    have h := sandwich_le (V ψ) F (MState.pure ψ).nonneg hf; rw [fv] at h
    exact (smul_le_smul_of_nonneg_left h (inv_nonneg.mpr qp.le)).trans_eq (by
      rw [smul_smul, inv_mul_cancel₀ qp.ne', one_smul])
  have jv : inner ℝ J (V ψ) = q := by
    change inner ℝ (q⁻¹ • _) _ = _
    rw [HermitianMat.inner_smul_left, pure_sq, fv]
    field_simp
  have jr : inner ℝ J ρ.M = inner ℝ (V ψ) ρ.M / q := by
    change inner ℝ (q⁻¹ • _) _ = _
    rw [HermitianMat.inner_smul_left, slide, fix_comp ρ.M A ar]
    ring
  use mkTest A F J ha jn jl rfl
  refine ⟨Subtype.ext (fromkill A ρ.M ar), Subtype.ext ?_, jv, jr, ?_⟩
  · change inner ℝ (F - J) (V ψ) = 0; rw [inner_sub_left, fv, jv, sub_self]
  · intro edge
    have edgeT : t = 0 ∨ t = 1 := by
      rcases edge with e|e
      · left; simp [t, e]
      · change q = r at e; by_cases k : r = 1
        · left; simp [t, k]
        · right; simp [t, e, k, sub_ne_zero.mpr (Ne.symm k)]
    have aa : A.mat * A.mat = A.mat := by
      rcases edgeT with t0 | t1
      · simp [A, t0]
      · simpa only [A, t1, one_smul] using proj_sq ρ
    obtain ⟨bb, jj⟩ := endpoint_residual ψ A F aa rfl q qp fv
    intro i; fin_cases i
    · exact aa
    · exact bb
    · exact jj

private lemma objective (a b r x : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (rp : 0 < r)
    (rx : r ≤ x) (xu : x ≤ 1) :
    let q := max r (min 1 (Real.sqrt (b / a)))
    a * q + b / q ≤ a * x + b / x := by
  let t := Real.sqrt (b / a); let q := max r (min 1 t)
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have sq : a * (t * t) = b := by rw [← pow_two, Real.sq_sqrt (div_nonneg hb ha.le)]; field_simp
  have xp := rp.trans_le rx; have qp := rp.trans_le (le_max_left r (min 1 t))
  suffices z : 0 ≤ (x - q) * (a * (x * q) - b) by
    change a * q + b / q ≤ a * x + b / x
    have pos : 0 < q * x := mul_pos qp xp
    have eq : (a * x + b / x - (a * q + b / q)) * (q * x) = (x - q) * (a * (x * q) - b) := by
      field_simp [ne_of_gt xp, show q ≠ 0 from ne_of_gt qp]; ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (z.trans_eq eq.symm) pos)
  by_cases lo : t ≤ r
  · have eq : q = r := max_eq_left ((min_le_right 1 t).trans lo)
    rw [eq, ← sq]; apply mul_nonneg (sub_nonneg.mpr rx); apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (mul_le_mul (lo.trans rx) lo tp xp.le) ha.le
  · by_cases hi : 1 ≤ t
    · have eq : q = 1 := by
        change max r (min 1 t) = 1
        rw [min_eq_left hi, max_eq_right (rx.trans xu)]
      rw [eq, ← sq]; apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr xu); apply sub_nonpos.mpr
      exact mul_le_mul_of_nonneg_left (mul_le_mul (xu.trans hi) hi zero_le_one tp) ha.le
    · have eq : q = t := by
        change max r (min 1 t) = t
        rw [min_eq_right (le_of_not_ge hi), max_eq_right (le_of_not_ge lo)]
      rw [eq, ← sq]; nlinarith [mul_nonneg (mul_nonneg ha.le tp) (sq_nonneg (x - t))]

/-- **Optimal unambiguous pure-versus-mixed filtering.** For strictly positive priors
$\eta$ and $1-\eta$, the clipped formula is the least average probability of an inconclusive
outcome over all error-free three-outcome measurements. Here $r$ is the overlap with the
mixed state's support projector and $S$ the overlap with the mixed state itself. The
minimum is attained, including when the ket lies in or orthogonal to that support.

Source: J. A. Bergou, U. Herzog and M. Hillery, Phys. Rev. A 71 (2005), 042314,
[DOI](https://doi.org/10.1103/PhysRevA.71.042314), read in
[quant-ph/0504138v1, (3.8)–(3.10), p. 4](https://arxiv.org/pdf/quant-ph/0504138v1#page=4),
[(3.12)–(3.15) and (4.1)–(4.4), p. 5](https://arxiv.org/pdf/quant-ph/0504138v1#page=5),
and [(4.6)–(4.7), p. 6](https://arxiv.org/pdf/quant-ph/0504138v1#page=6). The authors
identify [5] as their earlier statement of the filtering formula and credit Rudolph, Spekkens
and Turner [11] for the mixed-state fidelity lower bound (as attributed, not read).
The direct residual-effect construction proves attainment here. -/
public theorem least_failure (ψ : Ket d) (ρ : MState d) (η : ℝ) (he : 0 < η) (hu : η < 1) :
    IsLeast (filterFailures ψ ρ η)
      (filterValue η (inner ℝ ρ.M.supportProj (MState.pure ψ).M)
        (inner ℝ (MState.pure ψ).M ρ.M)) := by
  let r := inner ℝ (P ρ) (V ψ); let S := inner ℝ (V ψ) ρ.M; let b := (1 - η) * S
  change IsLeast _ (filterValue η r S)
  obtain ⟨rn, ru⟩ := range_r ρ ψ; change 0 ≤ r at rn; change r ≤ 1 at ru
  have sn : 0 ≤ S := inner_ge_zero (MState.pure ψ).nonneg ρ.nonneg
  by_cases z : r = 0
  · rw [filterValue, ite_eq_left z]; constructor
    · let M := mkTest (K ρ) (P ρ) 0 (kn ρ) le_rfl (pn ρ) (eq_sub_of_add_eq (by rw [add_comm, kp]))
      use M; refine ⟨Subtype.ext (fromkill (K ρ) ρ.M (kr ρ)), Subtype.ext ?_, ?_⟩
      · change inner ℝ (P ρ - 0) (V ψ) = 0; rw [sub_zero]; exact z
      · change 0 = η * inner ℝ (0 : H d) (V ψ) + (1 - η) * inner ℝ (0 : H d) ρ.M; simp
    · rintro _ ⟨E, _, _, rfl⟩
      exact add_nonneg (mul_nonneg he.le (E.measure (MState.pure ψ) 2).2.1)
        (mul_nonneg (sub_nonneg.mpr hu.le) (E.measure ρ 2).2.1)
  · have rp := lt_of_le_of_ne rn (Ne.symm z)
    let q := max r (min 1 (Real.sqrt (b / η)))
    have qr : r ≤ q := le_max_left ..
    have qu : q ≤ 1 := max_le ru (min_le_left ..)
    have qp := rp.trans_le qr
    rw [filterValue, ite_eq_right z]; change IsLeast _ (η * q + b / q)
    constructor
    · obtain ⟨E, ha, hb, hq, hs, _⟩ := conditional_filter ψ ρ q qr qu qp
      refine ⟨E, ha, hb, ?_⟩
      rw [hq, hs]; dsimp [b, S]; ring
    · rintro _ ⟨E, ha, hb, rfl⟩
      let x : ℝ := E.measure (MState.pure ψ) 2
      let y : ℝ := E.measure ρ 2
      obtain ⟨rx, sy⟩ := lower ψ ρ E ha hb; change r ≤ x at rx; change S ≤ x * y at sy
      have w := objective η b r x he (mul_nonneg (sub_nonneg.mpr hu.le) sn) rp rx
        (E.measure (MState.pure ψ) 2).2.2
      apply w.trans
      change η * x + b / x ≤ η * x + (1 - η) * y
      apply add_le_add_right
      dsimp [b]
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu.le)
      exact (div_le_iff₀ (rp.trans_le rx)).mpr (by linarith)

end PhyslibExt.QuantumInfo.PureMixedFilter
