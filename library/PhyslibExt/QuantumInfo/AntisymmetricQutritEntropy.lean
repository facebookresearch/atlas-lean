/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import QuantumInfo.Entropy.VonNeumann
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Many-copy antisymmetric qutrit entanglement

## i. The antisymmetric space

Use a qutrit to index the three normalized skew basis vectors of two qutrits. In a tensor
power of this space the logical amplitudes need not factor across sites.

## ii. Purity and entropy

Swapping Alice's registers between two replicas computes the marginal purity. On the
logical inputs the one-site swap compresses to half the symmetric projector. Its tensor
power bounds the purity of every superposition. Concavity of the logarithm then bounds
the von Neumann entropy in natural units.
-/

noncomputable section
open Matrix Finset HermitianMat
open scoped ComplexOrder MatrixOrder Matrix Kronecker
namespace PhyslibExt.QuantumInfo.AntisymmetricQutritEntropy

/-- A single qutrit index. -/
private abbrev Q := Fin 3
/-- Words indexing a collection of identical local registers. -/
private abbrev W (n : ℕ) (α : Type*) := Fin n → α
/-- The logical qutrit register on all sites. -/
private abbrev R (n : ℕ) := W n Q
/-- Quadratic form of a matrix on an amplitude vector. -/
private abbrev quad {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :=
  star v ⬝ᵥ A *ᵥ v
/-- Amplitudes of two identical replicas. -/
private abbrev dbl {α : Type*} (v : α → ℂ) (p : α × α) := v p.1 * v p.2
/-- Swap the Alice indices of two physical replicas. -/
private abbrev twist {α β : Type*} (p : (α × β) × (α × β)) := ((p.2.1, p.1.2), (p.1.1, p.2.2))

/-- Tensor two index bijections site by site, regrouping the output as a word of pairs. -/
private def zip {A B α β : Type*} {n} (e : A ≃ W n α) (f : B ≃ W n β) :
    A × B ≃ W n (α × β) where
  toFun p t := (e p.1 t, f p.2 t)
  invFun w := (e.symm (fun t ↦ (w t).1), f.symm (fun t ↦ (w t).2))
  left_inv p := by simp
  right_inv w := by simp
/-- Rectangular tensor power in supplied row and column orderings. -/
private def powMat {A B α β : Type*} {n} (e : A ≃ W n α) (f : B ≃ W n β)
    (M : Matrix α β ℂ) : Matrix A B ℂ := fun i j ↦ ∏ t, M (e i t) (f j t)
private lemma pow_mul {A B C α β γ : Type*} [Fintype B] [Fintype β] {n}
    (e : A ≃ W n α) (f : B ≃ W n β) (g : C ≃ W n γ) (M : Matrix α β ℂ) (N : Matrix β γ ℂ) :
    powMat e f M * powMat f g N = powMat e g (M * N) := by
  classical
  ext i j; simp only [Matrix.mul_apply, powMat, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp f (fun w : W n β ↦ ∏ t, M (e i t) (w t) * N (w t) (g j t))
private lemma pow_adj {A B α β : Type*} {n} (e : A ≃ W n α) (f : B ≃ W n β)
    (M : Matrix α β ℂ) : (powMat e f M)ᴴ = powMat f e Mᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, powMat, star_prod]
private lemma pow_id {A α : Type*} [DecidableEq A] [DecidableEq α] {n} (e : A ≃ W n α) :
    powMat e e (1 : Matrix α α ℂ) = 1 := by
  ext i j; by_cases h : i = j
  · subst j; simp [powMat]
  · have ex : ∃ t, e i t ≠ e j t := by by_contra! hn; exact h (e.injective (funext hn))
    obtain ⟨t, ht⟩ := ex
    rw [Matrix.one_apply_ne h]; exact Finset.prod_eq_zero (mem_univ t) (Matrix.one_apply_ne ht)
private lemma pow_scale {A B α β : Type*} {n} (e : A ≃ W n α) (f : B ≃ W n β)
    (a : ℂ) (M : Matrix α β ℂ) : powMat e f (a • M) = a ^ n • powMat e f M := by
  ext i j; simp [powMat, Finset.prod_mul_distrib]
private lemma pow_double {A B α β : Type*} {n} (e : A ≃ W n α) (f : B ≃ W n β)
    (M : Matrix α β ℂ) : powMat e f M ⊗ₖ powMat e f M = powMat (zip e e) (zip f f) (M ⊗ₖ M) := by
  ext i j; simp [powMat, zip, Finset.prod_mul_distrib]

/-- Alternating signs for the cyclically ordered one-site basis. -/
private def sign (p : Q × Q) (i : Q) : ℤ :=
  if p = (i + 1, i + 2) then 1 else if p = (i + 2, i + 1) then -1 else 0
/-- Magnitude of each nonzero skew-basis coefficient. -/
private abbrev r : ℝ := (Real.sqrt 2)⁻¹
private lemma r_sq : r ^ 2 = 1 / 2 := by norm_num [r, inv_pow, Real.sq_sqrt]
/-- The three columns are $(|12\rangle-|21\rangle)/\sqrt2$ and their cyclic translates. -/
private def V : Matrix (Q × Q) Q ℂ := fun p i ↦ (r : ℂ) * (sign p i : ℤ)
private lemma V_iso : Vᴴ * V = 1 := by
  have count : ∀ i j : Q, (∑ p, sign p i * sign p j) = if i = j then 2 else 0 := by decide
  ext i j; rw [Matrix.mul_apply]; change (∑ p, star (V p i) * V p j) = _
  have term p : star (V p i) * V p j = ((r ^ 2 : ℝ) : ℂ) * ((sign p i * sign p j : ℤ) : ℂ) := by
    simp only [V, star_mul', RCLike.star_def, Complex.conj_ofReal, map_intCast,
      Complex.ofReal_pow, Int.cast_mul]; ring
  simp_rw [term]; rw [← Finset.mul_sum, ← Int.cast_sum, count, r_sq]; by_cases h : i = j <;>
    simp [h, Matrix.one_apply]
/-- Exchange symmetry projector on two copies of the logical qutrit. -/
private def P : Matrix (Q × Q) (Q × Q) ℂ := fun i j ↦
  ((if i = j then 1 else 0) + (if i = j.swap then 1 else 0)) / 2
private lemma P_star : Pᴴ = P := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [P, Matrix.conjTranspose_apply, Prod.mk.injEq, eq_comm, and_comm]
private lemma P_idem : P * P = P := by
  let D : Matrix (Q × Q) (Q × Q) ℤ := fun i j ↦
    (if i = j then 1 else 0) + (if i = j.swap then 1 else 0)
  have count : ∀ i j, (∑ p, D i p * D p j) = 2 * D i j := by decide
  have entry i j : P i j = (D i j : ℂ) / 2 := by dsimp only [P, D]; split_ifs <;> norm_num
  ext i j; rw [Matrix.mul_apply, entry]; simp_rw [entry, div_mul_div_comm]; rw [← Finset.sum_div]
  simp_rw [← Int.cast_mul]; rw [← Int.cast_sum, count]; push_cast; ring

/-- Two replicas of the one-site isometry. -/
private abbrev D := V ⊗ₖ V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks the 9 × 9 logical entries, each summing 81 integer sign products.
private lemma local_kernel : Dᴴ * D.submatrix twist id = (1 / 2 : ℂ) • P := by
  let L (p : (Q × Q) × (Q × Q)) (i : Q × Q) := sign p.1 i.1 * sign p.2 i.2
  have count : ∀ i j, (∑ p, L p i * L (twist p) j) =
      (if i = j then 1 else 0) + (if i = j.swap then 1 else 0) := by decide
  have term p i j : star (D p i) * D (twist p) j =
      ((r ^ 2 : ℝ) : ℂ) ^ 2 * ((L p i * L (twist p) j : ℤ) : ℂ) := by
    simp only [D, V, L, Matrix.kroneckerMap_apply, star_mul', RCLike.star_def, map_intCast,
      Complex.conj_ofReal, Complex.ofReal_pow, Int.cast_mul]; ring
  ext i j; change (∑ p, star (D p i) * D (twist p) j) = (1 / 2 : ℂ) * P i j
  simp_rw [term]; rw [← Finset.mul_sum, ← Int.cast_sum, count, r_sq]
  dsimp only [P]; split_ifs <;> norm_num

/-- Tensor product of the local embeddings, with all of Alice's indices first. -/
private abbrev T (n : ℕ) := powMat (zip (Equiv.refl (R n)) (Equiv.refl (R n))) (Equiv.refl _) V
private lemma T_iso (n) : (T n)ᴴ * T n = 1 := by rw [T, pow_adj, pow_mul, V_iso, pow_id]
/-- **Tensor power of the antisymmetric qutrit space.** The space is the complex span of
all products of the three normalized antisymmetric qutrit-pair basis vectors. Its amplitudes are
indexed by Alice's word and Bob's word; arbitrary superpositions across sites are allowed.

Source: F. Yura, *Entanglement Cost of Three-Level Antisymmetric States*, J. Phys. A 36
(2003), no. 15, L237–L242, [DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0302163v1#page=1). -/
public def antisymmetricSpace (n : ℕ) : Submodule ℂ (((Fin n → Fin 3) × (Fin n → Fin 3)) → ℂ) :=
  Submodule.span ℂ (Set.range (T n).col)
private lemma vv {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]; apply Finset.sum_congr rfl; intro i _
  rw [Pi.star_apply, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.sq_norm]
private lemma transport {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix β α ℂ) (v : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ B *ᵥ v = quad (Aᴴ * B) v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
private lemma iso_length {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (A : Matrix β α ℂ) (h : Aᴴ * A = 1) (v : α → ℂ) :
    ∑ j, ‖(A *ᵥ v) j‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  apply Complex.ofReal_injective; rw [← vv, ← vv, transport]; dsimp only [quad]; rw [h, one_mulVec]
/-- **Antisymmetric encoding.** On a single logical qutrit the isometry $V$ sends
$|i\rangle$ to $(|i+1,i+2\rangle-|i+2,i+1\rangle)/\sqrt{2}$, with labels modulo three and
the first label being Alice's qutrit.
The many-site encoding is $V^{\otimes n}$, regrouped with all Alice indices first.

Source: F. Yura, J. Phys. A 36 (2003), no. 15, L237–L242,
[DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0302163v1#page=1). -/
public def encode {n : ℕ} (z : Ket (Fin n → Fin 3)) : Ket ((Fin n → Fin 3) × (Fin n → Fin 3)) :=
  ⟨T n *ᵥ z.vec, (iso_length _ (T_iso n) _).trans z.normalized'⟩
private lemma in_space {n} (z : Ket (R n)) : (encode z).vec ∈ antisymmetricSpace n := by
  rw [antisymmetricSpace, ← Matrix.range_mulVecLin]; exact ⟨z.vec, rfl⟩
private lemma from_space {n} (ψ : Ket (R n × R n)) (h : ψ.vec ∈ antisymmetricSpace n) :
    ∃ z : Ket (R n), encode z = ψ := by
  rw [antisymmetricSpace, ← Matrix.range_mulVecLin] at h; obtain ⟨v, hv⟩ := h
  change T n *ᵥ v = ψ.vec at hv
  exact ⟨⟨v, by rw [← iso_length _ (T_iso n) v, hv]; exact ψ.normalized'⟩, Ket.ext (congrFun hv)⟩

/-- **Logical parametrization of the antisymmetric space.** A normalized ket on $n$ qutrit
pairs lies in the $n$-fold antisymmetric space if and only if it is the encoding of a
normalized ket on $n$ logical qutrits. The logical ket need not be a product across the sites.

Source: F. Yura, J. Phys. A 36 (2003), no. 15, L237–L242,
[DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0302163v1#page=1). -/
public lemma mem_iff_encoded {n : ℕ} (ψ : Ket ((Fin n → Fin 3) × (Fin n → Fin 3))) :
    ψ.vec ∈ antisymmetricSpace n ↔ ∃ z : Ket (Fin n → Fin 3), encode z = ψ :=
  ⟨from_space ψ, fun ⟨z, h⟩ ↦ h ▸ in_space z⟩

private lemma dbl_act {α β : Type*} [Fintype α] (A : Matrix β α ℂ) (v : α → ℂ) :
    (A ⊗ₖ A) *ᵥ dbl v = dbl (A *ᵥ v) := by
  funext p; simp only [mulVec, dotProduct, dbl, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring
private lemma replica_unit {α : Type*} [Fintype α] (z : Ket α) :
    star (dbl z.vec) ⬝ᵥ dbl z.vec = 1 := by
  have h : ∑ i, ‖z.vec i‖ ^ 2 = 1 := z.normalized'
  rw [vv]; simp [dbl, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, h]
private lemma marginal_entry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ψ : Ket (α × β)) (a c : α) :
    (MState.pure ψ).traceRight.m a c = ∑ b, ψ.vec (a, b) * star (ψ.vec (c, b)) := rfl
private lemma swap_purity {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ψ : Ket (α × β)) : ((MState.pure ψ).traceRight.purity : ℝ) =
    (star (dbl ψ.vec) ⬝ᵥ (dbl ψ.vec ∘ twist)).re := by
  let ρ := (MState.pure ψ).traceRight
  change inner ℝ ρ.M ρ.M = _; rw [inner_eq_re_trace]; apply congrArg Complex.re
  change (∑ a, ∑ c, ρ.m a c * ρ.m c a) = _
  -- Expand the two copies of the partial trace and group one Alice–Bob word per replica.
  simp only [ρ, marginal_entry, Finset.sum_mul, Finset.mul_sum, dotProduct, Function.comp_apply,
    Fintype.sum_prod_type, dbl, Pi.star_apply, star_mul']
  apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro c _; apply Finset.sum_congr rfl; intro d _; ring

/-- Read two logical words as one word of replica pairs. -/
private abbrev zz (n : ℕ) := zip (Equiv.refl (R n)) (Equiv.refl (R n))
/-- Tensor product of the local symmetric projections, in replica order. -/
private abbrev Proj (n : ℕ) := powMat (zz n) (zz n) P
private lemma big_kernel (n : ℕ) :
    (T n ⊗ₖ T n)ᴴ * (T n ⊗ₖ T n).submatrix twist id = (1 / 2 : ℂ) ^ n • Proj n := by
  let f := zz n; let e := zip f f
  have row : (powMat e f D).submatrix twist id = powMat e f (D.submatrix twist id) := rfl
  rw [T, pow_double]; change (powMat e f D)ᴴ * (powMat e f D).submatrix twist id = _
  rw [row, pow_adj, pow_mul, local_kernel, pow_scale]
private lemma compressed_purity {n} (z : Ket (R n)) :
    ((MState.pure (encode z)).traceRight.purity : ℝ) =
    (1 / 2 : ℝ) ^ n * (quad (Proj n) (dbl z.vec)).re := by
  rw [swap_purity]; let Dn := T n ⊗ₖ T n; let w := dbl z.vec
  have eq : dbl (encode z).vec = Dn *ᵥ w := (dbl_act ..).symm
  rw [eq]; change (star (Dn *ᵥ w) ⬝ᵥ (Dn.submatrix twist id) *ᵥ w).re = _
  rw [transport]; dsimp only [quad, Dn]; rw [big_kernel, Matrix.smul_mulVec, dotProduct_smul]
  change (((1 / 2 : ℂ) ^ n) * (quad (Proj n) w)).re = _
  rw [show (1 / 2 : ℂ) ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
private lemma purity_bound {n} (z : Ket (R n)) :
    ((MState.pure (encode z)).traceRight.purity : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
  let A := Proj n; let w := dbl z.vec
  have herm : Aᴴ = A := by rw [show A = powMat (zz n) (zz n) P from rfl, pow_adj, P_star]
  have idem : A * A = A := by dsimp only [A, Proj]; rw [pow_mul, P_idem]
  have pos : (1 - A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - A)
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, herm, sub_mul, mul_sub,
      one_mul, mul_one, idem, sub_self, sub_zero] using h
  have le := (Complex.nonneg_iff.mp (pos.dotProduct_mulVec_nonneg w)).1
  rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, show star w ⬝ᵥ w = 1 from replica_unit z,
    Complex.sub_re, Complex.one_re] at le
  rw [compressed_purity]; apply mul_le_of_le_one_right (by positivity)
  exact sub_nonneg.mp le

private lemma purity_spectrum {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    (ρ.purity : ℝ) = ∑ i, (ρ.spectrum i : ℝ) ^ 2 := by
  change inner ℝ ρ.M ρ.M = ∑ i, (ρ.M.H.eigenvalues i) ^ 2
  rw [real_inner_self_eq_norm_sq, ρ.M.norm_eq_sum_eigenvalues_sq]
private lemma entropy_collision {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    -Real.log (ρ.purity : ℝ) ≤ Sᵥₙ ρ := by
  let p := fun i ↦ (ρ.spectrum i : ℝ)
  have nn i : 0 ≤ p i := (ρ.spectrum i).2.1
  let x i := if p i = 0 then 1 else p i
  have pos i : 0 < x i := by
    dsimp [x]; split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne (nn i) (Ne.symm h)
  have term i : p i * x i = p i ^ 2 := by by_cases h : p i = 0 <;> simp [x, h, pow_two]
  have logterm i : p i * Real.log (x i) = p i * Real.log (p i) := by
    by_cases h : p i = 0 <;> simp [x, h]
  have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
    (w := p) (p := x) (fun i _ ↦ nn i) ρ.spectrum.normalized (fun i _ ↦ pos i)
  simp only [smul_eq_mul, term, logterm] at j
  rw [purity_spectrum]; change - Real.log (∑ i, p i ^ 2) ≤ ∑ i, Real.negMulLog (p i)
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib]; exact neg_le_neg j
private lemma purity_pos {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    0 < (ρ.purity : ℝ) := by
  rw [purity_spectrum]; apply Finset.sum_pos'; · exact fun _ _ ↦ sq_nonneg _
  have h := ρ.spectrum.normalized
  by_contra! hn; have allz i : (ρ.spectrum i : ℝ) = 0 := by
    have hi := hn i (mem_univ i); nlinarith [sq_nonneg (ρ.spectrum i : ℝ)]
  simp [allz] at h
private lemma log_half (n : ℕ) : -Real.log ((1 / 2 : ℝ) ^ n) = n * Real.log 2 := by
  rw [Real.log_pow, one_div, Real.log_inv]; ring

/-- **Entanglement of antisymmetric qutrit pairs.** For any pure state in the $n$-fold
antisymmetric space, tracing out Bob leaves purity at most $2^{-n}$ and von Neumann entropy
at least $n\ln 2$. Different sites may be entangled. Entropy here uses the natural logarithm;
the source gives the bound in bits.

Source: F. Yura, *Entanglement Cost of Three-Level Antisymmetric States*, J. Phys. A 36
(2003), no. 15, L237–L242, [DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, Lemma 2 (4), p. 3](https://arxiv.org/pdf/quant-ph/0302163v1#page=3),
[Proposition 1 (5), p. 4](https://arxiv.org/pdf/quant-ph/0302163v1#page=4) and
[Corollary 4, p. 7](https://arxiv.org/pdf/quant-ph/0302163v1#page=7). Yura derives the
entropy comparison from a result of Furuta [7, 8] (as attributed, not read). The
orthogonal-projector proof is given here. -/
public theorem marginal_bounds {n : ℕ} (ψ : Ket ((Fin n → Fin 3) × (Fin n → Fin 3)))
    (h : ψ.vec ∈ antisymmetricSpace n) :
    ((MState.pure ψ).traceRight.purity : ℝ) ≤ (1 / 2 : ℝ) ^ n ∧
    n * Real.log 2 ≤ Sᵥₙ (MState.pure ψ).traceRight := by
  obtain ⟨z, rfl⟩ := (mem_iff_encoded ψ).mp h; have bound := purity_bound z
  refine ⟨bound, ?_⟩; rw [← log_half]
  exact (neg_le_neg (Real.log_le_log (purity_pos _) bound)).trans (entropy_collision _)

/-- A density proportional to a projector has a flat nonzero spectrum. -/
private lemma flat {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (k : ℝ)
    (h : ρ.m * ρ.m = (k : ℂ) • ρ.m) :
    (∀ i, (ρ.spectrum i : ℝ) = 0 ∨ (ρ.spectrum i : ℝ) = k) ∧
    (ρ.purity : ℝ) = k ∧ Sᵥₙ ρ = -Real.log k := by
  let p := fun i ↦ (ρ.spectrum i : ℝ)
  have eig i : p i = 0 ∨ p i = k := by
    let v := (ρ.M.H.eigenvectorBasis i).ofLp
    have vn : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (ρ.M.H.eigenvectorBasis.orthonormal.ne_zero i)
    have e : ρ.m *ᵥ v = (p i : ℂ) • v := ρ.M.H.mulVec_eigenvectorBasis i
    have eq := congrArg (fun A : Matrix d d ℂ ↦ A *ᵥ v) h
    change (ρ.m * ρ.m) *ᵥ v = ((k : ℂ) • ρ.m) *ᵥ v at eq
    rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, e, Matrix.smul_mulVec, e,
      smul_smul, smul_smul] at eq
    have s := sub_eq_zero.mpr eq; rw [← sub_smul, smul_eq_zero] at s
    have z := s.resolve_right vn
    have re : p i * p i - k * p i = 0 := by exact_mod_cast z
    exact (mul_eq_zero.mp (show p i * (p i - k) = 0 by linarith only [re])).imp_right sub_eq_zero.mp
  have tr : ∑ i, p i = 1 := ρ.spectrum.normalized
  refine ⟨eig, ?_, ?_⟩
  · rw [purity_spectrum]; change ∑ i, p i ^ 2 = k
    have q i : p i ^ 2 = p i * k := by rcases eig i with h|h <;> simp [h, pow_two]
    simp_rw [q, ← Finset.sum_mul, tr, one_mul]
  · change ∑ i, Real.negMulLog (p i) = _
    have q i : Real.negMulLog (p i) = p i * (-Real.log k) := by
      rcases eig i with h|h <;> simp [Real.negMulLog, h]
    simp_rw [q, ← Finset.sum_mul, tr, one_mul]

/-- The contraction over Bob of two local columns, evaluated on logical matrix units. -/
private lemma local_trace (i j a c : Q) :
    (∑ b, V (a, b) i * star (V (c, b) j)) = (1 / 2 : ℂ) *
      ((if i = j ∧ a = c then 1 else 0) - (if a = j ∧ c = i then 1 else 0)) := by
  have counts : ∀ i j a c : Q, (∑ b, sign (a, b) i * sign (c, b) j) =
      (if i = j ∧ a = c then 1 else 0) - (if a = j ∧ c = i then 1 else 0) := by decide
  have t b : V (a, b) i * star (V (c, b) j) =
      ((r ^ 2 : ℝ) : ℂ) * ((sign (a, b) i * sign (c, b) j : ℤ) : ℂ) := by
    simp only [V, star_mul', RCLike.star_def, Complex.conj_ofReal, map_intCast,
      Complex.ofReal_pow, Int.cast_mul]; ring
  simp_rw [t]; rw [← Finset.mul_sum, ← Int.cast_sum, counts, r_sq]; split_ifs <;> norm_num
/-- Alice's reduced matrix for one encoded logical ket. -/
private def localMarginal (z : Ket Q) : Matrix Q Q ℂ :=
  (1 / 2 : ℂ) • (1 - vecMulVec (star z.vec) z.vec)
private lemma one_entry (z : Ket Q) (a c : Q) :
    (∑ b, (V *ᵥ z.vec) (a, b) * star ((V *ᵥ z.vec) (c, b))) = localMarginal z a c := by
  let f i j := z.vec i * star (z.vec j)
  have expn : (∑ b, (V *ᵥ z.vec) (a, b) * star ((V *ᵥ z.vec) (c, b))) =
      ∑ i, ∑ j, f i j * ∑ b, V (a, b) i * star (V (c, b) j) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, f]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro b _; ring
  have tr : ∑ i, f i i = 1 := by
    change ∑ i, z.vec i * star (z.vec i) = 1
    simp_rw [mul_comm (z.vec _)]; change star z.vec ⬝ᵥ z.vec = 1
    rw [vv, z.normalized', Complex.ofReal_one]
  rw [expn]; simp_rw [local_trace]
  have factor (i j : Q) (u v : ℂ) : f i j * ((1 / 2 : ℂ) * (u - v)) =
      (1 / 2 : ℂ) * (f i j * u - f i j * v) := by ring
  simp_rw [factor, ← Finset.mul_sum, Finset.sum_sub_distrib]
  change _ = (1 / 2 : ℂ) * ((1 : Matrix Q Q ℂ) a c - star (z.vec a) * z.vec c)
  congr 1
  by_cases h : a = c
  · subst c; simpa [ite_and, f, mul_comm] using tr
  · simp [h, ite_and, f, mul_comm]
private lemma local_square (z : Ket Q) : localMarginal z * localMarginal z =
    (1 / 2 : ℂ) • localMarginal z := by
  let A := vecMulVec (star z.vec) z.vec
  have tr : z.vec ⬝ᵥ star z.vec = 1 := by
    rw [dotProduct_comm, vv, z.normalized', Complex.ofReal_one]
  have idem : A * A = A := by simp [A, Matrix.vecMulVec_mul_vecMulVec, tr]
  change ((1 / 2 : ℂ) • (1 - A)) * ((1 / 2 : ℂ) • (1 - A)) = _
  rw [Matrix.smul_mul, Matrix.mul_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, idem, sub_self, sub_zero]; rfl
private lemma product_entry {n} (z : Fin n → Ket Q) (a b : R n) :
    (encode (Ket.piProd z)).vec (a, b) = ∏ i, (V *ᵥ (z i).vec) (a i, b i) := by
  change (∑ w : R n, (∏ t, V (a t, b t) (w t)) * ∏ t, (z t).vec (w t)) = _
  simp only [mulVec, dotProduct, Fintype.prod_sum, ← Finset.prod_mul_distrib]
private lemma product_reduced {n} (z : Fin n → Ket Q) :
    (MState.pure (encode (Ket.piProd z))).traceRight.m =
      Matrix.piProd (fun i ↦ localMarginal (z i)) := by
  ext a c; rw [marginal_entry]; simp only [product_entry, star_prod, ← Finset.prod_mul_distrib]
  change _ = ∏ i, localMarginal (z i) (a i) (c i)
  simp_rw [← one_entry, Fintype.prod_sum]
/-- **Sharpness on products of antisymmetric pairs.** For an independent logical ket at
each site, the encoded ket lies in the $n$-fold antisymmetric space, and Alice's marginal
has only $0$ and $2^{-n}$ as possible eigenvalues; its purity is $2^{-n}$ and its entropy is
$n\ln 2$. In particular, this holds when each site carries a computational basis ket.

Source: F. Yura, J. Phys. A 36 (2003), no. 15, L237–L242,
[DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0302163v1#page=1)
and [Theorem 1, p. 3](https://arxiv.org/pdf/quant-ph/0302163v1#page=3), which gives entropy
attainment on pure product inputs by specialization. The flat-spectrum statement is derived here. -/
public theorem product_attains {n : ℕ} (z : Fin n → Ket (Fin 3)) :
    let ψ := encode (Ket.piProd z); let ρ := (MState.pure ψ).traceRight
    ψ.vec ∈ antisymmetricSpace n ∧
      (∀ i, (ρ.spectrum i : ℝ) = 0 ∨ (ρ.spectrum i : ℝ) = (1 / 2 : ℝ) ^ n) ∧
      (ρ.purity : ℝ) = (1 / 2 : ℝ) ^ n ∧ Sᵥₙ ρ = n * Real.log 2 := by
  let ρ := (MState.pure (encode (Ket.piProd z))).traceRight
  have eq : ρ.m * ρ.m = ((((1 / 2 : ℝ) ^ n : ℝ) : ℂ)) • ρ.m := by
    dsimp only [ρ]; rw [product_reduced]; ext a c
    change (∑ b : R n, (∏ i, localMarginal (z i) (a i) (b i)) *
      ∏ i, localMarginal (z i) (b i) (c i)) = _
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (j : Q) ↦
      localMarginal (z i) (a i) j * localMarginal (z i) j (c i))]
    change (∏ i, (localMarginal (z i) * localMarginal (z i)) (a i) (c i)) = _
    simp [local_square, Matrix.piProd, Finset.prod_mul_distrib]
  obtain ⟨e, p, h⟩ := flat ρ _ eq
  exact ⟨in_space _, e, p, h.trans (log_half n)⟩

/-- **One antisymmetric qutrit pair.** For every normalized ket in the single-pair space,
Alice's marginal has spectrum $(1/2,1/2,0)$, in some order, purity $1/2$ and entropy $\ln 2$.

Source: F. Yura, J. Phys. A 36 (2003), no. 15, L237–L242,
[DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, (1)–(2), pp. 1–2](https://arxiv.org/pdf/quant-ph/0302163v1#page=1).
Yura credits the one-pair entanglement of formation to Vidal, Dür and Cirac [5]
(as attributed, not read; p. 2). The spectral description is derived here. -/
public theorem single_pair (ψ : Ket ((Fin 1 → Fin 3) × (Fin 1 → Fin 3)))
    (h : ψ.vec ∈ antisymmetricSpace 1) : let ρ := (MState.pure ψ).traceRight
    (∃ k, ∀ i, (ρ.spectrum i : ℝ) = if i = k then 0 else 1 / 2) ∧
    (ρ.purity : ℝ) = 1 / 2 ∧ Sᵥₙ ρ = Real.log 2 := by
  obtain ⟨z, rfl⟩ := (mem_iff_encoded ψ).mp h
  let e : R 1 ≃ Q := Equiv.funUnique (Fin 1) Q
  let q := z.relabel e.symm
  have prod : Ket.piProd (fun _ : Fin 1 ↦ q) = z := by
    apply Ket.ext; intro w; rw [Ket.piProd_apply, Fin.prod_univ_one]
    change z (e.symm (e w)) = z w; rw [e.symm_apply_apply]
  obtain ⟨_, sp, p, ent⟩ := product_attains (fun _ : Fin 1 ↦ q)
  simp only [prod, pow_one, Nat.cast_one, one_mul] at sp p ent
  refine ⟨?_, p, ent⟩
  let ρ := (MState.pure (encode z)).traceRight
  let Z := Finset.univ.filter fun i ↦ (ρ.spectrum i : ℝ) = 0
  have spec i : (ρ.spectrum i : ℝ) = if i ∈ Z then 0 else 1 / 2 := by
    by_cases hz : (ρ.spectrum i : ℝ) = 0
    · have hi : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      rw [ite_eq_left hi]; exact hz
    · have hi : i ∉ Z := fun hi ↦ hz (Finset.mem_filter.mp hi).2
      rw [ite_eq_right hi]; exact (sp i).resolve_left hz
  have mass := ρ.spectrum.normalized; change ∑ i, (ρ.spectrum i : ℝ) = 1 at mass
  simp_rw [spec] at mass
  have card : Zᶜ.card = 2 := by
    have eq : (∑ i, if i ∈ Z then (0 : ℝ) else 1 / 2) = (Zᶜ.card : ℝ) * (1 / 2) := by
      rw [← Finset.sum_add_sum_compl Z]
      have zsum : (∑ i ∈ Z, if i ∈ Z then (0 : ℝ) else 1 / 2) = 0 :=
        Finset.sum_eq_zero fun _ hi ↦ ite_eq_left hi
      rw [zsum, zero_add, Finset.sum_congr rfl (fun i hi ↦ ite_eq_right (Finset.mem_compl.mp hi)),
        Finset.sum_const, nsmul_eq_mul]
    rw [eq] at mass
    exact_mod_cast (show (Zᶜ.card : ℝ) = 2 by linarith)
  have zcard : Z.card = 1 := by
    have eq := Finset.card_add_card_compl Z
    change Z.card + Zᶜ.card = Fintype.card (R 1) at eq
    rw [card, show Fintype.card (R 1) = 3 by simp [R, W]] at eq; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp zcard
  exact ⟨k, fun i ↦ by simpa only [hk, Finset.mem_singleton] using spec i⟩

private lemma sym_avg (a : Q × Q) (f : Q × Q → ℂ) :
    ∑ b, P a b * f b = (f a + f a.swap) / 2 := by
  have eq (b : Q × Q) : a = b.swap ↔ a.swap = b := by
    cases a; cases b; simp [Prod.mk.injEq, and_comm]
  simp only [P, eq, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
/-- **Two logical sites.** For any pure ket $z$ on two logical qutrits, the physical
Alice marginal of its antisymmetric encoding has purity $(1+\operatorname{tr}\tau^2)/8$,
where $\tau$ is the first logical qutrit's marginal. Product inputs attain $1/4$.

Source: F. Yura, J. Phys. A 36 (2003), no. 15, L237–L242,
[DOI](https://doi.org/10.1088/0305-4470/36/15/104), read in
[quant-ph/0302163v1, Proposition 1 (5), p. 4](https://arxiv.org/pdf/quant-ph/0302163v1#page=4),
for the bound. The [purity expansion, pp. 6–7](https://arxiv.org/pdf/quant-ph/0302163v1#page=6)
contains the sitewise identity-plus-swap kernel in coordinates. The explicit two-site formula
in terms of logical purity is derived here. -/
public theorem two_site_purity (z : Ket (Fin 3 × Fin 3)) :
    ((MState.pure (encode (z.relabel (piFinTwoEquiv (fun _ ↦ Fin 3))))).traceRight.purity : ℝ) =
    (1 + ((MState.pure z).traceRight.purity : ℝ)) / 8 := by
  let e := piFinTwoEquiv (fun _ ↦ Q); let z' := z.relabel e
  let f : (Q × Q) × (Q × Q) → ℂ := fun (a, b) ↦ z.vec (a.1, b.1) * z.vec (a.2, b.2)
  let sites := (zz 2).trans (piFinTwoEquiv (fun _ ↦ Q × Q))
  let reps := e.prodCongr e
  let w := dbl z'.vec; let swapw := fun i ↦ dbl z.vec (twist (reps i))
  have entry (i j) : Proj 2 i j = P (sites i).1 (sites j).1 * P (sites i).2 (sites j).2 :=
    Fin.prod_univ_two _
  have avg a b : (∑ t : (Q × Q) × (Q × Q), P a t.1 * P b t.2 * f t) =
      (f (a, b) + f (a.swap, b)) / 2 := by
    rw [Fintype.sum_prod_type]
    have row (x : Q × Q) : (∑ y, P a x * P b y * f (x, y)) =
        P a x * ((f (x, b) + f (x, b.swap)) / 2) := by
      rw [← sym_avg b (fun y ↦ f (x, y)), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; ring
    simp_rw [row]
    rw [sym_avg a (fun x ↦ (f (x, b) + f (x, b.swap)) / 2)]
    dsimp [f]; ring
  have action : Proj 2 *ᵥ w = (1 / 2 : ℂ) • (w + swapw) := by
    funext i; change (∑ j, Proj 2 i j * w j) = _
    simp_rw [entry]
    change (∑ j, P (sites i).1 (sites j).1 * P (sites i).2 (sites j).2 * f (sites j)) = _
    rw [Equiv.sum_comp sites (fun j ↦ P (sites i).1 j.1 * P (sites i).2 j.2 * f j), avg]
    change (w i + swapw i) / 2 = (1 / 2 : ℂ) * (w i + swapw i); ring
  have trace : (star w ⬝ᵥ swapw).re = ((MState.pure z).traceRight.purity : ℝ) := by
    rw [swap_purity]; apply congrArg Complex.re
    exact Equiv.sum_comp reps (fun i ↦ star (dbl z.vec i) * dbl z.vec (twist i))
  rw [compressed_purity]; change (1 / 2 : ℝ) ^ 2 * (star w ⬝ᵥ (Proj 2 *ᵥ w)).re = _
  rw [action, dotProduct_smul, dotProduct_add, show star w ⬝ᵥ w = 1 from replica_unit z']
  simp [smul_eq_mul, Complex.mul_re, trace]; ring

end PhyslibExt.QuantumInfo.AntisymmetricQutritEntropy
