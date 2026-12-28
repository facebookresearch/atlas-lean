/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Model embeddability for symmetric group-based models

In a group-based model of sequence evolution the states are the elements of a finite additive
abelian group $G$, and a labeling $L : G \to \mathcal L$ says which entries of the rate and
transition matrices are tied together: a rate matrix has entries $Q_{g,h} = \psi(h - g)$ and a
transition matrix entries $P_{g,h} = f(h - g)$, with $\psi$ and $f$ constant on the classes of
$L$. A transition matrix is model embeddable when it is the matrix exponential of a rate matrix of
the same model.

This file defines the rate and probability functions of a labeled model (`IsRateFunction`,
`IsMarkovFunction`), whose matrices are the transposes of their circulant matrices
(`Matrix.circulant`), model embeddability (`IsEmbeddable`), the discrete Fourier transform matrix
of an identification of $G$ with its character group (`fourierMatrix`) and the compatibility of a
labeling with it (`IsCompatible`). A symmetric labeling, $L(-g) = L(g)$ for every $g$, is an even
function (`Function.Even`). The theorem `isEmbeddable_iff` characterizes model embeddability by
the eigenvalues of the transition matrix, the Fourier transform of $f$; it also shows that a
compatible labeling gives no other element the label of $0$, and works out the two-state example.

## References

* [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for symmetric
  group-based models*][ardiyansyah2021model]
-/

public section

namespace MathlibExt.LinearAlgebra.GroupBasedModel

open Matrix NormedSpace ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {𝓛 : Type*}

/-- **Rate functions of a labeled group-based model.** Let $G$ be a finite additive abelian group
and $L : G \to \mathcal L$ a labeling of its elements. A function $\psi : G \to \mathbb R$ is a
rate function for $(G, L)$ when $\sum_{g \in G} \psi(g) = 0$, $\psi(g) \ge 0$ for every
$g \ne 0$, and $\psi(g) = \psi(h)$ whenever $L(g) = L(h)$. The transpose of its circulant
matrix, with entries $Q_{g,h} = \psi(h - g)$, is a $(G, L)$-rate matrix.

Source: [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for
symmetric group-based models* (Section 2, after Definition 1)][ardiyansyah2021model]. -/
def IsRateFunction (L : G → 𝓛) (ψ : G → ℝ) : Prop :=
  ∑ g, ψ g = 0 ∧ (∀ g, g ≠ 0 → 0 ≤ ψ g) ∧ ∀ g h, L g = L h → ψ g = ψ h

/-- **Probability functions of a labeled group-based model.** Let $G$ be a finite additive
abelian group and $L : G \to \mathcal L$ a labeling of its elements. A function
$f : G \to \mathbb R$ is a probability function for $(G, L)$ when $\sum_{g \in G} f(g) = 1$,
$f(g) \ge 0$ for every $g$, and $f(g) = f(h)$ whenever $L(g) = L(h)$. When $L$ is symmetric,
$L(-g) = L(g)$ for every $g$, the transpose of the circulant matrix of such an $f$, with entries
$P_{g,h} = f(h - g)$, is a $(G, L)$-Markov matrix.

Source: [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for
symmetric group-based models* (Section 2, after Definition 1)][ardiyansyah2021model]. -/
def IsMarkovFunction (L : G → 𝓛) (f : G → ℝ) : Prop :=
  ∑ g, f g = 1 ∧ (∀ g, 0 ≤ f g) ∧ ∀ g h, L g = L h → f g = f h

/-- **Model embeddability.** Let $G$ be a finite additive abelian group and
$L : G \to \mathcal L$ a labeling of its elements. A real $G \times G$ matrix $P$ is
$(G, L)$-embeddable when $P = e^Q$, the matrix exponential, for some $(G, L)$-rate matrix $Q$:
the transpose of the circulant matrix of a function $\psi : G \to \mathbb R$, with entries
$Q_{g,h} = \psi(h - g)$, where $\sum_{g \in G} \psi(g) = 0$, $\psi(g) \ge 0$ for every
$g \ne 0$, and $\psi(g) = \psi(h)$ whenever $L(g) = L(h)$.

Source: [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for
symmetric group-based models* (Section 1, the paragraph on model embeddability; Section 4, the
proof of Theorem 1)][ardiyansyah2021model]. -/
def IsEmbeddable (L : G → 𝓛) (P : Matrix G G ℝ) : Prop :=
  ∃ ψ, IsRateFunction L ψ ∧ P = exp (Matrix.circulant ψ)ᵀ

/-- **The discrete Fourier transform matrix.** Let $G$ be a finite additive abelian group and
$g \mapsto \hat g$ an isomorphism from $G$ to its group of characters, the homomorphisms from $G$
to the multiplicative group of nonzero complex numbers. The discrete Fourier transform matrix is
the complex $G \times G$ matrix $K$ with entries $K_{g,h} = \hat g(h)$.

Source: [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for
symmetric group-based models* (Section 2: characters and the isomorphism $g \mapsto \hat g$
before Lemma 1, the matrix $K$ after Lemma 2)][ardiyansyah2021model]. -/
def fourierMatrix (χ : G ≃+ AddChar G ℂ) : Matrix G G ℂ :=
  Matrix.of fun g h => χ g h

/-- **Compatible labelings.** Let $G$ be a finite additive abelian group, $g \mapsto \hat g$ an
isomorphism from $G$ to its group of complex characters, and $K$ the matrix with entries
$K_{g,h} = \hat g(h)$, with inverse $K^{-1}$. A labeling $L : G \to \mathcal L$ is
$G$-compatible when $K$ and $K^{-1}$ preserve its symmetries: for all $g, h \in G$ with
$L(g) = L(h)$ and every vector $x \in \mathbb C^{\mathcal L}$, the vector
$x_L = (x_{L(k)})_{k \in G}$ satisfies $(K x_L)_g = (K x_L)_h$ and
$(K^{-1} x_L)_g = (K^{-1} x_L)_h$.

Source: [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for
symmetric group-based models* (Definition 2)][ardiyansyah2021model]; the source states the
condition for the vector $x_L$ of indeterminates $x_{L(k)}$, while here it is asked for every
complex vector $x$. -/
def IsCompatible (χ : G ≃+ AddChar G ℂ) (L : G → 𝓛) : Prop :=
  ∀ g h, L g = L h → ∀ x : 𝓛 → ℂ,
    (fourierMatrix χ *ᵥ (x ∘ L)) g = (fourierMatrix χ *ᵥ (x ∘ L)) h ∧
      ((fourierMatrix χ)⁻¹ *ᵥ (x ∘ L)) g = ((fourierMatrix χ)⁻¹ *ᵥ (x ∘ L)) h

/-! ### Unfolding the definitions -/

omit [DecidableEq G] in
-- The conditions of `IsRateFunction`.
theorem isRateFunction_iff {L : G → 𝓛} {ψ : G → ℝ} :
    IsRateFunction L ψ ↔
      ∑ g, ψ g = 0 ∧ (∀ g, g ≠ 0 → 0 ≤ ψ g) ∧ ∀ g h, L g = L h → ψ g = ψ h := by
  rw [IsRateFunction]

omit [AddCommGroup G] [DecidableEq G] in
-- The conditions of `IsMarkovFunction`.
theorem isMarkovFunction_iff {L : G → 𝓛} {f : G → ℝ} :
    IsMarkovFunction L f ↔ ∑ g, f g = 1 ∧ (∀ g, 0 ≤ f g) ∧ ∀ g h, L g = L h → f g = f h := by
  rw [IsMarkovFunction]

-- The condition of `IsEmbeddable`.
theorem isEmbeddable_def {L : G → 𝓛} {P : Matrix G G ℝ} :
    IsEmbeddable L P ↔ ∃ ψ, IsRateFunction L ψ ∧ P = exp (Matrix.circulant ψ)ᵀ := by
  rw [IsEmbeddable]

omit [Fintype G] [DecidableEq G] in
-- The entries of `fourierMatrix`.
theorem fourierMatrix_apply (χ : G ≃+ AddChar G ℂ) (g h : G) : fourierMatrix χ g h = χ g h := by
  rw [fourierMatrix, Matrix.of_apply]

-- The condition of `IsCompatible`.
theorem isCompatible_iff {χ : G ≃+ AddChar G ℂ} {L : G → 𝓛} :
    IsCompatible χ L ↔ ∀ g h, L g = L h → ∀ x : 𝓛 → ℂ,
      (fourierMatrix χ *ᵥ (x ∘ L)) g = (fourierMatrix χ *ᵥ (x ∘ L)) h ∧
        ((fourierMatrix χ)⁻¹ *ᵥ (x ∘ L)) g = ((fourierMatrix χ)⁻¹ *ᵥ (x ∘ L)) h := by
  rw [IsCompatible]

omit [DecidableEq G] in
-- A rate function is a function whose transposed circulant matrix is a rate matrix
-- (`ProbabilityTheory.IsRateMatrix`) and which is constant on the classes of `L`.
theorem isRateFunction_iff_isRateMatrix {L : G → 𝓛} {ψ : G → ℝ} :
    IsRateFunction L ψ ↔
      ProbabilityTheory.IsRateMatrix (Matrix.circulant ψ)ᵀ ∧ ∀ g h, L g = L h → ψ g = ψ h := by
  rw [isRateFunction_iff]
  constructor
  · rintro ⟨hs, hn, hl⟩
    refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, hl⟩
    · rw [Matrix.transpose_apply, Matrix.circulant_apply]
      exact hn _ (sub_ne_zero.mpr hij.symm)
    · simp only [Matrix.transpose_apply, Matrix.circulant_apply]
      rw [← hs]
      exact Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ => rfl
  · rintro ⟨⟨hn, hs⟩, hl⟩
    refine ⟨?_, fun g hg => ?_, hl⟩
    · simpa [Matrix.transpose_apply, Matrix.circulant_apply] using hs 0
    · simpa [Matrix.transpose_apply, Matrix.circulant_apply] using @hn 0 g (Ne.symm hg)

/-! ### The characters diagonalize the transposed circulant matrices -/

section Fourier

variable (χ : G ≃+ AddChar G ℂ)

/-- Orthogonality of the characters: $K \cdot K^* = |G| \cdot 1$. -/
private theorem fourierMatrix_mul_conjTranspose :
    fourierMatrix χ * ((Fintype.card G : ℂ)⁻¹ • (fourierMatrix χ)ᴴ) = 1 := by
  ext x y
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hxy : ∀ h, χ x h * conj (χ y h) = χ (x - y) h := fun h => by
    rw [map_sub, AddChar.sub_apply, AddChar.map_neg_eq_conj]
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, fourierMatrix, Matrix.of_apply, Complex.star_def, hxy,
    AddChar.sum_eq_ite, EmbeddingLike.map_eq_zero_iff, sub_eq_zero, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [hc]

private theorem isUnit_det_fourierMatrix : IsUnit (fourierMatrix χ).det :=
  Matrix.isUnit_det_of_right_inverse (fourierMatrix_mul_conjTranspose χ)

-- The entries of the inverse of `fourierMatrix`: `|G|⁻¹` times the conjugates of the transposed
-- entries.
theorem fourierMatrix_inv_apply (y g : G) :
    (fourierMatrix χ)⁻¹ y g = (Fintype.card G : ℂ)⁻¹ * conj (χ g y) := by
  rw [Matrix.inv_eq_right_inv (fourierMatrix_mul_conjTranspose χ)]
  rfl

/-- `K⁻¹` undoes `K` on vectors, on either side. -/
private theorem fourierMatrix_inv_mulVec_cancel (a : G → ℂ) :
    (fourierMatrix χ)⁻¹ *ᵥ (fourierMatrix χ *ᵥ a) = a ∧
      fourierMatrix χ *ᵥ ((fourierMatrix χ)⁻¹ *ᵥ a) = a := by
  have h := isUnit_det_fourierMatrix χ
  simp only [mulVec_mulVec, nonsing_inv_mul _ h, mul_nonsing_inv _ h, one_mulVec, and_self]

/-- The columns of `Kᵀ` are the characters, eigenvectors of every transposed circulant matrix. -/
private theorem transpose_circulant_mul_transpose (a : G → ℂ) :
    (Matrix.circulant a)ᵀ * (fourierMatrix χ)ᵀ =
      (fourierMatrix χ)ᵀ * diagonal (fourierMatrix χ *ᵥ a) := by
  ext x g
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [Matrix.circulant_apply, fourierMatrix, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun h => ?_
  rw [Equiv.subRight_apply, show χ g h = χ g (h - x) * χ g x by
    rw [← AddChar.map_add_eq_mul, sub_add_cancel]]
  ring

private theorem transpose_circulant_eq_conj (a : G → ℂ) :
    (Matrix.circulant a)ᵀ =
      (fourierMatrix χ)ᵀ * diagonal (fourierMatrix χ *ᵥ a) * ((fourierMatrix χ)ᵀ)⁻¹ := by
  rw [← transpose_circulant_mul_transpose,
    Matrix.mul_nonsing_inv_cancel_right _ _
      (Matrix.isUnit_det_transpose _ (isUnit_det_fourierMatrix χ))]

private theorem exp_transpose_circulant (a : G → ℂ) :
    exp (Matrix.circulant a)ᵀ = (fourierMatrix χ)ᵀ *
      diagonal (fun g => Complex.exp ((fourierMatrix χ *ᵥ a) g)) * ((fourierMatrix χ)ᵀ)⁻¹ := by
  rw [transpose_circulant_eq_conj χ a,
    Matrix.exp_conj _ _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_transpose _ (isUnit_det_fourierMatrix χ))),
    Matrix.exp_diagonal, Pi.exp_def, Complex.exp_eq_exp_ℂ]

private theorem eq_of_conj_eq {a b : G → ℂ}
    (h : (fourierMatrix χ)ᵀ * diagonal a * ((fourierMatrix χ)ᵀ)⁻¹ =
      (fourierMatrix χ)ᵀ * diagonal b * ((fourierMatrix χ)ᵀ)⁻¹) : a = b := by
  have hu := Matrix.isUnit_det_transpose _ (isUnit_det_fourierMatrix χ)
  have h₁ : (fourierMatrix χ)ᵀ * diagonal a = (fourierMatrix χ)ᵀ * diagonal b := by
    have := congrArg (· * (fourierMatrix χ)ᵀ) h
    simpa only [Matrix.nonsing_inv_mul_cancel_right _ _ hu] using this
  have h₂ : diagonal a = diagonal b := by
    have := congrArg (((fourierMatrix χ)ᵀ)⁻¹ * ·) h₁
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hu] using this
  exact Matrix.diagonal_injective h₂

omit [AddCommGroup G] in
set_option backward.isDefEq.respectTransparency false in
private theorem map_exp_ofReal (A : Matrix G G ℝ) :
    (exp A).map Complex.ofReal = exp (A.map Complex.ofReal) := by
  open scoped Norms.Operator in
  exact NormedSpace.map_exp (Complex.ofRealHom.mapMatrix : Matrix G G ℝ →+* Matrix G G ℂ)
    (continuous_id.matrix_map Complex.continuous_ofReal) A

omit [Fintype G] [DecidableEq G] in
private theorem map_transpose_circulant (a : G → ℝ) :
    ((Matrix.circulant a)ᵀ).map Complex.ofReal = (Matrix.circulant fun g => (a g : ℂ))ᵀ := by
  rw [Matrix.transpose_map, Matrix.map_circulant]

omit [DecidableEq G] in
/-- The Fourier transform of a real function `a` with `a (-h) = a h` is real. -/
private theorem conj_mulVec_ofReal {a : G → ℝ} (ha : ∀ h, a (-h) = a h) (g : G) :
    conj ((fourierMatrix χ *ᵥ fun h => (a h : ℂ)) g) =
      (fourierMatrix χ *ᵥ fun h => (a h : ℂ)) g := by
  simp only [Matrix.mulVec, dotProduct, fourierMatrix, Matrix.of_apply, map_sum, map_mul,
    Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun h => by simp [ha]

/-- The inverse Fourier transform of a real function `μ` with `μ (-g) = μ g` is real. -/
private theorem conj_inv_mulVec {μ : G → ℝ} (hμ : ∀ g, μ (-g) = μ g) (y : G) :
    conj (((fourierMatrix χ)⁻¹ *ᵥ fun g => (μ g : ℂ)) y) =
      ((fourierMatrix χ)⁻¹ *ᵥ fun g => (μ g : ℂ)) y := by
  simp only [Matrix.mulVec, dotProduct, fourierMatrix_inv_apply, map_sum, map_mul, map_inv₀,
    map_natCast, Complex.conj_conj, Complex.conj_ofReal]
  exact Fintype.sum_equiv (Equiv.neg G) _ _ fun g => by
    simp [hμ, map_neg, AddChar.neg_apply, AddChar.map_neg_eq_conj]

private theorem re_inv_mulVec (μ : G → ℝ) (y : G) :
    (((fourierMatrix χ)⁻¹ *ᵥ fun g => (μ g : ℂ)) y).re =
      (Fintype.card G : ℝ)⁻¹ * ∑ g, (χ g y).re * μ g := by
  simp only [Matrix.mulVec, dotProduct, fourierMatrix_inv_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [show ((Fintype.card G : ℂ))⁻¹ = (((Fintype.card G : ℝ))⁻¹ : ℝ) by push_cast; rfl,
    mul_assoc, Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.conj_re]

omit [Fintype G] [DecidableEq G] in
/-- The characters `χ h` evaluated at a fixed `g` form the character `χ (α g)`. -/
private theorem exists_transpose [Finite G] :
    ∃ α : G ≃ G, α 0 = 0 ∧ ∀ g h, χ (α g) h = χ h g := by
  let φ : G → AddChar G ℂ := fun g =>
    { toFun := fun h => χ h g
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by simp }
  have hφ : ∀ g h, φ g h = χ h g := fun g h => rfl
  have hinj : Function.Injective fun g => χ.symm (φ g) := by
    intro g g' hgg
    have h₁ : φ g = φ g' := χ.symm.injective hgg
    have h₂ : ∀ ψ : AddChar G ℂ, ψ (g - g') = 1 := by
      intro ψ
      obtain ⟨h, rfl⟩ := χ.surjective ψ
      have := congrArg (fun φ' : AddChar G ℂ => φ' h) h₁
      simp only [hφ] at this
      rw [AddChar.map_sub_eq_div, this]
      exact div_self ((χ h).val_isUnit _).ne_zero
    exact sub_eq_zero.mp (AddChar.forall_apply_eq_zero.mp h₂)
  let α : G ≃ G := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨α, ?_, fun g h => ?_⟩
  · apply χ.injective
    rw [map_zero χ]
    ext h
    change χ (χ.symm (φ 0)) h = _
    rw [AddEquiv.apply_symm_apply, hφ, AddChar.map_zero_eq_one, AddChar.zero_apply]
  · change χ (χ.symm (φ g)) h = _
    rw [AddEquiv.apply_symm_apply, hφ]

end Fourier

/-! ### The characterization -/

private theorem conditions_of_isEmbeddable (χ : G ≃+ AddChar G ℂ) {L : G → 𝓛}
    (hL : IsCompatible χ L) (hs : Function.Even L) {f eig : G → ℝ}
    (hf : IsMarkovFunction L f) (heig : ∀ g, (eig g : ℂ) = ∑ h, χ g h * f h)
    (hP : IsEmbeddable L (Matrix.circulant f)ᵀ) :
    eig 0 = 1 ∧ (∀ g, 0 < eig g) ∧ (∀ g h, L g = L h → eig g = eig h) ∧
      ∀ g, g ≠ 0 → 1 ≤ ∏ h, eig h ^ (fourierMatrix χ g h).re := by
  obtain ⟨ψ, ⟨hsum, hnn, hlab⟩, hPQ⟩ := hP
  have hψs : ∀ h, ψ (-h) = ψ h := fun h => hlab _ _ (hs h)
  have hmap := congrArg (Matrix.map · Complex.ofReal) hPQ
  simp only [map_exp_ofReal, map_transpose_circulant] at hmap
  rw [transpose_circulant_eq_conj χ, exp_transpose_circulant χ] at hmap
  have hT := eq_of_conj_eq χ hmap
  set ψ' := fourierMatrix χ *ᵥ fun h => (ψ h : ℂ) with hψ'
  have hreal : ∀ g, ψ' g = ((ψ' g).re : ℂ) :=
    fun g => (Complex.conj_eq_iff_re.mp (conj_mulVec_ofReal χ hψs g)).symm
  have heigexp : ∀ g, eig g = Real.exp (ψ' g).re := by
    intro g
    apply Complex.ofReal_injective
    rw [heig g, Complex.ofReal_exp, ← hreal g]
    exact congrFun hT g
  refine ⟨?_, fun g => ?_, fun g h hgh => ?_, fun g hg => ?_⟩
  · rw [heigexp, hψ']
    simp [Matrix.mulVec, dotProduct, fourierMatrix, hsum]
  · rw [heigexp]
    exact Real.exp_pos _
  · obtain ⟨x, hx⟩ := (Function.factorsThrough_iff fun k => (f k : ℂ)).mp
      fun ⦃a b⦄ hab => congrArg Complex.ofReal (hf.2.2 a b hab)
    apply Complex.ofReal_injective
    have h₁ := (hL g h hgh x).1
    rw [← hx] at h₁
    rw [heig, heig]
    exact h₁
  · obtain ⟨α, hα0, hα⟩ := exists_transpose χ
    obtain ⟨y, rfl⟩ := α.surjective g
    have hy : y ≠ 0 := by
      rintro rfl
      exact hg hα0
    -- the inverse transform of the transform of `ψ` is `ψ`
    have hinv := congrFun (fourierMatrix_inv_mulVec_cancel χ fun h => (ψ h : ℂ)).1 y
    have hre := congrArg Complex.re hinv
    rw [← hψ', show ψ' = fun h => ((ψ' h).re : ℂ) from funext hreal, re_inv_mulVec,
      Complex.ofReal_re] at hre
    have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    have hsum_nn : 0 ≤ ∑ h, (χ h y).re * (ψ' h).re := by
      have := hnn y hy
      rw [← hre] at this
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hcard)).mp this
    have hprod : ∏ h, eig h ^ (fourierMatrix χ (α y) h).re =
        Real.exp (∑ h, (χ h y).re * (ψ' h).re) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [heigexp h, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, fourierMatrix,
        Matrix.of_apply, hα, mul_comm]
    rw [hprod]
    exact Real.one_le_exp hsum_nn

private theorem isEmbeddable_of_conditions (χ : G ≃+ AddChar G ℂ) {L : G → 𝓛}
    (hL : IsCompatible χ L) (hs : Function.Even L) {f eig : G → ℝ}
    (heig : ∀ g, (eig g : ℂ) = ∑ h, χ g h * f h) (h0 : eig 0 = 1) (hpos : ∀ g, 0 < eig g)
    (hlab : ∀ g h, L g = L h → eig g = eig h)
    (hprod : ∀ g, g ≠ 0 → 1 ≤ ∏ h, eig h ^ (fourierMatrix χ g h).re) :
    IsEmbeddable L (Matrix.circulant f)ᵀ := by
  set μ : G → ℝ := fun g => Real.log (eig g) with hμdef
  have hμs : ∀ g, μ (-g) = μ g := fun g => by simp only [hμdef, hlab _ _ (hs g)]
  set ψc : G → ℂ := (fourierMatrix χ)⁻¹ *ᵥ fun g => (μ g : ℂ) with hψcdef
  have hψc : ∀ y, ((ψc y).re : ℂ) = ψc y := fun y => Complex.conj_eq_iff_re.mp
    (conj_inv_mulVec χ hμs y)
  set ψ : G → ℝ := fun y => (ψc y).re with hψdef
  have hψψc : (fun y => (ψ y : ℂ)) = ψc := funext hψc
  have hTψ : (fourierMatrix χ *ᵥ fun y => (ψ y : ℂ)) = fun g => (μ g : ℂ) := by
    rw [hψψc, hψcdef, (fourierMatrix_inv_mulVec_cancel χ _).2]
  obtain ⟨α, hα0, hα⟩ := exists_transpose χ
  refine ⟨ψ, ⟨?_, fun y hy => ?_, fun y y' hyy => ?_⟩, ?_⟩
  · -- the sum of `ψ` is the transform at `0`, the logarithm of `eig 0 = 1`
    have h₁ := congrArg Complex.re (congrFun hTψ 0)
    simpa [Matrix.mulVec, dotProduct, fourierMatrix, hμdef, h0] using h₁
  · -- `ψ y ≥ 0` is the inequality at `α y`
    have hαy : α y ≠ 0 := by
      intro h
      exact hy (α.injective (h.trans hα0.symm))
    have h₁ := hprod (α y) hαy
    have h₂ : ∏ h, eig h ^ (fourierMatrix χ (α y) h).re = Real.exp (∑ h, (χ h y).re * μ h) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [Real.rpow_def_of_pos (hpos h), fourierMatrix, Matrix.of_apply, hα, mul_comm]
    rw [h₂] at h₁
    have h₃ : 0 ≤ ∑ h, (χ h y).re * μ h :=
      Real.exp_le_exp.mp (by rwa [Real.exp_zero])
    change 0 ≤ (ψc y).re
    rw [hψcdef, re_inv_mulVec]
    have hcard : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact mul_nonneg (inv_nonneg.mpr hcard.le) h₃
  · -- `ψ` is constant on labels: compatibility of the inverse transform
    obtain ⟨x, hx⟩ := (Function.factorsThrough_iff fun g => (μ g : ℂ)).mp
      fun ⦃a b⦄ hab => by simp only [hμdef, hlab a b hab]
    have h₁ := (hL y y' hyy x).2
    rw [← hx] at h₁
    change (ψc y).re = (ψc y').re
    rw [hψcdef, h₁]
  · -- both sides have the same transform
    apply Matrix.map_injective Complex.ofReal_injective
    simp only [map_exp_ofReal, map_transpose_circulant]
    rw [transpose_circulant_eq_conj χ, exp_transpose_circulant χ, hTψ]
    congr 3
    funext g
    rw [← Complex.ofReal_exp, hμdef, Real.exp_log (hpos g), heig g]
    rfl

private theorem label_ne_label_zero (χ : G ≃+ AddChar G ℂ) {L : G → 𝓛} (hL : IsCompatible χ L)
    {g : G} (hg : g ≠ 0) : L g ≠ L 0 := by
  classical
  intro hg0
  apply hg
  have htriv : ∀ k, χ g k = 1 := by
    intro k
    have h := (hL g 0 hg0 fun ℓ => if ℓ = L k then 1 else 0).1
    simp only [Matrix.mulVec, dotProduct, fourierMatrix, Matrix.of_apply, Function.comp_apply,
      map_zero, AddChar.zero_apply, mul_ite, mul_one, mul_zero] at h
    rw [← Finset.sum_filter, ← Finset.sum_filter] at h
    have hre := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.one_re] at hre
    have hle : ∀ k' ∈ Finset.univ.filter (fun k' => L k' = L k), 0 ≤ 1 - (χ g k').re := by
      intro k' _
      have := Complex.re_le_norm (χ g k')
      rw [AddChar.norm_apply] at this
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hle).mp (by
      rw [Finset.sum_sub_distrib, hre]
      simp)
    have hk := hzero k (by simp)
    have hre1 : (χ g k).re = 1 := by linarith
    have hnorm : Complex.normSq (χ g k) = 1 := by
      rw [Complex.normSq_eq_norm_sq, AddChar.norm_apply, one_pow]
    rw [Complex.normSq_apply, hre1] at hnorm
    have him : (χ g k).im = 0 := by nlinarith
    exact Complex.ext hre1 him
  apply χ.injective
  ext k
  rw [htriv, map_zero, AddChar.zero_apply]

private theorem cfn_isEmbeddable_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsEmbeddable (id : ZMod 2 → ZMod 2) !![a, b; b, a] ↔ 0 < a - b ∧ a - b ≤ 1 := by
  let χ : ZMod 2 ≃+ AddChar (ZMod 2) ℂ := AddChar.zmodAddEquiv
  have hsum : ∀ {β : Type} [AddCommMonoid β] (F : ZMod 2 → β), ∑ x, F x = F 0 + F 1 :=
    fun F => Fin.sum_univ_two F
  have hprod2 : ∀ F : ZMod 2 → ℝ, ∏ x, F x = F 0 * F 1 := fun F => Fin.prod_univ_two F
  have hχ0 : ∀ k, χ 0 k = 1 := fun k => by rw [map_zero χ, AddChar.zero_apply]
  have hχ10 : χ 1 0 = 1 := AddChar.map_zero_eq_one _
  have hχ1 : χ 1 1 = -1 := by
    have hsq : χ 1 1 * χ 1 1 = 1 := by
      rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide,
        AddChar.map_zero_eq_one]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exfalso
      have h0 : χ 1 = 0 := by
        ext k
        rw [AddChar.zero_apply]
        fin_cases k
        · exact hχ10
        · exact h
      exact absurd (χ.injective (h0.trans (map_zero χ).symm)) (by decide)
    · exact h
  have hL : IsCompatible χ (id : ZMod 2 → ZMod 2) := by
    intro g h hgh x
    simp only [id] at hgh
    subst hgh
    exact ⟨rfl, rfl⟩
  have hs : Function.Even (id : ZMod 2 → ZMod 2) := by
    intro g
    fin_cases g <;> decide
  let f : ZMod 2 → ℝ := ![a, b]
  let eig : ZMod 2 → ℝ := ![1, a - b]
  have hf0 : f 0 = a := rfl
  have hf1 : f 1 = b := rfl
  have heig0 : eig 0 = 1 := rfl
  have heig1 : eig 1 = a - b := rfl
  have hmat : (!![a, b; b, a] : Matrix (ZMod 2) (ZMod 2) ℝ) = (Matrix.circulant f)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have heig : ∀ g, (eig g : ℂ) = ∑ h, χ g h * f h := by
    intro g
    rw [hsum]
    fin_cases g
    · change (eig 0 : ℂ) = χ 0 0 * (f 0 : ℂ) + χ 0 1 * (f 1 : ℂ)
      rw [heig0, hχ0, hχ0, hf0, hf1, one_mul, one_mul, ← Complex.ofReal_add, hab,
        Complex.ofReal_one]
    · change (eig 1 : ℂ) = χ 1 0 * (f 0 : ℂ) + χ 1 1 * (f 1 : ℂ)
      rw [heig1, hχ10, hχ1, hf0, hf1, Complex.ofReal_sub]
      ring
  have hf : IsMarkovFunction (id : ZMod 2 → ZMod 2) f := by
    refine ⟨?_, fun g => ?_, fun g h hgh => by rw [show g = h from hgh]⟩
    · rw [hsum, hf0, hf1, hab]
    · fin_cases g
      · exact ha
      · exact hb
  have hprodeq : ∏ h, eig h ^ (fourierMatrix χ 1 h).re = (a - b)⁻¹ := by
    rw [hprod2]
    change eig 0 ^ (χ 1 0).re * eig 1 ^ (χ 1 1).re = _
    rw [heig0, heig1, hχ10, hχ1, Complex.one_re, Complex.neg_re, Complex.one_re, Real.one_rpow,
      one_mul, Real.rpow_neg_one]
  rw [hmat]
  constructor
  · intro hP
    obtain ⟨-, hpos, -, hprod⟩ := conditions_of_isEmbeddable χ hL hs hf heig hP
    have h1 : 0 < a - b := heig1 ▸ hpos 1
    refine ⟨h1, ?_⟩
    have h2 := hprod 1 (by decide)
    rw [hprodeq] at h2
    exact (one_le_inv₀ h1).mp h2
  · rintro ⟨h1, h2⟩
    refine isEmbeddable_of_conditions χ hL hs heig heig0 (fun g => ?_)
      (fun g h hgh => by rw [show g = h from hgh]) fun g hg => ?_
    · fin_cases g
      · exact heig0 ▸ one_pos
      · exact heig1 ▸ h1
    · fin_cases g
      · exact absurd rfl hg
      · change 1 ≤ ∏ h, eig h ^ (fourierMatrix χ 1 h).re
        rw [hprodeq]
        exact (one_le_inv₀ h1).mpr h2

/-- **Eigenvalue characterization of model embeddability for symmetric group-based models.**
Let $G$ be a finite additive abelian group, $g \mapsto \hat g$ an isomorphism from $G$ to its
group of complex characters, and $K$ the discrete Fourier transform matrix, with entries
$K_{g,h} = \hat g(h)$ and inverse $K^{-1}$. Let $L : G \to \mathcal L$ be a $G$-compatible
labeling: whenever $L(g) = L(h)$, every vector $x \in \mathbb C^{\mathcal L}$ gives a vector
$x_L = (x_{L(k)})_{k \in G}$ with $(K x_L)_g = (K x_L)_h$ and $(K^{-1} x_L)_g = (K^{-1} x_L)_h$.
Call a real $G \times G$ matrix $P$ $(G, L)$-embeddable when $P = e^Q$, the matrix exponential,
for a $(G, L)$-rate matrix $Q$: the transpose of the circulant matrix of a function
$\psi : G \to \mathbb R$, with entries $Q_{g,h} = \psi(h - g)$, where $\sum_{g} \psi(g) = 0$,
$\psi(g) \ge 0$ for $g \ne 0$, and $\psi(g) = \psi(h)$ whenever $L(g) = L(h)$. Then:

1. Suppose that $L$ is symmetric, $L(-g) = L(g)$ for every $g$. Let $f : G \to \mathbb R$ be a
   probability function constant on the classes of $L$: $\sum_g f(g) = 1$, $f(g) \ge 0$ for
   every $g$, and $f(g) = f(h)$ whenever $L(g) = L(h)$; let $P$ be the $(G, L)$-Markov matrix
   with entries $P_{g,h} = f(h - g)$, the transpose of the circulant matrix of $f$. The Fourier
   transform of $f$ is real: there is $\lambda \in \mathbb R^G$ with
   $\lambda_g = \sum_{h \in G} \hat g(h) f(h)$ for every $g$ (the source's vector of eigenvalues
   of $P$). For this $\lambda$, $P$ is $(G, L)$-embeddable if and
   only if $\lambda_0 = 1$, $\lambda_g > 0$ for every $g$, $\lambda_g = \lambda_h$ whenever
   $L(g) = L(h)$, and $\prod_{h \in G} \lambda_h^{\operatorname{Re}(K_{g,h})} \ge 1$ for every
   $g \ne 0$, where the powers are real powers of positive numbers.
2. No element $g \ne 0$ has the label of $0$: $L(g) \ne L(0)$.
3. For the two-element group $\mathbb Z_2$ with the labeling $L(g) = g$ and reals $a, b \ge 0$
   with $a + b = 1$, the matrix $\begin{pmatrix} a & b \\ b & a \end{pmatrix}$ is
   $(\mathbb Z_2, L)$-embeddable if and only if $0 < a - b \le 1$.

The source takes $K$ to be symmetric (Section 2, after Lemma 2); the statement here, for every
isomorphism $g \mapsto \hat g$, is derived here.

Source: [M. Ardiyansyah, D. Kosta, K. Kubjas, *The model-specific Markov embedding problem for
symmetric group-based models* (Lemma 2; Theorem 1, with Lemma 4 for the eigenvalue vector;
Lemma 5; Example 4)][ardiyansyah2021model]. -/
theorem isEmbeddable_iff (χ : G ≃+ AddChar G ℂ) {L : G → 𝓛} (hL : IsCompatible χ L) :
    (Function.Even L → ∀ f : G → ℝ, IsMarkovFunction L f →
      (∃ eig : G → ℝ, ∀ g, (eig g : ℂ) = ∑ h, χ g h * f h) ∧
        ∀ eig : G → ℝ, (∀ g, (eig g : ℂ) = ∑ h, χ g h * f h) →
          (IsEmbeddable L (Matrix.circulant f)ᵀ ↔
            eig 0 = 1 ∧ (∀ g, 0 < eig g) ∧ (∀ g h, L g = L h → eig g = eig h) ∧
              ∀ g, g ≠ 0 → 1 ≤ ∏ h, eig h ^ (fourierMatrix χ g h).re)) ∧
    (∀ g, g ≠ 0 → L g ≠ L 0) ∧
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (IsEmbeddable (id : ZMod 2 → ZMod 2) !![a, b; b, a] ↔ 0 < a - b ∧ a - b ≤ 1) := by
  refine ⟨fun hs f hf => ⟨?_, fun eig heig => ⟨conditions_of_isEmbeddable χ hL hs hf heig,
    fun ⟨h0, hpos, hlab, hprod⟩ => isEmbeddable_of_conditions χ hL hs heig h0 hpos hlab hprod⟩⟩,
    fun g hg => label_ne_label_zero χ hL hg, fun a b ha hb hab => cfn_isEmbeddable_iff ha hb hab⟩
  have hfs : ∀ h, f (-h) = f h := fun h => hf.2.2 _ _ (hs h)
  exact ⟨fun g => ((fourierMatrix χ *ᵥ fun h => (f h : ℂ)) g).re,
    fun g => Complex.conj_eq_iff_re.mp (conj_mulVec_ofReal χ hfs g)⟩

end MathlibExt.LinearAlgebra.GroupBasedModel
