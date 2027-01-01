/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kitaev's geometric lemma

Two Hermitian matrices $A$ and $B$ on $\mathbb{C}^\iota$ each have a spectral gap $v$ above
their kernels, in the quadratic-form sense: $\langle x, A x\rangle \ge v\|x\|^2$ for $x$
orthogonal to $\ker A$, and likewise for $B$. If the kernels meet at an angle $\theta > 0$,
quantified by $|\langle a, b\rangle| \le \cos\theta\,\|a\|\|b\|$ for $a \in \ker A$,
$b \in \ker B$, then $A + B \ge v(1 - \cos\theta) = 2v\sin^2(\theta/2)$. This is the step of
Kitaev's proof that the local Hamiltonian problem is QMA-hard that bounds the ground energy of
the Feynman-Kitaev Hamiltonian on no-instances.

Vectors are functions $\iota \to \mathbb{C}$, the inner product is
$\langle x, y\rangle = \bar{x} \cdot y$ and the squared norm is the real part of
$\langle x, x\rangle$. The kernel decomposition goes through Euclidean space, whose orthogonal
projections exist in finite dimension.

* `kitaev_geometric_lemma_min` allows different gaps $v_A$ and $v_B$ and concludes with
  $\min(v_A, v_B)$.
* `kitaev_geometric_lemma` is the case of one common gap.

## References

* A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*, American
  Mathematical Society, 2002, Lemma 14.4.
* D. Aharonov and T. Naveh, *Quantum NP: a survey*, arXiv:quant-ph/0210077.
-/

@[expose] public section

open Matrix

namespace Cslib.Complexity.Classes.QMA

set_option autoImplicit false

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

-- Two subspaces at angle bound `c`: the squared distances of `x` to them add up to at
-- least `(1 - c) ‖x‖²`.
private lemma sq_norm_le_of_decomp (K L : Submodule ℂ E) {c : ℝ} (hc : 0 ≤ c)
    (hang : ∀ a ∈ K, ∀ b ∈ L, ‖inner ℂ a b‖ ≤ c * ‖a‖ * ‖b‖)
    {x a a' b b' : E} (ha : a ∈ K) (ha' : a' ∈ Kᗮ) (hb : b ∈ L) (hb' : b' ∈ Lᗮ)
    (hxa : x = a + a') (hxb : x = b + b') :
    (1 - c) * ‖x‖ ^ 2 ≤ ‖a'‖ ^ 2 + ‖b'‖ ^ 2 := by
  have haa' : inner ℂ a a' = 0 := Submodule.inner_right_of_mem_orthogonal ha ha'
  have hbb' : inner ℂ b b' = 0 := Submodule.inner_right_of_mem_orthogonal hb hb'
  have hpa : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖a'‖ ^ 2 := by
    rw [hxa, norm_add_sq (𝕜 := ℂ), haa']; simp
  have hpb : ‖x‖ ^ 2 = ‖b‖ ^ 2 + ‖b'‖ ^ 2 := by
    rw [hxb, norm_add_sq (𝕜 := ℂ), hbb']; simp
  have hxa' : RCLike.re (inner ℂ x a) = ‖a‖ ^ 2 := by
    have h : inner ℂ a' a = 0 := by rw [← inner_conj_symm, haa']; simp
    rw [hxa, inner_add_left, h, add_zero, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hxb' : RCLike.re (inner ℂ x b) = ‖b‖ ^ 2 := by
    have h : inner ℂ b' b = 0 := by rw [← inner_conj_symm, hbb']; simp
    rw [hxb, inner_add_left, h, add_zero, inner_self_eq_norm_sq_to_K]
    norm_cast
  set S := ‖a‖ ^ 2 + ‖b‖ ^ 2 with hS
  have hre : RCLike.re (inner ℂ x (a + b)) = S := by
    rw [inner_add_right, map_add, hxa', hxb']
  have hab : RCLike.re (inner ℂ a b) ≤ c * ‖a‖ * ‖b‖ :=
    (RCLike.re_le_norm _).trans (hang a ha b hb)
  have hsum : ‖a + b‖ ^ 2 ≤ (1 + c) * S := by
    rw [norm_add_sq (𝕜 := ℂ)]
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
  have hcs : S ≤ ‖x‖ * ‖a + b‖ := hre ▸ re_inner_le_norm x (a + b)
  have hS0 : 0 ≤ S := by positivity
  have hS2 : S ^ 2 ≤ ‖x‖ ^ 2 * ((1 + c) * S) := by
    calc S ^ 2 ≤ (‖x‖ * ‖a + b‖) ^ 2 := pow_le_pow_left₀ hS0 hcs 2
      _ = ‖x‖ ^ 2 * ‖a + b‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * ((1 + c) * S) := by gcongr
  have hSle : S ≤ (1 + c) * ‖x‖ ^ 2 := by
    by_contra hlt
    have hlt := not_le.mp hlt
    have hX : 0 ≤ (1 + c) * ‖x‖ ^ 2 := by positivity
    nlinarith
  linarith

end Abstract

section Matrix

variable {ι : Type*} [Fintype ι]

-- The kernel of a matrix, as a subspace of Euclidean space.
private noncomputable def kerE (A : Matrix ι ι ℂ) : Submodule ℂ (EuclideanSpace ℂ ι) :=
  (LinearMap.ker (Matrix.mulVecLin A)).comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap

private lemma mem_kerE {A : Matrix ι ι ℂ} {y : EuclideanSpace ℂ ι} :
    y ∈ kerE A ↔ A *ᵥ y.ofLp = 0 := by
  simp [kerE]

/-- **Euclidean norm of a coordinate vector.** For $x : \iota \to \mathbb{C}$, the squared norm
of $x$ in Euclidean space is the real part of $x^* x$.

Source: derived here. -/
lemma norm_toLp_sq (x : ι → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  simp

/-- **Euclidean inner product of coordinate vectors.** For $x, y : \iota \to \mathbb{C}$, the
inner product of $x$ and $y$ in Euclidean space is $x^* y$.

Source: derived here. -/
lemma inner_toLp (x y : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

-- The form of a Hermitian matrix ignores the kernel component.
private lemma form_add_of_mulVec_eq_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {a a' : ι → ℂ} (ha : A *ᵥ a = 0) :
    star (a + a') ⬝ᵥ (A *ᵥ (a + a')) = star a' ⬝ᵥ (A *ᵥ a') := by
  have h0 : star a ᵥ* A = 0 := by
    rw [← hA.eq, ← star_mulVec, ha, star_zero]
  rw [mulVec_add, ha, zero_add, star_add, add_dotProduct, dotProduct_mulVec, h0,
    zero_dotProduct, zero_add]

-- One matrix: its form dominates the gap times the squared distance to its kernel.
private lemma gap_of_decomp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {v : ℝ}
    (hgap : ∀ x : ι → ℂ, (∀ y, A *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      v * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    {a a' : EuclideanSpace ℂ ι} (ha : a ∈ kerE A) (ha' : a' ∈ (kerE A)ᗮ) :
    v * ‖a'‖ ^ 2 ≤ (star (a + a').ofLp ⬝ᵥ (A *ᵥ (a + a').ofLp)).re := by
  rw [WithLp.ofLp_add, form_add_of_mulVec_eq_zero hA (mem_kerE.mp ha)]
  have h := hgap a'.ofLp (fun y hy => by
    have hy' : WithLp.toLp 2 y ∈ kerE A := mem_kerE.mpr (by simpa using hy)
    have := (Submodule.mem_orthogonal _ _).mp ha' _ hy'
    rw [← inner_toLp]
    simpa using this)
  have hn := norm_toLp_sq a'.ofLp
  simp only [WithLp.toLp_ofLp] at hn
  rw [hn]
  exact h

/-- **Kitaev's geometric lemma, with two gaps.** Let $A$ and $B$ be Hermitian matrices whose
quadratic forms are at least $v_A \|x\|^2$, respectively $v_B \|x\|^2$, on the orthogonal
complements of their kernels, with $v_A, v_B \ge 0$. If every $a \in \ker A$ and
$b \in \ker B$ satisfy $|\langle a, b\rangle|^2 \le c^2 \|a\|^2 \|b\|^2$ for some $c \ge 0$,
then $\langle x, (A + B) x\rangle \ge \min(v_A, v_B)(1 - c)\|x\|^2$ for every $x$.

With $c = \cos\theta$ for the angle $\theta$ between the kernels, the bound is
$2 \min(v_A, v_B) \sin^2(\theta / 2)$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*
(Lemma 14.4); D. Aharonov and T. Naveh, *Quantum NP: a survey*, arXiv:quant-ph/0210077. -/
theorem kitaev_geometric_lemma_min {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {vA vB c : ℝ} (hvA : 0 ≤ vA) (hvB : 0 ≤ vB) (hc : 0 ≤ c)
    (hgapA : ∀ x : ι → ℂ, (∀ y, A *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      vA * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    (hgapB : ∀ x : ι → ℂ, (∀ y, B *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      vB * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re)
    (hang : ∀ a b : ι → ℂ, A *ᵥ a = 0 → B *ᵥ b = 0 →
      ‖star a ⬝ᵥ b‖ ^ 2 ≤ c ^ 2 * (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re)
    (x : ι → ℂ) :
    min vA vB * (1 - c) * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ ((A + B) *ᵥ x)).re := by
  set X : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  obtain ⟨a, ha, a', ha', hxa⟩ := (kerE A).exists_add_mem_mem_orthogonal X
  obtain ⟨b, hb, b', hb', hxb⟩ := (kerE B).exists_add_mem_mem_orthogonal X
  have hang' : ∀ a ∈ kerE A, ∀ b ∈ kerE B, ‖inner ℂ a b‖ ≤ c * ‖a‖ * ‖b‖ := by
    intro a ha b hb
    have h := hang a.ofLp b.ofLp (mem_kerE.mp ha) (mem_kerE.mp hb)
    have hna := norm_toLp_sq a.ofLp
    have hnb := norm_toLp_sq b.ofLp
    have hi := inner_toLp a.ofLp b.ofLp
    simp only [WithLp.toLp_ofLp] at hna hnb hi
    rw [← hna, ← hnb, ← hi] at h
    have h2 : ‖inner ℂ a b‖ ^ 2 ≤ (c * ‖a‖ * ‖b‖) ^ 2 := by
      rw [mul_pow, mul_pow]; exact h
    have h3 := abs_le_of_sq_le_sq h2 (by positivity)
    rwa [abs_of_nonneg (norm_nonneg _)] at h3
  have hgeo := sq_norm_le_of_decomp (kerE A) (kerE B) hc hang' ha ha' hb hb' hxa hxb
  have hgA := gap_of_decomp hA hgapA ha ha'
  have hgB := gap_of_decomp hB hgapB hb hb'
  rw [← hxa] at hgA
  rw [← hxb] at hgB
  have hX : ‖X‖ ^ 2 = (star x ⬝ᵥ x).re := norm_toLp_sq x
  simp only [X] at hgA hgB
  rw [hX] at hgeo
  rw [add_mulVec, dotProduct_add, Complex.add_re]
  have hm : 0 ≤ min vA vB := le_min hvA hvB
  calc min vA vB * (1 - c) * (star x ⬝ᵥ x).re
      = min vA vB * ((1 - c) * (star x ⬝ᵥ x).re) := by ring
    _ ≤ min vA vB * (‖a'‖ ^ 2 + ‖b'‖ ^ 2) := by gcongr
    _ ≤ vA * ‖a'‖ ^ 2 + vB * ‖b'‖ ^ 2 := by
        nlinarith [min_le_left vA vB, min_le_right vA vB, sq_nonneg ‖a'‖, sq_nonneg ‖b'‖]
    _ ≤ _ := add_le_add hgA hgB

/-- **Kitaev's geometric lemma.** Let $A$ and $B$ be Hermitian matrices whose quadratic forms
are at least $v \|x\|^2$ on the orthogonal complements of their kernels, with $v \ge 0$. If
every $a \in \ker A$ and $b \in \ker B$ satisfy
$|\langle a, b\rangle|^2 \le c^2 \|a\|^2 \|b\|^2$ for some $c \ge 0$, then
$\langle x, (A + B) x\rangle \ge v (1 - c)\|x\|^2$ for every $x$.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, *Classical and Quantum Computation*
(Lemma 14.4); D. Aharonov and T. Naveh, *Quantum NP: a survey*, arXiv:quant-ph/0210077. -/
theorem kitaev_geometric_lemma {A B : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {v c : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hgapA : ∀ x : ι → ℂ, (∀ y, A *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      v * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (A *ᵥ x)).re)
    (hgapB : ∀ x : ι → ℂ, (∀ y, B *ᵥ y = 0 → star y ⬝ᵥ x = 0) →
      v * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re)
    (hang : ∀ a b : ι → ℂ, A *ᵥ a = 0 → B *ᵥ b = 0 →
      ‖star a ⬝ᵥ b‖ ^ 2 ≤ c ^ 2 * (star a ⬝ᵥ a).re * (star b ⬝ᵥ b).re)
    (x : ι → ℂ) :
    v * (1 - c) * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ ((A + B) *ᵥ x)).re := by
  simpa using kitaev_geometric_lemma_min hA hB hv hv hc hgapA hgapB hang x

end Matrix

end Cslib.Complexity.Classes.QMA
