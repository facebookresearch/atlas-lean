/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumInfo.Channels
import MathlibExt.LinearAlgebra.Matrix.GramIsometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact heralded cloning of two pure states

## i. Overview

A source supplies $m$ copies of one of two known pure states, chosen with equal probabilities.
A joint instrument announces success or failure. The successful output must be exactly the
corresponding $n$-copy state, but the probability of success may differ between the inputs.
For $1\le m<n$ and overlap magnitude $s<1$, the maximum mean success is $(1-s^m)/(1-s^n)$.

## ii. Key results

* `HeraldedCloning.overlap_constraint` bounds the input overlap using the success probabilities,
  the target overlap, and the failure probabilities of an arbitrary finite Kraus instrument.
* `HeraldedCloning.optimal_cloning` proves the maximum and gives an attaining instrument with
  one successful Kraus map and equal success probabilities for the two inputs.

## iii. Table of contents

* A. Flagged instruments, tensor powers and exact success
* B. Overlap bound for arbitrary successful and failed branches
* C. Realization of two prescribed flagged vectors
* D. Equal-prior optimum for exact cloning

## iv. References

A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and Exact
Cloning*, Journal of Physics A: Mathematical and General 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in arXiv:quant-ph/9808018v1,
(2)–(13), p. 2, (17), p. 3, and (22)–(23), p. 4. They identify (22), the one-to-two case, as
the Duan–Guo limit [17]; that work was not consulted here. The equal-prior result for $m$ to $n$
copies is (23). The general two-state separation or discrimination tradeoffs are not claimed.
-/

@[expose] public section

noncomputable section

open Complex Real Finset WithLp
open scoped InnerProductSpace Matrix

namespace HeraldedCloning

local notation "E" => EuclideanSpace ℂ
variable {A B : Type*} [Fintype A] [Fintype B]

/-! ## A. Flagged instruments, tensor powers and exact success -/

/-- **Two-outcome quantum instrument.** Each reported flag, success or failure, may combine
arbitrarily many finite Kraus branches. The branch maps are complex-linear maps from the full
input space to the full output space. Completeness is written in inner products: summing the
branch overlaps for every $u,v$ gives their original overlap. This is the matrix identity
$\sum K_j^*K_j=I$ for the two families together. Neither flag is required to be projective or
to have just one Kraus map; the failure output is unconstrained.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, (2)–(6), p. 2](https://arxiv.org/pdf/quant-ph/9808018v1#page=2).
This finite Kraus-family instrument is defined here. -/
structure Instrument (A B : Type*) [Fintype A] [Fintype B] where
  /-- Number of Kraus labels carrying the success flag. -/
  g : ℕ
  /-- Number of Kraus labels carrying the failure flag. -/
  f : ℕ
  /-- Successful branch maps, with their amplitudes not normalized. -/
  good : Fin g → E A →ₗ[ℂ] E B
  /-- Failed branch maps, with their amplitudes not normalized. -/
  bad : Fin f → E A →ₗ[ℂ] E B
  /-- Preservation of inner products after adjoining the classical and Kraus labels. -/
  complete (u v : E A) : (∑ j, inner ℂ (good j u) (good j v)) +
    (∑ j, inner ℂ (bad j u) (bad j v)) = inner ℂ u v

/-- **Independent copies of a pure input.** The amplitude of a word of length $m$ is the
product of the $m$ single-system amplitudes. The result is a unit vector in the full tensor
power with its Euclidean inner product.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, before (23), p. 4](https://arxiv.org/pdf/quant-ph/9808018v1#page=4). -/
def copies (m : ℕ) (ψ : Ket A) : E (Fin m → A) := toLp 2 (fun x ↦ ∏ j, ψ (x j))

/-- Outer product of an amplitude vector with itself, of rank at most one. -/
private def dens (u : E B) : Matrix B B ℂ := Matrix.vecMulVec (fun i ↦ u i) (fun j ↦ star (u j))

/-- **Exact success with specified weight.** Forget the unresolved Kraus index inside the
success flag. Its unnormalized output on $u$ must equal $p|v\rangle\langle v|$. For unit inputs
and targets, $p$ is the flag probability. This definition does not constrain failure and makes
sense even for $p=0$, without dividing by the probability of an impossible event.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, (2)–(6), p. 2](https://arxiv.org/pdf/quant-ph/9808018v1#page=2).
The aggregate density-matrix criterion for success is defined here. -/
def Instrument.ExactOn (I : Instrument A B) (u : E A) (v : E B) (p : ℝ) : Prop :=
  (∑ j, Matrix.vecMulVec (fun i ↦ I.good j u i) (fun k ↦ star (I.good j u k))) =
    (p : ℂ) • Matrix.vecMulVec (fun i ↦ v i) (fun k ↦ star (v k))

/-- The same condition tested against rank-one output effects. -/
private def tests (I : Instrument A B) (u : E A) (v : E B) (p : ℝ) :=
  ∀ w : E B, (∑ j, ‖inner ℂ w (I.good j u)‖^2) = p * ‖inner ℂ w v‖^2

private lemma unitInner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {v : V} (hv : ‖v‖ = 1) : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num

private lemma ein {X : Type*} [Fintype X] (u v : E X) : inner ℂ u v = ∑ i, star (u i) * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [dotProduct, Pi.star_apply, mul_comm]

private lemma prod_inner (m : ℕ) (ψ φ : Ket A) :
    inner ℂ (copies m ψ) (copies m φ) = (Braket.dot ψ φ)^m := by
  rw [ein]; change (∑ x : Fin m → A, star (∏ j, ψ (x j)) * ∏ j, φ (x j)) = _
  simp only [star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : A) ↦ star (ψ i) * φ i)]
  simp [Braket.dot, Bra.eq_conj]

private lemma copies_norm (m : ℕ) (ψ : Ket A) : ‖copies m ψ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  change (∑ x : Fin m → A, ‖∏ j, ψ (x j)‖^2) = 1^2
  simp only [norm_prod, ← Finset.prod_pow, ← Fintype.prod_sum (fun (_ : Fin m) (i : A) ↦ ‖ψ i‖^2),
    show (∑ i : A, ‖ψ i‖^2) = 1 from ψ.normalized', Finset.prod_const_one, one_pow]

/-- **Overlap of tensor powers.** For $m$ copies the unit norm is unchanged, and the complex
inner product is the $m$th power of the original single-system overlap, before taking a modulus.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, (23), p. 4](https://arxiv.org/pdf/quant-ph/9808018v1#page=4).
-/
lemma copies_overlap (m : ℕ) (ψ φ : Ket A) : ‖copies m ψ‖ = 1 ∧
    inner ℂ (copies m ψ) (copies m φ) = (Braket.dot ψ φ)^m := by
  exact ⟨copies_norm .., prod_inner ..⟩

/-! ## B. Overlap bound for arbitrary successful and failed branches -/

-- Project a success vector off the target line. The total weight on the residual direction
-- vanishes, so each successful Kraus vector has zero residual separately.
private lemma collapse (I : Instrument A B) {u : E A} {v : E B} {p : ℝ}
    (hv : ‖v‖ = 1) (h : tests I u v p) (j : Fin I.g) :
    I.good j u = (inner ℂ v (I.good j u)) • v := by
  let a := inner ℂ v (I.good j u)
  let w := I.good j u - a • v
  have ho : inner ℂ v w = 0 := by
    simp only [w, a, inner_sub_right, inner_smul_right, unitInner hv, mul_one, sub_self]
  have ho' : inner ℂ w v = 0 := by rw [← inner_conj_symm, ho]; simp
  have hsum := h w
  rw [ho'] at hsum; simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hsum
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg ‖inner ℂ w (I.good i u)‖)).mp hsum j (mem_univ _)
  have hij : inner ℂ w (I.good j u) = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg (inner ℂ w (I.good j u))])
  apply sub_eq_zero.mp; change w = 0; apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  change inner ℂ w (I.good j u - a • v) = 0
  rw [inner_sub_right, hij, inner_smul_right, ho', mul_zero, sub_zero]

private lemma innerScore (w v : E B) :
    star (ofLp w) ⬝ᵥ (dens v *ᵥ ofLp w) = ((‖inner ℂ w v‖^2 : ℝ) : ℂ) := by
  rw [ein]; simp only [dens, Matrix.vecMulVec_mulVec, dotProduct_smul]
  change (star (ofLp w) ⬝ᵥ ofLp v) * (star (ofLp v) ⬝ᵥ ofLp w) = _
  have h : (star (ofLp v) ⬝ᵥ ofLp w) = (starRingEnd ℂ) (star (ofLp w) ⬝ᵥ ofLp v) := by
    simp [dotProduct, mul_comm]
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl

private lemma density_iff (I : Instrument A B) (u : E A) (v : E B) (p : ℝ) (hv : ‖v‖ = 1) :
    I.ExactOn u v p ↔ tests I u v p := by
  change (∑ j, dens (I.good j u)) = (p : ℂ) • dens v ↔ _
  constructor
  · intro he w
    have h := congrArg (fun M : Matrix B B ℂ ↦ star (ofLp w) ⬝ᵥ (M *ᵥ ofLp w)) he
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, innerScore, ← Complex.ofReal_sum, ← Complex.ofReal_mul] at h
    exact Complex.ofReal_injective h
  · intro he; have hh := he v; rw [unitInner hv, norm_one, one_pow, mul_one] at hh
    have line (j : Fin I.g) : dens (I.good j u) =
        ((‖inner ℂ v (I.good j u)‖^2 : ℝ) : ℂ) • dens v := by
      let t := inner ℂ v (I.good j u)
      have hz : I.good j u = t • v := collapse I hv he j
      change dens (I.good j u) = ((‖t‖^2 : ℝ) : ℂ) • dens v; rw [hz]; ext i k
      change (t*v i) * star (t*v k) = ((‖t‖^2 : ℝ) : ℂ) * (v i * star (v k))
      rw [star_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      change _ = (star t * t) * _; ring
    simp_rw [line]; rw [← Finset.sum_smul, ← Complex.ofReal_sum, hh]

private lemma successMass (I : Instrument A B) {u : E A} {v : E B} {p : ℝ}
    (hv : ‖v‖ = 1) (h : tests I u v p) : ∑ j, ‖I.good j u‖^2 = p := by
  have eq (i : Fin I.g) : ‖I.good i u‖ = ‖inner ℂ v (I.good i u)‖ := by
    conv_lhs => rw [collapse I hv h i, norm_smul, hv, mul_one]
  simp_rw [eq]; simpa only [unitInner hv, norm_one, one_pow, mul_one] using h v

private lemma failMass (I : Instrument A B) {u : E A} {v : E B} {p : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : tests I u v p) : ∑ j, ‖I.bad j u‖^2 = 1-p := by
  have hm := congrArg Complex.re (I.complete u u)
  simp only [Complex.add_re, Complex.re_sum, inner_self_eq_norm_sq_to_K] at hm
  change (∑ j, ((↑‖I.good j u‖ : ℂ)^2).re) + (∑ j, ((↑‖I.bad j u‖ : ℂ)^2).re) =
    ((↑‖u‖ : ℂ)^2).re at hm
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hm
  rw [successMass I hv h, hu] at hm; linarith

/-- **Weights of the two flags on an exact input.** If the successful density on a unit input
is $p$ times a unit target projector, the squared norms of the successful Kraus vectors sum
to $p$. Those of the failed Kraus vectors sum to $1-p$.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, (3)–(7), p. 2](https://arxiv.org/pdf/quant-ph/9808018v1#page=2). -/
lemma Instrument.flag_weights (I : Instrument A B) {u : E A} {v : E B} {p : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : I.ExactOn u v p) :
    (∑ j, ‖I.good j u‖^2) = p ∧ (∑ j, ‖I.bad j u‖^2) = 1-p := by
  have he := (density_iff I u v p hv).1 h
  exact ⟨successMass I hv he, failMass I hu hv he⟩

private lemma bounds (I : Instrument A B) {u v : E A} {a b : E B} {p q : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : tests I u a p) (h' : tests I v b q) :
    ‖inner ℂ u v‖ ≤ ‖inner ℂ a b‖ * (√p * √q) + √(1-p) * √(1-q) := by
  have hg (i : Fin I.g) : ‖inner ℂ (I.good i u) (I.good i v)‖ =
      ‖inner ℂ a b‖ * (‖inner ℂ a (I.good i u)‖ * ‖inner ℂ b (I.good i v)‖) := by
    conv_lhs => rw [collapse I ha h i]; arg 1; arg 3; rw [collapse I hb h' i]
    simp only [inner_smul_left, inner_smul_right, norm_mul, RCLike.norm_conj]; ring
  have h1 := h a; have h2 := h' b
  simp only [unitInner ha, unitInner hb, norm_one, one_pow, mul_one] at h1 h2
  calc
    _ = ‖(∑ i, inner ℂ (I.good i u) (I.good i v)) + ∑ i, inner ℂ (I.bad i u) (I.bad i v)‖ := by
      rw [I.complete]
    _ ≤ _ := norm_add_le ..
    _ ≤ (∑ i, ‖inner ℂ (I.good i u) (I.good i v)‖) + ∑ i, ‖inner ℂ (I.bad i u) (I.bad i v)‖ :=
      add_le_add (norm_sum_le ..) (norm_sum_le ..)
    _ ≤ _ := by
      simp_rw [hg, ← Finset.mul_sum]; apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [← h1, ← h2]; exact Real.sum_mul_le_sqrt_mul_sqrt ..
      · refine (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
        rw [← failMass I hu ha h, ← failMass I hv hb h']; exact Real.sum_mul_le_sqrt_mul_sqrt ..

/-- **Overlap constraint for a two-outcome instrument.** Suppose the successful outputs on
unit inputs $u,v$ are exactly the unit targets $a,b$ with probabilities $p,q$. Then the input
overlap magnitude cannot exceed $|\langle a,b\rangle|\sqrt{pq}+\sqrt{(1-p)(1-q)}$. This
remains true for any number of Kraus maps in either flag, even if one input never succeeds.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, (3)–(12), p. 2](https://arxiv.org/pdf/quant-ph/9808018v1#page=2).
The overlap inequality for instruments specified by the aggregate success density is proved here. -/
theorem overlap_constraint (I : Instrument A B) {u v : E A} {a b : E B} {p q : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : I.ExactOn u a p) (h' : I.ExactOn v b q) :
    ‖inner ℂ u v‖ ≤ ‖inner ℂ a b‖ * (√p * √q) + √(1-p) * √(1-q) := by
  exact bounds I hu hv ha hb ((density_iff I u a p ha).mp h) ((density_iff I v b q hb).mp h')

/-! ## C. Realization of two prescribed flagged vectors -/

/-- For nonempty `B`, the enlarged space has a success sector and enough failure coordinates for the whole input. -/
private abbrev Ambient (A B : Type*) := B ⊕ (Option A × B)

/-- Embed the input in otherwise unused failure coordinates. -/
private def pad (b₀ : B) [DecidableEq B] (x : E A) : E (Ambient A B) := toLp 2
  (Sum.elim (fun _ ↦ 0) (fun z ↦ if z.2 = b₀ then z.1.elim 0 (fun i ↦ x i) else 0))

/-- Linear version of the input padding. -/
private def inputMap (b₀ : B) [DecidableEq B] : E A →ₗ[ℂ] E (Ambient A B) where
  toFun := pad b₀
  map_add' u v := by
    ext j; rcases j with j | ⟨j,b⟩
    · simp [pad]
    · cases j <;> by_cases hb : b = b₀ <;> simp [pad, hb]
  map_smul' c u := by
    ext j; rcases j with j | ⟨j,b⟩
    · simp [pad]
    · cases j <;> by_cases hb : b = b₀ <;> simp [pad, hb]

/-- Put a multiple of the target in success and a scalar at a common failure coordinate. -/
private def outVec (y : E B) (c d : ℂ) (b₀ : B) [DecidableEq B] [DecidableEq A] :
    E (Ambient A B) := toLp 2
  (Sum.elim (fun b ↦ c*y b) (fun z ↦ if z = (none,b₀) then d else 0))

/-- Read the success amplitudes out of the enlarged space. -/
private def goodMap : E (Ambient A B) →ₗ[ℂ] E B where
  toFun x := toLp 2 fun b ↦ x (.inl b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Read the output amplitudes associated to a fixed failure label. -/
private def failMap (j : Option A) : E (Ambient A B) →ₗ[ℂ] E B where
  toFun x := toLp 2 fun b ↦ x (.inr (j,b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pad_inner (u v : E A) (b₀ : B) [DecidableEq B] :
    inner ℂ (pad b₀ u) (pad b₀ v) = inner ℂ u v := by
  rw [ein, ein, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pad, Fintype.sum_option, apply_ite, ite_mul]

private lemma out_inner (a b : E B) (c d c' d' : ℂ) (b₀ : B) [DecidableEq B] [DecidableEq A] :
    inner ℂ (outVec (A := A) a c d b₀) (outVec b c' d' b₀) =
      star c * c' * inner ℂ a b + star d * d' := by
  rw [ein, ein, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [outVec, Sum.elim_inl, star_mul', RCLike.star_def, Sum.elim_inr, Prod.mk.injEq,
    apply_ite, star_zero, ite_mul, zero_mul, mul_zero, Fintype.sum_option, true_and, sum_ite_eq',
    mem_univ, ↓reduceIte, reduceCtorEq, false_and, sum_const_zero, add_zero, add_left_inj]
  rw [Finset.mul_sum]; congr 1; funext j; ring

/-- Read all output sectors of a norm-preserving dilation as a complete Kraus instrument. -/
private def sectors (W : E A →ₗ[ℂ] E (Ambient A B))
    (h : ∀ u v, inner ℂ (W u) (W v) = inner ℂ u v) : Instrument A B where
  g := 1
  f := Fintype.card (Option A)
  good _ := goodMap.comp W
  bad j := (failMap ((Fintype.equivFin (Option A)).symm j)).comp W
  complete u v := by
    rw [← h u v]
    simp only [LinearMap.comp_apply, Fintype.sum_unique, ein, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    congr 1
    exact Equiv.sum_comp (Fintype.equivFin (Option A)).symm
      (fun i : Option A ↦ ∑ b, star (W u (.inr (i,b))) * W v (.inr (i,b)))

private lemma separated (u : E A) (y : E B) (c d : ℂ) (b₀ : B) [DecidableEq B] [DecidableEq A] :
    inner ℂ (pad b₀ u) (outVec y c d b₀) = 0 := by
  rw [ein, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [pad, outVec, Fintype.sum_option, apply_ite, ite_mul]

-- The Gram map is fixed on the span of the two inputs. Send the orthogonal residual into
-- fresh failure coordinates. This specifies an isometry on *all* inputs, not only on the pair.
private lemma dilation (b₀ : B) [DecidableEq B] (X : Fin 2 → E A) (Y : Fin 2 → E (Ambient A B))
    (hG : ∀ i j, inner ℂ (X i) (X j) = inner ℂ (Y i) (Y j))
    (horth : ∀ x i, inner ℂ (pad b₀ x) (Y i) = 0) :
    ∃ W : E A →ₗ[ℂ] E (Ambient A B), (∀ x y, inner ℂ (W x) (W y) = inner ℂ x y) ∧
      ∀ i, W (X i) = Y i := by
  classical
  let S := Submodule.span ℂ (Set.range X); let T := Submodule.span ℂ (Set.range Y)
  obtain ⟨L,hL⟩ := (Matrix.gram_eq_iff_exists_linearIsometryEquiv_span X Y).mp (Matrix.ext hG)
  let pro : E A →ₗ[ℂ] S := S.orthogonalProjectionOnto.toLinearMap
  let P : E A →ₗ[ℂ] E A := S.subtype.comp pro
  let F : E A →ₗ[ℂ] E (Ambient A B) := T.subtype.comp (L.toLinearEquiv.toLinearMap.comp pro)
  let W := F + (inputMap b₀).comp (LinearMap.id - P)
  have orth (x y : E A) : inner ℂ (pad b₀ x) (F y) = 0 := by
    have inc : T ≤ LinearMap.ker (innerSL ℂ (pad b₀ x)).toLinearMap := by
      apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩; exact horth _ _
    exact inc (L (pro y)).property
  have cross (x y : E A) : inner ℂ (x-P x) (P y) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := S) x (P y) (pro y).property
  refine ⟨W, ?_, ?_⟩
  · intro x y
    change inner ℂ (F x + pad b₀ (x-P x)) (F y + pad b₀ (y-P y)) = _
    have oo : inner ℂ (F x) (pad b₀ (y-P y)) = 0 := by rw [← inner_conj_symm, orth]; simp
    have co : inner ℂ (P x) (y-P y) = 0 := by rw [← inner_conj_symm, cross]; simp
    have eqff : inner ℂ (F x) (F y) = inner ℂ (P x) (P y) := L.inner_map_map ..
    rw [inner_add_left, inner_add_right, inner_add_right, oo, orth, pad_inner, eqff, add_zero,
      zero_add]
    calc
      _ = inner ℂ (P x + (x-P x)) (P y + (y-P y)) := by
        rw [inner_add_left, inner_add_right, inner_add_right, cross, co, add_zero, zero_add]
      _ = _ := by simp
  · intro i; have mem : X i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    have he : P (X i) = X i := Submodule.starProjection_eq_self_iff.mpr mem
    have hpro : pro (X i) = ⟨X i,mem⟩ := Subtype.ext he
    change F (X i) + pad b₀ (X i - P (X i)) = _
    have pad0 : pad b₀ (0 : E A) = 0 := (inputMap b₀).map_zero
    rw [he, sub_self, pad0, add_zero]; change (L (pro (X i)) : E (Ambient A B)) = _
    rw [hpro]; exact hL i

private lemma gramFlags (x₀ x₁ : E A) (y₀ y₁ : E B) (b₀ : B)
    (hx₀ : ‖x₀‖ = 1) (hx₁ : ‖x₁‖ = 1) (hy₀ : ‖y₀‖ = 1) (hy₁ : ‖y₁‖ = 1)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (g k : ℂ) (hg : ‖g‖ = 1) (hk : ‖k‖ = 1)
    (cross : inner ℂ x₀ x₁ = (p : ℂ) * g * inner ℂ y₀ y₁ + ((1 - p : ℝ) : ℂ) * k) :
    ∃ I : Instrument A B, I.g = 1 ∧ tests I x₀ y₀ p ∧ tests I x₁ y₁ p := by
  classical
  let u : ℂ := (Real.sqrt p : ℝ)
  let v : ℂ := (Real.sqrt (1-p) : ℝ)
  have hu : star u*u = (p : ℂ) := by
    simp only [u, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hp]
  have hv : star v*v = ((1 - p : ℝ) : ℂ) := by
    simp only [v, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hp')]
  have un (z : ℂ) (hz : ‖z‖ = 1) : star z*z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  let Y₀ := outVec (A := A) y₀ u v b₀
  let Y₁ := outVec (A := A) y₁ (u*g) (v*k) b₀
  let X : Fin 2 → E A := ![x₀,x₁]
  let Y : Fin 2 → E (Ambient A B) := ![Y₀,Y₁]
  have hx : inner ℂ (X 0) (X 1) = inner ℂ (Y 0) (Y 1) := by
    change inner ℂ x₀ x₁ =
      inner ℂ (outVec (A := A) y₀ u v b₀) (outVec y₁ (u*g) (v*k) b₀)
    rw [out_inner, cross]; simp only [← mul_assoc, hu, hv]
  have hGram (i j : Fin 2) : inner ℂ (X i) (X j) = inner ℂ (Y i) (Y j) := by
    fin_cases i <;> fin_cases j
    · change inner ℂ x₀ x₀ =
        inner ℂ (outVec (A := A) y₀ u v b₀) (outVec y₀ u v b₀)
      rw [out_inner, unitInner hx₀, unitInner hy₀, hu, hv]; push_cast; ring
    · exact hx
    · rw [← inner_conj_symm]; conv_rhs => rw [← inner_conj_symm]
      exact congrArg (starRingEnd ℂ) hx
    · change inner ℂ x₁ x₁ =
        inner ℂ (outVec (A := A) y₁ (u*g) (v*k) b₀) (outVec y₁ (u*g) (v*k) b₀)
      rw [out_inner, unitInner hx₁, unitInner hy₁, star_mul, star_mul]
      have hg' := un g hg; have hk' := un k hk
      linear_combination (norm := (push_cast; ring))
        -(star g*g)*hu - (star k*k)*hv - (p:ℂ)*hg' - ((1-p:ℝ):ℂ)*hk'
  have orth (x : E A) (i : Fin 2) : inner ℂ (pad b₀ x) (Y i) = 0 := by
    fin_cases i <;> exact separated ..
  obtain ⟨W,hW,hWxy⟩ := dilation b₀ X Y hGram orth
  let I := sectors W hW
  refine ⟨I, rfl, ?_, ?_⟩
  · intro w; change (∑ _ : Fin 1, ‖inner ℂ w (goodMap (W x₀))‖^2) = _
    rw [Fintype.sum_unique]; have hh : W x₀ = Y₀ := hWxy 0; rw [hh]
    change ‖inner ℂ w (u • y₀)‖^2 = _
    rw [inner_smul_right, norm_mul, mul_pow]; simp [u, Complex.norm_real, Real.sq_sqrt hp]
  · intro w; change (∑ _ : Fin 1, ‖inner ℂ w (goodMap (W x₁))‖^2) = _
    rw [Fintype.sum_unique]; have hh : W x₁ = Y₁ := hWxy 1; rw [hh]
    change ‖inner ℂ w ((u*g) • y₁)‖^2 = _
    rw [inner_smul_right, norm_mul, norm_mul, hg, mul_one, mul_pow]
    simp [u, Complex.norm_real, Real.sq_sqrt hp]

/-! ## D. Equal-prior optimum for exact cloning -/

/-- Unit phase of a complex overlap, chosen to be one at zero. -/
private def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

private lemma ph_norm (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [phase, hz]
private lemma ph_spec (z : ℂ) : z = phase z * (‖z‖ : ℂ) := by
  by_cases hz : z = 0 <;> simp [phase, hz]

/-- Common success probability for the two candidate inputs. -/
private def ratio (s : ℝ) (m n : ℕ) := (1-s^m)/(1-s^n)

private lemma attain (ψ φ : Ket A) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hs : ‖Braket.dot ψ φ‖ < 1) :
    let p := ratio ‖Braket.dot ψ φ‖ m n
    ∃ I : Instrument (Fin m → A) (Fin n → A), I.g = 1 ∧
      tests I (copies m ψ) (copies n ψ) p ∧ tests I (copies m φ) (copies n φ) p := by
  classical
  intro p; let z := Braket.dot ψ φ; let s := ‖z‖; let g := phase z
  have hs0 : 0 ≤ s := norm_nonneg _
  have hsn : s^n < 1 := pow_lt_one₀ hs0 hs (by omega)
  have hsm : s^m < 1 := pow_lt_one₀ hs0 hs (by omega)
  have hp : 0 < p := div_pos (sub_pos.mpr hsm) (sub_pos.mpr hsn)
  have hp1 : p ≤ 1 := (div_le_one (sub_pos.mpr hsn)).mpr
    (by linarith [pow_le_pow_of_le_one hs0 hs.le hmn.le])
  have rel : p*s^n + (1-p) = s^m := by
    change ratio s m n * s^n + (1-ratio s m n) = s^m
    unfold ratio; field_simp [(sub_pos.mpr hsn).ne']; ring
  let μ := g^m / g^n; let ν := g^m
  have hg : ‖g‖ = 1 := ph_norm _
  have hμ : ‖μ‖ = 1 := by simp [μ, norm_pow, hg]
  have hν : ‖ν‖ = 1 := by simp [ν, norm_pow, hg]
  obtain ⟨a₀,_⟩ := ψ.exists_ne_zero
  apply gramFlags (copies m ψ) (copies m φ) (copies n ψ) (copies n φ) (fun _ ↦ a₀)
    (copies_norm ..) (copies_norm ..) (copies_norm ..) (copies_norm ..) p hp.le hp1 μ ν hμ hν
  rw [prod_inner, prod_inner]; change z^m = (p:ℂ)*μ*z^n + ((1-p:ℝ):ℂ)*ν
  have hz : z = g * (s : ℂ) := ph_spec z
  rw [hz, mul_pow, mul_pow]; have hr := congrArg Complex.ofReal rel
  push_cast at hr ⊢; have hgn : g^n ≠ 0 := pow_ne_zero _ (by intro h; simp [h] at hg)
  dsimp [μ, ν]; field_simp [hgn]; linear_combination (norm := ring) -g^m*hr

private lemma amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 2*√x*√y ≤ x+y := by
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (√x - √y)]

private lemma upper (ψ φ : Ket A) {m n : ℕ} (hmn : m < n) (hs : ‖Braket.dot ψ φ‖ < 1)
    (I : Instrument (Fin m → A) (Fin n → A)) (p q : ℝ)
    (h : tests I (copies m ψ) (copies n ψ) p) (h' : tests I (copies m φ) (copies n φ) q) :
    (p+q)/2 ≤ ratio ‖Braket.dot ψ φ‖ m n := by
  have hb := bounds I (copies_norm ..) (copies_norm ..) (copies_norm ..) (copies_norm ..) h h'
  rw [prod_inner, prod_inner, norm_pow, norm_pow] at hb
  have prob {u v} {f : ℝ} (hh : tests I u v f) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : 0 ≤ f ∧ 0 ≤ 1-f := by
    rw [← failMass I hu hv hh, ← successMass I hv hh]
    exact ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _), Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)⟩
  have hp := prob h (copies_norm ..) (copies_norm ..)
  have hq := prob h' (copies_norm ..) (copies_norm ..)
  unfold ratio; apply (le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hs (by omega)))).mpr
  nlinarith only [hb, mul_le_mul_of_nonneg_left (amgm hp.1 hq.1)
    (pow_nonneg (norm_nonneg (Braket.dot ψ φ)) n), amgm hp.2 hq.2]

/-- **Optimal probability of producing exact copies of two pure states.** Given $m$ identical
copies of one of two known pure states with equal prior probabilities, a success/failure
instrument must produce $n$ exact copies on success. Let $s$ be the magnitude of the overlap of
the original single-system kets. For $1\le m<n$ and $s<1$, the greatest mean success probability
is $(1-s^m)/(1-s^n)$. A single instrument with one successful Kraus map achieves this same
probability on each input. Orthogonal inputs succeed with certainty. Identical rays are not in
the ratio's domain.

Source: A. Chefles and S. M. Barnett, *Quantum State Separation, Unambiguous Discrimination and
Exact Cloning*, J. Phys. A 31 (1998), 10097–10103,
[DOI](https://doi.org/10.1088/0305-4470/31/50/007), read in
[arXiv:quant-ph/9808018v1, (17), p. 3; (22)–(23),
p. 4](https://arxiv.org/pdf/quant-ph/9808018v1#page=4).
The authors give the $m$-to-$n$ bound with an attaining separation operator and credit the
one-to-two limit (22) to Duan and Guo [17]; [17] was not consulted here. The optimum over
instruments specified by their aggregate success density is proved here.
-/
theorem optimal_cloning (ψ φ : Ket A) {m n : ℕ} (hm : 0 < m) (hmn : m < n)
    (hs : ‖Braket.dot ψ φ‖ < 1) :
    let s := ‖Braket.dot ψ φ‖
    let P := (1 - s^m) / (1 - s^n)
    IsGreatest {a : ℝ | ∃ (I : Instrument (Fin m → A) (Fin n → A)) (p q : ℝ),
      I.ExactOn (copies m ψ) (copies n ψ) p ∧ I.ExactOn (copies m φ) (copies n φ) q ∧
      (p+q)/2 = a} P ∧
    ∃ I : Instrument (Fin m → A) (Fin n → A), I.g = 1 ∧
      I.ExactOn (copies m ψ) (copies n ψ) P ∧ I.ExactOn (copies m φ) (copies n φ) P := by
  intro s P
  obtain ⟨I, hI, hp, hq⟩ := attain ψ φ hm hmn hs
  have h₀ := (density_iff I _ _ _ (copies_norm n ψ)).2 hp
  have h₁ := (density_iff I _ _ _ (copies_norm n φ)).2 hq
  refine ⟨⟨⟨I, P, P, h₀, h₁, by ring⟩, ?_⟩, I, hI, h₀, h₁⟩
  rintro _ ⟨J, p, q, h, h', rfl⟩
  exact upper ψ φ hmn hs J p q
    ((density_iff J _ _ p (copies_norm n ψ)).1 h) ((density_iff J _ _ q (copies_norm n φ)).1 h')

end HeraldedCloning
