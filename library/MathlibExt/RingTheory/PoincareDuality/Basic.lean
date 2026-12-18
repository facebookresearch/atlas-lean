/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Basic API for Poincaré duality algebras

Let `R` be a commutative `ℝ`-algebra with a Poincaré duality structure `A`, `r`, `deg`
(`IsPoincareDualityAlgebra A r deg`). This file records the elementary consequences of the
definition:

* `IsPoincareDualityAlgebra.deg_mul_eq_zero`: `deg (a b) = 0` for homogeneous `a`, `b` whose
  degrees do not add up to `r`;
* `IsPoincareDualityAlgebra.pairing`: the pairing `A p × A q → ℝ`, `(a, b) ↦ deg (a b)`, which is
  nondegenerate for `q = r - p` and `p ≤ r` (`pairing_nondegenerate`), so that
  `finrank (A p) = finrank (A (r - p))` (`finrank_eq`) and `A p ≃ (A (r - p))^*`
  (`pairingEquiv`);
* `IsPoincareDualityAlgebra.proj`: the projections onto the graded pieces, with
  `∑ q ∈ range (r + 1), proj q x = x` (`sum_proj`);
* `IsPoincareDualityAlgebra.deg_injOn`: if `A 0 = ℝ ∙ 1`, then `deg` is injective on `A r`
  (without that hypothesis it need not be: `ℝ × ℝ` in degree `0` with `deg = fst + snd`
  satisfies `IsPoincareDualityAlgebra`);
* `hodgeRiemannForm_isSymm`: the Hodge–Riemann form is symmetric.
-/

@[expose] public section

namespace MathlibExt.RingTheory.PoincareDuality

open Module Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Let `R` be a commutative $\mathbb{R}$-algebra, `A` a family of real subspaces $A^k$ (`A k`)
of `R` indexed by $k \in \mathbb{N}$, `r` a natural number, `deg` $: R \to \mathbb{R}$
a linear map, $\ell \in R$ and $q \in \mathbb{N}$. The Hodge–Riemann form $Q^q$ of $\ell$
on $A^q$ (`hodgeRiemannForm A r deg ℓ q`) is symmetric: $Q^q(a, b) = Q^q(b, a)$ for all
$a, b \in A^q$. -/
theorem hodgeRiemannForm_isSymm (A : ℕ → Submodule ℝ R) (r : ℕ) (deg : R →ₗ[ℝ] ℝ) (ℓ : R)
    (q : ℕ) : LinearMap.BilinForm.IsSymm (hodgeRiemannForm A r deg ℓ q) :=
  ⟨fun a b => by
    change (-1 : ℝ) ^ q * deg ((a : R) * (ℓ ^ (r - 2 * q) * b)) =
      (-1 : ℝ) ^ q * deg ((b : R) * (ℓ ^ (r - 2 * q) * a))
    congr 2
    ring⟩

namespace IsPoincareDualityAlgebra

variable {A : ℕ → Submodule ℝ R} {r : ℕ} {deg : R →ₗ[ℝ] ℝ}
  (hA : IsPoincareDualityAlgebra A r deg)
include hA

/-- In a Poincaré duality algebra of dimension `r` with grading `A`, a homogeneous element of degree
larger than `r` vanishes. -/
theorem eq_zero_of_lt {q : ℕ} (hq : r < q) {a : R} (ha : a ∈ A q) : a = 0 := by
  rw [hA.eq_bot_of_lt q hq] at ha
  exact (Submodule.mem_bot ℝ).mp ha

/-- In a Poincaré duality algebra with grading `A`, $\ell^k \in A^k$ (`A k`) for every
$\ell \in A^1$ and every $k \in \mathbb{N}$. -/
theorem pow_mem {ℓ : R} (hℓ : ℓ ∈ A 1) (k : ℕ) : ℓ ^ k ∈ A k := by
  induction k with
  | zero => simpa using hA.one_mem
  | succ k ih => rw [pow_succ]; exact hA.mul_mem ih hℓ

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`,
$\deg(ab) = 0$ for $p, q \in \mathbb{N}$ when $a \in A^p$, $b \in A^q$ and $p + q \ne r$, where
$A^k$ is `A k`. -/
theorem deg_mul_eq_zero {p q : ℕ} {a b : R} (ha : a ∈ A p) (hb : b ∈ A q) (h : p + q ≠ r) :
    deg (a * b) = 0 :=
  hA.deg_eq_zero (p + q) h _ (hA.mul_mem ha hb)

/-- Right nondegeneracy of the Poincaré pairing: for `q ≤ r`, an element `b ∈ A (r - q)` with
`deg (a b) = 0` for all `a ∈ A q` is zero. -/
theorem eq_zero_of_deg_mul_right {q : ℕ} (hq : q ≤ r) {b : R} (hb : b ∈ A (r - q))
    (h : ∀ a ∈ A q, deg (a * b) = 0) : b = 0 := by
  refine hA.eq_zero_of_deg_mul (r - q) (Nat.sub_le r q) b hb fun a ha => ?_
  rw [Nat.sub_sub_self hq] at ha
  rw [mul_comm]
  exact h a ha

/-- The pairing `A p × A q → ℝ`, `(a, b) ↦ deg (a b)`. -/
noncomputable def pairing (_hA : IsPoincareDualityAlgebra A r deg) (p q : ℕ) :
    A p →ₗ[ℝ] A q →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ R).compl₁₂ (A p).subtype (A q).subtype).compr₂ deg

omit hA in
/-- The value of the Poincaré pairing. -/
@[simp]
theorem pairing_apply (hA : IsPoincareDualityAlgebra A r deg) {p q : ℕ} (a : A p) (b : A q) :
    hA.pairing p q a b = deg ((a : R) * b) :=
  rfl

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, for
$p \le r$ the pairing $A^p \times A^{r-p} \to \mathbb{R}$, $(a, b) \mapsto \deg(ab)$
(`pairing`), is left separating, where $A^k$ is `A k`. -/
theorem pairing_separatingLeft {p : ℕ} (hp : p ≤ r) : (hA.pairing p (r - p)).SeparatingLeft := by
  intro a ha
  exact Subtype.ext (hA.eq_zero_of_deg_mul p hp a a.2 fun b hb => ha ⟨b, hb⟩)

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, for
$p \le r$ the pairing $A^p \times A^{r-p} \to \mathbb{R}$, $(a, b) \mapsto \deg(ab)$
(`pairing`), is right separating, where $A^k$ is `A k`. -/
theorem pairing_separatingRight {p : ℕ} (hp : p ≤ r) :
    (hA.pairing p (r - p)).SeparatingRight := by
  intro b hb
  exact Subtype.ext (hA.eq_zero_of_deg_mul_right hp b.2 fun a ha => hb ⟨a, ha⟩)

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, for
$p \le r$ the pairing $A^p \times A^{r-p} \to \mathbb{R}$, $(a, b) \mapsto \deg(ab)$
(`pairing`), is nondegenerate (left and right separating), where $A^k$ is `A k`. -/
theorem pairing_nondegenerate {p : ℕ} (hp : p ≤ r) : (hA.pairing p (r - p)).Nondegenerate :=
  ⟨hA.pairing_separatingLeft hp, hA.pairing_separatingRight hp⟩

/-- Poincaré duality of dimensions: `finrank (A p) = finrank (A (r - p))` for `p ≤ r`. -/
theorem finrank_eq {p : ℕ} (hp : p ≤ r) : finrank ℝ (A p) = finrank ℝ (A (r - p)) := by
  have := hA.finiteDimensional p
  have := hA.finiteDimensional (r - p)
  apply le_antisymm
  · have hinj : Function.Injective (hA.pairing p (r - p)) := by
      rw [← LinearMap.ker_eq_bot, ← LinearMap.separatingLeft_iff_ker_eq_bot]
      exact hA.pairing_separatingLeft hp
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj
  · have hinj : Function.Injective (hA.pairing p (r - p)).flip := by
      rw [← LinearMap.ker_eq_bot, ← LinearMap.separatingLeft_iff_ker_eq_bot,
        LinearMap.flip_separatingLeft]
      exact hA.pairing_separatingRight hp
    simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj

/-- For `p ≤ r`, the Poincaré pairing identifies `A p` with the dual of `A (r - p)`. -/
noncomputable def pairingEquiv {p : ℕ} (hp : p ≤ r) : A p ≃ₗ[ℝ] Dual ℝ (A (r - p)) :=
  have := hA.finiteDimensional p
  have := hA.finiteDimensional (r - p)
  have hinj : Function.Injective (hA.pairing p (r - p)) := by
    rw [← LinearMap.ker_eq_bot, ← LinearMap.separatingLeft_iff_ker_eq_bot]
    exact hA.pairing_separatingLeft hp
  LinearEquiv.ofBijective (hA.pairing p (r - p))
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq, hA.finrank_eq hp])).mp hinj⟩

/-- `pairingEquiv` sends `a` to the functional `b ↦ deg (a b)`. -/
@[simp]
theorem pairingEquiv_apply {p : ℕ} (hp : p ≤ r) (a : A p) (b : A (r - p)) :
    hA.pairingEquiv hp a b = deg ((a : R) * b) :=
  rfl

/-! ### Graded components -/

/-- The decomposition `R ≃ ⨁ q, A q` given by the internal direct sum. -/
noncomputable def decompose : R ≃ₗ[ℝ] DirectSum ℕ fun q => A q :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA.isInternal).symm

/-- The projection of `R` onto the graded piece `A q`, viewed as an endomorphism of `R`. -/
noncomputable def proj (q : ℕ) : R →ₗ[ℝ] R :=
  (A q).subtype ∘ₗ DirectSum.component ℝ ℕ (fun q => A q) q ∘ₗ hA.decompose.toLinearMap

/-- The projection onto the graded piece `A q` lands in `A q`. -/
theorem proj_mem (q : ℕ) (x : R) : hA.proj q x ∈ A q :=
  Submodule.coe_mem _

/-- The projection onto `A q` of an element of `A p` is the element itself if `p = q` and zero
otherwise. -/
theorem proj_of_mem {p : ℕ} {a : R} (ha : a ∈ A p) (q : ℕ) :
    hA.proj q a = if p = q then a else 0 := by
  have hd : hA.decompose a = DirectSum.of (fun q => A q) p ⟨a, ha⟩ := by
    rw [decompose, LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (A := fun q => A q) p ⟨a, ha⟩).symm
  simp only [proj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hd,
    Submodule.coe_subtype, ← DirectSum.apply_eq_component]
  by_cases h : p = q
  · subst h
    simp [DirectSum.of_eq_same]
  · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), h]

/-- In a Poincaré duality algebra `R` of dimension `r` with grading `A` and degree map `deg`
(`hA : IsPoincareDualityAlgebra A r deg`), every $x \in R$ equals $\sum_{q=0}^{r} x_q$,
the sum of its graded components $x_q$ (`hA.proj q x`) for $q \le r$. -/
theorem sum_proj (x : R) : ∑ q ∈ range (r + 1), hA.proj q x = x := by
  have hx : x ∈ ⨆ q, A q := by
    rw [hA.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction A
    (motive := fun x => ∑ q ∈ range (r + 1), hA.proj q x = x) hx ?_ ?_ ?_
  · intro p a ha
    simp only [hA.proj_of_mem ha, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · exact (hA.eq_zero_of_lt (by omega) ha).symm
  · simp
  · intro x y hx hy
    simp only [map_add, Finset.sum_add_distrib, hx, hy]

/-- Uniqueness of graded components: if `x = ∑_{q ≤ n} f q` with `f q ∈ A q`, then
`f q = proj q x` for `q ≤ n`. -/
theorem proj_sum {n : ℕ} {f : ℕ → R} (hf : ∀ q, f q ∈ A q) {q : ℕ} (hq : q ≤ n) :
    hA.proj q (∑ p ∈ range (n + 1), f p) = f q := by
  simp only [map_sum, fun p => hA.proj_of_mem (hf p) q, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · omega

/-- A Poincaré duality algebra is finite dimensional over `ℝ`. -/
theorem finiteDimensional_algebra : FiniteDimensional ℝ R := by
  have : ∀ q : Fin (r + 1), FiniteDimensional ℝ (A q) := fun q => hA.finiteDimensional q
  have htop : (⨆ q : Fin (r + 1), A q) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← hA.sum_proj x, ← Fin.sum_univ_eq_sum_range]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (hA.proj_mem i x)
  have : FiniteDimensional ℝ (⊤ : Submodule ℝ R) := htop ▸ inferInstance
  exact Module.Finite.equiv Submodule.topEquiv

/-! ### The degree map on the top piece -/

/-- In a Poincaré duality algebra of dimension `r` with grading `A` and degree map `deg`, if
$A^0$ (`A 0`) is the real span $\mathbb{R} \cdot 1$ of $1$, then `deg` is injective on $A^r$
(`A r`). -/
theorem deg_injOn (h0 : A 0 = ℝ ∙ (1 : R)) : Set.InjOn deg (A r) := by
  intro a ha b hb hab
  rw [← sub_eq_zero]
  refine hA.eq_zero_of_deg_mul r le_rfl _ (sub_mem ha hb) fun c hc => ?_
  rw [Nat.sub_self, h0, Submodule.mem_span_singleton] at hc
  obtain ⟨t, rfl⟩ := hc
  simp [hab]

/-- In a Poincaré duality algebra `R` of dimension `r` with grading `A`, if $A^0$ (`A 0`)
is the real span $\mathbb{R} \cdot 1$ of $1$ and $1 \ne 0$ in `R` (`Nontrivial R`), then
$A^r$ (`A r`) is one dimensional: $\dim_{\mathbb{R}} A^r = 1$. -/
theorem finrank_top_eq_one (h0 : A 0 = ℝ ∙ (1 : R)) [Nontrivial R] : finrank ℝ (A r) = 1 := by
  have h := hA.finrank_eq (Nat.zero_le r)
  rw [Nat.sub_zero] at h
  rw [← h, h0, finrank_span_singleton one_ne_zero]

end IsPoincareDualityAlgebra

end MathlibExt.RingTheory.PoincareDuality
