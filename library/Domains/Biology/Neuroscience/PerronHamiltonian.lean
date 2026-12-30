/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perron-eigenvalue Hamiltonian and path equivalence for stochastic hybrid neurons

Let $A$ be a real square matrix of size $d \ge 1$ with nonnegative off-diagonal entries and
irreducible off-diagonal support (for example an irreducible transition-rate matrix), and $D$ a real
diagonal matrix of the same size.

* `Domains.Biology.Neuroscience.PerronHamiltonian.perronEigenvalue`: the largest real part $H$ of
  an eigenvalue of a real square matrix.
* `Domains.Biology.Neuroscience.PerronHamiltonian.perron_eigenvalue`: $A + D$ has a positive
  eigenvector, unique up to a positive factor and spanning the eigenspace of its eigenvalue $H$,
  which is a simple eigenvalue whose real part exceeds that of every other eigenvalue.
* `Domains.Biology.Neuroscience.PerronHamiltonian.otherEigenvalueProd` and
  `Domains.Biology.Neuroscience.PerronHamiltonian.otherEigenvalueProd_eq_prod_roots`: when $H$ is
  an eigenvalue of a real square matrix, the product $\lambda_2 \cdots \lambda_d$ of its other
  eigenvalues, counted with multiplicity.
* `Domains.Biology.Neuroscience.PerronHamiltonian.det_eq_perronEigenvalue_mul`: if $H$ is an
  eigenvalue of a real square matrix $M$ of size $d \ge 1$, then
  $\det M = H \lambda_2 \cdots \lambda_d$.
* `Domains.Biology.Neuroscience.PerronHamiltonian.otherEigenvalueProd_pos`: if $H = 0$ for
  $A + D$, then $(-1)^{d - 1} \lambda_2 \cdots \lambda_d > 0$, so for $\tau \ne 0$ the constant
  $c = \tau^{-1} \lambda_2 \cdots \lambda_d$ is positive exactly when $(-1)^{d - 1} \tau > 0$.
* `Domains.Biology.Neuroscience.PerronHamiltonian.hasFDerivAt_det`: for a family $A + D$ as above,
  continuous at a point where $H = 0$ and $H$ is differentiable, the derivative of
  $\tau^{-1} \det(A + D)$ there is $c$ times the derivative of $H$.
* `Domains.Biology.Neuroscience.PerronHamiltonian.hamiltonianField` and
  `Domains.Biology.Neuroscience.PerronHamiltonian.path_equivalence`: for a continuous family
  $A + D$ as above on $\mathbb R^k \times \mathbb R^k$ with $H$ differentiable and
  $(-1)^{d - 1} \tau > 0$, let $z$ be a bounded continuous solution on $(0, T)$ of the
  Hamiltonian system of $H$ with $H(z(0)) = 0$, and let $\zeta$, with $\zeta(0) = 0$, solve
  $\zeta' = c(z(\zeta))$ and stay in $[0, T)$ until $\zeta(\hat T) = T$. Then $\zeta$ is a
  strictly increasing bijection of $(0, \hat T)$ onto $(0, T)$, and $z \circ \zeta$ is the
  bounded continuous solution of the Hamiltonian system of $\tau^{-1} \det(A + D)$ from $z(0)$
  whenever that solution is unique.
-/

public section

namespace Domains.Biology.Neuroscience.PerronHamiltonian

open Set Filter Polynomial
open scoped Topology Matrix
open MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Largest real part of an eigenvalue.** For a real square matrix $M$, the largest real part
$H$ of a complex eigenvalue of $M$, its spectral abscissa. For the matrices $A + D(\mathbf p)$ of
the stochastic hybrid neuron, with $A$ an irreducible transition-rate matrix and $D(\mathbf p)$
diagonal, $H$ is the eigenvalue of the positive eigenvector of $A + D(\mathbf p)$, the Perron
eigenvalue $\mathcal H(\mathbf p)$.

Conventions: for a matrix of size $0$, which has no eigenvalue, $H = 0$.

Source: as defined on the repository page [Perron-eigenvalue Hamiltonian and path equivalence for
stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (Section 3 (WKB approximation, Eqs. for $\mathbb M(\mathbf p)$ and
$\mathcal H$))][newby2014spontaneous] (not read; unverified). -/
noncomputable def perronEigenvalue (M : Matrix ι ι ℝ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ (M.map (algebraMap ℝ ℂ)))

theorem perronEigenvalue_eq (M : Matrix ι ι ℝ) :
    perronEigenvalue M = sSup (Complex.re '' spectrum ℂ (M.map (algebraMap ℝ ℂ))) := by
  unfold perronEigenvalue
  rfl

/-- **Product of the other eigenvalues.** Let $M$ be a real square matrix of size $d$ with
characteristic polynomial $\chi$, and let $H$ be the largest real part of an eigenvalue of $M$.
Dividing $\chi$ by $\lambda - H$ gives a quotient $Q$, and this is $(-1)^{d - 1} Q(0)$. When $H$
is an eigenvalue of $M$, $\chi(\lambda) = (\lambda - H) Q(\lambda)$, and this is the product
$\lambda_2 \cdots \lambda_d$ of the eigenvalues of $M$ other than $H$, counted with multiplicity.

Conventions: for $d = 0$ the value is $0$.

Source: as defined on the repository page [Perron-eigenvalue Hamiltonian and path equivalence for
stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
noncomputable def otherEigenvalueProd (M : Matrix ι ι ℝ) : ℝ :=
  (-1) ^ (Fintype.card ι - 1) * (M.charpoly /ₘ (X - C (perronEigenvalue M))).eval 0

theorem otherEigenvalueProd_eq (M : Matrix ι ι ℝ) :
    otherEigenvalueProd M =
      (-1) ^ (Fintype.card ι - 1) * (M.charpoly /ₘ (X - C (perronEigenvalue M))).eval 0 := by
  unfold otherEigenvalueProd
  rfl

/-- **Hamiltonian vector field.** For a real function $F$ of $(\mathbf x, \mathbf p) \in
\mathbb R^k \times \mathbb R^k$, the vector field
$(\nabla_{\mathbf p} F, -\nabla_{\mathbf x} F)$ of the system
$\dot{\mathbf x} = \nabla_{\mathbf p} F(\mathbf x, \mathbf p)$,
$\dot{\mathbf p} = -\nabla_{\mathbf x} F(\mathbf x, \mathbf p)$, whose entries are the partial
derivatives of $F$.

Conventions: where $F$ is not differentiable the partial derivatives are read as $0$.

Source: as defined on the repository page [Perron-eigenvalue Hamiltonian and path equivalence for
stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
noncomputable def hamiltonianField {k : ℕ} (F : (Fin k → ℝ) × (Fin k → ℝ) → ℝ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) : (Fin k → ℝ) × (Fin k → ℝ) :=
  (fun i => fderiv ℝ F z (0, Pi.single i 1), fun i => -fderiv ℝ F z (Pi.single i 1, 0))

theorem hamiltonianField_eq {k : ℕ} (F : (Fin k → ℝ) × (Fin k → ℝ) → ℝ)
    (z : (Fin k → ℝ) × (Fin k → ℝ)) :
    hamiltonianField F z =
      (fun i => fderiv ℝ F z (0, Pi.single i 1), fun i => -fderiv ℝ F z (Pi.single i 1, 0)) := by
  unfold hamiltonianField
  rfl

-- Proof-only lemmas.

-- The largest real part of an eigenvalue of an irreducible Metzler matrix is its Perron root.
private lemma perronEigenvalue_eq_of_perron [Nonempty ι] {W : Matrix ι ι ℝ}
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u) :
    perronEigenvalue W = r := by
  rw [perronEigenvalue_eq]
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hv i
    simp [h] at this
  refine IsGreatest.csSup_eq ⟨⟨(r : ℂ), mem_spectrum_of_mulVec_eq_smul hv0 hWv, by simp⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  by_cases h : μ = r
  · simp [h]
  · exact (hirr.re_lt_of_mem_spectrum hW hu huW hμ h).le


private lemma continuous_charpoly_coeff (k : ℕ) :
    Continuous fun M : Matrix ι ι ℝ => M.charpoly.coeff k := by
  by_cases hk : k ≤ Fintype.card ι
  · have h (M : Matrix ι ι ℝ) : M.charpoly.coeff k =
        (-1 : ℝ) ^ (Fintype.card ι - k) * ∑ s ∈ (Finset.univ : Finset ι).powersetCard
          (Fintype.card ι - k), (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
      simpa only [Nat.sub_sub_self hk] using
        M.charpoly_coeff_eq_sum_minors (Fintype.card ι - k) (Nat.sub_le _ k)
    simp_rw [h]
    exact continuous_const.mul (continuous_finsetSum _ fun s _ =>
      (continuous_id.matrix_submatrix (Subtype.val : s → ι) Subtype.val).matrix_det)
  · have h (M : Matrix ι ι ℝ) : M.charpoly.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim]; omega)
    simp_rw [h]
    exact continuous_const

-- A product `f * g` with `f z₀ = 0` has derivative `g z₀ • f'` when `g` is continuous at `z₀`.
private lemma hasFDerivAt_mul_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' : E →L[ℝ] ℝ} {z₀ : E} (hf : HasFDerivAt f f' z₀) (h0 : f z₀ = 0)
    (hg : ContinuousAt g z₀) : HasFDerivAt (fun z => f z * g z) (g z₀ • f') z₀ := by
  have h1 : HasFDerivAt (fun z => f z * g z₀) (g z₀ • f') z₀ := hf.mul_const (g z₀)
  have h2 : HasFDerivAt (fun z => f z * (g z - g z₀)) (0 : E →L[ℝ] ℝ) z₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have ht : Tendsto (fun h : E => z₀ + h) (𝓝 0) (𝓝 z₀) :=
      (continuous_const.add continuous_id).tendsto' (0 : E) z₀ (by simp)
    have hO : (fun h : E => f (z₀ + h)) =O[𝓝 0] fun h => ‖h‖ := by
      have := (hf.isBigO_sub.comp_tendsto ht).norm_right
      simpa [h0, Function.comp_def] using this
    have hoo : (fun h : E => g (z₀ + h) - g z₀) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa using (hg.tendsto.comp ht).sub_const (g z₀)
    have hmain : (fun h : E => f (z₀ + h) * (g (z₀ + h) - g z₀)) =o[𝓝 0] fun h => h := by
      have := hO.mul_isLittleO hoo
      simp only [mul_one] at this
      exact Asymptotics.isLittleO_norm_right.1 this
    refine hmain.congr_left fun h => ?_
    simp [h0]
  have := h1.add h2
  simp only [add_zero] at this
  convert this using 1
  ext z
  simp only [Pi.add_apply]
  ring

-- The linear form of a Hamiltonian vector field vanishes on it.
private lemma apply_hamiltonianVector {k : ℕ} (L : (Fin k → ℝ) × (Fin k → ℝ) →L[ℝ] ℝ) :
    L (fun i => L (0, Pi.single i 1), fun i => -L (Pi.single i 1, 0)) = 0 := by
  have key : ∀ f : (Fin k → ℝ) →L[ℝ] ℝ, ∀ a : Fin k → ℝ, f a = ∑ i, a i * f (Pi.single i 1) := by
    intro f a
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : Pi.single i (a i) = a i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
      ext j
      by_cases h : j = i <;> simp [h]
    rw [this, map_smul, smul_eq_mul]
  have hsplit : ∀ a b : Fin k → ℝ, L (a, b) =
      (L.comp (ContinuousLinearMap.inl ℝ _ _)) a + (L.comp (ContinuousLinearMap.inr ℝ _ _)) b := by
    intro a b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  rw [hsplit, key, key]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, neg_mul, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

-- The theorems of the page.

/-- **Perron eigenvalue of $A + D$.** Let $A$ be a real square matrix of size $d \ge 1$ with
nonnegative off-diagonal entries whose off-diagonal support is irreducible (every index reaches
every other along nonzero off-diagonal entries), and let $D$ be a real diagonal matrix of the same
size. Let $H$ be the largest real part of an eigenvalue of $A + D$. Then:

1. $A + D$ has an eigenvector $q$ with all entries positive and $\sum_i q_i = 1$, whose eigenvalue
   is $H$;
2. every eigenvector of $A + D$ with all entries positive has eigenvalue $H$ and is a positive
   multiple of $q$, so $q$ is the unique positive eigenvector with entries summing to $1$;
3. every real eigenvector for $H$ is a multiple of $q$;
4. $H$ is a simple root of the characteristic polynomial of $A + D$;
5. every complex eigenvalue $\mu \ne H$ of $A + D$ has real part less than $H$.

For the stochastic hybrid neuron, $A$ is the generator of the sodium-channel chain and $D$ is
$D(\mathbf p)$ for a fixed $\mathbf p$, so $H$ is the Perron eigenvalue $\mathcal H(\mathbf p)$.

The page assumes zero column sums and $D(\mathbf p)$ smooth with $D(0) = 0$; the theorem needs
neither.

Source: as stated on the repository page [Perron-eigenvalue Hamiltonian and path equivalence for
stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
theorem perron_eigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hirr : IsSupportIrreducible A) (δ : ι → ℝ) {M : Matrix ι ι ℝ}
    (hM : M = A + Matrix.diagonal δ) :
    ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧ M *ᵥ q = perronEigenvalue M • q ∧
      (∀ (s : ℝ) (x : ι → ℝ), (∀ i, 0 < x i) → M *ᵥ x = s • x →
        s = perronEigenvalue M ∧ ∃ a : ℝ, 0 < a ∧ x = a • q) ∧
      (∀ x : ι → ℝ, M *ᵥ x = perronEigenvalue M • x → ∃ a : ℝ, x = a • q) ∧
      M.charpoly.rootMultiplicity (perronEigenvalue M) = 1 ∧
      ∀ μ ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)), μ ≠ perronEigenvalue M →
        μ.re < perronEigenvalue M := by
  subst hM
  have hW : ∀ i j, i ≠ j → 0 ≤ (A + Matrix.diagonal δ) i j := fun i j hij => by
    simpa [Matrix.diagonal_apply_ne _ hij] using hA i j hij
  have hirr' : IsSupportIrreducible (A + Matrix.diagonal δ) :=
    IsSupportIrreducible.of_reachable hirr fun k l h => ⟨h.1, by
      simpa [Matrix.diagonal_apply_ne _ h.1] using h.2⟩
  obtain ⟨r, u, v, hu, hv, hWv, huW⟩ := hirr'.exists_perron hW
  have hr := perronEigenvalue_eq_of_perron hirr' hW hu hv hWv huW
  rw [← hr] at hWv huW
  set H := perronEigenvalue (A + Matrix.diagonal δ)
  set S := ∑ i, v i with hS
  have hSpos : 0 < S := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hq : ∀ i, 0 < (S⁻¹ • v) i := fun i => by
    simpa [Pi.smul_apply, smul_eq_mul] using mul_pos (inv_pos.2 hSpos) (hv i)
  -- every real eigenvector for `H` is a multiple of `S⁻¹ • v`
  have hline : ∀ x : ι → ℝ, (A + Matrix.diagonal δ) *ᵥ x = H • x → ∃ a : ℝ, x = a • S⁻¹ • v := by
    intro x hx
    obtain ⟨a, rfl⟩ := hirr'.eq_smul_of_mulVec_eq_smul hW hv hWv hx
    exact ⟨a * S, by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hSpos.ne', mul_one]⟩
  refine ⟨S⁻¹ • v, hq, ?_, ?_, ?_, hline, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hS]
    exact inv_mul_cancel₀ hSpos.ne'
  · rw [Matrix.mulVec_smul, hWv, smul_comm]
  · intro s x hx hMx
    have hs : s = H := eigenvalue_eq_of_dotProduct_ne_zero
      (Finset.sum_pos (fun i _ => mul_pos (hu i) (hx i)) Finset.univ_nonempty).ne' hMx huW
    subst hs
    refine ⟨rfl, ?_⟩
    obtain ⟨a, ha⟩ := hline x hMx
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hxi := hx i
    rw [ha] at hxi
    refine ⟨a, ?_, ha⟩
    have := hq i
    simp only [Pi.smul_apply, smul_eq_mul] at hxi this
    exact pos_of_mul_pos_left hxi this.le
  · exact hirr'.rootMultiplicity_charpoly_eq_one hW hu hv hWv huW
  · exact fun μ hμ hne => hirr'.re_lt_of_mem_spectrum hW hu huW hμ hne

/-- **Product of the other eigenvalues.** Let $M$ be a real square matrix of size $d$, let $H$ be
the largest real part of an eigenvalue of $M$, and assume that $H$ is an eigenvalue of $M$ (so
$d \ge 1$). Then $(-1)^{d - 1} Q(0)$, where $Q$ is the quotient of the characteristic
polynomial of $M$ by $\lambda - H$, is the product $\lambda_2 \cdots \lambda_d$ of the complex
eigenvalues of $M$ other than $H$, counted with multiplicity (one copy of $H$ removed from the
roots of the characteristic polynomial).

Source: Derived here from the repository page [Perron-eigenvalue Hamiltonian and path
equivalence for stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
theorem otherEigenvalueProd_eq_prod_roots {M : Matrix ι ι ℝ}
    (hroot : M.charpoly.IsRoot (perronEigenvalue M)) :
    (otherEigenvalueProd M : ℂ) =
      ((M.map (algebraMap ℝ ℂ)).charpoly.roots.erase (perronEigenvalue M : ℂ)).prod := by
  set h := perronEigenvalue M
  set Q := M.charpoly /ₘ (X - C h) with hQ
  have hpQ : M.charpoly = (X - C h) * Q := (mul_divByMonic_eq_iff_isRoot.2 hroot).symm
  have hQm : Q.Monic := (monic_X_sub_C h).of_mul_monic_left (hpQ ▸ Matrix.charpoly_monic M)
  have hmap : (M.map (algebraMap ℝ ℂ)).charpoly = (X - C (h : ℂ)) * Q.map (algebraMap ℝ ℂ) := by
    rw [Matrix.charpoly_map, hpQ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C]
    rfl
  have hne : (X - C (h : ℂ)) * Q.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((monic_X_sub_C _).mul (hQm.map _)).ne_zero
  rw [hmap, roots_mul hne, roots_X_sub_C, Multiset.singleton_add, Multiset.erase_cons_head]
  have hsplit := (IsAlgClosed.splits (Q.map (algebraMap ℝ ℂ)))
  have hcoeff := hsplit.coeff_zero_eq_prod_roots_of_monic (hQm.map _)
  rw [hQm.natDegree_map, hQ, natDegree_divByMonic _ (monic_X_sub_C h),
    Matrix.charpoly_natDegree_eq_dim, natDegree_X_sub_C, coeff_map] at hcoeff
  have h1 : ((-1 : ℂ) ^ (Fintype.card ι - 1)) * (-1) ^ (Fintype.card ι - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [otherEigenvalueProd_eq, ← coeff_zero_eq_eval_zero]
  calc (((-1 : ℝ) ^ (Fintype.card ι - 1) * Q.coeff 0 : ℝ) : ℂ)
      = (-1) ^ (Fintype.card ι - 1) * ((algebraMap ℝ ℂ) (Q.coeff 0)) := by simp
    _ = (-1) ^ (Fintype.card ι - 1) * ((-1) ^ (Fintype.card ι - 1) *
          (Q.map (algebraMap ℝ ℂ)).roots.prod) := by rw [hcoeff]
    _ = (Q.map (algebraMap ℝ ℂ)).roots.prod := by rw [← mul_assoc, h1, one_mul]

/-- **The determinant is the product of all eigenvalues.** Let $M$ be a real square matrix of size
$d \ge 1$, let $H$ be the largest real part of an eigenvalue of $M$, and assume that $H$ is an
eigenvalue of $M$, as it is for $A + D(\mathbf p)$. Then
$\det M = H \lambda_2 \cdots \lambda_d$, where $\lambda_2 \cdots \lambda_d$ is the product of
the eigenvalues of $M$ other than $H$, counted with multiplicity. In particular, for $\tau \ne 0$
the determinant Hamiltonian $\tau^{-1} \det M$ is $H$ times
$c = \tau^{-1} \lambda_2 \cdots \lambda_d$.

Source: Derived here from the repository page [Perron-eigenvalue Hamiltonian and path
equivalence for stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
theorem det_eq_perronEigenvalue_mul [Nonempty ι] {M : Matrix ι ι ℝ}
    (hroot : M.charpoly.IsRoot (perronEigenvalue M)) :
    M.det = perronEigenvalue M * otherEigenvalueProd M := by
  rw [Matrix.det_eq_sign_charpoly_coeff, otherEigenvalueProd_eq]
  conv_lhs => rw [(mul_divByMonic_eq_iff_isRoot.2 hroot).symm]
  rw [mul_coeff_zero, coeff_zero_eq_eval_zero (M.charpoly /ₘ _)]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  rw [hn, Nat.succ_sub_one, pow_succ]
  ring

/-- **The sign condition.** Let $A$ be a real square matrix of size $d \ge 1$ with nonnegative
off-diagonal entries whose off-diagonal support is irreducible, let $D$ be a real diagonal matrix
of the same size, and let $H$ be the Perron eigenvalue of $A + D$, the largest real part of its
eigenvalues. If $H = 0$, the product $\lambda_2 \cdots \lambda_d$ of the other eigenvalues of
$A + D$, counted with multiplicity, has the sign of $(-1)^{d - 1}$:
$(-1)^{d - 1} \lambda_2 \cdots \lambda_d > 0$. Hence, for $\tau \ne 0$, the constant
$c = \tau^{-1} \lambda_2 \cdots \lambda_d$ is positive exactly when $(-1)^{d - 1} \tau > 0$.

Source: as stated on the repository page [Perron-eigenvalue Hamiltonian and path
equivalence for stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
theorem otherEigenvalueProd_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j)
    (hirr : IsSupportIrreducible A) (δ : ι → ℝ) {M : Matrix ι ι ℝ}
    (hM : M = A + Matrix.diagonal δ) (h0 : perronEigenvalue M = 0) :
    0 < (-1) ^ (Fintype.card ι - 1) * otherEigenvalueProd M ∧
      ∀ τ : ℝ, τ ≠ 0 →
        (0 < τ⁻¹ * otherEigenvalueProd M ↔ 0 < (-1) ^ (Fintype.card ι - 1) * τ) := by
  subst hM
  obtain ⟨-, -, -, -, -, -, hmult, hdom⟩ := perron_eigenvalue hA hirr δ rfl
  have hroot : (A + Matrix.diagonal δ).charpoly.IsRoot
      (perronEigenvalue (A + Matrix.diagonal δ)) :=
    (rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).1 (by rw [hmult]; exact one_pos)
  set M := A + Matrix.diagonal δ
  set Q := M.charpoly /ₘ (X - C (perronEigenvalue M)) with hQ
  have hpQ : M.charpoly = (X - C (perronEigenvalue M)) * Q :=
    (mul_divByMonic_eq_iff_isRoot.2 hroot).symm
  have hQm : Q.Monic :=
    (monic_X_sub_C _).of_mul_monic_left (hpQ ▸ Matrix.charpoly_monic M)
  have hs : ((-1 : ℝ) ^ (Fintype.card ι - 1)) * (-1) ^ (Fintype.card ι - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  -- `Q` has no root at `0`, since `0` is a simple root of the characteristic polynomial
  have hQ0 : ¬ Q.IsRoot 0 := by
    intro hr
    have hne : (X - C (perronEigenvalue M)) * Q ≠ 0 := ((monic_X_sub_C _).mul hQm).ne_zero
    have := rootMultiplicity_mul (x := perronEigenvalue M) hne
    rw [← hpQ, hmult, rootMultiplicity_X_sub_C_self] at this
    have hpos : 0 < Q.rootMultiplicity (perronEigenvalue M) :=
      (rootMultiplicity_pos hQm.ne_zero).2 (by rw [h0]; exact hr)
    omega
  -- `Q` has no positive root: such a root would be an eigenvalue with positive real part
  have hQpos : ∀ t : ℝ, 0 < t → ¬ Q.IsRoot t := by
    intro t ht hr
    have hmem : (t : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
      have : M.charpoly.eval t = 0 := by
        rw [hpQ, eval_mul, hr.eq_zero, mul_zero]
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, IsRoot.def, eval_map,
        show (t : ℂ) = algebraMap ℝ ℂ t from rfl, eval₂_at_apply, this, map_zero]
    have := hdom _ hmem (by rw [h0]; exact_mod_cast ht.ne')
    rw [h0, Complex.ofReal_re] at this
    linarith
  have hQev : 0 < Q.eval 0 := by
    by_contra hle
    push Not at hle
    rcases Nat.eq_zero_or_pos Q.natDegree with hd | hd
    · rw [eq_one_of_monic_natDegree_zero hQm hd, eval_one] at hle
      linarith
    · have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := Q)
        (natDegree_pos_iff_degree_pos.1 hd) (by rw [Polynomial.Monic.leadingCoeff hQm]; norm_num)
      obtain ⟨t₁, ht₁⟩ := (htend.eventually (eventually_ge_atTop 1)).exists_forall_of_atTop
      have ht1 : 1 ≤ Q.eval (max t₁ 1) := ht₁ _ (le_max_left _ _)
      obtain ⟨t, ht, hQt⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_right t₁ 1))
        Q.continuous.continuousOn ⟨hle, zero_le_one.trans ht1⟩
      rcases ht.1.lt_or_eq with htpos | ht0
      · exact hQpos t htpos hQt
      · exact hQ0 (by rw [ht0]; exact hQt)
  have hprod : (-1) ^ (Fintype.card ι - 1) * otherEigenvalueProd M = Q.eval 0 := by
    rw [otherEigenvalueProd_eq, ← mul_assoc, hs, one_mul]
  refine ⟨hprod ▸ hQev, fun τ hτ => ?_⟩
  have hother : otherEigenvalueProd M = (-1) ^ (Fintype.card ι - 1) * Q.eval 0 := by
    rw [otherEigenvalueProd_eq]
  rw [hother]
  rcases neg_one_pow_eq_or ℝ (Fintype.card ι - 1) with h1 | h1 <;> rw [h1] <;>
    rcases lt_or_gt_of_ne hτ with hτn | hτp
  · constructor
    · intro h
      nlinarith [inv_lt_zero.2 hτn]
    · intro h
      linarith
  · constructor
    · intro _
      linarith
    · intro _
      have := inv_pos.2 hτp
      positivity
  · constructor
    · intro _
      linarith
    · intro _
      have := inv_lt_zero.2 hτn
      nlinarith
  · constructor
    · intro h
      nlinarith [inv_pos.2 hτp]
    · intro h
      linarith

/-- **Gradient of the determinant Hamiltonian on the level set $H = 0$.** Let $E$ be a real
normed space (the phase space of $(\mathbf x, \mathbf p)$), and for $z \in E$ let $A(z)$ be a
real square matrix of size $d \ge 1$ with nonnegative off-diagonal entries and irreducible
off-diagonal support, and $D(z)$ a real diagonal matrix of the same size. Let $H(z)$ be the Perron
eigenvalue of $A(z) + D(z)$, the largest real part of its eigenvalues, and
$\lambda_2(z) \cdots \lambda_d(z)$ the product of its other eigenvalues. At a point $z_0$ where
$z \mapsto A(z) + D(z)$ is continuous, $H$ is differentiable and $H(z_0) = 0$, for a constant
$\tau \ne 0$ the derivative of the determinant Hamiltonian $\tau^{-1} \det(A(z) + D(z))$ at
$z_0$ is $c(z_0) = \tau^{-1} \lambda_2(z_0) \cdots \lambda_d(z_0)$ times the derivative of $H$;
in gradient form, $\nabla \widehat{\mathcal H} = c \nabla \mathcal H$ on
$\{\mathcal H = 0\}$. (The identity also holds for $\tau = 0$, with $0^{-1}$ read as $0$.)

Source: Derived here from the repository page [Perron-eigenvalue Hamiltonian and path
equivalence for stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
theorem hasFDerivAt_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty ι]
    {A : E → Matrix ι ι ℝ} {δ : E → ι → ℝ} (hA : ∀ z i j, i ≠ j → 0 ≤ A z i j)
    (hirr : ∀ z, IsSupportIrreducible (A z)) {z₀ : E}
    (hcont : ContinuousAt (fun z => A z + Matrix.diagonal (δ z)) z₀) {H' : E →L[ℝ] ℝ}
    (hH : HasFDerivAt (fun z => perronEigenvalue (A z + Matrix.diagonal (δ z))) H' z₀)
    (h0 : perronEigenvalue (A z₀ + Matrix.diagonal (δ z₀)) = 0) (τ : ℝ) :
    HasFDerivAt (fun z => τ⁻¹ * (A z + Matrix.diagonal (δ z)).det)
      ((τ⁻¹ * otherEigenvalueProd (A z₀ + Matrix.diagonal (δ z₀))) • H') z₀ := by
  set g := fun z => otherEigenvalueProd (A z + Matrix.diagonal (δ z))
  have hroot : ∀ z, (A z + Matrix.diagonal (δ z)).charpoly.IsRoot
      (perronEigenvalue (A z + Matrix.diagonal (δ z))) := fun z => by
    obtain ⟨-, -, -, -, -, -, hmult, -⟩ := perron_eigenvalue (hA z) (hirr z) (δ z) rfl
    exact (rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).1 (by rw [hmult]; exact one_pos)
  have hdet : ∀ z, (A z + Matrix.diagonal (δ z)).det =
      perronEigenvalue (A z + Matrix.diagonal (δ z)) * g z := fun z =>
    det_eq_perronEigenvalue_mul (hroot z)
  -- `g` is continuous at `z₀`, by synthetic division
  have hg : ContinuousAt g z₀ := by
    have hform : ∀ z, g z = (-1) ^ (Fintype.card ι - 1) * ∑ i ∈ Finset.Icc 1 (Fintype.card ι),
        perronEigenvalue (A z + Matrix.diagonal (δ z)) ^ (i - 1) *
          (A z + Matrix.diagonal (δ z)).charpoly.coeff i := by
      intro z
      simp only [g]
      rw [otherEigenvalueProd_eq, ← coeff_zero_eq_eval_zero, coeff_divByMonic_X_sub_C, zero_add,
        Matrix.charpoly_natDegree_eq_dim]
    rw [show g = _ from funext hform]
    refine continuousAt_const.mul (tendsto_finsetSum _ fun i _ => ?_)
    exact (hH.continuousAt.pow (i - 1)).mul
      (((continuous_charpoly_coeff i).continuousAt).comp hcont)
  have := (hasFDerivAt_mul_of_eq_zero hH h0 hg).const_mul τ⁻¹
  simp only [← hdet] at this
  convert this using 1
  rw [smul_smul]

/-- **Path equivalence.** Let $k \ge 0$; the phase space is $\mathbb R^k \times \mathbb R^k$
with points $z = (\mathbf x, \mathbf p)$. For each $z$ let $A(z)$ be a real square matrix of
size $d \ge 1$ with nonnegative off-diagonal entries and irreducible off-diagonal support, and
$D(z)$ a real diagonal matrix of the same size, with $z \mapsto A(z) + D(z)$ continuous. Let
$\mathcal H(z)$ be the Perron eigenvalue of $A(z) + D(z)$, assumed differentiable,
$\widehat{\mathcal H}(z) = \tau^{-1} \det(A(z) + D(z))$ for a constant $\tau$ with
$(-1)^{d - 1} \tau > 0$, and $c(z) = \tau^{-1} \lambda_2 \cdots \lambda_d$, the product of the
other eigenvalues of $A(z) + D(z)$ divided by $\tau$. The $\mathcal H$-system is
$\dot{\mathbf x} = \nabla_{\mathbf p} \mathcal H$, $\dot{\mathbf p} = -\nabla_{\mathbf x}
\mathcal H$, and the $\widehat{\mathcal H}$-system is the same with $\widehat{\mathcal H}$.

Let $z(t)$, $0 \le t < T$, be a bounded continuous solution of the $\mathcal H$-system on
$(0, T)$ whose initial value has $\mathcal H(z(0)) = 0$ (hence also
$\widehat{\mathcal H}(z(0)) = 0$). Let $\zeta$ be continuous on
$[0, \hat T]$, $\hat T > 0$, with $\zeta(0) = 0$, $\zeta(s) \in [0, T)$ for
$0 \le s < \hat T$, $\zeta(\hat T) = T$, and derivative $\zeta'(s) = c(z(\zeta(s)))$ for
$0 < s < \hat T$. Let $\hat z$ be such that every bounded function $v$, continuous on
$[0, \hat T)$, with $v(0) = z(0)$, that solves the $\widehat{\mathcal H}$-system on
$(0, \hat T)$ agrees with $\hat z$ on $(0, \hat T)$. Then $\zeta$ is strictly increasing on
$[0, \hat T]$, maps $(0, \hat T)$ bijectively onto $(0, T)$, $z \circ \zeta$ solves the
$\widehat{\mathcal H}$-system on $(0, \hat T)$, and $\hat z(s) = z(\zeta(s))$ for
$0 < s < \hat T$: the determinant Hamiltonian gives the same paths as the Perron eigenvalue.

Conventions: a solution on an open interval has a derivative, equal to the vector field, at every
time of the interval; norms on the phase space are maximum norms.

Source: as stated on the repository page [Perron-eigenvalue Hamiltonian and path
equivalence for stochastic hybrid
neurons](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/mathematical-neuroscience/spiking-neurons-coding-learning-and-control/channel-noise-induced-excitability-in-morris-lecar/perron-eigenvalue-hamiltonian-and-path-equivalence-for-stochastic-hybrid-neurons.md),
which credits [J. M. Newby, *Spontaneous excitability in the Morris–Lecar model with ion channel
noise* (appendix "Establishing path equivalence" (Perron–Frobenius lemma and path-equivalence
theorem))][newby2014spontaneous] (not read; unverified). -/
theorem path_equivalence {k : ℕ} [Nonempty ι]
    {A : (Fin k → ℝ) × (Fin k → ℝ) → Matrix ι ι ℝ} {δ : (Fin k → ℝ) × (Fin k → ℝ) → ι → ℝ}
    (hA : ∀ z i j, i ≠ j → 0 ≤ A z i j) (hirr : ∀ z, IsSupportIrreducible (A z))
    (hcont : Continuous fun z => A z + Matrix.diagonal (δ z))
    (hdiff : Differentiable ℝ fun z => perronEigenvalue (A z + Matrix.diagonal (δ z)))
    {τ : ℝ} (hτ : 0 < (-1) ^ (Fintype.card ι - 1) * τ)
    {T T' : ℝ} {z w : ℝ → (Fin k → ℝ) × (Fin k → ℝ)} {ζ : ℝ → ℝ}
    (hz0 : perronEigenvalue (A (z 0) + Matrix.diagonal (δ (z 0))) = 0)
    (hzc : ContinuousOn z (Ico 0 T)) (hzb : ∃ K, ∀ t ∈ Ico 0 T, ‖z t‖ ≤ K)
    (hz : ∀ t ∈ Ioo 0 T, HasDerivAt z
      (hamiltonianField (fun y => perronEigenvalue (A y + Matrix.diagonal (δ y))) (z t)) t)
    (hT' : 0 < T') (hζc : ContinuousOn ζ (Icc 0 T')) (hζ0 : ζ 0 = 0) (hζT : ζ T' = T)
    (hζmem : ∀ s ∈ Ico 0 T', ζ s ∈ Ico 0 T)
    (hζ : ∀ s ∈ Ioo 0 T', HasDerivAt ζ
      (τ⁻¹ * otherEigenvalueProd (A (z (ζ s)) + Matrix.diagonal (δ (z (ζ s))))) s)
    (hw : ∀ v : ℝ → (Fin k → ℝ) × (Fin k → ℝ), v 0 = z 0 → ContinuousOn v (Ico 0 T') →
      (∃ K, ∀ s ∈ Ico 0 T', ‖v s‖ ≤ K) →
      (∀ s ∈ Ioo 0 T', HasDerivAt v
        (hamiltonianField (fun y => τ⁻¹ * (A y + Matrix.diagonal (δ y)).det) (v s)) s) →
      ∀ s ∈ Ioo 0 T', v s = w s) :
    StrictMonoOn ζ (Icc 0 T') ∧ BijOn ζ (Ioo 0 T') (Ioo 0 T) ∧
      (∀ s ∈ Ioo 0 T', HasDerivAt (z ∘ ζ)
        (hamiltonianField (fun y => τ⁻¹ * (A y + Matrix.diagonal (δ y)).det) (z (ζ s))) s) ∧
      ∀ s ∈ Ioo 0 T', w s = z (ζ s) := by
  set Hf := fun y => perronEigenvalue (A y + Matrix.diagonal (δ y)) with hHf
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  -- `H` is conserved along the solution
  have hcons : ∀ t ∈ Ico 0 T, Hf (z t) = 0 := by
    intro t ht
    rcases ht.1.lt_or_eq with htpos | ht0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (Hf ∘ z)
        (fun s => fderiv ℝ Hf (z s) (hamiltonianField Hf (z s))) htpos
        ((hdiff.continuous.comp_continuousOn (hzc.mono fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩)))
        (fun s hs => (hdiff (z s)).hasFDerivAt.comp_hasDerivAt s
          (hz s ⟨hs.1, hs.2.trans ht.2⟩))
      rw [hamiltonianField_eq, apply_hamiltonianVector] at hslope
      have : (Hf ∘ z) t = (Hf ∘ z) 0 := by
        have h' := hslope.symm
        rw [div_eq_zero_iff] at h'
        rcases h' with h' | h'
        · linarith
        · linarith
      exact this.trans hz0
    · rw [← ht0]
      exact hz0
  -- on `H = 0`, `c > 0` and the two Hamiltonian fields differ by the factor `c`
  have hfield : ∀ y, Hf y = 0 →
      0 < τ⁻¹ * otherEigenvalueProd (A y + Matrix.diagonal (δ y)) ∧
        hamiltonianField (fun y => τ⁻¹ * (A y + Matrix.diagonal (δ y)).det) y =
          (τ⁻¹ * otherEigenvalueProd (A y + Matrix.diagonal (δ y))) • hamiltonianField Hf y := by
    intro y hy
    refine ⟨((otherEigenvalueProd_pos (hA y) (hirr y) (δ y) rfl hy).2 τ hτ0).2 hτ, ?_⟩
    rw [hamiltonianField_eq, hamiltonianField_eq,
      (hasFDerivAt_det hA hirr hcont.continuousAt (hdiff y).hasFDerivAt hy τ).fderiv]
    ext i <;> simp [smul_eq_mul]
  -- `ζ` is strictly increasing
  have hmono : StrictMonoOn ζ (Icc 0 T') := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 T') hζc
    intro s hs
    rw [interior_Icc] at hs
    rw [(hζ s hs).deriv]
    exact (hfield _ (hcons _ (hζmem s ⟨hs.1.le, hs.2⟩))).1
  have hmaps : MapsTo ζ (Ioo 0 T') (Ioo 0 T) := fun s hs =>
    ⟨hζ0 ▸ hmono ⟨le_rfl, hT'.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1,
      hζT ▸ hmono ⟨hs.1.le, hs.2.le⟩ ⟨hT'.le, le_rfl⟩ hs.2⟩
  -- `z ∘ ζ` solves the system of the determinant Hamiltonian
  have hsol : ∀ u ∈ Ioo 0 T', HasDerivAt (z ∘ ζ)
      (hamiltonianField (fun y => τ⁻¹ * (A y + Matrix.diagonal (δ y)).det) (z (ζ u))) u := by
    intro u hu
    have hu' := hmaps hu
    have hchain := (hz (ζ u) hu').scomp u (hζ u hu)
    rw [(hfield _ (hcons _ ⟨hu'.1.le, hu'.2⟩)).2]
    exact hchain
  refine ⟨hmono, ⟨hmaps, hmono.injOn.mono Ioo_subset_Icc_self, ?_⟩, hsol, ?_⟩
  · intro y hy
    obtain ⟨s, hs, hζs⟩ := intermediate_value_Icc hT'.le hζc
      ⟨hζ0.symm ▸ hy.1.le, hζT.symm ▸ hy.2.le⟩
    refine ⟨s, ⟨?_, ?_⟩, hζs⟩
    · rcases hs.1.lt_or_eq with h | h
      · exact h
      · rw [← h, hζ0] at hζs
        exact absurd hζs hy.1.ne
    · rcases hs.2.lt_or_eq with h | h
      · exact h
      · rw [h, hζT] at hζs
        exact absurd hζs hy.2.ne'
  · obtain ⟨K, hK⟩ := hzb
    intro s hs
    exact (hw (z ∘ ζ) (by simp [hζ0]) (hzc.comp (hζc.mono Ico_subset_Icc_self) hζmem)
      ⟨K, fun s hs => hK _ (hζmem s hs)⟩ hsol s hs).symm

end Domains.Biology.Neuroscience.PerronHamiltonian
