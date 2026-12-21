/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.MorseTheorySharedDefs
public import MathlibExt.Geometry.Manifold.MorseTheory
import MathlibExt.Geometry.Manifold.MorseChartLemma

/-!
# Morse charts at nondegenerate critical points

Let $f$ be a Morse function on a smooth boundaryless manifold $M$ modelled on a finite-dimensional
real normed space $E$ of dimension $n$, and let $p$ be a critical point of $f$. We prove the
manifold form of the Morse lemma: there is a smooth chart $\varphi$ of $M$ around $p$, with values
in $\mathbb{R}^n$ and $\varphi(p) = 0$, in which
$$f = f(p) - x_1^2 - \dots - x_\lambda^2 + x_{\lambda+1}^2 + \dots + x_n^2$$
on the whole domain of $\varphi$, where $\lambda$ is the Morse index of $f$ at $p$, the largest
dimension of a subspace on which the Hessian of $f$ in the chart at $p$ is negative definite.

## Strategy

1. The Morse lemma in a chart gives an integer $k \le n$ and a map $\psi \colon E \to
   \mathbb{R}^n$, a local diffeomorphism at $e(p)$ for the extended chart $e$ at $p$, with
   $\psi(e(p)) = 0$ and $f \circ e^{-1} = f(p) + Q_k \circ \psi$ near $e(p)$, where $Q_k$ is the
   Morse quadratic form with $k$ negative squares; moreover $\psi \circ e$ is a local
   diffeomorphism at $p$ and $f = f(p) + Q_k \circ \psi \circ e$ on an open neighbourhood $U$
   of $p$.
2. Second-order chain rule: since $DQ_k(0) = 0$, the Hessian of $f \circ e^{-1}$ at $e(p)$ is
   $(a, b) \mapsto D^2 Q_k(0)(D\psi(e(p)) a, D\psi(e(p)) b)$, and $D^2Q_k(0)(a, a)$ is twice
   $-a_1^2 - \dots - a_k^2 + a_{k+1}^2 + \dots + a_n^2$. As this Hessian is nondegenerate,
   $D\psi(e(p))$ is injective, hence a linear isomorphism $E \to \mathbb{R}^n$.
3. Sylvester's law of inertia: pulling back through $D\psi(e(p))$, the span of the first $k$
   coordinate vectors is a $k$-dimensional subspace on which the chart Hessian of $f$ is negative
   definite, and the projection to the first $k$ coordinates is injective on any subspace where the
   Hessian is negative definite. Hence the Morse index of $f$ at $p$ equals $k$.
4. The chart is the local diffeomorphism $\psi \circ e$, restricted to $U$.

## References

* [J. Milnor, *Morse Theory* (§1 and Lemma 2.2)][milnor1963morse]: the index of a nondegenerate
  critical point and the Morse lemma.
-/

@[expose] public section

open scoped ContDiff Manifold Topology

namespace MathlibExt.Geometry.Manifold.MorseInequalities

open MathlibExt.Geometry.MorseTheoryShared MathlibExt.Geometry.Manifold.MorseTheoryWanted

open Set

section Euclidean

-- The sign of the `i`-th square in the Morse quadratic form with `k` negative squares.
private def mcSgn (k : ℕ) {n : ℕ} (i : Fin n) : ℝ := if (i : ℕ) < k then -1 else 1

-- The derivative of the Morse quadratic form, as a function of the base point.
private noncomputable def mcQD (k n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, (2 * mcSgn k i) •
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

private lemma mcQD_apply (k n : ℕ) (u w : EuclideanSpace ℝ (Fin n)) :
    mcQD k n u w = ∑ i : Fin n, 2 * mcSgn k i * (u i * w i) := by
  simp [mcQD, mul_assoc]

private lemma mc_hasFDerivAt_morseQuadratic (k n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (morseQuadratic k n) (mcQD k n x) x := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) =>
          mcSgn k i * (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v ^ 2)
        (mcSgn k i • (2 • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x ^
          (2 - 1)) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) x :=
    fun i _ => (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt).pow
      2).const_mul (mcSgn k i)
  convert HasFDerivAt.fun_sum h using 1
  · funext v
    simp [morseQuadratic, mcSgn]
  · ext w
    simp only [mcQD_apply, PiLp.proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul,
      Nat.cast_ofNat, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

-- Second-order chain rule at a critical point of the Morse quadratic form: if `F` agrees near
-- `z0` with a constant plus `Q_k ∘ ψ` and `ψ z0 = 0`, its Hessian at `z0` is the pullback of the
-- Hessian of `Q_k` by the derivative of `ψ`.
private lemma mc_hess_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
    {ψ : E → EuclideanSpace ℝ (Fin n)} {z0 : E}
    (hψ : ContDiffAt ℝ 2 ψ z0) (hψ0 : ψ z0 = 0) {F : E → ℝ} {c : ℝ}
    (hF : F =ᶠ[𝓝 z0] fun x => c + morseQuadratic k n (ψ x)) (a b : E) :
    fderiv ℝ (fderiv ℝ F) z0 a b = mcQD k n (fderiv ℝ ψ z0 a) (fderiv ℝ ψ z0 b) := by
  have hev : ∀ᶠ x in 𝓝 z0, DifferentiableAt ℝ ψ x :=
    (hψ.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have hfd : fderiv ℝ F =ᶠ[𝓝 z0] fun x =>
      ContinuousLinearMap.comp (mcQD k n (ψ x)) (fderiv ℝ ψ x) := by
    filter_upwards [hF.fderiv (𝕜 := ℝ), hev] with x hx hxd
    rw [hx]
    have : (fun x => c + morseQuadratic k n (ψ x)) = fun x => c + (morseQuadratic k n ∘ ψ) x :=
      rfl
    rw [this, fderiv_const_add]
    exact ((mc_hasFDerivAt_morseQuadratic k n (ψ x)).comp x hxd.hasFDerivAt).fderiv
  rw [hfd.fderiv_eq]
  have h1 : HasFDerivAt (fun x => mcQD k n (ψ x)) ((mcQD k n).comp (fderiv ℝ ψ z0)) z0 :=
    (mcQD k n).hasFDerivAt.comp z0 (hψ.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z0) z0 :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  rw [(h1.clm_comp h2).fderiv]
  simp [hψ0]

-- Sylvester's law of inertia for the diagonal form with `k` negative squares, pulled back by a
-- linear isomorphism `M`: the largest dimension of a negative definite subspace is `k`.
private lemma mc_index_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
    (hk : k ≤ n) (M : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (q : E → ℝ) (hq : ∀ v, q v = ∑ i : Fin n, 2 * mcSgn k i * (M v i * M v i)) :
    sSup {m : ℕ | ∃ S : Submodule ℝ E, Module.finrank ℝ S = m ∧
      ∀ v ∈ S, v ≠ 0 → q v < 0} = k := by
  apply IsGreatest.csSup_eq
  constructor
  · let ι : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun c => WithLp.toLp 2 (fun j : Fin n => if h : (j : ℕ) < k then c ⟨j, h⟩ else 0)
        map_add' := by
          intro c d
          ext j
          by_cases h : (j : ℕ) < k <;> simp [h]
        map_smul' := by
          intro r c
          ext j
          by_cases h : (j : ℕ) < k <;> simp [h] }
    have hι : ∀ (c : Fin k → ℝ) (i : Fin k), ι c (Fin.castLE hk i) = c i := by
      intro c i
      simp [ι, i.is_lt]
    have hιz : ∀ (c : Fin k → ℝ) (j : Fin n), ¬ (j : ℕ) < k → ι c j = 0 := by
      intro c j hj
      simp [ι, hj]
    have hιinj : Function.Injective ι := by
      intro c d hcd
      funext i
      rw [← hι c i, ← hι d i, hcd]
    let J : (Fin k → ℝ) →ₗ[ℝ] E := M.symm.toLinearMap ∘ₗ ι
    have hJ : Function.Injective J := M.symm.injective.comp hιinj
    refine ⟨LinearMap.range J, by rw [LinearMap.finrank_range_of_inj hJ]; simp, ?_⟩
    rintro v ⟨c, rfl⟩ hv
    have hMJ : M (J c) = ι c := by simp [J]
    rw [hq, hMJ]
    have hc : ∃ i, c i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      have : c = 0 := funext hcon
      rw [this, map_zero]
    obtain ⟨i, hi⟩ := hc
    have hsum : ∑ j : Fin n, 2 * mcSgn k j * (ι c j * ι c j) <
        ∑ _j : Fin n, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : (j : ℕ) < k
        · simp only [mcSgn, hj, ↓reduceIte]
          nlinarith [mul_self_nonneg (ι c j)]
        · rw [hιz c j hj]
          simp
      · refine ⟨Fin.castLE hk i, Finset.mem_univ _, ?_⟩
        have hlt : ((Fin.castLE hk i : Fin n) : ℕ) < k := by simp [i.is_lt]
        simp only [mcSgn, hlt, ↓reduceIte, hι c i]
        have : 0 < c i * c i := mul_self_pos.mpr hi
        nlinarith
    simpa using hsum
  · rintro m ⟨S, rfl, hS⟩
    let P : E →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v i => M v (Fin.castLE hk i)
        map_add' := by
          intro v w
          funext i
          simp
        map_smul' := by
          intro r v
          funext i
          simp }
    have hinj : Function.Injective (P ∘ₗ S.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨v, hvS⟩ hv0
      by_contra hne
      have hneg := hS v hvS (fun h => hne (Subtype.ext h))
      have hPv : ∀ i : Fin k, M v (Fin.castLE hk i) = 0 := fun i => congrFun hv0 i
      rw [hq] at hneg
      have hnn : 0 ≤ ∑ j : Fin n, 2 * mcSgn k j * (M v j * M v j) := by
        apply Finset.sum_nonneg
        intro j _
        by_cases hj : (j : ℕ) < k
        · have : M v j = 0 := hPv ⟨j, hj⟩
          rw [this]
          simp
        · simp only [mcSgn, hj, ↓reduceIte]
          nlinarith [mul_self_nonneg (M v j)]
      linarith
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this

end Euclidean

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] in
-- The restriction of a partial diffeomorphism to an open subset of its domain.
private lemma mc_restr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞) (U : Set M) (hU : IsOpen U) :
    ∃ Ψ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞, Ψ.source = Φ.source ∩ U ∧ ∀ x, Ψ x = Φ x :=
  ⟨{ toPartialEquiv := (Φ.toOpenPartialHomeomorph.restrOpen U hU).toPartialEquiv
     open_source := (Φ.toOpenPartialHomeomorph.restrOpen U hU).open_source
     open_target := (Φ.toOpenPartialHomeomorph.restrOpen U hU).open_target
     contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono fun _ hx => hx.1
     contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono fun _ hy => hy.1 }, rfl, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] in
-- A local diffeomorphism at `p` agrees with a partial diffeomorphism on the domain of the latter.
private lemma mc_partialDiffeomorph_of_isLocalDiffeomorphAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F} {p : M}
    (hφ : IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ φ p) :
    ∃ Φ : PartialDiffeomorph I 𝓘(ℝ, F) M F ∞, p ∈ Φ.source ∧ EqOn φ Φ Φ.source := by
  refine ⟨hφ.localInverse.symm, hφ.localInverse_mem_target, fun x hx => ?_⟩
  have hy : hφ.localInverse.symm x ∈ hφ.localInverse.source :=
    hφ.localInverse.map_target hx
  have h1 := hφ.localInverse_right_inv hy
  have h2 : hφ.localInverse.toPartialEquiv (hφ.localInverse.symm.toPartialEquiv x) = x :=
    hφ.localInverse.right_inv hx
  rw [h2] at h1
  exact h1

end Chart

/-- **Morse charts.** Let $M$ be a smooth manifold without boundary modelled on a
finite-dimensional real normed space $E$ of dimension $n$, let $f \colon M \to \mathbb{R}$ be a
Morse function and let $p$ be a critical point of $f$, with Morse index $\lambda$. Then
$\lambda \le n$, and there is a smooth chart $\varphi \colon U \to \mathbb{R}^n$ of $M$, a
diffeomorphism from an open neighbourhood $U$ of $p$ onto an open subset of $\mathbb{R}^n$, with
$\varphi(p) = 0$ and
$$f(x) = f(p) - \varphi_1(x)^2 - \dots - \varphi_\lambda(x)^2 + \varphi_{\lambda+1}(x)^2 + \dots
  + \varphi_n(x)^2$$
for every $x \in U$.

Source: [J. Milnor, *Morse Theory* (Lemma 2.2)][milnor1963morse]. -/
theorem exists_morseChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction I f) {p : M} (hp : IsCriticalPoint I f p) :
    ∃ φ : PartialDiffeomorph I
        (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
        M (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
      p ∈ φ.source ∧ φ p = 0 ∧ morseIndex I f p ≤ Module.finrank ℝ E ∧
      ∀ x ∈ φ.source,
        f x = f p + morseQuadratic (morseIndex I f p) (Module.finrank ℝ E) (φ x) := by
  have hp' : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hcrit := fderiv_comp_extChartAt_symm_eq_zero hf.smooth hp' hp
  have hLH : ∀ v w : E, localHessian I f p ![v, w] =
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p) v w := fun v w =>
    iteratedFDeriv_two_apply (f ∘ (extChartAt I p).symm) (extChartAt I p p) ![v, w]
  have hnd : ∀ v : E, (∀ w : E, fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm))
      (extChartAt I p p) v w = 0) → v = 0 := fun v hv =>
    (hf.nondegenerate p hp).2 v fun w => (hLH v w).trans (hv w)
  obtain ⟨k, hk, ψ, hψ, hψ0, hev, hφ, U, hUopen, hpU, hform⟩ :=
    exists_morseQuadratic_normalForm_extChartAt hf.smooth hp' hcrit hnd
  -- The Hessian in the chart is the pullback of the Hessian of `Q_k` by the derivative of `ψ`,
  -- which is therefore a linear isomorphism; Sylvester's law of inertia gives the index.
  have hψ2 : ContDiffAt ℝ 2 ψ (extChartAt I p p) :=
    (contMDiffAt_iff_contDiffAt.mp hψ.contMDiffAt).of_le (by simp)
  have hH : ∀ a b : E,
      fderiv ℝ (fderiv ℝ (f ∘ (extChartAt I p).symm)) (extChartAt I p p) a b =
        mcQD k (Module.finrank ℝ E) (fderiv ℝ ψ (extChartAt I p p) a)
          (fderiv ℝ ψ (extChartAt I p p) b) :=
    mc_hess_comp hψ2 hψ0 hev
  have hDinj : Function.Injective (fderiv ℝ ψ (extChartAt I p p)) := by
    intro a b hab
    refine sub_eq_zero.mp (hnd (a - b) fun w => ?_)
    rw [hH, map_sub, hab, sub_self, map_zero, zero_apply]
  let D : E →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (fderiv ℝ ψ (extChartAt I p p)).toLinearMap
  have hDsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hDinj
  let Ml : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    LinearEquiv.ofBijective D ⟨hDinj, hDsurj⟩
  have hidx : morseIndex I f p = k := by
    unfold morseIndex
    refine mc_index_eq hk Ml (fun v => localHessian I f p ![v, v]) fun v => ?_
    rw [hLH, hH, mcQD_apply]
    rfl
  obtain ⟨Φ, hpΦ, hφΦ⟩ := mc_partialDiffeomorph_of_isLocalDiffeomorphAt hφ
  obtain ⟨Ψ, hΨsrc, hΨ⟩ := mc_restr Φ U hUopen
  refine ⟨Ψ, by rw [hΨsrc]; exact ⟨hpΦ, hpU⟩, ?_, by rw [hidx]; exact hk, ?_⟩
  · rw [hΨ, ← hφΦ hpΦ]
    exact hψ0
  · intro x hx
    rw [hΨsrc] at hx
    rw [hidx, hΨ, ← hφΦ hx.1]
    exact hform x hx.2

end MathlibExt.Geometry.Manifold.MorseInequalities
