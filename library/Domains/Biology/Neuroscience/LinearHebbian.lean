/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential


/-!
# Linear Hebbian correlation plasticity

For a positive-dimensional real symmetric positive semidefinite correlation matrix, ordered
nonnegative eigenvalues, an orthonormal eigenbasis and a positive time constant, this module
constructs the unique forward solution of the linear Hebbian equation in both matrix-exponential
and eigenbasis form. A positive eigenvalue whose initial component is nonzero gives an exponential
lower bound and unbounded norm growth. Strict dominance of the leading eigenvalue, with a nonzero
leading initial component, gives alignment with the signed leading eigenvector.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2,
Eqs. (8.5)–(8.11), https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/;
W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*, Cambridge University
Press, 2014, Ch. 19, §19.3.2, https://doi.org/10.1017/CBO9781107447615.
-/

@[expose] public section

namespace Domains.Biology.LinearHebbian

open Matrix Filter Topology
open scoped InnerProductSpace

private noncomputable def hebbianCurve (n : ℕ)
    (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (τ : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ k, (⟪e k, w₀⟫_ℝ * Real.exp (lam k * t / τ)) • e k

private noncomputable def matrixAction (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 Q)

private lemma matrixAction_apply (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixAction n Q x = WithLp.toLp 2 (Q *ᵥ ⇑x) := rfl

private lemma curve_initial (n : ℕ) (lam : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (τ : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) : hebbianCurve n lam e τ w₀ 0 = w₀ := by
  simpa [hebbianCurve] using e.sum_repr' w₀

private lemma curve_coordinate (n : ℕ) (lam : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (τ : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (k : Fin n) :
    ⟪e k, hebbianCurve n lam e τ w₀ t⟫_ℝ =
      ⟪e k, w₀⟫_ℝ * Real.exp (lam k * t / τ) := by
  simp [hebbianCurve, inner_sum, inner_smul_right, e.inner_eq_ite]

private lemma curve_derivative (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hEigen : ∀ k, Q *ᵥ ⇑(e k) = lam k • ⇑(e k))
    (τ : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (hebbianCurve n lam e τ w₀)
      (τ⁻¹ • matrixAction n Q (hebbianCurve n lam e τ w₀ t)) t := by
  have hd (k : Fin n) : HasDerivAt
      (fun s : ℝ => (⟪e k, w₀⟫_ℝ * Real.exp (lam k * s / τ)) • e k)
      ((⟪e k, w₀⟫_ℝ * (Real.exp (lam k * t / τ) * (lam k / τ))) • e k) t := by
    simpa using (((hasDerivAt_id t).const_mul (lam k)).div_const τ).exp.const_mul
      ⟪e k, w₀⟫_ℝ |>.smul_const (e k)
  have he (k : Fin n) : matrixAction n Q (e k) = lam k • e k := by
    exact congrArg (WithLp.toLp 2) (hEigen k)
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hd k) using 1
  · rfl
  · simp only [hebbianCurve, map_sum, map_smul, he, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simp only [div_eq_mul_inv]
    ring

private lemma forward_unique (n : ℕ) (A : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n)) (f g : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : IsIntegralCurveOn f (fun _ x => A x) (Set.Ici 0))
    (hg : IsIntegralCurveOn g (fun _ x => A x) (Set.Ici 0)) (h0 : f 0 = g 0) :
    Set.EqOn f g (Set.Ici 0) := by
  intro t ht
  have hEq := ODE_solution_unique_of_mem_Icc_right (v := fun _ x => A x)
    (a := 0) (b := t) (s := fun _ => Set.univ)
    (fun _ _ => A.lipschitzWith.lipschitzOnWith)
    (hf.continuousOn.mono (fun _ hx => hx.1))
    (fun s hs => (hf s hs.1).mono (fun _ hx => hs.1.trans hx))
    (fun _ _ => Set.mem_univ _)
    (hg.continuousOn.mono (fun _ hx => hx.1))
    (fun s hs => (hg s hs.1).mono (fun _ hx => hs.1.trans hx))
    (fun _ _ => Set.mem_univ _) h0
  exact hEq ⟨ht, le_rfl⟩

set_option backward.isDefEq.respectTransparency false in
open scoped Norms.Operator in
private lemma matrix_curve_derivative (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (w₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => WithLp.toLp 2 (NormedSpace.exp ((s / τ) • Q) *ᵥ ⇑w₀))
      (τ⁻¹ • matrixAction n Q
        (WithLp.toLp 2 (NormedSpace.exp ((t / τ) • Q) *ᵥ ⇑w₀))) t := by
  let B : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun M => WithLp.toLp 2 (M *ᵥ ⇑w₀)
      map_add' := fun M N => by simp [add_mulVec, WithLp.toLp_add]
      map_smul' := fun c M => by simp [smul_mulVec] }
  let C := LinearMap.toContinuousLinearMap B
  have hm : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s / τ) • Q))
      ((1 / τ) • (Q * NormedSpace.exp ((t / τ) • Q))) t := by
    have hi : HasDerivAt (fun s : ℝ => s / τ) (1 / τ) t := by
      simpa using (hasDerivAt_id t).div_const τ
    simpa only [Function.comp_def] using
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q (t / τ)).scomp t hi
  have hd := C.hasFDerivAt.comp_hasDerivAt t hm
  rw [C.map_smul] at hd
  change HasDerivAt (fun s : ℝ => WithLp.toLp 2
    (NormedSpace.exp ((s / τ) • Q) *ᵥ ⇑w₀))
    ((1 / τ) • WithLp.toLp 2 ((Q * NormedSpace.exp ((t / τ) • Q)) *ᵥ ⇑w₀)) t at hd
  simpa only [one_div, matrixAction_apply, Matrix.mulVec_mulVec] using hd

private lemma curve_growth (n : ℕ) (lam : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (τ : ℝ) (hτ : 0 < τ) (w₀ : EuclideanSpace ℝ (Fin n))
    (k : Fin n) (hk : 0 < lam k) (hc : ⟪e k, w₀⟫_ℝ ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → |⟪e k, w₀⟫_ℝ| * Real.exp (lam k * t / τ) ≤
      ‖hebbianCurve n lam e τ w₀ t‖) ∧
    Tendsto (fun t => ‖hebbianCurve n lam e τ w₀ t‖) atTop atTop := by
  have hb (t : ℝ) : |⟪e k, w₀⟫_ℝ| * Real.exp (lam k * t / τ) ≤
      ‖hebbianCurve n lam e τ w₀ t‖ := by
    simpa [curve_coordinate, abs_mul, Real.exp_pos, le_of_lt, e.norm_eq_one] using
      abs_real_inner_le_norm (e k) (hebbianCurve n lam e τ w₀ t)
  refine ⟨fun t _ => hb t, ?_⟩
  have hr : Tendsto (fun t : ℝ => lam k * t / τ) atTop atTop := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      tendsto_id.const_mul_atTop (div_pos hk hτ)
  exact tendsto_atTop_mono hb
    ((Real.tendsto_exp_atTop.comp hr).const_mul_atTop (abs_pos.mpr hc))

private lemma curve_alignment (n : ℕ) (lam : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (τ : ℝ) (hτ : 0 < τ) (w₀ : EuclideanSpace ℝ (Fin n)) (first : Fin n)
    (hgap : ∀ k : Fin n, k ≠ first → lam k < lam first)
    (hc : ⟪e first, w₀⟫_ℝ ≠ 0) :
    Tendsto (fun t => ‖hebbianCurve n lam e τ w₀ t‖⁻¹ • hebbianCurve n lam e τ w₀ t)
      atTop (𝓝 ((SignType.sign ⟪e first, w₀⟫_ℝ : ℝ) • e first)) := by
  let u := fun t : ℝ => ∑ k,
    (⟪e k, w₀⟫_ℝ * Real.exp ((lam k - lam first) * t / τ)) • e k
  have hu : Tendsto u atTop (𝓝 (⟪e first, w₀⟫_ℝ • e first)) := by
    have ht (k : Fin n) : Tendsto
        (fun t : ℝ => (⟪e k, w₀⟫_ℝ * Real.exp ((lam k - lam first) * t / τ)) • e k)
        atTop (𝓝 (if k = first then ⟪e first, w₀⟫_ℝ • e first else 0)) := by
      by_cases hk : k = first
      · subst k
        simp
      · have hr : Tendsto (fun t : ℝ => (lam k - lam first) * t / τ) atTop atBot := by
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
            tendsto_id.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr (hgap k hk)) hτ)
        simpa [hk] using
          (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hr)).smul
            (tendsto_const_nhds (x := e k))
    simpa [u] using tendsto_finsetSum Finset.univ (fun k _ => ht k)
  have hlim : ⟪e first, w₀⟫_ℝ • e first ≠ 0 :=
    smul_ne_zero hc (norm_ne_zero_iff.mp (by rw [e.norm_eq_one]; exact one_ne_zero))
  have hn := (hu.norm.inv₀ (norm_ne_zero_iff.mpr hlim)).smul hu
  have heq (t : ℝ) : hebbianCurve n lam e τ w₀ t =
      Real.exp (lam first * t / τ) • u t := by
    simp only [hebbianCurve, u, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    calc
      ⟪e k, w₀⟫_ℝ * Real.exp (lam k * t / τ) =
          ⟪e k, w₀⟫_ℝ * Real.exp (lam first * t / τ + (lam k - lam first) * t / τ) := by
        congr 2
        ring
      _ = Real.exp (lam first * t / τ) *
          (⟪e k, w₀⟫_ℝ * Real.exp ((lam k - lam first) * t / τ)) := by
        rw [Real.exp_add]
        ring
  have hnormalize (t : ℝ) :
      ‖hebbianCurve n lam e τ w₀ t‖⁻¹ • hebbianCurve n lam e τ w₀ t = ‖u t‖⁻¹ • u t := by
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      _root_.mul_inv_rev, smul_smul]
    simp [Real.exp_ne_zero]
  have hsign : ‖⟪e first, w₀⟫_ℝ • e first‖⁻¹ • (⟪e first, w₀⟫_ℝ • e first) =
      (SignType.sign ⟪e first, w₀⟫_ℝ : ℝ) • e first := by
    rw [norm_smul, e.norm_eq_one, mul_one, Real.norm_eq_abs, smul_smul]
    congr 1
    calc
      |⟪e first, w₀⟫_ℝ|⁻¹ * ⟪e first, w₀⟫_ℝ =
          ⟪e first, w₀⟫_ℝ / |⟪e first, w₀⟫_ℝ| := by ring
      _ = (SignType.sign ⟪e first, w₀⟫_ℝ : ℝ) :=
        (div_eq_iff (abs_ne_zero.mpr hc)).mpr (sign_mul_abs _).symm
  simpa only [hnormalize, hsign] using hn

/-- **Linear Hebbian correlation plasticity and unbounded norm growth.** For any real matrix `Q`
diagonalized by an orthonormal eigenbasis `e` with real eigenvalues `lam` (no separate
positive-semidefiniteness, monotonicity, or nonnegativity hypotheses are needed), the averaged
linear Hebbian equation `τ w' = Q w`, with `τ > 0`,
has a unique global forward solution from `w₀`. It is both the matrix-exponential solution and
the eigenbasis expansion. Every nonzero initial component in a positive eigenspace gives an
exponential lower bound on the Euclidean norm and forces that norm to tend to infinity.
If the eigenvalue at the first index strictly exceeds every other eigenvalue and its initial
component is nonzero, the normalized solution tends to the signed eigenvector at that index.

Here `Q` represents the uncentered second moment `E[u uᵀ]`: for the response `v = wᵀ u`,
averaging gives `E[v u] = Q w`. This deterministic statement uses the resulting matrix data.
The dimension is positive, derivatives are taken within `[0, ∞)`, and uniqueness is on that
half-line. Strict dominance over every other eigenvalue expresses simplicity also in dimension
one, where there is no second eigenvalue.

Dayan–Abbott and Gerstner et al. assume a positive semidefinite correlation matrix and
eigenvalue ordering; the more general statement without those assumptions is derived here.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001, Ch. 8, §8.2,
Eqs. (8.5)–(8.11), https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/;
W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*, Cambridge University
Press, 2014, Ch. 19, §19.3.2, https://doi.org/10.1017/CBO9781107447615. -/
public theorem linear_hebbian_solution_growth_and_alignment
    (n : ℕ) (hn : 0 < n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hEigen : ∀ k, Q *ᵥ ⇑(e k) = lam k • ⇑(e k))
    (τ : ℝ) (hτ : 0 < τ) (w₀ : EuclideanSpace ℝ (Fin n)) :
    let first : Fin n := ⟨0, hn⟩
    let field := fun (_ : ℝ) (x : EuclideanSpace ℝ (Fin n)) =>
      τ⁻¹ • WithLp.toLp 2 (Q *ᵥ ⇑x)
    ∃ w : ℝ → EuclideanSpace ℝ (Fin n),
      w 0 = w₀ ∧
      IsIntegralCurveOn w field (Set.Ici 0) ∧
      (∀ z : ℝ → EuclideanSpace ℝ (Fin n),
        z 0 = w₀ → IsIntegralCurveOn z field (Set.Ici 0) → Set.EqOn z w (Set.Ici 0)) ∧
      (∀ t : ℝ, 0 ≤ t →
        w t = WithLp.toLp 2 (NormedSpace.exp ((t / τ) • Q) *ᵥ ⇑w₀) ∧
        w t = ∑ k, (⟪e k, w₀⟫_ℝ * Real.exp (lam k * t / τ)) • e k) ∧
      (∀ k : Fin n, 0 < lam k → ⟪e k, w₀⟫_ℝ ≠ 0 →
        (∀ t : ℝ, 0 ≤ t → |⟪e k, w₀⟫_ℝ| * Real.exp (lam k * t / τ) ≤ ‖w t‖) ∧
        Tendsto (fun t => ‖w t‖) atTop atTop) ∧
      ((∀ k : Fin n, k ≠ first → lam k < lam first) → ⟪e first, w₀⟫_ℝ ≠ 0 →
        Tendsto (fun t => ‖w t‖⁻¹ • w t) atTop
          (𝓝 ((SignType.sign ⟪e first, w₀⟫_ℝ : ℝ) • e first)))
    := by
  let w := hebbianCurve n lam e τ w₀
  let A := τ⁻¹ • matrixAction n Q
  have hw : IsIntegralCurveOn w (fun _ x => A x) (Set.Ici 0) :=
    fun t _ => (curve_derivative n Q lam e hEigen τ w₀ t).hasDerivWithinAt
  have h0 : w 0 = w₀ := curve_initial n lam e τ w₀
  refine ⟨w, h0, hw, ?_, ?_, ?_, ?_⟩
  · intro z hz hzc
    exact forward_unique n A z w hzc hw (hz.trans h0.symm)
  · intro t ht
    refine ⟨?_, rfl⟩
    let z := fun s : ℝ => WithLp.toLp 2 (NormedSpace.exp ((s / τ) • Q) *ᵥ ⇑w₀)
    have hz : IsIntegralCurveOn z (fun _ x => A x) (Set.Ici 0) :=
      fun s _ => (matrix_curve_derivative n Q τ w₀ s).hasDerivWithinAt
    have hz0 : z 0 = w₀ := by simp [z]
    exact (forward_unique n A z w hz hw (hz0.trans h0.symm) ht).symm
  · intro k hk hc
    exact curve_growth n lam e τ hτ w₀ k hk hc
  · intro hgap hc
    exact curve_alignment n lam e τ hτ w₀ ⟨0, hn⟩ hgap hc

end Domains.Biology.LinearHebbian
