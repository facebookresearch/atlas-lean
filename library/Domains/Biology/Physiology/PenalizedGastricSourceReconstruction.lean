/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Penalized estimators for cutaneous gastric source reconstruction

The forward model, the four penalties and their objective, and the estimator sets themselves,
defined as the global minimizers of the objective paired with their source activity. -/

@[expose] public section

namespace WantedExt.Biology.PenalizedGastricSourceReconstructionWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-- The forward matrix of dipoles in a homogeneous volume conductor: for a conductivity $\sigma$ and
$N \times D$ matrices $r$ of source–electrode distances and $\theta$ of angles (the angle between
dipole $i$, oriented along the organoaxial curve, and its direction to electrode $n$), the entry
$(n, i)$ is $\cos\theta_{n,i} / (4\pi\sigma r_{n,i}^2)$, and $0$ when $\sigma r_{n,i}^2 = 0$. -/
noncomputable def forwardMatrix {N D : ℕ} (σ : ℝ)
    (r θ : Matrix (Fin N) (Fin D) ℝ) : Matrix (Fin N) (Fin D) ℝ :=
  fun n i => Real.cos (θ n i) / (4 * Real.pi * σ * r n i ^ 2)

/-- The source activity $X = H^{\mathsf T} W$ of a $K \times D$ basis matrix $H$ and a $K \times T$
weight matrix $W$: the $D \times T$ matrix with $X_{i,t} = \sum_k H_{k,i} W_{k,t}$. -/
noncomputable def sourceActivity {D K T : ℕ}
    (H : Matrix (Fin K) (Fin D) ℝ) (W : Matrix (Fin K) (Fin T) ℝ) :
    Matrix (Fin D) (Fin T) ℝ :=
  fun i t => (H.transpose.mulVec (fun k => W k t)) i

/-- The temporal first difference of a $K \times T$ weight matrix $W$ at weight $k$ and time $t$:
$W_{k,0}$ at $t = 0$ (the initial difference is the initial weight, rather than zero) and
$W_{k,t} - W_{k,t-1}$ for $t \ge 1$. -/
noncomputable def temporalDifference {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ)
    (k : Fin K) (t : Fin T) : ℝ :=
  if t.val = 0 then W k t
  else W k t - W k ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le t.val 1) t.isLt⟩

/-- The Tikhonov penalty with the source's choice of identity regularizer $\Gamma = I$: the sum of
the squared entries of a $K \times T$ weight matrix,
$\sum_t \sum_k W_{k,t}^2 = \sum_t \|w(t)\|_2^2$. -/
noncomputable def tikhonovPenalty {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ t, ∑ k, W k t ^ 2

/-- The sum of the columnwise ℓ₁ norms, giving the LASSO objective. -/
noncomputable def lassoPenalty {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ t, ∑ k, |W k t|

/-- The Gaussian random-walk penalty, including the initial squared norm:
$\sum_t \sum_k d_k(t)^2 = \|w(0)\|_2^2 + \sum_{t \ge 1} \|w(t) - w(t-1)\|_2^2$, where $d$ is the
temporal difference (`temporalDifference`). -/
noncomputable def randomWalkPenalty {K T : ℕ} (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ t, ∑ k, temporalDifference W k t ^ 2

/-- The group-sparsity penalty of temporal differences, one group per weight across all times:
$\sum_k \big(\sum_t d_k(t)^2\big)^{1/2}$, where $d$ is the temporal difference
(`temporalDifference`: $d_k(0) = W_{k,0}$ and $d_k(t) = W_{k,t} - W_{k,t-1}$ for $t \ge 1$). -/
noncomputable def groupDifferencePenalty {K T : ℕ}
    (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  ∑ k, Real.sqrt (∑ t, temporalDifference W k t ^ 2)

/-- Indices 0, 1, 2 and 3 select Tikhonov, LASSO, random walk and group differences. -/
noncomputable def penalty {K T : ℕ} (p : Fin 4) (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  match p.val with
  | 0 => tikhonovPenalty W
  | 1 => lassoPenalty W
  | 2 => randomWalkPenalty W
  | _ => groupDifferencePenalty W

/-- The penalized objective of a $K \times T$ weight matrix $W$, for observations $Y$
($N \times T$), a forward matrix $A$ ($N \times D$), a basis $H$ ($K \times D$), a coefficient
$\lambda$ and a penalty index $p$:
$\sum_t \sum_n \big(Y_{n,t} - (A H^{\mathsf T} W)_{n,t}\big)^2 + \lambda\, \mathrm{penalty}_p(W)$,
the squared Euclidean residual summed over the observation times plus $\lambda$ times the selected
penalty. -/
noncomputable def objective {N D K T : ℕ}
    (Y : Matrix (Fin N) (Fin T) ℝ) (A : Matrix (Fin N) (Fin D) ℝ)
    (H : Matrix (Fin K) (Fin D) ℝ) (lam : ℝ) (p : Fin 4)
    (W : Matrix (Fin K) (Fin T) ℝ) : ℝ :=
  (∑ t, ∑ n, (Y n t - (A.mulVec (fun i => sourceActivity H W i t)) n) ^ 2) +
    lam * penalty p W

/-- The four penalized estimator sets for gastric slow-wave reconstruction from cutaneous
multi-electrode recordings, with positive dimensions, conductivity and source-electrode
distances, a supplied basis matrix, and a nonnegative penalty coefficient. Each set contains
exactly the global minimizing weight matrices paired with their reconstructed source activity.

Additive white Gaussian noise is represented on the finite electrode-time grid by independent,
centered Gaussian samples of a common nonnegative variance. `HasLaw` includes almost-everywhere
measurability; the forward observation equation holds almost surely. Source weights are supplied
as a deterministic time series. Angles describe organoaxially oriented dipoles.

The penalties are Tikhonov with Γ = I, LASSO, Gaussian random walk (the objective solved by a
Kalman smoother in the source), and group sparsity of temporal differences. Both temporal
penalties include the initial weights. An estimate is any member of the corresponding set;
uniqueness and a posterior-density interpretation are not asserted. The supplied basis is
unrestricted; the separately printed Fourier indexing and Tikhonov closed form are not used.

The construction uses only the observations, the forward matrix, the basis and the coefficient:
the hypotheses on dimensions, conductivity, distances, source activity, noise, observations and
coefficient, and the instance that `μ` is a probability measure, describe the source's setting
and are not needed to define the sets, so their names start with an underscore.

Source: A. B. Allegra, A. A. Gharibans, G. E. Schamberg, D. C. Kunkel and T. P. Coleman,
"Bayesian inverse methods for spatiotemporal characterization of gastric electrical activity
from cutaneous multi-electrode recordings", PLOS ONE 14(10) (2019), e0220315, published version,
Methods (Forward model, Basis functions, MAP estimation for source localization and the four
penalty subsections), Eqs. (3)–(22), https://doi.org/10.1371/journal.pone.0220315. -/
def penalizedEstimators
    (N D K T : ℕ) (_hN : 0 < N) (_hD : 0 < D) (_hK : 0 < K) (_hT : 0 < T)
    (σ : ℝ) (_hσ : 0 < σ) (r θ : Matrix (Fin N) (Fin D) ℝ)
    (_hr : ∀ n i, 0 < r n i) (H : Matrix (Fin K) (Fin D) ℝ)
    (W : Matrix (Fin K) (Fin T) ℝ) (X : Matrix (Fin D) (Fin T) ℝ)
    (_hX : X = sourceActivity H W)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [_hμ : IsProbabilityMeasure μ]
    (Y ε : Ω → Matrix (Fin N) (Fin T) ℝ) (v : ℝ≥0)
    (_hIndependent : iIndepFun (fun nt : Fin N × Fin T => fun ω => ε ω nt.1 nt.2) μ)
    (_hGaussian : ∀ n t, HasLaw (fun ω => ε ω n t) (gaussianReal 0 v) μ)
    (_hY : ∀ᵐ ω ∂μ, ∀ n t,
      Y ω n t = ((forwardMatrix σ r θ).mulVec (fun i => X i t)) n + ε ω n t)
    (lam : ℝ) (_hlam : 0 ≤ lam) :
    { estimates : Ω → Fin 4 →
        Set (Matrix (Fin K) (Fin T) ℝ × Matrix (Fin D) (Fin T) ℝ) //
      ∀ (ω : Ω) (p : Fin 4) (W_hat : Matrix (Fin K) (Fin T) ℝ)
          (X_hat : Matrix (Fin D) (Fin T) ℝ),
        (W_hat, X_hat) ∈ estimates ω p ↔
          IsMinOn (objective (Y ω) (forwardMatrix σ r θ) H lam p) Set.univ W_hat ∧
            X_hat = sourceActivity H W_hat } :=
  ⟨fun ω p => {WX | IsMinOn (objective (Y ω) (forwardMatrix σ r θ) H lam p) Set.univ WX.1 ∧
      WX.2 = sourceActivity H WX.1}, fun _ _ _ _ => Iff.rfl⟩

end WantedExt.Biology.PenalizedGastricSourceReconstructionWanted
