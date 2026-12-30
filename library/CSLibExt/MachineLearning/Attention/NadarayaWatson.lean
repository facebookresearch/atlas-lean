/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Softmax self-attention as a Nadaraya–Watson kernel smoother

On the unit sphere, softmax attention with inverse temperature $β$ is
identically the Nadaraya–Watson estimator with the Gaussian kernel
$K(r) = e^{-r^2/h}$ at bandwidth $h = 2/β$. More generally, without equal
key norms, softmax attention is the kernel smoother with the exponential
kernel $K(q, k) = e^{β⟨q, k⟩}$.

## Main results

* `sum_softmax_smul_eq_nadarayaWatson_exponentialKernel`: softmax attention is the
  Nadaraya–Watson smoother with the exponential kernel.
* `sum_softmax_smul_eq_nadarayaWatson_gaussianKernel`: with the query and the keys on the unit
  sphere, it is the Nadaraya–Watson smoother with the Gaussian kernel at bandwidth $2/β$.
* `softmax_attention_eq_nadaraya_watson`: both identities in the form stated on the roadmap
  page, with $n, d_k, d_v ≥ 1$ and $β > 0$.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Attention.NadarayaWatson

/-- Gaussian kernel $K(r) = e^{-r^2/h}$ with bandwidth $h$. -/
noncomputable def gaussianKernel (h r : ℝ) : ℝ := Real.exp (-(r ^ 2) / h)

/-- Exponential kernel $K(q, k) = e^{β⟨q, k⟩}$ with inverse temperature $β$. -/
noncomputable def exponentialKernel {dk : ℕ} (β : ℝ)
    (q k : EuclideanSpace ℝ (Fin dk)) : ℝ :=
  Real.exp (β * inner ℝ q k)

/-- Nadaraya–Watson kernel smoother: the $w$-weighted average of the values
$v$, that is $(∑ j, w j • v j) / ∑ m, w m$. -/
noncomputable def nadarayaWatson {ι : Type*} [Fintype ι] {dv : ℕ} (w : ι → ℝ)
    (v : ι → Fin dv → ℝ) : Fin dv → ℝ :=
  (∑ m, w m)⁻¹ • ∑ j, w j • v j

/-- Scaling every weight by the same nonzero constant leaves the Nadaraya–Watson smoother
unchanged. -/
private theorem nadarayaWatson_const_mul {ι : Type*} [Fintype ι] {dv : ℕ} {c : ℝ} (hc : c ≠ 0)
    (w : ι → ℝ) (v : ι → Fin dv → ℝ) :
    nadarayaWatson (fun j => c * w j) v = nadarayaWatson w v := by
  unfold nadarayaWatson
  simp_rw [← Finset.mul_sum, mul_smul]
  rw [← Finset.smul_sum, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- **Softmax attention is the Nadaraya–Watson smoother with the exponential kernel.** Let $n$,
$d_k$ and $d_v$ be natural numbers, let $β$ be a real number, let $q, k_1, \dots, k_n$ be vectors
of $ℝ^{d_k}$, with its standard inner product $⟨\cdot, \cdot⟩$, and let $v_1, \dots, v_n$ be
vectors of $ℝ^{d_v}$. Write $K(q, k) = e^{β⟨q, k⟩}$ for the exponential kernel. Then the
softmax-weighted sum of the values equals the Nadaraya–Watson estimator with kernel $K$:

$$\sum_{j=1}^{n} \frac{e^{β⟨q, k_j⟩}}{\sum_{m=1}^{n} e^{β⟨q, k_m⟩}} v_j =
\left(\sum_{m=1}^{n} K(q, k_m)\right)^{-1} \sum_{j=1}^{n} K(q, k_j) v_j.$$

When $n = 0$ both sides are $0$.

Source: Derived here; it generalises the result of the [Softmax self-attention as a Nadaraya–Watson kernel smoother](https://github.com/facebookresearch/atlas-lean/blob/578db7049da4694ffa7995b9d798b47f4941e429/graph/roadmap/ComputerScience/machine-learning/attention-and-low-rank-adaptation/in-context-learning-theory/softmax-attention-as-nadaraya-watson-kernel-smoother.md)
by allowing any $n$, $d_k$ and $d_v$ and any real $β$. -/
theorem sum_softmax_smul_eq_nadarayaWatson_exponentialKernel {n dk dv : ℕ} (β : ℝ)
    (q : EuclideanSpace ℝ (Fin dk)) (k : Fin n → EuclideanSpace ℝ (Fin dk))
    (v : Fin n → Fin dv → ℝ) :
    ∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => exponentialKernel β q (k j)) v := by
  simp only [Cslib.MachineLearning.softmax, Real.softmax, nadarayaWatson, exponentialKernel,
    div_eq_inv_mul, mul_smul, Finset.smul_sum]

/-- **On the unit sphere, softmax attention is the Gaussian Nadaraya–Watson smoother.** Let $n$,
$d_k$ and $d_v$ be natural numbers, let $β$ be a real number, let $q, k_1, \dots, k_n$ be unit
vectors of $ℝ^{d_k}$, with its standard inner product $⟨\cdot, \cdot⟩$ and Euclidean norm
$‖\cdot‖$, and let $v_1, \dots, v_n$ be vectors of $ℝ^{d_v}$. Write $G(r) = e^{-r^2/h}$ for the
Gaussian kernel with bandwidth $h = 2/β$. Then the softmax-weighted sum of the values equals the
Nadaraya–Watson estimator with the weights $G(‖q - k_j‖)$:

$$\sum_{j=1}^{n} \frac{e^{β⟨q, k_j⟩}}{\sum_{m=1}^{n} e^{β⟨q, k_m⟩}} v_j =
\left(\sum_{m=1}^{n} G(‖q - k_m‖)\right)^{-1} \sum_{j=1}^{n} G(‖q - k_j‖) v_j.$$

When $n = 0$ both sides are $0$. When $d_k = 0$ no vector of $ℝ^0$ is a unit vector, so the
hypothesis on $q$ cannot hold.

Conventions: Lean reads a division by $0$ as $0$, so for $β = 0$ the bandwidth is $h = 0$ and
every Gaussian weight is $e^0 = 1$; for $β < 0$ the bandwidth is negative and the weight
$e^{-r^2/h}$ grows with the distance $r$.

Source: Derived here; it generalises the result of the [Softmax self-attention as a Nadaraya–Watson kernel smoother](https://github.com/facebookresearch/atlas-lean/blob/578db7049da4694ffa7995b9d798b47f4941e429/graph/roadmap/ComputerScience/machine-learning/attention-and-low-rank-adaptation/in-context-learning-theory/softmax-attention-as-nadaraya-watson-kernel-smoother.md)
by allowing any $n$, $d_k$ and $d_v$ and any real $β$. -/
theorem sum_softmax_smul_eq_nadarayaWatson_gaussianKernel {n dk dv : ℕ} (β : ℝ)
    (q : EuclideanSpace ℝ (Fin dk)) (k : Fin n → EuclideanSpace ℝ (Fin dk))
    (v : Fin n → Fin dv → ℝ) (hq : q ∈ Metric.sphere 0 1) (hk : ∀ j, k j ∈ Metric.sphere 0 1) :
    ∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => gaussianKernel (2 / β) ‖q - k j‖) v := by
  have hw : (fun j => gaussianKernel (2 / β) ‖q - k j‖)
      = fun j => Real.exp (-β) * exponentialKernel β q (k j) := by
    funext j
    have hq1 : ‖q‖ = 1 := by simpa using hq
    have hk1 : ‖k j‖ = 1 := by simpa using hk j
    rw [gaussianKernel, exponentialKernel, ← Real.exp_add, norm_sub_sq_real, hq1, hk1,
      div_div_eq_mul_div]
    congr 1
    ring
  rw [hw, nadarayaWatson_const_mul (Real.exp_pos _).ne',
    sum_softmax_smul_eq_nadarayaWatson_exponentialKernel]

-- `hβ` is retained to keep the positive-bandwidth regime `h = 2 / β`; the general forms for every
-- `β` are `sum_softmax_smul_eq_nadarayaWatson_exponentialKernel` and
-- `sum_softmax_smul_eq_nadarayaWatson_gaussianKernel`.
set_option linter.unusedVariables false in
/-- **Softmax self-attention is a Nadaraya–Watson kernel smoother.** Let $n,d_k,d_v$ be natural
numbers. For a query $q$ and $n$ keys in $ℝ^{d_k}$, values in $ℝ^{d_v}$, and inverse temperature
$β > 0$, the $β$-softmax-weighted sum of the values $v_j$ equals the Nadaraya–Watson estimator with
the exponential kernel $K(q, k) = e^{β⟨q, k⟩}$. When $q$ and the $k_j$ lie on the unit sphere, this
further equals the Nadaraya–Watson estimator with Gaussian kernel $K(r) = e^{-r^2/h}$ at bandwidth
$h = 2/β$ applied to the distances $‖q - k_j‖$. For $n > 0$ both sides are the ordinary weighted
average; for $n = 0$ the empty sum and totalized `0⁻¹ = 0` convention make both sides the zero
vector. For standard scaled dot-product attention ($d_k > 0$), $β = 1 / √d_k$.

Source: Tsai et al., EMNLP-IJCNLP 2019, §2.2, Definition 1 and Eq. (2) (normalised exponential
attention). <https://aclanthology.org/D19-1443/>

Source: Collins et al., NeurIPS 2024, §2 and Appendix B.1, Eq. (9) (Gaussian smoothing of scalar
responses). <https://doi.org/10.52202/079017-2942> -/
theorem softmax_attention_eq_nadaraya_watson
    {n dk dv : ℕ}
    (β : ℝ) (hβ : 0 < β)
    (q : EuclideanSpace ℝ (Fin dk)) (k : Fin n → EuclideanSpace ℝ (Fin dk))
    (v : Fin n → Fin dv → ℝ) :
    (∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
      = nadarayaWatson (fun j => exponentialKernel β q (k j)) v)
    ∧ ((hq : q ∈ Metric.sphere 0 1) → (hk : ∀ j, k j ∈ Metric.sphere 0 1) →
      ∑ j, Cslib.MachineLearning.softmax (fun j => β * inner ℝ q (k j)) j • v j
        = nadarayaWatson (fun j => gaussianKernel (2 / β) ‖q - k j‖) v) :=
  ⟨sum_softmax_smul_eq_nadarayaWatson_exponentialKernel β q k v,
    fun hq hk => sum_softmax_smul_eq_nadarayaWatson_gaussianKernel β q k v hq hk⟩

end Cslib.MachineLearning.Attention.NadarayaWatson
