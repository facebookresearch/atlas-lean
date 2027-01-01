/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.ChannelIdentification
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import MathlibExt.Analysis.InnerProductSpace.Pseudoinverse

/-!
# Identifying a dendritic filter from integrate-and-fire spikes

This module states, as a target, when the spikes of a filter feeding an ideal integrate-and-fire
neuron identify the Dirichlet projection of the filter: one input with at least $2L+2$ spikes,
or $N$ linearly independent inputs with at least $2L+N+1$ spikes in total, when the
measurement matrix has full column rank $2L+1$. It also states that the projection converges
to the filter.

## Implementation notes

The setting, the channel modes, the trigonometric inputs, the Dirichlet projection and the
ideal integrate-and-fire constraint on each interspike interval are those of
`ChannelIdentification.conditionalDuality` in `Domains.Biology.Neuroscience.ChannelIdentification`.
Spike times are `t : Fin (m + 1) → [0, T]`, so `m` is the number of interspike intervals.
The pseudoinverse is `LinearMap.pseudoinverse` of the matrix acting between Euclidean spaces;
for the standard inner products it is the Moore–Penrose pseudoinverse of the matrix.

## References

* [A. A. Lazar and Y. B. Slutskiy, *Channel identification machines*][lazarSlutskiy2012channel]
-/

@[expose] public section

namespace ChannelIdentification

open MeasureTheory Filter
open scoped ComplexConjugate Topology

/-- **Spike-count condition for identifying a dendritic filter from integrate-and-fire
spikes.** Let the complex filter $h$ be integrable on the line and vanish outside $[0,T]$.

(Single stimulus.) Take a positive order $L$, a bandwidth $\Omega>0$ with $T=2\pi L/\Omega$,
and a positive bias $b$, capacitance $C$ and threshold $\delta$. Let the input $u$ have mode
coefficients $u_l$, $-L\le l\le L$, and let $t_1<\dots<t_n$ in $[0,T]$, $n\ge 2L+2$, satisfy
the ideal integrate-and-fire constraint $\int_{t_k}^{t_{k+1}}(u*h)=q_k$ with
$q_k=C\delta-b(t_{k+1}-t_k)$ for $k=1,\dots,n-1$, where $(u*h)(r)=\int h(s)u(r-s)\,ds$. Let
$\Phi$ be the $(n-1)\times(2L+1)$ matrix with $[\Phi]_{k0}=u_0(t_{k+1}-t_k)$ and
$[\Phi]_{kl}=u_l\,\frac{L\sqrt T}{jl\Omega}\big(e_l(t_{k+1})-e_l(t_k)\big)$ for $l\ne0$. If
$\Phi$ has rank $2L+1$, then the Dirichlet projection is
$(\mathcal Ph)(t)=\sum_{l=-L}^{L}h_le_l(t)$ with $\mathbf h=\Phi^+\mathbf q$, where $\Phi^+$ is
the pseudoinverse of $\Phi$ for the standard inner products (the Moore–Penrose pseudoinverse).

(Several stimuli.) In the same setting, let $N$ inputs $u^1,\dots,u^N$ be linearly independent
and let $u^i$ produce $n_i$ spike times in $[0,T]$ satisfying the same constraint, with
$n_1+\dots+n_N\ge 2L+N+1$. Stack the blocks $\Phi^i$ and the vectors $\mathbf q^i$ built as
above into $\Phi$ and $\mathbf q$. With $h_l=\int_0^T h(s)\overline{e_l(s)}\,ds$, the projection
is $\mathcal Ph=\sum_{l=-L}^{L}h_le_l$ and $\mathbf q=\Phi\mathbf h$; if $\Phi$ has rank $2L+1$,
then $\mathcal Ph=\sum_l h_le_l$ with $\mathbf h=\Phi^+\mathbf q$.

(Convergence to the filter.) If $h$ is square integrable on $[0,T]$, then as the order $L$
tends to infinity with $T$ fixed (so $\Omega=2\pi L/T$ tends to infinity too), the
projection of order $L$ tends to $h$ in $L^2[0,T]$ and at almost every point of $[0,T]$.

Source: ATLAS, *Spike-count condition for identifying a dendritic filter from
integrate-and-fire spikes*, crediting [A. A. Lazar and Y. B. Slutskiy, *Channel identification
machines* (Lemma 9, Theorem 11 and Proposition 12)][lazarSlutskiy2012channel]. -/
theorem_wanted spikeCount_identifies_project (T : ℝ) (h : ℝ → ℂ) (hh : Integrable h)
    (hsupp : Function.support h ⊆ Set.Icc 0 T) :
    (∀ (L : ℕ) (Ω : ℝ), 0 < L → 0 < Ω → T = 2 * Real.pi * L / Ω →
      ∀ b C δ : Set.Ioi (0 : ℝ),
        let entry := fun (c : ℤ → ℂ) (a z : ℝ) (l : Finset.Icc (-(L : ℤ)) L) ↦
          if (l : ℤ) = 0 then c 0 * ((z - a : ℝ) : ℂ)
          else c l * ((L : ℂ) * (Real.sqrt T : ℂ) / (Complex.I * ((l : ℤ) : ℂ) * (Ω : ℂ))) *
            (mode T l z - mode T l a)
        let meas := fun (a z : ℝ) ↦ ((C.val * δ.val - b.val * (z - a) : ℝ) : ℂ)
        let drive := fun (c : ℤ → ℂ) (r : ℝ) ↦ ∫ s, h s * signal T L c (r - s)
        let extend := fun (x : EuclideanSpace ℂ (Finset.Icc (-(L : ℤ)) L)) (l : ℤ) ↦
          if hl : l ∈ Finset.Icc (-(L : ℤ)) L then WithLp.ofLp x ⟨l, hl⟩ else 0
        (∀ (c : ℤ → ℂ) (m : ℕ) (t : Fin (m + 1) → Set.Icc (0 : ℝ) T), StrictMono t →
          2 * L + 2 ≤ m + 1 →
          (∀ k : Fin m, (∫ r in (t k.castSucc : ℝ)..(t k.succ : ℝ), drive c r) =
            meas (t k.castSucc) (t k.succ)) →
          let Φ : Matrix (Fin m) (Finset.Icc (-(L : ℤ)) L) ℂ :=
            fun k l ↦ entry c (t k.castSucc) (t k.succ) l
          let q : Fin m → ℂ := fun k ↦ meas (t k.castSucc) (t k.succ)
          Φ.rank = 2 * L + 1 →
            project T L h =
              signal T L (extend ((Matrix.toEuclideanLin Φ).pseudoinverse (WithLp.toLp 2 q)))) ∧
        (∀ (N : ℕ) (c : Fin N → ℤ → ℂ), LinearIndependent ℂ (fun i ↦ signal T L (c i)) →
          ∀ (m : Fin N → ℕ) (t : (i : Fin N) → Fin (m i + 1) → Set.Icc (0 : ℝ) T),
          (∀ i, StrictMono (t i)) → 2 * L + N + 1 ≤ ∑ i, (m i + 1) →
          (∀ i (k : Fin (m i)), (∫ r in (t i k.castSucc : ℝ)..(t i k.succ : ℝ), drive (c i) r) =
            meas (t i k.castSucc) (t i k.succ)) →
          let Φ : Matrix ((i : Fin N) × Fin (m i)) (Finset.Icc (-(L : ℤ)) L) ℂ :=
            fun p l ↦ entry (c p.1) (t p.1 p.2.castSucc) (t p.1 p.2.succ) l
          let q : ((i : Fin N) × Fin (m i)) → ℂ :=
            fun p ↦ meas (t p.1 p.2.castSucc) (t p.1 p.2.succ)
          let coeff : ℤ → ℂ := fun l ↦ ∫ s in 0..T, h s * conj (mode T l s)
          project T L h = signal T L coeff ∧ Φ.mulVec (fun l ↦ coeff l) = q ∧
            (Φ.rank = 2 * L + 1 →
              project T L h = signal T L
                (extend ((Matrix.toEuclideanLin Φ).pseudoinverse (WithLp.toLp 2 q)))))) ∧
    (MemLp h 2 (volume.restrict (Set.Icc 0 T)) →
      Tendsto (fun L : ℕ ↦ eLpNorm (fun r ↦ project T L h r - h r) 2
          (volume.restrict (Set.Icc 0 T))) atTop (𝓝 0) ∧
        ∀ᵐ r ∂volume.restrict (Set.Icc 0 T),
          Tendsto (fun L : ℕ ↦ project T L h r) atTop (𝓝 (h r)))

end ChannelIdentification
