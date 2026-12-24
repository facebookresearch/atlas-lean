/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Manifold.IntegralCurve.MaximalFlowDomain

/-!
# Flow parameters from a coordinate hyperplane

Let `U` be an open subset of `ℝⁿ = EuclideanSpace ℝ (Fin n)` with `n = m + 1 ≥ 1`, and let
`f : ℝⁿ → ℝⁿ`. On `U`, viewed as a manifold modelled on `ℝⁿ`, the map `x ↦ f x` is a vector field,
with maximal flow `maximalMFlow` and flow domain `maximalMFlowDomain`. Starting the flow at the
points `(0, z)` of the coordinate hyperplane whose first coordinate vanishes gives the flow
parameter map `(t, z) ↦ Φ(t, (0, z))` from `ℝ × ℝⁿ⁻¹` to `ℝⁿ` and its parameter domain.

## Main definitions

* `flowParameterMap U f`: the map `(t, z) ↦ Φ(t, (0, z))`.
* `flowParameterDomain U f`: the pairs `(t, z)` with `(0, z) ∈ U` and `t` in the maximal time
  domain of the integral curves starting at `(0, z)`.

## Main results

* `contMDiff_vectorField_opens`: a map of class `C^k` on an open subset `U` of a real normed space
  is a `C^k` vector field on the manifold `U`.
* `isOpen_flowParameterDomain`: for `f` of class `C¹` on `U`, the parameter domain is open.
* `zero_mem_flowParameterDomain`: if moreover `0 ∈ U`, the parameter domain contains `(0, 0)`.

## Implementation notes

The point `(0, z)` is `WithLp.toLp 2 (Fin.cons 0 z.ofLp)`: coordinate `0`, the first, is normal to
the hyperplane. Writing the dimension as `m + 1` builds in `n ≥ 1`. The field `f` is a map on all
of `ℝⁿ`, of which only the values on `U` enter. At parameters outside the domain,
`flowParameterMap U f (t, z)` is `(0, z)`, as `maximalMFlow` returns the initial point there. The
definitions need no smoothness of `f`, and no declaration here uses a normalization of `f 0`.

## References

* [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
  (not read; unverified)][teschl2012ode]
-/

@[expose] public section

open Set TopologicalSpace
open scoped Manifold Topology ContDiff

noncomputable section

namespace MathlibExt.Dynamics

variable {m : ℕ}

open Classical in
/-- **Flow parameters from a coordinate hyperplane.** Let $n = m + 1 \ge 1$, let
$U \subseteq \mathbb{R}^n$ be open, and let $f : \mathbb{R}^n \to \mathbb{R}^n$. On $U$, viewed as
a manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field; write
$\Phi(t, p) \in U$ for its maximal flow (`maximalMFlow`) at $t \in \mathbb{R}$ and $p \in U$. For
$z \in \mathbb{R}^{n-1}$ let $(0, z) \in \mathbb{R}^n$ be the point with first coordinate $0$ and
remaining coordinates $z$. The map from flow parameters to points is
$\Psi(t, z) = \Phi(t, (0, z))$ when $(0, z) \in U$; when $(0, z) \notin U$ its value is $(0, z)$,
which carries no meaning.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, pp. 189–190,
(6.8)–(6.9) and the construction at the end of p. 190 in the proof of Lemma 6.2)
(not read; unverified)][teschl2012ode]. -/
def flowParameterMap (U : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (q : ℝ × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  if h : WithLp.toLp 2 (Fin.cons 0 q.2.ofLp) ∈ U then
    (maximalMFlow (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (M := U)
      (fun x : U ↦ (f x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x))
      (q.1, ⟨WithLp.toLp 2 (Fin.cons 0 q.2.ofLp), h⟩) : EuclideanSpace ℝ (Fin (m + 1)))
  else WithLp.toLp 2 (Fin.cons 0 q.2.ofLp)

/-- **Parameter domain of the flow from a coordinate hyperplane.** Let $n = m + 1 \ge 1$, let
$U \subseteq \mathbb{R}^n$ be open, and let $f : \mathbb{R}^n \to \mathbb{R}^n$; on $U$, viewed as
a manifold modelled on $\mathbb{R}^n$, the map $x \mapsto f(x)$ is a vector field. For $p \in U$
let $I_p$ be the maximal time domain of its integral curves starting at $p$, the set of
$t \in \mathbb{R}$ with $(t, p)$ in the domain of the maximal flow (`maximalMFlowDomain`). For
$z \in \mathbb{R}^{n-1}$ let $(0, z) \in \mathbb{R}^n$ be the point with first coordinate $0$ and
remaining coordinates $z$. The parameter domain is
$D = \{(t, z) \in \mathbb{R} \times \mathbb{R}^{n-1} : (0, z) \in U,\ t \in I_{(0, z)}\}$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (§6.2, pp. 189–190,
(6.8)–(6.9) and the construction at the end of p. 190 in the proof of Lemma 6.2)
(not read; unverified)][teschl2012ode]. -/
def flowParameterDomain (U : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) :
    Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {q | ∃ h : WithLp.toLp 2 (Fin.cons 0 q.2.ofLp) ∈ U,
    (q.1, ⟨WithLp.toLp 2 (Fin.cons 0 q.2.ofLp), h⟩) ∈
      maximalMFlowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (M := U)
        (fun x : U ↦ (f x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x))}

section VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open subset of a vector space, every tangent-bundle trivialization leaves the vector
unchanged. -/
private theorem trivializationAt_snd_opens (U : Opens E) (x₀ x : U) (w : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, w⟩).2 = w := by
  rw [TangentBundle.trivializationAt_apply]
  simp only [modelWithCornersSelf_coe, range_id]
  have hx : (x : E) ∈ (U : Set E) := x.2
  have h1 : ((chartAt E x).extend 𝓘(ℝ, E)) x = (x : E) := by
    simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  have h2 : (⇑((chartAt E x₀).extend 𝓘(ℝ, E)) ∘ ⇑((chartAt E x).extend 𝓘(ℝ, E)).symm)
      =ᶠ[𝓝 (x : E)] id := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    have hy' : y ∈ ((OpenPartialHomeomorph.refl E).subtypeRestr (⟨x⟩ : Nonempty U)).target := by
      simp [OpenPartialHomeomorph.subtypeRestr_def, hy]
    simpa [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe] using
      (OpenPartialHomeomorph.refl E).subtypeRestr_symm_apply ⟨x⟩ hy'
  rw [h1, h2.fderivWithin_eq_of_nhds, fderivWithin_univ, fderiv_id]
  rfl

/-- **A $C^k$ map on an open set is a $C^k$ vector field.** Let $E$ be a real normed space, let
$U \subseteq E$ be open, let $k \in \mathbb{N} \cup \{\infty, \omega\}$, and let $f : E \to E$ be of
class $C^k$ on $U$. Then $x \mapsto f(x)$ is a $C^k$ vector field on $U$, viewed as a manifold
modelled on $E$: the section $x \mapsto (x, f(x))$ of the tangent bundle of $U$ is of class $C^k$.

Source: derived here. -/
theorem contMDiff_vectorField_opens {U : Opens E} {f : E → E} {k : WithTop ℕ∞}
    (hf : ContDiffOn ℝ k f U) :
    CMDiff k (fun x : U ↦ (⟨x, f x⟩ : TangentBundle 𝓘(ℝ, E) U)) := by
  intro x₀
  refine (Bundle.contMDiffAt_section_iff x₀).2 ?_
  simp only [trivializationAt_snd_opens]
  exact ((contMDiffOn_iff_contDiffOn.2 hf).contMDiffAt (U.isOpen.mem_nhds x₀.2)).comp x₀
    (contMDiff_subtype_val x₀)

end VectorField

/-- **The parameter domain is open.** Let $n = m + 1 \ge 1$, let $U \subseteq \mathbb{R}^n$ be
open, and let $f : \mathbb{R}^n \to \mathbb{R}^n$ be of class $C^1$ on $U$. Then the set $D$ of
pairs $(t, z) \in \mathbb{R} \times \mathbb{R}^{n-1}$ with $(0, z) \in U$ and $t$ in the maximal
time domain of the integral curves of $f$ on $U$ starting at $(0, z)$ is open.

Source: derived here. -/
theorem isOpen_flowParameterDomain {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf : ContDiffOn ℝ 1 f U) : IsOpen (flowParameterDomain U f) := by
  have hW : IsOpen (Prod.map id Subtype.val ''
      maximalMFlowDomain (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) (M := U)
        (fun x : U ↦ (f x : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) x))) :=
    (Topology.IsOpenEmbedding.id.prodMap U.isOpen.isOpenEmbedding_subtypeVal).isOpenMap _
      (isOpen_maximalMFlowDomain (contMDiff_vectorField_opens hf))
  have hc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
      (q.1, (WithLp.toLp 2 (Fin.cons 0 q.2.ofLp) : EuclideanSpace ℝ (Fin (m + 1)))) :=
    continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_const.finCons ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
  convert hW.preimage hc using 1
  ext ⟨t, z⟩
  constructor
  · rintro ⟨h, hq⟩
    exact ⟨_, hq, rfl⟩
  · rintro ⟨⟨s, ⟨x, hxU⟩⟩, hx, hsx⟩
    simp only [Prod.map, id, Prod.mk.injEq] at hsx
    obtain ⟨rfl, rfl⟩ := hsx
    exact ⟨hxU, hx⟩

/-- **The parameter domain contains the origin.** Let $n = m + 1 \ge 1$, let
$U \subseteq \mathbb{R}^n$ be open with $0 \in U$, and let $f : \mathbb{R}^n \to \mathbb{R}^n$ be of
class $C^1$ on $U$. Then $(0, 0) \in \mathbb{R} \times \mathbb{R}^{n-1}$ lies in the set $D$ of
pairs $(t, z)$ with $(0, z) \in U$ and $t$ in the maximal time domain of the integral curves of $f$
on $U$ starting at $(0, z)$.

Source: derived here. -/
theorem zero_mem_flowParameterDomain {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf : ContDiffOn ℝ 1 f U) (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ U) :
    ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin m))) ∈ flowParameterDomain U f := by
  have hz : (WithLp.toLp 2 (Fin.cons 0 (0 : EuclideanSpace ℝ (Fin m)).ofLp) :
      EuclideanSpace ℝ (Fin (m + 1))) = 0 := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  refine ⟨hz ▸ h0, ?_⟩
  have := zero_mem_maximalMFlowDomain_of_contMDiffAt
    ((contMDiff_vectorField_opens hf).contMDiffAt (x := ⟨0, h0⟩))
  convert this using 3

end MathlibExt.Dynamics
