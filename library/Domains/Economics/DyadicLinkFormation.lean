/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Instances.Matrix

/-!
# Dyadic link formation with degree heterogeneity

Graham's model of an undirected network formed by pairs of agents: the links (`link`), the degree
sequence (`degreeSequence`), the assumptions on the random terms (`IsDyadicLinkFormationModel`),
and the conditional independence of the links given the agents' attributes and degree
heterogeneity, with logistic link probabilities (`condProb_link`).
-/

public section

namespace Domains.Economics.DyadicLinkFormation

open MeasureTheory ProbabilityTheory Set

-- Given `V`, an event of the independent coordinates `U p`, each constrained through `V`, has
-- conditional probability the product of the laws of the coordinates, frozen at `V`.
private theorem condProb_forall_mem {Ω β ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace β] [Fintype ι] {V : Ω → β} {U : ι → Ω → ℝ}
    (hV : Measurable V) (hU : ∀ p, Measurable (U p)) (hind : iIndepFun U P)
    (hVU : IndepFun (fun ω p => U p ω) V P) {S : ι → Set (β × ℝ)}
    (hS : ∀ p, MeasurableSet (S p)) :
    P⟦{ω | ∀ p, (V ω, U p ω) ∈ S p} | MeasurableSpace.comap V inferInstance⟧ =ᵐ[P]
      fun ω => ∏ p, (P.map (U p)).real {u | (V ω, u) ∈ S p} := by
  set Uv : Ω → (ι → ℝ) := fun ω p => U p ω with hUv_def
  have hUv : Measurable Uv := Measurable.of_eval hU
  set T : Set (β × (ι → ℝ)) := {z | ∀ p, (z.1, z.2 p) ∈ S p} with hT_def
  have hT : MeasurableSet T := by
    have : T = ⋂ p, (fun z : β × (ι → ℝ) => (z.1, z.2 p)) ⁻¹' S p := by
      ext z
      simp [T]
    rw [this]
    exact MeasurableSet.iInter fun p =>
      (measurable_fst.prodMk ((measurable_pi_apply p).comp measurable_snd)) (hS p)
  have hind_eq : ({ω | ∀ p, (V ω, U p ω) ∈ S p}).indicator (fun _ => (1 : ℝ)) =
      fun ω => T.indicator (fun _ => (1 : ℝ)) (V ω, Uv ω) := by
    funext ω
    rfl
  have h1 := condExp_prod_ae_eq_integral_condDistrib (μ := P) hV hUv.aemeasurable
    (f := T.indicator (fun _ => (1 : ℝ))) (stronglyMeasurable_const.indicator hT)
    ((integrable_const (1 : ℝ)).indicator (hT.preimage (hV.prodMk hUv)))
  have hcd : condDistrib Uv V P =ᵐ[P.map V] Kernel.const β (P.map Uv) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hV.aemeasurable hUv.aemeasurable
    rw [Measure.compProd_const]
    exact (indepFun_iff_map_prod_eq_prod_map_map hV.aemeasurable hUv.aemeasurable).1 hVU.symm
  have hpi : P.map Uv = Measure.pi fun p => P.map (U p) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hU p).aemeasurable)).1 hind
  rw [hind_eq]
  filter_upwards [h1, ae_of_ae_map hV.aemeasurable hcd] with ω h1ω hcdω
  rw [h1ω, hcdω, Kernel.const_apply, hpi]
  have hslice : ∀ p, MeasurableSet {u | (V ω, u) ∈ S p} := fun p =>
    measurable_prodMk_left (hS p)
  have hfun : (fun y => T.indicator (fun _ => (1 : ℝ)) (V ω, y)) =
      (univ.pi fun p => {u | (V ω, u) ∈ S p}).indicator 1 := by
    funext y
    by_cases hy : ∀ p, (V ω, y p) ∈ S p
    · rw [indicator_of_mem (show (V ω, y) ∈ T from hy), indicator_of_mem
        (show y ∈ univ.pi fun p => {u | (V ω, u) ∈ S p} from mem_univ_pi.2 hy), Pi.one_apply]
    · rw [indicator_of_notMem (show (V ω, y) ∉ T from hy), indicator_of_notMem
        (show y ∉ univ.pi fun p => {u | (V ω, u) ∈ S p} from fun h => hy (mem_univ_pi.1 h))]
  rw [hfun, integral_indicator_one (MeasurableSet.univ_pi hslice), measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  rfl

variable {N K : ℕ} {𝒳 : Type*}

/-- **Links of the dyadic link formation model.** Let $N$ agents $i = 1, \dots, N$ have
attributes $x_i$ in a set $\mathcal X$ and degree heterogeneity terms $a_i \in \mathbb{R}$, let
$w : \mathcal X \times \mathcal X \to \mathbb{R}^K$ form the dyad attributes
$W_{ij} = w(x_i, x_j)$, let $\beta_0 \in \mathbb{R}^K$, and let $u_{ij} \in \mathbb{R}$ be an
idiosyncratic surplus for each pair $i < j$. The link of the pair $i < j$ is

$$
D_{ij} = \mathbf{1}\bigl(W_{ij}'\beta_0 + a_i + a_j - u_{ij} \ge 0\bigr),
$$

which is $1$ when the pair's total surplus $W_{ij}'\beta_0 + a_i + a_j - u_{ij}$ is nonnegative
and $0$ otherwise.

Indexing the pairs by $i < j$, one link and one surplus for each pair, so that $D_{ij} = D_{ji}$
and $u_{ij} = u_{ji}$ hold by construction, and writing $W_{ij} = w(x_i, x_j)$ through a map
$w$ on pairs of attributes, are introduced here.

Source: as defined on the repository page [Dyadic link formation with degree
heterogeneity](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/networks-and-demand/network-formation-with-degree-heterogeneity/dyadic-link-formation-model.md),
which credits [B. S. Graham, *An econometric model of network formation with degree
heterogeneity* (Section 1, link rule (1) and Assumption 1, with the discussion of conditional
independence)][graham2017econometric] (not read; unverified). -/
noncomputable def link (w : 𝒳 → 𝒳 → Fin K → ℝ) (β : Fin K → ℝ) (x : Fin N → 𝒳) (a : Fin N → ℝ)
    (u : {p : Fin N × Fin N // p.1 < p.2} → ℝ) (p : {p : Fin N × Fin N // p.1 < p.2}) : ℕ :=
  if 0 ≤ w (x p.1.1) (x p.1.2) ⬝ᵥ β + a p.1.1 + a p.1.2 - u p then 1 else 0

/-- **Degree sequence of an undirected network.** Let $D = (D_{ij})_{i<j}$ be an undirected
network on agents $i = 1, \dots, N$, with a natural number $D_{ij}$ for each pair $i < j$ and
$D_{ji} = D_{ij}$. The degree of agent $i$ is $D_{i+} = \sum_{j \ne i} D_{ij}$, the sum over the
pairs that contain $i$, and the degree sequence is $D_+ = (D_{1+}, \dots, D_{N+})'$; its entry at
$i$ is $D_{i+}$.

Source: as defined on the repository page [Dyadic link formation with degree
heterogeneity](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/networks-and-demand/network-formation-with-degree-heterogeneity/dyadic-link-formation-model.md),
which credits [B. S. Graham, *An econometric model of network formation with degree
heterogeneity* (Section 1, link rule (1) and Assumption 1, with the discussion of conditional
independence)][graham2017econometric] (not read; unverified). -/
def degreeSequence (D : {p : Fin N × Fin N // p.1 < p.2} → ℕ) (i : Fin N) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : {p : Fin N × Fin N // p.1 < p.2} => p.1.1 = i ∨ p.1.2 = i),
    D p

-- The link rule, for use outside this module.
theorem link_def (w : 𝒳 → 𝒳 → Fin K → ℝ) (β : Fin K → ℝ) (x : Fin N → 𝒳) (a : Fin N → ℝ)
    (u : {p : Fin N × Fin N // p.1 < p.2} → ℝ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    link w β x a u p =
      if 0 ≤ w (x p.1.1) (x p.1.2) ⬝ᵥ β + a p.1.1 + a p.1.2 - u p then 1 else 0 := by
  rw [link]

-- The degree of an agent as a sum over the pairs that contain it, for use outside this module.
theorem degreeSequence_apply (D : {p : Fin N × Fin N // p.1 < p.2} → ℕ) (i : Fin N) :
    degreeSequence D i = ∑ p ∈ Finset.univ.filter
      (fun p : {p : Fin N × Fin N // p.1 < p.2} => p.1.1 = i ∨ p.1.2 = i), D p := by
  rw [degreeSequence]

/-- **Dyadic link formation model.** Let $(\Omega, P)$ be a probability space and $N$ agents
$i = 1, \dots, N$. The agents have observed attributes $X_i$, random elements of a measurable
space $\mathcal X$, and unobserved scalar degree heterogeneity terms $A_{i0}$, collected in
$A_0 = (A_{10}, \dots, A_{N0})$. For each pair $i < j$ the dyad attributes
$W_{ij} = W_{ji} \in \mathbb{R}^K$ are formed from $(X_i, X_j)$ as $W_{ij} = w(X_i, X_j)$ by a
measurable map $w$, and the pair has an idiosyncratic surplus $U_{ij} = U_{ji}$, a real random
variable. These are a dyadic link formation model when the $U_{ij}$ are independent across
pairs, each has the standard logistic distribution, with distribution function
$\Lambda(u) = e^u / (1 + e^u)$, and the family $(U_{ij})_{i<j}$ is independent of $(X, A_0)$.
The network then forms by the rule
$D_{ij} = \mathbf{1}(W_{ij}'\beta_0 + A_{i0} + A_{j0} - U_{ij} \ge 0)$ for a parameter
$\beta_0 \in \mathbb{R}^K$.

Requiring $w$ to be measurable, and stating the standard logistic distribution as the equality of
the distribution function of each $U_{ij}$ with $\Lambda$, are introduced here.

Source: as defined on the repository page [Dyadic link formation with degree
heterogeneity](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/networks-and-demand/network-formation-with-degree-heterogeneity/dyadic-link-formation-model.md),
which credits [B. S. Graham, *An econometric model of network formation with degree
heterogeneity* (Section 1, link rule (1) and Assumption 1, with the discussion of conditional
independence)][graham2017econometric] (not read; unverified). -/
structure IsDyadicLinkFormationModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [MeasurableSpace 𝒳] (X : Ω → Fin N → 𝒳) (A : Ω → Fin N → ℝ)
    (w : 𝒳 → 𝒳 → Fin K → ℝ) (U : {p : Fin N × Fin N // p.1 < p.2} → Ω → ℝ) : Prop where
  /-- The attributes are random. -/
  measurable_X : Measurable X
  /-- The degree heterogeneity terms are random. -/
  measurable_A : Measurable A
  /-- The dyad attributes are formed measurably from the attributes of the pair. -/
  measurable_w : Measurable fun z : 𝒳 × 𝒳 => w z.1 z.2
  /-- The surpluses are random. -/
  measurable_U : ∀ p, Measurable (U p)
  /-- The surpluses are independent across pairs. -/
  iIndepFun_U : iIndepFun U P
  /-- Each surplus has the standard logistic distribution. -/
  cdf_U : ∀ p, cdf (P.map (U p)) = Real.sigmoid
  /-- The surpluses are independent of the attributes and the degree heterogeneity terms. -/
  indepFun_U : IndepFun (fun ω p => U p ω) (fun ω => (X ω, A ω)) P

/-- **Conditional independence and logistic probabilities of the links.** In a dyadic link
formation model on a probability space $(\Omega, P)$, with attributes $X$, degree heterogeneity
$A_0$, dyad attributes $W_{ij} = w(X_i, X_j)$, surpluses $U_{ij}$ and a parameter
$\beta_0 \in \mathbb{R}^K$, let $D_{ij}$ be the links. Conditional on $(X, A_0)$ the links are
independent, being functions of the independent $U_{ij}$, and for each pair $i < j$

$$
\Pr(D_{ij} = 1 \mid X, A_0)
  = \frac{\exp(W_{ij}'\beta_0 + A_{i0} + A_{j0})}{1 + \exp(W_{ij}'\beta_0 + A_{i0} + A_{j0})}
  = \Lambda(W_{ij}'\beta_0 + A_{i0} + A_{j0}),
$$

almost surely. The conditional independence is stated as the product form, almost surely, of the
conditional probability given $(X, A_0)$ of each network $d = (d_{ij})_{i<j}$ with entries in
$\{0, 1\}$: it is the product over the pairs of $\Lambda(W_{ij}'\beta_0 + A_{i0} + A_{j0})$ where
$d_{ij} = 1$ and of $1 - \Lambda(W_{ij}'\beta_0 + A_{i0} + A_{j0})$ where $d_{ij} = 0$.

Stating the conditional independence of the links in this product form is introduced here.

Source: as stated on the repository page [Dyadic link formation with degree
heterogeneity](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Economics/econometric-theory/networks-and-demand/network-formation-with-degree-heterogeneity/dyadic-link-formation-model.md),
which credits [B. S. Graham, *An econometric model of network formation with degree
heterogeneity* (Section 1, link rule (1) and Assumption 1, with the discussion of conditional
independence)][graham2017econometric] (not read; unverified). -/
theorem condProb_link {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒳] {X : Ω → Fin N → 𝒳} {A : Ω → Fin N → ℝ} {w : 𝒳 → 𝒳 → Fin K → ℝ}
    {U : {p : Fin N × Fin N // p.1 < p.2} → Ω → ℝ} (h : IsDyadicLinkFormationModel P X A w U)
    (β : Fin K → ℝ) :
    (∀ p, P⟦{ω | link w β (X ω) (A ω) (fun q => U q ω) p = 1} |
        MeasurableSpace.comap (fun ω => (X ω, A ω)) inferInstance⟧ =ᵐ[P]
      fun ω => Real.sigmoid (w (X ω p.1.1) (X ω p.1.2) ⬝ᵥ β + A ω p.1.1 + A ω p.1.2)) ∧
    ∀ d : {p : Fin N × Fin N // p.1 < p.2} → ℕ, (∀ p, d p ≤ 1) →
      P⟦{ω | ∀ p, link w β (X ω) (A ω) (fun q => U q ω) p = d p} |
          MeasurableSpace.comap (fun ω => (X ω, A ω)) inferInstance⟧ =ᵐ[P]
        fun ω => ∏ p, if d p = 1
          then Real.sigmoid (w (X ω p.1.1) (X ω p.1.2) ⬝ᵥ β + A ω p.1.1 + A ω p.1.2)
          else 1 - Real.sigmoid (w (X ω p.1.1) (X ω p.1.2) ⬝ᵥ β + A ω p.1.1 + A ω p.1.2) := by
  obtain ⟨hX, hA, hw, hU, hind, hcdf, hVU⟩ := h
  have hV : Measurable fun ω => (X ω, A ω) := hX.prodMk hA
  -- the index of the pair `p` at the attributes and heterogeneity terms `v`
  let g : {p : Fin N × Fin N // p.1 < p.2} → (Fin N → 𝒳) × (Fin N → ℝ) → ℝ :=
    fun p v => w (v.1 p.1.1) (v.1 p.1.2) ⬝ᵥ β + v.2 p.1.1 + v.2 p.1.2
  have hg : ∀ p, Measurable (g p) := fun p => by
    have hpair : Measurable fun v : (Fin N → 𝒳) × (Fin N → ℝ) => (v.1 p.1.1, v.1 p.1.2) :=
      ((measurable_pi_apply p.1.1).comp measurable_fst).prodMk
        ((measurable_pi_apply p.1.2).comp measurable_fst)
    have h1 : Measurable fun v : (Fin N → 𝒳) × (Fin N → ℝ) => w (v.1 p.1.1) (v.1 p.1.2) :=
      hw.comp hpair
    have h2 : Measurable fun v : (Fin N → 𝒳) × (Fin N → ℝ) => w (v.1 p.1.1) (v.1 p.1.2) ⬝ᵥ β :=
      (continuous_id.dotProduct continuous_const).measurable.comp h1
    exact (h2.add ((measurable_pi_apply _).comp measurable_snd)).add
      ((measurable_pi_apply _).comp measurable_snd)
  have hIic : ∀ p t, (P.map (U p)).real (Iic t) = Real.sigmoid t := fun p t => by
    rw [← cdf_eq_real, hcdf p]
  have hIoi : ∀ p t, (P.map (U p)).real (Ioi t) = 1 - Real.sigmoid t := fun p t => by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hIic]
  have hle : ∀ p, MeasurableSet {z : ((Fin N → 𝒳) × (Fin N → ℝ)) × ℝ | 0 ≤ g p z.1 - z.2} :=
    fun p => measurableSet_le measurable_const (((hg p).comp measurable_fst).sub measurable_snd)
  refine ⟨fun p => ?_, fun d hd => ?_⟩
  · classical
    let S : {p : Fin N × Fin N // p.1 < p.2} → Set (((Fin N → 𝒳) × (Fin N → ℝ)) × ℝ) :=
      fun q => if q = p then {z | 0 ≤ g p z.1 - z.2} else univ
    have hS : ∀ q, MeasurableSet (S q) := fun q => by
      by_cases hq : q = p
      · simp only [S, hq, ite_true]
        exact hle p
      · simp only [S, hq, ite_false]
        exact MeasurableSet.univ
    have hset : {ω | link w β (X ω) (A ω) (fun q => U q ω) p = 1} =
        {ω | ∀ q, ((X ω, A ω), U q ω) ∈ S q} := by
      ext ω
      simp only [mem_ofPred_eq, link]
      constructor
      · intro h1 q
        by_cases hq : q = p
        · subst hq
          simp only [S, ite_true, mem_ofPred_eq]
          by_contra h2
          rw [ite_eq_right h2] at h1
          exact absurd h1 (by norm_num)
        · simp only [S, hq, ite_false, mem_univ]
      · intro h1
        have := h1 p
        simp only [S, ite_true, mem_ofPred_eq] at this
        rw [ite_eq_left this]
    rw [hset]
    filter_upwards [condProb_forall_mem hV hU hind hVU hS] with ω hω
    rw [hω, Fintype.prod_eq_single p]
    · have : {u | ((X ω, A ω), u) ∈ S p} = Iic (g p (X ω, A ω)) := by
        ext u
        simp only [S, ite_true, mem_ofPred_eq, mem_Iic, sub_nonneg]
      rw [this, hIic]
    · intro q hq
      simp only [S, hq, ite_false, mem_univ, ofPred_true, probReal_univ]
  · let S : {p : Fin N × Fin N // p.1 < p.2} → Set (((Fin N → 𝒳) × (Fin N → ℝ)) × ℝ) :=
      fun q => {z | (if 0 ≤ g q z.1 - z.2 then 1 else 0) = d q}
    have hS : ∀ q, MeasurableSet (S q) := fun q =>
      (Measurable.ite (hle q) measurable_const measurable_const) (measurableSet_singleton (d q))
    have hset : {ω | ∀ p, link w β (X ω) (A ω) (fun q => U q ω) p = d p} =
        {ω | ∀ q, ((X ω, A ω), U q ω) ∈ S q} := rfl
    rw [hset]
    filter_upwards [condProb_forall_mem hV hU hind hVU hS] with ω hω
    rw [hω]
    refine Finset.prod_congr rfl fun q _ => ?_
    by_cases hq : d q = 1
    · have : {u | ((X ω, A ω), u) ∈ S q} = Iic (g q (X ω, A ω)) := by
        ext u
        simp only [S, mem_ofPred_eq, mem_Iic, hq]
        constructor
        · intro h1
          by_contra h2
          rw [ite_eq_right (by linarith)] at h1
          exact absurd h1 (by norm_num)
        · intro h1
          rw [ite_eq_left (by linarith)]
      rw [this, hIic, ite_eq_left hq]
    · have hq0 : d q = 0 := by
        have := hd q
        omega
      have : {u | ((X ω, A ω), u) ∈ S q} = Ioi (g q (X ω, A ω)) := by
        ext u
        simp only [S, mem_ofPred_eq, mem_Ioi, hq0]
        constructor
        · intro h1
          by_contra h2
          rw [ite_eq_left (by linarith)] at h1
          exact absurd h1 (by norm_num)
        · intro h1
          rw [ite_eq_right (by linarith)]
      rw [this, hIoi, ite_eq_right hq]

end Domains.Economics.DyadicLinkFormation
