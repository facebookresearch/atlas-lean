/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Probability.IdentDistribIndep
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.UniformOn
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Moments.Variance
import MathlibExt.Data.Nat.Choose.CentralBinomWallisBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed tours and their almost-sure limit on the unit square

The tour length is minimized over cyclic orderings of a finite sample. Insertion at a vertex
bounds the cost of deleting a point. Packing disjoint disks associated to these costs gives a
uniform variance bound via the leave-one-out inequality. Stitching tours on square grid cells
yields convergence of the normalized means; concentration on square sample sizes gives the
almost-sure limit. The two nearest neighbors, disk probabilities, and a Wallis integral yield
the lower bound $5/8$ for the limiting constant.
-/

@[expose] public section

open scoped BigOperators ENNReal
open Filter MeasureTheory Metric Set

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

/-- **Points of the Euclidean plane.** A planar point is a point of the Euclidean plane
$\mathbb{R}^2$: a pair $(x, y)$ of real numbers, with the Euclidean norm
$\lVert (x, y) \rVert = \sqrt{x^2 + y^2}$. -/
abbrev PlanarPoint := EuclideanSpace ℝ (Fin 2)

local instance planarMeasurableSpace : MeasurableSpace PlanarPoint := borel PlanarPoint
local instance planarBorelSpace : BorelSpace PlanarPoint := ⟨rfl⟩

/-- **Cyclic successor.** For a natural number $n$ and an index $i$ with $0 \le i < n$, the cyclic
successor of $i$ is $(i + 1) \bmod n$; in particular the successor of $n - 1$ is $0$. For $n = 0$
there are no indices. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- **Length of a closed tour.** For points $x_0, \dots, x_{n-1}$ in the Euclidean plane and a
permutation $\sigma$ of $\{0, \dots, n-1\}$, the tour length is
$\sum_{i=0}^{n-1} \lVert x_{\sigma(i)} - x_{\sigma(i+1 \bmod n)} \rVert$, the length of the closed
tour that visits $x_{\sigma(0)}, \dots, x_{\sigma(n-1)}$ in this order and returns to its start. -/
noncomputable def tourLength
    {n : ℕ} (points : Fin n → PlanarPoint) (order : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, dist (points (order i)) (points (order (cyclicNext i)))

/-- **Shortest tour length.** For points $x_0, \dots, x_{n-1}$ in the Euclidean plane, $L_n$ is
the minimum, over all permutations $\sigma$ of $\{0, \dots, n-1\}$, of the length of the closed
tour that visits $x_{\sigma(0)}, \dots, x_{\sigma(n-1)}$ in this order and returns to its start. -/
noncomputable def shortestTourLength {n : ℕ} (points : Fin n → PlanarPoint) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm (Fin n))).inf'
    ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩ (tourLength points)

/-- **Normalized tour length.** Let $\Omega$ be a set and let
$X_0, X_1, X_2, \dots \colon \Omega \to \mathbb{R}^2$ be functions. For an outcome
$\omega \in \Omega$ and $n \ge 1$, the normalized tour length is $L_n(\omega)/\sqrt{n}$, where
$L_n(\omega)$ is the length of a shortest closed tour through $X_0(\omega), \dots, X_{n-1}(\omega)$.
For $n = 0$ it is defined to be $0$.

The value at $n = 0$ does not affect limits as $n \to \infty$. -/
noncomputable def normalizedTourLength
    {Ω : Type*} (points : ℕ → Ω → PlanarPoint) (ω : Ω) (n : ℕ) : ℝ :=
  if 0 < n then
    shortestTourLength (fun i : Fin n => points i.val ω) / Real.sqrt n
  else
    0

/-- **I.i.d. points with a given law.** Let $\Omega$ be a measurable space with a measure
$\mathbb{P}$, let $X_0, X_1, X_2, \dots \colon \Omega \to \mathbb{R}^2$ be functions and let $\nu$
be a measure on the Borel sets of the plane. The $X_i$ are i.i.d. with law $\nu$ when
$\mathbb{P}$ and $\nu$ are probability measures, every $X_i$ is measurable, the $X_i$ are mutually
independent under $\mathbb{P}$, and the distribution of each $X_i$ under $\mathbb{P}$ is $\nu$. -/
def IsIIDWithLaw
    {Ω : Type*}
    (mΩ : MeasurableSpace Ω)
    (probability : Measure Ω)
    (points : ℕ → Ω → PlanarPoint)
    (law : Measure PlanarPoint) : Prop :=
  letI := mΩ
  IsProbabilityMeasure probability ∧
    IsProbabilityMeasure law ∧
    (∀ i, Measurable (points i)) ∧
    ProbabilityTheory.iIndepFun points probability ∧
    ∀ i, Measure.map (points i) probability = law

/-- **I.i.d. realization.** For a measure $\nu$ on the plane, an i.i.d. realization with law $\nu$
consists of a measurable space $\Omega$ with a measure $\mathbb{P}$, together with a sequence
$X_0, X_1, X_2, \dots \colon \Omega \to \mathbb{R}^2$ of points that is i.i.d. with common law
$\nu$ under $\mathbb{P}$. -/
structure IIDRealization (law : Measure PlanarPoint) where
  Ω : Type
  measurableSpace : MeasurableSpace Ω
  probability : Measure Ω
  points : ℕ → Ω → PlanarPoint
  isIID : IsIIDWithLaw measurableSpace probability points law

/-- **Almost-sure BHH limit.** Let $\Omega$ be a measurable space with a measure $\mu$, let
$X_0, X_1, X_2, \dots \colon \Omega \to \mathbb{R}^2$ be functions into the plane, and let $\beta$
be a real number. The sequence has BHH limit $\beta$ when, for $\mu$-almost every
$\omega \in \Omega$, the normalized tour length $L_n(\omega)/\sqrt{n}$ tends to $\beta$ as
$n \to \infty$, where $L_n(\omega)$ is the length of a shortest closed tour through
$X_0(\omega), \dots, X_{n-1}(\omega)$. -/
def HasBHHLimit
    {Ω : Type*}
    (mΩ : MeasurableSpace Ω)
    (probability : Measure Ω)
    (points : ℕ → Ω → PlanarPoint)
    (β : ℝ) : Prop :=
  letI := mΩ
  ∀ᵐ ω ∂probability,
    Tendsto (normalizedTourLength points ω) atTop (nhds β)

/-- **BHH constant of a law.** For a measure $\nu$ on the plane and a real number $\beta$, $\beta$
is a BHH constant for $\nu$ when an i.i.d. realization with law $\nu$ exists and every i.i.d.
realization with law $\nu$ has almost-sure BHH limit $\beta$: almost surely,
$L_n/\sqrt{n} \to \beta$, where $L_n$ is the length of a shortest closed tour through the first
$n$ points.

Requiring a realization to exist keeps the condition from holding vacuously. -/
def IsBHHConstantFor (law : Measure PlanarPoint) (β : ℝ) : Prop :=
  Nonempty (IIDRealization law) ∧
    ∀ realization : IIDRealization law,
      HasBHHLimit realization.measurableSpace realization.probability realization.points β

/-- **BHH limit values of a sampling law.** For a measure $\mu$ on the plane, the BHH limit values
of $\mu$ form the set of real numbers $\beta$ that are BHH limits for $\mu$. -/
def bhhLimitValues (law : Measure PlanarPoint) : Set ℝ :=
  {β | IsBHHConstantFor law β}

/-- **Membership in the set of BHH limit values.** For a measure $\nu$ on the plane and a real
number $\beta$, $\beta$ belongs to the set of BHH limit values of $\nu$ if and only if $\beta$ is a
BHH constant for $\nu$. -/
theorem mem_bhhLimitValues_iff (law : Measure PlanarPoint) (β : ℝ) :
    β ∈ bhhLimitValues law ↔ IsBHHConstantFor law β :=
  Iff.rfl

/-- **Unique BHH constant of a law.** A measure $\nu$ on the plane has a unique BHH constant when
there is exactly one real number $\beta$ that is a BHH constant for $\nu$. -/
def HasUniqueBHHConstantFor (law : Measure PlanarPoint) : Prop :=
  ∃! β : ℝ, IsBHHConstantFor law β

/--
**BHH constant of a sampling law.** For a measure $\mu$ on the plane, the BHH constant of $\mu$
is the infimum of the set of real numbers $\beta$ that are BHH limits for $\mu$. The infimum of a
set of reals that is empty or not bounded below is taken to be $0$.

No existence theorem is assumed: the definition does not presuppose that a BHH limit exists.
-/
noncomputable def bhhConstantFor (law : Measure PlanarPoint) : ℝ :=
  sInf (bhhLimitValues law)

/--
**The BHH constant equals the unique BHH limit.** Let $\mu$ be a measure on the plane and
$\beta$ a real number. If, for every real $\gamma$, $\gamma$ is a BHH limit for $\mu$ if and only
if $\gamma = \beta$, then the BHH constant of $\mu$ (the infimum of its BHH limits) equals $\beta$.

The hypothesis excludes the case with no BHH limit, where the infimum is $0$ by convention.
-/
theorem bhhConstantFor_eq_of_unique_characterization
    (law : Measure PlanarPoint) (β : ℝ)
    (h : ∀ γ : ℝ, IsBHHConstantFor law γ ↔ γ = β) :
    bhhConstantFor law = β := by
  have hset : bhhLimitValues law = {β} := by
    ext γ
    simpa [bhhLimitValues] using h γ
  rw [bhhConstantFor, hset, csInf_singleton]

/-- **Unit square.** The closed unit square $[0,1]^2$: the set of points of the Euclidean plane
both of whose coordinates lie in the interval $[0,1]$. -/
def unitSquare : Set PlanarPoint :=
  {point | ∀ coordinate, point coordinate ∈ Set.Icc (0 : ℝ) 1}

/-- **Uniform law on the unit square.** Lebesgue measure on the Euclidean plane restricted to the
closed unit square $[0,1]^2$. -/
noncomputable def unitSquareUniformLaw : Measure PlanarPoint :=
  volume.restrict unitSquare

/-- **Beardwood–Halton–Hammersley constant.** The Beardwood–Halton–Hammersley constant is the
BHH constant of the uniform law on the closed unit square $[0,1]^2$ (Lebesgue measure restricted
to $[0,1]^2$): the infimum of the set of real numbers $\beta$ such that i.i.d. samples with this
law exist and, for every such sample $X_1, X_2, \dots$, the length of the shortest closed tour
through $X_1, \dots, X_n$ divided by $\sqrt{n}$ tends to $\beta$ almost surely. The infimum of a
set of reals that is empty or not bounded below is taken to be $0$. -/
noncomputable def beardwoodHaltonHammersleyConstant : ℝ :=
  bhhConstantFor unitSquareUniformLaw

/-- **The notation $\beta_2$.** We write $\beta_2$ for the real-valued Beardwood–Halton–Hammersley
constant of the unit square. -/
noncomputable abbrev β₂ : ℝ := beardwoodHaltonHammersleyConstant

/-- **Notation C₁₂ for the BHH constant.** The constant $C_{12}$ is defined to be the
Beardwood–Halton–Hammersley constant $\beta_2$ for uniform points in the unit square; $C_{12}$ is
the name the source uses for it. -/
noncomputable abbrev C₁₂ : ℝ := β₂

/--
**Statement of the Beardwood–Halton–Hammersley theorem.** The proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ is a BHH constant for the uniform law on the closed
unit square $[0,1]^2$, and that every real number $\beta$ that is a BHH constant for this law equals
$\beta_2$. Here a real number $\beta$ is a BHH constant for a law $\mu$ on the plane when a
sequence $X_0, X_1, \dots$ of independent random points with common law $\mu$ exists on some
probability space, and for every such sequence, almost surely $L_n / \sqrt{n} \to \beta$ as
$n \to \infty$, where $L_n$ is the length of the shortest closed tour through $X_0, \dots, X_{n-1}$.
-/
def unitSquareBHHTheorem : Prop :=
  IsBHHConstantFor unitSquareUniformLaw β₂ ∧
    ∀ β : ℝ, IsBHHConstantFor unitSquareUniformLaw β → β = β₂

/--
**Statement of the Beardwood–Halton–Hammersley lower bound.** This is the proposition that the
Beardwood–Halton–Hammersley constant $\beta_2$ for uniform points in the unit square satisfies
$\beta_2 \ge 5/8 = 0.625$, the lower bound reported by Beardwood, Halton and Hammersley (1959).
-/
def bhh1959LowerBound : Prop :=
  (5 : ℝ) / 8 ≤ β₂

private lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  have h (i : Fin 2) : Continuous (fun x : PlanarPoint => x i) := by fun_prop
  have hs : IsClosed (⋂ i : Fin 2, {x : PlanarPoint | x i ∈ Set.Icc (0 : ℝ) 1}) :=
    isClosed_iInter fun i => isClosed_Icc.preimage (h i)
  simpa only [Set.iInter_ofPred, unitSquare] using hs.measurableSet

private lemma volume_unitSquare : volume unitSquare = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have he : unitSquare = parallelepiped b.toBasis := by
    rw [parallelepiped_basis_eq]
    ext x
    simp [unitSquare, b, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [he]
  exact b.volume_parallelepiped

private instance : IsProbabilityMeasure unitSquareUniformLaw :=
  ⟨by simpa [unitSquareUniformLaw] using volume_unitSquare⟩

private noncomputable def coordinateSample (ν : Measure PlanarPoint) [IsProbabilityMeasure ν] :
    IIDRealization ν where
  Ω := ℕ → PlanarPoint
  measurableSpace := inferInstance
  probability := Measure.infinitePi fun _ => ν
  points := fun i x => x i
  isIID := ⟨inferInstance, inferInstance, fun i => measurable_pi_apply i,
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id,
    fun i => Measure.infinitePi_map_eval (fun _ => ν) i⟩

private lemma constant_of_coordinate_limit (ν : Measure PlanarPoint) [IsProbabilityMeasure ν]
    {b : ℝ} (h : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => ν),
      Tendsto (normalizedTourLength (fun i z => z i) x) atTop (nhds b)) :
    IsBHHConstantFor ν b := by
  refine ⟨⟨coordinateSample ν⟩, fun r => ?_⟩
  let m := r.measurableSpace
  obtain ⟨hP, _, hm, hi, hl⟩ := r.isIID
  have : IsProbabilityMeasure r.probability := hP
  have hmap : r.probability.map (fun ω i => r.points i ω) =
      Measure.infinitePi (fun _ : ℕ => ν) :=
    (hi.map_fun_eq_infinitePi_map hm).trans (congrArg Measure.infinitePi (funext hl))
  have hp : MeasurePreserving (fun ω i => r.points i ω) r.probability
      (Measure.infinitePi (fun _ : ℕ => ν)) := ⟨Measurable.of_eval hm, hmap⟩
  exact hp.quasiMeasurePreserving.ae h

private lemma unique_constant {ν : Measure PlanarPoint} {b c : ℝ}
    (hb : IsBHHConstantFor ν b) (hc : IsBHHConstantFor ν c) : b = c := by
  obtain ⟨⟨r⟩, hb⟩ := hb
  let m := r.measurableSpace
  have : IsProbabilityMeasure r.probability := r.isIID.1
  have h := (hb r).and (hc.2 r)
  obtain ⟨ω, hω⟩ := h.exists
  exact tendsto_nhds_unique hω.1 hω.2

private theorem theorem_of_coordinate_limit {b : ℝ}
    (h : HasBHHLimit (coordinateSample unitSquareUniformLaw).measurableSpace
      (coordinateSample unitSquareUniformLaw).probability
      (coordinateSample unitSquareUniformLaw).points b) : unitSquareBHHTheorem ∧ β₂ = b := by
  have hb := constant_of_coordinate_limit unitSquareUniformLaw h
  have heq : β₂ = b := bhhConstantFor_eq_of_unique_characterization _ _ fun c =>
    ⟨fun hc => unique_constant hc hb, fun e => e ▸ hb⟩
  exact ⟨⟨heq ▸ hb, fun _ hc => (unique_constant hc hb).trans heq.symm⟩, heq⟩

private lemma tour_degree_bound {n : ℕ} (points : Fin (n + 3) → PlanarPoint)
    (weight : Fin (n + 3) → ℝ)
    (hw : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      weight i ≤ dist (points i) (points j) + dist (points i) (points k)) :
    ∑ i, weight i ≤ 2 * shortestTourLength points := by
  classical
  let r := Equiv.addRight (1 : Fin (n + 3))
  have hr (i) : r i = cyclicNext i := by
    apply Fin.ext
    simp [r, cyclicNext, Fin.val_add]
  have hn (i) : r i ≠ i := by
    simp [r]
  have hn' (i) : r (r i) ≠ i := by
    intro h
    have z : (1 : Fin (n + 3)) + 1 = 0 := add_left_cancel (a := i)
      (by simpa [r, add_assoc] using h)
    have := congrArg Fin.val z
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    (f := tourLength points) ⟨Equiv.refl _, Finset.mem_univ _⟩
  change _ ≤ 2 * Finset.univ.inf' _ _
  rw [hσ]
  let e := fun i => dist (points (σ i)) (points (σ (r i)))
  have h (i) : weight (σ (r i)) ≤ e i + e (r i) := by
    have hi := hw (σ (r i)) (σ i) (σ (r (r i))) (σ.injective.ne (hn i))
      (σ.injective.ne (hn (r i)).symm) (σ.injective.ne (hn' i).symm)
    simpa only [e, dist_comm (points (σ (r i))) (points (σ i))] using hi
  calc
    ∑ i, weight i = ∑ i, weight (σ (r i)) :=
      ((r.trans σ).sum_comp weight).symm
    _ ≤ ∑ i, (e i + e (r i)) := Finset.sum_le_sum fun i _ => h i
    _ = 2 * tourLength points σ := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp r e, two_mul]
      simp only [e, hr, tourLength]

private lemma next_castSucc {n : ℕ} (i : Fin n) : cyclicNext i.castSucc = i.succ := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

private lemma next_last (n : ℕ) : cyclicNext (Fin.last n) = 0 := by
  apply Fin.ext
  simp [cyclicNext]

private lemma tour_path {n : ℕ} (v : Fin (n + 1) → PlanarPoint) (σ : Equiv.Perm (Fin (n + 1))) :
    tourLength v σ = (∑ i : Fin n, dist (v (σ i.castSucc)) (v (σ i.succ))) +
      dist (v (σ (Fin.last n))) (v (σ 0)) := by
  rw [tourLength, Fin.sum_univ_castSucc]
  simp only [next_castSucc, next_last]

private def appendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (σ.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

private lemma appendPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    appendPerm σ (Fin.last n) = Fin.last n := by simp [appendPerm]

private lemma appendPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    appendPerm σ i.castSucc = (σ i).castSucc := by simp [appendPerm]

private def dropAtLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (h : σ (Fin.last n) = Fin.last n)
    (i : Fin n) : Fin n :=
  ⟨(σ i.castSucc).val, by
    have hn : σ i.castSucc ≠ Fin.last n := h ▸ σ.injective.ne i.castSucc_ne_last
    have hi := (σ i.castSucc).isLt
    have hne : (σ i.castSucc).val ≠ n := fun he => hn (Fin.ext he)
    omega⟩

private lemma cast_dropAtLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) (i : Fin n) :
    (dropAtLast σ h i).castSucc = σ i.castSucc := Fin.ext rfl

private lemma exists_appendPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (h : σ (Fin.last n) = Fin.last n) : ∃ τ, appendPerm τ = σ := by
  have h' : σ.symm (Fin.last n) = Fin.last n := σ.symm_apply_eq.mpr h.symm
  let τ : Equiv.Perm (Fin n) := {
    toFun := dropAtLast σ h
    invFun := dropAtLast σ.symm h'
    left_inv := fun i => by
      apply Fin.ext
      change (σ.symm ((dropAtLast σ h i).castSucc)).val = _
      rw [cast_dropAtLast, σ.symm_apply_apply]
      rfl
    right_inv := fun i => by
      apply Fin.ext
      change (σ ((dropAtLast σ.symm h' i).castSucc)).val = _
      rw [cast_dropAtLast, σ.apply_symm_apply]
      rfl }
  refine ⟨τ, Equiv.ext fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
  · exact (appendPerm_last τ).trans h.symm
  · exact (appendPerm_castSucc τ j).trans (cast_dropAtLast σ h j)

private lemma rotate_tour {n : ℕ} (v : Fin (n + 1) → PlanarPoint) (σ : Equiv.Perm (Fin (n + 1)))
    (a : Fin (n + 1)) : tourLength v ((Equiv.addRight a).trans σ) = tourLength v σ := by
  have hn (i : Fin (n + 1)) : cyclicNext i = i + 1 := by
    apply Fin.ext
    simp [cyclicNext, Fin.val_add, Nat.add_mod]
  unfold tourLength
  convert Equiv.sum_comp (Equiv.addRight a)
    (fun i => dist (v (σ i)) (v (σ (cyclicNext i)))) using 1
  apply Finset.sum_congr rfl
  intro i _
  simp [hn, add_right_comm]

private lemma snoc_tour {n : ℕ} (v : Fin (n + 1) → PlanarPoint) (p : PlanarPoint)
    (σ : Equiv.Perm (Fin (n + 1))) :
    tourLength (Fin.lastCases p v) (appendPerm σ) =
      (∑ i : Fin n, dist (v (σ i.castSucc)) (v (σ i.succ))) +
        dist (v (σ (Fin.last n))) p + dist p (v (σ 0)) := by
  rw [tour_path, Fin.sum_univ_castSucc]
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  simp only [h0, Fin.succ_castSucc, Fin.succ_last, appendPerm_castSucc, appendPerm_last,
    Fin.lastCases_castSucc, Fin.lastCases_last]

private lemma shortest_le_tour {n : ℕ} (v : Fin n → PlanarPoint) (σ : Equiv.Perm (Fin n)) :
    shortestTourLength v ≤ tourLength v σ := Finset.inf'_le _ (Finset.mem_univ _)

private lemma optimal_tour {n : ℕ} (v : Fin n → PlanarPoint) :
    ∃ σ, shortestTourLength v = tourLength v σ := by
  obtain ⟨σ, _, h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) (f := tourLength v)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  exact ⟨σ, h⟩

private theorem deletion_le {n : ℕ} (v : Fin (n + 1) → PlanarPoint) (p : PlanarPoint) :
    shortestTourLength v ≤ shortestTourLength (Fin.lastCases p v) := by
  let M := Fin.last (n + 1)
  obtain ⟨σ, hσ⟩ := optimal_tour (Fin.lastCases p v)
  let a := σ.symm M - M
  let π := (Equiv.addRight a).trans σ
  have hπ : π M = M := by simp [π, a, add_comm M]
  obtain ⟨τ, hτ⟩ := exists_appendPerm π hπ
  have ht := rotate_tour (Fin.lastCases p v) σ a
  change tourLength (Fin.lastCases p v) π = _ at ht
  rw [← hτ, snoc_tour] at ht
  have htri := dist_triangle (v (τ (Fin.last n))) p (v (τ 0))
  have hle := shortest_le_tour v τ
  rw [tour_path] at hle
  linarith

private theorem insertion_le {n : ℕ} (v : Fin (n + 1) → PlanarPoint) (p : PlanarPoint)
    (i : Fin (n + 1)) :
    shortestTourLength (Fin.lastCases p v) ≤ shortestTourLength v + 2 * dist p (v i) := by
  obtain ⟨σ, hσ⟩ := optimal_tour v
  let π := (Equiv.addRight (σ.symm i)).trans σ
  have hp : π 0 = i := by simp [π]
  have hπ := rotate_tour v σ (σ.symm i)
  change tourLength v π = _ at hπ
  rw [tour_path, hp] at hπ
  have hle := shortest_le_tour (Fin.lastCases p v) (appendPerm π)
  rw [snoc_tour, hp] at hle
  have htri := dist_triangle (v (π (Fin.last n))) (v i) p
  rw [dist_comm (v i) p] at htri
  linarith

private noncomputable def sampleTour (n : ℕ) (x : ℕ → PlanarPoint) : ℝ :=
  shortestTourLength (fun i : Fin n => x i)

private lemma sampleTour_nonneg (n : ℕ) (x : ℕ → PlanarPoint) : 0 ≤ sampleTour n x := by
  obtain ⟨σ, h⟩ := optimal_tour (fun i : Fin n => x i)
  rw [sampleTour, h, tourLength]
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

private lemma sampleTour_measurable (n : ℕ) : Measurable (sampleTour n) := by
  let t (σ : Equiv.Perm (Fin n)) (x : ℕ → PlanarPoint) := tourLength (fun i : Fin n => x i) σ
  have hc (σ) : Continuous (t σ) := by unfold t tourLength; fun_prop
  apply Continuous.measurable
  unfold sampleTour shortestTourLength
  exact Continuous.finset_inf'_apply _ (fun σ _ => hc σ)

private lemma compact_unitSquare : IsCompact unitSquare := by
  let S := Set.univ.pi (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)
  have e : WithLp.toLp 2 '' S = unitSquare := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Set.mem_univ_pi.mp hy
    · exact fun hx => ⟨x.ofLp, Set.mem_univ_pi.mpr hx, rfl⟩
  exact e ▸ (isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (α := ℝ)).image
    (show Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → PlanarPoint) by fun_prop)

private lemma sampleTour_memLp (n : ℕ) :
    MemLp (sampleTour n) 2 (Measure.infinitePi fun _ : ℕ => unitSquareUniformLaw) := by
  have hμ : ∀ᵐ y ∂unitSquareUniformLaw, y ∈ unitSquare := ae_restrict_mem measurableSet_unitSquare
  have hs := ae_all_iff.2 fun i : ℕ =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => unitSquareUniformLaw) i)
      |>.quasiMeasurePreserving.ae hμ
  refine MemLp.of_bound (sampleTour_measurable n).aestronglyMeasurable
    (n * Metric.diam unitSquare) ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sampleTour_nonneg _ _)]
  refine (shortest_le_tour _ (Equiv.refl (Fin n))).trans ?_
  unfold tourLength
  exact (Finset.sum_le_sum (fun i _ => Metric.dist_le_diam_of_mem compact_unitSquare.isBounded
    (hx (i : Fin n).val) (hx (cyclicNext i).val))).trans_eq (by simp)

private lemma sampleTour_monotone (x : ℕ → PlanarPoint) : Monotone (fun n => sampleTour n x) := by
  apply monotone_nat_of_le_succ
  rintro (_ | n)
  · have h : sampleTour 0 x = 0 := by simp [sampleTour, shortestTourLength, tourLength]
    rw [h]
    exact sampleTour_nonneg _ _
  · have he : (fun i : Fin (n + 2) => x i) =
        Fin.lastCases (x (n + 1)) (fun i : Fin (n + 1) => x i) := by
      funext i
      exact Fin.lastCases (by simp) (fun j => by simp) i
    unfold sampleTour
    rw [he]
    exact deletion_le _ _

private lemma sq_interpolation {L : ℕ → ℝ} (hpos : ∀ n, 0 ≤ L n) (hm : Monotone L) {b : ℝ}
    (hs : Tendsto (fun k : ℕ => L (k ^ 2) / k) atTop (nhds b)) :
    Tendsto (fun n : ℕ => L n / Real.sqrt n) atTop (nhds b) := by
  have hq : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (k ^ 2)).mono fun _ hn => Nat.le_sqrt'.2 hn
  have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (nhds 1) := by
    apply (show Tendsto (fun k : ℕ => 1 + (k : ℝ)⁻¹) atTop (nhds 1) by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv).congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hL : Tendsto (fun k : ℕ => (k : ℝ) / (k + 1)) atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hR.inv₀ one_ne_zero
  have hlo := (hs.mul hL).comp hq
  have hhi := ((hs.comp (tendsto_add_atTop_nat 1)).mul hR).comp hq
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hlo)
    (by simpa only [mul_one] using hhi)
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    let k := n.sqrt
    have hk0 : 1 ≤ k := Nat.le_sqrt'.2 (by simpa using hn)
    have hk : (0 : ℝ) < k := by exact_mod_cast hk0
    have hk' : (0 : ℝ) < k + 1 := by positivity
    have hn' : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h1 : k ^ 2 ≤ n := Nat.sqrt_le' n
    have h2 : n ≤ (k + 1) ^ 2 := (Nat.lt_succ_sqrt' n).le
    have h1' : (k : ℝ) ≤ Real.sqrt n := (Real.le_sqrt (by positivity) (by positivity)).2
      (by exact_mod_cast h1)
    have h2' : Real.sqrt n ≤ (k : ℝ) + 1 := (Real.sqrt_le_iff).2
      ⟨by positivity, by exact_mod_cast h2⟩
  · change L (k ^ 2) / k * (k / ((k : ℝ) + 1)) ≤ L n / Real.sqrt n
    calc
      _ = L (k ^ 2) / ((k : ℝ) + 1) := by field_simp
      _ ≤ _ := div_le_div₀ (hpos _) (hm h1) hn' h2'
  · change L ((k + 1) ^ 2) / ((k + 1 : ℕ) : ℝ) * (((k : ℝ) + 1) / k) ≥ L n / Real.sqrt n
    rw [Nat.cast_add_one]
    calc
      _ ≤ L ((k + 1) ^ 2) / k := div_le_div₀ (hpos _) (hm h2) hk h1'
      _ = _ := by field_simp

private lemma square_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hY : ∀ k, MemLp (Y (k ^ 2)) 2 P)
    {C : ℝ} (hC : ∀ k, ProbabilityTheory.variance (Y (k ^ 2)) P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun k : ℕ => (Y (k ^ 2) ω - ∫ z, Y (k ^ 2) z ∂P) / k)
      atTop (nhds 0) := by
  let f (k : ℕ) (ω : Ω) := (Y (k ^ 2) ω - ∫ z, Y (k ^ 2) z ∂P) / k
  have hc (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, |f k ω| < ε := by
    let E (k : ℕ) := {ω | ε ≤ |f k ω|}
    have bound (k : ℕ) : P (E k) ≤ ENNReal.ofReal (C / ε ^ 2 * (1 / (k : ℝ) ^ 2)) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [E, f, hε.not_ge]
      have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have heq : E k = {ω | ε * k ≤ |Y (k ^ 2) ω - ∫ z, Y (k ^ 2) z ∂P|} := by
        ext ω
        simp [E, f, abs_div, le_div_iff₀ hk']
      rw [heq]
      refine (ProbabilityTheory.meas_ge_le_variance_div_sq (hY k) (mul_pos hε hk')).trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ C / (ε * k) ^ 2 := div_le_div_of_nonneg_right (hC k) (sq_nonneg _)
        _ = _ := by rw [mul_pow]; ring
    have hs : Summable (fun k : ℕ => C / ε ^ 2 * (1 / (k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
    have ha := ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum bound))
    filter_upwards [ha] with ω hω
    exact hω.mono fun k hk => lt_of_not_ge hk
  have h := ae_all_iff.2 (fun m : ℕ => hc (1 / ((m : ℝ) + 1)) (by positivity))
  filter_upwards [h] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω m] with k hk
  simpa only [Real.dist_eq, sub_zero, f] using hk.trans hm

private theorem theorem_of_tour_moments {C b : ℝ}
    (hC : ∀ k : ℕ, ProbabilityTheory.variance (sampleTour (k ^ 2))
      (Measure.infinitePi fun _ : ℕ => unitSquareUniformLaw) ≤ C)
    (hm : Tendsto (fun k : ℕ => (∫ x, sampleTour (k ^ 2) x
      ∂Measure.infinitePi (fun _ : ℕ => unitSquareUniformLaw)) / k) atTop (nhds b)) :
    unitSquareBHHTheorem ∧ β₂ = b := by
  apply theorem_of_coordinate_limit
  change ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => unitSquareUniformLaw), _
  filter_upwards [square_concentration sampleTour (fun k => sampleTour_memLp (k ^ 2)) hC] with x hx
  have hs : Tendsto (fun k : ℕ => sampleTour (k ^ 2) x / k) atTop (nhds b) := by
    simpa only [sub_div, sub_add_cancel, zero_add] using hx.add hm
  apply (sq_interpolation (fun n => sampleTour_nonneg n x) (sampleTour_monotone x) hs).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [normalizedTourLength, hn, sampleTour, coordinateSample]

private lemma rotate_tour_congr {n : ℕ} (v : Fin n → PlanarPoint) (ρ : Equiv.Perm (Fin n)) :
    shortestTourLength (v ∘ ρ) = shortestTourLength v := by
  obtain ⟨a, ha⟩ := optimal_tour v
  obtain ⟨b, hb⟩ := optimal_tour (v ∘ ρ)
  apply le_antisymm
  · rw [ha]
    simpa [tourLength, Function.comp_def] using shortest_le_tour (v ∘ ρ) (a.trans ρ.symm)
  · rw [hb]
    exact shortest_le_tour v (b.trans ρ)

private lemma tour_subfamily_le {m n : ℕ} (v : Fin n → PlanarPoint) (φ : Fin m ↪ Fin n) :
    shortestTourLength (v ∘ φ) ≤ shortestTourLength v := by
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective φ φ.injective
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLEEmb hmn) φ
    (Fin.castLEEmb hmn).injective φ.injective
  let X (i : ℕ) : PlanarPoint := if h : i < n then v (ρ ⟨i, h⟩) else 0
  have hm : sampleTour m X = shortestTourLength (v ∘ φ) := by
    unfold sampleTour
    congr 1
    funext i
    calc
      X i = v (ρ (i.castLE hmn)) := by simp [X, i.isLt.trans_le hmn, Fin.castLE]
      _ = (v ∘ φ) i := congrArg v (hρ i)
  have hn : sampleTour n X = shortestTourLength (v ∘ ρ) := by
    unfold sampleTour
    congr 1
    funext i
    simp [X, i.isLt]
  simpa only [hm, hn, rotate_tour_congr] using sampleTour_monotone X hmn

private lemma grid_mean_converges (A err : ℕ → ℝ) (hA : Monotone A)
    (hA₀ : ∀ n, 0 ≤ A n) (he₀ : ∀ k, 0 ≤ err k) (he : Tendsto err atTop (nhds 0))
    (hgrid : ∀ k m : ℕ, 0 < k → 0 < m →
      A (m * k) ≤ (m * k : ℕ) * (A k / k + err k)) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => A n / n) atTop (nhds b) := by
  let u (k : ℕ) := A k / k + err k
  let S := u '' Set.Ioi 0
  have hS : S.Nonempty := ⟨u 1, 1, Nat.zero_lt_one, rfl⟩
  have hu (k : ℕ) : 0 ≤ u k := add_nonneg (div_nonneg (hA₀ _) (Nat.cast_nonneg _)) (he₀ _)
  have hb : BddBelow S := ⟨0, by rintro _ ⟨k, _, rfl⟩; exact hu k⟩
  refine ⟨sInf S, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro y hy
    filter_upwards [he.eventually_lt_const (sub_pos.mpr hy), eventually_gt_atTop 0] with n hε hn
    have hmin := csInf_le hb (show u n ∈ S from ⟨n, hn, rfl⟩)
    dsimp [u] at hmin
    linarith
  · intro y hy
    obtain ⟨_, ⟨k, hk, rfl⟩, hky⟩ := exists_lt_of_csInf_lt hS hy
    have hsmall : Tendsto (fun n : ℕ => (k * u k) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hsmall.eventually_lt_const (sub_pos.mpr hky), eventually_gt_atTop 0]
      with n hε hn
    have hk' : 0 < k := hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let m := n / k + 1
    have hlow : n ≤ m * k := by
      have hr := Nat.mod_lt n hk'
      have hd := Nat.mod_add_div n k
      dsimp [m]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (n / k) k]
      omega
    have hhigh : m * k ≤ n + k := by
      dsimp [m]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self n k) k
    have hbound : A n ≤ ((n : ℝ) + k) * u k :=
      (hA hlow).trans ((hgrid k m hk' (Nat.succ_pos _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hhigh) (hu k)))
    have hdiv := div_le_div_of_nonneg_right hbound hn'.le
    calc
      A n / n ≤ ((n : ℝ) + k) * u k / n := hdiv
      _ = u k + (k * u k) / n := by field_simp
      _ < y := by linarith

private noncomputable def squareMean (k : ℕ) : ℝ :=
  ∫ x, sampleTour (k ^ 2) x ∂Measure.infinitePi (fun _ : ℕ => unitSquareUniformLaw)

private noncomputable def wallisTerm (m : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ m

private lemma wallis_recurrence (m : ℕ) :
    (2 * (m : ℝ) + 3) * wallisTerm (m + 1) = (2 * m + 2) * wallisTerm m := by
  let D (t : ℝ) := (2 * (m : ℝ) + 3) * (1 - t ^ 2) ^ (m + 1) -
    (2 * m + 2) * (1 - t ^ 2) ^ m
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t * (1 - t ^ 2) ^ (m + 1)) (D x) x := by
    have h := (hasDerivAt_id x).mul
      (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).pow (m + 1))
    apply h.congr_deriv
    simp [D, pow_succ]
    ring
  have hcont : Continuous D := by dsimp [D]; fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) (hcont.intervalIntegrable _ _)
  dsimp [D] at hf
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hf
  simpa [wallisTerm, sub_eq_zero] using hf

private lemma wallis_identity (m : ℕ) :
    2 * ((m : ℝ) + 1) * (m + 1).centralBinom * wallisTerm m = (4 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => norm_num [wallisTerm, Nat.centralBinom]
  | succ m ih =>
    have hc : ((m : ℝ) + 2) * (m + 2).centralBinom =
        2 * (2 * ((m : ℝ) + 1) + 1) * (m + 1).centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ (m + 1)
    push_cast
    calc
      _ = 4 * (m + 1).centralBinom * ((2 * (m : ℝ) + 3) * wallisTerm (m + 1)) := by
        linear_combination 2 * wallisTerm (m + 1) * hc
      _ = 4 * (2 * ((m : ℝ) + 1) * (m + 1).centralBinom * wallisTerm m) := by
        rw [wallis_recurrence]; ring
      _ = _ := by rw [ih, pow_succ (4 : ℝ) (m + 1)]; ring

private lemma wallis_lower (m : ℕ) :
    Real.sqrt Real.pi ≤ 2 * Real.sqrt ((m : ℝ) + 1) * wallisTerm m := by
  let n := m + 1
  let c : ℝ := n.centralBinom
  have hc : 0 < c := Nat.cast_pos.mpr (Nat.centralBinom_pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hv : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn
  have hW := (Nat.two_mul_sixteen_pow_lt_centralBinom_sq_mul_pi_and_lt n).2
  have h16 : (16 : ℝ) ^ n = ((4 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [h16] at hW
  change c ^ 2 * (4 * (n : ℝ) + 1) * Real.pi < _ at hW
  have hsmall : (c * Real.sqrt n * Real.sqrt Real.pi) ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt Real.pi_pos.le]
    nlinarith [mul_nonneg (sq_nonneg c) Real.pi_pos.le]
  have hroot := (sq_le_sq₀ (by positivity) (by positivity)).mp hsmall
  have hJ : 2 * (n : ℝ) * c * wallisTerm m = (4 : ℝ) ^ n := by
    simpa only [n, c, Nat.cast_succ] using wallis_identity m
  rw [← hJ] at hroot
  have he : (n : ℝ) = (m : ℝ) + 1 := Nat.cast_succ _
  rw [← he]
  apply (mul_le_mul_iff_of_pos_left (mul_pos hc hv)).mp
  calc
    _ ≤ 2 * (n : ℝ) * c * wallisTerm m := hroot
    _ = _ := by linear_combination -2 * c * wallisTerm m * Real.sq_sqrt hn.le

private lemma binomial_tail_integral (m : ℕ) :
    (∫ t in (0 : ℝ)..1, 2 * (1 - t ^ 2) ^ (m + 1) +
      ((m : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ m) = 5 / 2 * wallisTerm (m + 1) := by
  have he (t : ℝ) : 2 * (1 - t ^ 2) ^ (m + 1) + ((m : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ m =
      (1 - m : ℝ) * (1 - t ^ 2) ^ (m + 1) + (m + 1 : ℝ) * (1 - t ^ 2) ^ m := by
    rw [pow_succ]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  change (1 - m : ℝ) * wallisTerm (m + 1) + (m + 1 : ℝ) * wallisTerm m = _
  linarith [wallis_recurrence m]

private theorem scaled_tail_lower (m : ℕ) :
    5 / 8 ≤ Real.sqrt ((m : ℝ) + 2) / (2 * Real.sqrt Real.pi) *
      (∫ t in (0 : ℝ)..1, 2 * (1 - t ^ 2) ^ (m + 1) +
        ((m : ℝ) + 1) * t ^ 2 * (1 - t ^ 2) ^ m) := by
  rw [binomial_tail_integral]
  have h := wallis_lower (m + 1)
  rw [Nat.cast_add_one, show (m : ℝ) + 1 + 1 = m + 2 by ring] at h
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  calc
    5 / 8 = (5 / (8 * Real.sqrt Real.pi)) * Real.sqrt Real.pi := by field_simp
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 5 / (8 * Real.sqrt Real.pi))).trans_eq
        (by ring)

private def otherPairs {m : ℕ} (i : Fin (m + 3)) : Finset (Fin (m + 3) × Fin (m + 3)) :=
  Finset.univ.filter (fun p => i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 ≠ p.2)

private lemma otherPairs_nonempty {m : ℕ} (i : Fin (m + 3)) : (otherPairs i).Nonempty := by
  let a : Fin (m + 3) := ⟨0, by omega⟩
  let b : Fin (m + 3) := ⟨1, by omega⟩
  let c : Fin (m + 3) := ⟨2, by omega⟩
  let s := Equiv.swap a i
  have h : s a = i := Equiv.swap_apply_left _ _
  refine ⟨(s b, s c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change i ≠ s b ∧ i ≠ s c ∧ s b ≠ s c
  rw [← h]
  have hab : a ≠ b := fun e => by have he := congrArg Fin.val e; norm_num [a, b] at he
  have hac : a ≠ c := fun e => by have he := congrArg Fin.val e; norm_num [a, c] at he
  have hbc : b ≠ c := fun e => by have he := congrArg Fin.val e; norm_num [b, c] at he
  exact ⟨s.injective.ne hab, s.injective.ne hac, s.injective.ne hbc⟩

private noncomputable def nearestPairSum {m : ℕ} (v : Fin (m + 3) → PlanarPoint)
    (i : Fin (m + 3)) : ℝ :=
  (otherPairs i).inf' (otherPairs_nonempty i) fun p => dist (v i) (v p.1) + dist (v i) (v p.2)

private lemma nearest_pair_lower {m : ℕ} (v : Fin (m + 3) → PlanarPoint) :
    ∑ i, nearestPairSum v i ≤ 2 * shortestTourLength v := by
  apply tour_degree_bound
  intro i j k hij hik hjk
  exact Finset.inf'_le (b := (j, k)) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hik, hjk⟩)

private lemma independent_shell_mass {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (m : ℕ) {B : Set α} (hB : MeasurableSet B) :
    let P := Measure.pi fun _ : Fin (m + 1) => ν
    2 * P.real (Set.univ.pi fun _ => Bᶜ) +
      (∑ i : Fin (m + 1), P.real (Set.univ.pi fun j => if j = i then B else Bᶜ)) =
      2 * (1 - ν.real B) ^ (m + 1) + ((m : ℝ) + 1) * ν.real B * (1 - ν.real B) ^ m := by
  classical
  dsimp only
  have h (s : Fin (m + 1) → Set α) :
      (Measure.pi fun _ : Fin (m + 1) => ν).real (Set.univ.pi s) = ∏ j, ν.real (s j) := by
    simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have h1 (i : Fin (m + 1)) :
      (∏ j : Fin (m + 1), ν.real (if j = i then B else Bᶜ)) = ν.real B * (ν.real Bᶜ) ^ m := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_true]
    congr 1
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, ν.real Bᶜ :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      _ = _ := by simp
  simp only [h, h1, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_succ, probReal_compl_eq_one_sub hB]
  ring

private noncomputable def omitPoint {n : ℕ} (v : Fin (n + 1) → PlanarPoint)
    (i : Fin (n + 1)) (j : Fin n) : PlanarPoint := v (Equiv.swap i (Fin.last n) j.castSucc)

private lemma add_one_difference {n : ℕ} (v : Fin (n + 2) → PlanarPoint) (i : Fin (n + 2)) :
    0 ≤ shortestTourLength v - shortestTourLength (omitPoint v i) ∧
      ∀ j ≠ i, shortestTourLength v - shortestTourLength (omitPoint v i) ≤
        2 * dist (v i) (v j) := by
  let e := Equiv.swap i (Fin.last (n + 1))
  have h : v ∘ e = Fin.lastCases (v i) (omitPoint v i) := by
    funext j
    exact Fin.lastCases (by simp [e]) (fun _ => by simp [omitPoint, e]) j
  have he := rotate_tour_congr v e
  rw [h] at he
  constructor
  · linarith [deletion_le (omitPoint v i) (v i)]
  · intro j hj
    have hne : e j ≠ Fin.last (n + 1) := by
      rw [← show e i = Fin.last (n + 1) from Equiv.swap_apply_left _ _]
      exact e.injective.ne hj
    let t := (e j).castPred hne
    have ht : t.castSucc = e j := Fin.castSucc_castPred _ _
    have hv : omitPoint v i t = v j := by simp [omitPoint, ht, e]
    have hh := insertion_le (omitPoint v i) (v i) t
    rw [he, hv] at hh
    linarith

private lemma disk_area (x : PlanarPoint) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
  simp [ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

private lemma mass_disk_le (x : PlanarPoint) {r : ℝ} (hr : 0 ≤ r) :
    unitSquareUniformLaw.real (ball x r) ≤ Real.pi * r ^ 2 := by
  rw [← disk_area x hr, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono measure_ball_ne_top (Measure.restrict_le_self _)

private noncomputable def packingBound : ℝ := 16 * (2 * diam unitSquare + 1) ^ 2

private lemma deletion_energy {n : ℕ} (v : Fin (n + 2) → PlanarPoint) (hv : ∀ i, v i ∈ unitSquare) :
    ∑ i, (shortestTourLength v - shortestTourLength (omitPoint v i)) ^ 2 ≤ packingBound := by
  let d (i : Fin (n + 2)) := shortestTourLength v - shortestTourLength (omitPoint v i)
  let B (i : Fin (n + 2)) := ball (v i) (d i / 4)
  let R := 2 * diam unitSquare + 1
  have h0 : (0 : PlanarPoint) ∈ unitSquare := by intro i; simp
  have hd := fun i => (add_one_difference v i).1
  have hb := fun i => (add_one_difference v i).2
  have hdis : Pairwise fun i j => Disjoint (B i) (B j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hi : dist z (v i) < d i / 4 := hzi
    have hj : dist z (v j) < d j / 4 := hzj
    have h₁ := hb i j hij.symm
    have h₂ := hb j i hij
    rw [dist_comm (v j) (v i)] at h₂
    have ht := dist_triangle_left (v i) (v j) z
    dsimp only [d] at hi hj
    linarith [dist_comm z (v i), dist_comm z (v j)]
  have hsub : (⋃ i, B i) ⊆ ball 0 R := by
    rintro z ⟨_, ⟨i, rfl⟩, hz⟩
    have hi := Metric.dist_le_diam_of_mem compact_unitSquare.isBounded (hv i) h0
    let j : Fin (n + 2) := if i = 0 then 1 else 0
    have hji : j ≠ i := by
      by_cases h : i = 0
      · subst i; simp [j]
      · simpa [j, h] using Ne.symm h
    have hj := Metric.dist_le_diam_of_mem compact_unitSquare.isBounded (hv i) (hv j)
    have ht := hb i j hji
    change dist z (v i) < _ / 4 at hz
    change dist z 0 < 2 * diam unitSquare + 1
    dsimp only [d] at hz
    linarith [dist_triangle z (v i) 0, diam_nonneg (s := unitSquare)]
  have hR : 0 ≤ R := by dsimp [R]; linarith [diam_nonneg (s := unitSquare)]
  have ha := measureReal_mono (μ := (volume : Measure PlanarPoint)) hsub measure_ball_ne_top
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_ball), disk_area _ hR] at ha
  have he (i) : volume.real (B i) = Real.pi / 16 * (d i) ^ 2 := by
    change volume.real (ball (v i) (d i / 4)) = _
    rw [disk_area _ (div_nonneg (hd i) (by norm_num))]
    ring
  simp_rw [he] at ha
  rw [← Finset.mul_sum] at ha
  change (∑ i, d i ^ 2) ≤ 16 * R ^ 2
  apply (mul_le_mul_iff_of_pos_left (show 0 < Real.pi / 16 by positivity)).mp
  exact ha.trans_eq (by ring)

private def MB {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

private lemma MB.comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : β → ℝ}
    (hf : MB f) {p : α → β} (hp : Measurable p) : MB (fun x => f (p x)) :=
  ⟨hf.1.comp hp, hf.2.imp fun _ h x => h (p x)⟩

private lemma MB.sub {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : MB f) (hg : MB g) :
    MB (fun x => f x - g x) := by
  obtain ⟨M, hM⟩ := hf.2
  obtain ⟨N, hN⟩ := hg.2
  exact ⟨hf.1.sub hg.1, M + N, fun x => (abs_sub _ _).trans (add_le_add (hM x) (hN x))⟩

private lemma MB.sq {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : MB f) :
    MB (fun x => f x ^ 2) := by
  obtain ⟨M, hM⟩ := hf.2
  refine ⟨hf.1.pow_const 2, M ^ 2, fun x => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hM x) _

private lemma MB.lp {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : MB f) (μ : Measure α)
    [IsFiniteMeasure μ] : MemLp f 2 μ := by
  obtain ⟨M, hM⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable M
    (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hM x))

private lemma MB.intg {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : MB f) (μ : Measure α)
    [IsFiniteMeasure μ] : Integrable f μ := (hf.lp μ).integrable (by norm_num)

private lemma MB.jensen {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : MB f) (μ : Measure α)
    [IsProbabilityMeasure μ] : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h := ProbabilityTheory.variance_nonneg f μ
  rw [ProbabilityTheory.variance_eq_sub (hf.lp μ)] at h
  exact sub_nonneg.mp h

private lemma MB.center {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : MB f) (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) :
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  have he (x) : (f x - c) ^ 2 = f x ^ 2 - (2 * c) * f x + c ^ 2 := by ring
  simp_rw [he]
  have hi : Integrable (fun x => f x ^ 2 - (2 * c) * f x) μ :=
    (hf.sq.intg μ).sub ((hf.intg μ).const_mul (2 * c))
  rw [integral_add hi (integrable_const (c ^ 2)), integral_sub (hf.sq.intg μ)
    ((hf.intg μ).const_mul (2 * c)), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  nlinarith [sq_nonneg ((∫ x, f x ∂μ) - c)]

private noncomputable def sectionMean {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) (r : Fin n → α) : ℝ :=
  ∫ a, f (Fin.insertNth (α := fun _ => α) 0 a r) ∂μ

private lemma MB.avg {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} (hf : MB f) : MB (sectionMean μ f) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
  have hm := (hf.1.comp e.symm.measurable).stronglyMeasurable.integral_prod_left' (μ := μ)
  obtain ⟨M, hM⟩ := hf.2
  refine ⟨hm.measurable, M, fun r => ?_⟩
  simpa [sectionMean, probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ)
    (.of_forall fun a => (Real.norm_eq_abs _).trans_le (hM (Fin.insertNth 0 a r)))

private noncomputable abbrev sampleLaw {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) :=
  Measure.pi fun _ : Fin n => μ

private lemma split_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {n : ℕ} {f : (Fin (n + 1) → α) → ℝ} (hf : MB f) :
    (∫ x, f x ∂sampleLaw μ (n + 1)) = ∫ r, sectionMean μ f r ∂sampleLaw μ n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
  let F := f ∘ e.symm
  have he : MeasurePreserving e (sampleLaw μ (n + 1)) (μ.prod (sampleLaw μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  calc
    _ = ∫ x, F (e x) ∂sampleLaw μ (n + 1) := by simp only [F, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply]
    _ = ∫ p, F p ∂μ.prod (sampleLaw μ n) := he.integral_comp' F
    _ = _ := integral_prod_symm F ((hf.comp e.symm.measurable).intg _)

private lemma MB.fiber {α : Type*} [MeasurableSpace α] {n : ℕ} {f : (Fin (n + 1) → α) → ℝ}
    (hf : MB f) (r : Fin n → α) : MB (fun a => f (Fin.insertNth 0 a r)) :=
  hf.comp ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm.measurable.comp
    measurable_prodMk_right)

private theorem leave_one_out {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ]
    (n : ℕ) (f : (Fin n → α) → ℝ) (g : Fin n → (Fin n → α) → ℝ) (hf : MB f)
    (hg : ∀ i, MB (g i)) (hi : ∀ i x a, g i (Function.update x i a) = g i x) :
    (∫ x, f x ^ 2 ∂sampleLaw μ n) - (∫ x, f x ∂sampleLaw μ n) ^ 2 ≤
      ∑ i, ∫ x, (f x - g i x) ^ 2 ∂sampleLaw μ n := by
  induction n with
  | zero =>
    have he : f = fun _ => f default := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [he]
    simp
  | succ n ih =>
    let j (i : Fin n) := (0 : Fin (n + 1)).succAbove i
    let G := sectionMean μ f
    let H (i : Fin n) := sectionMean μ (g (j i))
    have hj (i : Fin n) (r : Fin n → α) (b : α) : H i (Function.update r i b) = H i r := by
      apply integral_congr_ae
      filter_upwards with a
      exact (congrArg (g (j i)) (Fin.insertNth_update ..)).trans (hi _ _ _)
    have hIH := ih G H (hf.avg μ) (fun i => (hg (j i)).avg μ) hj
    have hc (r : Fin n → α) : sectionMean μ (fun x => f x ^ 2) r - G r ^ 2 ≤
        sectionMean μ (fun x => (f x - g 0 x) ^ 2) r := by
      obtain ⟨a₀⟩ := μ.nonempty_of_neZero
      let c := g 0 (Fin.insertNth 0 a₀ r)
      have he (a : α) : g 0 (Fin.insertNth 0 a r) = c := by
        simpa only [Fin.update_insertNth] using hi 0 (Fin.insertNth 0 a₀ r) a
      exact ((hf.fiber r).center μ c).trans_eq (integral_congr_ae (.of_forall fun a => by
        dsimp only; rw [he]))
    have h0 := integral_mono (((hf.sq.avg μ).intg (sampleLaw μ n)).sub (((hf.avg μ).sq).intg _))
      ((((hf.sub (hg 0)).sq).avg μ).intg _) hc
    simp only [Pi.sub_apply] at h0
    rw [integral_sub ((hf.sq.avg μ).intg _) ((hf.avg μ).sq.intg _)] at h0
    have htail (i : Fin n) : (∫ r, (G r - H i r) ^ 2 ∂sampleLaw μ n) ≤
        ∫ x, (f x - g (j i) x) ^ 2 ∂sampleLaw μ (n + 1) := by
      rw [split_mean μ (hf.sub (hg (j i))).sq]
      apply integral_mono (((hf.avg μ).sub ((hg _).avg μ)).sq.intg _)
        ((((hf.sub (hg _)).sq).avg μ).intg _)
      intro r
      dsimp only [G, H, sectionMean]
      rw [← integral_sub ((hf.fiber r).intg _) (((hg _).fiber r).intg _)]
      exact ((hf.fiber r).sub ((hg _).fiber r)).jensen μ
    have ht := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htail i
    rw [Fin.sum_univ_succAbove _ 0, split_mean μ hf.sq, split_mean μ hf,
      split_mean μ (hf.sub (hg 0)).sq]
    dsimp only [G] at hIH ht
    dsimp only [j] at ht
    linarith

private noncomputable def inSquare (x : PlanarPoint) : PlanarPoint := unitSquare.indicator id x

private lemma inSquare_mem (x : PlanarPoint) : inSquare x ∈ unitSquare := by
  classical
  by_cases h : x ∈ unitSquare
  · simp [inSquare, h]
  · simpa [inSquare, h] using (show (0 : PlanarPoint) ∈ unitSquare by intro i; simp)

private lemma measurable_shortest (n : ℕ) : Measurable (@shortestTourLength n) := by
  let ext (x : Fin n → PlanarPoint) (i : ℕ) := if h : i < n then x ⟨i, h⟩ else 0
  have h : Measurable ext := Measurable.of_eval fun i => by
    by_cases hi : i < n <;> simp only [ext, hi, ↓reduceDIte]
    · exact measurable_pi_apply _
    · exact measurable_const
  have he (x) : sampleTour n (ext x) = shortestTourLength x := by
    simp [sampleTour, ext]
  simpa only [Function.comp_def, he] using (sampleTour_measurable n).comp h

private lemma MB.shortest {α : Type*} [MeasurableSpace α] {n : ℕ} (v : α → Fin n → PlanarPoint)
    (hm : ∀ j, Measurable fun x => v x j) (hv : ∀ x j, v x j ∈ unitSquare) :
    MB (fun x => shortestTourLength (v x)) := by
  refine ⟨(measurable_shortest n).comp (Measurable.of_eval hm), n * diam unitSquare, fun x => ?_⟩
  obtain ⟨σ, hσ⟩ := optimal_tour (v x)
  rw [abs_of_nonneg (show 0 ≤ shortestTourLength (v x) by
    rw [hσ]; exact Finset.sum_nonneg fun _ _ => dist_nonneg)]
  apply (shortest_le_tour _ (Equiv.refl _)).trans
  exact (Finset.sum_le_sum fun i _ => Metric.dist_le_diam_of_mem compact_unitSquare.isBounded
    (hv x i) (hv x (cyclicNext i))).trans_eq (by simp)

private lemma projection_law {ι κ : Type*} [Fintype ι] (e : ι ↪ κ) :
    MeasurePreserving (fun x : κ → PlanarPoint => fun i => x (e i))
      (Measure.infinitePi fun _ : κ => unitSquareUniformLaw)
      (Measure.pi fun _ : ι => unitSquareUniformLaw) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _, ?_⟩
  rw [Measure.map_infinitePi_infinitePi_of_inj e.injective, Measure.infinitePi_eq_pi]

private lemma prefix_preserving (n : ℕ) :
    MeasurePreserving (fun x : ℕ → PlanarPoint => fun i : Fin n => x i)
      (Measure.infinitePi fun _ : ℕ => unitSquareUniformLaw) (sampleLaw unitSquareUniformLaw n) :=
  projection_law (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ)

private lemma subsample_law {s n : ℕ} (e : Fin s ↪ Fin n) : MeasurePreserving
    (fun x : Fin n → PlanarPoint => x ∘ e) (sampleLaw unitSquareUniformLaw n)
      (sampleLaw unitSquareUniformLaw s) := by
  have hsrc : (Measure.infinitePi fun _ : Fin n => unitSquareUniformLaw) =
      sampleLaw unitSquareUniformLaw n := by
    unfold sampleLaw
    apply Measure.infinitePi_eq_pi
  rw [← hsrc]
  exact projection_law e

private theorem uniform_variance (n : ℕ) : ProbabilityTheory.variance (sampleTour n)
    (Measure.infinitePi fun _ : ℕ => unitSquareUniformLaw) ≤ packingBound := by
  rcases n with _ | n
  · have h : sampleTour 0 = 0 := by ext x; simp [sampleTour, shortestTourLength, tourLength]
    rw [h]
    simpa [packingBound] using (show (0 : ℝ) ≤ 16 * (2 * diam unitSquare + 1) ^ 2 by positivity)
  rcases n with _ | n
  · have h : sampleTour 1 = 0 := by
      funext x
      obtain ⟨σ, he⟩ := optimal_tour (fun i : Fin 1 => x i)
      change shortestTourLength _ = 0
      rw [he, tourLength]
      simp [cyclicNext]
    rw [h]
    simpa [packingBound] using (show (0 : ℝ) ≤ 16 * (2 * diam unitSquare + 1) ^ 2 by positivity)
  let μ := unitSquareUniformLaw
  let P := sampleLaw μ (n + 2)
  let V (x : Fin (n + 2) → PlanarPoint) := inSquare ∘ x
  let f (x) := shortestTourLength (V x)
  let g (i : Fin (n + 2)) (x) := shortestTourLength (omitPoint (V x) i)
  have hm : Measurable inSquare := measurable_id.indicator measurableSet_unitSquare
  have hf : MB f := MB.shortest V (fun _ => hm.comp (measurable_pi_apply _))
    (fun x i => inSquare_mem (x i))
  have hg (i) : MB (g i) := MB.shortest _ (fun _ => hm.comp (measurable_pi_apply _))
    (fun _ _ => inSquare_mem _)
  have hind (i : Fin (n + 2)) (x) (a) : g i (Function.update x i a) = g i x := by
    apply congrArg shortestTourLength
    funext j
    have hne : Equiv.swap i (Fin.last (n + 1)) j.castSucc ≠ i := by
      have h := Equiv.swap_apply_right i (Fin.last (n + 1))
      exact fun hbad => j.castSucc_ne_last ((Equiv.swap _ _).injective (hbad.trans h.symm))
    simp [omitPoint, V, Function.update_of_ne hne]
  have hE := leave_one_out μ _ f g hf hg hind
  rw [← integral_finsetSum _ (fun i _ => (hf.sub (hg i)).sq.intg P)] at hE
  have hbound : (∫ x, ∑ i, (f x - g i x) ^ 2 ∂P) ≤ packingBound := by
    simpa using integral_mono (integrable_finsetSum _ fun i _ => (hf.sub (hg i)).sq.intg P)
      (integrable_const (μ := P) packingBound)
      (fun x => deletion_energy (V x) fun i => inSquare_mem _)
  have hp := prefix_preserving (n + 2)
  have ha : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ i, x i ∈ unitSquare :=
    ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_unitSquare)
  have he : sampleTour (n + 2) =ᵐ[Measure.infinitePi fun _ : ℕ => μ]
      fun x => f (fun i => x i) := by
    filter_upwards [ha] with x hx
    unfold sampleTour f V
    congr 1
    funext i
    simp [inSquare, hx]
  rw [ProbabilityTheory.variance_congr he]
  change ProbabilityTheory.variance (f ∘ _) _ ≤ _
  rw [← ProbabilityTheory.variance_map (hf.1.aemeasurable) hp.measurable.aemeasurable, hp.map_eq,
    ProbabilityTheory.variance_eq_sub (hf.lp P)]
  exact hE.trans hbound

private def tailPoly (m : ℕ) (p : ℝ) : ℝ :=
  2 * (1 - p) ^ (m + 1) + ((m : ℝ) + 1) * p * (1 - p) ^ m

private lemma tailPoly_antitone (m : ℕ) : AntitoneOn (tailPoly m) (Icc 0 1) := by
  cases m with
  | zero => intro a ha b hb hab; simp [tailPoly]; linarith
  | succ m =>
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · unfold tailPoly; fun_prop
    · unfold tailPoly; fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      have hd := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have h := ((hd.pow (m + 2)).const_mul 2).add
        (((hasDerivAt_id x).const_mul (((m + 1 : ℕ) : ℝ) + 1)).mul (hd.pow (m + 1)))
      change deriv (fun p : ℝ => 2 * (1 - p) ^ (m + 2) +
        (((m + 1 : ℕ) : ℝ) + 1) * p * (1 - p) ^ (m + 1)) x ≤ 0
      apply h.deriv.le.trans
      simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_succ, Nat.add_one_sub_one,
        zero_sub, mul_neg_one, mul_one]
      have h₁ := mul_nonneg (show 0 ≤ (m : ℝ) + 2 by positivity) (pow_nonneg hx' (m + 1))
      have h₂ := mul_nonneg (mul_nonneg (show 0 ≤ ((m : ℝ) + 2) * (m + 1) by positivity)
        hx.1.le) (pow_nonneg hx' m)
      nlinarith only [h₁, h₂]

private lemma disk_shell_lower (m : ℕ) (x : PlanarPoint) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tailPoly m (t ^ 2) ≤
      tailPoly m (unitSquareUniformLaw.real (ball x (t / Real.sqrt Real.pi))) := by
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  have hp := mass_disk_le x (div_nonneg ht.1 hπ.le)
  rw [div_pow, Real.sq_sqrt Real.pi_pos.le] at hp
  have he : Real.pi * (t ^ 2 / Real.pi) = t ^ 2 := by field_simp
  rw [he] at hp
  have ht' : t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]⟩
  exact tailPoly_antitone m ⟨measureReal_nonneg, hp.trans ht'.2⟩ ht' hp

private noncomputable def rectCredit {n : ℕ} (A : Fin n → Set PlanarPoint)
    (y : Fin n → PlanarPoint) : ℝ :=
  (univ.pi A).indicator (fun _ => (1 : ℝ)) y

private noncomputable def shell {m : ℕ} (B : Set PlanarPoint)
    (y : Fin (m + 1) → PlanarPoint) : ℝ :=
  2 * rectCredit (fun _ => Bᶜ) y +
    ∑ i : Fin (m + 1), rectCredit (fun j => if j = i then B else Bᶜ) y

private lemma shell_mean (m : ℕ) {B : Set PlanarPoint} (hB : MeasurableSet B) :
    (∫ y, shell (m := m) B y ∂sampleLaw unitSquareUniformLaw (m + 1)) =
      tailPoly m (unitSquareUniformLaw.real B) := by
  let P := sampleLaw unitSquareUniformLaw (m + 1)
  have hm (A : Fin (m + 1) → Set PlanarPoint) (hA : ∀ i, MeasurableSet (A i)) :
      MeasurableSet (univ.pi A) := MeasurableSet.univ_pi hA
  have I (A : Fin (m + 1) → Set PlanarPoint) (hA : ∀ i, MeasurableSet (A i)) :
      Integrable (rectCredit A) P := (integrable_const (1 : ℝ)).indicator (hm A hA)
  have E (A : Fin (m + 1) → Set PlanarPoint) (hA : ∀ i, MeasurableSet (A i)) :
      (∫ y, rectCredit A y ∂P) = P.real (univ.pi A) := by
    simp only [rectCredit, integral_indicator_const _ (hm A hA), smul_eq_mul, mul_one]
  have H (i j : Fin (m + 1)) : MeasurableSet (if j = i then B else Bᶜ) := by split <;> measurability
  unfold shell
  rw [integral_add ((I _ (fun _ => hB.compl)).const_mul 2)
    (integrable_finsetSum _ (fun i _ => I _ (H i))), integral_const_mul,
    integral_finsetSum _ (fun i _ => I _ (H i)), E _ (fun _ => hB.compl)]
  simp_rw [E _ (H _)]
  exact independent_shell_mass _ m hB

open scoped Classical in
private lemma shell_le_two_misses {m : ℕ} (B : Set PlanarPoint) (y : Fin (m + 1) → PlanarPoint)
    {j k : Fin (m + 1)} (hjk : j ≠ k) : shell B y ≤
      (if y j ∈ B then 0 else 1) + (if y k ∈ B then 0 else 1) := by
  classical
  by_cases he : ∀ i, y i ∉ B
  · have hs (i : Fin (m + 1)) : y ∉ univ.pi (fun t => if t = i then B else Bᶜ) := by
      intro h; exact he i (by simpa using mem_univ_pi.mp h i)
    have h0 : y ∈ univ.pi fun _ => Bᶜ := mem_univ_pi.mpr he
    norm_num [shell, rectCredit, h0, hs, he]
  push Not at he
  obtain ⟨i, hi⟩ := he
  have h0 : y ∉ univ.pi fun _ => Bᶜ := fun h => mem_univ_pi.mp h i hi
  have hs (t : Fin (m + 1)) (ht : t ≠ i) :
      y ∉ univ.pi (fun a => if a = t then B else Bᶜ) := by
    intro h; exact (show y i ∉ B by simpa [Ne.symm ht] using mem_univ_pi.mp h i) hi
  rw [shell, Finset.sum_eq_single i (fun t _ ht => by simp [rectCredit, hs t ht]) (by simp)]
  simp only [rectCredit, Set.indicator_of_notMem h0, mul_zero, zero_add]
  by_cases hy : y ∈ univ.pi (fun a => if a = i then B else Bᶜ)
  · rw [Set.indicator_of_mem hy]
    have h (t : Fin (m + 1)) (ht : t ≠ i) : y t ∉ B := by simpa [ht] using mem_univ_pi.mp hy t
    by_cases hji : j = i
    · subst j; simp [hi, h k hjk.symm]
    · simp [h j hji]; split <;> norm_num
  · rw [Set.indicator_of_notMem hy]; split <;> split <;> norm_num

private noncomputable abbrev radiiLaw : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private instance : IsProbabilityMeasure radiiLaw := ⟨by simp [radiiLaw, Real.volume_Ioc]⟩

private lemma shell_MB {α : Type*} [MeasurableSpace α] {m : ℕ}
    (c : α → PlanarPoint) (r : α → ℝ) (y : α → Fin (m + 1) → PlanarPoint)
    (hc : Measurable c) (hr : Measurable r) (hy : ∀ j, Measurable fun a => y a j) :
    MB (fun a => shell (ball (c a) (r a)) (y a)) := by
  classical
  let rect (b : Finset (Fin (m + 1))) (a : α) :=
    rectCredit (fun j => if j ∈ b then ball (c a) (r a) else (ball (c a) (r a))ᶜ) (y a)
  have H (b : Finset (Fin (m + 1))) : MB (rect b) := by
    let S := ⋂ j, {a : α | if j ∈ b then dist (y a j) (c a) < r a else ¬dist (y a j) (c a) < r a}
    have hS : MeasurableSet S := MeasurableSet.iInter fun j => by
      by_cases h : j ∈ b <;> simp only [h, ↓reduceIte]
      · exact measurableSet_lt ((hy j).dist hc) hr
      · exact (measurableSet_lt ((hy j).dist hc) hr).compl
    have he : rect b = S.indicator (fun _ => (1 : ℝ)) := by
      funext a
      have hm : y a ∈ univ.pi (fun j => if j ∈ b then ball (c a) (r a) else (ball (c a) (r a))ᶜ) ↔
          a ∈ S := by
        simp only [mem_univ_pi, S, mem_iInter, mem_ofPred_eq]
        exact forall_congr' fun j => by by_cases h : j ∈ b <;> simp [h, mem_ball]
      simp only [rect, rectCredit, Set.indicator, hm]
    rw [he]
    refine ⟨measurable_const.indicator hS, 1, fun a => ?_⟩
    by_cases h : a ∈ S <;> simp [h]
  have h₀ : MB (fun a => rectCredit (fun _ => (ball (c a) (r a))ᶜ) (y a)) := by
    simpa only [rect, Finset.notMem_empty, ite_false] using H ∅
  have h₁ (i : Fin (m + 1)) : MB (fun a =>
      rectCredit (fun j => if j = i then ball (c a) (r a) else (ball (c a) (r a))ᶜ) (y a)) := by
    simpa only [rect, Finset.mem_singleton] using H {i}
  refine ⟨(measurable_const.mul h₀.1).add (Finset.measurable_fun_sum _ fun i _ => (h₁ i).1), ?_⟩
  refine ⟨2 + (m + 1 : ℕ), fun a => ?_⟩
  have hb (A : Fin (m + 1) → Set PlanarPoint) : rectCredit A (y a) ∈ Icc (0 : ℝ) 1 := by
    by_cases h : y a ∈ univ.pi A <;> simp [rectCredit, h]
  unfold shell
  rw [abs_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (hb _).1)
    (Finset.sum_nonneg fun i _ => (hb _).1))]
  exact add_le_add ((mul_le_mul_of_nonneg_left (hb _).2 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (by ring))
    ((Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      (hb (fun j => if j = i then _ else _)).2).trans_eq (by simp))

private noncomputable def scaledCredit {m : ℕ} (v : Fin (m + 3) → PlanarPoint)
    (i : Fin (m + 3)) (t : ℝ) : ℝ := shell (ball (v i) (t / Real.sqrt Real.pi)) (v ∘ i.succAbove)

private lemma miss_integral {d : ℝ} (hd : 0 ≤ d) :
    (∫ t, (if d < t / Real.sqrt Real.pi then (0 : ℝ) else 1) ∂radiiLaw) ≤
      Real.sqrt Real.pi * d := by
  have hπ := Real.sqrt_pos.mpr Real.pi_pos
  let b := d * Real.sqrt Real.pi
  have he (t : ℝ) : (if d < t / Real.sqrt Real.pi then (0 : ℝ) else 1) =
      (Iic b).indicator (fun _ => (1 : ℝ)) t := by
    by_cases h : t ≤ b
    · simp [Set.indicator, lt_div_iff₀ hπ, show ¬d * Real.sqrt Real.pi < t from not_lt.mpr h, h]
    · simp [Set.indicator, lt_div_iff₀ hπ, show d * Real.sqrt Real.pi < t from lt_of_not_ge h, h]
  simp_rw [he]
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one,
    measureReal_restrict_apply measurableSet_Iic]
  have hs : Iic b ∩ Ioc 0 1 ⊆ Ioc 0 b := fun _ h => ⟨h.2.1, h.1⟩
  have h := measureReal_mono (μ := volume) hs (by simp)
  simpa [Real.volume_real_Ioc, max_eq_left (mul_nonneg hd hπ.le), b, mul_comm] using h

private lemma integrated_credit_le {m : ℕ} (v : Fin (m + 3) → PlanarPoint) (i : Fin (m + 3)) :
    (∫ t, scaledCredit v i t ∂radiiLaw) ≤ Real.sqrt Real.pi * nearestPairSum v i := by
  obtain ⟨⟨j, k⟩, hmem, he⟩ := Finset.exists_mem_eq_inf' (s := otherPairs i)
    (f := fun p => dist (v i) (v p.1) + dist (v i) (v p.2)) (otherPairs_nonempty i)
  obtain ⟨_, hij, hik, hjk⟩ := Finset.mem_filter.mp hmem
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hik.symm
  let d (j : Fin (m + 2)) := dist (v (i.succAbove j)) (v i)
  let W (j : Fin (m + 2)) (t : ℝ) : ℝ := if d j < t / Real.sqrt Real.pi then 0 else 1
  have hW (j) : Integrable (W j) radiiLaw := by
    refine Integrable.of_bound (show Measurable (W j) from measurable_const.ite
      (measurableSet_lt measurable_const (measurable_id.div_const _))
      measurable_const).aestronglyMeasurable 1 (.of_forall fun t => ?_)
    dsimp [W]; split <;> norm_num
  have h := integral_mono ((shell_MB (fun _ : ℝ => v i) (fun t => t / Real.sqrt Real.pi)
    (fun _ => v ∘ i.succAbove) measurable_const (measurable_id.div_const _)
    (fun _ => measurable_const)).intg radiiLaw)
    ((hW a).add (hW b)) (fun t => shell_le_two_misses (ball (v i) (t / Real.sqrt Real.pi))
      (v ∘ i.succAbove) (j := a) (k := b) (fun hab => hjk (congrArg i.succAbove hab)))
  change (∫ t, scaledCredit v i t ∂radiiLaw) ≤ ∫ t, W a t + W b t ∂radiiLaw at h
  rw [integral_add (hW _) (hW _)] at h
  unfold nearestPairSum
  rw [he, mul_add]
  apply h.trans
  simpa only [W, d, dist_comm (v i)] using
    add_le_add (miss_integral (d := d a) dist_nonneg) (miss_integral (d := d b) dist_nonneg)

private lemma credit_mean (m : ℕ) (i : Fin (m + 3)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tailPoly (m + 1) (t ^ 2) ≤
      ∫ v, scaledCredit v i t ∂sampleLaw unitSquareUniformLaw (m + 3) := by
  let μ := unitSquareUniformLaw
  let P := sampleLaw μ (m + 2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 3) => PlanarPoint) i
  have he : MeasurePreserving e (sampleLaw μ (m + 3)) (μ.prod P) :=
    measurePreserving_piFinSuccAbove _ i
  let F (p : PlanarPoint × (Fin (m + 2) → PlanarPoint)) :=
    shell (ball p.1 (t / Real.sqrt Real.pi)) p.2
  have hF : MB F := shell_MB _ _ _ measurable_fst measurable_const
    (fun j => (measurable_pi_apply j).comp measurable_snd)
  have hf := hF.intg (μ.prod P)
  calc
    _ = ∫ _ : PlanarPoint, tailPoly (m + 1) (t ^ 2) ∂μ := by simp
    _ ≤ ∫ c, ∫ y, F (c, y) ∂P ∂μ := by
      apply integral_mono (integrable_const _) hf.integral_prod_left
      intro c
      exact (disk_shell_lower (m + 1) c ht).trans_eq (shell_mean _ measurableSet_ball).symm
    _ = ∫ p, F p ∂μ.prod P := (integral_prod _ hf).symm
    _ = _ := (he.integral_comp' F).symm

private theorem finite_mean_lower (m : ℕ) : 5 / 8 ≤
    (∫ x, sampleTour (m + 3) x ∂Measure.infinitePi (fun _ : ℕ => unitSquareUniformLaw)) /
      Real.sqrt ((m : ℝ) + 3) := by
  let P := sampleLaw unitSquareUniformLaw (m + 3)
  let W (i : Fin (m + 3)) (p : (Fin (m + 3) → PlanarPoint) × ℝ) := scaledCredit p.1 i p.2
  have hW (i) : MB (W i) := shell_MB _ _ _ ((measurable_pi_apply i).comp measurable_fst)
    (measurable_snd.div_const _)
    (fun j => (measurable_pi_apply (i.succAbove j)).comp measurable_fst)
  let I := ∫ t, tailPoly (m + 1) (t ^ 2) ∂radiiLaw
  have hI (i : Fin (m + 3)) : I ≤ ∫ v, ∫ t, W i (v, t) ∂radiiLaw ∂P := by
    rw [integral_integral_swap ((hW i).intg (P.prod radiiLaw))]
    have hc : Continuous (fun t : ℝ => tailPoly (m + 1) (t ^ 2)) := by unfold tailPoly; fun_prop
    apply integral_mono_ae (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hW i).intg (P.prod radiiLaw)).integral_prod_right
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with t ht
    exact credit_mean m i ⟨ht.1.le, ht.2⟩
  have hp := prefix_preserving (m + 3)
  have hT : Integrable (@shortestTourLength (m + 3)) P :=
    (hp.integrable_comp (measurable_shortest _).aestronglyMeasurable).mp
      ((sampleTour_memLp _).integrable (by norm_num))
  let T := ∫ x, sampleTour (m + 3) x ∂Measure.infinitePi (fun _ : ℕ => unitSquareUniformLaw)
  have hT' : T = ∫ v, shortestTourLength v ∂P :=
    hp.hasLaw.integral_comp (measurable_shortest _).aestronglyMeasurable
  have hb : ((m : ℝ) + 3) * I ≤ (2 * Real.sqrt Real.pi) * T := by
    rw [hT']
    calc
      _ = ∑ _i : Fin (m + 3), I := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hI i
      _ = ∫ v, ∑ i, (∫ t, W i (v, t) ∂radiiLaw) ∂P := (integral_finsetSum _
        (fun i _ => ((hW i).intg (P.prod radiiLaw)).integral_prod_left)).symm
      _ ≤ _ := by
        rw [← integral_const_mul]
        apply integral_mono (integrable_finsetSum _ fun i _ =>
          ((hW i).intg (P.prod radiiLaw)).integral_prod_left) (hT.const_mul _)
        intro v
        calc
          _ ≤ ∑ i, Real.sqrt Real.pi * nearestPairSum v i := Finset.sum_le_sum fun i _ =>
            integrated_credit_le v i
          _ = _ := (Finset.mul_sum ..).symm
          _ ≤ _ := (mul_le_mul_of_nonneg_left (nearest_pair_lower v) (Real.sqrt_nonneg _)).trans_eq
            (by ring)
  have h := scaled_tail_lower (m + 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at h
  change 5 / 8 ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) + 2) / (2 * Real.sqrt Real.pi) * I at h
  rw [Nat.cast_add_one, show (m : ℝ) + 1 + 2 = m + 3 by ring] at h
  have hs : 0 < Real.sqrt ((m : ℝ) + 3) := Real.sqrt_pos.2 (by positivity)
  have hπ : 0 < 2 * Real.sqrt Real.pi := by positivity
  apply h.trans
  change _ ≤ T / Real.sqrt _
  rw [le_div_iff₀ hs, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hπ]
  calc
    _ = ((m : ℝ) + 3) * I := by
      linear_combination I * Real.sq_sqrt (by positivity : 0 ≤ (m : ℝ) + 3)
    _ ≤ _ := hb.trans_eq (mul_comm ..)

private theorem conclusions_of_grid {err : ℕ → ℝ} (he₀ : ∀ k, 0 ≤ err k)
    (he : Tendsto err atTop (nhds 0)) (hgrid : ∀ k m : ℕ, 0 < k → 0 < m →
      squareMean (m * k) ≤ (m * k : ℕ) * (squareMean k / k + err k)) :
    unitSquareBHHTheorem ∧ bhh1959LowerBound := by
  have hA : Monotone squareMean := fun i j hij => integral_mono
    ((sampleTour_memLp _).integrable (by norm_num)) ((sampleTour_memLp _).integrable (by norm_num))
    (fun x => sampleTour_monotone x (Nat.pow_le_pow_left hij 2))
  obtain ⟨b, hb⟩ := grid_mean_converges _ err hA
    (fun k => integral_nonneg fun x => sampleTour_nonneg (k ^ 2) x) he₀ he hgrid
  obtain ⟨ht, hβ⟩ := theorem_of_tour_moments (fun k => uniform_variance (k ^ 2)) hb
  refine ⟨ht, ?_⟩
  change 5 / 8 ≤ β₂
  rw [hβ]
  apply ge_of_tendsto hb
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk3 : 3 ≤ k ^ 2 := by nlinarith
  have h := finite_mean_lower (k ^ 2 - 3)
  have hn : k ^ 2 - 3 + 3 = k ^ 2 := Nat.sub_add_cancel hk3
  have hc : ((k ^ 2 - 3 : ℕ) : ℝ) + 3 = (k : ℝ) ^ 2 := by exact_mod_cast hn
  rw [hn, hc, Real.sqrt_sq (Nat.cast_nonneg k)] at h
  exact h

private noncomputable def meanLength (n : ℕ) : ℝ :=
  ∫ x, sampleTour n x ∂Measure.infinitePi (fun _ : ℕ => unitSquareUniformLaw)

private lemma mean_increment_sq (n : ℕ) :
    ((n : ℝ) + 2) * (meanLength (n + 2) - meanLength (n + 1)) ^ 2 ≤ packingBound := by
  let μ := unitSquareUniformLaw
  let P := sampleLaw μ (n + 2)
  let v (x : Fin (n + 2) → PlanarPoint) := inSquare ∘ x
  let f (x) := shortestTourLength (v x)
  let g (i : Fin (n + 2)) (x) := shortestTourLength (omitPoint (v x) i)
  have hm : Measurable inSquare := measurable_id.indicator measurableSet_unitSquare
  have hb {k : ℕ} : MB (fun x : Fin k → PlanarPoint => shortestTourLength (inSquare ∘ x)) :=
    MB.shortest _ (fun i => hm.comp (measurable_pi_apply i)) fun _ _ => inSquare_mem _
  have hp (k : ℕ) : (∫ x : Fin k → PlanarPoint, shortestTourLength (inSquare ∘ x)
      ∂sampleLaw μ k) = meanLength k := by
    rw [← (prefix_preserving k).hasLaw.integral_comp hb.1.aestronglyMeasurable]
    apply integral_congr_ae
    have ha : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => μ), ∀ i, x i ∈ unitSquare :=
      ae_all_iff.2 fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i)
        |>.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_unitSquare)
    filter_upwards [ha] with x hx
    change shortestTourLength _ = shortestTourLength _
    congr 1
    funext i
    simp [inSquare, hx]
  have hg (i) : MB (g i) := MB.shortest _ (fun _ => hm.comp (measurable_pi_apply _))
    (fun _ _ => inSquare_mem _)
  have hgI (i) : (∫ x, g i x ∂P) = meanLength (n + 1) := by
    let e : Fin (n + 1) ↪ Fin (n + 2) :=
      Fin.castSuccEmb.trans (Equiv.swap i (Fin.last (n + 1))).toEmbedding
    exact ((subsample_law e).hasLaw.integral_comp (f := fun y => shortestTourLength (inSquare ∘ y))
      hb.1.aestronglyMeasurable).trans (hp _)
  have hJ (i) : (meanLength (n + 2) - meanLength (n + 1)) ^ 2 ≤ ∫ x, (f x - g i x) ^ 2 ∂P := by
    have h := (MB.sub (show MB f from hb) (hg i)).jensen P
    rw [integral_sub ((show MB f from hb).intg P) ((hg i).intg P)] at h
    change ((∫ x, f x ∂P) - (∫ x, g i x ∂P)) ^ 2 ≤ _ at h
    rw [show (∫ x, f x ∂P) = meanLength (n + 2) from hp _, hgI] at h
    exact h
  calc
    _ = ∑ _i : Fin (n + 2), (meanLength (n + 2) - meanLength (n + 1)) ^ 2 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hJ i
    _ = _ := (integral_finsetSum _ (fun i _ => ((MB.sub hb (hg i)).sq).intg P)).symm
    _ ≤ _ := by
      simpa using integral_mono (integrable_finsetSum _ fun i _ => ((MB.sub hb (hg i)).sq).intg P)
        (integrable_const (μ := P) packingBound)
        (fun x => deletion_energy (v x) fun i => inSquare_mem _)

private lemma meanLength_mono : Monotone meanLength := fun i j h => integral_mono
  ((sampleTour_memLp _).integrable (by norm_num)) ((sampleTour_memLp _).integrable (by norm_num))
  (fun x => sampleTour_monotone x h)

private lemma meanLength_le_square (k : ℕ) (hk : 0 < k) (n : ℕ) :
    meanLength n ≤ squareMean k + (Real.sqrt packingBound / k) * |(n : ℝ) - k ^ 2| := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hc : 0 ≤ packingBound := by unfold packingBound; positivity
  have he : squareMean k = meanLength (k ^ 2) := rfl
  rw [he]
  by_cases h : n ≤ k ^ 2
  · exact (meanLength_mono h).trans (le_add_of_nonneg_right (by positivity))
  have hn : k ^ 2 ≤ n := by omega
  have hinc (s : ℕ) (hs : k ^ 2 ≤ s) :
      meanLength (s + 1) - meanLength s ≤ Real.sqrt packingBound / k := by
    cases s with
    | zero => exact False.elim (by have h := pow_pos hk 2; omega)
    | succ t =>
      let d := meanLength (t + 2) - meanLength (t + 1)
      have hd := mean_increment_sq t
      have hle : (k : ℝ) ^ 2 ≤ (t : ℝ) + 2 := by exact_mod_cast (Nat.le_succ_of_le hs)
      have h₂ := (mul_le_mul_of_nonneg_right hle (sq_nonneg d)).trans hd
      have h₃ : (d * (k : ℝ)) ^ 2 ≤ (Real.sqrt packingBound) ^ 2 := by
        rw [mul_pow, mul_comm (d ^ 2), Real.sq_sqrt hc]
        exact h₂
      apply (le_div_iff₀ hk').2
      exact ((le_abs_self _).trans ((sq_le_sq.mp h₃).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))))
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn))]
  clear h
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hi := hinc t ht
    push_cast
    linarith

private lemma cell_count_correction {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (k : ℕ) (hk : 0 < k) (N : α → ℕ)
    (hN : MB (fun x => (N x : ℝ) - k ^ 2)) (hL : Integrable (fun x => meanLength (N x)) P)
    (hvar : (∫ x, ((N x : ℝ) - k ^ 2) ^ 2 ∂P) ≤ (k : ℝ) ^ 2) :
    (∫ x, meanLength (N x) ∂P) ≤ squareMean k + Real.sqrt packingBound := by
  let G (x : α) := |(N x : ℝ) - k ^ 2|
  have hG : MB G := ⟨continuous_abs.measurable.comp hN.1,
    hN.2.imp fun M h x => by simpa [G] using h x⟩
  have hJ := hG.jensen P
  simp only [G, sq_abs] at hJ
  have hE : (∫ x, G x ∂P) ≤ (k : ℝ) := (le_abs_self _).trans
    ((sq_le_sq.mp (hJ.trans hvar)).trans_eq (abs_of_nonneg (Nat.cast_nonneg k)))
  let c := Real.sqrt packingBound / k
  have h := integral_mono hL (show Integrable (fun x => squareMean k + c * G x) P from
    (integrable_const _).add ((hG.intg P).const_mul _)) (fun x => meanLength_le_square k hk (N x))
  rw [integral_add (integrable_const _) ((hG.intg P).const_mul c), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hc : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hcancel : c * k = Real.sqrt packingBound := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
  exact h.trans (add_le_add (le_refl (squareMean k))
    ((mul_le_mul_of_nonneg_left hE hc).trans_eq hcancel))

private theorem conclusions_of_tiling {C : ℝ} (hC : 0 ≤ C)
    (htile : ∀ k m : ℕ, 0 < k → 0 < m → squareMean (m * k) ≤ m * (squareMean k + C)) :
    unitSquareBHHTheorem ∧ bhh1959LowerBound := by
  apply conclusions_of_grid (err := fun k => C / k) (fun k => div_nonneg hC (Nat.cast_nonneg _))
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro k m hk hm
  refine (htile k m hk hm).trans_eq ?_
  rw [Nat.cast_mul, ← add_div]
  field_simp

open scoped Pointwise

/-- **Length of a walk.** For points $a$, $b$ and a finite list $x_1, \dots, x_k$ of points of the
Euclidean plane, the length $\lVert a - x_1 \rVert + \lVert x_1 - x_2 \rVert + \dots +
\lVert x_k - b \rVert$ of the walk from $a$ to $b$ that visits $x_1, \dots, x_k$ in this order; for
the empty list it is $\lVert a - b \rVert$. -/
noncomputable def walkCost (a : PlanarPoint) : List PlanarPoint → PlanarPoint → ℝ
  | [], b => dist a b
  | x :: xs, b => dist a x + walkCost x xs b

private lemma walk_ofFn {n : ℕ} (u : Fin (n + 1) → PlanarPoint) (b : PlanarPoint) :
    walkCost (u 0) (List.ofFn fun j : Fin n => u j.succ) b =
      (∑ j : Fin n, dist (u j.castSucc) (u j.succ)) + dist (u (Fin.last n)) b := by
  induction n with
  | zero => simp [walkCost]
  | succ n ih =>
    rw [List.ofFn_succ, walkCost, Fin.sum_univ_succ, add_assoc (dist _ _)]
    congr 1
    exact ih (fun j => u j.succ)

private lemma walk_retarget (a b c : PlanarPoint) (xs : List PlanarPoint) :
    walkCost a xs b ≤ walkCost a xs c + dist c b := by
  induction xs generalizing a with
  | nil => exact dist_triangle _ _ _
  | cons x xs ih => simp only [walkCost]; linarith [ih x]

private lemma local_walk {n : ℕ} (u : Fin n → PlanarPoint) (a : PlanarPoint) (R : ℝ) (hR : 0 ≤ R)
    (hu : ∀ i, dist a (u i) ≤ R) : ∃ l : List PlanarPoint,
    (∀ i, u i ∈ l) ∧ walkCost a l a ≤ shortestTourLength u + 2 * R := by
  cases n with
  | zero => exact ⟨[], fun i => i.elim0, by simp [walkCost, shortestTourLength, tourLength, hR]⟩
  | succ n =>
    obtain ⟨σ, he⟩ := optimal_tour u
    let v := u ∘ σ
    refine ⟨List.ofFn v, fun i => List.mem_ofFn.mpr ⟨σ.symm i, by simp [v]⟩, ?_⟩
    rw [List.ofFn_succ, walkCost, he, tour_path]
    have h := walk_retarget (v 0) a (v 0) (List.ofFn fun i : Fin n => v i.succ)
    rw [walk_ofFn v (v 0)] at h
    change dist a (v 0) + _ ≤ _
    dsimp only [v, Function.comp_apply] at *
    linarith [hu (σ 0), dist_comm a (u (σ 0))]

private lemma tour_of_range {k n : ℕ} (u : Fin n → PlanarPoint) (v : Fin k → PlanarPoint)
    (h : ∀ i, ∃ j, u i = v j) : shortestTourLength u ≤ shortestTourLength v := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hi : Function.Injective u
    · choose f hf using h
      let e : Fin n ↪ Fin k :=
        ⟨f, fun i j h => hi ((hf i).trans ((congrArg v h).trans (hf j).symm))⟩
      have he : u = v ∘ e := funext hf
      rw [he]; exact tour_subfamily_le _ _
    · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hi
      match n with
      | 0 => exact i.elim0
      | 1 => exact (hij (Subsingleton.elim _ _)).elim
      | n + 2 =>
        have hu := (add_one_difference u i).2 j hij.symm
        rw [he, dist_self, mul_zero] at hu
        have h' := ih (n + 1) (by omega) (omitPoint u i)
          (fun t => h (Equiv.swap i (Fin.last (n + 1)) t.castSucc))
        linarith

/-- **Shortest tour versus a closed walk.** Let $v_0, \dots, v_{n-1}$ be points of the Euclidean
plane, possibly repeated, with $n \ge 0$. Fix a planar point $b$ and a finite list $X$ of planar
points. If each $v_i$ equals $b$ or occurs in $X$, the shortest closed tour through the $v_i$
has length at most that of the walk from $b$ through $X$ in order and back to $b$. -/
lemma tour_le_walk {n : ℕ} (v : Fin n → PlanarPoint) (b : PlanarPoint)
    (xs : List PlanarPoint) (h : ∀ i, v i ∈ b :: xs) : shortestTourLength v ≤ walkCost b xs b := by
  let u : Fin (xs.length + 1) → PlanarPoint := Fin.cons b xs.get
  have hlist : List.ofFn u = b :: xs := by simp [u, List.ofFn_succ]
  refine (tour_of_range v u (fun i => ?_)).trans ((shortest_le_tour u (Equiv.refl _)).trans_eq ?_)
  · have hi := h i
    rw [← hlist, List.mem_ofFn] at hi
    exact hi.imp fun _ e => e.symm
  · simp only [tour_path, Equiv.refl_apply]
    rw [← walk_ofFn u (u 0)]
    simp [u]

private abbrev Cell (m : ℕ) := Fin m × Fin m

private noncomputable def corner {m : ℕ} (c : Cell m) : PlanarPoint :=
  WithLp.toLp 2 ![(c.1 : ℝ) / m, (c.2 : ℝ) / m]

private noncomputable def placePoint {m : ℕ} (c : Cell m) (x : PlanarPoint) :=
  corner c + (m : ℝ)⁻¹ • x

private lemma place_dist {m : ℕ} (c : Cell m) (a b : PlanarPoint) :
    dist (placePoint c a) (placePoint c b) = (m : ℝ)⁻¹ * dist a b := by
  simp [placePoint, dist_eq_norm, ← smul_sub, norm_smul]

private lemma place_volume {m : ℕ} (c : Cell m) (s : Set PlanarPoint) :
    volume (placePoint c '' s) = ENNReal.ofReal ((m : ℝ)⁻¹ ^ 2) * volume s := by
  change volume ((fun x => corner c +ᵥ (m : ℝ)⁻¹ • x) '' s) = _
  rw [← Set.image_image (fun x : PlanarPoint => corner c +ᵥ x)
    (fun x : PlanarPoint => (m : ℝ)⁻¹ • x),
    Set.image_vadd, measure_vadd, Set.image_smul,
    Measure.addHaar_smul_of_nonneg _ (by positivity), finrank_euclideanSpace_fin]

private lemma place_cover (m : ℕ) (hm : 0 < m) {x : PlanarPoint} (hx : x ∈ unitSquare) :
    ∃ c : Cell m, ∃ u ∈ unitSquare, placePoint c u = x := by
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcut (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : ∃ i : Fin m, (m : ℝ) * z - i ∈ Icc (0 : ℝ) 1 := by
    by_cases he : z = 1
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      simp [he, Nat.cast_sub (show 1 ≤ m by omega)]
    · have hz' : z < 1 := lt_of_le_of_ne hz.2 he
      have h₀ := mul_nonneg hM.le hz.1
      have h₁ : (m : ℝ) * z < m := by nlinarith [mul_lt_mul_of_pos_left hz' hM]
      let a := ⌊(m : ℝ) * z⌋₊
      have ha : a < m := (Nat.floor_lt h₀).2 h₁
      exact ⟨⟨a, ha⟩, sub_nonneg.mpr (Nat.floor_le h₀), by
        have hh := Nat.lt_floor_add_one ((m : ℝ) * z); change _ - (a : ℝ) ≤ 1; dsimp [a]; linarith⟩
  choose f hf using fun i => hcut (x i) (hx i)
  let c : Cell m := (f 0, f 1)
  let u : PlanarPoint := WithLp.toLp 2 fun j => (m : ℝ) * x j - (f j : ℝ)
  refine ⟨c, u, hf, ?_⟩
  ext j
  fin_cases j <;> simp [placePoint, corner, c, u, mul_sub, div_eq_inv_mul,
    inv_mul_cancel_left₀ hM.ne']

private lemma cell_mixture (m : ℕ) (hm : 0 < m) {A : Set PlanarPoint} (hA : MeasurableSet A) :
    (∑ c : Cell m, (m : ℝ)⁻¹ ^ 2 * unitSquareUniformLaw.real (placePoint c ⁻¹' A)) =
      unitSquareUniformLaw.real A := by
  classical
  let μ := unitSquareUniformLaw
  let w := (m : ℝ)⁻¹ ^ 2
  have hmeas (c : Cell m) : Measurable (placePoint c) := by unfold placePoint; fun_prop
  have hmass : ∑ _c : Cell m, w = 1 := by simp [w, Fintype.card_prod]; field_simp
  have low (S : Set PlanarPoint) (hs : MeasurableSet S) : μ.real S ≤
      ∑ c : Cell m, w * μ.real (placePoint c ⁻¹' S) := by
    let s (c : Cell m) := (placePoint c ⁻¹' S) ∩ unitSquare
    have hi : S ∩ unitSquare ⊆ ⋃ c : Cell m, placePoint c '' s c := by
      rintro x ⟨hx, hu⟩
      obtain ⟨c, u, hu', rfl⟩ := place_cover m hm hu
      exact mem_iUnion.mpr ⟨c, u, ⟨hx, hu'⟩, rfl⟩
    have h := (measure_mono (μ := volume) hi).trans (measure_iUnion_fintype_le volume _)
    simp only [place_volume] at h
    have hS (c) : volume (s c) ≠ ⊤ := ne_top_of_le_ne_top (by rw [volume_unitSquare]; simp)
      (measure_mono inter_subset_right)
    have hf (c) : ENNReal.ofReal w * volume (s c) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS c)
    have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun c _ => hf c) h
    simp only [ENNReal.toReal_sum (fun c _ => hf c), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (show 0 ≤ w by positivity)] at hr
    simpa only [μ, measureReal_def, unitSquareUniformLaw, Measure.restrict_apply hs,
      Measure.restrict_apply (hs.preimage (hmeas _)), s, w] using hr
  have hl := low A hA
  have hc := low Aᶜ hA.compl
  simp only [preimage_compl, probReal_compl_eq_one_sub hA,
    probReal_compl_eq_one_sub (hA.preimage (hmeas _)), mul_sub, mul_one, Finset.sum_sub_distrib,
    hmass] at hc
  exact le_antisymm (by linarith) hl

/-- **Length of a walk split at a vertex.** For points $s,b,t$ and finite lists $L,K$ of points
in the Euclidean plane, the length of the walk from $s$ through $L$, then $b$, then $K$ to $t$
equals the sum of the lengths of the walk from $s$ through $L$ to $b$ and the walk from $b$
through $K$ to $t$. Each list is traversed in order and may be empty. -/
lemma splice_cost (s b t : PlanarPoint) (l k : List PlanarPoint) :
    walkCost s (l ++ b :: k) t = walkCost s l b + walkCost b k t := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, walkCost, ih]; ring

private lemma splice_walk (a b c : PlanarPoint) (l k : List PlanarPoint) (hc : c ∈ a :: l) :
    ∃ l' : List PlanarPoint, (∀ x ∈ a :: l, x ∈ a :: l') ∧ (∀ x ∈ k, x ∈ a :: l') ∧
      walkCost a l' b = walkCost a l b + walkCost c k c := by
  induction l generalizing a with
  | nil =>
    have h : c = a := by simpa using hc
    subst c
    exact ⟨k ++ [a], by simp, fun x hx => by simp [hx], by rw [splice_cost, add_comm]⟩
  | cons x l ih =>
    rcases List.mem_cons.mp hc with he | ht
    · subst c
      refine ⟨k ++ a :: x :: l, ?_, fun y hy => by simp [hy], by rw [splice_cost, add_comm]⟩
      intro y hy; simp only [List.mem_cons, List.mem_append] at *; tauto
    · obtain ⟨l', h₁, h₂, he⟩ := ih x ht
      refine ⟨x :: l', ?_, ?_, ?_⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · exact List.mem_cons_of_mem _ (h₁ y hy)
      · exact fun y hy => List.mem_cons_of_mem _ (h₂ y hy)
      · simp only [walkCost, he]; ring

/-- **Combining closed walks.** In the Euclidean plane, let $W$ be the walk from $b$ through a
finite list $X$ and back to $b$. For each $i$ in an arbitrary index set $I$, let $W_i$ be the
walk from $a_i$ through a finite list $L_i$ and back to $a_i$, with each list taken in order.
Suppose that for every $i \in I$, either $a_i = b$ or $a_i$ occurs in $X$. For any finite
$S \subseteq I$, there is a finite list $K$ such that every point in $X$ or in some $L_i$
with $i \in S$ equals $b$ or occurs in $K$. The walk from $b$ through $K$ in order and back
to $b$ has length equal to that of $W$ plus the sum of the lengths of $W_i$ over $i \in S$. -/
lemma splice_family {ι : Type*} (a : ι → PlanarPoint)
    (l : ι → List PlanarPoint) (b : PlanarPoint) (xs : List PlanarPoint)
    (ha : ∀ i, a i ∈ b :: xs) (s : Finset ι) : ∃ k : List PlanarPoint,
      (∀ x ∈ b :: xs, x ∈ b :: k) ∧ (∀ i ∈ s, ∀ x ∈ l i, x ∈ b :: k) ∧
      walkCost b k b = walkCost b xs b + ∑ i ∈ s, walkCost (a i) (l i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨xs, fun _ => id, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨k, h₀, h₁, hk⟩ := ih
    obtain ⟨k', hinc, hnew, hc⟩ := splice_walk b b (a j) k (l j) (h₀ _ (ha j))
    refine ⟨k', fun x hx => hinc x (h₀ x hx), ?_, ?_⟩
    · intro i hi x hx
      rcases Finset.mem_insert.mp hi with rfl | ht
      · exact hnew _ hx
      · exact hinc _ (h₁ _ ht _ hx)
    · rw [Finset.sum_insert hj, hc, hk]; ring

private lemma placed_tour {n m : ℕ} (c : Cell m) (x : Fin n → PlanarPoint) :
    shortestTourLength (placePoint c ∘ x) = (m : ℝ)⁻¹ * shortestTourLength x := by
  have he (σ : Equiv.Perm (Fin n)) : tourLength (placePoint c ∘ x) σ =
      (m : ℝ)⁻¹ * tourLength x σ := by simp [tourLength, place_dist, Finset.mul_sum]
  obtain ⟨τ, ht⟩ := optimal_tour x
  obtain ⟨σ, hs⟩ := optimal_tour (placePoint c ∘ x)
  apply le_antisymm
  · rw [ht, ← he]; exact shortest_le_tour _ _
  · rw [hs, he]; exact mul_le_mul_of_nonneg_left (shortest_le_tour _ _) (by positivity)

private noncomputable def cellEnum {m n : ℕ} (q : Fin n → Cell m) (c : Cell m) :=
  (Finset.univ.filter (fun i => q i = c)).orderEmbOfFin rfl

private abbrev cellCount {m n : ℕ} (q : Fin n → Cell m) (c : Cell m) :=
  (Finset.univ.filter (fun i => q i = c)).card

private lemma stitched_tour {m n : ℕ} (q : Fin n → Cell m) (v : Fin n → PlanarPoint)
    (hv : ∀ i, v i ∈ unitSquare) (l : List PlanarPoint) (hl : ∀ c : Cell m, corner c ∈ 0 :: l) :
    shortestTourLength (fun i => placePoint (q i) (v i)) ≤ walkCost 0 l 0 +
      ∑ c : Cell m, ((m : ℝ)⁻¹ * shortestTourLength (v ∘ cellEnum q c) +
        2 * diam unitSquare / m) := by
  let R := diam unitSquare / m
  have hR : 0 ≤ R := div_nonneg diam_nonneg (Nat.cast_nonneg _)
  have h₀ : (0 : PlanarPoint) ∈ unitSquare := by intro i; simp
  have H (c : Cell m) (j : Fin (cellCount q c)) :
      dist (corner c) (placePoint c ((v ∘ cellEnum q c) j)) ≤ R := by
    have he : corner c = placePoint c 0 := by simp [placePoint]
    rw [he, place_dist]
    rw [show R = (m : ℝ)⁻¹ * diam unitSquare by simp [R, div_eq_inv_mul]]
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem compact_unitSquare.isBounded h₀ (hv _))
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  choose L hL hcost using fun c =>
    local_walk (placePoint c ∘ (v ∘ cellEnum q c)) (corner c) R hR (H c)
  obtain ⟨k, _, hcover, hk⟩ := splice_family corner L 0 l hl Finset.univ
  refine (tour_le_walk _ 0 k (fun i => ?_)).trans (hk.le.trans (add_le_add_right ?_ _))
  · let c := q i
    have hi : i ∈ Finset.univ.filter (fun t => q t = c) := by simp [c]
    have hr : i ∈ Set.range (cellEnum q c) := by
      simpa [cellEnum, Finset.range_orderEmbOfFin] using hi
    obtain ⟨j, hj⟩ := hr
    exact hcover c (Finset.mem_univ _) _ (by simpa [Function.comp_apply, hj, c] using hL c j)
  · apply Finset.sum_le_sum
    intro c _
    exact (hcost c).trans_eq (by rw [placed_tour]; dsimp [R]; ring)

/-- **Length bound for a closed walk with short steps.** Let $s$ be a nonnegative integer and
$u_0, \dots, u_s$ points of the Euclidean plane. If $\lVert u_j - u_{j+1} \rVert \le 1/(s+1)$
for every $0 \le j < s$ and $\lVert u_s - u_0 \rVert \le 1$, the walk from $u_0$ through
$u_0, \dots, u_s$ in order and back to $u_0$ has length at most $2$. -/
lemma line_cost {s : ℕ} (u : Fin (s + 1) → PlanarPoint)
    (h : ∀ j : Fin s, dist (u j.castSucc) (u j.succ) ≤ ((s : ℝ) + 1)⁻¹)
    (he : dist (u (Fin.last s)) (u 0) ≤ 1) : walkCost (u 0) (List.ofFn u) (u 0) ≤ 2 := by
  rw [List.ofFn_succ, walkCost, dist_self, zero_add, walk_ofFn]
  have h₁ := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h₁
  have h₂ : (s : ℝ) * ((s : ℝ) + 1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; linarith
  linarith

private lemma corner_dist₁ {m : ℕ} (i j k : Fin m) : dist (corner (i, k)) (corner (j, k)) =
    |(i : ℝ) - j| / m := by
  rw [EuclideanSpace.dist_eq]
  simp [corner, Fin.sum_univ_two, Real.dist_eq, ← sub_div, Real.sqrt_sq_eq_abs, abs_div]

private lemma corner_dist₂ {m : ℕ} (i j k : Fin m) : dist (corner (k, i)) (corner (k, j)) =
    |(i : ℝ) - j| / m := by
  rw [EuclideanSpace.dist_eq]
  simp [corner, Fin.sum_univ_two, Real.dist_eq, ← sub_div, Real.sqrt_sq_eq_abs, abs_div]

private lemma corner_walk (m : ℕ) (hm : 0 < m) : ∃ l : List PlanarPoint,
    (∀ c : Cell m, corner c ∈ 0 :: l) ∧ walkCost 0 l 0 ≤ 4 * m := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let row (i : Fin (s + 1)) := corner (i, (0 : Fin (s + 1)))
  let col (i j : Fin (s + 1)) := corner (i, j)
  have h₀ : row 0 = 0 := by ext j; fin_cases j <;> simp [row, corner]
  have he : |((Fin.last s : Fin (s + 1)) : ℝ) - (0 : Fin (s + 1))| / (s + 1 : ℕ) ≤ 1 := by
    simp [div_le_one (by positivity : (0 : ℝ) < s + 1)]
  have hs (i : Fin s) : |(i.castSucc : ℝ) - i.succ| / (s + 1 : ℕ) ≤ ((s : ℝ) + 1)⁻¹ := by
    simp [Fin.val_succ, div_eq_mul_inv]
  have hr : walkCost 0 (List.ofFn row) 0 ≤ 2 := by
    rw [← h₀]; exact line_cost row (fun j => (corner_dist₁ ..).le.trans (hs j))
      ((corner_dist₁ ..).le.trans he)
  have hc (i) : walkCost (row i) (List.ofFn (col i)) (row i) ≤ 2 :=
    line_cost (col i) (fun j => (corner_dist₂ ..).le.trans (hs j)) ((corner_dist₂ ..).le.trans he)
  have ha (i) : row i ∈ 0 :: List.ofFn row := List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  obtain ⟨l, _, hmem, hcost⟩ := splice_family row (fun i => List.ofFn (col i)) 0 _ ha Finset.univ
  refine ⟨l, fun c => hmem _ (Finset.mem_univ c.1) _ (List.mem_ofFn.mpr ⟨c.2, rfl⟩), ?_⟩
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ] at h
  rw [hcost, Nat.cast_succ]; linarith

private noncomputable abbrev labels (m : ℕ) : Measure (Cell m) :=
  ProbabilityTheory.uniformOn Set.univ

private lemma label_mass {m : ℕ} (c : Cell m) : (labels m).real {c} = (m : ℝ)⁻¹ ^ 2 := by
  simp [labels, measureReal_def, ProbabilityTheory.uniformOn_univ, Fintype.card_prod, pow_two]

private noncomputable def deployed {m n : ℕ} (p : (Fin n → Cell m) × (Fin n → PlanarPoint)) :=
  fun i => placePoint (p.1 i) (p.2 i)

private lemma deployed_law (m n : ℕ) (hm : 0 < m) : MeasurePreserving (@deployed m n)
    ((sampleLaw (labels m) n).prod (sampleLaw unitSquareUniformLaw n))
    (sampleLaw unitSquareUniformLaw n) := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let μ := unitSquareUniformLaw
  let U := labels m
  have hmF : Measurable (@deployed m n) := by
    apply Measurable.of_eval
    intro i
    let S := (Fin n → Cell m) × (Fin n → PlanarPoint)
    have h₁ : Measurable (fun p : S => corner (p.1 i)) :=
      (measurable_of_finite (@corner m)).comp ((measurable_pi_apply i).comp measurable_fst)
    have h₂ : Measurable (fun p : S => p.2 i) := (measurable_pi_apply i).comp measurable_snd
    have h₃ : Continuous (fun x : PlanarPoint => (m : ℝ)⁻¹ • x) := by fun_prop
    exact h₁.add (h₃.measurable.comp h₂)
  refine ⟨hmF, (Measure.pi_eq (fun A hA => ?_)).symm⟩
  let g (i : Fin n) (c : Cell m) := μ (placePoint c ⁻¹' A i)
  have hg (i) : (∫⁻ c, g i c ∂U) = μ (A i) := by
    let f (c : Cell m) := (m : ℝ)⁻¹ ^ 2 * unitSquareUniformLaw.real (placePoint c ⁻¹' A i)
    have hf (c) : 0 ≤ f c := mul_nonneg (sq_nonneg _) measureReal_nonneg
    have hmixed : ∑ c, f c = unitSquareUniformLaw.real (A i) := cell_mixture m hm (hA i)
    calc
      _ = ∑ c, ENNReal.ofReal (f c) := by
        rw [lintegral_fintype]
        apply Finset.sum_congr rfl
        intro c _
        dsimp only [f, g, μ, U]
        rw [← label_mass c, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
          ofReal_measureReal]
        exact mul_comm _ _
      _ = ENNReal.ofReal (∑ c, f c) := (ENNReal.ofReal_sum_of_nonneg (fun c _ => hf c)).symm
      _ = _ := by rw [hmixed, ofReal_measureReal]
  rw [Measure.map_apply hmF (MeasurableSet.univ_pi hA),
    Measure.prod_apply (hmF (MeasurableSet.univ_pi hA))]
  have hs (q : Fin n → Cell m) : (sampleLaw μ n) (Prod.mk q ⁻¹' (deployed ⁻¹' univ.pi A)) =
      ∏ i, g i (q i) := by
    change (Measure.pi fun _ : Fin n => μ) (univ.pi fun i => placePoint (q i) ⁻¹' A i) = _
    rw [Measure.pi_pi]
  calc
    _ = ∫⁻ q, ∏ i, g i (q i) ∂sampleLaw U n := lintegral_congr hs
    _ = ∏ i, ∫⁻ c, g i c ∂U := lintegral_fintype_prod_eq_prod (fun i => measurable_of_finite (g i))
    _ = _ := Finset.prod_congr rfl fun i _ => hg i

private lemma expected_cell_bound (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (c : Cell m) :
    (∫ q, meanLength (cellCount q c) ∂sampleLaw (labels m) ((m * k) ^ 2)) ≤
      squareMean k + Real.sqrt packingBound := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  let n := (m * k) ^ 2
  let U := labels m
  let P := sampleLaw U n
  let f : Cell m → ℝ := ({c} : Set _).indicator (fun _ => 1)
  let X (i : Fin n) (q : Fin n → Cell m) := f (q i)
  let N (q : Fin n → Cell m) := (cellCount q c : ℝ)
  have hsum : N = ∑ i, X i := by
    funext q
    simp only [N, cellCount, Finset.card_filter, Nat.cast_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : q i = c <;> simp [hi, X, f]
  have hU : (∫ a, f a ∂U) = (m : ℝ)⁻¹ ^ 2 := by
    rw [show (∫ a, f a ∂U) = U.real {c} by
      simp only [f, integral_indicator_const _ (measurableSet_singleton c), smul_eq_mul, mul_one]]
    exact label_mass c
  have hμ (i : Fin n) : (∫ q, X i q ∂P) = (m : ℝ)⁻¹ ^ 2 :=
    ((measurePreserving_eval (fun _ : Fin n => U) i).hasLaw.integral_comp
      (measurable_of_finite f).aestronglyMeasurable).trans hU
  have hc : (n : ℝ) * ((m : ℝ)⁻¹ ^ 2) = (k : ℝ) ^ 2 := by dsimp [n]; push_cast; field_simp
  have hE : (∫ q, N q ∂P) = (k : ℝ) ^ 2 := by
    rw [hsum]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (Integrable.of_finite : Integrable (X i) P))]
    simpa only [hμ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hc
  have hv (i) : ProbabilityTheory.variance (X i) P ≤ (m : ℝ)⁻¹ ^ 2 := by
    have h := ProbabilityTheory.variance_le_expectation_sq (μ := P)
      (measurable_of_finite (X i)).aestronglyMeasurable
    have he (q) : X i q ^ 2 = X i q := by by_cases h : q i = c <;> simp [X, f, h]
    simpa only [Pi.pow_apply, he, hμ] using h
  have hi : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => f) fun _ => (measurable_of_finite f).aemeasurable
  have hvar : ProbabilityTheory.variance N P ≤ (k : ℝ) ^ 2 := by
    rw [hsum, ProbabilityTheory.IndepFun.variance_sum (fun i _ => MemLp.of_discrete)
      (fun _ _ _ _ h => hi.indepFun h)]
    exact (Finset.sum_le_sum (fun i _ => hv i)).trans_eq (by simpa using hc)
  refine cell_count_correction P k hk (fun q => cellCount q c) ?_ Integrable.of_finite ?_
  · refine ⟨measurable_of_finite _, n + (k : ℝ) ^ 2, fun q => ?_⟩
    have h : cellCount q c ≤ n := by
      simpa [cellCount] using Finset.card_le_card
        (Finset.filter_subset (fun i => q i = c) (Finset.univ : Finset (Fin n)))
    have hh : (cellCount q c : ℝ) ≤ n := by exact_mod_cast h
    simpa using (abs_sub (cellCount q c : ℝ) ((k : ℝ) ^ 2)).trans
      (add_le_add (by simpa using hh) (by simp))
  · rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite N).aemeasurable, hE] at hvar
    exact hvar


private lemma mean_finite (n : ℕ) : meanLength n =
    ∫ v, shortestTourLength v ∂sampleLaw unitSquareUniformLaw n :=
  (prefix_preserving n).hasLaw.integral_comp (measurable_shortest n).aestronglyMeasurable

private lemma finite_integrable (n : ℕ) : Integrable (@shortestTourLength n)
    (sampleLaw unitSquareUniformLaw n) :=
  ((prefix_preserving n).integrable_comp (measurable_shortest n).aestronglyMeasurable).mp
    ((sampleTour_memLp n).integrable (by norm_num))

private lemma stitched_mean {m n : ℕ} (hm : 0 < m) (q : Fin n → Cell m)
    (hI : Integrable (fun x => shortestTourLength (deployed (q, x)))
      (sampleLaw unitSquareUniformLaw n)) :
    (∫ x, shortestTourLength (deployed (q, x)) ∂sampleLaw unitSquareUniformLaw n) ≤
      4 * m + ∑ c, ((m : ℝ)⁻¹ * meanLength (cellCount q c) + 2 * diam unitSquare / m) := by
  let P := sampleLaw unitSquareUniformLaw n
  let T (c : Cell m) (x : Fin n → PlanarPoint) := shortestTourLength (x ∘ cellEnum q c)
  have hT (c) : Integrable (T c) P :=
    (subsample_law (cellEnum q c).toEmbedding).integrable_comp_of_integrable (finite_integrable _)
  have he (c) : (∫ x, T c x ∂P) = meanLength (cellCount q c) :=
    ((subsample_law (cellEnum q c).toEmbedding).hasLaw.integral_comp
      (measurable_shortest _).aestronglyMeasurable).trans (mean_finite _).symm
  let B (c : Cell m) (x : Fin n → PlanarPoint) := (m : ℝ)⁻¹ * T c x + 2 * diam unitSquare / m
  have hB (c) : Integrable (B c) P := ((hT c).const_mul _).add (integrable_const _)
  have heB (c) : (∫ x, B c x ∂P) =
      (m : ℝ)⁻¹ * meanLength (cellCount q c) + 2 * diam unitSquare / m := by
    simp only [B, integral_add ((hT c).const_mul _) (integrable_const _), integral_const_mul,
      he, integral_const, probReal_univ, one_smul]
  obtain ⟨l, hl, hc⟩ := corner_walk m hm
  have ha : ∀ᵐ x ∂P, ∀ i, x i ∈ unitSquare := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin n => unitSquareUniformLaw) i).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_unitSquare)
  calc
    _ ≤ ∫ x, (4 * m + ∑ c, B c x) ∂P := by
      apply integral_mono_ae hI ((integrable_const _).add (integrable_finsetSum _ fun i _ => hB i))
      filter_upwards [ha] with x hx
      exact (stitched_tour q x hx l hl).trans (add_le_add_left hc _)
    _ = _ := by
      rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hB i),
        integral_finsetSum _ fun i _ => hB i]
      simp only [integral_const, probReal_univ, one_smul, heB]

private theorem square_tiling (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    squareMean (m * k) ≤ m * (squareMean k +
      (4 + Real.sqrt packingBound + 2 * diam unitSquare)) := by
  let : NeZero m := ⟨hm.ne'⟩
  let n := (m * k) ^ 2
  let P := sampleLaw unitSquareUniformLaw n
  let Q := sampleLaw (labels m) n
  let F (p : (Fin n → Cell m) × (Fin n → PlanarPoint)) := shortestTourLength (deployed p)
  have hd := deployed_law m n hm
  have hF : Integrable F (Q.prod P) := hd.integrable_comp_of_integrable (finite_integrable n)
  have he : squareMean (m * k) = ∫ p, F p ∂Q.prod P :=
    (mean_finite n).trans
      (hd.hasLaw.integral_comp (measurable_shortest n).aestronglyMeasurable).symm
  let g (c : Cell m) (q : Fin n → Cell m) :=
    (m : ℝ)⁻¹ * meanLength (cellCount q c) + 2 * diam unitSquare / m
  have hcell (c) : (∫ q, g c q ∂Q) ≤
      (m : ℝ)⁻¹ * (squareMean k + Real.sqrt packingBound) + 2 * diam unitSquare / m := by
    dsimp only [g]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (expected_cell_bound k m hk hm c) (by positivity)) _
  rw [he, integral_prod F hF]
  calc
    _ ≤ ∫ q, (4 * m + ∑ c, g c q) ∂Q := by
      apply integral_mono_ae hF.integral_prod_left Integrable.of_finite
      filter_upwards [hF.prod_right_ae] with q hq
      exact stitched_mean hm q hq
    _ = 4 * m + ∑ c, ∫ q, g c q ∂Q := by
      rw [integral_add (integrable_const _) Integrable.of_finite,
        integral_finsetSum _ fun _ _ => Integrable.of_finite]; simp
    _ ≤ 4 * m + ∑ _c : Cell m, ((m : ℝ)⁻¹ * (squareMean k + Real.sqrt packingBound) +
        2 * diam unitSquare / m) := add_le_add_right (Finset.sum_le_sum fun c _ => hcell c) _
    _ = _ := by simp [Fintype.card_prod]; field_simp; ring

private theorem square_conclusions : unitSquareBHHTheorem ∧ bhh1959LowerBound :=
  conclusions_of_tiling (C := 4 + Real.sqrt packingBound + 2 * diam unitSquare)
    (by linarith [Real.sqrt_nonneg packingBound, diam_nonneg (s := unitSquare)]) square_tiling


/-- **Beardwood–Halton–Hammersley theorem.** Let $\beta_2$ be the Beardwood–Halton–Hammersley
constant and, for points $X_0, X_1, \dots$ of the plane, let $L_n$ be the length of the shortest
closed tour through $X_0, \dots, X_{n-1}$. Then a sequence of independent random points
$X_0, X_1, \dots$, each uniformly distributed on the closed unit square $[0,1]^2$, exists on some
probability space; for every such sequence, almost surely $L_n / \sqrt{n} \to \beta_2$ as
$n \to \infty$; and $\beta_2$ is the only real number $\beta$ such that every such sequence almost
surely satisfies $L_n / \sqrt{n} \to \beta$.

Source: Beardwood, Halton and Hammersley (1959), quoted in Steinerberger (2015). -/
theorem unitSquareBHHTheorem_holds : unitSquareBHHTheorem :=
  square_conclusions.1

/--
**Beardwood–Halton–Hammersley lower bound.** The Beardwood–Halton–Hammersley constant $\beta_2$
for uniform points in the unit square satisfies $\beta_2 \ge 5/8 = 0.625$.

Source: Beardwood, Halton and Hammersley (1959), catalogue lower-bound row.
-/
theorem bhh1959LowerBound_holds : bhh1959LowerBound :=
  square_conclusions.2

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
