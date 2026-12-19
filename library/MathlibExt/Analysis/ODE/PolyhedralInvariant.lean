/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.Nagumo
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Forward invariance of polyhedra

A polyhedron `{x | ∀ k, ℓ k x ≤ c k}`, cut out by finitely many continuous linear
inequalities, is forward invariant for `x' = f(x)` when `f` is locally Lipschitz and points
into it on every active face: `ℓ k (f x) ≤ 0` whenever `x` lies in the polyhedron and
`ℓ k x = c k`; this face condition is needed only on the polyhedron. For a bounded polyhedron in
`ι → ℝ`, every initial point then has a solution for all forward times, and it stays in the
polyhedron; forward solutions starting at the same point of the polyhedron coincide. The main
example is the solid simplex `{x | 0 ≤ x, ∑ i, x i ≤ 1}`, the state space of many
compartment models.

## Main results

* `polyhedron`, `isClosed_polyhedron`, `convex_polyhedron`.
* `mem_posTangentConeAt_polyhedron`: a vector obeying the active-face inequalities is a
  tangent direction of the polyhedron.
* `mapsTo_polyhedron`, `mem_polyhedron_of_hasDerivAt`: forward invariance (Nagumo).
* `exists_forward_solution_polyhedron`, `eqOn_Ici_of_polyhedron`: forward existence for all
  times and forward uniqueness for a bounded polyhedron.
* `solidSimplex`, `mem_solidSimplex_of_hasDerivAt`, `exists_forward_solution_solidSimplex`,
  `eqOn_Ici_of_solidSimplex`: the same for the solid simplex, under the face conditions
  `x i = 0 → 0 ≤ f x i` and `∑ i, x i = 1 → ∑ i, f x i ≤ 0`.

## Proofs

Tangency reduces to the ray `x + r • v` staying in the polyhedron for small `r > 0`, one
inequality at a time, and invariance is Nagumo's criterion
`Nagumo.mapsTo_of_mem_posTangentConeAt`. For existence, the field is composed with the
coordinatewise projection onto a box containing the polyhedron; this is globally Lipschitz and
agrees with `f` on the polyhedron, so its global solution stays in the polyhedron and solves
the original equation there.

## References

* M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
  Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace MathlibExt.Analysis.ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*}

/-- **Polyhedron of finitely many linear inequalities.** The set of points `x` with
`ℓ k x ≤ c k` for every index `k`, for continuous linear functionals `ℓ k` and bounds `c k`.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (closed sets with tangent fields). -/
def polyhedron (ℓ : κ → E →L[ℝ] ℝ) (c : κ → ℝ) : Set E :=
  {x | ∀ k, ℓ k x ≤ c k}

/-- **A polyhedron is closed.** Each defining inequality cuts out a closed half-space.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (closed sets with tangent fields). -/
theorem isClosed_polyhedron (ℓ : κ → E →L[ℝ] ℝ) (c : κ → ℝ) : IsClosed (polyhedron ℓ c) := by
  simp only [polyhedron, ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le (ℓ k).continuous continuous_const

/-- **A polyhedron is convex.** It is an intersection of half-spaces.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (closed sets with tangent fields). -/
theorem convex_polyhedron (ℓ : κ → E →L[ℝ] ℝ) (c : κ → ℝ) : Convex ℝ (polyhedron ℓ c) := by
  simp only [polyhedron, ofPred_forall]
  exact convex_iInter fun k => convex_halfSpace_le (ℓ k).toLinearMap.isLinear (c k)

/-- **Tangent directions of a polyhedron.** If `x` lies in the polyhedron and `ℓ k v ≤ 0`
for every index `k` with `ℓ k x = c k`, then `v` is in the positive tangent cone of the
polyhedron at `x`.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the tangency condition). -/
theorem mem_posTangentConeAt_polyhedron [Finite κ] {ℓ : κ → E →L[ℝ] ℝ} {c : κ → ℝ}
    {x v : E} (hx : x ∈ polyhedron ℓ c) (hv : ∀ k, ℓ k x = c k → ℓ k v ≤ 0) :
    v ∈ posTangentConeAt (polyhedron ℓ c) x := by
  rw [Nagumo.mem_posTangentConeAt_iff]
  intro ε hε δ hδ
  have hray (k : κ) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ℓ k (x + r • v) ≤ c k := by
    simp only [map_add, map_smul, smul_eq_mul]
    rcases (hx k).lt_or_eq with hlt | heq
    · have hcont : ContinuousAt (fun r : ℝ => ℓ k x + r * ℓ k v) 0 := by fun_prop
      have hlt' : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), ℓ k x + r * ℓ k v < c k :=
        hcont (Iio_mem_nhds (by simpa using hlt))
      exact (hlt'.filter_mono nhdsWithin_le_nhds).mono fun _ hr => hr.le
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr
      have hrv : r * ℓ k v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mem_Ioi.mp hr).le (hv k heq)
      linarith
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨r, hr, hray⟩ := (hsmall.and (eventually_all.2 hray)).exists
  refine ⟨r, hr.1, hr.2, x + r • v, hray, ?_⟩
  simpa only [add_sub_cancel_left, sub_self, norm_zero] using mul_nonneg hε.le hr.1.le

/-- **Forward invariance of a polyhedron (Nagumo).** Let `f` be locally Lipschitz and point
into the polyhedron on its active faces: `ℓ k (f x) ≤ 0` whenever `x` lies in the polyhedron
and `ℓ k x = c k`. Then a solution of `u' = f(u)` on `[a, b]` that starts in the polyhedron
stays in it.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem mapsTo_polyhedron [Finite κ] [FiniteDimensional ℝ E] {ℓ : κ → E →L[ℝ] ℝ}
    {c : κ → ℝ} {f : E → E} (hf : LocallyLipschitz f)
    (hbd : ∀ x ∈ polyhedron ℓ c, ∀ k, ℓ k x = c k → ℓ k (f x) ≤ 0) {a b : ℝ} {u : ℝ → E}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (f (u t)) (Icc a b) t)
    (hu₀ : u a ∈ polyhedron ℓ c) : MapsTo u (Icc a b) (polyhedron ℓ c) :=
  Nagumo.mapsTo_of_mem_posTangentConeAt hf (isClosed_polyhedron ℓ c)
    (fun x hx => mem_posTangentConeAt_polyhedron hx (hbd x hx)) hu hu₀

/-- **Forward invariance of a polyhedron for forward solutions.** Under the hypotheses of
`mapsTo_polyhedron`, a solution of `u' = f(u)` on `[a, ∞)` that starts in the polyhedron
stays in it.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem mem_polyhedron_of_hasDerivAt [Finite κ] [FiniteDimensional ℝ E]
    {ℓ : κ → E →L[ℝ] ℝ} {c : κ → ℝ} {f : E → E} (hf : LocallyLipschitz f)
    (hbd : ∀ x ∈ polyhedron ℓ c, ∀ k, ℓ k x = c k → ℓ k (f x) ≤ 0) {a : ℝ} {u : ℝ → E}
    (hu : ∀ t, a ≤ t → HasDerivAt u (f (u t)) t) (hu₀ : u a ∈ polyhedron ℓ c) {t : ℝ}
    (ht : a ≤ t) : u t ∈ polyhedron ℓ c :=
  mapsTo_polyhedron hf hbd (fun s hs => (hu s hs.1).hasDerivWithinAt) hu₀ ⟨ht, le_rfl⟩

/-- **Forward uniqueness in a bounded polyhedron.** Under the hypotheses of
`mapsTo_polyhedron`, with the polyhedron bounded, two solutions of `x' = f(x)` on `[a, ∞)`
that start at the same point of the polyhedron agree on `[a, ∞)`.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem eqOn_Ici_of_polyhedron [Finite κ] [FiniteDimensional ℝ E] {ℓ : κ → E →L[ℝ] ℝ}
    {c : κ → ℝ} {f : E → E} (hf : LocallyLipschitz f)
    (hP : Bornology.IsBounded (polyhedron ℓ c))
    (hbd : ∀ x ∈ polyhedron ℓ c, ∀ k, ℓ k x = c k → ℓ k (f x) ≤ 0) {a : ℝ} {x y : ℝ → E}
    (hx : ∀ t, a ≤ t → HasDerivAt x (f (x t)) t) (hy : ∀ t, a ≤ t → HasDerivAt y (f (y t)) t)
    (hx₀ : x a ∈ polyhedron ℓ c) (hxy : x a = y a) : EqOn x y (Ici a) := by
  have hK : IsCompact (polyhedron ℓ c) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_polyhedron ℓ c) hP
  obtain ⟨K, hfK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK hf.locallyLipschitzOn
  intro t ht
  have hy₀ : y a ∈ polyhedron ℓ c := hxy ▸ hx₀
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
    (s := fun _ => polyhedron ℓ c) (K := K) (a := a) (b := t)
    (fun _ _ => hfK) (fun s hs => (hx s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hx s hs.1).hasDerivWithinAt)
    (fun s hs => mem_polyhedron_of_hasDerivAt hf hbd hx hx₀ hs.1)
    (fun s hs => (hy s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hy s hs.1).hasDerivWithinAt)
    (fun s hs => mem_polyhedron_of_hasDerivAt hf hbd hy hy₀ hs.1) hxy
  exact heq ⟨ht, le_rfl⟩

/-- **Forward existence in a bounded polyhedron.** Let `f` on `ι → ℝ` be locally Lipschitz
and point into a bounded polyhedron on its active faces (as in `mapsTo_polyhedron`). Then
every point `x₀` of the polyhedron has a solution of `x' = f(x)` on `[a, ∞)` with `x a = x₀`,
and it stays in the polyhedron.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem exists_forward_solution_polyhedron {ι : Type*} [Fintype ι] [Finite κ]
    {ℓ : κ → (ι → ℝ) →L[ℝ] ℝ} {c : κ → ℝ} {f : (ι → ℝ) → ι → ℝ} (hf : LocallyLipschitz f)
    (hP : Bornology.IsBounded (polyhedron ℓ c))
    (hbd : ∀ x ∈ polyhedron ℓ c, ∀ k, ℓ k x = c k → ℓ k (f x) ≤ 0) (a : ℝ) {x₀ : ι → ℝ}
    (hx₀ : x₀ ∈ polyhedron ℓ c) :
    ∃ x : ℝ → ι → ℝ, x a = x₀ ∧
      ∀ t, a ≤ t → x t ∈ polyhedron ℓ c ∧ HasDerivAt x (f (x t)) t := by
  obtain ⟨M, hM⟩ := hP.subset_closedBall 0
  have hM0 : 0 ≤ M := by
    have := hM hx₀
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  have hbox : ∀ y ∈ polyhedron ℓ c, ∀ i, y i ∈ Icc (-M) M := by
    intro y hy i
    have hy' := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    exact abs_le.mp ((norm_le_pi_norm y i).trans hy')
  have hMM : -M ≤ M := by linarith
  let p : (ι → ℝ) → ι → ℝ := fun y i => projIcc (-M) M hMM (y i)
  have hp (y : ι → ℝ) : p y ∈ Icc (fun _ => -M) (fun _ => M) :=
    ⟨fun i => (projIcc (-M) M hMM (y i)).property.1,
      fun i => (projIcc (-M) M hMM (y i)).property.2⟩
  have hpeq {y : ι → ℝ} (hy : y ∈ polyhedron ℓ c) : p y = y := by
    funext i
    simp [p, projIcc_of_mem _ (hbox y hy i)]
  have hplip : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro i
    calc dist (p y i) (p z i) ≤ dist (y i) (z i) := by
          simpa [p, Subtype.dist_eq] using (LipschitzWith.projIcc hMM).dist_le_mul (y i) (z i)
      _ ≤ dist y z := dist_le_pi_dist y z i
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (fun _ : ι => -M) (fun _ => M))) hf.locallyLipschitzOn
  have hFp : LipschitzWith K (f ∘ p) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hd : dist (p y) (p z) ≤ dist y z := by
      simpa using hplip.dist_le_mul y z
    exact (hK.dist_le_mul _ (hp y) _ (hp z)).trans
      (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  obtain ⟨x, hx, -⟩ := MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ => f ∘ p) a x₀ K (hFp.continuous.comp continuous_snd) (fun _ => hFp)
  have hbd' : ∀ y ∈ polyhedron ℓ c, ∀ k, ℓ k y = c k → ℓ k ((f ∘ p) y) ≤ 0 := by
    intro y hy k hk
    simpa only [Function.comp_apply, hpeq hy] using hbd y hy k hk
  have hmem : ∀ t, a ≤ t → x t ∈ polyhedron ℓ c := fun t ht =>
    mem_polyhedron_of_hasDerivAt hFp.locallyLipschitz hbd' (fun s _ => hx.2 s)
      (hx.1 ▸ hx₀) ht
  refine ⟨x, hx.1, fun t ht => ⟨hmem t ht, ?_⟩⟩
  simpa only [Function.comp_apply, hpeq (hmem t ht)] using hx.2 t

/-- **Solid simplex.** The set of `x : ι → ℝ` with nonnegative coordinates and coordinate sum
at most `1`, the state space of compartment models whose compartments are population
fractions.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (closed sets with tangent fields). -/
def solidSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

variable {ι : Type*} [Fintype ι]

/-- The functionals cutting out the solid simplex: the coordinate sum, and minus each
coordinate. -/
private noncomputable def simplexForm (ι : Type*) [Fintype ι] :
    Option ι → (ι → ℝ) →L[ℝ] ℝ
  | none => ∑ i, ContinuousLinearMap.proj i
  | some i => -ContinuousLinearMap.proj i

/-- The bounds of the solid simplex: `1` for the coordinate sum and `0` for the coordinates. -/
private def simplexBound (ι : Type*) : Option ι → ℝ
  | none => 1
  | some _ => 0

private theorem solidSimplex_eq_polyhedron :
    solidSimplex ι = polyhedron (simplexForm ι) (simplexBound ι) := by
  ext x
  simp only [solidSimplex, polyhedron, mem_ofPred_eq, Option.forall, simplexForm, simplexBound,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    neg_apply, neg_nonpos]
  exact and_comm

private theorem simplex_hbd {f : (ι → ℝ) → ι → ℝ}
    (hbd : ∀ x ∈ solidSimplex ι, (∀ i, x i = 0 → 0 ≤ f x i) ∧
      (∑ i, x i = 1 → ∑ i, f x i ≤ 0)) :
    ∀ x ∈ polyhedron (simplexForm ι) (simplexBound ι), ∀ k,
      simplexForm ι k x = simplexBound ι k → simplexForm ι k (f x) ≤ 0 := by
  intro x hx k hk
  rw [← solidSimplex_eq_polyhedron] at hx
  cases k with
  | none =>
    simp only [simplexForm, simplexBound, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply] at hk ⊢
    exact (hbd x hx).2 hk
  | some i =>
    simp only [simplexForm, simplexBound, neg_apply,
      ContinuousLinearMap.proj_apply, neg_eq_zero, neg_nonpos] at hk ⊢
    exact (hbd x hx).1 i hk

private theorem isBounded_solidSimplex : Bornology.IsBounded (solidSimplex ι) := by
  refine (Metric.isBounded_Icc (0 : ι → ℝ) 1).subset fun x hx => ⟨hx.1, fun i => ?_⟩
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
  exact hle.trans hx.2

/-- **Forward invariance of the solid simplex.** Let `f` on `ι → ℝ` be locally Lipschitz, with
`0 ≤ f x i` on the face `x i = 0` and `∑ i, f x i ≤ 0` on the face `∑ i, x i = 1` of the solid
simplex. Then a solution of `x' = f(x)` on `[a, ∞)` that starts in the solid simplex stays in
it.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem mem_solidSimplex_of_hasDerivAt {f : (ι → ℝ) → ι → ℝ} (hf : LocallyLipschitz f)
    (hbd : ∀ x ∈ solidSimplex ι, (∀ i, x i = 0 → 0 ≤ f x i) ∧
      (∑ i, x i = 1 → ∑ i, f x i ≤ 0))
    {a : ℝ} {x : ℝ → ι → ℝ} (hx : ∀ t, a ≤ t → HasDerivAt x (f (x t)) t)
    (hx₀ : x a ∈ solidSimplex ι) {t : ℝ} (ht : a ≤ t) : x t ∈ solidSimplex ι := by
  rw [solidSimplex_eq_polyhedron] at hx₀ ⊢
  exact mem_polyhedron_of_hasDerivAt hf (simplex_hbd hbd) hx hx₀ ht

/-- **Forward existence in the solid simplex.** Under the face conditions of
`mem_solidSimplex_of_hasDerivAt`, every point `x₀` of the solid simplex has a solution of
`x' = f(x)` on `[a, ∞)` with `x a = x₀`, and it stays in the solid simplex.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem exists_forward_solution_solidSimplex {f : (ι → ℝ) → ι → ℝ} (hf : LocallyLipschitz f)
    (hbd : ∀ x ∈ solidSimplex ι, (∀ i, x i = 0 → 0 ≤ f x i) ∧
      (∑ i, x i = 1 → ∑ i, f x i ≤ 0))
    (a : ℝ) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ solidSimplex ι) :
    ∃ x : ℝ → ι → ℝ, x a = x₀ ∧ ∀ t, a ≤ t → x t ∈ solidSimplex ι ∧ HasDerivAt x (f (x t)) t := by
  rw [solidSimplex_eq_polyhedron] at hx₀ ⊢
  exact exists_forward_solution_polyhedron hf
    (solidSimplex_eq_polyhedron (ι := ι) ▸ isBounded_solidSimplex) (simplex_hbd hbd) a hx₀

/-- **Forward uniqueness in the solid simplex.** Under the face conditions of
`mem_solidSimplex_of_hasDerivAt`, two solutions of `x' = f(x)` on `[a, ∞)` that start at the
same point of the solid simplex agree on `[a, ∞)`.

Source: M. Nagumo, Über die Lage der Integralkurven gewöhnlicher Differentialgleichungen,
Proc. Phys.-Math. Soc. Japan 24 (1942), 551–559 (the invariance theorem). -/
theorem eqOn_Ici_of_solidSimplex {f : (ι → ℝ) → ι → ℝ} (hf : LocallyLipschitz f)
    (hbd : ∀ x ∈ solidSimplex ι, (∀ i, x i = 0 → 0 ≤ f x i) ∧
      (∑ i, x i = 1 → ∑ i, f x i ≤ 0))
    {a : ℝ} {x y : ℝ → ι → ℝ} (hx : ∀ t, a ≤ t → HasDerivAt x (f (x t)) t)
    (hy : ∀ t, a ≤ t → HasDerivAt y (f (y t)) t) (hx₀ : x a ∈ solidSimplex ι)
    (hxy : x a = y a) : EqOn x y (Ici a) := by
  rw [solidSimplex_eq_polyhedron] at hx₀
  exact eqOn_Ici_of_polyhedron hf (solidSimplex_eq_polyhedron (ι := ι) ▸ isBounded_solidSimplex)
    (simplex_hbd hbd) hx hy hx₀ hxy

end MathlibExt.Analysis.ODE
