/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.ControlLyapunovFunction
public import MathlibExt.LinearAlgebra.Matrix.StrictConvexQuadratic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The CLF–CBF quadratic program

`ControlTheory.clfCbfQuadraticProgram` defines the pointwise minimizers for a control-affine
system with a soft Lyapunov decay constraint and a hard barrier constraint. The objective is
strictly convex, and the feasible pairs project onto exactly the barrier-admissible controls.
-/

open Matrix Set

namespace ControlTheory

variable {n m : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)

private theorem strictConvexOn_clfCbfCost {H : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) {p : ℝ} (hp : 0 < p) (v : U) :
    StrictConvexOn ℝ univ (fun z : U × ℝ ↦
      let d := WithLp.ofLp (z.1 - v)
      (d ⬝ᵥ (H *ᵥ d)) / 2 + p * z.2 ^ 2 / 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have shift : a • x.1 + b • y.1 - v = a • (x.1 - v) + b • (y.1 - v) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  let u := WithLp.ofLp (x.1 - v)
  let w := WithLp.ofLp (y.1 - v)
  have hq := MetaMathlibExt.Matrix.strictConvexOn_quadratic_of_posDef hH
  have hs := Even.strictConvexOn_pow even_two two_ne_zero
  dsimp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [shift, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
  by_cases h : u = w
  · have hne : x.2 ≠ y.2 := fun he ↦ hxy (Prod.ext
      (sub_left_inj.mp (WithLp.ofLp_injective 2 h)) he)
    have hu := hq.convexOn.2 (mem_univ u) (mem_univ w) ha.le hb.le hab
    have hd := hs.2 (mem_univ _) (mem_univ _) hne ha hb hab
    simp only [smul_eq_mul, u, w] at hu hd
    linarith only [hu, mul_lt_mul_of_pos_left hd hp]
  · have hu := hq.2 (mem_univ u) (mem_univ w) h ha hb hab
    have hd := hs.convexOn.2 (mem_univ x.2) (mem_univ y.2) ha.le hb.le hab
    simp only [smul_eq_mul, u, w] at hu hd
    linarith only [hu, mul_le_mul_of_nonneg_left hd hp.le]

/-- **CLF–CBF quadratic program.** Consider $\dot x=f(x)+g(x)u$ with Euclidean states and
controls. The drift and input map are locally Lipschitz on the open domain $D$. Here $V$ is a
nonnegative $C^1$ exponentially stabilizing control Lyapunov function with positive quadratic
bounds and decay rate $c>0$, in the convention of `IsExpStabilizingCLF` (smooth system on $D$,
$0\in D$, $f(0)=0$). The $C^1$ barrier $h$ defines the safe set $\{x\in D:h(x)\ge 0\}$;
$\alpha$ is strictly increasing and fixes zero. At every state in $D$ some control satisfies
the barrier inequality. The regularity, comparison and Lyapunov assumptions specify the model;
the pointwise optimization properties do not require them.

For $x\in D$, nominal control $k_0(x)$, symmetric positive definite matrix $H$ and $p>0$,
return the set of feasible minimizers over all $(u,\delta)\in\mathbb R^m\times\mathbb R$ of
$\tfrac12(u-k_0(x))^\top H(u-k_0(x))+\tfrac12p\delta^2$. Feasibility means
$DV(x)(f(x)+g(x)u)+cV(x)\le\delta$ and $Dh(x)(f(x)+g(x)u)+\alpha(h(x))\ge 0$.
The following properties are derived here: the objective is strictly convex, the feasible set
is nonempty and convex, and a control admits some real slack exactly when it satisfies the
barrier inequality.

Source: A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, *Control Barrier Function Based
Quadratic Programs for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8)
(2017), 3861–3876, doi:10.1109/TAC.2016.2638961, CLF–CBF quadratic program formulation
(not read; unverified).

Source: A. D. Ames, S. Coogan, M. Egerstedt, G. Notomista, K. Sreenath and P. Tabuada,
*Control Barrier Functions: Theory and Applications*, European Control Conference (2019),
3420–3431, doi:10.23919/ecc.2019.8796030, unification of CLFs and CBFs by quadratic programming
(not read; unverified). -/
public noncomputable def clfCbfQuadraticProgram {D : Set X}
    {f : X → X} {g : X → U →L[ℝ] X} {V h : X → ℝ} {α : ℝ → ℝ}
    {c₁ c₂ c p : ℝ} {H : Matrix (Fin m) (Fin m) ℝ}
    (_hf : LocallyLipschitzOn D f) (_hg : LocallyLipschitzOn D g)
    (_hV : IsExpStabilizingCLF D f g c₁ c₂ c V) (_hh : ContDiffOn ℝ 1 h D)
    (_hα : StrictMono α) (_hα₀ : α 0 = 0)
    (hCBF : ∀ x ∈ D, ∃ u, -α (h x) ≤ fderiv ℝ h x (f x + g x u))
    (hH : H.PosDef) (k₀ : X → U) (hp : 0 < p) (x : X) (hx : x ∈ D) :
    let J := fun z : U × ℝ ↦
      let d := WithLp.ofLp (z.1 - k₀ x)
      (d ⬝ᵥ (H *ᵥ d)) / 2 + p * z.2 ^ 2 / 2
    let K := {z : U × ℝ | fderiv ℝ V x (f x + g x z.1) + c * V x ≤ z.2 ∧
      0 ≤ fderiv ℝ h x (f x + g x z.1) + α (h x)}
    {S : Set (U × ℝ) // S = {z ∈ K | IsMinOn J K z} ∧ StrictConvexOn ℝ univ J ∧
      Convex ℝ K ∧ K.Nonempty ∧
      ∀ u, (∃ δ, (u, δ) ∈ K) ↔ -α (h x) ≤ fderiv ℝ h x (f x + g x u)} := by
  intro J K
  have proj (u : U) : (∃ δ, (u, δ) ∈ K) ↔ -α (h x) ≤ fderiv ℝ h x (f x + g x u) := by
    rw [neg_le_iff_add_nonneg]
    exact ⟨fun ⟨_, hz⟩ ↦ hz.2, fun hu ↦ ⟨fderiv ℝ V x (f x + g x u) + c * V x, le_rfl, hu⟩⟩
  have hne : K.Nonempty := by
    obtain ⟨u, hu⟩ := hCBF x hx
    obtain ⟨δ, hδ⟩ := (proj u).mpr hu
    exact ⟨(u, δ), hδ⟩
  refine ⟨_, rfl, ?_, ?_, hne, proj⟩
  · exact strictConvexOn_clfCbfCost hH hp (k₀ x)
  rintro z ⟨hz, hz'⟩ w ⟨hw, hw'⟩ a b ha hb hab
  simp only [K, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul, smul_eq_mul] at hz hz' hw hw' ⊢
  constructor
  · linear_combination a * hz + b * hw - (fderiv ℝ V x (f x) + c * V x) * hab
  · linear_combination a * hz' + b * hw' + (fderiv ℝ h x (f x) + α (h x)) * hab

end ControlTheory
