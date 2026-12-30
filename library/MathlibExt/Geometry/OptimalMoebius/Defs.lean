/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Geometry/OptimalMoebius.lean` (leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e), problem `annals_optimal_moebius`:
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Submitters: Thomas Browning, Katerina Hristova.
The adapted portions are the declarations `unitStrip`, `period`, `fundamentalDomain` and
`IsMoebiusEmbedding`. Changes made: placed the declarations in the
`MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius` namespace. Statement taken from
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2025-201-1-OptimalMoebius.lean
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Paper Moebius bands: definitions

Definitions for Schwartz's theorem that a smooth embedded paper Moebius band has aspect ratio
greater than $\sqrt{3}$ (R. E. Schwartz, *The optimal paper Moebius band*, Ann. of Math. 201
(2025)).

The band is the unit strip $[0,1] \times \mathbb{R}$ modulo the glide reflection
$(x, y) \mapsto (1 - x, y + a)$. The unit strip, the glide reflection, the fundamental domain and
the Moebius embedding hypotheses are the definitions of the theorem's statement, in its
namespace; the module `MathlibExt.Geometry.OptimalMoebius` states and proves the theorem.

A *ruling* (`IsRuling`) is a segment from $(0, y_0)$ to $(1, y_1)$ on which the map is affine;
its image is a straight segment (a bend in Schwartz's terminology). This file also collects the
open strip and coordinate identities in the plane used throughout the proof.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebiusWanted

namespace OptimalMoebius

open Topology ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Unit strip.** The unit strip is the set of points $(x, y) \in \mathbb{R}^2$ with
$0 \le x \le 1$, that is, $[0, 1] \times \mathbb{R}$. -/
abbrev unitStrip : Set ℝ² :=
  {x | x 0 ∈ Set.Icc 0 1}

/-- **Gluing map of the Moebius band.** For a real number $a$, this is the map
$\mathbb{R}^2 \to \mathbb{R}^2$ given by $(x, y) \mapsto (1 - x, y + a)$. -/
def period (a : ℝ) : ℝ² → ℝ² :=
  fun x ↦ !₂[1 - x 0, x 1 + a]

/-- **Fundamental domain of the Moebius band.** For a real number $a$, this is the set of points
$(x, y) \in \mathbb{R}^2$ with $0 \le x \le 1$ and $0 \le y < a$. -/
def fundamentalDomain (a : ℝ) : Set ℝ² :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Ico 0 a}

/-- **Moebius embedding.** Let $a$ be a real number, let $S = [0, 1] \times \mathbb{R}$ be the
unit strip and let $f : \mathbb{R}^2 \to \mathbb{R}^3$. Then $f$ is a Moebius embedding of
aspect ratio $a$ if $f(1 - x, y + a) = f(x, y)$ for every $(x, y) \in S$, $f$ is $C^\infty$ on
$S$, at every point of $S$ the derivative of $f$ within $S$ is a linear isometry
$\mathbb{R}^2 \to \mathbb{R}^3$, and $f$ is injective on $[0, 1] \times [0, a)$.

This encodes the paper's smooth isometric embedding of a Moebius band: the strip is glued into
a band by the first condition, and injectivity on a fundamental domain makes the glued map an
embedding. -/
structure IsMoebiusEmbedding (a : ℝ) (f : ℝ² → ℝ³) : Prop where
  periodic : ∀ x ∈ unitStrip, f (period a x) = f x
  smooth : ContDiffOn ℝ ∞ f unitStrip
  isometry : ∀ x ∈ unitStrip, Isometry (fderivWithin ℝ f unitStrip x)
  embedding : Set.InjOn f (fundamentalDomain a)

end OptimalMoebius

end MathlibExt.Geometry.OptimalMoebiusWanted

namespace MathlibExt.Geometry.OptimalMoebius

open Topology Set MathlibExt.Geometry.OptimalMoebiusWanted.OptimalMoebius

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Ruling.** The map $f$ is affine on the segment from $(0, y_0)$ to $(1, y_1)$:
$f((1-t)(0,y_0) + t(1,y_1)) = (1-t) f(0,y_0) + t f(1,y_1)$ for all $t \in [0,1]$. -/
def IsRuling (f : ℝ² → ℝ³) (y₀ y₁ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t) = AffineMap.lineMap (f !₂[0, y₀]) (f !₂[1, y₁]) t

/-- **Open strip.** The interior $(0,1) \times \mathbb{R}$ of the unit strip. -/
def openStrip : Set ℝ² :=
  {x | 0 < x 0 ∧ x 0 < 1}

/-! ### The strip -/

lemma isOpen_openStrip : IsOpen openStrip := by
  have h1 : IsOpen {x : ℝ² | (0 : ℝ) < x 0} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {x : ℝ² | x 0 < (1 : ℝ)} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

lemma openStrip_subset_unitStrip : openStrip ⊆ unitStrip :=
  fun _ hx => ⟨hx.1.le, hx.2.le⟩

lemma mem_openStrip_nhds {x : ℝ²} (hx : x ∈ openStrip) : openStrip ∈ 𝓝 x :=
  isOpen_openStrip.mem_nhds hx

lemma unitStrip_mem_nhds {x : ℝ²} (hx : x ∈ openStrip) : unitStrip ∈ 𝓝 x :=
  Filter.mem_of_superset (mem_openStrip_nhds hx) openStrip_subset_unitStrip

lemma convex_unitStrip : Convex ℝ unitStrip := by
  intro p hp q hq s t hs ht hst
  have hp' : p 0 ∈ Icc (0 : ℝ) 1 := hp
  have hq' : q 0 ∈ Icc (0 : ℝ) 1 := hq
  change (s • p + t • q) 0 ∈ Icc (0 : ℝ) 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc] at hp' hq' ⊢
  constructor <;> nlinarith [hp'.1, hp'.2, hq'.1, hq'.2]

lemma convex_openStrip : Convex ℝ openStrip := by
  intro x hx y hy a b ha hb hab
  simp only [openStrip, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have hab' : 0 < a ∨ 0 < b := by
    by_contra h
    simp only [not_or, not_lt] at h
    linarith
  rcases hab' with h | h
  · constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]
  · constructor <;> nlinarith [hx.1, hy.1, hx.2, hy.2]

/-! ### Coordinates in the plane -/

lemma eq_vec (p : ℝ²) : p = !₂[p 0, p 1] := by
  ext i
  fin_cases i <;> simp

lemma vec_mem_unitStrip {x : ℝ} (y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : (!₂[x, y] : ℝ²) ∈ unitStrip := by
  simpa using hx

lemma period_vec (a x y : ℝ) : period a !₂[x, y] = !₂[1 - x, y + a] := by
  simp [period]

lemma lineMap_vec (y₀ y₁ t : ℝ) :
    AffineMap.lineMap (!₂[0, y₀] : ℝ²) !₂[1, y₁] t = !₂[t, y₀ + t * (y₁ - y₀)] := by
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply_module']
  · simp [AffineMap.lineMap_apply_module']
    ring

lemma lineMap_ruling_apply_zero (y₀ y₁ t : ℝ) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) 0 = t := by
  simp [lineMap_vec]

lemma lineMap_ruling_apply_one (y₀ y₁ t : ℝ) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) 1 = y₀ + t * (y₁ - y₀) := by
  simp [lineMap_vec]

lemma lineMap_ruling_mem_unitStrip {y₀ y₁ t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) ∈ unitStrip := by
  simpa [lineMap_ruling_apply_zero] using ht

lemma lineMap_ruling_mem_openStrip {y₀ y₁ t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t : ℝ²) ∈ openStrip := by
  simpa [openStrip, lineMap_ruling_apply_zero] using ht

end MathlibExt.Geometry.OptimalMoebius
