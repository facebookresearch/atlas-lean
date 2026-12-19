/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.NormalizedTheta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Maps.OpenQuotient

/-!
# The truncated logarithm of the normalized theta function on the torus

Let `τ` be in the Siegel upper half space `𝔖_g`, let `F_τ` be its normalized theta function
(`Siegel.normalizedTheta`) and let `X` be a real number. Gaudron and Rémond truncate the logarithm
of `|F_τ|` from below at `-X`,

`f_X(p, q) = max(-X, log |F_τ(τ p + q)|)`,

which is a continuous real function on the torus `(ℝ^g / ℤ^g)²`: it is continuous in
`(p, q) ∈ ℝ^g × ℝ^g`, and `|F_τ|` is invariant under the period lattice `ℤ^g + τ ℤ^g`
(`Siegel.norm_normalizedTheta_add_lattice`), so `f_X` is invariant under `ℤ^g × ℤ^g` and descends
to the torus. With `log 0 = -∞`, `f_X = log max(e^{-X}, |F_τ|)`; this second form is used here, as
it is a real function everywhere, also at the zeros of `F_τ`.

The torus `(ℝ^g / ℤ^g)²` is written `UnitAddTorus (Fin (g + g))`, with the coordinates of `p`
first and those of `q` after them, the torus on which `UnitAddTorus.tendsto_riemannSum` takes its
Riemann sums. The statement is `Siegel.exists_continuous_truncLog_normalizedTheta_torus`.

## Proof

The function `h(x) = log max(e^{-X}, |F_τ(τ p + q)|)` of `x = (p, q) ∈ ℝ^{g + g}` is continuous,
as `F_τ(τ p + q)` is continuous in `(p, q)` (`Siegel.continuous_normalizedTheta_mulVec_add`) and
`max(e^{-X}, |F_τ|) > 0`. If `x` and `y` have the same image in the torus, then `y = x + (m, n)`
with `m, n ∈ ℤ^g`, so `τ p' + q' = (τ p + q) + (τ m + n)` for `y = (p', q')`, and `h(y) = h(x)`
since `|F_τ|` is invariant under the period lattice. The map `ℝ^{g + g} → (ℝ / ℤ)^{g + g}` is an
open quotient map, so `h` descends to a continuous function on the torus.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, p. 399 (the functions `f_{X, σ}`).
-/

set_option autoImplicit false

open Complex Matrix Topology

namespace Siegel

variable {g : ℕ}

/-- **The truncated logarithm of $|F_\tau|$ is a continuous function on the torus.** Let
$\tau \in \mathfrak S_g$ and $X \in \mathbb R$. There is a continuous real function $f$ on the torus
$(\mathbb R^g / \mathbb Z^g)^2 = (\mathbb R / \mathbb Z)^{g + g}$ whose value at the image of
$x = (p, q) \in \mathbb R^{g + g}$, with $p$ the first $g$ coordinates of $x$ and $q$ the last $g$,
is $\log \max(e^{-X}, |F_\tau(\tau p + q)|) = \max(-X, \log |F_\tau(\tau p + q)|)$, the logarithm of
$0$ being $-\infty$ in the second form; that is, Gaudron and Rémond's $f_X$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, proof of Théorème 8.1, p. 399. -/
public theorem exists_continuous_truncLog_normalizedTheta_torus {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (X : ℝ) :
    ∃ f : UnitAddTorus (Fin (g + g)) → ℝ, Continuous f ∧ ∀ x : Fin (g + g) → ℝ,
      f (fun k ↦ (x k : UnitAddCircle)) =
        Real.log (max (Real.exp (-X)) ‖normalizedTheta τ
          (τ *ᵥ (ofReal ∘ fun i ↦ x (Fin.castAdd g i)) +
            ofReal ∘ fun i ↦ x (Fin.natAdd g i))‖) := by
  set h : (Fin (g + g) → ℝ) → ℝ := fun x ↦ Real.log (max (Real.exp (-X)) ‖normalizedTheta τ
    (τ *ᵥ (ofReal ∘ fun i ↦ x (Fin.castAdd g i)) + ofReal ∘ fun i ↦ x (Fin.natAdd g i))‖) with hh
  have hcont : Continuous h := by
    have hpq : Continuous fun x : Fin (g + g) → ℝ ↦
        ((fun i ↦ x (Fin.castAdd g i)), (fun i ↦ x (Fin.natAdd g i))) := by
      fun_prop
    have hF := ((continuous_normalizedTheta_mulVec_add hτ).comp hpq).norm
    exact (continuous_const.max hF).log fun x ↦ (lt_max_of_lt_left (Real.exp_pos _)).ne'
  set π : (Fin (g + g) → ℝ) → UnitAddTorus (Fin (g + g)) := fun x k ↦ (x k : UnitAddCircle)
    with hπ
  have hq : IsQuotientMap π :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hper : ∀ x y, π x = π y → h x = h y := by
    intro x y hxy
    have hm : ∀ k, ∃ m : ℤ, y k = x k + m := by
      intro k
      have hk : (x k : UnitAddCircle) = y k := congrFun hxy k
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hk)
      exact ⟨m, by rw [zsmul_one] at hm; linarith⟩
    choose m hm using hm
    have e1 : (ofReal ∘ fun i ↦ y (Fin.castAdd g i)) =
        (ofReal ∘ fun i ↦ x (Fin.castAdd g i)) + fun i ↦ ((m (Fin.castAdd g i) : ℤ) : ℂ) := by
      ext i
      simp [hm]
    have e2 : (ofReal ∘ fun i ↦ y (Fin.natAdd g i)) =
        (ofReal ∘ fun i ↦ x (Fin.natAdd g i)) + fun i ↦ ((m (Fin.natAdd g i) : ℤ) : ℂ) := by
      ext i
      simp [hm]
    have hz : (τ *ᵥ (ofReal ∘ fun i ↦ y (Fin.castAdd g i)) +
        ofReal ∘ fun i ↦ y (Fin.natAdd g i)) =
        (τ *ᵥ (ofReal ∘ fun i ↦ x (Fin.castAdd g i)) + ofReal ∘ fun i ↦ x (Fin.natAdd g i)) +
          (τ *ᵥ (fun i ↦ ((m (Fin.castAdd g i) : ℤ) : ℂ)) +
            fun i ↦ ((m (Fin.natAdd g i) : ℤ) : ℂ)) := by
      rw [e1, e2, mulVec_add]
      abel
    simp only [hh]
    rw [hz, norm_normalizedTheta_add_lattice hτ]
  refine ⟨fun u ↦ h (Function.surjInv hq.surjective u), ?_,
    fun x ↦ hper _ _ (Function.surjInv_eq hq.surjective (π x))⟩
  rw [hq.continuous_iff]
  convert hcont using 1
  funext x
  exact hper _ _ (Function.surjInv_eq hq.surjective (π x))

end Siegel
