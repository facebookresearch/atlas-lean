/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.NonlocalAdhesionBifurcation

/-!
# Bifurcating branches for nonlocal cell adhesion

The targets use the norm topology on weighted cosine coefficients, not pointwise convergence. In
the full reflection space two distinct admissible frequencies can have the same threshold. The
local uniqueness target makes the simple-mode condition explicit. The global target uses the
smaller dihedral fixed space.
-/

@[expose] public section

noncomputable section

namespace NonlocalAdhesion

open MeasureTheory Real Set

/-- For `L > 2`, `b > 0`, `n > 0`, let the response be `C²`, nonnegative on nonnegative inputs,
bounded there by `C(1+u)` for some `C ≥ 0`, with `h′(b) > 0`. The one-sided kernel is nonnegative
on `(0,1)`, integrable and essentially bounded there, of integral `1/2`; infinitely many of its
periodic sine moments are positive, including `Mₙ`. Suppose no other positive index with nonzero
moment has the same critical strength. In the even `L`-periodic space a continuous local curve
through `(αₙ,b)` solves the classical steady equation with that mean, is nonconstant away from its
center, has profile tangent `αₙ cos(2πnx/L)` in `H²`, and exhausts the nearby nontrivial solutions.
Sources: Buttenschön and Hillen, arXiv:2001.00286, Lemma 4.7 and Theorem 4.13. With `Mₙ > 0`,
a positive slope selects the lemma's positive-strength regime. Mode separation supplies the
one-dimensional kernel required by the simple-eigenvalue theorem. -/
theorem_wanted local_simple_mode_branch {L b : ℝ} {n : ℕ} (h ω : ℝ → ℝ)
    (hL : 2 < L) (hb : 0 < b) (hn : 0 < n) (hh : ContDiff ℝ 2 h)
    (hhpos : ∀ y, 0 ≤ y → 0 ≤ h y) (hg : ∃ C ≥ 0, ∀ y ≥ 0, h y ≤ C * (1 + y))
    (hd : 0 < deriv h b) (hω : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ ω r)
    (hi : IntegrableOn ω (Ioo 0 1)) (he : MemLp ω ⊤ (volume.restrict (Ioo 0 1)))
    (hm : (∫ r in (0 : ℝ)..1, ω r) = 1 / 2)
    (hinf : {j : ℕ | 0 < sineMoment ω (2 * π * j / L)}.Infinite)
    (hnM : 0 < sineMoment ω (2 * π * n / L))
    (hsep : ∀ j : ℕ, 0 < j → j ≠ n → sineMoment ω (2 * π * j / L) ≠ 0 →
      criticalStrength h ω L b j ≠ criticalStrength h ω L b n) :
    ∃ δ γ, LocalCurve L b h ω 1 n (criticalStrength h ω L b n) δ γ

/-- Let `L > 2`, `b > 0`, `n > 0`, and let `Mₙ > 0` for the uniform weight `1/2`. For the
identity adhesion response, in the even `L/n`-periodic `H²` space, a closed connected set of
positive-strength, positive-density steady states of mean `b` contains the local branch through
`(αₙ,b)` tangent to `αₙ cos(2πnx/L)`. It splits into two closed connected sets meeting only at
that point. Off the point each has exactly the `2n` simple critical points at `jL/(2n)`, with
opposite alternating derivative signs on the two branches. Both project onto every strength at
least `αₙ`; above `αₙ` they therefore give distinct profiles with maxima half a spike period apart.
Sources: Buttenschön and Hillen, arXiv:2001.00286, (4.16)–(4.17), Definition 5.6 and Theorem 5.20;
the uniform-kernel restriction is discussed in §5.5. -/
theorem_wanted global_spiky_branches {L b : ℝ} {n : ℕ} (hL : 2 < L) (hb : 0 < b) (hn : 0 < n)
    (hM : 0 < sineMoment (fun _ => 1 / 2) (2 * π * n / L)) :
    let ω : ℝ → ℝ := fun _ => 1 / 2
    let a := criticalStrength id ω L b n
    let origin : ℝ × EvenCoordinates := (a, lp.single 2 0 b)
    ∃ (δ : ℝ) (γ : ℝ → ℝ × EvenCoordinates) (P N : Set (ℝ × EvenCoordinates)),
      LocalCurve L b id ω n 1 a δ γ ∧ γ '' Ioo (-δ) δ ⊆ P ∪ N ∧
      IsClosed (P ∪ N) ∧ IsConnected (P ∪ N) ∧ IsClosed P ∧ IsConnected P ∧
      IsClosed N ∧ IsConnected N ∧ P ∩ N = {origin} ∧
      (∀ z ∈ P ∪ N, IsSolution L b id ω n z ∧ 0 < z.1 ∧ ∀ x, 0 < cosineProfile L n z.2 x) ∧
      (∀ z ∈ P \ {origin}, Spiky L n (-1) (cosineProfile L n z.2)) ∧
      (∀ z ∈ N \ {origin}, Spiky L n 1 (cosineProfile L n z.2)) ∧
      (∀ α ≥ a, (∃ u, (α, u) ∈ P) ∧ ∃ v, (α, v) ∈ N)

end NonlocalAdhesion
