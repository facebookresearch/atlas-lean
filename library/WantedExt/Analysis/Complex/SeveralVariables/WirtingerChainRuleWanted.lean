/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.Mathematics.Calculus.Wirtinger.Coordinate

/-!
# The Wirtinger chain rule in several complex variables

The intermediate map has `m` complex components. Each component contributes two terms,
one for its value and one for its complex conjugate.
-/

namespace Physlib.Wirtinger

/-- **Wirtinger chain rule.** Let $U \subseteq \mathbb C^n$ and $V \subseteq \mathbb C^m$ be open,
and let $f : U \to V$ and $g : V \to \mathbb C$ be real differentiable. At every $z \in U$ and
for each input coordinate $\ell$, both $D = (\partial_{x_\ell} - i \partial_{y_\ell})/2$ and
$D = (\partial_{x_\ell} + i \partial_{y_\ell})/2$ satisfy
$$D(g \circ f)(z) = \sum_{k=1}^m \left((\partial_{w_k} g)(f(z)) D f_k(z) +
  (\partial_{\bar w_k} g)(f(z)) D \overline{f_k}(z)\right).$$
The outer derivatives use the minus and plus signs, respectively. In the second term $D$
acts on the function $u \mapsto \overline{f_k(u)}$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §1.3, Proposition 1.3.1,
(1.4) and proof, pp. 28–29)][lebl2026scv] (not read; unverified). -/
theorem_wanted dWirtingerCoord_comp_pi {n m : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin m → ℂ)}
    {f : (Fin n → ℂ) → Fin m → ℂ} {g : (Fin m → ℂ) → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hmap : Set.MapsTo f U V)
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g V)
    {z : Fin n → ℂ} (hz : z ∈ U) (ℓ : Fin n) :
    dWirtingerCoord (g ∘ f) ℓ z =
      ∑ k : Fin m, (dWirtingerCoord g k (f z) * dWirtingerCoord (fun u => f u k) ℓ z +
        dWirtingerAntiCoord g k (f z) * dWirtingerCoord (fun u => star (f u k)) ℓ z) ∧
    dWirtingerAntiCoord (g ∘ f) ℓ z =
      ∑ k : Fin m, (dWirtingerCoord g k (f z) * dWirtingerAntiCoord (fun u => f u k) ℓ z +
        dWirtingerAntiCoord g k (f z) * dWirtingerAntiCoord (fun u => star (f u k)) ℓ z)

end Physlib.Wirtinger
