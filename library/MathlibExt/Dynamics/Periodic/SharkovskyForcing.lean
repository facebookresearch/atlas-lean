/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.Periodic.SharkovskyDoubling
public import MathlibExt.Dynamics.SharkovskyOrder
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Sharkovsky forcing on real intervals

A continuous interval map with a nontrivial odd orbit realizes every larger
odd period and every even period. Squaring then gives the complete order in
terms of the power of two and odd part of a period. Compactness is used only
for closed segments between specified points and for a finite orbit.

The original nondegeneracy assumption is retained as `_hI_nontrivial`. When
a strict successor is requested, the period hypothesis already provides a
nontrivial orbit.

## References

* B.-S. Du, [A Simple Proof of Sharkovsky's Theorem Revisited](https://arxiv.org/abs/math/0606280)
  (2006), Lemma 1 and Theorems 2–4.
* K. Burns and B. Hasselblatt, *The Sharkovsky Theorem: A Natural Direct Proof* (2011),
  [Theorem 1.1](https://doi.org/10.4169/amer.math.monthly.118.03.229).
-/

open MathlibExt.Dynamics.Sharkovsky WantedExt.Dynamics.SharkovskyOrder

namespace WantedExt.Dynamics.SharkovskyForcingWanted

/-- **Sharkovsky forcing theorem.** Let `I ⊆ ℝ` be a nondegenerate interval and let
`f : I → I` be continuous. If `f` has a point of minimal positive period `m`, then for every
positive integer `n` with `m ≻_S n`, `f` has a point of minimal period `n`.
Here `I.OrdConnected` expresses the interval condition, `I.Nontrivial` means that `I` contains
two distinct points, and `sharkovskyGT m n` means that `m` precedes `n` in the Sharkovsky order.

Sources: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself",
Ukrainskiĭ Mat. Zh. 16 (1964), no. 1, 61–71; English translation in International Journal of
Bifurcation and Chaos 5 (1995), 1263–1273, https://doi.org/10.1142/S0218127495000934;
K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", American
Mathematical Monthly 118 (2011), no. 3, 229–244, Theorem 1.1,
https://doi.org/10.4169/amer.math.monthly.118.03.229;
L. Alsedà, J. Llibre, and M. Misiurewicz, Combinatorial Dynamics and Entropy in Dimension One,
2nd ed., World Scientific, 2000, Chapter 1, Theorem 1.1.1, https://doi.org/10.1142/4205. -/
public theorem sharkovsky_forcing
    (I : Set ℝ) (hI : I.OrdConnected) (_hI_nontrivial : I.Nontrivial)
    (f : I → I) (hf : Continuous f)
    (m : ℕ+) (hm : ∃ x : I, Function.minimalPeriod f x = (m : ℕ)) :
    ∀ (n : ℕ+), WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT m n →
      ∃ y : I, Function.minimalPeriod f y = (n : ℕ) := by
  intro n hmn
  let _ : I.OrdConnected := hI
  have oddPart (p : ℕ+) : (ordCompl[2] (p : ℕ)) % 2 = 1 := by
    have h : ¬2 ∣ (ordCompl[2] (p : ℕ)) := Nat.not_dvd_ordCompl Nat.prime_two p.property.ne'
    exact (Nat.mod_two_eq_zero_or_one _).resolve_left fun hz => h (Nat.dvd_of_mod_eq_zero hz)
  have hp : HasPeriod f (2 ^ twoExp m * ordCompl[2] (m : ℕ)) := by
    unfold twoExp
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact hm
  have h := force_blocks (a := twoExp m) (b := twoExp n) hf (oddPart m) (oddPart n) hp hmn
  unfold twoExp at h
  rw [Nat.ordProj_mul_ordCompl_eq_self] at h
  exact h

end WantedExt.Dynamics.SharkovskyForcingWanted
