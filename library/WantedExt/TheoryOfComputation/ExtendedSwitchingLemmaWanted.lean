/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.KeyTheorems.ExtendedSwitchingLemmaDefs

@[expose] public section

set_option autoImplicit false

namespace Cslib.ExtendedSwitchingLemmaWanted

open Cslib.Logic.LegacyPL

/-- **Impagliazzo–Matthews–Paturi extended switching lemma.** Let `φ₁, …, φₘ` be a nonempty
sequence of formulas in the same `n` variables, each a `k`-CNF or a `k`-DNF, and let `ρ` be
a restriction chosen uniformly among those leaving exactly `pn` variables unset, where `p ≤
1 / 13`. Then the canonical decision tree of the restricted sequence
`(φ₁|_ρ, …, φₘ|_ρ)` has a path of length at least `s` to which every formula contributes at
least one node with probability at most `(13pk)^s`, and it has a path of length at least `s`
at all with probability at most `(2^m - 1)(13pk)^s`. The nonempty-sequence hypothesis is
the source's standing assumption that the sequence is `φ₁, …, φₘ`.

Source: Russell Impagliazzo, William Matthews and Ramamohan Paturi, "A Satisfiability
Algorithm for AC0", Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete
Algorithms (SODA 2012), pp. 961–972, https://doi.org/10.1137/1.9781611973099.77, read in
arXiv:1107.3127v1, https://arxiv.org/abs/1107.3127v1 (Lemma 1.4, the Extended Switching
Lemma, and Corollary 1.5; canonical decision trees of a sequence and contributed nodes in
Section 2). -/
theorem_wanted extended_switching_lemma
    {n k m t : Nat} {Fs : List CKForm} {p : ℝ} {s : Nat}
    (hm : Fs.length = m)
    (hCk : ∀ F ∈ Fs, F.WidthLE k)
    (hvars : ∀ F ∈ Fs, F.InVars n)
    (hp0 : 0 ≤ p) (hp13 : p ≤ 1 / 13)
    (hpn : p * (n : ℝ) = (t : ℝ))
    (hmpos : 0 < m) :
    rhoProb n t
        (fun ρ => HasLongContribPath
          (canonSeq (n + m + 1) (Fs.map (CKForm.restrictRho ρ))) m s)
        ≤ (13 * p * (k : ℝ)) ^ s
      ∧ rhoProb n t
        (fun ρ => HasLongPath
          (canonSeq (n + m + 1) (Fs.map (CKForm.restrictRho ρ))) s)
        ≤ ((2 : ℝ) ^ m - 1) * (13 * p * (k : ℝ)) ^ s

end Cslib.ExtendedSwitchingLemmaWanted
