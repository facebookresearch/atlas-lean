/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Amplification.CircuitKit
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A low-complexity model of a Boolean function

For every Boolean function $f$ on $n$ bits, every grid size $M > 0$ and every test budget $d$
there are a well-formed mod-free circuit $P$ of at most $M^2 (d + 1 + 5(2M+1))$ gates and a
function $u$ with values on the grid $\{-1, -1 + 1/M, \dots, 1\}$ such that a well-formed mod-free
extension of $P$ by one or two gates computes the sign bit of $u$, and every well-formed mod-free
extension $Q$ of $P$ that is strictly longer than $P$ and has $|Q| + 1 \le |P| + d$ satisfies
$|\mathbb{E}_x[(\pm f(x) - u(x)) \cdot \pm Q(x)]| \le 1/M$ (`exists_model`). This is the
energy-increment construction of
`CSLibExt.Computability.Complexity.HardcoreModel` (`Builder.exists_model`), which the proof of
Yao's XOR lemma also uses, instantiated with well-formed mod-free circuits (`acBuilder`).

Vadhan's survey (§8.2.3, pp. 300–301) cites Trevisan, Tulsiani and Vadhan for the relation between
Impagliazzo's Hardcore Theorem and regularity lemmas; the model lemma and its proof are derived
here.

## References

* [S. Vadhan, *Pseudorandomness* (§8.2.3, pp. 300–301)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.Amplification

open Cslib.Complexity.Classes Cslib.Complexity.HardcoreModel
open scoped BigOperators

set_option autoImplicit false

private lemma hasWire_output {n : ℕ} {Q : List (ACGate n)} (hQ : 0 < Q.length) :
    HasWire Q (fun x => output Q x) := by
  refine ⟨Q.length - 1, by omega, fun x => ?_⟩
  have hlen := length_circuitEval Q x
  simp only [wireVal, output, List.getLast?_eq_getElem?, hlen, List.getD_eq_getElem?_getD]

/-- **Model lemma.** For $M > 0$, a test budget $d$ and a Boolean function $f$ on $n$ bits, there
are a well-formed mod-free circuit $P$ with at most $M^2(d + 1 + 5(2M + 1))$ gates and a grid
function $u$ such that a two-gate extension of $P$ computes the sign bit $[u < M]$ of $u$, and
every well-formed mod-free extension $Q$ of $P$ by at least one and fewer than $d$ gates satisfies
$|\mathbb{E}_x[(\mathrm{sgn} f(x) - u(x)) \cdot \mathrm{sgn}(Q(x))]| \le 1/M$, where $u$ is read
as its grid value and $Q(x)$ is the output of $Q$. -/
theorem exists_model (n M d : ℕ) (hM : 0 < M) (f : Bits n → Bool) :
    ∃ (P : List (ACGate n)) (u : Bits n → Fin (2 * M + 1)),
      IsCircuit P ∧ P.length ≤ M ^ 2 * (d + 1 + (2 * M + 1) * 5) ∧
      (∃ Q, P <+: Q ∧ IsCircuit Q ∧ P.length < Q.length ∧ Q.length ≤ P.length + 2 ∧
        Computes Q (fun x => decide ((u x : ℕ) < M))) ∧
      ∀ Q : List (ACGate n), P <+: Q → IsCircuit Q → P.length < Q.length →
        Q.length + 1 ≤ P.length + d →
        |𝔼 x, (bitSign (f x) - gridVal M (u x)) * bitSign (output Q x)| ≤ 1 / M := by
  obtain ⟨P, u, hPc, hP, hu, hg⟩ := (acBuilder n).exists_model M d f
  have herr (h : Bits n → Bool) (he : Ext P d (fun Q => HasWire Q h)) :
      (𝔼 x, (bitSign (f x) - gridVal M (u x)) * bitSign (h x)) ≤ 1 / M :=
    expect_error_le_of_residual hM f u h (hg h he)
  refine ⟨P, u, hPc, hP, ?_, ?_⟩
  · obtain ⟨Q, hPQ, hQlen, hQc, hw⟩ := hu P List.prefix_rfl (fun j => decide ((j : ℕ) < M))
    obtain ⟨R, hQR, hRc, hRlen, hcomp, -⟩ := exists_computes_of_hasWire (hQc hPc) hw
    exact ⟨R, hPQ.trans hQR, hRc, by have := hPQ.length_le; omega, by omega, hcomp⟩
  · intro Q hPQ hQc hlt hlen
    have hw := hasWire_output (Q := Q) (by omega)
    have h1 := herr (fun x => output Q x) ⟨Q, hPQ, by omega, fun _ => hQc, hw⟩
    obtain ⟨R, hQR, hR, hRc, hnw⟩ := ext_not hw
    have h2 := herr (fun x => !(output Q x)) ⟨R, hPQ.trans hQR, by omega, fun _ => hRc hQc, hnw⟩
    simp only [bitSign_not, mul_neg, Finset.expect_neg_distrib] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩

end Cslib.Complexity.NisanWigderson.Amplification
