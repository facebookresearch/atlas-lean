/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.IEEESemantics

/-!
# IEEE operations and rounding in the normal range

This target compares the value component of `Operation.eval`, which rounds finite results via
`roundResult`, with the unbounded-exponent rounding function `fl`.
-/

namespace Cslib.Algorithms.Lean.FloatingPoint.IEEE

/-- **IEEE operations agree with rounding in the normal range.** Let $F$ be a binary format of
precision $p \ge 1$ with last-place exponents from $q_{\min}$ to $q_{\max}$, where
$q_{\min} \le q_{\max}$. Take any two finite values $x,y$ of $F$, including subnormals and
signed zeros. Let $z$ be their exact real sum, difference, product or quotient, requiring
$y \ne 0$ only for the quotient.

Goldberg's exact-rounding rule, specialised to this model, says that if
$2^{q_{\min}+p-1} \le |z| \le (2^p-1)2^{q_{\max}}$, the corresponding operation in round-to-nearest,
ties-to-even mode returns the finite value $\mathrm{fl}_p(z)$, obtained by rounding $z$ to $p$
significant bits with no exponent bounds. This concerns the value alone, not the status flags.

Source: [D. Goldberg, *What every computer scientist should know about floating-point arithmetic*
(Section 2)][goldberg1991floating] (not read; unverified). -/
public theorem_wanted eval_nearestEven_eq_fl_of_normal {F : BinaryFormat}
    (s t : Bool) (a b : ℝ) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : IsFloatIn F.prec F.qmin F.qmax a) (hb : IsFloatIn F.prec F.qmin F.qmax b) :
    let x : Value F := .finite s a ha₀ ha
    let y : Value F := .finite t b hb₀ hb
    let u := if s then -a else a
    let v := if t then -b else b
    let agrees (op : Operation F) (z : ℝ) :=
      ∀ (hlo : (2 : ℝ) ^ (F.qmin + ((F.prec : ℤ) - 1)) ≤ |z|) (hhi : |z| ≤ F.maxFinite),
        (op.eval .nearestEven).1 = .finite (decide (fl F.prec z < 0)) |fl F.prec z|
          (abs_nonneg _) (isFloatIn_abs (isFloatIn_fl F.one_le_prec hlo hhi))
    agrees (.add x y) (u + v) ∧ agrees (.sub x y) (u - v) ∧
      agrees (.mul x y) (u * v) ∧ (b ≠ 0 → agrees (.div x y) (u / v))

end Cslib.Algorithms.Lean.FloatingPoint.IEEE
