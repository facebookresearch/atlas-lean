/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Networking.NetworkCalculusMinPlus

/-!
# Sub-additive closure of network-calculus curves

A network-calculus curve `f` is sub-additive when `f (t + s) ≤ f t + f s` for all `s, t ≥ 0`. Its
convolution powers start from the burst-delay curve `δ₀`, which is `0` up to time zero and `⊤`
after it, and multiply by `f` under min-plus convolution; their pointwise infimum is the
sub-additive closure of `f`. A curve is good when it is sub-additive and zero at time zero, which
holds exactly when it is zero at time zero and equal to its convolution with itself, and exactly
when it equals its sub-additive closure. The curve `ε`, which is `⊤` from time zero on, is equal
to its convolution with itself but is not good, and its closure is `δ₀`.

`subadditiveClosure` states these definitions and facts at once.

## Implementation notes

* Curves are `ExtendedCurve`s, with `ExtendedCurve.conv` as min-plus convolution. They need not
  be left-continuous or vanish at time zero.
* The closure is the pointwise infimum in `ℝ≥0∞` of the convolution powers.
* The proofs of the three characterizations of good curves use `conv_deltaZero`, by which `δ₀`
  is neutral for convolution on the right, and `ExtendedCurve.conv_le` and
  `ExtendedCurve.le_conv_iff`.

## References

* J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for
  the Internet*, online version of 2022 (the version read), Definition 1.2.4, Section 3.1.3,
  Section 3.1.7, Definition 3.1.11, and Section 3.1.8, Definition 3.1.12 and Corollary 3.1.1;
  published as Lecture Notes in Computer Science 2050, Springer, 2001 (not read).
-/

@[expose] public section

namespace Cslib.Algorithms.Networking.NetworkCalculus

open scoped ENNReal

namespace ExtendedCurve

-- The burst-delay curve `δ₀`: `0` up to time zero and `⊤` after it.
@[nolint docBlame]
noncomputable def deltaZero : ExtendedCurve where
  toOrderHom :=
    { toFun := fun t => if t ≤ 0 then 0 else ⊤
      monotone' := by
        intro a b hab
        by_cases hb : b ≤ 0
        · simp [hb, hab.trans hb]
        · simp [hb] }
  zero_of_neg ht := ite_eq_left ht.le

-- The absorbing curve `ε`: `0` before time zero and `⊤` from time zero on.
@[nolint docBlame]
noncomputable def absorbing : ExtendedCurve where
  toOrderHom :=
    { toFun := fun t => if t < 0 then 0 else ⊤
      monotone' := by
        intro a b hab
        by_cases hb : b < 0
        · simp [hb, hab.trans_lt hb]
        · simp [hb] }
  zero_of_neg ht := ite_eq_left ht

-- Sub-additivity of a curve: `f (t + s) ≤ f t + f s` for all `s, t ≥ 0`. For a curve this is
-- equivalent to Mathlib's `Subadditive ⇑f` (`Mathlib/Analysis/Subadditive.lean`), which asks for
-- the inequality at all real times: a curve is zero before time zero and monotone, so the
-- inequality holds whenever `s` or `t` is negative. That module is not imported, since it would
-- add about 500 modules to the build.
@[nolint docBlame]
def IsSubadditive (f : ExtendedCurve) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (t + s) ≤ f t + f s

-- The convolution powers of a curve: `δ₀` first, then convolution with the curve.
@[nolint docBlame]
noncomputable def convPow (f : ExtendedCurve) : ℕ → ExtendedCurve
  | 0 => deltaZero
  | n + 1 => f.conv (convPow f n)

-- The sub-additive closure of a curve: the pointwise infimum of its convolution powers.
@[nolint docBlame]
noncomputable def subClosure (f : ExtendedCurve) : ExtendedCurve where
  toOrderHom :=
    { toFun := fun t => ⨅ n, f.convPow n t
      monotone' := fun _ _ hab => iInf_mono fun n => OrderHomClass.mono (f.convPow n) hab }
  zero_of_neg ht := by
    refine le_antisymm (iInf_le_of_le 0 ?_) zero_le
    exact ((f.convPow 0).zero_of_neg ht).le

-- Good curves: sub-additive and zero at time zero.
@[nolint docBlame]
def IsGood (f : ExtendedCurve) : Prop :=
  f.IsSubadditive ∧ f 0 = 0

-- The values of `δ₀`.
theorem deltaZero_apply (t : ℝ) : deltaZero t = if t ≤ 0 then 0 else ⊤ :=
  rfl

-- The values of `ε`.
theorem absorbing_apply (t : ℝ) : absorbing t = if t < 0 then 0 else ⊤ :=
  rfl

private theorem apply_of_neg (f : ExtendedCurve) {t : ℝ} (ht : t < 0) : f t = 0 :=
  f.zero_of_neg ht

private theorem ext_of_nonneg {f g : ExtendedCurve} (h : ∀ t, 0 ≤ t → f t = g t) : f = g :=
  DFunLike.ext f g fun t => by
    rcases lt_or_ge t 0 with ht | ht
    · rw [apply_of_neg f ht, apply_of_neg g ht]
    · exact h t ht

-- `δ₀` is neutral for convolution on the right.
theorem conv_deltaZero (f : ExtendedCurve) : f.conv deltaZero = f := by
  refine ext_of_nonneg fun t ht => le_antisymm ?_ ?_
  · simpa [deltaZero_apply] using conv_le f deltaZero (s := 0) le_rfl ht
  · refine (le_conv_iff f deltaZero ht).2 fun s hs => ?_
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0
      simp [deltaZero_apply]
    · have hd : deltaZero s = ⊤ := by simp [deltaZero_apply, not_le.mpr hpos]
      simp [hd]

-- The first convolution power of a curve is the curve.
theorem convPow_one (f : ExtendedCurve) : f.convPow 1 = f :=
  conv_deltaZero f

-- The second convolution power of a curve is its convolution with itself.
theorem convPow_two (f : ExtendedCurve) : f.convPow 2 = f.conv f := by
  change f.conv (f.convPow 1) = f.conv f
  rw [convPow_one]

-- A curve below its convolution with itself is sub-additive.
private theorem isSubadditive_of_le_conv {f : ExtendedCurve} (h : ∀ t, f t ≤ f.conv f t) :
    f.IsSubadditive := by
  intro s t hs ht
  calc f (t + s) ≤ f.conv f (t + s) := h _
    _ ≤ f (t + s - s) + f s := conv_le f f hs (by linarith)
    _ = f t + f s := by rw [add_sub_cancel_right]

-- A good curve is equal to its convolution with itself.
private theorem conv_self_of_isGood {f : ExtendedCurve} (hf : f.IsGood) : f.conv f = f := by
  refine ext_of_nonneg fun t ht => le_antisymm ?_ ?_
  · simpa [hf.2] using conv_le f f (s := 0) le_rfl ht
  · refine (le_conv_iff f f ht).2 fun s hs => ?_
    simpa using hf.1 s (t - s) hs.1 (sub_nonneg.mpr hs.2)

-- A curve equal to its convolution with itself is each of its positive convolution powers.
private theorem convPow_eq_of_conv_self {f : ExtendedCurve} (h : f.conv f = f) :
    ∀ n, f.convPow (n + 1) = f
  | 0 => convPow_one f
  | n + 1 => by
    change f.conv (f.convPow (n + 1)) = f
    rw [convPow_eq_of_conv_self h n, h]

-- A curve that is zero at time zero lies below `δ₀`.
private theorem le_deltaZero {f : ExtendedCurve} (h0 : f 0 = 0) (t : ℝ) : f t ≤ deltaZero t := by
  rw [deltaZero_apply]
  split_ifs with ht
  · exact (OrderHomClass.mono f ht).trans h0.le
  · exact le_top

private theorem subClosure_apply (f : ExtendedCurve) (t : ℝ) :
    f.subClosure t = ⨅ n, f.convPow n t :=
  rfl

-- A curve is good exactly when it is zero at time zero and equal to its convolution with itself.
theorem isGood_iff_conv_self (f : ExtendedCurve) : f.IsGood ↔ f 0 = 0 ∧ f.conv f = f := by
  refine ⟨fun hf => ⟨hf.2, conv_self_of_isGood hf⟩, fun ⟨h0, hc⟩ => ⟨?_, h0⟩⟩
  exact isSubadditive_of_le_conv fun t => by rw [hc]

-- A curve is good exactly when it equals its sub-additive closure.
theorem isGood_iff_eq_subClosure (f : ExtendedCurve) : f.IsGood ↔ f = f.subClosure := by
  constructor
  · intro hf
    have hc := conv_self_of_isGood hf
    refine DFunLike.ext _ _ fun t => le_antisymm ?_ ?_
    · rw [subClosure_apply]
      refine le_iInf fun n => ?_
      cases n with
      | zero => exact le_deltaZero hf.2 t
      | succ n => rw [convPow_eq_of_conv_self hc n]
    · rw [subClosure_apply]
      exact iInf_le_of_le 1 (by rw [convPow_one])
  · intro h
    have h0 : f 0 = 0 := by
      refine le_antisymm ?_ zero_le
      rw [h, subClosure_apply]
      exact iInf_le_of_le 0 (by simp [convPow, deltaZero_apply])
    refine ⟨isSubadditive_of_le_conv fun t => ?_, h0⟩
    calc f t = f.subClosure t := by rw [← h]
      _ ≤ f.convPow 2 t := iInf_le _ 2
      _ = f.conv f t := by rw [convPow_two]

-- `ε` is equal to its convolution with itself.
theorem absorbing_conv_absorbing : absorbing.conv absorbing = absorbing := by
  refine ext_of_nonneg fun t ht => le_antisymm ?_ ?_
  · simp [absorbing_apply, not_lt.mpr ht]
  · refine (le_conv_iff absorbing absorbing ht).2 fun s hs => ?_
    simp [absorbing_apply, not_lt.mpr hs.1]

-- `ε` is not good.
theorem not_isGood_absorbing : ¬ absorbing.IsGood := fun h => by
  have h0 : absorbing 0 = ⊤ := by simp [absorbing_apply]
  exact ENNReal.top_ne_zero (h0.symm.trans h.2)

-- The sub-additive closure of `ε` is `δ₀`.
theorem subClosure_absorbing (t : ℝ) :
    absorbing.subClosure t = if t ≤ 0 then 0 else ⊤ := by
  have hpow := convPow_eq_of_conv_self absorbing_conv_absorbing
  rw [subClosure_apply]
  refine le_antisymm (iInf_le_of_le 0 le_rfl) (le_iInf fun n => ?_)
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [hpow n]
    by_cases ht : t ≤ 0
    · simp [ht]
    · have h0 : ¬ t < 0 := fun h => ht h.le
      simp [ht, absorbing_apply, h0]

-- A curve with the values of `ε` is equal to its convolution with itself, is not good, and has
-- closure `δ₀`.
theorem facts_of_apply_eq_absorbing {e : ExtendedCurve}
    (he : ∀ t, e t = if t < 0 then 0 else ⊤) :
    e.conv e = e ∧ ¬ e.IsGood ∧ ∀ t, e.subClosure t = if t ≤ 0 then 0 else ⊤ := by
  obtain rfl : e = absorbing := DFunLike.ext _ _ fun t => (he t).trans (absorbing_apply t).symm
  exact ⟨absorbing_conv_absorbing, not_isGood_absorbing, subClosure_absorbing⟩

/-- **Sub-additive closure.** Let $\mathcal F$ be the network-calculus curves: the
nondecreasing $f : \mathbb R \to [0, +\infty]$ with $f(t) = 0$ for $t < 0$, with min-plus
convolution $\otimes$. A curve $f$ is *sub-additive* if $f(t + s) \le f(t) + f(s)$ for all
$s, t \ge 0$. Its convolution powers are $f^{(0)} = \delta_0$, equal to $0$ on $(-\infty, 0]$ and
$+\infty$ on $(0, \infty)$, and $f^{(n+1)} = f \otimes f^{(n)}$, so that $f^{(1)} = f$ and
$f^{(2)} = f \otimes f$. The *sub-additive closure* of $f$ is
$\bar f = \inf_{n \ge 0} f^{(n)}$. A curve $f$ is *good* if it is sub-additive and
$f(0) = 0$; equivalently, if $f(0) = 0$ and $f \otimes f = f$, or if $f = \bar f$. The curve
$\varepsilon$, equal to $0$ on $(-\infty, 0)$ and $+\infty$ on $[0, \infty)$, satisfies
$\varepsilon \otimes \varepsilon = \varepsilon$ but is not good, and $\bar\varepsilon = \delta_0$.

Here the value is the tuple of the sub-additivity predicate, the convolution powers, the closure and
the goodness predicate on these curves, with min-plus convolution as $\otimes$; the closure is the
pointwise infimum in $[0, +\infty]$. Curves need not be left-continuous or vanish at time zero.

Source's version: Le Boudec and Thiran define the sub-additive functions and sequences of their
set $\mathcal F$ (Definition 3.1.11), whose functions of continuous time are also left-continuous
(Section 3.1.3), and the sub-additive closure, with $f^{(n)}$ the result of $n - 1$ convolutions
of $f$ with itself and $f^{(0)} = \delta_0$ by convention (Definition 3.1.12). They call a
function good if it satisfies any of four properties they state to be equivalent, among them
being sub-additive and zero at the origin, $f \otimes f = f$ and $f = \bar f$ (Definition 1.2.4);
Corollary 3.1.1 states these three equivalent, with no condition at the origin in the second.
That condition and the example $\varepsilon$ are derived here.

Source: J.-Y. Le Boudec and P. Thiran, *Network Calculus: A Theory of Deterministic Queuing
Systems for the Internet*, online version of 2022 (the version read): Definition 1.2.4 (p. 14),
Section 3.1.3 (p. 105), Section 3.1.7, Definition 3.1.11 (p. 116), and Section 3.1.8,
Definition 3.1.12 (p. 118) and Corollary 3.1.1 (p. 120); published as Lecture Notes in Computer
Science 2050, Springer, 2001 (not read). -/
noncomputable def subadditiveClosure :
    {P : (ExtendedCurve → Prop) × (ExtendedCurve → ℕ → ExtendedCurve) ×
        (ExtendedCurve → ExtendedCurve) × (ExtendedCurve → Prop) //
      (∀ f, P.1 f ↔ ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (t + s) ≤ f t + f s) ∧
      (∀ f t, P.2.1 f 0 t = if t ≤ 0 then 0 else ⊤) ∧
      (∀ f n, P.2.1 f (n + 1) = f.conv (P.2.1 f n)) ∧
      (∀ f, P.2.1 f 1 = f ∧ P.2.1 f 2 = f.conv f) ∧
      (∀ f t, P.2.2.1 f t = ⨅ n, P.2.1 f n t) ∧
      (∀ f, P.2.2.2 f ↔ P.1 f ∧ f 0 = 0) ∧
      (∀ f, P.2.2.2 f ↔ f 0 = 0 ∧ f.conv f = f) ∧
      (∀ f, P.2.2.2 f ↔ f = P.2.2.1 f) ∧
      (∃ e : ExtendedCurve, ∀ t, e t = if t < 0 then 0 else ⊤) ∧
      ∀ e : ExtendedCurve, (∀ t, e t = if t < 0 then 0 else ⊤) →
        e.conv e = e ∧ ¬ P.2.2.2 e ∧ ∀ t, P.2.2.1 e t = if t ≤ 0 then 0 else ⊤} :=
  ⟨(IsSubadditive, convPow, subClosure, IsGood), fun _ => Iff.rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun f => ⟨convPow_one f, convPow_two f⟩, fun _ _ => rfl, fun _ => Iff.rfl,
    isGood_iff_conv_self, isGood_iff_eq_subClosure,
    ⟨absorbing, absorbing_apply⟩, fun _ he => facts_of_apply_eq_absorbing he⟩

end ExtendedCurve

end Cslib.Algorithms.Networking.NetworkCalculus
