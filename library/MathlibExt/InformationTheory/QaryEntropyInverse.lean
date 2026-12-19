/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Logic.Equiv.Set
import Mathlib.Topology.Order.IntermediateValue

/-! # The increasing branch of the base-$q$ entropy -/

@[expose] public section

namespace MathlibExt.InformationTheory

open Real Set

/-- **Increasing branch of the $q$-ary entropy.** For every integer $q\ge 2$, the base-$q$
entropy $H_q(p)=p\log_q(q-1)-p\log_q p-(1-p)\log_q(1-p)$, with $0\log_q 0=0$,
is a continuous strictly increasing bijection from $[0,1-1/q]$ onto $[0,1]$.

Sources: [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025,
Definition 3.3.1 and Figure 3.1, p. 61)][guruswami2025coding] (archived copy of this edition:
<https://web.archive.org/web/20251207164817/https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>)
for the definition of $H_q$ for integer $q\ge 2$ and $0\le p\le 1$, and for its value $1$ at
$1-1/q$;
[V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §3.3.2,
p. 67)][guruswami2025coding] for the bijection of $[0,1-1/q]$ onto $[0,1]$. Continuity and strict
increase on $[0,1-1/q]$ are derived here from the natural-logarithm versions in Mathlib,
[Real.qaryEntropy_continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L241-L244) and
[Real.qaryEntropy_strictMonoOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean#L371-L388). -/
theorem qaryEntropy_div_log_bijOn {q : ℕ} (hq : 2 ≤ q) :
    let H := fun p ↦ qaryEntropy q p / log q
    let I := Icc 0 (1 - 1 / (q : ℝ))
    ContinuousOn H I ∧ StrictMonoOn H I ∧ BijOn H I (Icc 0 1) := by
  intro H I
  have hq' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog := log_pos hq'
  have hc : ContinuousOn H I := (qaryEntropy_continuous.div_const _).continuousOn
  have hm : StrictMonoOn H I := fun _ hx _ hy hxy ↦
    div_lt_div_of_pos_right (qaryEntropy_strictMonoOn hq hx hy hxy) hlog
  have ha : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hq'.le)
  have htop : H (1 - 1 / q) = 1 := by
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    have ha' : 1 - 1 / (q : ℝ) = (q - 1) / q := by field_simp
    dsimp [H]
    rw [HammingBallVolume.qaryEntropy_eq, sub_sub_cancel, ha', log_div (by linarith) hq0,
      one_div, log_inv, div_eq_iff hlog.ne']
    ring_nf
    field_simp
  have himage := hc.image_Icc_of_monotoneOn ha hm.monotoneOn
  have hzero : H 0 = 0 := by simp [H]
  rw [hzero, htop] at himage
  exact ⟨hc, hm, himage ▸ hm.injOn.bijOn_image⟩

/-- **Inverse $q$-ary entropy.** For an integer $q\ge 2$, this is the inverse of the base-$q$
entropy restricted to $[0,1-1/q]$: it sends each $y\in[0,1]$ to the unique $p$ in that interval
with $H_q(p)=y$.

Sources: [V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §3.3.2,
p. 67)][guruswami2025coding] (archived copy of this edition:
<https://web.archive.org/web/20251207164817/https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf>)
for this inverse, written $H_q^{-1}$ there;
[V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory* (26 August 2025, §10.2,
pp. 190–191)][guruswami2025coding], where it enters the Zyablov bound. -/
noncomputable def qaryEntropyInv {q : ℕ} (hq : 2 ≤ q) :
    Icc (0 : ℝ) 1 ≃ Icc 0 (1 - 1 / (q : ℝ)) :=
  (Set.BijOn.equiv _ (qaryEntropy_div_log_bijOn hq).2.2).symm

end MathlibExt.InformationTheory
