/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Interval.Set.Instances
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixture copy ratio of a subclonal copy-number event

ichorCNA (Adalsteinsson et al. 2017, Methods) models the DNA of a sequenced sample as a mixture: a
fraction `n` comes from non-tumour cells, all diploid, and `1 - n` from tumour cells. A clonal
event of copy number `c`, carried by every tumour cell, has mixture copy number `2n + (1 - n)c`
(Eq. 1), which is `mixCopy (1 - n) c` of the ABSOLUTE algebra. If a fraction `s` of the tumour
cells do not carry the event and keep two copies, the mixture has three components and the
mixture copy number is `μ^sub(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n)c` (Eq. 2,
`subclonalMixCopy`); `1 - s` is the event's cellular prevalence. Normalizing by the sample's
average copy number `2n + (1 - n)φ = mixCopy (1 - n) φ`, with `φ` the average tumour ploidy, gives
the expected log copy ratio of a bin in copy-number state `c`, the emission mean of the ichorCNA
hidden Markov model, `μ_c = log (μ^sub(c, s) / (2n + (1 - n)φ))` (`logCopyRatio`).

The definitions are total functions of real `n`, `s`, `φ` and a natural-number copy number `c`.
The biological domain is `0 ≤ n ≤ 1`, `0 ≤ s ≤ 1` and `0 < φ`; each result states the hypotheses it
uses.

## Main results

* `subclonalMixCopy_eq`: `μ^sub(c, s) = (1 - s)(2n + (1 - n)c) + 2s` for all real `n` and `s`, so
  `μ^sub(c, s)` is affine in `s`, with the clonal value `2n + (1 - n)c` at `s = 0` and the diploid
  value `2` at `s = 1`.
* `strictMono_subclonalMixCopy`, `strictAnti_subclonalMixCopy`: for `n < 1`, `s ↦ μ^sub(c, s)` is
  strictly increasing on `ℝ` when `c < 2` and strictly decreasing on `ℝ` when `2 < c`.
* `subclonalMixCopy_sub_two`: `μ^sub(c, s) - 2 = (1 - n)(1 - s)(c - 2)` for all real `n` and `s`.
* `strictMono_subclonalMixCopy_nonTumour`, `strictAnti_subclonalMixCopy_nonTumour`: for `s < 1`,
  `n ↦ μ^sub(c, s)` is strictly increasing on `ℝ` when `c < 2` and strictly decreasing on `ℝ` when
  `2 < c`, in the same direction as `s ↦ μ^sub(c, s)` for `n < 1`.
* `subclonalMixCopy_eq_mixCopy`: an event of cellular prevalence `1 - s` in a sample of tumour
  fraction `1 - n` and a clonal event in a sample of tumour fraction `(1 - n)(1 - s)` have the same
  mixture copy number, `μ^sub(c, s) = mixCopy ((1 - n)(1 - s)) c`, for all real `n` and `s`.

Also proved:

* `one_sub_mul_one_sub_mem_Icc`: `(1 - n)(1 - s) ∈ [0, 1]` when `n ∈ [0, 1]` and `s ∈ [0, 1]`.
* `subclonalMixCopy_pos_iff`: for `0 ≤ n ≤ 1` and `0 ≤ s ≤ 1`, `0 < μ^sub(c, s)` if and only if
  `0 < n`, `0 < s` or `0 < c`.
* `logCopyRatio_zero`: at `s = 0`, `μ_c = log (copyRatio (1 - n) φ c)`, the logarithm of the
  ABSOLUTE relative copy ratio.
* `strictMonoOn_logCopyRatio`: for `0 ≤ n < 1`, `0 < φ`, `c < 2` and `0 < n` or `0 < c`,
  `s ↦ μ_c` is strictly increasing on `[0, 1]`.
* `strictAntiOn_logCopyRatio`: for `0 ≤ n < 1`, `0 < φ` and `2 < c`, `s ↦ μ_c` is strictly
  decreasing on `[0, 1]`.

The identities and the monotonicity are derived here from Eqs. 1 and 2; Adalsteinsson et al.
state the mixture means, the emission mean and the clonal/subclonal identifiability problem.

## References

* V. A. Adalsteinsson, G. Ha, S. S. Freeman et al., *Scalable whole-exome sequencing of cell-free
  DNA reveals high concordance with metastatic tumors*, Nat. Commun. 8 (2017), 1324, Methods,
  "ichorCNA: copy number prediction and tumor fraction estimation" (Eqs. 1 and 2 and the
  emission mean).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.SubclonalCopyRatio

open MathlibExt.Biology.CancerGenomics.Absolute

/-- **Subclonal mixture copy number** (Adalsteinsson et al. 2017, Eq. 2). A sample's DNA comes
from diploid non-tumour cells in fraction `n` and from tumour cells in fraction `1 - n`, and a
fraction `s` of the tumour cells do not carry a copy-number event of copy number `c` and keep two
copies, so that `1 - s` is the event's cellular prevalence. The mixture copy number is
`μ^sub(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n)c`: non-tumour cells, tumour cells without the event
and tumour cells with it contribute `2`, `2` and `c` copies, in proportions `n`, `s(1 - n)` and
`(1 - s)(1 - n)`. The function is total in real `n` and `s` and natural `c`. -/
def subclonalMixCopy (n : ℝ) (c : ℕ) (s : ℝ) : ℝ := 2 * n + 2 * s * (1 - n) + (1 - s) * (1 - n) * c

/-- **Mixture copy ratio of a subclonal copy-number event** (Adalsteinsson et al. 2017, Methods,
the ichorCNA emission mean). A sample's DNA comes from diploid non-tumour cells in fraction `n` and
from tumour cells in fraction `1 - n`, and a fraction `s` of the tumour cells do not carry an
event of copy number `c` and keep two copies, so that `1 - s` is the event's cellular prevalence.
The expected log copy ratio of a bin in copy-number state `c` is
`μ_c = log (μ^sub(c, s) / (2n + (1 - n)φ))`: the mixture copy number
`μ^sub(c, s) = 2n + 2s(1 - n) + (1 - s)(1 - n)c` (`subclonalMixCopy`, Eq. 2) over the sample's
average copy number `2n + (1 - n)φ = mixCopy (1 - n) φ`, where `φ` is the average tumour ploidy,
and `log` is the natural logarithm `Real.log`. At `s = 0` the numerator is the clonal mixture copy
number `2n + (1 - n)c = mixCopy (1 - n) c` of Eq. 1, and `μ_c` is the logarithm of the relative
copy ratio `copyRatio (1 - n) φ c` (`logCopyRatio_zero`).

The function is total in real `n`, `φ` and `s` and natural `c`. For `0 ≤ n ≤ 1`, `0 ≤ s ≤ 1` and
`0 < φ` the denominator is positive (`mixCopy_pos`) and the numerator is positive unless
`n = s = 0` and `c = 0` (`subclonalMixCopy_pos_iff`), where the value is the junk value
`Real.log 0 = 0`. -/
noncomputable def logCopyRatio (n φ : ℝ) (c : ℕ) (s : ℝ) : ℝ :=
  Real.log (subclonalMixCopy n c s / mixCopy (1 - n) φ)

variable {n s φ : ℝ} {c : ℕ}

/-! ### The mixture copy number as a function of the subclonal fraction -/

/-- **Affine form of the subclonal mixture copy number** (derived from Adalsteinsson et al. 2017,
Eqs. 1 and 2). The subclonal mixture copy number
`subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` equals `(1 - s)(2n + (1 - n)c) + 2s`,
where `2n + (1 - n)c = mixCopy (1 - n) c` is the mixture copy number of the clonal event, for all
real `n` and `s`. So it is affine in `s`, with the clonal value at `s = 0` and the diploid value `2`
at `s = 1` (`subclonalMixCopy_zero`, `subclonalMixCopy_one`). -/
theorem subclonalMixCopy_eq (n : ℝ) (c : ℕ) (s : ℝ) :
    subclonalMixCopy n c s = (1 - s) * mixCopy (1 - n) c + s * 2 := by
  unfold subclonalMixCopy mixCopy
  ring

@[simp]
theorem subclonalMixCopy_zero (n : ℝ) (c : ℕ) : subclonalMixCopy n c 0 = mixCopy (1 - n) c := by
  simp [subclonalMixCopy_eq]

@[simp]
theorem subclonalMixCopy_one (n : ℝ) (c : ℕ) : subclonalMixCopy n c 1 = 2 := by
  simp [subclonalMixCopy_eq]

/-- **Subclonality raises the mixture copy number of a loss** (derived from Adalsteinsson et al.
2017, Eq. 2). For a copy number `c < 2` and a non-tumour fraction `n < 1`, the subclonal mixture
copy number `s ↦ subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` is strictly
increasing on all of `ℝ`. On `[0, 1]` it rises from the clonal value `2n + (1 - n)c` at `s = 0` to
`2` at `s = 1`. -/
theorem strictMono_subclonalMixCopy (hn : n < 1) (hc : c < 2) :
    StrictMono (subclonalMixCopy n c) := by
  intro a b hab
  have hc' : (c : ℝ) < 2 := by exact_mod_cast hc
  have key : subclonalMixCopy n c b - subclonalMixCopy n c a = (1 - n) * (b - a) * (2 - c) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hn) (sub_pos.2 hab)) (sub_pos.2 hc')
  linarith

/-- **Subclonality lowers the mixture copy number of a gain** (derived from Adalsteinsson et al.
2017, Eq. 2). For a copy number `2 < c` and a non-tumour fraction `n < 1`, the subclonal mixture
copy number `s ↦ subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` is strictly
decreasing on all of `ℝ`. On `[0, 1]` it falls from the clonal value `2n + (1 - n)c` at `s = 0` to
`2` at `s = 1`. -/
theorem strictAnti_subclonalMixCopy (hn : n < 1) (hc : 2 < c) :
    StrictAnti (subclonalMixCopy n c) := by
  intro a b hab
  have hc' : (2 : ℝ) < c := by exact_mod_cast hc
  have key : subclonalMixCopy n c a - subclonalMixCopy n c b = (1 - n) * (b - a) * (c - 2) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hn) (sub_pos.2 hab)) (sub_pos.2 hc')
  linarith

/-! ### Subclonality and tumour fraction -/

/-- **Deviation of the subclonal mixture copy number from the diploid value** (derived from
Adalsteinsson et al. 2017, Eq. 2). The subclonal mixture copy number
`subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` satisfies
`subclonalMixCopy n c s - 2 = (1 - n)(1 - s)(c - 2)` for all real `n` and `s`. So it depends on
the non-tumour fraction `n` and the subclonal fraction `s` only through `(1 - n)(1 - s)`, and for
`n < 1` and `s < 1` the deviation `subclonalMixCopy n c s - 2` has the sign of `c - 2`. -/
theorem subclonalMixCopy_sub_two (n : ℝ) (c : ℕ) (s : ℝ) :
    subclonalMixCopy n c s - 2 = (1 - n) * (1 - s) * (c - 2) := by
  unfold subclonalMixCopy
  ring

/-- **Normal admixture raises the mixture copy number of a loss** (derived from Adalsteinsson et
al. 2017, Eq. 2). For a copy number `c < 2` and a subclonal fraction `s < 1`, the subclonal
mixture copy number `n ↦ subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` is strictly
increasing in the non-tumour fraction `n` on all of `ℝ`: a lower tumour fraction moves it in the
same direction as subclonality does (`strictMono_subclonalMixCopy`). -/
theorem strictMono_subclonalMixCopy_nonTumour (hs : s < 1) (hc : c < 2) :
    StrictMono fun n => subclonalMixCopy n c s := by
  intro a b hab
  have hc' : (c : ℝ) < 2 := by exact_mod_cast hc
  have key : subclonalMixCopy b c s - subclonalMixCopy a c s = (b - a) * (1 - s) * (2 - c) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hs)) (sub_pos.2 hc')
  simp only
  linarith

/-- **Normal admixture lowers the mixture copy number of a gain** (derived from Adalsteinsson et
al. 2017, Eq. 2). For a copy number `2 < c` and a subclonal fraction `s < 1`, the subclonal
mixture copy number `n ↦ subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` is strictly
decreasing in the non-tumour fraction `n` on all of `ℝ`: a lower tumour fraction moves it in the
same direction as subclonality does (`strictAnti_subclonalMixCopy`). -/
theorem strictAnti_subclonalMixCopy_nonTumour (hs : s < 1) (hc : 2 < c) :
    StrictAnti fun n => subclonalMixCopy n c s := by
  intro a b hab
  have hc' : (2 : ℝ) < c := by exact_mod_cast hc
  have key : subclonalMixCopy a c s - subclonalMixCopy b c s = (b - a) * (1 - s) * (c - 2) := by
    unfold subclonalMixCopy
    ring
  have := mul_pos (mul_pos (sub_pos.2 hab) (sub_pos.2 hs)) (sub_pos.2 hc')
  simp only
  linarith

/-- **Equal mixture copy numbers of a subclonal and a clonal event** (derived from Adalsteinsson
et al. 2017, Eqs. 1 and 2). An event of copy number `c` carried by a fraction `1 - s` of the
tumour cells, in a sample of tumour fraction `1 - n`, has the subclonal mixture copy number
`subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c`; a clonal event of copy number `c` in
a sample of tumour fraction `(1 - n)(1 - s)` has the mixture copy number
`mixCopy ((1 - n)(1 - s)) c`. The two are equal, for all real `n` and `s`, so the mixture copy
number of a single copy-number state does not separate them. -/
theorem subclonalMixCopy_eq_mixCopy (n : ℝ) (c : ℕ) (s : ℝ) :
    subclonalMixCopy n c s = mixCopy ((1 - n) * (1 - s)) c := by
  unfold subclonalMixCopy mixCopy
  ring

theorem one_sub_mul_one_sub_mem_Icc (hn : n ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - n) * (1 - s) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.Icc.mem_iff_one_sub_mem] at hn hs
  exact ⟨mul_nonneg hn.1 hs.1, (mul_le_of_le_one_left hs.1 hn.2).trans hs.2⟩

/-! ### Positivity on the biological domain -/

theorem subclonalMixCopy_nonneg (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ subclonalMixCopy n c s := by
  unfold subclonalMixCopy
  have h1 : 0 ≤ 1 - n := by linarith
  have h2 : 0 ≤ 1 - s := by linarith
  have := mul_nonneg (mul_nonneg h2 h1) (Nat.cast_nonneg (α := ℝ) c)
  have := mul_nonneg hs0 h1
  linarith

theorem subclonalMixCopy_pos_iff (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < subclonalMixCopy n c s ↔ 0 < n ∨ 0 < s ∨ 0 < c := by
  constructor
  · intro h
    by_contra hne
    simp only [not_or, not_lt, Nat.le_zero] at hne
    obtain ⟨hn, hs, rfl⟩ := hne
    have : n = 0 := le_antisymm hn hn0
    have : s = 0 := le_antisymm hs hs0
    subst n s
    simp [subclonalMixCopy] at h
  · intro h
    have hnn := subclonalMixCopy_nonneg (c := c) hn0 hn1 hs0 hs1
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have h1 : 0 ≤ 1 - n := by linarith
    have h2 : 0 ≤ 1 - s := by linarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have t2 := mul_nonneg hs0 h1
    have t3 := mul_nonneg (mul_nonneg h2 h1) hc0
    unfold subclonalMixCopy at h0
    rcases h with hn | hs | hc
    · linarith
    · rcases h1.lt_or_eq with h1 | h1
      · nlinarith [mul_pos hs h1]
      · linarith
    · have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      rcases h1.lt_or_eq with h1 | h1
      · rcases h2.lt_or_eq with h2 | h2
        · nlinarith [mul_pos (mul_pos h2 h1) hc']
        · nlinarith
      · linarith

/-! ### The log copy ratio -/

theorem logCopyRatio_zero (n φ : ℝ) (c : ℕ) :
    logCopyRatio n φ c 0 = Real.log (copyRatio (1 - n) φ c) := by
  simp [logCopyRatio, copyRatio]

theorem strictMonoOn_logCopyRatio (hn0 : 0 ≤ n) (hn1 : n < 1) (hφ : 0 < φ) (hc : c < 2)
    (h : 0 < n ∨ 0 < c) : StrictMonoOn (logCopyRatio n φ c) (Set.Icc 0 1) := by
  intro a ha b _hb hab
  have hD := mixCopy_pos (α := 1 - n) (by linarith) (by linarith) hφ
  have ha0 : 0 < subclonalMixCopy n c a :=
    (subclonalMixCopy_pos_iff hn0 hn1.le ha.1 ha.2).2 (h.elim Or.inl fun h => Or.inr (Or.inr h))
  unfold logCopyRatio
  exact Real.log_lt_log (div_pos ha0 hD)
    ((div_lt_div_iff_of_pos_right hD).2 (strictMono_subclonalMixCopy hn1 hc hab))

theorem strictAntiOn_logCopyRatio (hn0 : 0 ≤ n) (hn1 : n < 1) (hφ : 0 < φ) (hc : 2 < c) :
    StrictAntiOn (logCopyRatio n φ c) (Set.Icc 0 1) := by
  intro a _ha b hb hab
  have hD := mixCopy_pos (α := 1 - n) (by linarith) (by linarith) hφ
  have hb0 : 0 < subclonalMixCopy n c b :=
    (subclonalMixCopy_pos_iff hn0 hn1.le hb.1 hb.2).2 (Or.inr (Or.inr (by omega)))
  unfold logCopyRatio
  exact Real.log_lt_log (div_pos hb0 hD)
    ((div_lt_div_iff_of_pos_right hD).2 (strictAnti_subclonalMixCopy hn1 hc hab))

end Domains.Biology.CancerGenomics.SubclonalCopyRatio
