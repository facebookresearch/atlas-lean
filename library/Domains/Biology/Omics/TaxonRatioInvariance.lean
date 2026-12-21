/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.MultiplicativeMeasurement
import Mathlib.Tactic.FieldSimp

/-!
# Between-sample changes in taxon ratios are invariant to fixed efficiencies

Under the multiplicative measurement model of `Domains.Biology.Omics.MultiplicativeMeasurement`, in
which the observed composition of a sample is the closure of the coordinatewise product of the
abundances with taxon-specific efficiencies, the change of a taxon ratio between two samples
measured with the same efficiencies equals the change of the true ratio (`ratio_foldChange_eq`).

## References

* [M. R. McLaren, A. D. Willis and B. J. Callahan, *Consistent and correctable bias in metagenomic
  sequencing experiments* (Results, Equations 3, 6 and 7)][mclaren2019bias]
-/

@[expose] public section

namespace Domains.Biology.Omics.MultiplicativeMeasurement

open MathlibExt.Biology.Omics.Normalization

/-- **Between-sample changes in taxon ratios are invariant to fixed efficiencies.** Let two
samples $s$ and $t$ on the same nonempty finite set of taxa have positive abundances $a^s$ and
$a^t$, and let both be measured with the same positive efficiencies $b$, so that their observed
proportions are $o^s_i = a^s_i b_i / \sum_k a^s_k b_k$ and $o^t_i = a^t_i b_i / \sum_k a^t_k b_k$.
Then for taxa $i$ and $j$,
$$\frac{o^s_i / o^s_j}{o^t_i / o^t_j} = \frac{a^s_i / a^s_j}{a^t_i / a^t_j}.$$

Source: [M. R. McLaren, A. D. Willis and B. J. Callahan, *Consistent and correctable bias in
metagenomic sequencing experiments* (Results, Equations 3, 6 and 7)][mclaren2019bias]. -/
theorem ratio_foldChange_eq {ι : Type*} [Fintype ι] [Nonempty ι] (aₛ aₜ b : PosComposition ι)
    (i j : ι) :
    (expectedComposition aₛ b).1 i / (expectedComposition aₛ b).1 j /
        ((expectedComposition aₜ b).1 i / (expectedComposition aₜ b).1 j) =
      aₛ.1 i / aₛ.1 j / (aₜ.1 i / aₜ.1 j) := by
  have hs := (expectedComposition aₛ b).2 i
  have ht := (expectedComposition aₜ b).2 i
  simp only [expectedComposition_apply] at hs ht ⊢
  have hsum : 0 < ∑ k, aₛ.1 k * b.1 k :=
    Finset.sum_pos (fun k _ => mul_pos (aₛ.2 k) (b.2 k)) Finset.univ_nonempty
  have htum : 0 < ∑ k, aₜ.1 k * b.1 k :=
    Finset.sum_pos (fun k _ => mul_pos (aₜ.2 k) (b.2 k)) Finset.univ_nonempty
  have := aₛ.2 i; have := aₛ.2 j; have := aₜ.2 i; have := aₜ.2 j; have := b.2 i; have := b.2 j
  field_simp

end Domains.Biology.Omics.MultiplicativeMeasurement
