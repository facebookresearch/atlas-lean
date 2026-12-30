/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.CarrierObservable

/-! # Sharing a finite-cluster weight over the vertices of the cluster -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation
open scoped ENNReal

variable {V : Type*} (G : SimpleGraph V) (ω : Sym2 V → Bool)

variable {G ω} in
/-- **Finite carrier membership.** A vertex belongs to the root $o$'s finite carrier exactly when
its open component is finite and it is connected to the root.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem mem_finiteCarrier {u v : V} : v ∈ finiteCarrier G u ω ↔
    (gcluster G ω u).Finite ∧ v ∈ gcluster G ω u := by
  classical
  by_cases hf : (gcluster G ω u).Finite
  · simp [finiteCarrier, hf]
  · simp [finiteCarrier, hf]

/-- **Carriers of connected roots.** When a bond configuration connects $u$ to $v$, their
open clusters and hence their finite carriers coincide.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem carrier_eq_of_connected {u v : V} (hc : v ∈ gcluster G ω u) :
    finiteCarrier G u ω = finiteCarrier G v ω := by
  have h : gcluster G ω u = gcluster G ω v := Set.ext fun _ =>
    ⟨fun hw => hc.symm.trans hw, fun hw => hc.trans hw⟩
  ext z
  simp only [mem_finiteCarrier, h]

private theorem share_single (C : Finset V) (f : Finset V → ℝ≥0∞) (he : f ∅ = 0) :
    (∑' z, (C : Set V).indicator (fun _ => f C / C.card) z) = f C := by
  classical
  by_cases hn : C.Nonempty
  · rw [tsum_eq_sum (s := C) (fun z hz => Set.indicator_of_notMem hz _)]
    simp only [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.inter_self,
      Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hn.card_pos.ne') (ENNReal.natCast_ne_top _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn, he]

/-- **Shares at two endpoints.** For each finite component meeting either endpoint, distribute
its weight uniformly over its vertices. Summing these shares recovers the total weight of the two
endpoint components, counting a common one just once. Empty carriers have weight $0$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem endpoint_share_sum (u v : V) (f : Finset V → ℝ≥0∞) (he : f ∅ = 0)
    [Decidable (v ∈ gcluster G ω u)] : let C x := finiteCarrier G x ω
    ∑' z, ((C u : Set V) ∪ (C v : Set V)).indicator (fun y => f (C y) / (C y).card) z =
      f (C u) + (if v ∈ gcluster G ω u then 0 else f (C v)) := by
  classical
  let C x := finiteCarrier G x ω
  let W z := f (C z) / (C z).card
  have hsingle (x : V) : (∑' z, (C x : Set V).indicator W z) = f (C x) := by
    apply Eq.trans _ (share_single (C x) f he)
    apply tsum_congr
    intro z
    by_cases hz : z ∈ C x
    · have heq : C x = C z := carrier_eq_of_connected G ω (mem_finiteCarrier.mp hz).2
      rw [Set.indicator_of_mem (show z ∈ (C x : Set V) from hz),
        Set.indicator_of_mem (show z ∈ (C x : Set V) from hz)]
      dsimp only [W]; rw [heq]
    · simp only [Set.indicator_of_notMem (show z ∉ (C x : Set V) from hz)]
  change (∑' z, ((C u : Set V) ∪ (C v : Set V)).indicator W z) = _
  by_cases h : v ∈ gcluster G ω u
  · rw [show C u = C v from carrier_eq_of_connected G ω h, Set.union_self,
      hsingle, ite_eq_left h, add_zero]
    exact (congrArg f (carrier_eq_of_connected G ω h)).symm
  · have dis : Disjoint (C u : Set V) (C v : Set V) := Set.disjoint_left.mpr (fun z hu hv =>
      h ((mem_finiteCarrier.mp hu).2.trans (mem_finiteCarrier.mp hv).2.symm))
    rw [ite_eq_right h, ← hsingle u, ← hsingle v, ← tsum_add]
    exact tsum_congr fun z => congrFun (Set.indicator_union_of_disjoint dis W) z

end MathlibExt.Probability.PercolationLocality
