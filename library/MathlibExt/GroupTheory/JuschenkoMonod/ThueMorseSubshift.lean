/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import MathlibExt.Combinatorics.InfiniteWord.ThueMorse
import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Discrete
import MathlibExt.Combinatorics.InfiniteWord.ThueMorseOverlapFree

/-! # The two-sided Thue–Morse subshift

A configuration is admitted when each finite interval agrees with a factor of the one-sided
word. These are closed conditions on a compact product. Overlap-freeness rules out every
nonzero shift period.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set MetaMathlibExt SymbolicDynamics.FullShift

private def legal (a : ℤ) (l : ℕ) : Set (ℤ → Bool) :=
  {x | ∃ s : ℕ, ∀ i < l, x (a + i) = thueMorse (s + i)}

private theorem closed_legal (a : ℤ) (l : ℕ) : IsClosed (legal a l) := by
  let window (x : ℤ → Bool) (i : Fin l) := x (a + i.val)
  let factors := range (fun (s : ℕ) (i : Fin l) => thueMorse (s + i.val))
  have hc : Continuous window := continuous_pi fun i => continuous_apply (a + (i.val : ℤ))
  convert (isClosed_discrete factors).preimage hc using 1
  ext x
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, funext fun i => (hs i.val i.isLt).symm⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun i hi => (congrFun hs ⟨i, hi⟩).symm⟩

/-- The binary subshift consisting of all bi-infinite configurations whose every finite
interval occurs in the one-sided Thue–Morse sequence. -/
def thueMorseSubshift : Subshift Bool ℤ where
  carrier := {x | ∀ (a : ℤ) (l : ℕ), ∃ s : ℕ, ∀ i < l, x (a + i) = thueMorse (s + i)}
  isClosed := by
    change IsClosed {x : ℤ → Bool | ∀ a l, x ∈ legal a l}
    convert isClosed_iInter (fun a => isClosed_iInter (closed_legal a)) using 1
    ext x
    simp
  mapsTo := by
    intro g x hx a l
    obtain ⟨s, hs⟩ := hx (g + a) l
    exact ⟨s, fun i hi => by simpa only [shift_apply, add_assoc] using hs i hi⟩

/-- The two-sided Thue–Morse space is compact in the subspace topology of the binary full shift. -/
instance compactThueMorseSubshift : CompactSpace thueMorseSubshift.carrier :=
  isCompact_iff_compactSpace.mp thueMorseSubshift.isClosed.isCompact

/-- A finite interval of a point of the two-sided subshift agrees with an interval
of the same length in the one-sided word. -/
theorem exists_thueMorse_factor (x : thueMorseSubshift.carrier) (a : ℤ) (l : ℕ) :
    ∃ s : ℕ, ∀ i < l, x.val (a + i) = thueMorse (s + i) := x.property a l

private theorem legal_subinterval {a : ℤ} {l : ℕ} {x : ℤ → Bool} (hx : x ∈ legal a l)
    (d m : ℕ) (hd : d + m ≤ l) : x ∈ legal (a + d) m := by
  obtain ⟨s, hs⟩ := hx
  refine ⟨s + d, fun i hi => ?_⟩
  simpa only [Nat.cast_add, add_assoc] using hs (d + i) (by omega)

/-- The two-sided Thue–Morse subshift contains at least one configuration. -/
theorem thueMorseSubshift_nonempty : thueMorseSubshift.carrier.Nonempty := by
  let C (n : ℕ) := legal (-(n : ℤ)) (2 * n + 1)
  have hclosed (n : ℕ) : IsClosed (C n) := closed_legal _ _
  have hdecr (n : ℕ) : C (n + 1) ⊆ C n := by
    intro x hx
    have hr := legal_subinterval hx 1 (2 * n + 1) (by omega)
    rwa [show -((n + 1 : ℕ) : ℤ) + (1 : ℕ) = -(n : ℤ) by omega] at hr
  have hnonempty (n : ℕ) : (C n).Nonempty := by
    refine ⟨fun z => thueMorse (z + n).toNat, 0, fun i _ => ?_⟩
    change thueMorse ((-(n : ℤ) + i + n).toNat) = thueMorse (0 + i)
    rw [show -(n : ℤ) + i + n = i by omega]
    simp
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hdecr hnonempty ((hclosed 0).isCompact) hclosed
  refine ⟨x, fun a l => ?_⟩
  let n := a.natAbs + l
  have ha : -(n : ℤ) ≤ a ∧ a + l ≤ n := by dsimp [n]; omega
  have hr := legal_subinterval (mem_iInter.mp hx n) (a + n).toNat l (by omega)
  rwa [show -(n : ℤ) + ((a + n).toNat : ℤ) = a by omega] at hr

private theorem no_pos_period (x : thueMorseSubshift.carrier) (p : ℕ) (hp : 0 < p)
    (h : shift (p : ℤ) x.val = x.val) : False := by
  obtain ⟨s, hs⟩ := exists_thueMorse_factor x 0 (2 * p + 1)
  apply thueMorse_overlap_free s p hp
  intro i hi
  have hl := hs i (by omega)
  have hr := hs (p + i) (by omega)
  simp only [Int.zero_add, Nat.cast_add, ← Nat.add_assoc] at hl hr
  exact hl.symm.trans ((congrFun h (i : ℤ)).symm.trans hr)

/-- No point of the two-sided Thue–Morse subshift is fixed by a nonzero integer shift. -/
theorem thueMorseSubshift_free (x : thueMorseSubshift.carrier) {g : ℤ}
    (hg : shift g x.val = x.val) : g = 0 := by
  cases g with
  | ofNat n =>
    by_cases hn : n = 0
    · simp [hn]
    · exact (no_pos_period x n (Nat.pos_of_ne_zero hn) hg).elim
  | negSucc n =>
    exfalso
    apply no_pos_period x (n + 1) (by omega)
    calc
      shift ((n + 1 : ℕ) : ℤ) x.val = shift ((n + 1 : ℕ) : ℤ) (shift (Int.negSucc n) x.val) :=
        congrArg _ hg.symm
      _ = shift (Int.negSucc n + ((n + 1 : ℕ) : ℤ)) x.val := (shift_add ..).symm
      _ = x.val := by rw [show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, shift_zero]

end MathlibExt.GroupTheory.JuschenkoMonod
