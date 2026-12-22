/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: June Kim, Muse
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Stabilization of first-quadrant `E₂` cohomological spectral sequences

For a first-quadrant cohomological `E₂` spectral sequence (Mathlib's
`E₂CohomologicalSpectralSequenceNat`, pages indexed by `ℕ × ℕ` with
`r`-th page differentials of bidegree `(r, 1 - r)`), the differentials into
and out of position `(p, q)` vanish as soon as `r > max p (q + 1)`:
* out of `(p, q)`: the target would sit at `(p + r, q + 1 - r)` whose second
  coordinate is negative when `r > q + 1`, so no such target exists in
  `ℕ × ℕ` and the differential is zero by the complex shape;
* into `(p, q)`: the source would sit at `(p - r, q + r - 1)` whose first
  coordinate is negative when `r > p`.
Hence past page `p + q + 2` all differentials at `(p, q)` vanish, the page
objects stabilize, and we define `E∞^{p,q} := E_{p+q+2}^{p,q}` with
isomorphisms to all later pages.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

variable (C : Type*) [Category C] [Abelian C]

namespace SpectralSequence

variable (E : E₂CohomologicalSpectralSequenceNat C)

/-- Differentials out of `(p, q)` on page `r` vanish when `r > q + 1`:
the putative target `(p + r, q + 1 - r)` has negative second coordinate. -/
theorem d_out_eq_zero_of_lt (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hq : (q : ℤ) + 1 < r) (pq' : ℕ × ℕ) :
    (E.page r hr).d (p, q) pq' = 0 := by
  obtain ⟨p', q'⟩ := pq'
  refine (E.page r hr).shape _ _ ?_
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  rintro ⟨h1, h2⟩
  omega

/-- Differentials into `(p, q)` on page `r` vanish when `r > p`:
the putative source `(p - r, q + r - 1)` has negative first coordinate. -/
theorem d_in_eq_zero_of_lt (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hp : (p : ℤ) < r) (pq' : ℕ × ℕ) :
    (E.page r hr).d pq' (p, q) = 0 := by
  obtain ⟨p', q'⟩ := pq'
  refine (E.page r hr).shape _ _ ?_
  simp only [ComplexShape.spectralSequenceNat_rel_iff]
  rintro ⟨h1, h2⟩
  omega

/-- The page object identifies with its own homology whenever all adjacent
differentials vanish. -/
noncomputable def homologySelfIsoOfVanishing (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hin : ∀ pq', (E.page r hr).d pq' (p, q) = 0)
    (hout : ∀ pq', (E.page r hr).d (p, q) pq' = 0) :
    (E.page r hr).X (p, q) ≅ (E.page r hr).homology (p, q) := by
  classical
  set c := fun r : ℤ ↦ ComplexShape.spectralSequenceNat (⟨r, 1 - r⟩ : ℤ × ℤ) with hc
  set K := E.page r hr with hK
  set j : ℕ × ℕ := (p, q) with hj
  set i := (c r).prev j with hi
  set k := (c r).next j with hk
  have hf : (K.sc' i j k).f = 0 := by
    change K.d i j = 0
    exact hin i
  have hg : (K.sc' i j k).g = 0 := by
    change K.d j k = 0
    exact hout k
  haveI := ShortComplex.HasHomology.mk'
    (ShortComplex.HomologyData.ofZeros (K.sc' i j k) hf hg)
  have hH : (ShortComplex.HomologyData.ofZeros (K.sc' i j k) hf hg).left.H
      = K.X j := rfl
  rw [← hH]
  exact (((ShortComplex.HomologyData.ofZeros (K.sc' i j k) hf hg).left.homologyIso).symm.trans
    (K.homologyIsoSc' i j k rfl rfl).symm)

/-- Past stabilization, the page object identifies with its own homology:
both adjacent differentials are zero. -/
noncomputable def homologySelfIsoOfStabilized (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (E.page r hr).X (p, q) ≅ (E.page r hr).homology (p, q) :=
  E.homologySelfIsoOfVanishing C r hr p q
    (fun pq' => E.d_in_eq_zero_of_lt C r hr p q hp pq')
    (fun pq' => E.d_out_eq_zero_of_lt C r hr p q hq pq')

/-- One-step page stabilization at `(p, q)`: `E_r^{p,q} ≅ E_{r+1}^{p,q}`
when `r > max p (q + 1)`. -/
noncomputable def pageXIsoSuccOfStabilized (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (E.page r hr).X (p, q) ≅ (E.page (r + 1) (by lia)).X (p, q) :=
  (E.homologySelfIsoOfStabilized C r hr p q hp hq).trans
    (E.iso r (r + 1) (p, q) rfl hr)

/-- One-step page isomorphism from vanishing differentials. -/
noncomputable def pageXIsoSuccOfVanishing (r : ℤ) (hr : 2 ≤ r) (p q : ℕ)
    (hin : ∀ pq', (E.page r hr).d pq' (p, q) = 0)
    (hout : ∀ pq', (E.page r hr).d (p, q) pq' = 0) :
    (E.page r hr).X (p, q) ≅ (E.page (r + 1) (by lia)).X (p, q) :=
  (E.homologySelfIsoOfVanishing C r hr p q hin hout).trans
    (E.iso r (r + 1) (p, q) rfl hr)

/-- One-step stabilization with natural-number hypotheses: `E_R^{p,q} ≅ E_{R+1}^{p,q}`. -/
noncomputable def pageXIsoSuccNat (R : ℕ) (p q : ℕ) (hp : p < R) (hq : q + 1 < R)
    (hR : 2 ≤ R) :
    (E.page ((R : ℕ) : ℤ) (by exact_mod_cast hR)).X (p, q) ≅
      (E.page (((R : ℕ) : ℤ) + 1) (by omega)).X (p, q) :=
  E.pageXIsoSuccOfStabilized C _ (by exact_mod_cast hR) _ _
    (by exact_mod_cast hp) (by exact_mod_cast hq)

/-- Multi-step stabilization with natural-number indices: `E_R^{p,q} ≅ E_{R+k}^{p,q}`.
The induction is over `k : ℕ` so that all index arithmetic is definitional
(`R + 0 = R` and `R + (k + 1) = (R + k) + 1` hold by `rfl` for `ℕ`). -/
noncomputable def pageXIsoNatChain (R : ℕ) (p q : ℕ) (hp : p < R) (hq : q + 1 < R)
    (hR : 2 ≤ R) (k : ℕ) :
    (E.page ((R : ℕ) : ℤ) (by exact_mod_cast hR)).X (p, q) ≅
      (E.page ((((R + k : ℕ))) : ℤ) (by omega)).X (p, q) := by
  induction k with
  | zero => exact Iso.refl _
  | succ k ih =>
    exact ih.trans
      (E.pageXIsoSuccNat C (R + k) p q (by omega) (by omega) (by omega))

/-- `2 ≤ p + q + 2`, so page `p + q + 2` exists. -/
theorem two_le_cast_add_add_two (p q : ℕ) :
    (2 : ℤ) ≤ (((p + q + 2 : ℕ)) : ℤ) := by
  exact_mod_cast (by omega : 2 ≤ p + q + 2)

/-- The stable (`E∞`) object at `(p, q)`: the page object at `r = p + q + 2`,
past which all differentials into and out of `(p, q)` vanish. -/
noncomputable def Einf (p q : ℕ) : C :=
  (E.page (((p + q + 2 : ℕ)) : ℤ) (two_le_cast_add_add_two p q)).X (p, q)

/-- The stable object identifies with all later pages. -/
noncomputable def EinfIsoLater (p q : ℕ) (s : ℤ)
    (hs : ((((p + q + 2 : ℕ))) : ℤ) ≤ s) :
    E.Einf C p q ≅ (E.page s (by lia)).X (p, q) := by
  obtain ⟨n, hn⟩ := Classical.indefiniteDescription _ (Int.le.dest hs)
  subst hn
  exact E.pageXIsoNatChain C (p + q + 2) p q (by omega) (by omega) (by omega) n

end SpectralSequence

end CategoryTheory
