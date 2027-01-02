/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreTables
public import CSLibExt.Bioinformatics.Motifs.AccessibleScoreDefs

/-!
# Exact P-values decide accessibility in polynomial time

With strictly positive background probabilities and an oracle `f` for exact P-values, compare
the exact tails at `t + 1` and `t` by cross multiplication to decide accessibility. This
decider is polynomial-time whenever `f` is.

## References

* [H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position Weight
  Matrices*][touzet2007efficient]
-/

@[expose] public section

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.Fueled
open WantedExt.Biology.AccessibleScoreWanted

namespace Cslib.Bioinformatics.Motifs.PWM

theorem rep_natFst : Rep (fun q : ℕ × ℕ => (encodeNat q.1 : List Bool)) :=
  ⟨fun y => frameBits (field true false y), (polyField true false).comp isPolyTime_frameBits,
    fun q => by
      change frameBits (field true false (delimit (encodeNat q.1) ++ encodeNat q.2)) = _
      rw [field_delimit, frameBits_eq]; simp⟩

theorem rep_natSnd : Rep (fun q : ℕ × ℕ => (encodeNat q.2 : List Bool)) :=
  ⟨fun y => frameBits (field false true y), (polyField false true).comp isPolyTime_frameBits,
    fun q => by
      change frameBits (field false true (delimit (encodeNat q.1) ++ encodeNat q.2)) = _
      rw [field_delimit, frameBits_eq]; simp⟩

/-- The comparison of the two tails, by cross multiplication in bit strings.

Source: derived here. -/
def pvPost (p : (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
  (cmpBits (mulBits (encodeNat p.2.1) (encodeNat p.1.2))
    (mulBits (encodeNat p.1.1) (encodeNat p.2.2))).1

theorem pvPost_eq (r s : ℕ × ℕ) : pvPost (r, s) = decide (s.1 * r.2 < r.1 * s.2) := by
  simp only [pvPost, (cmpBits_spec _ _).1, bitsVal_mulBits, bitsVal_encodeNat]

theorem rep_pvPost : Rep pvPost := by
  have h1 : Rep (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (encodeNat p.2.1 : List Bool)) :=
    Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2)
      (g := fun q : ℕ × ℕ => (encodeNat q.1 : List Bool)) Rep.snd rep_natFst
  have h2 : Rep (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (encodeNat p.1.2 : List Bool)) :=
    Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1)
      (g := fun q : ℕ × ℕ => (encodeNat q.2 : List Bool)) Rep.fst rep_natSnd
  have h3 : Rep (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (encodeNat p.1.1 : List Bool)) :=
    Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1)
      (g := fun q : ℕ × ℕ => (encodeNat q.1 : List Bool)) Rep.fst rep_natFst
  have h4 : Rep (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (encodeNat p.2.2 : List Bool)) :=
    Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2)
      (g := fun q : ℕ × ℕ => (encodeNat q.2 : List Bool)) Rep.snd rep_natSnd
  have m1 : Rep (fun p : (ℕ × ℕ) × (ℕ × ℕ) => mulBits (encodeNat p.2.1) (encodeNat p.1.2)) :=
    Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((encodeNat p.2.1 : List Bool), (encodeNat p.1.2 : List Bool)))
      (g := fun u : List Bool × List Bool => mulBits u.1 u.2) (Rep.pair h1 h2) Rep.mulBits
  have m2 : Rep (fun p : (ℕ × ℕ) × (ℕ × ℕ) => mulBits (encodeNat p.1.1) (encodeNat p.2.2)) :=
    Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
        ((encodeNat p.1.1 : List Bool), (encodeNat p.2.2 : List Bool)))
      (g := fun u : List Bool × List Bool => mulBits u.1 u.2) (Rep.pair h3 h4) Rep.mulBits
  exact Rep.comp (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => (mulBits (encodeNat p.2.1) (encodeNat p.1.2),
      mulBits (encodeNat p.1.1) (encodeNat p.2.2)))
    (g := fun u : List Bool × List Bool => (cmpBits u.1 u.2).1) (Rep.pair m1 m2)
    (Rep.comp (f := fun u : List Bool × List Bool => cmpBits u.1 u.2)
      (g := fun v : Bool × Bool => v.1) Rep.cmpBits Rep.fst)

/-- The answer of the polynomial-time decider built from an oracle for exact P-values.

Source: derived here. -/
def pvAnswer (f : List Bool → ℕ × ℕ) (x : List Bool) : Bool :=
  tabValid x && pvPost (f (natTableToIntTable x), f (natTableToIntTable (natTableSucc x)))

theorem rep_pvAnswer {f : List Bool → ℕ × ℕ} (hf : IsPolyTime f) : Rep (pvAnswer f) := by
  have hr : Rep f := Rep.of_list hf
  have t0 : Rep natTableToIntTable := Rep.of_list isPolyTime_natTableToIntTable
  have t1 : Rep (fun x => natTableToIntTable (natTableSucc x)) :=
    Rep.of_list (isPolyTime_natTableSucc.comp isPolyTime_natTableToIntTable)
  exact Rep.band' rep_tabValid
    (Rep.comp (f := fun x => (f (natTableToIntTable x), f (natTableToIntTable (natTableSucc x))))
      (g := pvPost)
      (Rep.pair (Rep.comp (f := natTableToIntTable) (g := f) t0 hr)
        (Rep.comp (f := fun x => natTableToIntTable (natTableSucc x)) (g := f) t1 hr))
      rep_pvPost)

theorem accessibleViaPValue_eq (f : List Bool → ℕ × ℕ) (x : List Bool) :
    accessibleViaPValue f x = pvAnswer f x := by
  cases hd : decodeNatTable x with
  | none =>
    have hv : tabValid x = false := by
      by_contra h
      have := (tabValid_iff x).mp (by simpa using h)
      simp [hd] at this
    simp [accessibleViaPValue, pvAnswer, hd, hv]
  | some p =>
    obtain ⟨cols, t⟩ := p
    have hx := decodeNatTable_eq_some.mp hd
    subst hx
    have e : cols.map (fun c => ((c.1 : ℤ), (c.2 : ℤ))) = castCols cols := rfl
    have e2 : ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) := by push_cast; rfl
    simp only [accessibleViaPValue, pvAnswer, decodeNatTable_encode, tabValid_encode, e, e2,
      natTableToIntTable_encode, natTableSucc_encode, Bool.true_and]
    exact (pvPost_eq _ _).symm

/-- A polynomial-time oracle for exact P-values gives a polynomial-time decider.

Source: derived here. -/
theorem isPolyTime_accessibleViaPValue {f : List Bool → ℕ × ℕ} (hf : IsPolyTime f) :
    IsPolyTime (accessibleViaPValue f) := by
  have h : accessibleViaPValue f = pvAnswer f := funext (accessibleViaPValue_eq f)
  rw [h]
  exact (rep_pvAnswer hf).isPolyTime

theorem binaryBackground_pos {a d : ℕ} (ha : 0 < a) (had : a < d) (b : Bool) :
    0 < binaryBackground a d b := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (ha.trans had)
  cases b
  · have : (0 : ℝ) < ((d - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt had
    simpa [binaryBackground] using div_pos this hd
  · have : (0 : ℝ) < a := by exact_mod_cast ha
    simpa [binaryBackground] using div_pos this hd

/-- For an oracle that computes exact P-values under a two-letter background with positive
probabilities, comparing the tails at `t + 1` and `t` decides accessibility of nonnegative
two-letter tables.

Source: [H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices* (Theorem 1, the two-letter instances in the proof of Lemma 1, and the
reductions in the section "Complexity of the P-value problem")][touzet2007efficient]. -/
theorem accessibleViaPValue_exact {a d : ℕ} (ha : 0 < a) (had : a < d) {f : List Bool → ℕ × ℕ}
    (hf : ExactPValue a d f) (x : List Bool) :
    natAccessibleDec x = accessibleViaPValue f x := by
  cases hd : decodeNatTable x with
  | none => simp [natAccessibleDec, accessibleViaPValue, hd]
  | some p =>
    obtain ⟨cols, t⟩ := p
    have e : cols.map (fun c => ((c.1 : ℤ), (c.2 : ℤ))) = castCols cols := rfl
    obtain ⟨hr, hrv⟩ := hf (castCols cols) (t : ℤ)
    obtain ⟨hs, hsv⟩ := hf (castCols cols) ((t : ℤ) + 1)
    simp only [natAccessibleDec, accessibleViaPValue, hd, e]
    set r := f (encodeIntTable (castCols cols) (t : ℤ)) with hrdef
    set s := f (encodeIntTable (castCols cols) ((t : ℤ) + 1)) with hsdef
    have hq := binaryBackground_pos ha had
    have hacc := accessible_iff_pValue_drop (binaryBackground a d) hq
      (twoLetterMatrix (castCols cols)) (t : ℤ)
    rw [← hrv, ← hsv, accessible_castCols] at hacc
    have hr' : (0 : ℝ) < r.2 := by exact_mod_cast hr
    have hs' : (0 : ℝ) < s.2 := by exact_mod_cast hs
    rw [div_lt_div_iff₀ hs' hr'] at hacc
    have hnat : Accessible (twoLetterMatrix cols) t ↔ s.1 * r.2 < r.1 * s.2 := by
      rw [hacc]; exact_mod_cast Iff.rfl
    simp only [hnat]

end Cslib.Bioinformatics.Motifs.PWM
