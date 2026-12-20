/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.GenFun

/-!
# T-duality of the compactified closed bosonic string spectrum

`WantedExt.Physics.closedStringOscillators` models the oscillator configurations, and
`WantedExt.Physics.closedStringOscillatorDegeneracy` gives their generating-function count.
`WantedExt.Physics.closedStringVectorOscillator` selects noncompact vector excitations.

## Main results

`WantedExt.Physics.compactifiedClosedString_tDuality` proves the oscillator counts,
label and oscillator-resolved spectrum equivalences, the sharp momentum–winding bound,
the enhanced vector states at the self-dual radius, and the tachyon mass.

The counting helpers are `WantedExt.Physics.Levels`, `WantedExt.Physics.level_le`,
`WantedExt.Physics.countEquiv`, and `WantedExt.Physics.oscillator_count`.
The low-level helpers are `WantedExt.Physics.zero_family_unique`,
`WantedExt.Physics.zeroOscillator`, `WantedExt.Physics.zero_unique`,
`WantedExt.Physics.zero_count`, `WantedExt.Physics.oneOscillator`,
`WantedExt.Physics.one_parts`, `WantedExt.Physics.one_family_ext`,
`WantedExt.Physics.degeneracy_zero`, and `WantedExt.Physics.degeneracy_one`.
The vector helpers are `WantedExt.Physics.one_injective`, `WantedExt.Physics.vector_one`,
`WantedExt.Physics.vector_classify`, `WantedExt.Physics.vectorEquiv`,
`WantedExt.Physics.vector_count`, `WantedExt.Physics.vector_left_count`, and
`WantedExt.Physics.vector_right_count`.
`WantedExt.Physics.sharp_bound` proves the bound by a squared difference, and
`WantedExt.Physics.self_dual` identifies the positive self-dual radius.

Source: D. Tong, *String Theory*, University of Cambridge Part III lecture notes, January 2009,
Sections 8.2–8.3, Eqs. (8.5)–(8.8), pp. 202–206, especially Section 8.2.3 for the massless vector
states, https://www.damtp.cam.ac.uk/user/tong/string/string.pdf. See also A. Giveon, M. Porrati
and E. Rabinovici, *Target space duality in string theory*, Physics Reports 244 (1994), 77–202,
doi:10.1016/0370-1573(94)90070-1. Tong gives (8.5)–(8.8) and the enhanced spin-one fields in §8.2.3.
The partition-model counts and the sharp momentum–winding bound with its equality condition are
additional targets here, not results quoted from those passages.
-/

public section

namespace WantedExt.Physics

/-- Fock states of 24 transverse bosonic oscillator families at total level `N`.
Each family is a partition of its level; no family can have level greater than `N`. -/
public abbrev closedStringOscillators (N : ℕ) : Type :=
  {p : (Fin 24 → Σ k : Fin (N + 1), Nat.Partition k.val) //
    ∑ i, (p i).1.val = N}

/-- Let p(k) count ordinary integer partitions of k. The single-sector degeneracy d(N) is the
coefficient of q^N in (∑_{k≥0}p(k)q^k)^24. -/
public noncomputable def closedStringOscillatorDegeneracy (N : ℕ) : ℕ :=
  (Nat.Partition.genFun (fun _ _ => (1 : ℕ)) ^ 24).coeff N

/-- A single level-one oscillator in a noncompact transverse direction. Families `0` through
`22` give the 23 physical polarizations of a massless vector in 25 dimensions; family `23`
is the compact direction. -/
public def closedStringVectorOscillator (N : ℕ) (p : closedStringOscillators N) : Prop :=
  ∃ i : Fin 23, ∀ j : Fin 24,
    (p.val j).2.parts = if j.val = i.val then {1} else 0


private abbrev Levels (N : ℕ) :=
  ↥((Finset.univ : Finset (Fin 24)).finsuppAntidiag N)

private lemma level_le (N : ℕ) (l : Levels N) (i : Fin 24) : l.val i ≤ N := by
  have h := (Finset.mem_finsuppAntidiag.mp l.property).1
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h

private noncomputable def countEquiv (N : ℕ) :
    closedStringOscillators N ≃ Σ l : Levels N, (i : Fin 24) → Nat.Partition (l.val i) where
  toFun p :=
    ⟨⟨Finsupp.equivFunOnFinite.symm (fun i => (p.val i).1.val), by
      apply Finset.mem_finsuppAntidiag.mpr
      exact ⟨by simpa using p.property, Finset.subset_univ _⟩⟩,
      fun i => (p.val i).2⟩
  invFun s := ⟨fun i => ⟨⟨s.1.val i, Nat.lt_succ_of_le (level_le N s.1 i)⟩, s.2 i⟩,
    (Finset.mem_finsuppAntidiag.mp s.1.property).1⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    rfl
  right_inv s := by
    apply Sigma.ext
    · apply Subtype.ext
      exact Finsupp.equivFunOnFinite_symm_coe s.1.val
    · rfl

private lemma oscillator_count (N : ℕ) :
    Nat.card (closedStringOscillators N) = closedStringOscillatorDegeneracy N := by
  classical
  rw [Nat.card_congr (countEquiv N), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card]
  unfold closedStringOscillatorDegeneracy
  rw [show (Nat.Partition.genFun (fun _ _ => (1 : ℕ))) ^ 24 =
    ∏ _ : Fin 24, Nat.Partition.genFun (fun _ _ => (1 : ℕ)) by simp]
  rw [PowerSeries.coeff_prod]
  simp only [Nat.Partition.coeff_genFun, Finsupp.prod, Finset.prod_const_one,
    Finset.sum_const, smul_eq_mul, mul_one]
  simpa [Levels] using (Finset.sum_coe_sort
    ((Finset.univ : Finset (Fin 24)).finsuppAntidiag N)
    (fun l => ∏ i : Fin 24, Fintype.card (Nat.Partition (l i))))

private lemma zero_family_unique (p q : Σ k : Fin 1, Nat.Partition k.val) : p = q := by
  rcases p with ⟨k, p⟩
  rcases q with ⟨l, q⟩
  have hk : k = 0 := Subsingleton.elim _ _
  have hl : l = 0 := Subsingleton.elim _ _
  subst k
  subst l
  change Nat.Partition 0 at p q
  have h : p = q := Subsingleton.elim _ _
  cases h
  rfl

private noncomputable def zeroOscillator : closedStringOscillators 0 :=
  ⟨fun _ => ⟨0, default⟩, by simp⟩

private lemma zero_unique (p : closedStringOscillators 0) : p = zeroOscillator := by
  apply Subtype.ext
  funext i
  exact zero_family_unique _ _

private lemma zero_count : Nat.card (closedStringOscillators 0) = 1 := by
  let : Unique (closedStringOscillators 0) := ⟨⟨zeroOscillator⟩, zero_unique⟩
  simp

private noncomputable def oneOscillator (i : Fin 24) : closedStringOscillators 1 :=
  ⟨fun j => ⟨⟨if j = i then 1 else 0, by split <;> omega⟩,
    Nat.Partition.indiscrete _⟩, by simp⟩

private lemma one_parts (i j : Fin 24) :
    ((oneOscillator i).val j).2.parts = if j = i then {1} else 0 := by
  by_cases h : j = i <;> simp [oneOscillator, h, Nat.Partition.indiscrete,
    Nat.Partition.ofSums]

private lemma one_family_ext (p q : Σ k : Fin 2, Nat.Partition k.val)
    (h : p.1.val = q.1.val) : p = q := by
  rcases p with ⟨⟨k, hk⟩, p⟩
  rcases q with ⟨⟨l, hl⟩, q⟩
  dsimp at h
  subst l
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> congr 1 <;> exact Subsingleton.elim _ _

private lemma degeneracy_zero : closedStringOscillatorDegeneracy 0 = 1 := by
  rw [← oscillator_count, zero_count]

private lemma degeneracy_one : closedStringOscillatorDegeneracy 1 = 24 := by
  classical
  unfold closedStringOscillatorDegeneracy
  rw [PowerSeries.coeff_one_pow]
  have h0 : (Nat.Partition.genFun (fun _ _ => (1 : ℕ))).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Nat.Partition.coeff_genFun, Finsupp.prod]
  simp [h0, Nat.Partition.coeff_genFun, Finsupp.prod]

private lemma one_injective : Function.Injective oneOscillator := by
  intro i j h
  have h := congrArg (fun p : closedStringOscillators 1 => (p.val i).1.val) h
  by_contra hij
  simp [oneOscillator, hij] at h

private lemma vector_one (i : Fin 23) :
    closedStringVectorOscillator 1 (oneOscillator ⟨i.val, by omega⟩) := by
  refine ⟨i, fun j => ?_⟩
  rw [one_parts]
  congr 1
  exact propext (Fin.ext_iff)

private lemma vector_classify (p : closedStringOscillators 1)
    (h : closedStringVectorOscillator 1 p) :
    ∃ i : Fin 23, p = oneOscillator ⟨i.val, by omega⟩ := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  apply Subtype.ext
  funext j
  apply one_family_ext
  have h := congrArg Multiset.sum (hi j)
  rw [Nat.Partition.parts_sum] at h
  simp only [oneOscillator, Fin.val_mk]
  simp only [Fin.ext_iff]
  by_cases hj : j.val = i.val <;>
    simpa only [hj, ite_true, ite_false, Multiset.sum_singleton, Multiset.sum_zero] using h

private noncomputable def vectorEquiv :
    Fin 23 ≃ {p : closedStringOscillators 1 // closedStringVectorOscillator 1 p} :=
  Equiv.ofBijective (fun i => ⟨oneOscillator ⟨i.val, by omega⟩, vector_one i⟩) (by
    constructor
    · intro i j h
      have h := one_injective (congrArg Subtype.val h)
      exact Fin.ext (congrArg (fun k : Fin 24 => k.val) h)
    · intro p
      obtain ⟨i, hi⟩ := vector_classify p.val p.property
      exact ⟨i, Subtype.ext hi.symm⟩)

private lemma vector_count :
    Nat.card {p : closedStringOscillators 1 // closedStringVectorOscillator 1 p} = 23 := by
  rw [← Nat.card_congr vectorEquiv]
  simp

private lemma vector_left_count :
    Nat.card {s : closedStringOscillators 1 × closedStringOscillators 0 //
      closedStringVectorOscillator 1 s.1} = 23 := by
  let : Unique (closedStringOscillators 0) := ⟨⟨zeroOscillator⟩, zero_unique⟩
  exact (Nat.card_congr ((Equiv.prodUnique (closedStringOscillators 1)
    (closedStringOscillators 0)).subtypeEquiv (fun _ => Iff.rfl))).trans vector_count

private lemma vector_right_count :
    Nat.card {s : closedStringOscillators 0 × closedStringOscillators 1 //
      closedStringVectorOscillator 1 s.2} = 23 := by
  exact (Nat.card_congr ((Equiv.prodComm (closedStringOscillators 0)
    (closedStringOscillators 1)).subtypeEquiv (fun _ => Iff.rfl))).trans vector_left_count

private lemma sharp_bound (α R x y : ℝ) (hα : 0 < α) (hR : 0 < R) :
    (2 * |x * y| / α ≤ (x / R) ^ 2 + (y * R / α) ^ 2) ∧
    ((x / R) ^ 2 + (y * R / α) ^ 2 = 2 * |x * y| / α ↔
      |x| * α = |y| * R ^ 2) := by
  have hα0 := ne_of_gt hα
  have hR0 := ne_of_gt hR
  have hid : (x / R) ^ 2 + (y * R / α) ^ 2 - 2 * |x * y| / α =
      (|x| / R - |y| * R / α) ^ 2 := by
    rw [abs_mul]
    field_simp
    ring_nf
    simp only [sq_abs]
    ring
  constructor
  · have h := sq_nonneg (|x| / R - |y| * R / α)
    linarith
  · rw [← sub_eq_zero, hid, sq_eq_zero_iff, sub_eq_zero]
    constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith only [h]

private lemma self_dual (α R : ℝ) (hα : 0 < α) (hR : 0 < R) :
    (α / R = R ↔ R = Real.sqrt α) ∧
    ((1 / R - R / α) ^ 2 = 0 ↔ R = Real.sqrt α) := by
  have hα0 := ne_of_gt hα
  have hR0 := ne_of_gt hR
  have hs := Real.sq_sqrt hα.le
  have hn := Real.sqrt_nonneg α
  have hiff : R ^ 2 = α ↔ R = Real.sqrt α := by
    constructor
    · intro h
      nlinarith
    · rintro rfl
      exact hs
  constructor
  · rw [div_eq_iff hR0]
    simpa only [pow_two, eq_comm] using hiff
  · rw [sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h
      apply hiff.mp
      field_simp at h
      nlinarith only [h]
    · intro h
      have hsq := hiff.mpr h
      field_simp
      nlinarith only [hsq]

/-- In the light-cone spectrum of the closed bosonic string in 26 dimensions, compactified on
one spatial circle of positive radius `R`, let `α' > 0` be the inverse string tension parameter.
A label `q = ((n, w), (N, Ñ))` has integer momentum and winding numbers, natural oscillator
levels, level matching `(N : ℤ) - (Ñ : ℤ) = n * w`, and 25-dimensional mass squared
`(n / R) ^ 2 + (w * R / α') ^ 2 + (2 / α') * (N + Ñ - 2)`, with all mass arithmetic in `ℝ`.
Its multiplicity is `d N * d Ñ`, where `d` counts 24-family oscillator states and is independent
of the radius.

Swapping momentum and winding is an involutive bijection of allowed labels at `R` and
`α' / R`, preserving the oscillator levels, multiplicities and mass squared. At each pair of
oscillator levels and each mass squared, the oscillator-resolved state spaces are equivalent,
so the spectra agree with multiplicities. The momentum-winding contribution is at least
`2 * |n * w| / α'`, with equality exactly when `|n| * α' = |w| * R ^ 2`.

The four labels `±(1, 1)` at levels `(1, 0)` and `±(1, -1)` at levels `(0, 1)` are allowed and
have mass squared `(1 / R - R / α') ^ 2`. Each has 24 oscillator states, including 23 noncompact
vector polarizations, and becomes massless exactly at the positive self-dual radius `√α'`.
The unexcited zero-momentum, zero-winding state has mass squared `-4 / α'` at both radii.
The vector predicate selects the 23 noncompact transverse families and excludes the compact
family.

Source: D. Tong, *String Theory*, University of Cambridge Part III lecture notes, January 2009,
Sections 8.2–8.3, Eqs. (8.5)–(8.8), pp. 202–206, especially Section 8.2.3 for the massless vector
states, https://www.damtp.cam.ac.uk/user/tong/string/string.pdf. See also A. Giveon, M. Porrati
and E. Rabinovici, *Target space duality in string theory*, Physics Reports 244 (1994), 77–202,
doi:10.1016/0370-1573(94)90070-1. Tong gives (8.5)–(8.8) and the enhanced spin-one fields in §8.2.3.
The partition-model counts and the sharp momentum–winding bound with its equality condition are
additional targets here, not results quoted from those passages. -/
public theorem compactifiedClosedString_tDuality
    (α' R : ℝ) (hα' : 0 < α') (hR : 0 < R) :
    let Label := (ℤ × ℤ) × (ℕ × ℕ)
    let matched : Label → Prop := fun q =>
      (q.2.1 : ℤ) - (q.2.2 : ℤ) = q.1.1 * q.1.2
    let massSq : ℝ → Label → ℝ := fun r q =>
      ((q.1.1 : ℝ) / r) ^ 2 + ((q.1.2 : ℝ) * r / α') ^ 2 +
        (2 / α') * ((q.2.1 : ℝ) + (q.2.2 : ℝ) - 2)
    let d := closedStringOscillatorDegeneracy
    let multiplicity : Label → ℕ := fun q => d q.2.1 * d q.2.2
    let swap : Label → Label := fun q => ((q.1.2, q.1.1), q.2)
    let enhanced : Label → Prop := fun q =>
      q = ((1, 1), (1, 0)) ∨ q = ((-1, -1), (1, 0)) ∨
      q = ((1, -1), (0, 1)) ∨ q = ((-1, 1), (0, 1))
    let vector : (q : Label) →
        closedStringOscillators q.2.1 × closedStringOscillators q.2.2 → Prop := fun q s =>
      (closedStringVectorOscillator q.2.1 s.1 ∧ q.2.2 = 0) ∨
      (q.2.1 = 0 ∧ closedStringVectorOscillator q.2.2 s.2)
    let spectrum : ℝ → ℕ → ℕ → ℝ → Type := fun r N Ñ m =>
      {s : (ℤ × ℤ) × (closedStringOscillators N × closedStringOscillators Ñ) //
        matched (s.1, (N, Ñ)) ∧ massSq r (s.1, (N, Ñ)) = m}
    (∀ N : ℕ, Nat.card (closedStringOscillators N) = d N) ∧
    d 0 = 1 ∧ d 1 = 24 ∧
    0 < α' / R ∧
    (∀ q : Label, swap (swap q) = q ∧ (swap q).2 = q.2 ∧
      (matched (swap q) ↔ matched q) ∧ multiplicity (swap q) = multiplicity q ∧
      massSq R q = massSq (α' / R) (swap q)) ∧
    (∃ e : {q : Label // 0 < R ∧ matched q} ≃
        {q : Label // 0 < α' / R ∧ matched q},
      ∀ q, (e q).val = swap q.val) ∧
    (∀ (N Ñ : ℕ) (m : ℝ), ∃ e : spectrum R N Ñ m ≃ spectrum (α' / R) N Ñ m,
      ∀ s, (e s).val.1 = (s.val.1.2, s.val.1.1) ∧ (e s).val.2 = s.val.2) ∧
    (∀ n w : ℤ,
      (2 * |((n * w : ℤ) : ℝ)| / α' ≤
        ((n : ℝ) / R) ^ 2 + ((w : ℝ) * R / α') ^ 2) ∧
      (((n : ℝ) / R) ^ 2 + ((w : ℝ) * R / α') ^ 2 =
        2 * |((n * w : ℤ) : ℝ)| / α' ↔ |(n : ℝ)| * α' = |(w : ℝ)| * R ^ 2)) ∧
    (∀ q : Label, enhanced q →
      matched q ∧ massSq R q = (1 / R - R / α') ^ 2 ∧
      multiplicity q = 24 ∧
      Nat.card {s : closedStringOscillators q.2.1 × closedStringOscillators q.2.2 //
        vector q s} = 23 ∧
      (massSq R q = 0 ↔ R = Real.sqrt α')) ∧
    (α' / R = R ↔ R = Real.sqrt α') ∧
    (matched ((0, 0), (0, 0)) ∧ multiplicity ((0, 0), (0, 0)) = 1 ∧
      massSq R ((0, 0), (0, 0)) = -4 / α' ∧
      massSq (α' / R) ((0, 0), (0, 0)) = -4 / α') := by
  extract_lets Label matched massSq d multiplicity swap enhanced vector spectrum
  have hα0 := ne_of_gt hα'
  have hR0 := ne_of_gt hR
  have hdual := div_pos hα' hR
  have hswap (q : Label) : massSq R q = massSq (α' / R) (swap q) := by
    dsimp [massSq, swap]
    field_simp
    ring
  have hmatched (q : Label) : matched (swap q) ↔ matched q := by
    dsimp [matched, swap]
    rw [mul_comm q.1.2 q.1.1]
  refine ⟨oscillator_count, degeneracy_zero, degeneracy_one, hdual, ?_, ?_, ?_,
    ?_, ?_, (self_dual α' R hα' hR).1, ?_⟩
  · intro q
    exact ⟨rfl, rfl, hmatched q, rfl, hswap q⟩
  · refine ⟨{
      toFun := fun q => ⟨swap q.val, hdual, (hmatched q.val).mpr q.property.2⟩
      invFun := fun q => ⟨swap q.val, hR, (hmatched q.val).mpr q.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => rfl⟩
  · intro N Ñ m
    refine ⟨{
      toFun := fun s => ⟨((s.val.1.2, s.val.1.1), s.val.2),
        (hmatched (s.val.1, (N, Ñ))).mpr s.property.1,
        (hswap (s.val.1, (N, Ñ))).symm.trans s.property.2⟩
      invFun := fun s => ⟨((s.val.1.2, s.val.1.1), s.val.2),
        (hmatched (s.val.1, (N, Ñ))).mpr s.property.1,
        (hswap ((s.val.1.2, s.val.1.1), (N, Ñ))).trans s.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }, fun _ => ⟨rfl, rfl⟩⟩
  · intro n w
    simpa only [Int.cast_mul] using sharp_bound α' R (n : ℝ) (w : ℝ) hα' hR
  · intro q hq
    have hm : matched q ∧ massSq R q = (1 / R - R / α') ^ 2 := by
      rcases hq with rfl | rfl | rfl | rfl <;>
        constructor <;> norm_num [matched, massSq] <;> field_simp <;> ring
    refine ⟨hm.1, hm.2, ?_, ?_, ?_⟩
    · rcases hq with rfl | rfl | rfl | rfl <;>
        norm_num [multiplicity, d, degeneracy_zero, degeneracy_one]
    · rcases hq with rfl | rfl | rfl | rfl
      · simpa [vector] using vector_left_count
      · simpa [vector] using vector_left_count
      · simpa [vector] using vector_right_count
      · simpa [vector] using vector_right_count
    · rw [hm.2]
      exact (self_dual α' R hα' hR).2
  · norm_num [matched, multiplicity, d, degeneracy_zero, massSq]
    field_simp
    ring

end WantedExt.Physics
