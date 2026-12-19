/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

namespace InformationTheory

open Set MeasureTheory
open scoped ENNReal

private lemma decoder_of_disjoint (A : ℕ → Set ℝ) (meas : ∀ i, MeasurableSet (A i))
    (unique : ∀ {i j y}, y ∈ A i → y ∈ A j → i = j) :
    ∃ dec : ℝ → ℕ, Measurable dec ∧ ∀ {y i}, y ∈ A i → dec y=i := by
  classical
  let dec := fun y => if h : ∃ i,y ∈ A i then h.choose else 0
  have read {y i} (h : y ∈ A i) : dec y=i := by
    have e : ∃ j,y ∈ A j := ⟨i,h⟩;dsimp only [dec];rw [dite_eq_left e];exact unique e.choose_spec h
  have fiber (i : ℕ) (ne : i≠0) : dec ⁻¹' {i}=A i := by
    ext y;change dec y=i ↔ y∈A i
    constructor
    · intro h;by_cases e : ∃ j,y∈A j
      · have v := e.choose_spec;rwa [← read v,h] at v
      · simp [dec,e] at h;exact (ne h.symm).elim
    · exact read
  have md : Measurable dec := by
    apply measurable_to_countable';intro i;by_cases z : i=0
    · subst i
      have e : dec ⁻¹' {0}=(⋃ j : {j : ℕ // j≠0}, A j.1)ᶜ := by
        ext y;change dec y=0 ↔ _;simp only [mem_compl_iff,mem_iUnion,not_exists,Subtype.forall]
        constructor
        · intro v j ne h;exact ne ((read h).symm.trans v)
        · intro h;by_contra ne;apply h (dec y) ne;rw [← fiber _ ne];rfl
      exact e.symm ▸ (MeasurableSet.iUnion fun j : {j : ℕ // j≠0} => meas j.1).compl
    · exact (fiber i z).symm ▸ meas i
  exact ⟨dec,md,@read⟩

/-- **Countably supported additive noise admits an infinite bounded zero-error code.**
For any positive amplitude bound $b$ and any countable set of possible real noise values,
there are distinct signals $c_i\in(0,b)$, one for each natural number, and one Borel decoder
returning $i$ from every $c_i+z$ in the corresponding translated support. Thus every finite
message set is available even in a single use, under peak squared cost at most $b^2$. For any
noise law concentrated on that set, decoding succeeds almost surely for every message.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.24(b), p. 467, asks for infinite capacity, including
an explicit scheme, for equiprobable noise values $-1,1$ under a positive power budget. The
countable-support extension, common bounded signal set, and measurable decoder are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem countable_noise_zero_error (S : Set ℝ) (hs : S.Countable) (b : ℝ) (hb : 0 < b) :
    ∃ (c : ℕ → ℝ) (decode : ℝ → ℕ), Function.Injective c ∧ Measurable decode ∧
      (∀ i, c i ∈ Ioo 0 b) ∧ (∀ i, ∀ z ∈ S, decode (c i + z) = i) ∧
      ∀ (μ : Measure ℝ), (∀ᵐ z ∂μ, z ∈ S) → ∀ i, ∀ᵐ z ∂μ, decode (c i + z) = i := by
  classical
  let r := fun i : ℕ => (1:ℝ)/((i:ℝ)+1)
  have rp i : 0<r i := by dsimp [r];positivity
  have r1 i : r i≤1 := by
    dsimp [r];apply (div_le_one (by positivity)).mpr;linarith [Nat.cast_nonneg (α := ℝ) i]
  have ri : Function.Injective r := by
    intro i j e;dsimp [r] at e
    have k := (div_eq_div_iff (by positivity : (i:ℝ)+1≠0) (by positivity : (j:ℝ)+1≠0)).mp e
    exact_mod_cast (by linarith : (i:ℝ)=(j:ℝ))
  let D := (fun z : ℝ × ℝ => z.2-z.1) '' (S ×ˢ S)
  let E := ⋃ i : ℕ, ⋃ j : ℕ, (fun v : ℝ => v/(r i-r j)) '' D
  have dc : D.Countable := (hs.prod hs).image _
  have ec : E.Countable := countable_iUnion fun i => countable_iUnion fun j => dc.image _
  have ex : ∃ t ∈ Ioo 0 b, t ∉ E := by
    by_contra! h;have z := measure_mono (μ := (volume : Measure ℝ)) (show Ioo 0 b ⊆ E from h)
    rw [ec.measure_zero _,Real.volume_Ioo,sub_zero] at z;exact (ENNReal.ofReal_pos.mpr hb).not_ge z
  obtain ⟨t,ht,ok⟩ := ex
  let c := fun i => t*r i
  have inj : Function.Injective c := fun i j e => ri ((mul_left_cancel₀ ht.1.ne') e)
  let A := fun i => (fun z => c i+z) '' S
  have meas i : MeasurableSet (A i) := (hs.image _).measurableSet
  have unique {i j y} (hi : y ∈ A i) (hj : y ∈ A j) : i=j := by
    by_contra ne
    obtain ⟨z,hz,rfl⟩ := hi;obtain ⟨w,hw,e⟩ := hj
    apply ok;apply mem_iUnion.mpr;refine ⟨i,mem_iUnion.mpr ⟨j,?_⟩⟩
    refine ⟨w-z,⟨(z,w),⟨hz,hw⟩,rfl⟩,?_⟩
    apply (div_eq_iff (sub_ne_zero.mpr (fun h => ne (ri h)))).mpr;dsimp [c] at e;linarith
  obtain ⟨dec,md,read⟩ := decoder_of_disjoint A meas @unique
  have all i z (hz : z ∈ S) : dec (c i+z)=i := read ⟨z,hz,rfl⟩
  exact ⟨c,dec,inj,md,fun i => ⟨mul_pos ht.1 (rp i),
    (mul_le_of_le_one_right ht.1.le (r1 i)).trans_lt ht.2⟩,
    all,fun μ h i => h.mono fun z hz => all i z hz⟩

end InformationTheory
