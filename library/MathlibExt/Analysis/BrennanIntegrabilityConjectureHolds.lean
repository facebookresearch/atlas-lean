/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BrennanIntegrabilityDefs
import MathlibExt.Analysis.Complex.AreaTheoremTwoCoefficients
import MathlibExt.Analysis.Complex.CircleMeanSquare
import MathlibExt.Analysis.Complex.DiskAutomorphismBounds
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.KoebeQuarter
import MathlibExt.Analysis.Complex.LogOnBall
import MathlibExt.Analysis.Complex.SchwarzPick
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Brennan's conjecture

For every `p` with `4 / 3 < p < 4`, the derivative of every conformal map from an open, simply
connected `Omega ⊆ ℂ` with at least two distinct boundary points in the extended complex plane onto
the open unit disk is `p`-integrable over `Omega`.

## Main results

* `MathlibExt.Analysis.BrennanIntegrabilityWanted.conjecture_holds`: Brennan's conjecture.

## Proof

The inverse of the conformal map is an injective holomorphic function `f` on the unit disk, and the
change of variables turns the claim into finiteness of the area integral of `|f'| ^ (2 - p)` over
the disk.

*The range `2 < p < 4`.* This part follows §2 of the preprint of Binder, Ivrii, Prause and Smirnov,
specialised to the exponent `k = 1` and to `2 - p < 0`, where neither boundedness of `f` nor a
cut-off near the origin is needed. Steps 2 and 3 replace the index theorem used there.
Let `f` be holomorphic near the closed disk and injective in the open disk, and put
`W(z) = |f(z) - ξ| / (1 - |z|²)` and `G(z) = f(z) + (1 - |z|²) f'(z) / (2 z̄)` on the punctured
disk `0 < |z| < 1`. On the punctured disk, the critical points of `W` with `W > 0` are the
solutions of `G(z) = ξ`, and there `1 / W(z) = 2 |z| / |f'(z)|`.

1. For almost every `ξ` these critical points are nondegenerate, and the sign of the Jacobian of `G`
   separates saddles from local minima.
2. `W` has no positive local maximum, so the two regions where `W` exceeds the level of a saddle are
   joined above that level. A crossing argument in the plane then shows that the two descending
   directions are not joined at or below the level once the saddle is removed.
3. Linear independence of the differences of the minima reached from each saddle, together with
   Hall's theorem, gives an injection from the saddles to the positive local minima that decreases
   `W`.
4. The area formula with multiplicity turns this into the inequality
   `∫ (|z| / |f'|) ^ p det(DG) ≤ 0` over the disk.
5. For a given injective function `φ`, let `aₙ` be the Taylor coefficients of a holomorphic function
   `g` with `|g|² = |φ'| ^ (2 - p)`. Step 4 for the dilations `f(z) = φ(ρ z) / ρ` with `ρ < 1`
   becomes `∑ cₙ ρ²ⁿ |aₙ|² ≤ 0`, where `cₙ ≥ δ / (n + 1)` for some `δ > 0` and all large `n`.
   Letting `ρ → 1` gives `∑ |aₙ|² / (n + 1) < ∞`, which is the claim for `φ`.

*The range `4 / 3 < p < 2`.* Subtract an omitted value to get a nonvanishing injective function `ψ`.
Koebe's quarter theorem gives `|ψ(z)| ≤ 4 |ψ(0)| / (1 - |z|)²`. The area of the image of
`|z| < ρ` under a square root of `ψ` then shows that `|ψ|` is integrable against every positive
power of `1 - |z|`. The weighted inequality between the arithmetic and geometric means combines this
with the change of variables for `|ψ'|² / (1 + |ψ|) ^ (2 a)`, where `a > 1`.

For `p = 2` the integral over the disk is its area.

## References

The first proof of Brennan's conjecture appeared in OpenAI, manuscript of 24 September 2026 (not
read; unverified). For 2 < p < 4 this proof follows §2 of I. Binder, O. Ivrii, I. Prause and S.
Smirnov, arXiv:2610.23853; the range 4/3 < p < 2 is derived here. This proof makes no claim of
independence or priority.

* D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal Institute of
  Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The integrability of the
  derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2, 261–272,
  https://doi.org/10.1112/jlms/s2-18.2.261, and §7.3, p. 101.
-/

@[expose] public section

open Set Complex Metric Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)
open MathlibExt.Analysis.Complex.AreaTheoremTwoCoefficients
  (lintegral_image_eq_lintegral_norm_deriv_sq_mul)
open MathlibExt.Analysis.Complex.CircleMeanSquare MathlibExt.Analysis.Complex.SchwarzPick

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

/-! ### Crossing paths in the plane -/

/-- Quotients seen from a point off a segment avoid the slit. -/
private theorem div_mem_slitPlane {a b x : ℂ} (hb : b ≠ x) (hx : x ∉ segment ℝ b a) :
    (a - x) / (b - x) ∈ slitPlane := by
  by_contra h
  rw [mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at h
  obtain ⟨h1, h2⟩ := h
  set c : ℝ := -((a - x) / (b - x)).re with hc
  have hc0 : 0 ≤ c := by simpa [hc] using h1
  have hq : (a - x) / (b - x) = -(c : ℂ) := by
    apply Complex.ext
    · simp [hc]
    · simpa using h2
  have hb' : b - x ≠ 0 := sub_ne_zero.mpr hb
  rw [div_eq_iff hb'] at hq
  have h1c : (1 + c : ℝ) ≠ 0 := by positivity
  refine hx ⟨c / (1 + c), 1 / (1 + c), by positivity, by positivity, by field_simp; ring, ?_⟩
  have h1c' : (1 + c : ℂ) ≠ 0 := by exact_mod_cast h1c
  simp only [Complex.real_smul]
  push_cast
  field_simp
  linear_combination hq

/-- A continuous function on the line whose exponential is `1` is constant. -/
private theorem eq_of_exp_eq_one {u : ℝ → ℂ} (hu : Continuous u) (h : ∀ x, exp (u x) = 1)
    (x y : ℝ) : u x = u y := by
  have := Complex.isCoveringMap_exp.eq_of_comp_eq hu (continuous_const (y := u y))
    (by ext z; simp [h]) y rfl
  exact congrFun this x

/-- Two paths in the plane that join the opposite ends of two perpendicular crossing segments, each
avoiding the other path and the other segment, cannot exist. -/
private theorem no_crossing {p e : ℂ} (he : e ≠ 0) (γ : Path (p + e) (p - e))
    (σ : Path (p + I * e) (p - I * e)) (h1 : ∀ s t, γ s ≠ σ t)
    (h2 : ∀ s, γ s ∉ segment ℝ (p - I * e) (p + I * e))
    (h3 : ∀ t, σ t ∉ segment ℝ (p - e) (p + e)) : False := by
  have hg : ∀ s : ℝ, γ.extend s ∈ range γ := fun s => by
    rw [← γ.extend_range]; exact mem_range_self s
  have hs : ∀ s : ℝ, σ.extend s ∈ range σ := fun s => by
    rw [← σ.extend_range]; exact mem_range_self s
  have h1' : ∀ s t : ℝ, γ.extend s - σ.extend t ≠ 0 := fun s t => by
    obtain ⟨a, ha⟩ := hg s
    obtain ⟨b, hb⟩ := hs t
    rw [← ha, ← hb]; exact sub_ne_zero.mpr (h1 a b)
  have h2' : ∀ s : ℝ, γ.extend s ∉ segment ℝ (p - I * e) (p + I * e) := fun s => by
    obtain ⟨a, ha⟩ := hg s
    rw [← ha]; exact h2 a
  have h3' : ∀ s : ℝ, σ.extend s ∉ segment ℝ (p - e) (p + e) := fun s => by
    obtain ⟨a, ha⟩ := hs s
    rw [← ha]; exact h3 a
  have hF : Continuous fun x : ℝ × ℝ => γ.extend x.1 - σ.extend x.2 := by fun_prop
  obtain ⟨L, hL, hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show SimplyConnectedSpace _ from
      have := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace univ_nonempty
      inferInstance) isOpen_univ hF.continuousOn
    (by rintro ⟨x, -, hx⟩; exact h1' _ _ hx)
  rw [continuousOn_univ] at hL
  have hLe' : ∀ s t : ℝ, exp (L (s, t)) = γ.extend s - σ.extend t := fun s t =>
    hLe (mem_univ (s, t))
  have hR : ∀ t : ℝ, (p + e - σ.extend t) / (p - e - σ.extend t) ∈ slitPlane := fun t =>
    div_mem_slitPlane (fun h => h3' t (h ▸ left_mem_segment ℝ _ _)) (h3' t)
  have hS : ∀ s : ℝ, (p + I * e - γ.extend s) / (p - I * e - γ.extend s) ∈ slitPlane := fun t =>
    div_mem_slitPlane (fun h => h2' t (h ▸ left_mem_segment ℝ _ _)) (h2' t)
  have hD := eq_of_exp_eq_one
    (u := fun t => L (0, t) - L (1, t) - log ((p + e - σ.extend t) / (p - e - σ.extend t)))
    (by
      refine Continuous.sub (by fun_prop) (Continuous.clog ?_ hR)
      refine Continuous.div (by fun_prop) (by fun_prop) fun t h => ?_
      have := hR t; rw [h, div_zero] at this; exact zero_notMem_slitPlane this)
    (fun t => by
      have h0 := hR t
      rw [exp_sub, exp_sub, exp_log (slitPlane_ne_zero h0), hLe', hLe', γ.extend_zero, γ.extend_one]
      exact div_self (slitPlane_ne_zero h0)) 0 1
  have hE := eq_of_exp_eq_one
    (u := fun s => L (s, 0) - L (s, 1) - log ((p + I * e - γ.extend s) / (p - I * e - γ.extend s)))
    (by
      refine Continuous.sub (by fun_prop) (Continuous.clog ?_ hS)
      refine Continuous.div (by fun_prop) (by fun_prop) fun t h => ?_
      have := hS t; rw [h, div_zero] at this; exact zero_notMem_slitPlane this)
    (fun t => by
      have h0 := hS t
      rw [exp_sub, exp_sub, exp_log (slitPlane_ne_zero h0), hLe', hLe', σ.extend_zero, σ.extend_one,
        ← neg_sub (p + I * e), ← neg_sub (p - I * e), neg_div_neg_eq]
      exact div_self (slitPlane_ne_zero h0)) 0 1
  have q1 : (p + e - (p + I * e)) / (p - e - (p + I * e)) = I := by
    have : p - e - (p + I * e) ≠ 0 := by
      have : (p - e - (p + I * e)) = -(1 + I) * e := by ring
      rw [this]; refine mul_ne_zero (neg_ne_zero.mpr fun h => ?_) he
      simpa using congrArg re h
    rw [div_eq_iff this]; linear_combination e * I_sq
  have q2 : (p + e - (p - I * e)) / (p - e - (p - I * e)) = -I := by
    have : p - e - (p - I * e) ≠ 0 := by
      have : (p - e - (p - I * e)) = (-1 + I) * e := by ring
      rw [this]; refine mul_ne_zero (fun h => ?_) he
      simpa using congrArg re h
    rw [div_eq_iff this]; linear_combination e * I_sq
  have q3 : (p + I * e - (p + e)) / (p - I * e - (p + e)) = -I := by
    have : p - I * e - (p + e) ≠ 0 := by
      have : (p - I * e - (p + e)) = -(1 + I) * e := by ring
      rw [this]; refine mul_ne_zero (neg_ne_zero.mpr fun h => ?_) he
      simpa using congrArg re h
    rw [div_eq_iff this]; linear_combination (-e) * I_sq
  have q4 : (p + I * e - (p - e)) / (p - I * e - (p - e)) = I := by
    have : p - I * e - (p - e) ≠ 0 := by
      have : (p - I * e - (p - e)) = (1 - I) * e := by ring
      rw [this]; refine mul_ne_zero (fun h => ?_) he
      simpa using congrArg re h
    rw [div_eq_iff this]; linear_combination e * I_sq
  simp only [σ.extend_zero, σ.extend_one, γ.extend_zero, γ.extend_one, q1, q2, q3, q4, log_I,
    log_neg_I] at hD hE
  have h5 : (2 * Real.pi : ℂ) * I = 0 := by linear_combination hE - hD
  simp [Real.pi_ne_zero] at h5

/-! ### The elder rule -/

/-- Triangular counting: `n` differences of basis vectors of `ℝ ^ T`, separated successively by
invariant predicates, together with one basis vector, are independent. -/
private theorem card_lt_of_separated {α ι : Type*} (W : ι → ℝ)
    (a b : ι → α) (S : ι → α → Prop) (A : Finset ι) (T : Finset α) (hA : A.Nonempty)
    (ha : ∀ i ∈ A, a i ∈ T) (hb : ∀ i ∈ A, b i ∈ T)
    (h1 : ∀ i ∈ A, S i (a i)) (h2 : ∀ i ∈ A, ¬ S i (b i))
    (h3 : ∀ i ∈ A, ∀ j ∈ A, j ≠ i → W j ≤ W i → (S i (a j) ↔ S i (b j))) :
    A.card < T.card := by
  classical
  obtain ⟨i0, hi0⟩ := hA
  let v : Option A → (T → ℝ) := fun o => match o with
    | none => Pi.single ⟨a i0, ha i0 hi0⟩ 1
    | some i => Pi.single ⟨a i, ha i i.2⟩ 1 - Pi.single ⟨b i, hb i i.2⟩ 1
  have hsum : ∀ (t : T) , ∑ x : T, (Pi.single t (1 : ℝ) : T → ℝ) x = 1 := fun t => by simp
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hn : g none = 0 := by
      have := congrArg (fun u : T → ℝ => ∑ x, u x) hg
      simp only [Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Finset.sum_const_zero, Finset.sum_add_distrib] at this
      rw [Finset.sum_comm (s := Finset.univ (α := T))] at this
      simp only [← Finset.mul_sum] at this
      simpa only [v, Pi.sub_apply, Finset.sum_sub_distrib, hsum, sub_self, mul_zero,
        Finset.sum_const_zero, add_zero, mul_one] using this
    by_contra hne
    push Not at hne
    let B : Finset A := Finset.univ.filter fun i => g (some i) ≠ 0
    have hB : B.Nonempty := by
      obtain ⟨o, ho⟩ := hne
      cases o with
      | none => exact absurd hn ho
      | some i => exact ⟨i, by simp [B, ho]⟩
    obtain ⟨i, hi, hmax⟩ := B.exists_max_image (fun i => W i) hB
    have hi' : g (some i) ≠ 0 := by simpa [B] using hi
    have key := congrArg (fun u : T → ℝ => ∑ x : T, (if S i x then 1 else 0) * u x) hg
    have hs : ∀ t : T, ∑ x : T, (if S i x then (1 : ℝ) else 0) * (Pi.single t (1 : ℝ) : T → ℝ) x
        = if S i t then 1 else 0 := fun t => by
      rw [Finset.sum_eq_single t] <;> simp +contextual
    have hterm : ∀ j : A, ∑ x : T, (if S i x then (1 : ℝ) else 0) * (g (some j) * v (some j) x)
        = if j = i then g (some i) else 0 := fun j => by
      have : ∑ x : T, (if S i x then (1 : ℝ) else 0) * (g (some j) * v (some j) x) =
          g (some j) * ((if S i (a j) then 1 else 0) - (if S i (b j) then 1 else 0)) := by
        rw [← hs ⟨a j, ha j j.2⟩, ← hs ⟨b j, hb j j.2⟩, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [v, Pi.sub_apply]; ring
      rw [this]
      by_cases hji : j = i
      · subst hji; simp [h1 j j.2, h2 j j.2]
      · rw [ite_eq_right hji]
        by_cases hgj : g (some j) = 0
        · simp [hgj]
        · have hW : W j ≤ W i := hmax j (by simp [B, hgj])
          have := h3 i i.2 j j.2 (fun h => hji (Subtype.ext h)) hW
          simp [this]
    simp only [Fintype.sum_option, hn, zero_mul, zero_add, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] at key
    rw [Finset.sum_comm] at key
    simp only [hterm] at key
    simp [hi'] at key
  have := hv.fintype_card_le_finrank
  simp at this
  omega

/-- The elder rule: every finite family of separated points injects into the lower points. -/
private theorem exists_injection_of_separated {α ι : Type*} [Finite ι] (W : ι → ℝ)
    (V : α → ℝ) (P : α → Prop) (hP : ∀ x y, P x → P y → x = y)
    (a b : ι → α) (S : ι → α → Prop) (hVa : ∀ i, V (a i) < W i) (hVb : ∀ i, V (b i) < W i)
    (h1 : ∀ i, S i (a i)) (h2 : ∀ i, ¬ S i (b i))
    (h3 : ∀ i j, j ≠ i → W j ≤ W i → (S i (a j) ↔ S i (b j))) :
    ∃ φ : ι → α, Function.Injective φ ∧
      ∀ i, φ i ∈ range a ∪ range b ∧ V (φ i) < W i ∧ ¬ P (φ i) := by
  classical
  cases nonempty_fintype ι
  let T : Finset α := Finset.univ.image a ∪ Finset.univ.image b
  let t : ι → Finset α := fun i => T.filter fun x => V x < W i ∧ ¬ P x
  obtain ⟨φ, hφ, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro A
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    let U : Finset α := A.image a ∪ A.image b
    have hU := card_lt_of_separated W a b S A U hA
      (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem a hi))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem b hi))
      (fun i _ => h1 i) (fun i _ => h2 i) (fun i _ j _ => h3 i j)
    have hsub : U.filter (fun x => ¬ P x) ⊆ A.biUnion t := by
      intro x hx
      simp only [Finset.mem_filter, U, Finset.mem_union, Finset.mem_image] at hx
      simp only [Finset.mem_biUnion, t, T, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      rcases hx with ⟨⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩, hx⟩
      · exact ⟨i, hi, Or.inl ⟨i, rfl⟩, hVa i, hx⟩
      · exact ⟨i, hi, Or.inr ⟨i, rfl⟩, hVb i, hx⟩
    have hle : (U.filter P).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      hP x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have := Finset.card_filter_add_card_filter_not (s := U) P
    have := Finset.card_le_card hsub
    omega)
  refine ⟨φ, hφ, fun i => ?_⟩
  have := hφt i
  simp only [t, T, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and] at this
  exact ⟨this.1, this.2⟩

/-! ### The area formula with multiplicity -/

/-- The area formula with multiplicity, on a measurable set where the derivative is invertible. -/
private theorem lintegral_det_eq_lintegral_tsum {G : ℂ → ℂ} {G' : ℂ → ℂ →L[ℝ] ℂ} {A : Set ℂ}
    (hA : MeasurableSet A) (hG : ∀ z ∈ A, HasStrictFDerivAt G (G' z) z)
    (hdet : ∀ z ∈ A, (G' z).det ≠ 0) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z in A, ENNReal.ofReal |(G' z).det| * F z =
      ∫⁻ ξ, ∑' z : {z : ℂ | z ∈ A ∧ G z = ξ}, F z := by
  classical
  have hloc : ∀ z ∈ A, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ InjOn G U := fun z hz => by
    have h1 : HasStrictFDerivAt G
        ((G' z).toContinuousLinearEquivOfDetNeZero (hdet z hz) : ℂ →L[ℝ] ℂ) z := by
      simpa using hG z hz
    obtain ⟨U, hU, hinj⟩ : ∃ U ∈ nhds z, InjOn G U :=
      ⟨_, (h1.toOpenPartialHomeomorph G).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source,
        (h1.toOpenPartialHomeomorph G).injOn⟩
    obtain ⟨V, hVU, hV, hz⟩ := _root_.mem_nhds_iff.mp hU
    exact ⟨V, hV, hz, hinj.mono hVU⟩
  choose! U hUo hzU hUinj using hloc
  obtain ⟨T, hTA, hTc, hTU⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := A) (f := U) fun z hz => mem_nhdsWithin_of_mem_nhds ((hUo z hz).mem_nhds (hzU z hz))
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · have : A = ∅ := by simpa using hTU
    simp [this]
  obtain ⟨u, rfl⟩ := hTc.exists_eq_range hTne
  let B : ℕ → Set ℂ := fun n => A ∩ disjointed (fun n => U (u n)) n
  have hBm : ∀ n, MeasurableSet (B n) := fun n => hA.inter
    (MeasurableSet.disjointed (fun n => (hUo _ (hTA (mem_range_self n))).measurableSet) n)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij =>
    ((disjoint_disjointed _) hij).mono inter_subset_right inter_subset_right
  have hBA : A = ⋃ n, B n := by
    rw [← inter_iUnion, iUnion_disjointed]
    refine (inter_eq_left.mpr ?_).symm
    simpa [biUnion_range] using hTU
  have hBsub : ∀ n, B n ⊆ A := fun n => inter_subset_left
  have hBinj : ∀ n, InjOn G (B n) := fun n =>
    (hUinj _ (hTA (mem_range_self n))).mono (inter_subset_right.trans (disjointed_subset _ n))
  let F' : ℕ → ℂ → ℝ≥0∞ := fun n => Function.extend ((B n).domRestrict G) (fun z => F z) 0
  have hF'1 : ∀ n, ∀ z ∈ B n, F' n (G z) = F z := fun n z hz =>
    (injOn_iff_injective.mp (hBinj n)).extend_apply (fun z : B n => F z) 0 ⟨z, hz⟩
  have hF'2 : ∀ n, ∀ ξ ∉ G '' B n, F' n ξ = 0 := fun n ξ hξ =>
    Function.extend_apply' _ _ _ fun ⟨w, hw⟩ => hξ ⟨w, w.2, hw⟩
  have hd : ∀ n, ∀ z ∈ B n, HasFDerivWithinAt G (G' z) (B n) z := fun n z hz =>
    (hG z (hBsub n hz)).hasFDerivAt.hasFDerivWithinAt
  have hF'm : ∀ n, Measurable (F' n) := fun n =>
    (measurableEmbedding_of_fderivWithin (hBm n) (hd n) (hBinj n)).measurable_extend
      (hF.comp measurable_subtype_coe) measurable_zero
  have hn : ∀ n, ∫⁻ z in B n, ENNReal.ofReal |(G' z).det| * F z = ∫⁻ ξ, F' n ξ := fun n => by
    have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hBm n) (hd n) (hBinj n)
      (F' n)
    rw [setLIntegral_congr_fun (hBm n) (g := fun z => ENNReal.ofReal |(G' z).det| * F' n (G z))
      (fun z hz => by simp only [hF'1 n z hz]), ← h1,
      ← lintegral_indicator (measurable_image_of_fderivWithin (hBm n) (hd n) (hBinj n))]
    refine lintegral_congr fun ξ => ?_
    by_cases hξ : ξ ∈ G '' B n
    · rw [indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ, hF'2 n ξ hξ]
  have hfib : ∀ ξ, ∑' z : {z : ℂ | z ∈ A ∧ G z = ξ}, F z = ∑' n, F' n ξ := fun ξ => by
    have h1 : {z : ℂ | z ∈ A ∧ G z = ξ} = ⋃ n, {z : ℂ | z ∈ B n ∧ G z = ξ} := by
      ext z; rw [hBA]; simp
    have h2 : ∀ n, {z : ℂ | z ∈ B n ∧ G z = ξ} ⊆ B n := fun n z hz => hz.1
    rw [h1, tsum_iUnion fun i _ j _ hij => (hBd hij).mono (h2 i) (h2 j)]
    refine tsum_congr fun n => ?_
    by_cases hξ : ξ ∈ G '' B n
    · obtain ⟨z, hz, rfl⟩ := hξ
      have : {w : ℂ | w ∈ B n ∧ G w = G z} = {z} := by
        ext w
        exact ⟨fun h => hBinj n h.1 hz h.2, fun h => by
          rw [mem_singleton_iff.mp h]; exact ⟨hz, rfl⟩⟩
      rw [this, tsum_singleton, hF'1 n z hz]
    · have : {w : ℂ | w ∈ B n ∧ G w = ξ} = ∅ := by
        ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hξ ⟨w, h.1, h.2⟩
      rw [this, hF'2 n ξ hξ]; simp
  rw [lintegral_congr hfib, lintegral_tsum fun n => (hF'm n).aemeasurable, ← tsum_congr hn]
  conv_lhs => rw [hBA]
  exact lintegral_iUnion hBm hBd _

/-! ### Local analysis of the reciprocal potential -/

/-- The reciprocal potential `|f z - ξ| / (1 - |z|²)`. -/
private noncomputable def wt (f : ℂ → ℂ) (ξ z : ℂ) : ℝ := ‖f z - ξ‖ / (1 - ‖z‖ ^ 2)

private theorem one_sub_mul_one_sub (a z : ℂ) :
    (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) = ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 := by
  have h := schwarzPick_normSq_key z a
  simp only [Complex.normSq_eq_norm_sq, Complex.star_def] at h
  rw [h]
  ring

private theorem one_sub_conj_mul_self (a : ℂ) : 1 - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

private theorem one_sub_norm_sq_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z]

private theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 :=
  schwarzPick_denom_ne_zero hz ha

/-- The reciprocal potential has no positive local maximum. -/
private theorem not_isLocalMax_wt {f : ℂ → ℂ} {ξ y : ℂ}
    (hf : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ f z) (hy : ‖y‖ < 1) (h0 : f y ≠ ξ) :
    ¬ IsLocalMax (wt f ξ) y := by
  intro hmax
  have hs := one_sub_norm_sq_pos hy
  have hball : ∀ᶠ z : ℂ in 𝓝 y, ‖z‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hy
  let k : ℂ → ℂ := fun z => (f z - ξ) * ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) / (1 - conj y * z) ^ 2
  have hk : ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ k z := by
    filter_upwards [hf, hball] with z hz hz1
    exact ((hz.sub_const ξ).mul_const _).div (by fun_prop)
      (pow_ne_zero 2 (one_sub_conj_mul_ne_zero hy hz1))
  have hnorm : ∀ z, ‖k z‖ = ‖f z - ξ‖ * (1 - ‖y‖ ^ 2) / ‖1 - conj y * z‖ ^ 2 := fun z => by
    simp only [k, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hky : ‖k y‖ = wt f ξ y := by
    rw [hnorm, one_sub_conj_mul_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, wt]
    field_simp
  have hle : ∀ z, ‖z‖ < 1 → ‖k z‖ ≤ wt f ξ z := fun z hz => by
    rw [hnorm, wt, div_le_div_iff₀ (by
      have := one_sub_conj_mul_ne_zero hy hz; positivity) (one_sub_norm_sq_pos hz), mul_assoc,
      one_sub_mul_one_sub]
    nlinarith [norm_nonneg (f z - ξ), sq_nonneg ‖z - y‖,
      mul_nonneg (norm_nonneg (f z - ξ)) (sq_nonneg ‖z - y‖)]
  have hkmax : IsLocalMax (norm ∘ k) y := by
    filter_upwards [hmax, hball] with z hz hz1
    simp only [Function.comp, hky]
    exact (hle z hz1).trans hz
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hk hkmax
  have hne : ∀ᶠ z in 𝓝 y, f z ≠ ξ := hf.self_of_nhds.continuousAt.eventually_ne h0
  have hall : ∀ᶠ z in 𝓝[≠] y, k z = k y ∧ wt f ξ z ≤ wt f ξ y ∧ f z ≠ ξ ∧ ‖z‖ < 1 :=
    (hconst.and (hmax.and (hne.and hball))).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, ⟨h1, h2, h3, h4⟩, h5⟩ := (hall.and self_mem_nhdsWithin).exists
  have h6 : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h5)
  have h7 : 0 < ‖f z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h3)
  have h8 : ‖k z‖ < wt f ξ z := by
    rw [hnorm, wt, div_lt_div_iff₀ (by
      have := one_sub_conj_mul_ne_zero hy h4; positivity) (one_sub_norm_sq_pos h4), mul_assoc,
      one_sub_mul_one_sub]
    nlinarith [mul_pos h7 (pow_pos h6 2)]
  rw [h1, hky] at h8
  linarith

/-- A positive local minimum of the reciprocal potential is a critical point. -/
private theorem critical_of_isLocalMin_wt {f : ℂ → ℂ} {ξ y : ℂ} (hf : DifferentiableAt ℂ f y)
    (hy : ‖y‖ < 1) (h0 : f y ≠ ξ) (hmin : IsLocalMin (wt f ξ) y) :
    deriv f y * ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) + 2 * conj y * (f y - ξ) = 0 := by
  have hs := one_sub_norm_sq_pos hy
  set A : ℂ := deriv f y * ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) + 2 * conj y * (f y - ξ) with hA
  set u : ℂ := conj (conj (f y - ξ) * A) with hu
  have hline : HasDerivAt (fun r : ℝ => y + (r : ℂ) * u) u 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const u).const_add y
  have h1 : HasDerivAt (fun r : ℝ => f (y + (r : ℂ) * u) - ξ) (deriv f y * u) 0 := by
    have hf' : HasDerivAt f (deriv f y) (y + ((0 : ℝ) : ℂ) * u) := by simpa using hf.hasDerivAt
    exact (hf'.comp_of_eq (0 : ℝ) hline rfl).sub_const ξ
  have h2 := h1.norm_sq
  have h3 := (hline.norm_sq.const_sub 1).fun_pow 2
  have h4 := h2.fun_div h3 (by simp [hs.ne'])
  have h5 : IsLocalMin (fun r : ℝ => ‖f (y + (r : ℂ) * u) - ξ‖ ^ 2 /
      (1 - ‖y + (r : ℂ) * u‖ ^ 2) ^ 2) 0 := by
    have hc : Tendsto (fun r : ℝ => y + (r : ℂ) * u) (𝓝 0) (𝓝 y) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [hc.eventually hmin, hc.eventually
      (continuous_norm.continuousAt.eventually_lt continuousAt_const hy)] with r hr hr1
    have h6 : 0 ≤ wt f ξ y := div_nonneg (norm_nonneg _) hs.le
    have := pow_le_pow_left₀ h6 hr 2
    simpa [wt, div_pow] using this
  have h7 := h5.hasDerivAt_eq_zero h4
  simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.inner] at h7
  rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 (pow_ne_zero 2 hs.ne'))] at h7
  have h8 : ((conj (f y - ξ) * A) * u).re = 0 := by
    have e1 : ((conj (f y - ξ) * A) * u).re =
        ((1 - ‖y‖ ^ 2) * (conj (f y - ξ) * (deriv f y * u)).re +
          2 * ‖f y - ξ‖ ^ 2 * (conj y * u).re) := by
      have : (conj (f y - ξ) * A) * u =
          ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) * (conj (f y - ξ) * (deriv f y * u)) +
          ((2 * ‖f y - ξ‖ ^ 2 : ℝ) : ℂ) * (conj y * u) := by
        have e2 : ((‖f y - ξ‖ : ℂ)) ^ 2 = (f y - ξ) * conj (f y - ξ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
        rw [hA]; push_cast; rw [e2]; ring
      rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [e1]
    have h9 : (1 - ‖y‖ ^ 2) * (2 * ((1 - ‖y‖ ^ 2) * (conj (f y - ξ) * (deriv f y * u)).re +
        2 * ‖f y - ξ‖ ^ 2 * (conj y * u).re)) = 0 := by
      rw [← h7]
      simp only [mul_comm (deriv f y * u), mul_comm u]
      push_cast
      ring
    simpa [hs.ne'] using h9
  rw [hu, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at h8
  exact (mul_eq_zero.mp h8).resolve_left ((map_ne_zero _).mpr (sub_ne_zero.mpr h0))

/-- Second order Taylor limit. -/
private theorem tendsto_second_difference {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    Tendsto (fun h => (f (z + h) - f z - deriv f z * h) / h ^ 2) (𝓝[≠] 0)
      (𝓝 (deriv (deriv f) z / 2)) := by
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.eventually_nhds_iff.mp hf
  have hd : DifferentiableOn ℂ f U := fun w hw => (hU w hw).differentiableWithinAt
  set g := dslope f z with hgdef
  have hg : DifferentiableOn ℂ g U := (differentiableOn_dslope (hUo.mem_nhds hzU)).mpr hd
  have hg' : DifferentiableOn ℂ (deriv g) U := hg.deriv hUo
  have hfg : ∀ w, f w = f z + (w - z) * g w := fun w => by
    have := sub_smul_dslope f z w
    simp only [smul_eq_mul] at this
    rw [hgdef, this]; ring
  have hgz : g z = deriv f z := dslope_same f z
  have h1 : deriv f =ᶠ[𝓝 z] fun w => g w + (w - z) * deriv g w := by
    filter_upwards [hUo.mem_nhds hzU] with w hw
    have h2 : HasDerivAt (fun w => f z + (w - z) * g w) (1 * g w + (w - z) * deriv g w) w :=
      (((hasDerivAt_id' w).sub_const z).mul (hg.hasDerivAt (hUo.mem_nhds hw))).const_add (f z)
    rw [show f = fun w => f z + (w - z) * g w from funext hfg, h2.deriv, one_mul]
  have h2 : deriv (deriv f) z = 2 * deriv g z := by
    have h3 : HasDerivAt (fun w => g w + (w - z) * deriv g w)
        (deriv g z + (1 * deriv g z + (z - z) * deriv (deriv g) z)) z :=
      (hg.hasDerivAt (hUo.mem_nhds hzU)).add
        (((hasDerivAt_id' z).sub_const z).mul (hg'.hasDerivAt (hUo.mem_nhds hzU)))
    rw [h1.deriv_eq, h3.deriv]; ring
  have h4 := (hasDerivAt_iff_tendsto_slope_zero.mp (hg.hasDerivAt (hUo.mem_nhds hzU)))
  rw [h2, mul_div_cancel_left₀ _ (two_ne_zero)]
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : h ≠ 0 := hh
  rw [hfg (z + h), hgz.symm, smul_eq_mul]
  field_simp
  ring

/-- The normalized deviation of `f - ξ` from the comparison square along a line. -/
private noncomputable def dev (f : ℂ → ℂ) (ξ z u : ℂ) (r : ℝ) : ℂ :=
  ((f (z + r * u) - ξ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 /
    ((f z - ξ) * (1 - conj z * (z + r * u)) ^ 2) - 1) / (r : ℂ) ^ 2

private theorem tendsto_line (z u : ℂ) :
    Tendsto (fun r : ℝ => z + (r : ℂ) * u) (𝓝 0) (𝓝 z) := by
  have : Continuous fun r : ℝ => z + (r : ℂ) * u := by fun_prop
  simpa using this.tendsto 0

private theorem tendsto_dev {f : ℂ → ℂ} {ξ z u : ℂ} (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hz : ‖z‖ < 1) (h0 : f z ≠ ξ) (hu : u ≠ 0)
    (hcrit : deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * conj z * (f z - ξ) = 0) :
    Tendsto (dev f ξ z u) (𝓝[≠] 0) (𝓝 ((deriv (deriv f) z / 2 / (f z - ξ) -
      conj z ^ 2 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u ^ 2)) := by
  have hs : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (one_sub_norm_sq_pos hz).ne'
  have hf0 : f z - ξ ≠ 0 := sub_ne_zero.mpr h0
  have hh : Tendsto (fun r : ℝ => (r : ℂ) * u) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_line 0 u).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_ne_zero (by exact_mod_cast hr) hu
  have hQ := (tendsto_second_difference hf).comp hh
  have hD : Tendsto (fun r : ℝ => 1 - conj z * (z + (r : ℂ) * u)) (𝓝[≠] 0)
      (𝓝 ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← one_sub_conj_mul_self]
    exact (((tendsto_line z u).const_mul _).const_sub 1).mono_left nhdsWithin_le_nhds
  have hlim := (((hQ.const_mul (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2)).div_const (f z - ξ)).sub_const
    (conj z ^ 2)).const_mul (u ^ 2) |>.div (hD.pow 2) (pow_ne_zero 2 hs)
  have hcongr : (u ^ 2 * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * (deriv (deriv f) z / 2) / (f z - ξ) -
      conj z ^ 2) / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) = (deriv (deriv f) z / 2 / (f z - ξ) -
      conj z ^ 2 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u ^ 2 := by
    field_simp
  rw [← hcongr]
  refine hlim.congr' ?_
  have hball : ∀ᶠ r : ℝ in 𝓝[≠] 0, ‖z + (r : ℂ) * u‖ < 1 :=
    ((tendsto_line z u).norm.eventually_lt_const hz).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hball] with r hr hr1
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hDr : 1 - conj z * (z + (r : ℂ) * u) ≠ 0 := one_sub_conj_mul_ne_zero hz hr1
  have hDe : 1 - conj z * (z + (r : ℂ) * u) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) - conj z * (r * u) := by
    rw [← one_sub_conj_mul_self]; ring
  simp only [Function.comp, dev, Pi.div_apply]
  rw [div_sub_one (mul_ne_zero hf0 (pow_ne_zero 2 hDr)), div_div,
    div_eq_div_iff (pow_ne_zero 2 hDr) (by positivity)]
  have e1 : u ^ 2 * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 *
      ((f (z + r * u) - f z - deriv f z * (r * u)) / (r * u) ^ 2) / (f z - ξ) - conj z ^ 2) =
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * (f (z + r * u) - f z - deriv f z * (r * u)) -
        conj z ^ 2 * (f z - ξ) * (r * u) ^ 2) / (r ^ 2 * (f z - ξ)) := by
    field_simp
  rw [e1, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  have e2 : (f (z + r * u) - ξ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 -
      (f z - ξ) * (1 - conj z * (z + (r : ℂ) * u)) ^ 2 =
      ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 * (f (z + r * u) - f z - deriv f z * (r * u)) -
        conj z ^ 2 * (f z - ξ) * (r * u) ^ 2 := by
    rw [hDe]
    linear_combination ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (r * u) * hcrit
  rw [e2]
  ring

/-- Sign of the potential difference along a line, in terms of the deviation. -/
private theorem wt_mul_eq {f : ℂ → ℂ} {ξ z u : ℂ} {r : ℝ} (hz : ‖z‖ < 1) (h0 : f z ≠ ξ)
    (hu : ‖u‖ = 1) (hr : r ≠ 0) (hr1 : ‖z + r * u‖ < 1) :
    0 < 1 - r ^ 2 / ‖1 - conj z * (z + r * u)‖ ^ 2 ∧
    wt f ξ (z + r * u) * (1 - r ^ 2 / ‖1 - conj z * (z + r * u)‖ ^ 2) =
      wt f ξ z * ‖1 + (r : ℂ) ^ 2 * dev f ξ z u r‖ := by
  have hs := one_sub_norm_sq_pos hz
  have hs1 := one_sub_norm_sq_pos hr1
  have hD : 0 < ‖1 - conj z * (z + r * u)‖ := norm_pos_iff.mpr (one_sub_conj_mul_ne_zero hz hr1)
  have hid := one_sub_mul_one_sub z (z + r * u)
  rw [add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hid
  have e1 : 1 - r ^ 2 / ‖1 - conj z * (z + r * u)‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖z + r * u‖ ^ 2) / ‖1 - conj z * (z + r * u)‖ ^ 2 := by
    rw [hid]; field_simp
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  refine ⟨by rw [e1]; positivity, ?_⟩
  have e2 : 1 + (r : ℂ) ^ 2 * dev f ξ z u r = (f (z + r * u) - ξ) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 /
    ((f z - ξ) * (1 - conj z * (z + r * u)) ^ 2) := by
    rw [dev, mul_div_cancel₀ _ (pow_ne_zero 2 hr0)]; ring
  have hf0 : 0 < ‖f z - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
  rw [e1, e2, wt, wt]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  field_simp

private theorem tendsto_sign {f : ℂ → ℂ} {ξ z u : ℂ} (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hz : ‖z‖ < 1) (h0 : f z ≠ ξ) (hu : ‖u‖ = 1)
    (hcrit : deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * conj z * (f z - ξ) = 0) :
    Tendsto (fun r : ℝ => (‖1 + (r : ℂ) ^ 2 * dev f ξ z u r‖ ^ 2 -
      (1 - r ^ 2 / ‖1 - conj z * (z + r * u)‖ ^ 2) ^ 2) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (2 * ((deriv (deriv f) z / 2 / (f z - ξ) -
      conj z ^ 2 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u ^ 2).re + 2 / (1 - ‖z‖ ^ 2) ^ 2)) := by
  have hs := one_sub_norm_sq_pos hz
  have hc := tendsto_dev hf hz h0 (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)) hcrit
  set β := (deriv (deriv f) z / 2 / (f z - ξ) - conj z ^ 2 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) * u ^ 2
  have hD : Tendsto (fun r : ℝ => ‖1 - conj z * (z + (r : ℂ) * u)‖) (𝓝[≠] 0)
      (𝓝 (1 - ‖z‖ ^ 2)) := by
    have := (((tendsto_line z u).const_mul (conj z)).const_sub 1).norm
    rw [one_sub_conj_mul_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun r : ℝ => r ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDi := (hD.pow 2).inv₀ (pow_ne_zero 2 hs.ne')
  have hlim := (((((Complex.continuous_re.tendsto β).comp hc).const_mul 2).add
    (hr.mul (hc.norm.pow 2))).add (hDi.const_mul 2)).sub (hr.mul (hDi.pow 2))
  have hval : 2 * β.re + 0 * ‖β‖ ^ 2 + 2 * ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ - 0 * (((1 - ‖z‖ ^ 2) ^ 2)⁻¹) ^ 2 =
      2 * β.re + 2 / (1 - ‖z‖ ^ 2) ^ 2 := by ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := hr
  have e1 : ‖1 + (r : ℂ) ^ 2 * dev f ξ z u r‖ ^ 2 =
      1 + 2 * r ^ 2 * (dev f ξ z u r).re + r ^ 4 * ‖dev f ξ z u r‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, ← Complex.ofReal_pow, Complex.add_re,
      Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.one_re, Complex.one_im]
    ring
  simp only [Function.comp, e1, div_eq_mul_inv]
  field_simp
  ring

/-- At a nondegenerate saddle, the potential is smaller along one axis and larger along the
perpendicular one. -/
private theorem exists_saddle_direction {f : ℂ → ℂ} {ξ z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) (hz : ‖z‖ < 1) (h0 : f z ≠ ξ)
    (hd : deriv f z ≠ 0)
    (hcrit : deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * conj z * (f z - ξ) = 0)
    (hsad : 1 < ‖((‖z‖ ^ 2 : ℝ) : ℂ) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
      (z * (deriv (deriv f) z / deriv f z))‖) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ r : ℝ, r ≠ 0 → |r| ≤ 1 →
      (‖z + r * e‖ < 1 ∧ wt f ξ (z + r * e) < wt f ξ z) ∧
      (‖z + r * (I * e)‖ < 1 ∧ wt f ξ z < wt f ξ (z + r * (I * e))) := by
  have hs := one_sub_norm_sq_pos hz
  have hsC : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hf0 : f z - ξ ≠ 0 := sub_ne_zero.mpr h0
  have hW : 0 < wt f ξ z := div_pos (norm_pos_iff.mpr hf0) hs
  have hz0 : conj z ≠ 0 := fun h => by
    rw [h, mul_zero, zero_mul, add_zero] at hcrit
    exact mul_ne_zero hd hsC hcrit
  set β := deriv (deriv f) z / 2 / (f z - ξ) - conj z ^ 2 / ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 with hβ
  have hβn : 1 < ‖β‖ * (1 - ‖z‖ ^ 2) ^ 2 := by
    have e1 : β * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ^ 2 = -(conj z * (conj z + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (deriv (deriv f) z / deriv f z))) := by
      have e2 : f z - ξ = -(deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) / (2 * conj z) := by
        rw [eq_div_iff (by simpa using hz0)]; linear_combination hcrit
      rw [hβ, e2]
      field_simp
      ring
    have e3 : ((‖z‖ ^ 2 : ℝ) : ℂ) +
        ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (z * (deriv (deriv f) z / deriv f z)) =
        z * (conj z + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) z / deriv f z)) := by
      rw [mul_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring
    have e4 := congrArg norm e1
    rw [norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      Complex.norm_conj] at e4
    rw [e4, ← norm_mul, ← e3]
    exact hsad
  have hβ0 : 0 < ‖β‖ := by
    by_contra h
    have : ‖β‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [this, zero_mul] at hβn
    linarith
  have hβC : (‖β‖ : ℂ) ≠ 0 := by exact_mod_cast hβ0.ne'
  obtain ⟨u, hu'⟩ := IsAlgClosed.exists_pow_nat_eq (-(‖β‖ : ℂ) / β) two_pos
  have hu := hu'.symm
  have hu1 : ‖u‖ = 1 := by
    have : ‖u‖ ^ 2 = 1 := by
      rw [← norm_pow, ← hu, norm_div, norm_neg, Complex.norm_real, norm_norm, div_self hβ0.ne']
    nlinarith [norm_nonneg u]
  have hβu : β * u ^ 2 = -(‖β‖ : ℂ) := by
    rw [← hu, mul_div_cancel₀ _ (norm_pos_iff.mp hβ0)]
  have hIu : ‖I * u‖ = 1 := by rw [norm_mul, norm_I, one_mul, hu1]
  have hs1 := tendsto_sign hf hz h0 hu1 hcrit
  have hs2 := tendsto_sign hf hz h0 hIu hcrit
  rw [← hβ, hβu] at hs1
  rw [← hβ, show β * (I * u) ^ 2 = (‖β‖ : ℂ) by rw [mul_pow, I_sq]; linear_combination -hβu] at hs2
  have hneg : 2 * (-(‖β‖ : ℂ)).re + 2 / (1 - ‖z‖ ^ 2) ^ 2 < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    have : 1 / (1 - ‖z‖ ^ 2) ^ 2 < ‖β‖ := by rwa [div_lt_iff₀ (by positivity)]
    rw [show 2 / (1 - ‖z‖ ^ 2) ^ 2 = 2 * (1 / (1 - ‖z‖ ^ 2) ^ 2) by ring]
    linarith
  have hpos : 0 < 2 * ((‖β‖ : ℂ)).re + 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
    rw [Complex.ofReal_re]; positivity
  have hb1 : ∀ v : ℂ, ∀ᶠ r : ℝ in 𝓝[≠] 0, ‖z + (r : ℂ) * v‖ < 1 := fun v =>
    ((tendsto_line z v).norm.eventually_lt_const hz).filter_mono nhdsWithin_le_nhds
  have hall := ((hs1.eventually_lt_const hneg).and (hs2.eventually_const_lt hpos)).and
    ((hb1 u).and (hb1 (I * u)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨δ, hδ, hall⟩ := hall
  refine ⟨((δ / 2 : ℝ) : ℂ) * u, mul_ne_zero (by exact_mod_cast (half_pos hδ).ne')
    (norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)), fun r hr hr1 => ?_⟩
  have hr' : r * (δ / 2) ≠ 0 := mul_ne_zero hr (half_pos hδ).ne'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hall (y := r * (δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hδ)]
    nlinarith [abs_nonneg r]) hr'
  rw [show (r : ℂ) * (((δ / 2 : ℝ) : ℂ) * u) = ((r * (δ / 2) : ℝ) : ℂ) * u by push_cast; ring,
    show (r : ℂ) * (I * (((δ / 2 : ℝ) : ℂ) * u)) = ((r * (δ / 2) : ℝ) : ℂ) * (I * u) by
      push_cast; ring]
  have hrsq : 0 < (r * (δ / 2)) ^ 2 := by positivity
  refine ⟨⟨h3, ?_⟩, h4, ?_⟩
  · obtain ⟨k1, k2⟩ := wt_mul_eq hz h0 hu1 hr' h3
    rw [div_lt_iff₀ hrsq, zero_mul, sub_neg] at h1
    have h5 := lt_of_pow_lt_pow_left₀ 2 k1.le h1
    have h6 := mul_lt_mul_of_pos_left h5 hW
    rw [← k2] at h6
    exact lt_of_mul_lt_mul_right h6 k1.le
  · obtain ⟨k1, k2⟩ := wt_mul_eq hz h0 hIu hr' h4
    rw [lt_div_iff₀ hrsq, zero_mul, sub_pos] at h2
    have h5 := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2
    have h6 := mul_lt_mul_of_pos_left h5 hW
    rw [← k2] at h6
    exact lt_of_mul_lt_mul_right h6 k1.le

/-! ### The critical map -/

/-- The critical map: on the punctured disk `0 < ‖z‖ < 1` where `wt f ξ z > 0`, a point `z` is
critical for the potential with target `ξ` when `crit f z = ξ`. -/
private noncomputable def crit (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z - z * deriv f z / 2 + deriv f z / (2 * conj z)

/-- The real linear map `h ↦ a h + b h̄`. -/
private noncomputable def linConj (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • (ContinuousLinearMap.id ℝ ℂ) + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem linConj_det (a b : ℂ) : (linConj a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, linConj, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The real derivative of `crit` away from the origin. -/
private noncomputable def critDeriv (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  linConj (deriv f z / 2 - z * deriv (deriv f) z / 2 + deriv (deriv f) z / (2 * conj z))
    (-(deriv f z / (2 * conj z ^ 2)))

private theorem hasStrictFDerivAt_crit {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) :
    HasStrictFDerivAt (crit f) (critDeriv f z) z := by
  have ha : AnalyticAt ℂ f z := Complex.analyticAt_iff_eventually_differentiableAt.mpr hf
  have h1 := (ha.hasStrictDerivAt.hasStrictFDerivAt).restrictScalars ℝ
  have h2 := (ha.deriv.hasStrictDerivAt.hasStrictFDerivAt).restrictScalars ℝ
  have h3 : HasStrictFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) z :=
    hasStrictFDerivAt_id z
  have h4 : HasStrictFDerivAt (fun w : ℂ => conj w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasStrictFDerivAt
  have hz' : (2 * conj z) ≠ 0 := by simpa using hz
  have h5 : HasStrictFDerivAt (fun w : ℂ => (2 * conj w)⁻¹)
      ((-(2 * (2 * conj z) ^ 2)⁻¹ * 4) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    have h6 := ((hasStrictDerivAt_inv hz').hasStrictFDerivAt.restrictScalars ℝ).comp z
      (h4.const_mul 2)
    convert h6 using 1
    ext
    simp
    field_simp
    norm_num
  have h7 := ((h1.sub ((h3.mul h2).mul_const (2⁻¹))).add (h2.mul h5))
  have h8 : crit f = fun w => f w - w * deriv f w * 2⁻¹ + deriv f w * (2 * conj w)⁻¹ := by
    ext w; simp only [crit, div_eq_mul_inv]
  rw [h8]
  convert h7 using 1
  have hz'' : conj z ≠ 0 := by simpa using hz
  ext
  simp [critDeriv, linConj]
  field_simp
  ring

/-! ### Saddles and minima over one target -/

private theorem continuousOn_wt {f : ℂ → ℂ} (ξ : ℂ) (hc : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (wt f ξ) (ball 0 1) := by
  refine ContinuousOn.div ((hc.mono ball_subset_closedBall).sub continuousOn_const).norm
    (by fun_prop) fun z hz => ?_
  exact (one_sub_norm_sq_pos (mem_ball_zero_iff.mp hz)).ne'

private theorem isCompact_sublevel {f : ℂ → ℂ} {ξ : ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hξ : ∀ z, ‖z‖ = 1 → f z ≠ ξ) (c : ℝ) :
    IsCompact {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z ≤ c} := by
  have h1 : {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z ≤ c} =
      closedBall 0 1 ∩ (fun z => c * (1 - ‖z‖ ^ 2) - ‖f z - ξ‖) ⁻¹' Ici 0 := by
    ext z
    simp only [mem_ofPred_eq, mem_ball_zero_iff, mem_inter_iff, mem_closedBall_zero_iff,
      mem_preimage, mem_Ici, sub_nonneg]
    constructor
    · rintro ⟨h, h2⟩
      exact ⟨h.le, (div_le_iff₀ (one_sub_norm_sq_pos h)).mp h2⟩
    · rintro ⟨h, h2⟩
      have h3 : ‖z‖ < 1 := lt_of_le_of_ne h fun h4 => by
        rw [h4, one_pow, sub_self, mul_zero] at h2
        exact hξ z h4 (sub_eq_zero.mp (norm_le_zero_iff.mp h2))
      exact ⟨h3, (div_le_iff₀ (one_sub_norm_sq_pos h3)).mpr h2⟩
  rw [h1]
  exact (isCompact_closedBall 0 1).of_isClosed_subset
    (ContinuousOn.preimage_isClosed_of_isClosed (by fun_prop) isClosed_closedBall isClosed_Ici)
    inter_subset_left

private theorem isOpen_strictSublevel {f : ℂ → ℂ} (ξ : ℂ) (hc : ContinuousOn f (closedBall 0 1))
    (c : ℝ) : IsOpen {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z < c} :=
  (continuousOn_wt ξ hc).isOpen_inter_preimage isOpen_ball isOpen_Iio

private theorem isOpen_strictSuperlevel {f : ℂ → ℂ} (ξ : ℂ) (hc : ContinuousOn f (closedBall 0 1))
    (c : ℝ) : IsOpen {z | z ∈ ball (0 : ℂ) 1 ∧ c < wt f ξ z} :=
  (continuousOn_wt ξ hc).isOpen_inter_preimage isOpen_ball isOpen_Ioi

/-- When `ξ` avoids the boundary image `f(∂𝔻)`, every point of an open sublevel set is joined in
it to a local minimum. -/
private theorem exists_joinedIn_isLocalMin {f : ℂ → ℂ} {ξ p : ℂ} {c : ℝ}
    (hc : ContinuousOn f (closedBall 0 1)) (hξ : ∀ z, ‖z‖ = 1 → f z ≠ ξ) (hp : p ∈ ball (0 : ℂ) 1)
    (hpc : wt f ξ p < c) :
    ∃ m, JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z < c} p m ∧ IsLocalMin (wt f ξ) m := by
  set O := {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z < c} with hO
  have hOo : IsOpen O := isOpen_strictSublevel ξ hc c
  have hpO : p ∈ O := ⟨hp, hpc⟩
  have hK : IsOpen (pathComponentIn O p) := hOo.pathComponentIn p
  have hKc : IsOpen (O \ pathComponentIn O p) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxO, hx⟩
    refine mem_of_superset ((hOo.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxO))
      fun y hy => ⟨pathComponentIn_subset hy, fun hy' => hx ?_⟩
    exact JoinedIn.trans hy' (JoinedIn.symm hy)
  have hcomp : IsCompact ({z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z ≤ wt f ξ p} \
      (O \ pathComponentIn O p)) := (isCompact_sublevel hc hξ _).diff hKc
  obtain ⟨m, hm, hmin⟩ := hcomp.exists_isMinOn
    ⟨p, ⟨hp, le_rfl⟩, fun h => h.2 (mem_pathComponentIn_self hpO)⟩
    ((continuousOn_wt ξ hc).mono fun z hz => hz.1.1)
  have hmK : m ∈ pathComponentIn O p := by
    by_contra h
    exact hm.2 ⟨⟨hm.1.1, hm.1.2.trans_lt hpc⟩, h⟩
  refine ⟨m, hmK, ?_⟩
  filter_upwards [hK.mem_nhds hmK] with y hy
  rcases le_or_gt (wt f ξ y) (wt f ξ p) with h | h
  · exact hmin ⟨⟨(pathComponentIn_subset hy).1, h⟩, fun h' => h'.2 hy⟩
  · exact hm.1.2.trans h.le

/-- Every point of an open superlevel set of a nonnegative level is joined in it to points
arbitrarily near the unit circle. -/
private theorem exists_joinedIn_near_circle {f : ℂ → ℂ} {ξ p : ℂ} {c ρ : ℝ}
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) (hc0 : 0 ≤ c)
    (hρ : ρ < 1) (hp : p ∈ ball (0 : ℂ) 1) (hpc : c < wt f ξ p) :
    ∃ q, JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧ c < wt f ξ z} p q ∧ ρ < ‖q‖ := by
  have hc : ContinuousOn f (closedBall 0 1) := fun z hz =>
    (hd z hz).self_of_nhds.continuousAt.continuousWithinAt
  set O := {z | z ∈ ball (0 : ℂ) 1 ∧ c < wt f ξ z} with hO
  have hOo : IsOpen O := isOpen_strictSuperlevel ξ hc c
  have hpO : p ∈ O := ⟨hp, hpc⟩
  by_contra hcon
  push Not at hcon
  have hsub : closure (pathComponentIn O p) ⊆ closedBall 0 ρ :=
    closure_minimal (fun q hq => mem_closedBall_zero_iff.mpr (hcon q hq)) isClosed_closedBall
  have hcomp : IsCompact (closure (pathComponentIn O p)) :=
    (isCompact_closedBall 0 ρ).of_isClosed_subset isClosed_closure hsub
  have hsub' : closure (pathComponentIn O p) ⊆ ball 0 1 :=
    hsub.trans (closedBall_subset_ball hρ)
  obtain ⟨m, hm, hmax⟩ := hcomp.exists_isMaxOn
    ⟨p, subset_closure (mem_pathComponentIn_self hpO)⟩ ((continuousOn_wt ξ hc).mono hsub')
  have hmO : m ∈ O := ⟨hsub' hm,
    hpc.trans_le (hmax (subset_closure (mem_pathComponentIn_self hpO)))⟩
  have hmK : m ∈ pathComponentIn O p := by
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp hm _ (hOo.pathComponentIn m)
      (mem_pathComponentIn_self hmO)
    exact JoinedIn.trans hx' (JoinedIn.symm hx)
  have hloc : IsLocalMax (wt f ξ) m := by
    filter_upwards [(hOo.pathComponentIn p).mem_nhds hmK] with y hy
    exact hmax (subset_closure hy)
  refine not_isLocalMax_wt (hd m (ball_subset_closedBall hmO.1)) (mem_ball_zero_iff.mp hmO.1)
    (fun h => ?_) hloc
  have := hmO.2
  rw [wt, h, sub_self, norm_zero, zero_div] at this
  linarith

private theorem isPathConnected_annulus {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    IsPathConnected {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} := by
  have h1 : IsPathConnected (Ioo ρ 1 ×ˢ (univ : Set ℝ)) :=
    ((convex_Ioo ρ 1).prod convex_univ).isPathConnected ((nonempty_Ioo.mpr hρ).prod univ_nonempty)
  have h2 := h1.image (f := fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) (by fun_prop)
  convert h2 using 1
  ext z
  simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists]
  constructor
  · intro h
    exact ⟨‖z‖, arg z, h, Complex.norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨r, θ, h, rfl⟩
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hρ0.trans_lt h.1)]
    exact h

/-- Two points of an open superlevel set of a nonnegative level are joined in it. -/
private theorem joinedIn_superlevel {f : ℂ → ℂ} {ξ p q : ℂ} {c : ℝ}
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hξ : ∀ z, ‖z‖ = 1 → f z ≠ ξ) (hc0 : 0 ≤ c)
    (hp : p ∈ ball (0 : ℂ) 1) (hpc : c < wt f ξ p) (hq : q ∈ ball (0 : ℂ) 1) (hqc : c < wt f ξ q) :
    JoinedIn {z | z ∈ ball (0 : ℂ) 1 ∧ c < wt f ξ z} p q := by
  have hc : ContinuousOn f (closedBall 0 1) := fun z hz =>
    (hd z hz).self_of_nhds.continuousAt.continuousWithinAt
  obtain ⟨ρ, hρ0, hρ, hρc⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ z ∈ ball (0 : ℂ) 1, ρ < ‖z‖ → c < wt f ξ z := by
    rcases {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z ≤ c}.eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, one_pos, fun z hz _ => ?_⟩
      by_contra h1
      exact notMem_empty z (h ▸ (⟨hz, not_lt.mp h1⟩ :
        z ∈ {z | z ∈ ball (0 : ℂ) 1 ∧ wt f ξ z ≤ c}))
    · obtain ⟨m, hm, hmax⟩ := (isCompact_sublevel hc hξ c).exists_isMaxOn h
        continuous_norm.continuousOn
      refine ⟨‖m‖, norm_nonneg _, mem_ball_zero_iff.mp hm.1, fun z hz h1 => ?_⟩
      by_contra h2
      exact absurd (hmax ⟨hz, not_lt.mp h2⟩) (not_le.mpr h1)
  obtain ⟨p', hp', hpρ⟩ := exists_joinedIn_near_circle hd hc0 hρ hp hpc
  obtain ⟨q', hq', hqρ⟩ := exists_joinedIn_near_circle hd hc0 hρ hq hqc
  refine hp'.trans (JoinedIn.trans ?_ hq'.symm)
  refine ((isPathConnected_annulus hρ0 hρ).joinedIn p' ⟨hpρ, mem_ball_zero_iff.mp hp'.target_mem.1⟩
    q' ⟨hqρ, mem_ball_zero_iff.mp hq'.target_mem.1⟩).mono fun z hz => ?_
  exact ⟨mem_ball_zero_iff.mpr hz.2, hρc z (mem_ball_zero_iff.mpr hz.2) hz.1⟩

private theorem exists_of_mem_segment {p e x : ℂ} (hx : x ∈ segment ℝ (p - e) (p + e)) :
    ∃ r : ℝ, |r| ≤ 1 ∧ x = p + r * e := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨b - a, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have : (a : ℂ) + b = 1 := by exact_mod_cast hab
  simp only [Complex.real_smul]
  push_cast
  linear_combination p * this

/-- The two descending directions at a saddle are not joined below the saddle level once the saddle
is removed. -/
private theorem not_joinedIn_of_saddle {f : ℂ → ℂ} {ξ z e : ℂ}
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hξ : ∀ z, ‖z‖ = 1 → f z ≠ ξ) (he : e ≠ 0) (hz : z ∈ ball (0 : ℂ) 1)
    (h : ∀ r : ℝ, r ≠ 0 → |r| ≤ 1 →
      (‖z + r * e‖ < 1 ∧ wt f ξ (z + r * e) < wt f ξ z) ∧
      (‖z + r * (I * e)‖ < 1 ∧ wt f ξ z < wt f ξ (z + r * (I * e)))) :
    ¬ JoinedIn ({w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w ≤ wt f ξ z} \ {z}) (z + e) (z - e) := by
  rintro ⟨γ, hγ⟩
  have hc0 : 0 ≤ wt f ξ z :=
    div_nonneg (norm_nonneg _) (one_sub_norm_sq_pos (mem_ball_zero_iff.mp hz)).le
  have h1 := h 1 one_ne_zero (by simp)
  have h2 := h (-1) (by norm_num) (by simp)
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg] at h1 h2
  obtain ⟨σ, hσ⟩ := joinedIn_superlevel hd hξ hc0 (mem_ball_zero_iff.mpr h1.2.1) h1.2.2
    (mem_ball_zero_iff.mpr h2.2.1) h2.2.2
  refine no_crossing he γ σ (fun s t hst => ?_) (fun s hs => ?_) (fun t ht => ?_)
  · have := (hγ s).1.2
    rw [hst] at this
    exact absurd (hσ t).2 (not_lt.mpr this)
  · obtain ⟨r, hr, hr1⟩ := exists_of_mem_segment hs
    by_cases hr0 : r = 0
    · exact (hγ s).2 (by simp [hr1, hr0])
    · have := (hγ s).1.2
      rw [hr1] at this
      exact absurd (h r hr0 hr).2.2 (not_lt.mpr this)
  · obtain ⟨r, hr, hr1⟩ := exists_of_mem_segment ht
    have h3 := (hσ t).2
    by_cases hr0 : r = 0
    · rw [hr1, hr0] at h3; simp at h3
    · rw [hr1] at h3
      exact absurd (h r hr0 hr).1.2 (not_lt.mpr h3.le)

/-- The quantity whose comparison with `1` separates saddles from minima. -/
private noncomputable def disc (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖((‖z‖ ^ 2 : ℝ) : ℂ) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (z * (deriv (deriv f) z / deriv f z))‖

private theorem critical_of_crit_eq {f : ℂ → ℂ} {ξ z : ℂ} (hz0 : z ≠ 0) (h : crit f z = ξ) :
    deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * conj z * (f z - ξ) = 0 := by
  have hz' : conj z ≠ 0 := by simpa using hz0
  rw [← one_sub_conj_mul_self, ← h, crit]
  field_simp
  ring

private theorem crit_eq_of_critical {f : ℂ → ℂ} {ξ z : ℂ} (hz0 : z ≠ 0)
    (h : deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * conj z * (f z - ξ) = 0) : crit f z = ξ := by
  have hz' : conj z ≠ 0 := by simpa using hz0
  rw [← one_sub_conj_mul_self] at h
  rw [crit]
  field_simp
  linear_combination h

private theorem wt_of_critical {f : ℂ → ℂ} {ξ z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1)
    (h : deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) + 2 * conj z * (f z - ξ) = 0) :
    wt f ξ z = ‖deriv f z‖ / (2 * ‖z‖) := by
  have hs := one_sub_norm_sq_pos hz
  have h1 : 2 * conj z * (f z - ξ) = -(deriv f z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) := by
    linear_combination h
  have h2 := congrArg norm h1
  rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs, Complex.norm_ofNat] at h2
  have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  rw [wt, div_eq_div_iff hs.ne' (by positivity)]
  linarith

/-- Saddles over a target inject into minima over the same target with larger weight. -/
private theorem exists_saddle_injection {f : ℂ → ℂ} {ξ : ℂ}
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hinj : InjOn f (ball 0 1)) (hd0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hξ : ∀ z, ‖z‖ = 1 → f z ≠ ξ)
    (hgen : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → crit f z = ξ → disc f z ≠ 1)
    (A : Finset {z : ℂ | (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ 1 < disc f z) ∧ crit f z = ξ}) :
    ∃ φ : A → {z : ℂ | (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ disc f z < 1) ∧ crit f z = ξ},
      Function.Injective φ ∧ ∀ z : A, ‖(z : ℂ)‖ / ‖deriv f z‖ ≤ ‖(φ z : ℂ)‖ / ‖deriv f (φ z)‖ := by
  have hc : ContinuousOn f (closedBall 0 1) := fun z hz =>
    (hd z hz).self_of_nhds.continuousAt.continuousWithinAt
  have hcr : ∀ z : A, deriv f z * ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) +
      2 * conj (z : ℂ) * (f z - ξ) = 0 := fun z => critical_of_crit_eq z.1.2.1.2.1 z.1.2.2
  have hzb : ∀ z : A, (z : ℂ) ∈ ball (0 : ℂ) 1 := fun z => z.1.2.1.1
  have hfz : ∀ z : A, f z ≠ ξ := fun z h => by
    have h1 := hcr z
    rw [h, sub_self, mul_zero, add_zero] at h1
    exact mul_ne_zero (hd0 _ (hzb z)) (by
      exact_mod_cast (one_sub_norm_sq_pos (mem_ball_zero_iff.mp (hzb z))).ne') h1
  have hsad := fun z : A => exists_saddle_direction (hd z (ball_subset_closedBall (hzb z)))
    (mem_ball_zero_iff.mp (hzb z)) (hfz z) (hd0 _ (hzb z)) (hcr z) z.1.2.1.2.2
  choose e he0 he using hsad
  have hp : ∀ z : A, (z : ℂ) + e z ∈ ball (0 : ℂ) 1 ∧ wt f ξ (z + e z) < wt f ξ z := fun z => by
    have := (he z 1 one_ne_zero (by simp)).1
    simpa using this
  have hm : ∀ z : A, (z : ℂ) - e z ∈ ball (0 : ℂ) 1 ∧ wt f ξ (z - e z) < wt f ξ z := fun z => by
    have := (he z (-1) (by norm_num) (by simp)).1
    simpa [← sub_eq_add_neg] using this
  choose a ha hamin using fun z : A => exists_joinedIn_isLocalMin hc hξ (hp z).1 (hp z).2
  choose b hb hbmin using fun z : A => exists_joinedIn_isLocalMin hc hξ (hm z).1 (hm z).2
  have hsub : ∀ z z' : A, z' ≠ z → wt f ξ z' ≤ wt f ξ z →
      {w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w < wt f ξ z'} ∪ {(z' : ℂ)} ⊆
        {w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w ≤ wt f ξ z} \ {(z : ℂ)} := by
    rintro z z' hne hle w (hw | hw)
    · exact ⟨⟨hw.1, hw.2.le.trans hle⟩, fun h => absurd hle
        (not_le.mpr (by rw [mem_singleton_iff.mp h] at hw; exact hw.2))⟩
    · rw [mem_singleton_iff.mp hw]
      exact ⟨⟨hzb z', hle⟩, fun h => hne (Subtype.ext (Subtype.ext h))⟩
  have hsub0 : ∀ z : A, {w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w < wt f ξ z} ⊆
      {w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w ≤ wt f ξ z} \ {(z : ℂ)} := fun z w hw =>
    ⟨⟨hw.1, hw.2.le⟩, fun h => by
      rw [mem_singleton_iff.mp h] at hw; exact lt_irrefl _ hw.2⟩
  have hbridge : ∀ z : A, JoinedIn ({w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w < wt f ξ z} ∪ {(z : ℂ)})
      (z + e z) (z - e z) := fun z => by
    refine JoinedIn.symm (JoinedIn.of_segment_subset fun x hx => ?_)
    obtain ⟨r, hr, rfl⟩ := exists_of_mem_segment hx
    by_cases hr0 : r = 0
    · right; simp [hr0]
    · left; exact ⟨mem_ball_zero_iff.mpr (he z r hr0 hr).1.1, (he z r hr0 hr).1.2⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_injection_of_separated (fun z : A => wt f ξ z) (wt f ξ)
    (fun w => w ∈ ball (0 : ℂ) 1 ∧ f w = ξ) (fun x y hx hy => hinj hx.1 hy.1 (hx.2.trans hy.2.symm))
    a b (fun z w => JoinedIn ({w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w ≤ wt f ξ z} \ {(z : ℂ)})
      (z + e z) w)
    (fun z => (ha z).target_mem.2) (fun z => (hb z).target_mem.2)
    (fun z => (ha z).mono (hsub0 z))
    (fun z hj => not_joinedIn_of_saddle hd hξ (he0 z) (hzb z) (he z)
      (hj.trans ((hb z).mono (hsub0 z)).symm))
    (fun z z' hne hle => by
      have hj : JoinedIn ({w | w ∈ ball (0 : ℂ) 1 ∧ wt f ξ w ≤ wt f ξ z} \ {(z : ℂ)})
          (a z') (b z') :=
        ((((ha z').mono subset_union_left).symm.trans (hbridge z')).trans
          ((hb z').mono subset_union_left)).mono (hsub z z' hne hle)
      exact ⟨fun h => h.trans hj, fun h => h.trans hj.symm⟩)
  have hφmem : ∀ z : A, φ z ∈ ball (0 : ℂ) 1 ∧ IsLocalMin (wt f ξ) (φ z) := fun z => by
    rcases (hφ' z).1 with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [← hw]; exact ⟨(ha w).target_mem.1, hamin w⟩
    · rw [← hw]; exact ⟨(hb w).target_mem.1, hbmin w⟩
  have hφξ : ∀ z : A, f (φ z) ≠ ξ := fun z h => (hφ' z).2.2 ⟨(hφmem z).1, h⟩
  have hφc := fun z : A => critical_of_isLocalMin_wt
    (hd _ (ball_subset_closedBall (hφmem z).1)).self_of_nhds (mem_ball_zero_iff.mp (hφmem z).1)
    (hφξ z) (hφmem z).2
  have hφ0 : ∀ z : A, φ z ≠ 0 := fun z h => by
    have h1 := hφc z
    rw [h] at h1
    simp only [norm_zero, map_zero, mul_zero, zero_mul, add_zero] at h1
    refine hd0 0 (mem_ball_self one_pos) (by simpa using h1)
  have hφG : ∀ z : A, crit f (φ z) = ξ := fun z => crit_eq_of_critical (hφ0 z) (hφc z)
  have hφd : ∀ z : A, disc f (φ z) < 1 := fun z => by
    refine lt_of_le_of_ne (not_lt.mp fun h => ?_) (hgen _ (hφmem z).1 (hφ0 z) (hφG z))
    obtain ⟨v, hv0, hv⟩ := exists_saddle_direction (hd _ (ball_subset_closedBall (hφmem z).1))
      (mem_ball_zero_iff.mp (hφmem z).1) (hφξ z) (hd0 _ (hφmem z).1) (hφc z) h
    have hev := (tendsto_line (φ z) v).eventually (hφmem z).2
    obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.mp hev
    have h2 : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    have h3 := hev (y := min (δ / 2) 1) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos h2]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    exact absurd (hv _ h2.ne' (by rw [abs_of_pos h2]; exact min_le_right _ _)).1.2 (not_lt.mpr h3)
  refine ⟨fun z => ⟨φ z, ⟨(hφmem z).1, hφ0 z, hφd z⟩, hφG z⟩,
    fun x y h => hφ (congrArg Subtype.val h), fun z => ?_⟩
  have h1 := (hφ' z).2.1
  rw [wt_of_critical (hφ0 z) (mem_ball_zero_iff.mp (hφmem z).1) (hφc z),
    wt_of_critical z.1.2.1.2.1 (mem_ball_zero_iff.mp (hzb z)) (hcr z)] at h1
  have p1 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.1.2.1.2.1
  have p2 : 0 < ‖φ z‖ := norm_pos_iff.mpr (hφ0 z)
  have p3 : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hd0 _ (hzb z))
  have p4 : 0 < ‖deriv f (φ z)‖ := norm_pos_iff.mpr (hd0 _ (hφmem z).1)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  rw [div_le_div_iff₀ p3 p4]
  nlinarith

/-- Saddles over a generic target contribute no more than minima. -/
private theorem tsum_saddle_le {f : ℂ → ℂ} {ξ : ℂ} {p : ℝ} (hp : 0 ≤ p)
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hinj : InjOn f (ball 0 1)) (hd0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hξ : ∀ z, ‖z‖ = 1 → f z ≠ ξ)
    (hgen : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → crit f z = ξ → disc f z ≠ 1) :
    ∑' z : {z : ℂ | (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ 1 < disc f z) ∧ crit f z = ξ},
        ENNReal.ofReal ((‖(z : ℂ)‖ / ‖deriv f z‖) ^ p) ≤
      ∑' z : {z : ℂ | (z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ disc f z < 1) ∧ crit f z = ξ},
        ENNReal.ofReal ((‖(z : ℂ)‖ / ‖deriv f z‖) ^ p) := by
  refine CompleteLattice.summable.tsum_le_of_sum_le fun A => ?_
  obtain ⟨φ, hφ, hle⟩ := exists_saddle_injection hd hinj hd0 hξ hgen A
  rw [← Finset.sum_coe_sort A]
  calc ∑ z : A, ENNReal.ofReal ((‖(z : ℂ)‖ / ‖deriv f z‖) ^ p)
      ≤ ∑ z : A, ENNReal.ofReal ((‖(φ z : ℂ)‖ / ‖deriv f (φ z)‖) ^ p) :=
        Finset.sum_le_sum fun z _ => ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (by positivity) (hle z) hp)
    _ = ∑' z : A, ENNReal.ofReal ((‖(φ z : ℂ)‖ / ‖deriv f (φ z)‖) ^ p) := (tsum_fintype _).symm
    _ ≤ _ := tsum_comp_le_tsum_of_injective hφ
        (fun z => ENNReal.ofReal ((‖(z : ℂ)‖ / ‖deriv f z‖) ^ p))

/-! ### The signed area inequality -/

private theorem critDeriv_det {f : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (hd : deriv f z ≠ 0) :
    (critDeriv f z).det = ‖deriv f z‖ ^ 2 / (4 * ‖z‖ ^ 4) * (disc f z ^ 2 - 1) := by
  have hz' : conj z ≠ 0 := by simpa using hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have e1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : deriv f z / 2 - z * deriv (deriv f) z / 2 + deriv (deriv f) z / (2 * conj z) =
      deriv f z / (2 * (z * conj z)) * (((‖z‖ ^ 2 : ℝ) : ℂ) + ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (z * (deriv (deriv f) z / deriv f z))) := by
    rw [Complex.ofReal_sub, e1, Complex.ofReal_one]
    field_simp
    ring
  rw [critDeriv, linConj_det, h1, norm_neg]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_ofNat]
  rw [disc]
  field_simp
  ring

private theorem continuousOn_disc {f : ℂ → ℂ}
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hd0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) : ContinuousOn (disc f) (ball 0 1) := by
  have h1 : DifferentiableOn ℂ f (ball 0 1) := fun z hz =>
    (hd z (ball_subset_closedBall hz)).self_of_nhds.differentiableWithinAt
  have h2 := h1.deriv isOpen_ball
  have h3 := (h2.deriv isOpen_ball).continuousOn
  have h4 := h2.continuousOn
  have h5 : ContinuousOn (fun z => deriv (deriv f) z / deriv f z) (ball 0 1) := h3.div h4 hd0
  unfold disc
  fun_prop

private theorem isOpen_disc_mem {f : ℂ → ℂ} (hcd : ContinuousOn (disc f) (ball 0 1)) {t : Set ℝ}
    (ht : IsOpen t) : IsOpen {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ disc f z ∈ t} := by
  have hU : IsOpen (ball (0 : ℂ) 1 ∩ {0}ᶜ) := isOpen_ball.inter isOpen_compl_singleton
  convert (hcd.mono inter_subset_left).isOpen_inter_preimage hU ht using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage,
    and_assoc]

private theorem measurableSet_one_lt_disc {f : ℂ → ℂ} (hcd : ContinuousOn (disc f) (ball 0 1)) :
    MeasurableSet {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ 1 < disc f z} :=
  (isOpen_disc_mem hcd isOpen_Ioi).measurableSet

private theorem measurableSet_disc_lt_one {f : ℂ → ℂ} (hcd : ContinuousOn (disc f) (ball 0 1)) :
    MeasurableSet {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ disc f z < 1} :=
  (isOpen_disc_mem hcd isOpen_Iio).measurableSet

/-- The signed area inequality: the positive part of the weighted Jacobian of the critical map has
integral at most that of the negative part. -/
private theorem lintegral_saddle_le {f : ℂ → ℂ} {p : ℝ} (hp : 0 ≤ p)
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hinj : InjOn f (ball 0 1)) (hd0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0) :
    ∫⁻ z in {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ 1 < disc f z},
        ENNReal.ofReal |(critDeriv f z).det| * ENNReal.ofReal ((‖z‖ / ‖deriv f z‖) ^ p) ≤
      ∫⁻ z in {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ disc f z < 1},
        ENNReal.ofReal |(critDeriv f z).det| * ENNReal.ofReal ((‖z‖ / ‖deriv f z‖) ^ p) := by
  have hball : ∀ z ∈ ball (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := fun z hz =>
    hd z (ball_subset_closedBall hz)
  have hcd := continuousOn_disc hd hd0
  have hS1 := measurableSet_one_lt_disc hcd
  have hS2 := measurableSet_disc_lt_one hcd
  have hF : Measurable fun z : ℂ => ENNReal.ofReal ((‖z‖ / ‖deriv f z‖) ^ p) := by
    have := measurable_deriv f
    fun_prop
  have hdet : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → disc f z ≠ 1 → (critDeriv f z).det ≠ 0 :=
    fun z hz hz0 h1 => by
      rw [critDeriv_det hz0 (hd0 z hz)]
      have h2 : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hd0 z hz)
      have h3 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      refine mul_ne_zero (by positivity) fun h4 => h1 ?_
      have h5 : 0 ≤ disc f z := norm_nonneg _
      nlinarith
  rw [lintegral_det_eq_lintegral_tsum hS1
      (fun z hz => hasStrictFDerivAt_crit hz.2.1 (hball z hz.1))
      (fun z hz => hdet z hz.1 hz.2.1 (ne_of_gt hz.2.2)) hF,
    lintegral_det_eq_lintegral_tsum hS2
      (fun z hz => hasStrictFDerivAt_crit hz.2.1 (hball z hz.1))
      (fun z hz => hdet z hz.1 hz.2.1 (ne_of_lt hz.2.2)) hF]
  have hN1 : volume (f '' sphere 0 1) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => ((hd z (sphere_subset_closedBall hz)).self_of_nhds.restrictScalars
        ℝ).differentiableWithinAt) (Measure.addHaar_sphere _ _ _)
  have hN2 : volume (crit f '' {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0 ∧ disc f z = 1}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := critDeriv f)
      (fun z hz => (hasStrictFDerivAt_crit hz.2.1 (hball z hz.1)).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => by rw [critDeriv_det hz.2.1 (hd0 z hz.1), hz.2.2]; ring)
  refine lintegral_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN1, measure_eq_zero_iff_ae_notMem.mp hN2]
    with ξ h1 h2
  exact tsum_saddle_le hp hd hinj hd0
    (fun z hz h => h1 ⟨z, mem_sphere_zero_iff_norm.mpr hz, h⟩)
    (fun z hz hz0 h h3 => h2 ⟨z, ⟨hz, hz0, h3⟩, h⟩)

/-- The weighted area inequality for a function that is holomorphic near the closed disc and
injective in the disc. -/
private theorem lintegral_disc_le {f : ℂ → ℂ} {p : ℝ} (hp : 0 ≤ p)
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w)
    (hinj : InjOn f (ball 0 1)) (hd0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hfin : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ (p - 4) * ‖deriv f z‖ ^ (2 - p)) ≠ ∞) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ (p - 4) * ‖deriv f z‖ ^ (2 - p) * disc f z ^ 2) ≤
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ (p - 4) * ‖deriv f z‖ ^ (2 - p)) := by
  have hcd := continuousOn_disc hd hd0
  set u : ℂ → ℝ := fun z => ‖z‖ ^ (p - 4) * ‖deriv f z‖ ^ (2 - p) with hu
  have hu0 : ∀ z, 0 ≤ u z := fun z => by positivity
  have hum : Measurable u := by have := measurable_deriv f; fun_prop
  have hdm : AEMeasurable (disc f) (volume.restrict (ball 0 1)) :=
    hcd.aemeasurable measurableSet_ball
  have hS1 := measurableSet_one_lt_disc hcd
  have hS2 := measurableSet_disc_lt_one hcd
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      ENNReal.ofReal |(critDeriv f z).det| * ENNReal.ofReal ((‖z‖ / ‖deriv f z‖) ^ p) =
        ENNReal.ofReal 4⁻¹ * ENNReal.ofReal |u z * disc f z ^ 2 - u z| := fun z hz hz0 => by
    have h2 : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hd0 z hz)
    have h3 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by norm_num),
      critDeriv_det hz0 (hd0 z hz), abs_mul, abs_of_pos (by positivity : 0 <
        ‖deriv f z‖ ^ 2 / (4 * ‖z‖ ^ 4)), show u z * disc f z ^ 2 - u z =
        u z * (disc f z ^ 2 - 1) by ring, abs_mul, abs_of_nonneg (hu0 z)]
    congr 1
    have e1 : ‖z‖ ^ (p - 4) = ‖z‖ ^ p / ‖z‖ ^ 4 := by
      rw [Real.rpow_sub h3]; norm_cast
    have e2 : ‖deriv f z‖ ^ (2 - p) = ‖deriv f z‖ ^ 2 / ‖deriv f z‖ ^ p := by
      rw [Real.rpow_sub h2]; norm_cast
    rw [Real.div_rpow h3.le h2.le, hu]
    simp only [e1, e2]
    field_simp
  have hpart : ∀ (s : Set ℂ) (w : ℂ → ℝ), MeasurableSet s → s ⊆ {z | z ∈ ball (0 : ℂ) 1 ∧ z ≠ 0} →
      (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → z ∉ s → w z ≤ 0) →
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w z) = ∫⁻ z in s, ENNReal.ofReal (w z) := by
    intro s w hs hsub hw
    rw [← lintegral_inter_add_sdiff _ (ball (0 : ℂ) 1) hs,
      inter_eq_right.mpr (hsub.trans fun z hz => hz.1)]
    have h0 : ∫⁻ z in ball (0 : ℂ) 1 \ s, ENNReal.ofReal (w z) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_ball.diff hs)]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz hzs
      exact ENNReal.ofReal_of_nonpos (hw z hzs.1 hz hzs.2)
    rw [h0, add_zero]
  have key : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z * disc f z ^ 2 - u z) ≤
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z - u z * disc f z ^ 2) := by
    have h1 := lintegral_saddle_le hp hd hinj hd0
    rw [hpart _ _ hS1 (fun z hz => ⟨hz.1, hz.2.1⟩) (fun z hz hz0 h => by
        have h5 : disc f z ≤ 1 := not_lt.mp fun h6 => h ⟨hz, hz0, h6⟩
        have h6 : disc f z ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h5
        nlinarith [hu0 z]),
      hpart _ _ hS2 (fun z hz => ⟨hz.1, hz.2.1⟩) (fun z hz hz0 h => by
        have h5 : 1 ≤ disc f z := not_lt.mp fun h6 => h ⟨hz, hz0, h6⟩
        have h6 : 1 ≤ disc f z ^ 2 := one_le_pow₀ h5
        nlinarith [hu0 z])]
    rw [setLIntegral_congr_fun hS1 (fun z hz => hpt z hz.1 hz.2.1),
      setLIntegral_congr_fun hS2 (fun z hz => hpt z hz.1 hz.2.1),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top] at h1
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · refine setLIntegral_congr_fun hS1 fun z hz => ?_
      have h6 : 1 ≤ disc f z ^ 2 := one_le_pow₀ (le_of_lt hz.2.2)
      simp only [abs_of_nonneg (show 0 ≤ u z * disc f z ^ 2 - u z by nlinarith [hu0 z])]
    · refine setLIntegral_congr_fun hS2 fun z hz => ?_
      have h6 : disc f z ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (le_of_lt hz.2.2)
      simp only [abs_of_nonpos (show u z * disc f z ^ 2 - u z ≤ 0 by nlinarith [hu0 z]), neg_sub]
  have hb : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z - u z * disc f z ^ 2) ≤
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z) :=
    lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (sub_le_self _ (mul_nonneg (hu0 z) (sq_nonneg _)))
  have hsum : (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z * disc f z ^ 2)) +
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z - u z * disc f z ^ 2) =
      (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z)) +
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z * disc f z ^ 2 - u z) := by
    have hvm : AEMeasurable (fun z => u z * disc f z ^ 2) (volume.restrict (ball 0 1)) :=
      hum.aemeasurable.mul (hdm.pow_const 2)
    rw [← lintegral_add_left' hvm.ennreal_ofReal,
      ← lintegral_add_left' hum.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun z => ?_
    have h7 : 0 ≤ u z * disc f z ^ 2 := mul_nonneg (hu0 z) (sq_nonneg _)
    rcases le_total (u z) (u z * disc f z ^ 2) with h | h
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero,
        ← ENNReal.ofReal_add (hu0 z) (sub_nonneg.mpr h)]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h), add_zero,
        ← ENNReal.ofReal_add h7 (sub_nonneg.mpr h)]
      congr 1; ring
  have h8 : (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z * disc f z ^ 2)) +
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z - u z * disc f z ^ 2) ≤
      (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z)) +
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (u z - u z * disc f z ^ 2) :=
    hsum.le.trans (add_le_add_right key _)
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hfin hb)).mp h8

/-! ### Taylor coefficients and radial integrals -/

/-- Taylor coefficients of `a g + b z g'`. -/
private theorem taylorCoeff_euler {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (a b : ℂ)
    (n : ℕ) : taylorCoeff (fun w => a * g w + b * (w * deriv g w)) n =
      (a + b * n) * taylorCoeff g n := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have hg1 : ContDiffAt ℂ n g 0 := (hg.analyticAt h0).contDiffAt
  have hg2 : ContDiffAt ℂ n (deriv g) 0 := ((hg.deriv isOpen_ball).analyticAt h0).contDiffAt
  have hid : ContDiffAt ℂ n (fun w : ℂ => w) 0 := contDiffAt_id
  have h1 : iteratedDeriv n (fun w => w * deriv g w) 0 = n * iteratedDeriv n g 0 := by
    rw [iteratedDeriv_fun_mul hid hg2]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_eq_single 1]
      · rw [iteratedDeriv_one, iteratedDeriv_succ']
        simp
      · intro i _ hi
        rcases i with _ | _ | i
        · simp
        · exact absurd rfl hi
        · have : iteratedDeriv (i + 1 + 1) (fun w : ℂ => w) 0 = 0 := by
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            simp
          rw [this]; simp
      · intro h; simp at h
  rw [taylorCoeff, taylorCoeff, iteratedDeriv_fun_add (contDiffAt_const.mul hg1)
    (contDiffAt_const.mul (hid.mul hg2)), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, h1]
  ring

private theorem circleAverage_dilate (F : ℂ → ℝ) (ρ r : ℝ) :
    Real.circleAverage (fun z => F (ρ * z)) 0 r = Real.circleAverage F 0 (ρ * r) := by
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 2
  ext θ
  simp [circleMap, mul_assoc]

private theorem lintegral_rpow {e : ℝ} (he : -1 < e) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ e) = ENNReal.ofReal (1 / (e + 1)) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ e) (Ioo 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' he (a := 0) (b := 1)).1.mono_set
      Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr => Real.rpow_nonneg hr.1.le e)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl he)]
  congr 1
  rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

/-- The radial integral of a squared interpolation between `1` and `α`. -/
private theorem lintegral_rpow_mul_sq {e : ℝ} (he : -1 < e) (α : ℝ) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ e * (r ^ 2 + (1 - r ^ 2) * α) ^ 2) =
      ENNReal.ofReal (α ^ 2 / (e + 1) + 2 * α * (1 - α) / (e + 3) + (1 - α) ^ 2 / (e + 5)) := by
  have hi : ∀ j : ℝ, 0 ≤ j → IntervalIntegrable (fun r : ℝ => r ^ (e + j)) volume 0 1 := fun j hj =>
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∀ j : ℝ, 0 ≤ j → ∫ r in (0 : ℝ)..1, r ^ (e + j) = 1 / (e + j + 1) := fun j hj => by
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  have hexp : EqOn (fun r : ℝ => r ^ e * (r ^ 2 + (1 - r ^ 2) * α) ^ 2)
      (fun r => α ^ 2 * r ^ (e + 0) + 2 * α * (1 - α) * r ^ (e + 2) + (1 - α) ^ 2 * r ^ (e + 4))
      (Ioo 0 1) := fun r hr => by
    have h2 : r ^ (e + 2) = r ^ e * r ^ 2 := by rw [Real.rpow_add hr.1]; norm_cast
    have h4 : r ^ (e + 4) = r ^ e * r ^ 4 := by rw [Real.rpow_add hr.1]; norm_cast
    simp only [h2, h4, add_zero]
    ring
  have hint := (((hi 0 le_rfl).const_mul (α ^ 2)).add ((hi 2 two_pos.le).const_mul
    (2 * α * (1 - α)))).add ((hi 4 (by norm_num)).const_mul ((1 - α) ^ 2))
  have hI : IntegrableOn (fun r : ℝ => r ^ e * (r ^ 2 + (1 - r ^ 2) * α) ^ 2) (Ioo 0 1) :=
    ((hint.1).mono_set Ioo_subset_Ioc_self).congr_fun hexp.symm measurableSet_Ioo
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun r hr =>
      mul_nonneg (Real.rpow_nonneg hr.1.le e) (sq_nonneg _))),
    setIntegral_congr_fun measurableSet_Ioo hexp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (((hi 0 le_rfl).const_mul _).add ((hi 2 two_pos.le).const_mul _))
      ((hi 4 (by norm_num)).const_mul _),
    intervalIntegral.integral_add ((hi 0 le_rfl).const_mul _) ((hi 2 two_pos.le).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]
  rw [hval 0 le_rfl, hval 2 two_pos.le, hval 4 (by norm_num)]
  congr 1
  ring

/-- The area integral over the disc of a radial weight times a function, in polar form. -/
private theorem lintegral_ball_radial {u : ℂ → ℝ} {w : ℝ → ℝ}
    (hu : ContinuousOn u {z | ‖z‖ ∈ Ioo (0 : ℝ) 1}) (hu0 : ∀ z, ‖z‖ ∈ Ioo (0 : ℝ) 1 → 0 ≤ u z)
    (hw : Measurable w) (hw0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w ‖z‖ * u z) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.pi * r * w r * Real.circleAverage u 0 r) := by
  have hae : (ball (0 : ℂ) 1 : Set ℂ) =ᵐ[volume] {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} := by
    have : {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} = ball 0 1 \ {0} := by
      ext z; simp [and_comm]
    rw [this]
    exact (sdiff_null_ae_eq_self (measure_singleton 0)).symm
  rw [setLIntegral_congr hae,
    lintegral_norm_mem_eq measurableSet_Ioo (fun r hr => hr.1) hu hu0 hw hw0]

/-- Radial series: an area integral whose circle means are power series. -/
private theorem lintegral_ball_eq_tsum {u : ℂ → ℝ} {w : ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    (hu : ContinuousOn u {z | ‖z‖ ∈ Ioo (0 : ℝ) 1}) (hu0 : ∀ z, ‖z‖ ∈ Ioo (0 : ℝ) 1 → 0 ≤ u z)
    (hw : Measurable w) (hw0 : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r) (hF : ∀ n, Measurable (F n))
    (hF0 : ∀ n, ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ F n r)
    (hs : ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun n => F n r) (Real.circleAverage u 0 r)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w ‖z‖ * u z) =
      ∑' n, ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * Real.pi * r * w r * F n r) := by
  rw [lintegral_ball_radial hu hu0 hw hw0, ← lintegral_tsum fun n => (by have := hF n; fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  have h1 : 0 ≤ 2 * Real.pi * r * w r :=
    mul_nonneg (mul_nonneg Real.two_pi_pos.le hr.1.le) (hw0 r hr)
  have h2 := (hs r hr).mul_left (2 * Real.pi * r * w r)
  rw [← h2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg h1 (hF0 n r hr)) h2.summable]

/-! ### Negative powers of the derivative -/

/-- The coefficient of the signed area inequality. -/
private theorem coeff_eq {m₀ : ℝ} (hm : 0 < m₀) (n : ℕ) :
    (-(n / m₀)) ^ 2 / (2 * m₀ - 1 + 2 * n + 1) +
      2 * (-(n / m₀)) * (1 - -(n / m₀)) / (2 * m₀ - 1 + 2 * n + 3) +
      (1 - -(n / m₀)) ^ 2 / (2 * m₀ - 1 + 2 * n + 5) - 1 / (2 * m₀ - 1 + 2 * n + 1) =
    ((n + m₀) * (1 - m₀) - 2 * m₀) / (m₀ ^ 2 * ((n + m₀ + 1) * (n + m₀ + 2))) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 : 2 * m₀ - 1 + 2 * n + 1 = 2 * (n + m₀) := by ring
  have h2 : 2 * m₀ - 1 + 2 * n + 3 = 2 * (n + m₀ + 1) := by ring
  have h3 : 2 * m₀ - 1 + 2 * n + 5 = 2 * (n + m₀ + 2) := by ring
  have p1 : (n : ℝ) + m₀ ≠ 0 := by positivity
  have p2 : (n : ℝ) + m₀ + 1 ≠ 0 := by positivity
  have p3 : (n : ℝ) + m₀ + 2 ≠ 0 := by positivity
  rw [h1, h2, h3]
  field_simp
  ring

private theorem quad_nonneg {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    0 ≤ A ^ 2 / a + 2 * A * B / (a + 2) + B ^ 2 / (a + 4) := by
  have h : A ^ 2 / a + 2 * A * B / (a + 2) + B ^ 2 / (a + 4) =
      (a * ((a + 2) * B + (a + 4) * A) ^ 2 + 4 * (a + 4) * A ^ 2) /
        (a * (a + 2) ^ 2 * (a + 4)) := by
    field_simp
    ring
  rw [h]
  positivity

private theorem coeff_ge {m₀ : ℝ} (hm : 0 < m₀) (hm1 : m₀ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hn' : 4 * m₀ / (1 - m₀) ≤ n) :
    (1 - m₀) / (12 * m₀ ^ 2) / (n + 1) ≤
      ((n + m₀) * (1 - m₀) - 2 * m₀) / (m₀ ^ 2 * ((n + m₀ + 1) * (n + m₀ + 2))) := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 0 < 1 - m₀ := by linarith
  rw [div_le_iff₀ h2] at hn'
  have h3 : (n + m₀) * (1 - m₀) / 2 ≤ (n + m₀) * (1 - m₀) - 2 * m₀ := by nlinarith
  refine le_trans ?_ (div_le_div_of_nonneg_right h3 (by positivity))
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (n + m₀ + 1) * (n + m₀ + 2) ≤ 6 * (n + m₀) * (n + 1) := by nlinarith
  have h5 : 0 ≤ (1 - m₀) * m₀ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h5]

/-- Passage to the limit in the dilation parameter. -/
private theorem summable_of_dilated_tsum_nonpos {Y c : ℕ → ℝ} {δ : ℝ} {N : ℕ} (hY : ∀ n, 0 ≤ Y n)
    (hδ : 0 < δ) (hc : ∀ n, N ≤ n → δ / (n + 1) ≤ c n)
    (h : ∀ ρ ∈ Ioo (0 : ℝ) 1, Summable (fun n => Y n * ρ ^ (2 * n) * c n) ∧
      ∑' n, Y n * ρ ^ (2 * n) * c n ≤ 0) :
    Summable fun n => Y n / (n + 1) := by
  have hc0 : ∀ n, 0 ≤ c (n + N) := fun n =>
    le_trans (by positivity) (hc (n + N) (Nat.le_add_left N n))
  have hbound : ∀ K, ∑ n ∈ Finset.range K, Y (n + N) * c (n + N) ≤
      ∑ n ∈ Finset.range N, Y n * |c n| := fun K => by
    have hlim : Tendsto (fun ρ : ℝ => ∑ n ∈ Finset.range K, Y (n + N) * ρ ^ (2 * (n + N)) *
        c (n + N)) (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range K, Y (n + N) * c (n + N))) := by
      have : Continuous fun ρ : ℝ => ∑ n ∈ Finset.range K, Y (n + N) * ρ ^ (2 * (n + N)) *
        c (n + N) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ρ hρ
    obtain ⟨hs, hle⟩ := h ρ hρ
    have h1 := hs.sum_add_tsum_nat_add N
    have h2 : ∑ n ∈ Finset.range K, Y (n + N) * ρ ^ (2 * (n + N)) * c (n + N) ≤
        ∑' n, Y (n + N) * ρ ^ (2 * (n + N)) * c (n + N) :=
      ((summable_nat_add_iff N).mpr hs).sum_le_tsum _ fun n _ =>
        mul_nonneg (mul_nonneg (hY _) (pow_nonneg hρ.1.le _)) (hc0 n)
    have h3 : -∑ n ∈ Finset.range N, Y n * |c n| ≤
        ∑ n ∈ Finset.range N, Y n * ρ ^ (2 * n) * c n := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      have h4 : ρ ^ (2 * n) ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
      have h5 : 0 ≤ ρ ^ (2 * n) := pow_nonneg hρ.1.le _
      have h6 : |ρ ^ (2 * n) * c n| ≤ |c n| := by
        rw [abs_mul, abs_of_nonneg h5]
        exact mul_le_of_le_one_left (abs_nonneg _) h4
      have h7 := mul_le_mul_of_nonneg_left ((neg_le_of_abs_le h6)) (hY n)
      linarith
    linarith
  have h1 : Summable fun n => Y (n + N) * c (n + N) :=
    summable_of_sum_range_le (fun n => mul_nonneg (hY _) (hc0 n)) hbound
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
    (fun n => div_nonneg (hY _) (by positivity)) (fun n => ?_) (h1.mul_left δ⁻¹))
  have h2 := mul_le_mul_of_nonneg_left (hc (n + N) (Nat.le_add_left N n)) (hY (n + N))
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  calc Y (n + N) / ((n + N : ℕ) + 1) * δ = Y (n + N) * (δ / ((n + N : ℕ) + 1)) := by ring
    _ ≤ _ := h2

/-- A holomorphic power of the derivative of an injective function. -/
private theorem exists_deriv_power {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn φ (ball 0 1)) (t : ℝ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 = ‖deriv φ z‖ ^ t) ∧
      ∀ z ∈ ball (0 : ℂ) 1, deriv g z =
        ((t / 2 : ℝ) : ℂ) * (deriv (deriv φ) z / deriv φ z) * g z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hv0 : ∀ z ∈ ball (0 : ℂ) 1, deriv φ z ≠ 0 := fun z hz =>
    Complex.deriv_ne_zero_of_injOn isOpen_ball hφ hinj hz
  have hd1 := hφ.deriv isOpen_ball
  obtain ⟨L, hL, -, hexp⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 0 1 (deriv φ)
    hd1 hv0 (Complex.log (deriv φ 0)) (Complex.exp_log (hv0 0 h0)) h0
  refine ⟨fun z => Complex.exp (((t / 2 : ℝ) : ℂ) * L z), (hL.const_mul _).cexp, fun z hz => ?_,
    fun z hz => ?_⟩
  · rw [← hexp z hz, Complex.norm_exp, Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_mul,
      ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  · have hzn := isOpen_ball.mem_nhds hz
    have h1 := hL.hasDerivAt hzn
    have h2 : HasDerivAt (deriv φ) (Complex.exp (L z) * deriv L z) z :=
      h1.cexp.congr_of_eventuallyEq (eventually_of_mem hzn fun w hw => (hexp w hw).symm)
    have h3 : deriv (deriv φ) z / deriv φ z = deriv L z := by
      rw [h2.deriv, hexp z hz, mul_div_cancel_left₀ _ (hv0 z hz)]
    rw [h3, ((h1.const_mul _).cexp).deriv]
    ring

/-- The coefficient inequality for one dilation. -/
private theorem dilated_coeff_inequality {φ g : ℂ → ℂ} {m₀ : ℝ} (hm : 0 < m₀)
    (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hinj : InjOn φ (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg1 : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ^ 2 = ‖deriv φ z‖ ^ (-(2 * m₀)))
    (hg2 : ∀ z ∈ ball (0 : ℂ) 1, deriv g z =
        ((-(2 * m₀) / 2 : ℝ) : ℂ) * (deriv (deriv φ) z / deriv φ z) * g z)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ => ‖taylorCoeff g n‖ ^ 2 * ρ ^ (2 * n) *
      (((n + m₀) * (1 - m₀) - 2 * m₀) / (m₀ ^ 2 * ((n + m₀ + 1) * (n + m₀ + 2))))) ∧
    ∑' n : ℕ, ‖taylorCoeff g n‖ ^ 2 * ρ ^ (2 * n) *
      (((n + m₀) * (1 - m₀) - 2 * m₀) / (m₀ ^ 2 * ((n + m₀ + 1) * (n + m₀ + 2)))) ≤ 0 := by
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hv0 : ∀ z ∈ ball (0 : ℂ) 1, deriv φ z ≠ 0 := fun z hz =>
    Complex.deriv_ne_zero_of_injOn isOpen_ball hφ hinj hz
  have hmaps : ∀ z ∈ closedBall (0 : ℂ) 1, (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
    nlinarith [hρ.1, hρ.2, norm_nonneg z]
  have hnear : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, (ρ : ℂ) * w ∈ ball (0 : ℂ) 1 :=
    fun z hz => (by fun_prop : Continuous fun w : ℂ => (ρ : ℂ) * w).continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (hmaps z hz))
  set f : ℂ → ℂ := fun z => φ (ρ * z) / ρ with hf
  have hscale : ∀ (k : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ k (ρ * z) →
      HasDerivAt (fun w => k (ρ * w)) (deriv k (ρ * z) * ρ) z := fun k z hk => by
    have h1 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * w) ρ z := by
      simpa using (hasDerivAt_id' z).const_mul (ρ : ℂ)
    exact hk.hasDerivAt.comp z h1
  have hf1 : ∀ z, (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 → HasDerivAt f (deriv φ (ρ * z)) z := fun z hz => by
    have := (hscale φ z (hφ.differentiableAt (isOpen_ball.mem_nhds hz))).div_const (ρ : ℂ)
    rwa [mul_div_cancel_right₀ _ hρC] at this
  have hd1 := hφ.deriv isOpen_ball
  have hf2 : ∀ z ∈ closedBall (0 : ℂ) 1, deriv (deriv f) z = deriv (deriv φ) (ρ * z) * ρ :=
    fun z hz => by
      have h1 : deriv f =ᶠ[𝓝 z] fun w => deriv φ (ρ * w) :=
        (hnear z hz).mono fun w hw => (hf1 w hw).deriv
      rw [h1.deriv_eq, (hscale _ z (hd1.differentiableAt
        (isOpen_ball.mem_nhds (hmaps z hz)))).deriv]
  have hfd : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := fun z hz =>
    (hnear z hz).mono fun w hw => (hf1 w hw).differentiableAt
  have hbc : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz => ball_subset_closedBall hz
  have hfi : InjOn f (ball 0 1) := fun z hz w hw h => by
    have h1 : φ (ρ * z) = φ (ρ * w) := by simpa [hf, hρC] using h
    exact mul_left_cancel₀ hρC (hinj (hmaps z (hbc z hz)) (hmaps w (hbc w hw)) h1)
  have hf0 : ∀ z ∈ ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz => by
    rw [(hf1 z (hmaps z (hbc z hz))).deriv]; exact hv0 _ (hmaps z (hbc z hz))
  set Y : ℕ → ℝ := fun n => ‖taylorCoeff g n‖ ^ 2 with hY
  have hY0 : ∀ n, 0 ≤ Y n := fun n => sq_nonneg _
  have hρr : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ * r ∧ ρ * r < 1 := fun r hr =>
    ⟨mul_pos hρ.1 hr.1, by nlinarith [hρ.1, hρ.2, hr.1, hr.2]⟩
  have hmem : ∀ z : ℂ, ‖z‖ ∈ Ioo (0 : ℝ) 1 → z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.mpr hz.2
  have hcomp : ∀ k : ℂ → ℂ, DifferentiableOn ℂ k (ball 0 1) →
      ContinuousOn (fun z : ℂ => k (ρ * z)) {z | ‖z‖ ∈ Ioo (0 : ℝ) 1} := fun k hk =>
    hk.continuousOn.comp (by fun_prop) fun z hz => hmaps z (hbc z (hmem z hz))
  -- the two area integrals as series
  have hu : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ (2 * m₀ + 2 - 4) *
      ‖deriv f z‖ ^ (2 - (2 * m₀ + 2))) =
      ∑' n : ℕ, ENNReal.ofReal (2 * Real.pi * (Y n * ρ ^ (2 * n)) *
        (1 / (2 * m₀ - 1 + 2 * n + 1))) := by
    rw [setLIntegral_congr_fun (g := fun z => ENNReal.ofReal (‖z‖ ^ (2 * m₀ + 2 - 4) *
      ‖g (ρ * z)‖ ^ 2)) measurableSet_ball fun z hz => by
        simp only
        rw [(hf1 z (hmaps z (hbc z hz))).deriv, hg1 _ (hmaps z (hbc z hz)),
          show 2 - (2 * m₀ + 2) = -(2 * m₀) by ring],
      lintegral_ball_eq_tsum (u := fun z => ‖g (ρ * z)‖ ^ 2) (w := fun r => r ^ (2 * m₀ + 2 - 4))
        (F := fun n r => Y n * (ρ * r) ^ (2 * n)) ((hcomp g hg).norm.pow 2)
        (fun z _ => sq_nonneg _) (by fun_prop) (fun r hr => Real.rpow_nonneg hr.1.le _)
        (fun n => by fun_prop) (fun n r hr => mul_nonneg (hY0 n) (pow_nonneg (hρr r hr).1.le _))
        (fun r hr => by
          rw [circleAverage_dilate (fun z => ‖g z‖ ^ 2)]
          exact hasSum_circleAverage_norm_sq hg (hρr r hr).1 (hρr r hr).2)]
    refine tsum_congr fun n => ?_
    have he : -1 < 2 * m₀ - 1 + 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    rw [ENNReal.ofReal_mul (by have := hY0 n; have := hρ.1; positivity), ← lintegral_rpow he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [← ENNReal.ofReal_mul (by have := hY0 n; have := hρ.1; positivity)]
    congr 1
    have h1 : r ^ (2 * m₀ - 1 + 2 * n) = r * r ^ (2 * m₀ + 2 - 4) * r ^ (2 * n) := by
      rw [show 2 * m₀ - 1 + 2 * (n : ℝ) = 1 + (2 * m₀ + 2 - 4) + ((2 * n : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_add hr.1, Real.rpow_add hr.1, Real.rpow_one, Real.rpow_natCast]
    rw [h1, mul_pow]; ring
  have hv : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ (2 * m₀ + 2 - 4) *
      ‖deriv f z‖ ^ (2 - (2 * m₀ + 2)) * disc f z ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (2 * Real.pi * (Y n * ρ ^ (2 * n)) *
        ((-(n / m₀)) ^ 2 / (2 * m₀ - 1 + 2 * n + 1) +
      2 * (-(n / m₀)) * (1 - -(n / m₀)) / (2 * m₀ - 1 + 2 * n + 3) +
      (1 - -(n / m₀)) ^ 2 / (2 * m₀ - 1 + 2 * n + 5))) := by
    have hK : ∀ r : ℝ, DifferentiableOn ℂ (fun w => ((r ^ 2 : ℝ) : ℂ) * g w +
        (((1 - r ^ 2) * -(1 / m₀) : ℝ) : ℂ) * (w * deriv g w)) (ball 0 1) := fun r =>
      (hg.const_mul _).add ((differentiableOn_id.mul (hg.deriv isOpen_ball)).const_mul _)
    rw [setLIntegral_congr_fun (g := fun z => ENNReal.ofReal (‖z‖ ^ (2 * m₀ + 2 - 4) *
      ‖((‖z‖ ^ 2 : ℝ) : ℂ) * g (ρ * z) + (((1 - ‖z‖ ^ 2) * -(1 / m₀) : ℝ) : ℂ) *
        ((ρ * z) * deriv g (ρ * z))‖ ^ 2)) measurableSet_ball fun z hz => by
        have hz' := hmaps z (hbc z hz)
        simp only
        rw [(hf1 z hz').deriv, show 2 - (2 * m₀ + 2) = -(2 * m₀) by ring, ← hg1 _ hz', mul_assoc,
          ← mul_pow, disc, ← norm_mul, hf2 z (hbc z hz), (hf1 z hz').deriv, hg2 _ hz']
        congr 5
        have : (m₀ : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
        push_cast
        field_simp,
      lintegral_ball_eq_tsum (u := fun z => ‖((‖z‖ ^ 2 : ℝ) : ℂ) * g (ρ * z) +
          (((1 - ‖z‖ ^ 2) * -(1 / m₀) : ℝ) : ℂ) * ((ρ * z) * deriv g (ρ * z))‖ ^ 2)
        (w := fun r => r ^ (2 * m₀ + 2 - 4))
        (F := fun n r => Y n * (r ^ 2 + (1 - r ^ 2) * (-(n / m₀))) ^ 2 * (ρ * r) ^ (2 * n))
        (by
          have h1 := hcomp g hg
          have h2 := hcomp _ (hg.deriv isOpen_ball)
          have h3 : Continuous fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (by fun_prop)
          have h4 : Continuous fun z : ℂ => (((1 - ‖z‖ ^ 2) * -(1 / m₀) : ℝ) : ℂ) :=
            Complex.continuous_ofReal.comp (by fun_prop)
          have h5 : Continuous fun z : ℂ => (ρ : ℂ) * z := by fun_prop
          exact ((h3.continuousOn.mul h1).add
            (h4.continuousOn.mul (h5.continuousOn.mul h2))).norm.pow 2)
        (fun z _ => sq_nonneg _) (by fun_prop) (fun r hr => Real.rpow_nonneg hr.1.le _)
        (fun n => by fun_prop)
        (fun n r hr => mul_nonneg (mul_nonneg (hY0 n) (sq_nonneg _)) (pow_nonneg (hρr r hr).1.le _))
        (fun r hr => by
          have h1 := hasSum_circleAverage_norm_sq (hK r) (hρr r hr).1 (hρr r hr).2
          rw [← circleAverage_dilate] at h1
          have h2 : Real.circleAverage (fun z : ℂ => ‖((‖z‖ ^ 2 : ℝ) : ℂ) * g (ρ * z) +
              (((1 - ‖z‖ ^ 2) * -(1 / m₀) : ℝ) : ℂ) * ((ρ * z) * deriv g (ρ * z))‖ ^ 2) 0 r =
              Real.circleAverage (fun z : ℂ => ‖((r ^ 2 : ℝ) : ℂ) * g (ρ * z) +
              (((1 - r ^ 2) * -(1 / m₀) : ℝ) : ℂ) * ((ρ * z) * deriv g (ρ * z))‖ ^ 2) 0 r := by
            refine Real.circleAverage_congr_sphere fun z hz => ?_
            have h3 : ‖z‖ = r := by
              rw [mem_sphere_zero_iff_norm, abs_of_pos hr.1] at hz; exact hz
            simp only [h3]
          rw [h2]
          refine h1.congr_fun fun n => ?_
          have h4 : ((r ^ 2 : ℝ) : ℂ) + (((1 - r ^ 2) * -(1 / m₀) : ℝ) : ℂ) * n =
              ((r ^ 2 + (1 - r ^ 2) * (-(n / m₀)) : ℝ) : ℂ) := by push_cast; ring
          rw [taylorCoeff_euler hg, h4, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_pow (abs _), sq_abs]
          ring)]
    refine tsum_congr fun n => ?_
    have he : -1 < 2 * m₀ - 1 + 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    rw [ENNReal.ofReal_mul (by have := hY0 n; have := hρ.1; positivity),
      ← lintegral_rpow_mul_sq he, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [← ENNReal.ofReal_mul (by have := hY0 n; have := hρ.1; positivity)]
    congr 1
    have h1 : r ^ (2 * m₀ - 1 + 2 * n) = r * r ^ (2 * m₀ + 2 - 4) * r ^ (2 * n) := by
      rw [show 2 * m₀ - 1 + 2 * (n : ℝ) = 1 + (2 * m₀ + 2 - 4) + ((2 * n : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_add hr.1, Real.rpow_add hr.1, Real.rpow_one, Real.rpow_natCast]
    rw [h1, mul_pow ρ r]; ring
  have hsum : Summable fun n => Y n * ρ ^ (2 * n) :=
    (hasSum_circleAverage_norm_sq hg hρ.1 hρ.2).summable
  set P : ℕ → ℝ := fun n => 2 * Real.pi * (Y n * ρ ^ (2 * n)) *
    (1 / (2 * m₀ - 1 + 2 * n + 1)) with hP
  set Q : ℕ → ℝ := fun n => 2 * Real.pi * (Y n * ρ ^ (2 * n)) *
        ((-(n / m₀)) ^ 2 / (2 * m₀ - 1 + 2 * n + 1) +
      2 * (-(n / m₀)) * (1 - -(n / m₀)) / (2 * m₀ - 1 + 2 * n + 3) +
      (1 - -(n / m₀)) ^ 2 / (2 * m₀ - 1 + 2 * n + 5)) with hQ
  have hP0 : ∀ n, 0 ≤ P n := fun n => by
    have h1 : (0 : ℝ) < 2 * m₀ - 1 + 2 * n + 1 := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    have := hY0 n; have := hρ.1; positivity
  have hPs : Summable P := by
    refine Summable.of_nonneg_of_le hP0 (fun n => ?_)
      ((hsum.mul_left (2 * Real.pi)).mul_right (1 / (2 * m₀)))
    have h1 : 0 ≤ 2 * Real.pi * (Y n * ρ ^ (2 * n)) := by
      have := hY0 n; have := hρ.1; positivity
    refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) ?_) h1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hfin : ∑' n, ENNReal.ofReal (P n) ≠ ∞ := hPs.tsum_ofReal_ne_top
  have hle := lintegral_disc_le (p := 2 * m₀ + 2) (by positivity) hfd hfi hf0
    (by rw [hu]; exact hfin)
  rw [hu, hv] at hle
  have hQP : ∀ n, Q n - P n = 2 * Real.pi * (Y n * ρ ^ (2 * n) *
      (((n + m₀) * (1 - m₀) - 2 * m₀) / (m₀ ^ 2 * ((n + m₀ + 1) * (n + m₀ + 2))))) := fun n => by
    rw [← coeff_eq hm n]; simp only [hP, hQ]; ring
  have hQ0 : ∀ n, 0 ≤ Q n := fun n => by
    have he : -1 < 2 * m₀ - 1 + 2 * n := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    refine mul_nonneg (by have := hY0 n; have := hρ.1; positivity) ?_
    have h1 : 0 < 2 * m₀ - 1 + 2 * (n : ℝ) + 1 := by linarith
    have h2 := quad_nonneg h1 (-(n / m₀)) (1 - -(n / m₀))
    rwa [add_assoc _ (1 : ℝ) 2, add_assoc _ (1 : ℝ) 4, show (1 : ℝ) + 2 = 3 by norm_num,
      show (1 : ℝ) + 4 = 5 by norm_num] at h2
  have hQs : Summable Q :=
    (ENNReal.summable_toReal (ne_top_of_le_ne_top hfin hle)).congr fun n =>
      ENNReal.toReal_ofReal (hQ0 n)
  have hreal : ∑' n, Q n ≤ ∑' n, P n := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hQ0 hQs, ← ENNReal.ofReal_tsum_of_nonneg hP0 hPs] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hP0)).mp hle
  have hdiff := hQs.sub hPs
  simp only [hQP] at hdiff
  have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨(summable_mul_left_iff h2pi).mp hdiff, ?_⟩
  have h9 := hQs.tsum_sub hPs
  simp only [hQP] at h9
  rw [tsum_mul_left] at h9
  nlinarith [Real.two_pi_pos]

/-- Integrability of the negative powers of the derivative of an injective function. -/
private theorem lintegral_neg_power_lt_top {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn φ (ball 0 1)) {m₀ : ℝ} (hm : 0 < m₀) (hm1 : m₀ < 1) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv φ z‖ ^ (-(2 * m₀))) < ∞ := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_deriv_power hφ hinj (-(2 * m₀))
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * m₀ / (1 - m₀))
  have h1m : 0 < 1 - m₀ := by linarith
  have hsum : Summable fun n : ℕ => ‖taylorCoeff g n‖ ^ 2 / (n + 1) :=
    summable_of_dilated_tsum_nonpos (N := max N 1) (δ := (1 - m₀) / (12 * m₀ ^ 2))
      (fun n => sq_nonneg _) (by positivity)
      (fun n hn => coeff_ge hm hm1 (le_trans (le_max_right _ _) hn)
        (hN.trans (by exact_mod_cast le_trans (le_max_left _ _) hn)))
      (fun ρ hρ => dilated_coeff_inequality hm hφ hinj hg hg1 hg2 hρ)
  have h1 : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv φ z‖ ^ (-(2 * m₀))) =
      ∑' n : ℕ, ENNReal.ofReal (Real.pi * (‖taylorCoeff g n‖ ^ 2 / (n + 1))) := by
    rw [setLIntegral_congr_fun (g := fun z => ENNReal.ofReal (1 * ‖g z‖ ^ 2)) measurableSet_ball
        fun z hz => by simp only [hg1 z hz, one_mul],
      lintegral_ball_eq_tsum (u := fun z => ‖g z‖ ^ 2) (w := fun _ => 1)
        (F := fun n r => ‖taylorCoeff g n‖ ^ 2 * r ^ (2 * n))
        ((hg.continuousOn.mono (show {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} ⊆ ball 0 1 from
          fun z hz => mem_ball_zero_iff.mpr hz.2)).norm.pow 2)
        (fun z _ => sq_nonneg _) measurable_const (fun _ _ => zero_le_one) (fun n => by fun_prop)
        (fun n r hr => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _))
        (fun r hr => hasSum_circleAverage_norm_sq hg hr.1 hr.2)]
    refine tsum_congr fun n => ?_
    have he : (-1 : ℝ) < 2 * n + 1 := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
    rw [show Real.pi * (‖taylorCoeff g n‖ ^ 2 / (n + 1)) =
      2 * Real.pi * ‖taylorCoeff g n‖ ^ 2 * (1 / (2 * n + 1 + 1)) by field_simp; ring,
      ENNReal.ofReal_mul (by positivity), ← lintegral_rpow he,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : r ^ (2 * (n : ℝ) + 1) = r ^ (2 * n) * r := by
      rw [Real.rpow_add hr.1, Real.rpow_one]; norm_cast
    rw [h1]; ring
  rw [h1]
  exact (hsum.mul_left Real.pi).tsum_ofReal_lt_top

/-! ### Positive powers of the derivative -/

/-- An injective holomorphic function on the disc omits a value. -/
private theorem exists_omitted_value {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn φ (ball 0 1)) : ∃ w₀, ∀ z ∈ ball (0 : ℂ) 1, φ z ≠ w₀ := by
  by_contra! hcon
  set k := Function.invFunOn φ (ball 0 1) with hk
  have hkmem : ∀ w, k w ∈ ball (0 : ℂ) 1 := fun w => Function.invFunOn_mem (hcon w)
  have hkd : Differentiable ℂ k := fun w => by
    obtain ⟨z, hz, rfl⟩ := hcon w
    exact (Complex.hasDerivAt_invFunOn isOpen_ball hφ hinj hz).differentiableAt
  have hkb : Bornology.IsBounded (range k) :=
    isBounded_ball.subset (range_subset_iff.mpr hkmem)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h2 := hkd.apply_eq_apply_of_bounded hkb (φ 0) (φ (1 / 2))
  rw [hk, hinj.leftInvOn_invFunOn h0, hinj.leftInvOn_invFunOn h1] at h2
  norm_num at h2

/-- Koebe's quarter theorem at an arbitrary point, for a nonvanishing injective function. -/
private theorem norm_deriv_le_of_nonvanishing {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : (1 - ‖a‖ ^ 2) * ‖deriv ψ a‖ ≤ 4 * ‖ψ a‖ := by
  have ha1 := mem_ball_zero_iff.mp ha
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hs := one_sub_norm_sq_pos ha1
  have hda : deriv ψ a ≠ 0 := Complex.deriv_ne_zero_of_injOn isOpen_ball hψ hinj ha
  have hsC : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set A : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv ψ a with hA
  have hA0 : A ≠ 0 := mul_ne_zero hsC hda
  have hS0 : diskShift (-a) 0 = a := by simp [diskShift]
  have hSd : HasDerivAt (diskShift (-a)) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => (z - -a) / (1 - conj (-a) * z))
        ((1 * (1 - conj (-a) * 0) - (0 - -a) * (-(conj (-a) * 1))) / (1 - conj (-a) * 0) ^ 2) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).sub_const (-a)).fun_div
        (((hasDerivAt_id' (0 : ℂ)).const_mul (conj (-a))).const_sub 1) (by simp)
    have h2 : (1 * (1 - conj (-a) * 0) - (0 - -a) * (-(conj (-a) * 1))) / (1 - conj (-a) * 0) ^ 2 =
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← one_sub_conj_mul_self]
      simp
      ring
    rw [h2] at h1
    exact h1
  have hF : DifferentiableOn ℂ (fun ζ => (ψ (diskShift (-a) ζ) - ψ a) / A) (ball 0 1) :=
    ((hψ.comp (diskShift.differentiableOn ha') (diskShift.mapsTo ha')).sub_const _).div_const _
  have hFi : InjOn (fun ζ => (ψ (diskShift (-a) ζ) - ψ a) / A) (ball 0 1) := fun x hx y hy hxy => by
    have h1 := sub_left_inj.mp ((div_left_inj₀ hA0).mp hxy)
    exact (diskShift.leftInvOn ha').injOn hx hy
      (hinj (diskShift.mapsTo ha' hx) (diskShift.mapsTo ha' hy) h1)
  have hFd : deriv (fun ζ => (ψ (diskShift (-a) ζ) - ψ a) / A) 0 = 1 := by
    have h1 : HasDerivAt ψ (deriv ψ a) (diskShift (-a) 0) := by
      rw [hS0]; exact hψ.hasDerivAt (isOpen_ball.mem_nhds ha)
    have h2 := ((h1.comp 0 hSd).sub_const (ψ a)).div_const A
    have h3 : deriv ψ a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / A = 1 := by
      rw [hA, mul_comm, div_self hA0]
    rw [h3] at h2
    exact h2.deriv
  have hK := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter _ hF hFi
    (by simp [hS0]) hFd
  by_contra! hcon
  have hq : -ψ a / A ∈ ball (0 : ℂ) (1 / 4 : ℝ) := by
    have h1 : ‖A‖ = (1 - ‖a‖ ^ 2) * ‖deriv ψ a‖ := by
      rw [hA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball_zero_iff, norm_div, norm_neg, h1, div_lt_iff₀ (by
      have := norm_pos_iff.mpr hda; positivity)]
    linarith
  obtain ⟨ζ, hζ, h⟩ := hK hq
  have h1 := (div_left_inj₀ hA0).mp h
  refine h0 _ (diskShift.mapsTo ha' hζ) ?_
  linear_combination h1

/-- The growth estimate for a nonvanishing injective function. -/
private theorem norm_le_of_nonvanishing {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : ‖ψ z‖ ≤ 4 * ‖ψ 0‖ / (1 - ‖z‖) ^ 2 := by
  obtain ⟨ζ, hζ, hzζ⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ z = (‖z‖ : ℂ) * ζ :=
    ⟨exp (arg z * I), Complex.norm_exp_ofReal_mul_I _, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  have hmem : ∀ r ∈ Ico (0 : ℝ) 1, (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := fun r hr => by
    rw [mem_ball_zero_iff, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact hr.2
  have hN : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt (fun r : ℝ => ‖ψ (r * ζ)‖ ^ 2)
      (2 * inner ℝ (ψ (r * ζ)) (deriv ψ (r * ζ) * ζ)) r := fun r hr => by
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * ζ) ζ r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const ζ
    exact ((hψ.hasDerivAt (isOpen_ball.mem_nhds (hmem r hr))).comp r h1).norm_sq
  have hq : ∀ r ∈ Ico (0 : ℝ) 1, HasDerivAt (fun r : ℝ => ((1 - r) / (1 + r)) ^ 4)
      (-(8 / (1 - r ^ 2)) * ((1 - r) / (1 + r)) ^ 4) r := fun r hr => by
    have p1 : 0 < 1 - r := by linarith [hr.2]
    have p2 : 0 < 1 + r := by linarith [hr.1]
    have h1 := ((((hasDerivAt_id' r).const_sub 1).fun_div ((hasDerivAt_id' r).const_add 1)
      p2.ne').fun_pow 4)
    convert h1 using 1
    have n1 : 1 - r ≠ 0 := p1.ne'
    have n2 : 1 + r ≠ 0 := p2.ne'
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring, show (4 - 1 : ℕ) = 3 from rfl]
    push_cast
    field_simp
    ring
  have hM := fun r hr => (hN r hr).mul (hq r hr)
  have hanti : AntitoneOn ((fun r : ℝ => ‖ψ (r * ζ)‖ ^ 2) * fun r : ℝ => ((1 - r) / (1 + r)) ^ 4)
      (Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1)
      (fun r hr => (hM r hr).continuousAt.continuousWithinAt) (fun r hr => ?_) fun r hr => ?_
    · rw [interior_Ico] at hr
      exact (hM r (Ioo_subset_Ico_self hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hr
      have hr' := Ioo_subset_Ico_self hr
      rw [(hM r hr').deriv]
      have k1 := norm_deriv_le_of_nonvanishing hψ hinj h0 (hmem r hr')
      have k2 : ‖(r : ℂ) * ζ‖ = r := by
        rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr'.1]
      rw [k2] at k1
      have k3 : inner ℝ (ψ (r * ζ)) (deriv ψ (r * ζ) * ζ) ≤ ‖ψ (r * ζ)‖ * ‖deriv ψ (r * ζ)‖ := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [norm_mul, hζ, mul_one]
      have p3 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have k4 : 2 * inner ℝ (ψ (r * ζ)) (deriv ψ (r * ζ) * ζ) ≤
          ‖ψ (r * ζ)‖ ^ 2 * (8 / (1 - r ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ p3]
        nlinarith [norm_nonneg (ψ (r * ζ)), mul_le_mul_of_nonneg_left k1 (norm_nonneg (ψ (r * ζ)))]
      have k5 : 0 ≤ ((1 - r) / (1 + r)) ^ 4 := by
        have : 0 < 1 - r := by linarith [hr.2]
        have : 0 < 1 + r := by linarith [hr.1]
        positivity
      nlinarith [mul_le_mul_of_nonneg_right k4 k5]
  have hz1 := mem_ball_zero_iff.mp hz
  have h1 := hanti ⟨le_rfl, one_pos⟩ (⟨norm_nonneg z, hz1⟩ : ‖z‖ ∈ Ico (0 : ℝ) 1) (norm_nonneg z)
  simp only [Pi.mul_apply, ← hzζ] at h1
  have p1 : 0 < 1 - ‖z‖ := by linarith
  have p2 : 0 < 1 + ‖z‖ := by linarith [norm_nonneg z]
  have h2 : (‖ψ z‖ * ((1 - ‖z‖) / (1 + ‖z‖)) ^ 2) ^ 2 ≤ ‖ψ 0‖ ^ 2 := by
    calc (‖ψ z‖ * ((1 - ‖z‖) / (1 + ‖z‖)) ^ 2) ^ 2
        = ‖ψ z‖ ^ 2 * ((1 - ‖z‖) / (1 + ‖z‖)) ^ 4 := by ring
      _ ≤ _ := h1
      _ = ‖ψ 0‖ ^ 2 := by simp
  have h3 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h3
  rw [le_div_iff₀ (by positivity)]
  have h4 : (1 + ‖z‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
  nlinarith [mul_le_mul_of_nonneg_left h4 (norm_nonneg (ψ 0))]

/-- The Dirichlet series of a square root of a nonvanishing injective function. -/
private theorem tsum_nat_mul_le {ψ h : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0)
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hhψ : ∀ z ∈ ball (0 : ℂ) 1, h z ^ 2 = ψ z)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∑' n : ℕ, ENNReal.ofReal (Real.pi * (n * (‖taylorCoeff h n‖ ^ 2 * ρ ^ (2 * n)))) ≤
      ENNReal.ofReal (4 * ‖ψ 0‖ * Real.pi / (1 - ρ) ^ 2) := by
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.1.ne'
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ ‖(ρ : ℂ) * z‖ ≤ ρ := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have h1 : ‖(ρ : ℂ) * z‖ = ρ * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ.1]
    rw [mem_ball_zero_iff, h1]
    constructor <;> nlinarith [hρ.1, hρ.2, norm_nonneg z]
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => h (ρ * w)) (deriv h (ρ * z) * ρ) z :=
    fun z hz => by
      have h1 : HasDerivAt (fun w : ℂ => (ρ : ℂ) * w) ρ z := by
        simpa using (hasDerivAt_id' z).const_mul (ρ : ℂ)
      exact (hh.hasDerivAt (isOpen_ball.mem_nhds (hmaps z hz).1)).comp z h1
  have hhi : InjOn (fun w => h (ρ * w)) (ball 0 1) := fun x hx y hy hxy => by
    have h1 := congrArg (· ^ 2) hxy
    simp only [hhψ _ (hmaps x hx).1, hhψ _ (hmaps y hy).1] at h1
    exact mul_left_cancel₀ hρC (hinj (hmaps x hx).1 (hmaps y hy).1 h1)
  have hvol := lintegral_image_eq_lintegral_norm_deriv_sq_mul measurableSet_ball hderiv hhi
    (fun _ => 1)
  simp only [mul_one, lintegral_one, Measure.restrict_apply_univ] at hvol
  have hsub : (fun w => h (ρ * w)) '' ball 0 1 ⊆
      closedBall 0 (Real.sqrt (4 * ‖ψ 0‖) / (1 - ρ)) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1ρ : 0 < 1 - ρ := by linarith [hρ.2]
    have h1 : ‖h (ρ * z)‖ ^ 2 ≤ 4 * ‖ψ 0‖ / (1 - ρ) ^ 2 := by
      rw [← norm_pow, hhψ _ (hmaps z hz).1]
      refine (norm_le_of_nonvanishing hψ hinj h0 (hmaps z hz).1).trans ?_
      refine div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ h1ρ.le (by linarith [(hmaps z hz).2]) 2)
    rw [mem_closedBall_zero_iff]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rwa [div_pow, Real.sq_sqrt (by positivity)]
  have hvol2 : volume ((fun w => h (ρ * w)) '' ball 0 1) ≤
      ENNReal.ofReal (4 * ‖ψ 0‖ * Real.pi / (1 - ρ) ^ 2) := by
    have h1ρ : 0 < 1 - ρ := by linarith [hρ.2]
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), div_pow,
      Real.sq_sqrt (by positivity), ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine le_trans (le_of_eq ?_) (hvol ▸ hvol2)
  have hE : DifferentiableOn ℂ (fun w => (0 : ℂ) * h w + 1 * (w * deriv h w)) (ball 0 1) :=
    (hh.const_mul _).add ((differentiableOn_id.mul (hh.deriv isOpen_ball)).const_mul _)
  have hρr : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < ρ * r ∧ ρ * r < 1 := fun r hr =>
    ⟨mul_pos hρ.1 hr.1, by nlinarith [hρ.1, hρ.2, hr.1, hr.2]⟩
  have hae : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv h (ρ * z) * ρ‖ ^ 2) =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖z‖ ^ (-2 : ℝ) *
        ‖(0 : ℂ) * h (ρ * z) + 1 * ((ρ * z) * deriv h (ρ * z))‖ ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))] with z hz
    have hz0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    congr 1
    rw [Real.rpow_neg (norm_nonneg z), zero_mul, zero_add, one_mul]
    norm_cast
    simp only [norm_mul]
    field_simp
  have hcont : ContinuousOn (fun z : ℂ => (0 : ℂ) * h (ρ * z) + 1 * ((ρ * z) * deriv h (ρ * z)))
      {z | ‖z‖ ∈ Ioo (0 : ℝ) 1} :=
    hE.continuousOn.comp (g := fun w => (0 : ℂ) * h w + 1 * (w * deriv h w))
      (f := fun z : ℂ => (ρ : ℂ) * z) (by fun_prop) fun z hz =>
        (hmaps z (mem_ball_zero_iff.mpr hz.2)).1
  rw [hae, lintegral_ball_eq_tsum (u := fun z => ‖(0 : ℂ) * h (ρ * z) +
      1 * ((ρ * z) * deriv h (ρ * z))‖ ^ 2) (w := fun r => r ^ (-2 : ℝ))
    (F := fun n r => (n * ‖taylorCoeff h n‖) ^ 2 * (ρ * r) ^ (2 * n))
    (hcont.norm.pow 2)
    (fun z _ => sq_nonneg _) (by fun_prop) (fun r hr => Real.rpow_nonneg hr.1.le _)
    (fun n => by fun_prop)
    (fun n r hr => mul_nonneg (sq_nonneg _) (pow_nonneg (hρr r hr).1.le _))
    (fun r hr => by
      have h1 := hasSum_circleAverage_norm_sq hE (hρr r hr).1 (hρr r hr).2
      rw [← circleAverage_dilate] at h1
      refine h1.congr_fun fun n => ?_
      rw [taylorCoeff_euler hh, zero_add, one_mul, norm_mul, Complex.norm_natCast])]
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (-1 : ℝ) < 2 * n - 1 := by linarith
  have hρ0 := hρ.1
  rw [show Real.pi * (n * (‖taylorCoeff h n‖ ^ 2 * ρ ^ (2 * n))) =
    2 * Real.pi * (n * ‖taylorCoeff h n‖) ^ 2 * ρ ^ (2 * n) * (1 / (2 * n - 1 + 1)) by
      rw [sub_add_cancel]; field_simp, ENNReal.ofReal_mul (by positivity), ← lintegral_rpow he,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : r ^ (2 * (n : ℝ) - 1) = r * r ^ (-2 : ℝ) * r ^ (2 * n) := by
    rw [show 2 * (n : ℝ) - 1 = 1 + -2 + ((2 * n : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hr.1, Real.rpow_add hr.1, Real.rpow_one, Real.rpow_natCast]
  rw [h1, mul_pow ρ r]
  ring

private theorem integrableOn_one_sub_rpow {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun r : ℝ => (1 - r) ^ β) (Ioo 0 1) := by
  have h1 := (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := 1)).comp_sub_left 1
  rw [sub_zero, sub_self] at h1
  exact h1.symm.1.mono_set Ioo_subset_Ioc_self

/-- Integration by parts for the radial weights. -/
private theorem integral_pow_mul_one_sub_rpow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (1 + ε) * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * (1 - r) ^ ε =
      (2 * n + 1) * ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n) * (1 - r) ^ (1 + ε) := by
  have hc1 : Continuous fun r : ℝ => (1 - r) ^ ε :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hε.le
  have hc2 : Continuous fun r : ℝ => (1 - r) ^ (1 + ε) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith)
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r ^ (2 * n + 1) * (1 - r) ^ (1 + ε))
      ((2 * n + 1) * (r ^ (2 * n) * (1 - r) ^ (1 + ε)) -
        (1 + ε) * (r ^ (2 * n + 1) * (1 - r) ^ ε)) r := fun r _ => by
    have h1 := (hasDerivAt_pow (2 * n + 1) r).mul
      (((hasDerivAt_id' r).const_sub 1).rpow_const (p := 1 + ε) (Or.inr (by linarith)))
    convert h1 using 1
    rw [add_sub_cancel_left, Nat.add_sub_cancel]
    push_cast
    ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, sub_self, Real.zero_rpow (by linarith)] at h2
  simp at h2
  linarith

/-- A nonvanishing injective function is integrable against positive powers of the boundary
distance. -/
private theorem lintegral_norm_mul_one_sub_lt_top {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖ψ z‖) < ∞ := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨L, hL, -, hexp⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball 0 1 ψ
    hψ h0 (Complex.log (ψ 0)) (Complex.exp_log (h0 0 h00)) h00
  set h : ℂ → ℂ := fun z => Complex.exp (L z / 2) with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) := (hL.div_const 2).cexp
  have hhψ : ∀ z ∈ ball (0 : ℂ) 1, h z ^ 2 = ψ z := fun z hz => by
    rw [hh, ← Complex.exp_nat_mul, ← hexp z hz]; congr 1; push_cast; ring
  set Y : ℕ → ℝ := fun n => ‖taylorCoeff h n‖ ^ 2 with hY
  have hY0 : ∀ n, 0 ≤ Y n := fun n => sq_nonneg _
  have hc1 : Continuous fun r : ℝ => (1 - r) ^ ε :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hε.le
  have hc2 : Continuous fun r : ℝ => (1 - r) ^ (1 + ε) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith)
  set I : ℕ → ℝ := fun n => ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n + 1) * (1 - r) ^ ε with hI
  set J : ℕ → ℝ := fun n => ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * n) * (1 - r) ^ (1 + ε) with hJ
  have hp : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ β : ℝ, 0 ≤ (1 - r) ^ β := fun r hr β =>
    Real.rpow_nonneg (by linarith [hr.2]) β
  have hI1 : ∀ n, ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n + 1) * (1 - r) ^ ε) =
      ENNReal.ofReal (I n) := fun n => by
    refine (ofReal_integral_eq_lintegral_ofReal ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun r hr => mul_nonneg (pow_nonneg hr.1.le _) (hp r hr _)))).symm
    exact ((by fun_prop : Continuous fun r : ℝ => r ^ (2 * n + 1) * (1 - r) ^ ε).integrableOn_Icc
      (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hJ1 : ∀ n, ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n) * (1 - r) ^ (1 + ε)) =
      ENNReal.ofReal (J n) := fun n => by
    refine (ofReal_integral_eq_lintegral_ofReal ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun r hr => mul_nonneg (pow_nonneg hr.1.le _) (hp r hr _)))).symm
    exact ((by fun_prop : Continuous fun r : ℝ => r ^ (2 * n) * (1 - r) ^ (1 + ε)).integrableOn_Icc
      (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hJ0 : ∀ n, 0 ≤ J n := fun n => setIntegral_nonneg measurableSet_Ioo fun r hr =>
    mul_nonneg (pow_nonneg hr.1.le _) (hp r hr _)
  have hI0 : ∀ n, 0 ≤ I n := fun n => setIntegral_nonneg measurableSet_Ioo fun r hr =>
    mul_nonneg (pow_nonneg hr.1.le _) (hp r hr _)
  have hIJ : ∀ n, 1 ≤ n → I n ≤ 3 * n * J n := fun n hn => by
    have h1 := integral_pow_mul_one_sub_rpow hε n
    change (1 + ε) * I n = (2 * n + 1) * J n at h1
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [hI0 n, hJ0 n, mul_nonneg hε.le (hI0 n), mul_nonneg (sub_nonneg.mpr h2) (hJ0 n)]
  have hstart : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖ψ z‖) =
      ∑' n, ENNReal.ofReal (2 * Real.pi * Y n * I n) := by
    rw [setLIntegral_congr_fun (g := fun z => ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖h z‖ ^ 2))
        measurableSet_ball fun z hz => by simp only [← hhψ z hz, norm_pow],
      lintegral_ball_eq_tsum (u := fun z => ‖h z‖ ^ 2) (w := fun r => (1 - r) ^ ε)
        (F := fun n r => Y n * r ^ (2 * n))
        ((hhd.continuousOn.mono (show {z : ℂ | ‖z‖ ∈ Ioo (0 : ℝ) 1} ⊆ ball 0 1 from
          fun z hz => mem_ball_zero_iff.mpr hz.2)).norm.pow 2)
        (fun z _ => sq_nonneg _) (by fun_prop) (fun r hr => hp r hr _) (fun n => by fun_prop)
        (fun n r hr => mul_nonneg (hY0 n) (pow_nonneg hr.1.le _))
        (fun r hr => hasSum_circleAverage_norm_sq hhd hr.1 hr.2)]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul (by have := hY0 n; positivity), ← hI1,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun r => ?_
    rw [← ENNReal.ofReal_mul (by have := hY0 n; positivity)]
    congr 1
    ring
  have hterm : ∀ n, ENNReal.ofReal (2 * Real.pi * Y n * I n) ≤
      (if n = 0 then ENNReal.ofReal (2 * Real.pi * Y 0 * I 0) else 0) +
        ENNReal.ofReal (6 * (Real.pi * (n * Y n)) * J n) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ite_eq_right hn.ne', zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 ≤ 2 * Real.pi * Y n := by have := hY0 n; positivity
      nlinarith [mul_le_mul_of_nonneg_left (hIJ n hn) h1]
  have hsecond : ∑' n : ℕ, ENNReal.ofReal (6 * (Real.pi * (n * Y n)) * J n) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (6 * (1 - r) ^ (1 + ε)) *
        ∑' n : ℕ, ENNReal.ofReal (Real.pi * (n * (Y n * r ^ (2 * n)))) := by
    have h1 : ∀ n : ℕ, ENNReal.ofReal (6 * (Real.pi * (n * Y n)) * J n) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (6 * (1 - r) ^ (1 + ε)) *
          ENNReal.ofReal (Real.pi * (n * (Y n * r ^ (2 * n)))) := fun n => by
      rw [ENNReal.ofReal_mul (by have := hY0 n; positivity), ← hJ1,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      rw [← ENNReal.ofReal_mul (by have := hY0 n; positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hp r hr _))]
      congr 1
      ring
    rw [tsum_congr h1, ← lintegral_tsum fun n => by fun_prop]
    exact lintegral_congr fun r => ENNReal.tsum_mul_left
  have hthird : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (6 * (1 - r) ^ (1 + ε)) *
        ∑' n : ℕ, ENNReal.ofReal (Real.pi * (n * (Y n * r ^ (2 * n)))) ≤
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (24 * ‖ψ 0‖ * Real.pi * (1 - r) ^ (ε - 1)) := by
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    refine (mul_le_mul_right (tsum_nat_mul_le hψ hinj h0 hhd hhψ hr) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (hp r hr _))]
    congr 1
    have h1 : 0 < 1 - r := by linarith [hr.2]
    have h2 : (1 - r) ^ (1 + ε) = (1 - r) ^ (ε - 1) * (1 - r) ^ 2 := by
      rw [show 1 + ε = ε - 1 + ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add h1,
        Real.rpow_natCast]
    rw [h2]
    field_simp
    ring
  have hfourth : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (24 * ‖ψ 0‖ * Real.pi * (1 - r) ^ (ε - 1)) <
      ∞ := by
    refine Integrable.lintegral_lt_top ?_
    exact (integrableOn_one_sub_rpow (by linarith)).const_mul _
  calc ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖ψ z‖)
      = ∑' n, ENNReal.ofReal (2 * Real.pi * Y n * I n) := hstart
    _ ≤ ∑' n, ((if n = 0 then ENNReal.ofReal (2 * Real.pi * Y 0 * I 0) else 0) +
        ENNReal.ofReal (6 * (Real.pi * (n * Y n)) * J n)) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 * Real.pi * Y 0 * I 0) +
        ∑' n : ℕ, ENNReal.ofReal (6 * (Real.pi * (n * Y n)) * J n) := by
      rw [tsum_add, tsum_ite_eq]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        hsecond ▸ hthird.trans_lt hfourth⟩

/-- Integrability of the powers of the derivative of an injective function below `2 / 3`. -/
private theorem lintegral_pos_power_lt_top {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn φ (ball 0 1)) {t : ℝ} (ht : 0 < t) (ht1 : t < 2 / 3) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv φ z‖ ^ t) < ∞ := by
  obtain ⟨w₀, hw₀⟩ := exists_omitted_value hφ hinj
  set ψ : ℂ → ℂ := fun z => φ z - w₀ with hψdef
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := hφ.sub_const w₀
  have hψi : InjOn ψ (ball 0 1) := fun x hx y hy h => hinj hx hy (sub_left_inj.mp h)
  have hψ0 : ∀ z ∈ ball (0 : ℂ) 1, ψ z ≠ 0 := fun z hz => sub_ne_zero.mpr (hw₀ z hz)
  have hψd : ∀ z, deriv ψ z = deriv φ z := fun z => deriv_sub_const w₀
  have hinv : 1 < 1 / t - 1 / 2 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ ht]; linarith
  set a : ℝ := (1 + (1 / t - 1 / 2)) / 2 with ha
  have ha1 : 1 < a := by rw [ha]; linarith
  have hat : a * t < 1 - t / 2 := by
    have h1 : a < 1 / t - 1 / 2 := by rw [ha]; linarith
    have h2 := mul_lt_mul_of_pos_right h1 ht
    rwa [sub_mul, one_div_mul_cancel ht.ne', show 1 / 2 * t = t / 2 by ring] at h2
  set c : ℝ := 1 - t / 2 - a * t with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hat0 : 0 < a * t := by positivity
  set ε : ℝ := c / (2 * (a * t)) with hε
  have hε0 : 0 < ε := by positivity
  have hεt : ε * (a * t) = c / 2 := by rw [hε]; field_simp
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv φ z‖ ^ t) ≤
      (ENNReal.ofReal (‖deriv ψ z‖ ^ 2) * ENNReal.ofReal ((1 + ‖ψ z‖) ^ (-(2 * a))) +
        (1 + ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖ψ z‖))) +
        ENNReal.ofReal ((1 - ‖z‖) ^ (-(1 / 2) : ℝ) * 1) := fun z hz => by
    have h1 : 0 < 1 - ‖z‖ := by linarith [mem_ball_zero_iff.mp hz]
    have h2 : 0 < 1 + ‖ψ z‖ := by positivity
    have h3 := norm_nonneg (deriv ψ z)
    set X := ‖deriv ψ z‖ ^ 2 * (1 + ‖ψ z‖) ^ (-(2 * a)) with hX
    set Y := (1 + ‖ψ z‖) * (1 - ‖z‖) ^ ε with hY
    set Z := (1 - ‖z‖) ^ (-(1 / 2) : ℝ) with hZ
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hZ0 : 0 ≤ Z := by positivity
    have h4 := Real.geom_mean_le_arith_mean3_weighted (w₁ := t / 2) (w₂ := a * t) (w₃ := c)
      (by positivity) hat0.le hc0.le hX0 hY0 hZ0 (by rw [hc]; ring)
    have h5 : X ^ (t / 2) * Y ^ (a * t) * Z ^ c = ‖deriv φ z‖ ^ t := by
      have e1 : X ^ (t / 2) = ‖deriv ψ z‖ ^ t * (1 + ‖ψ z‖) ^ (-(a * t)) := by
        rw [hX, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul h3, ← Real.rpow_mul h2.le]
        congr 2 <;> push_cast <;> ring
      have e2 : Y ^ (a * t) = (1 + ‖ψ z‖) ^ (a * t) * (1 - ‖z‖) ^ (c / 2) := by
        rw [hY, Real.mul_rpow h2.le (by positivity), ← Real.rpow_mul h1.le, hεt]
      have e3 : Z ^ c = (1 - ‖z‖) ^ (-(c / 2)) := by
        rw [hZ, ← Real.rpow_mul h1.le]; congr 1; ring
      rw [e1, e2, e3, Real.rpow_neg h2.le, Real.rpow_neg h1.le, hψd]
      have k1 : (1 + ‖ψ z‖) ^ (a * t) ≠ 0 := (Real.rpow_pos_of_pos h2 _).ne'
      have k2 : (1 - ‖z‖) ^ (c / 2) ≠ 0 := (Real.rpow_pos_of_pos h1 _).ne'
      field_simp
    have h6 : ‖deriv φ z‖ ^ t ≤ X + (1 + (1 - ‖z‖) ^ ε * ‖ψ z‖) + Z * 1 := by
      rw [← h5]
      refine h4.trans ?_
      have k1 : t / 2 * X ≤ X := mul_le_of_le_one_left hX0 (by linarith)
      have k2 : a * t * Y ≤ Y := mul_le_of_le_one_left hY0 (by linarith)
      have k3 : c * Z ≤ Z := mul_le_of_le_one_left hZ0 (by rw [hc]; linarith)
      have k4 : (1 - ‖z‖) ^ ε ≤ 1 := Real.rpow_le_one h1.le (by linarith [norm_nonneg z]) hε0.le
      have k5 : Y = (1 - ‖z‖) ^ ε + (1 - ‖z‖) ^ ε * ‖ψ z‖ := by rw [hY]; ring
      linarith
    refine (ENNReal.ofReal_le_ofReal h6).trans (le_of_eq ?_)
    have k6 : 0 ≤ (1 - ‖z‖) ^ ε * ‖ψ z‖ := by positivity
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hX0 (by positivity),
      ENNReal.ofReal_add zero_le_one k6, ENNReal.ofReal_one, hX, ENNReal.ofReal_mul (by positivity)]
  have hXfin : ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (‖deriv ψ z‖ ^ 2) * ENNReal.ofReal ((1 + ‖ψ z‖) ^ (-(2 * a))) < ∞ := by
    rw [← lintegral_image_eq_lintegral_norm_deriv_sq_mul measurableSet_ball
      (fun z hz => hψ.hasDerivAt (isOpen_ball.mem_nhds hz)) hψi
      (fun v => ENNReal.ofReal ((1 + ‖v‖) ^ (-(2 * a))))]
    refine (setLIntegral_le_lintegral _ _).trans_lt (finite_integral_one_add_norm ?_)
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  have hZfin : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖z‖) ^ (-(1 / 2) : ℝ) * 1) < ∞ := by
    rw [lintegral_ball_radial (u := fun _ => 1) (w := fun r => (1 - r) ^ (-(1 / 2) : ℝ))
      continuousOn_const (fun _ _ => zero_le_one) (by fun_prop)
      (fun r hr => Real.rpow_nonneg (by linarith [hr.2]) _)]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun r hr => ?_)
      (((integrableOn_one_sub_rpow (β := -(1 / 2)) (by norm_num)).const_mul
        (2 * Real.pi)).lintegral_lt_top)
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ (1 - r) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith [hr.2]) _
    rw [Real.circleAverage_const, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h1 hr.2.le) Real.two_pi_pos.le
  have hψm : AEMeasurable ψ (volume.restrict (ball 0 1)) :=
    hψ.continuousOn.aemeasurable measurableSet_ball
  have hm1 : AEMeasurable (fun z => ENNReal.ofReal (‖deriv ψ z‖ ^ 2) *
      ENNReal.ofReal ((1 + ‖ψ z‖) ^ (-(2 * a)))) (volume.restrict (ball 0 1)) := by
    have := measurable_deriv ψ
    fun_prop
  have hm2 : AEMeasurable (fun z : ℂ => 1 + ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖ψ z‖))
      (volume.restrict (ball 0 1)) := by fun_prop
  have hm3 : AEMeasurable (fun z : ℂ => ENNReal.ofReal (‖deriv ψ z‖ ^ 2) *
      ENNReal.ofReal ((1 + ‖ψ z‖) ^ (-(2 * a))) + (1 + ENNReal.ofReal ((1 - ‖z‖) ^ ε * ‖ψ z‖)))
      (volume.restrict (ball 0 1)) := hm1.add hm2
  refine (setLIntegral_mono' measurableSet_ball hpt).trans_lt ?_
  rw [lintegral_add_left' hm3, lintegral_add_left' hm1,
    lintegral_add_left' aemeasurable_const]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hXfin, ENNReal.add_lt_top.mpr ⟨?_,
    lintegral_norm_mul_one_sub_lt_top hψ hψi hψ0 hε0⟩⟩, hZfin⟩
  rw [lintegral_one, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

/-! ### The conjecture -/

/-- Universal integrability at `p` follows from the disc estimate at `2 - p` for inverse maps. -/
private theorem universalIntegrability_of_disc {p : ℝ}
    (h : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv f z‖ ^ (2 - p)) < ∞) :
    UniversalIntegrability p := by
  rintro Omega phi ⟨⟨hO, -, -⟩, hbij, hd⟩
  have hdiff : DifferentiableOn ℂ phi Omega := fun z hz => (hd z hz).1.differentiableWithinAt
  set f := Function.invFunOn phi Omega with hf
  have hfm : ∀ z ∈ ball (0 : ℂ) 1, f z ∈ Omega ∧ phi (f z) = z := fun z hz =>
    ⟨Function.invFunOn_mem (hbij.surjOn hz), Function.invFunOn_eq (hbij.surjOn hz)⟩
  have hfd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt f (deriv phi (f z))⁻¹ z := fun z hz => by
    have := Complex.hasDerivAt_invFunOn hO hdiff hbij.injOn (hfm z hz).1
    rwa [(hfm z hz).2] at this
  have hfi : InjOn f (ball 0 1) := fun x hx y hy hxy => by
    rw [← (hfm x hx).2, hxy, (hfm y hy).2]
  have himg : f '' ball 0 1 = Omega := by
    refine Subset.antisymm (image_subset_iff.mpr fun z hz => (hfm z hz).1) fun w hw => ?_
    exact ⟨phi w, hbij.mapsTo hw, hbij.injOn.leftInvOn_invFunOn hw⟩
  have hfin := h f (fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt) hfi
  rw [DerivativeIntegrable, derivativePowerIntegral, ← himg,
    lintegral_image_eq_lintegral_norm_deriv_sq_mul measurableSet_ball hfd hfi]
  refine lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun z hz => ?_)) hfin
  have h1 : 0 < ‖deriv phi (f z)‖ := norm_pos_iff.mpr (hd _ (hfm z hz).1).2
  change ENNReal.ofReal (‖(deriv phi (f z))⁻¹‖ ^ 2) * ENNReal.ofReal (‖deriv phi (f z)‖ ^ p) = _
  rw [(hfd z hz).deriv, ← ENNReal.ofReal_mul (by positivity), norm_inv, Real.inv_rpow h1.le,
    ← Real.rpow_neg h1.le, neg_sub, Real.rpow_sub h1, inv_pow, Real.rpow_ofNat, inv_mul_eq_div]

/--
**Brennan's conjecture holds (claim).** `conjecture` in full, as a statement: for every `p` with
`4 / 3 < p < 4`, every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points
in the extended complex plane (`AdmissibleDomain`) and every conformal map `phi` of `Omega` onto the
unit disk (`IsConformalEquivToUnitDisk`), the area integral of `‖deriv phi‖ ^ p` over `Omega` is
finite (`UniversalIntegrability`). This is Brennan's conjecture.

Brennan posed the conjecture and extended the known range to `4 / 3 < p < p0` for some `p0 > 3`, as
Bertilsson's thesis reports (§1.1, p. 5); the same page credits the close-to-convex case to Dahlberg
and Lewis (integrability for `4 / 3 < p < 4`), and the thesis gives the range `4 / 3 < p < 3.421`
(§7.3, p. 101). OpenAI's unrefereed preprint (2026) claims a proof of the statement above, and the
preprint of Binder, Ivrii, Prause and Smirnov (16 October 2026, unrefereed) claims a shorter proof
of a stronger statement.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261, and §7.3, p. 101; OpenAI (2026), unrefereed
preprint,
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
I. Binder, O. Ivrii, I. Prause and S. Smirnov, Brennan's conjecture and the universal integral means
spectrum, arXiv:2610.23853 (16 October 2026, unrefereed), abstract.
-/
theorem conjecture_holds : conjecture := by
  intro p hp hp4
  refine universalIntegrability_of_disc fun f hf hinj => ?_
  rcases lt_trichotomy p 2 with h | rfl | h
  · exact lintegral_pos_power_lt_top hf hinj (by linarith) (by linarith)
  · simp only [sub_self, Real.rpow_zero, ENNReal.ofReal_one, lintegral_one,
      Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  · have h1 := lintegral_neg_power_lt_top hf hinj (m₀ := (p - 2) / 2) (by linarith) (by linarith)
    rwa [show -(2 * ((p - 2) / 2)) = 2 - p by ring] at h1

end MathlibExt.Analysis.BrennanIntegrabilityWanted
