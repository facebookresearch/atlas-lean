/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Banach's Problem 186

This module proves `banach186_orthonormal_system_divergent_ae`: there is a complete orthonormal
system on `[0, 1]` such that, for every continuous function that does not vanish identically on
`[0, 1]`, the partial sums of its Fourier series are unbounded almost everywhere.

The system consists of the vectors `a i + b i` and `a i - b i`. The `a i` are nonnegative bumps
on small sets, and the `b i` form finite Haar trees built by repeated bisection, so the
differences of matching windows of partial sums are large. Infinitely many indices are kept
free, and a Hilbert basis extension fills them in, which makes the system complete.
-/

@[expose] public section

namespace MathlibExt.Analysis.FunctionalAnalysis.ScottishBook186Wanted

section Helpers

open MeasureTheory Finset

private noncomputable abbrev μ := volume.restrict (Set.Icc (0 : ℝ) 1)

private noncomputable def pairing (u v : ℝ → ℝ) := ∫ x, u x * v x ∂μ

open scoped RealInnerProductSpace

private noncomputable abbrev RealL2 := Lp ℝ 2 μ

private lemma inner_pair {u v : ℝ → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    ⟪hu.toLp u, hv.toLp v⟫ = pairing u v := by
  rw [L2.inner_def, pairing]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply, mul_comm]

private lemma basis_countable {w : Set RealL2} (b : HilbertBasis w ℝ RealL2) :
    Countable w := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hinj : Function.Injective b := b.orthonormal.linearIndependent.injective
  have : DiscreteTopology (Set.range b) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    rintro ⟨_, i, rfl⟩
    have he : ({⟨b i, i, rfl⟩} : Set (Set.range b)) =
        {y : Set.range b | ⟪(y : RealL2), b i⟫ ≠ 0} := by
      ext ⟨_, j, rfl⟩
      have hy := orthonormal_iff_ite.mp b.orthonormal j i
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hy]
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
        intro h
        exact hji (hinj (congrArg Subtype.val h))
    rw [he]
    exact isOpen_ne_fun (continuous_subtype_val.inner continuous_const) continuous_const
  have : Countable (Set.range b) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  exact Function.Injective.countable (f := fun i => (⟨b i, i, rfl⟩ : Set.range b))
    fun i j h => hinj (congrArg Subtype.val h)

/-- Use the reserved indices to enumerate both the old vectors at those indices and
all the additional vectors in a Hilbert basis extension. -/
private lemma fill {ι : Type*} [Countable ι] (u : ℕ → ι) (hu : Function.Injective u)
    (R : Set ℕ) (hr : R.Infinite) : ∃ e : ℕ ≃ ι, ∀ i ∉ R, e i = u i := by
  classical
  have : Infinite R := hr.to_subtype
  let p := fun i => i ∉ R
  let v : {i // p i} → ι := fun i => u i
  have hv : Function.Injective v := fun _ _ h => Subtype.ext (hu h)
  let q := fun x => x ∈ Set.range v
  have : Infinite {i // ¬ p i} :=
    Infinite.of_injective (fun i : R => (⟨i, not_not.mpr i.property⟩ : {i // ¬ p i}))
      (fun _ _ h => Subtype.ext (congrArg (fun j : {i // ¬ p i} => j.val) h))
  have hq (i : R) : ¬ q (u i) := by
    rintro ⟨j, hj⟩
    exact j.property ((hu hj).symm ▸ i.property)
  have : Infinite {x // ¬ q x} :=
    Infinite.of_injective (fun i : R => (⟨u i, hq i⟩ : {x // ¬ q x}))
      (fun _ _ h => Subtype.ext (hu (congrArg Subtype.val h)))
  obtain ⟨g⟩ : Nonempty ({i // ¬ p i} ≃ {x // ¬ q x}) := nonempty_equiv_of_countable
  let f : {i // p i} ≃ {x // q x} := Equiv.ofInjective v hv
  refine ⟨(Equiv.sumCompl p).symm.trans ((Equiv.sumCongr f g).trans (Equiv.sumCompl q)), ?_⟩
  intro i hi
  have hp : p i := hi
  simp [hp, f, v]
  rfl

private lemma complete_system (u : ℕ → ℝ → ℝ) (hm : ∀ i, MemLp (u i) 2 μ)
    (ho : ∀ i j, pairing (u i) (u j) = if i = j then 1 else 0)
    (R : Set ℕ) (hr : R.Infinite) :
    ∃ φ : ℕ → ℝ → ℝ, (∀ i ∉ R, φ i = u i) ∧ (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, pairing (φ i) (φ j) = if i = j then 1 else 0) ∧
      ∀ g : ℝ → ℝ, MemLp g 2 μ → (∀ i, pairing g (φ i) = 0) → g =ᵐ[μ] 0 := by
  classical
  let v : ℕ → RealL2 := fun i => (hm i).toLp (u i)
  have hv : Orthonormal ℝ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact (inner_pair (hm i) (hm j)).trans (ho i j)
  have hinj := hv.linearIndependent.injective
  obtain ⟨w, b, hw, hb⟩ :=
    ((orthonormal_subtype_range hinj).mpr hv).exists_hilbertBasis_extension
  have := basis_countable b
  let a : ℕ → w := fun i => ⟨v i, hw (Set.mem_range_self i)⟩
  obtain ⟨e, he⟩ := fill a (fun _ _ h => hinj (congrArg Subtype.val h)) R hr
  let φ : ℕ → ℝ → ℝ := fun i => if i ∈ R then ⇑(b (e i)) else u i
  have hφ (i) : MemLp (φ i) 2 μ := by
    unfold φ
    split
    · exact Lp.memLp _
    · exact hm i
  have hvφ (i) : (hφ i).toLp (φ i) = b (e i) := by
    by_cases hi : i ∈ R
    · simp [φ, hi, Lp.toLp_coeFn]
    · simp [φ, hi, he i hi, hb, a, v]
  refine ⟨φ, fun i hi => ite_eq_right hi, hφ, ?_, ?_⟩
  · intro i j
    rw [← inner_pair (hφ i) (hφ j), hvφ, hvφ, orthonormal_iff_ite.mp b.orthonormal]
    simp
  · intro g hg hz
    have hg0 : hg.toLp g = 0 := by
      apply b.repr.injective
      rw [map_zero]
      ext i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [b.repr_apply_apply, real_inner_comm, ← hvφ, inner_pair, hz]
      rfl
    exact (hg.toLp_eq_toLp_iff (MemLp.zero (μ := μ) (p := 2) (ε := ℝ))).mp
      (hg0.trans (MemLp.toLp_zero _).symm)

private lemma pairing_comm (u v : ℝ → ℝ) : pairing u v = pairing v u := by
  simp only [pairing, mul_comm]

private lemma pairing_add {u v w : ℝ → ℝ} (huv : Integrable (fun x => u x * v x) μ)
    (huw : Integrable (fun x => u x * w x) μ) :
    pairing u (v + w) = pairing u v + pairing u w := by
  simp only [pairing, Pi.add_apply, mul_add]
  exact integral_add huv huw

private lemma pairing_sub {u v w : ℝ → ℝ} (huv : Integrable (fun x => u x * v x) μ)
    (huw : Integrable (fun x => u x * w x) μ) :
    pairing u (v - w) = pairing u v - pairing u w := by
  simp only [pairing, Pi.sub_apply, mul_sub]
  exact integral_sub huv huw

/-- The two halves have squared norm one half, so their sums and differences have norm one. -/
private structure Halves where
  a : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  ha : ∀ i, MemLp (a i) 2 μ
  hb : ∀ i, MemLp (b i) 2 μ
  aa : ∀ i j, pairing (a i) (a j) = if i = j then 1 / 2 else 0
  bb : ∀ i j, pairing (b i) (b j) = if i = j then 1 / 2 else 0
  ab : ∀ i j, pairing (a i) (b j) = 0
  reserve : Set ℕ
  infinite : reserve.Infinite
  order : ℕ → ℕ ⊕ ℕ
  inj : Function.Injective order

private noncomputable def Halves.rotate (h : Halves) : ℕ ⊕ ℕ → ℝ → ℝ
  | .inl i => h.a i + h.b i
  | .inr i => h.a i - h.b i

private lemma Halves.mem (h : Halves) (i : ℕ ⊕ ℕ) : MemLp (h.rotate i) 2 μ := by
  cases i with
  | inl i => exact (h.ha i).add (h.hb i)
  | inr i => exact (h.ha i).sub (h.hb i)

private lemma Halves.ortho (h : Halves) (i j : ℕ ⊕ ℕ) :
    pairing (h.rotate i) (h.rotate j) = if i = j then 1 else 0 := by
  have ba (m n : ℕ) : pairing (h.b m) (h.a n) = 0 := by
    rw [pairing_comm, h.ab]
  have left (m : ℕ) (u : ℝ → ℝ) (hu : MemLp u 2 μ) :
      pairing (h.a m + h.b m) u = pairing (h.a m) u + pairing (h.b m) u := by
    rw [pairing_comm, pairing_add (hu.integrable_mul (h.ha m)) (hu.integrable_mul (h.hb m)),
      pairing_comm u, pairing_comm u]
  have right (m : ℕ) (u : ℝ → ℝ) (hu : MemLp u 2 μ) :
      pairing (h.a m - h.b m) u = pairing (h.a m) u - pairing (h.b m) u := by
    rw [pairing_comm, pairing_sub (hu.integrable_mul (h.ha m)) (hu.integrable_mul (h.hb m)),
      pairing_comm u, pairing_comm u]
  cases i <;> cases j <;>
    simp only [rotate, left _ _ ((h.ha _).add (h.hb _)), left _ _ ((h.ha _).sub (h.hb _)),
      right _ _ ((h.ha _).add (h.hb _)), right _ _ ((h.ha _).sub (h.hb _)),
      pairing_add ((h.ha _).integrable_mul (h.ha _)) ((h.ha _).integrable_mul (h.hb _)),
      pairing_add ((h.hb _).integrable_mul (h.ha _)) ((h.hb _).integrable_mul (h.hb _)),
      pairing_sub ((h.ha _).integrable_mul (h.ha _)) ((h.ha _).integrable_mul (h.hb _)),
      pairing_sub ((h.hb _).integrable_mul (h.ha _)) ((h.hb _).integrable_mul (h.hb _)),
      h.aa, h.bb, h.ab, ba, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false] <;>
    split <;> norm_num

private noncomputable def Halves.system (h : Halves) (n : ℕ) : ℝ → ℝ :=
  h.rotate (h.order n)

/-- A pair of equally ordered windows. The input functions are nonnegative and supported
in the test region. At the evaluation point only the output functions contribute. -/
private def Halves.windows (h : Halves) : Prop :=
  ∀ U : Set ℝ, IsOpen U → (U ∩ Set.Icc 0 1).Nonempty →
    ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → ∀ K : ℝ,
      ∃ (p q n : ℕ) (j : ℕ → ℕ) (s : ℝ), |s| = 1 ∧
        (∀ i ∈ range n, h.order (p + i) = .inl (j i) ∧ h.order (q + i) = .inr (j i) ∧
          p + i ∉ h.reserve ∧ q + i ∉ h.reserve ∧ h.a (j i) t = 0 ∧
          0 ≤ s * h.b (j i) t ∧
          ∀ x, 0 ≤ h.a (j i) x ∧ (h.a (j i) x ≠ 0 → x ∈ U)) ∧
        K < ∑ i ∈ range n, (∫ x, h.a (j i) x ∂μ) * (s * h.b (j i) t)

/-- The active branch of an ordered Haar tree at one point. Visit the negative child,
the root, then the positive child. The unused subtree contributes zeros. -/
private inductive Branch (b w : ℕ → ℝ) (δ : ℝ) : ℕ → ℕ → ℕ → Prop
  | leaf (l : ℕ) : Branch b w δ l l 0
  | pos {l m r d : ℕ} (lm : l ≤ m) (zero : ∀ i, l ≤ i → i < m → b i = 0)
      (sign : 0 ≤ b m) (size : δ ≤ w m * b m)
      (child : Branch b w δ (m + 1) r d) : Branch b w δ l r (d + 1)
  | neg {l m r d : ℕ} (mr : m < r) (zero : ∀ i, m < i → i < r → b i = 0)
      (sign : b m ≤ 0) (size : δ ≤ -(w m * b m))
      (child : Branch b w δ l m d) : Branch b w δ l r (d + 1)

private noncomputable def prefixSum (b w : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ range k, w i * b i

private lemma gap {b w : ℕ → ℝ} {l r : ℕ} (hl : l ≤ r)
    (hz : ∀ i, l ≤ i → i < r → b i = 0) : prefixSum b w r = prefixSum b w l := by
  unfold prefixSum
  conv_lhs => rw [← Nat.add_sub_of_le hl, sum_range_add]
  refine add_eq_left.mpr (sum_eq_zero fun i hi => ?_)
  rw [mem_range] at hi
  rw [hz (l + i) (by omega) (by omega), mul_zero]

private lemma Branch.cut {b w : ℕ → ℝ} {δ : ℝ} {l r d : ℕ} (H : Branch b w δ l r d) :
    ∃ k, l ≤ k ∧ k ≤ r ∧ (∀ i, l ≤ i → i < k → 0 ≤ b i) ∧
      (∀ i, k ≤ i → i < r → b i ≤ 0) ∧
      d * δ ≤ 2 * prefixSum b w k - prefixSum b w l - prefixSum b w r := by
  induction H with
  | leaf l =>
    refine ⟨l, le_rfl, le_rfl, fun i h h' => by omega, fun i h h' => by omega, ?_⟩
    simp only [Nat.cast_zero, zero_mul]
    linarith
  | @pos l m r d lm hz sign size _ ih =>
    obtain ⟨k, hk, hr, hp, hn, hs⟩ := ih
    refine ⟨k, by omega, hr, ?_, hn, ?_⟩
    · intro i hi hi'
      rcases lt_trichotomy i m with h | rfl | h
      · exact (hz i hi h).ge
      · exact sign
      · exact hp i h hi'
    · have he : prefixSum b w (m + 1) = prefixSum b w l + w m * b m := by
        rw [← gap (w := w) lm hz]
        exact sum_range_succ _ _
      push_cast
      linarith
  | @neg l m r d mr hz sign size _ ih =>
    obtain ⟨k, hl, hk, hp, hn, hs⟩ := ih
    refine ⟨k, hl, by omega, hp, ?_, ?_⟩
    · intro i hi hi'
      rcases lt_trichotomy i m with h | rfl | h
      · exact hn i hi h
      · exact sign
      · exact (hz i h hi').le
    · have he : prefixSum b w r = prefixSum b w m + w m * b m := by
        rw [gap (l := m + 1) mr hz]
        exact sum_range_succ _ _
      push_cast
      linarith

private lemma Branch.segment {b w : ℕ → ℝ} {δ K : ℝ} {n d : ℕ}
    (H : Branch b w δ 0 n d) (hK : 2 * K < d * δ) :
    ∃ l m : ℕ, ∃ s : ℝ, l + m ≤ n ∧ |s| = 1 ∧ (∀ i < m, 0 ≤ s * b (l + i)) ∧
      K < ∑ i ∈ range m, w (l + i) * (s * b (l + i)) := by
  obtain ⟨k, _, hk, hp, hn, hs⟩ := H.cut
  have h0 : prefixSum b w 0 = 0 := by simp [prefixSum]
  by_cases h : K < prefixSum b w k
  · refine ⟨0, k, 1, by omega, abs_one, ?_, ?_⟩
    · intro i hi
      simpa using hp i (Nat.zero_le i) hi
    · simpa [prefixSum] using h
  · refine ⟨k, n - k, -1, by omega, by simp, ?_, ?_⟩
    · intro i hi
      simpa using hn (k + i) (by omega) (by omega)
    · have he : prefixSum b w n = prefixSum b w k +
          ∑ i ∈ range (n - k), w (k + i) * b (k + i) := by
        unfold prefixSum
        conv_lhs => rw [← Nat.add_sub_of_le hk, sum_range_add]
      simp only [neg_one_mul, mul_neg, sum_neg_distrib]
      linarith

private def Halves.hit (h : Halves) (U : Set ℝ) (t K : ℝ) : Prop :=
      ∃ (p q n d : ℕ) (j : ℕ → ℕ) (δ : ℝ), K < d * δ ∧
        (∀ i < n, h.order (p + i) = .inl (j i) ∧ h.order (q + i) = .inr (j i) ∧
          p + i ∉ h.reserve ∧ q + i ∉ h.reserve ∧ h.a (j i) t = 0 ∧
          ∀ x, 0 ≤ h.a (j i) x ∧ (h.a (j i) x ≠ 0 → x ∈ U)) ∧
        Branch (fun i => h.b (j i) t) (fun i => ∫ x, h.a (j i) x ∂μ) δ 0 n d

private def Halves.trees (h : Halves) : Prop :=
  ∀ U : Set ℝ, IsOpen U → (U ∩ Set.Icc 0 1).Nonempty →
    ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → ∀ K : ℝ, h.hit U t K

private lemma Halves.windows_of_trees (h : Halves) (ht : h.trees) : h.windows := by
  intro U hu he
  filter_upwards [ht U hu he] with t ht'
  intro hx K
  obtain ⟨p, q, n, d, j, δ, hk, hj, hb⟩ := ht' hx (2 * K)
  obtain ⟨l, m, s, hl, hs, hsign, hsum⟩ := hb.segment hk
  refine ⟨p + l, q + l, m, fun i => j (l + i), s, hs, ?_, hsum⟩
  intro i hi
  rw [mem_range] at hi
  obtain ⟨hp, hq, hpr, hqr, hz, ha⟩ := hj (l + i) (by omega)
  rw [Nat.add_assoc, Nat.add_assoc]
  exact ⟨hp, hq, hpr, hqr, hz, hsign i hi, ha⟩

private lemma continuous_mem (f : C(ℝ, ℝ)) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) f.continuous.continuousOn
  apply MemLp.of_bound f.continuous.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  exact hC x hx

private lemma input_lower {f a : ℝ → ℝ} (ha : Integrable a μ)
    (hfa : Integrable (fun x => f x * a x) μ)
    {c r : ℝ} (h : ∀ x, 0 ≤ a x ∧ (a x ≠ 0 → c < r * f x)) :
    c * (∫ x, a x ∂μ) ≤ r * pairing f a := by
  rw [pairing, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono (ha.const_mul c) (hfa.const_mul r)
  intro x
  change c * a x ≤ r * (f x * a x)
  rw [← mul_assoc]
  by_cases hx : a x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right ((h x).2 hx).le (h x).1

private lemma window_bound (v : ℕ → ℝ) (M : ℝ)
    (hv : ∀ N, |∑ i ∈ range N, v i| ≤ M) (p n : ℕ) :
    |∑ i ∈ range n, v (p + i)| ≤ 2 * M := by
  have he := hv (p + n)
  rw [sum_range_add] at he
  obtain ⟨h₁, h₂⟩ := abs_le.mp he
  obtain ⟨h₃, h₄⟩ := abs_le.mp (hv p)
  rw [abs_le]
  constructor <;> linarith

private lemma Halves.diverge (h : Halves) (hw : h.windows)
    (φ : ℕ → ℝ → ℝ) (he : ∀ i ∉ h.reserve, φ i = h.system i)
    (f : C(ℝ, ℝ)) (hf : ∃ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc (0 : ℝ) 1 → ∀ M : ℝ, ∃ N : ℕ,
      M < |∑ i ∈ range N, pairing f (φ i) * φ i t| := by
  obtain ⟨x, hx, hne⟩ := hf
  obtain ⟨r, hr, hpos⟩ : ∃ r : ℝ, |r| = 1 ∧ 0 < r * f x := by
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact ⟨-1, by simp, by simpa⟩
    · exact ⟨1, by simp, by simpa⟩
  obtain ⟨c, hc, hcx⟩ := exists_between hpos
  have hu := hw {y | c < r * f y}
    (isOpen_lt continuous_const (continuous_const.mul f.continuous)) ⟨x, hcx, hx⟩
  filter_upwards [hu] with t ht
  intro ht' M
  by_contra! hb
  obtain ⟨p, q, n, j, s, hs, hj, hk⟩ := ht ht' (2 * M / c)
  let v := fun i => pairing f (φ i) * φ i t
  have H : |∑ i ∈ range n, (v (p + i) - v (q + i))| ≤ 4 * M := by
    rw [sum_sub_distrib]
    exact (abs_sub _ _).trans ((add_le_add (window_bound v M hb p n)
      (window_bound v M hb q n)).trans (by linarith))
  have hL : 4 * M < r * s * ∑ i ∈ range n, (v (p + i) - v (q + i)) := by
    have hK := (div_lt_iff₀ hc).mp hk
    apply lt_of_lt_of_le (b := 2 * c * ∑ i ∈ range n,
      (∫ x, h.a (j i) x ∂μ) * (s * h.b (j i) t)) (by linarith)
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro i hi
    obtain ⟨hp, hq, hpr, hqr, hz, hsign, ha⟩ := hj i hi
    have hl := input_lower ((h.ha (j i)).integrable (by norm_num))
      ((continuous_mem f).integrable_mul (h.ha (j i))) (c := c) (r := r) ha
    dsimp only [v]
    rw [he _ hpr, he _ hqr, system, system, hp, hq, rotate, rotate,
      pairing_add ((continuous_mem f).integrable_mul (h.ha _))
        ((continuous_mem f).integrable_mul (h.hb _)),
      pairing_sub ((continuous_mem f).integrable_mul (h.ha _))
        ((continuous_mem f).integrable_mul (h.hb _)), Pi.add_apply, Pi.sub_apply, hz]
    linarith only [mul_le_mul_of_nonneg_right hl hsign]
  apply hL.not_ge
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, hr, hs, one_mul, one_mul]
  exact H

/-- A finite initial segment of pairs, with an ordering of their sums and differences.
The common open set where they vanish leaves room for the next input. -/
private structure Stage where
  n : ℕ
  a : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  ha : ∀ i < n, MemLp (a i) 2 μ
  hb : ∀ i < n, MemLp (b i) 2 μ
  aa : ∀ i < n, ∀ j < n, pairing (a i) (a j) = if i = j then 1 / 2 else 0
  bb : ∀ i < n, ∀ j < n, pairing (b i) (b j) = if i = j then 1 / 2 else 0
  ab : ∀ i < n, ∀ j < n, pairing (a i) (b j) = 0
  reserve : Set ℕ
  order : ℕ → ℕ ⊕ ℕ
  inj : ∀ i < 2 * n, ∀ j < 2 * n, order i = order j → i = j
  bound : ∀ i < 2 * n, Sum.elim id id (order i) < n
  simple : ∀ i < n, Measurable (a i) ∧ Measurable (b i) ∧
    (Set.range (a i)).Finite ∧ (Set.range (b i)).Finite
  space : ∃ V : Set ℝ, IsOpen V ∧ Dense V ∧ ∀ i < n, ∀ x ∈ V, a i x = 0 ∧ b i x = 0

private noncomputable def emptyStage : Stage where
  n := 0
  a := 0
  b := 0
  ha := by simp
  hb := by simp
  aa := by simp
  bb := by simp
  ab := by simp
  reserve := ∅
  order := Sum.inl
  inj := by simp
  bound := by simp
  simple := by simp
  space := ⟨Set.univ, isOpen_univ, dense_univ, by simp⟩

private def Stage.agrees (s : Stage) (a b : ℕ → ℝ → ℝ) (o : ℕ → ℕ ⊕ ℕ) (R : Set ℕ) :=
  (∀ i < s.n, a i = s.a i ∧ b i = s.b i) ∧
    ∀ i < 2 * s.n, o i = s.order i ∧ (i ∈ R ↔ i ∈ s.reserve)

private def Stage.next (s t : Stage) :=
  s.n < t.n ∧ s.agrees t.a t.b t.order t.reserve ∧
    ∃ i ∈ t.reserve, 2 * s.n ≤ i ∧ i < 2 * t.n

private lemma stage_limit (S : ℕ → Stage) (step : ∀ n, (S n).next (S (n + 1))) :
    ∃ h : Halves, ∀ n, (S n).agrees h.a h.b h.order h.reserve := by
  have mono : StrictMono (fun n => (S n).n) := strictMono_nat_of_lt_succ fun n => (step n).1
  have grow (n : ℕ) : n ≤ (S n).n := mono.id_le n
  have agree (n m : ℕ) (hn : n ≤ m) :
      (S n).agrees (S m).a (S m).b (S m).order (S m).reserve := by
    induction m, hn using Nat.le_induction with
    | base => exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, Iff.rfl⟩⟩
    | succ m h ih =>
      have hnm : (S n).n ≤ (S m).n := mono.monotone h
      constructor
      · intro i hi
        obtain ⟨ha, hb⟩ := (step m).2.1.1 i (hi.trans_le hnm)
        exact ⟨ha.trans (ih.1 i hi).1, hb.trans (ih.1 i hi).2⟩
      · intro i hi
        obtain ⟨ho, hr⟩ := (step m).2.1.2 i (by omega)
        exact ⟨ho.trans (ih.2 i hi).1, hr.trans (ih.2 i hi).2⟩
  let a := fun i => (S (i + 1)).a i
  let b := fun i => (S (i + 1)).b i
  let o := fun i => (S (i + 1)).order i
  let R := {i | i ∈ (S (i + 1)).reserve}
  have lim (n : ℕ) : (S n).agrees a b o R := by
    constructor
    · intro i hi
      rcases le_total n (i + 1) with h | h
      · exact (agree _ _ h).1 i hi
      obtain ⟨ha, hb⟩ := (agree _ _ h).1 i (grow (i + 1))
      exact ⟨ha.symm, hb.symm⟩
    · intro i hi
      rcases le_total n (i + 1) with h | h
      · exact (agree _ _ h).2 i hi
      obtain ⟨ho, hr⟩ := (agree _ _ h).2 i (by have := grow (i + 1); omega)
      exact ⟨ho.symm, hr.symm⟩
  have inf : R.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨n, hn⟩
    obtain ⟨i, hi, hlo, hhi⟩ := (step (n + 1)).2.2
    have hi' : i ∈ R := ((lim _).2 i hhi).2.mpr hi
    have := hn hi'
    have := grow (n + 1)
    omega
  refine ⟨⟨a, b, ?_, ?_, ?_, ?_, ?_, R, inf, o, ?_⟩, lim⟩
  · intro i
    rw [((lim _).1 i (grow (i + 1))).1]
    exact (S _).ha i (grow (i + 1))
  · intro i
    rw [((lim _).1 i (grow (i + 1))).2]
    exact (S _).hb i (grow (i + 1))
  · intro i j
    have h := grow (i + j + 1)
    have hi : i < (S (i + j + 1)).n := by omega
    have hj : j < (S (i + j + 1)).n := by omega
    rw [((lim _).1 i hi).1, ((lim _).1 j hj).1]
    exact (S _).aa i hi j hj
  · intro i j
    have h := grow (i + j + 1)
    have hi : i < (S (i + j + 1)).n := by omega
    have hj : j < (S (i + j + 1)).n := by omega
    rw [((lim _).1 i hi).2, ((lim _).1 j hj).2]
    exact (S _).bb i hi j hj
  · intro i j
    have h := grow (i + j + 1)
    have hi : i < (S (i + j + 1)).n := by omega
    have hj : j < (S (i + j + 1)).n := by omega
    rw [((lim _).1 i hi).1, ((lim _).1 j hj).2]
    exact (S _).ab i hi j hj
  · intro i j hij
    have h := grow (i + j + 1)
    have hi : i < 2 * (S (i + j + 1)).n := by omega
    have hj : j < 2 * (S (i + j + 1)).n := by omega
    rw [((lim _).2 i hi).1, ((lim _).2 j hj).1] at hij
    exact (S _).inj i hi j hj hij

private lemma portion (A : Set ℝ) (hA : MeasurableSet A) (r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ μ.real A) :
    ∃ L ⊆ A, MeasurableSet L ∧ μ.real L = r := by
  let ν := μ.restrict A
  have hc : ContinuousOn (fun x => ν.real (Set.Icc 0 x)) (Set.Icc 0 1) := by
    simpa using intervalIntegral.continuousOn_primitive_Icc
      (integrable_const (μ := ν) (1 : ℝ) |>.integrableOn (s := Set.Icc 0 1))
  have he : ν.real (Set.Icc 0 1) = μ.real A := by
    simp only [ν, μ, measureReal_restrict_apply measurableSet_Icc,
      measureReal_restrict_apply hA, measureReal_restrict_apply (measurableSet_Icc.inter hA)]
    congr 1
    grind
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc
    (show r ∈ Set.Icc _ _ from ⟨by simpa [Measure.real] using hr, he.symm ▸ hr'⟩)
  exact ⟨Set.Icc 0 x ∩ A, Set.inter_subset_right, measurableSet_Icc.inter hA,
    (measureReal_restrict_apply measurableSet_Icc).symm.trans hx⟩

private def regular (f : ℝ → ℝ) :=
  Measurable f ∧ (Set.range f).Finite ∧ MemLp f 2 μ

private def bisects (F : Set (ℝ → ℝ)) (A : Set ℝ) :=
  ∃ L ⊆ A, MeasurableSet L ∧ μ.real L = μ.real A / 2 ∧
    ∀ f ∈ F, (∫ x in L, f x ∂μ) = (∫ x in A, f x ∂μ) / 2

private lemma bisect_union {F : Set (ℝ → ℝ)} (hf : ∀ f ∈ F, Integrable f μ)
    {A B : Set ℝ} (hd : Disjoint A B) (hb : MeasurableSet B)
    (ha' : bisects F A) (hb' : bisects F B) : bisects F (A ∪ B) := by
  obtain ⟨L, hl, ml, sl, fl⟩ := ha'
  obtain ⟨R, hr, mr, sr, fr⟩ := hb'
  have h := hd.mono hl hr
  refine ⟨L ∪ R, Set.union_subset_union hl hr, ml.union mr, ?_, ?_⟩
  · rw [measureReal_union h mr, measureReal_union hd hb, sl, sr, add_div]
  intro f hF
  have hi := hf f hF
  rw [setIntegral_union h mr hi.integrableOn hi.integrableOn,
    setIntegral_union hd hb hi.integrableOn hi.integrableOn, fl f hF, fr f hF, add_div]

private lemma bisect (F : Set (ℝ → ℝ)) (fin : F.Finite) (hf : ∀ f ∈ F, regular f)
    (A : Set ℝ) (ha : MeasurableSet A) : bisects F A := by
  classical
  induction F, fin using Set.Finite.induction_on generalizing A with
  | empty =>
    obtain ⟨L, hl, ml, sl⟩ := portion A ha _ (div_nonneg measureReal_nonneg zero_le_two)
      (half_le_self_iff.mpr measureReal_nonneg)
    exact ⟨L, hl, ml, sl, by simp⟩
  | @insert f F _ _ ih =>
    have h := hf f (Set.mem_insert _ _)
    have prev := ih (fun g hg => hf g (Set.mem_insert_of_mem _ hg))
    suffices ∀ S : Set ℝ, S.Finite → ∀ B : Set ℝ, MeasurableSet B →
        (∀ x ∈ B, f x ∈ S) → bisects (insert f F) B from
      this _ h.2.1 A ha fun x _ => Set.mem_range_self x
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro B _ hB
      have he : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hB x hx
      subst B
      exact ⟨∅, Set.Subset.rfl, MeasurableSet.empty, by simp, by simp⟩
    | @insert c S _ _ ih' =>
      intro B mb hB
      let C := B ∩ f ⁻¹' {c}
      have mc : MeasurableSet C := mb.inter (h.1 (measurableSet_singleton _))
      have sub : C ⊆ B := Set.inter_subset_left
      have hc : bisects (insert f F) C := by
        obtain ⟨L, hl, ml, sl, fl⟩ := prev C mc
        refine ⟨L, hl, ml, sl, ?_⟩
        intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · have eq : Set.EqOn g (fun _ => c) C := fun _ hx => hx.2
          rw [setIntegral_congr_fun ml (eq.mono hl), setIntegral_congr_fun mc eq,
            setIntegral_const, setIntegral_const, sl, smul_eq_mul, smul_eq_mul]
          ring
        exact fl g hg
      have hd : bisects (insert f F) (B \ C) := by
        apply ih' _ (MeasurableSet.diff mb mc)
        intro x hx
        exact (Set.mem_insert_iff.mp (hB x hx.1)).resolve_left fun he => hx.2 ⟨hx.1, he⟩
      simpa only [Set.union_sdiff_cancel sub] using
        bisect_union (fun g hg => (hf g hg).2.2.integrable (by norm_num))
          Set.disjoint_sdiff_right (MeasurableSet.diff mb mc) hc hd

private lemma pairing_supp {u v : ℝ → ℝ} {E E' : Set ℝ} (hu : ∀ x, u x ≠ 0 → x ∈ E)
    (hv : ∀ x, v x ≠ 0 → x ∈ E') (h : Disjoint E E') : pairing u v = 0 := by
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  change u x * v x = 0
  by_contra hx
  exact Set.disjoint_left.mp h (hu x (left_ne_zero_of_mul hx)) (hv x (right_ne_zero_of_mul hx))

private lemma pairing_indicator (f : ℝ → ℝ) {E : Set ℝ} (hE : MeasurableSet E) (c : ℝ) :
    pairing f (E.indicator fun _ => c) = (∫ x in E, f x ∂μ) * c := by
  rw [pairing, ← integral_mul_const, ← integral_indicator hE]
  congr 1
  ext x
  exact (Set.indicator_mul_right E f (fun _ => c)).symm

private lemma regular_indicator {E : Set ℝ} (hE : MeasurableSet E) (c : ℝ) :
    regular (E.indicator fun _ => c) := by
  refine ⟨measurable_const.indicator hE, (Set.toFinite ({0, c} : Set ℝ)).subset ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ E <;> simp [hx]
  · exact memLp_indicator_const 2 hE.nullMeasurableSet c (.inr (measure_ne_top _ _))

private lemma regular_add {f g : ℝ → ℝ} (hf : regular f) (hg : regular g) :
    regular (f + g) := by
  refine ⟨hf.1.add hg.1, (Set.Finite.image2 (· + ·) hf.2.1 hg.2.1).subset ?_, hf.2.2.add hg.2.2⟩
  rintro _ ⟨x, rfl⟩
  exact Set.mem_image2_of_mem ⟨x, rfl⟩ ⟨x, rfl⟩

private def supp (g : ℝ → ℝ) (E : Set ℝ) : Prop := ∀ x, g x ≠ 0 → x ∈ E

private lemma supp_mono {g : ℝ → ℝ} {E E' : Set ℝ} (h : supp g E) (hE : E ⊆ E') : supp g E' :=
  fun x hx => hE (h x hx)

private def OrthoOn (n : ℕ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ i < n, ∀ j < n, pairing (u i) (u j) = if i = j then 1 / 2 else 0

private def CrossOn (n : ℕ) (u : ℕ → ℝ → ℝ) (m : ℕ) (v : ℕ → ℝ → ℝ) : Prop :=
  ∀ i < n, ∀ j < m, pairing (u i) (v j) = 0

private def join (n : ℕ) (u v : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  fun i => if i < n then u i else v (i - n)

private lemma join_lt {n : ℕ} {u v : ℕ → ℝ → ℝ} {i : ℕ} (h : i < n) : join n u v i = u i := by
  simp [join, h]

private lemma join_add {n : ℕ} {u v : ℕ → ℝ → ℝ} (i : ℕ) : join n u v (n + i) = v i := by
  simp [join]

private lemma join_all {P : (ℝ → ℝ) → Prop} {n m : ℕ} {u v : ℕ → ℝ → ℝ}
    (hu : ∀ i < n, P (u i)) (hv : ∀ i < m, P (v i)) : ∀ i < n + m, P (join n u v i) := by
  intro i hi
  unfold join
  split_ifs with h
  · exact hu i h
  · exact hv (i - n) (by omega)

private lemma join_ortho {n m : ℕ} {u v : ℕ → ℝ → ℝ} (hu : OrthoOn n u) (hv : OrthoOn m v)
    (huv : CrossOn n u m v) : OrthoOn (n + m) (join n u v) := by
  intro i hi j hj
  by_cases h1 : i < n <;> by_cases h2 : j < n <;> simp only [join, h1, h2, ↓reduceIte]
  · exact hu i h1 j h2
  · rw [huv i h1 (j - n) (by omega)]
    simp [show i ≠ j by omega]
  · rw [pairing_comm, huv j h2 (i - n) (by omega)]
    simp [show i ≠ j by omega]
  · rw [hv (i - n) (by omega) (j - n) (by omega)]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, show i - n ≠ j - n by omega]

private lemma cross_join_left {k n m : ℕ} {w u v : ℕ → ℝ → ℝ} (h1 : CrossOn n u k w)
    (h2 : CrossOn m v k w) : CrossOn (n + m) (join n u v) k w :=
  join_all (P := fun g => ∀ j < k, pairing g (w j) = 0) h1 h2

private lemma ortho_single {g : ℝ → ℝ} (h : pairing g g = 1 / 2) : OrthoOn 1 fun _ => g := by
  intro i hi j hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  simpa using h

private lemma Branch.le {b w : ℕ → ℝ} {δ : ℝ} {l r d : ℕ} (H : Branch b w δ l r d) : l ≤ r := by
  induction H with
  | leaf => exact le_rfl
  | pos lm _ _ _ _ ih => omega
  | neg mr _ _ _ _ ih => omega

private lemma Branch.congr {b w b' w' : ℕ → ℝ} {δ : ℝ} {l r d : ℕ} (H : Branch b w δ l r d)
    (h : ∀ i, l ≤ i → i < r → b' i = b i ∧ w' i = w i) : Branch b' w' δ l r d := by
  induction H with
  | leaf l => exact .leaf l
  | @pos l m r d lm hz sign size child ih =>
    have hr := child.le
    obtain ⟨hb, hw⟩ := h m lm (by omega)
    refine .pos lm (fun i hi hi' => ?_) (by rw [hb]; exact sign) (by rw [hb, hw]; exact size)
      (ih fun i hi hi' => h i (by omega) hi')
    rw [(h i hi (by omega)).1]
    exact hz i hi hi'
  | @neg l m r d mr hz sign size child ih =>
    have hl := child.le
    obtain ⟨hb, hw⟩ := h m hl mr
    refine .neg mr (fun i hi hi' => ?_) (by rw [hb]; exact sign) (by rw [hb, hw]; exact size)
      (ih fun i hi hi' => h i hi (by omega))
    rw [(h i (by omega) hi').1]
    exact hz i hi hi'

private lemma Branch.shift {b w : ℕ → ℝ} {δ : ℝ} {k l r d : ℕ}
    (H : Branch (fun i => b (k + i)) (fun i => w (k + i)) δ l r d) :
    Branch b w δ (k + l) (k + r) d := by
  induction H with
  | leaf l => exact .leaf _
  | @pos l m r d lm hz sign size child ih =>
    refine .pos (m := k + m) (by omega) (fun i hi hi' => ?_) sign size ih
    have := hz (i - k) (by omega) (by omega)
    rwa [show k + (i - k) = i by omega] at this
  | @neg l m r d mr hz sign size child ih =>
    refine .neg (m := k + m) (by omega) (fun i hi hi' => ?_) sign size ih
    have := hz (i - k) (by omega) (by omega)
    rwa [show k + (i - k) = i by omega] at this

/-- A finite Haar tree on `S` whose input functions live in `A`. -/
private structure Tree (F : Set (ℝ → ℝ)) (S A : Set ℝ) (δ : ℝ) (d : ℕ) where
  n : ℕ
  a : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  size : d ≤ n
  ra : ∀ i < n, regular (a i)
  rb : ∀ i < n, regular (b i)
  pos : ∀ i < n, ∀ x, 0 ≤ a i x
  sa : ∀ i < n, supp (a i) A
  sb : ∀ i < n, supp (b i) S
  aa : OrthoOn n a
  bb : OrthoOn n b
  fb : ∀ i < n, ∀ f ∈ F, pairing f (b i) = 0
  branch : ∀ x ∈ S, Branch (fun i => b i x) (fun i => ∫ y, a i y ∂μ) δ 0 n d

private noncomputable def haar (S L : Set ℝ) (β : ℝ) : ℝ → ℝ :=
  (S \ L).indicator (fun _ => β) + L.indicator (fun _ => -β)

private lemma haar_right {S L : Set ℝ} {β x : ℝ} (hx : x ∈ S \ L) : haar S L β x = β := by
  simp [haar, hx, hx.2]

private lemma haar_left {S L : Set ℝ} {β x : ℝ} (hx : x ∈ L) : haar S L β x = -β := by
  have : x ∉ S \ L := fun h => h.2 hx
  simp [haar, hx, this]

private lemma split_integral {S L : Set ℝ} (hL : MeasurableSet L)
    (hLS : L ⊆ S) {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x in S, f x ∂μ = ∫ x in L, f x ∂μ + ∫ x in S \ L, f x ∂μ := by
  rw [add_comm, ← setIntegral_union Set.disjoint_sdiff_left hL hf.integrableOn hf.integrableOn,
    Set.sdiff_union_of_subset hLS]

private lemma pairing_haar {S L : Set ℝ} (hS : MeasurableSet S) (hL : MeasurableSet L)
    (hLS : L ⊆ S) {f : ℝ → ℝ} (hf : Integrable f μ) (β : ℝ) :
    pairing f (haar S L β) = ((∫ x in S, f x ∂μ) - 2 * ∫ x in L, f x ∂μ) * β := by
  unfold haar
  have hi : ∀ {E : Set ℝ}, MeasurableSet E → ∀ c : ℝ,
      Integrable (fun x => f x * E.indicator (fun _ => c) x) μ := by
    intro E hE c
    refine ((hf.indicator hE).mul_const c).congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ E <;> simp [hx]
  rw [pairing_add (hi (hS.diff hL) _) (hi hL _),
    pairing_indicator _ (hS.diff hL), pairing_indicator _ hL,
    split_integral hL hLS hf]
  ring

private lemma node_a {E : Set ℝ} (hE : MeasurableSet E) {α : ℝ} (hα : 0 < α)
    (hm : μ.real E = α) :
    regular (E.indicator fun _ => (√(2 * α))⁻¹) ∧
      (∀ x, 0 ≤ E.indicator (fun _ => (√(2 * α))⁻¹) x) ∧
      supp (E.indicator fun _ => (√(2 * α))⁻¹) E ∧
      pairing (E.indicator fun _ => (√(2 * α))⁻¹) (E.indicator fun _ => (√(2 * α))⁻¹) = 1 / 2 ∧
      ∫ x, E.indicator (fun _ => (√(2 * α))⁻¹) x ∂μ = (√(2 * α))⁻¹ * α := by
  have hs : √(2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by positivity)
  have hp : 0 < √(2 * α) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨regular_indicator hE _, fun x => Set.indicator_nonneg (fun _ _ => by positivity) x,
    fun x hx => ?_, ?_, ?_⟩
  · by_contra h
    exact hx (Set.indicator_of_notMem h _)
  · rw [pairing_indicator _ hE, setIntegral_indicator hE, Set.inter_self, setIntegral_const, hm,
      smul_eq_mul]
    have hc : (√(2 * α))⁻¹ ^ 2 = (2 * α)⁻¹ := by rw [inv_pow, hs]
    have hα' : α * (2 * α)⁻¹ = 1 / 2 := by field_simp
    linear_combination α * hc + hα'
  · rw [integral_indicator_const _ hE, hm, smul_eq_mul, mul_comm]

private lemma node_b {S L : Set ℝ} (hS : MeasurableSet S) (hL : MeasurableSet L) (hLS : L ⊆ S)
    {σ : ℝ} (hσ : 0 < σ) (hSm : μ.real S = σ) (hLm : μ.real L = σ / 2) :
    regular (haar S L (√(2 * σ))⁻¹) ∧ supp (haar S L (√(2 * σ))⁻¹) S ∧
      pairing (haar S L (√(2 * σ))⁻¹) (haar S L (√(2 * σ))⁻¹) = 1 / 2 := by
  have hs : √(2 * σ) ^ 2 = 2 * σ := Real.sq_sqrt (by positivity)
  have hp : 0 < √(2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hr : regular (haar S L (√(2 * σ))⁻¹) :=
    regular_add (regular_indicator (hS.diff hL) _) (regular_indicator hL _)
  refine ⟨hr, fun x hx => ?_, ?_⟩
  · by_contra h
    have h1 : x ∉ S \ L := fun h' => h h'.1
    have h2 : x ∉ L := fun h' => h (hLS h')
    simp [haar, h1, h2] at hx
  · rw [pairing_haar hS hL hLS (hr.2.2.integrable (by norm_num)),
      setIntegral_congr_fun hL fun x hx => haar_left hx,
      split_integral hL hLS (hr.2.2.integrable (by norm_num)),
      setIntegral_congr_fun hL fun x hx => haar_left hx,
      setIntegral_congr_fun (hS.diff hL) fun x hx => haar_right hx,
      setIntegral_const, setIntegral_const, measureReal_sdiff hLS hL, hSm, hLm, smul_eq_mul,
      smul_eq_mul]
    have hc : (√(2 * σ))⁻¹ ^ 2 = (2 * σ)⁻¹ := by rw [inv_pow, hs]
    have hσ' : σ * (2 * σ)⁻¹ = 1 / 2 := by field_simp
    linear_combination σ * hc + hσ'

private lemma size_eq {δ σ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) :
    (√(2 * (4 * δ ^ 2 * σ)))⁻¹ * (4 * δ ^ 2 * σ) * (√(2 * σ))⁻¹ = δ := by
  rcases hδ.eq_or_lt with rfl | hδ
  · simp
  have h : √(2 * (4 * δ ^ 2 * σ)) * √(2 * σ) = 4 * δ * σ := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * (4 * δ ^ 2 * σ) * (2 * σ) = (4 * δ * σ) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h1 : 0 < √(2 * (4 * δ ^ 2 * σ)) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < √(2 * σ) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_assoc, mul_comm (4 * δ ^ 2 * σ), ← mul_assoc, ← mul_inv, h]
  field_simp

private lemma tree_exists (d : ℕ) : ∀ (F : Set (ℝ → ℝ)), F.Finite → (∀ f ∈ F, regular f) →
    ∀ (S A : Set ℝ), MeasurableSet S → MeasurableSet A → ∀ δ : ℝ, δ ≠ 0 → 0 < μ.real S →
    4 * δ ^ 2 * μ.real S * d ≤ μ.real A → Nonempty (Tree F S A δ d) := by
  induction d with
  | zero =>
    intro F _ _ S A _ _ δ _ _ _
    exact ⟨⟨0, 0, 0, le_rfl, by simp, by simp, by simp, by simp, by simp,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      by simp, fun _ _ => .leaf 0⟩⟩
  | succ d ih =>
    intro F hF hreg S A hS hA δ hδ0 hσ hmeas
    wlog hδ : 0 < δ generalizing δ
    · -- A tree for `-δ` is one for `δ`: the bound only sees `δ ^ 2`, and `δ < 0 < -δ`.
      have hneg : δ < 0 := lt_of_le_of_ne (not_lt.mp hδ) hδ0
      obtain ⟨T⟩ := this (-δ) (neg_ne_zero.mpr hδ0) (by rwa [neg_sq]) (neg_pos.mpr hneg)
      have mono : ∀ {b w : ℕ → ℝ} {l r k : ℕ}, Branch b w (-δ) l r k → Branch b w δ l r k := by
        intro b w l r k H
        induction H with
        | leaf l => exact .leaf l
        | pos lm hz sign size _ ih => exact .pos lm hz sign (by linarith) ih
        | neg mr hz sign size _ ih => exact .neg mr hz sign (by linarith) ih
      exact ⟨{ T with branch := fun x hx => mono (T.branch x hx) }⟩
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    push_cast at hmeas
    obtain ⟨L, hLS, hL, hLσ, hLf⟩ := bisect F hF hreg S hS
    have hR : MeasurableSet (S \ L) := hS.diff hL
    have hRσ : μ.real (S \ L) = μ.real S / 2 := by rw [measureReal_sdiff hLS hL, hLσ]; ring
    have hα : 0 < 4 * δ ^ 2 * μ.real S := by positivity
    obtain ⟨Ar, hArA, hAr, hArα⟩ := portion A hA _ hα.le (by nlinarith)
    have hA' : MeasurableSet (A \ Ar) := hA.diff hAr
    have hA'm : μ.real (A \ Ar) = μ.real A - 4 * δ ^ 2 * μ.real S := by
      rw [measureReal_sdiff hArA hAr, hArα]
    obtain ⟨AL, hALA, hAL, hALm⟩ := portion (A \ Ar) hA' (4 * δ ^ 2 * (μ.real S / 2) * d)
      (by positivity) (by rw [hA'm]; nlinarith)
    have hAR : MeasurableSet ((A \ Ar) \ AL) := hA'.diff hAL
    have hARm : 4 * δ ^ 2 * (μ.real S / 2) * d ≤ μ.real ((A \ Ar) \ AL) := by
      rw [measureReal_sdiff hALA hAL, hALm, hA'm]
      nlinarith
    obtain ⟨ra0, pa0, sa0, na0, ia0⟩ := node_a hAr hα hArα
    obtain ⟨rb0, sb0, nb0⟩ := node_b hS hL hLS hσ rfl hLσ
    set a0 := Ar.indicator fun _ => (√(2 * (4 * δ ^ 2 * μ.real S)))⁻¹ with ha0
    set b0 := haar S L (√(2 * μ.real S))⁻¹ with hb0
    have fb0 : ∀ f ∈ F, pairing f b0 = 0 := by
      intro f hf
      rw [hb0, pairing_haar hS hL hLS ((hreg f hf).2.2.integrable (by norm_num)), hLf f hf]
      ring
    set F' := insert a0 (insert b0 F)
    have hF' : F'.Finite := (hF.insert b0).insert a0
    have hreg' : ∀ f ∈ F', regular f := by
      rintro f (rfl | rfl | hf)
      exacts [ra0, rb0, hreg f hf]
    have hL0 : 0 < μ.real L := by rw [hLσ]; positivity
    have hR0 : 0 < μ.real (S \ L) := by rw [hRσ]; positivity
    obtain ⟨TL⟩ := ih F' hF' hreg' L AL hL hAL δ hδ0 hL0 (by rw [hLσ, hALm])
    obtain ⟨TR⟩ := ih F' hF' hreg' (S \ L) ((A \ Ar) \ AL) hR hAR δ hδ0 hR0
      (by rw [hRσ]; exact hARm)
    have dLr : Disjoint AL Ar := Set.disjoint_of_subset_left hALA Set.disjoint_sdiff_left
    have dLR : Disjoint AL ((A \ Ar) \ AL) := Set.disjoint_sdiff_right
    have drR : Disjoint Ar ((A \ Ar) \ AL) :=
      Set.disjoint_of_subset_right Set.sdiff_subset Set.disjoint_sdiff_right
    have hALA' : AL ⊆ A := hALA.trans Set.sdiff_subset
    have hARA : (A \ Ar) \ AL ⊆ A := Set.sdiff_subset.trans Set.sdiff_subset
    have mb0 : b0 ∈ F' := Or.inr (Or.inl rfl)
    refine ⟨⟨TL.n + 1 + TR.n, join (TL.n + 1) (join TL.n TL.a fun _ => a0) TR.a,
      join (TL.n + 1) (join TL.n TL.b fun _ => b0) TR.b, by have := TL.size; omega,
      join_all (join_all TL.ra fun _ _ => ra0) TR.ra,
      join_all (join_all TL.rb fun _ _ => rb0) TR.rb,
      join_all (P := fun g => ∀ x, 0 ≤ g x)
        (join_all (P := fun g => ∀ x, 0 ≤ g x) TL.pos fun _ _ => pa0) TR.pos,
      join_all (P := fun g => supp g A)
        (join_all (P := fun g => supp g A) (fun i hi => supp_mono (TL.sa i hi) hALA')
          fun _ _ => supp_mono sa0 hArA)
        (fun i hi => supp_mono (TR.sa i hi) hARA),
      join_all (P := fun g => supp g S)
        (join_all (P := fun g => supp g S) (fun i hi => supp_mono (TL.sb i hi) hLS)
          fun _ _ => sb0)
        (fun i hi => supp_mono (TR.sb i hi) Set.sdiff_subset),
      join_ortho (join_ortho TL.aa (ortho_single na0)
          fun i hi _ _ => pairing_supp (TL.sa i hi) sa0 dLr) TR.aa
        (cross_join_left (fun i hi j hj => pairing_supp (TL.sa i hi) (TR.sa j hj) dLR)
          fun _ _ j hj => pairing_supp sa0 (TR.sa j hj) drR),
      join_ortho (join_ortho TL.bb (ortho_single nb0)
          fun i hi _ _ => by rw [pairing_comm]; exact TL.fb i hi b0 mb0) TR.bb
        (cross_join_left (fun i hi j hj => pairing_supp (TL.sb i hi) (TR.sb j hj)
            Set.disjoint_sdiff_right)
          fun _ _ j hj => TR.fb j hj b0 mb0),
      join_all (P := fun g => ∀ f ∈ F, pairing f g = 0)
        (join_all (P := fun g => ∀ f ∈ F, pairing f g = 0)
          (fun i hi f hf => TL.fb i hi f (Or.inr (Or.inr hf))) fun _ _ => fb0)
        (fun i hi f hf => TR.fb i hi f (Or.inr (Or.inr hf))), ?_⟩⟩
    intro x hx
    have vb : join (TL.n + 1) (join TL.n TL.b fun _ => b0) TR.b TL.n = b0 := by
      simp [join]
    have va : join (TL.n + 1) (join TL.n TL.a fun _ => a0) TR.a TL.n = a0 := by
      simp [join]
    have hsize : (∫ y, a0 y ∂μ) * (√(2 * μ.real S))⁻¹ = δ := by
      rw [ia0]
      exact size_eq hδ.le hσ
    by_cases hxL : x ∈ L
    · refine Branch.neg (m := TL.n) (by omega) (fun i hi hi' => ?_) ?_ ?_ ?_
      · obtain ⟨k, rfl⟩ : ∃ k, i = TL.n + 1 + k := ⟨i - (TL.n + 1), by omega⟩
        rw [join_add]
        by_contra h
        exact (TR.sb k (by omega) x h).2 hxL
      · rw [vb, hb0, haar_left hxL]
        simp only [Left.neg_nonpos_iff, inv_nonneg]
        exact Real.sqrt_nonneg _
      · rw [va, vb, hb0, haar_left hxL, mul_neg, neg_neg, hsize]
      · refine (TL.branch x hxL).congr fun i _ hi => ⟨?_, ?_⟩
        · rw [join_lt (by omega), join_lt hi]
        · rw [join_lt (by omega), join_lt hi]
    · have hxR : x ∈ S \ L := ⟨hx, hxL⟩
      refine Branch.pos (m := TL.n) (Nat.zero_le _) (fun i _ hi => ?_) ?_ ?_ ?_
      · rw [join_lt (by omega), join_lt hi]
        by_contra h
        exact hxL (TL.sb i hi x h)
      · rw [vb, hb0, haar_right hxR]
        exact inv_nonneg.mpr (Real.sqrt_nonneg _)
      · rw [va, vb, hb0, haar_right hxR, hsize]
      · have h := (TR.branch x hxR).congr (b' := fun i =>
            join (TL.n + 1) (join TL.n TL.b fun _ => b0) TR.b (TL.n + 1 + i) x)
          (w' := fun i => ∫ y, join (TL.n + 1) (join TL.n TL.a fun _ => a0) TR.a
            (TL.n + 1 + i) y ∂μ) fun i _ _ => ⟨by simp only [join_add], by simp only [join_add]⟩
        exact Branch.shift (b := fun i => join (TL.n + 1) (join TL.n TL.b fun _ => b0) TR.b i x)
          (w := fun i => ∫ y, join (TL.n + 1) (join TL.n TL.a fun _ => a0) TR.a i y ∂μ)
          (k := TL.n + 1) h

open TopologicalSpace

private def extendible : Prop :=
  ∀ (s : Stage) (U : Set ℝ), IsOpen U → (U ∩ Set.Icc 0 1).Nonempty →
    ∀ K ε : ℝ, 0 < ε → ∃ t : Stage, s.next t ∧
      ∀ h : Halves, t.agrees h.a h.b h.order h.reserve →
        μ {x | ¬ h.hit U x K} ≤ ENNReal.ofReal ε

private lemma small_dense (η : ℝ) (hη : 0 < η) :
    ∃ W : Set ℝ, IsOpen W ∧ Dense W ∧ MeasurableSet W ∧ volume W ≤ ENNReal.ofReal η := by
  refine ⟨⋃ n, Metric.ball (denseSeq ℝ n) (η / 2 / 2 ^ n / 2),
    isOpen_iUnion fun _ => Metric.isOpen_ball, ?_, MeasurableSet.iUnion fun _ => measurableSet_ball,
    ?_⟩
  · refine (denseRange_denseSeq ℝ).mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_ball_self (by positivity)⟩
  · refine (measure_iUnion_le _).trans ?_
    simp only [Real.volume_ball]
    simp_rw [show ∀ n : ℕ, 2 * (η / 2 / 2 ^ n / 2) = η / 2 / 2 ^ n from fun n => by ring]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two' η),
      tsum_geometric_two']

private lemma extend_stage (s : Stage) (N M : ℕ) (hNM : N < M) (na nb : ℕ → ℝ → ℝ)
    (ra : ∀ i < M, regular (na i)) (rb : ∀ i < M, regular (nb i))
    (aa : OrthoOn M na) (bb : OrthoOn M nb) (ab : CrossOn M na M nb)
    (oa : CrossOn s.n s.a M na) (ob : CrossOn s.n s.b M nb)
    (oab : CrossOn s.n s.a M nb) (oba : CrossOn M na s.n s.b)
    (W : Set ℝ) (hWo : IsOpen W) (hWd : Dense W)
    (hW : ∀ i < M, ∀ x ∈ W, na i x = 0 ∧ nb i x = 0) :
    ∃ t : Stage, s.next t ∧ t.n = s.n + M ∧
      (∀ i < M, t.a (s.n + i) = na i ∧ t.b (s.n + i) = nb i) ∧
      ∀ i < N, t.order (2 * s.n + i) = .inl (s.n + i) ∧
        t.order (2 * s.n + M + i) = .inr (s.n + i) ∧
        2 * s.n + i ∉ t.reserve ∧ 2 * s.n + M + i ∉ t.reserve := by
  obtain ⟨V, hVo, hVd, hV⟩ := s.space
  let t : Stage :=
    { n := s.n + M
      a := join s.n s.a na
      b := join s.n s.b nb
      ha := join_all (P := fun g => MemLp g 2 μ) s.ha fun i hi => (ra i hi).2.2
      hb := join_all (P := fun g => MemLp g 2 μ) s.hb fun i hi => (rb i hi).2.2
      aa := join_ortho (n := s.n) (m := M) s.aa aa oa
      bb := join_ortho (n := s.n) (m := M) s.bb bb ob
      ab := cross_join_left (n := s.n) (m := M)
        (fun i hi j hj => by
          unfold join
          split_ifs with h
          · exact s.ab i hi j h
          · exact oab i hi (j - s.n) (by omega))
        (fun i hi j hj => by
          unfold join
          split_ifs with h
          · exact oba i hi j h
          · exact ab i hi (j - s.n) (by omega))
      reserve := {i | (i < 2 * s.n ∧ i ∈ s.reserve) ∨ (2 * s.n + N ≤ i ∧ i < 2 * s.n + M)}
      order := fun i => if i < 2 * s.n then s.order i else if i < 2 * s.n + M then
        .inl (s.n + (i - 2 * s.n)) else .inr (s.n + (i - 2 * s.n - M))
      inj := by
        intro i hi j hj h
        split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
        all_goals first
          | exact s.inj i (by assumption) j (by assumption) h
          | (have := s.bound i (by assumption); rw [h] at this
             simp only [Sum.elim_inl, Sum.elim_inr, id] at this; omega)
          | (have := s.bound j (by assumption); rw [← h] at this
             simp only [Sum.elim_inl, Sum.elim_inr, id] at this; omega)
          | (simp only [Sum.inl.injEq, Sum.inr.injEq] at h; omega)
      bound := by
        intro i hi
        split_ifs with h1 h2
        · exact (s.bound i h1).trans_le (by omega)
        · simp only [Sum.elim_inl, id]
          omega
        · simp only [Sum.elim_inr, id]
          omega
      simple := by
        intro i hi
        unfold join
        split_ifs with h
        · exact s.simple i h
        · exact ⟨(ra _ (by omega)).1, (rb _ (by omega)).1, (ra _ (by omega)).2.1,
            (rb _ (by omega)).2.1⟩
      space := ⟨V ∩ W, hVo.inter hWo, hVd.inter_of_isOpen_left hWd hVo, by
        intro i hi x hx
        unfold join
        split_ifs with h
        · exact hV i h x hx.1
        · exact hW (i - s.n) (by omega) x hx.2⟩ }
  refine ⟨t, ⟨show s.n < s.n + M by omega, ⟨fun i hi => ⟨join_lt hi, join_lt hi⟩,
    fun i hi => ⟨?_, ?_⟩⟩, ⟨2 * s.n + N, Or.inr ⟨le_rfl, by omega⟩, by omega,
    show 2 * s.n + N < 2 * (s.n + M) by omega⟩⟩, rfl,
    fun i _ => ⟨join_add i, join_add i⟩, fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [t, hi]
  · change (_ ∨ _) ↔ _
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · omega
    · exact fun h => Or.inl ⟨hi, h⟩
  · have h1 : ¬ 2 * s.n + i < 2 * s.n := by omega
    have h2 : 2 * s.n + i < 2 * s.n + M := by omega
    simp only [t, h1, h2, ↓reduceIte, Sum.inl.injEq]
    omega
  · have h1 : ¬ 2 * s.n + M + i < 2 * s.n := by omega
    have h2 : ¬ 2 * s.n + M + i < 2 * s.n + M := by omega
    simp only [t, h1, h2, ↓reduceIte, Sum.inr.injEq]
    omega
  · rintro (⟨h, _⟩ | ⟨h, h'⟩) <;> omega
  · rintro (⟨h, _⟩ | ⟨h, h'⟩) <;> omega

private lemma extend : extendible := by
  intro s U hU hUI K ε hε
  obtain ⟨V, hVo, hVd, hV⟩ := s.space
  obtain ⟨y, hyU, hyI⟩ := hUI
  have hOo : IsOpen (U ∩ Set.Ioo (0 : ℝ) 1 ∩ V) := (hU.inter isOpen_Ioo).inter hVo
  have hOne : (U ∩ Set.Ioo (0 : ℝ) 1 ∩ V).Nonempty := by
    have h1 : (U ∩ Set.Ioo (0 : ℝ) 1).Nonempty := by
      have : y ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hyI
      exact mem_closure_iff.mp this U hU hyU
    exact hVd.inter_open_nonempty _ (hU.inter isOpen_Ioo) h1
  set O := U ∩ Set.Ioo (0 : ℝ) 1 ∩ V with hOdef
  have hOI : O ⊆ Set.Icc 0 1 := fun x hx => Set.Ioo_subset_Icc_self hx.1.2
  have hOμ : 0 < μ.real O := by
    rw [measureReal_restrict_apply hOo.measurableSet, Set.inter_eq_left.mpr hOI]
    exact ENNReal.toReal_pos (hOo.measure_ne_zero volume hOne)
      ((measure_mono hOI).trans_lt measure_Icc_lt_top).ne
  have hε'0 : 0 < min ε 1 := lt_min hε one_pos
  set ε' := min ε 1
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hη : 0 < min (ε' / 4) (μ.real O / 2) := lt_min (by positivity) (by positivity)
  set η := min (ε' / 4) (μ.real O / 2)
  obtain ⟨W, hWo, hWd, hWm, hWv⟩ := small_dense η hη
  have hWμ : μ W ≤ ENNReal.ofReal η := (Measure.restrict_apply_le _ _).trans hWv
  have hWr : μ.real W ≤ η := ENNReal.toReal_le_of_le_ofReal hη.le hWμ
  have hA0 : MeasurableSet (O \ W) := hOo.measurableSet.diff hWm
  have hA0μ : 0 < μ.real (O \ W) := by
    have := le_measureReal_sdiff (μ := μ) (s₁ := O) (s₂ := W)
    have : η ≤ μ.real O / 2 := min_le_right _ _
    linarith
  have hτ : 0 < min (ε' / 4) (μ.real (O \ W)) := lt_min (by positivity) hA0μ
  set τ := min (ε' / 4) (μ.real (O \ W))
  obtain ⟨A, hAA0, hA, hAτ⟩ := portion (O \ W) hA0 τ hτ.le (min_le_right _ _)
  obtain ⟨A1, hA1A, hA1, hA1τ⟩ := portion A hA (τ / 2) (by positivity) (by rw [hAτ]; linarith)
  have hA2 : MeasurableSet (A \ A1) := hA.diff hA1
  have hA2τ : μ.real (A \ A1) = τ / 2 := by rw [measureReal_sdiff hA1A hA1, hAτ, hA1τ]; ring
  have hAV : A ⊆ V := fun x hx => (hAA0 hx).1.2
  have hAU : A ⊆ U := fun x hx => (hAA0 hx).1.1.1
  have hAW : Disjoint A W := Set.disjoint_of_subset_left hAA0 Set.disjoint_sdiff_left
  set S0 := Set.Icc (0 : ℝ) 1 \ (W ∪ A) with hS0def
  have hS0 : MeasurableSet S0 := measurableSet_Icc.diff (hWm.union hA)
  have hI : μ.real (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [measureReal_restrict_apply measurableSet_Icc, Set.inter_self,
      Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have hS0le : μ.real S0 ≤ 1 := hI ▸ measureReal_mono Set.sdiff_subset
  have hS0pos : 0 < μ.real S0 := by
    have h1 := le_measureReal_sdiff (μ := μ) (s₁ := Set.Icc (0 : ℝ) 1) (s₂ := W ∪ A)
    have h2 := measureReal_union_le (μ := μ) W A
    have h3 : η ≤ ε' / 4 := min_le_left _ _
    have h4 : τ ≤ ε' / 4 := min_le_left _ _
    have h5 : ε' ≤ 1 := min_le_right _ _
    linarith
  -- old functions
  set F0 : Set (ℝ → ℝ) := (s.a '' Set.Iio s.n) ∪ (s.b '' Set.Iio s.n) with hF0def
  have hF0 : F0.Finite := ((Set.finite_Iio s.n).image _).union ((Set.finite_Iio s.n).image _)
  have hreg0 : ∀ f ∈ F0, regular f := by
    rintro f (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨(s.simple i hi).1, (s.simple i hi).2.2.1, s.ha i hi⟩
    · exact ⟨(s.simple i hi).2.1, (s.simple i hi).2.2.2, s.hb i hi⟩
  -- the extra pair
  have hδ1 : 0 < min (1 / 2 : ℝ) (τ / 8) := lt_min (by norm_num) (by positivity)
  set δ1 := min (1 / 2 : ℝ) (τ / 8)
  have hT1 : 4 * δ1 ^ 2 * μ.real S0 * ((1 : ℕ) : ℝ) ≤ μ.real A1 := by
    rw [hA1τ, Nat.cast_one, mul_one]
    have h1 : δ1 ≤ 1 / 2 := min_le_left _ _
    have h2 : δ1 ≤ τ / 8 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left hS0le (sq_nonneg δ1),
      mul_le_mul_of_nonneg_left h1 hδ1.le]
  obtain ⟨T1⟩ := tree_exists 1 F0 hF0 hreg0 S0 A1 hS0 hA1 δ1 hδ1.ne' hS0pos hT1
  -- the main tree
  set F2 : Set (ℝ → ℝ) := F0 ∪ (T1.b '' Set.Iio T1.n) with hF2def
  have hF2 : F2.Finite := hF0.union ((Set.finite_Iio T1.n).image _)
  have hreg2 : ∀ f ∈ F2, regular f := by
    rintro f (hf | ⟨i, hi, rfl⟩)
    · exact hreg0 f hf
    · exact T1.rb i hi
  obtain ⟨k, hk⟩ := exists_nat_gt K
  have hκ : (0 : ℝ) < k + 1 := by positivity
  set κ : ℝ := k + 1 with hκdef
  set d : ℕ := ⌈8 * κ ^ 2 / τ⌉₊ + 1 with hddef
  have hd0 : (0 : ℝ) < d := by positivity
  have hdτ : 8 * κ ^ 2 < τ * d := by
    have h1 := Nat.le_ceil (8 * κ ^ 2 / τ)
    have h2 : (d : ℝ) = ⌈8 * κ ^ 2 / τ⌉₊ + 1 := by rw [hddef]; push_cast; ring
    rw [div_le_iff₀ hτ] at h1
    nlinarith
  have hδ : 0 < κ / d := by positivity
  set δ := κ / d with hδdef
  have hKd : K < d * δ := by
    rw [hδdef, mul_div_cancel₀ _ hd0.ne']
    linarith
  have hT2 : 4 * δ ^ 2 * μ.real S0 * d ≤ μ.real (A \ A1) := by
    rw [hA2τ]
    have e : 4 * δ ^ 2 * μ.real S0 * d = 4 * κ ^ 2 * μ.real S0 / d := by
      rw [hδdef]
      field_simp
    rw [e, div_le_iff₀ hd0]
    nlinarith [mul_le_mul_of_nonneg_left hS0le (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)]
  obtain ⟨T2⟩ := tree_exists d F2 hF2 hreg2 S0 (A \ A1) hS0 hA2 δ hδ.ne' hS0pos hT2
  -- the new pairs
  have sa : ∀ i < T2.n + T1.n, supp (join T2.n T2.a T1.a i) A :=
    join_all (P := fun g => supp g A) (fun i hi => supp_mono (T2.sa i hi) Set.sdiff_subset)
      (fun i hi => supp_mono (T1.sa i hi) hA1A)
  have sb : ∀ i < T2.n + T1.n, supp (join T2.n T2.b T1.b i) S0 :=
    join_all (P := fun g => supp g S0) T2.sb T1.sb
  have fb : ∀ i < T2.n + T1.n, ∀ f ∈ F0, pairing f (join T2.n T2.b T1.b i) = 0 :=
    join_all (P := fun g => ∀ f ∈ F0, pairing f g = 0)
      (fun i hi f hf => T2.fb i hi f (Or.inl hf)) T1.fb
  have oldA : ∀ i < s.n, supp (s.a i) Vᶜ := fun i hi x hx hxV => hx (hV i hi x hxV).1
  have oldB : ∀ i < s.n, supp (s.b i) Vᶜ := fun i hi x hx hxV => hx (hV i hi x hxV).2
  have dAS : Disjoint A S0 := Set.disjoint_left.mpr fun x hx hxS => hxS.2 (Or.inr hx)
  obtain ⟨t, hnext, htn, hab, hord⟩ := extend_stage s T2.n (T2.n + T1.n)
    (by have := T1.size; omega) (join T2.n T2.a T1.a) (join T2.n T2.b T1.b)
    (join_all T2.ra T1.ra) (join_all T2.rb T1.rb)
    (join_ortho T2.aa T1.aa fun i hi j hj =>
      pairing_supp (T2.sa i hi) (T1.sa j hj) Set.disjoint_sdiff_left)
    (join_ortho T2.bb T1.bb fun i hi j hj => by
      rw [pairing_comm]
      exact T2.fb i hi _ (Or.inr ⟨j, hj, rfl⟩))
    (fun i hi j hj => pairing_supp (sa i hi) (sb j hj) dAS)
    (fun i hi j hj => pairing_supp (oldA i hi) (supp_mono (sa j hj) hAV) disjoint_compl_left)
    (fun i hi j hj => fb j hj _ (Or.inr ⟨i, hi, rfl⟩))
    (fun i hi j hj => fb j hj _ (Or.inl ⟨i, hi, rfl⟩))
    (fun i hi j hj => pairing_supp (supp_mono (sa i hi) hAV) (oldB j hj) disjoint_compl_right)
    W hWo hWd (fun i hi x hx => ⟨by
      by_contra h
      exact Set.disjoint_left.mp hAW (sa i hi x h) hx, by
      by_contra h
      exact (sb i hi x h).2 (Or.inl hx)⟩)
  refine ⟨t, hnext, fun h hag => ?_⟩
  have hsub : {x | ¬ h.hit U x K} ⊆ (W ∪ A) ∪ (Set.Icc 0 1)ᶜ := by
    intro x hx
    by_contra hx'
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hx'
    obtain ⟨⟨hxW, hxA⟩, hxI⟩ := hx'
    have hxS : x ∈ S0 := ⟨hxI, by rintro (h | h) <;> contradiction⟩
    apply hx
    have ea : ∀ i < T2.n, h.a (s.n + i) = T2.a i := fun i hi => by
      rw [(hag.1 _ (by omega)).1, (hab i (by omega)).1]
      exact join_lt hi
    have eb : ∀ i < T2.n, h.b (s.n + i) = T2.b i := fun i hi => by
      rw [(hag.1 _ (by omega)).2, (hab i (by omega)).2]
      exact join_lt hi
    refine ⟨2 * s.n, 2 * s.n + (T2.n + T1.n), T2.n, d, fun i => s.n + i, δ, hKd,
      fun i hi => ?_, ?_⟩
    · obtain ⟨ho1, ho2, hr1, hr2⟩ := hord i hi
      refine ⟨by rw [(hag.2 _ (by omega)).1, ho1], by rw [(hag.2 _ (by omega)).1, ho2],
        fun hm => hr1 ((hag.2 _ (by omega)).2.mp hm),
        fun hm => hr2 ((hag.2 _ (by omega)).2.mp hm), ?_, fun z => ?_⟩
      · change h.a (s.n + i) x = 0
        rw [ea i hi]
        by_contra hne
        exact hxA (Set.sdiff_subset (T2.sa i hi x hne))
      · change 0 ≤ h.a (s.n + i) z ∧ (h.a (s.n + i) z ≠ 0 → z ∈ U)
        rw [ea i hi]
        exact ⟨T2.pos i hi z, fun hne => hAU (Set.sdiff_subset (T2.sa i hi z hne))⟩
    · exact (T2.branch x hxS).congr fun i _ hi =>
        ⟨congrFun (eb i hi) x, congrArg (fun g => ∫ y, g y ∂μ) (ea i hi)⟩
  have hμA : μ A = ENNReal.ofReal τ := by rw [← hAτ, ofReal_measureReal]
  have hμI : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have h3 : η ≤ ε' / 4 := min_le_left _ _
  have h4 : τ ≤ ε' / 4 := min_le_left _ _
  calc μ {x | ¬ h.hit U x K} ≤ μ ((W ∪ A) ∪ (Set.Icc 0 1)ᶜ) := measure_mono hsub
    _ ≤ μ W + μ A + μ (Set.Icc 0 1)ᶜ :=
      (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal τ + 0 := by rw [hμA, hμI]; gcongr
    _ ≤ ENNReal.ofReal ε := by
      rw [add_zero, ← ENNReal.ofReal_add hη.le hτ.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma build : ∃ h : Halves, h.trees := by
  let B := {U : countableBasis ℝ // ((U : Set ℝ) ∩ Set.Icc 0 1).Nonempty}
  have : Nonempty B := by
    obtain ⟨U, hu, hx, _⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open
      (Set.mem_univ (0 : ℝ)) isOpen_univ
    exact ⟨⟨⟨U, hu⟩, 0, hx, by simp⟩⟩
  obtain ⟨task, onto⟩ := exists_surjective_nat (B × ℕ × ℕ)
  have aux (n : ℕ) (s : Stage) := extend s (task n).1.val.val
    (isOpen_of_mem_countableBasis (task n).1.val.property) (task n).1.property
    (task n).2.1 (1 / ((task n).2.2 + 1 : ℝ)) (by positivity)
  choose next hn hgood using aux
  let S : ℕ → Stage := Nat.rec emptyStage next
  obtain ⟨h, hh⟩ := stage_limit S (fun n => hn n (S n))
  refine ⟨h, ?_⟩
  intro U hu he
  obtain ⟨x, hx, hx'⟩ := he
  obtain ⟨V, hv, hvx, hsub⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open hx hu
  let A : B := ⟨⟨V, hv⟩, x, hvx, hx'⟩
  have hall (k : ℕ) : ∀ᵐ y ∂μ, h.hit V y k := by
    rw [ae_iff]
    by_contra hne
    obtain ⟨r, hr, hr'⟩ := exists_between (pos_of_ne_zero hne)
    have hrt := hr'.trans_le le_top
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hr.ne' hrt.ne)
    obtain ⟨n, hn'⟩ := onto (A, k, m)
    have hbound := hgood n (S n) h (hh (n + 1))
    rw [hn'] at hbound
    apply hr'.not_ge
    refine hbound.trans ?_
    exact (ENNReal.ofReal_le_ofReal hm.le).trans (ENNReal.ofReal_toReal hrt.ne).le
  rw [← ae_all_iff, μ, ae_restrict_iff' measurableSet_Icc] at hall
  filter_upwards [hall] with y hy
  intro hy' K
  obtain ⟨k, hk⟩ := exists_nat_gt K
  obtain ⟨p, q, n, d, j, δ, hd, hj, hb⟩ := hy hy' k
  refine ⟨p, q, n, d, j, δ, hk.trans hd, ?_, hb⟩
  intro i hi
  obtain ⟨hp, hq, hr, hs, hz, ha⟩ := hj i hi
  exact ⟨hp, hq, hr, hs, hz, fun z => ⟨(ha z).1, fun hn => hsub ((ha z).2 hn)⟩⟩

end Helpers

/--
**Banach's Problem 186: a complete orthonormal system with divergent Fourier series.** There is a
sequence $(\varphi_i)_{i \ge 0}$ of square-integrable real functions on $[0, 1]$, with respect to
Lebesgue measure, that is orthonormal, $\int_0^1 \varphi_i \varphi_j \, dx = \delta_{ij}$ for
all $i, j$, and complete, in the sense that every square-integrable $g$ on $[0, 1]$ with
$\int_0^1 g \varphi_i \, dx = 0$ for all $i$ vanishes almost everywhere on $[0, 1]$, such that
the following holds: for every continuous $f \colon \mathbb{R} \to \mathbb{R}$ that is not
identically zero on $[0, 1]$, with Fourier coefficients $c_i = \int_0^1 f \varphi_i \, dx$, the
partial sums $\sum_{i < N} c_i \varphi_i(t)$ are unbounded in $N$ for almost every
$t \in [0, 1]$.

The $\varphi_i$ are not assumed continuous: the source imposes continuity only on $f$, and
continuity of the $\varphi_i$ would make the claim false (taking $f = \varphi_0$ would give
Fourier coefficients $\delta_{0i}$ and bounded partial sums).

Source:
S. Banach, Problem 186 of the Scottish Book; answered by A. M. Olevskii,
"Fourier series with respect to general orthogonal systems" (1975). See
the commentary in R. D. Mauldin (ed.), The Scottish Book, 2nd ed.
(Birkhäuser, 2015).
-/
public theorem banach186_orthonormal_system_divergent_ae :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ i, MeasureTheory.AEStronglyMeasurable (φ i)
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        MeasureTheory.MemLp (φ i) 2
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      (∀ i j, ∫ x in Set.Icc (0 : ℝ) 1, φ i x * φ j x ∂MeasureTheory.volume =
        if i = j then 1 else 0) ∧
      (∀ g : ℝ → ℝ, MeasureTheory.MemLp g 2
          (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →
        (∀ i, ∫ x in Set.Icc (0 : ℝ) 1, g x * φ i x
          ∂MeasureTheory.volume = 0) →
        g =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)] 0) ∧
      ∀ f : C(ℝ, ℝ), (∃ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) →
        ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Icc (0 : ℝ) 1 →
          ∀ M : ℝ, ∃ N : ℕ, M < |∑ i ∈ Finset.range N,
            (∫ x in Set.Icc (0 : ℝ) 1, f x * φ i x ∂MeasureTheory.volume) * φ i t|
    := by
  suffices ∃ h : Halves, h.trees by
    obtain ⟨h, ht⟩ := this
    have ho (i j : ℕ) : pairing (h.system i) (h.system j) = if i = j then 1 else 0 := by
      simpa only [h.inj.eq_iff, Halves.system] using h.ortho (h.order i) (h.order j)
    obtain ⟨φ, he, hm, ho', hc⟩ := complete_system h.system (fun i => h.mem (h.order i))
      ho h.reserve h.infinite
    exact ⟨φ, fun i => ⟨(hm i).aestronglyMeasurable, hm i⟩, ho', hc,
      h.diverge (h.windows_of_trees ht) φ he⟩
  exact build

end MathlibExt.Analysis.FunctionalAnalysis.ScottishBook186Wanted

