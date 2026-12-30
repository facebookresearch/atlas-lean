/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiplicative recurrence along Pythagorean pairs

`MathlibExt.Dynamics.MultStructureRecurrenceWanted.conjecture_holds` proves
`MathlibExt.Dynamics.MultStructureRecurrenceWanted.conjecture`. For a multiplicative action
by measure-preserving equivalences on a probability space, every measurable set of positive
measure has two images with positive intersection measure at indices `2mn` and `m² - n²`,
for some positive integers `m > n`.

The proof averages the covariance of the set along the rational function `2x / (x² - 1)`.
An affine-invariant mean on the rationals and positivity of the covariance kernel make this
average nonnegative. Clearing denominators gives the two integer indices.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-047-0034`), CC BY 4.0.


## Attribution
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-047-0034`), CC BY 4.0. Concrete formulation: a
multiplicative action `T : ℕ → (X ≃ᵐ X)` (that is,
`T (a * b) = T a * T b` and `T 1 = 1`) by measure-preserving
equivalences.
-/

@[expose] public section

namespace MathlibExt.Dynamics.MultStructureRecurrenceWanted

universe u

/-- **Pythagorean-pair recurrence problem (AMR-047-0034).** The proposition that for every
probability space $(X, \mu)$ and every family $(T_a)_{a \ge 1}$, indexed by the positive integers,
of measurable bijections of $X$ with measurable inverses that preserve $\mu$, such that $T_1$ is
the identity and $T_{ab} = T_a \circ T_b$ for all positive integers $a, b$, every measurable set
$A \subseteq X$ with $\mu(A) > 0$ admits positive integers $m > n$ with
$$\mu\bigl(T_{2mn}(A) \cap T_{(m-n)(m+n)}(A)\bigr) > 0.$$ -/
def conjecture : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ]
    (T : ℕ+ → (X ≃ᵐ X)),
    T 1 = MeasurableEquiv.refl X →
    (∀ a b : ℕ+, (T (a * b)).toEquiv = (T a).toEquiv * (T b).toEquiv) →
    (∀ a, MeasureTheory.MeasurePreserving (T a : X → X) μ μ) →
    ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∃ m n : ℕ+, n < m ∧
        0 < μ (⇑(T (2 * m * n)) '' A ∩
          ⇑(T ((m - n) * (m + n))) '' A)

end MathlibExt.Dynamics.MultStructureRecurrenceWanted

end

namespace MathlibExt.Dynamics.MultStructureRecurrenceWanted

open Filter MeasureTheory
open scoped Topology
noncomputable section

private abbrev Avg (ι : Type) := (ι → ℝ) →ₗ[ℝ] ℝ

private def Bd {ι : Type} (f : ι → ℝ) := ∃ C : ℝ, ∀ i, |f i| ≤ C

-- Extend the ultralimit linearly to all functions. Only its values on bounded functions
-- enter the estimates.
private lemma limitAvg {ι : Type} (l : Filter ι) [l.NeBot] :
    ∃ L : Avg ι, ∀ f : ι → ℝ, Bd f →
      ∀ a b, (∀ᶠ i in l, f i ∈ Set.Icc a b) → L f ∈ Set.Icc a b := by
  let u := Ultrafilter.of l
  let S : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f (u : Filter ι) (𝓝 x)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨c * x, hx.const_mul c⟩ }
  have ht (f : S) : ∃ x, Tendsto (f : ι → ℝ) (u : Filter ι) (𝓝 x) := f.property
  let L : S →ₗ[ℝ] ℝ :=
    { toFun := fun f => (ht f).choose
      map_add' := fun f g => tendsto_nhds_unique (ht (f + g)).choose_spec
        ((ht f).choose_spec.add (ht g).choose_spec)
      map_smul' := fun c f => tendsto_nhds_unique (ht (c • f)).choose_spec
        ((ht f).choose_spec.const_mul c) }
  obtain ⟨M, hM⟩ := L.exists_extend
  refine ⟨M, ?_⟩
  rintro f ⟨C, hC⟩ a b h
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), f i ∈ Set.Icc (-C) C from
      Eventually.of_forall fun i => abs_le.mp (hC i)))
  let g : S := ⟨f, x, hx⟩
  have he : M f = (ht g).choose := LinearMap.congr_fun hM g
  rw [he]
  exact isClosed_Icc.mem_of_tendsto (ht g).choose_spec (h.filter_mono (Ultrafilter.of_le l))

private lemma shiftAvg :
    ∃ L : Avg ℕ, (∀ f : ℕ → ℝ, ∀ a b, (∀ i, f i ∈ Set.Icc a b) → L f ∈ Set.Icc a b) ∧
      ∀ f, Bd f → L (fun i => f (i + 1)) = L f := by
  obtain ⟨U, hU⟩ := limitAvg (atTop : Filter ℕ)
  let L : Avg ℕ :=
    { toFun := fun f => U fun n => (∑ i ∈ Finset.range (n + 1), f i) / (n + 1 : ℝ)
      map_add' := by
        intro f g
        simp only [Pi.add_apply, Finset.sum_add_distrib, add_div, ← Pi.add_def, map_add]
      map_smul' := by
        intro c f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]
        exact U.map_smul c _ }
  have hL (f : ℕ → ℝ) (a b : ℝ) (h : ∀ i, f i ∈ Set.Icc a b) : L f ∈ Set.Icc a b := by
    have hh (n : ℕ) : (∑ i ∈ Finset.range (n + 1), f i) / (n + 1 : ℝ) ∈ Set.Icc a b := by
      have hp : 0 < (n + 1 : ℝ) := by positivity
      constructor
      · apply (le_div_iff₀ hp).mpr
        simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range (n + 1))
          (fun i _ => (h i).1)
      · apply (div_le_iff₀ hp).mpr
        simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range (n + 1))
          (fun i _ => (h i).2)
    exact hU _ ⟨max (-a) b, fun n => abs_le.mpr
      ⟨by linarith [(hh n).1, le_max_left (-a) b], (hh n).2.trans (le_max_right _ _)⟩⟩
      a b (Eventually.of_forall hh)
  refine ⟨L, hL, ?_⟩
  rintro f ⟨C, hC⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  let g := (fun i => f (i + 1)) - f
  have he : L g = U (fun n => (f (n + 1) - f 0) / (n + 1 : ℝ)) := by
    change U _ = _
    congr 1
    funext n
    simp only [g, Pi.sub_apply, Finset.sum_range_sub]
  change L g = 0
  rw [he]
  apply eq_of_abs_sub_le_all
  intro ε hε
  rw [sub_zero, abs_le]
  have hb (n : ℕ) : |f (n + 1) - f 0| ≤ 2 * C := by
    exact (abs_sub _ _).trans (by linarith [hC (n + 1), hC 0])
  refine hU _ ⟨2 * C, fun n => ?_⟩ _ _ ?_
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    exact (div_le_self (abs_nonneg _) (by simp)).trans (hb n)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply abs_le.mp
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_iff₀ (by positivity)]
  exact (hb n).trans (by nlinarith [(div_lt_iff₀ hε).mp hN, (Nat.cast_le.mpr hn : (N : ℝ) ≤ n)])

private def Normal (M : Avg ℚ) :=
  ∀ (f : ℚ → ℝ) (a b : ℝ), (∀ i, f i ∈ Set.Icc a b) → M f ∈ Set.Icc a b

private def Inv (M : Avg ℚ) (s : ℚ → ℚ) :=
  ∀ f : ℚ → ℝ, Bd f → M (fun x => f (s x)) = M f

private lemma Normal.bd {M : Avg ℚ} (h : Normal M) {f : ℚ → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : |M f| ≤ C :=
  abs_le.mpr (h f (-C) C fun x => abs_le.mp (hf x))

private lemma Normal.const {M : Avg ℚ} (h : Normal M) (c : ℝ) : M (fun _ => c) = c :=
  let he := h (fun _ => c) c c fun _ => ⟨le_rfl, le_rfl⟩
  le_antisymm he.2 he.1

-- First average the iterates of one map at a time, preserving invariance under R.
-- A limit over finite subfamilies then gives invariance under every map at once.
private lemma fixMean {ι : Type} (s : ι → ℚ → ℚ) (hcomm : ∀ i j, Function.Commute (s i) (s j))
    (R : Set (ℚ → ℚ)) (hR : ∀ i t, t ∈ R → ∃ u ∈ R, t ∘ s i = s i ∘ u)
    (h0 : ∃ M, Normal M ∧ ∀ t ∈ R, Inv M t) :
    ∃ M, Normal M ∧ (∀ t ∈ R, Inv M t) ∧ ∀ i, Inv M (s i) := by
  classical
  obtain ⟨L, hL, hshift⟩ := shiftAvg
  have finite (F : Finset ι) : ∃ M, Normal M ∧ (∀ t ∈ R, Inv M t) ∧ ∀ i ∈ F, Inv M (s i) := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨M, h, h'⟩ := h0
      exact ⟨M, h, h', by simp⟩
    | @insert i F _ ih =>
      obtain ⟨M, h, hr, hf⟩ := ih
      let P (n : ℕ) (f : ℚ → ℝ) := M (fun x => f ((s i)^[n] x))
      let N : Avg ℚ :=
        { toFun := fun f => L fun n => P n f
          map_add' := by
            intro f g
            simp only [P, Pi.add_apply, ← Pi.add_def, map_add]
          map_smul' := by
            intro c f
            simp only [P, Pi.smul_apply, ← Pi.smul_def, map_smul, RingHom.id_apply] }
      have prev (n : ℕ) (t : ℚ → ℚ) (ht : t ∈ R) :
          ∀ f : ℚ → ℝ, Bd f → P n (fun x => f (t x)) = P n f := by
        induction n generalizing t with
        | zero => exact hr t ht
        | succ n ih =>
          obtain ⟨u, hu, he⟩ := hR i t ht
          intro f hb
          obtain ⟨C, hC⟩ := hb
          have hh := ih u hu (fun x => f (s i x)) ⟨C, fun x => hC _⟩
          have he' (x) : t (s i x) = s i (u x) := congrFun he x
          simp only [P, Function.iterate_succ_apply', he']
          exact hh
      refine ⟨N, fun f a b hb => hL _ _ _ fun n => h _ a b fun _ => hb _,
        fun t ht f hb => congrArg L (funext fun n => prev n t ht f hb), ?_⟩
      intro j hj f hb
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have eq (n : ℕ) : P n (fun x => f (s j x)) = P (n + 1) f := by
          simp only [P, Function.iterate_succ_apply']
        obtain ⟨C, hC⟩ := hb
        exact (congrArg L (funext eq)).trans (hshift (fun n => P n f)
          ⟨C, fun n => h.bd fun x => hC _⟩)
      · obtain ⟨C, hC⟩ := hb
        change L _ = L _
        congr 1
        funext n
        simp only [P, (hcomm j i).iterate_right n _]
        exact hf j hj _ ⟨C, fun x => hC _⟩
  choose M hM hr hf using finite
  obtain ⟨U, hU⟩ := limitAvg (atTop : Filter (Finset ι))
  let N : Avg ℚ :=
    { toFun := fun f => U fun F => M F f
      map_add' := by
        intro f g
        simp only [map_add, ← Pi.add_def]
      map_smul' := by
        intro c f
        simp only [map_smul, RingHom.id_apply, ← Pi.smul_def] }
  refine ⟨N, ?_, fun t ht f hb => congrArg U (funext fun F => hr F t ht f hb), ?_⟩
  · intro f a b hb
    exact hU _ ⟨max (-a) b, fun F => (hM F).bd fun x => abs_le.mpr
      ⟨by linarith [(hb x).1, le_max_left (-a) b], (hb x).2.trans (le_max_right _ _)⟩⟩
      a b (Eventually.of_forall fun F => hM F _ _ _ hb)
  rintro i f ⟨C, hC⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hh := hU (fun F => M F ((fun x => f (s i x)) - f))
    ⟨2 * C, fun F => (hM F).bd fun x =>
      (abs_sub _ _).trans (by linarith [hC (s i x), hC x])⟩ 0 0
  apply Set.mem_singleton_iff.mp
  rw [← Set.Icc_self]
  apply hh
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with F hF
  rw [map_sub, hf F i (hF (by simp)) f ⟨C, hC⟩, sub_self]
  exact ⟨le_rfl, le_rfl⟩

private structure Aff (M : Avg ℚ) : Prop where
  norm : Normal M
  add : ∀ c, Inv M (fun x => x + c)
  mul : ∀ c, c ≠ 0 → Inv M (fun x => x * c)

private lemma hasAff : ∃ M, Aff M := by
  let a (c x : ℚ) := x + c
  obtain ⟨M, hn, _, ha⟩ := fixMean a (fun i j x => add_right_comm x j i) ∅
    (by simp) ⟨LinearMap.proj 0, fun f _ _ hf => hf 0, by simp⟩
  let m (c : {q : ℚ // q ≠ 0}) (x : ℚ) := x * c.val
  have hc (i : {q : ℚ // q ≠ 0}) (t) (ht : t ∈ Set.range a) :
      ∃ u ∈ Set.range a, t ∘ m i = m i ∘ u := by
    obtain ⟨c, rfl⟩ := ht
    refine ⟨_, ⟨c / i.val, rfl⟩, ?_⟩
    funext x
    simp [m, a, add_mul, i.property]
  obtain ⟨N, h, h', h''⟩ := fixMean m (fun i j x => mul_right_comm x j.val i.val)
    (Set.range a) hc ⟨M, hn, Set.forall_mem_range.mpr ha⟩
  exact ⟨N, h, fun c => h' _ ⟨c, rfl⟩, fun c hc => h'' ⟨c, hc⟩⟩

variable {M : Avg ℚ}

private lemma Aff.congr (h : Aff M) {f g : ℚ → ℝ} (he : f =ᶠ[cofinite] g) :
    M f = M g := by
  classical
  let d (a x : ℚ) : ℝ := if x = a then 1 else 0
  have hd (a : ℚ) : M (d a) = 0 := by
    have H (b : ℚ) : M (d b) = M (d a) := by
      convert h.add (a - b) (d a) ⟨1, by intro x; unfold d; split <;> simp⟩ using 2
      funext x
      simp [d, show x + (a - b) = a ↔ x = b by constructor <;> intro <;> linarith]
    have le (n : ℕ) : (n : ℝ) * |M (d a)| ≤ 1 := by
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq ℚ n
      have he : |M (∑ b ∈ F, d b)| ≤ 1 := by
        apply h.norm.bd
        intro x
        simp [Finset.sum_apply, d]
        split <;> simp
      simpa [map_sum, H, hF, abs_mul] using he
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / |M (d a)|)
    exact (not_lt_of_ge (le n)) ((div_lt_iff₀ (abs_pos.mpr hn)).mp hn')
  let S := {x | f x ≠ g x}
  have hs : S.Finite := he
  have eq : f - g = ∑ x ∈ hs.toFinset, (f x - g x) • d x := by
    funext x
    by_cases hx : f x = g x <;> simp [Finset.sum_apply, d, S, hx]
  apply sub_eq_zero.mp
  rw [← map_sub, eq]
  simp [hd]

private lemma Aff.changeVar (h : Aff M) {a : ℚ} (ha : a ≠ 0) (b : ℚ)
    {f : ℚ → ℝ} (hf : Bd f) : (M fun x => f (x * a + b)) = M f := by
  obtain ⟨C, hC⟩ := hf
  exact (h.mul a ha (fun x => f (x + b)) ⟨C, fun _ => hC _⟩).trans
    (h.add b f ⟨C, hC⟩)

private abbrev Op := Avg ℚ
private abbrev Kernel := ℚ → ℚ → ℝ
private abbrev pt (a : ℚ) : Op := LinearMap.proj a

private inductive Simple : Op → Prop
  | pt (a : ℚ) : Simple (pt a)
  | add {L N : Op} : Simple L → Simple N → Simple (L + N)
  | smul (c : ℝ) {L : Op} : Simple L → Simple (c • L)

private lemma Simple.sub {L N : Op} (h : Simple L) (h' : Simple N) : Simple (L - N) := by
  have he : L - N = L + (-1 : ℝ) • N := by
    ext f
    simp [sub_eq_add_neg]
  rw [he]
  exact h.add (h'.smul _)

private lemma avAdd (L : Op) (f g : ℚ → ℝ) :
    (L fun x => f x + g x) = L f + L g := L.map_add f g

private lemma avSub (L : Op) (f g : ℚ → ℝ) :
    (L fun x => f x - g x) = L f - L g := L.map_sub f g

private lemma avMul (L : Op) (c : ℝ) (f : ℚ → ℝ) :
    (L fun x => c * f x) = c * L f := L.map_smul c f

private def pair (K : Kernel) (L N : Op) := L fun x => N (K x)

private lemma Simple.swap {L : Op} (h : Simple L) (N : Op) (K : Kernel) :
    (L fun x => N fun y => K x y) = N fun y => L fun x => K x y := by
  induction h with
  | pt => rfl
  | add h h' ih ih' => simp only [LinearMap.add_apply, avAdd, ih, ih']
  | smul c h ih => simp only [LinearMap.smul_apply, smul_eq_mul, avMul, ih]

private structure PD (K : Kernel) : Prop where
  symm : ∀ x y, K x y = K y x
  bd : ∃ C, 0 < C ∧ ∀ x y, |K x y| ≤ C
  pos : ∀ L, Simple L → 0 ≤ pair K L L

variable {K : Kernel} {N L : Op}

private lemma PD.flip (p : PD K) (h : Simple L) (N : Op) : pair K L N = pair K N L := by
  unfold pair
  rw [h.swap N K]
  exact congrArg N (funext fun y => congrArg L (funext fun x => p.symm x y))

private lemma Simple.bound {L : Op} (h : Simple L) {K : Kernel} (p : PD K) :
    Bd (fun x => L (K x)) := by
  induction h with
  | pt a =>
    obtain ⟨C, _, hb⟩ := p.bd
    exact ⟨C, fun x => hb x a⟩
  | add h h' ih ih' =>
    obtain ⟨C, hc⟩ := ih
    obtain ⟨D, hd⟩ := ih'
    exact ⟨C + D, fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩
  | smul c h ih =>
    obtain ⟨C, hc⟩ := ih
    refine ⟨|c| * C, fun x => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _)

private lemma Normal.lower (h : Normal M) {f : ℚ → ℝ} (hb : Bd f) {a : ℝ}
    (hf : ∀ x, a ≤ f x) : a ≤ M f := by
  obtain ⟨C, hc⟩ := hb
  exact (h f a C fun x => ⟨hf x, (le_abs_self _).trans (hc x)⟩).1

-- Approximate the mean by finite linear combinations of evaluations in the kernel pairing.
-- Minimizing the quadratic energy gives a uniform bound by testing both signs of ε.
private lemma PD.approx (p : PD K) (h : Normal M) {ε : ℝ} (he : 0 < ε) :
    ∃ L : Op, Simple L ∧ ∀ N, Simple N →
      |pair K N L - pair K N M| ≤ ε * (1 + pair K N N) := by
  obtain ⟨C, hc, hb⟩ := p.bd
  let E (L : Op) := pair K L L - 2 * pair K L M
  let S := E '' {L | Simple L}
  have hl : BddBelow S := by
    refine ⟨-C, ?_⟩
    rintro _ ⟨L, hs, rfl⟩
    change Simple L at hs
    have hw (x : ℚ) : (-(pair K L L) - C) / 2 ≤ (-1 : ℝ) * L (K x) := by
      have h1 := p.pos _ (hs.sub (.pt x))
      have h2 := p.flip hs (pt x)
      simp only [pair, LinearMap.sub_apply, avSub] at h1
      change pair K L L - L (fun y => K y x) - (L (K x) - K x x) ≥ 0 at h1
      change L (fun y => K y x) = L (K x) at h2
      linarith [(abs_le.mp (hb x x)).2]
    obtain ⟨D, hd⟩ := hs.bound p
    have ha := h.lower (f := fun x => (-1 : ℝ) * L (K x))
      ⟨D, fun x => by simpa using hd x⟩ hw
    rw [avMul] at ha
    unfold E
    rw [p.flip hs M]
    change _ ≤ _ - 2 * M (fun x => L (K x))
    linarith
  have hn : S.Nonempty := ⟨_, pt 0, Simple.pt 0, rfl⟩
  obtain ⟨_, ⟨L, hs, rfl⟩, hL⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (sInf S) (sq_pos_of_pos he))
  change Simple L at hs
  refine ⟨L, hs, fun N hN => ?_⟩
  have hv (c : ℝ) : -(ε ^ 2) < 2 * c * (pair K N L - pair K N M) +
      c ^ 2 * pair K N N := by
    have hm := csInf_le hl (show E (L + c • N) ∈ S from ⟨_, hs.add (hN.smul c), rfl⟩)
    have hq := p.flip hs N
    simp only [E, pair, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      avAdd, avMul] at hm hL hq ⊢
    rw [hq] at hm
    linarith
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < 2 * ε by positivity) <;>
    linarith [hv ε, hv (-ε), mul_nonneg (sq_nonneg ε) (p.pos N hN), sq_nonneg ε]

-- The approximation justifies interchanging the two means on this kernel.
private lemma PD.mean (p : PD K) (h : Normal M) (hn : Normal N) :
    0 ≤ pair K M M ∧ pair K M N = pair K N M := by
  obtain ⟨C, hc, hb⟩ := p.bd
  have aux (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1 / 2) (A : Op) (ha : Normal A) :
      ∃ L, Simple L ∧ pair K L L ≤ 4 * C + 3 ∧
        (∀ P, Simple P → |pair K P L - pair K P A| ≤ ε * (1 + pair K P P)) ∧
        ∀ P, Normal P → |pair K P L - pair K P A| ≤ ε * (1 + C) := by
    obtain ⟨L, hs, heL⟩ := p.approx ha he
    have hu (P : Op) (hp : Normal P) : |pair K P L - pair K P A| ≤ ε * (1 + C) := by
      unfold pair
      rw [← map_sub]
      apply hp.bd
      intro x
      exact (heL _ (.pt x)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right ((abs_le.mp (hb x x)).2) _) he.le)
    refine ⟨L, hs, ?_, heL, hu⟩
    have H := (abs_le.mp (heL L hs)).2
    rw [p.flip hs A] at H
    have hu' : pair K A L ≤ 2 * C + 1 := by
      have hq := hu A ha
      have hq' : |pair K A A| ≤ C := ha.bd fun x => ha.bd (hb x)
      have hz := mul_le_mul_of_nonneg_right he' (by linarith : 0 ≤ 1 + C)
      linarith [(abs_le.mp hq).2, (abs_le.mp hq').2]
    linarith [mul_le_mul_of_nonneg_right he' (by linarith [p.pos L hs] : 0 ≤ 1 + pair K L L)]
  suffices ∀ δ : ℝ, 0 < δ → -δ ≤ pair K M M ∧ |pair K M N - pair K N M| ≤ δ by
    exact ⟨le_of_forall_pos_le_add (fun δ hd => by linarith [(this δ hd).1]),
      eq_of_abs_sub_le_all fun δ hd => (this δ hd).2⟩
  intro δ hd
  let ε := min (1 / 2) (δ / (20 * (1 + C)))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 / 2 := min_le_left _ _
  have hδ : ε * (20 * (1 + C)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨L, hl, hll, h1, h2⟩ := aux ε he he' M h
  obtain ⟨P, hp, hpp, h3, h4⟩ := aux ε he he' N hn
  have h5 := abs_le.mp (h1 P hp)
  have h6 := abs_le.mp (h3 L hl)
  have h7 := abs_le.mp (h1 L hl)
  have h8 := abs_le.mp (h2 M h)
  have h9 := abs_le.mp (h2 N hn)
  have h10 := abs_le.mp (h4 M h)
  rw [abs_le]
  constructor
  · nlinarith [p.flip hl M, p.pos L hl]
  · constructor <;> nlinarith [p.flip hl P, p.flip hp M, p.flip hl N]

private def combine (L : Op) (w : ℚ → Op) : Op :=
  { toFun := fun f => L fun i => w i f
    map_add' := by simp only [map_add, avAdd, forall_const]
    map_smul' := by simp only [map_smul, RingHom.id_apply, smul_eq_mul, avMul, forall_const] }

private lemma Simple.combine {L : Op} (h : Simple L) {w : ℚ → Op} (hw : ∀ i, Simple (w i)) :
    Simple (combine L w) := by
  induction h with
  | pt a => exact hw a
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ ih => exact ih.smul c

private lemma PD.gram (p : PD K) {w : ℚ → Op} (hw : ∀ i, Simple (w i)) (L : Op)
    (hs : Simple L) : 0 ≤ L fun i => L fun j => pair K (w i) (w j) := by
  convert p.pos _ (hs.combine hw) using 1
  change _ = L (fun i => w i (fun x => L fun j => w j (K x)))
  exact congrArg L (funext fun i => ((hw i).swap L (fun x j => w j (K x))).symm)

private lemma Simple.uniform {L : Op} (hs : Simple L) (C : ℝ) :
    ∃ D, ∀ f : ℚ → ℝ, (∀ i, |f i| ≤ C) → |L f| ≤ D := by
  induction hs with
  | pt a => exact ⟨C, fun _ hf => hf a⟩
  | add _ _ ih ih' =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := ih'
    exact ⟨d + e, fun f hf => (abs_add_le _ _).trans (add_le_add (hd f hf) (he f hf))⟩
  | smul c _ ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨|c| * d, fun f hf => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hd f hf) (abs_nonneg _)

private lemma PD.avgGram (p : PD K) (h : Normal M) (w : ℚ → ℚ → ℚ → Op)
    (hw : ∀ y x i, Simple (w y x i)) (C : ℝ) (hc : 0 < C)
    (hb : ∀ y x i j, |pair K (w y x i) (w y x j)| ≤ C) :
    0 ≤ M fun i => M fun j => M fun y => M fun x => pair K (w y x i) (w y x j) := by
  let k (y x i j : ℚ) := pair K (w y x i) (w y x j)
  suffices PD (fun i j => M fun y => M fun x => k y x i j) from (this.mean h h).1
  refine ⟨fun i j => congrArg M (funext fun y => congrArg M (funext fun x =>
    p.flip (hw y x i) _)), ⟨C, hc, fun i j => h.bd fun y => h.bd fun x => hb y x i j⟩, ?_⟩
  intro L hs
  have H : ∀ y x, 0 ≤ L fun i => L fun j => k y x i j := fun y x => p.gram (hw y x) L hs
  obtain ⟨D, hd⟩ := hs.uniform C
  obtain ⟨E, he⟩ := hs.uniform D
  have hb' (y x) : |L fun i => L fun j => k y x i j| ≤ E :=
    he _ fun i => hd _ (hb y x i)
  unfold pair
  simp only [hs.swap M]
  exact h.lower ⟨E, fun y => h.bd (hb' y)⟩ fun y => h.lower ⟨E, hb' y⟩ (H y)

private abbrev KernelQ := ℚ → ℚ → ℚ

private def mix (M : Op) (K : Kernel) (f g : KernelQ) := M fun y => M fun x => K (f y x) (g y x)

-- If the averaged difference has zero squared norm, its pairing with z vanishes.
-- Test positivity on t times the difference plus z for every real t.
private lemma PD.cancel (p : PD K) (h : Normal M) (f g : ℚ → KernelQ) (z : KernelQ)
    (he : (M fun i => M fun j => mix M K (f i) (f j) - mix M K (f i) (g j) -
      (mix M K (g i) (f j) - mix M K (g i) (g j))) = 0) :
    (M fun i => mix M K (f i) z - mix M K (g i) z) = 0 := by
  obtain ⟨C, hc, hb⟩ := p.bd
  have H (t : ℝ) : 0 ≤ t * ((M fun i => mix M K (f i) z - mix M K (g i) z) +
      (M fun i => mix M K (f i) z - mix M K (g i) z)) + mix M K z z := by
    let w (y x i) := t • (pt (f i y x) - pt (g i y x)) + pt (z y x)
    have hw (y x i) : Simple (w y x i) :=
      (((Simple.pt _).sub (.pt _)).smul t).add (.pt _)
    have eq (y x i j) : pair K (w y x i) (w y x j) =
        t * (t * (K (f i y x) (f j y x) - K (f i y x) (g j y x) -
          (K (g i y x) (f j y x) - K (g i y x) (g j y x)))) +
        t * ((K (f i y x) (z y x) - K (g i y x) (z y x)) +
          (K (f j y x) (z y x) - K (g j y x) (z y x))) + K (z y x) (z y x) := by
      simp only [w, pair, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        smul_eq_mul, pt, LinearMap.proj_apply]
      rw [p.symm (z y x) (f j y x), p.symm (z y x) (g j y x)]
      ring
    have bd (y x i j) : |pair K (w y x i) (w y x j)| ≤
        |t| * (|t| * ((C + C) + (C + C))) + |t| * ((C + C) + (C + C)) + C := by
      rw [eq]
      apply (abs_add_le _ _).trans
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (hb _ _)
      · rw [abs_mul, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _)))
          ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))))
      · rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (abs_add_le _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _)))
          ((abs_sub _ _).trans (add_le_add (hb _ _) (hb _ _))))
    have hh := p.avgGram h w hw _ (by positivity) bd
    simp only [eq, mix, avAdd, avSub, avMul, h.const] at hh he ⊢
    rw [he, mul_zero, mul_zero, zero_add] at hh
    exact hh
  generalize (M fun i => mix M K (f i) z - mix M K (g i) z) = a at H ⊢
  by_contra ha
  have hn : a + a ≠ 0 := by intro hh; apply ha; linarith
  have hh := H ((-mix M K z z - 1) / (a + a))
  rw [div_mul_cancel₀ _ hn] at hh
  linarith

private def wave (g : ℚ → ℚ) (c d : ℚ) : KernelQ := fun y x => g (x + y * c + d)

private lemma PD.vars (p : PD K) (h : Aff M) (f g : KernelQ) {a : ℚ}
    (ha : a ≠ 0) (b : ℚ) (s : ℚ → ℚ) :
    mix M K f g = M fun y => M fun x =>
      K (f (y * a + b) (x + s y)) (g (y * a + b) (x + s y)) := by
  obtain ⟨C, _, hb⟩ := p.bd
  unfold mix
  rw [← h.changeVar ha b ⟨C, fun y => h.norm.bd fun x => hb _ _⟩]
  exact congrArg M (funext fun y => (h.add (s y) _ ⟨C, fun x => hb _ _⟩).symm)

-- For unequal slopes a triangular change of variables reduces the arguments to x+y and x.
private lemma PD.waves (p : PD K) (h : Aff M) (g : ℚ → ℚ) {c e : ℚ} (d f : ℚ)
    (hne : c ≠ e) :
    mix M K (wave g c d) (wave g e f) =
      mix M K (wave g 1 0) (wave g 0 0) := by
  have he := sub_ne_zero.mpr hne
  rw [p.vars h _ _ (inv_ne_zero he) ((f - d) / (c - e))
    (fun y => -((y * (c - e)⁻¹ + (f - d) / (c - e)) * e + f))]
  unfold mix wave
  congr 1
  funext y
  congr 1
  funext x
  congr 2 <;> field_simp <;> ring

private def Escapes (c : ℚ → ℚ) := ∀ t, ∀ᶠ a in cofinite, c a ≠ t

private lemma PD.waveCancel (p : PD K) (h : Aff M) (g : ℚ → ℚ) (z : KernelQ)
    {c e : ℚ → ℚ} (hc : Escapes c) (he : Escapes e) (d f : ℚ → ℚ) :
    (M fun i => mix M K (wave g (c i) (d i)) z - mix M K (wave g (e i) (f i)) z) = 0 := by
  apply p.cancel h.norm (fun i => wave g (c i) (d i)) (fun i => wave g (e i) (f i)) z
  have hh (a b : ℚ) (v : ℚ → ℚ) (hv : Escapes v) (w : ℚ → ℚ) :
      (M fun j => mix M K (wave g a b) (wave g (v j) (w j))) =
        mix M K (wave g 1 0) (wave g 0 0) := by
    refine (h.congr (g := fun _ => mix M K (wave g 1 0) (wave g 0 0)) ?_).trans
      (h.norm.const _)
    filter_upwards [hv a] with j hj
    exact p.waves h g _ _ hj.symm
  simp only [avSub, hh _ _ _ hc, hh _ _ _ he, sub_self, h.norm.const]

private def ratK (φ : ℚ → ℝ) (x y : ℚ) := φ (x / y)

private def slope (a c e b : ℚ) := (a - b) * (c / a - e / b)

private lemma slope_esc {a c e : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Escapes (slope a c e) := by
  intro t
  by_cases he : ∃ b : ℚ, b ≠ 0 ∧ slope a c e b = t
  · obtain ⟨b, hb, rfl⟩ := he
    filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne b,
      eventually_cofinite_ne (a ^ 2 * e / (b * c))] with x hx hxb hxc
    intro heq
    apply hxc
    apply (eq_div_iff (mul_ne_zero hb hc)).mpr
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxb)
    unfold slope at heq
    field_simp at heq
    linarith
  · filter_upwards [eventually_cofinite_ne 0] with x hx
    exact fun ht => he ⟨x, hx, ht⟩

private def shiftedWave (g : ℚ → ℚ) (c d a : ℚ) : KernelQ :=
  fun y x => (y + a) * wave g (c / a) d y x

private def offset (a c e d f b : ℚ) := d - f - b * (c / a - e / b)

variable {φ : ℚ → ℝ}

private lemma shiftedPair (p : PD (ratK φ)) (h : Aff M) (g : ℚ → ℚ) (a c d e f b : ℚ)
    (hab : a ≠ b) :
    mix M (ratK φ) (shiftedWave g c d a) (shiftedWave g e f b) =
    mix M (ratK φ) (wave g (slope a c e b) (offset a c e d f b))
      (fun y x => y / (y + 1) * g x) := by
  rw [p.vars h _ _ (sub_ne_zero.mpr hab) (-b) (fun y => -((y * (a - b) + -b) * (e / b) + f))]
  unfold mix
  congr 1
  funext y
  congr 1
  funext x
  have hn := sub_ne_zero.mpr hab
  unfold shiftedWave wave ratK slope offset
  have h1 : x + -((y * (a - b) + -b) * (e / b) + f) + (y * (a - b) + -b) * (c / a) + d =
      x + y * ((a - b) * (c / a - e / b)) + (d - f - b * (c / a - e / b)) := by ring
  have h2 : x + -((y * (a - b) + -b) * (e / b) + f) + (y * (a - b) + -b) * (e / b) + f =
      x := by ring
  rw [h1, h2, show y * (a - b) + -b + a = (a - b) * (y + 1) by ring,
    show y * (a - b) + -b + b = (a - b) * y by ring, mul_assoc, mul_assoc,
    mul_div_mul_left _ _ hn]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  congr 1
  ring

private def modWave (g : ℚ → ℚ) (c d : ℚ) : KernelQ :=
  fun y x => (y + 1) * wave g c d y x

-- Dilating y replaces the two factors y+1 and g(x+cy+d) by y+a and g(x+(c/a)y+d).
-- Pairing two such expressions gives slopes that take each value only finitely often.
private lemma slopeFree (p : PD (ratK φ)) (h : Aff M) (g v : ℚ → ℚ)
    {c e : ℚ} (hc : c ≠ 0) (he : e ≠ 0) (d f : ℚ) :
    mix M (ratK φ) (modWave g c d) (fun y x => y * v x) =
      mix M (ratK φ) (modWave g e f) (fun y x => y * v x) := by
  let z : KernelQ := fun y x => y * v x
  have hs (c d a : ℚ) (ha : a ≠ 0) :
      mix M (ratK φ) (shiftedWave g c d a) z = mix M (ratK φ) (modWave g c d) z := by
    rw [p.vars h _ _ ha 0 (fun _ => 0)]
    simp only [mix, shiftedWave, modWave, wave, ratK, z, add_zero,
      show ∀ y : ℚ, y * a * (c / a) = y * c from fun y => by field_simp]
    congr 1
    funext y
    congr 1
    funext x
    rw [show y * a + a = a * (y + 1) by ring, mul_assoc, mul_comm y a, mul_assoc,
      mul_div_mul_left _ _ ha]
  have hz := p.cancel h.norm (shiftedWave g c d) (shiftedWave g e f) z
  have hp (a : ℚ) (ha : a ≠ 0) (u v : ℚ) (hu : u ≠ 0) :
      (M fun b => mix M (ratK φ) (shiftedWave g u v a) (shiftedWave g c d b) -
        mix M (ratK φ) (shiftedWave g u v a) (shiftedWave g e f b)) = 0 := by
    refine (h.congr ?_).trans (p.waveCancel h g (fun y x => y / (y + 1) * g x)
      (slope_esc (e := c) ha hu) (slope_esc (e := e) ha hu)
      (offset a u c v d) (offset a u e v f))
    filter_upwards [eventually_cofinite_ne a] with b hb
    rw [shiftedPair p h _ _ _ _ _ _ _ hb.symm, shiftedPair p h _ _ _ _ _ _ _ hb.symm]
  apply sub_eq_zero.mp
  refine (h.norm.const _).symm.trans ((h.congr ?_).trans (hz ?_))
  · filter_upwards [eventually_cofinite_ne 0] with a ha
    rw [hs _ _ _ ha, hs _ _ _ ha]
  · refine (h.congr ?_).trans (h.norm.const 0)
    filter_upwards [eventually_cofinite_ne 0] with a ha
    rw [avSub, hp a ha c d hc, hp a ha e f he, sub_zero]

private def triple (a i : ℚ) : KernelQ :=
  fun y x => (y + a + i) * ((x + y + a)⁻¹ * (x - y - a)⁻¹)

-- After normalizing the two linear numerators, the shifts i and j occur only in the
-- slope and intercept. Thus the pairing is independent of them off the exceptional line.
private lemma triplePair (p : PD (ratK φ)) (h : Aff M) (a b i j : ℚ)
    (hne : a + i ≠ b + j) :
    mix M (ratK φ) (triple a i) (triple b j) =
      mix M (ratK φ) (modWave (fun t => (t + a)⁻¹ / (t + b)⁻¹) 1 0)
        (fun y x => y * ((x - b)⁻¹ / (x - a)⁻¹)) := by
  let r := a + i - (b + j)
  have hr : r ≠ 0 := sub_ne_zero.mpr hne
  refine Eq.trans ?_ (slopeFree p h _ (fun x => (x - b)⁻¹ / (x - a)⁻¹)
    (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hr) one_ne_zero (-(2 * (b + j))) 0)
  rw [p.vars h _ _ hr (-(b + j)) (fun y => y * r + -(b + j))]
  unfold mix
  congr 1
  funext y
  congr 1
  funext x
  unfold ratK triple modWave wave
  rw [show y * r + -(b + j) + a + i = r * (y + 1) by unfold r; ring,
    show y * r + -(b + j) + b + j = r * y by ring,
    show x + (y * r + -(b + j)) + (y * r + -(b + j)) = x + y * (2 * r)+ -(2 * (b + j)) by ring,
    add_sub_cancel_right, mul_assoc r, mul_assoc r, mul_div_mul_left _ _ hr]
  congr 1
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private def legs (x : ℚ) := 2 * x / ((x + 1) * (x - 1))

private def step (k y : ℚ) := (y + k) / y

private lemma tripleEval (p : PD (ratK φ)) (h : Aff M) (a k t : ℚ) :
    mix M (ratK φ) (triple a k) (fun _ x => (2 * t * x)⁻¹) =
      M fun y => M fun x => φ (legs x * (step k y * t)) := by
  obtain ⟨C, _, hb⟩ := p.bd
  rw [p.vars h _ _ one_ne_zero (-a) (fun _ => 0)]
  apply h.congr
  filter_upwards [eventually_cofinite_ne 0] with y hy
  refine (h.mul y hy _ ⟨C, fun x => hb _ _⟩).symm.trans ?_
  congr 1
  funext x
  simp only [ratK, triple, legs, step, mul_one, add_zero,
    show x * y + (y + -a) + a = (x + 1) * y by ring,
    show x * y - (y + -a) - a = (x - 1) * y by ring,
    div_eq_mul_inv, mul_inv, inv_inv]
  congr 1
  field_simp
  ring

-- Compare the shifted numerator y+k with y by pairing their translates. Rescaling x by y
-- turns this shift into multiplication by (y+k)/y inside the average.
private lemma harmonic (p : PD (ratK φ)) (h : Aff M) (k t : ℚ) :
    (M fun y => M fun x => φ (legs x * (step k y * t))) =
      M fun x => φ (legs x * t) := by
  let z : KernelQ := fun _ x => (2 * t * x)⁻¹
  have hc := p.cancel h.norm (fun a => triple a k) (fun a => triple a 0) z
  have he (a : ℚ) : mix M (ratK φ) (triple a 0) z = M fun x => φ (legs x * t) := by
    unfold z
    rw [tripleEval p h]
    refine (h.congr ?_).trans (h.norm.const _)
    filter_upwards [eventually_cofinite_ne 0] with y hy
    simp [step, hy]
  apply sub_eq_zero.mp
  refine (h.norm.const _).symm.trans ((congrArg M ?_).trans (hc ?_))
  · funext a
    rw [he]
    unfold z
    rw [tripleEval p h]
  · refine (congrArg M ?_).trans (h.norm.const _)
    funext a
    refine (h.congr ?_).trans (h.norm.const _)
    filter_upwards [eventually_cofinite_ne a, eventually_cofinite_ne (a + k),
      eventually_cofinite_ne (a - k)] with b hb hb' hb''
    rw [triplePair p h a b k k (by intro e; apply hb; linarith),
      triplePair p h a b k 0 (by intro e; apply hb'; linarith),
      triplePair p h a b 0 k (by intro e; apply hb''; linarith),
      triplePair p h a b 0 0 (by intro e; apply hb; linarith)]
    simp

private lemma PD.swapPair (p : PD K) (h : Normal M) (f : ℚ → ℚ) (g : KernelQ) :
    (M fun i => M fun j => M fun y => K (f i) (g j y)) =
      M fun j => M fun y => M fun i => K (f i) (g j y) := by
  let A := combine M fun i => pt (f i)
  let B := combine M fun j => combine M fun y => pt (g j y)
  have ha : Normal A := fun _ _ _ hf => h _ _ _ fun _ => hf _
  have hb : Normal B := fun _ _ _ hf => h _ _ _ fun _ => h _ _ _ fun _ => hf _
  refine (p.mean ha hb).2.trans ?_
  change (M fun j => M fun y => M fun i => K (g j y) (f i)) = _
  simp_rw [p.symm (g _ _) (f _)]

private lemma PD.swapAvg (p : PD K) (h : Normal M) (f g : ℚ → ℚ) :
    (M fun i => M fun j => K (f i) (g j)) = M fun j => M fun i => K (f i) (g j) := by
  simpa only [h.const] using p.swapPair h f (fun j _ => g j)

-- Positivity upgrades the identity for constant t to one with a multiplier depending on y.
private lemma stepCancel (p : PD (ratK φ)) (h : Aff M) (k : ℚ) (v : ℚ → ℚ) :
    (M fun i => M fun y => φ (legs i * (step k y * v y))) =
      M fun i => M fun y => φ (legs i * v y) := by
  let f (i : ℚ) : KernelQ := fun y _ => legs i * step k y
  let g (i : ℚ) : KernelQ := fun _ _ => legs i
  let z : KernelQ := fun y _ => (v y)⁻¹
  let B := M fun i => M fun j => ratK φ (legs i) (legs j)
  have ff (i j : ℚ) : mix M (ratK φ) (f i) (f j) = ratK φ (legs i) (legs j) := by
    simp only [mix, f, h.norm.const]
    refine (h.congr ?_).trans (h.norm.const _)
    filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne (-k)] with y hy hk
    unfold ratK step
    rw [mul_div_mul_right _ _ (div_ne_zero (by intro e; apply hk; linarith) hy)]
  have gg (i j : ℚ) : mix M (ratK φ) (g i) (g j) = ratK φ (legs i) (legs j) := by
    simp only [mix, g, h.norm.const]
  have fg : (M fun i => M fun j => mix M (ratK φ) (f i) (g j)) = B := by
    refine Eq.trans ?_ ((p.swapPair h.norm legs (fun j y => legs j / step k y)).trans ?_)
    · simp only [mix, f, g, h.norm.const, ratK, div_eq_mul_inv, mul_inv, inv_inv]
      simp_rw [mul_assoc, mul_comm (step k _) (legs _)⁻¹]
    · unfold B
      rw [p.swapAvg h.norm legs legs]
      congr 1
      funext j
      simpa only [ratK, div_eq_mul_inv, mul_inv, inv_inv, mul_comm (legs j)⁻¹] using
        harmonic p h k (legs j)⁻¹
  have gf (i j : ℚ) : mix M (ratK φ) (g i) (f j) = mix M (ratK φ) (f i) (g j) := by
    obtain ⟨C, _, hb⟩ := p.bd
    simp only [mix, f, g, h.norm.const]
    rw [← h.changeVar (neg_ne_zero.mpr one_ne_zero) (-k)
      (f := fun y => ratK φ (legs i) (legs j * step k y)) ⟨C, fun y => hb _ _⟩]
    congr 1
    funext y
    rw [show step k (y * -1 + -k) = (step k y)⁻¹ by
      unfold step
      rw [show y * -1 + -k + k = -y by ring, show y * -1 + -k = -(y + k) by ring,
        neg_div_neg_eq, inv_div]]
    simp only [ratK, div_eq_mul_inv, mul_inv, inv_inv]
    ring_nf
  have he := p.cancel h.norm f g z (by
    simp only [ff, gg, gf, avSub]
    change B - _ - (_ - B) = _
    rw [fg, sub_self])
  simpa only [mix, f, g, z, ratK, h.norm.const, div_inv_eq_mul, mul_assoc, avSub,
    sub_eq_zero] using he

private lemma legs_ne : ∀ᶠ x in cofinite, legs x ≠ 0 := by
  filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne 1,
    eventually_cofinite_ne (-1)] with x hx h₁ h₂
  exact div_ne_zero (mul_ne_zero (by norm_num) hx)
    (mul_ne_zero (by intro e; apply h₂; linarith) (sub_ne_zero.mpr h₁))

-- Factor 1 / legs y as ((y+1)/y) ((y-1)/y) (y/2) away from zero and the two poles.
-- Removing the first two factors reduces the double average to a dilation of the mean.
private lemma legsMean (p : PD (ratK φ)) (h : Aff M) :
    0 ≤ M fun x => φ (legs x) := by
  obtain ⟨C, _, hb⟩ := p.bd
  have hb' : Bd φ := ⟨C, fun x => by simpa [ratK] using hb x 1⟩
  have row (x : ℚ) (hx : x ≠ 0) : M (ratK φ x) = M φ := by
    simp_rw [show ratK φ x = fun y => φ (y * x⁻¹) from funext fun y =>
      (p.symm x y).trans (by simp [ratK, div_eq_mul_inv])]
    exact h.mul _ (inv_ne_zero hx) φ hb'
  have col (f : ℚ → ℚ) (hf : ∀ᶠ x in cofinite, f x ≠ 0) :
      (M fun i => M fun j => ratK φ (f i) j) = M φ := by
    refine (h.congr ?_).trans (h.norm.const _)
    filter_upwards [hf] with i hi
    exact row _ hi
  have hh : (M fun i => M fun j => ratK φ i j) = M φ :=
    col id (eventually_cofinite_ne 0)
  have hf : (M fun i => M fun j => ratK φ (legs i) (legs j)) = M φ := by
    refine Eq.trans ?_ ((stepCancel p h 1 (fun y => step (-1) y * (y / 2))).trans ?_)
    · congr 1
      funext i
      apply h.congr
      filter_upwards [eventually_cofinite_ne 0] with y hy
      unfold ratK legs step
      congr 1
      rw [div_div_eq_mul_div]
      field_simp
      ring
    rw [stepCancel p h (-1) (fun y => y / 2)]
    refine (h.congr ?_).trans (h.norm.const _)
    filter_upwards [legs_ne] with i hi
    simp_rw [show ∀ y : ℚ, legs i * (y / 2) = y * (legs i / 2) from fun y => by ring]
    exact h.mul _ (div_ne_zero hi (by norm_num)) φ hb'
  have hg : (M fun i => M fun j => ratK φ i (legs j)) = M φ := by
    refine (p.swapAvg h.norm (fun i => i) legs).trans ?_
    simp_rw [p.symm _ (legs _)]
    exact col legs legs_ne
  have hz := p.cancel h.norm (fun i _ _ => legs i) (fun i _ _ => i) (fun _ _ => 1) (by
    simp only [mix, h.norm.const, avSub, hf, hg, hh, col legs legs_ne, sub_self])
  simp only [mix, ratK, h.norm.const, div_one, avSub, sub_eq_zero] at hz
  rw [hz, ← hh]
  exact (p.mean h.norm h.norm).1

private def valQ (a : ℕ+) : ℚ := (a : ℕ)

private lemma valQ_pos (a : ℕ+) : 0 < valQ a := Nat.cast_pos.mpr a.pos

private lemma valQ_mul (a b : ℕ+) : valQ (a * b) = valQ a * valQ b := by
  simp [valQ, PNat.mul_coe]

private lemma valQ_inj {a b : ℕ+} (h : valQ a = valQ b) : a = b :=
  PNat.coe_injective (Nat.cast_injective (R := ℚ) h)

private lemma represent (q : ℚ) (hq : q ≠ 0) : ∃ a b : ℕ+, |q| = valQ a / valQ b := by
  refine ⟨⟨q.num.natAbs, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
    (Rat.num_ne_zero.mpr hq))⟩, ⟨q.den, q.den_pos⟩, ?_⟩
  change |q| = (q.num.natAbs : ℚ) / q.den
  have he : (q.num.natAbs : ℚ) = |(q.num : ℚ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [he, ← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) q.den), ← abs_div, Rat.num_div_den]


private lemma legIndices (x : ℚ) (hx : legs x ≠ 0) :
    ∃ m n : ℕ+, n < m ∧
      |legs x| = valQ (2 * m * n) / valQ ((m - n) * (m + n)) := by
  have hx' : x ≠ 0 := by
    rintro rfl
    simp [legs] at hx
  obtain ⟨a, b, hab⟩ := represent x hx'
  have hd : |legs x| = 2 * valQ a * valQ b / |valQ a ^ 2 - valQ b ^ 2| := by
    have he : (x + 1) * (x - 1) = |x| ^ 2 - 1 := by rw [sq_abs]; ring
    unfold legs
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2), he, hab,
      show (valQ a / valQ b) ^ 2 - 1 = (valQ a ^ 2 - valQ b ^ 2) / valQ b ^ 2 by
        have hb := (valQ_pos b).ne'
        field_simp, abs_div, abs_of_nonneg (sq_nonneg (valQ b)), div_div_eq_mul_div]
    have hb := (valQ_pos b).ne'
    field_simp
  have hh (m n : ℕ+) (hn : n < m) :
      valQ (2 * m * n) / valQ ((m - n) * (m + n)) =
        2 * valQ m * valQ n / |valQ m ^ 2 - valQ n ^ 2| := by
    have hnm := (PNat.coe_lt_coe _ _).mpr hn
    have hlt : valQ n < valQ m := Nat.cast_lt.mpr hnm
    rw [abs_of_pos (sub_pos.mpr (pow_lt_pow_left₀ hlt (valQ_pos n).le (by decide : 2 ≠ 0))),
      sq_sub_sq]
    simp only [valQ, PNat.mul_coe, PNat.add_coe, PNat.sub_coe, ite_eq_left hn,
      Nat.cast_sub hnm.le, PNat.val_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  rcases lt_trichotomy a b with h | rfl | h
  · refine ⟨b, a, h, hd.trans ?_⟩
    rw [hh b a h, abs_sub_comm, mul_right_comm]
  · simp [hx] at hd
  · exact ⟨a, b, h, hd.trans (hh a b h).symm⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma gramPos (V : ℚ → X → ℝ)
    (hi : ∀ i j, Integrable (fun x => V i x * V j x) μ)
    (L : Op) (hs : Simple L) :
    0 ≤ pair (fun i j => ∫ x, V i x * V j x ∂μ) L L := by
  let v (A : Op) (x : X) := A fun i => V i x
  have aux (i : ℚ) (A : Op) (ha : Simple A) :
      Integrable (fun x => V i x * v A x) μ ∧
      (A fun j => ∫ x, V i x * V j x ∂μ) = ∫ x, V i x * v A x ∂μ := by
    induction ha with
    | pt j => exact ⟨hi i j, rfl⟩
    | add _ _ ih ik =>
      simp only [v, LinearMap.add_apply, mul_add] at *
      rw [integral_add ih.1 ik.1, ih.2, ik.2]
      exact ⟨ih.1.add ik.1, rfl⟩
    | smul c _ ih =>
      simp only [v, LinearMap.smul_apply, smul_eq_mul, mul_left_comm (V i _) c] at *
      rw [integral_const_mul, ih.2]
      exact ⟨ih.1.const_mul c, rfl⟩
  have outer (A : Op) (ha : Simple A) :
      Integrable (fun x => v A x * v L x) μ ∧
      (A fun i => ∫ x, V i x * v L x ∂μ) = ∫ x, v A x * v L x ∂μ := by
    induction ha with
    | pt j => exact ⟨(aux j L hs).1, rfl⟩
    | add _ _ ih ik =>
      simp only [v, LinearMap.add_apply, add_mul] at *
      rw [integral_add ih.1 ik.1, ih.2, ik.2]
      exact ⟨ih.1.add ik.1, rfl⟩
    | smul c _ ih =>
      simp only [v, LinearMap.smul_apply, smul_eq_mul, mul_assoc] at ih ⊢
      rw [integral_const_mul, ih.2]
      exact ⟨ih.1.const_mul c, rfl⟩
  unfold pair
  simp_rw [fun i => (aux i L hs).2, (outer L hs).2]
  exact integral_nonneg fun x => mul_self_nonneg _


variable [IsProbabilityMeasure μ]

private lemma centered (S U : Set X) (hS : MeasurableSet S) (hU : MeasurableSet U)
    (d : ℝ) (hs : μ.real S = d) (hu : μ.real U = d) :
    Integrable (fun x => (S.indicator 1 x - d) * (U.indicator 1 x - d)) μ ∧
      (∫ x, (S.indicator 1 x - d) * (U.indicator 1 x - d) ∂μ) =
        μ.real (S ∩ U) - d ^ 2 := by
  have hi (B : Set X) (hB : MeasurableSet B) : Integrable (B.indicator (1 : X → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB
  have he (x : X) : (S.indicator 1 x - d) * (U.indicator 1 x - d) =
      (S ∩ U).indicator 1 x - S.indicator 1 x * d - (d * U.indicator 1 x - d * d) := by
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ U <;> simp [Set.indicator, hx, hy] <;> ring
  have h₁ : Integrable (fun x => (S ∩ U).indicator 1 x - S.indicator 1 x * d) μ :=
    (hi _ (hS.inter hU)).sub ((hi _ hS).mul_const d)
  have h₂ : Integrable (fun x => d * U.indicator 1 x - d * d) μ :=
    ((hi _ hU).const_mul d).sub (integrable_const (μ := μ) (d * d))
  simp_rw [he]
  refine ⟨h₁.sub h₂, ?_⟩
  rw [integral_sub h₁ h₂, integral_sub (hi _ (hS.inter hU)) ((hi _ hS).mul_const d),
    integral_sub ((hi _ hU).const_mul d) (integrable_const _), integral_mul_const,
    integral_const_mul, integral_indicator_one hS, integral_indicator_one hU,
    integral_indicator_one (hS.inter hU), hs, hu, integral_const]
  simp [sq]

private lemma covariancePD (B : ℚ → Set X) (d : ℝ) (hB : ∀ i, MeasurableSet (B i))
    (hm : ∀ i, i ≠ 0 → μ.real (B i) = d) (h0 : φ 0 = 0)
    (he : ∀ i j, i ≠ 0 → j ≠ 0 → φ (i / j) = μ.real (B i ∩ B j) - d ^ 2) :
    PD (ratK φ) := by
  let V (i : ℚ) (x : X) : ℝ := if i = 0 then 0 else (B i).indicator 1 x - d
  have hv (i j : ℚ) : Integrable (fun x => V i x * V j x) μ ∧
      (∫ x, V i x * V j x ∂μ) = ratK φ i j := by
    by_cases hi : i = 0
    · simp [hi, V, ratK, h0]
    by_cases hj : j = 0
    · simp [hj, V, ratK, h0]
    simpa only [V, ite_eq_right hi, ite_eq_right hj, ratK, he i j hi hj] using
      centered _ _ (hB i) (hB j) d (hm i hi) (hm j hj)
  refine ⟨fun i j => ?_, ⟨1 + d ^ 2, by positivity, fun i j => ?_⟩, fun L hs => ?_⟩
  · rw [← (hv i j).2, ← (hv j i).2]
    simp_rw [mul_comm (V i _) (V j _)]
  · unfold ratK
    by_cases hi : i = 0
    · rw [hi, zero_div, h0, abs_zero]
      positivity
    by_cases hj : j = 0
    · rw [hj, div_zero, h0, abs_zero]
      positivity
    rw [he i j hi hj, abs_le]
    have hle : μ.real (B i ∩ B j) ≤ 1 := measureReal_le_one
    have hge : 0 ≤ μ.real (B i ∩ B j) := measureReal_nonneg
    constructor <;> linarith [sq_nonneg d]
  · have eq : ratK φ = fun i j => ∫ x, V i x * V j x ∂μ :=
      funext fun i => funext fun j => (hv i j).2.symm
    rw [eq]
    exact gramPos V (fun i j => (hv i j).1) L hs


-- Represent |q| by a/b and pull the image at a back by the map at b. Applying both
-- denominators to a pair of such sets shows their covariance depends only on the ratio.
private lemma actionKernel (T : ℕ+ → (X ≃ᵐ X))
    (hm : ∀ a b : ℕ+, (T (a * b)).toEquiv = (T a).toEquiv * (T b).toEquiv)
    (hp : ∀ a, MeasurePreserving (T a : X → X) μ μ) (A : Set X) (hA : MeasurableSet A) :
    ∃ φ : ℚ → ℝ, PD (ratK φ) ∧ ∀ (q : ℚ) (a b : ℕ+), q ≠ 0 →
      |q| = valQ a / valQ b →
      φ q = μ.real (T a '' A ∩ T b '' A) - μ.real A ^ 2 := by
  have reps (q : ℚ) : ∃ a b : ℕ+, q ≠ 0 → |q| = valQ a / valQ b := by
    by_cases hq : q = 0
    · exact ⟨1, 1, fun e => (e hq).elim⟩
    obtain ⟨a, b, e⟩ := represent q hq
    exact ⟨a, b, fun _ => e⟩
  choose a b hab using reps
  let B (q : ℚ) := T (b q) ⁻¹' (T (a q) '' A)
  have hB (q) : MeasurableSet (B q) :=
    ((T _).measurableSet_image.mpr hA).preimage (T _).measurable
  have him (n : ℕ+) (S : Set X) (hs : MeasurableSet S) : μ.real (T n '' S) = μ.real S := by
    have he := (hp n).measure_preimage ((T n).measurableSet_image.mpr hs).nullMeasurableSet
    rw [Set.preimage_image_eq _ (T n).injective] at he
    exact congrArg ENNReal.toReal he.symm
  have base (q) : T (b q) '' B q = T (a q) '' A :=
    Set.image_preimage_eq _ (T _).surjective
  have mass (q) : μ.real (B q) = μ.real A := by
    rw [← him (b q) _ (hB q), base, him _ _ hA]
  have mul (c d : ℕ+) (S : Set X) : T c '' (T d '' S) = T (c * d) '' S := by
    rw [Set.image_image]
    have he : (fun x => T c (T d x)) = ⇑(T (c * d)) :=
      funext fun x => (Equiv.ext_iff.mp (hm c d) x).symm
    rw [he]
  let φ (q : ℚ) := if q = 0 then 0 else μ.real (B q ∩ A) - μ.real A ^ 2
  have val (q : ℚ) (c d : ℕ+) (hq : q ≠ 0) (he : |q| = valQ c / valQ d) :
      φ q = μ.real (T c '' A ∩ T d '' A) - μ.real A ^ 2 := by
    have eq : d * a q = b q * c := by
      apply valQ_inj
      rw [valQ_mul, valQ_mul, mul_comm, mul_comm (valQ (b q))]
      exact (div_eq_div_iff (valQ_pos _).ne' (valQ_pos _).ne').mp ((hab q hq).symm.trans he)
    have seteq : T d '' B q = T c '' A := by
      apply Set.image_injective.mpr (T (b q)).injective
      rw [mul, mul_comm, ← mul, base, mul, eq, mul]
    unfold φ
    rw [ite_eq_right hq, ← him d _ ((hB q).inter hA), Set.image_inter (T d).injective,
      seteq]
  refine ⟨φ, covariancePD B (μ.real A) hB (fun i _ => mass i) (by simp [φ]) ?_, val⟩
  intro i j hi hj
  have he : |i / j| = valQ (b j * a i) / valQ (b i * a j) := by
    rw [abs_div, hab i hi, hab j hj, valQ_mul, valQ_mul]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [val _ _ _ (div_ne_zero hi hj) he, ← him (b j * b i) _ ((hB i).inter (hB j)),
    Set.image_inter (T _).injective, ← mul (b j) (b i) (B i), base, mul (b j) (a i),
    mul_comm (b j) (b i), ← mul (b i) (b j), base, mul]

end

/-- **Multiplicative recurrence along Pythagorean pairs.** Let $(X, \mu)$ be a probability space
and let $(T_a)_{a \ge 1}$, indexed by the positive integers, be measurable bijections of $X$ with
measurable inverses that preserve $\mu$, such that $T_1$ is the identity and
$T_{ab} = T_a \circ T_b$ for all positive integers $a, b$. Then for every measurable set
$A \subseteq X$ with $\mu(A) > 0$ there exist positive integers $m > n$ such that
$$\mu\bigl(T_{2mn}(A) \cap T_{(m-n)(m+n)}(A)\bigr) > 0.$$

Resolved true: Resolved by Frantzikinakis-Klurman-Moreira, Partition Regularity of Pythagorean
Pairs (arXiv:2309.10636), Theorem 2.1(i): applied with coefficients 1 and 2 to the inverse
family, it yields the two forward-image indices of AMR-047-0034. The statement is retained as a
resolved target. Source: Frantzikinakis, Klurman, Moreira, Partition Regularity of Pythagorean
Pairs, arXiv:2309.10636, Theorem 2.1(i), https://arxiv.org/abs/2309.10636. Moved from
`OpenConjectures/Dynamics/MultStructureRecurrence`.
-/
public theorem conjecture_holds : conjecture
    := by
  intro X _ μ _ T _ hm hp A hA hpos
  obtain ⟨φ, p, hφ⟩ := actionKernel T hm hp A hA
  obtain ⟨M, h⟩ := hasAff
  have hav := legsMean p h
  by_contra! hn
  have he : (M fun x => φ (legs x)) = 0 - μ.real A ^ 2 := by
    refine (h.congr ?_).trans (h.norm.const _)
    filter_upwards [legs_ne] with x hx
    obtain ⟨m, n, hnm, eq⟩ := legIndices x hx
    rw [hφ _ _ _ hx eq, measureReal_def, nonpos_iff_eq_zero.mp (hn m n hnm),
      ENNReal.toReal_zero]
  have hd : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  linarith [sq_pos_of_pos hd]

end MathlibExt.Dynamics.MultStructureRecurrenceWanted
