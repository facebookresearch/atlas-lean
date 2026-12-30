/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Count
public import MathlibExt.Algebra.Order.Group.Pointwise.Interval
public import MathlibExt.Data.Set.Interval
public import MathlibExt.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

@[expose] public section

open Filter

open scoped Topology

namespace Set

/--
**Partial density.** Let $\beta$ be a preorder in which every set $\{x \in \beta \mid x \le b\}$
is finite, let $S, A \subseteq \beta$ and $b \in \beta$, and write
$A_{<b} = \{x \in A \mid x < b\}$. The partial density of $S$ relative to $A$ at $b$ is the
proportion $\lvert S \cap A_{<b} \rvert / \lvert A_{<b} \rvert$ of elements of $A_{<b}$ that lie
in $S$, taken to be $0$ when $A_{<b}$ is empty. By default $A = \beta$.

Source: inspired by https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

theorem partialDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : S.partialDensity A b ≤ 1 := by
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
  exact mod_cast Set.ncard_le_ncard <| Set.inter_subset_inter_left _ inter_subset_right

/--
**Upper density.** Let $\beta$ be a preorder in which every set $\{x \in \beta \mid x \le b\}$
is finite, and let $S, A \subseteq \beta$. The upper density of $S$ relative to $A$ is the limit
superior, as $b \to \infty$ in $\beta$, of the partial densities of $S$ relative to $A$ at $b$.
By default $A = \beta$.
-/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ S.partialDensity A b

/--
**Lower density.** Let $\beta$ be a preorder in which every set $\{x \in \beta \mid x \le b\}$
is finite, and let $S, A \subseteq \beta$. The lower density of $S$ relative to $A$ is the limit
inferior, as $b \to \infty$ in $\beta$, of the partial densities of $S$ relative to $A$ at $b$.
By default $A = \beta$.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

theorem lowerDensity_le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : S.lowerDensity A ≤ 1 := by
  by_cases h : atTop (α := β) = ⊥
  · simp [h, Set.lowerDensity, Filter.liminf_eq]
  · have : (atTop (α := β)).NeBot := ⟨h⟩
    apply Real.sSup_le (fun x hx ↦ ?_) one_pos.le
    simpa using hx.mono fun y hy ↦ hy.trans (Set.partialDensity_le_one _ _ y)

theorem lowerDensity_nonneg {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : 0 ≤ S.lowerDensity A := by
  rw [Set.lowerDensity, Filter.liminf_eq]
  exact (em _).elim (le_csSup · <| .of_forall fun _ ↦ by positivity)
    (Real.sSup_of_not_bddAbove · |>.ge)

/--
**Density of a set.** Let $\beta$ be a preorder in which every set
$\{x \in \beta \mid x \le b\}$ is finite, let $S, A \subseteq \beta$ and $\alpha \in \mathbb{R}$,
and write $\beta_{<b} = \{x \in \beta \mid x < b\}$. The set $S$ has density $\alpha$ relative to
$A$ if the partial density
$\lvert S \cap A \cap \beta_{<b} \rvert / \lvert A \cap \beta_{<b} \rvert$, taken to be $0$ when
the denominator is $0$, tends to $\alpha$ as $b \to \infty$ in $\beta$.

By default $A = \beta$; for $\beta = \mathbb{N}$ this is the natural density of $S$.
-/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => S.partialDensity A b) atTop (𝓝 α)

/--
**Positive density.** Let $\beta$ be a preorder in which every set
$\{x \in \beta \mid x \le b\}$ is finite, and let $S, A \subseteq \beta$. The set $S$ has positive
density relative to $A$ if there is a real number $\alpha > 0$ such that $S$ has density $\alpha$
relative to $A$. By default $A = \beta$.
-/
def HasPosDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : Prop :=
  ∃ α > 0, S.HasDensity α A

/--
**Two-sided partial density.** For a set $S$ of integers and a natural number $N$, the
two-sided partial natural density of $S$ at $N$ is $\lvert S \cap [-N, N] \rvert / (2N + 1)$,
where $[-N, N]$ is the set of integers $m$ with $-N \le m \le N$.
-/
noncomputable def intPartialDensity (S : Set ℤ) (N : ℕ) : ℝ :=
  open scoped Classical in
  (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun m => m ∈ S)).card : ℝ) /
    (2 * (N : ℝ) + 1)

/-- **Two-sided natural density.** A set $S$ of integers has two-sided natural density
$\alpha \in \mathbb{R}$ if $\lvert S \cap [-N, N] \rvert / (2N + 1)$ tends to $\alpha$ as the
natural number $N$ tends to infinity, where $[-N, N]$ is the set of integers $m$ with
$-N \le m \le N$. -/
def HasIntDensity (S : Set ℤ) (α : ℝ) : Prop :=
  Tendsto (fun N : ℕ => S.intPartialDensity N) atTop (𝓝 α)

@[simp]
theorem intPartialDensity_empty (N : ℕ) : intPartialDensity (∅ : Set ℤ) N = 0 := by
  simp [intPartialDensity]

namespace HasIntDensity

@[simp]
theorem empty : HasIntDensity (∅ : Set ℤ) 0 := by
  simp [HasIntDensity]

end HasIntDensity

namespace HasDensity

-- TODO(mercuris): generalise these to non-univ `A`

/-- A set has density one relative to itself whenever its finite initial segments are
eventually nonempty. -/
theorem self {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] {A : Set β}
    (hA : ∀ᶠ b : β in atTop, (A ∩ Iio b).ncard ≠ 0) : A.HasDensity 1 A := by
  rw [HasDensity]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hA] with b hb
  have hn : ((A ∩ Iio b).ncard : ℝ) ≠ 0 := by exact_mod_cast hb
  simp only [Set.partialDensity, Set.inter_self]
  exact (div_self hn).symm

/-- **The whole order has density one.** Let $\beta$ be a partial order with a least element
and at least two elements, in which every closed interval $[a, b]$ is finite. Then the set of
all elements of $\beta$ has density $1$ (relative to all of $\beta$). -/
@[simp]
theorem univ {β : Type*} [PartialOrder β] [LocallyFiniteOrder β] [OrderBot β] [Nontrivial β] :
    (@Set.univ β).HasDensity 1 := by
  by_cases h : atTop (α := β) = ⊥
  · simp [h, HasDensity]
  · simp only [HasDensity, partialDensity, inter_self, univ_inter]
    let ⟨b, hb⟩ := Set.Iio_eventually_ncard_ne_zero β
    refine tendsto_const_nhds.congr' ?_
    exact (eventually_ge_atTop b).mono fun n hn ↦ (div_self <| mod_cast hb n hn).symm

theorem univ_nat_hasDensity_one : (@Set.univ ℕ).HasDensity 1 := univ

@[simp]
theorem empty {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] (A : Set β := Set.univ) :
    Set.HasDensity (∅ : Set β) 0 A := by
  simpa [HasDensity, partialDensity] using tendsto_const_nhds

theorem mono {β : Type*} [PartialOrder β] [LocallyFiniteOrder β] [OrderBot β]
    {S T : Set β} {αS αT : ℝ} [(atTop (α := β)).NeBot] (h : S ⊆ T) (hS : S.HasDensity αS)
    (hT : T.HasDensity αT) : αS ≤ αT := by
  rw [HasDensity] at hS hT
  apply le_of_tendsto_of_tendsto hS hT
  filter_upwards [eventually_ge_atTop ⊥] with b hb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  grw [Set.ncard_le_ncard (inter_subset_inter_left _ (inter_subset_inter_left _ h))]

theorem nonneg {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] [(atTop : Filter β).NeBot]
    {S : Set β} {α : ℝ} (h : S.HasDensity α) : 0 ≤ α :=
  le_of_tendsto_of_tendsto' empty h fun b => by simp [div_nonneg, partialDensity]

theorem le_one {β : Type*} [Preorder β] [LocallyFiniteOrderBot β] [(atTop : Filter β).NeBot]
    {S : Set β} {A : Set β} {α : ℝ} (h : S.HasDensity α A) : α ≤ 1 := by
  rw [HasDensity] at h
  exact le_of_tendsto_of_tendsto' h tendsto_const_nhds fun b =>
    Set.partialDensity_le_one S A b

end Set.HasDensity

namespace Nat

open Set

/-- **Natural density via counts below a cutoff.** A set of naturals has natural density
$α$ exactly when the number of its elements strictly below $N$, divided by $N$, tends to
$α$ as $N$ tends to infinity. -/
theorem _root_.Set.hasDensity_nat_iff {S : Set ℕ} {α : ℝ} :
    S.HasDensity α ↔ Tendsto (fun N : ℕ => ((S ∩ Iio N).ncard : ℝ) / N) atTop (𝓝 α) := by
  simp only [HasDensity, partialDensity, inter_univ, univ_inter, ncard_Iio_nat]

/--
**Natural density of the even numbers.** The set of even natural numbers has natural
density $1/2$.
-/
theorem hasDensity_even : {n : ℕ | Even n}.HasDensity (1 / 2) := by
  rw [Set.hasDensity_nat_iff]
  simp only [one_div]
  have h {n : ℕ} (hn : 1 ≤ n) : (({n : ℕ | Even n} ∩ Iio n).ncard : ℝ) / n =
      if Even n then 2⁻¹ else (n + 1 : ℝ) /  n * 2⁻¹ := by
    split_ifs with h
    · rw [← image_mul_two_Iio_even h, ncard_image_of_injective _
          (mul_right_injective₀ (by simp)), Set.ncard_Iio_nat,
        cast_div_charZero (even_iff_two_dvd.mp h), cast_ofNat,
        div_div_cancel_left₀ <| cast_ne_zero.2 (by linarith)]
    · replace h : Even (n + 1) := by simpa [Nat.even_add', ← Nat.not_even_iff_odd]
      rw [← image_mul_two_Iio n, ncard_image_of_injective _
          (mul_right_injective₀ (by simp)), Set.ncard_Iio_nat,
        cast_div (even_iff_two_dvd.mp h) (by norm_num), cast_add]; ring
  refine Tendsto.congr' (eventually_atTop.2 ⟨1, fun n hn => (h hn).symm⟩)
    (Tendsto.if' tendsto_const_nhds ?_)
  replace h : Tendsto (fun (k : ℕ) => 1 + 1 / (k : ℝ)) atTop (𝓝 1) := by
    simpa using Tendsto.const_add (M := ℝ) _ tendsto_one_div_atTop_nhds_zero_nat
  simpa using Tendsto.mul_const _ <|
    Tendsto.congr' (eventually_atTop.2 ⟨1, fun k hk => by field_simp⟩) h

/-- **Finite sets have natural density zero.** Every finite set of natural numbers has natural
density $0$. -/
theorem hasDensity_zero_of_finite {S : Set ℕ} (h : S.Finite) : S.HasDensity 0 := by
  rw [Set.hasDensity_nat_iff]
  have (n : ℕ) : ((S ∩ Set.Iio n).ncard : ℝ) / n ≤ S.ncard / n := by
    by_cases h₀ : n = 0
    · simp [h₀]
    exact div_le_div₀ (by simp) (by simpa using Set.ncard_inter_le_ncard_left _ _ h)
      (by simpa using n.pos_of_ne_zero h₀) le_rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat _)
    (fun _ => div_nonneg (cast_nonneg _) (cast_nonneg _)) this

/-- **Sets of nonzero natural density are infinite.** If a set $S$ of natural numbers has
natural density $\alpha$ with $\alpha \neq 0$, then $S$ is infinite. -/
theorem infinite_of_hasDensity_pos {S : Set ℕ} {α : ℝ} (h : S.HasDensity α) (hα : α ≠ 0) :
    S.Infinite :=
  mt hasDensity_zero_of_finite fun h' => hα (tendsto_nhds_unique h h')

private theorem ncard_inter_Iio_eq_count (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ({n | P n} ∩ Iio N).ncard = count P N := by
  rw [count_eq_card_filter_range, ← ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

/-- **Natural density from a scaling law for counts.** Let $P$ be a property of natural numbers,
and for $N \in \mathbb{N}$ let $C(N)$ be the number of natural numbers $n < N$ with $P(n)$. If
$b > 1$ and $c$ are natural numbers such that $C(N b) = N c + C(N)$ for every
$N \in \mathbb{N}$, then the set of natural numbers $n$ with $P(n)$ has natural density
$c / (b - 1)$. -/
theorem hasDensity_of_count_mul_eq {P : ℕ → Prop} [DecidablePred P] {b c : ℕ} (hb : 1 < b)
    (h : ∀ N, count P (N * b) = N * c + count P N) :
    {n | P n}.HasDensity ((c : ℝ) / (b - 1)) := by
  have hb' : (1 : ℝ) < b := mod_cast hb
  have hlog : 0 < Real.log b := Real.log_pos hb'
  set D : ℝ := c / (b - 1)
  have hD : D * (b - 1) = c := div_mul_cancel₀ _ (sub_pos.2 hb').ne'
  set C : ℝ := b + |D| * b
  -- The error `count P N - D * N` is unchanged by `N ↦ N * b`, so it grows at most like `log N`.
  have herr (N : ℕ) : |count P N - D * N| ≤ C + C / Real.log b * Real.log N := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      have hcount := count_add P (N / b * b) (N % b)
      rw [Nat.div_add_mod', h] at hcount
      have hN : (N : ℝ) = (N / b : ℕ) * b + (N % b : ℕ) := mod_cast (Nat.div_add_mod' N b).symm
      have hr : (count (fun k => P (N / b * b + k)) (N % b) : ℝ) ≤ (N % b : ℕ) :=
        mod_cast count_le _
      have hmod : ((N % b : ℕ) : ℝ) ≤ b := mod_cast (Nat.mod_lt N (by omega)).le
      have hstep : |count P N - D * N| ≤ |count P (N / b) - D * (N / b : ℕ)| + C := calc
        _ = |(count P (N / b) - D * (N / b : ℕ)) +
              (count (fun k => P (N / b * b + k)) (N % b) - D * (N % b : ℕ))| := by
          rw [hcount, hN]
          push_cast
          congr 1
          linear_combination -(N / b : ℕ) * hD
        _ ≤ _ := by
          refine (abs_add_le _ _).trans (add_le_add_right ((abs_sub _ _).trans ?_) _)
          rw [abs_mul, abs_cast, abs_cast]
          exact _root_.add_le_add (hr.trans hmod) (by gcongr)
      rcases lt_or_ge N b with hlt | hge
      · have hlogN : 0 ≤ C / Real.log b * Real.log N := by positivity
        simp only [Nat.div_eq_of_lt hlt, count_zero, cast_zero, mul_zero, sub_zero, abs_zero,
          zero_add] at hstep
        linarith
      · have hpos : 0 < N / b := Nat.div_pos hge (by omega)
        have hNpos : 0 < N := by omega
        have hle : Real.log (N / b : ℕ) ≤ Real.log N - Real.log b := by
          rw [← Real.log_div (by positivity) (by positivity)]
          exact Real.log_le_log (mod_cast hpos) cast_div_le
        have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ C / Real.log b by positivity)
        rw [mul_sub, div_mul_cancel₀ _ hlog.ne'] at hmul
        linarith [ih (N / b) (Nat.div_lt_self (by omega) hb)]
  rw [Set.hasDensity_nat_iff, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => C / N + C / Real.log b * (Real.log N / N)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).add
      ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul (C / Real.log b))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [ncard_inter_Iio_eq_count, Real.norm_eq_abs, div_sub' hN', abs_div, abs_cast, mul_comm _ D]
  exact (div_le_div_of_nonneg_right (herr N) N.cast_nonneg).trans_eq (by ring)

/-- **Density one from hits at finitely many shifts.** Let $S$ and $T$ be sets of natural numbers
and $F$ a finite set of natural numbers. If $S$ has natural density $1$, and $T$ contains every
natural number $n$ such that $n + i \in S$ for all $i \in F$, then $T$ has natural density
$1$. -/
theorem hasDensity_one_of_forall_add_mem {S T : Set ℕ} (hS : S.HasDensity 1) (F : Finset ℕ)
    (h : ∀ n, (∀ i ∈ F, n + i ∈ S) → n ∈ T) : T.HasDensity 1 := by
  classical
  have hsplit (U : Set ℕ) (N : ℕ) : count (· ∈ U) N + count (· ∉ U) N = N := by
    simpa [count_eq_card_filter_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N) (· ∈ U)
  have hshift (N i : ℕ) : count (fun n => n + i ∉ S) N ≤ count (· ∉ S) N + i := by
    have h₁ := count_add' (· ∉ S) N i
    have h₂ := count_add (· ∉ S) N i
    have h₃ := count_le (p := fun n => N + n ∉ S) (n := i)
    omega
  have hbad (N : ℕ) : count (· ∉ T) N ≤ F.card * count (· ∉ S) N + ∑ i ∈ F, i := calc
    count (· ∉ T) N ≤ ∑ i ∈ F, count (fun n => n + i ∉ S) N := by
      simp only [count_eq_card_filter_range]
      refine (Finset.card_le_card fun n hn => ?_).trans Finset.card_biUnion_le
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hn ⊢
      by_contra! hn'
      exact hn.2 (h n fun i hi => hn' i hi hn.1)
    _ ≤ ∑ i ∈ F, (count (· ∉ S) N + i) := Finset.sum_le_sum fun i _ => hshift N i
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hlim : Tendsto (fun N : ℕ => 1 - (F.card * (1 - ((S ∩ Iio N).ncard : ℝ) / N) +
      (∑ i ∈ F, i : ℕ) / N)) atTop (𝓝 1) := by
    simpa using (((Set.hasDensity_nat_iff.1 hS).const_sub 1).const_mul (F.card : ℝ)).add
      (tendsto_const_div_atTop_nhds_zero_nat ((∑ i ∈ F, i : ℕ) : ℝ)) |>.const_sub 1
  rw [Set.hasDensity_nat_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun N => ?_)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := mod_cast hN
    have hT : ((T ∩ Iio N).ncard : ℝ) + count (· ∉ T) N = N :=
      mod_cast ncard_inter_Iio_eq_count (· ∈ T) N ▸ hsplit T N
    have hS' : ((S ∩ Iio N).ncard : ℝ) + count (· ∉ S) N = N :=
      mod_cast ncard_inter_Iio_eq_count (· ∈ S) N ▸ hsplit S N
    have hbad' : (count (· ∉ T) N : ℝ) ≤ F.card * count (· ∉ S) N + (∑ i ∈ F, i : ℕ) :=
      mod_cast hbad N
    rw [le_div_iff₀ hN']
    field_simp
    rw [show (N : ℝ) - (S ∩ Iio N).ncard = count (· ∉ S) N by linarith]
    linarith
  · exact div_le_one_of_le₀ (mod_cast (ncard_le_ncard inter_subset_right).trans_eq
      (ncard_Iio_nat N)) N.cast_nonneg

end Nat

/-! ## Logarithmic Density -/

section LogarithmicDensity

open Finset Real

/--
**Logarithmic density.** A set $A$ of natural numbers has logarithmic density
$d \in \mathbb{R}$ if
$\frac{1}{\log n} \sum_{k \in A,\, k \le n} \frac{1}{k}$
tends to $d$ as $n \to \infty$, where $\log$ is the natural logarithm, the term $1/k$ for $k = 0$
is taken to be $0$, and the whole expression is taken to be $0$ when $\log n = 0$.

Logarithmic density is a weaker notion than natural density: if a set has natural density $d$,
then it also has logarithmic density $d$, but the converse is false.
-/
def Set.HasLogDensity (A : Set ℕ) (d : ℝ) : Prop :=
  open scoped Classical in
  Tendsto (fun n : ℕ => (∑ k ≤ n with k ∈ A, (k : ℝ)⁻¹ / .log n : ℝ)) atTop (𝓝 d)

end LogarithmicDensity
