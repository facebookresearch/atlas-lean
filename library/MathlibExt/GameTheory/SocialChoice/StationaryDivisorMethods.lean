/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.DivisorApportionment
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Stationary divisor methods and breaking points

For `δ ∈ [0, 1]`, the `δ`-divisor method of apportionment scales the populations of the states by a
common multiplier and rounds each scaled population with the `δ`-rounding, which rounds up when the
fractional part exceeds `δ`, down when it is below `δ`, and either way when it equals `δ`.
Jefferson's method is `δ = 1`, Webster's `δ = 1/2` and Adams's `δ = 0`. The breaking points of an
instance are given by a recursion from `0` to `1`; they mark the values of `δ` at which the output
of the `δ`-divisor method changes.

## Main definitions

* `Instance ι`: an apportionment instance, with populations `p i ≥ 1` of the states `i` of a finite
  type and a house size `H ≥ 1`.
* `rounding δ r`: the `δ`-rounding `⟦r⟧_δ`.
* `divisorMethod I δ`: the output `f(p, H; δ)` of the `δ`-divisor method.
* `breakingPoints I`: the breaking points of `I`.
* `threshold I δ`: the threshold `λ_H(δ)` of `I`, the `H`-th smallest value at `δ` of the seat
  lines `ℓ_{i,t}(δ) = (t + δ) / p_i` (`seatLine`, `seatLines`), through the `h`-th smallest value of
  a finite family of affine maps (`level`).
* `IsLevelVertex F h δ`: a vertex of the level `λ^F_h` of a finite family `F` of affine maps.
* `MeetsThreshold I x`, `IsThresholdVertex I δ`: a seat line meeting the threshold, and a vertex of
  the threshold.

## Main results

* `divisorMethod_eq_apportionmentSet`: each `δ`-divisor method is the divisor method of the signpost
  sequence `s(t) = t - 1 + δ`, and Adams's method has no output when the house size is below the
  number of states.

## Implementation notes

* `rounding δ r` is the union of the sets given by the three cases of its definition.
* The recursion of the breaking points, `τ_i` the greatest element of a set given by `τ_{i-1}`,
  until `τ_i = 1`, is encoded by the finite sequences `τ_0, …, τ_r` that satisfy it
  (`IsBreakingSeq`).
  There is at most one (`IsBreakingSeq.unique`). This module does not prove that one exists, which
  needs that the output changes at finitely many values of `δ`.
* The helper `signpost δ` is the signpost sequence of the `δ`-divisor method in the sense of
  `DivisorApportionment`, with `s(0) = 0`.
* The fields `Instance.p` and `Instance.H` carry `--` comments, as helpers, so that they get no
  pages of their own.
* The seat lines and the helper `level` are stated in the docstring of `threshold` and carry `--`
  comments, like `IsBreakingSeq`. The seat lines are affine maps on all of `ℝ`, and
  `level F h δ` is the infimum of the reals `y` with at least `h` indices `j` such that
  `F j δ ≤ y`.

## References

* J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New
  Combinatorial Insights for Monotone Apportionment*, Mathematics of Operations Research,
  Articles in Advance (2025), 1–35, doi:10.1287/moor.2024.0817 (the version read: the published
  version, posted on J. Correa's page), Section 2 and Section 3 (p. 5) with Definition 1.
* For `threshold`, as credited on the repository page
  `graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
  `stationary-divisor-methods/seat-lines-and-the-threshold-of-an-apportionment-instance.md`:
  [J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New
  Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Section 3.2 (the
  family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line
  arrangement)) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods

open Finset DivisorApportionment

/-- **Apportionment instance.** An apportionment instance $(p, H)$ consists of a population vector
$p$, with a positive integer population $p_i$ for each state $i$ of a set of states, which may be
empty, and a positive integer house size $H$.

Source: introduced here, for the instances of J. Cembrano, J. Correa, U. Schmidt-Kraepelin,
A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for Monotone Apportionment*,
Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the version read: the
published version, posted on J. Correa's page), Section 2, where an instance is a pair of a vector
of $n \ge 1$ positive integers and a positive integer. -/
structure Instance (ι : Type*) where
  -- The population `p i` of each state `i`.
  p : ι → ℕ
  -- The house size `H`.
  H : ℕ
  one_le_p : ∀ i, 1 ≤ p i
  one_le_H : 1 ≤ H

attribute [nolint docBlame] Instance.p Instance.H

/-- **δ-rounding.** For real numbers $\delta$ and $r$, the $\delta$-rounding of $r$ is the set
$[\![r]\!]_\delta$ of natural numbers that is $\{0\}$ if $r < \delta$, $\{t\}$ if
$t - 1 + \delta < r < t + \delta$ for some integer $t \ge 1$, and $\{t, t + 1\}$ if $r = t + \delta$
for some integer $t \ge 0$: the union of these sets over the cases that hold.

Source: introduced here, for the rounding rule of J. Cembrano, J. Correa, U. Schmidt-Kraepelin,
A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for Monotone Apportionment*,
Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the version read: the
published version, posted on J. Correa's page), Section 3, p. 5, which is stated there for
$\delta \in [0, 1]$. -/
def rounding (δ r : ℝ) : Set ℕ :=
  {t | (r < δ ∧ t = 0) ∨ (1 ≤ t ∧ (t : ℝ) - 1 + δ < r ∧ r < t + δ) ∨
    ∃ t₀ : ℕ, r = t₀ + δ ∧ (t = t₀ ∨ t = t₀ + 1)}

variable {ι : Type*} [Fintype ι]

/-- **δ-divisor method.** Let $(p, H)$ be an apportionment instance, with a population $p_i \ge 1$
for each state $i$ of a finite set of states and a house size $H \ge 1$, and let $\delta$ be a real
number. For a real number $r$, write $[\![r]\!]_\delta$ for the set of natural numbers that is
$\{0\}$ if $r < \delta$, $\{t\}$ if $t - 1 + \delta < r < t + \delta$ for some integer $t \ge 1$,
and $\{t, t + 1\}$ if $r = t + \delta$ for some integer $t \ge 0$, the union of these sets over the
cases that hold. The output of the $\delta$-divisor method is the set

$$
f(p, H; \delta) = \Bigl\{x \in \{0, 1, \dots\}^n : \textstyle\sum_i x_i = H \text{ and there is }
  \lambda > 0 \text{ with } x_i \in [\![\lambda p_i]\!]_\delta \text{ for all } i\Bigr\}
$$

of seat vectors, $n$ being the number of states. Jefferson's method is $\delta = 1$, Webster's
$\delta = 1/2$ and Adams's $\delta = 0$.

Source: introduced here, for the $\delta$-divisor methods of J. Cembrano, J. Correa,
U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for
Monotone Apportionment*, Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the
version read: the published version, posted on J. Correa's page), Section 3, p. 5, which is stated
there for $\delta \in [0, 1]$. -/
def divisorMethod (I : Instance ι) (δ : ℝ) : Set (ι → ℕ) :=
  {x | ∑ i, x i = I.H ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ i, x i ∈ rounding δ (μ * I.p i)}

-- Helper, stated in the docstring of `breakingPoints`: `σ 0, …, σ r` follow the recursion of the
-- breaking points of `I`, `σ 0 = 0`, `σ (i + 1)` the greatest `δ ∈ (σ i, 1]` such that the output
-- of the divisor method is the same at all points of `(σ i, δ)`, until `σ r = 1`.
@[nolint docBlame]
def IsBreakingSeq (I : Instance ι) (r : ℕ) (σ : ℕ → ℝ) : Prop :=
  σ 0 = 0 ∧ σ r = 1 ∧ ∀ i < r, σ i < 1 ∧
    IsGreatest {δ | δ ∈ Set.Ioc (σ i) 1 ∧ ∀ δ₁ ∈ Set.Ioo (σ i) δ, ∀ δ₂ ∈ Set.Ioo (σ i) δ,
      divisorMethod I δ₁ = divisorMethod I δ₂} (σ (i + 1))

/-- **Breaking points.** Let $(p, H)$ be an apportionment instance, with a population $p_i \ge 1$
for each state $i$ of a finite set of states and a house size $H \ge 1$. For a real number
$\delta$, let $f(p, H; \delta)$ be the output of the $\delta$-divisor method: the set of seat
vectors $x \in \{0, 1, \dots\}^n$, $n$ being the number of states, with $\sum_i x_i = H$ for which
there is $\lambda > 0$ with $x_i \in [\![\lambda p_i]\!]_\delta$ for every $i$, where
$[\![r]\!]_\delta$ is the set of natural numbers that is $\{0\}$ if $r < \delta$, $\{t\}$ if
$t - 1 + \delta < r < t + \delta$ for some integer $t \ge 1$, and $\{t, t + 1\}$ if
$r = t + \delta$ for some integer $t \ge 0$, the union of these sets over the cases that hold. The
breaking points of $(p, H)$ are $\tau_0 = 0$ and, inductively,

$$
\tau_i = \max \bigl\{\delta \in (\tau_{i-1}, 1] : f(p, H; \delta_1) = f(p, H; \delta_2) \text{ for
  all } \delta_1, \delta_2 \in (\tau_{i-1}, \delta)\bigr\},
$$

until $\tau_i = 1$: the terms $\tau_0, \dots, \tau_r$ of a finite sequence with $\tau_0 = 0$ and
$\tau_r = 1$ such that, for $1 \le i \le r$, $\tau_{i-1} < 1$ and $\tau_i$ is the greatest element
of that set. If no such sequence exists, there are no breaking points.

Source: introduced here, for the breaking points of J. Cembrano, J. Correa, U. Schmidt-Kraepelin,
A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for Monotone Apportionment*,
Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the version read: the
published version, posted on J. Correa's page), Section 3.1, Definition 1, p. 5, where the
recursion is stated for instances with $n \ge 1$ states, with the maxima taken to exist and the
recursion taken to reach $1$ after finitely many steps. -/
def breakingPoints (I : Instance ι) : Set ℝ :=
  {τ | ∃ (r : ℕ) (σ : ℕ → ℝ), IsBreakingSeq I r σ ∧ ∃ i ≤ r, σ i = τ}

-- Helper: there is at most one finite sequence following the recursion of the breaking points.
@[nolint docBlame]
theorem IsBreakingSeq.unique {I : Instance ι} {r r' : ℕ} {σ σ' : ℕ → ℝ} (h : IsBreakingSeq I r σ)
    (h' : IsBreakingSeq I r' σ') : r = r' ∧ ∀ i ≤ r, σ i = σ' i := by
  have key : ∀ i, i ≤ r → i ≤ r' → σ i = σ' i := by
    intro i
    induction i with
    | zero => exact fun _ _ => h.1.trans h'.1.symm
    | succ i ih =>
      intro hi hi'
      have e := ih (by omega) (by omega)
      have g := (h.2.2 i (by omega)).2
      have g' := (h'.2.2 i (by omega)).2
      rw [← e] at g'
      exact g.unique g'
  have hrr : r = r' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have e := key r le_rfl hlt.le
      have := (h'.2.2 r hlt).1
      rw [← e, h.2.1] at this
      exact lt_irrefl _ this
    · have e := key r' hlt.le le_rfl
      have := (h.2.2 r' hlt).1
      rw [e, h'.2.1] at this
      exact lt_irrefl _ this
  exact ⟨hrr, fun i hi => key i hi (hrr ▸ hi)⟩

-- Helper, stated in the theorem's docstring: the sequence `s(0) = 0` and `s(t) = t - 1 + δ` for
-- `t ≥ 1`.
@[nolint docBlame]
noncomputable def signpost (δ : ℝ) (t : ℕ) : ℝ := if t = 0 then 0 else (t : ℝ) - 1 + δ

-- Membership in the `δ`-rounding of a positive number, for `δ ∈ [0, 1]`.
private theorem mem_rounding_iff {δ r : ℝ} (h1 : δ ≤ 1) (hr : 0 < r) (t : ℕ) :
    t ∈ rounding δ r ↔ (t : ℝ) - 1 + δ ≤ r ∧ r ≤ t + δ := by
  simp only [rounding, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨hlt, rfl⟩ | ⟨-, ha, hb⟩ | ⟨t₀, he, rfl | rfl⟩)
    · push_cast
      constructor <;> linarith
    · exact ⟨ha.le, hb.le⟩
    · constructor <;> linarith
    · push_cast
      constructor <;> linarith
  · rintro ⟨ha, hb⟩
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rcases hb.lt_or_eq with hb | hb
      · exact Or.inl ⟨by simpa using hb, rfl⟩
      · exact Or.inr (Or.inr ⟨0, by simpa using hb, Or.inl rfl⟩)
    · rcases ha.lt_or_eq with ha | ha
      · rcases hb.lt_or_eq with hb | hb
        · exact Or.inr (Or.inl ⟨ht, ha, hb⟩)
        · exact Or.inr (Or.inr ⟨t, hb, Or.inl rfl⟩)
      · refine Or.inr (Or.inr ⟨t - 1, ?_, Or.inr (by omega)⟩)
        rw [Nat.cast_sub ht]
        push_cast
        linarith

-- Membership in the rounding rule of the signpost sequence, for a positive number.
private theorem mem_roundingRule_signpost_iff {δ r : ℝ} (h1 : δ ≤ 1) (hr : 0 < r) (t : ℕ) :
    t ∈ roundingRule (signpost δ) r ↔ (t : ℝ) - 1 + δ ≤ r ∧ r ≤ t + δ := by
  have hsucc : signpost δ (t + 1) = t + δ := by
    simp only [signpost, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    push_cast
    rw [add_sub_cancel_right]
  simp only [roundingRule, hr.ne', ↓reduceIte, Set.mem_ofPred_eq, hsucc]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [signpost, ↓reduceIte, Nat.cast_zero]
    constructor
    · rintro ⟨-, hb⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨-, hb⟩
      exact ⟨hr.le, by linarith⟩
  · simp only [signpost, ht.ne', ↓reduceIte]

/-- **Stationary divisor methods are divisor methods.** Let $(p, H)$ be an apportionment instance,
with a population $p_i \ge 1$ for each state $i$ of a finite set of $n$ states and a house size
$H \ge 1$, and let $\delta \in [0, 1]$. For a real number $r$, write $[\![r]\!]_\delta$ for the set
of natural numbers that is $\{0\}$ if $r < \delta$, $\{t\}$ if $t - 1 + \delta < r < t + \delta$ for
some integer $t \ge 1$, and $\{t, t + 1\}$ if $r = t + \delta$ for some integer $t \ge 0$, the union
of these sets over the cases that hold, and let
$f(p, H; \delta) = \{x \in \{0, 1, \dots\}^n : \sum_i x_i = H \text{ and there is } \lambda > 0
\text{ with } x_i \in [\![\lambda p_i]\!]_\delta \text{ for all } i\}$ be the output of the
$\delta$-divisor method. Let $s$ be the sequence with $s(0) = 0$ and $s(t) = t - 1 + \delta$ for
$t \ge 1$. For a real number $r > 0$, let $[r]_s$ be the set of natural numbers $t$ with
$s(t) \le r \le s(t + 1)$, and let $A_p(H)$ be the set of seat vectors $x$ with $\sum_i x_i = H$ for
which some $\lambda > 0$ has $x_i \in [\lambda p_i]_s$ for every $i$. Then:

1. $s$ is a signpost sequence: $s(0) = 0$, $t - 1 \le s(t) \le t$ for every $t \ge 1$, and there
   are no $t \ge 1$ and $u \ge 2$ with $s(t) = t$ and $s(u) = u - 1$;
2. for every $t \ge 1$, $s(t) = t$ exactly when $\delta = 1$, and $s(t) = t - 1$ exactly when
   $\delta = 0$;
3. for every $r > 0$ and every natural number $t$, $t \in [\![r]\!]_\delta$ exactly when
   $t - 1 + \delta \le r \le t + \delta$, and $t \in [r]_s$ exactly when
   $t - 1 + \delta \le r \le t + \delta$; and $0 \in [\![r]\!]_\delta$ and $0 \in [r]_s$ each hold
   exactly when $r \le \delta$;
4. $f(p, H; \delta) = A_p(H)$;
5. if $\delta = 0$ and $H < n$, then $f(p, H; 0)$ is empty.

Source: derived here, from the $\delta$-divisor methods of J. Cembrano, J. Correa,
U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, *New Combinatorial Insights for
Monotone Apportionment*, Mathematics of Operations Research, Articles in Advance (2025), 1–35 (the
version read: the published version, posted on J. Correa's page), Section 3, p. 5, which calls them
a subclass of the divisor methods. -/
theorem divisorMethod_eq_apportionmentSet (I : Instance ι) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsSignpostSeq (signpost δ) ∧
      (∀ t : ℕ, 1 ≤ t → (signpost δ t = t ↔ δ = 1)) ∧
      (∀ t : ℕ, 1 ≤ t → (signpost δ t = (t : ℝ) - 1 ↔ δ = 0)) ∧
      (∀ r : ℝ, 0 < r → (∀ t : ℕ, (t ∈ rounding δ r ↔ (t : ℝ) - 1 + δ ≤ r ∧ r ≤ t + δ) ∧
        (t ∈ roundingRule (signpost δ) r ↔ (t : ℝ) - 1 + δ ≤ r ∧ r ≤ t + δ)) ∧
        (0 ∈ rounding δ r ↔ r ≤ δ) ∧ (0 ∈ roundingRule (signpost δ) r ↔ r ≤ δ)) ∧
      divisorMethod I δ = apportionmentSet (signpost δ) (fun i => (I.p i : ℝ)) I.H ∧
      (δ = 0 → I.H < Fintype.card ι → divisorMethod I δ = ∅) := by
  have hs : ∀ t : ℕ, 1 ≤ t → signpost δ t = (t : ℝ) - 1 + δ := fun t ht => by
    simp [signpost, Nat.one_le_iff_ne_zero.mp ht]
  have hpos : ∀ (μ : ℝ), 0 < μ → ∀ i, 0 < μ * (I.p i : ℝ) := fun μ hμ i =>
    mul_pos hμ (Nat.cast_pos.mpr (I.one_le_p i))
  refine ⟨⟨by simp [signpost], fun t ht => ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_,
    fun r hr => ⟨fun t => ⟨mem_rounding_iff h1 hr t, mem_roundingRule_signpost_iff h1 hr t⟩,
      ?_, ?_⟩, ?_, ?_⟩
  · rw [hs t ht]
    constructor <;> linarith
  · rintro ⟨t, u, ht, hu, hst, hsu⟩
    rw [hs t ht] at hst
    rw [hs u (by omega)] at hsu
    linarith
  · rw [hs t ht]
    constructor <;> intro h <;> linarith
  · rw [hs t ht]
    constructor <;> intro h <;> linarith
  · rw [mem_rounding_iff h1 hr 0]
    push_cast
    constructor
    · exact fun h => by linarith [h.2]
    · exact fun h => ⟨by linarith, by linarith⟩
  · rw [mem_roundingRule_signpost_iff h1 hr 0]
    push_cast
    constructor
    · exact fun h => by linarith [h.2]
    · exact fun h => ⟨by linarith, by linarith⟩
  · ext x
    simp only [divisorMethod, apportionmentSet, Set.mem_ofPred_eq]
    refine and_congr Iff.rfl
      (exists_congr fun μ => and_congr_right fun hμ => forall_congr' fun i => ?_)
    rw [mem_rounding_iff h1 (hpos μ hμ i), mem_roundingRule_signpost_iff h1 (hpos μ hμ i)]
  · rintro rfl hH
    ext x
    simp only [divisorMethod, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hsum μ hμ hx
    have hge : ∀ i, 1 ≤ x i := fun i => by
      have := ((mem_rounding_iff h1 (hpos μ hμ i) (x i)).mp (hx i)).2
      have h' : (0 : ℝ) < x i := by linarith [hpos μ hμ i]
      exact_mod_cast h'
    have : Fintype.card ι ≤ ∑ i, x i := by
      calc Fintype.card ι = ∑ _i : ι, 1 := by simp
        _ ≤ ∑ i, x i := sum_le_sum fun i _ => hge i
    omega

/-! ### Seat lines and the threshold -/

section SeatLines

omit [Fintype ι] in
-- Helper, stated in the docstring of `threshold`: the seat line `ℓ_{i,t}(δ) = (t + δ) / p_i` of the
-- state `i` and the integer `t`, as an affine map on `ℝ`.
@[nolint docBlame]
noncomputable def seatLine (I : Instance ι) (i : ι) (t : ℕ) : ℝ →ᵃ[ℝ] ℝ where
  toFun δ := (t + δ) / I.p i
  linear := (I.p i : ℝ)⁻¹ • LinearMap.id
  map_vadd' δ v := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

omit [Fintype ι] in
-- Helper, stated in the docstring of `threshold`: the family `L(p, H)` of the `nH` seat lines
-- `ℓ_{i,t}`, indexed by the pairs `(i, t)` with `t < H`.
@[nolint docBlame]
noncomputable def seatLines (I : Instance ι) (x : ι × Fin I.H) : ℝ →ᵃ[ℝ] ℝ :=
  seatLine I x.1 x.2

-- Helper, the minimum in the docstring of `threshold`: for a finite indexed family `F` of affine
-- maps, the infimum of the reals `y` with at least `h` indices `j` such that `F j δ ≤ y`.
@[nolint docBlame]
noncomputable def level {κ : Type*} [Fintype κ] (F : κ → ℝ →ᵃ[ℝ] ℝ) (h : ℕ) (δ : ℝ) : ℝ :=
  sInf {y : ℝ | h ≤ (univ.filter fun j => F j δ ≤ y).card}

/-- **Seat lines and the threshold of an apportionment instance.** Let $(p, H)$ be an
apportionment instance with $n \ge 1$ states. Its *seat lines* are the affine functions

$$\ell_{i,t}(\delta) = \frac{t + \delta}{p_i}, \qquad \delta \in [0, 1],$$

for $i \in \{1, \dots, n\}$ and $t \in \{0, \dots, H - 1\}$; they form a family $L(p, H)$ of $nH$
members indexed by $(i, t)$. For $\delta \in [0, 1]$ the *threshold* is

$$\lambda_H(\delta) = \min\bigl\{\lambda \in \mathbb{R} :
|\{(i, t) : \ell_{i,t}(\delta) \le \lambda\}| \ge H\bigr\},$$

the $H$-th smallest of the $nH$ values $\ell_{i,t}(\delta)$ counted with multiplicity.

Here the seat lines are affine maps on $\mathbb{R}$ (`seatLine`, indexed as `seatLines`), and the
minimum is taken as the infimum of the same set (`level`). The Lean form is introduced here.
Allowing every real $\delta$, and an apportionment instance with no states, where the infimum is
$0$, is introduced here; the ranges above are the intended ones.

Source: as defined on the repository page
`graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
`stationary-divisor-methods/seat-lines-and-the-threshold-of-an-apportionment-instance.md`, which
credits [J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo,
*New Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Section 3.2 (the
family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line
arrangement)) (not read; unverified). -/
noncomputable def threshold (I : Instance ι) (δ : ℝ) : ℝ :=
  level (seatLines I) I.H δ

/-- **Vertices of a level of a family of affine maps.** Let $F$ be a finite indexed family of
affine functions on $[0, 1]$ and $h$ an integer with $1 \le h \le |F|$, and for
$\delta \in [0, 1]$ let $\lambda^F_h(\delta)$ be the $h$-th smallest of the values $\ell(\delta)$,
$\ell \in F$, counted with multiplicity. A *vertex* of $\lambda^F_h$ is a point
$\delta \in [0, 1]$ at which two members of $F$ that differ as functions both take the value
$\lambda^F_h(\delta)$; two different indices of $F$ may name the same function.

Here the members of $F$ are affine maps on $\mathbb{R}$, and $\lambda^F_h(\delta)$ is the infimum
of the reals $y$ with at least $h$ indices $j$ such that $F_j(\delta) \le y$ (`level`). The Lean
form is introduced here. Allowing every natural number $h$, for which the infimum is $0$ outside
the range above, is introduced here; the range above is the intended one.

Source: as defined on the repository page
`graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
`stationary-divisor-methods/seat-lines-and-the-threshold-of-an-apportionment-instance.md`, which
credits [J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo,
*New Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Section 3.2 (the
family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line
arrangement)) (not read; unverified). -/
def IsLevelVertex {κ : Type*} [Fintype κ] (F : κ → ℝ →ᵃ[ℝ] ℝ) (h : ℕ) (δ : ℝ) : Prop :=
  δ ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ j k, F j ≠ F k ∧ F j δ = level F h δ ∧ F k δ = level F h δ

/-- **Seat lines meeting the threshold.** Let $(p, H)$ be an apportionment instance with $n \ge 1$
states, with seat lines $\ell_{i,t}(\delta) = (t + \delta) / p_i$ for $i \in \{1, \dots, n\}$ and
$t \in \{0, \dots, H - 1\}$, and with threshold $\lambda_H(\delta)$, the $H$-th smallest of the
$nH$ values $\ell_{i,t}(\delta)$ counted with multiplicity. A seat line $\ell_{i,t}$ *meets*
$\lambda_H$ if $\ell_{i,t}(\delta) = \lambda_H(\delta)$ for some $\delta \in [0, 1]$.

Here the seat lines are indexed by the pairs $(i, t)$ (`seatLines`), and the threshold is
`threshold`. The Lean form is introduced here.

Source: as defined on the repository page
`graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
`stationary-divisor-methods/seat-lines-and-the-threshold-of-an-apportionment-instance.md`, which
credits [J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo,
*New Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Section 3.2 (the
family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line
arrangement)) (not read; unverified). -/
def MeetsThreshold (I : Instance ι) (x : ι × Fin I.H) : Prop :=
  ∃ δ ∈ Set.Icc (0 : ℝ) 1, seatLines I x δ = threshold I δ

/-- **Vertices of the threshold.** Let $(p, H)$ be an apportionment instance with $n \ge 1$
states, with seat lines $\ell_{i,t}(\delta) = (t + \delta) / p_i$ for $i \in \{1, \dots, n\}$ and
$t \in \{0, \dots, H - 1\}$, and with threshold $\lambda_H(\delta)$, the $H$-th smallest of the
$nH$ values $\ell_{i,t}(\delta)$ counted with multiplicity. A *vertex* of $\lambda_H$ is a point
$\delta \in [0, 1]$ at which two seat lines that differ as functions both take the value
$\lambda_H(\delta)$; two different pairs $(i, t)$ may name the same function.

Here the vertices of $\lambda_H$ are those of the level $\lambda^{L(p, H)}_H$ of the family of seat
lines (`IsLevelVertex`). The Lean form is introduced here.

Source: as defined on the repository page
`graph/roadmap/GameTheory/cooperative-games/fair-division-of-indivisible-goods/`
`stationary-divisor-methods/seat-lines-and-the-threshold-of-an-apportionment-instance.md`, which
credits [J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo,
*New Combinatorial Insights for Monotone Apportionment*][cembrano2025monotone] (Section 3.2 (the
family $L(p, H)$ and the threshold $\lambda_H$) and Section 3.3 (the $k$-level of a line
arrangement)) (not read; unverified). -/
def IsThresholdVertex (I : Instance ι) (δ : ℝ) : Prop :=
  IsLevelVertex (seatLines I) I.H δ

end SeatLines

end MathlibExt.GameTheory.SocialChoice.StationaryDivisorMethods
