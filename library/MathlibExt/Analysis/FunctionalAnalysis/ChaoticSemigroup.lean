/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A chaotic `C₀`-semigroup containing no chaotic operator

`chaoticSemigroupSomeOperatorChaotic_refuted`: there is a chaotic `C₀`-semigroup `T` on a separable
complex Banach space such that no operator `T t`, `t > 0`, is chaotic.

Source: A. Peris and J. A. Conejero, Chaotic operators in C0-semigroups, open problem 5, in
Mini-Workshop: Hypercyclicity and Linear Chaos, Oberwolfach Reports 3 (2006), Report 37/2006, p.
2272, DOI 10.4171/OWR/2006/37. UnsolvedMath record UM-30000576 (`OWR-1323-013`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A `C₀`-semigroup is a family `T : ℝ≥0 → (X →L[ℂ] X)` with `T 0 = id`, `T (s + t) = T s ∘ T t` and `t
↦ T t x` continuous (the report's `lim_{t → s} T_t x = T_s x`). Chaos follows the report:
hypercyclic plus dense periodic points, for the semigroup with periods `t > 0` and for an operator
`S` with periods `n ≥ 1` (Devaney chaos of a linear operator). Banach spaces range over `Type`,
which contains the counterexample.
-/

@[expose] public section

namespace MathlibExt.Analysis.ChaoticSemigroupOperatorsOWR1323Problem013Wanted

/-- A `C₀`-semigroup of bounded operators on `X`: `T 0 = id`, `T (s + t) = T s ∘ T t`, and
`t ↦ T t x` is continuous on `[0, ∞)` for every `x`. -/
structure IsCZeroSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : NNReal → X →L[ℂ] X) : Prop where
  map_zero : T 0 = ContinuousLinearMap.id ℂ X
  map_add : ∀ s t, T (s + t) = (T s).comp (T t)
  continuous_apply : ∀ x, Continuous fun t => T t x

/-- A `C₀`-semigroup is chaotic (in the sense of Devaney) if it is hypercyclic (some orbit
`{T t x | t ≥ 0}` is dense) and its set of periodic points `{x | ∃ t > 0, T t x = x}` is dense. -/
def IsChaoticSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : NNReal → X →L[ℂ] X) : Prop :=
  (∃ x, Dense (Set.range fun t => T t x)) ∧ Dense {x | ∃ t > 0, T t x = x}

/-- An operator is chaotic (in the sense of Devaney) if it is hypercyclic (some orbit
`{Sⁿ x | n ∈ ℕ}` is dense) and its set of periodic points `{x | ∃ n ≥ 1, Sⁿ x = x}` is dense. -/
def IsChaoticOperator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (S : X →L[ℂ] X) :
    Prop :=
  (∃ x, Dense (Set.range fun n : ℕ => (S ^ n) x)) ∧ Dense {x | ∃ n ≥ 1, (S ^ n) x = x}

/-- Question 2 (Peris-Conejero): every chaotic `C₀`-semigroup on a separable complex Banach space
contains a chaotic operator `T t₀`, `t₀ > 0`. -/
def chaoticSemigroupSomeOperatorChaotic : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (T : NNReal → X →L[ℂ] X),
    IsCZeroSemigroup T → IsChaoticSemigroup T → ∃ t > 0, IsChaoticOperator (T t)

open Set Filter Topology
open scoped BoundedContinuousFunction

/-! ### Frequencies -/

/-- The second multiple of `s` above `x`. -/
private noncomputable def roundUp (s x : ℝ) : ℝ := s * (⌊x / s⌋ + 2)

private lemma lt_roundUp_sub {s : ℝ} (hs : 0 < s) (x : ℝ) : s < roundUp s x - x := by
  have h := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (x / s))
  unfold roundUp
  linarith

private lemma roundUp_sub_le {s : ℝ} (hs : 0 < s) (x : ℝ) : roundUp s x - x ≤ 2 * s := by
  have h := (le_div_iff₀ hs).1 (Int.floor_le (x / s))
  unfold roundUp
  linarith

/-- The step `s` is positive, is not a rational multiple of any point of `V`, and is small against
the nonzero values of `q v - p w` with `v, w ∈ V` and `p, q ≤ n`. -/
private structure IsGoodStep (V : Finset ℝ) (n : ℕ) (s : ℝ) : Prop where
  pos : 0 < s
  ne_mul : ∀ v ∈ V, ∀ q : ℚ, s ≠ q * v
  lt_abs_sub : ∀ v ∈ V, ∀ w ∈ V, ∀ p ≤ n, ∀ q ≤ n, (q : ℝ) * v ≠ p * w →
    4 * n * s < |(q : ℝ) * v - p * w|

private lemma exists_isGoodStep (V : Finset ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ s ≤ b, IsGoodStep V n s := by
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ b ∧ ∀ v ∈ V, ∀ w ∈ V, ∀ p ≤ n, ∀ q ≤ n,
      (q : ℝ) * v ≠ p * w → 4 * n * s < |(q : ℝ) * v - p * w| := by
    refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb)) ?_
    refine (eventually_all_finset V).2 fun v _ => (eventually_all_finset V).2 fun w _ =>
      (eventually_all_finite (finite_Iic n)).2 fun p _ =>
        (eventually_all_finite (finite_Iic n)).2 fun q _ => ?_
    refine eventually_imp_distrib_left.2 fun hne => ?_
    have h : Tendsto (fun s : ℝ => 4 * n * s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_const_mul (4 * n : ℝ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hne))
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  have hcount : (⋃ v ∈ V, range fun q : ℚ => (q : ℝ) * v).Countable :=
    V.countable_toSet.biUnion fun v _ => countable_range _
  obtain ⟨s, hsV, hs⟩ :=
    (hcount.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hε)
  exact ⟨s, (hsub hs).1, hs.1, fun v hv q hq => hsV (mem_iUnion₂.2 ⟨v, hv, q, hq.symm⟩),
    (hsub hs).2⟩

/-- Finite sets `V n`, increasing from `{0}`, and steps `s n` with `s (n + 1) ≤ s n / 8`, such that
`s n` is good for `V n` and `V (n + 1)` adds to `V n` its points rounded up to multiples of
`s n`. -/
private structure IsGridSystem (V : ℕ → Finset ℝ) (s : ℕ → ℝ) : Prop where
  zero : V 0 = {0}
  mem_succ : ∀ n x, x ∈ V (n + 1) ↔ x ∈ V n ∨ ∃ v ∈ V n, x = roundUp (s n) v
  good : ∀ n, IsGoodStep (V n) n (s n)
  step : ∀ n, s (n + 1) ≤ s n / 8

private lemma exists_isGridSystem : ∃ V s, IsGridSystem V s := by
  have next (n : ℕ) (p : {p : Finset ℝ × ℝ // IsGoodStep p.1 n p.2}) :=
    exists_isGoodStep (p.1.1 ∪ p.1.1.image (roundUp p.1.2)) (n + 1)
      (div_pos p.2.pos (by norm_num : (0 : ℝ) < 8))
  choose σ hσ hgood using next
  let F (n : ℕ) : {p : Finset ℝ × ℝ // IsGoodStep p.1 n p.2} :=
    Nat.rec ⟨({0}, 1), one_pos, by simp, by simp⟩ (fun n p => ⟨(_, σ n p), hgood n p⟩) n
  exact ⟨fun n => (F n).1.1, fun n => (F n).1.2, rfl,
    fun n x => by simp [F, eq_comm (a := x)], fun n => (F n).2, fun n => hσ n (F n)⟩

/-- The points `x` such that every `V n` has a point `v` with `v ≤ x ≤ v + 4 s n`. -/
private def limitSet (V : ℕ → Finset ℝ) (s : ℕ → ℝ) : Set ℝ :=
  ⋂ n, ⋃ v ∈ V n, Icc v (v + 4 * s n)

private lemma isCompact_limitSet (V : ℕ → Finset ℝ) (s : ℕ → ℝ) : IsCompact (limitSet V s) := by
  have h (n : ℕ) : IsCompact (⋃ v ∈ V n, Icc v (v + 4 * s n)) :=
    (V n).isCompact_biUnion fun v _ => isCompact_Icc
  exact (h 0).of_isClosed_subset (isClosed_iInter fun n => (h n).isClosed) (iInter_subset _ 0)

private lemma exists_mem_Icc {V : ℕ → Finset ℝ} {s : ℕ → ℝ} {x : ℝ} (hx : x ∈ limitSet V s)
    (n : ℕ) : ∃ v ∈ V n, x ∈ Icc v (v + 4 * s n) := by
  simpa only [mem_iUnion, exists_prop] using mem_iInter.1 hx n

namespace IsGridSystem

variable {V : ℕ → Finset ℝ} {s : ℕ → ℝ}

private lemma pos (h : IsGridSystem V s) (n : ℕ) : 0 < s n := (h.good n).pos

private lemma mono (h : IsGridSystem V s) {m n : ℕ} (hmn : m ≤ n) : V m ⊆ V n :=
  monotone_nat_of_le_succ (fun n _ hx => (h.mem_succ n _).2 (.inl hx)) hmn

private lemma tendsto_zero (h : IsGridSystem V s) : Tendsto s atTop (𝓝 0) := by
  have hle (n : ℕ) : s n ≤ s 0 * (1 / 8) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; linarith [h.step n]
  refine squeeze_zero (fun n => (h.pos n).le) hle ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (s 0)

private lemma nonneg (h : IsGridSystem V s) {n : ℕ} {x : ℝ} (hx : x ∈ V n) : 0 ≤ x := by
  induction n generalizing x with
  | zero => rw [h.zero, Finset.mem_singleton] at hx; exact hx.ge
  | succ n ih =>
    rcases (h.mem_succ n x).1 hx with hx | ⟨v, hv, rfl⟩
    · exact ih hx
    · linarith [ih hv, lt_roundUp_sub (h.pos n) v, h.pos n]

private lemma exists_roundUp_eq (h : IsGridSystem V s) {n : ℕ} {v : ℝ} (hv : v ∈ V n) :
    ∃ a : ℕ, 1 ≤ a ∧ roundUp (s n) v = a * s n := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le
    (Int.floor_nonneg.2 (div_nonneg (h.nonneg hv) (h.pos n).le))
  exact ⟨a + 2, by omega, by simp [roundUp, ha, mul_comm]⟩

private lemma exists_eq_mul (h : IsGridSystem V s) {n : ℕ} {x : ℝ} (hx : x ∈ V n) (hx0 : x ≠ 0) :
    ∃ m, ∃ a : ℕ, 1 ≤ a ∧ x = a * s m := by
  induction n generalizing x with
  | zero => exact absurd (by simpa [h.zero] using hx) hx0
  | succ n ih =>
    rcases (h.mem_succ n x).1 hx with hx | ⟨v, hv, rfl⟩
    · exact ih hx hx0
    · exact ⟨n, h.exists_roundUp_eq hv⟩

private lemma two_mul_mem (h : IsGridSystem V s) (n : ℕ) : 2 * s n ∈ V (n + 1) :=
  (h.mem_succ n _).2
    (.inr ⟨0, h.mono n.zero_le (by simp [h.zero]), by simp [roundUp, mul_comm]⟩)

private lemma mem_limitSet (h : IsGridSystem V s) {m : ℕ} {x : ℝ} (hx : x ∈ V m) :
    x ∈ limitSet V s := by
  have key (n k : ℕ) : ∀ x ∈ V (n + k), ∃ v ∈ V n, v ≤ x ∧ x ≤ v + 4 * s n - 4 * s (n + k) := by
    induction k with
    | zero => exact fun x hx => ⟨x, hx, le_rfl, by simp⟩
    | succ k ih =>
      intro x hx
      have h1 := h.step (n + k)
      have h2 := h.pos (n + k)
      rw [← add_assoc]
      rcases (h.mem_succ (n + k) x).1 hx with hx | ⟨w, hw, rfl⟩
      · obtain ⟨v, hv, h3, h4⟩ := ih x hx
        exact ⟨v, hv, h3, by linarith⟩
      · obtain ⟨v, hv, h3, h4⟩ := ih w hw
        exact ⟨v, hv, by linarith [lt_roundUp_sub h2 w], by linarith [roundUp_sub_le h2 w]⟩
  refine mem_iInter.2 fun n => ?_
  obtain ⟨v, hv, h1, h2⟩ := key n m x (h.mono (Nat.le_add_left m n) hx)
  exact mem_iUnion₂.2 ⟨v, hv, h1, by linarith [h.pos (n + m)]⟩

/-- A relation `q x = p y` with `p, q ≤ n` passes to the points of `V n` below `x` and `y`. -/
private lemma mul_eq_mul (h : IsGridSystem V s) {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) {x y v w : ℝ}
    (hxy : (q : ℝ) * x = p * y) (hv : v ∈ V n) (hvx : x ∈ Icc v (v + 4 * s n)) (hw : w ∈ V n)
    (hwy : y ∈ Icc w (w + 4 * s n)) : (q : ℝ) * v = p * w := by
  by_contra hne
  have hp' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hp) (h.pos n).le
  have hq' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (h.pos n).le
  refine ((h.good n).lt_abs_sub v hv w hw p hp q hq hne).not_ge (abs_le.2 ⟨?_, ?_⟩)
  · linarith [mul_le_mul_of_nonneg_left hvx.2 q.cast_nonneg,
      mul_le_mul_of_nonneg_left hwy.1 p.cast_nonneg]
  · linarith [mul_le_mul_of_nonneg_left hwy.2 p.cast_nonneg,
      mul_le_mul_of_nonneg_left hvx.1 q.cast_nonneg]

private lemma eq_of_mem_Icc (h : IsGridSystem V s) {n : ℕ} (hn : 1 ≤ n) {x v w : ℝ} (hv : v ∈ V n)
    (hvx : x ∈ Icc v (v + 4 * s n)) (hw : w ∈ V n) (hwx : x ∈ Icc w (w + 4 * s n)) : v = w := by
  simpa using h.mul_eq_mul hn hn (p := 1) (q := 1) rfl hv hvx hw hwx

/-- If `q x = p y` with `0 < 2 p ≤ q`, then `x` lies in `V q`. -/
private lemma mem_of_mul_eq_mul (h : IsGridSystem V s) {x y : ℝ} (hx : x ∈ limitSet V s)
    (hy : y ∈ limitSet V s) {p q : ℕ} (hp : 0 < p) (hpq : 2 * p ≤ q)
    (hxy : (q : ℝ) * x = p * y) : x ∈ V q := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hpq' : (2 * p : ℝ) ≤ q := by exact_mod_cast hpq
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨v, hv, hvx⟩ := exists_mem_Icc hx q
  -- the point `v` of `V q` below `x` stays the point of `V n` below `x` for all `n ≥ q`
  have key : ∀ n ≥ q, x ∈ Icc v (v + 4 * s n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hvx
    | succ n hn ih =>
      have hs := h.pos n
      have hs' := h.step n
      have hv := h.mono hn hv
      obtain ⟨v', hv', hvx'⟩ := exists_mem_Icc hx (n + 1)
      obtain ⟨w, hw, hwy⟩ := exists_mem_Icc hy n
      obtain ⟨w', hw', hwy'⟩ := exists_mem_Icc hy (n + 1)
      have e0 := h.mul_eq_mul (by omega) hn hxy hv ih hw hwy
      have e1 := h.mul_eq_mul (by omega) (by omega) hxy hv' hvx' hw' hwy'
      rcases (h.mem_succ n v').1 hv' with hv'' | ⟨v₀, hv₀, rfl⟩
      · rwa [h.eq_of_mem_Icc (by omega) hv ih hv'' ⟨hvx'.1, by linarith [hvx'.2]⟩]
      exfalso
      have hl := lt_roundUp_sub hs v₀
      have hu := roundUp_sub_le hs v₀
      obtain rfl := h.eq_of_mem_Icc (by omega) hv ih hv₀
        ⟨by linarith [hvx'.1], by linarith [hvx'.2]⟩
      rcases (h.mem_succ n w').1 hw' with hw'' | ⟨w₀, hw₀, rfl⟩
      · obtain ⟨a, ha, hav⟩ := h.exists_roundUp_eq hv
        have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
        refine (h.good n).ne_mul w' hw'' (p / (q * a)) ?_
        rw [hav] at e1
        push_cast
        field_simp
        linarith
      · have hl' := lt_roundUp_sub hs w₀
        have hu' := roundUp_sub_le hs w₀
        obtain rfl := h.eq_of_mem_Icc (by omega) hw hwy hw₀
          ⟨by linarith [hwy'.1], by linarith [hwy'.2]⟩
        nlinarith
  have hlim : Tendsto (fun n => v + 4 * s n) atTop (𝓝 v) := by
    simpa using (h.tendsto_zero.const_mul 4).const_add v
  have hle : x ≤ v := ge_of_tendsto hlim (eventually_atTop.2 ⟨q, fun n hn => (key n hn).2⟩)
  rwa [le_antisymm hle hvx.1]

/-- A point of `limitSet V s` that is commensurable with one at least twice as large lies in some
`V n`. -/
private lemma exists_mem_of_two_mul_le (h : IsGridSystem V s) {x y c : ℝ} (hx : x ∈ limitSet V s)
    (hy : y ∈ limitSet V s) (hx0 : 0 < x) (hxy : 2 * x ≤ y) {a b : ℚ} (ha : x = a * c)
    (hb : y = b * c) : ∃ n, x ∈ V n := by
  have hb0 : (b : ℝ) * c ≠ 0 := by rw [← hb]; linarith
  have hr : x = ((a / b : ℚ) : ℝ) * y := by
    rw [ha, hb]
    push_cast
    field_simp [left_ne_zero_of_mul hb0]
  generalize a / b = r at hr
  have hr0 : 0 < r := by
    by_contra! hn
    have : (r : ℝ) ≤ 0 := by exact_mod_cast hn
    nlinarith
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hr0).le
  have hden : (0 : ℝ) < r.den := Nat.cast_pos.2 r.pos
  have hpq : (r.den : ℝ) * x = p * y := by
    rw [hr, Rat.cast_def, hp]
    push_cast
    field_simp
  refine ⟨r.den, h.mem_of_mul_eq_mul hx hy (p := p) ?_ ?_ hpq⟩
  · have := Rat.num_pos.2 hr0
    omega
  · have : (2 * p : ℝ) * y ≤ r.den * y := by nlinarith
    exact_mod_cast le_of_mul_le_mul_right this (by linarith)

end IsGridSystem

/-- The properties of the countable set `D` of frequencies used below, with a compact set `K ⊇ D`.
Finitely many points of `D` move within `D` into one grid `ℤ s`, by between `s` and `2 s`, for steps
`s` as small as desired; and the rational multiples of any `c` miss `K` near some point of `D`. -/
private structure IsFrequencySet (D K : Set ℝ) : Prop where
  countable : D.Countable
  subset : D ⊆ K
  isCompact : IsCompact K
  exists_grid : ∀ F : Finset D, ∀ ε > 0, ∃ s > 0, s ≤ ε ∧ ∃ g : D → D, ∀ x ∈ F,
    (∃ m : ℤ, (g x : ℝ) = m * s) ∧ s ≤ (g x : ℝ) - x ∧ (g x : ℝ) - x ≤ 2 * s
  exists_gap : ∀ c : ℝ, ∃ α ∈ D, ∃ r > 0, ∀ x ∈ K, |x - α| ≤ r → ∀ q : ℚ, x ≠ q * c

private lemma exists_isFrequencySet : ∃ D K, IsFrequencySet D K := by
  obtain ⟨V, s, h⟩ := exists_isGridSystem
  refine ⟨⋃ n, V n, limitSet V s, countable_iUnion fun n => (V n).countable_toSet,
    iUnion_subset fun n x hx => h.mem_limitSet hx, isCompact_limitSet V s, fun F ε hε => ?_,
    fun c => ?_⟩
  · have hev : ∀ᶠ n in atTop, ∀ x ∈ F, (x : ℝ) ∈ V n := by
      rw [eventually_all_finset]
      intro x _
      obtain ⟨m, hm⟩ := mem_iUnion.1 x.2
      exact eventually_atTop.2 ⟨m, fun n hn => h.mono hn hm⟩
    obtain ⟨n, hn, hnε⟩ := (hev.and (h.tendsto_zero.eventually_le_const hε)).exists
    have hmem {x : ℝ} (hx : x ∈ V n) : roundUp (s n) x ∈ ⋃ n, (V n : Set ℝ) :=
      mem_iUnion.2 ⟨n + 1, (h.mem_succ n _).2 (.inr ⟨x, hx, rfl⟩)⟩
    refine ⟨s n, h.pos n, hnε, fun x => if hx : (x : ℝ) ∈ V n then ⟨_, hmem hx⟩ else x,
      fun x hx => ?_⟩
    simp only [hn x hx, ↓reduceDIte]
    exact ⟨⟨⌊x / s n⌋ + 2, by simp [roundUp, mul_comm]⟩, (lt_roundUp_sub (h.pos n) x).le,
      roundUp_sub_le (h.pos n) x⟩
  · by_contra! H
    -- a multiple of `c` near `2 s n`, for each `n`
    have H' (n : ℕ) : ∃ x ∈ limitSet V s, s n ≤ x ∧ x ≤ 3 * s n ∧ ∃ q : ℚ, x = q * c := by
      obtain ⟨x, hx, hxn, hq⟩ :=
        H (2 * s n) (mem_iUnion.2 ⟨n + 1, h.two_mul_mem n⟩) (s n) (h.pos n)
      rw [abs_le] at hxn
      exact ⟨x, hx, by linarith [hxn.1], by linarith [hxn.2], hq⟩
    obtain ⟨y, hy, hy1, -, b, hb⟩ := H' 0
    obtain ⟨x, hx, hx1, hx2, a, ha⟩ := H' 1
    have hs1 := h.pos 1
    have hs01 : s 1 ≤ s 0 / 8 := h.step 0
    obtain ⟨k, hk⟩ := h.exists_mem_of_two_mul_le hx hy (by linarith) (by linarith) ha hb
    obtain ⟨n, i, hi, hxi⟩ := h.exists_eq_mul hk (by linarith)
    have hsn := h.pos n
    have hsn1 := h.pos (n + 1)
    have hstep := h.step n
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    obtain ⟨z, hz, hz1, hz2, d, hd⟩ := H' (n + 1)
    obtain ⟨l, hl⟩ := h.exists_mem_of_two_mul_le hz hx (by linarith) (by nlinarith) hd ha
    obtain ⟨m, j, hj, hzj⟩ := h.exists_eq_mul hl (by linarith)
    have hsm := h.pos m
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    -- `x` and `z` are multiples of the steps `s n` and `s m`, which are thus commensurable
    have hcomm : i * s n * d = j * s m * a := by rw [← hxi, ← hzj, ha, hd]; ring
    have ha0 : (a : ℝ) ≠ 0 := by
      rintro h0
      rw [ha, h0] at hx1
      linarith
    have hd0 : (d : ℝ) ≠ 0 := by
      rintro h0
      rw [hd, h0] at hz1
      linarith
    rcases lt_trichotomy m n with hmn | rfl | hmn
    · refine (h.good n).ne_mul _ (h.mono hmn (h.two_mul_mem m)) (j * a / (2 * i * d)) ?_
      push_cast
      field_simp
      linarith
    · nlinarith
    · refine (h.good m).ne_mul _ (h.mono hmn (h.two_mul_mem n)) (i * d / (2 * j * a)) ?_
      push_cast
      field_simp
      linarith

/-! ### Diagonal semigroups -/

/-- The factor `exp (i t x)` by which time `t` acts at the frequency `x`. -/
private noncomputable def phase (t x : ℝ) : ℂ := Complex.exp (Complex.I * (t * x : ℝ))

private lemma norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

private lemma phase_add (s t x : ℝ) : phase (s + t) x = phase s x * phase t x := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_phase_sub (t x y : ℝ) : ‖phase t x - phase t y‖ = ‖phase t (x - y) - 1‖ := by
  have h : phase t x = phase t y * phase t (x - y) := by
    rw [phase, phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, norm_phase, one_mul]

private lemma norm_phase_sub_le (t x y : ℝ) : ‖phase t x - phase t y‖ ≤ |t| * |x - y| := by
  rw [norm_phase_sub, ← abs_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma one_le_norm_phase_sub {t x y : ℝ} (h1 : Real.pi / 2 ≤ t * (x - y))
    (h2 : t * (x - y) ≤ Real.pi) : 1 ≤ ‖phase t x - phase t y‖ := by
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
  have h := Complex.abs_re_le_norm (phase t (x - y) - 1)
  rw [Complex.sub_re, phase, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.one_re,
    abs_of_nonpos (by linarith)] at h
  rw [norm_phase_sub, phase, mul_comm Complex.I]
  linarith

/-- The operators `T t` act on the vectors `u x`, `x ∈ D`, as multiplication by `exp (i t x)`;
the `u x` span a dense subspace and depend on `x` with Lipschitz constant `1`; and every function on
`D` with bound and Lipschitz constant `1` is the restriction of a functional to the `u x`. -/
private structure IsDiagonal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : NNReal → X →L[ℂ] X) {D : Set ℝ} (u : D → X) : Prop where
  map_apply : ∀ t x, T t (u x) = phase t x • u x
  dense_span : Dense (Submodule.span ℂ (range u) : Set X)
  norm_apply_sub_le : ∀ x y, ‖u x - u y‖ ≤ |(x : ℝ) - y|
  exists_functional : ∀ φ : D → ℂ, (∀ x, ‖φ x‖ ≤ 1) → (∀ x y, ‖φ x - φ y‖ ≤ |(x : ℝ) - y|) →
    ∃ l : X →L[ℂ] ℂ, ∀ x, l (u x) = φ x

/-- The functions on `D` with bound and Lipschitz constant `1`. -/
private abbrev TestFun (D : Set ℝ) : Type :=
  {φ : D → ℂ // (∀ x, ‖φ x‖ ≤ 1) ∧ ∀ x y, ‖φ x - φ y‖ ≤ |(x : ℝ) - y|}

/-- The evaluation at `x`, as a bounded continuous function on the test functions. -/
private noncomputable def evalAt {D : Set ℝ} (x : D) : TestFun D →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun φ => φ.1 x) ((continuous_apply x).comp continuous_subtype_val) 1
    fun φ => φ.2.1 x

/-- Multiplication of test functions by `exp (i t x) / (1 + |t|)`. -/
private noncomputable def modulate (D : Set ℝ) (t : ℝ) : C(TestFun D, TestFun D) where
  toFun φ := ⟨fun x => phase t x * φ.1 x / (1 + |t| : ℝ), by
    have ht : 0 < 1 + |t| := by positivity
    refine ⟨fun x => ?_, fun x y => ?_⟩
    · rw [norm_div, norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
        div_le_one ht]
      linarith [φ.2.1 x, abs_nonneg t]
    · rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht,
        show phase t x * φ.1 x - phase t y * φ.1 y =
          (phase t x - phase t y) * φ.1 x + phase t y * (φ.1 x - φ.1 y) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_phase, one_mul]
      have h := mul_le_mul (norm_phase_sub_le t x y) (φ.2.1 x) (norm_nonneg _) (by positivity)
      linarith [φ.2.2 x y]⟩
  continuous_toFun := (continuous_pi fun x =>
    (((continuous_apply x).comp continuous_subtype_val).const_mul _).div_const _).subtype_mk _

/-- The operator that multiplies the evaluation at `x` by `exp (i t x)`. -/
private noncomputable def diagonal (D : Set ℝ) (t : ℝ) :
    (TestFun D →ᵇ ℂ) →L[ℂ] (TestFun D →ᵇ ℂ) :=
  ((1 + |t| : ℝ) : ℂ) • BoundedContinuousFunction.compContinuousCLM ℂ ℂ (modulate D t)

private lemma diagonal_apply {D : Set ℝ} (t : ℝ) (f : TestFun D →ᵇ ℂ) (φ : TestFun D) :
    diagonal D t f φ = ((1 + |t| : ℝ) : ℂ) * f (modulate D t φ) := rfl

private lemma diagonal_evalAt {D : Set ℝ} (t : ℝ) (x : D) :
    diagonal D t (evalAt x) = phase t x • evalAt x := by
  ext φ
  have ht : ((1 + |t| : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 0 < 1 + |t|).ne'
  rw [diagonal_apply]
  exact mul_div_cancel₀ (phase t x * φ.1 x) ht

private lemma norm_diagonal_le {D : Set ℝ} (t : ℝ) (f : TestFun D →ᵇ ℂ) :
    ‖diagonal D t f‖ ≤ (1 + |t|) * ‖f‖ := by
  have ht : 0 ≤ 1 + |t| := by positivity
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun φ => ?_
  rw [diagonal_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) ht

/-- Strong continuity on a dense set extends to the whole space. -/
private lemma continuous_apply_of_dense {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : NNReal → X →L[ℂ] X} (hT : ∀ t f, ‖T t f‖ ≤ (1 + t) * ‖f‖) {S : Set X} (hS : Dense S)
    (hc : ∀ f ∈ S, Continuous fun t => T t f) (f : X) : Continuous fun t => T t f := by
  refine continuous_of_locally_uniform_approx_of_continuousAt fun t₀ U hU => ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  have h2 : (0 : ℝ) < 2 + t₀ := by positivity
  obtain ⟨g, hgf, hg⟩ := Metric.dense_iff.1 hS f (ε / (2 + t₀)) (by positivity)
  refine ⟨Iio (t₀ + 1), Iio_mem_nhds (by simp), fun t => T t g, (hc g hg).continuousAt,
    fun t ht => hεU ?_⟩
  have ht' : (t : ℝ) < t₀ + 1 := by exact_mod_cast ht
  rw [Metric.mem_ball', dist_eq_norm, lt_div_iff₀ h2] at hgf
  rw [dist_eq_norm, ← map_sub]
  nlinarith [hT t (f - g), norm_nonneg (f - g)]

private lemma exists_isDiagonal {D : Set ℝ} (hD : D.Countable) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X)
      (_ : TopologicalSpace.SeparableSpace X) (T : NNReal → X →L[ℂ] X) (u : D → X),
      IsCZeroSemigroup T ∧ IsDiagonal T u := by
  -- the closed span of the evaluations
  let X := (Submodule.span ℂ (range (evalAt (D := D)))).topologicalClosure
  have hmap (t : ℝ) (f : X) : diagonal D t f ∈ X := by
    have hle : X ≤ X.comap (diagonal D t).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage (diagonal D t).continuous)
      rintro _ ⟨x, rfl⟩
      change diagonal D t (evalAt x) ∈ X
      rw [diagonal_evalAt]
      exact X.smul_mem _ (subset_closure (Submodule.subset_span ⟨x, rfl⟩))
    exact hle f.2
  let T (t : NNReal) : X →L[ℂ] X := ((diagonal D t).comp X.subtypeL).codRestrict X (hmap t)
  let u (x : D) : X := ⟨evalAt x, subset_closure (Submodule.subset_span ⟨x, rfl⟩)⟩
  have hTu (t : NNReal) (x : D) : T t (u x) = phase t x • u x :=
    Subtype.ext (diagonal_evalAt t x)
  have hdense : Dense (Submodule.span ℂ (range u) : Set X) := by
    have himage : X.subtype '' (Submodule.span ℂ (range u) : Set X) =
        Submodule.span ℂ (range (evalAt (D := D))) := by
      rw [← Submodule.map_coe, Submodule.map_span, ← range_comp]
      rfl
    exact Subtype.dense_iff.2 fun f hf => himage ▸ hf
  have : Countable D := hD
  refine ⟨X, inferInstance, inferInstance, inferInstance,
    ((countable_range _).isSeparable.span (R := ℂ)).closure.separableSpace, T, u,
    ⟨?_, fun s t => ?_, continuous_apply_of_dense (fun t f => ?_) hdense fun f hf => ?_⟩,
    hTu, hdense, fun x y => ?_, fun φ h1 h2 => ?_⟩
  · refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨x, rfl⟩
    simp [hTu, phase]
  · refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨x, rfl⟩
    rw [ContinuousLinearMap.comp_apply, hTu, hTu, map_smul, hTu, smul_smul, NNReal.coe_add,
      phase_add, mul_comm]
  · have h := norm_diagonal_le (D := D) t f
    rwa [abs_of_nonneg t.coe_nonneg] at h
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      simp only [hTu, phase]
      fun_prop
    | zero => simpa using continuous_const
    | add f g _ _ hf hg => simp only [map_add]; exact hf.add hg
    | smul c f _ hf => simp only [map_smul]; exact hf.const_smul c
  · exact (BoundedContinuousFunction.norm_le (abs_nonneg _)).2 fun φ => φ.2.2 x y
  · exact ⟨(BoundedContinuousFunction.evalCLM ℂ (⟨φ, h1, h2⟩ : TestFun D)).comp X.subtypeL,
      fun x => rfl⟩

/-! ### Hypercyclicity and periodic points -/

/-- If for all nonempty open sets `U` and `V` some `T t` maps a point of `U` into `V`, then the set
of all `T t x` is dense for some `x`. -/
private lemma exists_dense_range {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (T : NNReal → X →L[ℂ] X)
    (h : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ t, ∃ x ∈ U, T t x ∈ V) : ∃ x, Dense (range fun t => T t x) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hB := TopologicalSpace.isBasis_countableBasis X
  have hd : Dense (⋂ V ∈ TopologicalSpace.countableBasis X, ⋃ t, T t ⁻¹' V) := by
    refine dense_biInter_of_isOpen
      (fun V hV => isOpen_iUnion fun t => (hB.isOpen hV).preimage (T t).continuous)
      (TopologicalSpace.countable_countableBasis X) fun V hV => ?_
    refine dense_iff_inter_open.2 fun U hU hU' => ?_
    obtain ⟨t, x, hxU, hxV⟩ := h U V hU hU' (hB.isOpen hV)
      (TopologicalSpace.nonempty_of_mem_countableBasis hV)
    exact ⟨x, hxU, mem_iUnion.2 ⟨t, hxV⟩⟩
  obtain ⟨x, hx⟩ := hd.nonempty
  refine ⟨x, hB.dense_iff.2 fun V hV _ => ?_⟩
  obtain ⟨t, ht⟩ := mem_iUnion.1 (mem_iInter₂.1 hx V hV)
  exact ⟨_, ht, t, rfl⟩

private lemma mul_lt_of_le_div {ε M s : ℝ} (hs0 : 0 < s) (hM : 0 ≤ M)
    (hs : s ≤ ε / (2 * M + 1)) : 2 * s * M < ε := by
  rw [le_div_iff₀ (by positivity)] at hs
  linarith

namespace IsDiagonal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : NNReal → X →L[ℂ] X}
  {D K : Set ℝ} {u : D → X}

private lemma norm_sum_smul_sub_le (hu : IsDiagonal T u) {F : Finset D} {g : D → D} {s : ℝ}
    (hs : 0 < s) (hg : ∀ x ∈ F, s ≤ (g x : ℝ) - x ∧ (g x : ℝ) - x ≤ 2 * s) (c : D → ℂ)
    {m : D → ℝ} (hc : ∀ x ∈ F, ‖c x‖ ≤ m x) :
    ‖∑ x ∈ F, c x • (u (g x) - u x)‖ ≤ 2 * s * ∑ x ∈ F, m x := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  obtain ⟨h1, h2⟩ := hg x hx
  have h3 := hu.norm_apply_sub_le (g x) x
  rw [abs_of_nonneg (by linarith)] at h3
  rw [norm_smul, mul_comm]
  exact mul_le_mul (h3.trans h2) (hc x hx) (norm_nonneg _) (by positivity)

private lemma exists_map_mem (hu : IsDiagonal T u) (hD : IsFrequencySet D K) {U V : Set X}
    (hU : IsOpen U) (hU' : U.Nonempty) (hV : IsOpen V) (hV' : V.Nonempty) :
    ∃ t, ∃ z ∈ U, T t z ∈ V := by
  obtain ⟨f, hfU, hf⟩ := hu.dense_span.inter_open_nonempty U hU hU'
  obtain ⟨f', hfV, hf'⟩ := hu.dense_span.inter_open_nonempty V hV hV'
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  obtain ⟨b, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  obtain ⟨ε₁, hε₁, hU₁⟩ := Metric.isOpen_iff.1 hU _ hfU
  obtain ⟨ε₂, hε₂, hV₁⟩ := Metric.isOpen_iff.1 hV _ hfV
  let F := a.support ∪ b.support
  let M := ∑ x ∈ F, (‖a x‖ + ‖b x‖)
  rw [a.sum_of_support_subset (s := F) Finset.subset_union_left _ (by simp)] at hU₁
  rw [b.sum_of_support_subset (s := F) Finset.subset_union_right _ (by simp)] at hV₁
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => by positivity
  obtain ⟨s, hs, hsε, g, hg⟩ :=
    hD.exists_grid F (min ε₁ ε₂ / (2 * M + 1)) (div_pos (lt_min hε₁ hε₂) (by positivity))
  have hsM := mul_lt_of_le_div hs hM hsε
  -- at time `π / (2 s)` the phases at `x` and `g x` differ by a quarter to a half turn
  obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : ℝ) = Real.pi / (2 * s) := ⟨⟨_, by positivity⟩, rfl⟩
  have hsep : ∀ x ∈ F, 1 ≤ ‖phase t (g x) - phase t x‖ := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := hg x hx
    have hpi := Real.pi_pos
    refine one_le_norm_phase_sub ?_ ?_
    · rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    · rw [ht, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
  let c (x : D) : ℂ := (b x - a x * phase t x) / (phase t (g x) - phase t x)
  have hc : ∀ x ∈ F, ‖c x‖ ≤ ‖a x‖ + ‖b x‖ := by
    intro x hx
    refine (norm_div _ _).trans_le ((div_le_self (norm_nonneg _) (hsep x hx)).trans ?_)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_phase, mul_one, add_comm]
  have hTz : T t (∑ x ∈ F, a x • u x + ∑ x ∈ F, c x • (u (g x) - u x)) - ∑ x ∈ F, b x • u x =
      ∑ x ∈ F, (c x * phase t (g x)) • (u (g x) - u x) := by
    rw [map_add, map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hcx : c x * (phase t (g x) - phase t x) = b x - a x * phase t x :=
      div_mul_cancel₀ _ (norm_pos_iff.1 (one_pos.trans_le (hsep x hx)))
    rw [map_smul, map_smul, map_sub, hu.map_apply, hu.map_apply,
      show b x = a x * phase t x + c x * (phase t (g x) - phase t x) by rw [hcx]; ring]
    module
  refine ⟨t, ∑ x ∈ F, a x • u x + ∑ x ∈ F, c x • (u (g x) - u x), hU₁ ?_, hV₁ ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (hu.norm_sum_smul_sub_le hs (fun x hx => (hg x hx).2) c hc).trans_lt
      (hsM.trans_le (min_le_left _ _))
  · rw [mem_ball_iff_norm, hTz]
    refine (hu.norm_sum_smul_sub_le hs (fun x hx => (hg x hx).2) _ fun x hx => ?_).trans_lt
      (hsM.trans_le (min_le_right _ _))
    rw [norm_mul, norm_phase, mul_one]
    exact hc x hx

private lemma dense_periodic (hu : IsDiagonal T u) (hD : IsFrequencySet D K) :
    Dense {z | ∃ t > 0, T t z = z} := by
  refine fun f => closure_minimal (fun f hf => ?_) isClosed_closure (hu.dense_span f)
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let M := ∑ x ∈ a.support, ‖a x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun x _ => norm_nonneg _
  obtain ⟨s, hs, hsε, g, hg⟩ :=
    hD.exists_grid a.support (ε / (2 * M + 1)) (div_pos hε (by positivity))
  obtain ⟨t, ht⟩ : ∃ t : NNReal, (t : ℝ) = 2 * Real.pi / s := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨∑ x ∈ a.support, a x • u (g x), ⟨t, ?_, ?_⟩, ?_⟩
  · rw [gt_iff_lt, ← NNReal.coe_pos, ht]
    positivity
  · rw [map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨⟨m, hm⟩, -⟩ := hg x hx
    have hphase : phase t (g x) = 1 := by
      refine Complex.exp_eq_one_iff.2 ⟨m, ?_⟩
      have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      rw [ht, hm]
      push_cast
      field_simp
    rw [map_smul, hu.map_apply, hphase, one_smul]
  · rw [dist_comm, dist_eq_norm, Finsupp.sum, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    exact (hu.norm_sum_smul_sub_le hs (fun x hx => (hg x hx).2) a fun x _ => le_rfl).trans_lt
      (mul_lt_of_le_div hs hM hsε)

end IsDiagonal

/-! ### Periodic points of a single operator -/

/-- The tent function of height `r` at `α`. -/
private noncomputable def tent (α r x : ℝ) : ℝ := max 0 (r - |x - α|)

private lemma tent_nonneg (α r x : ℝ) : 0 ≤ tent α r x := le_max_left _ _

private lemma tent_le {α r : ℝ} (hr : 0 < r) (x : ℝ) : tent α r x ≤ r :=
  max_le hr.le (by linarith [abs_nonneg (x - α)])

private lemma tent_eq_zero {α r x : ℝ} (h : r ≤ |x - α|) : tent α r x = 0 :=
  max_eq_left (by linarith)

private lemma abs_tent_sub_le (α r x y : ℝ) : |tent α r x - tent α r y| ≤ |x - y| := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_abs_sub_abs_le (y - α) (x - α)
  rwa [sub_sub_sub_cancel_right, abs_sub_comm y x, ← sub_sub_sub_cancel_left _ _ r] at h

/-- A tent function whose support in the compact set `K` avoids the solutions of `exp (i t x) = 1`
is, on `K`, a multiple of `exp (i t x) - 1` by a function with bound and Lipschitz constant `1`. -/
private lemma exists_tent_eq_mul {K : Set ℝ} (hK : IsCompact K) {α r t : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ K, |x - α| ≤ r → phase t x ≠ 1) :
    ∃ (M : ℂ) (ψ : ℝ → ℂ), (∀ x ∈ K, ‖ψ x‖ ≤ 1) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖ψ x - ψ y‖ ≤ |x - y|) ∧
      ∀ x ∈ K, (tent α r x : ℂ) = M * ((phase t x - 1) * ψ x) := by
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K, |x - α| ≤ r → m ≤ ‖phase t x - 1‖ := by
    have hK' : IsCompact (K ∩ {x | |x - α| ≤ r}) :=
      hK.inter_right (isClosed_le (by fun_prop) continuous_const)
    have hcont : ContinuousOn (fun x => ‖phase t x - 1‖) (K ∩ {x | |x - α| ≤ r}) := by
      unfold phase
      fun_prop
    rcases (K ∩ {x | |x - α| ≤ r}).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx hxr => (h0.subset ⟨hx, hxr⟩).elim⟩
    · obtain ⟨x, hx, hmin⟩ := hK'.exists_isMinOn h0 hcont
      exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (h x hx.1 hx.2)), fun y hy hyr => hmin ⟨hy, hyr⟩⟩
  let q (x : ℝ) : ℂ := tent α r x / (phase t x - 1)
  have hq0 {x : ℝ} (hx : r < |x - α|) : q x = 0 := by simp [q, tent_eq_zero hx.le]
  have hq {x : ℝ} (hx : x ∈ K) : ‖q x‖ ≤ tent α r x / m := by
    rcases le_or_gt |x - α| r with hxr | hxr
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _ _)]
      exact div_le_div_of_nonneg_left (tent_nonneg _ _ _) hm (hmK x hx hxr)
    · rw [hq0 hxr, norm_zero]
      exact div_nonneg (tent_nonneg _ _ _) hm.le
  -- the Lipschitz constant of `q` on `K`
  let L : ℝ := 1 / m + r * |t| / m ^ 2
  have hL : 0 ≤ L := by positivity
  have hout {x y : ℝ} (hx : x ∈ K) (hy : r < |y - α|) : ‖q x‖ ≤ L * |x - y| := by
    refine (hq hx).trans ?_
    have h1 := (le_abs_self _).trans (abs_tent_sub_le α r x y)
    rw [tent_eq_zero hy.le, sub_zero] at h1
    calc tent α r x / m ≤ |x - y| / m := div_le_div_of_nonneg_right h1 hm.le
      _ = 1 / m * |x - y| := by ring
      _ ≤ L * |x - y| :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖q x - q y‖ ≤ L * |x - y| := by
    intro x hx y hy
    rcases lt_or_ge r |y - α| with hyr | hyr
    · rw [hq0 hyr, sub_zero]
      exact hout hx hyr
    rcases lt_or_ge r |x - α| with hxr | hxr
    · rw [hq0 hxr, zero_sub, norm_neg, abs_sub_comm]
      exact hout hy hxr
    have hx0 := hmK x hx hxr
    have hy0 := hmK y hy hyr
    have hx1 : phase t x - 1 ≠ 0 := norm_pos_iff.1 (hm.trans_le hx0)
    have hy1 : phase t y - 1 ≠ 0 := norm_pos_iff.1 (hm.trans_le hy0)
    have hsplit : q x - q y = ((tent α r x - tent α r y : ℝ) : ℂ) / (phase t x - 1) +
        tent α r y * (phase t y - phase t x) / ((phase t x - 1) * (phase t y - 1)) := by
      simp only [q]
      push_cast
      field_simp
      ring
    rw [hsplit, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
      exact div_le_div₀ (abs_nonneg _) (abs_tent_sub_le _ _ _ _) hm hx0
    · rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _ _),
        div_mul_eq_mul_div, sq, mul_assoc r, abs_sub_comm x]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (tent_le hr y) (norm_phase_sub_le t y x) (norm_nonneg _) hr.le) (by positivity)
        (mul_le_mul hx0 hy0 hm.le (norm_nonneg _))
  have hrm : 0 < r / m := div_pos hr hm
  obtain ⟨M, hM, hrM, hLM⟩ : ∃ M > 0, r / m ≤ M ∧ L ≤ M :=
    ⟨r / m + L, by linarith, by linarith, by linarith⟩
  refine ⟨M, fun x => q x / M, fun x hx => ?_, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
    exact (hq hx).trans ((div_le_div_of_nonneg_right (tent_le hr x) hm.le).trans hrM)
  · rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_iff₀ hM,
      mul_comm]
    exact (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right hLM (abs_nonneg _))
  · rcases le_or_gt |x - α| r with hxr | hxr
    · have hx1 : phase t x - 1 ≠ 0 := sub_ne_zero.2 (h x hx hxr)
      have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
      simp only [q]
      field_simp
    · simp [hq0 hxr, tent_eq_zero hxr.le]

private lemma IsCZeroSemigroup.pow_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : NNReal → X →L[ℂ] X} (hT : IsCZeroSemigroup T) (t : NNReal) (n : ℕ) :
    T t ^ n = T (n * t) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, hT.map_zero]; rfl
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_one_mul, hT.map_add]; rfl

private theorem IsDiagonal.not_isChaoticOperator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : NNReal → X →L[ℂ] X} {D K : Set ℝ} {u : D → X} (hu : IsDiagonal T u)
    (hT : IsCZeroSemigroup T) (hD : IsFrequencySet D K) {t : NNReal} (ht : 0 < t) :
    ¬ IsChaoticOperator (T t) := by
  rintro ⟨-, hper⟩
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  obtain ⟨α, hα, r₀, hr₀, hgap⟩ := hD.exists_gap (2 * Real.pi / t)
  obtain ⟨r, hr, hr1, hrr₀⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ r₀ :=
    ⟨min 1 r₀, lt_min one_pos hr₀, min_le_left _ _, min_le_right _ _⟩
  -- the functional of a tent function at `α` vanishes at the periodic points of `T t`
  obtain ⟨l, hl⟩ := hu.exists_functional (fun x => tent α r x)
    (fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _ _)]
      exact (tent_le hr x).trans hr1)
    (fun x y => by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact abs_tent_sub_le α r x y)
  have hzero : {z | ∃ n ≥ 1, (T t ^ n) z = z} ⊆ {z | l z = 0} := by
    rintro z ⟨n, hn, hz⟩
    rw [hT.pow_eq] at hz
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨M, ψ, h1, h2, h3⟩ := exists_tent_eq_mul hD.isCompact (t := (n * t : NNReal)) hr
      fun x hx hxr he => by
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 he
        refine hgap x hx (hxr.trans hrr₀) (m / n) ?_
        have h4 : ((n * t : NNReal) : ℝ) * x = m * (2 * Real.pi) := by
          have h5 : Complex.I * (((n * t : NNReal) * x : ℝ) : ℂ) =
              Complex.I * ((m * (2 * Real.pi) : ℝ) : ℂ) := by
            rw [hm]
            push_cast
            ring
          exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h5
        push_cast at h4 ⊢
        field_simp
        linarith
    obtain ⟨l', hl'⟩ := hu.exists_functional (fun x => ψ x) (fun x => h1 x (hD.subset x.2))
      fun x y => h2 x (hD.subset x.2) y (hD.subset y.2)
    have hll' : l = M • (l'.comp (T (n * t)) - l') := by
      refine ContinuousLinearMap.ext_on hu.dense_span ?_
      rintro _ ⟨x, rfl⟩
      simp only [hl, h3 x (hD.subset x.2), smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        hu.map_apply, map_smul, hl', smul_eq_mul, sub_one_mul]
    change l z = 0
    simp [hll', hz]
  have hα0 : l (u ⟨α, hα⟩) = 0 :=
    closure_minimal hzero (isClosed_eq l.continuous continuous_const) (hper _)
  rw [hl, Complex.ofReal_eq_zero, tent, sub_self, abs_zero, sub_zero, max_eq_right hr.le] at hα0
  exact hr.ne' hα0

/--
Resolved false: Bayart and Bermúdez constructed a chaotic `C₀`-semigroup on a separable complex
Banach space that contains no chaotic operator `T_t`, `t > 0`. Source: A. Peris and J. A. Conejero,
Chaotic operators in C0-semigroups, open problem 5, in Mini-Workshop: Hypercyclicity and Linear
Chaos, Oberwolfach Reports 3 (2006), Report 37/2006, p. 2272, DOI 10.4171/OWR/2006/37; resolution:
F. Bayart and T. Bermúdez, Semigroups of chaotic operators, Bull. Lond. Math. Soc. 41 (2009), no. 5,
823-830, DOI 10.1112/blms/bdp055, Zbl 1182.47007; E. M. Mangino and A. Peris, Frequently hypercyclic
semigroups, Studia Math. 202 (2011), no. 3, 227-242, DOI 10.4064/sm202-3-2, Bayart-Bermúdez,
abstract: 'We prove the existence of chaotic semigroups of operators that do not contain any chaotic
operator. In particular, we obtain a chaotic operator T such that λT is not chaotic for some
unimodular complex number λ'; Mangino-Peris, p. 235 (before Proposition 2.6), with chaos defined on
p. 227 as hypercyclicity plus density of {x | ∃ t > 0, T_t x = x} on a separable Banach space: 'by
recent results of Bayart and Bermúdez [4], there are chaotic C0-semigroups (T_t)_{t≥0} such that no
single operator T_t is chaotic, and chaotic C0-semigroups (T_t)_{t≥0} containing non-chaotic
operators T_t0, t0 > 0, and at the same time chaotic T_t1 for some t1 > 0',
https://doi.org/10.1112/blms/bdp055.
-/
theorem chaoticSemigroupSomeOperatorChaotic_refuted :
    ¬ chaoticSemigroupSomeOperatorChaotic := by
  intro h
  obtain ⟨D, K, hD⟩ := exists_isFrequencySet
  obtain ⟨X, _, _, _, _, T, u, hT, hu⟩ := exists_isDiagonal hD.countable
  obtain ⟨t, ht, hchaos⟩ := h X T hT ⟨exists_dense_range T fun _ _ hU hU' hV hV' =>
    hu.exists_map_mem hD hU hU' hV hV', hu.dense_periodic hD⟩
  exact hu.not_isChaoticOperator hT hD ht hchaos

end MathlibExt.Analysis.ChaoticSemigroupOperatorsOWR1323Problem013Wanted
