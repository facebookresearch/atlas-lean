/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Number of favourite sites of planar simple random walk (Erdős Problem 1166)

Erdős Problem 1166: for simple random walk `s₀, s₁, …` on `ℤ²` from the origin, let `f_k(x) = #{0 ≤
l ≤ k : s_l = x}` and let `F(k)` be the set of `x` maximizing `f_k`. Is `|⋃_{k ≤ n} F(k)| ≤ (log
n)^{O(1)}` almost surely, for all but finitely many `n`?
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.Probability.SimpleRandomWalkReturnSums

/-!
# Favourite sites of the planar simple random walk

This direct proof uses exponent `C = 5`, not the sharper estimates cited in the original
statement. Whenever the walker is at a favourite site there is a one-in-four chance of
returning two steps later, which forces the maximum to increase. Thus it suffices to control
visits at high local times. Counting earlier visits to the same site and applying the planar
return formula gives a geometric tail on the scale of the logarithm of the time horizon.
We finish by Borel–Cantelli on dyadic horizons.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #1166, https://www.erdosproblems.com/1166 (status
PROVED). UnsolvedMath record UM-30007207 (`EP-1166`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The walk is given by independent steps `X i`, each uniform on the four unit vectors, on an arbitrary
probability space (the statement quantifies over all such spaces), and `s_k = X 0 + ⋯ + X (k - 1)`.
`(log n)^{O(1)}` is read with a deterministic exponent `C`, the stronger reading. formal-conjectures
has no statement.
-/

open MeasureTheory ProbabilityTheory Filter

/-- The four unit steps of the lattice `ℤ × ℤ`. -/
def unitSteps : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

/-- Position after `k` steps, `s_k = X 0 + ⋯ + X (k - 1)` (so `s_0 = 0`). -/
def walkPosition (X : ℕ → ℤ × ℤ) (k : ℕ) : ℤ × ℤ := ∑ i ∈ Finset.range k, X i

/-- Local time `f_k(x)`: the number of `0 ≤ l ≤ k` with `s_l = x`. -/
def localTime (X : ℕ → ℤ × ℤ) (k : ℕ) (x : ℤ × ℤ) : ℕ :=
  ((Finset.range (k + 1)).filter fun l => walkPosition X l = x).card

/-- The favourite sites at time `k`: the sites of maximal local time. -/
def favouriteSites (X : ℕ → ℤ × ℤ) (k : ℕ) : Set (ℤ × ℤ) :=
  {x | ∀ y, localTime X k y ≤ localTime X k x}

/-- Erdős Problem 1166: there is `C` such that for simple random walk on `ℤ²` (independent steps,
each uniform on the four unit steps, on any probability space) almost surely, for all large `n`,
at most `(log n)^C` sites are favourite at some time `k ≤ n`. -/
def favouriteSitesPolylogarithmic : Prop :=
  ∃ C : ℝ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℤ × ℤ), (∀ i, Measurable (X i)) → iIndepFun X P →
      (∀ i, ∀ v ∈ unitSteps, P (X i ⁻¹' {v}) = 1 / 4) →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        ((⋃ k ∈ Finset.range (n + 1), favouriteSites (fun i => X i ω) k).ncard : ℝ) ≤
          Real.log n ^ C

end MathlibExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted

end

namespace MathlibExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted

open MeasureTheory ProbabilityTheory Filter Finset

private abbrev Site := ℤ × ℤ

private def level (w : ℕ → Site) (t : ℕ) := localTime w t (walkPosition w t)

private lemma time_mono (w : ℕ → Site) {i j : ℕ} (h : i ≤ j) (x : Site) :
    localTime w i x ≤ localTime w j x :=
  card_le_card (filter_subset_filter _ (range_mono (by omega)))

private lemma time_lt (w : ℕ → Site) {i j : ℕ} (h : i < j) :
    localTime w i (walkPosition w j) < level w j := by
  unfold level localTime
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono (by omega)), fun hsub ↦ ?_⟩
  have := hsub (show j ∈ (range (j + 1)).filter fun l ↦
    walkPosition w l = walkPosition w j by simp)
  exact (not_lt_of_ge h) (mem_range.mp (mem_filter.mp this).1)

variable {Ω : Type} {X : ℕ → Ω → Site}

private abbrev path (X : ℕ → Ω → Site) (ω : Ω) (t : ℕ) := X t ω

private def high (X : ℕ → Ω → Site) (m t : ℕ) : Set Ω := {ω | m ≤ level (path X ω) t}

private def leading (X : ℕ → Ω → Site) (t : ℕ) : Set Ω :=
  {ω | walkPosition (path X ω) t ∈ favouriteSites (path X ω) t}

private def back (X : ℕ → Ω → Site) (t d : ℕ) : Set Ω :=
  {ω | ∑ i ∈ range d, X (t + i) ω = 0}

private lemma mem_back {ω : Ω} (t d : ℕ) : ω ∈ back X t d ↔
    walkPosition (path X ω) (t + d) = walkPosition (path X ω) t := by
  simp [walkPosition, sum_range_add, path, back]

-- Events on disjoint finite blocks can be multiplied even on a noncanonical sample space.
private def uses (X : ℕ → Ω → Site) (s : Finset ℕ) (A : Set Ω) :=
  ∀ ω ν, (∀ i ∈ s, X i ω = X i ν) → (ω ∈ A ↔ ν ∈ A)

private lemma uses_prefix (t : ℕ) (f : (Site → ℕ) → Site → Prop) :
    uses X (range t) {ω | f (localTime (path X ω) t) (walkPosition (path X ω) t)} := by
  intro ω ν h
  have hp (k : ℕ) (hk : k ≤ t) : walkPosition (path X ω) k = walkPosition (path X ν) k :=
    sum_congr rfl fun i hi ↦ h i (range_mono hk hi)
  have hl : localTime (path X ω) t = localTime (path X ν) t := by
    funext x
    unfold localTime
    congr 1
    exact filter_congr fun i hi ↦ by rw [hp i (Nat.le_of_lt_succ (mem_range.mp hi))]
  simp only [Set.mem_ofPred_eq, hl, hp t le_rfl]

private lemma uses_high (m t : ℕ) : uses X (range t) (high X m t) :=
  uses_prefix t (fun l x ↦ m ≤ l x)

private lemma uses_leading (t : ℕ) : uses X (range t) (leading X t) :=
  uses_prefix t (fun l x ↦ ∀ y, l y ≤ l x)

private lemma uses_back (t d : ℕ) : uses X (Ico t (t + d)) (back X t d) := by
  intro ω ν h
  have he : (∑ i ∈ range d, X (t + i) ω) = ∑ i ∈ range d, X (t + i) ν := by
    refine sum_congr rfl fun i hi ↦ h _ (mem_Ico.mpr ⟨by omega, ?_⟩)
    exact Nat.add_lt_add_left (mem_range.mp hi) _
  simp only [back, Set.mem_ofPred_eq, he]

private lemma uses.preimage {s : Finset ℕ} {A : Set Ω} (ha : uses X s A) :
    ∃ B : Set (s → Site), A = (fun ω (i : s) ↦ X i ω) ⁻¹' B := by
  refine ⟨(fun ω (i : s) ↦ X i ω) '' A, Set.ext fun ω ↦ ⟨fun h ↦ ⟨ω, h, rfl⟩, ?_⟩⟩
  rintro ⟨ν, hν, he⟩
  exact (ha ν ω fun i hi ↦ congrFun he ⟨i, hi⟩).mp hν

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma uses.meas {s : Finset ℕ} {A : Set Ω} (ha : uses X s A)
    (hm : ∀ i, Measurable (X i)) : MeasurableSet A := by
  obtain ⟨B, rfl⟩ := ha.preimage
  exact MeasurableSet.of_discrete.preimage (Measurable.of_eval fun i ↦ hm i)

private lemma step_law (hm : ∀ i, Measurable (X i))
    (hu : ∀ i, ∀ v ∈ unitSteps, P (X i ⁻¹' {v}) = 1 / 4) (i : ℕ) :
    HasLaw (X i) (Measure.uniformOfFinset unitSteps) P := by
  have hc : #unitSteps = 4 := by decide
  have hs (v) (hv : v ∈ unitSteps) : P.map (X i) {v} = 1 / 4 := by
    rw [Measure.map_apply (hm i) (measurableSet_singleton _), hu i v hv]
  refine ⟨(hm i).aemeasurable, Measure.ext_of_singleton fun v ↦ ?_⟩
  rw [Measure.uniformOfFinset_apply_singleton, hc]
  split_ifs with hv
  · simp [hs v hv]
  have hfull : P.map (X i) unitSteps = 1 := by
    rw [← sum_measure_singleton, sum_congr rfl hs, sum_const, hc, nsmul_eq_mul]
    norm_num [one_div, ENNReal.mul_inv_cancel]
  refine measure_mono_null (t := (↑unitSteps : Set Site)ᶜ) (Set.singleton_subset_iff.mpr hv) ?_
  rw [prob_compl_eq_one_sub .of_discrete, hfull, tsub_self]

variable (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
  (hl : ∀ i, HasLaw (X i) (Measure.uniformOfFinset unitSteps) P)

section
omit [IsProbabilityMeasure P]

include hm hi in
private lemma uses.mul {t : ℕ} {A : Set Ω} (ha : uses X (range t) A) (d : ℕ) :
    P.real (A ∩ back X t d) = P.real A * P.real (back X t d) := by
  have hd : Disjoint (range t) (Ico t (t + d)) := by
    simp only [disjoint_left, mem_range, mem_Ico]; omega
  obtain ⟨B, hb⟩ := ha.preimage
  obtain ⟨C, hc⟩ := (uses_back (X := X) t d).preimage
  simp only [measureReal_def, hb, hc, (hi.indepFun_finset _ _ hd hm).measure_inter_preimage_eq_mul
    B C .of_discrete .of_discrete, ENNReal.toReal_mul]

private lemma central_bound (n : ℕ) :
    ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    have he : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply le_of_mul_le_mul_left _ (show 0 < ((n : ℝ) + 1) ^ 2 by positivity)
    rw [← mul_assoc, ← mul_pow, he, Nat.cast_succ, pow_succ (4 : ℝ)]
    have h : (2 * (2 * (n : ℝ) + 1)) ^ 2 * (n + 1 + 1) ≤ 16 * (n + 1) ^ 3 := by
      nlinarith
    linear_combination (n.centralBinom : ℝ) ^ 2 * h + 16 * ((n : ℝ) + 1) ^ 2 * ih

include hi hl in
private lemma back_even (t n : ℕ) : P.real (back X t (2 * n)) =
    ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 :=
  SimpleRandomWalk.plane_return_even (hi.precomp (add_right_injective t)) (fun i ↦ hl (t + i)) n

include hi hl in
private lemma back_bound (t d : ℕ) : P.real (back X t d) ≤ 2 / ((d : ℝ) + 1) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' d
  · rw [back_even hi hl]
    refine (central_bound n).trans ?_
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have he : P.real (back X t (2 * n + 1)) = 0 :=
      SimpleRandomWalk.plane_return_odd (hi.precomp (add_right_injective t))
        (fun i ↦ hl (t + i)) n
    rw [he]; positivity

end

-- First moments of finite event counts, used both for visits and for favourite sites.
open Classical in
private noncomputable def tally (A : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℝ :=
  #{i ∈ range N | ω ∈ A i}

private lemma tally_integral {A : ℕ → Set Ω} (ha : ∀ i, MeasurableSet (A i)) (N : ℕ) :
    Integrable (tally A N) P ∧ (∫ ω, tally A N ω ∂P) = ∑ i ∈ range N, P.real (A i) := by
  classical
  have e : tally A N = fun ω ↦ ∑ i ∈ range N, (A i).indicator (1 : Ω → ℝ) ω := by
    ext ω
    simp only [tally, Set.indicator_apply, Pi.one_apply, sum_boole]
  have hi (i : ℕ) (_ : i ∈ range N) : Integrable ((A i).indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (ha i)
  rw [e, integral_finsetSum _ hi]
  exact ⟨integrable_finsetSum _ hi, sum_congr rfl fun i _ ↦ integral_indicator_one (ha i)⟩

private lemma tally_bound {A : ℕ → Set Ω} (ha : ∀ i, MeasurableSet (A i)) (N : ℕ)
    (b : ℝ) {B : Set Ω} (h : ∀ ω ∈ B, b ≤ tally A N ω) (hb : 0 ≤ b) :
    b * P.real B ≤ ∑ i ∈ range N, P.real (A i) := by
  obtain ⟨hi, he⟩ := tally_integral (P := P) ha N
  rw [← he]
  apply (mul_le_mul_of_nonneg_left (measureReal_mono (show B ⊆ {ω | b ≤ tally A N ω}
    from fun ω hω ↦ h ω hω)) hb).trans
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ by
    change 0 ≤ tally A N ω
    unfold tally; positivity) hi b

-- At most m visits to the final site can have local time below m: their local times are
-- distinct. Each other visit at i contributes to the count with return lag t - i (possibly 0).
omit [MeasurableSpace Ω] in
private lemma many_visits {t m b : ℕ} {ω : Ω} (h : ω ∈ high X (m + b) t) :
    (b : ℝ) ≤ tally (fun i ↦ high X m i ∩ back X i (t - i)) (t + 1) ω := by
  let w := path X ω
  let V := (range (t + 1)).filter fun i ↦ walkPosition w i = walkPosition w t
  have hv : m + b ≤ #V := h
  have hsmall : #{i ∈ V | level w i < m} ≤ m := by
    refine le_trans ?_ (card_range m).le
    apply card_le_card_of_injOn (level w)
    · exact fun i hi ↦ mem_range.mpr (mem_filter.mp hi).2
    intro i hi j hj he
    have hi' := (mem_filter.mp (mem_filter.mp hi).1).2
    have hj' := (mem_filter.mp (mem_filter.mp hj).1).2
    have he' : localTime w i (walkPosition w t) = localTime w j (walkPosition w t) := by
      simpa only [level, hi', hj'] using he
    rcases lt_trichotomy i j with hij | hij | hij
    · have hlt := time_lt w hij
      rw [level, hj'] at hlt
      exact False.elim ((ne_of_lt hlt) he')
    · exact hij
    · have hlt := time_lt w hij
      rw [level, hi'] at hlt
      exact False.elim ((ne_of_lt hlt) he'.symm)
  have hs := card_filter_add_card_filter_not (s := V) (fun i ↦ level w i < m)
  have hlarge : b ≤ #{i ∈ V | ¬level w i < m} := by omega
  unfold tally
  apply Nat.cast_le.mpr
  refine hlarge.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi, hl⟩ := mem_filter.mp hi
  obtain ⟨hit, he⟩ := mem_filter.mp hi
  simp only [mem_filter, Set.mem_inter_iff]
  refine ⟨hit, le_of_not_gt hl, (mem_back i (t - i)).mpr ?_⟩
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hit))]
  exact he.symm

private lemma back_sum {t r : ℕ} (ht : t < 2 ^ r) :
    (∑ i ∈ range (t + 1), 2 / (((t - i : ℕ) : ℝ) + 1)) ≤ 2 * ((r : ℝ) + 1) := by
  have href := sum_range_reflect (fun d : ℕ ↦ 2 / ((d : ℝ) + 1)) (t + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [href]
  have he : (∑ i ∈ range (t + 1), 2 / ((i : ℝ) + 1)) = 2 * harmonic (t + 1) := by
    simp [harmonic, mul_sum, div_eq_mul_inv]
  rw [he]
  have hlog : Real.log (↑(t + 1 : ℕ)) ≤ Real.log ((2 : ℝ) ^ r) :=
    Real.log_le_log (by positivity) (by exact_mod_cast ht)
  rw [Real.log_pow] at hlog
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  nlinarith [harmonic_le_one_add_log (t + 1), Nat.cast_nonneg (α := ℝ) r]

-- At horizon 2^r the inductive upper bound halves every 4(r+1) visits.
include hm hi hl in
private lemma high_bound (r k t : ℕ) (ht : t < 2 ^ r) :
    P.real (high X (k * (4 * (r + 1))) t) ≤ (1 / 2 : ℝ) ^ k := by
  induction k generalizing t with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    let b := 4 * (r + 1)
    let A (i : ℕ) := high X (k * b) i ∩ back X i (t - i)
    have ha (i : ℕ) : MeasurableSet (A i) :=
      ((uses_high _ _).meas hm).inter ((uses_back _ _).meas hm)
    have h := tally_bound (P := P) ha (t + 1) (b : ℝ) (B := high X (k * b + b) t)
      (fun _ hω ↦ many_visits hω) (by positivity)
    have hs : (∑ i ∈ range (t + 1), P.real (A i)) ≤ (1 / 2 : ℝ) ^ k * (2 * (r + 1)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (back_sum ht)
        (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity))
      rw [mul_sum]
      refine sum_le_sum fun i hi' ↦ ?_
      have hit := Nat.le_of_lt_succ (mem_range.mp hi')
      unfold A
      rw [uses.mul hm hi (uses_high _ _)]
      exact mul_le_mul (ih i (lt_of_le_of_lt hit ht)) (back_bound hi hl _ _)
        measureReal_nonneg (by positivity)
    rw [Nat.succ_mul, pow_succ]
    apply le_of_mul_le_mul_left _ (show 0 < (b : ℝ) by unfold b; positivity)
    exact h.trans (hs.trans (le_of_eq (by unfold b; push_cast; ring)))

-- A two-step return when leading raises the maximum. At any fixed level there can
-- therefore be at most one such success of each parity.
omit [MeasurableSpace Ω] in
private lemma count_successes (m N : ℕ) (ω : Ω) :
    tally (fun i ↦ (leading X i \ high X m i) ∩ back X i 2) N ω ≤ 2 * (m : ℝ) := by
  classical
  let w := path X ω
  let S := (range N).filter fun i ↦ ω ∈ (leading X i \ high X m i) ∩ back X i 2
  have hlt {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hij : i + 2 ≤ j) : level w i < level w j := by
    have hb : walkPosition w (i + 2) = walkPosition w i :=
      (mem_back i 2).mp (mem_filter.mp hi).2.2
    have h := time_lt w (show i < i + 2 by omega)
    rw [level, hb] at h
    exact h.trans_le ((time_mono w hij _).trans ((mem_filter.mp hj).2.1.1 _))
  have hc : #S ≤ #(range 2 ×ˢ range m) := by
    apply card_le_card_of_injOn (fun i ↦ (i % 2, level w i))
    · intro i hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt i (by decide : 0 < 2)),
        mem_range.mpr (lt_of_not_ge (mem_filter.mp hi).2.1.2)⟩
    intro i hi j hj he
    obtain ⟨hp, heq⟩ := Prod.mk.inj he
    have h₁ : ¬i + 2 ≤ j := fun h ↦ (hlt hi hj h).ne heq
    have h₂ : ¬j + 2 ≤ i := fun h ↦ (hlt hj hi h).ne heq.symm
    omega
  rw [card_product, card_range, card_range] at hc
  have ht : tally (fun i ↦ (leading X i \ high X m i) ∩ back X i 2) N ω = (#S : ℝ) := by
    simp only [tally, S]
  rw [ht]
  exact_mod_cast hc

include hm hi hl in
private lemma leading_sum (r : ℕ) :
    (∑ i ∈ range (2 ^ r), P.real (leading X i)) ≤ 33 * ((r : ℝ) + 1) ^ 2 := by
  let m := r * (4 * (r + 1))
  let A (i : ℕ) := leading X i \ high X m i
  let B (i : ℕ) := A i ∩ back X i 2
  have ha (i : ℕ) : uses X (range i) (A i) := by
    intro ω ν h
    exact and_congr (uses_leading i ω ν h) (not_congr (uses_high m i ω ν h))
  have hb (i : ℕ) : MeasurableSet (B i) := ((ha i).meas hm).inter ((uses_back _ _).meas hm)
  obtain ⟨hint, he⟩ := tally_integral (P := P) hb (2 ^ r)
  have hs : (∑ i ∈ range (2 ^ r), P.real (B i)) ≤ 2 * (m : ℝ) := by
    rw [← he]
    exact (integral_mono hint (integrable_const (2 * (m : ℝ)))
      (fun ω ↦ count_successes m _ ω)).trans_eq (by simp)
  calc
    _ ≤ ∑ i ∈ range (2 ^ r), (4 * P.real (B i) + (1 / 2 : ℝ) ^ r) := by
      refine sum_le_sum fun i hi' ↦ ?_
      have hsub : leading X i ⊆ A i ∪ high X m i := Set.subset_sdiff_union _ _
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_
        (high_bound hm hi hl r r i (mem_range.mp hi'))))
      have hret : P.real (back X i 2) = 1 / 4 := by
        have h := back_even hi hl i 1
        norm_num [Nat.centralBinom, Nat.choose] at h ⊢
        exact h
      unfold B
      rw [uses.mul hm hi (ha i), hret]
      linarith
    _ = 4 * (∑ i ∈ range (2 ^ r), P.real (B i)) + 1 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_pow]
      norm_num
    _ ≤ _ := by unfold m at hs; push_cast at hs; nlinarith

-- A site which is favourite at time k was already favourite at its last visit by k.
omit [MeasurableSpace Ω] in
private lemma union_le_tally {n N : ℕ} (hn : n < N) (ω : Ω) :
    ((⋃ k ∈ range (n + 1), favouriteSites (path X ω) k).ncard : ℝ) ≤ tally (leading X) N ω := by
  classical
  let w := path X ω
  let S := (range N).filter fun i ↦ ω ∈ leading X i
  have hsub : (⋃ k ∈ range (n + 1), favouriteSites w k) ⊆ ↑(S.image (walkPosition w)) := by
    intro x hx
    obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp hx
    have hk' := mem_range.mp hk
    let V := (range (k + 1)).filter fun i ↦ walkPosition w i = x
    have hpos : 0 < localTime w k (walkPosition w k) :=
      card_pos.mpr ⟨k, mem_filter.mpr ⟨by simp, rfl⟩⟩
    have hv : V.Nonempty := card_pos.mp (lt_of_lt_of_le hpos (hx _))
    let j := V.max' hv
    have hj : j ∈ V := max'_mem _ hv
    obtain ⟨hjk, he⟩ := mem_filter.mp hj
    have hjk' := Nat.le_of_lt_succ (mem_range.mp hjk)
    have heq : localTime w k x ≤ localTime w j x := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_max' V i hi)),
        (mem_filter.mp hi).2⟩
    refine mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩
    change walkPosition w j ∈ favouriteSites w j
    rw [he]
    exact fun y ↦ (time_mono w hjk' y).trans ((hx y).trans heq)
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset] at hcard
  exact Nat.cast_le.mpr (hcard.trans card_image_le)

include hm hi hl in
private lemma dyadic_bound : ∀ᵐ ω ∂P, ∀ᶠ r : ℕ in atTop,
    tally (leading X) (2 ^ r) ω ≤ 33 * ((r : ℝ) + 1) ^ 4 := by
  let bad (r : ℕ) := {ω | 33 * ((r : ℝ) + 1) ^ 4 ≤ tally (leading X) (2 ^ r) ω}
  have hsum : Summable (fun r ↦ P.real (bad r)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun r ↦ ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    have h := (tally_bound (P := P) (fun i ↦ (uses_leading i).meas hm) (2 ^ r)
      (33 * ((r : ℝ) + 1) ^ 4) (B := bad r) (fun _ hω ↦ hω) (by positivity)).trans
        (leading_sum hm hi hl r)
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < 33 * ((r : ℝ) + 1) ^ 4 by positivity)
    exact h.trans_eq (by field_simp)
  have ht : (∑' r, P (bad r)) ≠ ⊤ := by
    simpa only [ofReal_measureReal (measure_ne_top P _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem ht] with ω hω
  exact hω.mono fun r hr ↦ le_of_not_ge hr

private lemma compare_log {n : ℕ} (hn : 0 < n) (hlog : 8448 ≤ Real.log n) :
    33 * (((Nat.log 2 n + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ Real.log n ^ (5 : ℕ) := by
  have h : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  rw [Real.log_pow] at h
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hl : ((Nat.log 2 n + 1 : ℕ) : ℝ) + 1 ≤ 4 * Real.log n := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  calc
    _ ≤ 33 * (4 * Real.log n) ^ 4 := by gcongr
    _ = 8448 * Real.log n ^ 4 := by ring
    _ ≤ Real.log n * Real.log n ^ 4 := by gcongr
    _ = _ := by ring

/--
Resolved true: erdosproblems.com/1166 derives `|⋃_{k ≤ n} F(k)| ≪ (log n)²` almost surely from two
theorems: almost surely `|F(n)| ≤ 3` for all large `n` (Hao, Li, Okada and Zheng, Theorem 1.1: in
dimension `2`, `limsup_n |F(n)| = 3` almost surely) and the maximal local time `T_n = max_x f_n(x)`
is almost surely `≪ (log n)²` (Erdős and Taylor; Dembo, Peres, Rosen and Zeitouni: `T_n / (log n)² →
1/π`). While `T_k` stays at a level, favourite sites only accumulate, so each level adds at most `3`
sites once `|F(k)| ≤ 3`; hence `|⋃_{k ≤ n} F(k)| ≤ R + 3 T_n` with `R` almost surely finite, below
`(log n)³` for large `n`. Source: T. F. Bloom, Erdős Problems, Problem #1166,
https://www.erdosproblems.com/1166 (status PROVED); resolution: C. Hao, X. Li, I. Okada and Y.
Zheng, Favorite sites for simple random walk in two and more dimensions, arXiv:2409.00995 (2024); P.
Erdős and S. J. Taylor, Some problems concerning the structure of random walk paths, Acta Math.
Acad. Sci. Hungar. 11 (1960), 137-162; A. Dembo, Y. Peres, J. Rosen and O. Zeitouni, Thick points
for planar Brownian motion and the Erdős-Taylor conjecture on random walk, Acta Math. 186 (2001),
239-270, Hao-Li-Okada-Zheng, Theorem 1.1: in d = 2, a.s. limsup_n |F(n)| = 3; Erdős-Taylor
(sharpened by Dembo-Peres-Rosen-Zeitouni to lim T_n / (log n)² = 1/π a.s.): the maximal local time
T_n is a.s. ≪ (log n)²; erdosproblems.com/1166 combines them into |⋃_{k ≤ n} F(k)| ≪ (log n)² a.s.,
https://arxiv.org/abs/2409.00995.
-/
public theorem favouriteSitesPolylogarithmic_holds : favouriteSitesPolylogarithmic := by
  refine ⟨((5 : ℕ) : ℝ), ?_⟩
  intro Ω _ P _ X hm hi hu
  filter_upwards [dyadic_bound hm hi (step_law hm hu)] with ω hω
  obtain ⟨r, hr⟩ := eventually_atTop.mp hω
  filter_upwards [eventually_ge_atTop (2 ^ r : ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 8448)] with n hn hlog
  have hle : r ≤ Nat.log 2 n := (Nat.log_pow (by decide : 1 < 2) r) ▸ Nat.log_mono_right hn
  rw [Real.rpow_natCast]
  exact (union_le_tally (X := X) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) ω).trans
    ((hr (Nat.log 2 n + 1) (by omega)).trans (compare_log (lt_of_lt_of_le (by positivity) hn) hlog))

end MathlibExt.Probability.RandomWalkFavouriteSitesErdosProblem1166Wanted
