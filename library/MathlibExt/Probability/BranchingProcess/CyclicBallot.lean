/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.TotalProgeny
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import Mathlib.Tactic

/-!
# The cyclic ballot theorem and rerooting of first-passage bridges

On the endpoint event, exactly $k$ offsets, counted with multiplicity, give first passage.
The joint law keeps the offset as well as the rotated word: this distinguishes different
roots even on periodic words. No independence of the entries is assumed.
-/

noncomputable section
namespace MathlibExt.Probability.GaltonWatson.CyclicBallot

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal ProbabilityTheory

variable {n k : ℕ} [NeZero n]
private abbrev W (n : ℕ) := Fin n → ℕ
private abbrev rot (r : Fin n) (x : W n) := rotate x r.val
private abbrev good (k n : ℕ) := {x : W n | IsFirstPassage k n x}
private abbrev endpoint (k : ℕ) (A : Set (W n)) := {x ∈ A | (∑ i, x i) + k = n}
private abbrev roots (k : ℕ) (x : W n) := {r : Fin n | IsFirstPassage k n (rot r x)}
private abbrev unif (n : ℕ) := uniformOn (Set.univ : Set (Fin n))

omit [NeZero n] in
private lemma rot_apply (r i : Fin n) (x : W n) : rot r x i = x (i + r) := rfl
private lemma rot_add (r j : Fin n) (x : W n) : rot r (rot j x) = rot (r + j) x := by
  funext i; simp only [rot_apply, add_assoc]
private lemma rot_zero (x : W n) : rot 0 x = x := by funext i; simp [rot_apply]
omit [NeZero n] in
private lemma rot_comp (r j : ℕ) (x : W n) : rotate (rotate x r) j = rotate x (r + j) := by
  funext i; unfold rotate; congr 1; ext; simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm j r]
private lemma rot_inv (r : Fin n) (x y : W n) : rot r x = y ↔ x = rot (-r) y := by
  constructor
  · rintro rfl; simp [rot_add, rot_zero]
  · rintro rfl; simp [rot_add, rot_zero]

variable (μ : Measure (W n)) (A : Set (W n))
private lemma invariant (h : μ.map (fun x ↦ rotate x 1) = μ) (r : ℕ) :
    MeasurePreserving (fun x ↦ rotate x r) μ μ := by
  refine ⟨measurable_of_countable _, ?_⟩; induction r with
  | zero =>
    have he : (fun x : W n ↦ rotate x 0) = id := funext (rot_zero (n := n))
    rw [he, Measure.map_id]
  | succ r ih =>
    have he : (fun x : W n ↦ rotate x (r + 1)) = (fun x ↦ rotate x 1) ∘ (fun x ↦ rotate x r) :=
      funext fun x ↦ (rot_comp r 1 x).symm
    rw [he,← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), ih, h]

private lemma ainv (ha : ∀ x, rotate x 1 ∈ A ↔ x ∈ A) (r : ℕ) (x : W n) :
    rotate x r ∈ A ↔ x ∈ A := by
  induction r with
  | zero => change rot 0 x ∈ A ↔ _; rw [rot_zero]
  | succ r ih => rw [← rot_comp, ha, ih]

private lemma einv (ha : ∀ x, rotate x 1 ∈ A ↔ x ∈ A) (r : Fin n) (x : W n) :
    rot r x ∈ endpoint k A ↔ x ∈ endpoint k A := by
  change (_ ∧ _) ↔ (_ ∧ _); rw [ainv A ha]
  have he : (∑ i : Fin n, x (i + r)) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight r) x
  simpa only [rot_apply] using (show (x ∈ A ∧ (∑ i, x (i + r)) + k = n) ↔ _ by rw [he])

omit [NeZero n] in
private lemma count (hk : 0 < k) (x : W n) (hx : (∑ i, x i) + k = n) :
    ((Finset.univ.filter fun r : Fin n ↦ IsFirstPassage k n (rot r x)).card) = k := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range
    (fun r ↦ if IsFirstPassage k n (rotate x r) then 1 else 0), ← Finset.card_filter]
  exact card_filter_isFirstPassage_rotate hk x hx

private lemma mass [IsProbabilityMeasure μ] (hk : 0 < k) (h : μ.map (fun x ↦ rotate x 1) = μ)
    (ha : ∀ x, rotate x 1 ∈ A ↔ x ∈ A) :
    (n : ℝ) * μ.real (endpoint k A ∩ good k n) = k * μ.real (endpoint k A) := by
  classical
  let E := endpoint k A
  let H := E ∩ good k n
  let f (r : Fin n) (x : W n) := H.indicator (fun _ ↦ (1 : ℝ)) (rot r x)
  have he (x : W n) : (∑ r, f r x) = E.indicator (fun _ ↦ (k : ℝ)) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]; simp only [f, Set.indicator_apply]
      have hr (r : Fin n) : rot r x ∈ H ↔ IsFirstPassage k n (rot r x) :=
        and_iff_right ((einv A ha r x).2 hx)
      simp only [hr, Finset.sum_boole, count hk x hx.2]
    · rw [Set.indicator_of_notMem hx]; apply Finset.sum_eq_zero; intro r _
      have hout : rot r x ∉ H := fun hr ↦ hx ((einv A ha r x).1 hr.1)
      exact Set.indicator_of_notMem hout _
  have hfi r : Integrable (f r) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by dsimp [f, Set.indicator]; split <;> norm_num)
  have hmean (r : Fin n) : (∫ x, f r x ∂μ) = μ.real H := by
    have hh := (invariant μ h r.val).hasLaw.integral_comp (f := H.indicator (fun _ ↦ (1 : ℝ)))
      (measurable_of_countable _).aestronglyMeasurable
    exact hh.trans (integral_indicator_one H.to_countable.measurableSet)
  have hh : (∫ x, ∑ r, f r x ∂μ) = μ.real E * k := by
    simp_rw [he]; rw [integral_indicator E.to_countable.measurableSet, setIntegral_const]; rfl
  rw [integral_finsetSum _ fun r _ ↦ hfi r] at hh
  simpa only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm (μ.real E)] using hh

/-- **The cyclic ballot theorem with invariant conditioning.** An $n$-step walk with
cyclically exchangeable integer increments $x_i-1\ge-1$ ends at $-k$. Even after imposing
any rotation-invariant event, the conditional probability of first reaching $-k$ on the last step
is $k/n$, provided $k>0$ and the conditioning event has positive probability.

Source: J. Pitman, *Enumerations of trees and forests related to branching processes and
random walks*, [§5, Theorem 7, (29), p. 14](https://statistics.berkeley.edu/sites/default/files/tech-reports/482.pdf#page=14),
attributed there to Takács. -/
public theorem _root_.MathlibExt.Probability.GaltonWatson.cyclic_ballot_conditional
    {n k : ℕ} [NeZero n] (hk : 0 < k) (μ : Measure (Fin n → ℕ)) [IsProbabilityMeasure μ]
    (hμ : μ.map (fun x ↦ rotate x 1) = μ) (A : Set (Fin n → ℕ)) (hA : ∀ x, rotate x 1 ∈ A ↔ x ∈ A)
    (hp : μ {x ∈ A | (∑ i, x i) + k = n} ≠ 0) :
    (μ[|{x ∈ A | (∑ i, x i) + k = n}]).real {x | IsFirstPassage k n x} = (k : ℝ) / n := by
  let E := endpoint k A
  have h := mass μ A hk hμ hA
  have hpos := ENNReal.toReal_pos hp (measure_ne_top μ E)
  rw [measureReal_def, cond_apply E.to_countable.measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ.real E)⁻¹ * μ.real (E ∩ good k n) = _
  field_simp [show μ.real E ≠ 0 from hpos.ne', show (n : ℝ) ≠ 0 by exact_mod_cast NeZero.ne n]
  linarith

private lemma atom_rot (hμ : μ.map (fun x ↦ rotate x 1) = μ) (x : W n) (r : Fin n) :
    μ {rot r x} = μ {x} := by
  have h := (invariant μ hμ r.val).map_eq
  have he : rot r ⁻¹' {rot r x} = {x} := by
    ext y; change rot r y = rot r x ↔ y = x
    rw [rot_inv, rot_add, neg_add_cancel, rot_zero]
  calc μ {rot r x} = (μ.map (rot r)) {rot r x} := by rw [show μ.map (rot r) = μ from h]
       _ = μ {x} := by
         rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), he]

private lemma cond_atom {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (P : Measure α) (S : Set α) (x : α) [Decidable (x ∈ S)] :
    (P[|S]) {x} = if x ∈ S then (P S)⁻¹ * P {x} else 0 := by
  classical
  rw [cond_apply S.to_countable.measurableSet]; by_cases hx : x ∈ S
  · rw [ite_eq_left hx, inter_eq_right.2 (singleton_subset_iff.2 hx)]
  · rw [ite_eq_right hx, Set.inter_singleton_eq_empty.2 hx, measure_empty, mul_zero]

omit [NeZero n] in
private lemma roots_atom (hk : 0 < k) (x : W n) (hx : (∑ i, x i) + k = n) (r : Fin n) :
    uniformOn (roots k x) {r} = if IsFirstPassage k n (rot r x) then (k : ℝ≥0∞)⁻¹ else 0 := by
  classical
  let s := Finset.univ.filter fun j : Fin n ↦ IsFirstPassage k n (rot j x)
  have he : roots k x = (s : Set (Fin n)) := by ext j; simp [s, roots]
  rw [he, ← Finset.coe_singleton, uniformOn_apply_finset, show s.card = k from count hk x hx]
  by_cases hr : IsFirstPassage k n (rot r x) <;> simp [s, hr]

private abbrev marked (x : W n) (r : Fin n) := (rot r x, -r)
private abbrev markLaw (k : ℕ) (x : W n) := (uniformOn (roots k x)).map (marked x)

private lemma mark_atom (x y : W n) (j : Fin n) :
    markLaw k x {(y, j)} = if x = rot j y then uniformOn (roots k x) {-j} else 0 := by
  classical
  rw [markLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  by_cases h : x = rot j y
  · rw [ite_eq_left h]; congr 1; ext r
    change (rot r x,-r) = (y, j) ↔ r = -j
    constructor
    · intro he; have hj := congrArg Prod.snd he; change -r = j at hj; exact neg_eq_iff_eq_neg.1 hj
    · rintro rfl; simp [h, rot_add, rot_zero]
  · rw [ite_eq_right h]; suffices (marked x ⁻¹' {(y, j)}) = ∅ by rw [this, measure_empty]
    apply Set.eq_empty_iff_forall_notMem.2; intro r he
    change (rot r x,-r) = (y, j) at he
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he; exact h (h₂ ▸ (rot_inv r x y).1 h₁)

private lemma bind_atom (P : Measure (W n)) (k : ℕ) (y : W n) (j : Fin n) :
    (P.bind (markLaw k)) {(y, j)} = uniformOn (roots k (rot j y)) {-j} * P {rot j y} := by
  classical
  rw [Measure.bind_apply (measurableSet_singleton _) (measurable_of_countable _).aemeasurable]
  have he : (fun x : W n ↦ markLaw k x {(y, j)}) = ({rot j y} : Set (W n)).indicator
      (fun _ ↦ uniformOn (roots k (rot j y)) {-j}) := by
    ext x; rw [mark_atom]; by_cases h : x = rot j y <;> simp [h]
  rw [he, lintegral_indicator (measurableSet_singleton _), lintegral_singleton]

private lemma mark_law [IsProbabilityMeasure μ] (hk : 0 < k) (hμ : μ.map (fun x ↦ rotate x 1) = μ)
    (ha : ∀ x, rotate x 1 ∈ A ↔ x ∈ A) (hp : μ (endpoint k A) ≠ 0) :
    (μ[|endpoint k A]).bind (markLaw k) = (μ[|endpoint k A ∩ good k n]).prod (unif n) := by
  classical
  let E := endpoint k A
  let H := E ∩ good k n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hmass : (n : ℝ) * μ.real H = k * μ.real E := mass μ A hk hμ ha
  have hE : 0 < μ.real E := ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hH : 0 < μ.real H := by
    by_contra! hh; linarith [mul_pos hk0 hE, mul_nonpos_of_nonneg_of_nonpos hn0.le hh]
  have hHo : μ H ≠ 0 := fun hh ↦ by simp [measureReal_def, hh] at hH
  -- The endpoint and first-passage normalizers differ by the ballot factor.
  have hnorm : (k : ℝ≥0∞)⁻¹ * (μ E)⁻¹ = (μ H)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
    have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne n
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hk') (ENNReal.inv_ne_top.2 hp))
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hHo) (ENNReal.inv_ne_top.2 hn'))).1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    change (k : ℝ)⁻¹ * (μ.real E)⁻¹ = (μ.real H)⁻¹ * (n : ℝ)⁻¹; field_simp; linarith
  -- A marked result (y,j) has only one possible input word: the j-th rotation of y.
  apply Measure.ext_of_singleton; rintro ⟨y, j⟩
  rw [bind_atom, ← singleton_prod_singleton, Measure.prod_prod, uniformOn_univ,
    Measure.count_singleton, Fintype.card_fin, one_div]
  change _ * (μ[|E]) {rot j y} = (μ[|H]) {y} * _
  simp only [cond_atom, atom_rot μ hμ y j]
  by_cases hy : y ∈ E
  · have hr : rot j y ∈ E := (einv A ha j y).2 hy
    have hroot := roots_atom hk (rot j y) hr.2 (-j)
    simp only [rot_add, neg_add_cancel, rot_zero] at hroot
    rw [ite_eq_left hr, hroot]; by_cases hg : IsFirstPassage k n y
    · have hhy : y ∈ H := ⟨hy, hg⟩; rw [ite_eq_left hg, ite_eq_left hhy]
      calc _ = ((k : ℝ≥0∞)⁻¹ * (μ E)⁻¹) * μ {y} := by ac_rfl
           _ = _ := by rw [hnorm]; simp only [mul_comm, mul_left_comm]
    · have hhy : y ∉ H := fun h ↦ hg h.2; simp [hg, hhy]
  · have hr : rot j y ∉ E := fun h ↦ hy ((einv A ha j y).1 h)
    have hhy : y ∉ H := fun h ↦ hy h.1; simp [hr, hhy]

/-- **Marked rerooting of a cyclically exchangeable first-passage bridge.** Condition an
$n$-step downward skip-free walk on endpoint $-k$ and a rotation-invariant event, with $k>0$
and positive conditioning probability. Choose uniformly an offset giving first passage at
$n$. The resulting word has the first-passage conditional law, and its inverse offset is
uniform on all $n$ positions, independently of that word. Conversely, shifting a word of the
first-passage law at an independent uniform position recovers the endpoint-conditioned law.
Offsets are positions, not distinct rotated words.

Sources:
- J. Pitman, *Enumerations of trees and forests related to branching processes and random
  walks*, [§5, Theorem 7 and Lemma 8, pp. 14–15](https://statistics.berkeley.edu/sites/default/files/tech-reports/482.pdf#page=14),
  for the invariant-event ballot law and the number of admissible offsets.
- S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations
  and condensation*, [Lemma 16.1, p. 70](https://arxiv.org/pdf/1112.0510#page=70),
  for the tree-degree/allocation coupling and its uniform inverse shift. The marked law
  for $k$ roots and an arbitrary cyclically exchangeable input is not stated there and is
  proved here. -/
public theorem _root_.MathlibExt.Probability.GaltonWatson.cyclic_firstPassage_rerooting
    {n k : ℕ} [NeZero n] (hk : 0 < k) (μ : Measure (Fin n → ℕ)) [IsProbabilityMeasure μ]
    (hμ : μ.map (fun x ↦ rotate x 1) = μ) (A : Set (Fin n → ℕ)) (hA : ∀ x, rotate x 1 ∈ A ↔ x ∈ A)
    (hp : μ {x ∈ A | (∑ i, x i) + k = n} ≠ 0) :
    let E := {x ∈ A | (∑ i, x i) + k = n}
    let H := E ∩ {x | IsFirstPassage k n x}
    let U := uniformOn (Set.univ : Set (Fin n))
    let M (x : Fin n → ℕ) := (uniformOn {r : Fin n | IsFirstPassage k n (rotate x r.val)}).map
      (fun r ↦ (rotate x r.val, -r))
    (μ[|E]).bind M = (μ[|H]).prod U ∧
      ((μ[|H]).prod U).map (fun p ↦ rotate p.1 p.2.val) = μ[|E] := by
  intro E H U M
  have h := mark_law μ A hk hμ hA hp
  change (μ[|E]).bind M = (μ[|H]).prod U at h
  refine ⟨h, ?_⟩
  let back (p : W n × Fin n) := rot p.2 p.1
  change ((μ[|H]).prod U).map back = _
  rw [← h, Measure.map_bind (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable]
  apply Eq.trans (Measure.bind_congr_right ?_) Measure.bind_dirac
  filter_upwards [ae_cond_mem (μ := μ) E.to_countable.measurableSet] with x hx
  have hcard := count hk x hx.2
  obtain ⟨r, hr⟩ := Finset.card_pos.1 (hcard.trans_gt hk)
  have : IsProbabilityMeasure (uniformOn (roots k x)) :=
    isProbabilityMeasure_uniformOn (roots k x).toFinite
    ⟨r, (Finset.mem_filter.1 hr).2⟩
  change ((uniformOn (roots k x)).map (marked x)).map back = Measure.dirac x
  have he : back ∘ marked (n := n) x = fun _ ↦ x := funext fun j ↦ by
    change rot (-j) (rot j x) = x; rw [rot_add, neg_add_cancel, rot_zero]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    he, Measure.map_const, measure_univ, one_smul]

private abbrev hist {b : ℕ} (x : Fin n → Fin b) (j : Fin b) :=
  (Finset.univ.filter fun i ↦ x i = j).card

omit [NeZero n] in
private lemma card_profile {b : ℕ} [NeZero b] (m : Fin b → ℕ) (hm : ∑ j, m j = n) :
    (Finset.univ.filter fun x : Fin n → Fin b ↦ hist x = m).card =
      Nat.multinomial Finset.univ m := by
  classical
  let ν := uniformOn (Set.univ : Set (Fin b))
  let P := Measure.pi (fun _ : Fin n ↦ ν)
  have hν (j : Fin b) : ν.real {j} = (b : ℝ)⁻¹ := by
    rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
      ENNReal.toReal_div]; simp
  have hi : iIndepFun (fun i : Fin n ↦ (Function.eval i : (Fin n → Fin b) → Fin b)) P :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  -- Uniform independent letters give the profile size by the multinomial mass formula.
  have hh := hi.hasLaw_fin_histogram fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ ν) i).hasLaw
  have h := hh.measureReal_eq (p := (· = m)) (measurableSet_singleton _)
  let S := Finset.univ.filter fun x : Fin n → Fin b ↦ hist x = m
  have hP : P = uniformOn (Set.univ : Set (Fin n → Fin b)) := by
    simpa [P, ν] using (uniformOn_pi (ι := Fin n) (f := fun _ ↦ (Set.univ : Set (Fin b)))).symm
  change P.real {x | hist x = m} = _ at h
  have he : {x : Fin n → Fin b | hist x = m} = (S : Set (Fin n → Fin b)) := by ext x; simp [S]
  rw [he, hP, measureReal_def, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
  have hν' (j : Fin b) : (ν {j}).toReal = (b : ℝ)⁻¹ := hν j
  simp only [measureReal_def, Set.ofPred_eq_eq_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    multinomial_apply, multinomialReal, hm, ite_true, hν', Finset.prod_pow_eq_pow_sum,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  rw [ENNReal.toReal_ofReal (by positivity), inv_pow,← div_eq_mul_inv] at h
  have hb : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  change S.card = _; exact_mod_cast (div_left_inj₀ (pow_ne_zero _ hb)).1 h

/-- **First-passage words with prescribed offspring counts.** Fix a positive alphabet size
$b$, $n>0$, and multiplicities $m_j$ for $0\le j<b$ with $\sum m_j=n$ and
$k+\sum jm_j=n$, where $k>0$. The number of words with these counts whose exploration queue
started at $k$ first empties at its last step is $\frac{k}{n}\binom{n}{m_0,\dots,m_{b-1}}$.

Source: J. Pitman, *Enumerations of trees and forests related to branching processes and
random walks*, [§5, (30)–(31), p. 15](https://statistics.berkeley.edu/sites/default/files/tech-reports/482.pdf#page=15),
for words of fixed type with increments bounded below by $-1$. -/
public theorem _root_.MathlibExt.Probability.GaltonWatson.card_firstPassage_profile
    {b n k : ℕ} [NeZero b] [NeZero n] (hk : 0 < k) (m : Fin b → ℕ)
    (hm : ∑ j, m j = n) (he : (∑ j, j.val * m j) + k = n) :
    n * (Finset.univ.filter fun x : Fin n → Fin b ↦
      (∀ j, (Finset.univ.filter fun i ↦ x i = j).card = m j) ∧
        IsFirstPassage k n (fun i ↦ (x i).val)).card = k * Nat.multinomial Finset.univ m := by
  classical
  let S := Finset.univ.filter fun x : Fin n → Fin b ↦ hist x = m
  let g (x : Fin n → Fin b) := if IsFirstPassage k n (fun i ↦ (x i).val) then 1 else 0
  have endpt (x) (hx : x ∈ S) : (∑ i, (x i).val) + k = n := by
    have h := Finset.sum_fiberwise' Finset.univ x Fin.val
    have hxm := (Finset.mem_filter.1 hx).2
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    change (∑ j, hist x j * j.val) = _ at h
    rw [hxm] at h; rw [← h]; convert he using 2
    apply Finset.sum_congr rfl; intro j _; exact mul_comm ..
  let shift (r : Fin n) := Equiv.arrowCongr (Equiv.addRight r).symm (Equiv.refl (Fin b))
  have happ (r : Fin n) (x : Fin n → Fin b) (i : Fin n) : shift r x i = x (i + r) := rfl
  have hhist (r : Fin n) (x : Fin n → Fin b) : hist (shift r x) = hist x := by
    funext j; simp only [hist, Finset.card_filter, happ]
    exact Equiv.sum_comp (Equiv.addRight r) (fun i ↦ if x i = j then (1 : ℕ) else 0)
  have hrot (x : Fin n → Fin b) (hx : x ∈ S) : (∑ r, g (shift r x)) = k := by
    have hf (r : Fin n) : (fun i ↦ ((shift r x) i).val) = rot r (fun i ↦ (x i).val) := by
      funext i; rw [happ, rot_apply]
    simp only [g, hf,← Finset.card_filter]; exact count hk _ (endpt x hx)
  have heq : (Finset.univ.filter fun x : Fin n → Fin b ↦
      (∀ j, (Finset.univ.filter fun i ↦ x i = j).card = m j) ∧
        IsFirstPassage k n (fun i ↦ (x i).val)) =
      S.filter (fun x ↦ IsFirstPassage k n (fun i ↦ (x i).val)) := by
    ext x; simp [S, funext_iff, hist]
  rw [heq, ← card_profile m hm, Finset.card_filter]; change n * ∑ x ∈ S, g x = k * S.card
  calc n * ∑ x ∈ S, g x = ∑ r : Fin n, ∑ x ∈ S, g (shift r x) := by
         have eqr (r : Fin n) : (∑ x ∈ S, g (shift r x)) = ∑ x ∈ S, g x :=
           Finset.sum_equiv (shift r) (fun x ↦ by simp [S, hhist]) (fun _ _ ↦ rfl)
         simp [eqr]
       _ = _ := by
         rw [Finset.sum_comm]
         simp only [Finset.sum_congr rfl hrot, Finset.sum_const, nsmul_eq_mul]; exact mul_comm ..

end MathlibExt.Probability.GaltonWatson.CyclicBallot
