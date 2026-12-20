/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.Martingale.BipowerVariation
public import MathlibExt.Probability.RandomWalkTailMeasurability
import MathlibExt.Probability.Distributions.GaussianContrast
public import Mathlib.Order.PartialSups
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Algebra.Order.Group.PartialSups
import Mathlib.Algebra.Order.SuccPred.PartialSups
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# The Kac–Spitzer mean maximum identity

Periodically extend one finite word of increments. If its total is positive, the increase
in the maximum on adding the last point of a rotated window is the change between two
successive sliding maxima. The changes telescope over one period. For a nonpositive total
there is no increase. Neither calculation requires strict inequalities between partial sums.
-/

noncomputable section
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum)

namespace ProbabilityTheory.KacSpitzer
open MeasureTheory ProbabilityTheory Finset Set
open scoped ProbabilityTheory ENNReal NNReal Fin.NatCast

private abbrev s (x : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range j, x i
private abbrev M (x : ℕ → ℝ) (j : ℕ) := partialSups (s x) j
private abbrev lift {m : ℕ} (x : Fin (m + 1) → ℝ) (i : ℕ) := x (i : Fin (m + 1))
private abbrev gain {m : ℕ} (x : Fin (m + 1) → ℝ) := M (lift x) (m + 1) - M (lift x) m
private abbrev rot {m : ℕ} (x : Fin (m + 1) → ℝ) (r : Fin (m + 1)) (j : Fin (m + 1)) := x (j + r)

private lemma slide {m : ℕ} (x : Fin (m + 1) → ℝ) :
    ∑ r : Fin (m + 1), gain (rot x r) = max (s (lift x) (m + 1)) 0 := by
  let n := m + 1
  let T := s (lift x)
  let W (a k : ℕ) := partialSups (fun j : ℕ ↦ T (a + j)) k
  have hp (a : ℕ) : T (n + a) = T n + T a := by
    dsimp only [T, s]; rw [sum_range_add]; congr 1; apply sum_congr rfl; intro j _
    change x ((↑(m + 1 + j) : Fin (m + 1))) = x (j : Fin (m + 1))
    congr 1; ext; simp [Fin.val_natCast]
  have hr (a j : ℕ) : s (lift (rot x a)) j = T (a + j) - T a := by
    dsimp only [T, s]; rw [sum_range_add, add_sub_cancel_left]; apply sum_congr rfl; intro i _
    change x ((i : Fin (m + 1)) + a) = x (↑(a + i) : Fin (m + 1)); rw [Nat.cast_add, add_comm]
  have hM (a j : ℕ) : M (lift (rot x a)) j = W a j - T a := by
    have hf : s (lift (rot x a)) = fun i ↦ T (a + i) + -T a :=
      funext fun i ↦ (hr a i).trans (sub_eq_add_neg ..)
    rw [M, hf, partialSups_add_const]; rfl
  have hg (a : ℕ) : gain (rot x (a : Fin (m + 1))) = W a n - W a m := by
    dsimp only [gain]; rw [hM, hM]; ring
  have he : (∑ r : Fin (m + 1), gain (rot x r)) =
      ∑ a ∈ range (m + 1), gain (rot x (a : Fin (m + 1))) := by
    simpa using Fin.sum_univ_eq_sum_range (fun a ↦ gain (rot x (a : Fin (m + 1)))) (m + 1)
  rw [he]; simp_rw [hg]
  have last (a : ℕ) : W a n = max (W a m) (T (a + n)) := partialSups_succ _ _
  have first (a : ℕ) : W a n = max (T a) (W (a + 1) m) := by
    simpa only [W, n, Nat.bot_eq_zero, Nat.add_zero, Function.comp_def, Nat.add_right_comm a 1,
      Nat.add_assoc] using partialSups_add_one' (fun j ↦ T (a + j)) m
  by_cases ht : T n ≤ 0
  · rw [max_eq_right ht, Finset.sum_eq_zero]; intro a _
    have hle : T (a + n) ≤ W a m := by
      rw [Nat.add_comm a n, hp]; refine (add_le_of_nonpos_left ht).trans ?_
      simpa using le_partialSups_of_le (fun j ↦ T (a + j)) (Nat.zero_le m)
    rw [last, max_eq_left hle, sub_self]
  · have hW (a : ℕ) : W a n = W (a + 1) m := by
      rw [first, max_eq_right]; have hh := le_partialSups (fun j ↦ T (a + 1 + j)) m
      change T (a + 1 + m) ≤ W (a + 1) m at hh
      rw [show a + 1 + m = n + a by dsimp [n]; omega, hp] at hh
      exact (le_add_of_nonneg_left (le_of_not_ge ht)).trans hh
    simp_rw [hW]; rw [Finset.sum_range_sub (fun a ↦ W a m)]; change W n m - W 0 m = max (T n) 0
    rw [max_eq_left (le_of_not_ge ht)]; dsimp only [W]
    simp_rw [hp, zero_add]; rw [partialSups_const_add]; ring

private lemma lift_prefix (x : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m + 1) :
    s (lift (fun i : Fin (m + 1) ↦ x i.val)) j = s x j := by
  apply sum_congr rfl; intro i hi
  have h : i < m + 1 := (mem_range.1 hi).trans_le hj
  simp [lift, Fin.val_natCast, Nat.mod_eq_of_lt h]
private lemma max_prefix (x : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m + 1) :
    M (lift (fun i : Fin (m + 1) ↦ x i.val)) j = M x j := by
  simp only [M, partialSups_apply]; apply Finset.sup'_congr _ rfl; intro i hi
  exact lift_prefix x ((Finset.mem_Iic.1 hi).trans hj)
private lemma meas_gain (m : ℕ) : Measurable (@gain m) := by
  have h (j : ℕ) : Measurable (fun x : Fin (m + 1) → ℝ ↦ M (lift x) j) := by
    induction j with
    | zero => simp [M, s]
    | succ j ih =>
      have he (x : Fin (m + 1) → ℝ) : M (lift x) (j + 1) =
          max (M (lift x) j) (s (lift x) (j + 1)) := partialSups_succ _ _
      simp_rw [he]
      exact ih.sup (Finset.measurable_fun_sum (range (j + 1))
        fun i _ ↦ measurable_pi_apply (i : Fin (m + 1)))
  exact (h _).sub (h _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
private abbrev S (X : ℕ → Ω → ℝ) := randomWalkPartialSum X
private abbrev high (X : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) := M (fun i ↦ X i ω) j
private abbrev block (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (i : Fin (k + 1)) := X i.val ω

private lemma max_int (X : ℕ → Ω → ℝ) {k : ℕ} (hi : ∀ i < k, Integrable (X i) P) :
    Integrable (high X k) P := by
  induction k with
  | zero => have he : high X 0 = 0 := by funext ω; simp [high, M, s]
            rw [he]; exact integrable_zero ..
  | succ k ih =>
    have he : high X (k + 1) = high X k ⊔ S X (k + 1) := by funext ω; exact partialSups_succ _ _
    rw [he]
    exact (ih (fun i h ↦ hi i (by omega))).sup
      (integrable_finsetSum _ fun i hh ↦ hi i (mem_range.1 hh))

private lemma increment (X : ℕ → Ω → ℝ) (k : ℕ) (hi : ∀ i ≤ k, Integrable (X i) P)
    (hr : ∀ r : Fin (k + 1), IdentDistrib (fun ω ↦ rot (block X k ω) r) (block X k) P P) :
    (∫ ω, high X (k + 1) ω ∂P) - (∫ ω, high X k ω ∂P) =
      (∫ ω, max (S X (k + 1) ω) 0 ∂P) / (k + 1) := by
  let G (r : Fin (k + 1)) (ω : Ω) := gain (rot (block X k ω) r)
  have hg (ω : Ω) : gain (block X k ω) = high X (k + 1) ω - high X k ω := by
    dsimp only [gain, block, high]
    rw [max_prefix (fun i ↦ X i ω) (le_refl _),
      max_prefix (fun i ↦ X i ω) (Nat.le_succ _)]
  have he (r : Fin (k + 1)) : IdentDistrib (G r) (fun ω ↦ high X (k + 1) ω - high X k ω) P P := by
    simpa only [G, Function.comp_def, hg] using (hr r).comp (meas_gain k)
  have h₁ := max_int X (k := k + 1) (fun i hh ↦ hi i (by omega))
  have h₂ := max_int X (k := k) (fun i hh ↦ hi i (by omega))
  have hh (ω : Ω) : (∑ r, G r ω) = max (S X (k + 1) ω) 0 := by
    change _ = max (s (fun i ↦ X i ω) (k + 1)) 0
    rw [← lift_prefix (fun i ↦ X i ω) (m := k) (j := k + 1) le_rfl]
    exact slide (block X k ω)
  have heq := congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂P) (funext hh)
  rw [integral_finsetSum _ (fun i _ ↦ (he i).integrable_iff.2 (h₁.sub h₂))] at heq
  simp_rw [fun r ↦ (he r).integral_eq] at heq
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_succ, integral_sub h₁ h₂] at heq
  apply (eq_div_iff (by positivity)).2; linarith

/-- **Kac–Spitzer mean maximum identity.** Let the first $n$ real increments be integrable
and suppose every prefix has a law invariant under cyclic shifts of that prefix. The
expected maximum of $S_0,\ldots,S_n$, where $S_0=0$, is $\sum_{j=1}^n E[(S_j)^+]/j$.
Neither independence nor absence of ties is required. Without probability normalization the
same equality holds for integrals.

Sources:
- S. Mukeru and M. P. Mulaudzi, *The Kac–Spitzer Maximum Identity Under Prefix-Cyclic
  Exchangeability*, [abstract](https://doaj.org/article/098627a83f1a4d30b5bee8389a6dd75e),
  for integrable increments and cyclic invariance of each initial block.
- B. De Bruyne, S. N. Majumdar and G. Schehr, *Expected maximum of bridge random walks &
  Lévy flights*, [§1.1, (2)–(3), p. 3](https://arxiv.org/pdf/2105.09808v1#page=3),
  credit Kac (1954) and Spitzer (1956) for the free walk with symmetric continuous jumps.
  The unnormalized integral formulation is proved here. -/
public theorem _root_.ProbabilityTheory.kac_spitzer_mean_maximum (X : ℕ → Ω → ℝ) (n : ℕ)
    (hi : ∀ i < n, Integrable (X i) P)
    (hr : ∀ k < n, ∀ r : Fin (k + 1), IdentDistrib
      (fun ω (j : Fin (k + 1)) ↦ X (j + r).val ω) (fun ω (j : Fin (k + 1)) ↦ X j.val ω) P P) :
    (∫ ω, partialSups (fun k ↦ randomWalkPartialSum X k ω) n ∂P) =
      ∑ k ∈ range n, (∫ ω, max (randomWalkPartialSum X (k + 1) ω) 0 ∂P) / (k + 1) := by
  have he := sum_range_sub (fun k ↦ ∫ ω, high X k ω ∂P) n
  rw [sum_congr rfl (fun k hk ↦ increment X k
    (fun i hh ↦ hi i (by have := mem_range.1 hk; omega))
    (hr k (mem_range.1 hk)))] at he
  simpa only [high, M, S, randomWalkPartialSum, partialSups_zero, s, range_zero, sum_empty,
    integral_zero, sub_zero]
    using he.symm

section Bridge
variable [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hl : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P)
private abbrev prodLaw (μ : Measure ℝ) (j : ℕ) := Measure.pi (fun _ : Fin j ↦ μ)
private abbrev total {j : ℕ} (x : Fin j → ℝ) := ∑ i, x i
private lemma total_m (j : ℕ) : Measurable (@total j) :=
  measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
private abbrev law (X : ℕ → Ω → ℝ) (P : Measure Ω) (j : ℕ) := P.map (S X j)
private abbrev Y (X : ℕ → Ω → ℝ) (m t : ℕ) (r : Fin (m + 1)) (ω : Ω) :=
  (rot (block X m ω) r, fun j : Fin t ↦ X (m + 1 + j.val) ω)
private abbrev idx (m t : ℕ) (r : Fin (m + 1)) : Fin (m + 1) ⊕ Fin t → ℕ :=
  Sum.elim (fun i ↦ (i + r).val) (fun j ↦ m + 1 + j.val)
private lemma inj (m t : ℕ) (r : Fin (m + 1)) : Function.Injective (idx m t r) := by
  intro x y; cases x with
  | inl i => cases y with
    | inl j => intro h; congr 1; exact add_right_cancel (Fin.ext h : i + r = j + r)
    | inr j => intro h; change (i + r).val = m + 1 + j.val at h; have := (i + r).isLt; omega
  | inr i => cases y with
    | inl j => intro h; change m + 1 + i.val = (j + r).val at h; have := (j + r).isLt; omega
    | inr j => intro h; congr 1; exact Fin.ext (Nat.add_left_cancel h)

include hi hl in
omit [IsProbabilityMeasure P] in
private lemma joint (m t : ℕ) (r : Fin (m + 1)) :
    HasLaw (Y X m t r) ((prodLaw μ (m + 1)).prod (prodLaw μ t)) P := by
  have h := (hi.precomp (inj m t r)).hasLaw_pi fun i ↦ hl (idx m t r i)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin (m + 1) ⊕ Fin t ↦ μ)).hasLaw.comp h

omit [MeasurableSpace Ω] in
private lemma endpt (m t : ℕ) (r : Fin (m + 1)) (ω : Ω) :
    total (Y X m t r ω).1 + total (Y X m t r ω).2 = S X (m + 1 + t) ω := by
  have he : total (Y X m t r ω).1 = S X (m + 1) ω := by
    calc _ = ∑ i : Fin (m + 1), X i.val ω := Equiv.sum_comp (Equiv.addRight r) (fun i ↦ X i.val ω)
         _ = _ := Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) _
  rw [he]; change _ + (∑ j : Fin t, X (m + 1 + j.val) ω) = _
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ X (m + 1 + i) ω)]
  exact (sum_range_add (fun i ↦ X i ω) _ _).symm

include hi hl in
omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
private lemma total_law (j : ℕ) : HasLaw (@total j) (law X P j) (prodLaw μ j) := by
  have h := (hi.precomp Fin.val_injective).hasLaw_pi (fun i : Fin j ↦ hl i.val)
  refine ⟨(total_m _).aemeasurable, ?_⟩
  rw [← show P.map (fun ω (i : Fin j) ↦ X i.val ω) = prodLaw μ j from h.map_eq,
    AEMeasurable.map_map_of_aemeasurable (total_m _).aemeasurable h.aemeasurable]
  congr 1; funext ω; exact Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) _

include hi hl hm in
omit [IsProbabilityMeasure P] in
private lemma restricted (m t : ℕ) (A : Set ℝ) (hA : MeasurableSet A) (r : Fin (m + 1)) :
    let R := P.restrict (S X (m + 1 + t) ⁻¹' A)
    IdentDistrib (fun ω ↦ rot (block X m ω) r) (block X m) R R := by
  intro R
  have hmeas (r : Fin (m + 1)) : Measurable (fun ω ↦ rot (block X m ω) r) :=
    Measurable.of_eval fun j ↦ hm _
  have hmb : Measurable (block X m) := Measurable.of_eval fun j ↦ hm _
  refine ⟨(hmeas r).aemeasurable, hmb.aemeasurable, ?_⟩; ext B hB
  rw [Measure.map_apply (hmeas r) hB, Measure.map_apply hmb hB,
    Measure.restrict_apply ((hmeas r) hB), Measure.restrict_apply (hmb hB)]
  -- Rotating a prefix preserves its total and hence preserves the endpoint event.
  let E := {z : (Fin (m + 1) → ℝ) × (Fin t → ℝ) | z.1 ∈ B ∧ total z.1 + total z.2 ∈ A}
  have hE : MeasurableSet E := (hB.preimage measurable_fst).inter
    (hA.preimage (((total_m _).comp measurable_fst).add
      ((total_m _).comp measurable_snd)))
  have h := ((joint hl hi m t r).identDistrib (joint hl hi m t 0)).measure_mem_eq hE
  have hp (j : Fin (m + 1)) : Y X m t j ⁻¹' E =
      (fun ω ↦ rot (block X m ω) j) ⁻¹' B ∩ S X (m + 1 + t) ⁻¹' A := by
    ext ω; change (_ ∧ total (Y X m t j ω).1 + total (Y X m t j ω).2 ∈ A) ↔ _
    rw [endpt m t j ω]; rfl
  have hzero : (fun ω ↦ rot (block X m ω) 0) = block X m := by funext ω i; simp [rot]
  rw [hp, hp, hzero] at h; exact h

include hi hl hm in
private lemma split_integral (m t : ℕ) (A : Set ℝ) (hA : MeasurableSet A)
    (hx : Integrable (X 0) P) :
    (∫ ω in S X (m + 1 + t) ⁻¹' A, max (S X (m + 1) ω) 0 ∂P) =
      ∫ x, max x 0 * (law X P t).real ((fun y ↦ x + y) ⁻¹' A) ∂law X P (m + 1) := by
  let f (z : ℝ × ℝ) := Set.indicator {p : ℝ × ℝ | p.1 + p.2 ∈ A} (fun p ↦ max p.1 0) z
  have hE : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ A} :=
    hA.preimage (measurable_fst.add measurable_snd)
  have hf : Measurable f := (measurable_fst.sup measurable_const).indicator hE
  have hS (j : ℕ) : Measurable (S X j) := Finset.measurable_fun_sum _ fun i _ ↦ hm _
  have ha := (total_law (X := X) hl hi (m + 1)).measurePreserving (total_m _)
  have hb := (total_law (X := X) hl hi t).measurePreserving (total_m _)
  have h := ((ha.prod hb).hasLaw.comp (joint hl hi m t 0)).integral_comp hf.aestronglyMeasurable
  have he (ω : Ω) : f ((Prod.map total total) (Y X m t 0 ω)) =
      (S X (m + 1 + t) ⁻¹' A).indicator (fun ω ↦ max (S X (m + 1) ω) 0) ω := by
    classical
    have hp : Prod.map total total (Y X m t 0 ω) ∈ {z : ℝ × ℝ | z.1 + z.2 ∈ A} ↔
        S X (m + 1 + t) ω ∈ A := by
      change total (Y X m t 0 ω).1 + total (Y X m t 0 ω).2 ∈ A ↔ _; rw [endpt]
    by_cases hz : S X (m + 1 + t) ω ∈ A
    · dsimp only [f]; rw [Set.indicator_of_mem (hp.2 hz), Set.indicator_of_mem (show ω ∈ _ from hz)]
      congr 1; change (∑ i : Fin (m + 1), X (i + 0).val ω) = _
      simp only [add_zero]; exact Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) _
    · dsimp only [f]
      rw [Set.indicator_of_notMem (mt hp.1 hz), Set.indicator_of_notMem (show ω ∉ _ from hz)]
  change (∫ ω, f (Prod.map total total (Y X m t 0 ω)) ∂P) = _ at h
  simp_rw [he] at h; rw [integral_indicator ((hS _) hA)] at h; rw [h]
  have hsi : Integrable (S X (m + 1)) P :=
    integrable_finsetSum _ fun i _ ↦ ((hl i).identDistrib (hl 0)).integrable_iff.2 hx
  have hxi : Integrable (fun x : ℝ ↦ max x 0) (law X P (m + 1)) := by
    apply (integrable_map_measure (by fun_prop) (hS _).aemeasurable).2
    exact hsi.sup (integrable_const 0)
  have (j : ℕ) : IsProbabilityMeasure (law X P j) :=
    (Measure.isProbabilityMeasure_map_iff (hS j).aemeasurable).2 inferInstance
  rw [integral_prod _ ((hxi.comp_fst (law X P t)).indicator hE)]
  apply integral_congr_ae; filter_upwards with x
  change (∫ y, ((fun y ↦ x + y) ⁻¹' A).indicator (fun _ ↦ max x 0) y ∂law X P t) = _
  have hmA : MeasurableSet ((fun y : ℝ ↦ x + y) ⁻¹' A) :=
    hA.preimage (measurable_const.add measurable_id)
  rw [integral_indicator hmA, setIntegral_const, smul_eq_mul, mul_comm]

/-- **Endpoint-conditioned mean maximum of an i.i.d. walk.** Write $\nu_j$ for the law of
$S_j$, with $S_0=0$. For integrable real increments and a measurable endpoint set $A$ of
positive probability, the expected running maximum given $S_n\in A$ is
$\Pr(S_n\in A)^{-1}\sum_{j=1}^n j^{-1}\int x^+\nu_{n-j}(A-x)\,d\nu_j(x)$.
This includes conditioning on an endpoint atom, and does not condition on null events.

Source: B. De Bruyne, S. N. Majumdar and G. Schehr, *Expected maximum of bridge random walks
& Lévy flights*, [§2.1, (25)–(27), p. 10](https://arxiv.org/pdf/2105.09808v1#page=10), for a
the fixed-endpoint density identity and its specialization at zero for symmetric jumps.
The positive-probability event formula here also covers nonsymmetric laws and atoms. -/
public theorem _root_.ProbabilityTheory.iid_endpoint_mean_maximum (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hl : ∀ i, HasLaw (X i) μ P) (hi : iIndepFun X P) (hx : Integrable (X 0) P)
    (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    let T := randomWalkPartialSum X
    let ν (k : ℕ) := P.map (T k)
    let B := T n ⁻¹' A
    P B ≠ 0 → (∫ ω, partialSups (fun k ↦ T k ω) n ∂P[|B]) =
      (∑ k ∈ range n, (∫ x, max x 0 *
        (ν (n - (k + 1))).real ((fun y ↦ x + y) ⁻¹' A) ∂ν (k + 1)) / (k + 1))
        / P.real B := by
  intro T ν B hpos
  have hR (i) : Integrable (X i) (P.restrict B) :=
    (((hl i).identDistrib (hl 0)).integrable_iff.2 hx).integrableOn
  have h := kac_spitzer_mean_maximum (P := P.restrict B) X n (fun i _ ↦ hR i) (by
    intro k hk r; have he : k + 1 + (n - (k + 1)) = n := Nat.add_sub_of_le (by omega)
    simpa only [he] using restricted hm hl hi k (n - (k + 1)) A hA r)
  have he (k : ℕ) (hk : k ∈ range n) := split_integral hm hl hi k (n - (k + 1)) A hA hx
  unfold ProbabilityTheory.cond; rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, h]
  apply (eq_div_iff ((measureReal_ne_zero_iff).2 hpos)).2
  have hp : (P B).toReal ≠ 0 := (measureReal_ne_zero_iff).2 hpos
  rw [measureReal_def, mul_comm ((P B).toReal)⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  apply sum_congr rfl; intro k hk; congr 1; have ht := he k hk
  have hle : k + 1 ≤ n := mem_range.1 hk; rw [Nat.add_sub_of_le hle] at ht; exact ht

end Bridge

section Gaussian
open Real
variable {X : ℕ → Ω → ℝ}

private lemma normal_sum (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (w : ℕ → ℝ) (n : ℕ) : HasLaw (fun ω ↦ ∑ i ∈ range n, w i * X i ω)
      (gaussianReal 0 (∑ i ∈ range n, NNReal.mk (w i ^ 2) (sq_nonneg _))) P := by
  have hv := (hi.precomp Fin.val_injective).hasLaw_pi (fun i : Fin n ↦ hl i.val)
  have h := (hasLaw_affine_normal (fun i : Fin n ↦ w i.val) 0).comp hv
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ NNReal.mk (w i ^ 2) (sq_nonneg _)) n]
  apply h.congr; filter_upwards with ω
  simpa only [Function.comp_apply, zero_add] using
    (Fin.sum_univ_eq_sum_range (fun i ↦ w i * X i ω) n).symm

private lemma normal_pos (v : ℝ≥0) : (∫ x, max x 0 ∂gaussianReal 0 v) =
    √(v : ℝ) * √(2 / π) / 2 := by
  let G := gaussianReal 0 1
  have hs : HasLaw (fun x : ℝ ↦ √(v : ℝ) * x) (gaussianReal 0 v) G := by
    have hh := gaussianReal_const_mul (HasLaw.id (μ := G)) (√(v : ℝ))
    simp only [mul_zero, mul_one] at hh
    have he : NNReal.mk ((√(v : ℝ)) ^ 2) (sq_nonneg _) = v := NNReal.eq (Real.sq_sqrt v.coe_nonneg)
    rw [he] at hh; exact hh
  have hpos : (∫ x, max x 0 ∂G) = √(2 / π) / 2 := by
    have he (x : ℝ) : max x 0 = (|x| + x) / 2 := by
      simpa [div_eq_inv_mul, smul_eq_mul, add_comm] using sup_eq_half_smul_add_add_abs_sub' ℝ x 0
    simp_rw [he]
    rw [integral_div, integral_add, MathlibExt.Probability.Martingale.integral_abs_gaussianReal,
      integral_id_gaussianReal, add_zero]
    · exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)).abs
    · exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  rw [← hs.integral_comp (f := fun x : ℝ ↦ max x 0) (by fun_prop)]
  have he (x : ℝ) : max (√(v : ℝ) * x) 0 = √(v : ℝ) * max x 0 := by
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
  simp only [Function.comp_apply, he]; rw [integral_const_mul, hpos]; ring

/-- **Expected grid maximum of a tied-down Gaussian walk.** For independent standard normal
increments write $S_j$ for the partial sums. For $n>0$ the expected maximum of
$S_j-(j/n)S_n$ over $0\le j\le n$ is
$\frac12\sqrt{2/\pi}\,\sum_{j=1}^n\sqrt{j(n-j)/n}/j$.

Source: B. De Bruyne, S. N. Majumdar and G. Schehr, *Expected maximum of bridge random walks
& Lévy flights*, [§2.1, (25)–(27), p. 10](https://arxiv.org/pdf/2105.09808v1#page=10), for
the bridge weight in terms of the two transition densities. Their
[§3.1, (73), p. 19](https://arxiv.org/pdf/2105.09808v1#page=19) displays the Gaussian finite sum.
Here the standard-variance bridge is represented by the explicit contrasts $S_j-(j/n)S_n$. -/
public theorem _root_.ProbabilityTheory.gaussian_tied_down_mean_maximum (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (n : ℕ) (hn : 0 < n) :
    let T := randomWalkPartialSum X
    (∫ ω, partialSups (fun j : ℕ ↦ T j ω - j / n * T n ω) n ∂P) =
      ∑ i ∈ range n, (√(((i : ℝ) + 1) * (n - ((i : ℝ) + 1)) / n) * √(2 / π) / 2) / (i + 1) := by
  intro T
  let V (i : ℕ) (ω : Ω) := X i ω - T n ω / n
  have hV (i) : Integrable (V i) P := by
    have hx (j) : Integrable (X j) P :=
      (hl j).integrable ((memLp_id_gaussianReal 1).integrable (by simp))
    exact (hx i).sub ((integrable_finsetSum (range n) fun j _ ↦ hx j).div_const _)
  have hc (k) (hk : k < n) (r : Fin (k + 1)) : IdentDistrib
      (fun ω (i : Fin (k + 1)) ↦ V (i + r).val ω) (block V k) P P := by
    let t := n - (k + 1)
    let trans (z : (Fin (k + 1) → ℝ) × (Fin t → ℝ)) (i : Fin (k + 1)) :=
      z.1 i - (total z.1 + total z.2) / n
    have htrans : Measurable trans := Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).sub
        ((((total_m _).comp measurable_fst).add ((total_m _).comp measurable_snd)).div_const _)
    have hh := ((joint hl hi k t r).identDistrib (joint hl hi k t 0)).comp htrans
    have hlen : k + 1 + t = n := Nat.add_sub_of_le (by omega)
    have he (j : Fin (k + 1)) : trans ∘ Y X k t j = fun ω i ↦ V (i + j).val ω := by
      funext ω i; change X (i + j).val ω - (total (Y X k t j ω).1 + total (Y X k t j ω).2) / n = _
      rw [endpt, hlen]
    rw [he, he] at hh; simpa only [block, add_zero] using hh
  have hsum (j : ℕ) (ω : Ω) : S V j ω = T j ω - j / n * T n ω := by
    dsimp [S, V, T, randomWalkPartialSum]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have hh := kac_spitzer_mean_maximum V n (fun i _ ↦ hV i) hc
  change (∫ ω, partialSups (fun j ↦ S V j ω) n ∂P) =
    ∑ k ∈ range n, (∫ ω, max (S V (k + 1) ω) 0 ∂P) / (k + 1) at hh
  simp_rw [hsum] at hh; rw [hh]; apply sum_congr rfl; intro k hk
  let j := k + 1; let t := n - j
  have hj : j ≤ n := mem_range.1 hk
  have hlen : j + t = n := Nat.add_sub_of_le hj
  let w (i : ℕ) : ℝ := (if i < j then 1 else 0) - (j : ℝ) / n
  have he (ω : Ω) : (∑ i ∈ range n, w i * X i ω) = T j ω - j / n * T n ω := by
    dsimp only [w, T, randomWalkPartialSum]; simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum]; congr 1
    rw [← hlen, sum_range_add]
    have hleft (i : ℕ) (hh : i ∈ range j) : (if i < j then (1 : ℝ) else 0) * X i ω = X i ω := by
      simp [mem_range.1 hh]
    rw [sum_congr rfl hleft]; simp
  -- A centered prefix is a Gaussian contrast with two constant coefficient blocks.
  let v : ℝ≥0 := ∑ i ∈ range n, (NNReal.mk (w i ^ 2) (sq_nonneg _) : ℝ≥0)
  have hv : (v : ℝ) = j * (n - (j : ℝ)) / n := by
    have ht : (t : ℝ) = n - (j : ℝ) := by dsimp [t]; exact Nat.cast_sub hj
    simp only [v, NNReal.coe_sum, NNReal.coe_mk]; nth_rw 1 [← hlen]; rw [sum_range_add]
    have hleft : ∀ i ∈ range j, w i ^ 2 = (1 - (j : ℝ) / n) ^ 2 :=
      fun i h ↦ by simp [w, mem_range.1 h]
    have hright (i : ℕ) : w (j + i) ^ 2 = (-(j : ℝ) / n) ^ 2 := by simp [w, neg_div]
    rw [sum_congr rfl hleft]
    simp only [hright, sum_const, card_range, nsmul_eq_mul, ht]
    field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
  have hG : HasLaw (fun ω ↦ T j ω - j / n * T n ω) (gaussianReal 0 v) P :=
    (normal_sum hi hl w n).congr (ae_of_all _ fun ω ↦ (he ω).symm)
  have hpos := hG.integral_comp (f := fun x : ℝ ↦ max x 0) (by fun_prop)
  rw [normal_pos, hv] at hpos; dsimp only [Function.comp_apply, j, Nat.cast_succ] at hpos
  rw [hpos]; norm_cast

end Gaussian

end ProbabilityTheory.KacSpitzer
