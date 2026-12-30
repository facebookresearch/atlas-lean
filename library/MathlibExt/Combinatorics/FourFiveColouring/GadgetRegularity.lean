/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GadgetInfluence
import MathlibExt.Probability.Concentration.McDiarmidPi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Simultaneous concentration for the two gadget degree types

The copy experiments are a single product space shared by all roots. McDiarmid's inequality
and a union bound give one retention pattern controlling every graph-edge degree and every
retained-copy degree around their respective means.
-/

@[expose] public section

namespace FourFiveColouring

namespace MarkedTriangleDegrees

open Finset MeasureTheory ProbabilityTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset

/-- **Bounded differences for uniform Bernoulli cells.** Let a real statistic on finitely many
independent Boolean cells of common retention probability $r$ change by at most $c_o\geq0$ when
cell $o$ is altered. For $z\geq0$, the probability of absolute deviation at least $z$ from its
mean is at most $2\exp(-2z^2/\sum_o c_o^2)$, with the quotient taken as zero for zero denominator.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem abs_tail {E : Type*} [Fintype E] [DecidableEq E] (r : I) (f : (E → Bool) → ℝ)
    (c : E → NNReal) (h : ∀ ω o b, |f (Function.update ω o b) - f ω| ≤ c o) {z : ℝ} (hz : 0 ≤ z) :
    (randomSubsetLaw (fun _ : E => r)).real
      {ω | z ≤ |f ω - ∫ x, f x ∂randomSubsetLaw (fun _ => r)|} ≤
      2 * Real.exp (-2 * z ^ 2 / ∑ o, (c o : ℝ) ^ 2) := by
  classical
  let e := (Fintype.equivFin E).symm
  let M := MeasurableEquiv.piCongrLeft (fun _ : E => Bool) e
  let ν := fun _ : Fin (Fintype.card E) => bernoulliMeasure true false r
  let μ := randomSubsetLaw (fun _ : E => r)
  have hm : MeasurePreserving M (Measure.pi ν) μ := measurePreserving_piCongrLeft
    (fun _ : E => bernoulliMeasure true false r) e
  have form (ω j) : M ω j = ω (e.symm j) := by
    change (Equiv.piCongrLeft (fun _ : E => Bool) e) ω j = _
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have hc (ω o b) : |f (M (Function.update ω o b)) - f (M ω)| ≤ c (e o) := by
    have he : M (Function.update ω o b) = Function.update (M ω) (e o) b := by
      funext j
      by_cases hj : j = e o
      · subst j; simp [form]
      · have h' : e.symm j ≠ o := fun ha => hj (e.symm_apply_eq.mp ha)
        rw [form, Function.update_of_ne h', Function.update_of_ne hj, form]
    rw [he]
    exact h ..
  have hu := measureReal_sub_integral_ge_le_of_bounded_differences (μ := ν)
    (f := fun ω => f (M ω)) (c := fun o => c (e o)) (measurable_of_finite _) hc hz
  have hl := measureReal_integral_sub_ge_le_of_bounded_differences (μ := ν)
    (f := fun ω => f (M ω)) (c := fun o => c (e o)) (measurable_of_finite _) hc hz
  change μ.real {ω | z ≤ |f ω - ∫ x, f x ∂μ|} ≤ _
  rw [← hm.measureReal_preimage (Set.Finite.measurableSet (Set.toFinite _)).nullMeasurableSet]
  rw [hm.integral_comp M.measurableEmbedding f, e.sum_comp (fun o => (c o : ℝ) ^ 2)] at hu hl
  refine (measureReal_mono (s₂ := {ω | z ≤ f (M ω) - ∫ x, f x ∂μ} ∪
    {ω | z ≤ (∫ x, f x ∂μ) - f (M ω)}) ?_).trans ?_
  · intro ω hω
    change z ≤ |f (M ω) - ∫ x, f x ∂μ| at hω
    rw [le_abs] at hω
    rcases hω with hpos | hneg
    · exact Or.inl hpos
    · right
      change z ≤ (∫ x, f x ∂μ) - f (M ω)
      simpa only [neg_sub] using hneg
  · exact (measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq (two_mul _).symm)

private theorem budget_tail {E : Type*} [Fintype E] [DecidableEq E] (hne : Nonempty E)
    (r : I) (f : (E → Bool) → ℝ) {n : ℕ} (hn : 0 < n) (hE : Fintype.card E ≤ n ^ 2)
    (S : Finset E) (hS : S.card ≤ 2 * n)
    (h : ∀ ω o b, |f (Function.update ω o b) - f ω| ≤ (changeBudget n S o : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    (randomSubsetLaw (fun _ : E => r)).real
      {ω | z ≤ |f ω - ∫ x, f x ∂randomSubsetLaw (fun _ => r)|} ≤
      2 * Real.exp (-2 * z ^ 2 / (108 * (n : ℝ) ^ 5)) := by
  refine (abs_tail r f (changeBudget n S) h hz).trans ?_
  have hpos : 0 < ∑ o : E, (changeBudget n S o : ℝ) ^ 2 := by
    obtain ⟨o⟩ := hne
    apply sum_pos _ ⟨o, mem_univ _⟩
    intro p _
    unfold changeBudget
    split <;> push_cast <;> positivity
  gcongr 2 * Real.exp ?_
  apply (div_le_div_iff₀ hpos (by positivity)).mpr
  exact mul_le_mul_of_nonpos_left (sum_sq_budget hn hE S hS) (by nlinarith [sq_nonneg z])

/-- **Degree regularity about the two actual means.** Require every graph-edge degree to differ
from $3(n-2)k(k-1)r^5(1-r)$ by strictly less than $z$ and every retained copy degree to differ
from $5\binom{n-1}{2}(k-1)r^4(1-r)$ by strictly less than $z$. Integer counts of remaining choices
are truncated at zero.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def MeanRegular {n k : ℕ} (r : I) (z : ℝ) (ω : Fin n × Fin k → Bool) : Prop :=
  (∀ B : Finset (Fin n), B.card = 2 → |edgeDegree B ω -
    ((n - 2 : ℕ) : ℝ) * 3 * k * ((k - 1 : ℕ) : ℝ) * (r : ℝ) ^ 5 * (1 - r)| < z) ∧
  (∀ (x : Fin n) (i : Fin k), ω (x,i) = true → |copyDegree x i ω -
    5 * (((n - 1).choose 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * (r : ℝ) ^ 4 * (1 - r)| < z)

/-- **Simultaneous concentration for the two degree types.** For $0<k\leq n$, $r\in[0,1]$ and
$z\geq0$, under independent cell retention the probability of failure of regularity about the two
actual means at tolerance $z$ is at most $4n^2\exp(-2z^2/(108n^5))$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem degree_failure_le {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (r : I) {z : ℝ} (hz : 0 ≤ z) :
    (randomSubsetLaw (fun _ : Fin n × Fin k => r)).real {ω | ¬ MeanRegular r z ω} ≤
      4 * (n : ℝ) ^ 2 * Real.exp (-2 * z ^ 2 / (108 * (n : ℝ) ^ 5)) := by
  classical
  let E := Fin n × Fin k
  let R := ↥((univ : Finset (Fin n)).powersetCard 2) ⊕ E
  let μ := randomSubsetLaw (fun _ : E => r)
  let F : R → (E → Bool) → ℝ := Sum.elim (fun B => edgeDegree (V := Fin n) (C := Fin k) B.val)
    (fun o => copyProbe o.1 o.2)
  let bad (i : R) := {ω | z ≤ |F i ω - ∫ x, F i x ∂μ|}
  have hn := hk.trans_le hkn
  have hne : Nonempty E := ⟨⟨⟨0,hn⟩,⟨0,hk⟩⟩⟩
  have hE : Fintype.card E ≤ n ^ 2 := by
    simpa [E, sq] using Nat.mul_le_mul_left n hkn
  have hk' : Fintype.card (Fin k) ≤ Fintype.card (Fin n) := by simpa
  have htail (i : R) : μ.real (bad i) ≤ 2 * Real.exp (-2 * z ^ 2 / (108 * (n : ℝ) ^ 5)) := by
    rcases i with B | ⟨x,i⟩
    · have hB := (mem_powersetCard.mp B.2).2
      apply budget_tail hne r (edgeDegree B.val) hn hE (B.val ×ˢ univ) _ _ hz
      · change (B.val ×ˢ (univ : Finset (Fin k))).card ≤ 2 * n
        simpa [card_product, hB] using Nat.mul_le_mul_left 2 hkn
      · intro ω o b
        simpa only [Fintype.card_fin] using edge_budget B.val hB hk' o ω b
    · let S : Finset E := {x} ×ˢ univ ∪ univ ×ˢ {i}
      apply budget_tail hne r (copyProbe x i) hn hE S _ _ hz
      · have h := card_union_le (s := ({x} ×ˢ (univ : Finset (Fin k))))
          (t := ((univ : Finset (Fin n)) ×ˢ {i}))
        simp only [card_product, card_singleton, one_mul, mul_one, card_univ, Fintype.card_fin] at h
        exact h.trans (by omega)
      · intro ω o b
        simpa only [Fintype.card_fin] using copy_budget x i hk' o ω b
  have hR : Fintype.card R ≤ 2 * n ^ 2 := by
    calc
      _ = n.choose 2 + Fintype.card E := by
        simp only [R, Fintype.card_sum, Fintype.card_coe, card_powersetCard, card_univ,
          Fintype.card_fin]
      _ ≤ _ := by have hc := Nat.choose_le_pow n 2; omega
  have hunion : μ.real (⋃ i, bad i) ≤ 4 * (n : ℝ) ^ 2 * Real.exp (-2 * z ^ 2 / (108 *
    (n:ℝ) ^ 5)) := by
    refine (measureReal_iUnion_fintype_le bad).trans ((sum_le_sum fun i _ => htail i).trans ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul]
    have hR' : (Fintype.card R : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast hR
    have h := mul_le_mul_of_nonneg_right hR' (show 0 ≤ 2 * Real.exp (-2 * z ^ 2 / (108 *
      (n:ℝ) ^ 5)) by
      positivity)
    linarith only [h]
  refine (measureReal_mono (s₂ := ⋃ i, bad i) ?_).trans hunion
  intro ω hfail
  by_contra hω
  apply hfail
  have good (i : R) : |F i ω - ∫ x, F i x ∂μ| < z :=
    lt_of_not_ge fun hi => hω (Set.mem_iUnion.mpr ⟨i, hi⟩)
  constructor
  · intro B hB
    have h := good (.inl ⟨B, mem_powersetCard.mpr ⟨subset_univ _, hB⟩⟩)
    change |edgeDegree B ω - ∫ ξ, edgeDegree (C := Fin k) B ξ
      ∂randomSubsetLaw (fun _ => r)| < z at h
    rw [mean_edgeDegree B hB r] at h
    simpa only [Fintype.card_fin] using h
  · intro x i hi
    have h := good (.inr (x,i))
    change |copyProbe x i ω - ∫ ξ, copyProbe x i ξ ∂randomSubsetLaw (fun _ => r)| < z at h
    rw [mean_copyProbe x i r, copyProbe_eq_of_retained x i ω hi] at h
    simpa only [Fintype.card_fin] using h

end MarkedTriangleDegrees

end FourFiveColouring
