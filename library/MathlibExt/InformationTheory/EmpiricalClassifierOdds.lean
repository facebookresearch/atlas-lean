/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open MeasureTheory ProbabilityTheory Filter Real Finset
open scoped Topology

/-- **Empirical cross-entropy odds recover a likelihood ratio.**
Fix an observed symbol $x$ and draw identically distributed labeled observations with pairwise
independence across draws. The symbol space has measurable singletons and decidable equality;
labels are bits. Suppose the probabilities of $(x,1)$ and $(x,0)$ are $p/2$ and $q/2$ with
$p,q>0$, as in balanced sampling from two classes. Almost surely, eventually both labels
occur at $x$ for measurable draws on a probability space. Empirical logarithmic loss there
has a unique minimizer, the observed positive fraction $h_n$, and $(1-h_n)/h_n$ tends to $q/p$.
Loss is divided by sample size,
which does not affect its minimizer; predictions are taken in the open unit interval.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.11, displayed classifier-odds limit, p. 331, for
i.i.d. samples and a single positive-mass observation cell; the version under pairwise
independence is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_classifier_odds {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → X × Bool) (zm : ∀ i, Measurable (Z i))
    (ind : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ)
    (ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) (x : X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (cell : ∀ b : Bool, μ.real {ω | Z 0 ω = (x, b)} = (if b then p else q) / 2) :
    let F := fun b (n : ℕ) ω => (∑ i ∈ range n, if Z i ω = (x, b) then (1 : ℝ) else 0) / n
    let fit := fun n ω => F true n ω / (F true n ω + F false n ω)
    let loss := fun n ω u => -(F true n ω * log u + F false n ω * log (1 - u))
    ∀ᵐ ω ∂μ, Tendsto (fun n => (1 - fit n ω) / fit n ω) atTop (𝓝 (q / p)) ∧
      ∀ᶠ n in atTop, fit n ω ∈ Set.Ioo 0 1 ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        loss n ω (fit n ω) ≤ loss n ω u ∧ (loss n ω u = loss n ω (fit n ω) ↔ u = fit n ω) := by
  intro F fit loss
  let f := fun (b : Bool) (z : X × Bool) => if z=(x,b) then (1:ℝ) else 0
  have meas b : Measurable (f b) :=
    Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  have law b : ∀ᵐ ω ∂μ, Tendsto (fun n => F b n ω) atTop (𝓝 ((if b then p else q)/2)) := by
    have am := (ident 0).aemeasurable_fst
    have m := (meas b).comp_aemeasurable am
    have integ : Integrable (f b ∘ Z 0) μ :=
      Integrable.mono' (integrable_const 1) m.aestronglyMeasurable
      (ae_of_all _ fun ω => by dsimp [Function.comp,f]; split <;> norm_num)
    have iid := strong_law_ae_real (μ := μ) (fun i => f b ∘ Z i) integ
      (fun i j hij => (ind i j hij).comp (meas b) (meas b)) (fun i => (ident i).comp (meas b))
    have eq : (∫ ω, (f b ∘ Z 0) ω ∂μ)=μ.real {ω | Z 0 ω=(x,b)} := by
      let A := {ω | Z 0 ω=(x,b)}
      have hm : MeasurableSet A := (zm 0) (measurableSet_singleton (x,b))
      have he : f b ∘ Z 0=A.indicator (fun _ => (1:ℝ)) := by
        funext ω; by_cases e : Z 0 ω=(x,b) <;> simp [f,A,Set.indicator,e]
      rw [he,integral_indicator_const 1 hm]; simp [A]
    rwa [eq,cell] at iid
  filter_upwards [law true,law false] with ω h1 h0
  simp only [↓reduceIte,Bool.false_eq_true] at h1 h0
  have pp := h1.eventually_const_lt (show 0<p/2 by positivity)
  have qq := h0.eventually_const_lt (show 0<q/2 by positivity)
  have odds n (h : 0<F true n ω) (g : 0<F false n ω) :
      (1-fit n ω)/fit n ω=F false n ω/F true n ω := by
    dsimp [fit]
    field_simp [h.ne',(add_pos h g).ne']
    ring
  constructor
  · have lim := h0.div h1 (by positivity)
    rw [show q/2/(p/2)=q/p by ring] at lim
    apply lim.congr'
    filter_upwards [pp,qq] with n hn hn' using (odds n hn hn').symm
  · filter_upwards [pp,qq] with n a b
    let A := F true n ω; let B := F false n ω; let u := fit n ω
    have den : 0<A+B := add_pos a b
    have up : 0<u := div_pos a den
    have uc : 1-u=B/(A+B) := by dsimp [u,fit,A,B]; field_simp [(add_pos a b).ne']; ring
    have ub : 0<1-u := uc ▸ div_pos b den
    refine ⟨⟨up,by linarith⟩,?_⟩; intro v hv
    have v0 := hv.1; have vb := sub_pos.mpr hv.2
    have tang (w t : ℝ) (h : 0<w) (g : 0<t) : log w-log t ≤ (w-t)/t := by
      have hh := log_le_sub_one_of_pos (div_pos h g)
      rw [log_div h.ne' g.ne'] at hh
      convert hh using 1
      field_simp
    have hA := mul_le_mul_of_nonneg_left (tang v u v0 up) a.le
    have hB := mul_le_mul_of_nonneg_left (tang (1-v) (1-u) vb ub) b.le
    have vals : A/u=A+B ∧ B/(1-u)=A+B := by
      rw [uc]
      dsimp [u,fit,A,B]
      constructor <;> field_simp [a.ne',b.ne']
    have cancel : A*((v-u)/u)+B*((1-v-(1-u))/(1-u))=0 := by
      calc _ = (v-u)*(A/u)+(1-v-(1-u))*(B/(1-u)) := by ring
           _ = _ := by rw [vals.1,vals.2]; ring
    change -(A*log u+B*log (1-u)) ≤ -(A*log v+B*log (1-v)) ∧ _
    refine ⟨by linarith,?_⟩; constructor
    · intro eq
      by_contra ne
      have hh := log_lt_sub_one_of_pos (div_pos v0 up)
        (fun h => ne ((div_eq_one_iff_eq up.ne').mp h))
      rw [log_div v0.ne' up.ne'] at hh
      have st := mul_lt_mul_of_pos_left hh a
      change -(A*log v+B*log (1-v)) = -(A*log u+B*log (1-u)) at eq
      have rep : v/u-1=(v-u)/u := by field_simp
      rw [rep] at st; linarith
    · rintro rfl; rfl

end InformationTheory
