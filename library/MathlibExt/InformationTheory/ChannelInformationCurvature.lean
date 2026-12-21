/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.InformationMeasures
import MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

open Finset
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)

private noncomputable abbrev paired {A B : Type*} (p : PMF A) (K : A → PMF B) :=
  p.bind fun a => (K a).map (Prod.mk a)

private lemma forgetLeft {A B : Type*} (p : PMF A) (K : A → PMF B) :
    (paired p K).map Prod.snd = p.bind K := by
  simp only [paired, PMF.map_bind, PMF.map_comp]; congr 1; funext a; exact PMF.map_id _

private lemma forgetRight {A B : Type*} (p : PMF A) (K : A → PMF B) :
    (paired p K).map Prod.fst = p := by
  simp only [paired, PMF.map_bind, PMF.map_comp]
  conv_rhs => rw [← PMF.bind_pure p]
  congr 1; funext a; exact PMF.map_const _ _

private lemma rowWeights {A B : Type*} [Fintype A] [Fintype B] (p : PMF A) (K : A → PMF B) :
    finiteMutualInformation (paired p K) = shannonEntropy (p.bind K) -
      ∑ a, (p a).toReal * shannonEntropy (K a) := by
  classical
  have h (a b) : paired p K (a,b) = p a * K a b := by
    simp only [paired, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq]
    rw [tsum_eq_single a]
    · simp
    · intro i hi; simp [Ne.symm hi]
  rw [finiteMutualInformation_eq, forgetLeft, forgetRight]
  suffices e : shannonEntropy (paired p K) = shannonEntropy p +
      ∑ a, (p a).toReal * shannonEntropy (K a) by linarith
  simp only [shannonEntropy, Fintype.sum_prod_type, h, ENNReal.toReal_mul, Real.negMulLog_mul,
    sum_add_distrib, ← sum_mul, ← mul_sum, sum_toReal_eq_one, one_mul, add_div,
    sum_div, mul_div_assoc]

private lemma bind_expect {A B : Type*} [Fintype A] [Fintype B] (p : PMF A) (K : A → PMF B)
    (u : B → ℝ) : ∑ b, ((p.bind K) b).toReal * u b =
      ∑ a, (p a).toReal * ∑ b, (K a b).toReal * u b := by
  simp only [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, sum_mul, mul_sum, mul_assoc]; rw [sum_comm]

/-- **Curvature of finite-channel mutual information.** For a fixed channel, mixing input
laws gives at least their average mutual information. For a fixed input law, mixing channels
row by row gives at most their average mutual information. The weights form an arbitrary
finite probability law and can vanish; information is measured in bits.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §5.1, Theorem 5.3, pp. 92–93, states concavity in the input law for a fixed
channel and convexity in the channel for a fixed input law. The statement and proof here, for
finite mixtures in bits, are this formalization’s own.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem channel_information_curvature {I X Y : Type*} [Fintype I] [Finite X] [Finite Y]
    (w : PMF I) (p : PMF X) (inputs : I → PMF X) (W : X → PMF Y) (V : I → X → PMF Y) :
    let info := fun (p : PMF X) (K : X → PMF Y) =>
      finiteMutualInformation (p.bind fun x => (K x).map (Prod.mk x))
    (∑ i, (w i).toReal * info (inputs i) W) ≤ info (w.bind inputs) W ∧
      info p (fun x => w.bind fun i => V i x) ≤ ∑ i, (w i).toReal * info p (V i) := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite Y
  change _ ≤ finiteMutualInformation (paired (w.bind inputs) W) ∧
    finiteMutualInformation (paired p _) ≤ _
  constructor
  · simp only [← show ∀ a K, paired a K = a.bind (fun x => (K x).map (Prod.mk x)) from
      fun (a : PMF X) (K : X → PMF Y) => rfl, rowWeights, mul_sub, sum_sub_distrib]
    rw [PMF.bind_bind, bind_expect]
    have h := finiteMutualInformation_nonneg (paired w fun i => (inputs i).bind W)
    rw [rowWeights] at h; linarith
  · let J := fun i => paired p (V i)
    let M := paired w J
    have hm : paired p (fun x => w.bind fun i => V i x) = w.bind J := by
      simp only [paired, PMF.map_bind, J]
      exact PMF.bind_comm _ _ _
    let G := fun i => (J i).map Prod.snd
    have hmap : M.map (fun t => (t.1, t.2.2)) = paired w G := by
      simp only [M, paired, PMF.map_bind, PMF.map_comp, G]; rfl
    have hi := finiteConditionalMutualInformation_nonneg M
    have hc := finiteMutualInformation_chain_rule M
    rw [hmap, rowWeights, rowWeights] at hc
    have hy : (w.bind J).map Prod.snd = w.bind G := PMF.map_bind _ _ _
    have hx : (w.bind J).map Prod.fst = p := by
      rw [PMF.map_bind]; simp only [J, forgetRight, PMF.bind_const]
    rw [hm, finiteMutualInformation_eq, hy, hx]
    change _ ≤ ∑ i, (w i).toReal * finiteMutualInformation (J i)
    simp only [finiteMutualInformation_eq, show ∀ i, (J i).map Prod.fst = p from
      fun i => forgetRight p (V i), ← show ∀ i, G i = (J i).map Prod.snd from fun _ => rfl,
      mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_toReal_eq_one, one_mul]
    linarith

end InformationTheory
