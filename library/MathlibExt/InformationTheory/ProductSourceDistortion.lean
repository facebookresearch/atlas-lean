/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.MutualInformation
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset
open scoped NNReal

private lemma marginals {A B : Type*} (p : PMF A) (q : PMF B) :
    (prodJoint p q).map Prod.fst = p ∧ (prodJoint p q).map Prod.snd = q := by
  constructor
  · simp only [prodJoint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change (p.bind fun a => q.map (Function.const B a))=p
    simp only [PMF.map_const, PMF.bind_pure]
  · simp only [prodJoint, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
    exact PMF.map_id _

private lemma prodH {A B : Type*} [Fintype A] [Fintype B] (p : PMF A) (q : PMF B) :
    shannonEntropy (prodJoint p q) = shannonEntropy p + shannonEntropy q := by
  have h := mutualInfo_prodJoint p q
  rw [mutualInfo_eq_finiteMutualInformation, finiteMutualInformation_eq,
    (marginals _ _).1,(marginals _ _).2,mul_eq_zero] at h
  rcases h with h|h; · linarith
  exact ((Real.log_pos one_lt_two).ne' h).elim

private lemma mprod {A B C D : Type*} (p : PMF A) (q : PMF B) (f : A → C) (g : B → D) :
    (prodJoint p q).map (Prod.map f g) = prodJoint (p.map f) (q.map g) := by
  simp [prodJoint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.map]

private lemma ssa {Ω A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (p : PMF Ω)
    (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    shannonEntropy (p.map (fun z => (a z,b z,c z)))+shannonEntropy (p.map c) ≤
      shannonEntropy (p.map fun z => (a z,c z))+shannonEntropy (p.map fun z => (b z,c z)) := by
  have h := finiteConditionalMutualInformation_nonneg (p.map fun z => (a z,b z,c z))
  rw [finiteConditionalMutualInformation_eq] at h
  simp only [PMF.map_comp,Function.comp_def] at h; linarith

/-- **Independent sources: separate and joint reconstructions have the same information bounds.**
Fix two finite source laws $p,q$, finite reproduction alphabets and nonnegative letter losses
$d,e$. For every real budget $D$ and every real $k$, the following are equivalent. First, $k$
is at most $I(U)+I(V)$ for all joint laws $U$ of a source letter and its reproduction with source
marginal $p$ and $V$ with source marginal $q$ whose mean losses under $d$ and $e$ sum to at most
$D$. Second, $k$ is at most the mutual information between the source pair and the reproduction
pair for every joint law of both whose source marginal is the product of $p$ and $q$ and whose
mean loss under $d+e$ is at most $D$. Mutual information is in bits, and the joint
reconstruction channel is not required to factor. So the two minimizations have the same
infimum, $+\infty$ when nothing is feasible; the infimal-convolution form over budget splits is
not stated.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.10(a–b), pp. 546–547. The exercise asks for the rate of
two independent source components under a shared additive distortion budget. The finite
joint-law and combined-budget formulation as equality of lower bounds, with mutual information in
bits, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem product_source_distortion {A B C D : Type*} [Fintype A] [Fintype B]
    [Fintype C] [Fintype D] (p : PMF A) (q : PMF B) (d : A × C → ℝ≥0) (e : B × D → ℝ≥0)
    (budget k : ℝ) :
    let src := fun z : (A × C) × (B × D) => (z.1.1, z.2.1)
    let recn := fun z : (A × C) × (B × D) => (z.1.2, z.2.2)
    (∀ (u : PMF (A × C)) (v : PMF (B × D)), u.map Prod.fst = p → v.map Prod.fst = q →
      (∑ i, (u i).toReal * (d i : ℝ)) + (∑ i, (v i).toReal * (e i : ℝ)) ≤ budget →
      k ≤ finiteMutualInformation u + finiteMutualInformation v) ↔
    ∀ P : PMF ((A × C) × (B × D)), P.map src = prodJoint p q →
      (∑ z, (P z).toReal * ((d z.1 : ℝ) + (e z.2 : ℝ))) ≤ budget →
      k ≤ finiteMutualInformation (P.map fun z => (src z, recn z)) := by
  intro src recn
  have cost (P : PMF ((A × C) × (B × D))) : (∑ z,(P z).toReal*((d z.1:ℝ)+(e z.2:ℝ))) =
      (∑ i,((P.map Prod.fst) i).toReal*(d i:ℝ))+(∑ i,((P.map Prod.snd) i).toReal*(e i:ℝ)) := by
    simp_rw [mul_add,sum_add_distrib]; rw [sum_toReal_mul_comp P Prod.fst (fun i => (d i:ℝ)),
      sum_toReal_mul_comp P Prod.snd (fun i => (e i:ℝ))]
  have total (P : PMF ((A × C) × (B × D))) :
      finiteMutualInformation (P.map fun z => (src z,recn z))=
      shannonEntropy (P.map src)+shannonEntropy (P.map recn)-shannonEntropy P := by
    rw [finiteMutualInformation_eq,PMF.map_comp,PMF.map_comp]
    change _ + _ - shannonEntropy (P.map fun z => (src z,recn z)) = _
    rw [shannonEntropy_map_of_injective P (fun z => (src z,recn z)) (by
      intro x y h; exact (Equiv.prodProdProdComm A C B D).injective h)]
    rfl
  constructor
  · intro H P hsrc hd
    have fst := congrArg (PMF.map Prod.fst) hsrc; have snd := congrArg (PMF.map Prod.snd) hsrc
    rw [PMF.map_comp,(marginals _ _).1] at fst; rw [PMF.map_comp,(marginals _ _).2] at snd
    have hk := H (P.map Prod.fst) (P.map Prod.snd) (by rw [PMF.map_comp]; exact fst)
      (by rw [PMF.map_comp]; exact snd) ((cost P) ▸ hd)
    rw [total,hsrc,prodH]; simp only [finiteMutualInformation_eq,PMF.map_comp] at hk
    have h1 := ssa P Prod.fst (fun z => z.2.1) (fun z => z.2.2)
    have h2 := ssa P (fun z => z.2.2) (fun z => z.1.1) (fun z => z.1.2)
    have rel := shannonEntropy_map_equiv_comp P (fun z => (z.1,z.2.2)) (Equiv.prodComm (A × C) D)
    have rel2 := shannonEntropy_map_equiv_comp P recn (Equiv.prodComm C D)
    change shannonEntropy (P.map (fun z => (z.2.2,z.1)))=_ at rel
    change shannonEntropy (P.map (fun z => (z.2.2,z.1.2)))=_ at rel2
    change P.map (fun z => z.1.1)=p at fst; change P.map (fun z => z.2.1)=q at snd
    simp only [Function.comp_def,fst,snd] at hk
    change shannonEntropy (P.map id)+_ ≤ _ at h1; rw [PMF.map_id] at h1
    linarith
  · intro H u v hu hv hd
    have srcEq : (prodJoint u v).map src=prodJoint p q :=
      (mprod u v Prod.fst Prod.fst).trans (by rw [hu,hv])
    have recEq : (prodJoint u v).map recn=prodJoint (u.map Prod.snd) (v.map Prod.snd) :=
      mprod u v Prod.snd Prod.snd
    have hk := H (prodJoint u v) srcEq (by rw [cost,(marginals _ _).1,(marginals _ _).2]; exact hd)
    rw [total,srcEq,recEq,prodH,prodH,prodH] at hk
    rw [finiteMutualInformation_eq,finiteMutualInformation_eq,hu,hv]
    linarith

end InformationTheory
