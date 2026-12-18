/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.LogSum
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

private lemma coordinate {E : Type*} [Fintype E] [DecidableEq E] (s : E → Bool → ℝ)
    (sn : ∀ e, ∑ b, s e b = 1) (e : E) (f : Bool → ℝ) :
    (∑ g : E → Bool, (∏ i, s i (g i)) * f (g e)) = ∑ b, s e b * f b := by
  let K := fun i b => s i b * (if i = e then f b else 1)
  have eq (g : E → Bool) : (∏ i, s i (g i)) * f (g e) = ∏ i, K i (g i) := by
    dsimp only [K]; rw [prod_mul_distrib]; simp
  simp_rw [eq]; rw [← Fintype.prod_sum]
  have row i : (∑ b, K i b) = if i = e then ∑ b, s e b * f b else 1 := by
    by_cases h : i = e
    · subst i; simp [K]
    · simpa only [K,ite_eq_right h,mul_one] using sn i
  simp_rw [row]; simp

/-- **Mutual information in a graph with a planted community.**
Choose a size-$k$ community from a finite vertex set using any positive probability law on a
finite nonempty list of candidates. Distinct unordered vertex pairs are independent given
the community: an internal edge occurs with probability $p$, every other edge with probability
$q$, where $0<p,q<1$. If $G$ denotes the graph, $C$ the community label and $Q$ the independent
edge law of density $q$, then $I(C;G)+D(P_G\Vert Q)=\binom{k}{2}d(p\Vert q)$ in nats.
Here $d$ is binary relative entropy. In particular even observing all edges supplies at most
the right-hand side in information, without any assumption on the decoder.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §30.3, Theorem 30.3 proof, p. 592. The proof bounds the information for a
uniformly chosen community and an assortative planted graph by the number of internal edges
times binary KL. The version for arbitrary positive priors, either ordering of the edge
probabilities, and the exact null-divergence remainder in nats is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem planted_edge_information {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    [Nonempty C] (k : ℕ) (A : C → Finset V) (size : ∀ c, (A c).card = k)
    (w : C → ℝ) (wp : ∀ c, 0 < w c) (wn : ∑ c, w c = 1) (p q : ℝ)
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) :
    let E := (univ : Finset V).powersetCard 2
    let B := fun (r : ℝ) (b : Bool) => if b then r else 1-r
    let K := fun c (e : E) => B (if e.val ⊆ A c then p else q)
    let R := fun c (g : E → Bool) => ∏ e, K c e (g e)
    let Q := fun (g : E → Bool) => ∏ e, B q (g e)
    let P := fun g => ∑ c, w c * R c g
    let I := ∑ c, w c * ∑ g, R c g * log (R c g / P g)
    let D := ∑ g, P g * log (P g / Q g)
    let cap := (k.choose 2 : ℝ) * (p * log (p/q) + (1-p) * log ((1-p)/(1-q)))
    I + D = cap ∧ I ≤ cap := by
  classical
  intro E B K R Q P I D cap
  have bp r (hr : r ∈ Set.Ioo (0:ℝ) 1) (b : Bool) : 0 < B r b := by
    cases b <;> first | exact sub_pos.mpr hr.2 | exact hr.1
  have bn r : ∑ b, B r b = 1 := by simp [B]
  have kp c e b : 0 < K c e b := by
    dsimp only [K]; split <;> first | exact bp _ hp _ | exact bp _ hq _
  have rp c g : 0 < R c g := prod_pos fun e _ => kp c e (g e)
  have qp g : 0 < Q g := prod_pos fun e _ => bp _ hq (g e)
  have pp g : 0 < P g := sum_pos (fun c _ => mul_pos (wp _) (rp _ _)) univ_nonempty
  have kn c e : ∑ b, K c e b = 1 := bn _
  have rn c : ∑ g, R c g = 1 := by dsimp only [R]; rw [← Fintype.prod_sum]; simp_rw [kn]; simp
  have qn : ∑ g, Q g = 1 := by dsimp only [Q]; rw [← Fintype.prod_sum]; simp_rw [bn]; simp
  have pn : ∑ g, P g = 1 := by dsimp only [P]; rw [sum_comm]; simp_rw [← mul_sum,rn,mul_one,wn]
  let d := p * log (p/q) + (1-p) * log ((1-p)/(1-q))
  have ed c (e : E) : (∑ b, K c e b * log (K c e b / B q b)) = if e.val ⊆ A c then d else 0 := by
    by_cases h : e.val ⊆ A c
    · simp [K,B,h,d]
    · simp [K,h,B]
  have cnt c : (univ.filter (fun e : E => e.val ⊆ A c)).card = k.choose 2 := by
    rw [← size c,← card_powersetCard]; apply card_bij (fun (e : E) _ => e.val)
    · intro e he
      exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2,(mem_powersetCard.mp e.property).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro a ha; obtain ⟨hs,hk⟩ := mem_powersetCard.mp ha
      exact ⟨⟨a,mem_powersetCard.mpr ⟨subset_univ _,hk⟩⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩
  have row c : (∑ g, R c g * log (R c g / Q g)) = cap := by
    have l g : log (R c g / Q g) = ∑ e, log (K c e (g e) / B q (g e)) := by
      dsimp only [R,Q]
      rw [← prod_div_distrib,log_prod (fun e _ => (div_pos (kp _ _ _) (bp _ hq _)).ne')]
    simp_rw [l,mul_sum]; rw [sum_comm]
    have m e := coordinate (K c) (kn c) e (fun b => log (K c e b/B q b))
    dsimp only [R]; simp_rw [m,ed]; rw [← sum_filter]; simp only [sum_const,nsmul_eq_mul,cnt]; rfl
  have gap c g : R c g * log (R c g/Q g) = R c g * log (R c g/P g)+R c g*log (P g/Q g) := by
    rw [log_div (rp _ _).ne' (qp _).ne', log_div (rp _ _).ne' (pp _).ne',
      log_div (pp _).ne' (qp _).ne']; ring
  have mix : (∑ c, w c * ∑ g, R c g * log (P g/Q g)) = D := by
    simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro g _; dsimp only [P]
    rw [sum_mul]; apply sum_congr rfl; intro c _; ring
  have h : (∑ c,w c * ∑ g, R c g * log (R c g/Q g)) = cap := by simp_rw [row,← sum_mul,wn,one_mul]
  simp_rw [gap,sum_add_distrib,mul_add,sum_add_distrib,mix] at h
  have dn := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ P Q
    (fun g _ => (pp g).le) (fun g _ => qp g)
  rw [pn,qn] at dn; simp only [div_self one_ne_zero,log_one,mul_zero] at dn
  exact ⟨h,by dsimp only [I]; linarith⟩

end InformationTheory
