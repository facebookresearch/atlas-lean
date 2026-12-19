/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Set MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

/-- **A first-moment estimate bounds three-colorability of a sparse independent-edge graph.**
Fix $n$ labeled vertices, a measure $\mu$, and for every set $e$ of vertices an event "$e$ is
absent", these events being mutually independent under $\mu$. Let $0\le p\le 1$ and suppose
every two-element set is absent with probability $1-p$, so each unordered pair is an edge
independently with probability $p$. Then the probability that some map from the vertices to
three colors leaves every pair of same-colored vertices absent (a proper three-coloring) is at
most $\exp(n\log 3-p(n^2/6-n/2))$. Moreover, for every real $C>6\log 3$, this bound taken at
$p=C/m$ on $m$ vertices, $\exp(m\log 3-(C/m)(m^2/6-m/2))$, tends to zero as $m\to\infty$.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.42(a), p. 323, which asks for non-three-colorability with
high probability at some constant over the vertex count. The finite estimate is the union bound
over all three-colorings from the exercise's hint, written out for the independent-edge model.
The constant $6\log 3$ is the $k=3$ case of the threshold $2k\log k$ in D. Achlioptas and
A. Naor, *The two possible values of the chromatic number of a random graph*, Ann. of Math. 162
(2005), 1335-1351, Theorem 1 (not read; unverified), which implies that $G(n,C/n)$ is not
three-colorable with high probability for $C\ge 6\log 3$. The book's notes to this chapter,
p. 324, cite that work for this exercise (not read; unverified). The exercise's statement that
the probability of three-colorability tends to zero is not stated as a declaration. -/
theorem sparse_random_graph_coloring_bound (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (absent : Finset (Fin n) → Set Ω)
    (ind : iIndepSet absent μ) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (mass : ∀ e : Finset (Fin n),e.card=2 → μ.real (absent e)=1-p) :
    let fiber := fun (c : Fin n → Fin 3) (i : Fin 3) => univ.filter fun j => c j=i
    let bad := fun c => univ.biUnion fun i => (fiber c i).powersetCard 2
    let colorable := ⋃ c, ⋂ e∈bad c, absent e
    μ.real colorable ≤ exp (n*log 3-p*((n:ℝ)^2/6-n/2)) ∧
      ∀ C : ℝ, 6*log 3<C → Tendsto
        (fun m : ℕ => exp (m*log 3-(C/m)*((m:ℝ)^2/6-m/2))) atTop (𝓝 0) := by
  classical
  intro fiber bad colorable
  have count (c : Fin n → Fin 3) : (n:ℝ)^2/6-n/2≤(bad c).card := by
    have h : ∑ i,(fiber c i).card=n := by
      symm; simpa [fiber] using (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin 3))) (f := c) (fun _ _ => mem_univ _))
    have sep : ∀ i∈(univ : Finset (Fin 3)),∀ j∈(Finset.univ : Finset (Fin 3)),i≠j →
        Disjoint ((fiber c i).powersetCard 2) ((fiber c j).powersetCard 2) := by
      intro i _ j _ ne; apply Finset.disjoint_left.mpr; intro e ei ej
      have ⟨li,size⟩ := mem_powersetCard.mp ei; have ⟨lj,_⟩ := mem_powersetCard.mp ej
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<e.card)
      exact ne ((mem_filter.mp (li hx)).2.symm.trans (mem_filter.mp (lj hx)).2)
    dsimp only [bad]; rw [card_biUnion (fun i hi j hj ne => sep i hi j hj ne)]
    simp only [card_powersetCard]
    have pair (a : ℕ) : 2*(a.choose 2:ℝ)=(a:ℝ)^2-a := by
      have e := Nat.choose_succ_right_eq a 1; rw [Nat.choose_one_right] at e
      cases a with
      | zero => norm_num
      | succ a =>
        have h : (((a+1).choose 2 : ℕ):ℝ)*2=((a:ℝ)+1)*a := by exact_mod_cast e
        push_cast; nlinarith only [h]
    let a := (fiber c 0).card; let b := (fiber c 1).card; let d := (fiber c 2).card
    simp only [Fin.sum_univ_three] at h ⊢; change a+b+d=n at h
    change _≤((a.choose 2+b.choose 2+d.choose 2:ℕ):ℝ); push_cast
    have eq : (a:ℝ)+b+d=n := by exact_mod_cast h
    rw [← eq]; nlinarith only [pair a,pair b,pair d,sq_nonneg ((a:ℝ)-b),
      sq_nonneg ((b:ℝ)-d),sq_nonneg ((d:ℝ)-a)]
  let prob c := ⋂ e∈bad c, absent e
  let M := (n:ℝ)^2/6-n/2
  have each c : μ.real (prob c)≤exp (-p*M) := by
    change (μ (⋂ e∈bad c,absent e)).toReal≤_; rw [ind.meas_biInter,ENNReal.toReal_prod]
    have same e (he : e∈bad c) : (μ (absent e)).toReal=1-p := by
      obtain ⟨i,_,ie⟩ := mem_biUnion.mp he; exact mass e (mem_powersetCard.mp ie).2
    rw [prod_congr rfl same,prod_const]; apply le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hp.2)
      (one_sub_le_exp_neg p) _); rw [← exp_nat_mul,exp_le_exp]; dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left (count c) hp.1]
  constructor
  · apply (measureReal_iUnion_fintype_le (μ := μ) prob).trans
    apply le_trans (sum_le_sum (s := univ) (fun c _ => each c)); rw [sum_const,card_univ]
    simp only [Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply le_of_eq; rw [← exp_log (by norm_num : (0:ℝ)<3),← exp_nat_mul,← exp_add]
    simp [M,sub_eq_add_neg]
  · intro C hc; have e : log 3-C/6<0 := by linarith
    have tend := (tendsto_const_mul_atBot_of_neg e).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
    apply tendsto_exp_atBot.comp; apply (tendsto_atBot_add_const_right _ (C/2) tend).congr'
    filter_upwards [eventually_gt_atTop 0] with m hm; have nz : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    field_simp; ring

end MathlibExt.Complexity
