/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import MathlibExt.Probability.Distributions.BinomialExpectation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter ProbabilityTheory
open scoped BigOperators Topology unitInterval

/-- **Mixed binomial observations reflect the order of their mixing priors.** Draw one shared
bias, and then draw the bits conditionally i.i.d. Bernoulli given that bias. Consider two finitely
supported laws of the shared bias. One prior gives no larger mean for every continuous increasing
payoff on $[0,1]$ than the other exactly when their count laws give ordered means for all
increasing payoffs, even if counts are tested only along a sequence of sample sizes tending to
infinity. A strictly reversed continuous increasing payoff still has reversed mean on the
empirical fractions in all sufficiently large experiments. The comparison also holds for arbitrary
finite real weights, without normalizing either sum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, includes independent bit sampling conditional
on a random common bias. Reflection of stochastic order by mixed count experiments is proved
here. -/
theorem count_mixture_order_reflection {A B : Type*} [Fintype A] [Fintype B]
    (w : A → ℝ) (v : B → ℝ) (p : A → I) (q : B → I) (N : ℕ → ℕ) (large : Tendsto N atTop atTop) :
    let L := fun f : I → ℝ => ∑ i,w i*f (p i)
    let R := fun f : I → ℝ => ∑ i,v i*f (q i)
    let K := fun (n : ℕ) (h : Fin (n+1) → ℝ) (x : I) => ∑ i : Fin (n+1),bernstein n i x*h i
    ((∀ f : C(I,ℝ),Monotone f → L f≤R f) ↔ ∀ j (h : Fin (N j+1) → ℝ),Monotone h →
      L (K (N j) h)≤R (K (N j) h)) ∧
      ∀ f : C(I,ℝ),Monotone f → R f<L f → ∀ᶠ n in atTop,
        R (K n (fun j => f (bernstein.z j)))<L (K n (fun j => f (bernstein.z j))) := by
  classical
  intro L R K
  have mt n (h : Fin (n+1) → ℝ) (mono : Monotone h) : Monotone (K n h) := by
    let g := fun j : ℕ => h ⟨min j n,by omega⟩
    have m : ∀ j<n,g j≤g (j+1) := fun j _ => mono (show min j n≤min (j+1) n by omega)
    have eq (x : I) : K n h x = ∑ j∈range (n+1), (n.choose j:ℝ)*(x:ℝ)^j*(1-x:ℝ)^(n-j)*g j := by
      rw [sum_range]; dsimp only [K]; apply sum_congr rfl; intro i _; rw [bernstein_apply]
      congr 2; apply Fin.ext; exact (Nat.min_eq_left i.is_le).symm
    intro a b hab; rw [eq,eq]; exact monotoneOn_sum_binomial_mul m a.property b.property hab
  have approx (f : C(I,ℝ)) n : K n (fun i => f (bernstein.z i))=bernsteinApproximation n f := by
    funext x; simp only [K,bernsteinApproximation.apply,smul_eq_mul]
  have point (f : C(I,ℝ)) (x : I) : Tendsto (fun n => K n (fun j => f (bernstein.z j)) x)
      atTop (𝓝 (f x)) := by
    simp_rw [approx]
    exact (continuous_eval_const x).continuousAt.tendsto.comp (bernsteinApproximation_uniform f)
  have lc (f : C(I,ℝ)) : Tendsto (fun n => L (K n (fun j => f (bernstein.z j)))) atTop (𝓝 (L f)) :=
    tendsto_finsetSum _ (fun i _ => (point f (p i)).const_mul (w i))
  have rc (f : C(I,ℝ)) : Tendsto (fun n => R (K n (fun j => f (bernstein.z j)))) atTop (𝓝 (R f)) :=
    tendsto_finsetSum _ (fun i _ => (point f (q i)).const_mul (v i))
  constructor
  · constructor
    · intro dom j h m
      let g : C(I,ℝ) := ⟨K (N j) h,by
        dsimp only [K]; apply continuous_finsetSum; intro i _
        exact (bernstein _ _).continuous.mul continuous_const⟩
      exact dom g (mt _ h m)
    · intro dom f m; apply le_of_tendsto_of_tendsto' ((lc f).comp large) ((rc f).comp large)
      intro j; apply dom; intro k l le; apply m; change (k.val:ℝ)/(N j)≤(l.val:ℝ)/(N j)
      exact div_le_div_of_nonneg_right (by exact_mod_cast le) (Nat.cast_nonneg _)
  · intro f _ lt; exact (rc f).eventually_lt (lc f) lt

end MathlibExt.Probability
