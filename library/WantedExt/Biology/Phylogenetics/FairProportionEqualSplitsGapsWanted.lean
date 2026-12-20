/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FairProportionEqualSplitsGaps

/-! # Extremal gaps between the Fair Proportion and Equal Splits indices -/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.FairProportionEqualSplitsGapsWanted

open Domains.Biology.Phylogenetics.FairProportionEqualSplitsGaps
open WantedExt.Biology.PhylogeneticShapleyWanted
open Filter Topology

/-- **Extremal gaps between the Fair Proportion and Equal Splits indices.** Here
`gapValues n admissible F` is the set of the numbers $F(FP_T(i), ES_T(i))$ over rooted binary
phylogenetic trees $T$ with $n$ leaves, labelled by `Fin n`, taxa $i$ and positive edge lengths
satisfying `admissible`. A rooted binary phylogenetic tree is a rooted tree in which every vertex
has zero or two children, with its leaves labelled bijectively by the taxa; $FP_T(i)$ is the Fair
Proportion index of the taxon $i$, the sum over the edges $e$ on the path from the root to the leaf
of $i$ of the length of $e$ divided by the number of leaves below $e$, and $ES_T(i)$ is its Equal
Splits index, the same sum with the length of $e$ divided by $2^m$ instead, $m$ being the number of
edges between $e$ and the leaf of $i$. The molecular clock condition (MC) is written as all taxa
having the same rooted phylogenetic diversity (`rootedPD`) as singletons, that is, all paths from
the root to a leaf having the same length; a longest edge $l_{\max}$ means that every edge has
length at most $l_{\max}$ and some edge has length exactly $l_{\max}$; a total length $L$ is
written as `rootedPD` of all taxa being $L$, which on these trees is the sum of all edge lengths.
The statement is the conjunction of:

1. for $n \ge 3$, the least upper bound of $FP_T(i)/ES_T(i)$ is $2^{n-2}/(n-1)$ and that of
   $ES_T(i)/FP_T(i)$ is $(n-1)/2$, with or without (MC);
2. for every $l_{\max} > 0$: the least upper bounds $\Delta_n(FP - ES; l_{\max})$ of
   $FP_T(i) - ES_T(i)$ exist for $n \ge 4$, with
   $\Delta_n(FP - ES; l_{\max}) - l_{\max}(\ln n + \gamma - 2) \to 0$ as $n \to \infty$, where
   $\gamma$ is the Euler–Mascheroni constant (`Real.eulerMascheroniConstant`); the least upper
   bounds $\Delta_n(ES - FP; l_{\max})$ of $ES_T(i) - FP_T(i)$ exist and are less than $l_{\max}$
   for $n \ge 4$, and their least upper bound over $n \ge 4$ is $l_{\max}$; under (MC), for
   $n \ge 4$ the least upper bound of $FP_T(i) - ES_T(i)$ exists and is less than
   $\frac{2}{\ln 2} l_{\max}$;
3. for every $L > 0$: the least upper bound of $FP_T(i) - ES_T(i)$ for total length $L$ is
   $\lambda_n L$, with $\lambda_2 = \lambda_3 = 0$, $\lambda_4 = 1/12$, $\lambda_5 = 1/8$ and
   $\lambda_n = 11/80$ for $n \ge 6$, and that of $ES_T(i) - FP_T(i)$ is
   $\left(\frac12 - \frac{1}{n-1}\right) L$ for $n \ge 3$; under (MC) the same holds with $L$
   replaced by $L/2$.

Source: [K. Wicke and M. Steel, *Combinatorial properties of phylogenetic diversity indices*
(Theorem 1, pp. 6–8; Theorem 2, pp. 9–12; Theorem 3, pp. 12–16)][wicke2019combinatorial]. -/
public theorem_wanted fairProportion_equalSplits_extremal_gaps :
    (∀ n : ℕ, 3 ≤ n →
      IsLUB (gapValues n (fun _ _ _ => True) (· / ·)) (2 ^ (n - 2) / ((n : ℝ) - 1)) ∧
      IsLUB (gapValues n (fun G label length =>
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· / ·))
        (2 ^ (n - 2) / ((n : ℝ) - 1)) ∧
      IsLUB (gapValues n (fun _ _ _ => True) (fun x y => y / x)) (((n : ℝ) - 1) / 2) ∧
      IsLUB (gapValues n (fun G label length =>
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (fun x y => y / x))
        (((n : ℝ) - 1) / 2)) ∧
    (∀ lmax : ℝ, 0 < lmax →
      (∃ Δ : ℕ → ℝ, (∀ n : ℕ, 4 ≤ n →
          IsLUB (gapValues n (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ lmax) ∧
            ∃ u v, G.Adj u v ∧ length u v = lmax) (· - ·)) (Δ n)) ∧
        Tendsto (fun n : ℕ => Δ n - lmax * (Real.log n + Real.eulerMascheroniConstant - 2))
          atTop (𝓝 0)) ∧
      (∃ Δ : ℕ → ℝ, (∀ n : ℕ, 4 ≤ n →
          IsLUB (gapValues n (fun G _ length => (∀ u v, G.Adj u v → length u v ≤ lmax) ∧
            ∃ u v, G.Adj u v ∧ length u v = lmax) (fun x y => y - x)) (Δ n) ∧ Δ n < lmax) ∧
        IsLUB (Δ '' Set.Ici 4) lmax) ∧
      (∀ n : ℕ, 4 ≤ n → ∃ Δ : ℝ,
        IsLUB (gapValues n (fun G label length => ((∀ u v, G.Adj u v → length u v ≤ lmax) ∧
            ∃ u v, G.Adj u v ∧ length u v = lmax) ∧
              ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· - ·)) Δ ∧
          Δ < 2 / Real.log 2 * lmax)) ∧
    (∀ L : ℝ, 0 < L →
      IsLUB (gapValues 2 (fun G label length => rootedPD G label length Set.univ = L) (· - ·))
        0 ∧
      IsLUB (gapValues 3 (fun G label length => rootedPD G label length Set.univ = L) (· - ·))
        0 ∧
      IsLUB (gapValues 4 (fun G label length => rootedPD G label length Set.univ = L) (· - ·))
        (1 / 12 * L) ∧
      IsLUB (gapValues 5 (fun G label length => rootedPD G label length Set.univ = L) (· - ·))
        (1 / 8 * L) ∧
      (∀ n : ℕ, 6 ≤ n → IsLUB
        (gapValues n (fun G label length => rootedPD G label length Set.univ = L) (· - ·))
        (11 / 80 * L)) ∧
      (∀ n : ℕ, 3 ≤ n → IsLUB
        (gapValues n (fun G label length => rootedPD G label length Set.univ = L)
          (fun x y => y - x))
        ((1 / 2 - 1 / ((n : ℝ) - 1)) * L)) ∧
      IsLUB (gapValues 2 (fun G label length => rootedPD G label length Set.univ = L ∧
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· - ·)) 0 ∧
      IsLUB (gapValues 3 (fun G label length => rootedPD G label length Set.univ = L ∧
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· - ·)) 0 ∧
      IsLUB (gapValues 4 (fun G label length => rootedPD G label length Set.univ = L ∧
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· - ·))
        (1 / 12 * (L / 2)) ∧
      IsLUB (gapValues 5 (fun G label length => rootedPD G label length Set.univ = L ∧
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· - ·))
        (1 / 8 * (L / 2)) ∧
      (∀ n : ℕ, 6 ≤ n → IsLUB
        (gapValues n (fun G label length => rootedPD G label length Set.univ = L ∧
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b}) (· - ·))
        (11 / 80 * (L / 2))) ∧
      (∀ n : ℕ, 3 ≤ n → IsLUB
        (gapValues n (fun G label length => rootedPD G label length Set.univ = L ∧
          ∀ a b, rootedPD G label length {a} = rootedPD G label length {b})
          (fun x y => y - x))
        ((1 / 2 - 1 / ((n : ℝ) - 1)) * (L / 2))))

end WantedExt.Biology.Phylogenetics.FairProportionEqualSplitsGapsWanted
