/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

private def leap (r i : ℕ) := if i<r then i else i+1

private theorem leapMono (r : ℕ) : StrictMono (leap r) := by
  intro i j lt; dsimp [leap]; split <;> split <;> omega

private theorem skipMin (p : ℕ → ℝ) (r t : ℕ) (mono : StrictMono p) :
    p r*(∏ i∈range t,p (leap r i))=(∏ i∈range t,p i)*max (p r) (p t) := by
  induction t with
  | zero => simp [max_eq_left (mono.monotone (Nat.zero_le _))]
  | succ t ih =>
    rw [prod_range_succ,prod_range_succ,←mul_assoc,ih]; dsimp only [leap]
    by_cases h : t<r
    · simp only [h,ite_true,max_eq_left (mono.monotone h.le),max_eq_left (mono.monotone h)]; ring
    · simp only [h,ite_false,max_eq_right (mono.monotone (show r≤t by omega)),
        max_eq_right (mono.monotone (show r≤t+1 by omega))]

private theorem leastLeap (r t : ℕ) (f : ℕ → ℕ) (inc : StrictMono f)
    (avoid : ∀ i < t, f i ≠ r) : ∀ i<t,leap r i≤f i := by
  intro i hi; have base := inc.id_le i
  by_cases small : i<r
  · simpa [leap,small] using base
  · have rr : r<f r := lt_of_le_of_ne (inc.id_le r) (avoid r (by omega)).symm
    have jump (j : ℕ) (hj : r≤j) : j<f j := by
      induction j,hj using Nat.le_induction with
      | base => exact rr
      | succ j _ ih => exact lt_of_le_of_lt ih (inc (Nat.lt_succ_self j))
    simpa [leap,small] using jump i (by omega)

/-- **Only the two central sensors start a fastest search for disagreement at every deadline.**
Let $N=2m+1$ and let $p$ be a strictly increasing sequence of positive reals, of which only
the ranks $0$ to $N$ matter, with $p_{N-i}=1-p_i$ for $i\le N$ (so $0<p_i<1$ there).
Sensor $i$ shows the positive sign with probability $p_i$, independently of the others, and
each sensor is used at most once. Write $A_t=\prod_{i<t}p_i$ and, for ranks $r,t\le N$,
$W_{r,t}=A_t[\max(p_r,p_t)+\max(1-p_r,p_t)]$. Start with sensor $r$ and then use $t$
further sensors. On the positive branch a schedule is a strictly increasing $f$ with
$f(i)\le N$ and $f(i)\ne r$ for $i<t$; on the negative branch it is a strictly increasing $g$
with $g(i)\le N$ and $g(i)\ne N-r$ for $i<t$, where sensor $j$ enters through its mirror rank
$g(i)=N-j$, as $1-p_j=p_{N-j}$. The probability of still having one sign only is then
$p_r\prod_{i<t}p_{f(i)}+(1-p_r)\prod_{i<t}p_{g(i)}$. Then:
* for $r,t\le N$, the least value of this probability over all such $f$ and $g$ is $W_{r,t}$;
* for each $t\le N$, the least value of $W_{r,t}$ over the ranks $r\le N$ is
  $A_t\max(1,2p_t)$;
* for $r,t\le N$, $W_{r,t}=A_t\max(1,2p_t)$ exactly when $p_r$ lies between $\min(p_t,1-p_t)$ and
  $\max(p_t,1-p_t)$ inclusive;
* for $r\le N$, $W_{r,t}=A_t\max(1,2p_t)$ for every $t\le N$ exactly when $r=m$ or $r=m+1$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent sensor draws. The
deadline-dependent starting band and its common optimal pair are proved here. -/
theorem fastest_disagreement_first_sensor (m : ℕ) (p : ℕ → ℝ) (inc : StrictMono p)
    (pos : ∀ i, 0 < p i) (symm : ∀ i ≤ 2 * m + 1, p (2 * m + 1 - i) = 1 - p i) :
    let N := 2*m+1; let A := fun t => ∏ i∈range t,p i
    let W := fun r t => A t*(max (p r) (p t)+max (1-p r) (p t))
    let ok := fun r t (f : ℕ → ℕ) => StrictMono f ∧ ∀ i<t,f i≤N ∧ f i≠r
    let S := fun r t (f g : ℕ → ℕ) => p r*(∏ i∈range t,p (f i))+(1-p r)*(∏ i∈range t,p (g i))
    (∀ r≤N,∀ t≤N,IsLeast {w | ∃ f g,ok r t f ∧ ok (N-r) t g ∧ S r t f g=w} (W r t)) ∧
      (∀ t ≤ N, IsLeast ((fun r => W r t) '' Set.Iic N) (A t * max 1 (2 * p t))) ∧
      (∀ r≤N,∀ t≤N,(W r t=A t*max 1 (2*p t) ↔ p r∈Set.Icc (min (p t) (1-p t))
        (max (p t) (1-p t)))) ∧
      ∀ r≤N,(∀ t≤N,W r t=A t*max 1 (2*p t)) ↔ r=m ∨ r=m+1 := by
  intro N A W ok S
  have pp t : 0<A t := prod_pos fun i _ => pos i
  have flank r t (ht : t≤N) : ok r t (leap r) := by
    refine ⟨leapMono r,?_⟩; intro i hi; dsimp only [leap]; split <;> omega
  have cmp r t f (hf : ok r t f) : (∏ i∈range t,p (leap r i))≤∏ i∈range t,p (f i) := by
    have point i (h : i<t) := inc.monotone (leastLeap r t f hf.1 (fun j hj => (hf.2 j hj).2) i h)
    have sub n (hn : n≤t) : (∏ i∈range n,p (leap r i))≤∏ i∈range n,p (f i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [prod_range_succ,prod_range_succ]
        exact mul_le_mul (ih (by omega)) (point n (by omega)) (pos _).le
          (prod_nonneg fun i _ => (pos _).le)
    exact sub t le_rfl
  have box r t : W r t=A t*max 1 (2*p t) ↔ p r∈Set.Icc (min (p t) (1-p t)) (max (p t) (1-p t)) := by
    dsimp only [W]; rw [mul_right_inj' (pp t).ne']; simp only [Set.mem_Icc]; constructor <;>
      intro h <;> first | (constructor <;> grind) | grind
  have mirror i (hi : i≤N) : p (N-i)=1-p i := symm i hi
  have middle : p (m+1)=1-p m := by
    simpa [N,show 2*m+1-m=m+1 by omega] using mirror m (by dsimp [N]; omega)
  have bench t (ht : t ≤ N) : IsLeast ((fun r => W r t) '' Set.Iic N) (A t * max 1 (2 * p t)) := by
    refine ⟨⟨t, ht, (box t t).mpr ⟨min_le_left .., le_max_left ..⟩⟩, ?_⟩
    rintro w ⟨r, -, rfl⟩
    refine mul_le_mul_of_nonneg_left ?_ (pp t).le
    exact max_le (by linarith [le_max_left (p r) (p t), le_max_left (1 - p r) (p t)])
      (by linarith [le_max_right (p r) (p t), le_max_right (1 - p r) (p t)])
  refine ⟨?_,bench,fun r _ t _ => box r t,?_⟩
  · intro r hr t ht; have h := mirror r hr
    have H : S r t (leap r) (leap (N-r))=W r t := by
      dsimp only [S,W,A]; rw [←h,skipMin p r t inc,skipMin p (N-r) t inc]; ring
    refine ⟨⟨_,_,flank r t ht,flank _ t ht,H⟩,?_⟩
    rintro w ⟨f,g,hf,hg,rfl⟩; rw [←H]; dsimp only [S]
    exact add_le_add (mul_le_mul_of_nonneg_left (cmp r t f hf) (pos r).le)
      (mul_le_mul_of_nonneg_left (cmp (N-r) t g hg) (h ▸ (pos (N-r)).le))
  · intro r hr; constructor
    · intro all; have b := (box r m).mp (all m (by dsimp [N]; omega))
      rw [←middle,min_eq_left (inc.monotone (Nat.le_succ _)),
        max_eq_right (inc.monotone (Nat.le_succ _))] at b
      have l := inc.le_iff_le.mp b.1; have u := inc.le_iff_le.mp b.2; omega
    · intro which t ht; apply (box r t).mpr; rw [←mirror t ht]; have order : m≤r ∧ r≤m+1 := by omega
      by_cases first : t≤m
      · have i : t≤r := by omega
        have j : r≤N-t := by dsimp [N]; omega
        exact ⟨(min_le_left ..).trans (inc.monotone i),(inc.monotone j).trans (le_max_right ..)⟩
      · have i : N-t≤r := by dsimp [N]; omega
        have j : r≤t := by omega
        exact ⟨(min_le_right ..).trans (inc.monotone i),(inc.monotone j).trans (le_max_left ..)⟩

end MathlibExt.Probability
