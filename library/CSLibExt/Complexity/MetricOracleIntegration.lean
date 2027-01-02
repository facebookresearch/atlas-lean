/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.AdaptiveOracleAverage
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Optimal deterministic oracle integration on a finite metric population

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan considers arbitrary
bounded oracles and proves a query lower bound under error one quarter. Here the metric promise
changes the admissible completions. Their exact worst-case radius and an attaining deterministic
procedure are proved here.
-/

@[expose] public section
namespace Cslib.Complexity.MetricOracleIntegration
open Finset

/-- **Bounded metric oracles.** On a finite population with a pseudometric, consider real
scores between zero and one whose variation between any two points is at most their distance.
Distinct points of distance zero necessarily have the same score.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24, takes an arbitrary bounded oracle. Unit Lipschitz
regularity is a further promise in this formalization. -/
def Good {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) :=
  (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ x y, f x - f y ≤ dist x y

/-- **Lower extension from sampled values.** On a finite nonempty pseudometric space, for a
sample set $S$ and any real function $f$, the value at $x$ is the largest of zero and the
numbers $f(y)-d(x,y)$ over $y\in S$. On an empty sample it is identically zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, compares indistinguishable oracles. The metric-constrained
extremal completions are derived here. -/
noncomputable def lower {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X] [DecidableEq X]
    (S : Finset X) (f : X → ℝ) (x : X) :=
  univ.sup' univ_nonempty (fun y ↦ if y ∈ S then max 0 (f y - dist x y) else 0)

/-- **Upper extension from sampled values.** On a finite nonempty pseudometric space, for a
sample set $S$ and any real function $f$, the value at $x$ is one minus the lower extension of
$1-f$ at $x$: the smallest of one and the numbers $f(y)+d(x,y)$ over $y\in S$. On an empty
sample it is identically one. For an admissible $f$ (`Good f`) it agrees with $f$ on $S$; this
is part of `endpoints`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, varies the data away from the queried sites. The upper
completion with a prescribed Lipschitz modulus is local. -/
noncomputable def upper {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X] [DecidableEq X]
    (S : Finset X) (f : X → ℝ) (x : X) := 1 - lower S (fun i ↦ 1 - f i) x

section
variable {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X] [DecidableEq X]
omit [Fintype X] [Nonempty X] [DecidableEq X] in
private lemma comp {f : X → ℝ} (h : Good f) : Good (fun x ↦ 1-f x) := by
  refine ⟨fun x ↦ ⟨by linarith [(h.1 x).2],by linarith [(h.1 x).1]⟩,fun x y ↦ ?_⟩
  have H := h.2 y x; rw [dist_comm y x] at H; linarith

private lemma lb (S : Finset X) {f : X → ℝ} (h : Good f) :
    Good (lower S f) ∧ (∀ x, lower S f x ≤ f x) ∧ ∀ x ∈ S, lower S f x = f x := by
  let g (x y : X) := if y ∈ S then max 0 (f y - dist x y) else 0
  have item (x y) : g x y ≤ lower S f x := le_sup' _ (mem_univ y)
  have nn x : 0 ≤ lower S f x := by
    have z := item x x; by_cases e : x ∈ S <;> simp [g,e] at z <;> linarith
  have le x : lower S f x ≤ f x := by
    apply sup'_le; intro y _; split_ifs
    · apply max_le (h.1 x).1; have hh := h.2 y x; rw [dist_comm y x] at hh; linarith
    · exact (h.1 x).1
  refine ⟨⟨fun x ↦ ⟨nn x,(le x).trans (h.1 x).2⟩,?_⟩,le,?_⟩
  · intro x y; apply sub_le_iff_le_add.mpr; apply sup'_le; intro z _
    have zy := item y z; by_cases hz : z ∈ S
    · simp only [g,ite_eq_left hz] at zy; rw [ite_eq_left hz]; apply max_le
      · positivity [nn y]
      · have H := (le_max_right 0 (f z-dist y z)).trans zy
        have tri := dist_triangle y x z
        rw [dist_comm y x] at tri; linarith only [H,tri]
    · simp only [ite_eq_right hz]; positivity [nn y]
  · intro x hx; apply le_antisymm (le x); have H := item x x
    simpa [g,hx,max_eq_right (h.1 x).1] using H

private lemma local_lower (S : Finset X) {f g : X → ℝ} (eq : ∀ i ∈ S, f i = g i) :
    lower S f = lower S g := by
  funext x; unfold lower; congr 1; funext y; by_cases hy : y ∈ S <;> simp [hy,eq]

/-- **Attained endpoints of the compatible integrals.** Give nonnegative weights $w_x$ to a
finite nonempty pseudometric space, and let $f$ be admissible (`Good f`: values in $[0,1]$ and
unit Lipschitz). Call $g$ compatible if it is admissible and agrees with $f$ on $S$. Then the
lower and upper extensions of the sample of $f$ on $S$ are compatible, and the weighted integral
$\sum_x w_x g(x)$ of every compatible $g$ lies between the weighted integrals of the lower and
the upper extension.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23 and Proposition 2.25, pp. 24–25, study estimation from oracle
queries. The exact completion endpoints here rely on the additional metric promise. -/
theorem endpoints (S : Finset X) (f w : X → ℝ) (hf : Good f) (hw : ∀ x, 0 ≤ w x) :
    let ok (g : X → ℝ) := Good g ∧ ∀ x ∈ S, g x = f x
    ok (lower S f) ∧ ok (upper S f) ∧
      ∀ g, ok g → (∑ x, w x * lower S f x) ≤ (∑ x, w x*g x) ∧
        (∑ x, w x*g x) ≤ ∑ x, w x * upper S f x := by
  intro ok; have L := lb S hf; have U := lb S (comp hf)
  refine ⟨⟨L.1,L.2.2⟩,⟨comp U.1,fun x hx ↦ ?_⟩,fun g hg ↦ ?_⟩
  · dsimp [upper]; rw [U.2.2 x hx]; ring
  · have z := local_lower S hg.2; have z' := local_lower S (f := fun x ↦ 1-g x)
      (g := fun x ↦ 1-f x) (fun x hx ↦ by rw [hg.2 x hx])
    constructor
    · apply sum_le_sum; intro x _; rw [← z]
      exact mul_le_mul_of_nonneg_left ((lb S hg.1).2.1 x) (hw x)
    · apply sum_le_sum; intro x _; unfold upper; rw [← z']; apply mul_le_mul_of_nonneg_left _ (hw x)
      have H := (lb S (comp hg.1)).2.1 x; linarith

/-- **Local uncertainty radius for a sample set.** At $x$ the radius is the lesser of $1/2$
and the distance to the nearest queried point, with value $1/2$ for an empty set. The
expression below uses the lower extension of the constant half-valued oracle to implement
this clipped distance without choosing a nearest point on an empty sample.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, compares completions along a fixed query transcript. The
clipped distance and weighted minimax objective are derived here. -/
noncomputable def radius (S : Finset X) (x : X) := 1/2 - lower S (fun _ ↦ 1/2) x

omit [Fintype X] [Nonempty X] [DecidableEq X] in
private lemma half_good : Good (fun _ : X ↦ (1/2 : ℝ)) := by
  constructor
  · intro x; constructor <;> norm_num
  · intro x y; simp

/-- **Distance formula, including empty samples.** On a finite nonempty pseudometric space,
the local radius equals the minimum, over all positions $y$, of $d(x,y)$ clipped above at a
half for $y\in S$, and a half for $y\notin S$. Thus an unsampled location farther than half
from every query has the full uncertainty interval on the constant half transcript.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, has no metric constraint. The exact radius formula for ordered
real scores is additional. -/
theorem clipped (S : Finset X) (x : X) : radius S x =
    univ.inf' univ_nonempty (fun y ↦ if y ∈ S then min (1/2) (dist x y) else 1/2) := by
  let v y := if y ∈ S then max 0 (1/2-dist x y) else 0
  let r y := if y ∈ S then min (1/2) (dist x y) else 1/2
  have E y : v y + r y = 1/2 := by by_cases h : y ∈ S <;> simp [h,v,r]; grind
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty v
  obtain ⟨b,_,hb⟩ := exists_mem_eq_inf' univ_nonempty r
  change 1/2-univ.sup' univ_nonempty v = univ.inf' univ_nonempty r
  have h₁ := le_sup' v (mem_univ b); have h₂ := inf'_le r (mem_univ a); rw [ha] at h₁; rw [hb] at h₂
  rw [ha,hb]; linarith only [E a,E b,h₁,h₂]

private lemma width (S : Finset X) (f : X → ℝ) (hf : Good f) (x : X) :
    upper S f x - lower S f x ≤ 2*radius S x := by
  rw [clipped]; obtain ⟨y,_,hy⟩ := exists_mem_eq_inf' univ_nonempty (fun y ↦
    if y ∈ S then min (1/2 : ℝ) (dist x y) else 1/2)
  rw [hy]; have L := lb S hf; have U := comp (lb S (comp hf)).1
  change Good (upper S f) at U
  have bounds := (endpoints S f (fun _ ↦ 0) hf (fun _ ↦ le_rfl)).2.1.2
  by_cases h : y ∈ S
  · rw [ite_eq_left h]; rcases le_total (1/2:ℝ) (dist x y) with hd|hd
    · rw [min_eq_left hd]; linarith [(U.1 x).2,(L.1.1 x).1]
    · rw [min_eq_right hd]; have l := L.1.2 y x; have u := U.2 x y
      rw [L.2.2 y h,dist_comm y x] at l; rw [bounds y h] at u; linarith
  · rw [ite_eq_right h]; linarith [(U.1 x).2,(L.1.1 x).1]

end

/-- **Deterministic real-answer query tree.** A leaf returns a real estimate; an internal
node requests the exact score at one position and chooses its continuation using that score.
Repeated probes and branch-dependent stopping are permitted. This is a query model with exact
real arithmetic, not a claim about a machine representation of the replies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, allows queries to be adaptive. The present tree takes real
responses for a metric-constrained integration problem. -/
abbrev Query (X : Type*) := _root_.Complexity.AdaptiveOracleAverage.Algorithm X

/-- **Run and transcript.** For a deterministic tree and any given real oracle, return the
list of all probed positions, with repetitions in order, and the final estimate. An empty
list means that the estimate was produced without an oracle call.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, fixes the answers along one adaptive path. The run below
records its full location list. -/
abbrev run {X : Type*} (P : Query X) (f : X → ℝ) : List X × ℝ :=
  (_root_.Complexity.AdaptiveOracleAverage.run f P).swap

private lemma replay {X : Type*} (P : Query X) (f g : X → ℝ)
    (h : ∀ x ∈ (run P f).1, g x = f x) : run P g = run P f := by
  induction P with
  | report => rfl
  | query x next ih =>
    have eq := h x (List.mem_cons_self ..)
    have rest := ih (f x) (fun z hz ↦ h z (List.mem_cons_of_mem x hz))
    change (x :: (run (next (g x)) g).1, (run (next (g x)) g).2) =
      (x :: (run (next (f x)) f).1, (run (next (f x)) f).2)
    rw [eq, rest]

/-- **Compile a fixed query list into an oracle program.** On a list of positions, read the
scores in order and store them in the supplied table, overwriting previous values at repeated
positions. Then pass the completed table to a chosen real-valued estimator. This construction
does not use the replies to decide which positions are queried.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, averages uniform samples; compiling a predetermined finite list here
models a different deterministic estimator. -/
noncomputable def collect {X : Type*} [DecidableEq X] (e : (X → ℝ) → ℝ) :
    List X → (X → ℝ) → Query X
  | [],g => .report (e g)
  | x::xs,g => .query x (fun r ↦ collect e xs (Function.update g x r))

private lemma reads {X : Type*} [DecidableEq X] (e : (X → ℝ) → ℝ) (l : List X) (g f : X → ℝ) :
    (run (collect e l g) f).1 = l ∧ ∃ u, (run (collect e l g) f).2 = e u ∧
      ∀ x, u x = if x ∈ l then f x else g x := by
  induction l generalizing g with
  | nil => exact ⟨rfl,g,rfl,fun _ ↦ by simp⟩
  | cons x l ih =>
    obtain ⟨a,u,b,h⟩ := ih (Function.update g x (f x))
    refine ⟨?_,u,b,fun z ↦ ?_⟩
    · exact congrArg (List.cons x) a
    rw [h]; by_cases mem : z ∈ l <;> by_cases eq : z=x <;> simp [mem,eq]

section
variable {X : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty X] [DecidableEq X]

/-- **Fixed-site midpoint rule.** Read the members of a finite sample set in one fixed order.
For nonnegative population weights, return the midpoint between the integrals of the two
extreme admissible completions; no later query depends on the values received. Weights need
not sum to one, but they should do so to interpret the score as a mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24, estimates by uniform random sampling. This deterministic procedure
uses the geometric promise and known weights. -/
noncomputable def midpoint (S : Finset X) (w : X → ℝ) : Query X :=
  collect (fun f ↦ ((∑ x, w x * lower S f x) + ∑ x, w x * upper S f x)/2) S.toList (fun _ ↦ 1/2)

private lemma midpoint_spec (S : Finset X) (w f : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hf : Good f) :
    (run (midpoint S w) f).1 = S.toList ∧
      |(run (midpoint S w) f).2 - ∑ x, w x*f x| ≤ ∑ x, w x*radius S x := by
  obtain ⟨path,u,out,vals⟩ := reads (fun f ↦ ((∑ x, w x*lower S f x)+∑ x, w x*upper S f x)/2)
    S.toList (fun _ ↦ 1/2) f
  have agree x (hx : x ∈ S) : u x = f x := by rw [vals]; simp [hx]
  have L := local_lower S agree
  have U := local_lower S (f := fun x ↦ 1-u x) (g := fun x ↦ 1-f x) (fun x hx ↦ by rw [agree x hx])
  have ends := (endpoints S f w hf hw).2.2 f ⟨hf,fun _ _ ↦ rfl⟩
  have W := sum_le_sum (s := univ) (fun x _ ↦ mul_le_mul_of_nonneg_left (width S f hf x) (hw x))
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (w _) 2,← mul_sum] at W
  refine ⟨path,?_⟩; unfold midpoint; rw [out]; simp only [L,upper,U] at *
  rw [abs_le]; constructor <;> linarith

private lemma indist (P : Query X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    let S := (run P (fun _ ↦ 1/2)).1.toFinset
    ∃ f, Good f ∧ ∑ x, w x*radius S x ≤ |(run P f).2 - ∑ x, w x*f x| := by
  intro S; let c (_ : X) : ℝ := 1/2
  let lo := lower S c; let hi := upper S c
  have E := endpoints S c w half_good hw
  have lrun := replay P c lo (fun x hx ↦ E.1.2 x (List.mem_toFinset.mpr hx))
  have hrun := replay P c hi (fun x hx ↦ E.2.1.2 x (List.mem_toFinset.mpr hx))
  have dz (x : X) : hi x - lo x = 2*radius S x := by
    have H : (fun x : X ↦ 1-c x) = c := by funext; dsimp [c]; norm_num
    simp only [hi,lo,upper,H,radius,c]; ring
  have W : (∑ x, w x*hi x) - (∑ x, w x*lo x) = 2*∑ x, w x*radius S x := by
    rw [← sum_sub_distrib,mul_sum]; apply sum_congr rfl; intro x _; rw [← mul_sub,dz]; ring
  by_cases good : (∑ x, w x*radius S x) ≤ |(run P lo).2 - ∑ x, w x*lo x|
  · exact ⟨lo,E.1.1,good⟩
  · refine ⟨hi,E.2.1.1,?_⟩; rw [hrun]; rw [lrun] at good
    apply le_trans _ (neg_le_abs _); have H := le_abs_self ((run P c).2-∑ x, w x*lo x); linarith

/-- **Exact minimax error with a budget of metric oracle queries.** Let $X$ be a finite
nonempty pseudometric space, with known nonnegative weights, and let $k$ be any query budget.
Some fixed set $S$ of at most $k$ probes minimizes the weighted sum of clipped distances.
The midpoint decoder on $S$ incurs at most this error on every admissible oracle. Conversely
every deterministic adaptive program using at most $k$ probes even just on the constant
half-valued input incurs at least this error on some admissible oracle. Zero budget, repeated
probes, and zero population weights are permitted. This is not a minimax claim for random trees.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, constructs indistinguishable bounded oracles without a metric
promise. Here compatible Lipschitz completions and an attaining deterministic rule give the exact
restricted minimax radius. -/
theorem minimax (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (k : ℕ) : ∃ S : Finset X,
    S.card ≤ k ∧ (∀ T : Finset X, T.card ≤ k → (∑ x, w x*radius S x) ≤ ∑ x, w x*radius T x) ∧
    (∀ f, Good f → (run (midpoint S w) f).1 = S.toList ∧
      |(run (midpoint S w) f).2 - ∑ x, w x*f x| ≤ ∑ x, w x*radius S x) ∧
    ∀ P : Query X, (run P (fun _ ↦ 1/2)).1.length ≤ k →
      ∃ f, Good f ∧ ∑ x, w x*radius S x ≤ |(run P f).2 - ∑ x, w x*f x| := by
  classical
  let A := univ.filter (fun S : Finset X ↦ S.card ≤ k)
  have ne : A.Nonempty := ⟨∅,by simp [A]⟩
  obtain ⟨S,hS,best⟩ := A.exists_min_image (fun S ↦ ∑ x, w x*radius S x) ne
  have bs T (hT : T.card ≤ k) := best T (mem_filter.mpr ⟨mem_univ _,hT⟩)
  refine ⟨S,(mem_filter.mp hS).2,bs,fun f hf ↦ midpoint_spec S w f hw hf,fun P budget ↦ ?_⟩
  obtain ⟨f,hf,H⟩ := indist P w hw
  exact ⟨f,hf,(bs _ ((List.toFinset_card_le ..).trans budget)).trans H⟩

end
end Cslib.Complexity.MetricOracleIntegration
