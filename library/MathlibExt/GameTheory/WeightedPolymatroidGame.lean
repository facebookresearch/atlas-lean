/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The weighted coordinate game on a polymatroid base -/

@[expose] public section

open Convexity Finset

namespace MathlibExt.GameTheory.WeightedPolymatroidGame

variable {E : Type*} [Fintype E]

/-- **Base strategies in the coordinate game.**
For a finite ground set $E$, a real set function $f$ on its subsets and a vector $x\in\mathbb R^E$,
the base constraints require $x_i\ge 0$, $x(T)\le f(T)$ for every $T\subseteq E$, and
$x(E)=f(E)$, where $x(T)=\sum_{i\in T}x_i$. These constraints define a predicate even for an
empty ground set or arbitrary $f$. In the game the maximizer chooses such a vector directly.

Source: Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988;
open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3),
17 October 2021, §2.1, pp. 4–5, and §2.2, pp. 5–6. The paper uses a nonempty ground set
and a normalized, nondecreasing submodular rank; the predicate alone does not require these. -/
def IsBase (f : Finset E → ℝ) (x : E → ℝ) : Prop :=
  0 ≤ x ∧ (∀ T, ∑ i ∈ T, x i ≤ f T) ∧ ∑ i, x i = f univ

/-- **Expected payoff for a lottery on coordinates.**
Let $E$ be finite, $w,x\in\mathbb R^E$, and $p$ a probability vector on $E$ (nonnegative
entries summing to $1$). The maximizer receives $w_i x_i$ when the minimizer draws coordinate
$i$, so the expected receipt is $\sum_{i\in E} p_i w_i x_i$. The expression needs neither
positive weights nor base feasibility of $x$; a lottery cannot exist on an empty $E$.

Source: Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988;
open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3),
17 October 2021, §2.2, p. 6. This uses coordinate probabilities rather than weighted direction
vectors, and defines the expression also for arbitrary real $w,x$. -/
noncomputable def payoff (w x : E → ℝ) (p : StdSimplex ℝ E) : ℝ :=
  ∑ i, p.weights i * (w i * x i)

variable [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
private theorem mass_pos (w : E → ℝ) (hw : ∀ i, 0 < w i) (S : Finset E) (hs : S.Nonempty) :
    0 < ∑ i ∈ S, (w i)⁻¹ := sum_pos (fun i _ => inv_pos.mpr (hw i)) hs

/-- **Inverse-weight lottery on a subset.**
On a finite set $E$ with decidable equality, fix strictly positive real weights $w_i$ and a
nonempty subset $S$. Put $D(S)=\sum_{j\in S}w_j^{-1}$. The coordinate lottery places probability
$(1/w_i)/D(S)$ on each $i\in S$ and probability zero on each $i\notin S$.

Source: Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988;
open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3),
17 October 2021, §4.1, p. 12, display defining $y^S$ before Lemma 2. The probabilities here
are the coefficients of the paper's weighted pure directions. -/
noncomputable def inverseWeightLottery (w : E → ℝ) (hw : ∀ i, 0 < w i) (S : Finset E)
    (hs : S.Nonempty) : StdSimplex ℝ E where
  weights := Finsupp.equivFunOnFinite.symm fun i =>
    if i ∈ S then (w i)⁻¹ / (∑ j ∈ S, (w j)⁻¹) else 0
  nonneg i := by
    change 0 ≤ if i ∈ S then _ else _
    split
    · exact div_nonneg (inv_nonneg.mpr (hw i).le) (mass_pos w hw S hs).le
    · exact le_rfl
  total := by
    have hd := (mass_pos w hw S hs).ne'
    simp [Finsupp.sum_fintype, div_eq_mul_inv, ← sum_mul, hd]

/-- **A subset bounds the maximizer's payoff.**
Let $E$ be finite with decidable equality, $w_i>0$ real, and $S\subseteq E$ nonempty. Suppose
$x\in\mathbb R^E$ is nonnegative, $x(T)=\sum_{i\in T}x_i\le f(T)$ for all subsets $T$, and
$x(E)=f(E)$, for a real set function $f$. The minimizer draws from $S$ with probabilities
$(1/w_i)/D(S)$, where $D(S)=\sum_{j\in S}w_j^{-1}$. For coordinate payoffs $w_i x_i$ the expected
payoff then equals $x(S)/D(S)$ and is at most $f(S)/D(S)$.

Source: Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988;
open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3),
17 October 2021, §4.1, p. 12, Lemma 2 and its preceding payoff identity. The bound itself
uses no monotonicity, normalization or submodularity assumption on $f$. -/
theorem payoff_inverseWeightLottery {f : Finset E → ℝ} (w : E → ℝ) (hw : ∀ i, 0 < w i)
    {x : E → ℝ} (hx : IsBase f x) (S : Finset E) (hs : S.Nonempty) :
    payoff w x (inverseWeightLottery w hw S hs) = (∑ i ∈ S, x i) / (∑ j ∈ S, (w j)⁻¹) ∧
      payoff w x (inverseWeightLottery w hw S hs) ≤ f S / (∑ j ∈ S, (w j)⁻¹) := by
  have eq : payoff w x (inverseWeightLottery w hw S hs) = (∑ i ∈ S, x i) / (∑ j ∈ S, (w j)⁻¹) := by
    unfold payoff
    calc
      _ = ∑ i, if i ∈ S then x i * (∑ j ∈ S, (w j)⁻¹)⁻¹ else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [inverseWeightLottery, hi]
          field_simp [(hw i).ne', (mass_pos w hw S hs).ne']
        · simp [inverseWeightLottery, hi]
      _ = _ := by simp [← sum_mul, div_eq_mul_inv]
  exact ⟨eq, eq.le.trans (div_le_div_of_nonneg_right (hx.2.1 S) (mass_pos w hw S hs).le)⟩

-- Saturate one more coordinate by adding the smallest slack among sets containing it.
-- A previously tight set stays tight, and its union with the new tight set is tight.
private theorem extend_to_base {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) {z : E → ℝ}
    (hz : 0 ≤ z) (hfeas : ∀ A, ∑ j ∈ A, z j ≤ f A) : ∃ x, IsBase f x ∧ z ≤ x := by
  have cover (U : Finset E) : ∃ x : E → ℝ, z ≤ x ∧ (∀ A, ∑ j ∈ A, x j ≤ f A) ∧
      ∃ T : Finset E, U ⊆ T ∧ ∑ j ∈ T, x j = f T := by
    induction U using Finset.induction_on with
    | empty => exact ⟨z, le_rfl, hfeas, ∅, le_rfl, by simp [h0]⟩
    | @insert i U _ ih =>
      obtain ⟨x, hzx, hx, T, hUT, ht⟩ := ih
      let C := univ.filter (fun A : Finset E => i ∈ A)
      let slack (A : Finset E) := f A - ∑ j ∈ A, x j
      obtain ⟨A, hA, hmin⟩ := C.exists_min_image slack ⟨univ, by simp [C]⟩
      have hia : i ∈ A := (mem_filter.mp hA).2
      let y j := x j + if i = j then slack A else 0
      have hxy : x ≤ y := by
        intro j
        dsimp [y]
        split <;> linarith [hx A]
      have hsum (B : Finset E) : ∑ j ∈ B, y j = (∑ j ∈ B, x j) + if i ∈ B then slack A else 0 := by
        simp [y, sum_add_distrib]
      have hy (B) : ∑ j ∈ B, y j ≤ f B := by
        rw [hsum]
        split_ifs with hib
        · exact le_sub_iff_add_le'.mp (hmin B (mem_filter.mpr ⟨mem_univ _, hib⟩))
        · simpa using hx B
      have hyt : ∑ j ∈ T, y j = f T := (hy T).antisymm
        (ht ▸ sum_le_sum (fun j _ => hxy j))
      have hya : ∑ j ∈ A, y j = f A := by
        rw [hsum, ite_eq_left hia]
        dsimp [slack]
        ring
      refine ⟨y, hzx.trans hxy, hy, T ∪ A, insert_subset (mem_union_right _ hia)
        (hUT.trans subset_union_left), (hy _).antisymm ?_⟩
      linarith only [sum_union_inter (s₁ := T) (s₂ := A) (f := y), hyt, hya, hy (T ∩ A), hsub T A]
  obtain ⟨x, hzx, hx, T, ht, hT⟩ := cover univ
  have h := eq_univ_of_forall (fun i => ht (mem_univ i))
  exact ⟨x, ⟨hz.trans hzx, hx, h ▸ hT⟩, hzx⟩

private theorem maximin_of_bounds {X Q : Type*} (u : X → Q → ℝ) {v : ℝ} (x : X) (q : Q)
    (hn : ∀ y r, 0 ≤ u y r) (hl : ∀ r, v ≤ u x r) (hh : ∀ y, u y q ≤ v) :
    (⨆ y, ⨅ r, u y r) = v := by
  let : Nonempty X := ⟨x⟩
  let : Nonempty Q := ⟨q⟩
  have upper (y : X) : (⨅ r, u y r) ≤ v :=
    (ciInf_le ⟨0, Set.forall_mem_range.mpr (hn y)⟩ q).trans (hh y)
  exact (ciSup_le upper).antisymm ((le_ciInf hl).trans
    (le_ciSup ⟨v, Set.forall_mem_range.mpr upper⟩ x))

/-- **Value and saddle strategies of the weighted polymatroid game.**
Let $E$ be finite and nonempty with decidable equality. Let $f:2^E\to\mathbb R$ satisfy
$f(\varnothing)=0$, $f(A)\le f(B)$ for $A\subseteq B$, and
$f(A\cap B)+f(A\cup B)\le f(A)+f(B)$ for all $A,B\subseteq E$. Fix real weights $w_i>0$.
The maximizer chooses a base point directly: a vector $x\ge 0$ with $x(T)\le f(T)$ on every
subset and $x(E)=f(E)$, where $x(T)=\sum_{i\in T}x_i$. The minimizer chooses probabilities
$p_i\ge 0$ summing to $1$. The maximizer's expected payoff is $U(x,p)=\sum_i p_i w_i x_i$.

The maximin $v=\sup_x\inf_p U(x,p)$ is the least of the ratios $f(S)/D(S)$ over nonempty
subsets, with $D(S)=\sum_{j\in S}w_j^{-1}$. Some base $x$ guarantees at least $v$ against every
lottery. For every minimizing $S$, the lottery $p^S$ assigning $(1/w_i)/D(S)$ to $i\in S$
and zero elsewhere holds every base to at most $v$, and $U(x,p^S)=v$.

Source: Hellerstein and Lidbetter, *European Journal of Operational Research* 305 (2023), 979–988;
open version [arXiv:2104.10236v3](https://arxiv.org/pdf/2104.10236v3),
17 October 2021, §4.1, Lemma 2 (p. 12) and Theorem 4 (pp. 13–14). This uses the convex base
action space from §2.2 and asserts existence rather than the paper's decomposition formula
for the base. -/
theorem value_and_saddle [Nonempty E] (f : Finset E → ℝ) (h0 : f ∅ = 0) (hm : Monotone f)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (w : E → ℝ) (hw : ∀ i, 0 < w i) :
    let v := ⨆ x : {x // IsBase f x}, ⨅ q : StdSimplex ℝ E, payoff w x.val q
    IsLeast {r | ∃ S : Finset E, S.Nonempty ∧ f S / (∑ i ∈ S, (w i)⁻¹) = r} v ∧
      ∃ x, IsBase f x ∧ (∀ q, v ≤ payoff w x q) ∧ ∀ S (hs : S.Nonempty),
        f S / (∑ i ∈ S, (w i)⁻¹) = v →
          payoff w x (inverseWeightLottery w hw S hs) = v ∧
          ∀ y, IsBase f y → payoff w y (inverseWeightLottery w hw S hs) ≤ v := by
  let D (S : Finset E) := ∑ i ∈ S, (w i)⁻¹
  let sets := univ.filter (fun S : Finset E => S.Nonempty)
  obtain ⟨S, hS, hmin⟩ := sets.exists_min_image (fun T => f T / D T)
    ⟨univ, by simp [sets, univ_nonempty]⟩
  have hs : S.Nonempty := (mem_filter.mp hS).2
  let a := f S / D S
  have ha (T : Finset E) (ht : T.Nonempty) : a ≤ f T / D T :=
    hmin T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  have hpos : 0 ≤ a := div_nonneg (h0 ▸ hm (empty_subset S)) (mass_pos w hw S hs).le
  let z (i : E) := a * (w i)⁻¹
  have hz (T : Finset E) : ∑ i ∈ T, z i ≤ f T := by
    rcases T.eq_empty_or_nonempty with rfl | ht
    · simp [h0]
    · rw [show (∑ i ∈ T, z i) = a * D T from (mul_sum ..).symm]
      exact (le_div_iff₀ (mass_pos w hw T ht)).mp (ha T ht)
  obtain ⟨x, hx, hzx⟩ := extend_to_base h0 hsub
    (fun i => mul_nonneg hpos (inv_nonneg.mpr (hw i).le)) hz
  have lower (q : StdSimplex ℝ E) : a ≤ payoff w x q := by
    calc
      a = ∑ i, q.weights i * a := by rw [← sum_mul, q.total_of_fintype, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        have h := mul_le_mul_of_nonneg_left (hzx i) (hw i).le
        rwa [show w i * z i = a by dsimp [z]; field_simp [(hw i).ne']] at h) (q.weights_nonneg i)
  have val := maximin_of_bounds (X := {x // IsBase f x}) (fun y => payoff w y.val) ⟨x, hx⟩
    (inverseWeightLottery w hw S hs) (fun y q => sum_nonneg fun i _ =>
      mul_nonneg (q.weights_nonneg i) (mul_nonneg (hw i).le (y.property.1 i))) lower
    (fun y => (payoff_inverseWeightLottery w hw y.property S hs).2)
  dsimp only
  rw [val]
  refine ⟨⟨⟨S, hs, rfl⟩, ?_⟩, x, hx, lower, ?_⟩
  · rintro _ ⟨T, ht, rfl⟩
    exact ha T ht
  · intro T ht eq
    have upper (y) (hy : IsBase f y) := (payoff_inverseWeightLottery w hw hy T ht).2.trans eq.le
    exact ⟨(upper x hx).antisymm (lower _), upper⟩

end MathlibExt.GameTheory.WeightedPolymatroidGame
