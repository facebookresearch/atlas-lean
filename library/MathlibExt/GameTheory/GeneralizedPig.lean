/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Turn responses in generalized Pig at fixed public scores -/

@[expose] public section

open Finset Filter Function
open scoped Topology NNReal

namespace MathlibExt.GameTheory.GeneralizedPig

/-- **A nondegenerate generalized Pig die.**
Fix a natural number $n$. A roll independently draws a bust of score zero with real probability
$p_0$ strictly between zero and one, or a score $j+1$ for $0\le j<n$ with real probability
$w_j\ge 0$. All face probabilities total one. Some individual scoring faces may have zero mass.

Source: F. Crocce and E. Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §§1–2, pp. 332–335. Nondegeneracy is explicit
here for the strict response and contraction claims. -/
structure Die (n : ℕ) where
  bust : ℝ
  mass : Fin n → ℝ
  nonneg : ∀ j, 0 ≤ mass j
  total : bust + ∑ j, mass j = 1
  bust_pos : 0 < bust
  bust_lt : bust < 1

variable {n : ℕ}

/-- **One-turn Bellman response with fixed bank payoffs.**
For a generalized Pig die with $n$ positive-score faces, fix a real table $b$ of bank payoffs
at remaining deficits and a real argument $y$, the opponent's continuation after a bust. At
deficit zero the current player has reached or passed the target and receives one. At a positive
deficit $g$, rolling gives $1-y$ on a bust and on face $j+1$ reduces the deficit to
$\max(0,g-j-1)$. The player then sees the score and can bank or roll again. The response is the
expected rolling payoff when the Boolean flag is false (the compulsory opening roll), or its
maximum with $b(g)$ when the flag is true. This recursion also defines a real extension outside
the probability interval. At fixed public scores $b(i)$ is the current player's continuation
if banking leaves $i$ points to go: one minus the opponent's continuation after that credit.

Source: Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §2.6, (1)–(2), p. 335; §3.2, pp. 336–337. -/
noncomputable def response (D : Die n) (b : ℕ → ℝ) : ℕ → Bool → ℝ → ℝ
  | 0, _, _ => 1
  | k + 1, canBank, y =>
    let roll := D.bust * (1 - y) + ∑ j, D.mass j * response D b (k - j.val) true y
    if canBank then max (b (k + 1)) roll else roll
termination_by g _ _ => g

/-- **Bust probability under uninterrupted rolling.**
For a generalized Pig die with $n$ positive-score faces and deficit $g\ge 0$, this is the
probability of a bust before the accumulated score reaches or exceeds $g$ if the player never
banks. It is zero at $g=0$. At deficit $k+1$ the bust face contributes its probability $p_0$;
scoring face $j+1$ contributes its probability times the bust probability at deficit
$\max(0,k-j)$.

Source: Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §3.2, Proposition 1(c) and its probability
recursion, pp. 336–337. Success includes overshooting the target. -/
noncomputable def bustRisk (D : Die n) : ℕ → ℝ
  | 0 => 0
  | k + 1 => D.bust + ∑ j, D.mass j * bustRisk D (k - j.val)
termination_by k => k

private theorem risk_bounds (D : Die n) (k : ℕ) : 0 ≤ bustRisk D k ∧ bustRisk D k < 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [bustRisk]
    | succ k =>
      rw [bustRisk]
      have h j := ih (k - (j : Fin n).val) (by omega)
      obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := D.mass)
        (by linarith [D.total, D.bust_lt])
      have hlt : (∑ j, D.mass j * bustRisk D (k - j.val)) < ∑ j, D.mass j := by
        apply sum_lt_sum
        · intro j _; exact mul_le_of_le_one_right (D.nonneg j) (h j).2.le
        · have hpos := lt_of_le_of_ne (D.nonneg i) hi.symm
          exact ⟨i, mem_univ _, mul_lt_of_lt_one_right hpos (h i).2⟩
      exact ⟨add_nonneg D.bust_pos.le (sum_nonneg fun j _ => mul_nonneg (D.nonneg j) (h j).1),
        by linarith [D.total]⟩

private theorem drop_bounds (D : Die n) (b : ℕ → ℝ) {x y : ℝ} (hxy : x ≤ y) (k : ℕ) (c : Bool) :
    (if k ≠ 0 ∧ c = false then D.bust * (y - x) else 0) ≤ response D b k c x - response D b k c y ∧
    response D b k c x - response D b k c y ≤ bustRisk D k * (y - x) := by
  induction k using Nat.strong_induction_on generalizing c with
  | ind k ih =>
    cases k with
    | zero => simp [response, bustRisk]
    | succ k =>
      let R z := D.bust * (1 - z) + ∑ j, D.mass j * response D b (k - j.val) true z
      have eq : R x - R y = D.bust * (y - x) + ∑ j, D.mass j *
          (response D b (k - j.val) true x - response D b (k - j.val) true y) := by
        simp only [R, mul_sub, sum_sub_distrib]; ring
      have bounds (j : Fin n) := ih (k - j.val) (by omega) true
      simp only [Bool.true_eq_false, and_false, ite_false] at bounds
      have lo : D.bust * (y - x) ≤ R x - R y := by
        rw [eq]
        exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (D.nonneg j) (bounds j).1)
      have up : R x - R y ≤ bustRisk D (k+1) * (y-x) := by
        rw [eq, bustRisk, add_mul, sum_mul]
        apply add_le_add le_rfl
        apply sum_le_sum
        intro j _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bounds j).2 (D.nonneg j)
      have ord : R y ≤ R x := by linarith [mul_nonneg D.bust_pos.le (sub_nonneg.mpr hxy)]
      cases c with
      | false => simpa [response, R] using And.intro lo up
      | true =>
        simp only [response, Bool.true_eq_false, and_false, ite_false, ite_true]
        change 0 ≤ max _ (R x) - max _ (R y) ∧ max _ (R x) - max _ (R y) ≤ _
        refine ⟨sub_nonneg.mpr (max_le_max_left _ ord), ?_⟩
        rcases le_total (b (k+1)) (R y) with h | h
        · simpa [max_eq_right h, max_eq_right (h.trans ord)] using up
        · rw [max_eq_left h, sub_le_iff_le_add, max_le_iff]
          constructor <;> linarith

private theorem lip (D : Die n) (b : ℕ → ℝ) (k : ℕ) (c : Bool) :
    LipschitzWith (bustRisk D k).toNNReal (response D b k c) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  wlog h : x ≤ y generalizing x y
  · rw [dist_comm, dist_comm x]; exact this y x (le_of_not_ge h)
  have hb := drop_bounds D b h k c
  have nn : 0 ≤ response D b k c x - response D b k c y := by
    apply le_trans _ hb.1
    split <;> first | exact le_rfl | exact mul_nonneg D.bust_pos.le (sub_nonneg.mpr h)
  rw [Real.coe_toNNReal _ (risk_bounds D k).1]
  simpa [Real.dist_eq, abs_of_nonneg nn, abs_of_nonpos (sub_nonpos.mpr h)] using hb.2

private theorem at_zero (D : Die n) {b : ℕ → ℝ} (hb : ∀ i, b i ≤ 1) (k : ℕ) (c : Bool) :
    response D b k c 0 = 1 := by
  induction k using Nat.strong_induction_on generalizing c with
  | ind k ih =>
    cases k with
    | zero => simp [response]
    | succ k =>
      have eq (j : Fin n) := ih (k - j.val) (by omega) true
      cases c <;> simp [response, eq, D.total, max_eq_right (hb _)]

private def Envelope (f : ℝ → ℝ) : Prop := ∃ L : Finset (ℝ × ℝ),
  (∀ l ∈ L, ∀ x, l.1 + l.2 * x ≤ f x) ∧ ∀ x, ∃ l ∈ L, l.1 + l.2 * x = f x

private theorem envelope_max {f : ℝ → ℝ} (hf : Envelope f) (s : ℝ) :
    Envelope (fun x => max s (f x)) := by
  classical
  obtain ⟨L, le, hit⟩ := hf
  refine ⟨insert (s, 0) L, ?_, ?_⟩
  · intro l hl x
    rcases mem_insert.mp hl with rfl | h
    · simp
    · exact (le l h x).trans (le_max_right _ _)
  · intro x
    rcases le_total s (f x) with h | h
    · obtain ⟨l, hl, eq⟩ := hit x
      exact ⟨l, mem_insert_of_mem hl, eq.trans (max_eq_right h).symm⟩
    · exact ⟨(s, 0), mem_insert_self .., by simp [max_eq_left h]⟩

private theorem envelope_roll (D : Die n) (f : Fin n → ℝ → ℝ) (hf : ∀ j, Envelope (f j)) :
    Envelope (fun x => D.bust * (1-x) + ∑ j, D.mass j * f j x) := by
  classical
  choose L le hit using hf
  let coeff (w : (j : Fin n) → L j) : ℝ × ℝ :=
    (D.bust + ∑ j, D.mass j * (w j).val.1, -D.bust + ∑ j, D.mass j * (w j).val.2)
  have calc_line (w) (x : ℝ) : (coeff w).1 + (coeff w).2 * x =
      D.bust * (1-x) + ∑ j, D.mass j * ((w j).val.1 + (w j).val.2 * x) := by
    simp only [coeff, mul_add, sum_add_distrib, add_mul, sum_mul, mul_assoc]; ring
  refine ⟨univ.image coeff, ?_, ?_⟩
  · intro l hl x
    obtain ⟨w, _, rfl⟩ := mem_image.mp hl
    rw [calc_line]
    exact add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le j _ (w j).property x) (D.nonneg j))
  · intro x
    choose l hl e using fun j => hit j x
    let w (j : Fin n) : L j := ⟨l j, hl j⟩
    exact ⟨coeff w, mem_image_of_mem _ (mem_univ _), by simp [calc_line, w, e]⟩

private theorem envelope (D : Die n) (b : ℕ → ℝ) (k : ℕ) (c : Bool) :
    Envelope (response D b k c) := by
  induction k using Nat.strong_induction_on generalizing c with
  | ind k ih =>
    cases k with
    | zero => exact ⟨{(1, 0)}, by simp [response], by simp [response]⟩
    | succ k =>
      have h := envelope_roll D _ (fun j => ih (k - j.val) (by omega) true)
      cases c
      · convert h using 1
        funext x; rw [response]; rfl
      · convert envelope_max h (b (k+1)) using 1
        funext x; rw [response]; rfl

/-- **Finite affine envelope of a generalized Pig turn.**
Let $g$ be a natural deficit and the die have bust probability $0<p_0<1$ and nonnegative real
masses for scores $1,\ldots,n$, totaling one together with $p_0$. Fix any real bank table at
remaining deficits. On a bust the turn pays $1-y$, while reaching or passing the target pays
one. After a scoring roll the player can bank or roll again; the initial choice to bank is
allowed exactly when the Boolean flag is true. For either flag, the optimal turn response is
convex in real $y$ and is the pointwise maximum of finitely many affine functions. In particular
it is piecewise affine on the probability interval, including when some face masses vanish.

Source: Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §3.2, Proposition 1(b), pp. 336–337.
The envelope here is global for fixed bank payoffs; no bound on its number of knots is asserted. -/
theorem response_affine_max (D : Die n) (b : ℕ → ℝ) (g : ℕ) (c : Bool) :
    ConvexOn ℝ Set.univ (response D b g c) ∧ ∃ L : Finset (ℝ × ℝ),
      (∀ l ∈ L, ∀ x, l.1 + l.2 * x ≤ response D b g c x) ∧
      ∀ x, ∃ l ∈ L, l.1 + l.2 * x = response D b g c x := by
  obtain ⟨L, le, hit⟩ := envelope D b g c
  refine ⟨⟨convex_univ, ?_⟩, L, le, hit⟩
  intro x _ y _ u v hu hv huv
  obtain ⟨l, hl, eq⟩ := hit (u • x + v • y)
  rw [← eq]
  simp only [smul_eq_mul]
  calc
    _ = u * (l.1 + l.2*x) + v * (l.1 + l.2*y) := by linear_combination -l.1 * huv
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le _ hl x) hu)
      (mul_le_mul_of_nonneg_left (le _ hl y) hv)

private theorem anti (D : Die n) (b : ℕ → ℝ) (k : ℕ) (c : Bool) : Antitone (response D b k c) := by
  intro x y h
  have z := (drop_bounds D b h k c).1
  split_ifs at z <;> linarith [mul_nonneg D.bust_pos.le (sub_nonneg.mpr h)]

private theorem maps (D : Die n) (b : ℕ → ℝ) (hb : ∀ i, b i ≤ 1) (k : ℕ) (c : Bool) :
    Set.MapsTo (response D b k c) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro y hy
  have h := (drop_bounds D b (show (0:ℝ) ≤ 1 by norm_num) k c).2
  rw [at_zero D hb] at h
  have lower := anti D b k c hy.2
  have upper := anti D b k c hy.1
  rw [at_zero D hb] at upper
  exact ⟨by linarith [(risk_bounds D k).2], upper⟩

/-- **Endpoints and contraction of the compulsory-roll response.**
Fix a positive deficit $g$ and real bank payoffs $b(i)\le1$. The die has real bust mass
$0<p_0<1$ and nonnegative masses on scores $1,\ldots,n$, all masses summing to one. The turn
begins by rolling, with return $1-y$ on bust; after scoring, the player chooses between banking
and rolling until the target is reached or passed, at which point the return is one. Write
$F(y)$ for the resulting optimal response and $B$ for the chance of busting before the target
under perpetual rolling. Then $0\le B<1$, $F$ is strictly decreasing and $B$-Lipschitz on the
real line, $F(0)=1$ and $F(1)>0$.

Source: Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §3.2, Proposition 1(b)–(d), pp. 336–337,
and §4, Remark 1. These are properties of the turn with fixed banking continuations. -/
theorem response_endpoints_and_contraction (D : Die n) (b : ℕ → ℝ) (hb : ∀ i, b i ≤ 1)
    (g : ℕ) (hg : 0 < g) :
    let F := response D b g false
    let B := bustRisk D g
    0 ≤ B ∧ B < 1 ∧ StrictAnti F ∧ LipschitzWith B.toNNReal F ∧ F 0 = 1 ∧ 0 < F 1 := by
  have rb := risk_bounds D g
  have zero := at_zero D hb g false
  have h := (drop_bounds D b (show (0:ℝ) ≤ 1 by norm_num) g false).2
  rw [zero] at h
  refine ⟨rb.1, rb.2, ?_, ?_, zero, by linarith⟩
  · intro x y xy
    have bound := (drop_bounds D b xy.le g false).1
    simp only [hg.ne', ne_eq, not_false_eq_true, and_self, ite_true] at bound
    linarith [mul_pos D.bust_pos (sub_pos.mpr xy)]
  · exact lip D b g false

private theorem affine_near_zero (D : Die n) (b : ℕ → ℝ) (g : ℕ) (c : Bool)
    (hb : ∀ i, 0 < i → (i < g ∨ i = g ∧ c = true) → b i < 1) :
    response D b g c =ᶠ[𝓝 0] fun x => 1 - bustRisk D g * x := by
  induction g using Nat.strong_induction_on generalizing c with
  | ind g ih =>
    cases g with
    | zero => filter_upwards with x; simp [response, bustRisk]
    | succ k =>
      have branch (j : Fin n) := ih (k-j.val) (by omega) true (fun i hi h =>
        hb i hi (Or.inl (by rcases h with h | ⟨h, _⟩ <;> omega)))
      have ev := Filter.eventually_all.mpr branch
      have exact_roll : response D b (k+1) false =ᶠ[𝓝 0] fun x => 1 - bustRisk D (k+1) * x := by
        filter_upwards [ev] with x hx
        rw [response, bustRisk]
        simp only [Bool.false_eq_true, ite_false]
        simp_rw [hx]
        simp only [mul_sub, mul_one, sum_sub_distrib, add_mul, sum_mul, mul_assoc]
        linarith only [D.total]
      cases c with
      | false => exact exact_roll
      | true =>
        have near : ∀ᶠ x : ℝ in 𝓝 0, b (k+1) < 1 - bustRisk D (k+1) * x :=
          continuousAt_const.eventually_lt (by fun_prop)
            (by simpa using hb (k+1) (by omega) (Or.inr ⟨rfl, rfl⟩))
        filter_upwards [exact_roll, near] with x eq lt
        have h : response D b (k+1) true x = max (b (k+1)) (response D b (k+1) false x) := by
          rw [response, response]; rfl
        rw [h, eq, max_eq_right lt.le]

/-- **Slope at zero of the compulsory-roll response.**
Fix a generalized Pig die with $0<p_0<1$ for the bust and nonnegative probabilities for scores
$1,\ldots,n$ summing to $1-p_0$. Let $g$ be a natural deficit and let $b$ be a real bank-payoff
table. Assume $b(i)<1$ for every $0<i<g$. The initial roll is compulsory at positive deficit;
subsequent scoring rolls allow banking. A bust pays $1-y$ and reaching or overshooting the
target pays one. At $y=0$ the real extension of this response has derivative $-B_g$, where
$B_g$ is the bust probability when rolling until bust or target. In particular this gives the
right-hand slope on the probability interval. At $g=0$ the return is constant and $B_0=0$.

Source: Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §3.2, Proposition 1(c), pp. 336–337.
The bank-payoff condition concerns only intermediate positive deficits. -/
theorem hasDerivAt_response_zero (D : Die n) (b : ℕ → ℝ) (g : ℕ)
    (hb : ∀ i, 0 < i → i < g → b i < 1) :
    HasDerivAt (response D b g false) (-bustRisk D g) 0 := by
  have eq := affine_near_zero D b g false (fun i hi h => hb i hi (by simpa using h))
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  simpa [Pi.sub_def] using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).const_mul (bustRisk D g))

/-- **Unique coupled continuation at a fixed pair of public scores.**
Two players need positive numbers $a,b$ of points, respectively. Both use a generalized Pig
die with bust probability $0<p_0<1$ and nonnegative real masses on scores $1,\ldots,n$
summing to $1-p_0$. Take real tables $u,v$ of known banking continuations for the respective
players, with entries at most one. Let $F,G$ be their forced-roll turn responses: bust pays
one minus the opponent's continuation; a scoring face reduces the deficit, after which the
player may bank or roll, and meeting or exceeding the target pays one. The system $x=F(y)$,
$y=G(x)$ has exactly one solution pair in $[0,1]^2$.

Source: Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf),
*Journal of Dynamics and Games* 5(4), October 2018, §3.2, (7), pp. 337–338, and Remark 1,
p. 339. This solves the local continuation system with supplied banking tables. -/
theorem unique_coupled_continuation (D : Die n) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (u v : ℕ → ℝ) (hu : ∀ i, u i ≤ 1) (hv : ∀ i, v i ≤ 1) :
    ∃! z : ℝ × ℝ, z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧
      z.1 = response D u a false z.2 ∧ z.2 = response D v b false z.1 := by
  let F := response D u a false
  let G := response D v b false
  obtain ⟨_, hA, _, hF, _, _⟩ := response_endpoints_and_contraction D u hu a ha
  obtain ⟨_, hB, _, hG, _, _⟩ := response_endpoints_and_contraction D v hv b hb
  let K := (bustRisk D a).toNNReal * (bustRisk D b).toNNReal
  have cont : ContractingWith K (F ∘ G) := by
    refine ⟨?_, hF.comp hG⟩
    apply NNReal.coe_lt_coe.mp
    simp only [K, NNReal.coe_mul, NNReal.coe_one, Real.coe_toNNReal _ (risk_bounds D _).1]
    calc
      bustRisk D a * bustRisk D b ≤ bustRisk D a * 1 :=
        mul_le_mul_of_nonneg_left hB.le (risk_bounds D _).1
      _ < 1 := by simpa using hA
  have hmap := (maps D u hu a false).comp (maps D v hv b false)
  obtain ⟨x, hx, fix, _, _⟩ := ContractingWith.exists_fixedPoint' isClosed_Icc.isComplete hmap
    (show ContractingWith K _ from ⟨cont.1, fun x y => cont.2 x.val y.val⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (edist_ne_top _ _)
  refine ⟨(x, G x), ⟨hx, maps D v hv b false hx, fix.symm, rfl⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨_, _, fx, fy⟩
  change x' = F y' at fx
  change y' = G x' at fy
  have ex := cont.fixedPoint_unique' (show IsFixedPt (F ∘ G) x' by rw [fy] at fx; exact fx.symm) fix
  exact Prod.ext ex (fy.trans (congrArg G ex))

end MathlibExt.GameTheory.GeneralizedPig
