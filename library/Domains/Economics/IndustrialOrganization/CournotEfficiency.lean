/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Cournot
public import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Welfare in a Cournot oligopoly with heterogeneous constant marginal costs -/

@[expose] public section

namespace MathlibExt.Economics.Cournot.LinearEfficiency

open Finset
variable {I : Type*} [Fintype I]

/-- **Cournot equilibrium with a zero price floor.**
A finite set of firms competes by choosing nonnegative real outputs. For aggregate output $Q$,
the price is $\max\{a-bQ,0\}$ and firm $i$ pays $c_i$ per unit. At equilibrium, no unilateral
change to another nonnegative quantity yields a larger profit. The predicate permits arbitrary
real parameters; the efficiency results assume positive intercept and slope and nonnegative costs.

Source: J. Tsitsiklis and Y. Xu, [*Efficiency Loss in a Cournot Oligopoly with Convex Market Demand*](https://arxiv.org/pdf/1203.6675),
arXiv:1203.6675v1, 29 March 2012, §2 and §4, equation (7); constant marginal costs here. -/
def IsEquilibrium (a b : ℝ) (c x : I → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i z, 0 ≤ z →
    z * (max (a - b * ((∑ j, x j) - x i + z)) 0 - c i) ≤
      x i * (max (a - b * ∑ j, x j) 0 - c i)

/-- **Surplus with clipped affine demand.**
For finitely many firms with output profile $x$, let $Q$ be total production and
$U=\min\{Q,a/b\}$. At positive intercept $a$ and slope $b$ and nonnegative quantities, the
area under the price curve $\max\{a-bq,0\}$ up to $Q$ is $aU-bU^2/2$. Subtract the sum of the
linear production costs $c_i x_i$ to get social welfare. The formula defines a real number for
all real parameters and profiles, even outside this economic domain.

Source: Tsitsiklis and Xu, [arXiv:1203.6675v1](https://arxiv.org/pdf/1203.6675), 29 March 2012,
§2, objective (1), and §4, (7); the integrated formula is specialized to linear costs here. -/
noncomputable def welfare (a b : ℝ) (c x : I → ℝ) : ℝ :=
  let u := min (∑ j, x j) (a / b)
  a * u - b * u ^ 2 / 2 - ∑ i, c i * x i

private theorem opt_upper (a b : ℝ) (hb : 0 < b) (c : I → ℝ) (j : I) (hj : ∀ i, c j ≤ c i)
    (hc : 0 ≤ c j) (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) :
    welfare a b c y ≤ (a - c j) ^ 2 / (2 * b) := by
  let u := min (∑ i, y i) (a / b)
  have cost : c j * u ≤ ∑ i, c i * y i := calc
    _ ≤ c j * ∑ i, y i := mul_le_mul_of_nonneg_left (min_le_left ..) hc
    _ = _ := mul_sum ..
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i) (hy i)
  change a * u - b * u ^ 2 / 2 - _ ≤ _
  rw [le_div_iff₀ (by positivity : 0 < 2 * b)]
  nlinarith [sq_nonneg (b * u - (a - c j)), mul_le_mul_of_nonneg_right cost hb.le]

private theorem foc (a b : ℝ) (hb : 0 < b) (c x : I → ℝ) (hx : IsEquilibrium a b c x)
    (low : b * ∑ i, x i ≤ a) (i : I) :
    let p := a - b * ∑ j, x j
    p - c i ≤ b * x i ∧ (0 < x i → p - c i = b * x i) := by
  let X := ∑ j, x j
  let h := a - b * X - c i - b * x i
  have cond z (hz : 0 ≤ z) : (z - x i) * (h - b * (z - x i)) ≤ 0 := by
    have opt := hx.2 i z hz
    rw [max_eq_left (sub_nonneg.mpr low)] at opt
    have bd := mul_le_mul_of_nonneg_left (sub_le_sub_right
      (le_max_left (a - b * (X - x i + z)) 0) (c i)) hz
    change _ ≤ x i * (a - b * X - c i) at opt
    dsimp only [h]; linarith only [bd.trans opt]
  have b2 : 0 < 2 * b := by linarith
  have den : h / (2 * b) * (2 * b) = h := div_mul_cancel₀ _ b2.ne'
  have hn : h ≤ 0 := by
    by_contra! pos
    have dv := div_pos pos b2
    have opt := cond (x i + h / (2 * b)) (add_nonneg (hx.1 i) dv.le)
    rw [add_sub_cancel_left] at opt
    exact (not_lt.mpr opt) (mul_pos dv (by linarith))
  change a - b * X - c i ≤ b * x i ∧ (0 < x i → a - b * X - c i = b * x i)
  refine ⟨by linarith [show h = a - b * X - c i - b * x i from rfl], fun pos => ?_⟩
  suffices h = 0 by dsimp only [h] at this; linarith
  by_contra ne
  have neg := lt_of_le_of_ne hn ne
  let e := min (x i) (-h / (2 * b))
  have ep : 0 < e := lt_min pos (div_pos (neg_pos.mpr neg) b2)
  have el : e ≤ -h / (2 * b) := min_le_right ..
  have d := (le_div_iff₀ b2).mp el
  have opt := cond (x i - e) (sub_nonneg.mpr (min_le_left ..))
  rw [sub_sub_cancel_left] at opt
  exact (not_lt.mpr opt) (mul_pos_of_neg_of_neg (neg_neg_of_pos ep) (by linarith))

/-- **An output-sensitive lower bound on Cournot efficiency.**
Suppose finitely many firms choose nonnegative quantities at the common price
$\max\{a-bQ,0\}$, where $Q$ is aggregate output and $a,b>0$ are real. Unit costs $c_i$ are
constant and nonnegative. Choose any cheapest firm $j$ and assume $c_j<a$. Let
$U=(a-c_j)/b$, and let $W^*=(a-c_j)^2/(2b)$ be the welfare attained by giving all $U$ units to
$j$. If $x$ is a pure Nash equilibrium and $bQ\le a$, its output fraction $z=Q/U$ lies in
$[1/2,1)$ and its welfare is at least $(3z^2-4z+2)W^*$. If $bQ>a$, it attains $W^*$ instead.
No other nonnegative output profile earns greater social welfare than $W^*$.

Source: J. Tsitsiklis and Y. Xu, [arXiv:1203.6675v1](https://arxiv.org/pdf/1203.6675),
29 March 2012, §4, Theorem 1(a)–(b) and the linear-cost interpretation just after part (d),
pp. 14–15. This version uses constant marginal costs, not all differentiable convex costs. -/
theorem equilibrium_welfare_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c x : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (j : I) (hj : ∀ i, c j ≤ c i) (live : c j < a)
    (hx : IsEquilibrium a b c x) :
    let Q := ∑ i, x i
    let U := (a - c j) / b
    let W := (a - c j) ^ 2 / (2 * b)
    (∀ y : I → ℝ, (∀ i, 0 ≤ y i) → welfare a b c y ≤ W) ∧
    (∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ welfare a b c y = W) ∧
    (if b * Q ≤ a then 1 / 2 ≤ Q / U ∧ Q / U < 1 ∧
      (3 * (Q / U) ^ 2 - 4 * (Q / U) + 2) * W ≤ welfare a b c x else welfare a b c x = W) := by
  classical
  let Q := ∑ i, x i
  let U := (a - c j) / b
  let W := (a - c j) ^ 2 / (2 * b)
  have up : 0 < U := div_pos (sub_pos.mpr live) hb
  have hu : U * b = a - c j := div_mul_cancel₀ _ hb.ne'
  have wu : W = b * U ^ 2 / 2 := by dsimp [W, U]; field_simp
  refine ⟨opt_upper a b hb c j hj (hc j), ?_, ?_⟩
  · let y (i : I) := if i = j then U else 0
    have sum : ∑ i, y i = U := by simp [y]
    have cost : ∑ i, c i * y i = c j * U := by simp [y, mul_ite]
    refine ⟨y, fun i => by dsimp [y]; split_ifs <;> positivity, ?_⟩
    unfold welfare; rw [sum, min_eq_left ((le_div_iff₀ hb).mpr (by linarith [hc j])), cost]
    change _ = W; rw [wu]; nlinarith [congrArg (· * U) hu]
  · change if b * Q ≤ a then _ else _
    split_ifs with low
    · have best := foc a b hb c x hx low
      let p := a - b * Q
      have br (i : I) : p - c i ≤ b * x i ∧ (0 < x i → p - c i = b * x i) := best i
      have le (i) : x i ≤ Q := single_le_sum (fun k _ => hx.1 k) (mem_univ i)
      have ge : U ≤ 2 * Q := by nlinarith [mul_le_mul_of_nonneg_left (le j) hb.le, (br j).1,
        show p = a - b * Q from rfl]
      have qual : ∃ i, 0 < x i := by
        by_contra! bad
        have zero : Q = 0 := sum_eq_zero fun i _ => le_antisymm (bad i) (hx.1 i)
        linarith
      obtain ⟨k, hk⟩ := qual
      have minlt : c j < p := by nlinarith [(br k).2 hk, hj k, mul_pos hb hk]
      have posj : 0 < x j := by nlinarith [(br j).1]
      have rj := (br j).2 posj
      have xb : x j = U - Q := by
        apply (mul_left_cancel₀ hb.ne'); dsimp only [p] at rj; linarith
      have id (i) : c i * x i = p * x i - b * (x i) ^ 2 := by
        rcases eq_or_lt_of_le (hx.1 i) with h | h
        · rw [← h]; ring
        · nlinarith [congrArg (· * x i) ((br i).2 h)]
      have welf : welfare a b c x = b * Q ^ 2 / 2 + b * ∑ i, (x i) ^ 2 := by
        unfold welfare; change a * min Q (a / b) - _ - _ = _
        rw [min_eq_left ((le_div_iff₀ hb).mpr (by linarith))]
        simp_rw [id]; rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; dsimp only [p, Q]; ring
      have sq := single_le_sum (fun i (_ : i ∈ univ) => sq_nonneg (x i)) (mem_univ j)
      change 1 / 2 ≤ Q / U ∧ Q / U < 1 ∧ (3 * (Q / U) ^ 2 - 4 * (Q / U) + 2) * W ≤ welfare a b c x
      refine ⟨(le_div_iff₀ up).mpr (by linarith), (div_lt_one up).mpr (by linarith), ?_⟩
      rw [wu, welf, xb] at *
      have e : (3 * (Q / U) ^ 2 - 4 * (Q / U) + 2) * (b * U ^ 2 / 2) =
          b * Q ^ 2 / 2 + b * (U - Q) ^ 2 := by
        field_simp; ring
      rw [e]; linarith [mul_le_mul_of_nonneg_left sq hb.le]
    · have zc (i) : c i * x i = 0 := by
        have opt := hx.2 i 0 le_rfl
        change _ ≤ x i * (max (a - b * Q) 0 - c i) at opt
        rw [zero_mul, max_eq_right (show a - b * Q ≤ 0 by linarith)] at opt
        nlinarith [mul_nonneg (hc i) (hx.1 i)]
      have cj : c j = 0 := by
        by_contra ne
        have pos := lt_of_le_of_ne (hc j) (Ne.symm ne)
        have zero : Q = 0 := sum_eq_zero fun i _ =>
          (mul_eq_zero.mp (zc i)).resolve_left (ne_of_gt (pos.trans_le (hj i)))
        rw [zero, mul_zero] at low
        exact low ha.le
      unfold welfare; change a * min Q (a / b) - _ - _ = W
      rw [min_eq_right ((div_le_iff₀ hb).mpr (by linarith)), sum_eq_zero fun i _ => zc i]
      dsimp only [W]; rw [cj]; field_simp; ring

/-- **Every Cournot equilibrium earns at least two thirds of optimal welfare.**
In a finite nonempty oligopoly, all sellers choose nonnegative real quantities. Price at total
output $Q$ is $\max\{a-bQ,0\}$ with $a,b>0$. Each seller has a constant nonnegative unit cost,
and at least one has cost strictly below $a$. For any pure Nash equilibrium and any other
nonnegative production profile, twice the latter's welfare is at most three times equilibrium
welfare. Welfare is the area under inverse demand less the sum of production costs.

Source: Tsitsiklis and Xu, [arXiv:1203.6675v1](https://arxiv.org/pdf/1203.6675),
29 March 2012, §4, Theorem 1(d), p. 15; this is the constant-marginal-cost case. -/
theorem two_thirds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c x : I → ℝ)
    (hc : ∀ i, 0 ≤ c i) (prof : ∃ i, c i < a) (hx : IsEquilibrium a b c x)
    (y : I → ℝ) (hy : ∀ i, 0 ≤ y i) : 2 * welfare a b c y ≤ 3 * welfare a b c x := by
  obtain ⟨i, hi⟩ := prof
  obtain ⟨j, _, hj⟩ := univ.exists_min_image c ⟨i, mem_univ i⟩
  obtain ⟨upper, _, h⟩ := equilibrium_welfare_bound ha hb c x hc j (fun t => hj t (mem_univ _))
    ((hj i (mem_univ _)).trans_lt hi) hx
  let W := (a - c j) ^ 2 / (2 * b)
  let z := (∑ i, x i) / ((a - c j) / b)
  have pos : 0 ≤ W := by dsimp [W]; positivity
  have H : welfare a b c y ≤ W := upper y hy
  split_ifs at h
  · obtain ⟨_, _, h⟩ := h; change (3 * z ^ 2 - 4 * z + 2) * W ≤ _ at h
    nlinarith [mul_nonneg (sq_nonneg (3 * z - 2)) pos]
  · change welfare a b c x = W at h; linarith

private theorem certificate {a b : ℝ} (hb : 0 < b) (c x : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hx : ∀ i, 0 ≤ x i) (p : 0 ≤ a - b * ∑ i, x i)
    (foc : ∀ i, a - b * (∑ j, x j) - c i = b * x i) : IsEquilibrium a b c x := by
  refine ⟨hx, fun i z hz => ?_⟩
  let Q := ∑ j, x j
  change z * (max (a - b * (Q - x i + z)) 0 - c i) ≤ x i * (max (a - b * Q) 0 - c i)
  rw [max_eq_left p]; have F : a - b * Q - c i = b * x i := foc i
  by_cases h : 0 ≤ a - b * (Q - x i + z)
  · rw [max_eq_left h]; have gap := mul_nonneg hb.le (sq_nonneg (z - x i))
    have raw : profit a b (c i) (x i) (Q - x i) - profit a b (c i) z (Q - x i) =
        b * (z - x i) ^ 2 := by
      unfold profit; nlinarith [congrArg (· * (z - x i)) F]
    unfold profit at raw; linarith only [raw, gap]
  · rw [max_eq_right (le_of_not_ge h), F]; nlinarith [mul_nonneg hz (hc i), mul_nonneg (hx i)
      (mul_nonneg hb.le (hx i))]

/-- **The Cournot efficiency curve is sharp even with constant marginal costs.**
Given a real $z$ with $1/2\le z<1$ and any real tolerance $\varepsilon>0$, there is a finite
quantity-setting market with price $\max\{1-Q,0\}$, a zero-cost seller and finitely many other
sellers with nonnegative unit costs. It has a pure equilibrium with total output $z$. Its
welfare divided by the optimal welfare of $1/2$ is below $3z^2-4z+2+\varepsilon$. In
particular, setting $z=2/3$ rules out a larger uniform efficiency guarantee.

Source: Tsitsiklis and Xu, [arXiv:1203.6675v1](https://arxiv.org/pdf/1203.6675),
29 March 2012, §4, Theorem 1(c)–(d), p. 15. The explicit normalized family is proved here. -/
theorem sharp_efficiency_curve {z ε : ℝ} (hz : 1 / 2 ≤ z) (hz' : z < 1) (he : 0 < ε) :
    ∃ (n : ℕ) (c x : Option (Fin n) → ℝ), 0 < n ∧ c none = 0 ∧ (∀ i, 0 ≤ c i) ∧
      IsEquilibrium 1 1 c x ∧ (∑ i, x i) = z ∧
      IsGreatest {v | ∃ y : Option (Fin n) → ℝ, (∀ i, 0 ≤ y i) ∧ welfare 1 1 c y = v} (1 / 2) ∧
      welfare 1 1 c x / (1 / 2) < 3 * z ^ 2 - 4 * z + 2 + ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / (1 - z)) (2 / ε))
  have hn₁ := (le_max_left _ _).trans_lt hn
  have hn₂ := (le_max_right _ _).trans_lt hn
  have nz : 0 < (n : ℝ) := (div_pos (by norm_num : (0 : ℝ) < 2) he).trans hn₂
  let u := (2 * z - 1) / n
  have un : u * n = 2 * z - 1 := div_mul_cancel₀ _ nz.ne'
  have up : 0 ≤ u := div_nonneg (by linarith) nz.le
  have ul : u ≤ 1 - z :=
    (div_le_iff₀ nz).mpr (by nlinarith [(div_lt_iff₀ (sub_pos.mpr hz')).mp hn₁])
  let c : Option (Fin n) → ℝ := fun i => i.elim 0 (fun _ => 1 - z - u)
  let x : Option (Fin n) → ℝ := fun i => i.elim (1 - z) (fun _ => u)
  have nonneg (i) : 0 ≤ c i := by cases i <;> dsimp [c] <;> linarith
  have sum : ∑ i, x i = z := by rw [Fintype.sum_option]; simp [x, nsmul_eq_mul]; linarith
  have C : ∑ i, c i * x i = (2 * z - 1) * (1 - z - u) := by
    rw [Fintype.sum_option]; simp [c, x, nsmul_eq_mul]; nlinarith [congrArg (·*(1 - z - u)) un]
  refine ⟨n, c, x, by exact_mod_cast nz, rfl, nonneg,?_, sum,?_,?_⟩
  · apply certificate (by norm_num) _ _ nonneg
    · intro i; cases i <;> dsimp [x] <;> linarith
    · rw [sum]; linarith
    · intro i; rw [sum]; cases i <;> dsimp [x, c] <;> ring
  · let y : Option (Fin n) → ℝ := fun i => i.elim 1 (fun _ => 0)
    refine ⟨⟨y, fun i => by cases i <;> norm_num [y],?_⟩,?_⟩
    · norm_num [welfare, Fintype.sum_option, c, y]
    · rintro v ⟨y, hy, rfl⟩; simpa [c] using
        (opt_upper 1 1 (by norm_num) c none (fun i => nonneg i) le_rfl y hy)
  · have ub : u ≤ 1 / n := (div_le_div_iff_of_pos_right nz).mpr (by linarith)
    have err : 2 * u < ε := by
      have := (div_lt_iff₀ he).mp hn₂
      have := (div_lt_iff₀ nz).mpr (show (2:ℝ) < ε * n by linarith)
      calc 2 * u ≤ 2 * (1 / (n : ℝ)) := by linarith
           _ = 2 / (n : ℝ) := by ring
           _ < ε := this
    unfold welfare; rw [sum, C]; simp only [div_one, min_eq_left hz'.le]
    nlinarith [mul_nonneg (show 0 ≤ 1 - z by linarith) up]

end MathlibExt.Economics.Cournot.LinearEfficiency
