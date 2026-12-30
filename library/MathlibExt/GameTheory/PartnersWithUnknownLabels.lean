/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MatrixGameSymmetry

/-! # Agreeing with a stranger

Two partners share one payoff. A pair trained together may settle on an arbitrary convention, such
as always pulling the second lever, and fail with a partner trained elsewhere, whose convention is
another one of the equivalent ones. Which strategies work with a stranger who knows the game but not
the labels?

A finite group $G$ acts on the actions of both partners. Meeting a stranger, each partner's strategy
is relabelled by its own element of $G$, drawn uniformly and independently. When the group consists
of symmetries of the game, relabellings that do not change the payoff, a stranger cannot tell the
relabelled conventions apart.

* `strangerPayoff`: the payoff with a stranger,
  $U_s(x, y) = \frac{1}{|G|^2} \sum_{g, h} U(x \circ R_g, y \circ C_h)$.
* `strangerPayoff_eq_orbitAverage`: $U_s(x, y) = U(\bar x, \bar y)$, with $\bar x$ the average of
  the relabellings of $x$; this needs no symmetry of the payoff. So $U_s = U$ for two invariant
  strategies, and also, for a symmetric payoff, when only one of them is invariant.
* `exists_orbit_pair_isMax`: some pair of laws, each uniform on the orbit of one action, is best
  with strangers among all pairs, and its ordinary payoff is at least that of every invariant pair.
* `best_stranger_value_levers`: both partners pull a lever, one of $n \ge 1$ equivalent levers of
  payoff $1$ or a special lever of payoff $r$, and are paid when they pull the same one. For the
  relabellings of the $n$ levers, a convention on one of them gets $1$ together and $1/n$ with a
  stranger, the special lever gets $r$ in both cases, and no pair gets more than $\max(r, 1/n)$
  with a stranger.

**Reading.** A convention that a symmetry could exchange for another one is averaged with the
others when meeting a stranger; only what every relabelling preserves keeps its value. With levers
and $1/n < r < 1$ the best choice with a stranger is the worse but recognizable lever. Nothing is
claimed on games with several moves or messages, on learning, or on approximate symmetries.

## References

* H. Hu, A. Lerer, A. Peysakhovich and J. Foerster, *"Other-Play" for Zero-Shot Coordination*, ICML
  2020 (not read; unverified)
-/

@[expose] public section

open Matrix Convexity Finset
open scoped BigOperators
open MathlibExt.GameTheory.MatrixGameSymmetry (orbitAverage payoff_pullback)

namespace MathlibExt.GameTheory.PartnersWithUnknownLabels

variable {I J G : Type*} [Fintype I] [Fintype J] [Group G] [Fintype G]

/-- **The payoff with a stranger.** Let $I$ and $J$ be finite sets of actions, $u$ a real payoff on
$I \times J$ and $G$ a finite group acting on $I$ and on $J$ by permutations $R_g$ and $C_g$. Each
partner's strategy is relabelled by its own element of $G$, drawn uniformly and independently: for
mixed strategies $x$ and $y$,
$$U_s(x, y) = \frac{1}{|G|^2} \sum_{g, h \in G} \sum_{i, j} x(R_g i)\, u(i, j)\, y(C_h j).$$

Source: introduced here. Background: H. Hu, A. Lerer, A. Peysakhovich and J. Foerster, *"Other-Play"
for Zero-Shot Coordination*, ICML 2020 (not read; unverified). -/
noncomputable def strangerPayoff (A : Matrix I J ℝ) (R : G →* Equiv.Perm I)
    (C : G →* Equiv.Perm J) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) : ℝ :=
  𝔼 g : G, 𝔼 h : G, (x.weights ∘ R g) ⬝ᵥ (A *ᵥ (y.weights ∘ C h))

/-! ### Averages of relabelled strategies -/

-- The weights of the average of the relabellings of a strategy.
private theorem average_weights (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I) (i : I) :
    (orbitAverage R x).weights i = 𝔼 g : G, x.weights (R g i) := by
  unfold orbitAverage
  exact StdSimplex.ofWeights_weights ..

-- The average of the relabellings is invariant.
private theorem average_invariant (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I) (h : G) (i : I) :
    (orbitAverage R x).weights (R h i) = (orbitAverage R x).weights i := by
  rw [average_weights, average_weights]
  apply Fintype.expect_equiv (Equiv.mulRight h)
  intro g
  change x.weights (R g (R h i)) = x.weights (R (g * h) i)
  rw [map_mul]
  rfl

-- An invariant strategy is its own average.
private theorem average_of_invariant (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I)
    (hx : ∀ g i, x.weights (R g i) = x.weights i) :
    ⇑(orbitAverage R x).weights = ⇑x.weights := by
  funext i
  rw [average_weights]
  simp only [hx, Fintype.expect_const]

/-- **The payoff with a stranger is $U_s(x, y) = U(\bar x, \bar y)$, where the averages $\bar x$ and
$\bar y$ of the relabellings are invariant; it equals $U(x, y)$ when both strategies are invariant,
and also if the payoff is invariant and one of the two strategies is invariant.** Let $I$ and $J$ be
finite sets of actions of two partners, $u$ a real payoff on $I \times J$ that both receive, and $G$
a finite group acting on $I$ and on $J$ by permutations $R_g$ and $C_g$. For mixed strategies $x$ on
$I$ and $y$ on $J$ let $U(x, y) = \sum_{i,j} x(i)\, u(i, j)\, y(j)$, and let $\bar x(i)$ be the
average of $x(R_g i)$ over $g \in G$, and $\bar y$ likewise. Let $U_s$ be the payoff with a
stranger, in which each strategy is relabelled by its own element of $G$, drawn uniformly and
independently. Then:

1. $U_s(x, y) = U(\bar x, \bar y)$;
2. $\bar x(R_g i) = \bar x(i)$ for every $g$ and $i$;
3. $\bar y(C_g j) = \bar y(j)$ for every $g$ and $j$;
4. if $x(R_g i) = x(i)$ and $y(C_g j) = y(j)$ for every $g$, $i$ and $j$, then
   $U_s(x, y) = U(x, y)$;
5. if $u(R_g i, C_g j) = u(i, j)$ for every $g$, $i$ and $j$, and $x$ or $y$ is invariant, then
   $U_s(x, y) = U(x, y)$.

The first three items need no invariance of the payoff.

Source: derived here. Background: H. Hu, A. Lerer, A. Peysakhovich and J. Foerster, *"Other-Play"
for Zero-Shot Coordination*, ICML 2020 (not read; unverified). -/
theorem strangerPayoff_eq_orbitAverage (A : Matrix I J ℝ) (R : G →* Equiv.Perm I)
    (C : G →* Equiv.Perm J) (x : StdSimplex ℝ I) (y : StdSimplex ℝ J) :
    strangerPayoff A R C x y =
      (orbitAverage R x).weights ⬝ᵥ (A *ᵥ (orbitAverage C y).weights) ∧
    (∀ g i, (orbitAverage R x).weights (R g i) = (orbitAverage R x).weights i) ∧
    (∀ g j, (orbitAverage C y).weights (C g j) = (orbitAverage C y).weights j) ∧
    ((∀ g i, x.weights (R g i) = x.weights i) → (∀ g j, y.weights (C g j) = y.weights j) →
      strangerPayoff A R C x y = x.weights ⬝ᵥ (A *ᵥ y.weights)) ∧
    ((∀ g i j, A (R g i) (C g j) = A i j) →
      ((∀ g i, x.weights (R g i) = x.weights i) ∨ ∀ g j, y.weights (C g j) = y.weights j) →
      strangerPayoff A R C x y = x.weights ⬝ᵥ (A *ᵥ y.weights)) := by
  have h1 : strangerPayoff A R C x y =
      (orbitAverage R x).weights ⬝ᵥ (A *ᵥ (orbitAverage C y).weights) := by
    simp only [strangerPayoff, dotProduct, mulVec, Function.comp_apply, average_weights]
    simp only [mul_expect, expect_mul, ← expect_sum_comm]
    exact expect_comm _ _ _
  refine ⟨h1, average_invariant R x, average_invariant C y, fun hx hy ↦ ?_, fun hA hxy ↦ ?_⟩
  · rw [h1, average_of_invariant R x hx, average_of_invariant C y hy]
  · rcases hxy with hx | hy
    · -- The relabellings of `x` are `x`, and a common relabelling changes nothing.
      have hxg : ∀ g, ⇑x.weights ∘ ⇑(R g) = ⇑x.weights := fun g ↦ funext fun i ↦ hx g i
      have hterm : ∀ h, ⇑x.weights ⬝ᵥ (A *ᵥ (⇑y.weights ∘ ⇑(C h))) =
          x.weights ⬝ᵥ (A *ᵥ y.weights) := fun h ↦ by
        rw [← payoff_pullback A (R h) (C h) (hA h) x y, hxg]
      simp only [strangerPayoff, hxg, hterm, Fintype.expect_const]
    · have hyg : ∀ h, ⇑y.weights ∘ ⇑(C h) = ⇑y.weights := fun h ↦ funext fun j ↦ hy h j
      have hterm : ∀ g, (⇑x.weights ∘ ⇑(R g)) ⬝ᵥ (A *ᵥ ⇑y.weights) =
          x.weights ⬝ᵥ (A *ᵥ y.weights) := fun g ↦ by
        rw [← payoff_pullback A (R g) (C g) (hA g) x y, hyg]
      simp only [strangerPayoff, hyg, hterm, Fintype.expect_const]

-- The average of the relabellings of a strategy is the mixture, with its weights, of the averages
-- of the relabellings of the point masses.
private theorem average_eq_sum (R : G →* Equiv.Perm I) (x : StdSimplex ℝ I) :
    ⇑(orbitAverage R x).weights =
      ∑ a, x.weights a • ⇑(orbitAverage R (StdSimplex.single a)).weights := by
  classical
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, average_weights, mul_expect]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun g _ ↦ ?_
  simp [StdSimplex.single, Finsupp.single_apply]

-- The average of the relabellings of a point mass vanishes off the orbit of its action.
private theorem average_single_off (R : G →* Equiv.Perm I) (a i : I) (hi : ∀ g, R g i ≠ a) :
    (orbitAverage R (.single a)).weights i = 0 := by
  rw [average_weights]
  refine Finset.expect_eq_zero fun g _ ↦ ?_
  simp [StdSimplex.single, (hi g).symm]

/-- **For nonempty action sets, some pair of uniform laws on orbits of one action each is best with
strangers among all pairs, and best in ordinary payoff among all invariant pairs.** Let $I$ and $J$
be finite sets of actions of two partners, $u$ a real payoff on $I \times J$ that both receive, and
$G$ a finite group acting on $I$ and on $J$ by permutations $R_g$ and $C_g$. For mixed strategies
$x$ on $I$ and $y$ on $J$ let $U(x, y) = \sum_{i,j} x(i)\, u(i, j)\, y(j)$, and let $\bar x(i)$ be
the average of $x(R_g i)$ over $g \in G$, and $\bar y$ likewise. Let $U_s$ be the payoff with a
stranger. For an action $a$, the average of the relabellings of the point mass at $a$ is invariant
and vanishes outside the orbit of $a$, so it is the uniform law on that orbit. There are actions
$a \in I$ and $b \in J$ such that, with $x^*$ and $y^*$ these averages for $a$ and $b$:

1. $x^*(i) = 0$ when $R_g i \ne a$ for every $g$, and $y^*(j) = 0$ when $C_g j \ne b$ for every $g$;
2. $U_s(x, y) \le U_s(x^*, y^*)$ for all mixed strategies $x$ and $y$;
3. $U_s(x^*, y^*) = U(x^*, y^*)$;
4. $U(x, y) \le U(x^*, y^*)$ for all invariant mixed strategies $x$ and $y$.

No invariance of the payoff is needed.

Source: derived here. Background: H. Hu, A. Lerer, A. Peysakhovich and J. Foerster, *"Other-Play"
for Zero-Shot Coordination*, ICML 2020 (not read; unverified). -/
theorem exists_orbit_pair_isMax [Nonempty I] [Nonempty J] (A : Matrix I J ℝ)
    (R : G →* Equiv.Perm I) (C : G →* Equiv.Perm J) :
    ∃ a b, (∀ i, (∀ g, R g i ≠ a) → (orbitAverage R (.single a)).weights i = 0) ∧
      (∀ j, (∀ g, C g j ≠ b) → (orbitAverage C (.single b)).weights j = 0) ∧
      (∀ x y, strangerPayoff A R C x y ≤
        strangerPayoff A R C (orbitAverage R (.single a)) (orbitAverage C (.single b))) ∧
      strangerPayoff A R C (orbitAverage R (.single a)) (orbitAverage C (.single b)) =
        (orbitAverage R (.single a)).weights ⬝ᵥ (A *ᵥ (orbitAverage C (.single b)).weights) ∧
      ∀ x : StdSimplex ℝ I, ∀ y : StdSimplex ℝ J, (∀ g i, x.weights (R g i) = x.weights i) →
        (∀ g j, y.weights (C g j) = y.weights j) →
        x.weights ⬝ᵥ (A *ᵥ y.weights) ≤
          (orbitAverage R (.single a)).weights ⬝ᵥ (A *ᵥ (orbitAverage C (.single b)).weights) := by
  set T : I → J → ℝ := fun a b ↦
    (orbitAverage R (.single a)).weights ⬝ᵥ (A *ᵥ (orbitAverage C (.single b)).weights) with hT
  -- The payoff with strangers is bilinear, with the values `T a b` at pairs of point masses.
  have hbil : ∀ x y, strangerPayoff A R C x y = ∑ a, ∑ b, x.weights a * y.weights b * T a b := by
    intro x y
    rw [(strangerPayoff_eq_orbitAverage A R C x y).1, average_eq_sum R x, average_eq_sum C y,
      mulVec_sum, sum_dotProduct]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, hT]
    ring
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max fun p : I × J ↦ T p.1 p.2
  -- The pair of orbit averages of the point masses has the value `T a b` with strangers.
  have hval : strangerPayoff A R C (orbitAverage R (.single a)) (orbitAverage C (.single b)) =
      T a b := by
    rw [(strangerPayoff_eq_orbitAverage A R C _ _).1,
      average_of_invariant R _ (average_invariant R _),
      average_of_invariant C _ (average_invariant C _)]
  have hle : ∀ x y, strangerPayoff A R C x y ≤ T a b := by
    intro x y
    rw [hbil]
    calc ∑ a', ∑ b', x.weights a' * y.weights b' * T a' b'
        ≤ ∑ a', ∑ b', x.weights a' * y.weights b' * T a b :=
          sum_le_sum fun a' _ ↦ sum_le_sum fun b' _ ↦
            mul_le_mul_of_nonneg_left (hab (a', b')) (mul_nonneg (x.weights_nonneg _)
              (y.weights_nonneg _))
      _ = T a b := by
          simp only [← sum_mul, ← mul_sum, StdSimplex.total_of_fintype, mul_one, one_mul]
  refine ⟨a, b, average_single_off R a, average_single_off C b, fun x y ↦ hval ▸ hle x y, hval,
    fun x y hx hy ↦ ?_⟩
  rw [← (strangerPayoff_eq_orbitAverage A R C x y).2.2.2.1 hx hy]
  exact hle x y

/-- **The relabellings of $n$ levers that keep a special lever.** The actions are the $n$ levers and
one special lever, and a permutation of the $n$ levers acts on them and fixes the special lever.

Source: introduced here. Background: H. Hu, A. Lerer, A. Peysakhovich and J. Foerster, *"Other-Play"
for Zero-Shot Coordination*, ICML 2020 (not read; unverified). -/
def leverRelabel (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Option (Fin n)) where
  toFun σ := Equiv.optionCongr σ
  map_one' := Equiv.optionCongr_refl
  map_mul' σ τ := Equiv.optionCongr_trans τ σ

/-- **With $n \ge 1$ levers of payoff $1$ and one of payoff $r$, for the relabellings of the $n$
levers, a convention on one of the $n$ levers gets $1/n$ with a stranger, the special lever gets
$r$, no pair gets more than $\max(r, 1/n)$ with a stranger, and for $r \le 1$ the best pair together
gets $1$.** Both partners choose one of $n \ge 1$ levers or a special lever. They receive $1$ when
both pull the same one of the $n$ levers, $r$ when both pull the special lever, and $0$ otherwise;
$r$ is any real number. The group of permutations of the $n$ levers acts on the actions of both
partners and fixes the special lever. Let $U$ be the expected payoff of two mixed strategies and
$U_s$ the payoff with a stranger, in which each strategy is relabelled by its own permutation, drawn
uniformly and independently. Then:

1. every permutation preserves the payoff;
2. both partners pulling the first of the $n$ levers get $U = 1$;
3. if $r \le 1$, then $U(x, y) \le 1$ for all mixed strategies;
4. both partners pulling the first of the $n$ levers get $U_s = 1/n$;
5. both partners pulling the special lever get $U_s = r$;
6. $U_s(x, y) \le \max(r, 1/n)$ for all mixed strategies.

Source: derived here. Background: H. Hu, A. Lerer, A. Peysakhovich and J. Foerster, *"Other-Play"
for Zero-Shot Coordination*, ICML 2020 (not read; unverified). -/
theorem best_stranger_value_levers {n : ℕ} (hn : 0 < n) (r : ℝ) :
    let A : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
      fun a b ↦ if a = b then (if a = none then r else 1) else 0
    let R := leverRelabel n
    let lever : StdSimplex ℝ (Option (Fin n)) := .single (some ⟨0, hn⟩)
    let special : StdSimplex ℝ (Option (Fin n)) := .single none
    (∀ g a b, A (R g a) (R g b) = A a b) ∧
    lever.weights ⬝ᵥ (A *ᵥ lever.weights) = 1 ∧
    (r ≤ 1 → ∀ x y : StdSimplex ℝ (Option (Fin n)), x.weights ⬝ᵥ (A *ᵥ y.weights) ≤ 1) ∧
    strangerPayoff A R R lever lever = 1 / n ∧
    strangerPayoff A R R special special = r ∧
    ∀ x y, strangerPayoff A R R x y ≤ max r (1 / n) := by
  classical
  intro A R lever special
  have hR : ∀ g a, R g a = Option.map g a := fun g a ↦ by
    simp [R, leverRelabel, Equiv.optionCongr_apply]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  -- The payoff of two strategies, as a sum over the levers.
  have hpay : ∀ v w : Option (Fin n) → ℝ,
      v ⬝ᵥ (A *ᵥ w) = r * (v none * w none) + ∑ i, v (some i) * w (some i) := by
    intro v w
    simp only [dotProduct, mulVec, A, Fintype.sum_option]
    simp [ite_mul]
    ring
  -- The average of the relabellings of a strategy keeps the weight of the special lever and
  -- spreads the rest evenly over the other levers.
  have hnone : ∀ x : StdSimplex ℝ (Option (Fin n)),
      (orbitAverage R x).weights none = x.weights none := by
    intro x
    rw [average_weights]
    simp [hR]
  have hsome : ∀ (x : StdSimplex ℝ (Option (Fin n))) (i : Fin n),
      (orbitAverage R x).weights (some i) = (1 - x.weights none) / n := by
    intro x i
    have hconst : ∀ j, (orbitAverage R x).weights (some j) = (orbitAverage R x).weights (some i) :=
      fun j ↦ by
        have h := average_invariant R x (Equiv.swap i j) (some i)
        rwa [hR, Option.map_some, Equiv.swap_apply_left] at h
    have htot := (orbitAverage R x).total_of_fintype
    rw [Fintype.sum_option, hnone, sum_congr rfl fun j _ ↦ hconst j, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htot
    field_simp
    linarith
  -- The payoff with strangers.
  have hstr : ∀ x y : StdSimplex ℝ (Option (Fin n)), strangerPayoff A R R x y =
      r * (x.weights none * y.weights none) + (1 - x.weights none) * (1 - y.weights none) / n := by
    intro x y
    rw [(strangerPayoff_eq_orbitAverage A R R x y).1, hpay, hnone, hnone]
    simp only [hsome, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨fun g a b ↦ ?_, ?_, fun hr x y ↦ ?_, ?_, ?_, fun x y ↦ ?_⟩
  · rcases a with _ | i <;> rcases b with _ | j <;> simp [A, hR, (g.injective.eq_iff)]
  · rw [hpay]
    simp [lever, StdSimplex.single, Finsupp.single_apply]
  · rw [hpay]
    have hx := x.total_of_fintype
    rw [Fintype.sum_option] at hx
    have hy1 : ∀ a, y.weights a ≤ 1 := fun a ↦ StdSimplex.weights_apply_le_one ..
    have hxy : 0 ≤ x.weights none * y.weights none :=
      mul_nonneg (x.weights_nonneg none) (y.weights_nonneg none)
    have h1 : r * (x.weights none * y.weights none) ≤ x.weights none := by
      have := mul_le_mul_of_nonneg_right hr hxy
      have := mul_le_of_le_one_right (x.weights_nonneg none) (hy1 none)
      linarith
    have h2 : ∑ i, x.weights (some i) * y.weights (some i) ≤ ∑ i, x.weights (some i) :=
      sum_le_sum fun i _ ↦ by nlinarith [x.weights_nonneg (some i), hy1 (some i)]
    linarith
  · rw [hstr]
    simp [lever, StdSimplex.single]
  · rw [hstr]
    simp [special, StdSimplex.single]
  · rw [hstr]
    set α := x.weights none
    set β := y.weights none
    have hα0 : 0 ≤ α := x.weights_nonneg none
    have hβ0 : 0 ≤ β := y.weights_nonneg none
    have hα1 : α ≤ 1 := StdSimplex.weights_apply_le_one ..
    have hβ1 : β ≤ 1 := StdSimplex.weights_apply_le_one ..
    have hrM : r ≤ max r (1 / n) := le_max_left _ _
    have hnM : 1 / (n : ℝ) ≤ max r (1 / n) := le_max_right _ _
    have hn0 : 0 < 1 / (n : ℝ) := by positivity
    have e : (1 - α) * (1 - β) / n = (1 - α) * (1 - β) * (1 / n) := by ring
    rw [e]
    have hab : 0 ≤ α * β := mul_nonneg hα0 hβ0
    have hab' : 0 ≤ (1 - α) * (1 - β) := mul_nonneg (by linarith) (by linarith)
    have hs : α * β + (1 - α) * (1 - β) ≤ 1 := by
      nlinarith [mul_nonneg hα0 (sub_nonneg.2 hβ1), mul_nonneg hβ0 (sub_nonneg.2 hα1)]
    have h1 := mul_le_mul_of_nonneg_left hrM hab
    have h2 := mul_le_mul_of_nonneg_left hnM hab'
    have h3 := mul_le_mul_of_nonneg_left hs (hn0.le.trans hnM)
    linear_combination h1 + h2 + h3

end MathlibExt.GameTheory.PartnersWithUnknownLabels
