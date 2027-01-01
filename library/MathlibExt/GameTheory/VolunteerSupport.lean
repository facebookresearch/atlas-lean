/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Which participants mix in a volunteering game? -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.VolunteerSupport

open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Expected payoff in the volunteering game.** Player $i$ abstains with probability $r$
while every other player $j$ abstains independently with probability $q_j$. A volunteer gets
$1-θ_i$; an abstainer gets $1$ unless every other player abstains, and $0$ then. The value is
$r(1-\prod_{j≠i}q_j)+(1-r)(1-θ_i)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks for the symmetric
solution with rewards 1000 and 1500. The heterogeneous normalization is defined here. -/
def payoff (θ q : I → ℝ) (i : I) (r : ℝ) : ℝ :=
  r * (1 - ∏ j ∈ univ.erase i, q j) + (1 - r) * (1 - θ i)

/-- **Payoff change from a unilateral deviation.** For all real $θ$, $q$ and $r$, switching
player $i$'s abstention probability from $q_i$ to $r$ changes `payoff` by
$(r-q_i)(θ_i-\prod_{j≠i}q_j)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks for the symmetric
solution with rewards 1000 and 1500. The heterogeneous normalization is defined here. -/
theorem payoff_sub (θ q : I → ℝ) (i : I) (r : ℝ) :
    payoff θ q i r - payoff θ q i (q i) = (r - q i) * (θ i - ∏ j ∈ univ.erase i, q j) := by
  unfold payoff; ring

/-- **Nash conditions for independent volunteers.** The profile $q$ of abstention
probabilities satisfies `Nash θ q` when, for every player $i$ and every $r∈[0,1]$,
$(r-q_i)(θ_i-\prod_{j≠i}q_j)≤0$. By `nash_iff_payoff`, this says that no player raises
their `payoff` by switching to any abstention probability in $[0,1]$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks for the symmetric
solution with rewards 1000 and 1500. The heterogeneous normalization is defined here. -/
def Nash (θ q : I → ℝ) : Prop := ∀ i, ∀ r ∈ Set.Icc (0 : ℝ) 1,
  (r - q i) * (θ i-∏ j ∈ univ.erase i, q j) ≤ 0

/-- **`Nash` is the mixed Nash condition for `payoff`.** For all real $θ$ and $q$,
`Nash θ q` holds iff for every player $i$ and every $r∈[0,1]$,
`payoff θ q i r ≤ payoff θ q i (q i)`.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks for the symmetric
solution with rewards 1000 and 1500. The heterogeneous normalization is defined here. -/
theorem nash_iff_payoff (θ q : I → ℝ) :
    Nash θ q ↔ ∀ i, ∀ r ∈ Set.Icc (0 : ℝ) 1, payoff θ q i r ≤ payoff θ q i (q i) := by
  refine forall_congr' fun i => forall₂_congr fun r _ => ?_
  rw [← sub_nonpos (a := payoff θ q i r), payoff_sub]

private theorem support {q t f : ℝ} :
    (∀ r ∈ Set.Icc (0 : ℝ) 1, (r - q) * (t - f) ≤ 0) ↔
      (0 < q → f ≤ t) ∧ (q < 1 → t ≤ f) := by
  constructor
  · intro h; constructor
    · intro pos; by_contra! bad; have := h 0 (by constructor <;> norm_num)
      nlinarith [mul_pos pos (sub_pos.mpr bad)]
    · intro small; by_contra! bad; have := h 1 (by constructor <;> norm_num)
      exact (mul_pos (sub_pos.mpr small) (sub_pos.mpr bad)).not_ge this
  · rintro ⟨a, b⟩ r hr; rcases lt_trichotomy r q with lt|eq|lt
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lt.le)
        (sub_nonneg.mpr (a (hr.1.trans_lt lt)))
    · simp [eq]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lt.le)
        (sub_nonpos.mpr (b (lt.trans_le hr.2)))

/-- **Equilibrium support when nobody volunteers surely.** Let each player in a finite set
abstain independently with probability $0<q_i≤1$ and write $F=\prod_i q_i$. For real
thresholds $θ_i$, Nash play is equivalent to $F≤θ_i$ for every inactive player ($q_i=1$)
and $F=θ_iq_i$ for every mixing player ($q_i<1$). For a nonempty mixing set $S$ this implies
$F^{|S|-1}=\prod_{i∈S}θ_i$, with exponent zero when $S$ is a singleton.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks about symmetric play
for common rewards. The support test and product identity for unequal rewards are proved here. -/
theorem failure_product (θ q : I → ℝ) (hp : ∀ i, 0 < q i) (hq : ∀ i, q i ≤ 1) :
    let F := ∏ i, q i
    let S := univ.filter (fun i => q i < 1)
    (Nash θ q ↔ ∀ i, (q i = 1 → F ≤ θ i) ∧ (q i < 1 → F = θ i * q i)) ∧
    (Nash θ q → S.Nonempty → F ^ (S.card - 1) = ∏ i ∈ S, θ i) := by
  classical
  intro F S
  have factor (i : I) : (∏ j ∈ univ.erase i, q j) * q i = F := prod_erase_mul _ _ (mem_univ i)
  have iffN : Nash θ q ↔ ∀ i, (q i = 1 → F ≤ θ i) ∧ (q i<1 → F=θ i * q i) := by
    constructor
    · intro h i; have pair := (support (q := q i)).1 (h i)
      have le := pair.1 (hp i); constructor
      · intro eq; simpa [← factor i, eq] using le
      · intro lt; rw [← factor i, le_antisymm le (pair.2 lt)]
    · intro h i; apply (support (q := q i)).2; rcases (hq i).lt_or_eq with lt|eq
      · have same := (h i).2 lt; rw [← factor i] at same
        have e := mul_right_cancel₀ (hp i).ne' same; simp [e]
      · have le := (h i).1 eq; rw [← factor i, eq, mul_one] at le
        exact ⟨fun _ => le, by simp [eq]⟩
  refine ⟨iffN, ?_⟩; intro ne active
  have prodq : (∏ i ∈ S, q i)=F := by
    apply prod_subset (subset_univ _); intro i _ hi
    by_contra neq; exact hi (mem_filter.mpr ⟨mem_univ i, lt_of_le_of_ne (hq i) neq⟩)
  have idn : F ^ S.card = (∏ i ∈ S, θ i) * F := by
    calc
      _ = ∏ _i ∈ S, F := by simp
      _ = ∏ i ∈ S, (θ i * q i) := by
        apply prod_congr rfl; intro i hi; exact ((iffN.1 ne) i).2 (mem_filter.mp hi).2
      _ = _ := by rw [prod_mul_distrib, prodq]
  have pos : 0 < F := prod_pos fun i _ => hp i
  have ct := card_pos.mpr active; have k : S.card = S.card - 1 + 1 := by omega
  nth_rw 1 [k] at idn; rw [pow_succ] at idn; exact mul_right_cancel₀ pos.ne' idn

/-- **A certain volunteer excludes all others.** On a finite population let each threshold
lie strictly between zero and one, and let $q_i$ be the independent abstention probabilities.
If a specified participant abstains with probability zero, the profile is Nash exactly when
every other participant abstains with probability one. This includes a lone participant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.7, p. 95, asks about a symmetric
mixed equilibrium. The certain-volunteer branch for thresholds strictly between zero and one
is proved here. -/
theorem certain (θ q : I → ℝ) (ht : ∀ i, 0 < θ i ∧ θ i < 1)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (k : I) (hk : q k = 0) :
    Nash θ q ↔ ∀ i ≠ k, q i = 1 := by
  have miss (i : I) (ne : i ≠ k) : (∏ j ∈ univ.erase i, q j)=0 :=
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne, mem_univ k⟩) hk
  constructor
  · intro h i ne; by_contra bad; have lt := lt_of_le_of_ne (hq i).2 bad
    have le := ((support (q := q i)).1 (h i)).2 lt; rw [miss i ne] at le; linarith [(ht i).1]
  · intro other i; apply (support (q := q i)).2; by_cases same : i=k
    · subst i; have ones : (∏ j ∈ univ.erase k, q j)=1 :=
        prod_eq_one fun j hj => other j (mem_erase.mp hj).1
      simp [hk, ones, (ht k).2.le]
    · simp [other i same, miss i same, (ht i).1.le]

end MathlibExt.GameTheory.VolunteerSupport
