/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Tactic

/-!
# A team against an adversary: what a common random draw is worth

Teammates must all choose the same one of $k$ options without talking to each other, while an
adversary tries to guess that option; the team wins when all choose the same option and the guess
is another one. How much can the team be sure to win when its members draw their choices from a
common random source, and how much when each member draws on its own?

* `correlatedGuarantee`: the guarantee $\min_a \sum_{b \ne a} \mu(b, \dots, b)$ of a distribution
  $\mu$ of the members' choices.
* `independentGuarantee`: the guarantee $\min_a \sum_{b \ne a} \prod_i x_i(b)$ of mixed strategies
  $x_i$ drawn independently.
* `isGreatest_correlatedGuarantee`: with $n \ge 1$ members and $k \ge 1$ options, the largest
  correlated guarantee is $(k - 1)/k$.
* `isGreatest_independentGuarantee_one`: one member alone guarantees exactly $(k - 1)/k$.
* `isGreatest_independentGuarantee_two`: two independent members guarantee exactly $1/4$ for every
  $k \ge 2$, and an adversary who draws its guess from the first member's strategy holds them to
  at most $1/4$ on average.
* `isGreatest_independentGuarantee_two_options`: $n$ independent members with two options
  guarantee exactly $2^{-n}$.

**Reading.** For two members and $k \ge 2$ options, a common random draw raises the guarantee from
$1/4$ to $(k - 1)/k$: to $1/2$ for two options and towards $1$ as $k$ grows, while for independent
members more options do not help at all. With two options a common draw gives $1/2$ to every team of
$n \ge 1$ members, and independent members guarantee only $2^{-n}$. A single member has nothing to
coordinate: it guarantees $(k - 1)/k$ either way.

Nothing is claimed for independent teams of $n \ge 3$ members with $k \ge 3$ options.

## References

* B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and Economic Behavior 21 (1997).
* N. Basilico, A. Celli, G. De Nittis and N. Gatti, *Team-maxmin equilibrium: efficiency bounds and
  algorithms*, AAAI Conference on Artificial Intelligence (2017).
-/

@[expose] public section

namespace MathlibExt.GameTheory.TeamAgainstAdversary

open Finset Convexity

variable {n k : ℕ}

/-- **The guarantee of a correlated team strategy: the least, over the adversary's guesses $a$, of
the total probability of the profiles in which every member chooses the same option $b \ne a$.** For
$k \ge 1$ options and a probability distribution $\mu$ on the profiles of choices of $n$ members,
the value is $\min_a \sum_{b \ne a} \mu(b, \dots, b)$, where $(b, \dots, b)$ is the profile in which
every member chooses $b$. For $n \ge 1$ it stands for the least probability, over the adversary's
guesses $a$, that all members choose the same option and that this option is not $a$, when the
profile is drawn from $\mu$, for example by a common random draw; for $n = 0$ there is one profile,
every option names it, and the value is $k - 1$.

Source: in substance, the play of a team against an adversary, with or without correlation between
the members, is the subject of B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and
Economic Behavior 21 (1997). Written here as notation for this game. -/
noncomputable def correlatedGuarantee [NeZero k] (μ : StdSimplex ℝ (Fin n → Fin k)) : ℝ :=
  univ.inf' univ_nonempty fun a => ∑ b ∈ univ.erase a, μ.weights fun _ => b

/-- **The guarantee of independent team strategies: the least, over the adversary's guesses $a$, of
$\sum_{b \ne a} \prod_i x_i(b)$.** For $k \ge 1$ options and mixed strategies $x_1, \dots, x_n$ of
the $n$ members, the value is $\min_a \sum_{b \ne a} \prod_i x_i(b)$. For $n \ge 1$ it stands for
the least probability, over the adversary's guesses $a$, that all members choose the same option and
that this option is not $a$, when each member $i$ draws its option from $x_i$ independently of the
others; for $n = 0$ the empty product is $1$ and the value is $k - 1$.

Source: in substance, the play of a team against an adversary, with or without correlation between
the members, is the subject of B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and
Economic Behavior 21 (1997). Written here as notation for this game. -/
noncomputable def independentGuarantee [NeZero k] (x : Fin n → StdSimplex ℝ (Fin k)) : ℝ :=
  univ.inf' univ_nonempty fun a => ∑ b ∈ univ.erase a, ∏ i, (x i).weights b

/-! ### Minima and averages -/

-- The minimum of `k` numbers is at most their mean.
private lemma inf'_le_average [NeZero k] (f : Fin k → ℝ) :
    univ.inf' univ_nonempty f ≤ (∑ a, f a) / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  rw [le_div_iff₀ hk]
  calc univ.inf' univ_nonempty f * k = ∑ _a : Fin k, univ.inf' univ_nonempty f := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ a, f a := sum_le_sum fun a _ => inf'_le f (mem_univ a)

-- The number of options other than `a`.
private lemma card_erase_eq [NeZero k] (a : Fin k) : ((univ.erase a).card : ℝ) = k - 1 := by
  rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)), Nat.cast_one]

/-! ### Documented results -/

/-- **A team of $n \ge 1$ members whose choices are drawn from a common distribution can guarantee
to win with probability $(k - 1)/k$ against an adversary who guesses one of $k \ge 1$ options, and
no distribution guarantees more.** A team of $n$ members plays against an adversary over $k \ge 1$
options: each member chooses an option, the adversary guesses one option $a$, and the team wins when
all members choose the same option $b$ and $b \ne a$. Let $n \ge 1$. For a probability distribution
$\mu$ on the profiles of the members' choices let $G(\mu) = \min_a \sum_{b \ne a} \mu(b, \dots, b)$,
where $(b, \dots, b)$ is the profile in which every member chooses $b$. Then $G(\mu) \le (k - 1)/k$
for every $\mu$, with equality for the distribution that gives probability $1/k$ to each profile
$(b, \dots, b)$.

Source: in substance, the play of a team against an adversary, with or without correlation between
the members, is the subject of B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and
Economic Behavior 21 (1997). Derived here: the value $(k - 1)/k$, with its proof. -/
theorem isGreatest_correlatedGuarantee [NeZero n] [NeZero k] :
    IsGreatest (Set.range (correlatedGuarantee (n := n) (k := k))) (((k : ℝ) - 1) / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hinj : Function.Injective fun b : Fin k => fun _ : Fin n => b :=
    fun b c h => congrFun h 0
  refine ⟨⟨(StdSimplex.barycenter (K := ℝ) (M := Fin k)).map fun b => fun _ => b, ?_⟩, ?_⟩
  · apply le_antisymm
    · obtain ⟨a⟩ : Nonempty (Fin k) := inferInstance
      refine (inf'_le _ (mem_univ a)).trans (le_of_eq ?_)
      simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hinj,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, sum_const, nsmul_eq_mul,
        card_erase_eq]
      field_simp
    · refine le_inf' _ _ fun a _ => le_of_eq ?_
      simp only [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective hinj,
        StdSimplex.weights_barycenter_apply, Fintype.card_fin, sum_const, nsmul_eq_mul,
        card_erase_eq]
      field_simp
  · rintro _ ⟨μ, rfl⟩
    set w : Fin k → ℝ := fun b => μ.weights fun _ => b
    have hw : ∑ b, w b ≤ 1 := by
      have h1 := μ.total_of_fintype
      rw [← h1, ← sum_image (f := μ.weights) (s := univ) (g := fun b : Fin k => fun _ : Fin n => b)
        (fun b _ c _ h => hinj h)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => μ.weights_nonneg σ
    refine (inf'_le_average _).trans ?_
    change (∑ a, ∑ b ∈ univ.erase a, w b) / k ≤ _
    simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_div_iff_of_pos_right hk]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
    nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hk1)]

/-- **One member alone, choosing one of $k \ge 1$ options that an adversary tries to guess, can
guarantee to avoid the guess with probability $(k - 1)/k$, and no mixed strategy guarantees more.**
For a mixed strategy $x$ on $k \ge 1$ options let $G(x) = \min_a \sum_{b \ne a} x(b)$, the least
probability, over the guesses $a$, that the option drawn from $x$ is not $a$. Then
$G(x) \le (k - 1)/k$ for every $x$, with equality for the uniform strategy.

Source: in substance, the play of a team against an adversary, with or without correlation between
the members, is the subject of B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and
Economic Behavior 21 (1997). Derived here: the value $(k - 1)/k$, with its proof. -/
theorem isGreatest_independentGuarantee_one [NeZero k] :
    IsGreatest (Set.range (independentGuarantee (n := 1) (k := k))) (((k : ℝ) - 1) / k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  refine ⟨⟨fun _ => StdSimplex.barycenter, ?_⟩, ?_⟩
  · apply le_antisymm
    · obtain ⟨a⟩ : Nonempty (Fin k) := inferInstance
      refine (inf'_le _ (mem_univ a)).trans (le_of_eq ?_)
      simp only [Fin.prod_univ_one, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
        sum_const, nsmul_eq_mul, card_erase_eq]
      field_simp
    · refine le_inf' _ _ fun a _ => le_of_eq ?_
      simp only [Fin.prod_univ_one, StdSimplex.weights_barycenter_apply, Fintype.card_fin,
        sum_const, nsmul_eq_mul, card_erase_eq]
      field_simp
  · rintro _ ⟨x, rfl⟩
    refine (inf'_le_average _).trans ?_
    simp only [Fin.prod_univ_one, sum_erase_eq_sub (mem_univ _), sum_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, StdSimplex.total_of_fintype]
    rw [div_le_div_iff_of_pos_right hk]
    linarith

/-- **Two members who draw their options independently can guarantee to win with probability $1/4$
against an adversary who guesses one of $k \ge 2$ options, whatever $k$ is, and no pair of mixed
strategies guarantees more; an adversary who draws its guess from the first member's mixed strategy
holds them to at most $1/4$ on average.** A team of two members plays against an adversary over
$k \ge 1$ options: each member chooses an option, the adversary guesses one option $a$, and the team
wins when all members choose the same option $b$ and $b \ne a$. Let $k \ge 2$. For mixed strategies
$x$ and $y$ of the two members let $W_a(x, y) = \sum_{b \ne a} x(b) y(b)$, the probability that both
choose the same option and that it is not $a$ when they draw independently, and
$G(x, y) = \min_a W_a(x, y)$. Then $\sum_a x(a) W_a(x, y) \le 1/4$ for all $x$ and $y$, and
$G(x, y) \le 1/4$, with equality when $x = y$ gives probability $1/2$ to each of the first two
options.

Source: in substance, the play of a team against an adversary, with or without correlation between
the members, is the subject of B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and
Economic Behavior 21 (1997). Derived here: the value $1/4$ for every $k \ge 2$ and the bound for the
imitating adversary, with their proofs. -/
theorem isGreatest_independentGuarantee_two [NeZero k] (hk : 2 ≤ k) :
    (∀ x : Fin 2 → StdSimplex ℝ (Fin k),
      ∑ a, (x 0).weights a * ∑ b ∈ univ.erase a, ∏ i, (x i).weights b ≤ 1 / 4) ∧
    IsGreatest (Set.range (independentGuarantee (n := 2) (k := k))) (1 / 4) := by
  have avg : ∀ x : Fin 2 → StdSimplex ℝ (Fin k),
      ∑ a, (x 0).weights a * ∑ b ∈ univ.erase a, ∏ i, (x i).weights b ≤ 1 / 4 := by
    intro x
    simp only [Fin.prod_univ_two, sum_erase_eq_sub (mem_univ _), mul_sub, sum_sub_distrib,
      ← sum_mul, StdSimplex.total_of_fintype, one_mul]
    have h : ∀ b, (x 0).weights b * ((x 0).weights b * (x 1).weights b) ≥
        (x 0).weights b * (x 1).weights b - (x 1).weights b / 4 := by
      intro b
      nlinarith [(x 1).weights_nonneg b, mul_nonneg ((x 1).weights_nonneg b)
          (sq_nonneg ((x 0).weights b - 1 / 2))]
    have hs := sum_le_sum fun b (_ : b ∈ univ) => h b
    rw [sum_sub_distrib, ← sum_div, StdSimplex.total_of_fintype] at hs
    linarith
  have ub : ∀ x : Fin 2 → StdSimplex ℝ (Fin k), independentGuarantee x ≤ 1 / 4 := by
    intro x
    refine le_trans ?_ (avg x)
    calc independentGuarantee x = ∑ a, (x 0).weights a * independentGuarantee x := by
          rw [← sum_mul, StdSimplex.total_of_fintype, one_mul]
      _ ≤ _ := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ a)) ((x 0).weights_nonneg a)
  refine ⟨avg, ⟨?_, fun _ ⟨x, hx⟩ => hx ▸ ub x⟩⟩
  let e : Fin 2 → Fin k := Fin.castLE hk
  have he : Function.Injective e := Fin.castLE_injective hk
  let u : StdSimplex ℝ (Fin k) := (StdSimplex.barycenter (K := ℝ) (M := Fin 2)).map e
  have hu : ∀ c : Fin 2, u.weights (e c) = 1 / 2 := fun c => by
    simp [u, StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective he,
      StdSimplex.weights_barycenter_apply]
  refine ⟨fun _ => u, le_antisymm (ub _) ?_⟩
  refine le_inf' _ _ fun a _ => ?_
  obtain ⟨c, hc⟩ : ∃ c : Fin 2, e c ≠ a := by
    by_cases h0 : e 0 = a
    · exact ⟨1, fun h1 => absurd (he (h1.trans h0.symm)) (by decide)⟩
    · exact ⟨0, h0⟩
  have hmem : e c ∈ univ.erase a := mem_erase.2 ⟨hc, mem_univ _⟩
  change (1 / 4 : ℝ) ≤ ∑ b ∈ univ.erase a, ∏ _i : Fin 2, u.weights b
  calc (1 / 4 : ℝ) = ∏ _i : Fin 2, u.weights (e c) := by
        rw [prod_const, hu, card_univ, Fintype.card_fin]; norm_num
    _ ≤ ∑ b ∈ univ.erase a, ∏ _i : Fin 2, u.weights b :=
        single_le_sum (f := fun b => ∏ _i : Fin 2, u.weights b)
          (fun b _ => prod_nonneg fun _ _ => u.weights_nonneg b) hmem

/-- **$n$ members who draw independently between two options that an adversary tries to guess can
guarantee to win with probability $2^{-n}$, and no mixed strategies guarantee more.** A team of $n$
members plays against an adversary over two options $0$ and $1$: each member chooses an option, the
adversary guesses one option $a$, and the team wins when all members choose the same option $b$ and
$b \ne a$. For mixed strategies $x_1, \dots, x_n$ of the members, drawn independently, the team wins
against the guess $a$ with probability $\prod_i x_i(1 - a)$; let
$G = \min\{\prod_i x_i(0), \prod_i x_i(1)\}$. Then $G \le 2^{-n}$ for all mixed strategies, with
equality when every member chooses each option with probability $1/2$; for $n = 0$ both sides are
$1$.

Source: in substance, the play of a team against an adversary, with or without correlation between
the members, is the subject of B. von Stengel and D. Koller, *Team-maxmin equilibria*, Games and
Economic Behavior 21 (1997), and how much less a team can guarantee without correlation is a subject
of N. Basilico, A. Celli, G. De Nittis and N. Gatti, *Team-maxmin equilibrium: efficiency bounds and
algorithms*, AAAI Conference on Artificial Intelligence (2017). Derived here: the value $2^{-n}$,
with its proof. -/
theorem isGreatest_independentGuarantee_two_options :
    IsGreatest (Set.range (independentGuarantee (n := n) (k := 2))) ((1 / 2) ^ n) := by
  have val : ∀ x : Fin n → StdSimplex ℝ (Fin 2), ∀ a : Fin 2,
      ∑ b ∈ univ.erase a, ∏ i, (x i).weights b = ∏ i, (x i).weights (1 - a) := by
    intro x a
    rw [sum_erase_eq_sub (mem_univ _), Fin.sum_univ_two]
    fin_cases a <;> simp
  refine ⟨⟨fun _ => StdSimplex.barycenter, ?_⟩, ?_⟩
  · apply le_antisymm
    · refine (inf'_le _ (mem_univ 0)).trans (le_of_eq ?_)
      rw [val]
      simp [StdSimplex.weights_barycenter_apply]
    · refine le_inf' _ _ fun a _ => le_of_eq ?_
      rw [val]
      simp [StdSimplex.weights_barycenter_apply]
  · rintro _ ⟨x, rfl⟩
    have h0 := inf'_le (fun a => ∑ b ∈ univ.erase a, ∏ i, (x i).weights b) (mem_univ (0 : Fin 2))
    have h1 := inf'_le (fun a => ∑ b ∈ univ.erase a, ∏ i, (x i).weights b) (mem_univ (1 : Fin 2))
    have hnn : 0 ≤ independentGuarantee x := le_inf' _ _ fun a _ =>
      sum_nonneg fun b _ => prod_nonneg fun i _ => (x i).weights_nonneg b
    change independentGuarantee x ≤ _ at h0 h1
    rw [val] at h0 h1
    simp only [sub_zero, sub_self, Fin.isValue] at h0 h1
    have hP : (∏ i, (x i).weights 1) * ∏ i, (x i).weights 0 ≤ ((1 / 2) ^ n) ^ 2 := by
      rw [← prod_mul_distrib, ← pow_mul, mul_comm n 2, pow_mul]
      calc ∏ i, (x i).weights 1 * (x i).weights 0 ≤ ∏ _i : Fin n, (1 / 2 : ℝ) ^ 2 :=
            prod_le_prod₀ (fun i _ => mul_nonneg ((x i).weights_nonneg 1) ((x i).weights_nonneg 0))
              fun i _ => by
                have := (x i).total_fin_two
                nlinarith [sq_nonneg ((x i).weights 0 - (x i).weights 1)]
        _ = ((1 / 2 : ℝ) ^ 2) ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
    have hsq : independentGuarantee x ^ 2 ≤ ((1 / 2) ^ n) ^ 2 := by
      rw [sq]
      exact (mul_le_mul h0 h1 hnn (prod_nonneg fun i _ => (x i).weights_nonneg 1)).trans hP
    exact (pow_le_pow_iff_left₀ hnn (by positivity) two_ne_zero).1 hsq

end MathlibExt.GameTheory.TeamAgainstAdversary

end
