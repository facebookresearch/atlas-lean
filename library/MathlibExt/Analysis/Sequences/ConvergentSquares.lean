/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Recovering signs from a convergent sequence of squares

A positive limit of the squares leaves two possible signs. If neither sign stabilizes,
strictly indexed subsequences approach both roots.
-/

public section

open Filter Topology

namespace Real

private lemma abs_tendsto_of_sq_tendsto {x : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto (fun n ↦ x n ^ 2) atTop (𝓝 c)) : Tendsto (fun n ↦ |x n|) atTop (𝓝 (√c)) := by
  simpa only [sqrt_sq_eq_abs] using hx.sqrt

/-- **Choice of limiting root by eventual sign.** Suppose the squares of a real sequence
$(x_n)_{n\ge0}$ converge to $c>0$. Then $x_n\to\sqrt c$ if and only if $x_n$ is positive
for every sufficiently large $n$. Likewise, $x_n\to-\sqrt c$ if and only if $x_n$ is
negative for every sufficiently large $n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.7, p. 71, and §2.1, Exercise 2.1.7, p. 59, https://www.jirka.org/ra/. The
exercises ask about convergence of the terms versus their squares or absolute values. The two
sign equivalences are derived here. -/
theorem tendsto_signed_roots_iff_eventual_sign {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : Tendsto (fun n ↦ x n ^ 2) atTop (𝓝 c)) :
    (Tendsto x atTop (𝓝 (√c)) ↔ ∀ᶠ n in atTop, 0 < x n) ∧
      (Tendsto x atTop (𝓝 (-√c)) ↔ ∀ᶠ n in atTop, x n < 0) := by
  have hr := sqrt_pos_of_pos hc
  refine ⟨⟨fun h ↦ h.eventually_const_lt hr, fun hp ↦ ?_⟩,
    ⟨fun h ↦ h.eventually_lt_const (neg_lt_zero.mpr hr), fun hn ↦ ?_⟩⟩
  · exact (abs_tendsto_of_sq_tendsto hx).congr' (hp.mono fun _ h ↦ abs_of_pos h)
  · exact (abs_tendsto_of_sq_tendsto hx).neg.congr' (hn.mono fun _ h ↦ by simp [abs_of_neg h])

private lemma indices_of_frequently {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ n, p (i n) := by
  apply Nat.exists_strictMono_subsequence
  intro N
  obtain ⟨m, hm, h⟩ := frequently_atTop.mp hp (N + 1)
  exact ⟨m, hm, h⟩

/-- **Two subsequential roots in the nonconvergent case.** Let $(x_n)_{n\ge0}$ be a real
sequence with $x_n^2\to c$ for a real $c>0$. It has no real limit if and only if there are
strictly increasing index maps $i,j:\mathbb N\to\mathbb N$ such that $x_{i(k)}\to\sqrt c$
and $x_{j(k)}\to-\sqrt c$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.7, p. 71, and §2.1, Exercise 2.1.16, p. 60, https://www.jirka.org/ra/. The
latter exercise treats distinct subsequential limits. The characterization by both signed roots
is derived here. -/
theorem not_convergent_iff_subsequences_to_both_roots {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hx : Tendsto (fun n ↦ x n ^ 2) atTop (𝓝 c)) :
    (¬ ∃ a : ℝ, Tendsto x atTop (𝓝 a)) ↔
      (∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (x ∘ i) atTop (𝓝 (√c))) ∧
      (∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (x ∘ j) atTop (𝓝 (-√c))) := by
  constructor
  · intro h
    obtain ⟨pos, neg⟩ := tendsto_signed_roots_iff_eventual_sign hc hx
    have hpos : ¬ ∀ᶠ n in atTop, 0 < x n := fun hp ↦ h ⟨_, pos.mpr hp⟩
    have hneg : ¬ ∀ᶠ n in atTop, x n < 0 := fun hn ↦ h ⟨_, neg.mpr hn⟩
    obtain ⟨i, hi, hzi⟩ := indices_of_frequently (not_eventually.mp hneg)
    obtain ⟨j, hj, hzj⟩ := indices_of_frequently (not_eventually.mp hpos)
    refine ⟨⟨i, hi, ((abs_tendsto_of_sq_tendsto hx).comp hi.tendsto_atTop).congr'
        (.of_forall fun k ↦ abs_of_nonneg (le_of_not_gt (hzi k)))⟩,
      ⟨j, hj, ((abs_tendsto_of_sq_tendsto hx).neg.comp hj.tendsto_atTop).congr'
        (.of_forall fun k ↦ ?_)⟩⟩
    simp [abs_of_nonpos (le_of_not_gt (hzj k))]
  · rintro ⟨⟨i, hi, hp⟩, ⟨j, hj, hn⟩⟩ ⟨a, ha⟩
    have hp' := tendsto_nhds_unique hp (ha.comp hi.tendsto_atTop)
    have hn' := tendsto_nhds_unique hn (ha.comp hj.tendsto_atTop)
    linarith [sqrt_pos_of_pos hc]

/-- **Constant squares without convergence.** For each positive real $c$ there is a real
sequence $(x_n)_{n\ge0}$ with $x_n^2=c$ for all $n$ that does not converge to a real number.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.7, p. 71, https://www.jirka.org/ra/. The exercise asks whether convergence of
the squares forces convergence of the terms; prescribing any positive constant square is derived
here. -/
theorem exists_nonconvergent_of_prescribed_positive_square (c : ℝ) (hc : 0 < c) :
    ∃ x : ℕ → ℝ, (∀ n, x n ^ 2 = c) ∧ ¬ ∃ b, Tendsto x atTop (𝓝 b) := by
  let x : ℕ → ℝ := fun n ↦ if Even n then √c else -√c
  have hsq (n : ℕ) : x n ^ 2 = c := by simp only [x]; split <;> simp [sq_sqrt hc.le]
  have ht : Tendsto (fun n ↦ x n ^ 2) atTop (𝓝 c) := by simp [hsq]
  refine ⟨x, hsq, (not_convergent_iff_subsequences_to_both_roots hc ht).mpr
    ⟨⟨(fun k ↦ 2 * k), ?_, ?_⟩, ⟨(fun k ↦ 2 * k + 1), ?_, ?_⟩⟩⟩
  · intro i j hij; dsimp; omega
  · simp [Function.comp_def, x]
  · intro i j hij; dsimp; omega
  · simp [Function.comp_def, x]

/-- **Convergent squares need not give a convergent sequence.** There is a sequence of real
numbers $(x_n)_{n\ge0}$ for which $(x_n^2)_{n\ge0}$ has a real limit, but $(x_n)_{n\ge0}$
has none.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.7, p. 71, https://www.jirka.org/ra/. -/
theorem exists_tendsto_sq_and_not_convergent :
    ∃ x : ℕ → ℝ, (∃ c : ℝ, Tendsto (fun n ↦ x n ^ 2) atTop (𝓝 c)) ∧
      ¬ ∃ a : ℝ, Tendsto x atTop (𝓝 a) := by
  obtain ⟨x, hx, h⟩ := exists_nonconvergent_of_prescribed_positive_square 1 zero_lt_one
  exact ⟨x, ⟨1, by simpa only [hx] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))⟩, h⟩

end Real
