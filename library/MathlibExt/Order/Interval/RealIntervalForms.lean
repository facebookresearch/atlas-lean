/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nondegenerate real intervals

A singleton contains every point between any two of its elements, but it is not one of the
nine nondegenerate interval forms. The open intervals in the countable intersection and the
closed intervals in the countable union have strictly ordered endpoints.
-/

public section

open Set Filter Topology

namespace Real

private lemma nontrivial_open_interval {a b : ℝ} (hab : a < b) : (Ioo a b).Nontrivial := by
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  exact ⟨u, ⟨hau, hub⟩, v, ⟨hau.trans huv, hvb⟩, huv.ne⟩

/-- **Classification of nondegenerate real intervals.** A subset $S$ of $\mathbb R$ contains
at least two distinct points and contains every point between any two of its points if and
only if it is one of the following: $[a,b]$, $[a,b)$, $(a,b]$ or $(a,b)$ for real $a<b$;
a ray $[a,+\infty)$, $(a,+\infty)$, $(-\infty,a]$ or $(-\infty,a)$ with real endpoint $a$;
or the whole real line.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §1.4, Proposition 1.4.1, p. 41. The proof of the
nine-form classification is posed as an exercise in §1.4, Exercise 1.4.3, p. 43,
https://www.jirka.org/ra/. -/
theorem nontrivial_ordConnected_iff_interval_forms (s : Set ℝ) :
    s.Nontrivial ∧ s.OrdConnected ↔
      (∃ a b : ℝ, a < b ∧ (s = Icc a b ∨ s = Ico a b ∨ s = Ioc a b ∨ s = Ioo a b)) ∨
      (∃ a : ℝ, s = Ici a ∨ s = Ioi a ∨ s = Iic a ∨ s = Iio a) ∨ s = univ := by
  constructor
  · rintro ⟨hnt, hc⟩
    have hlt {a b : ℝ} (h : s ⊆ Icc a b) : a < b := by
      by_contra! hba
      exact hnt.not_subsingleton ((subsingleton_Icc_of_ge hba).anti h)
    rcases hc.isPreconnected.mem_intervals with he | he | he | he | he | he | he | he | he | he
    · exact Or.inl ⟨_, _, hlt he.subset, Or.inl he⟩
    · exact Or.inl ⟨_, _, hlt (he.subset.trans Ico_subset_Icc_self), Or.inr (Or.inl he)⟩
    · exact Or.inl ⟨_, _, hlt (he.subset.trans Ioc_subset_Icc_self), Or.inr (Or.inr (Or.inl he))⟩
    · exact Or.inl ⟨_, _, hlt (he.subset.trans Ioo_subset_Icc_self), Or.inr (Or.inr (Or.inr he))⟩
    · exact Or.inr (Or.inl ⟨_, Or.inl he⟩)
    · exact Or.inr (Or.inl ⟨_, Or.inr (Or.inl he)⟩)
    · exact Or.inr (Or.inl ⟨_, Or.inr (Or.inr (Or.inl he))⟩)
    · exact Or.inr (Or.inl ⟨_, Or.inr (Or.inr (Or.inr he))⟩)
    · exact Or.inr (Or.inr he)
    · exact (hnt.nonempty.ne_empty he).elim
  · rintro (⟨a, b, hab, rfl | rfl | rfl | rfl⟩ | ⟨a, rfl | rfl | rfl | rfl⟩ | rfl)
    · exact ⟨(nontrivial_open_interval hab).mono Ioo_subset_Icc_self, inferInstance⟩
    · exact ⟨(nontrivial_open_interval hab).mono Ioo_subset_Ico_self, inferInstance⟩
    · exact ⟨(nontrivial_open_interval hab).mono Ioo_subset_Ioc_self, inferInstance⟩
    · exact ⟨nontrivial_open_interval hab, inferInstance⟩
    · exact ⟨⟨a, by simp, a + 1, by simp, by linarith⟩, inferInstance⟩
    · exact ⟨⟨a + 1, by simp, a + 2, by simp, by linarith⟩, inferInstance⟩
    · exact ⟨⟨a, by simp, a - 1, by simp, by linarith⟩, inferInstance⟩
    · exact ⟨⟨a - 1, by simp, a - 2, by simp, by linarith⟩, inferInstance⟩
    · exact ⟨⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩, inferInstance⟩

/-- **Nonempty closed intervals as countable intersections of open intervals.** If $a\le b$
in $\mathbb R$, there are real endpoints $l_n<r_n$ for $n\ge0$ such that
$[a,b]=\bigcap_{n\ge0}(l_n,r_n)$.

Source: The strict-endpoint case is posed in Jiří Lebl, *Basic Analysis I*, v6.3, §1.4,
Exercise 1.4.6(a), p. 43, https://www.jirka.org/ra/. The equal-endpoint case is derived here. -/
theorem Icc_eq_countable_inter_nonempty_Ioo_of_le {a b : ℝ} (hab : a ≤ b) :
    ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧ Icc a b = ⋂ n, Ioo (l n) (r n) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hp (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n ↦ a - δ n, fun n ↦ b + δ n, fun n ↦ by linarith [hp n], ?_⟩
  ext x
  simp only [mem_Icc, mem_iInter, mem_Ioo]
  constructor
  · intro hx n
    constructor <;> linarith [hp n, hx.1, hx.2]
  · intro h
    constructor
    · by_contra! hx
      obtain ⟨n, hn⟩ := (hδ.eventually_lt_const (sub_pos.mpr hx)).exists
      linarith [(h n).1]
    · by_contra! hx
      obtain ⟨n, hn⟩ := (hδ.eventually_lt_const (sub_pos.mpr hx)).exists
      linarith [(h n).2]

/-- **Closed intervals as countable intersections of open intervals.** If $a<b$ in $\mathbb R$,
there are real endpoints $l_n<r_n$ for $n\ge0$ such that $[a,b]=\bigcap_{n\ge0}(l_n,r_n)$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercise 1.4.6(a), p. 43, https://www.jirka.org/ra/. -/
theorem Icc_eq_countable_inter_nonempty_Ioo {a b : ℝ} (hab : a < b) :
    ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧ Icc a b = ⋂ n, Ioo (l n) (r n) :=
  Icc_eq_countable_inter_nonempty_Ioo_of_le hab.le

/-- **Open intervals as countable unions of nondegenerate closed intervals.** If $a<b$ in
$\mathbb R$, there are real endpoints $l_n<r_n$ for $n\ge0$ such that
$(a,b)=\bigcup_{n\ge0}[l_n,r_n]$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercise 1.4.6(b), p. 43, https://www.jirka.org/ra/. -/
theorem Ioo_eq_countable_union_nontrivial_Icc {a b : ℝ} (hab : a < b) :
    ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧ Ioo a b = ⋃ n, Icc (l n) (r n) := by
  let δ (n : ℕ) : ℝ := (b - a) / (3 * ((n : ℝ) + 1))
  have hp (n : ℕ) : 0 < δ n := div_pos (sub_pos.mpr hab) (by positivity)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((b - a) / 3)
    simpa [δ, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using ht
  refine ⟨fun n ↦ a + δ n, fun n ↦ b - δ n, fun n ↦ ?_, ?_⟩
  · have hn : (3 : ℝ) ≤ 3 * ((n : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hle : δ n ≤ (b - a) / 3 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num) hn
    linarith
  · ext x
    simp only [mem_Ioo, mem_iUnion, mem_Icc]
    constructor
    · rintro ⟨hax, hxb⟩
      obtain ⟨n, hn⟩ := (hδ.eventually_lt_const (lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb))).exists
      exact ⟨n, by linarith [(lt_min_iff.mp hn).1], by linarith [(lt_min_iff.mp hn).2]⟩
    · rintro ⟨n, h₁, h₂⟩
      constructor <;> linarith [hp n]

/-- **Intersection of a nonempty family of bounded closed intervals.** For a nonempty index
set $I$ and real endpoints $l_i,r_i$ for $i\in I$, let $S$ consist of the real $x$ satisfying
$l_i\leq x\leq r_i$ for all $i$. Then $S$ is empty, equals a singleton, or equals $[a,b]$
for some real $a<b$. The endpoints $l_i,r_i$ need not be strictly ordered.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.4, Exercise 1.4.6(c), p. 43, https://www.jirka.org/ra/. The book uses nondegenerate closed
intervals. The extension allowing degenerate or reversed endpoint pairs is derived here. -/
theorem iInter_Icc_eq_empty_or_singleton_or_nontrivial_Icc {ι : Type*} [Nonempty ι]
    (l r : ι → ℝ) : (⋂ i, Icc (l i) (r i)) = ∅ ∨ (∃ c, (⋂ i, Icc (l i) (r i)) = {c}) ∨
      ∃ a b, a < b ∧ (⋂ i, Icc (l i) (r i)) = Icc a b := by
  classical
  rcases (⋂ i, Icc (l i) (r i)).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact Or.inl he
  have hx' := mem_iInter.mp hx
  have hL : BddAbove (range l) := ⟨x, by rintro _ ⟨i, rfl⟩; exact (hx' i).1⟩
  have hR : BddBelow (range r) := ⟨x, by rintro _ ⟨i, rfl⟩; exact (hx' i).2⟩
  have he : (⋂ i, Icc (l i) (r i)) = Icc (⨆ i, l i) (⨅ i, r i) := by
    ext y
    simp only [mem_iInter, mem_Icc]
    exact ⟨fun h ↦ ⟨ciSup_le (fun i ↦ (h i).1), le_ciInf (fun i ↦ (h i).2)⟩,
      fun h i ↦ ⟨(le_ciSup hL i).trans h.1, h.2.trans (ciInf_le hR i)⟩⟩
  rw [he] at hx ⊢
  obtain h | h := (hx.1.trans hx.2).lt_or_eq
  · exact Or.inr (Or.inr ⟨_, _, h, rfl⟩)
  · exact Or.inr (Or.inl ⟨_, by rw [h, Icc_self]⟩)

end Real
