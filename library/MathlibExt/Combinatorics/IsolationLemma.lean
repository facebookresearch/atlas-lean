/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

private def wgt {n : ℕ} (w : Fin n → Fin (2 * n)) (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, ((w i).val + 1)

-- A coordinate is ambiguous if some minimizer contains it and another omits it.
private def amb {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) :
    Finset (Fin n → Fin (2 * n)) :=
  Finset.univ.filter fun w =>
    (∃ S ∈ F, i ∈ S ∧ ∀ T ∈ F, wgt w S ≤ wgt w T) ∧
    (∃ S ∈ F, i ∉ S ∧ ∀ T ∈ F, wgt w S ≤ wgt w T)

private lemma bad_sub_union {n : ℕ} (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
    Finset.univ.filter (fun w : Fin n → Fin (2 * n) =>
      (F.filter (fun S => ∀ T ∈ F, wgt w S ≤ wgt w T)).card ≠ 1)
      ⊆ Finset.univ.biUnion (fun i => amb F i) := by
  intro w hw
  by_contra h
  apply (Finset.mem_filter.mp hw).2
  obtain ⟨S, hSF, hS⟩ := F.exists_min_image (wgt w) hF
  refine Finset.card_eq_one_iff_existsUnique.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, hS⟩, ?_⟩
  intro T hT
  obtain ⟨hTF, hT⟩ := Finset.mem_filter.mp hT
  ext i
  have hi : w ∉ amb F i := fun hi => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  simp only [amb, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  constructor <;> intro hin <;> by_contra hout
  · exact hi ⟨⟨T, hTF, hin, hT⟩, ⟨S, hSF, hout, hS⟩⟩
  · exact hi ⟨⟨S, hSF, hin, hS⟩, ⟨T, hTF, hout, hT⟩⟩

private lemma fiber_uniq {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n)
    {u v : Fin n → Fin (2 * n)} (hu : u ∈ amb F i) (hv : v ∈ amb F i)
    (agree : ∀ j, j ≠ i → u j = v j) : u = v := by
  have coord_le {x y : Fin n → Fin (2 * n)} (hx : x ∈ amb F i) (hy : y ∈ amb F i)
      (hxy : ∀ j, j ≠ i → x j = y j) : x i ≤ y i := by
    obtain ⟨S, hSF, hiS, hS⟩ := (Finset.mem_filter.mp hx).2.1
    obtain ⟨T, hTF, hiT, hT⟩ := (Finset.mem_filter.mp hy).2.2
    have off (U : Finset (Fin n)) (hU : i ∉ U) : wgt x U = wgt y U := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hxy j (ne_of_mem_of_not_mem hj hU)]
    -- Compare through T, whose weight is unchanged, then cancel the terms of S outside i.
    have hle : wgt x S ≤ wgt y S := calc
      _ ≤ wgt x T := hS T hTF
      _ = wgt y T := off T hiT
      _ ≤ wgt y S := hT S hSF
    have hrest := off (S.erase i) (Finset.notMem_erase i S)
    unfold wgt at hle hrest
    rw [← Finset.add_sum_erase _ _ hiS, ← Finset.add_sum_erase _ _ hiS, hrest] at hle
    exact Nat.le_of_succ_le_succ (Nat.le_of_add_le_add_right hle)
  funext j
  by_cases hj : j = i
  · subst j
    exact le_antisymm (coord_le hu hv agree) (coord_le hv hu fun k hk => (agree k hk).symm)
  · exact agree j hj

private lemma amb_card_le {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) :
    (amb F i).card ≤ (2 * n) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  -- Forgetting the ambiguous coordinate is injective.
  calc
    _ ≤ (Finset.univ : Finset (Fin m → Fin (2 * m.succ))).card := by
      refine Finset.card_le_card_of_injOn (fun w => w ∘ i.succAbove)
        (fun _ _ => Finset.mem_univ _) ?_
      intro u hu v hv huv
      refine fiber_uniq F i hu hv fun j hj => ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      exact congrFun huv k
    _ = _ := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.succ_sub_one]

private lemma isolation_core {n : ℕ} (hn : 0 < n)
    (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
    (((Finset.univ.filter (fun w : Fin n → Fin (2 * n) =>
      (F.filter (fun S => ∀ T ∈ F, wgt w S ≤ wgt w T)).card = 1)).card : ℚ)
      / (Fintype.card (Fin n → Fin (2 * n)) : ℚ)) ≥ 1 / 2 := by
  have hbad := (Finset.card_le_card (bad_sub_union F hF)).trans
    (Finset.card_biUnion_le_card_mul _ _ _ fun i _ => amb_card_le F i)
  simp only [ne_eq, Finset.card_univ, Fintype.card_fin] at hbad
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun w : Fin n → Fin (2 * n) => (F.filter (fun S => ∀ T ∈ F, wgt w S ≤ wgt w T)).card = 1)
  rw [Finset.card_univ] at hpart
  have htotal : Fintype.card (Fin n → Fin (2 * n)) = 2 * (n * (2 * n) ^ (n - 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hn]
  rw [ge_iff_le, htotal, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast
  omega

/-- **Isolation lemma.** Let $n \ge 1$ and let $\mathcal{F}$ be a nonempty family of subsets of
$\{0, 1, \dots, n - 1\}$. Assign each element $i$ a weight $w(i) \in \{1, 2, \dots, 2n\}$ and give
a set $S$ the weight $w(S) = \sum_{i \in S} w(i)$. Then, among all $(2n)^n$ weight functions $w$,
the fraction for which exactly one member of $\mathcal{F}$ has minimum weight is at least $1/2$.

Equivalently, if the weights are chosen independently and uniformly at random, the
minimum-weight member of $\mathcal{F}$ is unique with probability at least $1/2$.

Proves `Wanted` entry `isolation_lemma`.

Source: https://en.wikipedia.org/wiki/Isolation_lemma
-/
theorem isolation_lemma {n : ℕ} (hn : 0 < n)
    (F : Finset (Finset (Fin n))) (hF : F.Nonempty) :
    (((Finset.univ.filter (fun w : Fin n → Fin (2 * n) =>
      (F.filter (fun S => ∀ T ∈ F,
        ∑ i ∈ S, ((w i).val + 1) ≤ ∑ i ∈ T, ((w i).val + 1))).card = 1)).card : ℚ)
      / (Fintype.card (Fin n → Fin (2 * n)) : ℚ)) ≥ 1 / 2 := by
  exact isolation_core hn F hF

end MetaMathlibExt
