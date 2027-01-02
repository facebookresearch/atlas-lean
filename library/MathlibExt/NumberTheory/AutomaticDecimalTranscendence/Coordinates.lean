/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AutomaticDecimalTranscendence.Transport
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# A nonconstant coordinate of the orbit row

Select a rational function basis containing the constant series. If a specialization respecting
rational relations has a row value outside the ground field of values, some nonconstant
coordinate of the row is nonzero. Independence over algebraic coefficients shows that the same
coordinate vanishes on every algebraic tuple giving an algebraic pairing.
-/

open scoped RatFunc Polynomial PowerSeries LaurentSeries
open Submodule Finset

namespace AutomaticDecimalTranscendence

variable {σ β S T : Type} [Fintype σ] [Fintype β] [Field S] [Field T] [Algebra ℚ⟮X⟯ S]

omit [Fintype σ] in
private theorem span_basis (p : ℕ) [NeZero p] (F : σ → ℚ⟦X⟧)
    (hF : ∀ i, (F i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
    (u : β → σ) (c : σ → β → ℚ⟮X⟯)
    (hc : ∀ i, ∑ j, c i j • (F (u j) : ℚ⸨X⸩) = (F i : ℚ⸨X⸩)) :
    span ℚ⟮X⟯ (Set.range fun i => (F (u i) : ℚ⸨X⸩)) ≤
      span ℚ⟮X⟯ (Set.range fun i => LaurentSeries.expand ℚ p (F (u i))) := by
  obtain ⟨φ, hφ⟩ := expand_map ℚ p
  have he (b : ℚ⟮X⟯) : algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (φ b) =
      LaurentSeries.expand ℚ p (algebraMap ℚ⟮X⟯ ℚ⸨X⸩ b) := DFunLike.congr_fun hφ b
  refine le_trans (span_le.mpr ?_) (span_le.mpr ?_)
    (b := span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
  · rintro _ ⟨i, rfl⟩
    exact hF _
  · rintro _ ⟨i, rfl⟩
    refine (mem_span_range_iff_exists_fun ℚ⟮X⟯).mpr ⟨φ ∘ c i, ?_⟩
    have h := congrArg (LaurentSeries.expand ℚ p) (hc i)
    simpa only [Algebra.smul_def, Function.comp_apply, he, map_sum, map_mul] using h

private theorem nonconstant (q : S →+* T) (Y : σ → S) (g : σ → T)
    (hne : (∑ i, q (Y i) * g i) ∉ Set.range q)
    (u : β → σ) (b : β) (h1 : g (u b) = 1) (c : σ → β → ℚ⟮X⟯)
    (hc : ∀ i, ∑ j, q (algebraMap ℚ⟮X⟯ S (c i j)) * g (u j) = g i) :
    ∃ j, j ≠ b ∧ (∑ i, Y i * algebraMap ℚ⟮X⟯ S (c i j)) ≠ 0 := by
  classical
  by_contra! h
  apply hne
  refine ⟨∑ i, Y i * algebraMap ℚ⟮X⟯ S (c i b), ?_⟩
  symm
  calc
    _ = ∑ i, q (Y i) * ∑ j, q (algebraMap ℚ⟮X⟯ S (c i j)) * g (u j) := by simp_rw [hc]
    _ = ∑ j, q (∑ i, Y i * algebraMap ℚ⟮X⟯ S (c i j)) * g (u j) := by
      simp only [Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_eq_single b, h1, mul_one]
      · intro j _ hj
        rw [h j hj, map_zero, zero_mul]
      · simp

private theorem kill_coordinate (p : ℕ) [NeZero p] (hp : 1 < p) (F : σ → ℚ⟦X⟧)
    (hF : ∀ i, (F i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
    (u : β → σ) (b : β) (h1 : F (u b) = 1)
    (hi : LinearIndependent ℚ⟮X⟯ (fun j => (F (u j) : ℚ⸨X⸩)))
    (c : σ → β → ℚ⟮X⟯) (hc : ∀ i, ∑ j, c i j • (F (u j) : ℚ⸨X⸩) = (F i : ℚ⸨X⸩))
    (j : β) (hj : j ≠ b) (x : σ → ℚ⸨X⸩) (hx : ∀ i, IsIntegral ℚ⟮X⟯ (x i))
    (he : IsIntegral ℚ⟮X⟯ (∑ i, x i * (F i : ℚ⸨X⸩))) :
    ∑ i, x i * algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (c i j) = 0 := by
  classical
  let α := ∑ i, x i * (F i : ℚ⸨X⸩)
  let r := fun l => ∑ i, x i * algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (c i l)
  let a := fun l => r l - if l = b then α else 0
  have ha (l : β) : IsIntegral ℚ⟮X⟯ (a l) := by
    apply IsIntegral.sub
    · exact IsIntegral.sum _ fun i _ => (hx i).mul isIntegral_algebraMap
    · split
      · exact he
      · exact isIntegral_zero
  have hz : ∑ l, a l * (F (u l) : ℚ⸨X⸩) = 0 := by
    simp only [a, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
      ite_true, h1, PowerSeries.coe_one, mul_one]
    apply sub_eq_zero.mpr
    simp only [r, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Algebra.smul_def, hc]
    rfl
  have h := independent_rational_mahler p hp (F ∘ u) hi (span_basis p F hF u c hc) a ha hz j
  simpa only [a, ite_eq_right hj, sub_zero] using h

/-- Let `p > 1` and `F` be a finite family in `ℚ[[X]]` contained in the `ℚ(X)`-span of its
substitutions `X ↦ X^p`. Let `S` be a field extension of `ℚ(X)` and `q : S →+* T` an embedding
into a field. Suppose `F o = 1`, `g o = 1`, and each expression of an `F i` as a finite
`ℚ(X)`-linear combination of members of `F` gives the corresponding expression for `g i` in `T`.
If pairing `g` with `q(Y)` gives a value outside `q(S)`, there is a linear form over `ℚ(X)`
nonzero at `Y` but zero on every tuple in `ℚ((X))` algebraic over `ℚ(X)` whose pairing with
`F` is also algebraic over `ℚ(X)`. -/
public theorem exists_coordinate (p : ℕ) [NeZero p] (hp : 1 < p) (F : σ → ℚ⟦X⟧)
    (hF : ∀ i, (F i : ℚ⸨X⸩) ∈ span ℚ⟮X⟯ (Set.range fun j => LaurentSeries.expand ℚ p (F j)))
    (q : S →+* T) (Y : σ → S) (g : σ → T) (o : σ) (ho : F o = 1) (hgo : g o = 1)
    (hne : (∑ i, q (Y i) * g i) ∉ Set.range q)
    (hs : ∀ (J : Type) [Fintype J] (u : J → σ) (a : J → ℚ⟮X⟯) (i : σ),
      (∑ j, a j • (F (u j) : ℚ⸨X⸩)) = (F i : ℚ⸨X⸩) →
      ∑ j, q (algebraMap ℚ⟮X⟯ S (a j)) * g (u j) = g i) :
    ∃ r : σ → ℚ⟮X⟯, (∑ i, Y i * algebraMap ℚ⟮X⟯ S (r i)) ≠ 0 ∧
      ∀ x : σ → ℚ⸨X⸩, (∀ i, IsIntegral ℚ⟮X⟯ (x i)) →
        IsIntegral ℚ⟮X⟯ (∑ i, x i * (F i : ℚ⸨X⸩)) →
        ∑ i, x i * algebraMap ℚ⟮X⟯ ℚ⸨X⸩ (r i) = 0 := by
  classical
  let v (i : σ) := (F i : ℚ⸨X⸩)
  have h0 : LinearIndepOn ℚ⟮X⟯ v {o} := (linearIndepOn_singleton_iff _).mpr (by simp [v, ho])
  obtain ⟨s, _, hmem, hsp, hi⟩ := exists_linearIndepOn_extension h0 (Set.subset_univ _)
  rw [Set.image_eq_range v s] at hsp
  let u : s → σ := Subtype.val
  let b : s := ⟨o, hmem (Set.mem_singleton _)⟩
  have hv (i : σ) : v i ∈ span ℚ⟮X⟯ (Set.range (v ∘ u)) := hsp ⟨i, Set.mem_univ _, rfl⟩
  choose c hc using fun i => (mem_span_range_iff_exists_fun ℚ⟮X⟯).mp (hv i)
  obtain ⟨j, hj, hn⟩ := nonconstant q Y g hne u b hgo c (fun i => hs s u (c i) i (hc i))
  exact ⟨fun i => c i j, hn, kill_coordinate p hp F hF u b ho hi.linearIndependent c hc j hj⟩

end AutomaticDecimalTranscendence
