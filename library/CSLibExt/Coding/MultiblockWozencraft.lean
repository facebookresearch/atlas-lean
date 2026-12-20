/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.InformationTheory.HammingBallVolume

/-!
# Binary Wozencraft packings with any number of blocks

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.6(1)–(2), p. 196; The exercise asks for a good member of a binary packing and
a rate-1/ℓ Wozencraft extension approaching the binary inverse-entropy distance. Here tuples of
field multipliers give a finite systematic packing, with a count of bad members and a rounded
minimum-distance guarantee. -/

@[expose] public section

namespace Cslib.CodingTheory.MultiblockWozencraft

open Finset LinearCode Module

variable {E : Type*} [Field E] [Algebra (ZMod 2) E] {t u : ℕ}

/-- **Systematic multiblock Wozencraft encoder.**
Let $E$ be a field over the binary field with a linear coordinate bijection
$\phi:E\to\mathbb F_2^t$.
For any natural $u$ and any tuple of $u$ slopes $a_j\in E$, including zero slopes, this binary
linear map sends $x\in E$ to $u+1$ blocks of $t$ bits each. The first block is $\phi(x)$; the
remaining blocks are $\phi(a_jx)$ in order. The code is the range of this map.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.6(2), p. 196; the exercise asks for a Wozencraft extension of rate 1/ℓ. Here
the encoder writes x in binary basis coordinates and appends the coordinates of a_j x for each
of ℓ−1 slopes, allowing slope zero. -/
def encoder (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (a : Fin u → E) :
    E →ₗ[ZMod 2] (Fin (u + 1) × Fin t → ZMod 2) where
  toFun x p := φ (Fin.cons (α := fun _ ↦ E) 1 a p.1 * x) p.2
  map_add' x y := by funext p; simp [mul_add]
  map_smul' c x := by funext p; simp

private lemma head_block (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (a : Fin u → E) (x : E) :
    (fun i ↦ encoder φ a x (0, i)) = φ x := by funext i; simp [encoder]

private lemma tail_block (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (a : Fin u → E) (x : E) (j : Fin u) :
    (fun i ↦ encoder φ a x (j.succ, i)) = φ (a j * x) := by funext i; simp [encoder]

/-- **Dimension, disjointness, and exact coverage of the slope family.**
Let $E$ be a field with a fixed binary linear coordinate bijection $\phi$ of dimension $t$.
For $u$ additional blocks, the slopes range over all of $E^u$. Each code has binary dimension
$t$, and the codes of two different slope tuples intersect only at zero. A nonzero binary word
on the $(u+1)t$ coordinates belongs to a code if and only if its first block is nonzero; when
it belongs, its slope tuple is unique.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.6(1)–(2), p. 196; The exercise asks for a packing argument and a multiblock
ensemble. Here all slope codes have binary dimension t, and a nonzero word belongs to exactly
one of them if its first block is nonzero, and to none otherwise. -/
theorem packing (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (u : ℕ) :
    (∀ a : Fin u → E, finrank (ZMod 2) (encoder φ a).range = t) ∧
    (∀ a b : Fin u → E, a ≠ b → Disjoint (encoder φ a).range (encoder φ b).range) ∧
    ∀ w : Fin (u + 1) × Fin t → ZMod 2, w ≠ 0 →
      (if (fun i ↦ w (0, i)) = 0 then ∀ a : Fin u → E, w ∉ (encoder φ a).range
       else ∃! a : Fin u → E, w ∈ (encoder φ a).range) := by
  have same {a b : Fin u → E} {x y : E} (h : encoder φ a x = encoder φ b y) : x = y := by
    apply φ.injective
    rw [← head_block φ a x, ← head_block φ b y, h]
  have sep (a b : Fin u → E) (hab : a ≠ b) : Disjoint (encoder φ a).range (encoder φ b).range := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, he⟩
    have hxy := same he
    subst y
    by_cases h : x = 0
    · simp [h]
    · exfalso
      apply hab
      funext j
      apply mul_right_cancel₀ h
      apply φ.injective
      rw [← tail_block φ a x j, ← tail_block φ b x j, he]
  refine ⟨fun a ↦ (LinearMap.finrank_range_of_inj (f := encoder φ a) (fun _ _ h ↦ same h)).trans
    (φ.finrank_eq.trans (finrank_fin_fun _)), sep, ?_⟩
  intro w hw
  split_ifs with hz
  · rintro a ⟨x, rfl⟩
    rw [head_block, map_eq_zero_iff φ φ.injective] at hz
    exact hw (hz ▸ map_zero _)
  · let x := φ.symm (fun i ↦ w (0, i))
    have hn : x ≠ 0 := fun h ↦ hz (by simpa [x] using congrArg φ h)
    let a (j : Fin u) := φ.symm (fun i ↦ w (j.succ, i)) / x
    have he : encoder φ a x = w := by
      funext ⟨j, i⟩
      induction j using Fin.cases with
      | zero => exact (congrFun (head_block φ a x) i).trans (congrFun (φ.apply_symm_apply _) i)
      | succ j => rw [show encoder φ a x (j.succ, i) = _ from congrFun (tail_block φ a x j) i]
                  simp [a, hn]
    refine ⟨a, ⟨x, he⟩, fun b hb ↦ ?_⟩
    by_contra h
    exact hw (Submodule.disjoint_def.mp (sep b a h) _ hb ⟨x, he⟩)

/-- **Counting bad members of a binary linear packing.**
Let $I,J$ be finite sets and let $C_i$ be binary linear codes on the $n=|J|$ coordinates.
Assume different indices give codes with intersection contained in the zero word. For any
natural distance threshold $D$, at most $\sum_{1\le j<D}\binom nj$ indices have minimum
Hamming distance less than $D$. No common dimension is needed. Distance is infinite for the
zero code; the sum is empty for $D\le1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.6(1), p. 196; the exercise asks when an equal-size binary packing must have a
member of distance at least D. Here the number of bad members is bounded by the count of ambient
nonzero words below weight D, without requiring equal dimensions. -/
theorem packing_bad_count {I J : Type*} [Finite I] [Fintype J] (C : I → LinearCode (ZMod 2) J)
    (h : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (D : ℕ) :
    Set.ncard {i | (C i).minDist < D} ≤ ∑ j ∈ Ico 1 D, (Fintype.card J).choose j := by
  classical
  let := Fintype.ofFinite I
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  let B := {i : I | (C i).minDist < D}
  let W := (Hamming.ball (0 : J → ZMod 2) (D - 1)).erase 0
  have witness (i : B) : ∃ w ∈ W, w ∈ C i := by
    have hi := i.property
    change (C i).minDist < D at hi
    rw [minDist_eq_minWeight, ← not_le, le_minWeight_iff] at hi
    push Not at hi
    obtain ⟨w, hc, hn, hd⟩ := hi
    have hd' : hammingNorm w < D := by exact_mod_cast hd
    exact ⟨w, mem_erase.mpr ⟨hn, Hamming.mem_ball.mpr (by rw [hammingDist_zero_left]; omega)⟩, hc⟩
  choose w hw hc using witness
  let f (i : B) : W := ⟨w i, hw i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have he : w i = w j := congrArg Subtype.val hij
    exact (ne_of_mem_erase (hw j)) (Submodule.disjoint_def.mp (h i j hne) _ (he ▸ hc i) (hc j))
  have hn := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe] at hn
  have hzero : (0 : J → ZMod 2) ∈ Hamming.ball 0 (D - 1) := by simp [Hamming.mem_ball]
  rw [card_erase_of_mem hzero, Hamming.card_ball, Nat.sub_add_cancel hD, ZMod.card] at hn
  simp only [Nat.reduceSub, one_pow, mul_one] at hn
  rw [sum_range_eq_add_Ico _ hD, Nat.choose_zero_right, Nat.add_sub_cancel_left] at hn
  exact (B.ncard_eq_toFinset_card'.trans (Set.toFinset_card B)).le.trans hn

/-- **Finite Gilbert–Varshamov criterion for multiblock slopes.**
Let $E$ be a field with binary linear coordinates $\phi:E\simeq\mathbb F_2^t$, and choose $u$
further blocks in addition to the systematic block. The slope tuples index $2^{tu}$ codes. For a
natural $D$, if the number $\sum_{1\le j<D}\binom{(u+1)t}{j}$ of nonzero words below weight $D$ is
smaller than $2^{tu}$, some tuple gives binary dimension $t$ and distance at least $D$. For $t>0$
this is rate $1/(u+1)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.6(1)–(2), p. 196; The exercise asks for the packing criterion and for the
rate-1/ℓ extension. Here 2^{t(ℓ−1)} slope tuples suffice to give a member of distance at least D
whenever their number exceeds the finite count of nonzero words of weight below D. -/
theorem exists_good (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (u D : ℕ)
    (h : (∑ j ∈ Ico 1 D, ((u + 1) * t).choose j) < 2 ^ (t * u)) :
    ∃ a : Fin u → E, finrank (ZMod 2) (encoder φ a).range = t ∧
      (D : ℕ∞) ≤ minDist (encoder φ a).range := by
  classical
  let := Fintype.ofEquiv (Fin t → ZMod 2) φ.symm.toEquiv
  have hc : Fintype.card E = 2 ^ t := (Fintype.card_congr φ.toEquiv).trans (by simp [ZMod.card])
  have hp := packing_bad_count (fun a : Fin u → E ↦ (encoder φ a).range) (packing φ u).2.1 D
  simp only [Fintype.card_prod, Fintype.card_fin] at hp
  by_contra! hn
  have he : {a : Fin u → E | minDist (encoder φ a).range < D} = Set.univ := by
    ext a; simp [hn a ((packing φ u).1 a)]
  rw [he, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    hc, ← pow_mul] at hp
  exact h.not_ge hp

/-- **Binary entropy distance guarantee for the multiblock ensemble.**
Let $E$ be a field over the binary field with a linear bijection $\phi$ to $t>0$ binary
coordinates. Take $u\ge1$ slopes, write $\ell=u+1$, and set $n=\ell t$. Suppose the desired
relative distance satisfies $0<\delta\le1/2$ and $H_2(\delta)\le 1-1/\ell$, where $H_2$ denotes
binary entropy in bits. Some slope code has dimension $t$ and minimum Hamming distance at least
$\lceil\delta n\rceil$. This is a finite-length result and allows equality in the entropy bound.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.6(2), p. 196; §3.3, Proposition 3.3.3(i), p. 62; the exercise asks for an
approach to H₂⁻¹(1−1/ℓ) for fixed ℓ, while the proposition gives a Hamming-ball volume upper
bound. Here for ℓ≥2, t>0 and 0<δ≤1/2, H₂(δ)≤1−1/ℓ in bits suffices already at length ℓt for
distance at least ⌈δℓt⌉, including entropy equality. -/
theorem exists_good_of_entropy (φ : E ≃ₗ[ZMod 2] (Fin t → ZMod 2)) (ht : 0 < t)
    (u : ℕ) (hu : 0 < u) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (hH : Real.binEntropy δ / Real.log 2 ≤ 1 - 1 / (u + 1 : ℝ)) :
    ∃ a : Fin u → E, finrank (ZMod 2) (encoder φ a).range = t ∧
      (⌈δ * ((u + 1) * t : ℕ)⌉₊ : ℕ∞) ≤ minDist (encoder φ a).range := by
  let n := (u + 1) * t
  let D := ⌈δ * n⌉₊
  have hn : 0 < n := Nat.mul_pos (by omega) ht
  have hD : 0 < D := Nat.ceil_pos.mpr (mul_pos hδ (Nat.cast_pos.mpr hn))
  have hrad : ((D - 1 : ℕ) : ℝ) ≤ δ * n := (Nat.lt_ceil.mp (Nat.sub_lt hD (by decide))).le
  have hvol := MathlibExt.InformationTheory.HammingBallVolume.sum_choose_mul_pow_le_exp
    (q := 2) (n := n) (e := D - 1) (by decide) hδ.le (by linarith) hrad
  simp only [Nat.sub_add_cancel hD, Nat.reduceSub, one_pow, mul_one, Real.qaryEntropy_two] at hvol
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu' : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hstep : (u + 1 : ℝ) * Real.binEntropy δ ≤ u * Real.log 2 := calc
    _ ≤ (u + 1 : ℝ) * ((1 - 1 / (u + 1 : ℝ)) * Real.log 2) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog).mp hH) (by positivity)
    _ = _ := by field_simp; ring
  have hpow : Real.exp (n * Real.binEntropy δ) ≤ (2 : ℝ) ^ (t * u) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
    dsimp only [n]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hv : ∑ j ∈ range D, n.choose j ≤ 2 ^ (t * u) := by exact_mod_cast hvol.trans hpow
  rw [sum_range_eq_add_Ico _ hD, Nat.choose_zero_right] at hv
  exact exists_good φ u D (by change (∑ j ∈ Ico 1 D, n.choose j) < _; omega)

end Cslib.CodingTheory.MultiblockWozencraft
