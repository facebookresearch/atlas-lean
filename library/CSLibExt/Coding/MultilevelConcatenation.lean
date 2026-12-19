/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.Tactic

/-!
# Multilevel concatenation of linear codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(1),(3), pp. 197–198. Part (1) asks for the
finite-field rate, redundancy bound and linearity. Part (3) asks for distance equality; here
the multilevel extension of the ordinary product-distance argument proves only a lower bound,
and a binary example shows it can be strict.
-/

namespace Cslib.CodingTheory.MultilevelConcatenation

open Module Finset

variable {F : Type*} [Field F] {c n T : ℕ} {M A : Fin c → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
  [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]

variable (outer : ∀ i, M i →ₗ[F] (Fin n → A i)) (inner : (∀ i, A i) →ₗ[F] (Fin T → F))

/-- **Multilevel linear encoder.** Over a field $F$, take $c$ levels with message spaces $M_i$
and symbol spaces $A_i$, all vector spaces over $F$. Level $i$ has a linear outer encoder from
$M_i$ to $n$ symbols in $A_i$. In each of the $n$ blocks a common linear inner encoder maps the
tuple of level symbols to $T$ coordinates over $F$, giving a word of length $nT$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12, pp. 197–198. The setup specifies the
blockwise encoder on finite-field coordinate spaces; part (1) asks for linearity. Here the
encoder is constructed as a linear map on arbitrary message and symbol spaces over a field. -/
@[expose] public def encode : (∀ i, M i) →ₗ[F] (Fin n × Fin T → F) where
  toFun m p := inner (fun i ↦ outer i (m i) p.1) p.2
  map_add' x y := by
    funext p
    change inner (fun i ↦ outer i (x i + y i) p.1) p.2 = _
    simp only [map_add, Pi.add_apply]
    exact congrFun (inner.map_add (fun i ↦ outer i (x i) p.1) (fun i ↦ outer i (y i) p.1)) p.2
  map_smul' r x := by
    funext p
    change inner (fun i ↦ outer i (r • x i) p.1) p.2 = _
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
    exact congrFun (inner.map_smul r (fun i ↦ outer i (x i) p.1)) p.2

private lemma inj_encode (ho : ∀ i, Function.Injective (outer i))
    (hi : Function.Injective inner) : Function.Injective (encode outer inner) := by
  intro x y he
  funext i
  apply ho i
  funext b
  have hb : (fun j ↦ outer j (x j) b) = (fun j ↦ outer j (y j) b) :=
    hi (funext (fun a ↦ congrFun he (b, a)))
  exact congrFun hb i

/-- **Dimension and rate of the image.** Fix a field $F$, $c$ finite-dimensional message spaces
$M_i$ and $c$ symbol spaces $A_i$ over $F$. Each outer linear encoder injects $M_i$ into $n$
symbols in $A_i$; the common inner linear encoder injects the tuple of symbols into $F^T$.
The image dimension is $\sum_i\dim_F M_i$. Dividing this by the length $nT$ gives the rate,
with real division interpreted as zero at length zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(1), pp. 197–198. The setup gives the message
dimension as the sum of the level dimensions, and part (1) asks for the rate formula over a
finite field. Here injectivity gives the image-rank identity over any field, including the
formal zero-length rate convention. -/
public theorem finrank_rate [∀ i, FiniteDimensional F (M i)]
    (ho : ∀ i, Function.Injective (outer i)) (hi : Function.Injective inner) :
    finrank F (encode outer inner).range = ∑ i, finrank F (M i) ∧
      (finrank F (encode outer inner).range : ℝ) / (n * T) =
        (∑ i, (finrank F (M i) : ℝ)) / (n * T) := by
  rw [LinearMap.finrank_range_of_inj (inj_encode outer inner ho hi), Module.finrank_pi_fintype]
  simp

/-- **Weighted outer rates and redundancy.** Over a field $F$, let $c,n,T>0$. At each of $c$
levels, an injective linear outer encoder takes a finite-dimensional message space $M_i$ into
$n$ symbols from a finite-dimensional space $A_i$ of positive dimension $t_i$. An injective
linear inner encoder maps the tuple of symbols to $F^T$. Write $s=\sum_i t_i$,
$w_i=t_i/s$ and $R_i=\dim_F M_i/(nt_i)$. The image rate $R=\dim_F C/(nT)$ satisfies
$R=(s/T)\sum_i w_i R_i$ and $1-R≤1-s/T+\sum_i w_i(1-R_i)$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(1), p. 198. It asks for the weighted rate
identity and redundancy inequality for finite-field coordinate codes. Here both are proved for
injective linear maps between finite-dimensional spaces over any field under the stated
positivity assumptions. -/
public theorem weighted_rate [∀ i, FiniteDimensional F (M i)] [∀ i, FiniteDimensional F (A i)]
    (hc : 0 < c) (hn : 0 < n) (hT : 0 < T) (ht : ∀ i, 0 < finrank F (A i))
    (ho : ∀ i, Function.Injective (outer i)) (hi : Function.Injective inner) :
    let t := fun i ↦ (finrank F (A i) : ℝ)
    let s := ∑ i, t i
    let w := fun i ↦ t i / s
    let R := fun i ↦ (finrank F (M i) : ℝ) / (n * t i)
    let rate := (finrank F (encode outer inner).range : ℝ) / (n * T)
    rate = s / T * ∑ i, w i * R i ∧ 1 - rate ≤ 1 - s / T + ∑ i, w i * (1 - R i) := by
  intro t s w R rate
  have ht' (i) : 0 < t i := by dsimp [t]; exact_mod_cast ht i
  have hs : 0 < s := sum_pos (fun i _ ↦ ht' i) ⟨⟨0, hc⟩, mem_univ _⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : rate = s / T * ∑ i, w i * R i := by
    rw [show rate = _ from (finrank_rate outer inner ho hi).2, sum_div, mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp only [w, R]
    field_simp [hs.ne', (ht' i).ne', hnr.ne', hTr.ne']
  have hsum : ∑ i, w i = 1 := by
    change ∑ i, t i / s = _
    rw [← sum_div, div_self hs.ne']
  have hsT : s ≤ T := by
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype, Module.finrank_fin_fun] at h
    simpa only [s, t, ← Nat.cast_sum] using (show ((∑ i, finrank F (A i) : ℕ) : ℝ) ≤ T by
      exact_mod_cast h)
  have hrem : 0 ≤ ∑ i, w i * (1 - R i) := by
    apply sum_nonneg
    intro i _
    have hi' := LinearMap.finrank_le_finrank_of_injective (ho i)
    rw [Module.finrank_pi_fintype] at hi'
    simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hi'
    apply mul_nonneg (div_nonneg (ht' i).le hs.le) (sub_nonneg.mpr _)
    apply (div_le_one (mul_pos hnr (ht' i))).mpr
    dsimp [t]; exact_mod_cast hi'
  have hprod := mul_nonneg (sub_nonneg.mpr ((div_le_one hTr).mpr hsT)) hrem
  simp_rw [mul_sub, mul_one] at hprod ⊢
  rw [sum_sub_distrib, hsum] at hprod ⊢
  exact ⟨heq, by nlinarith⟩

/-- **Inner code with a zero prefix.** For a field $F$, $c$ symbol spaces $A_i$ over $F$, a
linear inner encoder from their product to $F^T$, and a level $i<c$, take the image of tuples
whose coordinates at all levels strictly before $i$ vanish.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12, pp. 197–198 (zero-prefix subcodes for coordinate
spaces over a finite field). -/
@[expose] public def tailCode (i : Fin c) : LinearCode F (Fin T) :=
  Submodule.map inner (⨅ j : {j : Fin c // j < i}, LinearMap.ker (LinearMap.proj j.val))

private lemma mem_tail {i : Fin c} (x : ∀ j, A j) (hx : ∀ j < i, x j = 0) :
    inner x ∈ tailCode inner i := by
  refine ⟨x, (Submodule.mem_iInf _).mpr (fun j ↦ ?_), rfl⟩
  exact hx j.val j.property

/-- **The inner subcodes form a decreasing family.** Over a field $F$, let a linear encoder
map the product of $c$ symbol spaces $A_i$ to $F^T$. If $i≤j$ are two levels, every image word
obtained with all inputs before $j$ zero can also be obtained with all inputs before $i$ zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12, p. 198 (defines the finite-field zero-prefix
subcodes; their inclusion is proved here). -/
public theorem tailCode_antitone : Antitone (tailCode inner) := by
  intro i j hij w hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact mem_tail inner v fun l hl ↦ (Submodule.mem_iInf _).mp hv ⟨l, hl.trans_le hij⟩

private lemma hammingNorm_blocks [DecidableEq F] (w : Fin n × Fin T → F) :
    hammingNorm w = ∑ b, hammingNorm (fun a ↦ w (b, a)) := by
  simp only [hammingNorm, card_filter, Fintype.sum_prod_type]

/-- **Designed minimum distance.** Over a field $F$ with decidable equality, let $c>0$ linear
outer encoders map message spaces $M_i$ into length-$n$ words over symbol spaces $A_i$ with
decidable equality. Every nonzero message at level $i$ activates at least $D_i$ outer blocks.
An injective linear inner encoder maps each symbol tuple to $T$ field coordinates. Suppose its
subcode obtained by zeroing all levels before $i$ has minimum distance at least $d_i$. Then the
image of multilevel concatenation has minimum distance at least $\min_{i<c} D_i d_i$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §10.5, Exercise 10.12(3), p. 198. The exercise asks for equality of
relative distances; the hint suggests proving a lower bound on weight from the first nonzero
level. Here only the absolute minimum-distance lower bound is proved, from supplied outer
weights and inner tail-code distances. -/
public theorem designedDistance [DecidableEq F] [∀ i, DecidableEq (A i)] (hc : 0 < c)
    (D d : Fin c → ℕ) (hi : Function.Injective inner)
    (ho : ∀ i m, m ≠ 0 → D i ≤ hammingNorm (outer i m))
    (hd : ∀ i, (d i : ℕ∞) ≤ (tailCode inner i).minDist) :
    ((univ.inf' ⟨⟨0, hc⟩, mem_univ _⟩ (fun i ↦ D i * d i) : ℕ) : ℕ∞) ≤
      LinearCode.minDist (encode outer inner).range := by
  classical
  rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
  rintro _ ⟨m, rfl⟩ hm
  have hm' : m ≠ 0 := fun h ↦ hm (h ▸ map_zero _)
  let s := univ.filter fun i ↦ m i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi'⟩ := Function.ne_iff.mp hm'
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi'⟩⟩
  let i := s.min' hs
  have mi : m i ≠ 0 := (mem_filter.mp (s.min'_mem hs)).2
  have pre (j : Fin c) (hj : j < i) : m j = 0 := by
    by_contra h
    exact (not_le_of_gt hj) (s.min'_le j (mem_filter.mpr ⟨mem_univ _, h⟩))
  let x (b : Fin n) (j : Fin c) := outer j (m j) b
  let B := univ.filter fun b ↦ x b i ≠ 0
  have hw (b : Fin n) (hb : b ∈ B) : d i ≤ hammingNorm (inner (x b)) := by
    have hx : x b ≠ 0 := fun h ↦ (mem_filter.mp hb).2 (congrFun h i)
    have hn : inner (x b) ≠ 0 := fun h ↦ hx (hi ((map_zero inner) ▸ h))
    have hmem := mem_tail inner (i := i) (x b) (fun j hj ↦ by simp [x, pre j hj])
    have hh := (hd i).trans ((LinearCode.minDist_eq_minWeight (tailCode inner i)).le.trans
      (LinearCode.minWeight_le hmem hn))
    exact_mod_cast hh
  have hBi : D i ≤ B.card := ho i (m i) mi
  have hweight : hammingNorm (encode outer inner m) = ∑ b, hammingNorm (inner (x b)) :=
    hammingNorm_blocks _
  exact_mod_cast calc
    univ.inf' _ (fun j ↦ D j * d j) ≤ D i * d i := inf'_le _ (mem_univ i)
    _ ≤ B.card * d i := Nat.mul_le_mul_right _ hBi
    _ = ∑ _b ∈ B, d i := by simp
    _ ≤ ∑ b ∈ B, hammingNorm (inner (x b)) := sum_le_sum hw
    _ ≤ ∑ b, hammingNorm (inner (x b)) := sum_le_sum_of_subset_of_nonneg (subset_univ B) (by simp)
    _ = _ := hweight.symm

end Cslib.CodingTheory.MultilevelConcatenation
