/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.TricoloredSumFree
public import Mathlib.GroupTheory.Exponent
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Pigeonhole

/-!
# The group-theoretic approach to matrix multiplication in groups of bounded exponent

In the approach of Cohn, Kleinberg, Szegedy and Umans, a finite family of triples `(A i, B i, C i)`
of finite subsets of a finite abelian group `H` with the simultaneous triple product property
bounds the exponent `ω` of matrix multiplication through the inequality
`∑ i, (|A i| |B i| |C i|) ^ (ω / 3) ≤ |H|`. This file proves that in abelian groups of exponent at
most `ℓ` no such family proves a bound better than `ω ≤ 2 + ε`, where `ε > 0` depends only on `ℓ`.

* `SimultaneousTripleProductProperty A B C`: the property, for abelian groups written additively.
* `YieldsExponentBound A B C τ`: the inequality, read as a condition on a real number `w ≥ 2` in
  place of `ω`, forces `w ≤ τ`.
* `SimultaneousTripleProductProperty.sum_rpow_le_card`: in an abelian group of exponent at most `ℓ`,
  the inequality holds for `w = 2 + 2 c / ℓ`, where `c = 0.02831…` is
  `MathlibExt.Combinatorics.TricoloredSumFree.sumFreeConstant`.
* `exists_pos_forall_two_add_le_of_yieldsExponentBound`: the barrier.

The inequality for `ω` itself is a theorem of Cohn, Kleinberg, Szegedy and Umans (not read;
unverified). It is not proved here and no declaration of this file assumes it: the barrier concerns
what the inequality can imply.

The proof turns a family into a large tricolored sum-free set. In the `N`-th power of the family,
the indices with some fixed multiset of factors carry at least a fraction `1 / (N + 1) ^ |ι|` of
`(∑ i, (|A i| |B i| |C i|) ^ (2 / 3)) ^ N`. The product of this class with its two cyclic rotations
has sets of one common size `v`, and a set of integers without three-term progressions (Behrend)
selects nearly `v ^ 2` triples from each member that together form a tricolored sum-free set in
`H ^ (3 N)`. The bound for such sets gives
`∑ i, (|A i| |B i| |C i|) ^ (2 / 3) ≤ |H| ^ (1 - c / ℓ)` as `N` grows.

Sources: H. Cohn, R. Kleinberg, B. Szegedy and C. Umans, *Group-theoretic algorithms for matrix
multiplication*, 46th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2005), 379–388
(not read; unverified); J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin and
C. Umans, *On cap sets and the group-theoretic approach to matrix multiplication*, Discrete
Analysis (2017), arXiv:1605.06702 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Complexity.Algebraic.SimultaneousTripleProduct

open Finset MathlibExt.Combinatorics.TricoloredSumFree

variable {H ι : Type*}

/-- **Simultaneous triple product property.** Let `A`, `B`, `C` be families, indexed by a type `ι`,
of finite subsets of an abelian group `H`, written additively. They have the simultaneous triple
product property when, for all `i`, `j`, `k` and all `a ∈ A i`, `a' ∈ A j`, `b ∈ B j`, `b' ∈ B k`,
`c ∈ C k` and `c' ∈ C i`, the equation `(a - a') + (b - b') + (c - c') = 0` implies `i = j = k`,
`a = a'`, `b = b'` and `c = c'`. For `i = j = k` this is the triple product property of
`(A i, B i, C i)`.

Source: H. Cohn, R. Kleinberg, B. Szegedy and C. Umans, *Group-theoretic algorithms for matrix
multiplication*, 46th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2005), 379–388
(not read; unverified). -/
def SimultaneousTripleProductProperty [AddCommGroup H] (A B C : ι → Finset H) : Prop :=
  ∀ i j k, ∀ a ∈ A i, ∀ a' ∈ A j, ∀ b ∈ B j, ∀ b' ∈ B k, ∀ c ∈ C k, ∀ c' ∈ C i,
    a - a' + (b - b') + (c - c') = 0 → i = j ∧ j = k ∧ a = a' ∧ b = b' ∧ c = c'

/-- **Bound on the matrix multiplication exponent yielded by a construction.** Let `A`, `B`, `C` be
families of finite subsets of a type `H`, indexed by a finite type `ι`, and let `τ` be a real
number. Write `|H|` for the cardinality of `H`, read as `0` when `H` is infinite. The construction
yields the bound `ω ≤ τ` when every real `w ≥ 2` with `∑ i, (|A i| |B i| |C i|) ^ (w / 3) ≤ |H|`
satisfies `w ≤ τ`.

For a family with the simultaneous triple product property in a finite abelian group `H`, a theorem
of Cohn, Kleinberg, Szegedy and Umans (not read; unverified) gives this inequality for the exponent
`w = ω` of matrix multiplication, which is at least `2`, so that a construction yielding `ω ≤ τ` in
this sense proves `ω ≤ τ`. The definition, introduced here to state the barrier, is about the
inequality alone and does not assume their theorem.

Source: H. Cohn, R. Kleinberg, B. Szegedy and C. Umans, *Group-theoretic algorithms for matrix
multiplication*, 46th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2005), 379–388
(not read; unverified). -/
def YieldsExponentBound [Fintype ι] (A B C : ι → Finset H) (τ : ℝ) : Prop :=
  ∀ w : ℝ, 2 ≤ w →
    ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (w / 3) ≤ Nat.card H → w ≤ τ

/-! ### Operations on families with the simultaneous triple product property -/

/-- In an abelian group, the simultaneous triple product property is kept when the three families
are rotated from `A, B, C` to `B, C, A`. -/
private lemma stpp_rotate [AddCommGroup H] {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) : SimultaneousTripleProductProperty B C A := by
  intro i j k b hb b' hb' c hc c' hc' a ha a' ha' hsum
  obtain ⟨h1, h2, h3, h4, h5⟩ := h k i j a ha a' ha' b hb b' hb' c hc c' hc' (by
    rw [← hsum]
    abel)
  exact ⟨h2, by rw [← h2, h1], h4, h5, h3⟩

/-- In an abelian group, the simultaneous triple product property is kept when the families are
reindexed along an injective function `f`. -/
private lemma stpp_comp [AddCommGroup H] {κ : Type*} {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) {f : κ → ι} (hf : Function.Injective f) :
    SimultaneousTripleProductProperty (A ∘ f) (B ∘ f) (C ∘ f) := by
  intro i j k a ha a' ha' b hb b' hb' c hc c' hc' hsum
  obtain ⟨h1, h2, h3⟩ := h _ _ _ a ha a' ha' b hb b' hb' c hc c' hc' hsum
  exact ⟨hf h1, hf h2, h3⟩

/-- The products of two families with the simultaneous triple product property in abelian groups `H`
and `G` have that property in `H × G`. -/
private lemma stpp_prod [AddCommGroup H] {G κ : Type*} [AddCommGroup G]
    {A B C : ι → Finset H} {A' B' C' : κ → Finset G}
    (h : SimultaneousTripleProductProperty A B C)
    (h' : SimultaneousTripleProductProperty A' B' C') :
    SimultaneousTripleProductProperty (fun p : ι × κ => A p.1 ×ˢ A' p.2)
      (fun p => B p.1 ×ˢ B' p.2) (fun p => C p.1 ×ˢ C' p.2) := by
  intro i j k a ha a' ha' b hb b' hb' c hc c' hc' hsum
  simp only [mem_product] at ha ha' hb hb' hc hc'
  obtain ⟨h1, h2, h3, h4, h5⟩ := h _ _ _ _ ha.1 _ ha'.1 _ hb.1 _ hb'.1 _ hc.1 _ hc'.1
    (congr_arg Prod.fst hsum)
  obtain ⟨k1, k2, k3, k4, k5⟩ := h' _ _ _ _ ha.2 _ ha'.2 _ hb.2 _ hb'.2 _ hc.2 _ hc'.2
    (congr_arg Prod.snd hsum)
  exact ⟨Prod.ext h1 k1, Prod.ext h2 k2, Prod.ext h3 k3, Prod.ext h4 k4, Prod.ext h5 k5⟩

/-- The `N`-th power of a family with the simultaneous triple product property in an abelian group
`H` has that property in `Fin N → H`. -/
private lemma stpp_pow [AddCommGroup H] {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) (N : ℕ) :
    SimultaneousTripleProductProperty (fun f : Fin N → ι => Fintype.piFinset fun n => A (f n))
      (fun f => Fintype.piFinset fun n => B (f n))
      (fun f => Fintype.piFinset fun n => C (f n)) := by
  intro i j k a ha a' ha' b hb b' hb' c hc c' hc' hsum
  simp only [Fintype.mem_piFinset] at ha ha' hb hb' hc hc'
  have key (n : Fin N) := h _ _ _ _ (ha n) _ (ha' n) _ (hb n) _ (hb' n) _ (hc n) _ (hc' n)
    (congr_fun hsum n)
  exact ⟨funext fun n => (key n).1, funext fun n => (key n).2.1, funext fun n => (key n).2.2.1,
    funext fun n => (key n).2.2.2.1, funext fun n => (key n).2.2.2.2⟩

/-! ### Tricolored sum-free sets from the simultaneous triple product property -/

/-- For `v ≥ 1` there is a finite type `M` with three maps `α`, `β`, `γ` to `Fin v` such that
`α s = α t`, `β t = β u` and `γ u = γ s` together force `s = t = u`, and
`v ^ 2 ≤ 9 * exp (4 * √(log v)) * |M|`. The maps are `x`, `x + r` and `x + 2 r` with `r` in a set
without three-term progressions. -/
private lemma exists_matching {v : ℕ} (hv : 1 ≤ v) :
    ∃ (M : Type) (_ : Fintype M) (α β γ : M → Fin v),
      (∀ s t u, α s = α t → β t = β u → γ u = γ s → s = t ∧ t = u) ∧
      (v : ℝ) ^ 2 ≤ 9 * Real.exp (4 * √(Real.log v)) * Fintype.card M := by
  obtain ⟨R, hR, hcard, hfree⟩ := rothNumberNat_spec ((v + 2) / 3)
  set k := (v + 2) / 3 with hk
  have hkv : k ≤ v := by omega
  have hk1 : 1 ≤ k := by omega
  have hr (r : R) : (r : ℕ) < k := mem_range.1 (hR r.2)
  refine ⟨Fin k × R, inferInstance, fun s => ⟨s.1, by omega⟩,
    fun s => ⟨s.1 + s.2, by have := hr s.2; omega⟩,
    fun s => ⟨s.1 + 2 * s.2, by have := hr s.2; omega⟩, ?_, ?_⟩
  · rintro ⟨x₁, r₁⟩ ⟨x₂, r₂⟩ ⟨x₃, r₃⟩ h1 h2 h3
    simp only [Fin.mk.injEq] at h1 h2 h3
    have h4 : (r₂ : ℕ) = r₁ := hfree r₂.2 r₁.2 r₃.2 (by omega)
    have h5 : (r₃ : ℕ) = r₁ := by omega
    refine ⟨Prod.ext (Fin.ext h1) (Subtype.ext h4.symm), Prod.ext (Fin.ext ?_) (Subtype.ext ?_)⟩
    · simp only
      omega
    · simp only
      omega
  · have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hvk : (v : ℝ) ≤ 3 * k := by exact_mod_cast (by omega : v ≤ 3 * k)
    have hroth := Behrend.roth_lower_bound (N := k)
    have hexp : Real.exp (-4 * √(Real.log v)) ≤ Real.exp (-4 * √(Real.log k)) := by
      have : √(Real.log k) ≤ √(Real.log v) :=
        Real.sqrt_le_sqrt (Real.log_le_log hkR (by exact_mod_cast hkv))
      exact Real.exp_le_exp.2 (by linarith)
    have hRk : (k : ℝ) * Real.exp (-4 * √(Real.log v)) ≤ #R := by
      rw [hcard]
      exact (mul_le_mul_of_nonneg_left hexp hkR.le).trans hroth
    have hinv : Real.exp (4 * √(Real.log v)) * Real.exp (-4 * √(Real.log v)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
    calc (v : ℝ) ^ 2 ≤ (3 * k) ^ 2 := by gcongr
      _ = 9 * (Real.exp (4 * √(Real.log v)) * Real.exp (-4 * √(Real.log v))) * (k * k) := by
          rw [hinv]
          ring
      _ = 9 * Real.exp (4 * √(Real.log v)) * (k * (k * Real.exp (-4 * √(Real.log v)))) := by
          ring
      _ ≤ _ := by gcongr

/-- Let `A`, `B`, `C` have the simultaneous triple product property in an abelian group `H`, with
all sets of the same size `v`, and let `α`, `β`, `γ : M → Fin v` be such that `α s = α t`,
`β t = β u` and `γ u = γ s` together force `s = t = u`. Then `H` has a tricolored sum-free set
indexed by `ι × M`. -/
private lemma exists_isTricoloredSumFree [AddCommGroup H] {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) {v : ℕ} (hA : ∀ i, #(A i) = v)
    (hB : ∀ i, #(B i) = v) (hC : ∀ i, #(C i) = v) {M : Type*} {α β γ : M → Fin v}
    (hM : ∀ s t u, α s = α t → β t = β u → γ u = γ s → s = t ∧ t = u) :
    ∃ x y z : ι × M → H, IsTricoloredSumFree x y z := by
  let a (i : ι) : Fin v ≃ A i := ((A i).equivFinOfCardEq (hA i)).symm
  let b (i : ι) : Fin v ≃ B i := ((B i).equivFinOfCardEq (hB i)).symm
  let c (i : ι) : Fin v ≃ C i := ((C i).equivFinOfCardEq (hC i)).symm
  refine ⟨fun p => a p.1 (α p.2) - c p.1 (γ p.2), fun p => b p.1 (β p.2) - a p.1 (α p.2),
    fun p => c p.1 (γ p.2) - b p.1 (β p.2), ?_⟩
  rintro ⟨i, s⟩ ⟨j, t⟩ ⟨k, u⟩
  constructor
  · intro hsum
    simp only at hsum
    obtain ⟨rfl, rfl, h3, h4, h5⟩ := h i j k _ (a i (α s)).2 _ (a j (α t)).2 _ (b j (β t)).2 _
      (b k (β u)).2 _ (c k (γ u)).2 _ (c i (γ s)).2 (by
        rw [← hsum]
        abel)
    obtain ⟨rfl, rfl⟩ := hM s t u ((a i).injective (Subtype.ext h3))
      ((b i).injective (Subtype.ext h4)) ((c i).injective (Subtype.ext h5))
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h2
    simp only
    abel

/-- Let `H` be a finite abelian group whose elements all have order at most `ℓ`. If `A`, `B`, `C`
are families indexed by a type `ι` with the simultaneous triple product property, and all their sets
have the same size `v ≥ 1`, then
`|ι| * v ^ 2 ≤ 27 * exp (4 * √(log v)) * |H| ^ (1 - c / ℓ)`, where `c` is `sumFreeConstant` and
`|ι|` is read as `0` if `ι` is infinite. -/
private lemma card_index_mul_sq_le [AddCommGroup H] [Finite H] {ℓ : ℕ}
    (hℓ : ∀ h : H, addOrderOf h ≤ ℓ) {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) {v : ℕ} (hv : 1 ≤ v) (hA : ∀ i, #(A i) = v)
    (hB : ∀ i, #(B i) = v) (hC : ∀ i, #(C i) = v) :
    (Nat.card ι : ℝ) * v ^ 2 ≤
      27 * Real.exp (4 * √(Real.log v)) * (Nat.card H : ℝ) ^ (1 - sumFreeConstant / ℓ) := by
  obtain ⟨M, hM, α, β, γ, hαβγ, hcard⟩ := exists_matching hv
  obtain ⟨x, y, z, hxyz⟩ := exists_isTricoloredSumFree h hA hB hC hαβγ
  have hle := hxyz.card_le_three_mul_rpow (m := ℓ) (by
    rw [show {h : H | addOrderOf h ≤ ℓ} = Set.univ from Set.eq_univ_of_forall hℓ]
    exact AddSubgroup.closure_univ)
  rw [Nat.card_prod, Nat.cast_mul, Nat.card_eq_fintype_card (α := M)] at hle
  calc (Nat.card ι : ℝ) * v ^ 2 ≤
        Nat.card ι * (9 * Real.exp (4 * √(Real.log v)) * Fintype.card M) := by gcongr
    _ = 9 * Real.exp (4 * √(Real.log v)) * (Nat.card ι * Fintype.card M) := by ring
    _ ≤ 9 * Real.exp (4 * √(Real.log v)) *
        (3 * (Nat.card H : ℝ) ^ (1 - sumFreeConstant / ℓ)) := by gcongr
    _ = _ := by ring

/-! ### Powers of a family -/

/-- If `a, b ≥ 0` and `M ^ 2 * x ≤ a + b * M` for every natural number `M`, then `x ≤ 0`. -/
private lemma le_zero_of_sq_mul_le {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ M : ℕ, (M : ℝ) ^ 2 * x ≤ a + b * M) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨M, hM⟩ := exists_nat_gt ((a + b) / x)
  have hM1 : (1 : ℝ) ≤ M := by
    have h0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast h0
  rw [div_lt_iff₀ hx] at hM
  have h1 := mul_lt_mul_of_pos_left hM (zero_lt_one.trans_le hM1)
  have h2 := mul_le_mul_of_nonneg_left hM1 ha
  linarith [h M, show (M : ℝ) * (M * x) = (M : ℝ) ^ 2 * x by ring,
    show (M : ℝ) * (a + b) = a * M + b * M by ring]

private lemma log_sq_add_one_le (M : ℕ) : Real.log ((M : ℝ) ^ 2 + 1) ≤ 2 * M := by
  have h := Real.add_one_le_exp (M : ℝ)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [Real.log_le_iff_le_exp (by positivity), two_mul, Real.exp_add]
  nlinarith

open Classical in
/-- The type of `f : Fin N → ι`: the function that counts, for each `i : ι`, the `n` with
`f n = i`. -/
private noncomputable def typeOf {N : ℕ} (f : Fin N → ι) (i : ι) : Fin (N + 1) :=
  ⟨#{n | f n = i}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin N))⟩

/-- For a finite type `ι` and a function `g` to a commutative monoid, the product of the `g (f n)`
for `f : Fin N → ι` depends only on the type of `f`. -/
private lemma prod_comp_eq_prod_pow_typeOf [Fintype ι] {R : Type*} [CommMonoid R] {N : ℕ}
    (g : ι → R) (f : Fin N → ι) : ∏ n, g (f n) = ∏ i, g i ^ (typeOf f i : ℕ) := by
  classical
  rw [← prod_fiberwise' univ f g]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_const, typeOf]

/-- For a real-valued function `t` on a finite type `ι`, expand `(∑ i, t i) ^ N` over the functions
`f : Fin N → ι`. The terms of some type `τ` have sum at least `(∑ i, t i) ^ N / (N + 1) ^ |ι|`. -/
private lemma exists_typeOf [Fintype ι] (N : ℕ) (t : ι → ℝ) :
    ∃ τ : ι → Fin (N + 1), (∑ i, t i) ^ N ≤
      ((N : ℝ) + 1) ^ Fintype.card ι * ∑ f : Fin N → ι with typeOf f = τ, ∏ n, t (f n) := by
  classical
  obtain ⟨τ, hτ⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum (α := Fin N → ι)
    (β := ι → Fin (N + 1)) (f := fun f => typeOf f) (w := fun f => ∏ n, t (f n))
    (b := (∑ i, t i) ^ N / ((N : ℝ) + 1) ^ Fintype.card ι) (by
      rw [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_pow]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)])
  refine ⟨τ, ?_⟩
  rw [div_le_iff₀' (by positivity)] at hτ
  convert hτ

/-- Let `H` be a finite abelian group of exponent at most `ℓ`, and let `A`, `B`, `C` be families
indexed by a finite type `ι` with the simultaneous triple product property. If
`S = ∑ i, (|A i| |B i| |C i|) ^ (2 / 3)` is positive, then for every `N` the number `S ^ (3 N)` is
at most `|H| ^ (3 N (1 - c / ℓ))`, where `c` is `sumFreeConstant`, up to the factor
`27 * (N + 1) ^ (3 |ι|) * exp (4 * √(3 N log |H|))`. -/
private lemma sum_pow_le [AddCommGroup H] [Finite H] [Fintype ι] {ℓ : ℕ}
    (hℓ : AddMonoid.exponent H ≤ ℓ) {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C)
    (hS : 0 < ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ)) (N : ℕ) :
    ((∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ N) ^ 3 ≤
      (((N : ℝ) + 1) ^ Fintype.card ι) ^ 3 *
        (27 * Real.exp (4 * √(3 * N * Real.log (Nat.card H))) *
          (((Nat.card H : ℝ) ^ N) ^ 3) ^ (1 - sumFreeConstant / ℓ)) := by
  classical
  have := Fintype.ofFinite H
  set S := ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ)
  obtain ⟨τ, hτ⟩ := exists_typeOf N fun i => ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ)
  let a : ℕ := ∏ i, #(A i) ^ (τ i : ℕ)
  let b : ℕ := ∏ i, #(B i) ^ (τ i : ℕ)
  let c : ℕ := ∏ i, #(C i) ^ (τ i : ℕ)
  have hprod (D : ι → Finset H) (f : Fin N → ι) (hf : typeOf f = τ) :
      #(Fintype.piFinset fun n => D (f n)) = ∏ i, #(D i) ^ (τ i : ℕ) := by
    rw [Fintype.card_piFinset, prod_comp_eq_prod_pow_typeOf (fun i => #(D i)) f, hf]
  have hterm (f : Fin N → ι) (hf : typeOf f = τ) :
      ∏ n, ((#(A (f n)) * #(B (f n)) * #(C (f n)) : ℕ) : ℝ) ^ (2 / 3 : ℝ) =
        ((a * b * c : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    rw [Real.finsetProd_rpow _ _ fun _ _ => Nat.cast_nonneg _, ← Nat.cast_prod,
      prod_comp_eq_prod_pow_typeOf (fun i => #(A i) * #(B i) * #(C i)) f, hf]
    simp only [mul_pow, prod_mul_distrib, a, b, c]
  let Φ : Finset (Fin N → ι) := {f | typeOf f = τ}
  have hΦ (f : Φ) : typeOf (f : Fin N → ι) = τ := (mem_filter.1 f.2).2
  have hSN : S ^ N ≤ ((N : ℝ) + 1) ^ Fintype.card ι *
      (#Φ * ((a * b * c : ℕ) : ℝ) ^ (2 / 3 : ℝ)) := by
    refine hτ.trans_eq ?_
    rw [sum_congr rfl fun f hf => hterm f (mem_filter.1 hf).2, sum_const, nsmul_eq_mul]
  have hSNpos : 0 < S ^ N := pow_pos hS N
  have hv : 1 ≤ a * b * c := by
    by_contra hlt
    rw [Nat.lt_one_iff.1 (not_le.1 hlt), Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero,
      mul_zero] at hSN
    linarith
  have hΦne : Φ.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty.1 hcon, card_empty, Nat.cast_zero, zero_mul, mul_zero] at hSN
    linarith
  -- The three rotations of the family, on the index sets of type `τ`.
  have h1 := stpp_comp (stpp_pow h N) (f := ((↑) : Φ → Fin N → ι)) Subtype.val_injective
  have h2 := stpp_prod h1 (stpp_prod (stpp_rotate h1) (stpp_rotate (stpp_rotate h1)))
  have hord (x : (Fin N → H) × (Fin N → H) × (Fin N → H)) : addOrderOf x ≤ ℓ := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite)
      (addOrderOf_dvd_of_nsmul_eq_zero ?_)).trans hℓ
    have hz (y : Fin N → H) : AddMonoid.exponent H • y = 0 :=
      funext fun n => AddMonoid.exponent_nsmul_eq_zero (y n)
    exact Prod.ext (hz _) (Prod.ext (hz _) (hz _))
  have h3 := card_index_mul_sq_le hord h2 hv
    (fun p => by
      simp only [card_product, Function.comp_apply, hprod A _ (hΦ _), hprod B _ (hΦ _),
        hprod C _ (hΦ _), a, b, c]
      ring)
    (fun p => by
      simp only [card_product, Function.comp_apply, hprod A _ (hΦ _), hprod B _ (hΦ _),
        hprod C _ (hΦ _), a, b, c]
      ring)
    (fun p => by
      simp only [card_product, Function.comp_apply, hprod A _ (hΦ _), hprod B _ (hΦ _),
        hprod C _ (hΦ _), a, b, c]
      ring)
  have hcardK : Nat.card (Fin N → H) = Nat.card H ^ N := by simp
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, hcardK,
    Nat.card_eq_fintype_card (α := Φ), Fintype.card_coe] at h3
  -- The common size is at most `|H| ^ (3 N)`.
  have hlog : Real.log (a * b * c : ℕ) ≤ 3 * N * Real.log (Nat.card H) := by
    obtain ⟨f, hf⟩ := hΦne
    have hle (D : ι → Finset H) : ∏ i, #(D i) ^ (τ i : ℕ) ≤ Nat.card H ^ N := by
      rw [← hprod D f (mem_filter.1 hf).2, ← hcardK, Nat.card_eq_fintype_card]
      exact card_le_univ _
    calc Real.log (a * b * c : ℕ) ≤ Real.log ((Nat.card H : ℝ) ^ (3 * N)) := by
          refine Real.log_le_log (by exact_mod_cast hv) ?_
          rw [show 3 * N = N + N + N by ring, pow_add, pow_add]
          exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (hle A) (hle B)) (hle C)
      _ = _ := by
          rw [Real.log_pow]
          push_cast
          ring
  calc (S ^ N) ^ 3 ≤ (((N : ℝ) + 1) ^ Fintype.card ι *
        (#Φ * ((a * b * c : ℕ) : ℝ) ^ (2 / 3 : ℝ))) ^ 3 := by gcongr
    _ = (((N : ℝ) + 1) ^ Fintype.card ι) ^ 3 *
        (((#Φ * (#Φ * #Φ) : ℕ) : ℝ) * ((a * b * c : ℕ) : ℝ) ^ 2) := by
        have h23 : (((a * b * c : ℕ) : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = ((a * b * c : ℕ) : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
          norm_num
        rw [mul_pow, mul_pow (#Φ : ℝ), h23]
        push_cast
        ring
    _ ≤ (((N : ℝ) + 1) ^ Fintype.card ι) ^ 3 *
        (27 * Real.exp (4 * √(Real.log (a * b * c : ℕ))) *
          ((Nat.card H ^ N * (Nat.card H ^ N * Nat.card H ^ N) : ℕ) : ℝ) ^
            (1 - sumFreeConstant / ℓ)) := by gcongr
    _ ≤ _ := by
        rw [show ((Nat.card H ^ N * (Nat.card H ^ N * Nat.card H ^ N) : ℕ) : ℝ) =
          ((Nat.card H : ℝ) ^ N) ^ 3 by push_cast; ring]
        gcongr

/-- Let `H` be a finite abelian group of exponent at most `ℓ`, and let `A`, `B`, `C` be families
indexed by a finite type `ι` with the simultaneous triple product property. Then
`∑ i, (|A i| |B i| |C i|) ^ (2 / 3) ≤ |H| ^ (1 - c / ℓ)`, where `c` is `sumFreeConstant`. -/
private lemma sum_rpow_two_thirds_le [AddCommGroup H] [Finite H] [Fintype ι] {ℓ : ℕ}
    (hℓ : AddMonoid.exponent H ≤ ℓ) {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) :
    ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
      (Nat.card H : ℝ) ^ (1 - sumFreeConstant / ℓ) := by
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hL : 0 ≤ Real.log (Nat.card H) := Real.log_natCast_nonneg _
  have hS0 : 0 ≤ ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ) :=
    sum_nonneg fun i _ => by positivity
  obtain hS | hS := hS0.eq_or_lt
  · rw [← hS]
    positivity
  have key := sum_pow_le hℓ h hS
  set S := ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ)
  set L := Real.log (Nat.card H)
  have hX : 3 * (Real.log S - (1 - sumFreeConstant / ℓ) * L) ≤ 0 := by
    refine le_zero_of_sq_mul_le (a := Real.log 27) (b := 6 * Fintype.card ι + 4 * √(3 * L))
      (Real.log_nonneg (by norm_num)) (by positivity) fun M => ?_
    have h1 := Real.log_le_log (by positivity) (key (M ^ 2))
    have hsqrt : √(3 * ((M ^ 2 : ℕ) : ℝ) * L) = M * √(3 * L) := by
      rw [show 3 * ((M ^ 2 : ℕ) : ℝ) * L = (M : ℝ) ^ 2 * (3 * L) by push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg M)]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow (by positivity),
      hsqrt, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow] at h1
    have h2 := mul_le_mul_of_nonneg_left (log_sq_add_one_le M)
      (show (0 : ℝ) ≤ 3 * Fintype.card ι by positivity)
    push_cast at h1
    change _ ≤ _ at h1
    nlinarith
  rw [Real.rpow_def_of_pos hH, ← Real.exp_log hS]
  exact Real.exp_le_exp.2 (by linarith)

/-- In a finite abelian group `H`, let `A`, `B`, `C` have the simultaneous triple product property.
If `C i` is nonempty, then `|A i| * |B i| ≤ |H|`, since the differences `a - b` are distinct. -/
private lemma card_mul_card_le [AddCommGroup H] [Finite H] {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) {i : ι} (hC : (C i).Nonempty) :
    #(A i) * #(B i) ≤ Nat.card H := by
  classical
  have := Fintype.ofFinite H
  obtain ⟨c, hc⟩ := hC
  rw [← card_product, Nat.card_eq_fintype_card, ← card_univ]
  refine card_le_card_of_injOn (fun p => p.1 - p.2) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab' heq
  obtain ⟨-, -, h1, h2, -⟩ := h i i i a hab.1 a' hab'.1 b' hab'.2 b hab.2 c hc c hc (by
    rw [show a - a' + (b' - b) + (c - c) = (a - b) - (a' - b') by abel, heq, sub_self])
  exact Prod.ext h1 h2.symm

/-! ### The barrier -/

/-- **The group-theoretic inequality holds slightly above two in groups of bounded exponent.** Let
`H` be a finite abelian group of exponent at most `ℓ`, and let `A`, `B`, `C` be families of finite
subsets of `H`, indexed by a finite type `ι`, with the simultaneous triple product property. Then
`∑ i, (|A i| |B i| |C i|) ^ ((2 + 2 c / ℓ) / 3) ≤ |H|`, where `c = 0.02831…` is `sumFreeConstant`.
The explicit value `2 c / ℓ` is derived here.

Source: J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin and C. Umans, *On
cap sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017),
arXiv:1605.06702 (not read; unverified). -/
theorem SimultaneousTripleProductProperty.sum_rpow_le_card [AddCommGroup H] [Finite H] [Fintype ι]
    {ℓ : ℕ} (hℓ : AddMonoid.exponent H ≤ ℓ) {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) :
    ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ ((2 + 2 * sumFreeConstant / ℓ) / 3) ≤
      Nat.card H := by
  have hH : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  have hc : 0 < sumFreeConstant := lt_of_lt_of_le (by norm_num) sumFreeConstant_mem_Ico.1
  set δ := sumFreeConstant / ℓ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hterm (i : ι) :
      ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ ((2 + 2 * sumFreeConstant / ℓ) / 3) ≤
      ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (Nat.card H : ℝ) ^ δ := by
    obtain hn | hn := Nat.eq_zero_or_pos (#(A i) * #(B i) * #(C i))
    · rw [hn, Nat.cast_zero, Real.zero_rpow (by positivity)]
      positivity
    · have hA : (A i).Nonempty :=
        card_pos.1 (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hn))
      have hB : (B i).Nonempty := card_pos.1 (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right hn))
      have hC : (C i).Nonempty := card_pos.1 (Nat.pos_of_mul_pos_left hn)
      have hsq : (((#(A i) * #(B i) * #(C i) : ℕ) : ℝ)) ^ 2 ≤ (Nat.card H : ℝ) ^ 3 := by
        have h1 := card_mul_card_le h hC
        have h2 := card_mul_card_le (stpp_rotate h) hA
        have h3 := card_mul_card_le (stpp_rotate (stpp_rotate h)) hB
        have h4 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        have h5 : (#(A i) * #(B i) * #(C i)) ^ 2 ≤ Nat.card H ^ 3 := by
          calc _ = #(A i) * #(B i) * (#(B i) * #(C i)) * (#(C i) * #(A i)) := by ring
            _ ≤ _ := h4
            _ = _ := by ring
        exact_mod_cast h5
      have hn' : (0 : ℝ) < (#(A i) * #(B i) * #(C i) : ℕ) := by exact_mod_cast hn
      rw [show (2 + 2 * sumFreeConstant / ℓ) / 3 = 2 / 3 + 2 * (δ / 3) by rw [hδ]; ring,
        Real.rpow_add hn', Real.rpow_mul hn'.le, Real.rpow_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ ((Nat.card H : ℝ) ^ 3) ^ (δ / 3) := by gcongr
        _ = _ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
            congr 1
            push_cast
            ring
  calc _ ≤ ∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (Nat.card H : ℝ) ^ δ :=
        sum_le_sum fun i _ => hterm i
    _ = (∑ i, ((#(A i) * #(B i) * #(C i) : ℕ) : ℝ) ^ (2 / 3 : ℝ)) * (Nat.card H : ℝ) ^ δ := by
        rw [sum_mul]
    _ ≤ (Nat.card H : ℝ) ^ (1 - δ) * (Nat.card H : ℝ) ^ δ := by
        gcongr
        exact sum_rpow_two_thirds_le hℓ h
    _ = Nat.card H := by
        rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_one]

/-- **Explicit barrier for the group-theoretic approach in groups of bounded exponent.** Let `H` be
a finite abelian group of exponent at most `ℓ`, and let `A`, `B`, `C` be families of finite subsets
of `H`, indexed by a finite type `ι`, with the simultaneous triple product property. If they yield
the bound `ω ≤ τ`, in the sense of `YieldsExponentBound`, then `2 + 2 c / ℓ ≤ τ`, where
`c = 0.02831…` is `sumFreeConstant`. The explicit value `2 c / ℓ` is derived here.

Source: J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin and C. Umans, *On
cap sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017),
arXiv:1605.06702 (not read; unverified). -/
theorem YieldsExponentBound.two_add_le [AddCommGroup H] [Finite H] [Fintype ι] {ℓ : ℕ}
    (hℓ : AddMonoid.exponent H ≤ ℓ) {A B C : ι → Finset H}
    (h : SimultaneousTripleProductProperty A B C) {τ : ℝ} (hτ : YieldsExponentBound A B C τ) :
    2 + 2 * sumFreeConstant / ℓ ≤ τ := by
  have hc : 0 < sumFreeConstant := lt_of_lt_of_le (by norm_num) sumFreeConstant_mem_Ico.1
  exact hτ _ (le_add_of_nonneg_right (by positivity)) (h.sum_rpow_le_card hℓ)

universe u v

/-- **Bounded exponent obstructs the group-theoretic approach to matrix multiplication.** For every
natural number `ℓ` there is `ε > 0` such that no construction with the simultaneous triple product
property in a finite abelian group of exponent at most `ℓ` yields a bound better than `ω ≤ 2 + ε`:
if finite families `A`, `B`, `C` of finite subsets of such a group have the property and yield the
bound `ω ≤ τ`, in the sense of `YieldsExponentBound`, then `2 + ε ≤ τ`. In particular no such
construction yields `ω ≤ 2`, and all the bounds they yield stay at least `ε` above `2`.

Source: J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin and C. Umans, *On
cap sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017),
arXiv:1605.06702 (not read; unverified). -/
theorem exists_pos_forall_two_add_le_of_yieldsExponentBound (ℓ : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : Type u) [AddCommGroup H] [Finite H], AddMonoid.exponent H ≤ ℓ →
      ∀ (ι : Type v) [Fintype ι] (A B C : ι → Finset H),
        SimultaneousTripleProductProperty A B C → ∀ τ : ℝ, YieldsExponentBound A B C τ →
          2 + ε ≤ τ := by
  have hc : 0 < sumFreeConstant := lt_of_lt_of_le (by norm_num) sumFreeConstant_mem_Ico.1
  obtain rfl | hℓ := Nat.eq_zero_or_pos ℓ
  · exact ⟨1, one_pos, fun H _ _ hH => absurd (Nat.le_zero.1 hH)
      AddMonoid.exponent_ne_zero_of_finite⟩
  · exact ⟨2 * sumFreeConstant / ℓ, by positivity, fun H _ _ hH ι _ A B C h τ hτ =>
      hτ.two_add_le hH h⟩

end Cslib.Complexity.Algebraic.SimultaneousTripleProduct
