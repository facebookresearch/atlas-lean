/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.RectangularCircuitExponent
import CSLibExt.Complexity.Algebraic.BilinearRecursionSize

/-!
# Valuations of tensors

Finite trilinear tensors with a coefficient one (`NonzeroTensor`), their rank and their product,
the comparison `RankLE`, and `TensorValuation`: functions on tensors that add up on products, are
monotone for `RankLE`, are at most the logarithm of the rank and take the value $\log n$ on the
diagonal tensor of size $n$. `nonempty_tensorValuation` states that over every field $F$ for which
$\omega(F) \le 2.373689703$ fails, one of them is at least $2.373689703 \log n$ on the
$n \times n$ matrix multiplication tensor for every $n > 0$ (`TensorValuation.MatMulBound`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.LaserMethod

open MatrixMultiplicationExponent Real

universe u

noncomputable section

/-! ### Tensors, ranks and valuations -/

/-- A trilinear tensor over $F$ with finite coordinate types `X`, `Y`, `Z`, coefficients `t`, and a
coefficient equal to $1$. -/
structure NonzeroTensor (F : Type u) [Field F] where
  /-- The first coordinate type. -/
  X : Type
  /-- The second coordinate type. -/
  Y : Type
  /-- The third coordinate type. -/
  Z : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [fz : Fintype Z]
  /-- The coefficients. -/
  t : X → Y → Z → F
  live : ∃ x y z, t x y z = 1

attribute [instance] NonzeroTensor.fx NonzeroTensor.fy NonzeroTensor.fz

variable {F : Type u} [Field F]

/-- The rank of a tensor: the `trilinearRank` of its coefficients. -/
def NonzeroTensor.rank (A : NonzeroTensor F) : ℕ := trilinearRank A.t

/-- The product $AB$ of two tensors: its coordinate types are the products of theirs, and its
coefficient at $((a, a'), (b, b'), (c, c'))$ is $A_{abc} B_{a'b'c'}$. -/
instance instMulNonzeroTensor : Mul (NonzeroTensor F) where
  mul A B := {
    X := A.X × B.X, Y := A.Y × B.Y, Z := A.Z × B.Z
    t := fun x y z => A.t x.1 y.1 z.1 * B.t x.2 y.2 z.2
    live := by
      obtain ⟨a, b, c, h⟩ := A.live
      obtain ⟨d, e, f, k⟩ := B.live
      exact ⟨(a, d), (b, e), (c, f), by simp [h, k]⟩ }

/-- The diagonal tensor of size $n > 0$ on `Fin n`: coefficient $1$ at $(i, i, i)$ and $0$
elsewhere. -/
abbrev diagonalTensor (F : Type u) [Field F] (n : ℕ) (hn : 0 < n) : NonzeroTensor F where
  X := Fin n
  Y := Fin n
  Z := Fin n
  t i j k := if i = j ∧ j = k then 1 else 0
  live := ⟨⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩, ite_eq_left ⟨rfl, rfl⟩⟩

/-- The tensor `squareMatrixMultiplicationTensor F n` of $n \times n$ matrix multiplication, for
$n > 0$. -/
abbrev matMulTensor (F : Type u) [Field F] (n : ℕ) (hn : 0 < n) : NonzeroTensor F where
  X := Fin n × Fin n
  Y := Fin n × Fin n
  Z := Fin n × Fin n
  t := squareMatrixMultiplicationTensor F n
  live := by
    let i : Fin n := ⟨0, hn⟩
    exact ⟨(i, i), (i, i), (i, i), by
      simp [squareMatrixMultiplicationTensor, matrixMultiplicationTensor]⟩

/-- The exponent bound $2.373689703$. -/
abbrev exponentBound : ℝ := 2373689703 / 1000000000

/-- `RankLE A B`: for every tensor $U$, the rank of $AU$ is at most that of $BU$. -/
def RankLE (A B : NonzeroTensor F) := ∀ U : NonzeroTensor F, (A * U).rank ≤ (B * U).rank

/-- A function $v$ on the tensors over $F$ with $v(AB) = v(A) + v(B)$, monotone for `RankLE`, at
most the logarithm of the rank, and equal to $\log n$ on the diagonal tensor of size $n$. -/
structure TensorValuation (F : Type u) [Field F] where
  /-- The valuation of each tensor. -/
  v : NonzeroTensor F → ℝ
  mul : ∀ A B, v (A * B) = v A + v B
  mono : ∀ {A B}, RankLE A B → v A ≤ v B
  rank : ∀ A, v A ≤ log A.rank
  diagVal : ∀ n hn, v (diagonalTensor F n hn) = log n

/-- `p.MatMulBound`: the valuation $p$ is at least $2.373689703 \log n$ on the $n \times n$ matrix
multiplication tensor, for every $n > 0$. -/
def TensorValuation.MatMulBound (p : TensorValuation F) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), exponentBound * log n ≤ p.v (matMulTensor F n hn)

/-! ### Rank -/

/-- Every tensor has positive rank. -/
theorem NonzeroTensor.rank_pos (A : NonzeroTensor F) : 0 < A.rank := by
  by_contra! h
  obtain ⟨l, hl, he⟩ := trilinearRank_spec A.t
  have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hl.trans h))
  obtain ⟨a, b, c, h1⟩ := A.live
  simpa [this, h1] using he a b c

/-- If $A_{abc} = \sum_{i \in I} x_i(a)\,y_i(b)\,z_i(c)$ for all coordinates, the rank of $A$ is at
most $|I|$. -/
theorem NonzeroTensor.rank_le_of_sum {A : NonzeroTensor F} {I : Type} [Fintype I]
    (x : I → A.X → F) (y : I → A.Y → F) (z : I → A.Z → F)
    (h : ∀ a b c, A.t a b c = ∑ i, x i a * y i b * z i c) : A.rank ≤ Fintype.card I := by
  classical
  apply trilinearRank_le
  refine ⟨Finset.univ.toList.map (fun i => ⟨x i, y i, z i⟩), by simp, ?_⟩
  intro a b c
  simpa only [List.map_map, Finset.sum_map_toList, Function.comp_apply,
    RankOneTrilinearTerm.eval] using h a b c

/-- Every tensor $A$ is $\sum_{i < r} x_i(a)\,y_i(b)\,z_i(c)$ for its rank $r$ and some functions
$x_i, y_i, z_i$. -/
private theorem NonzeroTensor.exists_sum_rank (A : NonzeroTensor F) : ∃ (x : Fin A.rank → A.X → F)
    (y : Fin A.rank → A.Y → F)
    (z : Fin A.rank → A.Z → F), ∀ a b c, A.t a b c = ∑ i, x i a * y i b * z i c := by
  obtain ⟨l, hl, he⟩ := trilinearRank_spec A.t
  have hh : A.rank = l.length := le_antisymm (trilinearRank_le ⟨l, le_rfl, he⟩) hl
  rw [hh]
  refine ⟨fun i => (l.get i).left, fun i => (l.get i).middle, fun i => (l.get i).right, ?_⟩
  intro a b c
  rw [he]
  conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
  rfl

/-- If $A_{abc} = B_{x(a)\,y(b)\,z(c)}$ for maps $x, y, z$ of the coordinates, the rank of $A$ is at
most that of $B$. -/
private theorem NonzeroTensor.rank_le_of_map {A B : NonzeroTensor F} (x : A.X → B.X) (y : A.Y → B.Y)
    (z : A.Z → B.Z)
    (h : ∀ a b c, A.t a b c = B.t (x a) (y b) (z c)) : A.rank ≤ B.rank := by
  obtain ⟨u, v, t, e⟩ := B.exists_sum_rank
  simpa using NonzeroTensor.rank_le_of_sum (A := A) (fun i a => u i (x a)) (fun i b => v i (y b))
    (fun i c => t i (z c)) (fun a b c => (h a b c).trans (e _ _ _))

/-- If $A_{abc} = B_{x(a)\,y(b)\,z(c)}$ for maps $x, y, z$ of the coordinates, then `RankLE A B`. -/
theorem rankLE_of_map {A B : NonzeroTensor F} (x : A.X → B.X) (y : A.Y → B.Y) (z : A.Z → B.Z)
    (h : ∀ a b c, A.t a b c = B.t (x a) (y b) (z c)) : RankLE A B := by
  intro U
  exact NonzeroTensor.rank_le_of_map (A := A * U) (B := B * U) (Prod.map x id) (Prod.map y id)
    (Prod.map z id)
    (fun a b c => congrArg (· * U.t a.2 b.2 c.2) (h a.1 b.1 c.1))

/-- The rank of $AB$ is at most the product of the ranks of $A$ and $B$. -/
private theorem NonzeroTensor.rank_mul_le (A B : NonzeroTensor F) : (A * B).rank ≤ A.rank *
    B.rank := by
  obtain ⟨x, y, z, h⟩ := A.exists_sum_rank
  obtain ⟨u, v, t, e⟩ := B.exists_sum_rank
  rw [← Fintype.card_fin A.rank, ← Fintype.card_fin B.rank, ← Fintype.card_prod]
  refine NonzeroTensor.rank_le_of_sum (A := A * B) (I := Fin A.rank × Fin B.rank)
    (fun i a => x i.1 a.1 * u i.2 a.2) (fun i b => y i.1 b.1 * v i.2 b.2)
    (fun i c => z i.1 c.1 * t i.2 c.2) ?_
  intro a b c
  change A.t a.1 b.1 c.1 * B.t a.2 b.2 c.2 = _
  rw [h, e, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The diagonal tensor of size $n$ has rank at most $n$. -/
private theorem rank_diagonalTensor_le (n : ℕ) (hn : 0 < n) : (diagonalTensor F n hn).rank ≤ n := by
  let f (i a : Fin n) : F := if i = a then 1 else 0
  suffices (diagonalTensor F n hn).rank ≤ Fintype.card (Fin n) by simpa
  refine NonzeroTensor.rank_le_of_sum (A := diagonalTensor F n hn) f f f ?_
  intro (a : Fin n) (b : Fin n) (c : Fin n)
  change (if a = b ∧ b = c then (1 : F) else 0) = _
  simp [f]; split_ifs <;> grind

/-- $AB$ and $BA$ have the same rank. -/
private theorem NonzeroTensor.rank_mul_comm (A B : NonzeroTensor F) : (A * B).rank =
    (B * A).rank := by
  have aux (S T : NonzeroTensor F) : (S * T).rank ≤ (T * S).rank :=
    NonzeroTensor.rank_le_of_map (A := S * T) (B := T * S) Prod.swap Prod.swap Prod.swap
      fun a b c => mul_comm (S.t a.1 b.1 c.1) (T.t a.2 b.2 c.2)
  exact le_antisymm (aux A B) (aux B A)

/-- $(AB)C$ and $A(BC)$ have the same rank. -/
private theorem NonzeroTensor.rank_mul_assoc (A B C : NonzeroTensor F) : (A * B * C).rank =
    (A * (B * C)).rank := by
  apply le_antisymm
  · exact NonzeroTensor.rank_le_of_map (A := A * B * C) (B := A * (B * C)) (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) fun a b c =>
        mul_assoc (A.t a.1.1 b.1.1 c.1.1) (B.t a.1.2 b.1.2 c.1.2) (C.t a.2 b.2 c.2)
  · exact NonzeroTensor.rank_le_of_map (A := A * (B * C)) (B := A * B * C)
      (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm fun a b c =>
        (mul_assoc (A.t a.1 b.1 c.1) (B.t a.2.1 b.2.1 c.2.1) (C.t a.2.2 b.2.2 c.2.2)).symm

/-- The rank of $A$ is at most that of $AB$. -/
private theorem NonzeroTensor.rank_le_rank_mul (A B : NonzeroTensor F) : A.rank ≤ (A * B).rank := by
  obtain ⟨i, j, k, h⟩ := B.live
  exact NonzeroTensor.rank_le_of_map (A := A) (B := A * B) (·, i) (·, j) (·, k) fun a b c => by
    change _ = A.t a b c * B.t i j k
    rw [h, mul_one]

/-- The product of $A$ with the diagonal tensor of size $1$ has the rank of $A$. -/
private theorem NonzeroTensor.rank_mul_diagonalTensor_one (A : NonzeroTensor F) :
    (A * diagonalTensor F 1 one_pos).rank = A.rank :=
  le_antisymm ((NonzeroTensor.rank_mul_le _ _).trans
    ((Nat.mul_le_mul_left _ (rank_diagonalTensor_le _ _)).trans
    (Nat.mul_one _).le)) (NonzeroTensor.rank_le_rank_mul _ _)

/-! ### Classes of tensors -/

/-- Tensors $A$ and $B$ are equivalent when $AU$ and $BU$ have the same rank for every tensor $U$.
-/
private instance rankSetoid : Setoid (NonzeroTensor F) where
  r A B := ∀ U, (A * U).rank = (B * U).rank
  iseqv := ⟨fun _ _ => rfl, fun h U => (h U).symm, fun h k U => (h U).trans (k U)⟩

/-- The classes of tensors for `rankSetoid`. -/
private def RankClass (F : Type u) [Field F] := Quotient (rankSetoid (F := F))
/-- The class of a tensor. -/
private def rankClass (A : NonzeroTensor F) : RankClass F := Quotient.mk _ A

/-- If $AU$ and $BU$ have the same rank for every tensor $U$, then $A$ and $B$ have the same class.
-/
private theorem rankClass_eq {A B : NonzeroTensor F} (h : ∀ U, (A * U).rank =
    (B * U).rank) : rankClass A = rankClass B :=
  Quotient.sound h

/-- $ABU$ and $BAU$ have the same rank. -/
private theorem NonzeroTensor.rank_mul_mul_comm (A B U : NonzeroTensor F) : (A * B * U).rank =
    (B * A * U).rank := by
  have aux (S T : NonzeroTensor F) : RankLE (S * T) (T * S) :=
    rankLE_of_map (A := S * T) (B := T * S) Prod.swap Prod.swap Prod.swap
      fun a b c => mul_comm (S.t a.1 b.1 c.1) (T.t a.2 b.2 c.2)
  exact le_antisymm (aux A B U) (aux B A U)

/-- The class of the diagonal tensor of size $1$. -/
private instance instOneRankClass : One (RankClass F) := ⟨rankClass (diagonalTensor F 1 one_pos)⟩
/-- The product of two classes: the class of the product of representatives. -/
private instance instMulRankClass : Mul (RankClass F) where
  mul := Quotient.lift₂ (fun A B => rankClass (A * B)) (by
    intro A B C D h k
    apply rankClass_eq
    intro U
    rw [NonzeroTensor.rank_mul_assoc, h (B * U), ← NonzeroTensor.rank_mul_assoc,
      C.rank_mul_mul_comm B, NonzeroTensor.rank_mul_assoc, k (C * U),
      ← NonzeroTensor.rank_mul_assoc, D.rank_mul_mul_comm C])

/-- The class of $AB$ is the product of the classes of $A$ and $B$. -/
private theorem rankClass_mul (A B : NonzeroTensor F) : rankClass A * rankClass B = rankClass
    (A * B) := rfl
/-- The classes of tensors form a commutative monoid for this product. -/
private instance instCommMonoidRankClass : CommMonoid (RankClass F) where
  mul_comm := by
    refine Quotient.ind₂ (fun A B => ?_)
    exact rankClass_eq (A.rank_mul_mul_comm B)
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c (fun A B C => ?_)
    apply rankClass_eq (A := A * B * C) (B := A * (B * C))
    intro U
    apply le_antisymm
    · exact rankLE_of_map (A := A * B * C) (B := A * (B * C)) (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (fun a b c =>
          mul_assoc (A.t a.1.1 b.1.1 c.1.1) (B.t a.1.2 b.1.2 c.1.2) (C.t a.2 b.2 c.2)) U
    · exact rankLE_of_map (A := A * (B * C)) (B := A * B * C) (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm (fun a b c =>
          (mul_assoc (A.t a.1 b.1 c.1) (B.t a.2.1 b.2.1 c.2.1) (C.t a.2.2 b.2.2 c.2.2)).symm) U
  one_mul := by
    refine Quotient.ind (fun A => ?_)
    exact rankClass_eq (A := diagonalTensor F 1 one_pos * A) (B := A) fun U => by
      rw [NonzeroTensor.rank_mul_assoc, (diagonalTensor F 1 one_pos).rank_mul_comm,
        NonzeroTensor.rank_mul_diagonalTensor_one]
  mul_one := by
    refine Quotient.ind (fun A => ?_)
    exact rankClass_eq (A := A * diagonalTensor F 1 one_pos) (B := A) fun U => by
      rw [NonzeroTensor.rank_mul_mul_comm, NonzeroTensor.rank_mul_assoc,
        (diagonalTensor F 1 one_pos).rank_mul_comm, NonzeroTensor.rank_mul_diagonalTensor_one]

/-- The logarithm of the rank of a representative, as a function on classes. -/
private def logRank : RankClass F → ℝ := Quotient.lift (fun A : NonzeroTensor F => log A.rank) (by
  intro A B h
  have he := h (diagonalTensor F 1 one_pos)
  rw [NonzeroTensor.rank_mul_diagonalTensor_one, NonzeroTensor.rank_mul_diagonalTensor_one] at he
  rw [he])

/-- `logRank` at $xy$ is at most the sum of its values at $x$ and $y$. -/
private theorem logRank_mul_le (x y : RankClass F) : logRank (x * y) ≤ logRank x + logRank y := by
  induction x, y using Quotient.inductionOn₂ with
  | _ A B =>
    change log ((A * B).rank) ≤ log A.rank + log B.rank
    have ha : (0 : ℝ) < A.rank := by exact_mod_cast A.rank_pos
    have hb : (0 : ℝ) < B.rank := by exact_mod_cast B.rank_pos
    rw [← log_mul ha.ne' hb.ne']
    exact log_le_log (by exact_mod_cast NonzeroTensor.rank_pos _)
      (by exact_mod_cast A.rank_mul_le B)

/-- `logRank` at $a$ is at most its value at $ab$. -/
private theorem le_logRank_mul (a b : RankClass F) : logRank a ≤ logRank (a * b) := by
  induction a, b using Quotient.inductionOn₂ with
  | _ A B =>
    exact log_le_log (by exact_mod_cast A.rank_pos) (by exact_mod_cast A.rank_le_rank_mul B)

/-! ### Additive functions below a subadditive function -/

section Separation
variable {M : Type*} [CommMonoid M] {f : M → ℝ}

/-- `FeasibleBounds f S`: the set $S$ of pairs $(x, a)$ contains $(1, 0)$, has $a \le f(x)$ for each
of its pairs, and contains $(xy, a + b)$ whenever it contains $(x, a)$ and $(y, b)$. -/
private def FeasibleBounds (f : M → ℝ) (S : Set (M × ℝ)) : Prop :=
  (1, 0) ∈ S ∧ (∀ ⦃x : M⦄ ⦃a : ℝ⦄, (x, a) ∈ S → a ≤ f x) ∧
    ∀ ⦃x y : M⦄ ⦃a b : ℝ⦄, (x, a) ∈ S → (y, b) ∈ S → (x * y, a + b) ∈ S

/-- Every set with `FeasibleBounds f` is contained in a maximal one. -/
private theorem exists_maximal_feasibleBounds {S : Set (M × ℝ)} (h : FeasibleBounds f S) :
    ∃ T, S ⊆ T ∧ Maximal (FeasibleBounds f) T := by
  refine zorn_subset_nonempty {T | FeasibleBounds f T} ?_ S h
  intro c sub chain ne
  refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨s, hs⟩ := ne
  refine ⟨Set.mem_sUnion_of_mem (sub hs).1 hs, ?_, ?_⟩
  · rintro x a ⟨t, ht, hx⟩
    exact (sub ht).2.1 hx
  · rintro x y a b ⟨t, ht, hx⟩ ⟨u, hu, hy⟩
    rcases chain.total ht hu with htu | hut
    · exact Set.mem_sUnion_of_mem ((sub hu).2.2 (htu hx) hy) hu
    · exact Set.mem_sUnion_of_mem ((sub ht).2.2 hx (hut hy)) ht

/-- If $S$ has `FeasibleBounds f` and $(x, a) \in S$, then $(x^n, na) \in S$. -/
private theorem FeasibleBounds.pow_mem {S : Set (M × ℝ)} (h : FeasibleBounds f S) {x : M} {a : ℝ}
    (hx : (x, a) ∈ S)
    (n : ℕ) : (x ^ n, n * a) ∈ S := by
  induction n with
  | zero => simpa using h.1
  | succ n ih => simpa [pow_succ, add_mul] using h.2.2 ih hx

/-- For $S$ maximal with `FeasibleBounds f`: $(x, a) \in S$ if and only if $b + na \le f(yx^n)$ for
every $(y, b) \in S$ and every $n$. -/
private theorem mem_iff_of_maximal {S : Set (M × ℝ)} (h : Maximal (FeasibleBounds f) S) (x : M)
    (a : ℝ) :
    (x, a) ∈ S ↔ ∀ y b, (y, b) ∈ S → ∀ n : ℕ, b + n * a ≤ f (y * x ^ n) := by
  have hs := h.prop
  constructor
  · exact fun ha _ _ hb n => hs.2.1 (hs.2.2 hb (FeasibleBounds.pow_mem hs ha n))
  intro ha
  let T : Set (M × ℝ) := {z | ∃ y b, (y, b) ∈ S ∧ ∃ n : ℕ, z = (y * x ^ n, b + n * a)}
  have st : S ⊆ T := by
    rintro ⟨y, b⟩ hy
    exact ⟨y, b, hy, 0, by simp⟩
  have ht : FeasibleBounds f T := by
    refine ⟨st hs.1, ?_, ?_⟩
    · rintro y b ⟨z, c, hz, k, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ha _ _ hz k
    · rintro y z b c ⟨u, d, hu, k, e⟩ ⟨v, g, hv, l, e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact ⟨_, _, hs.2.2 hu hv, k + l, by rw [pow_add, Nat.cast_add, add_mul]; congr 1 <;> ac_rfl⟩
  exact h.le_of_ge ht st (show (x, a) ∈ T from ⟨1, 0, hs.1, 1, by simp⟩)

/-- If $f(xy) \le f(x) + f(y)$ and $f(x) \le f(xy)$ for all $x, y$, then for every $T$ with
`FeasibleBounds f` some $v \le f$ with $v(xy) = v(x) + v(y)$ has $a \le v(x)$ for every
$(x, a) \in T$, and $v(x) \le v(y)$ whenever $f(xz) \le f(yz)$ for every $z$. -/
private theorem exists_additive_le (sub : ∀ x y, f (x * y) ≤ f x + f y)
    (mono : ∀ x y, f x ≤ f (x * y)) {T : Set (M × ℝ)} (ht : FeasibleBounds f T) :
    ∃ v : M → ℝ, (∀ x y, v (x * y) = v x + v y) ∧ (∀ x, v x ≤ f x) ∧
      (∀ x a, (x, a) ∈ T → a ≤ v x) ∧
      (∀ x y, (∀ z, f (x * z) ≤ f (y * z)) → v x ≤ v y) := by
  obtain ⟨S, ts, hs⟩ := exists_maximal_feasibleBounds ht
  have safe := hs.prop
  let v (x : M) := sSup {a | (x, a) ∈ S}
  have upper (x : M) : ∀ a, (x, a) ∈ S → a ≤ v x := fun _ ha =>
    le_csSup (s := {a | (x, a) ∈ S}) ⟨f x, fun _ h => safe.2.1 h⟩ ha
  have zero (x : M) : (x, (0 : ℝ)) ∈ S := by
    rw [mem_iff_of_maximal hs]
    intro y b hb n
    simpa using (safe.2.1 hb).trans (mono y (x ^ n))
  have att (x : M) : (x, v x) ∈ S := by
    rw [mem_iff_of_maximal hs]
    intro y b hb n
    by_cases hn : n = 0
    · simpa [hn] using safe.2.1 hb
    have hn' : 0 < (n : ℝ) := by positivity
    rw [← le_sub_iff_add_le', mul_comm, ← le_div_iff₀ hn']
    refine csSup_le ⟨0, zero x⟩ (fun a ha => ?_)
    rw [le_div_iff₀ hn', mul_comm, le_sub_iff_add_le']
    exact (mem_iff_of_maximal hs x a).mp ha y b hb n
  have fail (x : M) (e : ℝ) (he : 0 < e) : ∃ y b, (y, b) ∈ S ∧
      ∃ n : ℕ, f (y * x ^ n) < b + n * (v x + e) := by
    have no : ¬ (x, v x + e) ∈ S := fun h => (not_le.mpr (lt_add_of_pos_right _ he)) (upper x _ h)
    rw [mem_iff_of_maximal hs] at no
    push Not at no
    exact no
  have scale (x : M) (k : ℕ) : f (x ^ k) ≤ k * f x ∨ k = 0 := by
    induction k with
    | zero => exact Or.inr rfl
    | succ k ih =>
      left
      rcases ih with ih | rfl
      · rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact (sub _ _).trans (add_le_add_left ih _)
      · simp
  refine ⟨v, ?_, fun x => safe.2.1 (att x), fun x a ha => upper x a (ts ha), ?_⟩
  · intro x y
    refine le_antisymm ?_ (upper _ _ (safe.2.2 (att x) (att y)))
    by_contra! bad
    let e := (v (x * y) - (v x + v y)) / 2
    have he : 0 < e := by unfold e; linarith
    obtain ⟨s, a, sa, n, hx⟩ := fail x e he
    obtain ⟨t, b, tb, m, hy⟩ := fail y e he
    have hn : n ≠ 0 := by rintro rfl; simp at hx; exact hx.not_ge (safe.2.1 sa)
    have hm : m ≠ 0 := by rintro rfl; simp at hy; exact hy.not_ge (safe.2.1 tb)
    have p₁ := ((scale _ m).resolve_right hm).trans_lt
      (mul_lt_mul_of_pos_left hx (by positivity : (0 : ℝ) < m))
    have p₂ := ((scale _ n).resolve_right hn).trans_lt
      (mul_lt_mul_of_pos_left hy (by positivity : (0 : ℝ) < n))
    have p₃ := safe.2.1 (safe.2.2 (safe.2.2 (FeasibleBounds.pow_mem safe sa m)
      (FeasibleBounds.pow_mem safe tb n))
      (FeasibleBounds.pow_mem safe (att (x * y)) (n * m)))
    rw [show s ^ m * t ^ n * (x * y) ^ (n * m) = (s * x ^ n) ^ m * (t * y ^ m) ^ n by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m n]; ac_rfl] at p₃
    have h := (p₃.trans (sub _ _)).trans_lt (add_lt_add p₁ p₂)
    rw [Nat.cast_mul] at h
    unfold e at h
    linarith only [h]
  · intro x y xy
    apply upper
    rw [mem_iff_of_maximal hs]
    intro z b hz n
    refine ((mem_iff_of_maximal hs _ _).mp (att x) z b hz n).trans ?_
    clear hz
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ x]
      refine (xy _).trans ?_
      rw [← mul_assoc, mul_comm y z, pow_succ, ← mul_assoc, mul_right_comm z (y ^ n) y]
      exact ih (z * y)

end Separation

/-! ### Diagonal and matrix multiplication tensors -/

/-- `RankLE A D` for the diagonal tensor $D$ whose size is the rank of $A$. -/
private theorem rankLE_diagonalTensor_rank (A : NonzeroTensor F) : RankLE A
    (diagonalTensor F A.rank A.rank_pos) := by
  intro U
  obtain ⟨x, y, z, h⟩ := A.exists_sum_rank
  obtain ⟨u, v, t, e⟩ := (diagonalTensor F A.rank A.rank_pos * U).exists_sum_rank
  let I := Fin ((diagonalTensor F A.rank A.rank_pos * U).rank)
  suffices (A * U).rank ≤ Fintype.card I by simpa [I]
  refine NonzeroTensor.rank_le_of_sum (A := A * U) (I := I)
    (fun l a => ∑ i, x i a.1 * u l (i, a.2)) (fun l b => ∑ j, y j b.1 * v l (j, b.2))
    (fun l c => ∑ k, z k c.1 * t l (k, c.2)) ?_
  intro a b c
  change A.t a.1 b.1 c.1 * U.t a.2 b.2 c.2 = _
  rw [h, Finset.sum_mul]
  simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => enter [2, j]; rw [Finset.sum_comm]
  have key (j k : Fin A.rank) :
      (∑ l, x i a.1 * u l (i, a.2) * (y j b.1 * v l (j, b.2)) * (z k c.1 * t l (k, c.2))) =
      x i a.1 * y j b.1 * z k c.1 * ((if i = j ∧ j = k then (1 : F) else 0) * U.t a.2 b.2 c.2) := by
    have d := e (i, a.2) (j, b.2) (k, c.2)
    change (if i = j ∧ j = k then (1 : F) else 0) * U.t a.2 b.2 c.2 = _ at d
    rw [d, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  conv_rhs => enter [2, k, 2, j]; rw [key j k]
  simp [ite_and, mul_ite, ite_mul]

/-- If $A_{abc} = B_{x(a)\,y(b)\,z(c)}$ for bijections $x, y, z$ of the coordinates, then $A$ and
$B$ have the same class. -/
private theorem rankClass_eq_of_equiv {A B : NonzeroTensor F} (x : A.X ≃ B.X) (y : A.Y ≃ B.Y)
    (z : A.Z ≃ B.Z)
    (h : ∀ a b c, A.t a b c = B.t (x a) (y b) (z c)) : rankClass A = rankClass B := by
  apply rankClass_eq
  intro U
  refine le_antisymm (rankLE_of_map x y z h U)
    (rankLE_of_map (A := B) (B := A) x.symm y.symm z.symm ?_ U)
  intro a b c
  simp [h]

/-- The product of the matrix multiplication tensors of sizes $m$ and $n$ has the class of that of
size $mn$. -/
private theorem rankClass_matMulTensor_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    rankClass (matMulTensor F m hm) * rankClass (matMulTensor F n hn) = rankClass
      (matMulTensor F (m * n) (mul_pos hm hn)) := by
  let e : ((Fin m × Fin m) × (Fin n × Fin n)) ≃ Fin (m * n) × Fin (m * n) :=
    (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)
  rw [rankClass_mul]
  refine rankClass_eq_of_equiv e e e ?_
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨i, j⟩, ⟨k, l⟩⟩ ⟨⟨p, r⟩, ⟨s, t⟩⟩
  change squareMatrixMultiplicationTensor F m (a, b) (i, j) (p, r) *
    squareMatrixMultiplicationTensor F n (c, d) (k, l) (s, t) =
    squareMatrixMultiplicationTensor F (m * n) (finProdFinEquiv (a, c), finProdFinEquiv (b, d))
      (finProdFinEquiv (i, k), finProdFinEquiv (j, l)) (finProdFinEquiv (p, s), finProdFinEquiv
        (r, t))
  simp only [squareMatrixMultiplicationTensor, matrixMultiplicationTensor, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  split_ifs <;> grind

/-- The product of the diagonal tensors of sizes $m$ and $n$ has the class of that of size $mn$. -/
private theorem rankClass_diagonalTensor_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    rankClass (diagonalTensor F m hm) * rankClass (diagonalTensor F n hn) = rankClass
      (diagonalTensor F (m * n) (mul_pos hm hn)) := by
  rw [rankClass_mul]
  refine rankClass_eq_of_equiv finProdFinEquiv finProdFinEquiv finProdFinEquiv ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
  change (if a = c ∧ c = e then (1 : F) else 0) * (if b = d ∧ d = f then (1 : F) else 0) =
    if finProdFinEquiv (a, b) = finProdFinEquiv (c, d) ∧ finProdFinEquiv (c, d) = finProdFinEquiv
      (e, f)
      then 1 else 0
  simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  split_ifs <;> grind

/-- For $0 < m \le n$, `RankLE D D'` for the diagonal tensors $D$ of size $m$ and $D'$ of size $n$.
-/
private theorem rankLE_diagonalTensor_of_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ≤ n) :
    RankLE (diagonalTensor F m hm) (diagonalTensor F n hn) := by
  apply rankLE_of_map (Fin.castLE h) (Fin.castLE h) (Fin.castLE h)
  intro a b c
  simp [Fin.castLE_inj]

/-- The matrix multiplication tensor of size $1$ has the class $1$. -/
private theorem rankClass_matMulTensor_one : rankClass (matMulTensor F 1 one_pos) = 1 := by
  change rankClass _ = rankClass (diagonalTensor F 1 one_pos)
  let e : Fin 1 × Fin 1 ≃ Fin 1 := finProdFinEquiv (m := 1) (n := 1)
  refine rankClass_eq_of_equiv e e e ?_
  intro a b c
  simp only [matMulTensor, diagonalTensor, squareMatrixMultiplicationTensor,
    matrixMultiplicationTensor]
  rw [ite_eq_left ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    ite_eq_left ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩]

/-! ### A valuation from a violated bound -/

/-- If $\omega(F) \le 2.373689703$ fails, then for every $n > 0$, $2.373689703 \log n$ is at most
the logarithm of the rank of the $n \times n$ matrix multiplication tensor. -/
private theorem mul_log_le_logRank (bad : ¬ squareMatrixMultiplicationCircuitExponent F ≤
    ENNReal.ofReal exponentBound)
    (n : ℕ) (hn : 0 < n) : exponentBound * log n ≤ logRank (rankClass (matMulTensor F n hn)) := by
  change exponentBound * log n ≤ log ((matMulTensor F n hn).rank)
  by_cases ho : n = 1
  · subst n; simpa using log_natCast_nonneg ((matMulTensor F 1 one_pos).rank)
  have hn2 : 2 ≤ n := by omega
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hln := log_pos (show 1 < (n : ℝ) by linarith)
  let r := max ((matMulTensor F n hn).rank) (n ^ 2 + 1)
  have hnr : n ^ 2 < r := Nat.lt_of_succ_le (le_max_right _ _)
  have h := squareMatrixMultiplicationCircuitExponent_le_logb (F := F) hn2 hnr
    ((trilinearRank_spec _).mono (show (matMulTensor F n hn).rank ≤ r from le_max_left _ _))
  have hw : exponentBound * log n < log r := by
    apply (lt_div_iff₀ hln).mp
    exact lt_of_not_ge (fun e => bad (h.trans (ENNReal.ofReal_le_ofReal e)))
  rcases max_choice ((matMulTensor F n hn).rank) (n ^ 2 + 1) with e | e
  · rw [show r = _ from e] at hw; exact hw.le
  rw [show r = _ from e, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hw
  have h1 : (n : ℝ) ^ 2 + 1 ≤ 5 / 4 * (n : ℝ) ^ 2 := by nlinarith
  have h2 : (5 / 4 : ℝ) ^ 3 ≤ n := by linarith
  have h3 := log_le_log (by norm_num : (0 : ℝ) < (5 / 4 : ℝ) ^ 3) h2
  have h4 := log_le_log (by positivity) h1
  rw [log_pow] at h3
  rw [log_mul (by norm_num) (by positivity), log_pow] at h4
  unfold exponentBound at hw
  norm_num at h3 h4
  linarith

/-- A function $g$ on the positive integers with $g(mn) = g(m) + g(n)$, and $g(m) \le g(n)$ for
$m \le n$, is $n \mapsto c \log n$ for some $c \ge 0$. -/
private theorem exists_eq_mul_log (g : (n : ℕ) → 0 < n → ℝ)
    (add : ∀ m n hm hn, g (m * n) (mul_pos hm hn) = g m hm + g n hn)
    (mono : ∀ m n hm hn, m ≤ n → g m hm ≤ g n hn) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n hn, g n hn = c * log n := by
  have one : g 1 one_pos = 0 := by
    have h := add 1 1 one_pos one_pos
    change g 1 one_pos = _ at h
    linarith
  have nn (n : ℕ) (hn : 0 < n) : 0 ≤ g n hn := one ▸ mono 1 n one_pos hn hn
  have pow (n : ℕ) (hn : 0 < n) (k : ℕ) : g (n ^ k) (pow_pos hn k) = k * g n hn := by
    induction k with
    | zero => simpa using one
    | succ k ih =>
      simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact (add _ _ (pow_pos hn k) hn).trans (congrArg (· + g n hn) ih)
  have cross (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hn2 : 1 < n) :
      g m hm * log n ≤ g n hn * log m := by
    have ln := log_pos (by exact_mod_cast hn2 : (1 : ℝ) < n)
    by_contra! hh
    have pos := sub_pos.mpr hh
    obtain ⟨k, hk⟩ := exists_nat_gt (g n hn * log n / (g m hm * log n - g n hn * log m))
    have big := (div_lt_iff₀ pos).mp hk
    let l := ⌈k * log m / log n⌉₊
    have l₁ : (k : ℝ) * log m ≤ l * log n := (div_le_iff₀ ln).mp (Nat.le_ceil _)
    have l₂ : (l : ℝ) * log n < k * log m + log n := by
      have h : (l : ℝ) < (k : ℝ) * log m / log n + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by positivity) (log_natCast_nonneg _)) ln.le)
      simpa only [add_mul, div_mul_cancel₀ _ ln.ne', one_mul] using mul_lt_mul_of_pos_right h ln
    have hkl : m ^ k ≤ n ^ l := by
      have h : log ((m : ℝ) ^ k) ≤ log ((n : ℝ) ^ l) := by simpa [log_pow] using l₁
      exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp h
    have a := mono _ _ (pow_pos hm k) (pow_pos hn l) hkl
    rw [pow m hm k, pow n hn l] at a
    linarith only [big, mul_le_mul_of_nonneg_right a ln.le,
      mul_le_mul_of_nonneg_right l₂.le (nn n hn)]
  have l2 : 0 < log (2 : ℝ) := by exact log_pos (by norm_num)
  refine ⟨g 2 (by decide) / log 2, div_nonneg (nn _ _) l2.le, ?_⟩
  intro n hn
  by_cases h : n = 1
  · subst n; simp [one]
  have h₁ := cross n 2 hn (by decide) (by decide)
  have h₂ := cross 2 n (by decide) hn (by omega)
  norm_num at h₁ h₂
  rw [div_mul_eq_mul_div, eq_div_iff l2.ne']
  exact le_antisymm h₁ h₂

/-- If $\omega(F) \le 2.373689703$ fails, some `TensorValuation` over $F$ has `MatMulBound`. -/
theorem nonempty_tensorValuation (bad : ¬ squareMatrixMultiplicationCircuitExponent F ≤
    ENNReal.ofReal exponentBound) :
    ∃ p : TensorValuation F, p.MatMulBound := by
  let T : Set (RankClass F × ℝ) := {z | ∃ (n : ℕ) (hn : 0 < n), z =
    (rankClass (matMulTensor F n hn), exponentBound * log n)}
  have ht : FeasibleBounds logRank T := by
    refine ⟨⟨1, one_pos, by simp [rankClass_matMulTensor_one]⟩, ?_, ?_⟩
    · rintro x a ⟨n, hn, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact mul_log_le_logRank bad n hn
    · rintro x y a b ⟨m, hm, e⟩ ⟨n, hn, e'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact ⟨m * n, mul_pos hm hn, by
        rw [rankClass_matMulTensor_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
          mul_add]⟩
  obtain ⟨v, add, up, lo, mono⟩ := exists_additive_le logRank_mul_le le_logRank_mul ht
  have vm {A B : NonzeroTensor F} (h : RankLE A B) : v (rankClass A) ≤ v (rankClass B) := by
    apply mono
    intro z
    induction z using Quotient.inductionOn with
    | _ U => exact log_le_log (by exact_mod_cast (A * U).rank_pos) (by exact_mod_cast h U)
  obtain ⟨c, hc, hd⟩ := exists_eq_mul_log (fun n hn => v (rankClass (diagonalTensor F n hn)))
    (fun m n hm hn => by rw [← rankClass_diagonalTensor_mul, add])
      (fun _ _ _ _ h => vm (rankLE_diagonalTensor_of_le _ _ h))
  have rank (A : NonzeroTensor F) : v (rankClass A) ≤ c * log A.rank :=
    (vm (rankLE_diagonalTensor_rank _)).trans_eq (hd _ _)
  have mat (n : ℕ) (hn : 0 < n) : exponentBound * log n ≤ v (rankClass (matMulTensor F n hn)) :=
    lo _ _ ⟨n, hn, rfl⟩
  have lc : c ≤ 1 := by
    have h := up (rankClass (diagonalTensor F 2 (by decide)))
    rw [hd] at h
    have h' := h.trans (show log ((diagonalTensor F 2 (by decide)).rank) ≤ log (2 : ℝ) from
      log_le_log (by exact_mod_cast NonzeroTensor.rank_pos _)
        (by exact_mod_cast rank_diagonalTensor_le 2 (by decide) (F := F)))
    norm_num at h'
    exact (mul_le_iff_le_one_left (log_pos (by norm_num : (1 : ℝ) < 2))).mp h'
  have cp : 0 < c := by
    apply hc.lt_of_ne
    rintro rfl
    have h := (mat 2 (by decide)).trans (rank _)
    norm_num [exponentBound] at h
    linarith [log_pos (show (1 : ℝ) < 2 by norm_num)]
  refine ⟨⟨fun A => v (rankClass A) / c, ?_, fun h => div_le_div_of_nonneg_right (vm h) hc, ?_, ?_⟩,
    ?_⟩
  · intro A B; rw [← rankClass_mul, add, add_div]
  · intro A; rw [div_le_iff₀ cp, mul_comm]; exact rank A
  · intro n hn; rw [hd, mul_div_cancel_left₀ _ cp.ne']
  · intro n hn
    dsimp only
    rw [le_div_iff₀ cp]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num [exponentBound])
      (log_natCast_nonneg _)) lc).trans
      (mat n hn)

/-! ### Valuations of equivalent tensors -/

/-- Tensors of the same class have the same valuation. -/
private theorem TensorValuation.v_eq_of_rankClass_eq (p : TensorValuation F) {A B : NonzeroTensor F}
    (e : rankClass A = rankClass B) : p.v A = p.v B := by
  have h : ∀ U, (A * U).rank = (B * U).rank := Quotient.exact e
  exact le_antisymm (p.mono fun U => (h U).le) (p.mono fun U => (h U).ge)

/-- If $A_{abc} = B_{x(a)\,y(b)\,z(c)}$ for bijections $x, y, z$ of the coordinates, then $A$ and
$B$ have the same valuation. -/
theorem TensorValuation.v_eq_of_equiv (p : TensorValuation F) {A B : NonzeroTensor F}
    (x : A.X ≃ B.X) (y : A.Y ≃ B.Y)
    (z : A.Z ≃ B.Z) (h : ∀ a b c, A.t a b c = B.t (x a) (y b) (z c)) : p.v A = p.v B :=
  p.v_eq_of_rankClass_eq (rankClass_eq_of_equiv x y z h)

end

end Cslib.Complexity.Algebraic.LaserMethod
