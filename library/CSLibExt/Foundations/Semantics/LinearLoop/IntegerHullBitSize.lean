/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Lemmas
import MathlibExt.Geometry.FourierMotzkin

/-!
# Integer hulls and bit sizes of polyhedra

A rational polyhedron in `ℚ^n` is the solution set of a finite system `A x ≤ b` of rational
inequalities, and its integer hull is the convex hull of its integer points. The bit sizes of
integers, rationals, vectors and inequalities follow Schrijver. The facet and vertex sizes of a
polyhedron are the least bit budgets of an inequality description and of a generator
representation, with integer generators for integer polyhedra.

## Main definitions

* `integerPoints`, `IsRationalPolyhedron`, `integerHull` and `IsIntegerPolyhedron`
* `intBitSize`, `ratBitSize`, `vecBitSize` and `ineqBitSize`
* `facetSize` and `vertexSize`

## Main results

* `isRationalPolyhedron_integerHull_and_isLeast_sizes`: the integer hull of a rational polyhedron
  is again a rational polyhedron, the rational bit size agrees with the lowest-terms convention,
  and the least budgets defining the facet and vertex sizes exist and are attained.

## Implementation notes

The proof works over `ℚ` throughout. Fourier–Motzkin elimination
(`MathlibExt.Geometry.LinearProgramming.exists_coordinate_extension_iff_fourier_motzkin`) shows
that eliminating auxiliary variables from a finite rational system leaves a rational polyhedron.
This gives Weyl's theorem: `conv V + cone R` is a rational polyhedron for finite `V` and `R`.
Farkas' lemma for finitely generated cones follows, and from it Minkowski's theorem, first for
cones by polarity and then for polyhedra by homogenization. Finally, with the rays `R` scaled to
integer vectors, the integer hull of `conv V + cone R` is `conv Z + cone R`, where `Z` is the
finite set of integer points of `conv V + {∑ⱼ μⱼ rⱼ | 0 ≤ μ ≤ 1}`. An integer polyhedron is its
own integer hull, so this also gives it a generator representation with integer generators.

## References

* Amir M. Ben-Amram and Samir Genaim, *Ranking Functions for Linear-Constraint Loops*,
  Journal of the ACM 61(4), Article 26, 2014, §2.1. https://doi.org/10.1145/2629488
* Alexander Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §2.1 (sizes)
  and §16.3 (integer polyhedra).
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Cslib.Semantics.LinearLoop

variable {n : ℕ}

/-- **Integer points.** The points of `ℚ^n` all of whose coordinates are integers, that is, the
image of `ℤ^n` under the coordinatewise embedding. -/
def integerPoints (n : ℕ) : Set (Fin n → ℚ) :=
  Set.range fun z : Fin n → ℤ ↦ fun i ↦ (z i : ℚ)

/-- **Rational polyhedron.** A set `P ⊆ ℚ^n` is a rational polyhedron when it is the solution set
of a finite system `A x ≤ b` (componentwise) with rational `A` and `b`; a system with no rows
describes all of `ℚ^n`. See Ben-Amram and Genaim, §2.1. -/
def IsRationalPolyhedron (P : Set (Fin n → ℚ)) : Prop :=
  ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ), P = {x | A *ᵥ x ≤ b}

/-- **Integer hull.** The integer hull `P_I = conv(P ∩ ℤ^n)` of `P ⊆ ℚ^n`, the convex hull over
`ℚ` of the integer points of `P`. Ben-Amram and Genaim define the integer hull of a rational
polyhedron `P ⊆ ℚ^n`. See Ben-Amram and Genaim, §2.1. -/
def integerHull (P : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  convexHull ℚ (P ∩ integerPoints n)

/-- **Integer polyhedron.** A rational polyhedron equal to its integer hull, `P = P_I`
(Schrijver, §16.3, calls it integral). -/
def IsIntegerPolyhedron (P : Set (Fin n → ℚ)) : Prop :=
  IsRationalPolyhedron P ∧ integerHull P = P

/-- **Bit size of an integer.** `‖x‖ = 1 + ⌈log₂(|x| + 1)⌉`: one sign bit plus the binary length
of `|x|`, so `‖0‖ = 1`. Here `Nat.clog 2 k` is `⌈log₂ k⌉`. See Ben-Amram and Genaim, §2.1, and
Schrijver, §2.1. -/
def intBitSize (x : ℤ) : ℕ :=
  1 + Nat.clog 2 (x.natAbs + 1)

/-- **Bit size of a rational.** An integer `r` has its integer bit size; a non-integer `r = p / q`
in lowest terms with `q ≥ 1` has `‖r‖ = 1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉`. Lean's `Rat.num`
and `Rat.den` are the reduced numerator and positive denominator. See Ben-Amram and Genaim, §2.1,
and Schrijver, §2.1. -/
def ratBitSize (r : ℚ) : ℕ :=
  if r.den = 1 then intBitSize r.num
  else 1 + Nat.clog 2 (r.num.natAbs + 1) + Nat.clog 2 (r.den + 1)

/-- **Bit size of a vector.** For `a ∈ ℚ^n`, `‖a‖ = n + ∑ᵢ ‖aᵢ‖`. See Ben-Amram and Genaim,
§2.1. -/
def vecBitSize (a : Fin n → ℚ) : ℕ :=
  n + ∑ i, ratBitSize (a i)

/-- **Bit size of an inequality.** The inequality `a ⬝ x ≤ c` with `a ∈ ℚ^n` and `c ∈ ℚ` has
size `1 + ‖c‖ + ‖a‖`. See Ben-Amram and Genaim, §2.1. -/
def ineqBitSize (a : Fin n → ℚ) (c : ℚ) : ℕ :=
  1 + ratBitSize c + vecBitSize a

/-- **Facet size.** `‖P‖_f` is the least `φ ≥ n` such that `P = {x | A x ≤ b}` for a finite
rational system each of whose inequalities `Aᵢ ⬝ x ≤ bᵢ` has bit size at most `φ`. For a set that
is not a rational polyhedron no such `φ` exists, and the value is the junk value `0`. See
Ben-Amram and Genaim, §2.1. -/
noncomputable def facetSize (P : Set (Fin n → ℚ)) : ℕ :=
  sInf {φ | n ≤ φ ∧ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    P = {x | A *ᵥ x ≤ b} ∧ ∀ i, ineqBitSize (A i) (b i) ≤ φ}

/-- **Vertex size.** `‖P‖_v` is the least `ψ ≥ n` such that
`P = conv{x₁, …, x_k} + cone{y₁, …, y_l}` (the convex hull of the `xᵢ` plus the cone of all
nonnegative rational combinations of the `yⱼ`) with every `xᵢ` and every `yⱼ` of bit size at most
`ψ`; when `P` is an integer polyhedron (`P = P_I`), the generators `xᵢ` and `yⱼ` are required to
be integer vectors.
The empty generator representation (`k = l = 0`) describes `∅`, so `‖∅‖_v = n`. For a set with no
such representation the value is the junk value `0`. See Ben-Amram and Genaim, §2.1. -/
noncomputable def vertexSize (P : Set (Fin n → ℚ)) : ℕ :=
  sInf {ψ | n ≤ ψ ∧ ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ),
    P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
    (∀ i, vecBitSize (x i) ≤ ψ) ∧ (∀ j, vecBitSize (y j) ≤ ψ) ∧
    (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n)}

/-! ### Projections of rational polyhedra -/

private theorem isRationalPolyhedron_of_finite {κ : Type*} [Finite κ]
    (a : κ → Fin n → ℚ) (b : κ → ℚ) :
    IsRationalPolyhedron {x : Fin n → ℚ | ∀ i, a i ⬝ᵥ x ≤ b i} := by
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, Matrix.of fun i ↦ a (e.symm i), fun i ↦ b (e.symm i), ?_⟩
  ext x
  exact ⟨fun h i ↦ h _, fun h i ↦ by simpa [Matrix.mulVec] using h (e i)⟩

/-- One-variable Fourier–Motzkin elimination, read off the library's coordinate version. -/
private theorem exists_forall_mul_le {κ : Type*} [Finite κ] (c f : κ → ℚ)
    (h₀ : ∀ i, c i = 0 → 0 ≤ f i) (h : ∀ i j, c i < 0 → 0 < c j → c i * f j ≤ c j * f i) :
    ∃ t : ℚ, ∀ i, c i * t ≤ f i := by
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  have key :=
    (MathlibExt.Geometry.LinearProgramming.exists_coordinate_extension_iff_fourier_motzkin
      (Matrix.of fun i (_ : Fin 1) ↦ c (e.symm i)) (fun i ↦ f (e.symm i)) 0 (fun _ ↦ 0)).2
  simp only [Matrix.of_apply, mul_zero, Finset.sum_const_zero, sub_zero] at key
  obtain ⟨x, -, hx⟩ := key ⟨fun i hi ↦ h₀ _ hi, fun i k hi hk ↦ by
    rw [div_le_iff_of_neg hi, div_mul_eq_mul_div, div_le_iff₀ hk]
    linarith [h _ _ hi hk]⟩
  exact ⟨x 0, fun i ↦ by simpa [Matrix.mulVec, dotProduct, mul_comm] using hx (e i)⟩

/-- **Projection.** Eliminating the auxiliary variables `y` of a rational system one at a time, by
Fourier–Motzkin, leaves a rational polyhedron in `x`. -/
private theorem isRationalPolyhedron_exists_fin :
    ∀ (k : ℕ) {κ : Type*} [Finite κ] (a : κ → Fin n → ℚ) (c : κ → Fin k → ℚ) (b : κ → ℚ),
      IsRationalPolyhedron {x : Fin n → ℚ | ∃ y : Fin k → ℚ, ∀ i, a i ⬝ᵥ x + c i ⬝ᵥ y ≤ b i}
  | 0, κ, _, a, c, b => by
    convert isRationalPolyhedron_of_finite a b using 1
    ext x
    simp [dotProduct]
  | k + 1, κ, _, a, c, b => by
    classical
    have := Fintype.ofFinite κ
    let c₀ : κ → ℚ := fun i ↦ c i 0
    let c' : κ → Fin k → ℚ := fun i l ↦ c i l.succ
    have hc (i : κ) (t : ℚ) (y : Fin k → ℚ) :
        c i ⬝ᵥ (Fin.cons t y : Fin (k + 1) → ℚ) = c₀ i * t + c' i ⬝ᵥ y := by
      simp [dotProduct, Fin.sum_univ_succ, c₀, c']
    let a₁ : κ ⊕ κ × κ → Fin n → ℚ := Sum.elim (fun i ↦ if c₀ i = 0 then a i else 0)
      fun p ↦ if c₀ p.1 < 0 ∧ 0 < c₀ p.2 then c₀ p.2 • a p.1 - c₀ p.1 • a p.2 else 0
    let c₁ : κ ⊕ κ × κ → Fin k → ℚ := Sum.elim (fun i ↦ if c₀ i = 0 then c' i else 0)
      fun p ↦ if c₀ p.1 < 0 ∧ 0 < c₀ p.2 then c₀ p.2 • c' p.1 - c₀ p.1 • c' p.2 else 0
    let b₁ : κ ⊕ κ × κ → ℚ := Sum.elim (fun i ↦ if c₀ i = 0 then b i else 0)
      fun p ↦ if c₀ p.1 < 0 ∧ 0 < c₀ p.2 then c₀ p.2 * b p.1 - c₀ p.1 * b p.2 else 0
    convert isRationalPolyhedron_exists_fin k a₁ c₁ b₁ using 1
    ext x
    simp only [Set.mem_ofPred_eq, Fin.exists_fin_succ_pi, hc, Sum.forall, Prod.forall]
    constructor
    · rintro ⟨t, y, hy⟩
      refine ⟨y, fun i ↦ ?_, fun i j ↦ ?_⟩
      · by_cases hi : c₀ i = 0
        · simpa [a₁, c₁, b₁, hi] using hy i
        · simp [a₁, c₁, b₁, hi]
      · by_cases hij : c₀ i < 0 ∧ 0 < c₀ j
        · simp only [a₁, c₁, b₁, Sum.elim_inr, ite_eq_left hij, sub_dotProduct, smul_dotProduct,
            smul_eq_mul]
          nlinarith [hy i, hy j, hij.1, hij.2]
        · simp [a₁, c₁, b₁, hij]
    · rintro ⟨y, hy₁, hy₂⟩
      obtain ⟨t, ht⟩ := exists_forall_mul_le c₀ (fun i ↦ b i - a i ⬝ᵥ x - c' i ⬝ᵥ y)
        (fun i hi ↦ by
          have := hy₁ i
          simp only [a₁, c₁, b₁, Sum.elim_inl, ite_eq_left hi] at this
          linarith)
        (fun i j hi hj ↦ by
          have := hy₂ i j
          simp only [a₁, c₁, b₁, Sum.elim_inr, ite_eq_left (And.intro hi hj), sub_dotProduct,
            smul_dotProduct, smul_eq_mul] at this
          linarith)
      exact ⟨t, y, fun i ↦ by linarith [ht i]⟩

private theorem isRationalPolyhedron_exists {κ ι : Type*} [Finite κ] [Fintype ι]
    (a : κ → Fin n → ℚ) (c : κ → ι → ℚ) (b : κ → ℚ) :
    IsRationalPolyhedron {x : Fin n → ℚ | ∃ y : ι → ℚ, ∀ i, a i ⬝ᵥ x + c i ⬝ᵥ y ≤ b i} := by
  let e := Fintype.equivFin ι
  have he (u y : ι → ℚ) : (fun l ↦ u (e.symm l)) ⬝ᵥ (fun l ↦ y (e.symm l)) = u ⬝ᵥ y :=
    e.symm.sum_comp fun j ↦ u j * y j
  convert isRationalPolyhedron_exists_fin (Fintype.card ι) a (fun i l ↦ c i (e.symm l)) b
    using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨fun l ↦ y (e.symm l), fun i ↦ by rw [he]; exact hy i⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun j ↦ y (e j), fun i ↦ ?_⟩
    have := hy i
    rwa [← he, show (fun l ↦ y (e (e.symm l))) = y from funext fun l ↦ by simp]

private theorem isRationalPolyhedron_exists_le_eq {κ κ' ι : Type*} [Finite κ]
    [Finite κ'] [Fintype ι] (a : κ → Fin n → ℚ) (c : κ → ι → ℚ) (b : κ → ℚ)
    (a' : κ' → Fin n → ℚ) (c' : κ' → ι → ℚ) (b' : κ' → ℚ) :
    IsRationalPolyhedron {x : Fin n → ℚ | ∃ y : ι → ℚ,
      (∀ i, a i ⬝ᵥ x + c i ⬝ᵥ y ≤ b i) ∧ ∀ i, a' i ⬝ᵥ x + c' i ⬝ᵥ y = b' i} := by
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  convert isRationalPolyhedron_exists (Sum.elim a (Sum.elim a' (-a')))
    (Sum.elim c (Sum.elim c' (-c'))) (Sum.elim b (Sum.elim b' (-b'))) using 1
  ext x
  simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    neg_dotProduct]
  refine exists_congr fun y ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun i ↦ (h₂ i).le,
    fun i ↦ by linarith [h₂ i]⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, fun i ↦ le_antisymm (h₂ i)
      (by linarith [h₃ i])⟩⟩

/-! ### Generator representations -/

private theorem mem_convexHull_range_iff {ι : Type*} [Fintype ι]
    {v : ι → Fin n → ℚ} {x : Fin n → ℚ} :
    x ∈ convexHull ℚ (Set.range v) ↔
      ∃ w : ι → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  refine ⟨fun hx ↦ convexHull_min (t := {x | ∃ w : ι → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    ∑ i, w i • v i = x}) ?_ ?_ hx, fun ⟨w, hw₀, hw₁, hx⟩ ↦
    mem_convexHull_of_exists_fintype w v hw₀ hw₁ (fun i ↦ Set.mem_range_self i) hx⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun j ↦ ?_, by simp, by simp [Pi.single_apply]⟩
    by_cases h : j = i <;> simp [h]
  · rintro _ ⟨w, hw₀, hw₁, rfl⟩ _ ⟨w', hw₀', hw₁', rfl⟩ p q hp hq hpq
    refine ⟨p • w + q • w', fun i ↦ ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hp (hw₀ i)) (mul_nonneg hq (hw₀' i))
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₁', hpq]
    · simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem mem_hull_range_iff {κ : Type*} [Fintype κ]
    {r : κ → Fin n → ℚ} {x : Fin n → ℚ} :
    x ∈ PointedCone.hull ℚ (Set.range r) ↔
      ∃ μ : κ → ℚ, (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j • r j = x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun j ↦ c j, fun j ↦ (c j).2, hc⟩,
    fun ⟨μ, hμ, hx⟩ ↦ ⟨fun j ↦ ⟨μ j, hμ j⟩, hx⟩⟩

private theorem mem_convexHull_add_hull_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : ι → Fin n → ℚ} {r : κ → Fin n → ℚ} {x : Fin n → ℚ} :
    x ∈ convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) ↔
      ∃ w : ι → ℚ, ∃ μ : κ → ℚ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ j, 0 ≤ μ j) ∧
        ∑ i, w i • v i + ∑ j, μ j • r j = x := by
  simp only [Set.mem_add, SetLike.mem_coe, mem_convexHull_range_iff, mem_hull_range_iff]
  constructor
  · rintro ⟨_, ⟨w, hw₀, hw₁, rfl⟩, _, ⟨μ, hμ, rfl⟩, rfl⟩
    exact ⟨w, μ, hw₀, hw₁, hμ, rfl⟩
  · rintro ⟨w, μ, hw₀, hw₁, hμ, rfl⟩
    exact ⟨_, ⟨w, hw₀, hw₁, rfl⟩, _, ⟨μ, hμ, rfl⟩, rfl⟩

/-- **Weyl's theorem.** A finitely generated set `conv V + cone R` is a rational polyhedron. -/
private theorem isRationalPolyhedron_convexHull_add_hull {ι κ : Type*} [Finite ι]
    [Finite κ] (v : ι → Fin n → ℚ) (r : κ → Fin n → ℚ) :
    IsRationalPolyhedron
      (convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ))) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hS (y : ι ⊕ κ → ℚ) : Sum.elim 1 0 ⬝ᵥ y = ∑ i, y (.inl i) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hX (p : Fin n) (y : ι ⊕ κ → ℚ) :
      Sum.elim (fun i ↦ -v i p) (fun j ↦ -r j p) ⬝ᵥ y =
        -(∑ i, y (.inl i) • v i + ∑ j, y (.inr j) • r j) p := by
    simp [dotProduct, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    ring
  convert isRationalPolyhedron_exists_le_eq (κ := ι ⊕ κ) (κ' := Option (Fin n)) (ι := ι ⊕ κ)
    (fun _ ↦ 0) (fun o ↦ -Pi.single o 1) (fun _ ↦ 0)
    (fun o ↦ o.elim 0 fun p ↦ Pi.single p 1)
    (fun o ↦ o.elim (Sum.elim 1 0) fun p ↦ Sum.elim (fun i ↦ -v i p) fun j ↦ -r j p)
    (fun o ↦ o.elim 1 0) using 1
  ext x
  simp only [mem_convexHull_add_hull_iff, Set.mem_ofPred_eq, Option.forall, Option.elim_none,
    Option.elim_some, Sum.forall, zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul,
    zero_add, hS, hX, ← sub_eq_add_neg, zero_sub, neg_nonpos, Pi.zero_apply, sub_eq_zero]
  constructor
  · rintro ⟨w, μ, hw₀, hw₁, hμ, rfl⟩
    exact ⟨Sum.elim w μ, ⟨hw₀, hμ⟩, hw₁, fun p ↦ rfl⟩
  · rintro ⟨y, ⟨hy₀, hy₁⟩, hy₂, hy₃⟩
    exact ⟨fun i ↦ y (.inl i), fun j ↦ y (.inr j), hy₀, hy₂, hy₁, (funext hy₃).symm⟩

/-! ### Minkowski's theorem -/

private theorem isRationalPolyhedron_hull {κ : Type*} [Finite κ]
    (r : κ → Fin n → ℚ) :
    IsRationalPolyhedron (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) := by
  simpa [Set.singleton_add] using
    isRationalPolyhedron_convexHull_add_hull (fun _ : Unit ↦ (0 : Fin n → ℚ)) r

private theorem nonneg_and_rows_nonpos_of_hull_eq {m : ℕ} {κ : Type*}
    {r : κ → Fin n → ℚ} {B : Matrix (Fin m) (Fin n) ℚ} {c : Fin m → ℚ}
    (h : (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) = {z | B *ᵥ z ≤ c}) :
    (∀ i, 0 ≤ c i) ∧ ∀ i j, B i ⬝ᵥ r j ≤ 0 := by
  have hmem (z : Fin n → ℚ) (hz : z ∈ PointedCone.hull ℚ (Set.range r)) (i : Fin m) :
      B i ⬝ᵥ z ≤ c i := by
    have : z ∈ ({z | B *ᵥ z ≤ c} : Set (Fin n → ℚ)) := by rw [← h]; exact hz
    exact this i
  refine ⟨fun i ↦ by simpa using hmem 0 (zero_mem _) i, fun i j ↦ not_lt.1 fun hpos ↦ ?_⟩
  have := hmem (((|c i| + 1) / (B i ⬝ᵥ r j)) • r j)
    (PointedCone.smul_mem _ (div_nonneg (by positivity) hpos.le)
      (PointedCone.subset_hull ⟨j, rfl⟩)) i
  rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
  linarith [le_abs_self (c i)]

/-- **Farkas' lemma** over `ℚ`, from Weyl's theorem: a point outside a finitely generated cone is
separated from it by a linear form. -/
private theorem exists_pos_of_notMem_hull {κ : Type*} [Finite κ]
    (r : κ → Fin n → ℚ) {x : Fin n → ℚ} (hx : x ∉ PointedCone.hull ℚ (Set.range r)) :
    ∃ w : Fin n → ℚ, 0 < w ⬝ᵥ x ∧ ∀ j, w ⬝ᵥ r j ≤ 0 := by
  obtain ⟨m, B, c, h⟩ := isRationalPolyhedron_hull r
  obtain ⟨hc, hB⟩ := nonneg_and_rows_nonpos_of_hull_eq h
  have hle : ¬ B *ᵥ x ≤ c := fun hle ↦ hx (by
    have : x ∈ ({z | B *ᵥ z ≤ c} : Set (Fin n → ℚ)) := hle
    rw [← h] at this
    exact this)
  obtain ⟨i, hi⟩ : ∃ i, c i < B i ⬝ᵥ x := by
    simpa [Pi.le_def, Matrix.mulVec] using hle
  exact ⟨B i, (hc i).trans_lt hi, hB i⟩

/-- **Minkowski's theorem for cones.** A polyhedral cone is finitely generated. -/
private theorem exists_hull_eq {m : ℕ} (a : Fin m → Fin n → ℚ) :
    ∃ (p : ℕ) (g : Fin p → Fin n → ℚ),
      {x | ∀ i, a i ⬝ᵥ x ≤ 0} = (PointedCone.hull ℚ (Set.range g) : Set (Fin n → ℚ)) := by
  obtain ⟨p, B, c, h⟩ := isRationalPolyhedron_hull a
  obtain ⟨hc, hB⟩ := nonneg_and_rows_nonpos_of_hull_eq h
  refine ⟨p, fun j ↦ B j, Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · by_contra hxg
    obtain ⟨w, hwx, hwg⟩ := exists_pos_of_notMem_hull (fun j ↦ B j) hxg
    have hwD : w ∈ PointedCone.hull ℚ (Set.range a) := by
      have : w ∈ ({z | B *ᵥ z ≤ c} : Set (Fin n → ℚ)) := fun j ↦ by
        change B j ⬝ᵥ w ≤ c j
        rw [dotProduct_comm]
        exact (hwg j).trans (hc j)
      rw [← h] at this
      exact this
    obtain ⟨μ, hμ, rfl⟩ := mem_hull_range_iff.1 hwD
    have : (∑ i, μ i • a i) ⬝ᵥ x ≤ 0 := by
      rw [sum_dotProduct]
      exact Finset.sum_nonpos fun i _ ↦ by
        rw [smul_dotProduct, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (hμ i) (hx i)
    linarith
  · obtain ⟨μ, hμ, rfl⟩ := mem_hull_range_iff.1 hx
    intro i
    rw [dotProduct_sum]
    exact Finset.sum_nonpos fun j _ ↦ by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
      exact mul_nonpos_of_nonneg_of_nonpos (hμ j) (hB j i)

/-- **Minkowski's theorem.** A rational polyhedron `{x | A x ≤ b}` is `conv V + cone R` for
finite `V` and `R`, by homogenization: generate the cone `{(t, x) | A x ≤ t b, 0 ≤ t}`. -/
private theorem exists_eq_convexHull_add_hull {m : ℕ} (a : Fin m → Fin n → ℚ)
    (b : Fin m → ℚ) :
    ∃ (k l : ℕ) (v : Fin k → Fin n → ℚ) (r : Fin l → Fin n → ℚ),
      {x | ∀ i, a i ⬝ᵥ x ≤ b i} =
        convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) := by
  classical
  let a' : Fin (m + 1) → Fin (n + 1) → ℚ :=
    Fin.cons (Fin.cons (-1) 0) fun i ↦ Fin.cons (-b i) (a i)
  have ha₀ (z : Fin (n + 1) → ℚ) : a' 0 ⬝ᵥ z = -z 0 := by
    simp [a', dotProduct, Fin.sum_univ_succ]
  have ha (i : Fin m) (z : Fin (n + 1) → ℚ) :
      a' i.succ ⬝ᵥ z = -b i * z 0 + a i ⬝ᵥ Fin.tail z := by
    simp [a', dotProduct, Fin.sum_univ_succ, Fin.tail]
  obtain ⟨p, g, hK⟩ := exists_hull_eq a'
  have hg (j : Fin p) : ∀ i, a' i ⬝ᵥ g j ≤ 0 := by
    have : g j ∈ (PointedCone.hull ℚ (Set.range g) : Set (Fin (n + 1) → ℚ)) :=
      PointedCone.subset_hull ⟨j, rfl⟩
    rw [← hK] at this
    exact this
  have hs (j : Fin p) : 0 ≤ g j 0 := by
    have := hg j 0
    rw [ha₀] at this
    linarith
  have hu (j : Fin p) (i : Fin m) : a i ⬝ᵥ Fin.tail (g j) ≤ b i * g j 0 := by
    have := hg j i.succ
    rw [ha] at this
    linarith
  have hJ (j : {j : Fin p // ¬ 0 < g j 0}) : g j 0 = 0 := le_antisymm (not_lt.1 j.2) (hs j)
  let v : {j : Fin p // 0 < g j 0} → Fin n → ℚ := fun j ↦ (g j 0)⁻¹ • Fin.tail (g j)
  let r : {j : Fin p // ¬ 0 < g j 0} → Fin n → ℚ := fun j ↦ Fin.tail (g j)
  suffices hP : {x | ∀ i, a i ⬝ᵥ x ≤ b i} =
      convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) by
    refine ⟨_, _, v ∘ (Fintype.equivFin _).symm, r ∘ (Fintype.equivFin _).symm, ?_⟩
    rw [hP, (Fintype.equivFin _).symm.surjective.range_comp,
      (Fintype.equivFin _).symm.surjective.range_comp]
  ext x
  rw [mem_convexHull_add_hull_iff]
  constructor
  · intro hx
    have hz : (Fin.cons 1 x : Fin (n + 1) → ℚ) ∈
        (PointedCone.hull ℚ (Set.range g) : Set (Fin (n + 1) → ℚ)) := by
      rw [← hK]
      change ∀ i, a' i ⬝ᵥ Fin.cons 1 x ≤ 0
      rw [Fin.forall_fin_succ]
      refine ⟨by rw [ha₀]; simp, fun i ↦ ?_⟩
      rw [ha]
      simp only [Fin.cons_zero, Fin.tail_cons, mul_one]
      linarith [hx i]
    obtain ⟨μ, hμ, hμg⟩ := mem_hull_range_iff.1 hz
    have h₀ : ∑ j, μ j * g j 0 = 1 := by
      simpa [Finset.sum_apply] using congrFun hμg 0
    have h₁ : ∑ j, μ j • Fin.tail (g j) = x := by
      funext q
      simpa [Finset.sum_apply, Fin.tail] using congrFun hμg q.succ
    refine ⟨fun j ↦ μ j * g j 0, fun j ↦ μ j, fun j ↦ mul_nonneg (hμ _) (hs _), ?_,
      fun j ↦ hμ _, ?_⟩
    · rw [← h₀, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ 0 < g j 0)
        (fun j ↦ μ j * g j 0)]
      simp [hJ]
    · rw [← h₁, ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ 0 < g j 0)
        (fun j ↦ μ j • Fin.tail (g j))]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [v]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ j.2.ne', mul_one]
  · rintro ⟨w, μ, hw₀, hw₁, hμ, rfl⟩ i
    rw [dotProduct_add, dotProduct_sum, dotProduct_sum]
    have h₁ : ∑ j, a i ⬝ᵥ (w j • v j) ≤ ∑ j, w j * b i := Finset.sum_le_sum fun j _ ↦ by
      rw [dotProduct_smul, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hw₀ j)
      simp only [v]
      rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ j.2]
      linarith [hu j i]
    have h₂ : ∑ j, a i ⬝ᵥ (μ j • r j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
      rw [dotProduct_smul, smul_eq_mul]
      refine mul_nonpos_of_nonneg_of_nonpos (hμ j) ?_
      simpa [hJ j] using hu j i
    rw [← Finset.sum_mul, hw₁, one_mul] at h₁
    linarith

/-! ### Meyer's theorem -/

private theorem exists_smul_mem_integerPoints (x : Fin n → ℚ) :
    ∃ d : ℚ, 0 < d ∧ d • x ∈ integerPoints n := by
  classical
  refine ⟨∏ p, ((x p).den : ℚ), Finset.prod_pos fun p _ ↦ by exact_mod_cast (x p).den_pos,
    fun p ↦ (x p).num * ∏ q ∈ Finset.univ.erase p, ((x q).den : ℤ), ?_⟩
  funext p
  rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p)]
  push_cast
  rw [← Rat.mul_den_eq_num (x p)]
  ring

private theorem hull_range_smul {κ : Type*} (r : κ → Fin n → ℚ) {d : κ → ℚ}
    (hd : ∀ j, 0 < d j) :
    PointedCone.hull ℚ (Set.range fun j ↦ d j • r j) = PointedCone.hull ℚ (Set.range r) := by
  apply le_antisymm <;> refine Submodule.span_le.2 ?_ <;> rintro _ ⟨j, rfl⟩
  · exact PointedCone.smul_mem _ (hd j).le (PointedCone.subset_hull ⟨j, rfl⟩)
  · exact ((PointedCone.hull ℚ _).smul_mem_iff (hd j)).1
      (PointedCone.subset_hull (Set.mem_range_self (f := fun j ↦ d j • r j) j))

private theorem add_intCast_smul_mem_integerPoints {y r : Fin n → ℚ}
    (hy : y ∈ integerPoints n) (hr : r ∈ integerPoints n) (m : ℤ) :
    y + (m : ℚ) • r ∈ integerPoints n := by
  obtain ⟨Y, rfl⟩ := hy
  obtain ⟨R, rfl⟩ := hr
  exact ⟨Y + m • R, by funext p; simp⟩

/-- **Meyer's theorem**, the integer-ray case: if `P = conv V + cone R` with `R` integral, then
`P_I = conv Z + cone R`, where `Z` is the finite set of integer points of
`conv V + {∑ μⱼ rⱼ | 0 ≤ μ ≤ 1}`. -/
private theorem exists_integerHull_eq_of_integerPoints {k l : ℕ} (v : Fin k → Fin n → ℚ)
    (r : Fin l → Fin n → ℚ) (hr : ∀ j, r j ∈ integerPoints n) :
    ∃ (k' : ℕ) (z : Fin k' → Fin n → ℚ), (∀ i, z i ∈ integerPoints n) ∧
      integerHull
          (convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ))) =
        convexHull ℚ (Set.range z) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) := by
  classical
  set P := convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ))
  have hr' : ∀ j, ∃ R : Fin n → ℤ, (fun p ↦ (R p : ℚ)) = r j := hr
  choose R hR using hr'
  let B : Set (Fin n → ℚ) := {x | ∃ w : Fin k → ℚ, ∃ μ : Fin l → ℚ, (∀ i, 0 ≤ w i) ∧
    ∑ i, w i = 1 ∧ (∀ j, 0 ≤ μ j ∧ μ j ≤ 1) ∧ ∑ i, w i • v i + ∑ j, μ j • r j = x}
  have hBP : B ⊆ P := fun x ⟨w, μ, hw₀, hw₁, hμ, hx⟩ ↦
    mem_convexHull_add_hull_iff.2 ⟨w, μ, hw₀, hw₁, fun j ↦ (hμ j).1, hx⟩
  have hfin : (B ∩ integerPoints n).Finite := by
    let N : Fin n → ℤ := fun p ↦ ⌈∑ i, |v i p| + ∑ j, |r j p|⌉
    refine ((Set.finite_Icc (-N) N).image fun Y : Fin n → ℤ ↦ fun p ↦ (Y p : ℚ)).subset ?_
    rintro _ ⟨⟨w, μ, hw₀, hw₁, hμ, hx⟩, Y, rfl⟩
    beta_reduce at hx
    have hbd (p : Fin n) : |(Y p : ℚ)| ≤ N p := by
      refine le_trans ?_ (Int.le_ceil _)
      rw [← congrFun hx p]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_) <;>
        rw [abs_mul]
      · rw [abs_of_nonneg (hw₀ i)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (hw₁ ▸ Finset.single_le_sum (fun j _ ↦ hw₀ j) (Finset.mem_univ i))
      · rw [abs_of_nonneg (hμ i).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hμ i).2
    refine ⟨Y, ⟨fun p ↦ ?_, fun p ↦ ?_⟩, rfl⟩
    · have : -(N p : ℚ) ≤ Y p := by linarith [neg_abs_le (Y p : ℚ), hbd p]
      exact_mod_cast this
    · have : (Y p : ℚ) ≤ N p := by linarith [le_abs_self (Y p : ℚ), hbd p]
      exact_mod_cast this
  obtain ⟨k', z, -, hz⟩ := hfin.fin_param
  have hzS : Set.range z ⊆ P ∩ integerPoints n := hz ▸ Set.inter_subset_inter_left _ hBP
  refine ⟨k', z, fun i ↦ (hzS ⟨i, rfl⟩).2, Set.Subset.antisymm ?_ ?_⟩
  · refine convexHull_min ?_ ((convex_convexHull ℚ _).add (PointedCone.convex _))
    rintro _ ⟨hyP, Y, rfl⟩
    obtain ⟨w, μ, hw₀, hw₁, hμ, hy⟩ := mem_convexHull_add_hull_iff.1 hyP
    beta_reduce at hy
    have hsplit : ∑ i, w i • v i + ∑ j, Int.fract (μ j) • r j =
        (fun p ↦ (Y p : ℚ)) - ∑ j, (⌊μ j⌋ : ℚ) • r j := by
      rw [← hy]
      simp only [Int.fract, sub_smul, Finset.sum_sub_distrib]
      abel
    have hy₀ : ∑ i, w i • v i + ∑ j, Int.fract (μ j) • r j ∈ Set.range z := by
      rw [hz]
      refine ⟨⟨w, fun j ↦ Int.fract (μ j), hw₀, hw₁,
        fun j ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
      rw [hsplit]
      refine ⟨fun p ↦ Y p - ∑ j, ⌊μ j⌋ * R j p, ?_⟩
      funext p
      simp [Finset.sum_apply, ← hR]
    have hfloor : ∑ j, (⌊μ j⌋ : ℚ) • r j ∈ PointedCone.hull ℚ (Set.range r) :=
      Submodule.sum_mem _ fun j _ ↦ PointedCone.smul_mem _
        (Int.cast_nonneg (Int.floor_nonneg.2 (hμ j))) (PointedCone.subset_hull ⟨j, rfl⟩)
    refine Set.mem_add.2 ⟨_, subset_convexHull ℚ _ hy₀, _, hfloor, ?_⟩
    rw [hsplit]
    abel
  · have hPC (x : Fin n → ℚ) (hx : x ∈ P) (c : Fin n → ℚ)
        (hc : c ∈ PointedCone.hull ℚ (Set.range r)) : x + c ∈ P := by
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_add.1 hx
      exact Set.mem_add.2 ⟨x₁, hx₁, x₂ + c, add_mem hx₂ hc, (add_assoc _ _ _).symm⟩
    have hshift (h : Fin n → ℚ) (hh : h ∈ integerHull P) (j : Fin l) (t : ℚ) (ht : 0 ≤ t) :
        h + t • r j ∈ integerHull P := by
      have hseg (y : Fin n → ℚ) (hy : y ∈ P ∩ integerPoints n) : y + t • r j ∈ integerHull P := by
        have hfl : (0 : ℚ) ≤ ⌊t⌋ := Int.cast_nonneg (Int.floor_nonneg.2 ht)
        have h₁ : y + (⌊t⌋ : ℚ) • r j ∈ P ∩ integerPoints n :=
          ⟨hPC _ hy.1 _ (PointedCone.smul_mem _ hfl (PointedCone.subset_hull ⟨j, rfl⟩)),
            add_intCast_smul_mem_integerPoints hy.2 (hr j) _⟩
        have h₂ : y + ((⌊t⌋ + 1 : ℤ) : ℚ) • r j ∈ P ∩ integerPoints n :=
          ⟨hPC _ hy.1 _ (PointedCone.smul_mem _ (by push_cast; linarith)
            (PointedCone.subset_hull ⟨j, rfl⟩)),
            add_intCast_smul_mem_integerPoints hy.2 (hr j) _⟩
        change _ ∈ convexHull ℚ (P ∩ integerPoints n)
        have := convex_convexHull ℚ (P ∩ integerPoints n) (subset_convexHull ℚ _ h₁)
          (subset_convexHull ℚ _ h₂) (a := 1 - (t - ⌊t⌋)) (b := t - ⌊t⌋)
          (by linarith [Int.lt_floor_add_one t]) (by linarith [Int.floor_le t]) (by ring)
        convert this using 1
        funext p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      have : h + t • r j ∈ convexHull ℚ (P ∩ integerPoints n + {t • r j}) := by
        rw [convexHull_add, convexHull_singleton]
        exact Set.add_mem_add hh rfl
      refine convexHull_min ?_ (convex_convexHull ℚ _) this
      rintro _ ⟨y, hy, _, rfl, rfl⟩
      exact hseg y hy
    intro x hx
    obtain ⟨x₀, hx₀, c, hc, rfl⟩ := Set.mem_add.1 hx
    obtain ⟨μ, hμ, rfl⟩ := mem_hull_range_iff.1 hc
    have hx₀' : x₀ ∈ integerHull P := convexHull_mono hzS hx₀
    have key (s : Finset (Fin l)) : x₀ + ∑ j ∈ s, μ j • r j ∈ integerHull P := by
      induction s using Finset.induction_on with
      | empty => simpa using hx₀'
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, add_left_comm, add_comm]
        exact hshift _ ih j _ (hμ j)
    exact key Finset.univ

/-! ### The main theorem -/

private theorem exists_eq_convexHull_add_hull_of_isRationalPolyhedron
    {P : Set (Fin n → ℚ)} (hP : IsRationalPolyhedron P) :
    ∃ (k l : ℕ) (v : Fin k → Fin n → ℚ) (r : Fin l → Fin n → ℚ),
      P = convexHull ℚ (Set.range v) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) := by
  obtain ⟨m, A, b, rfl⟩ := hP
  exact exists_eq_convexHull_add_hull (fun i ↦ A i) b

private theorem exists_integerHull_eq {P : Set (Fin n → ℚ)}
    (hP : IsRationalPolyhedron P) :
    ∃ (k l : ℕ) (z : Fin k → Fin n → ℚ) (r : Fin l → Fin n → ℚ),
      integerHull P =
        convexHull ℚ (Set.range z) + (PointedCone.hull ℚ (Set.range r) : Set (Fin n → ℚ)) ∧
      (∀ i, z i ∈ integerPoints n) ∧ ∀ j, r j ∈ integerPoints n := by
  obtain ⟨k, l, v, r, rfl⟩ := exists_eq_convexHull_add_hull_of_isRationalPolyhedron hP
  choose d hd hdr using fun j ↦ exists_smul_mem_integerPoints (r j)
  obtain ⟨k', z, hz, heq⟩ := exists_integerHull_eq_of_integerPoints v (fun j ↦ d j • r j) hdr
  refine ⟨k', l, z, fun j ↦ d j • r j, ?_, hz, hdr⟩
  rw [← heq, hull_range_smul r hd]

/-- **Integer hulls and bit sizes of polyhedra.** Let `P ⊆ ℚ^n` be a rational polyhedron.

1. Its integer hull `P_I = conv(P ∩ ℤ^n)` is again a rational polyhedron.
2. The bit size of a rational `r` is the integer bit size `1 + ⌈log₂(|r| + 1)⌉` when `r` is an
   integer, and `1 + ⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉` when `r = p / q` in lowest terms with
   `q ≥ 2` (a non-integer). Vectors and inequalities have sizes `n + ∑ᵢ ‖aᵢ‖` and
   `1 + ‖c‖ + ‖a‖` (`vecBitSize`, `ineqBitSize`).
3. The facet size `‖P‖_f` is the least `φ ≥ n` such that `P = {x | A x ≤ b}` for a finite rational
   system each of whose inequalities has bit size at most `φ`; in particular such a budget exists.
4. The vertex size `‖P‖_v` is the least `ψ ≥ n` such that
   `P = conv{x₁, …, x_k} + cone{y₁, …, y_l}` with every `xᵢ` and `yⱼ` of bit size at most `ψ`, the
   generators being integer vectors when `P` is an integer polyhedron; in particular such a
   representation exists (finite generation of rational polyhedra, with integer generators for
   integer polyhedra).

Existence in items 3 and 4 is the source's implicit condition that these least sizes are well
defined for every rational polyhedron.

Source: A. M. Ben-Amram and S. Genaim, *Ranking Functions for Linear-Constraint Loops*, Journal
of the ACM 61(4), Article 26, 2014, §2.1, following A. Schrijver, *Theory of Linear and Integer
Programming*, Wiley, 1986, §2.1 (sizes), §8.9 (finite generation) and §16.2 (the integer hull is
a polyhedron). -/
public theorem isRationalPolyhedron_integerHull_and_isLeast_sizes
    (P : Set (Fin n → ℚ)) (hP : IsRationalPolyhedron P) :
    IsRationalPolyhedron (integerHull P) ∧
    (∀ z : ℤ, ratBitSize (z : ℚ) = intBitSize z) ∧
    (∀ (p : ℤ) (q : ℕ), 2 ≤ q → p.natAbs.Coprime q →
      ratBitSize ((p : ℚ) / q) = 1 + Nat.clog 2 (p.natAbs + 1) + Nat.clog 2 (q + 1)) ∧
    IsLeast {φ | n ≤ φ ∧ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
        P = {x | A *ᵥ x ≤ b} ∧ ∀ i, ineqBitSize (A i) (b i) ≤ φ}
      (facetSize P) ∧
    IsLeast {ψ | n ≤ ψ ∧ ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ),
        P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
        (∀ i, vecBitSize (x i) ≤ ψ) ∧ (∀ j, vecBitSize (y j) ≤ ψ) ∧
        (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n)}
      (vertexSize P) := by
  obtain ⟨k₁, l₁, u₁, r₁, hP₁, hu₁, hr₁⟩ := exists_integerHull_eq hP
  refine ⟨hP₁ ▸ isRationalPolyhedron_convexHull_add_hull u₁ r₁, fun z ↦ by simp [ratBitSize],
    fun p q hq hc ↦ ?_, ?_, ?_⟩
  · have hq0 : (0 : ℤ) < q := by exact_mod_cast (by omega : 0 < q)
    have hden : ((p : ℚ) / q).den = q := by
      have := Rat.den_div_eq_of_coprime hq0 (by simpa using hc)
      exact_mod_cast this
    have hnum : ((p : ℚ) / q).num = p := by
      have := Rat.num_div_eq_of_coprime hq0 (by simpa using hc)
      exact_mod_cast this
    have hq1 : q ≠ 1 := by omega
    simp [ratBitSize, hden, hnum, hq1]
  · obtain ⟨m, A, b, rfl⟩ := hP
    refine ⟨Nat.sInf_mem ?_, fun φ hφ ↦ Nat.sInf_le hφ⟩
    refine ⟨n + ∑ i, ineqBitSize (A i) (b i), by omega, m, A, b, rfl, fun i ↦ ?_⟩
    exact le_add_left (Finset.single_le_sum (f := fun i ↦ ineqBitSize (A i) (b i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  · obtain ⟨k, l, x, y, hxy, hint⟩ : ∃ (k l : ℕ) (x : Fin k → Fin n → ℚ)
        (y : Fin l → Fin n → ℚ),
        P = convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ)) ∧
        (IsIntegerPolyhedron P → (∀ i, x i ∈ integerPoints n) ∧ ∀ j, y j ∈ integerPoints n) := by
      by_cases hI : IsIntegerPolyhedron P
      · exact ⟨k₁, l₁, u₁, r₁, hI.2.symm.trans hP₁, fun _ ↦ ⟨hu₁, hr₁⟩⟩
      · obtain ⟨k₂, l₂, u₂, r₂, hP₂⟩ := exists_eq_convexHull_add_hull_of_isRationalPolyhedron hP
        exact ⟨k₂, l₂, u₂, r₂, hP₂, fun h ↦ (hI h).elim⟩
    refine ⟨Nat.sInf_mem ⟨n + ∑ i, vecBitSize (x i) + ∑ j, vecBitSize (y j), by omega, k, l, x,
      y, hxy, fun i ↦ ?_, fun j ↦ ?_, hint⟩, fun ψ hψ ↦ Nat.sInf_le hψ⟩
    · have := Finset.single_le_sum (f := fun i ↦ vecBitSize (x i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
      omega
    · have := Finset.single_le_sum (f := fun j ↦ vecBitSize (y j)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
      omega

end Cslib.Semantics.LinearLoop
