/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Separating points of a polynomial fiber

On a finite set, use rectangular linear maps over a field annihilating
displacements from each point. Assume injectivity at each point on the
diagonal, a common degree bound on the entries in finitely many fixed
auxiliary coordinates, and a bound on the number of zero displacements per
point. Compress the system at each point by a left inverse. The determinant
vanishes wherever the displacement is nonzero. A basis of these determinants
covers the set by its supports.

For a fiber of arithmetic expressions with injective formal differential, the
system is given by the product rule for divided differences.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Finset Matrix Submodule

variable {K I J S X Y : Type*} [Field K] {x : X → S → K} {d e : ℕ}

/-- Expressions of degree at most the indicated bound in coordinates `x`.
The coordinates can be arbitrary functions, even on a finite field. -/
inductive Low (x : X → S → K) : ℕ → (X → K) → Prop
  /-- Constants have degree at most any natural number. -/
  | const (c : K) {d : ℕ} : Low x d (fun _ => c)
  /-- A coordinate has degree at most one. -/
  | coord (i : S) : Low x 1 (fun t => x t i)
  /-- A sum preserves a common degree bound. -/
  | add {d : ℕ} {f g : X → K} : Low x d f → Low x d g → Low x d (fun t => f t + g t)
  /-- The degree bounds of factors add. -/
  | mul {d e : ℕ} {f g : X → K} :
      Low x d f → Low x e g → Low x (d + e) (fun t => f t * g t)
  /-- Enlarge a degree bound. -/
  | mono {d e : ℕ} {f : X → K} : Low x d f → d ≤ e → Low x e f

namespace Low

variable {f g : X → K}

/-- Substitute coordinates of degree at most one along a map. -/
theorem comp {y : Y → I → K} (h : Low x d f) (a : Y → X)
    (ha : ∀ i, Low y 1 (fun t => x (a t) i)) : Low y d (fun t => f (a t)) := by
  induction h with
  | const c => exact const c
  | coord i => exact ha i
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | mono _ le h => exact h.mono le

/-- Multiplication by a scalar preserves a degree bound. -/
theorem scale (h : Low x d f) (c : K) : Low x d (fun t => c * f t) := by
  simpa only [zero_add] using (const (x := x) (d := 0) c).mul h

/-- Finite sums preserve a common degree bound. -/
theorem sum (s : Finset I) {f : X → I → K}
    (h : ∀ i ∈ s, Low x d (fun t => f t i)) : Low x d (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (d := d) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

/-- For a finite product use the number of factors times a common degree bound. -/
theorem prod (s : Finset I) {f : X → I → K} (h : ∀ i, Low x d (fun t => f t i)) :
    Low x (s.card * d) (fun t => ∏ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm _ d]
    exact (h i).mul ih

/-- The permutation formula `Matrix.det_apply'` gives a degree bound for the
determinant from one for the entries. -/
theorem det [Fintype I] [DecidableEq I] {A : X → Matrix I I K}
    (h : ∀ i j, Low x d (fun t => A t i j)) :
    Low x (Fintype.card I * d) (fun t => (A t).det) := by
  simp only [det_apply']
  refine sum _ fun σ _ => scale ?_ _
  simpa only [card_univ] using
    prod (x := x) (f := fun t i => A t (σ i) i) univ (fun i => h (σ i) i)

/-- Apply a fixed linear functional to finitely many functions of bounded degree. -/
theorem linear [Finite I] {f : X → I → K} (h : ∀ i, Low x d (fun t => f t i))
    (a : (I → K) →ₗ[K] K) : Low x d (fun t => a (f t)) := by
  classical
  let := Fintype.ofFinite I
  have rep (t : X) : a (f t) = ∑ i, a (Pi.single i 1) * f t i := by
    let b : (I → K) →ₗ[K] Unit → K := LinearMap.pi fun _ => a
    exact congrFun (LinearMap.toMatrix'_mulVec b (f t)).symm ()
  simp only [rep]
  exact sum _ fun i _ => (h i).scale _

end Low

/-- Evaluation of a monomial padded with factors of one. -/
def word (x : X → S → K) {d : ℕ} (w : Fin d → Option S) (t : X) : K :=
  ∏ i, (w i).elim 1 (x t)

/-- The span of products of `d` coordinates or ones. -/
def space (x : X → S → K) (d : ℕ) : Submodule K (X → K) :=
  span K (Set.range (word x (d := d)))

private theorem space_mul {f g : X → K} (h : f ∈ space x d) (k : g ∈ space x e) :
    f * g ∈ space x (d + e) := by
  induction h, k using Submodule.span_induction₂ with
  | mem_mem _ _ h k =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨b, rfl⟩ := k
    apply subset_span
    refine ⟨Fin.append a b, ?_⟩
    ext t
    simp [word, Fin.prod_univ_add]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h k => rw [add_mul]; exact add_mem h k
  | add_right _ _ _ _ _ _ h k => rw [mul_add]; exact add_mem h k
  | smul_left c _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right c _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

private theorem one_mem_space : (1 : X → K) ∈ space x d := by
  apply subset_span
  exact ⟨fun _ => none, by ext; simp [word]⟩

/-- Degree-bounded expressions belong to the space of padded monomials. -/
theorem Low.mem {f : X → K} (h : Low x d f) : f ∈ space x d := by
  induction h with
  | @const c d =>
    rw [show (fun _ : X => c) = c • (1 : X → K) by ext; simp]
    exact (space x d).smul_mem _ one_mem_space
  | coord i =>
    apply subset_span
    exact ⟨fun _ => some i, by ext; simp [word]⟩
  | add _ _ h k => exact add_mem h k
  | mul _ _ h k => exact space_mul h k
  | @mono d e f _ le h =>
    simpa [Nat.add_sub_of_le le] using space_mul h (one_mem_space (x := x) (d := e-d))

/-- By `finrank_range_le_card`, an alphabet of `s` coordinates gives dimension
at most `(s + 1)^d` in degree at most `d`. -/
theorem space_bound [Fintype S] (x : X → S → K) (d : ℕ) :
    Module.finrank K (space x d) ≤ (Fintype.card S + 1) ^ d := by
  classical
  refine le_trans
    (finrank_range_le_card (R := K) (word x (d := d))) ?_
  simp

private theorem support_bound [Fintype X] [Fintype S] {l : ℕ}
    (v : X → X → K) (low : ∀ i, Low x d (v i)) (one : ∀ i, v i i = 1)
    (size : ∀ i, ∀ s : Finset X, (∀ j ∈ s, v i j ≠ 0) → s.card ≤ l) :
    Fintype.card X ≤ (Fintype.card S + 1) ^ d * l := by
  classical
  obtain ⟨ι, a, inj, eq, ind⟩ := exists_linearIndependent' K v
  let := Fintype.ofInjective a inj
  have li : LinearIndependent K (fun i => (⟨v (a i), (low _).mem⟩ : space x d)) :=
    LinearIndependent.of_comp (space x d).subtype ind
  let t (i : ι) := univ.filter (fun j => v (a i) j ≠ 0)
  have cover : univ ⊆ univ.biUnion t := by
    intro j _
    by_contra miss
    have le : span K (Set.range v) ≤ LinearMap.ker (LinearMap.proj j) := by
      rw [← eq]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      change v (a i) j = 0
      by_contra ne
      exact miss (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, ne⟩⟩)
    have hz : v j j = 0 := le (subset_span (Set.mem_range_self j))
    exact one_ne_zero ((one j).symm.trans hz)
  rw [← card_univ]
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  have bound : ∀ i ∈ univ, (t i).card ≤ l :=
    fun i _ => size (a i) _ (fun j hj => (mem_filter.mp hj).2)
  apply (sum_le_card_nsmul univ _ _ bound).trans
  rw [card_univ]
  exact Nat.mul_le_mul_right l (li.fintype_card_le_finrank.trans (space_bound x d))

variable [Fintype I] [Finite J]

/-- Compress a family of rectangular maps by a left inverse at one point. By
`LinearMap.exists_leftInverse_of_injective` and
`Matrix.exists_mulVec_eq_zero_iff`, the determinant is one at that point when
the map there is injective. Nonvanishing implies injectivity, and the entry
degree bound after reparametrization is multiplied by the number of columns for
the determinant. -/
theorem compress (M : X → (I → K) →ₗ[K] (J → K)) (a : X)
    (ha : Function.Injective (M a)) :
    ∃ p : X → K, p a = 1 ∧ (∀ t, p t ≠ 0 → Function.Injective (M t)) ∧
      ∀ {Y S : Type*} {y : Y → S → K} {d : ℕ} (b : Y → X),
      (∀ v j, Low y d (fun u => M (b u) v j)) →
      Low y (Fintype.card I * d) (fun u => p (b u)) := by
  classical
  obtain ⟨C, hC⟩ := (M a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  let B t := LinearMap.toMatrix' (C.comp (M t))
  refine ⟨fun t => (B t).det, ?_, ?_, ?_⟩
  · simp [B, hC]
  · intro t ne
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    exact ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hn, by
      unfold B; rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hv, map_zero]⟩)
  · intro Y S y d b h
    apply Low.det (A := B ∘ b)
    intro i j
    simp only [B, Function.comp_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
    exact Low.linear (f := fun u => M (b u) (Pi.single j 1))
      (h _) ((LinearMap.proj i).comp C)

/-- A cardinality bound over a field for a finite index set with linear
displacement equations. At each anchor the map on its own displacement space is
injective, the maps annihilate the given displacements and have entries of
bounded degree in finitely many fixed functions, and each anchor has at most
`l` points of zero displacement. No symmetry of the displacements is needed. -/
theorem separation [Fintype S] [Fintype X] {l : ℕ} (x : X → S → K)
    (u : X → X → I → K) (M : X → X → (I → K) →ₗ[K] (J → K))
    (low : ∀ a v j, Low x d (fun t => M a t v j))
    (inj : ∀ a, Function.Injective (M a a)) (eq : ∀ a t, M a t (u a t) = 0)
    (size : ∀ a, ∀ s : Finset X, (∀ t ∈ s, u a t = 0) → s.card ≤ l) :
    Fintype.card X ≤ (Fintype.card S + 1) ^ (Fintype.card I * d) * l := by
  choose p one good bound using fun a => compress (M a) a (inj a)
  apply support_bound (x := x) p (fun a => bound a id (low a)) one
  intro a s h
  apply size a s
  intro t ht
  exact good a t (h t ht) (by rw [eq, map_zero])

/-- A degree and a formal differential for a scalar expression, assembled
from constants and coordinates by the sum and product rules. -/
inductive Variation (K I : Type*) [Field K] :
    ℕ → ((I → K) → K) → ((I → K) → (I → K) →ₗ[K] K) → Prop
  /-- A constant has zero variation. -/
  | const (c : K) : Variation K I 0 (fun _ => c) (fun _ => 0)
  /-- A coordinate has the corresponding projection as its variation. -/
  | coord (i : I) : Variation K I 1 (fun t => t i) (fun _ => LinearMap.proj i)
  /-- Add expressions of degree bounded by the larger of the two degrees. -/
  | add {d e f g u v} : Variation K I d f u → Variation K I e g v →
      Variation K I (max d e) (fun t => f t + g t) (fun t => u t + v t)
  /-- Use the formal product rule in any characteristic. -/
  | mul {d e f g u v} : Variation K I d f u → Variation K I e g v →
      Variation K I (d + e) (fun t => f t * g t) (fun t => f t • v t + g t • u t)
  /-- Enlarge the permitted degree. -/
  | mono {d e f u} : Variation K I d f u → d ≤ e → Variation K I e f u

omit [Fintype I] in
/-- An expression over a field with a formal variation has a divided difference row at
each anchor. The row specializes to the variation on the diagonal and has
degree bounded by that of the expression in the other argument. -/
theorem Variation.row {f : (I → K) → K} {u : (I → K) → (I → K) →ₗ[K] K}
    (h : Variation K I d f u) (a : I → K) :
    Low id d f ∧ ∃ b : (I → K) → (I → K) →ₗ[K] K, b a = u a ∧
      (∀ t, b t (t - a) = f t - f a) ∧ ∀ v, Low id d (fun t => b t v) := by
  induction h with
  | const c => exact ⟨.const _, fun _ => 0, rfl, by simp, fun _ => .const _⟩
  | coord i => exact ⟨.coord i, fun _ => LinearMap.proj i, rfl, fun _ => rfl, fun _ => .const _⟩
  | add _ _ h k =>
    obtain ⟨hf, b, be, hb, lb⟩ := h
    obtain ⟨hg, c, ce, hc, lc⟩ := k
    refine ⟨(hf.mono (le_max_left ..)).add (hg.mono (le_max_right ..)), fun t => b t + c t,
      by simp only [be, ce], ?_, fun v =>
        ((lb v).mono (le_max_left ..)).add ((lc v).mono (le_max_right ..))⟩
    intro t
    rw [LinearMap.add_apply, hb, hc]
    ring
  | @mul d e f g _ _ _ _ h k =>
    obtain ⟨hf, b, be, hb, lb⟩ := h
    obtain ⟨hg, c, ce, hc, lc⟩ := k
    refine ⟨hf.mul hg, fun t => f t • c t + g a • b t, by simp only [be, ce], ?_, fun v =>
      (hf.mul (lc v)).add (((lb v).scale (g a)).mono (Nat.le_add_right _ _))⟩
    intro t
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hb, hc]
    ring
  | mono _ le h =>
    obtain ⟨hf, b, be, hb, lb⟩ := h
    exact ⟨hf.mono le, b, be, hb, fun v => (lb v).mono le⟩

/-- A finite family of distinct points in a common fiber of finitely many
scalar arithmetic expressions in finitely many variables over a field has size
at most `(r+1)^(r*d)` if the expressions have degree at most `d` and the joint
formal differential is injective at each point. Here `r` counts variables. -/
theorem fiber_bound [Fintype X] (p : X → I → K) (hp : Function.Injective p)
    {f : J → (I → K) → K} {u : J → (I → K) → (I → K) →ₗ[K] K}
    (h : ∀ j, Variation K I d (f j) (u j))
    (fiber : ∀ a t j, f j (p a) = f j (p t))
    (inj : ∀ a, Function.Injective (LinearMap.pi (fun j => u j (p a)))) :
    Fintype.card X ≤ (Fintype.card I + 1) ^ (Fintype.card I * d) := by
  choose b diag diff low using fun a j => ((h j).row (p a)).2
  let M a t := LinearMap.pi (fun j => b a j (p t))
  rw [← Nat.mul_one ((Fintype.card I + 1) ^ _)]
  refine separation p (fun a t => p t - p a) M ?_ ?_ ?_ ?_
  · intro a v j
    exact (low a j v).comp p (fun i => .coord i)
  · intro a
    simpa only [M, diag] using inj a
  · intro a t
    ext j
    change b a j (p t) (p t - p a) = 0
    rw [diff, fiber a t, sub_self]
  · intro a s hs
    apply Finset.card_le_one.mpr
    intro t ht t' ht'
    exact hp ((sub_eq_zero.mp (hs t ht)).trans (sub_eq_zero.mp (hs t' ht')).symm)

end MetaMathlibExt.SpecialLinearGrowth
