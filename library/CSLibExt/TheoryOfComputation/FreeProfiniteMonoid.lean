/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.ProfiniteDistance
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.UniformSpace.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Set.Finite.List
public import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# The profinite metric and the free profinite monoid

Let `A` be a finite alphabet. A finite monoid separates two words over `A` when some morphism
from `A^*` onto it takes different values on them (`Cslib.Language.Separates`). The profinite
distance `d(u, v) = 2 ^ (-r(u, v))` (`Cslib.Language.profiniteDist`), where `r(u, v)` is the
least cardinality of a finite monoid separating `u` and `v`, or `∞` if there is none, is an
ultrametric under which `A^*` is totally bounded; its completion, the profinite words, is
compact, and the product of `A^*` extends continuously to it, giving the free profinite monoid
on `A`.

Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6), Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9) and Section X.2.3 (the
unique extension of a map on the alphabet, Proposition X.2.11).
-/

@[expose] public section

namespace Cslib.ProfiniteWord

open Cslib.Language
open UniformSpace (Completion)

/-- Truncate the left concatenation action on words to their first `n` letters.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.2
(not read; unverified);
the bounded-prefix action is a separating witness constructed here. -/
private def prefixHom (A : Type*) (n : ℕ) :
    FreeMonoid A →* Function.End {l : List A // l.length ≤ n} where
  toFun u x := ⟨(u.toList ++ x.val).take n, List.length_take_le _ _⟩
  map_one' := by
    funext x
    apply Subtype.ext
    exact List.take_of_length_le x.property
  map_mul' u v := by
    funext x
    apply Subtype.ext
    change ((u.toList ++ v.toList) ++ x.val).take n =
      (u.toList ++ (v.toList ++ x.val).take n).take n
    rw [List.append_assoc]
    conv_rhs => rw [List.take_append, List.take_take]
    rw [Nat.min_eq_left (Nat.sub_le _ _), List.take_append]

private theorem card_mem_of_hom (A M : Type*) [Monoid M] [Fintype M]
    (φ : FreeMonoid A →* M) (u v : FreeMonoid A) (h : φ u ≠ φ v) :
    ∃ n ∈ separatingCards A u v, n ≤ Fintype.card M := by
  classical
  let : Fintype (MonoidHom.mrange φ) := Fintype.ofFinite _
  let e := Fintype.equivFin (MonoidHom.mrange φ)
  let : Monoid (Fin (Fintype.card (MonoidHom.mrange φ))) := e.symm.monoid
  let : Mul (Fin (Fintype.card (MonoidHom.mrange φ))) := e.symm.mul
  let : One (Fin (Fintype.card (MonoidHom.mrange φ))) := e.symm.one
  let ψ := e.symm.mulEquiv.symm.toMonoidHom.comp φ.mrangeRestrict
  refine ⟨Fintype.card (MonoidHom.mrange φ), ⟨inferInstance, ψ, ?_, ?_⟩, ?_⟩
  · exact e.symm.mulEquiv.symm.surjective.comp φ.mrangeRestrict_surjective
  · intro he
    apply h
    exact congrArg Subtype.val (e.symm.mulEquiv.symm.injective he)
  · exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private theorem finite_separation (A : Type*) [Finite A]
    (u v : FreeMonoid A) (h : u ≠ v) :
    ∃ (M : Type) (_ : Monoid M) (_ : Fintype M), Separates A M u v := by
  classical
  let n := max u.toList.length v.toList.length
  let B := {l : List A // l.length ≤ n}
  let : Finite B := List.finite_length_le A n
  let : Fintype (Function.End B) := Fintype.ofFinite (B → B)
  have hφ : prefixHom A n u ≠ prefixHom A n v := by
    intro he
    have ht := congrArg (fun f : Function.End B => (f ⟨[], by simp⟩).val) he
    have hu : u.toList.length ≤ n := le_max_left _ _
    have hv : v.toList.length ≤ n := le_max_right _ _
    change (u.toList ++ []).take n = (v.toList ++ []).take n at ht
    simp only [List.append_nil,
      List.take_of_length_le hu, List.take_of_length_le hv] at ht
    exact h (FreeMonoid.ext ht)
  obtain ⟨k, mk, _⟩ := card_mem_of_hom A (Function.End B) (prefixHom A n) u v hφ
  obtain ⟨m, hm⟩ := mk
  exact ⟨Fin k, m, inferInstance, hm⟩

private theorem distance_nonneg (A : Type*) (u v : FreeMonoid A) :
    0 ≤ profiniteDist A u v := by
  unfold profiniteDist
  split
  · exact le_rfl
  · exact pow_nonneg (by norm_num) _

private theorem distance_self (A : Type*) (u : FreeMonoid A) :
    profiniteDist A u u = 0 := by
  have h : separatingCards A u u = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨m, φ, _, hφ⟩
    exact hφ rfl
  simp [profiniteDist, h]

private theorem distance_symm (A : Type*) (u v : FreeMonoid A) :
    profiniteDist A u v = profiniteDist A v u := by
  have h : separatingCards A u v = separatingCards A v u := by
    ext n
    constructor <;> rintro ⟨m, φ, hφ, hne⟩
    · exact ⟨m, φ, hφ, hne.symm⟩
    · exact ⟨m, φ, hφ, hne.symm⟩
  simp only [profiniteDist, h]

private theorem distance_card_bound (A : Type*) (u v : FreeMonoid A) (n : ℕ)
    (h : n ∈ separatingCards A u v) : (1 / 2 : ℝ) ^ n ≤ profiniteDist A u v := by
  rw [profiniteDist, ite_eq_right (Set.nonempty_iff_ne_empty.mp ⟨n, h⟩)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sInf_le h)

private theorem distance_mono (A : Type*) (u v x y : FreeMonoid A)
    (h : separatingCards A x y ⊆ separatingCards A u v) :
    profiniteDist A x y ≤ profiniteDist A u v := by
  classical
  by_cases he : separatingCards A x y = ∅
  · simpa [profiniteDist, he] using distance_nonneg A u v
  · have hm := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr he)
    rw [profiniteDist, ite_eq_right he]
    exact distance_card_bound A u v _ (h hm)

private theorem distance_triangle_max (A : Type*) (u v w : FreeMonoid A) :
    profiniteDist A u w ≤ max (profiniteDist A u v) (profiniteDist A v w) := by
  classical
  by_cases he : separatingCards A u w = ∅
  · simpa [profiniteDist, he] using
      (distance_nonneg A u v).trans (le_max_left _ _)
  · obtain ⟨m, φ, hφ, hne⟩ := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr he)
    rw [profiniteDist, ite_eq_right he]
    by_cases huv : φ u = φ v
    · exact (distance_card_bound A v w _ ⟨m, φ, hφ, by simpa [huv] using hne⟩).trans
        (le_max_right _ _)
    · exact (distance_card_bound A u v _ ⟨m, φ, hφ, huv⟩).trans (le_max_left _ _)

/-- On words over any alphabet, use the distance `2⁻ʳ` given by the least separating quotient
size, and zero when no finite quotient separates the pair. No finite alphabet is needed for the
pseudometric laws.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.1,
Proposition X.2.3 (finite alphabets)
(not read; unverified); the pseudometric generalization is derived here. -/
noncomputable abbrev pseudoMetricSpace (A : Type*) : PseudoMetricSpace (FreeMonoid A) where
  dist := profiniteDist A
  dist_self := by exact distance_self A
  dist_comm := by exact distance_symm A
  dist_triangle u v w := by
    exact (distance_triangle_max A u v w).trans
      (max_le_add_of_nonneg (distance_nonneg A u v) (distance_nonneg A v w))

private theorem distance_mul_right (A : Type*) (u v w : FreeMonoid A) :
    profiniteDist A (u * w) (v * w) ≤ profiniteDist A u v := by
  apply distance_mono
  rintro n ⟨m, φ, hφ, hne⟩
  let : Mul (Fin n) := m.toMul
  let : One (Fin n) := m.toOne
  let := m
  refine ⟨m, φ, hφ, ?_⟩
  intro he
  apply hne
  rw [map_mul, map_mul]
  exact congrArg (fun x => x * φ w) he

private theorem distance_mul_left (A : Type*) (u v w : FreeMonoid A) :
    profiniteDist A (w * u) (w * v) ≤ profiniteDist A u v := by
  apply distance_mono
  rintro n ⟨m, φ, hφ, hne⟩
  let : Mul (Fin n) := m.toMul
  let : One (Fin n) := m.toOne
  let := m
  refine ⟨m, φ, hφ, ?_⟩
  intro he
  apply hne
  rw [map_mul, map_mul]
  exact congrArg (fun x => φ w * x) he

private instance finiteMonoidStructures (n : ℕ) : Finite (Monoid (Fin n)) :=
  Finite.of_injective (fun m : Monoid (Fin n) => m.mul) (fun _ _ h => Monoid.ext h)

private theorem word_totallyBounded (A : Type*) [Finite A] :
    let _ := pseudoMetricSpace A
    TotallyBounded (Set.univ : Set (FreeMonoid A)) := by
  classical
  let := pseudoMetricSpace A
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let I := Σ k : Fin n, Monoid (Fin k.val) × (A → Fin k.val)
  let B := (i : I) → Fin i.1.val
  let : Fintype B := Fintype.ofFinite _
  let obs (w : FreeMonoid A) : B := fun i =>
    @FreeMonoid.lift A (Fin i.1.val) i.2.1 i.2.2 w
  refine ⟨B, inferInstance, fun w => obs w.val, ?_⟩
  intro x y hxy
  have hd : profiniteDist A x.val y.val ≤ (1 / 2 : ℝ) ^ n := by
    by_cases he : separatingCards A x.val y.val = ∅
    · simp [profiniteDist, he]
    · have hm := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr he)
      have hmin : n ≤ sInf (separatingCards A x.val y.val) := by
        by_contra hc
        obtain ⟨m, φ, _, hne⟩ := hm
        let i : I := ⟨⟨sInf (separatingCards A x.val y.val), Nat.lt_of_not_ge hc⟩,
          m, fun a => φ (FreeMonoid.of a)⟩
        have hi := congrFun hxy i
        change (@FreeMonoid.lift A _ m (φ ∘ FreeMonoid.of)) x.val =
          (@FreeMonoid.lift A _ m (φ ∘ FreeMonoid.of)) y.val at hi
        rw [@FreeMonoid.lift_restrict A _ m φ] at hi
        exact hne hi
      rw [profiniteDist, ite_eq_right he]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin
  exact hd.trans_lt hn

private theorem word_mul_uniform (A : Type*) :
    let _ := pseudoMetricSpace A
    UniformContinuous (fun p : FreeMonoid A × FreeMonoid A => p.1 * p.2) := by
  let := pseudoMetricSpace A
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro p q hpq
  have hp : dist p.1 q.1 < ε := (le_max_left _ _).trans_lt hpq
  have hq : dist p.2 q.2 < ε := (le_max_right _ _).trans_lt hpq
  exact (distance_triangle_max A (p.1 * p.2) (q.1 * p.2) (q.1 * q.2)).trans_lt
    (max_lt ((distance_mul_right A p.1 q.1 p.2).trans_lt hp)
      ((distance_mul_left A p.2 q.2 q.1).trans_lt hq))

/-- Every homomorphism to a finite discrete monoid is uniformly continuous for the profinite
pseudometric on words: different images force a separating quotient of at most the target size.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.10
(finite alphabet) (not read; unverified); the same bound for arbitrary alphabets is derived here. -/
theorem uniformContinuous_hom (A M : Type*) [Monoid M] [Finite M]
    [UniformSpace M] [DiscreteUniformity M] (φ : FreeMonoid A →* M) :
    let _ := pseudoMetricSpace A
    UniformContinuous φ := by
  let : Fintype M := Fintype.ofFinite M
  let := pseudoMetricSpace A
  change Filter.Tendsto (fun p : FreeMonoid A × FreeMonoid A => (φ p.1, φ p.2))
    (uniformity (FreeMonoid A)) (uniformity M)
  rw [DiscreteUniformity.eq_principal_setRelId M, Filter.tendsto_principal]
  apply Filter.mem_of_superset
    (Metric.dist_mem_uniformity (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (Fintype.card M)))
  rintro ⟨u, v⟩ huv
  change φ u = φ v
  by_contra hne
  obtain ⟨n, hn, hcard⟩ := card_mem_of_hom A M φ u v hne
  have hd := (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hcard).trans (distance_card_bound A u v n hn)
  exact (not_lt_of_ge hd) huv

end Cslib.ProfiniteWord

namespace Cslib

open Language ProfiniteWord
open UniformSpace (Completion)

noncomputable section

namespace ProfiniteWord

/-- The metric on words over a finite alphabet has distance `2⁻ʳ`, where `r` is the
least size of a separating finite quotient, and distance zero on the diagonal.
Open the `Cslib.ProfiniteWord` scope to use this metric on `FreeMonoid A`.

Sources: J.-É. Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025),
§X.2.1, Propositions 2.2 and 2.3 (not read; unverified). -/
scoped instance instMetricSpace (A : Type*) [Finite A] : MetricSpace (FreeMonoid A) where
  toPseudoMetricSpace := pseudoMetricSpace A
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne
    obtain ⟨M, m, fM, φ, _, hφ⟩ := finite_separation A u v hne
    obtain ⟨n, hn, _⟩ := card_mem_of_hom A M φ u v hφ
    exact ((pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n).trans_le
      (distance_card_bound A u v n hn)).ne' h

/-- Word distance in the profinite metric is the least-separating-quotient distance.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.1
(not read; unverified). -/
theorem dist_eq {A : Type*} [Finite A] (u v : FreeMonoid A) : dist u v = profiniteDist A u v :=
  rfl

/-- The profinite distance from `u` to `w` is at most the larger of the distances from
`u` to `v` and from `v` to `w`.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.3(3)
(not read; unverified). -/
scoped instance instIsUltrametricDist (A : Type*) [Finite A] : IsUltrametricDist (FreeMonoid A) :=
  ⟨distance_triangle_max A⟩

/-- Concatenation does not increase the maximum of the distances between corresponding factors.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025),
proof of Proposition X.2.9 (not read; unverified). -/
theorem dist_mul_mul_le {A : Type*} [Finite A] (u v x y : FreeMonoid A) :
    dist (u * v) (x * y) ≤ max (dist u x) (dist v y) :=
  (distance_triangle_max A _ (x * v) _).trans
    (max_le_max (distance_mul_right A u x v) (distance_mul_left A v y x))

/-- Words over a finite alphabet are totally bounded for the profinite metric.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.6
(not read; unverified). -/
theorem totallyBounded (A : Type*) [Finite A] : TotallyBounded (Set.univ : Set (FreeMonoid A)) :=
  word_totallyBounded A

/-- Concatenation is jointly uniformly continuous for the profinite metric on finite words.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.9
(not read; unverified). -/
theorem uniformContinuous_mul (A : Type*) [Finite A] :
    UniformContinuous (fun p : FreeMonoid A × FreeMonoid A ↦ p.1 * p.2) := word_mul_uniform A

end ProfiniteWord

open scoped ProfiniteWord

/-- The free profinite monoid on a finite alphabet `A` is the metric completion of the finite
words with distance `2⁻ʳ`, where `r` is the least cardinality of a separating finite quotient
(`r = ∞` and distance zero for equal words).

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2
(not read; unverified). -/
def FreeProfiniteMonoid (A : Type*) [Finite A] := Completion (FreeMonoid A)

namespace FreeProfiniteMonoid

variable {A : Type*} [Finite A]

/-- Profinite words carry the completion metric of the profinite metric on finite words.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2
(not read; unverified). -/
instance instMetricSpace : MetricSpace (FreeProfiniteMonoid A) :=
  inferInstanceAs (MetricSpace (Completion (FreeMonoid A)))

/-- The metric completion of the totally bounded space of finite words is compact.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Theorem X.2.8
(not read; unverified). -/
instance instCompactSpace : CompactSpace (FreeProfiniteMonoid A) := by
  change CompactSpace (Completion (FreeMonoid A))
  constructor
  have h := (ProfiniteWord.totallyBounded A).image (Completion.uniformContinuous_coe _)
  simpa only [Set.image_univ, Completion.denseRange_coe.closure_range] using
    h.closure.isCompact_of_isClosed isClosed_closure

/-- Profinite multiplication extends concatenation jointly by continuity; the empty word is its
identity. The unit and associativity laws extend from the dense submonoid of finite words.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2,
paragraph following Proposition X.2.9 (not read; unverified). -/
instance instMonoid : Monoid (FreeProfiniteMonoid A) := by
  change Monoid (Completion (FreeMonoid A))
  let mul := Completion.map₂ (fun u v : FreeMonoid A ↦ u * v)
  have hmul : Continuous (fun p : Completion (FreeMonoid A) × Completion (FreeMonoid A) ↦
      mul p.1 p.2) := (Completion.uniformContinuous_map₂ _).continuous
  have hcoe (u v : FreeMonoid A) : mul ↑u ↑v = ↑(u * v) :=
    Completion.map₂_coe_coe u v _ (ProfiniteWord.uniformContinuous_mul A)
  refine { one := ((1 : FreeMonoid A) : Completion (FreeMonoid A)), mul := mul,
           mul_assoc := ?_, one_mul := ?_, mul_one := ?_ }
  · intro x y z
    change mul (mul x y) z = mul x (mul y z)
    refine Completion.induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro u v w
      rw [hcoe, hcoe, hcoe, hcoe, mul_assoc]
  · intro x
    change mul ↑(1 : FreeMonoid A) x = x
    refine Completion.induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro u
      rw [hcoe, one_mul]
  · intro x
    change mul x ↑(1 : FreeMonoid A) = x
    refine Completion.induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro u
      rw [hcoe, mul_one]

/-- Multiplication of profinite words is continuous for the product topology.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2,
paragraph following Proposition X.2.9 (not read; unverified). -/
instance instContinuousMul : ContinuousMul (FreeProfiniteMonoid A) :=
  ⟨(Completion.uniformContinuous_map₂ (fun u v : FreeMonoid A ↦ u * v)).continuous⟩

/-- Send each finite word to its image in the completion; concatenation becomes multiplication.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2
(not read; unverified). -/
def ofWord : FreeMonoid A →* FreeProfiniteMonoid A where
  toFun u := (u : Completion (FreeMonoid A))
  map_one' := rfl
  map_mul' u v := (Completion.map₂_coe_coe u v _ (ProfiniteWord.uniformContinuous_mul A)).symm

/-- The canonical map from finite words to profinite words preserves their distance.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2
(not read; unverified). -/
theorem isometry_ofWord : Isometry (ofWord (A := A)) := Completion.coe_isometry

/-- The image of the finite words is dense in the free profinite monoid.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.2
(not read; unverified). -/
theorem denseRange_ofWord : DenseRange (ofWord (A := A)) := Completion.denseRange_coe

/-- A homomorphism from finite words to a finite discrete monoid extends to profinite words
by taking its continuous extension along the canonical embedding of finite words.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.10
(not read; unverified). -/
def extend {M : Type*} [Monoid M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
    (φ : FreeMonoid A →* M) : FreeProfiniteMonoid A →ₜ* M := by
  let := uniformSpaceOfCompactR1 (γ := M)
  let F : FreeProfiniteMonoid A → M := Completion.extension φ
  have hF : Continuous F := Completion.continuous_extension
  have hw (u : FreeMonoid A) : F (ofWord u) = φ u := by
    exact Completion.extension_coe (uniformContinuous_hom A M φ) u
  refine { toFun := F, continuous_toFun := hF, map_one' := (hw 1).trans φ.map_one,
           map_mul' := fun x y ↦ ?_ }
  refine Completion.induction_on₂ x y ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro u v
    change F (ofWord u * ofWord v) = F (ofWord u) * F (ofWord v)
    rw [← map_mul, hw, hw, hw, map_mul]

/-- The continuous extension of a finite-valued homomorphism agrees with it on every finite word.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.10
(not read; unverified). -/
@[simp] theorem extend_ofWord {M : Type*} [Monoid M] [Finite M] [TopologicalSpace M]
    [DiscreteTopology M] (φ : FreeMonoid A →* M) (u : FreeMonoid A) :
    extend φ (ofWord u) = φ u := by
  let := uniformSpaceOfCompactR1 (γ := M)
  exact Completion.extension_coe (uniformContinuous_hom A M φ) u

/-- Continuous homomorphisms from the free profinite monoid to a Hausdorff monoid are determined
by their values on the letters. The Hausdorff-target formulation follows by density.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), §X.2.3,
uniqueness in Proposition X.2.11 (finite discrete targets)
(not read; unverified); general case derived here. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    {F G : FreeProfiniteMonoid A →ₜ* M}
    (h : ∀ a, F (ofWord (FreeMonoid.of a)) = G (ofWord (FreeMonoid.of a))) : F = G := by
  have he : F.toMonoidHom.comp ofWord = G.toMonoidHom.comp ofWord := FreeMonoid.hom_eq h
  exact DFunLike.coe_injective (Completion.ext F.continuous_toFun G.continuous_toFun
    (fun u ↦ DFunLike.congr_fun he u))

/-- For a finite discrete monoid, restriction to the alphabet and continuous extension give
inverse bijections between maps on letters and continuous homomorphisms on profinite words.

Sources: Pin, *Mathematical Foundations of Automata Theory* (March 24, 2025), Prop. X.2.11
(existence and uniqueness) (not read; unverified). -/
def lift {M : Type*} [Monoid M] [Finite M] [TopologicalSpace M] [DiscreteTopology M] :
    (A → M) ≃ (FreeProfiniteMonoid A →ₜ* M) where
  toFun f := extend (FreeMonoid.lift f)
  invFun F a := F (ofWord (FreeMonoid.of a))
  left_inv f := funext fun a ↦ (extend_ofWord _ _).trans (FreeMonoid.lift_eval_of f a)
  right_inv F := hom_ext (G := F) fun a ↦ (extend_ofWord _ _).trans (FreeMonoid.lift_eval_of _ a)

end FreeProfiniteMonoid

end

end Cslib

namespace Cslib.FreeProfiniteMonoidWanted

open Cslib.Language Cslib.ProfiniteWord
open UniformSpace (Completion)

/-- **Existence and properties of the free profinite monoid.** Let `A` be a finite alphabet. Any
two distinct words over `A` are separated by some finite monoid; there is a pseudometric on
`A^*` whose distance is the profinite distance `d`, and for it `d` is an ultrametric with
`d(uw, vw) ≤ d(u, v)` and `d(wu, wv) ≤ d(u, v)`; `(A^*, d)` is totally bounded; the completion
of `(A^*, d)`, the profinite words, is compact; the product of `A^*` is uniformly continuous
and extends to a continuous product on the completion; and the completion with this product
is the free profinite monoid on `A`, in that every map from `A` into a finite discrete monoid
extends uniquely to a continuous monoid morphism.

Sources: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6), Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9) and Section X.2.3 (the
unique extension of a map on the alphabet, Proposition X.2.11) (not read; unverified). -/
public theorem profinite_metric_free_profinite_monoid
    (A : Type*) [Finite A] :
    (∀ u v : FreeMonoid A, u ≠ v →
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M), Separates A M u v) ∧
    ∃ (_ps : PseudoMetricSpace (FreeMonoid A)),
      (∀ u v, dist u v = profiniteDist A u v) ∧
      IsUltrametricDist (FreeMonoid A) ∧
      (∀ u v w : FreeMonoid A, dist (u * w) (v * w) ≤ dist u v) ∧
      (∀ u v w : FreeMonoid A, dist (w * u) (w * v) ≤ dist u v) ∧
      TotallyBounded (Set.univ : Set (FreeMonoid A)) ∧
      CompactSpace (Completion (FreeMonoid A)) ∧
      UniformContinuous (fun p : FreeMonoid A × FreeMonoid A ↦ p.1 * p.2) ∧
      ∃ (e : Completion (FreeMonoid A))
        (mul : Completion (FreeMonoid A) → Completion (FreeMonoid A) →
          Completion (FreeMonoid A)),
        Continuous
          (fun p : Completion (FreeMonoid A) × Completion (FreeMonoid A) ↦ mul p.1 p.2) ∧
        (↑(1 : FreeMonoid A) : Completion (FreeMonoid A)) = e ∧
        (∀ u v : FreeMonoid A, mul ↑u ↑v = ↑(u * v)) ∧
        (∀ x y z : Completion (FreeMonoid A), mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x : Completion (FreeMonoid A), mul e x = x) ∧
        (∀ x : Completion (FreeMonoid A), mul x e = x) ∧
        ∀ (M : Type*) [Monoid M] [Fintype M] [TopologicalSpace M]
          [DiscreteTopology M] (f : A → M),
          ∃! F : Completion (FreeMonoid A) → M,
            Continuous F ∧
              F e = 1 ∧
              (∀ x y, F (mul x y) = F x * F y) ∧
              ∀ a : A, F ↑(FreeMonoid.of a) = f a
    := by
  let := ProfiniteWord.instMetricSpace A
  refine ⟨finite_separation A, (ProfiniteWord.instMetricSpace A).toPseudoMetricSpace,
    fun _ _ ↦ rfl, ⟨distance_triangle_max A⟩, distance_mul_right A, distance_mul_left A,
    ProfiniteWord.totallyBounded A, FreeProfiniteMonoid.instCompactSpace,
    ProfiniteWord.uniformContinuous_mul A, (1 : FreeProfiniteMonoid A),
    (· * · : FreeProfiniteMonoid A → FreeProfiniteMonoid A → FreeProfiniteMonoid A),
    (continuous_mul : Continuous (fun p : FreeProfiniteMonoid A × FreeProfiniteMonoid A ↦
      p.1 * p.2)), rfl, fun u v ↦ (FreeProfiniteMonoid.ofWord.map_mul u v).symm,
    (fun (x y z : FreeProfiniteMonoid A) ↦ mul_assoc x y z),
    (fun x : FreeProfiniteMonoid A ↦ one_mul x), (fun x : FreeProfiniteMonoid A ↦ mul_one x), ?_⟩
  intro M _ _ _ _ f
  let F := FreeProfiniteMonoid.lift f
  have hf (a : A) : F (FreeProfiniteMonoid.ofWord (FreeMonoid.of a)) = f a :=
    congrFun (FreeProfiniteMonoid.lift.symm_apply_apply f) a
  refine ⟨F, ⟨F.continuous_toFun, map_one F, map_mul F, hf⟩, ?_⟩
  rintro G ⟨hc, h1, hm, ha⟩
  let G' : FreeProfiniteMonoid A →ₜ* M :=
    { toFun := G, continuous_toFun := hc, map_one' := h1, map_mul' := hm }
  exact congrArg (fun g : FreeProfiniteMonoid A →ₜ* M ↦ (g : FreeProfiniteMonoid A → M))
    (FreeProfiniteMonoid.hom_ext (F := G') (G := F) (fun a ↦ (ha a).trans (hf a).symm))

end Cslib.FreeProfiniteMonoidWanted
