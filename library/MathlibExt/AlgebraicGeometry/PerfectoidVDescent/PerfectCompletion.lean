/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidVDescent.ValuedTensor
public import MathlibExt.RingTheory.CompleteHuberPairModels
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases

/-!
# Completions of perfect Tate rings

Fix a prime `p`. The structure `IsPerfectTate p D t` records a commutative ring `A` with `p = 0` in
which every element has exactly one `p`-th root, a subring `D` closed under `p`-th roots, and a unit
`t` of `A` lying in `D` such that every element of `A` lies in `D` after multiplication by a power
of `t`.

* `mkPair`: if `A` is a nonzero complete Hausdorff topological ring and the subgroups `t ^ n * D`
  form a basis of neighbourhoods of zero, then `A`, with the integral closure of `D` as plus ring,
  is an affinoid perfectoid pair of characteristic `p`.
* `completedPair`: the affinoid perfectoid pair obtained by completing `A` for the topology defined
  by the subgroups `t ^ n * D`, when `1` is not of the form `t * d` with `d ∈ D`.
* `exists_ringMap_of_completedPair`: ring homomorphisms from `A` to a complete uniform Tate Huber
  pair which map `D` into the plus ring and `t` to a topologically nilpotent element extend to the
  completed pair.
-/

@[expose] public noncomputable section

open Topology UniformSpace

namespace MathlibExt.AlgebraicGeometry.PerfectoidVDescent

universe u

/-- `IsPerfectTate p D t` means the following. In the commutative ring `A` we have `p = 0`, and
every element has exactly one `p`-th root. The subring `D` contains `t`, and contains `a` whenever
it contains `a ^ p`. The element `t` is a unit of `A`, and every element of `A` lies in `D` after
multiplication by some power of `t`. -/
structure IsPerfectTate (p : ℕ) {A : Type u} [CommRing A] (D : Subring A) (t : A) : Prop where
  char : (p : A) = 0
  perfect : Function.Bijective fun a : A ↦ a ^ p
  root : ∀ a, a ^ p ∈ D → a ∈ D
  t_mem : t ∈ D
  t_unit : IsUnit t
  bounded : ∀ a, ∃ m : ℕ, t ^ m * a ∈ D

variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {D : Subring A} {t : A}

/-- The additive subgroup `t ^ n * D` of the ring containing the subring `D` and the element `t`. -/
def scaled (D : Subring A) (t : A) (n : ℕ) : AddSubgroup A :=
  D.toAddSubgroup.map (AddMonoidHom.mulLeft (t ^ n))

/-- An element `x` belongs to `scaled D t n` if and only if `x = t ^ n * d` for some `d ∈ D`. -/
theorem mem_scaled {n : ℕ} {x : A} : x ∈ scaled D t n ↔ ∃ d ∈ D, t ^ n * d = x := Iff.rfl

/-- If `t ∈ D` and `m ≤ n`, then `t ^ n * D` is contained in `t ^ m * D`. -/
theorem scaled_anti (ht : t ∈ D) {m n : ℕ} (h : m ≤ n) : scaled D t n ≤ scaled D t m := by
  rintro _ ⟨d, hd, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨t ^ k * d, D.mul_mem (D.pow_mem ht _) hd, by simp [pow_add, mul_assoc]⟩

omit hp in
/-- If `IsPerfectTate p D t` holds, then the subgroups `t ^ n * D`, for natural numbers `n`, satisfy
the conditions of `RingSubgroupsBasis`: they are a basis of neighbourhoods of zero for a ring
topology. -/
theorem IsPerfectTate.ringSubgroupsBasis (H : IsPerfectTate p D t) :
    RingSubgroupsBasis (scaled D t) := by
  refine RingSubgroupsBasis.of_comm _ (fun i j ↦ ⟨max i j, le_inf (scaled_anti H.t_mem
    (le_max_left _ _)) (scaled_anti H.t_mem (le_max_right _ _))⟩) (fun i ↦ ⟨i, ?_⟩) fun x i ↦ ?_
  · rintro _ ⟨_, ⟨d, hd, rfl⟩, _, ⟨d', hd', rfl⟩, rfl⟩
    exact ⟨d * (t ^ i * d'), D.mul_mem hd (D.mul_mem (D.pow_mem H.t_mem _) hd'),
      by simp [mul_assoc]⟩
  · obtain ⟨m, hm⟩ := H.bounded x
    refine ⟨i + m, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨t ^ m * x * d, D.mul_mem hm hd, by simp [pow_add]; ring⟩

/-- The ring `A` of a perfect Tate ring `IsPerfectTate p D t`, as a type which carries the ring
topology with the subgroups `t ^ n * D` as a basis of neighbourhoods of zero. -/
def TateRing (_ : IsPerfectTate p D t) : Type u := A

section Topology
variable (H : IsPerfectTate p D t)

/-- For `H : IsPerfectTate p D t` on the ring `A`, the commutative ring structure of `TateRing H` is
that of `A`. -/
instance instCommRingTateRing : CommRing (TateRing H) := inferInstanceAs (CommRing A)

/-- For `H : IsPerfectTate p D t`, the uniform structure of `TateRing H` is that of the ring
topology with the subgroups `t ^ n * D` as a basis of neighbourhoods of zero. -/
instance instUniformSpaceTateRing : UniformSpace (TateRing H) :=
  letI : TopologicalSpace (TateRing H) := H.ringSubgroupsBasis.topology
  letI : IsTopologicalRing (TateRing H) := H.ringSubgroupsBasis.toRingFilterBasis.isTopologicalRing
  IsTopologicalAddGroup.rightUniformSpace (TateRing H)

/-- For `H : IsPerfectTate p D t`, the ring `TateRing H` is a topological ring. -/
instance instIsTopologicalRingTateRing : IsTopologicalRing (TateRing H) :=
  H.ringSubgroupsBasis.toRingFilterBasis.isTopologicalRing

/-- For `H : IsPerfectTate p D t`, the uniform structure of `TateRing H` is compatible with its
addition. -/
instance instIsUniformAddGroupTateRing : IsUniformAddGroup (TateRing H) :=
  letI : TopologicalSpace (TateRing H) := H.ringSubgroupsBasis.topology
  isUniformAddGroup_of_addCommGroup

omit hp in
/-- For `H : IsPerfectTate p D t`, the subgroups `t ^ n * D`, for natural numbers `n`, form a basis
of neighbourhoods of zero in `TateRing H`. -/
theorem hasBasis_nhds_zero_tateRing :
    (𝓝 (0 : TateRing H)).HasBasis (fun _ ↦ True) fun n ↦ (scaled D t n : Set A) :=
  H.ringSubgroupsBasis.hasBasis_nhds_zero

end Topology

/-! ### Rings with the topology of the powers of a unit -/

section TateBasis
variable {C : Type u} [CommRing C] {D : Subring C} {t : C}

/-- For a subring `D` and an element `t` of a commutative ring with a topology, `HasTateBasis D t`
means that the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of
zero. -/
def HasTateBasis [TopologicalSpace C] (D : Subring C) (t : C) : Prop :=
  (𝓝 (0 : C)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (scaled D t n : Set C)

/-- If the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero,
then each of them is a neighbourhood of zero. -/
theorem HasTateBasis.scaled_mem [TopologicalSpace C] (hB : HasTateBasis D t) (n : ℕ) :
    (scaled D t n : Set C) ∈ 𝓝 (0 : C) := hB.mem_of_mem trivial

/-- If the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero in
a topological ring, then each of them is open. -/
theorem HasTateBasis.isOpen_scaled [TopologicalSpace C] [IsTopologicalRing C]
    (hB : HasTateBasis D t) (n : ℕ) :
    IsOpen (scaled D t n : Set C) :=
  AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (hB.scaled_mem n)

/-- The subgroup `t ^ 0 * D` is the subring `D`, as a set. -/
theorem scaled_zero : (scaled D t 0 : Set C) = D := by
  ext x
  simp [mem_scaled]

/-- If the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero in
a topological ring, then the subring `D` is open. -/
theorem HasTateBasis.isOpen [TopologicalSpace C] [IsTopologicalRing C] (hB : HasTateBasis D t) :
    IsOpen (D : Set C) := by
  rw [← scaled_zero (t := t)]
  exact hB.isOpen_scaled 0

/-- If the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero
and `t ∈ D`, then `t` is topologically nilpotent. -/
theorem HasTateBasis.nilpotent [TopologicalSpace C] (hB : HasTateBasis D t) (ht : t ∈ D) :
    IsTopologicallyNilpotent t := by
  rw [IsTopologicallyNilpotent, hB.tendsto_right_iff]
  intro n _
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  exact scaled_anti ht hm ⟨1, D.one_mem, by simp⟩

/-- For a subring `D` containing `t`, the subring of the elements `a` for which there is a natural
number `m` with `t ^ m * a ^ n ∈ D` for every natural number `n`. -/
def boundedPowers (_ : t ∈ D) : Subring C where
  carrier := {a | ∃ m : ℕ, ∀ n : ℕ, t ^ m * a ^ n ∈ D}
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun n ↦ ?_⟩
    have : t ^ (k + l) * (a * b) ^ n = (t ^ k * a ^ n) * (t ^ l * b ^ n) := by ring
    rw [this]
    exact D.mul_mem (hk n) (hl n)
  one_mem' := ⟨0, fun n ↦ by simp [D.one_mem]⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, fun n ↦ ?_⟩
    rw [add_pow, Finset.mul_sum]
    refine D.sum_mem fun i _ ↦ ?_
    have : t ^ (k + l) * (a ^ i * b ^ (n - i) * (n.choose i)) =
        (t ^ k * a ^ i) * (t ^ l * b ^ (n - i)) * (n.choose i) := by ring
    rw [this]
    exact D.mul_mem (D.mul_mem (hk _) (hl _)) (natCast_mem D _)
  zero_mem' := by
    refine ⟨0, fun n ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [D.one_mem]
    · simp [zero_pow hn.ne', D.zero_mem]
  neg_mem' := by
    rintro a ⟨k, hk⟩
    refine ⟨k, fun n ↦ ?_⟩
    rw [neg_pow, mul_left_comm]
    exact D.mul_mem (D.pow_mem (D.neg_mem D.one_mem) _) (hk n)

/-- For `t ∈ D`, an element `a` belongs to `boundedPowers` if and only if there is a natural number
`m` with `t ^ m * a ^ n ∈ D` for every natural number `n`. -/
theorem mem_boundedPowers {ht : t ∈ D} {a : C} :
    a ∈ boundedPowers ht ↔ ∃ m : ℕ, ∀ n : ℕ, t ^ m * a ^ n ∈ D := Iff.rfl

/-- Let `p > 1` be a natural number, and let `IsPerfectTate p D t` hold. If `a` belongs to
`boundedPowers`, then `t * a ∈ D`. -/
theorem IsPerfectTate.mul_mem_of_boundedPowers {p : ℕ} (hp : 1 < p) (H : IsPerfectTate p D t)
    {a : C} (ha : a ∈ boundedPowers H.t_mem) : t * a ∈ D := by
  obtain ⟨m, hm⟩ := ha
  exact mul_mem_of_forall_pow hp H.root H.t_mem hm

/-- If `IsPerfectTate p D t` holds and `a` is integral over `D`, then there is a natural number `m`
with `t ^ m * a ^ n ∈ D` for every natural number `n`; that is, `a` belongs to `boundedPowers`. -/
theorem integral_le_boundedPowers {p : ℕ} (H : IsPerfectTate p D t) {a : C}
    (ha : IsIntegral D a) : a ∈ boundedPowers H.t_mem :=
  exists_pow_mul_mem_of_isIntegral H.t_mem H.bounded ha

end TateBasis

section Pair
open MathlibExt.RingTheory.CompleteHuberPairModels CategoryTheory
variable {C : Type} [CommRing C]

/-- Let the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero
in a commutative ring with a topology. A subset `S` is bounded, in the sense of `IsBoundedSet`, if
and only if there is a natural number `m` with `t ^ m * s ∈ D` for every `s ∈ S`. -/
theorem HasTateBasis.isBoundedSet_iff [TopologicalSpace C] {D : Subring C} {t : C}
    (hB : HasTateBasis D t) (S : Set C) :
    IsBoundedSet C S ↔ ∃ m : ℕ, ∀ s ∈ S, t ^ m * s ∈ D := by
  constructor
  · intro h
    obtain ⟨V, hV, hVS⟩ := h D (by simpa [scaled_zero] using hB.scaled_mem 0)
    obtain ⟨m, -, hm⟩ := hB.mem_iff.1 hV
    exact ⟨m, fun s hs ↦ hVS _ (hm ⟨1, D.one_mem, by simp⟩) s hs⟩
  · rintro ⟨m, hm⟩ U hU
    obtain ⟨n, -, hn⟩ := hB.mem_iff.1 hU
    refine ⟨scaled D t (n + m), hB.scaled_mem _, ?_⟩
    rintro _ ⟨d, hd, rfl⟩ s hs
    exact hn ⟨d * (t ^ m * s), D.mul_mem hd (hm s hs), by simp [pow_add]; ring⟩

/-- Let the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero
in a commutative ring with a topology, and let `t ∈ D`. An element `a` belongs to `boundedPowers` if
and only if it is power-bounded, in the sense of `IsPowerBounded`. -/
theorem HasTateBasis.isPowerBounded_iff [TopologicalSpace C] {D : Subring C} {t : C}
    (hB : HasTateBasis D t) (ht : t ∈ D) (a : C) :
    a ∈ boundedPowers ht ↔ IsPowerBounded C a := by
  change _ ↔ IsBoundedSet C (Set.range fun n : ℕ ↦ a ^ n)
  rw [hB.isBoundedSet_iff, mem_boundedPowers]
  simp

/-- The subring of the elements of `C` which are integral over the subring `D`. -/
def integralSubring (D : Subring C) : Subring C := (integralClosure D C).toSubring

/-- A subring `D` is contained in the subring of the elements integral over `D`. -/
theorem le_integralSubring (D : Subring C) : D ≤ integralSubring D := fun a ha ↦
  isIntegral_algebraMap (R := D) (x := ⟨a, ha⟩)

/-- If the subgroups `t ^ n * D`, for natural numbers `n`, form a basis of neighbourhoods of zero in
a topological ring, and `t ∈ D`, then the topology of `D` as a subspace is the adic topology of the
ideal of `D` generated by `t`. -/
theorem HasTateBasis.isAdic [TopologicalSpace C] [IsTopologicalRing C] {D : Subring C}
    {t : C} (hB : HasTateBasis D t) (ht : t ∈ D) :
    IsAdic (Ideal.span {(⟨t, ht⟩ : D)}) := by
  have hJ : ∀ n : ℕ, ((Ideal.span {(⟨t, ht⟩ : D)} ^ n : Ideal D) : Set D) =
      Subtype.val ⁻¹' (scaled D t n : Set C) := by
    intro n
    ext d
    rw [Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨d', rfl⟩
      exact ⟨d', d'.2, by simp⟩
    · rintro ⟨d', hd', h⟩
      exact ⟨⟨d', hd'⟩, Subtype.ext (by simpa using h.symm)⟩
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hJ]
    exact (hB.isOpen_scaled n).preimage continuous_subtype_val
  · rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
    obtain ⟨U, hU, hUs⟩ := hs
    obtain ⟨n, -, hn⟩ := hB.mem_iff.1 hU
    exact ⟨n, by rw [hJ]; exact (Set.preimage_mono hn).trans hUs⟩

/-- For `t ∈ D`, the pair of definition formed by the subring `D` and its ideal generated by `t`,
when the subgroups `t ^ n * D` form a basis of neighbourhoods of zero in a topological ring. -/
def HasTateBasis.pairOfDefinition [TopologicalSpace C] [IsTopologicalRing C] {D : Subring C}
    {t : C} (hB : HasTateBasis D t) (ht : t ∈ D) : PairOfDefinition C where
  ring := D
  open_ring := hB.isOpen
  ideal := Ideal.span {⟨t, ht⟩}
  finite := ⟨{⟨t, ht⟩}, by simp⟩
  adic := by
    have h := hB.isAdic ht
    exact h

variable {p : ℕ} [hp : Fact p.Prime]

/-- Let `p` be a prime and let `IsPerfectTate p D t` hold. Every element of `boundedPowers` is the
`p`-th power of an element of `boundedPowers`. -/
theorem IsPerfectTate.exists_root_boundedPowers {D : Subring C} {t : C} (H : IsPerfectTate p D t)
    {a : C} (ha : a ∈ boundedPowers H.t_mem) : ∃ b ∈ boundedPowers H.t_mem, b ^ p = a := by
  obtain ⟨b, hb⟩ := H.perfect.2 a
  obtain ⟨m, hm⟩ := ha
  refine ⟨b, ⟨m, fun n ↦ H.root _ ?_⟩, hb⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_prime hp.out).symm⟩
  have hb' : b ^ p = a := hb
  have h1 : (t ^ m * b ^ n) ^ p = (t ^ m) ^ q * (t ^ m * a ^ n) := by
    rw [← hb', mul_pow, ← pow_mul b, mul_comm n p, pow_mul b, ← mul_assoc, ← pow_succ, ← hq]
  rw [h1]
  exact D.mul_mem (D.pow_mem (D.pow_mem H.t_mem _) _) (hm n)

omit hp in
private theorem isTopologicallyNilpotent_natCast [TopologicalSpace C] (h : (p : C) = 0) :
    IsTopologicallyNilpotent (p : C) := by
  rw [h]
  exact IsTopologicallyNilpotent.zero

omit hp in
/-- If the natural number `p` is zero in a commutative ring, then every element of a subring divides
`p` in that subring. -/
theorem dvd_natCast_of_eq_zero (S : Subring C) (h : (p : C) = 0) (a : S) : a ∣ (p : S) := by
  have h' : (p : S) = 0 := Subtype.ext (by simpa using h)
  rw [h']
  exact dvd_zero _

omit hp in
/-- Let `S` be a subring of a commutative ring in which every element of `S` is the `p`-th power of
an element of `S`, for a natural number `p`. Then every element of the quotient of `S` by an ideal
is a `p`-th power in this quotient. -/
theorem surjective_pow_quotient (S : Subring C) (I : Ideal S)
    (h : ∀ a ∈ S, ∃ b ∈ S, b ^ p = a) : Function.Surjective fun a : S ⧸ I ↦ a ^ p := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb, hba⟩ := h a a.2
  refine ⟨Ideal.Quotient.mk _ ⟨b, hb⟩, ?_⟩
  simp only
  rw [← map_pow]
  congr 1
  exact Subtype.ext hba

variable
  [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C] [CompleteSpace C] [T2Space C]
  [Nontrivial C] {D : Subring C} {t : C}

omit [Nontrivial C] in
/-- Let `p` be a prime. The complete uniform Tate Huber pair with ring `C` attached to a perfect
Tate ring `IsPerfectTate p D t` on a complete Hausdorff topological ring `C` in which the subgroups
`t ^ n * D` form a basis of neighbourhoods of zero. Its ring of definition is `D`, its power-bounded
subring is `boundedPowers`, and its plus ring is the integral closure of `D` in `C`. -/
def mkHuberPair (H : IsPerfectTate p D t) (hB : HasTateBasis D t) : HuberPair where
  ring := CommRingCat.of C
  uniformSpace := inferInstanceAs (UniformSpace C)
  uniformAdd := inferInstanceAs (IsUniformAddGroup C)
  topologicalRing := inferInstanceAs (IsTopologicalRing C)
  complete := inferInstanceAs (CompleteSpace C)
  hausdorff := inferInstanceAs (T2Space C)
  definition := hB.pairOfDefinition H.t_mem
  powerbounded := boundedPowers H.t_mem
  powerbounded_mem a := hB.isPowerBounded_iff H.t_mem a
  uniform := (hB.isBoundedSet_iff _).2
    ⟨1, fun a ha ↦ by rw [pow_one]; exact H.mul_mem_of_boundedPowers hp.out.one_lt ha⟩
  plus := integralSubring D
  plus_open := by
    refine AddSubgroup.isOpen_of_mem_nhds (integralSubring D).toAddSubgroup (g := (0 : C)) ?_
    exact Filter.mem_of_superset (by simpa [scaled_zero] using hB.scaled_mem 0)
      (le_integralSubring D)
  plus_integral := inferInstanceAs (IsIntegrallyClosedIn (integralClosure D C) C)
  plus_bound a ha := integral_le_boundedPowers H ha
  parameter := H.t_unit.unit
  parameter_nilpotent := hB.nilpotent H.t_mem

/-- Let `p` be a prime. The affinoid perfectoid pair of characteristic `p` with underlying Huber
pair `mkHuberPair H hB`, when the complete ring `C` is nonzero. -/
def mkPair (H : IsPerfectTate p D t) (hB : HasTateBasis D t) : CharPPerfectoidPair p where
  toHuberPair := mkHuberPair H hB
  p_nilpotent := by
    change IsTopologicallyNilpotent ((p : ℕ) : C)
    exact isTopologicallyNilpotent_natCast H.char
  pseudoUniformizer := H.t_unit.unit
  pseudoUniformizer_bound := integral_le_boundedPowers H (le_integralSubring D H.t_mem)
  pseudoUniformizer_nilpotent := hB.nilpotent H.t_mem
  pseudoUniformizer_divides := dvd_natCast_of_eq_zero (boundedPowers H.t_mem) H.char _
  frobenius_surjective := surjective_pow_quotient (boundedPowers H.t_mem) _
    fun _ ha ↦ H.exists_root_boundedPowers ha
  characteristic :=
    have h : CharP C p := (CharP.charP_iff_prime_eq_zero hp.out).2 H.char
    h

end Pair

/-! ### The completion of a perfect Tate ring -/

section Completion
variable {p : ℕ} [hp : Fact p.Prime] {A : Type u} [CommRing A] {D : Subring A} {t : A}
  (H : IsPerfectTate p D t)

/-- The ring homomorphism from the ring of a perfect Tate ring `IsPerfectTate p D t` to its
completion for the topology with the subgroups `t ^ n * D` as a basis of neighbourhoods of zero. -/
def toCompletion : A →+* Completion (TateRing H) :=
  (Completion.coeRingHom : TateRing H →+* Completion (TateRing H))

/-- For a perfect Tate ring `IsPerfectTate p D t`, the closure of the image of `D` in the
completion. -/
def hatSubring : Subring (Completion (TateRing H)) :=
  (D.map (toCompletion H)).topologicalClosure

omit hp in
/-- For a perfect Tate ring `IsPerfectTate p D t`, the underlying set of `hatSubring` is the closure
of the image of `D` in the completion. -/
theorem coe_hatSubring : (hatSubring H : Set (Completion (TateRing H))) =
    closure (toCompletion H '' (D : Set A)) := rfl

omit hp in
/-- For a perfect Tate ring `IsPerfectTate p D t`, the image in the completion of an element of `D`
lies in the closure of the image of `D`. -/
theorem toCompletion_mem_hatSubring {a : A} (ha : a ∈ D) : toCompletion H a ∈ hatSubring H :=
  Subring.le_topologicalClosure _ ⟨a, ha, rfl⟩

/-- The subring `D`, in the ring with its Tate topology. -/
private def tateSubring : Subring (TateRing H) := D

omit hp in
private theorem hasTateBasis_tateSubring : HasTateBasis (tateSubring H) (show TateRing H from t) :=
  hasBasis_nhds_zero_tateRing H

omit hp in
private theorem isClosed_scaled_tateRing (n : ℕ) :
    IsClosed (X := TateRing H) (scaled D t n : Set A) :=
  AddSubgroup.isClosed_of_isOpen (scaled (tateSubring H) (show TateRing H from t) n)
    ((hasTateBasis_tateSubring H).isOpen_scaled n)

omit hp in
/-- Let `IsPerfectTate p D t` hold, let `D'` be the closure of the image of `D` in the completion,
and let `t'` be the image of `t`. Then `t' ^ n * D'` is the closure of the image of `t ^ n * D`, for
every natural number `n`. -/
theorem coe_scaled_hatSubring (n : ℕ) :
    (scaled (hatSubring H) (toCompletion H t) n : Set (Completion (TateRing H))) =
      closure (toCompletion H '' (scaled D t n : Set A)) := by
  obtain ⟨τ, hτ⟩ := (H.t_unit.map (toCompletion H)).pow n
  have h1 : ∀ S : Set (Completion (TateRing H)),
      Homeomorph.smul τ '' S = (fun x ↦ toCompletion H t ^ n * x) '' S := by
    intro S
    ext x
    simp [Units.smul_def, hτ]
  have h2 : (scaled (hatSubring H) (toCompletion H t) n : Set (Completion (TateRing H))) =
      (fun x ↦ toCompletion H t ^ n * x) '' (hatSubring H : Set (Completion (TateRing H))) := rfl
  have h3 : toCompletion H '' (scaled D t n : Set A) =
      (fun x ↦ toCompletion H t ^ n * x) '' (toCompletion H '' (D : Set A)) := by
    rw [Set.image_image]
    ext x
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact ⟨d, hd, by simp⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨t ^ n * d, ⟨d, hd, rfl⟩, by simp⟩
  rw [h2, h3, ← h1, ← h1, coe_hatSubring, Homeomorph.image_closure]

omit hp in
/-- Let `IsPerfectTate p D t` hold, let `D'` be the closure of the image of `D` in the completion,
and let `t'` be the image of `t`. Then the subgroups `t' ^ n * D'`, for natural numbers `n`, form a
basis of neighbourhoods of zero in the completion. -/
theorem hasTateBasis_hatSubring : HasTateBasis (hatSubring H) (toCompletion H t) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨V, ⟨hV, hVc⟩, hVs⟩ := (closed_nhds_basis (0 : Completion (TateRing H))).mem_iff.1 hs
    have h1 : (toCompletion H) ⁻¹' V ∈ 𝓝 (0 : TateRing H) := by
      have h2 : Filter.Tendsto (Completion.coeRingHom : TateRing H → Completion (TateRing H))
          (𝓝 0) (𝓝 0) := by
        have := (Completion.continuous_coeRingHom (α := TateRing H)).tendsto 0
        rwa [map_zero] at this
      exact h2 hV
    obtain ⟨n, -, hn⟩ := (hasBasis_nhds_zero_tateRing H).mem_iff.1 h1
    refine ⟨n, trivial, ?_⟩
    rw [coe_scaled_hatSubring]
    exact (closure_minimal (Set.image_subset_iff.2 hn) hVc).trans hVs
  · rintro ⟨n, -, hn⟩
    refine Filter.mem_of_superset ?_ hn
    rw [coe_scaled_hatSubring]
    have h1 := (Completion.isDenseInducing_coe (α := TateRing H)).closure_image_mem_nhds
      ((hasBasis_nhds_zero_tateRing H).mem_of_mem (i := n) trivial)
    rwa [Completion.coe_zero] at h1

omit hp in
/-- Let `IsPerfectTate p D t` hold, let `D'` be the closure of the image of `D` in the completion,
and let `t'` be the image of `t`. If the image of `a : A` belongs to `t' ^ n * D'`, then `a` belongs
to `t ^ n * D`. -/
theorem mem_scaled_of_toCompletion {n : ℕ} {a : A}
    (ha : toCompletion H a ∈ scaled (hatSubring H) (toCompletion H t) n) : a ∈ scaled D t n := by
  have h1 : toCompletion H a ∈ closure (toCompletion H '' (scaled D t n : Set A)) := by
    rw [← coe_scaled_hatSubring]; exact ha
  have h2 := (Completion.isDenseInducing_coe
    (α := TateRing H)).isInducing.closure_eq_preimage_closure_image (scaled D t n : Set A)
  rw [(isClosed_scaled_tateRing H n).closure_eq] at h2
  exact h2.ge h1

/-- Let `p` be a prime, and let `IsPerfectTate p D t` hold. The completion of the ring for the
topology defined by the subgroups `t ^ n * D` has a continuous ring endomorphism `ψ` which satisfies
`ψ (x ^ p) = x` and `ψ x ^ p = x` for every `x` and maps the closure of the image of `D` into
itself. -/
theorem exists_frobeniusInv_completion :
    ∃ ψ : Completion (TateRing H) →+* Completion (TateRing H), Continuous ψ ∧
      (∀ x, ψ (x ^ p) = x) ∧ (∀ x, ψ x ^ p = x) ∧ ∀ x ∈ hatSubring H, ψ x ∈ hatSubring H := by
  let ψ₀ : TateRing H →+* TateRing H := frobeniusInv H.char H.perfect
  have hψ₀ : Continuous ψ₀ := by
    refine continuous_of_continuousAt_zero ψ₀ ?_
    rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_tateRing H).tendsto_iff
      (hasBasis_nhds_zero_tateRing H)]
    intro n _
    refine ⟨n * p, trivial, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    refine ⟨frobeniusInv H.char H.perfect d, H.root _ (by rw [frobeniusInv_pow]; exact hd), ?_⟩
    apply H.perfect.1
    change (t ^ n * frobeniusInv H.char H.perfect d) ^ p =
      (frobeniusInv H.char H.perfect (t ^ (n * p) * d)) ^ p
    rw [mul_pow, frobeniusInv_pow, frobeniusInv_pow, pow_mul]
  let ψ := Completion.mapRingHom ψ₀ hψ₀
  have hψ : Continuous ψ := Completion.continuous_map
  have hψc : ∀ a : TateRing H, ψ (a : Completion (TateRing H)) = (ψ₀ a : TateRing H) := fun a ↦
    Completion.mapRingHom_coe hψ₀ a
  refine ⟨ψ, hψ, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · refine Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id) fun a ↦ ?_
    have h1 : ((a : Completion (TateRing H)) ^ p) = ((a ^ p : TateRing H) : Completion _) :=
      (map_pow (Completion.coeRingHom : TateRing H →+* Completion (TateRing H)) a p).symm
    rw [h1, hψc]
    exact congrArg _ (frobeniusInv_of_pow H.char H.perfect a)
  · refine Completion.induction_on x (isClosed_eq (by fun_prop) continuous_id) fun a ↦ ?_
    rw [hψc]
    have h1 : ((ψ₀ a : TateRing H) : Completion (TateRing H)) ^ p =
        ((ψ₀ a ^ p : TateRing H) : Completion _) :=
      (map_pow (Completion.coeRingHom : TateRing H →+* Completion (TateRing H)) (ψ₀ a) p).symm
    rw [h1]
    exact congrArg _ (frobeniusInv_pow H.char H.perfect a)
  · have h1 : x ∈ closure (toCompletion H '' (D : Set A)) := hx
    refine map_mem_closure hψ h1 ?_
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨frobeniusInv H.char H.perfect d, H.root _ (by rw [frobeniusInv_pow]; exact hd),
      (hψc d).symm⟩

/-- Let `p` be a prime. If `IsPerfectTate p D t` holds, then it also holds for the closure of the
image of `D` in the completion for the topology defined by the subgroups `t ^ n * D`, and the image
of `t`. -/
theorem isPerfectTate_hatSubring : IsPerfectTate p (hatSubring H) (toCompletion H t) := by
  obtain ⟨ψ, -, hψ₁, hψ₂, hψ₃⟩ := exists_frobeniusInv_completion H
  have ht : toCompletion H t ∈ hatSubring H := toCompletion_mem_hatSubring H H.t_mem
  refine ⟨?_, ⟨fun x y hxy ↦ ?_, fun x ↦ ⟨ψ x, hψ₂ x⟩⟩, fun a ha ↦ ?_, ht,
    H.t_unit.map _, fun c ↦ ?_⟩
  · rw [← map_natCast (toCompletion H), H.char, map_zero]
  · rw [← hψ₁ x, ← hψ₁ y]
    exact congrArg ψ hxy
  · rw [← hψ₁ a]
    exact hψ₃ _ ha
  · have h1 : Filter.Tendsto (fun m : ℕ ↦ toCompletion H t ^ m * c) Filter.atTop (𝓝 0) := by
      have := ((hasTateBasis_hatSubring H).nilpotent ht).mul_const c
      rwa [zero_mul] at this
    have h2 : (hatSubring H : Set (Completion (TateRing H))) ∈ 𝓝 0 := by
      simpa [scaled_zero] using (hasTateBasis_hatSubring H).scaled_mem 0
    exact (h1.eventually h2).exists

omit hp in
/-- Let `IsPerfectTate p D t` hold. If `1` is not of the form `t * d` with `d ∈ D`, then the
completion of the ring for the topology defined by the subgroups `t ^ n * D` is nonzero. -/
theorem nontrivial_completion (hne : (1 : A) ∉ scaled D t 1) :
    Nontrivial (Completion (TateRing H)) := by
  refine ⟨⟨0, 1, fun h ↦ hne (mem_scaled_of_toCompletion H ?_)⟩⟩
  rw [map_one, ← h]
  exact AddSubgroup.zero_mem _

end Completion

section CompletedPair
open MathlibExt.RingTheory.CompleteHuberPairModels
variable {p : ℕ} [hp : Fact p.Prime]

/-- Let `S` be a commutative topological ring with a subring `D` and an element `t` such that the
subgroup `t ^ n * D` is a neighbourhood of zero for every natural number `n`. Let `Q` be a complete
uniform Tate Huber pair, and let `f` be a ring homomorphism from `S` to the ring of `Q` which maps
`D` into the plus ring and `t` to a topologically nilpotent element. Then `f` is continuous. -/
theorem continuous_of_scaled {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    {D : Subring S} {t : S} (hS : ∀ n, (scaled D t n : Set S) ∈ 𝓝 0) (Q : HuberPair)
    (f : S →+* Q.ring) (hD : ∀ d ∈ D, f d ∈ Q.plus) (ht : IsTopologicallyNilpotent (f t)) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := Q.uniform U hU
  obtain ⟨n, hn⟩ := (Filter.Tendsto.eventually ht hV).exists
  have h1 : (scaled D t n : Set S) ⊆ f ⁻¹' U := by
    rintro _ ⟨d, hd, rfl⟩
    have h1 := hVU _ hn (f d) (Q.plus_bound (hD d hd))
    simpa using h1
  exact Filter.mem_map.2 (Filter.mem_of_superset (hS n) h1)

variable {A : Type} [CommRing A] {D : Subring A} {t : A} (H : IsPerfectTate p D t)
  (hne : (1 : A) ∉ scaled D t 1)

/-- Let `p` be a prime. The affinoid perfectoid pair of characteristic `p` obtained by completing a
perfect Tate ring `IsPerfectTate p D t` in which `1` is not of the form `t * d` with `d ∈ D`. Its
plus ring is the integral closure of the closure of the image of `D`. -/
def completedPair : CharPPerfectoidPair p :=
  haveI := nontrivial_completion H hne
  mkPair (isPerfectTate_hatSubring H) (hasTateBasis_hatSubring H)

/-- The ring homomorphism from the ring of a perfect Tate ring `IsPerfectTate p D t`, in which `1`
is not of the form `t * d` with `d ∈ D`, to the ring of its completed pair. -/
def toPair : A →+* (completedPair H hne).ring := toCompletion H

/-- Let `p` be a prime, and let `IsPerfectTate p D t` hold for a ring in which `1` is not of the
form `t * d` with `d ∈ D`. The image in the completed pair of an element of `D` lies in the plus
ring. -/
theorem toPair_mem_plus {a : A} (ha : a ∈ D) : toPair H hne a ∈ (completedPair H hne).plus :=
  le_integralSubring _ (toCompletion_mem_hatSubring H ha)

/-- Let `p` be a prime, and let `IsPerfectTate p D t` hold for a ring in which `1` is not of the
form `t * d` with `d ∈ D`. The image of `t` in the ring of the completed pair is topologically
nilpotent. -/
theorem isTopologicallyNilpotent_toPair : IsTopologicallyNilpotent (toPair H hne t) :=
  (hasTateBasis_hatSubring H).nilpotent (toCompletion_mem_hatSubring H H.t_mem)

omit hne in
private theorem exists_eq_of_toCompletion {a : A} {n : ℕ} {x : Completion (TateRing H)}
    (hx : x ∈ integralSubring (hatSubring H))
    (h : toCompletion H a = toCompletion H t ^ n * x) : ∃ d ∈ D, t ^ n * d = t * a := by
  have h1 : toCompletion H t * x ∈ hatSubring H :=
    (isPerfectTate_hatSubring H).mul_mem_of_boundedPowers hp.out.one_lt
      (integral_le_boundedPowers (isPerfectTate_hatSubring H) hx)
  have h2 : toCompletion H (t * a) ∈ scaled (hatSubring H) (toCompletion H t) n := by
    refine ⟨toCompletion H t * x, h1, ?_⟩
    change toCompletion H t ^ n * (toCompletion H t * x) = toCompletion H (t * a)
    rw [map_mul, h, mul_left_comm]
  exact mem_scaled_of_toCompletion H h2

/-- Let `p` be a prime, and let `IsPerfectTate p D t` hold for a ring in which `1` is not of the
form `t * d` with `d ∈ D`. If the image of an element `a` in the completed pair is the product of
the image of `t ^ n` and an element of the plus ring, then `t * a = t ^ n * d` for some `d ∈ D`. -/
theorem exists_eq_of_toPair {a : A} {n : ℕ} {x : (completedPair H hne).ring}
    (hx : x ∈ (completedPair H hne).plus) (h : toPair H hne a = toPair H hne t ^ n * x) :
    ∃ d ∈ D, t ^ n * d = t * a := exists_eq_of_toCompletion H hx h

/-- The plus ring of a complete uniform Tate Huber pair is closed. -/
theorem isClosed_plus (Q : HuberPair) : IsClosed (Q.plus : Set Q.ring) :=
  AddSubgroup.isClosed_of_isOpen Q.plus.toAddSubgroup Q.plus_open

omit hne hp in
/-- A bounded homomorphism from a perfect Tate ring to a Huber pair extends to its completion. -/
private theorem exists_completion_hom (Q : HuberPair) (f : A →+* Q.ring)
    (hD : ∀ d ∈ D, f d ∈ Q.plus) (ht : IsTopologicallyNilpotent (f t)) :
    ∃ F : Completion (TateRing H) →+* Q.ring, Continuous F ∧
      (∀ x ∈ integralSubring (hatSubring H), F x ∈ Q.plus) ∧
        ∀ a, F (toCompletion H a) = f a := by
  have hf : Continuous (X := TateRing H) f :=
    continuous_of_scaled (S := TateRing H) (D := tateSubring H) (t := (show TateRing H from t))
      (fun n ↦ (hasTateBasis_tateSubring H).scaled_mem n) Q f hD ht
  let F : Completion (TateRing H) →+* Q.ring :=
    Completion.extensionHom (α := TateRing H) (β := Q.ring) f hf
  have hFa : ∀ a : A, F (toCompletion H a) = f a := fun a ↦
    Completion.extensionHom_coe (α := TateRing H) (β := Q.ring) f hf a
  have hFc : Continuous F := Completion.continuous_extension
  have hFhat : ∀ x ∈ hatSubring H, F x ∈ Q.plus := by
    intro x hx
    have h1 : x ∈ closure (toCompletion H '' (D : Set A)) := hx
    have h2 := map_mem_closure (t := (Q.plus : Set Q.ring)) hFc h1 (by
      rintro _ ⟨d, hd, rfl⟩
      rw [hFa]
      exact hD d hd)
    rwa [(isClosed_plus Q).closure_eq] at h2
  refine ⟨F, hFc, fun x hx ↦ ?_, hFa⟩
  obtain ⟨P, hP, hPx⟩ := hx
  let g : hatSubring H →+* Q.plus :=
    (F.comp (hatSubring H).subtype).codRestrict Q.plus fun y ↦ hFhat y y.2
  have h3 : IsIntegral Q.plus (F x) := by
    refine ⟨P.map g, hP.map g, ?_⟩
    rw [Polynomial.eval₂_map]
    have h4 := congrArg F hPx
    rw [Polynomial.hom_eval₂, map_zero] at h4
    exact h4
  obtain ⟨y, hy⟩ := (isIntegrallyClosedIn_iff.1 Q.plus_integral).2 h3
  rw [← hy]
  exact y.2

/-- Let `p` be a prime, and let `IsPerfectTate p D t` hold for a ring `A` in which `1` is not of the
form `t * d` with `d ∈ D`. Every ring homomorphism from `A` to the ring of a complete uniform Tate
Huber pair which maps `D` into the plus ring and `t` to a topologically nilpotent element extends to
a morphism of Huber pairs from the completed pair. -/
theorem exists_ringMap_of_completedPair (Q : HuberPair) (f : A →+* Q.ring)
    (hD : ∀ d ∈ D, f d ∈ Q.plus) (ht : IsTopologicallyNilpotent (f t)) :
    ∃ F : RingMap (completedPair H hne).toHuberPair Q, ∀ a, F.hom (toPair H hne a) = f a := by
  obtain ⟨F, hFc, hFp, hFa⟩ := exists_completion_hom H Q f hD ht
  exact ⟨⟨F, hFc, hFp⟩, hFa⟩

end CompletedPair

end MathlibExt.AlgebraicGeometry.PerfectoidVDescent
