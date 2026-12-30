/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import MathlibExt.AlgebraicGeometry.HuberPairPointCriteria

/-!
# Huber pairs with a prescribed integral model

Let `p` be a prime and let `B` be a commutative ring with a compatible system of `p`-power roots
`t n` of a non-zero-divisor `t 0`, such that `B` is `t 0`-adically complete and `t n` divides every
element whose `p ^ n`-th power is divisible by `t 0`. Then `B[1 / t 0]` is a complete uniform Tate
ring whose power-bounded elements are the `x` with `t n * x ∈ B` for every `n`, and every subring of
`B` containing `t 0 * B` gives a plus subring.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidIntegralModels.Internal

open TopologicalSpace Filter MathlibExt.RingTheory.CompleteHuberPairModels
open scoped Topology Pointwise

/-- A ring complete for `root 0`, with `p`-power roots `root n` of it and a chosen subring. -/
structure IntegralModel (p : ℕ) (B : Type) [CommRing B] where
  /-- The system of roots of the uniformizer `root 0`. -/
  root : ℕ → B
  /-- Each `root n` is the `p`-th power of `root (n + 1)`. -/
  root_pow : ∀ n, root (n + 1) ^ p = root n
  /-- The uniformizer `root 0` is a non-zero-divisor. -/
  regular : ∀ b, root 0 * b = 0 → b = 0
  /-- The ring `B` is complete for the uniformizer. -/
  complete : IsAdicComplete (Ideal.span {root 0}) B
  /-- If `root 0` divides `b ^ p ^ n`, then `root n` divides `b`. -/
  dvd_of_pow : ∀ n b, root 0 ∣ b ^ p ^ n → root n ∣ b
  /-- The chosen subring. -/
  plus : Subring B
  /-- The chosen subring contains the multiples of the uniformizer. -/
  plus_mem : ∀ b, root 0 * b ∈ plus

namespace IntegralModel

variable {p : ℕ} {B : Type} [CommRing B] (M : IntegralModel p B)

private theorem root_add_pow (n m : ℕ) : M.root (n + m) ^ p ^ m = M.root n := by
  induction m with
  | zero => simp
  | succ m ih => rw [← add_assoc, pow_succ', pow_mul, M.root_pow, ih]

private theorem root_pow_pow (n : ℕ) : M.root n ^ p ^ n = M.root 0 := by
  simpa using M.root_add_pow 0 n

/-- The generic fibre of an integral model. -/
abbrev Generic : Type := Localization.Away (M.root 0)

/-- The inclusion of an integral model in its generic fibre. -/
abbrev incl : B →+* M.Generic := algebraMap B M.Generic

private theorem powers_le : Submonoid.powers (M.root 0) ≤ nonZeroDivisors B := by
  rw [Submonoid.powers_le, mem_nonZeroDivisors_iff_left]
  exact M.regular

/-- The map from an integral model to its generic fibre is injective. -/
theorem incl_injective : Function.Injective M.incl :=
  IsLocalization.injective _ M.powers_le

/-- The image in the generic fibre of the uniformizer, as a unit. -/
def unit : M.Genericˣ := (IsLocalization.Away.algebraMap_isUnit (S := M.Generic) (M.root 0)).unit

private theorem exists_eq_incl (x : M.Generic) :
    ∃ (n : ℕ) (b : B), M.incl (M.root 0) ^ n * x = M.incl b := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (M.root 0) x
  exact ⟨n, b, by rw [mul_comm]; exact hb⟩

/-- The multiples of a power of the uniformizer. -/
private def lattice (n : ℕ) : AddSubgroup M.Generic :=
  (Ideal.span {M.root 0 ^ n}).toAddSubgroup.map M.incl.toAddMonoidHom

private theorem mem_lattice_iff {n : ℕ} {x : M.Generic} :
    x ∈ M.lattice n ↔ ∃ b, x = M.incl (M.root 0 ^ n * b) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), rfl⟩

private theorem lattice_anti {m n : ℕ} (h : m ≤ n) : M.lattice n ≤ M.lattice m := by
  intro x hx
  obtain ⟨b, rfl⟩ := M.mem_lattice_iff.mp hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact M.mem_lattice_iff.mpr ⟨M.root 0 ^ k * b, by rw [pow_add, mul_assoc]⟩

private theorem basis : RingSubgroupsBasis M.lattice := by
  refine RingSubgroupsBasis.of_comm _ (fun i j ↦ ⟨max i j, le_inf (M.lattice_anti (le_max_left _ _))
    (M.lattice_anti (le_max_right _ _))⟩) (fun i ↦ ⟨i, ?_⟩) (fun x i ↦ ?_)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := M.mem_lattice_iff.mp hx
    obtain ⟨b, rfl⟩ := M.mem_lattice_iff.mp hy
    exact M.mem_lattice_iff.mpr ⟨a * (M.root 0 ^ i * b), by rw [← mul_assoc, map_mul _ _ (_ * _)]⟩
  · obtain ⟨n, b, hb⟩ := M.exists_eq_incl x
    refine ⟨i + n, fun y hy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := M.mem_lattice_iff.mp hy
    refine M.mem_lattice_iff.mpr ⟨b * a, ?_⟩
    calc x * M.incl (M.root 0 ^ (i + n) * a)
        = M.incl (M.root 0) ^ i * (M.incl (M.root 0) ^ n * x) * M.incl a := by
          simp only [map_mul, map_pow, pow_add]; ring
      _ = _ := by rw [hb]; simp only [map_mul, map_pow]; ring

/-- The topology on the generic fibre for which the multiples of the powers of the uniformizer are
a basis of neighbourhoods of zero. -/
@[instance_reducible] private def topology : TopologicalSpace M.Generic := M.basis.topology

private theorem isTopologicalRing : @IsTopologicalRing M.Generic M.topology _ :=
  M.basis.toRingFilterBasis.isTopologicalRing

private theorem hasBasis_nhds_zero :
    HasBasis (@nhds M.Generic M.topology 0) (fun _ ↦ True) fun n ↦ (M.lattice n : Set M.Generic) :=
  M.basis.hasBasis_nhds_zero

/-- The uniform structure on the generic fibre with the `root 0 ^ n * B` as a basis at `0`. -/
@[instance_reducible, no_expose] def uniformity : UniformSpace M.Generic :=
  letI := M.topology
  haveI := M.isTopologicalRing
  IsTopologicalAddGroup.rightUniformSpace M.Generic

attribute [local instance] uniformity

private instance instIsTopologicalRingGeneric : IsTopologicalRing M.Generic := M.isTopologicalRing

private instance instIsUniformAddGroupGeneric : IsUniformAddGroup M.Generic :=
  isUniformAddGroup_of_addCommGroup

private theorem lattice_isOpen (n : ℕ) : IsOpen (M.lattice n : Set M.Generic) :=
  (M.lattice n).isOpen_of_mem_nhds (g := 0) (M.hasBasis_nhds_zero.mem_of_mem trivial)

private theorem mem_lattice_zero_iff {x : M.Generic} : x ∈ M.lattice 0 ↔ ∃ b, x = M.incl b := by
  rw [M.mem_lattice_iff]
  simp

private instance instT2SpaceGeneric : T2Space M.Generic := by
  have := M.complete
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  by_contra! h
  obtain ⟨n, b, hb⟩ := M.exists_eq_incl x
  have hb0 : b = 0 := by
    refine IsHausdorff.haus (I := Ideal.span {M.root 0}) (M := B) inferInstance _ fun m ↦ ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    obtain ⟨c, hc⟩ := M.mem_lattice_iff.mp (h _ (M.hasBasis_nhds_zero.mem_of_mem (i := m) trivial))
    refine ⟨M.root 0 ^ n * c, M.incl_injective ?_⟩
    rw [← hb, hc]
    simp only [map_mul, map_pow]
    ring
  rw [hb0, map_zero] at hb
  exact hx (((M.unit.isUnit.pow n).mul_right_eq_zero).mp hb)

private instance instCompleteSpaceGeneric : CompleteSpace M.Generic := by
  have := M.complete
  have hbasis := M.hasBasis_nhds_zero
  have : (𝓝 (0 : M.Generic)).IsCountablyGenerated := hbasis.isCountablyGenerated
  have : (_root_.uniformity M.Generic).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_convergent_controlled_sequences
    (fun n ↦ {q : M.Generic × M.Generic | q.2 - q.1 ∈ M.lattice n}) (fun n ↦ ?_) fun u hu ↦ ?_
  · rw [uniformity_eq_comap_nhds_zero]
    exact ⟨_, hbasis.mem_of_mem (i := n) trivial, fun q hq ↦ hq⟩
  · have hb : ∀ n, ∃ b, u n - u 0 = M.incl b := fun n ↦
      M.mem_lattice_zero_iff.mp (hu 0 0 n le_rfl n.zero_le)
    choose b hb using hb
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {M.root 0}) (M := B) inferInstance
      (f := b) (by
        intro m n hmn
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton]
        obtain ⟨c, hc⟩ := M.mem_lattice_iff.mp (hu m n m hmn le_rfl)
        refine ⟨c, M.incl_injective ?_⟩
        rw [← hc, map_sub, ← hb, ← hb]
        ring)
    refine ⟨u 0 + M.incl L, ?_⟩
    rw [← tendsto_sub_nhds_zero_iff, hbasis.tendsto_right_iff]
    intro m _
    filter_upwards [eventually_ge_atTop m] with n hn
    have h1 := hL n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    refine M.lattice_anti hn (M.mem_lattice_iff.mpr ⟨c, ?_⟩)
    rw [← hc, map_sub, ← hb]
    ring

variable [hp : Fact p.Prime]

/-- The roots of the uniformizer are units in the generic fibre. -/
theorem isUnit_incl_root (n : ℕ) : IsUnit (M.incl (M.root n)) := by
  have h : IsUnit (M.incl (M.root n) ^ p ^ n) := by
    rw [← map_pow, M.root_pow_pow]
    exact M.unit.isUnit
  exact (isUnit_pow_iff (pow_ne_zero _ hp.out.ne_zero)).mp h

/-- The elements of the generic fibre whose products with all `root n` come from `B`. -/
def saturation : Subring M.Generic where
  carrier := {x | ∀ n, ∃ b, M.incl (M.root n) * x = M.incl b}
  mul_mem' := by
    intro x y hx hy n
    obtain ⟨b, hb⟩ := hx (n + 1)
    obtain ⟨c, hc⟩ := hy (n + 1)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    refine ⟨M.root (n + 1) ^ k * (b * c), ?_⟩
    have h : M.incl (M.root n) = M.incl (M.root (n + 1)) ^ (2 + k) := by
      rw [← hk, ← map_pow, M.root_pow]
    calc M.incl (M.root n) * (x * y)
        = M.incl (M.root (n + 1)) ^ k * ((M.incl (M.root (n + 1)) * x) *
            (M.incl (M.root (n + 1)) * y)) := by rw [h]; ring
      _ = _ := by rw [hb, hc]; simp only [map_mul, map_pow]
  one_mem' n := ⟨M.root n, by rw [mul_one]⟩
  add_mem' := by
    intro x y hx hy n
    obtain ⟨b, hb⟩ := hx n
    obtain ⟨c, hc⟩ := hy n
    exact ⟨b + c, by rw [mul_add, hb, hc, map_add]⟩
  zero_mem' n := ⟨0, by rw [mul_zero, map_zero]⟩
  neg_mem' := by
    intro x hx n
    obtain ⟨b, hb⟩ := hx n
    exact ⟨-b, by rw [mul_neg, hb, map_neg]⟩

private theorem mem_saturation_iff {x : M.Generic} :
    x ∈ M.saturation ↔ ∀ n, ∃ b, M.incl (M.root n) * x = M.incl b := Iff.rfl

/-- The elements of the integral model lie in the saturation. -/
theorem incl_mem_saturation (b : B) : M.incl b ∈ M.saturation :=
  fun n ↦ ⟨M.root n * b, by rw [map_mul]⟩

/-- An element whose powers have denominators bounded by a fixed power of the uniformizer lies in
the saturation. -/
private theorem mem_saturation_of_forall_pow {x : M.Generic} {m : ℕ}
    (h : ∀ n, ∃ b, M.incl (M.root 0) ^ m * x ^ n = M.incl b) : x ∈ M.saturation := by
  -- a fixed power of every root is enough
  have key : ∀ k, ∃ b, M.incl (M.root k) ^ m * x = M.incl b := by
    intro k
    have hk : M.incl (M.root 0) = M.incl (M.root k) ^ p ^ k := by rw [← map_pow, M.root_pow_pow]
    have hstep : ∀ e, m ≤ e → (∃ b, M.incl (M.root k) ^ (e + 1) * x = M.incl b) →
        ∃ b, M.incl (M.root k) ^ e * x = M.incl b := by
      rintro e he ⟨b, hb⟩
      obtain ⟨c, hc⟩ := h (p ^ k)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
      have hdvd : M.root 0 ∣ b ^ p ^ k := by
        refine ⟨M.root 0 ^ j * c, M.incl_injective ?_⟩
        rw [map_pow, ← hb, mul_pow, map_mul, map_mul, map_pow, ← hc, hk]
        ring
      obtain ⟨d, rfl⟩ := M.dvd_of_pow k b hdvd
      refine ⟨d, (M.isUnit_incl_root k).mul_left_cancel ?_⟩
      rw [← map_mul, ← hb]
      ring
    obtain ⟨n, b, hb⟩ := M.exists_eq_incl x
    have hstart : ∃ b, M.incl (M.root k) ^ (m + p ^ k * n) * x = M.incl b := by
      refine ⟨M.root k ^ m * b, ?_⟩
      rw [pow_add, pow_mul, ← hk, mul_assoc, hb, map_mul, map_pow]
    have hdesc : ∀ j, (∃ b, M.incl (M.root k) ^ (m + j) * x = M.incl b) →
        ∃ b, M.incl (M.root k) ^ m * x = M.incl b := by
      intro j
      induction j with
      | zero => exact fun h ↦ h
      | succ j ih => exact fun h ↦ ih (hstep (m + j) (Nat.le_add_right _ _) h)
    exact hdesc _ hstart
  intro n
  obtain ⟨b, hb⟩ := key (n + m)
  have hle : m ≤ p ^ m := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨M.root (n + m) ^ j * b, ?_⟩
  rw [← M.root_add_pow n m, hj, pow_add, map_mul, map_pow, map_pow, map_mul, map_pow, ← hb]
  ring

private theorem root_zero_mul_pow_of_mem_saturation {x : M.Generic} (hx : x ∈ M.saturation)
    (n : ℕ) : ∃ b, M.incl (M.root 0) * x ^ n = M.incl b :=
  M.saturation.pow_mem hx n 0

private theorem mem_saturation_iff_isPowerBounded {x : M.Generic} :
    x ∈ M.saturation ↔ IsPowerBounded M.Generic x := by
  constructor
  · intro hx U hU
    obtain ⟨n, -, hn⟩ := M.hasBasis_nhds_zero.mem_iff.mp hU
    refine ⟨M.lattice (n + 1), M.hasBasis_nhds_zero.mem_of_mem trivial, ?_⟩
    rintro v hv _ ⟨k, rfl⟩
    obtain ⟨b, rfl⟩ := M.mem_lattice_iff.mp hv
    obtain ⟨c, hc⟩ := M.root_zero_mul_pow_of_mem_saturation hx k
    refine hn (M.mem_lattice_iff.mpr ⟨b * c, ?_⟩)
    simp only [map_mul, map_pow, ← hc]
    ring
  · intro hx
    obtain ⟨V, hV, h⟩ := hx (M.lattice 0) (M.hasBasis_nhds_zero.mem_of_mem trivial)
    obtain ⟨m, -, hm⟩ := M.hasBasis_nhds_zero.mem_iff.mp hV
    refine M.mem_saturation_of_forall_pow (m := m) fun n ↦ ?_
    exact M.mem_lattice_zero_iff.mp (h _ (hm (M.mem_lattice_iff.mpr ⟨1, by
      rw [mul_one, map_pow]⟩)) _ ⟨n, rfl⟩)

private theorem isBoundedSet_saturation :
    IsBoundedSet M.Generic (M.saturation : Set M.Generic) := by
  intro U hU
  obtain ⟨n, -, hn⟩ := M.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨M.lattice (n + 1), M.hasBasis_nhds_zero.mem_of_mem trivial, ?_⟩
  intro v hv x hx
  obtain ⟨b, rfl⟩ := M.mem_lattice_iff.mp hv
  obtain ⟨c, hc⟩ := hx 0
  refine hn (M.mem_lattice_iff.mpr ⟨b * c, ?_⟩)
  simp only [map_mul, map_pow, ← hc]
  ring

/-- The plus subring of the generic fibre: the integral closure of the chosen subring. -/
def genericPlus : Subring M.Generic :=
  (integralClosure (M.plus.map M.incl) M.Generic).toSubring

omit hp in
private theorem mem_genericPlus_iff {x : M.Generic} :
    x ∈ M.genericPlus ↔ IsIntegral (M.plus.map M.incl) x := Iff.rfl

omit hp in
/-- The image of the chosen subring lies in the plus subring of the generic fibre. -/
theorem incl_mem_genericPlus {b : B} (hb : b ∈ M.plus) : M.incl b ∈ M.genericPlus :=
  isIntegral_algebraMap (R := M.plus.map M.incl) (x := ⟨M.incl b, b, hb, rfl⟩)

private theorem genericPlus_le_saturation : M.genericPlus ≤ M.saturation := by
  intro x hx
  obtain ⟨G, hG⟩ := IsIntegral.fg_adjoin_singleton (M.mem_genericPlus_iff.mp hx)
  choose n hn using M.exists_eq_incl
  have hG' : ∀ g ∈ G, ∃ b, M.incl (M.root 0) ^ G.sup n * g = M.incl b := by
    intro g hg
    obtain ⟨b, hb⟩ := hn g
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hg)
    exact ⟨M.root 0 ^ j * b, by rw [hj, pow_add, map_mul, map_pow, ← hb]; ring⟩
  suffices h : ∀ y ∈ Submodule.span (M.plus.map M.incl) (G : Set M.Generic),
      ∃ b, M.incl (M.root 0) ^ G.sup n * y = M.incl b by
    refine M.mem_saturation_of_forall_pow (m := G.sup n) fun k ↦ h _ ?_
    rw [hG]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) k
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact hG' y hy
  | zero => exact ⟨0, by rw [mul_zero, map_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := hz
    exact ⟨b + c, by rw [mul_add, hb, hc, map_add]⟩
  | smul a y _ hy =>
    obtain ⟨⟨_, a, _, rfl⟩, rfl⟩ : ∃ a' : M.plus.map M.incl, a' = a := ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, ?_⟩
    rw [Algebra.smul_def, mul_left_comm, hb, map_mul]
    rfl

omit hp in
private theorem lattice_one_le_genericPlus : M.lattice 1 ≤ M.genericPlus.toAddSubgroup := by
  intro x hx
  obtain ⟨b, rfl⟩ := M.mem_lattice_iff.mp hx
  rw [pow_one]
  exact M.incl_mem_genericPlus (M.plus_mem b)

omit hp in
/-- The uniformizer is topologically nilpotent in the generic fibre. -/
theorem isTopologicallyNilpotent_incl_root_zero :
    IsTopologicallyNilpotent (M.incl (M.root 0)) := by
  rw [IsTopologicallyNilpotent, M.hasBasis_nhds_zero.tendsto_right_iff]
  intro m _
  filter_upwards [eventually_ge_atTop m] with n hn
  exact M.lattice_anti hn (M.mem_lattice_iff.mpr ⟨1, by rw [mul_one, map_pow]⟩)

/-- The image of the integral model, as a pair of definition of the generic fibre. -/
def pairOfDefinition : PairOfDefinition M.Generic where
  ring := M.incl.range
  open_ring := by
    have : (M.incl.range : Set M.Generic) = M.lattice 0 := by
      ext x
      rw [SetLike.mem_coe, SetLike.mem_coe, M.mem_lattice_zero_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩
    rw [this]
    exact M.lattice_isOpen 0
  ideal := Ideal.span {⟨M.incl (M.root 0), M.root 0, rfl⟩}
  finite := ⟨{⟨M.incl (M.root 0), M.root 0, rfl⟩}, by simp⟩
  adic := by
    have hmem : ∀ (n : ℕ) (x : M.incl.range),
        x ∈ (Ideal.span {(⟨M.incl (M.root 0), M.root 0, rfl⟩ : M.incl.range)}) ^ n ↔
          (x : M.Generic) ∈ M.lattice n := by
      intro n x
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, M.mem_lattice_iff]
      constructor
      · rintro ⟨⟨_, b, rfl⟩, rfl⟩
        exact ⟨b, by rw [map_mul, map_pow]; rfl⟩
      · rintro ⟨b, hb⟩
        refine ⟨⟨M.incl b, b, rfl⟩, Subtype.ext ?_⟩
        rw [hb, map_mul, map_pow]
        rfl
    rw [isAdic_iff]
    constructor
    · intro n
      have : (((Ideal.span {(⟨M.incl (M.root 0), M.root 0, rfl⟩ : M.incl.range)}) ^ n :
          Ideal M.incl.range) : Set M.incl.range) = Subtype.val ⁻¹' (M.lattice n : Set M.Generic) :=
        Set.ext fun x ↦ hmem n x
      rw [this]
      exact (M.lattice_isOpen n).preimage continuous_subtype_val
    · intro s hs
      rw [nhds_subtype_eq_comap, mem_comap] at hs
      obtain ⟨U, hU, hUs⟩ := hs
      obtain ⟨n, -, hn⟩ := M.hasBasis_nhds_zero.mem_iff.mp (by simpa using hU)
      exact ⟨n, fun x hx ↦ hUs (hn ((hmem n x).mp hx))⟩

/-- The complete uniform Tate Huber pair attached to an integral model. -/
def huberPair : HuberPair where
  ring := CommRingCat.of M.Generic
  uniformSpace := M.uniformity
  uniformAdd := by exact inferInstanceAs (IsUniformAddGroup M.Generic)
  topologicalRing := by exact inferInstanceAs (IsTopologicalRing M.Generic)
  complete := by exact inferInstanceAs (CompleteSpace M.Generic)
  hausdorff := by exact inferInstanceAs (T2Space M.Generic)
  definition := M.pairOfDefinition
  powerbounded := M.saturation
  powerbounded_mem _ := by exact M.mem_saturation_iff_isPowerBounded
  uniform := by exact M.isBoundedSet_saturation
  plus := M.genericPlus
  plus_open := by
    exact AddSubgroup.isOpen_mono (H₁ := M.lattice 1) (H₂ := M.genericPlus.toAddSubgroup)
      M.lattice_one_le_genericPlus (M.lattice_isOpen 1)
  plus_integral := inferInstanceAs (IsIntegrallyClosedIn
    (integralClosure (M.plus.map M.incl) M.Generic) M.Generic)
  plus_bound := by exact M.genericPlus_le_saturation
  parameter := M.unit
  parameter_nilpotent := M.isTopologicallyNilpotent_incl_root_zero

end IntegralModel

end MathlibExt.AlgebraicGeometry.PerfectoidIntegralModels.Internal
