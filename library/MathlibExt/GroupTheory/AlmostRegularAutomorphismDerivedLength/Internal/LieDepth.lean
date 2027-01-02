/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Module.Basic
import MathlibExt.Algebra.Lie.RegularAutomorphism

/-!
# Depth of the derived series of finite Lie rings

Let `p` be prime. On a finite homocyclic Lie ring of exponent `p ^ b` with an automorphism
of period dividing `p ^ n` fixing at most `p ^ m` elements, the `m`-th derived term lies in
`p ^ e` times the ring when `e` is sufficiently large in terms of `p, n, m` and
`rate m * e ≤ b`. The zero ring is allowed as well.

`linearRate` gives this bound assuming the enlargement property `Expand`.
`compact_expansion` supplies that property. The solvability input for the limit Lie algebra
is Kreknin's theorem `LieAlgebra.derivedSeries_eq_bot_of_regular_automorphism`.
-/

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieLattice

variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [AddCommGroup L] [Module ℤ_[p] L]

/-- A submodule is pure when it contains every element whose `p`-multiple it contains. -/
def IsPure (D : Submodule ℤ_[p] L) : Prop := ∀ x : L, (p : ℤ_[p]) • x ∈ D → x ∈ D

section Derived

variable {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L]

/-- The `p`-isolator of a submodule: the elements with a `p`-power multiple in it. -/
def piso (N : Submodule ℤ_[p] L) : Submodule ℤ_[p] L where
  carrier := {x | ∃ j : ℕ, (p : ℤ_[p]) ^ j • x ∈ N}
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rw [smul_add, pow_add]
    exact N.add_mem (by rw [mul_comm, mul_smul]; exact N.smul_mem _ ha)
      (by rw [mul_smul]; exact N.smul_mem _ hb)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c x ⟨a, ha⟩
    exact ⟨a, by rw [smul_comm]; exact N.smul_mem _ ha⟩

lemma piso_pure (N : Submodule ℤ_[p] L) : IsPure (piso N) := fun x ⟨j, hj⟩ =>
  ⟨j + 1, by rwa [pow_succ, mul_smul]⟩

lemma le_piso (N : Submodule ℤ_[p] L) : N ≤ piso N := fun x hx => ⟨0, by simpa using hx⟩

end Derived

end MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieLattice

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth

open Submodule

variable {p : ℕ} [hp : Fact p.Prime]

-- The module is homocyclic of exponent `p ^ b`, or zero.
@[nolint docBlame]
public structure Uniform (p b : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X]
    [Module ℤ_[p] X] : Prop where
  killed : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0
  roots : ∀ a ≤ b, ∀ x : X, (p : ℤ_[p]) ^ a • x = 0 → ∃ y, x = (p : ℤ_[p]) ^ (b - a) • y

-- The submodule of multiples of `p ^ k`.
@[expose, nolint docBlame]
public noncomputable def depth (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X]
    [Module ℤ_[p] X] (k : ℕ) : Submodule ℤ_[p] X := LinearMap.range ((p : ℤ_[p]) ^ k • LinearMap.id)

variable {X : Type} [AddCommGroup X] [Module ℤ_[p] X] {a b : ℕ}

public lemma mem_depth {x : X} : x ∈ depth p X a ↔ ∃ y, x = (p : ℤ_[p]) ^ a • y := by
  simp only [depth, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply, eq_comm]

public lemma depth_anti (h : a ≤ b) : depth p X b ≤ depth p X a := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_depth.mp hx
  exact mem_depth.mpr ⟨(p : ℤ_[p]) ^ (b - a) • y,
    by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]⟩

public lemma Uniform.cancel (hu : Uniform p b X) {k : ℕ} (hak : a + k ≤ b) {x : X}
    (hx : (p : ℤ_[p]) ^ a • x ∈ depth p X (a + k)) : x ∈ depth p X k := by
  obtain ⟨y, hy⟩ := mem_depth.mp hx
  have hz : (p : ℤ_[p]) ^ a • (x - (p : ℤ_[p]) ^ k • y) = 0 := by
    rw [smul_sub, smul_smul, ← pow_add, hy, sub_self]
  have h := depth_anti (show k ≤ b - a by omega) (mem_depth.mpr (hu.roots a (by omega) _ hz))
  exact (sub_mem_iff_left _ (mem_depth.mpr ⟨y, rfl⟩)).mp h

variable {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L]

-- A Lie endomorphism of period dividing `p ^ n` with fixed kernel of cardinality at most
-- `p ^ m` (using `Nat.card`, which is zero on infinite types).
@[nolint docBlame]
public structure Small (p n m : ℕ) [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L]
    (φ : Module.End ℤ_[p] L) : Prop where
  lie : ∀ x y, φ ⁅x, y⁆ = ⁅φ x, φ y⁆
  period : φ ^ p ^ n = 1
  card : Nat.card (LinearMap.ker (φ - 1)) ≤ p ^ m

-- The dilation step for long finite Lie rings.
@[nolint docBlame]
public def Expand (p n m : ℕ) [Fact p.Prime] : Prop :=
  ∃ h₀ : ℕ, ∀ h ≥ h₀, ∀ {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L] [Finite L] [Nontrivial L],
    Uniform p h L → ∀ φ : Module.End ℤ_[p] L, Small p n m φ →
      ∃ N : Submodule ℤ_[p] L, depth p L 1 < N ∧ (∀ x ∈ N, φ x ∈ N) ∧
        ∀ x ∈ N, ∀ y ∈ N, ∃ z ∈ N, ⁅x, y⁆ = (p : ℤ_[p]) • z

-- Precision cost for the term of index `m`.
@[expose, nolint docBlame] public def rate : ℕ → ℕ
  | 0 => 1
  | m + 1 => 16 * (m + 2) * rate m + 1

private lemma rate_pos (m : ℕ) : 0 < rate m := by
  induction m with
  | zero => simp [rate]
  | succ m ih => rw [rate]; positivity

variable {n m t : ℕ} [Finite L] {φ : Module.End ℤ_[p] L}

section Count

variable [Finite X]

public lemma card_pow_of_killed (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0) :
    ∃ i, Nat.card X = p ^ i := by
  refine (IsPGroup.iff_card (G := Multiplicative X)).mp ?_
  refine isPGroup_iff_pow_pow_eq_one.mpr fun x => ⟨b, ?_⟩
  have h := hX x.toAdd
  rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h

public lemma killed_of_card (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0)
    (hc : Nat.card X ≤ p ^ m) (x : X) :
    (p : ℤ_[p]) ^ m • x = 0 := by
  obtain ⟨k, hk⟩ := card_pow_of_killed hX
  rw [hk, Nat.pow_le_pow_iff_right hp.out.one_lt] at hc
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.add_sub_cancel' hc, pow_add, mul_smul,
    smul_comm, ← hk]
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, card_nsmul_eq_zero, smul_zero]

public lemma index_range (f : Module.End ℤ_[p] X) :
    (LinearMap.range f).toAddSubgroup.index = Nat.card (LinearMap.ker f) := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (LinearMap.range f) from Nat.card_pos)
  rw [mul_comm, ← show Nat.card X = Nat.card (LinearMap.range f) *
    (LinearMap.range f).toAddSubgroup.index from (LinearMap.range f).card_eq_card_quotient_mul_card]
  exact (AddSubgroup.card_ker_mul_card_range f.toAddMonoidHom).symm

lemma index_pow (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0) (M : Submodule ℤ_[p] X) :
    ∃ i, M.toAddSubgroup.index = p ^ i := by
  have : Finite (X ⧸ M) := Finite.of_surjective _ M.mkQ_surjective
  refine card_pow_of_killed (X := X ⧸ M) (b := b) ?_
  intro x
  obtain ⟨x, rfl⟩ := M.mkQ_surjective x
  rw [← map_smul, hX, map_zero]

public lemma index_anti {M N : Submodule ℤ_[p] X} (h : M ≤ N) :
    N.toAddSubgroup.index ≤ M.toAddSubgroup.index :=
  Nat.le_of_dvd (AddSubgroup.index_pos (H := M.toAddSubgroup)) (AddSubgroup.index_dvd_of_le h)

public lemma card_ker_quotient (f : Module.End ℤ_[p] X) (I : Submodule ℤ_[p] X)
    (hf : I ≤ I.comap f) :
    Nat.card (LinearMap.ker (I.mapQ I f hf - 1)) =
      (LinearMap.range (f - 1) ⊔ I).toAddSubgroup.index := by
  let q := I.mkQ
  let g := I.mapQ I f hf - 1
  have : Finite (X ⧸ I) := Finite.of_surjective _ I.mkQ_surjective
  have hr : LinearMap.range g = (LinearMap.range (f - 1)).map q := by
    rw [← LinearMap.range_comp]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := I.mkQ_surjective y
      exact ⟨y, by simp [q, g, map_sub]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨q y, by simp [q, g, map_sub]⟩
  rw [← index_range, show I.mapQ I f hf - 1 = g from rfl, hr]
  have h := AddSubgroup.index_comap_of_surjective (f := q.toAddMonoidHom)
    ((LinearMap.range (f - 1)).map q).toAddSubgroup I.mkQ_surjective
  rw [← h]
  change ((Submodule.comap q ((LinearMap.range (f - 1)).map q)).toAddSubgroup.index) = _
  rw [comap_map_eq, show LinearMap.ker q = I from I.ker_mkQ]

omit [Finite X] in
public lemma pow_sub_one_mem {f : Module.End ℤ_[p] X} (hf : f ^ p ^ n = 1) (x : X) :
    ((f - 1) ^ p ^ n) x ∈ depth p X 1 := by
  have he : Commute (f - 1) 1 := Commute.one_right _
  obtain ⟨r, hr⟩ := he.exists_add_pow_prime_pow_eq hp.out n
  rw [sub_add_cancel, hf, one_pow] at hr
  have hg : (f - 1) ^ p ^ n = -(p : Module.End ℤ_[p] X) * (f - 1) * r := by
    rw [mul_one] at hr
    rw [neg_mul, neg_mul]
    rw [add_comm _ (1 : Module.End ℤ_[p] X), add_assoc] at hr
    exact eq_neg_of_add_eq_zero_left (add_left_cancel (hr.symm.trans (add_zero _).symm))
  rw [hg, neg_mul, neg_mul, mul_assoc, LinearMap.neg_apply,
    mul_apply_eq_comp, natCast_apply_eq_smul]
  exact mem_depth.mpr ⟨-((f - 1) * r) x, by rw [pow_one, smul_neg, Nat.cast_smul_eq_nsmul]⟩

omit [Finite X] in
private lemma move_kernel {f : Module.End ℤ_[p] X} (hf : f ^ p ^ n = 1)
    {M K : Submodule ℤ_[p] X} (hK : ∀ x ∈ K, f x ∈ K) (hKM : K ≤ M)
    (hcost : ∀ x, (f - 1) x ∈ M → (p : ℤ_[p]) ^ m • x ∈ M)
    (hd : ∀ x, (p : ℤ_[p]) ^ (a + m * p ^ n) • x ∈ M → x ∈ LinearMap.range (f - 1) ⊔ K)
    {x : X} (hx : (p : ℤ_[p]) ^ a • x ∈ M) : x ∈ K ⊔ depth p X 1 := by
  let T := f - 1
  have hT (k : ℕ) (z : X) (hz : z ∈ K) : (T ^ k) z ∈ K := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact K.sub_mem (hK _ ih) ih
  have step (k : ℕ) (hk : k ≤ p ^ n) :
      ∃ y, (p : ℤ_[p]) ^ (a + m * k) • y ∈ M ∧ x - (T ^ k) y ∈ K := by
    induction k with
    | zero => exact ⟨x, by simpa using hx, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hxy⟩ := ih (by omega)
      have hj : a + m * k ≤ a + m * p ^ n :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      have hyy := M.smul_mem ((p : ℤ_[p]) ^ (a + m * p ^ n - (a + m * k))) hy
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel hj] at hyy
      obtain ⟨_, ⟨z, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.mp (hd _ hyy)
      refine ⟨z, ?_, ?_⟩
      · have hz := hcost ((p : ℤ_[p]) ^ (a + m * k) • z) (by
          rw [map_smul]
          rw [smul_add] at hy
          exact (M.add_mem_iff_left (M.smul_mem _ (hKM hu))).mp hy)
        rw [smul_smul, ← pow_add, add_comm m, add_assoc, ← Nat.mul_succ] at hz
        exact hz
      · rw [pow_succ, mul_apply_eq_comp]
        rw [map_add, ← sub_sub] at hxy
        exact (sub_mem_iff_left _ (hT k _ hu)).mp hxy
  obtain ⟨y, -, hy⟩ := step _ le_rfl
  exact mem_sup.mpr ⟨_, hy, _, pow_sub_one_mem hf y, sub_add_cancel _ _⟩

/-- If `f` has at most `p ^ m` fixed points on a finite module `X` killed by a power of `p`,
then fixed points modulo an `f`-invariant submodule are killed by `p ^ m` in that quotient. -/
lemma cost {f : Module.End ℤ_[p] X} (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0)
    (hfix : Nat.card (LinearMap.ker (f - 1)) ≤ p ^ m) {K : Submodule ℤ_[p] X}
    (hK : ∀ x ∈ K, f x ∈ K) (x : X) (hx : (f - 1) x ∈ K) : (p : ℤ_[p]) ^ m • x ∈ K := by
  have : Finite (X ⧸ K) := Finite.of_surjective _ K.mkQ_surjective
  let T := K.mapQ K f (fun x hx => hK x hx) - 1
  have hc : Nat.card (LinearMap.ker T) ≤ p ^ m := by
    rw [show T = _ from rfl, card_ker_quotient]
    exact (index_anti le_sup_left).trans ((index_range _).le.trans hfix)
  have hz (y : LinearMap.ker T) : (p : ℤ_[p]) ^ b • y = 0 := by
    apply Subtype.ext
    change (p : ℤ_[p]) ^ b • y.val = 0
    obtain ⟨z, hz⟩ := K.mkQ_surjective y.val
    rw [← hz, ← map_smul, hX, map_zero]
  have hx' : K.mkQ x ∈ LinearMap.ker T := by
    change K.mkQ (f x) - K.mkQ x = 0
    rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero K).mpr hx
  have h0 := congrArg Subtype.val (killed_of_card hz hc ⟨_, hx'⟩)
  change (p : ℤ_[p]) ^ m • K.mkQ x = 0 at h0
  rw [← map_smul] at h0
  exact (Submodule.Quotient.mk_eq_zero K).mp h0

lemma index_drop (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0) {U V : Submodule ℤ_[p] X}
    (hu : U.toAddSubgroup.index ≤ p ^ (m + 1)) (huv : U < V) :
    V.toAddSubgroup.index ≤ p ^ m := by
  have h := lt_of_lt_of_le (AddSubgroup.index_strictAnti
    (show U.toAddSubgroup < V.toAddSubgroup from huv)) hu
  obtain ⟨k, hk⟩ := index_pow hX V
  rw [hk, Nat.pow_lt_pow_iff_right hp.out.one_lt] at h
  rw [hk, Nat.pow_le_pow_iff_right hp.out.one_lt]; omega

private lemma constant_interval (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0)
    (A : ℕ → Submodule ℤ_[p] X) (ha : Monotone A) {c d : ℕ}
    (hc : (A c).toAddSubgroup.index ≤ p ^ m) :
    ∃ i, c ≤ i ∧ i ≤ c + m * d ∧ A (i + d) ≤ A i := by
  induction m generalizing c with
  | zero =>
    refine ⟨c, le_rfl, by omega, ?_⟩
    by_contra hh
    have hl := AddSubgroup.index_strictAnti
      (show (A c).toAddSubgroup < (A (c+d)).toAddSubgroup from lt_of_le_not_ge (ha (by omega)) hh)
    have hq := AddSubgroup.index_pos (H := (A (c+d)).toAddSubgroup)
    rw [pow_zero] at hc; omega
  | succ m ih =>
    by_cases h : A (c + d) ≤ A c
    · exact ⟨c, le_rfl, by omega, h⟩
    obtain ⟨i, hi, hi', hi''⟩ :=
      ih (c := c + d) (index_drop hX hc (lt_of_le_not_ge (ha (by omega)) h))
    exact ⟨i, by omega, by rw [Nat.succ_mul]; omega, hi''⟩

omit [Finite X] in
private lemma truncated_uniform {h : ℕ} {K : Submodule ℤ_[p] X}
    (hk : ∀ x, (p : ℤ_[p]) ^ h • x ∈ K → x ∈ K ⊔ depth p X 1) :
    Uniform p h (X ⧸ (K ⊔ depth p X h)) := by
  let I := K ⊔ depth p X h
  have aux (r a : ℕ) (ha : a + r ≤ h) (x : X) (hx : (p : ℤ_[p]) ^ a • x ∈ K) :
      ∃ y, I.mkQ x = (p : ℤ_[p]) ^ r • y := by
    induction r generalizing x a with
    | zero => exact ⟨I.mkQ x, by simp⟩
    | succ r ih =>
      have h1 := K.smul_mem ((p : ℤ_[p]) ^ (h - a)) hx
      rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)] at h1
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp (hk _ h1)
      obtain ⟨v, rfl⟩ := mem_depth.mp hv
      rw [smul_add, smul_smul, ← pow_add] at hx
      obtain ⟨z, hz⟩ := ih (a + 1) (by omega) v ((K.add_mem_iff_right (K.smul_mem _ hu)).mp hx)
      have h0 : I.mkQ u = 0 := (Quotient.mk_eq_zero I).mpr (mem_sup_left hu)
      exact ⟨z, by rw [map_add, h0, zero_add, map_smul, hz, smul_smul, ← pow_add, add_comm]⟩
  refine ⟨fun x => ?_, fun a ha x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul]
    exact (Quotient.mk_eq_zero I).mpr (mem_sup_right (mem_depth.mpr ⟨x, rfl⟩))
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul] at hx
    obtain ⟨u, hu, v, hv, h1⟩ := mem_sup.mp ((Quotient.mk_eq_zero I).mp hx)
    obtain ⟨v, rfl⟩ := mem_depth.mp hv
    obtain ⟨y, hy⟩ := aux (h - a) a (by omega) (x - (p : ℤ_[p]) ^ (h - a) • v) (by
      rw [smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' ha, ← h1, add_sub_cancel_right]
      exact hu)
    refine ⟨y + I.mkQ v, ?_⟩
    rw [map_sub, map_smul] at hy
    rw [smul_add, ← hy, sub_add_cancel]

end Count

section Division

-- An alternating bracket satisfying the Leibniz identity.
@[nolint docBlame]
public structure Law (p : ℕ) [Fact p.Prime] (X : Type) [AddCommGroup X] [Module ℤ_[p] X] where
  op : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] X
  alt : ∀ x, op x x = 0
  jac : ∀ x y z, op x (op y z) = op (op x y) z + op y (op x z)

attribute [nolint docBlame] Law.op

-- The Lie ring defined by this bracket.
@[nolint docBlame]
public noncomputable abbrev Law.ring (B : Law p X) : LieRing X where
  bracket := fun x y => B.op x y
  add_lie x y z := by change B.op (x + y) z = _; rw [map_add]; rfl
  lie_add x y z := map_add (B.op x) y z
  lie_self := B.alt
  leibniz_lie := B.jac

-- The Lie algebra structure given by bilinearity of the bracket.
@[nolint docBlame]
public noncomputable abbrev Law.algebra (B : Law p X) : letI := B.ring; LieAlgebra ℤ_[p] X := by
  letI := B.ring
  exact { (inferInstance : Module ℤ_[p] X) with lie_smul := fun c x y => map_smul (B.op x) c y }

public lemma lift_divided {Y : Type} [AddCommGroup Y] [Module ℤ_[p] Y]
    (F : X →ₗ[ℤ_[p]] Y) (Z : X → X → X) (B : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] Y)
    (hF : LinearMap.ker F ≤ depth p X a) (hZ : ∀ x y, F (Z x y) = B x y)
    (ha : ∀ x, B x x = 0)
    (hj : ∀ x y z, Z x (Z y z) - (Z (Z x y) z + Z y (Z x z)) ∈ depth p X a) :
    ∃ D : Law p (X ⧸ depth p X a), ∀ x y,
      D.op ((depth p X a).mkQ x) ((depth p X a).mkQ y) = (depth p X a).mkQ (Z x y) := by
  let I := depth p X a
  have cancel {x y : X} (h : F x = F y) : I.mkQ x = I.mkQ y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Quotient.mk_eq_zero I).mpr (hF (by rw [LinearMap.mem_ker, map_sub, h, sub_self]))
  let b : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] X ⧸ I := LinearMap.mk₂ ℤ_[p] (fun x y => I.mkQ (Z x y))
    (fun x y z => by rw [← map_add]; exact cancel (by simp only [hZ, map_add, LinearMap.add_apply]))
    (fun c x y => by
      rw [← map_smul]; exact cancel (by simp only [hZ, map_smul, LinearMap.smul_apply]))
    (fun x y z => by rw [← map_add]; exact cancel (by simp only [hZ, map_add]))
    (fun c x y => by rw [← map_smul]; exact cancel (by simp only [hZ, map_smul]))
  have hk (x : X ⧸ I) : (p : ℤ_[p]) ^ a • x = 0 := by
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul]; exact (Quotient.mk_eq_zero I).mpr (mem_depth.mpr ⟨x, rfl⟩)
  have van (g : X →ₗ[ℤ_[p]] X →ₗ[ℤ_[p]] X ⧸ I) : I ≤ LinearMap.ker g := by
    intro x hx
    obtain ⟨x, rfl⟩ := mem_depth.mp hx
    rw [LinearMap.mem_ker, map_smul]; exact LinearMap.ext fun y => hk _
  let β := b.liftQ₂ I I (van b) (van b.flip)
  have he (x y : X) : β (I.mkQ x) (I.mkQ y) = I.mkQ (Z x y) := rfl
  refine ⟨⟨β, ?_, ?_⟩, he⟩
  · intro x
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [he, ← map_zero I.mkQ]; exact cancel (by rw [hZ, ha, map_zero])
  · intro x y z
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective y
    obtain ⟨z, rfl⟩ := I.mkQ_surjective z
    rw [he, he, he, he, he, he, ← map_add, ← sub_eq_zero, ← map_sub]
    exact (Quotient.mk_eq_zero I).mpr (hj x y z)

public lemma uniform_depth {h : ℕ} (hk : ∀ x : X, (p : ℤ_[p]) ^ h • x = 0 → x ∈ depth p X h) :
    Uniform p h (X ⧸ depth p X h) := by
  let I := depth p X h
  refine ⟨fun x => ?_, fun a ha x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul]; exact (Quotient.mk_eq_zero I).mpr (mem_depth.mpr ⟨x, rfl⟩)
  · obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    rw [← map_smul] at hx
    obtain ⟨y, hy⟩ := mem_depth.mp ((Quotient.mk_eq_zero I).mp hx)
    have hz : (p : ℤ_[p]) ^ a • (x - (p : ℤ_[p]) ^ (h - a) • y) = 0 := by
      rw [smul_sub, smul_smul, ← pow_add, Nat.add_sub_cancel' ha, hy, sub_self]
    refine ⟨I.mkQ y, ?_⟩
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact (Quotient.mk_eq_zero I).mpr (hk _ (by
      rw [← Nat.sub_add_cancel ha, pow_add, mul_smul, Nat.add_sub_cancel, hz, smul_zero]))

end Division

omit [Finite L] in
private lemma abelian_mod {K : Submodule ℤ_[p] L} {e : ℕ}
    (hc : ∀ x ∈ K, ∀ y ∈ K, ⁅x, y⁆ ∈ depth p L e) :
    ∀ x ∈ K ⊔ depth p L e, ∀ y ∈ K ⊔ depth p L e, ⁅x, y⁆ ∈ depth p L e := by
  intro x hx y hy
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup.mp hy
  obtain ⟨v, rfl⟩ := mem_depth.mp hv
  obtain ⟨z, rfl⟩ := mem_depth.mp hz
  rw [add_lie, lie_add, lie_smul, smul_lie]
  exact add_mem (add_mem (hc u hu w hw) (mem_depth.mpr ⟨_, rfl⟩)) (mem_depth.mpr ⟨_, rfl⟩)

public lemma quotient_period {f : Module.End ℤ_[p] X} (hf : f ^ p ^ n = 1)
    {I : Submodule ℤ_[p] X} (hi : I ≤ I.comap f) : (I.mapQ I f hi) ^ p ^ n = 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := I.mkQ_surjective x
  have h (a : ℕ) : (I.mapQ I f hi ^ a) (I.mkQ x) = I.mkQ ((f ^ a) x) := by
    induction a with
    | zero => rfl
    | succ a ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
  rw [h, hf]; rfl

private lemma plateau (hu : Uniform p b L) (hs : Small p n (m + 1) φ)
    {M : LieIdeal ℤ_[p] L} (hM : ¬ M.toSubmodule ≤ depth p L 1)
    (hφ : ∀ x ∈ M, φ x ∈ M) {h : ℕ} (hh : (m + 1) * p ^ n + 1 ≤ h) :
    ∃ i ≤ (2 * m + 1) * h, ∃ K : Submodule ℤ_[p] L,
      (∀ x, x ∈ K ↔ (p : ℤ_[p]) ^ i • x ∈ M) ∧
      (LinearMap.range (φ - 1) ⊔ K).toAddSubgroup.index ≤ p ^ m ∧
      Uniform p h (L ⧸ (K ⊔ depth p L h)) := by
  let R := LinearMap.range (φ - 1)
  let d := (m + 1) * p ^ n
  let K (i : ℕ) := M.toSubmodule.comap ((p : ℤ_[p]) ^ i • LinearMap.id)
  have hK (i : ℕ) (x : L) : x ∈ K i ↔ (p : ℤ_[p]) ^ i • x ∈ M := Iff.rfl
  have hKφ (i : ℕ) (x : L) (hx : x ∈ K i) : φ x ∈ K i := by
    rw [hK, ← map_smul]; exact hφ _ hx
  have hmo : Monotone K := by
    intro i j hij x hx
    rw [hK, ← Nat.sub_add_cancel hij, pow_add, mul_smul]
    exact M.toSubmodule.smul_mem _ hx
  let A := fun i => R ⊔ K i
  have ha : Monotone A := fun _ _ h => sup_le_sup_left (hmo h) _
  have hlt : R < A d := by
    refine lt_of_le_not_ge le_sup_left fun hr => ?_
    apply hM
    intro x hx
    have h := move_kernel (M := M.toSubmodule) (K := ⊥) (a := 0) hs.period (by simp) bot_le
      (cost hu.killed hs.card hφ) (fun y hy => by
        rw [zero_add] at hy
        exact mem_sup_left (hr (mem_sup_right ((hK d y).mpr hy)))) (x := x) (by simpa using hx)
    simpa using h
  have hi := index_drop hu.killed ((index_range _).le.trans hs.card) hlt
  have hdh : d ≤ h := by unfold d; omega
  obtain ⟨i, hdi, hi', h⟩ := constant_interval hu.killed A ha (d := h + d) hi
  refine ⟨i, by nlinarith, K i, hK i, (index_anti (ha hdi)).trans hi, truncated_uniform ?_⟩
  intro x hx
  refine move_kernel hs.period (hKφ i) le_rfl (cost hu.killed hs.card (hKφ i)) ?_ hx
  intro y hy
  apply h
  apply mem_sup_right
  rw [hK, pow_add, mul_smul]
  exact hy

private lemma shrink (hu : Uniform p b L) (hs : Small p n (m + 1) φ)
    {M : LieIdeal ℤ_[p] L} (hM : ¬ M.toSubmodule ≤ depth p L 1)
    (hφ : ∀ x ∈ M, φ x ∈ M) (hc : ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ depth p L t)
    {h : ℕ} (hh : (m + 1) * p ^ n + 1 ≤ h) (ht : 4 * (m + 2) * h ≤ t) (hb : t ≤ b) :
    ∃ J : LieIdeal ℤ_[p] L, Uniform p h (L ⧸ J) ∧
      (∃ ψ : Module.End ℤ_[p] (L ⧸ J), Small p n m ψ) ∧
      ∀ x ∈ J, ∀ y ∈ J, ⁅x, y⁆ ∈ depth p L h := by
  obtain ⟨i, hi, K, hk, hki, hU⟩ := plateau hu hs hM hφ hh
  let J : LieIdeal ℤ_[p] L := ⟨K ⊔ depth p L h, by
    intro x y hy
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_sup.mp hy
    obtain ⟨w, rfl⟩ := mem_depth.mp hw
    rw [lie_add, lie_smul]
    refine add_mem (mem_sup_left ((hk _).mpr ?_)) (mem_sup_right (mem_depth.mpr ⟨_, rfl⟩))
    rw [← lie_smul]
    exact M.lie_mem ((hk _).mp hz)⟩
  have inv : J.toSubmodule ≤ J.toSubmodule.comap φ := by
    intro x hx
    obtain ⟨z, hz, w, hw, rfl⟩ := mem_sup.mp hx
    obtain ⟨w, rfl⟩ := mem_depth.mp hw
    rw [mem_comap, map_add, map_smul]
    refine add_mem (mem_sup_left ((hk _).mpr ?_)) (mem_sup_right (mem_depth.mpr ⟨_, rfl⟩))
    rw [← map_smul]; exact hφ _ ((hk _).mp hz)
  let ψ := J.toSubmodule.mapQ J.toSubmodule φ inv
  refine ⟨J, hU, ⟨ψ, ⟨?_, quotient_period hs.period inv, ?_⟩⟩, abelian_mod (K := K) ?_⟩
  · intro x y
    obtain ⟨x, rfl⟩ := J.surjective_mkQ x
    obtain ⟨y, rfl⟩ := J.surjective_mkQ y
    change J.mkQ (φ ⁅x, y⁆) = J.mkQ ⁅φ x, φ y⁆
    rw [hs.lie]
  · exact (card_ker_quotient φ J.toSubmodule inv).le.trans
      ((index_anti (sup_le_sup_left (show K ≤ J.toSubmodule from le_sup_left) _)).trans hki)
  · intro x hx y hy
    have h1 := hc _ ((hk _).mp hx) _ ((hk _).mp hy)
    rw [smul_lie, lie_smul, smul_smul, ← pow_add] at h1
    have htt : i + i + h ≤ t := by nlinarith
    exact hu.cancel (htt.trans hb) (depth_anti htt h1)

omit [Finite L] in
private lemma descend (J : LieIdeal ℤ_[p] L) {e h : ℕ} (he : e ≤ h)
    (hc : ∀ x ∈ J, ∀ y ∈ J, ⁅x, y⁆ ∈ depth p L h)
    (hD : (LieAlgebra.derivedSeries ℤ_[p] (L ⧸ J) m).toSubmodule ≤ depth p (L ⧸ J) e) :
    (LieAlgebra.derivedSeries ℤ_[p] L (m + 1)).toSubmodule ≤ depth p L e := by
  have ha : (LieAlgebra.derivedSeries ℤ_[p] L m).toSubmodule ≤ J.toSubmodule ⊔ depth p L e := by
    intro x hx
    have hy := hD (LieIdeal.derivedSeries_map_le m (LieIdeal.mem_map (f := J.mkQ) hx))
    obtain ⟨y, hy⟩ := mem_depth.mp hy
    obtain ⟨y, rfl⟩ := J.surjective_mkQ y
    refine mem_sup.mpr ⟨x - (p : ℤ_[p]) ^ e • y, ?_, _, mem_depth.mpr ⟨y, rfl⟩, sub_add_cancel _ _⟩
    exact J.mkQ_eq_zero.mp (by rw [map_sub, map_smul, hy, sub_self])
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact abelian_mod (K := J.toSubmodule) (e := e)
    (fun u hu v hv => depth_anti he (hc u hu v hv)) x (ha hx) y (ha hy)

lemma subsingleton_of_surj {f : Module.End ℤ_[p] X} (hf : f ^ p ^ n = 1)
    (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0)
    (hs : Function.Surjective (f - 1 : Module.End ℤ_[p] X)) :
    Subsingleton X := by
  have hv (x : X) : ∃ y, x = (p : ℤ_[p]) • y := by
    obtain ⟨y, hy⟩ := hs.iterate (p ^ n) x
    rw [← FunLike.coe_pow_eq_iterate] at hy
    simpa only [pow_one, hy] using mem_depth.mp (pow_sub_one_mem hf y)
  have h (k : ℕ) (x : X) : ∃ y, x = (p : ℤ_[p]) ^ k • y := by
    induction k generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      obtain ⟨y, rfl⟩ := hv x
      obtain ⟨z, rfl⟩ := ih y
      exact ⟨z, by rw [pow_succ', mul_smul]⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := h b x
  obtain ⟨y, rfl⟩ := h b y
  rw [hX, hX]

private lemma trivial_of_small (hu : Uniform p b L) (hs : Small p n 0 φ) : Subsingleton L := by
  have hk : Subsingleton (LinearMap.ker (φ - 1)) := Finite.card_le_one_iff_subsingleton.mp
    (by simpa using hs.card)
  refine subsingleton_of_surj hs.period hu.killed (Finite.injective_iff_surjective.mp ?_)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  exact fun x hx => congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker (φ - 1)) 0)

section Enlargement

public lemma depth_map (f : Module.End ℤ_[p] X) (i : ℕ) : depth p X i ≤ (depth p X i).comap f := by
  intro x hx
  obtain ⟨y, rfl⟩ := mem_depth.mp hx
  rw [mem_comap, map_smul]; exact mem_depth.mpr ⟨_, rfl⟩

lemma nontrivial_depth [Nontrivial X] (hX : ∀ x : X, (p : ℤ_[p]) ^ b • x = 0) {h : ℕ}
    (hh : 1 ≤ h) : Nontrivial (X ⧸ depth p X h) := by
  by_contra! hq
  have hpX (x : X) : ∃ y : X, x = (p : ℤ_[p]) • y := by
    have h1 := (Quotient.mk_eq_zero (depth p X h)).mp
      (Subsingleton.elim (Submodule.Quotient.mk x : X ⧸ depth p X h) 0)
    simpa only [pow_one] using mem_depth.mp (depth_anti hh h1)
  have h0 (k : ℕ) (x : X) : ∃ y : X, x = (p : ℤ_[p]) ^ k • y := by
    induction k generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      obtain ⟨y, rfl⟩ := hpX x
      obtain ⟨z, rfl⟩ := ih y
      exact ⟨z, by rw [pow_succ', mul_smul]⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, rfl⟩ := h0 b x
  exact hx (hX y)

omit [Finite L] in
private lemma nontrivial_sub [Nontrivial L] (hu : Uniform p b L) {U : Submodule ℤ_[p] L}
    (hU : depth p L t ≤ U) (ht : t + 1 ≤ b) : Nontrivial U := by
  by_contra! h
  have := nontrivial_depth hu.killed (h := 1) le_rfl
  apply not_subsingleton (L ⧸ depth p L 1)
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  obtain ⟨z, hz⟩ := (depth p L 1).mkQ_surjective (x - y)
  rw [← hz, mkQ_apply, Quotient.mk_eq_zero]
  have hz0 : (p : ℤ_[p]) ^ t • z = 0 := congrArg Subtype.val
    (Subsingleton.elim (⟨_, hU (mem_depth.mpr ⟨z, rfl⟩)⟩ : U) 0)
  exact hu.cancel ht (by rw [hz0]; exact zero_mem _)

omit [Finite L] in
private lemma divide_mem (hu : Uniform p b L) {U : Submodule ℤ_[p] L}
    (hU : depth p L t ≤ U) {h : ℕ} (hb : a + h + t ≤ b) {x : U}
    (hx : (p : ℤ_[p]) ^ a • (x : L) = 0) : x ∈ depth p U h := by
  obtain ⟨y, hy⟩ := mem_depth.mp (depth_anti (show h + t ≤ b - a by omega)
    (mem_depth.mpr (hu.roots a (by omega) x hx)))
  rw [pow_add, mul_smul] at hy
  exact mem_depth.mpr ⟨⟨_, hU (mem_depth.mpr ⟨y, rfl⟩)⟩, Subtype.ext hy⟩

omit [Finite L] in
private lemma rescale (hu : Uniform p b L) {U : Submodule ℤ_[p] L} (hU : depth p L t ≤ U)
    {h : ℕ} (hb : 3 * t + h ≤ b) (Z : U → U → U)
    (hZ : ∀ x y : U, (p : ℤ_[p]) ^ t • (Z x y : L) = ⁅(x : L), (y : L)⁆) :
    ∃ D : Law p (U ⧸ depth p U h), ∀ x y,
      D.op ((depth p U h).mkQ x) ((depth p U h).mkQ y) = (depth p U h).mkQ (Z x y) := by
  let B := LinearMap.mk₂ ℤ_[p] (fun x y : U => ⁅(x : L), (y : L)⁆)
    (fun _ _ _ => add_lie _ _ _) (fun _ _ _ => smul_lie _ _ _)
    (fun _ _ _ => lie_add _ _ _) (fun _ _ _ => lie_smul _ _ _)
  refine lift_divided ((p : ℤ_[p]) ^ t • U.subtype) Z B
    (fun _ hx => divide_mem hu hU (a := t) (by omega) hx) hZ (fun x => lie_self _) ?_
  intro x y z
  apply divide_mem hu hU (a := t + t) (by omega)
  rw [Submodule.coe_sub, Submodule.coe_add, pow_add, mul_smul, smul_sub, smul_add, hZ, hZ, hZ,
    smul_sub, smul_add,
    ← lie_smul, ← smul_lie, ← lie_smul, hZ, hZ, hZ, leibniz_lie, sub_self]

private def Closed (φ : Module.End ℤ_[p] L) (t : ℕ) (M : Submodule ℤ_[p] L) : Prop :=
  depth p L t ≤ M ∧ (∀ x ∈ M, φ x ∈ M) ∧
    ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, ⁅x, y⁆ = (p : ℤ_[p]) ^ t • z

private lemma one_larger [Nontrivial L] (hu : Uniform p b L) (hs : Small p n m φ)
    {U : Submodule ℤ_[p] L} (hU : Closed φ t U) {h : ℕ} (hh : 2 ≤ h) (hb : 4 * t + 2 * h ≤ b)
    (hstep : ∀ {V : Type} [LieRing V] [LieAlgebra ℤ_[p] V] [Finite V] [Nontrivial V],
      Uniform p h V → ∀ ψ : Module.End ℤ_[p] V, Small p n m ψ →
        ∃ N : Submodule ℤ_[p] V, depth p V 1 < N ∧ (∀ x ∈ N, ψ x ∈ N) ∧
          ∀ x ∈ N, ∀ y ∈ N, ∃ z ∈ N, ⁅x, y⁆ = (p : ℤ_[p]) • z) :
    ∃ M : Submodule ℤ_[p] L, Closed φ (t + 1) M ∧ (depth p U 1).map U.subtype < M := by
  have hZ (x y : U) : ∃ z : U, (p : ℤ_[p]) ^ t • (z : L) = ⁅(x : L), (y : L)⁆ := by
    obtain ⟨z, hz, he⟩ := hU.2.2 x x.2 y y.2
    exact ⟨⟨z, hz⟩, he.symm⟩
  choose Z hZ using hZ
  obtain ⟨D, hD⟩ := rescale hu hU.1 (h := h) (by omega) Z hZ
  let I := depth p U h
  let f := φ.restrict hU.2.1
  let ψ := I.mapQ I f (depth_map f h)
  have hψ (x : U) : ψ (I.mkQ x) = I.mkQ (f x) := rfl
  have hf (x : U) : (f x : L) = φ x := rfl
  let _ := D.ring
  let _ := D.algebra
  have hsmall : Small p n m ψ := by
    refine ⟨?_, quotient_period (f := f) ?_ (depth_map f h), ?_⟩
    · intro x y
      obtain ⟨x, rfl⟩ := I.mkQ_surjective x
      obtain ⟨y, rfl⟩ := I.mkQ_surjective y
      change ψ (D.op (I.mkQ x) (I.mkQ y)) = D.op (ψ (I.mkQ x)) (ψ (I.mkQ y))
      rw [hD, hψ, hψ, hψ, hD, ← sub_eq_zero, ← map_sub]
      refine (Quotient.mk_eq_zero I).mpr (divide_mem hu hU.1 (a := t) (by omega) ?_)
      rw [Submodule.coe_sub, smul_sub, hf, ← map_smul, hZ, hs.lie, hZ, hf, hf, sub_self]
    · have hf' (k : ℕ) (x : U) : ((f ^ k) x : L) = (φ ^ k) x := by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, hf, ih, mul_apply_eq_comp]
      exact LinearMap.ext fun x => Subtype.ext ((hf' _ _).trans (by rw [hs.period]; rfl))
    · refine (card_ker_quotient f I (depth_map f h)).le.trans
        ((index_anti le_sup_left).trans ((index_range _).le.trans (le_trans ?_ hs.card)))
      refine Nat.card_le_card_of_injective (fun x => ⟨x.val.val, ?_⟩) ?_
      · exact congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
      · intro x y hxy
        have hxy' := congrArg Subtype.val hxy
        exact Subtype.ext (Subtype.ext hxy')
  have : Nontrivial U := nontrivial_sub hu hU.1 (by omega)
  have : Nontrivial (U ⧸ I) :=
    nontrivial_depth (b := b) (fun x => Subtype.ext (hu.killed x)) (by omega)
  have : Finite (U ⧸ I) := Finite.of_surjective _ I.mkQ_surjective
  have huni : Uniform p h (U ⧸ I) := uniform_depth fun x hx =>
    divide_mem hu hU.1 (a := h) (by omega) (congrArg Subtype.val hx)
  obtain ⟨N, hN, hφ, hc⟩ := hstep huni ψ hsmall
  let V := N.comap I.mkQ
  have hV : depth p U 1 ≤ V := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_depth.mp hx
    rw [show V = N.comap _ from rfl, mem_comap, map_smul]
    exact hN.le (mem_depth.mpr ⟨_, rfl⟩)
  refine ⟨V.map U.subtype, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := mem_depth.mp hx
    let z : U := ⟨_, hU.1 (mem_depth.mpr ⟨y, rfl⟩)⟩
    exact ⟨_, hV (mem_depth.mpr ⟨z, rfl⟩), by rw [pow_one, pow_succ', mul_smul]; rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨f x, hφ _ hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, he⟩ := hc _ hx _ hy
    obtain ⟨z, rfl⟩ := I.mkQ_surjective z
    change D.op (I.mkQ x) (I.mkQ y) = (p : ℤ_[p]) • I.mkQ z at he
    rw [hD, ← map_smul, ← sub_eq_zero, ← map_sub] at he
    obtain ⟨w, hw⟩ := mem_depth.mp ((Quotient.mk_eq_zero I).mp he)
    let v := (p : ℤ_[p]) ^ (h - 1) • w
    have hv : v ∈ V := hV (depth_anti (show 1 ≤ h - 1 by omega) (mem_depth.mpr ⟨w, rfl⟩))
    have hv' : Z x y = (p : ℤ_[p]) • (v + z) := by
      rw [smul_add, ← sub_eq_iff_eq_add, hw, smul_smul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    refine ⟨_, ⟨v + z, V.add_mem hv hz, rfl⟩, ?_⟩
    change ⁅(x : L), (y : L)⁆ = (p : ℤ_[p]) ^ (t + 1) • ((v + z : U) : L)
    rw [← hZ, hv', Submodule.coe_smul, pow_succ, mul_smul]
  · refine lt_of_le_not_ge (Submodule.map_mono hV) fun hle => hN.not_ge ?_
    intro x hx
    obtain ⟨x, rfl⟩ := I.mkQ_surjective x
    obtain ⟨y, hy, he⟩ := hle (show U.subtype x ∈ V.map U.subtype from ⟨x, hx, rfl⟩)
    have he' : y = x := Subtype.ext he
    obtain ⟨w, hw⟩ := mem_depth.mp hy
    exact mem_depth.mpr ⟨I.mkQ w, by rw [← he', hw, map_smul]⟩

omit [Finite L] in
private lemma closed_up (hu : Uniform p b L) {M : Submodule ℤ_[p] L}
    (hM : Closed φ (t + 1) M) (hsmall : M ≤ depth p L 1) (hb : 2 * t + 2 ≤ b) :
    Closed φ t (M.comap ((p : ℤ_[p]) • LinearMap.id)) := by
  let U := M.comap ((p : ℤ_[p]) • LinearMap.id)
  have mem (x : L) : x ∈ U ↔ (p : ℤ_[p]) • x ∈ M := Iff.rfl
  have hUt : depth p L t ≤ U := by
    intro x hx
    obtain ⟨y, rfl⟩ := mem_depth.mp hx
    exact (mem _).mpr (hM.1 (mem_depth.mpr ⟨y, by rw [pow_succ', mul_smul]⟩))
  refine ⟨hUt, fun x hx => (mem _).mpr (by rw [← map_smul]; exact hM.2.1 _ hx), ?_⟩
  intro x hx y hy
  obtain ⟨z, hz, he⟩ := hM.2.2 _ ((mem _).mp hx) _ ((mem _).mp hy)
  rw [smul_lie, lie_smul, smul_smul, ← pow_two] at he
  obtain ⟨w, rfl⟩ := mem_depth.mp (hsmall hz)
  rw [smul_smul, ← pow_add, show t + 1 + 1 = 2 + t by omega, pow_add, mul_smul] at he
  have hd : (p : ℤ_[p]) ^ 2 • (⁅x, y⁆ - (p : ℤ_[p]) ^ t • w) = 0 := by
    rw [smul_sub, he, sub_self]
  obtain ⟨v, hv⟩ := mem_depth.mp (depth_anti (show t + t ≤ b - 2 by omega)
    (mem_depth.mpr (hu.roots 2 (by omega) _ hd)))
  rw [pow_add, mul_smul] at hv
  rw [pow_one] at hz
  exact ⟨_, U.add_mem (hUt (mem_depth.mpr ⟨v, rfl⟩)) ((mem _).mpr hz), by
    rw [smul_add, ← hv, sub_add_cancel]⟩

private lemma expand (hex : Expand p n m) : ∃ h₀, ∀ h ≥ h₀, ∀ t b : ℕ, 4 * t + h ≤ b →
    ∀ {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L] [Finite L] [Nontrivial L], Uniform p b L →
    ∀ φ : Module.End ℤ_[p] L, Small p n m φ →
    ∃ M : LieIdeal ℤ_[p] L, depth p L t ≤ M.toSubmodule ∧ ¬ M.toSubmodule ≤ depth p L 1 ∧
      (∀ x ∈ M, φ x ∈ M) ∧ ∀ x ∈ M, ∀ y ∈ M, ⁅x, y⁆ ∈ depth p L t := by
  obtain ⟨h₀, step⟩ := hex
  let d := h₀ + 2
  refine ⟨2 * d, fun h hh t b hb L _ _ _ _ hu φ hs => ?_⟩
  have hd : 2 ≤ d := by unfold d; omega
  have init : Closed φ t (depth p L t) := by
    refine ⟨le_rfl, fun _ hx => depth_map φ t hx, fun x hx y hy => ?_⟩
    obtain ⟨u, rfl⟩ := mem_depth.mp hx
    obtain ⟨v, rfl⟩ := mem_depth.mp hy
    exact ⟨_, mem_depth.mpr ⟨⁅u, v⁆, rfl⟩, by rw [smul_lie, lie_smul]⟩
  let S := {M : Submodule ℤ_[p] L | Closed φ t M}
  obtain ⟨M, hM, hmax⟩ := (Set.toFinite S).exists_maximal ⟨_, init⟩
  change Closed φ t M at hM
  have hbr (x : L) (y : L) (hy : y ∈ M) : ⁅x, y⁆ ∈ M := by
    obtain ⟨z, hz, he⟩ := hM.2.2 _ (hM.1 (mem_depth.mpr ⟨x, rfl⟩)) _ hy
    rw [smul_lie, ← sub_eq_zero, ← smul_sub] at he
    exact (sub_mem_iff_left M hz).mp (hM.1 (depth_anti (show t ≤ b - t by omega)
      (mem_depth.mpr (hu.roots t (by omega) _ he))))
  refine ⟨⟨M, fun {_ _} hy => hbr _ _ hy⟩, hM.1, ?_, hM.2.1, fun x hx y hy => ?_⟩
  · intro hsmall
    change M ≤ depth p L 1 at hsmall
    cases t with
    | zero =>
      have := nontrivial_depth hu.killed (h := 1) le_rfl
      obtain ⟨x, hx⟩ := exists_ne (0 : L ⧸ depth p L 1)
      obtain ⟨x, rfl⟩ := (depth p L 1).mkQ_surjective x
      exact hx ((Quotient.mk_eq_zero _).mpr (hsmall (hM.1 (mem_depth.mpr ⟨x, by simp⟩))))
    | succ t =>
      let U := M.comap ((p : ℤ_[p]) • LinearMap.id)
      have hU : Closed φ t U := closed_up hu hM hsmall (by omega)
      obtain ⟨N, hN, hlt⟩ := one_larger hu hs hU hd (by omega) (step d (by unfold d; omega))
      have he : (depth p U 1).map U.subtype = M := by
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, rfl⟩ := mem_depth.mp hx
          rw [pow_one]; exact y.2
        · intro x hx
          obtain ⟨y, rfl⟩ := mem_depth.mp (hsmall hx)
          rw [pow_one] at hx ⊢
          exact ⟨_, mem_depth.mpr ⟨⟨y, hx⟩, rfl⟩, by rw [pow_one]; rfl⟩
      rw [he] at hlt
      exact hlt.not_ge (hmax hN hlt.le)
  · obtain ⟨z, -, hz⟩ := hM.2.2 x hx y hy
    exact mem_depth.mpr ⟨z, hz⟩

end Enlargement

-- Above a threshold depending on `p`, `n` and `m`, an automorphism of period dividing `p ^ n` with
-- at most `p ^ m` fixed points on a finite homocyclic Lie ring of exponent `p ^ b` forces the
-- `m`-th derived term into the multiples of `p ^ e` if `rate m * e ≤ b`, given the dilation steps.
public theorem linearRate (n m : ℕ) (hex : ∀ r, Expand p n r) : ∃ e₀ : ℕ, ∀ e ≥ e₀, ∀ b,
    rate m * e ≤ b → ∀ {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L] [Finite L], Uniform p b L →
      ∀ φ : Module.End ℤ_[p] L, Small p n m φ →
        (LieAlgebra.derivedSeries ℤ_[p] L m).toSubmodule ≤ depth p L e := by
  induction m with
  | zero =>
    refine ⟨0, fun e _ b _ L _ _ _ hu φ hs x _ => ?_⟩
    have := trivial_of_small hu hs
    rw [Subsingleton.elim x 0]; exact zero_mem _
  | succ m ih =>
    obtain ⟨e₀, ih⟩ := ih
    obtain ⟨h₀, step⟩ := expand (hex (m + 1))
    refine ⟨e₀ + h₀ + (m + 1) * p ^ n + 1, fun e he b hb L _ _ _ hu φ hs => ?_⟩
    rcases subsingleton_or_nontrivial L with hL | hL
    · intro x _; rw [Subsingleton.elim x 0]; exact zero_mem _
    let h := rate m * e
    let t := 4 * (m + 2) * h
    have hh : e ≤ h := Nat.le_mul_of_pos_left _ (rate_pos _)
    have hbt : 4 * t + e ≤ b := by
      rw [rate] at hb
      convert hb using 1
      dsimp [t, h]; ring
    obtain ⟨M, -, hM, hφ, hc⟩ := step e (by omega) t b (by omega) hu φ hs
    obtain ⟨J, hJ, ⟨ψ, hψ⟩, hcJ⟩ := shrink hu hs hM hφ hc (h := h) (by omega) le_rfl (by omega)
    have : Finite (L ⧸ J) := Finite.of_surjective _ J.surjective_mkQ
    exact descend J hh hcJ (ih e (by omega) h le_rfl hJ ψ hψ)

end MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth

noncomputable section

namespace MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth

open Submodule Filter
open scoped Topology

variable {p : ℕ} [hp : Fact p.Prime] {m n b : ℕ}

private lemma representatives {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L] [Finite L]
    {φ : Module.End ℤ_[p] L} (hs : Small p n m φ) :
    ∃ r : Fin (p ^ m) → L, ∀ x : L, ∃ i y, x = r i + (φ - 1) y := by
  classical
  let I := LinearMap.range (φ - 1)
  have : Finite (L ⧸ I) := Finite.of_surjective _ I.mkQ_surjective
  have := Fintype.ofFinite (L ⧸ I)
  have hc : Nat.card (L ⧸ I) ≤ p ^ m := (index_range _).le.trans hs.card
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (L ⧸ I) ≤ Fintype.card (Fin (p ^ m)) by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hc)
  let r := Function.surjInv I.mkQ_surjective
  refine ⟨r ∘ Function.invFun e, fun x => ⟨e (I.mkQ x), ?_⟩⟩
  rw [Function.comp_apply, Function.leftInverse_invFun e.injective]
  have hx : x - r (I.mkQ x) ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero, ← I.mkQ_apply, map_sub,
      show I.mkQ (r (I.mkQ x)) = I.mkQ x from Function.surjInv_eq I.mkQ_surjective _, sub_self]
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, by rw [hy, add_sub_cancel]⟩

private lemma span_orbit {L : Type} [LieRing L] [LieAlgebra ℤ_[p] L]
    {φ : Module.End ℤ_[p] L} (hu : Uniform p b L) (hs : Small p n m φ)
    (r : Fin (p ^ m) → L) (hr : ∀ x : L, ∃ i y, x = r i + (φ - 1) y) :
    span ℤ_[p] (Set.range (fun j : Fin (p ^ n) × Fin (p ^ m) => (φ ^ j.1.val) (r j.2))) = ⊤ := by
  let v := fun j : Fin (p ^ n) × Fin (p ^ m) => (φ ^ j.1.val) (r j.2)
  let I := span ℤ_[p] (Set.range v)
  have hpos : 0 < p ^ n := pow_pos hp.out.pos _
  have h0 (i) : r i ∈ I := subset_span ⟨(⟨0, hpos⟩, i), rfl⟩
  have hI : I ≤ I.comap φ := by
    refine span_le.mpr ?_
    rintro _ ⟨⟨j, i⟩, rfl⟩
    change φ ((φ ^ j.val) (r i)) ∈ I
    rw [← mul_apply_eq_comp, ← pow_succ']
    by_cases h : j.val + 1 < p ^ n
    · exact subset_span ⟨(⟨_, h⟩, i), rfl⟩
    rw [show j.val + 1 = p ^ n by omega, hs.period]; exact h0 i
  have hq : Subsingleton (L ⧸ I) := by
    refine subsingleton_of_surj (quotient_period hs.period hI) (b := b) ?_ ?_
    · intro x
      obtain ⟨x, rfl⟩ := I.mkQ_surjective x
      rw [← map_smul, hu.killed, map_zero]
    · intro x
      obtain ⟨x, rfl⟩ := I.mkQ_surjective x
      obtain ⟨i, y, rfl⟩ := hr x
      refine ⟨I.mkQ y, ?_⟩
      rw [map_add, show I.mkQ (r i) = 0 from (Quotient.mk_eq_zero I).mpr (h0 i), zero_add,
        LinearMap.sub_apply, LinearMap.sub_apply, map_sub]; rfl
  exact eq_top_iff.mpr fun x _ => (Quotient.mk_eq_zero I).mp (Subsingleton.elim _ _)

private abbrev U := Ultrafilter.of (atTop : Filter ℕ)

private lemma tends {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (v : ℕ → Y) :
    ∃ y, Tendsto v (U : Filter ℕ) (𝓝 y) :=
  ⟨(U.map v).lim, (U.map v).le_nhds_lim⟩

private lemma large (a : ℕ) : ∀ᶠ i in (U : Filter ℕ), a ≤ i :=
  (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)

private structure Tower (p n m : ℕ) [Fact p.Prime] where
  L : ℕ → Type
  [lie : ∀ i, LieRing (L i)]
  [alg : ∀ i, LieAlgebra ℤ_[p] (L i)]
  [fin : ∀ i, Finite (L i)]
  [nt : ∀ i, Nontrivial (L i)]
  height : ℕ → ℕ
  grow : ∀ i, i ≤ height i
  unif : ∀ i, Uniform p (height i) (L i)
  f : ∀ i, Module.End ℤ_[p] (L i)
  small : ∀ i, Small p n m (f i)

attribute [local instance] Tower.lie Tower.alg Tower.fin Tower.nt

namespace Tower

variable (T : Tower p n m)

private abbrev Space := ∀ i, T.L i

private instance instLieRingSpace : LieRing T.Space where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := funext fun i => add_lie (x i) (y i) (z i)
  lie_add x y z := funext fun i => lie_add (x i) (y i) (z i)
  lie_self x := funext fun i => lie_self (x i)
  leibniz_lie x y z := funext fun i => leibniz_lie (x i) (y i) (z i)

private instance instLieAlgebraSpace : LieAlgebra ℤ_[p] T.Space where
  lie_smul c x y := funext fun i => lie_smul c (x i) (y i)

private def infs : LieIdeal ℤ_[p] T.Space where
  carrier := {x | ∀ k, ∀ᶠ i in (U : Filter ℕ), x i ∈ depth p (T.L i) k}
  zero_mem' := fun k => Eventually.of_forall fun _ => zero_mem _
  add_mem' := fun hx hy k => ((hx k).and (hy k)).mono fun _ h => add_mem h.1 h.2
  smul_mem' := fun c _ hx k => (hx k).mono fun _ h => smul_mem _ _ h
  lie_mem := by
    intro x y hy k
    filter_upwards [hy k] with i hi
    obtain ⟨z, hz⟩ := mem_depth.mp hi
    change ⁅x i, y i⁆ ∈ depth p (T.L i) k
    rw [hz, lie_smul]; exact mem_depth.mpr ⟨_, rfl⟩

private abbrev W := T.Space ⧸ T.infs

private noncomputable abbrev q : T.Space →ₗ⁅ℤ_[p]⁆ T.W := T.infs.mkQ

private lemma q_zero (x : T.Space) : T.q x = 0 ↔
    ∀ k, ∀ᶠ i in (U : Filter ℕ), x i ∈ depth p (T.L i) k := T.infs.mkQ_eq_zero

private lemma scalar_limit (a : ℕ → ℤ_[p]) (x : T.Space) :
    ∃ c : ℤ_[p], T.q (fun i => a i • x i) = c • T.q x := by
  obtain ⟨c, hc⟩ := tends a
  refine ⟨c, ?_⟩
  rw [← map_smul, ← sub_eq_zero, ← map_sub, q_zero]
  intro k
  have hpos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos (Nat.cast_pos.mpr hp.out.pos) _
  filter_upwards [(Metric.tendsto_nhds.mp hc) _ hpos] with i hi
  rw [dist_eq_norm] at hi
  have hd := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mp hi.le
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hd
  change a i • x i - c • x i ∈ depth p _ k
  rw [← sub_smul, hd, mul_smul]; exact mem_depth.mpr ⟨_, rfl⟩

private lemma q_eq (x y : T.Space) (he : ∀ᶠ i in (U : Filter ℕ), x i = y i) : T.q x = T.q y := by
  rw [← sub_eq_zero, ← map_sub, q_zero]
  intro k
  filter_upwards [he] with i hi
  rw [Pi.sub_apply, hi, sub_self]; exact zero_mem _

private lemma q_span {ι : Type} [Finite ι] (v : ι → T.Space) (x : T.Space)
    (hx : ∀ᶠ i in (U : Filter ℕ), x i ∈ span ℤ_[p] (Set.range fun j => v j i)) :
    T.q x ∈ span ℤ_[p] (Set.range fun j => T.q (v j)) := by
  classical
  have := Fintype.ofFinite ι
  let F (i : ℕ) := Fintype.linearCombination ℤ_[p] (fun j => v j i)
  have hv (i : ℕ) : ∃ a : ι → ℤ_[p], x i ∈ LinearMap.range (F i) → x i = ∑ j, a j • v j i := by
    by_cases h : x i ∈ LinearMap.range (F i)
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha.symm⟩
    exact ⟨fun _ => (0 : ℤ_[p]), fun he => (h he).elim⟩
  choose a ha using hv
  have he : T.q x = T.q (∑ j, (fun i => a i j • v j i : T.Space)) := by
    apply T.q_eq
    filter_upwards [hx] with i hi
    rw [Finset.sum_apply]
    exact ha i (by rw [show F i = _ from rfl, Fintype.range_linearCombination]; exact hi)
  rw [he, map_sum]
  refine sum_mem fun j _ => ?_
  obtain ⟨c, hc⟩ := T.scalar_limit (fun i => a i j) (v j)
  rw [hc]; exact smul_mem _ _ (subset_span ⟨j, rfl⟩)

private theorem fg : Module.Finite ℤ_[p] T.W := by
  choose r hr using fun i => representatives (T.small i)
  let v : Fin (p ^ n) × Fin (p ^ m) → T.Space := fun j i => (T.f i ^ j.1.val) (r i j.2)
  let g := Fintype.linearCombination ℤ_[p] (fun j => T.q (v j))
  refine Module.Finite.of_surjective g ?_
  unfold g
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨x, rfl⟩ := T.infs.surjective_mkQ x
  exact T.q_span v x (Eventually.of_forall fun i =>
    (span_orbit (T.unif i) (T.small i) (r i) (hr i)).ge (mem_top))

private lemma cancel_power {a : ℕ} (x : T.W) (hx : (p : ℤ_[p]) ^ a • x = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := T.infs.surjective_mkQ x
  rw [← map_smul, T.q_zero] at hx
  rw [T.q_zero]
  intro k
  filter_upwards [large (a + k), hx (a + k)] with i hi hz
  exact (T.unif i).cancel (hi.trans (T.grow i)) hz

private lemma nontrivial : Nontrivial T.W := by
  have h (i : ℕ) : ∃ x : T.L i, x ∉ depth p (T.L i) 1 := by
    have := nontrivial_depth (T.unif i).killed (h := 1) le_rfl
    obtain ⟨x, hx⟩ := exists_ne (0 : T.L i ⧸ depth p (T.L i) 1)
    obtain ⟨x, rfl⟩ := (depth p (T.L i) 1).mkQ_surjective x
    exact ⟨x, fun h => hx ((Quotient.mk_eq_zero _).mpr h)⟩
  choose x hx using h
  refine ⟨⟨T.q x, 0, fun he => ?_⟩⟩
  obtain ⟨i, hi⟩ := ((T.q_zero x).mp he 1).exists
  exact hx i hi

private def action : Module.End ℤ_[p] T.Space where
  toFun x i := T.f i (x i)
  map_add' x y := funext fun i => map_add (T.f i) (x i) (y i)
  map_smul' c x := funext fun i => map_smul (T.f i) c (x i)

private lemma act_pow : T.action ^ p ^ n = 1 := by
  have h (k : ℕ) (x : T.Space) (i : ℕ) : ((T.action ^ k) x) i = (T.f i ^ k) (x i) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
                   exact congrArg (T.f i) ih
  exact LinearMap.ext fun x => funext fun i => (h _ _ i).trans (by rw [(T.small i).period]; rfl)

private lemma act_mem : T.infs.toSubmodule ≤ T.infs.toSubmodule.comap T.action := by
  intro x hx k
  filter_upwards [hx k] with i hi
  exact depth_map (T.f i) k hi

private def aut : Module.End ℤ_[p] T.W :=
  T.infs.toSubmodule.mapQ T.infs.toSubmodule T.action T.act_mem

private lemma aut_q (x : T.Space) : T.aut (T.q x) = T.q (T.action x) := rfl

private lemma aut_pow : T.aut ^ p ^ n = 1 := quotient_period T.act_pow T.act_mem

private lemma fixed (x : T.W) (hx : T.aut x = x) : x = 0 := by
  obtain ⟨x, rfl⟩ := T.infs.surjective_mkQ x
  rw [T.aut_q, ← sub_eq_zero, ← map_sub, q_zero] at hx
  rw [q_zero]
  intro k
  filter_upwards [hx (m + k), large (m + k)] with i hi hk
  apply (T.unif i).cancel (hk.trans (T.grow i))
  exact cost (T.unif i).killed (T.small i).card (K := depth p (T.L i) (m + k))
    (fun _ h => depth_map _ _ h) _ hi

private def hom : T.W →ₗ⁅ℤ_[p]⁆ T.W := ⟨T.aut, fun {x y} => by
  obtain ⟨x, rfl⟩ := T.infs.surjective_mkQ x
  obtain ⟨y, rfl⟩ := T.infs.surjective_mkQ y
  exact congrArg T.q (funext fun i => (T.small i).lie (x i) (y i))⟩

private lemma solv : ∃ k, LieAlgebra.derivedSeries ℤ_[p] T.W k = ⊥ := by
  let F := T.hom
  have hf : Function.Bijective F := by
    obtain ⟨k, hk⟩ : ∃ k, p ^ n = k + 1 := ⟨p ^ n - 1, by have := pow_pos hp.out.pos n; omega⟩
    have h1 : Function.LeftInverse (T.aut ^ k : Module.End ℤ_[p] T.W) F := fun x => by
      change (T.aut ^ k) (T.aut x) = x
      rw [← mul_apply_eq_comp, ← pow_succ, ← hk, T.aut_pow]; rfl
    refine ⟨h1.injective, fun x => ⟨(T.aut ^ k) x, ?_⟩⟩
    change T.aut ((T.aut ^ k) x) = x
    rw [← mul_apply_eq_comp, ← pow_succ', ← hk, T.aut_pow]; rfl
  let e := LieEquiv.ofBijective F hf
  refine ⟨_, LieAlgebra.derivedSeries_eq_bot_of_regular_automorphism e
    (pow_pos hp.out.pos n) ?_ T.fixed⟩
  change (T.aut : T.W → T.W)^[p ^ n] = id
  rw [← FunLike.coe_pow_eq_iterate, T.aut_pow]
  rfl

open LieLattice

private lemma separated (x : T.W) (hx : ∀ k, x ∈ depth p T.W k) : x = 0 := by
  obtain ⟨x, rfl⟩ := T.infs.surjective_mkQ x
  rw [T.q_zero]
  intro k
  obtain ⟨y, hy⟩ := mem_depth.mp (hx k)
  obtain ⟨y, rfl⟩ := T.infs.surjective_mkQ y
  rw [← map_smul, ← sub_eq_zero, ← map_sub, q_zero] at hy
  filter_upwards [hy k] with i hi
  exact (sub_mem_iff_left _ (mem_depth.mpr ⟨y i, rfl⟩)).mp hi

private lemma last_term : ∃ I : LieIdeal ℤ_[p] T.W, I ≠ ⊥ ∧
    (∀ x ∈ I, T.aut x ∈ I) ∧ ∀ x ∈ I, ∀ y ∈ I, ⁅x, y⁆ = 0 := by
  let D := LieAlgebra.derivedSeries ℤ_[p] T.W
  have : Nontrivial T.W := T.nontrivial
  have ex (i : ℕ) (hi : D i = ⊥) : ∃ k, D k ≠ ⊥ ∧ D (k + 1) = ⊥ := by
    induction i with
    | zero => exact (top_ne_bot (α := LieIdeal ℤ_[p] T.W) hi).elim
    | succ i ih =>
      by_cases h : D i = ⊥
      · exact ih h
      exact ⟨i, h, hi⟩
  obtain ⟨l, hl⟩ := T.solv
  obtain ⟨k, hk, he⟩ := ex l hl
  let F := T.hom
  refine ⟨D k, hk, fun x hx => LieIdeal.derivedSeries_map_le k (LieIdeal.mem_map (f := F) hx), ?_⟩
  intro x hx y hy
  have h : ⁅x, y⁆ ∈ D (k + 1) := by
    unfold D at *
    simp only [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ] at hx hy ⊢
    exact LieSubmodule.lie_mem_lie hx hy
  rwa [he, LieSubmodule.mem_bot] at h

private lemma lattice_step : ∃ N : Submodule ℤ_[p] T.W,
    depth p T.W 1 < N ∧ (∀ x ∈ N, T.aut x ∈ N) ∧
      ∀ x ∈ N, ∀ y ∈ N, ∃ z ∈ N, ⁅x, y⁆ = (p : ℤ_[p]) • z := by
  obtain ⟨I, hI, hi, hc⟩ := T.last_term
  let A := piso I.toSubmodule
  have abr (x : T.W) (y : T.W) (hy : y ∈ A) : ⁅x, y⁆ ∈ A := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, by rw [← lie_smul]; exact I.lie_mem hk⟩
  have ab (x : T.W) (hx : x ∈ A) (y : T.W) (hy : y ∈ A) : ⁅x, y⁆ = 0 := by
    obtain ⟨j, hj⟩ := hx
    obtain ⟨k, hk⟩ := hy
    apply T.cancel_power (a := j + k)
    rw [pow_add, mul_smul, ← lie_smul, ← smul_lie]
    exact hc _ hj _ hk
  have ha : ¬ A ≤ depth p T.W 1 := by
    intro h
    have aux (k : ℕ) : A ≤ depth p T.W k := by
      induction k with
      | zero => exact fun x _ => mem_depth.mpr ⟨x, by simp⟩
      | succ k ih =>
        intro x hx
        obtain ⟨y, rfl⟩ := mem_depth.mp (h hx)
        rw [pow_one] at hx ⊢
        obtain ⟨z, rfl⟩ := mem_depth.mp (ih (piso_pure _ _ hx))
        exact mem_depth.mpr ⟨z, by rw [pow_succ', mul_smul]⟩
    exact hI (eq_bot_iff.mpr fun x hx => T.separated x (fun k => aux k (le_piso _ hx)))
  refine ⟨A ⊔ depth p T.W 1, lt_of_le_not_ge le_sup_right (fun h => ha (le_sup_left.trans h)),
    fun x hx => ?_, ?_⟩
  · obtain ⟨u, ⟨k, hu⟩, v, hv, rfl⟩ := mem_sup.mp hx
    rw [map_add]
    exact add_mem (mem_sup_left ⟨k, by rw [← map_smul]; exact hi _ hu⟩)
      (mem_sup_right (depth_map _ _ hv))
  · intro x hx y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
    obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup.mp hy
    obtain ⟨v, rfl⟩ := mem_depth.mp hv
    obtain ⟨z, rfl⟩ := mem_depth.mp hz
    rw [pow_one, add_lie, lie_add, ab _ hu _ hw, zero_add, lie_smul, smul_lie, lie_add,
      lie_smul, ← smul_add]
    refine ⟨_, add_mem (mem_sup_left ?_) (add_mem (mem_sup_left (abr v _ hw))
      (mem_sup_right (mem_depth.mpr ⟨_, by rw [pow_one]⟩))), rfl⟩
    rw [← lie_skew]; exact A.neg_mem (abr z _ hu)

private theorem approximate (N : Submodule ℤ_[p] T.W) (hN : depth p T.W 1 ≤ N) :
    ∃ M : ∀ i, Submodule ℤ_[p] (T.L i), (∀ i, depth p (T.L i) 1 ≤ M i) ∧
      (∀ x : T.Space, (∀ i, x i ∈ M i) → T.q x ∈ N) ∧
      ∀ x ∈ N, ∃ y : T.Space, T.q y = x ∧ ∀ i, y i ∈ M i := by
  have := T.fg
  obtain ⟨d, v, hv⟩ := fg_iff_exists_fin_generating_family.mp (isNoetherian_def.mp
    (inferInstance : IsNoetherian ℤ_[p] T.W) N)
  choose z hz using fun j => T.infs.surjective_mkQ (v j)
  let A := fun i => span ℤ_[p] (Set.range fun j => z j i)
  let M := fun i => A i ⊔ depth p (T.L i) 1
  refine ⟨M, fun i => le_sup_right, fun x hx => ?_, fun x hx => ?_⟩
  · have h (i : ℕ) : ∃ y ∈ A i, ∃ w, y + (p : ℤ_[p]) ^ 1 • w = x i := by
      obtain ⟨y, hy, w, hw, he⟩ := mem_sup.mp (hx i)
      obtain ⟨u, rfl⟩ := mem_depth.mp hw
      exact ⟨y, hy, u, he⟩
    choose y hy w hw using h
    have hy' : T.q y ∈ N := by
      have hm := T.q_span z y (Eventually.of_forall hy)
      rw [show (fun j => T.q (z j)) = v from funext hz, hv] at hm
      exact hm
    have he : x = y + (p : ℤ_[p]) ^ 1 • w := funext fun i => (hw i).symm
    rw [he, map_add, map_smul]; exact N.add_mem hy' (hN (mem_depth.mpr ⟨_, rfl⟩))
  · rw [← hv] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨z j, hz j, fun i => mem_sup_left (subset_span ⟨j, rfl⟩)⟩
    | zero => exact ⟨0, map_zero _, fun i => zero_mem _⟩
    | add x y _ _ h k =>
      obtain ⟨u, rfl, hu⟩ := h
      obtain ⟨v, rfl, hv'⟩ := k
      exact ⟨u + v, map_add _ _ _, fun i => (M i).add_mem (hu i) (hv' i)⟩
    | smul c x _ h =>
      obtain ⟨u, rfl, hu⟩ := h
      exact ⟨c • u, map_smul _ _ _, fun i => (M i).smul_mem c (hu i)⟩

private lemma universal (M : ∀ i, Submodule ℤ_[p] (T.L i))
    (R : ∀ i, T.L i → T.L i → Prop)
    (h : ∀ x y : T.Space, (∀ i, x i ∈ M i) → (∀ i, y i ∈ M i) →
      ∀ᶠ i in (U : Filter ℕ), R i (x i) (y i)) :
    ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ M i, ∀ y ∈ M i, R i x y := by
  classical
  have aux (i : ℕ) : ∃ x ∈ M i, ∃ y ∈ M i, R i x y → ∀ a ∈ M i, ∀ b ∈ M i, R i a b := by
    by_cases h : ∀ a ∈ M i, ∀ b ∈ M i, R i a b
    · exact ⟨0, zero_mem _, 0, zero_mem _, fun _ => h⟩
    push Not at h
    obtain ⟨a, ha, b, hb, he⟩ := h
    exact ⟨a, ha, b, hb, fun hy => (he hy).elim⟩
  choose x hx y hy hr using aux
  exact (h x y hx hy).mono hr

private theorem finite_step : ∃ i, ∃ M : Submodule ℤ_[p] (T.L i), depth p (T.L i) 1 < M ∧
    (∀ x ∈ M, T.f i x ∈ M) ∧ ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, ⁅x, y⁆ = (p : ℤ_[p]) • z := by
  obtain ⟨N, hN, hinv, hc⟩ := T.lattice_step
  obtain ⟨M, hm, hup, hd⟩ := T.approximate N hN.le
  have h1 : ∀ᶠ i in (U : Filter ℕ), depth p (T.L i) 1 < M i := by
    obtain ⟨u, hu, hu'⟩ := Set.not_subset.mp hN.not_ge
    obtain ⟨y, rfl, hy⟩ := hd u hu
    have h : ∀ᶠ i in (U : Filter ℕ), y i ∉ depth p (T.L i) 1 := by
      apply Ultrafilter.frequently_iff_eventually.mp
      intro he
      have hy' : ∀ i, ∃ z : T.L i, y i ∈ depth p (T.L i) 1 → y i = (p : ℤ_[p]) ^ 1 • z := by
        intro i
        by_cases h : y i ∈ depth p (T.L i) 1
        · obtain ⟨z, hz⟩ := mem_depth.mp h
          exact ⟨z, fun _ => hz⟩
        exact ⟨0, fun hz => (h hz).elim⟩
      choose z hz using hy'
      apply hu'
      refine mem_depth.mpr ⟨T.q z, ?_⟩
      rw [← map_smul]
      exact T.q_eq _ _ (he.mono fun i hi => hz i (not_not.mp hi))
    exact h.mono fun i hi => lt_of_le_not_ge (hm i) fun h => hi (h (hy i))
  have h2 := T.universal M (fun i x _ => T.f i x ∈ M i) (by
    intro x _ hx _
    obtain ⟨z, hz, hz'⟩ := hd _ (hinv _ (hup _ hx))
    rw [aut_q, ← sub_eq_zero, ← map_sub, q_zero] at hz
    filter_upwards [hz 1] with i hi
    exact (sub_mem_iff_right _ (hz' i)).mp (hm i hi))
  have h3 := T.universal M (fun i x y => ∃ z ∈ M i, ⁅x, y⁆ = (p : ℤ_[p]) • z) (by
    intro x y hx hy
    obtain ⟨u, hu, he⟩ := hc _ (hup x hx) _ (hup y hy)
    obtain ⟨z, rfl, hz⟩ := hd u hu
    change T.q ⁅x, y⁆ = (p : ℤ_[p]) • T.q z at he
    rw [← map_smul, ← sub_eq_zero, ← map_sub, q_zero] at he
    filter_upwards [he 2] with i hi
    obtain ⟨v, hv⟩ := mem_depth.mp hi
    change ⁅x i, y i⁆ - (p : ℤ_[p]) • z i = (p : ℤ_[p]) ^ 2 • v at hv
    refine ⟨_, (M i).add_mem (hm i (mem_depth.mpr ⟨v, rfl⟩)) (hz i), ?_⟩
    rw [smul_add, ← sub_eq_iff_eq_add, hv, smul_smul, ← pow_succ'])
  obtain ⟨i, hi, hi', hi''⟩ := (h1.and (h2.and h3)).exists
  exact ⟨i, M i, hi, fun x hx => hi' x hx 0 (zero_mem _), hi''⟩

end Tower

-- The enlargement property holds for all fixed prime, period and fixed-point parameters.
public theorem compact_expansion (p : ℕ) [Fact p.Prime] (n m : ℕ) : Expand p n m := by
  unfold Expand
  by_contra! h
  choose b hb L lie alg fin nt hu f hf hbad using h
  let T : Tower p n m :=
    { L := L, lie := lie, alg := alg, fin := fin, nt := nt
      height := b, grow := hb, unif := hu, f := f, small := hf }
  obtain ⟨i, M, hm, hinv, hc⟩ := T.finite_step
  obtain ⟨x, hx, y, hy, he⟩ := hbad i M hm hinv
  obtain ⟨z, hz, he'⟩ := hc x hx y hy
  exact he z hz he'

end MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLength.Internal.LieDepth
end
