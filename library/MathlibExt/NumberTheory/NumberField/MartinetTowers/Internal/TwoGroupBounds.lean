/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Finite Galois 2-extensions

Internal module for `MathlibExt.NumberTheory.NumberField.MartinetTotallyRealTowers`. Its result,
`false_of_radicands_of_norms_of_classes`, says that for a finite Galois extension `L / K` in
characteristic zero whose group is a 2-group, three conditions are never satisfied together: 256
classes of `Kˣ` modulo squares become trivial in `L`; nonzero elements of the intermediate fields
that pass the parity tests of a set of valuations are norms from every quadratic step; and finitely
many nonzero elements of `L` whose square classes are fixed by the group, multiplied by `2 ^ n`
square classes of `Kˣ`, fall into at most `2 ^ (n + 8)` square classes of `L`.
-/

public section

namespace MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal

noncomputable section

/-- The field with two elements. -/
private abbrev Bit := ZMod 2

section Descent

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

private def ExactOne (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] :=
  ∀ H : Subgroup G, ∀ b : G → A,
    (∀ x ∈ H, ∀ y ∈ H, b (x * y) = b x + x • b y) →
      ∃ a : A, ∀ x ∈ H, b x = x • a - a

private def NormLaw (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A]
    (places : Set (A →+ ℤ)) :=
  ∀ H J : Subgroup G, H ≤ J → H.relIndex J = 2 → ∀ t ∈ J, t ∉ H → ∀ a : A,
    (∀ x ∈ J, x • a = a) →
    (∀ v ∈ places, ∀ x ∈ J, x ∉ H → (∀ z : A, v (x • z) = v z) → Even (v a)) →
    ∃ z : A, (∀ x ∈ H, x • z = z) ∧ a = z + t • z

private def Two (c : G → G → A) := ∀ x y z, c x (y * z) + x • c y z = c (x * y) z + c x y

private def defect (c : G → G → A) (f : G → A) (x y : G) := f x + x • f y - f (x * y) - c x y

variable {c : G → G → A} {H J : Subgroup G} {t : G}

private theorem parity (hi : H.relIndex J = 2) {x y : G} (hx : x ∈ J) (hy : y ∈ J) :
    x * y ∈ H ↔ (x ∈ H ↔ y ∈ H) :=
  Subgroup.mul_mem_iff_of_index_two (H := H.subgroupOf J) hi
    (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

private theorem defect_two (hc : Two c) (f : G → A) : Two (defect c f) := by
  intro x y z
  simp only [defect, smul_sub, smul_add, mul_smul, mul_assoc]
  calc
    _ = f x + x • f y + x • y • f z - f (x * (y * z)) -
        (c x (y * z) + x • c y z) := by abel
    _ = _ := by rw [hc]; abel

private theorem right_const (hc : Two c)
    (h0 : ∀ x ∈ J, ∀ y ∈ H, c x y = 0) (ht : t ∈ J) (ht' : t ∉ H)
    (hi : H.relIndex J = 2) ⦃x y : G⦄ (hx : x ∈ J) (hy : y ∈ J) (hy' : y ∉ H) :
    c x y = c x t := by
  have hz : t⁻¹ * y ∈ H := (parity hi (J.inv_mem ht) hy).mpr (by simp [ht', hy'])
  have e := hc x t (t⁻¹ * y)
  rw [mul_inv_cancel_left, h0 t ht _ hz, h0 _ (J.mul_mem hx ht) _ hz,
    smul_zero, add_zero, zero_add] at e
  exact e

open Classical in
private theorem flatten (hc : Two c) (ho : ExactOne G A) (hi : H.relIndex J = 2)
    (h : H ≤ J) (ht : t ∈ J) (ht' : t ∉ H) (f : G → A)
    (hf : ∀ x ∈ H, ∀ y ∈ H, defect c f x y = 0) :
    ∃ (u : G → A) (a : A), (∀ x ∈ J, x • a = a) ∧
      ∀ x ∈ J, ∀ y ∈ J, defect c u x y = if x ∈ H ∨ y ∈ H then 0 else a := by
  let g (x : G) := if x ∈ H then f x else t • f (t⁻¹ * x) - c t (t⁻¹ * x)
  have ge (x) (hx : x ∈ H) : g x = f x := ite_eq_left hx
  have go (x) (hx : x ∈ H) : g (t * x) = t • f x - c t x := by
    have nt : t * x ∉ H := by rw [H.mul_mem_cancel_right hx]; exact ht'
    simp [g, nt]
  have gt : g t = 0 := by
    have e := hf 1 H.one_mem 1 H.one_mem
    simp only [defect, one_smul, one_mul, add_sub_cancel_right, sub_eq_zero] at e
    have u := hc t 1 1
    rw [one_mul, mul_one, ← e] at u
    have ee := go 1 H.one_mem
    rw [mul_one, add_left_cancel u, sub_self] at ee
    exact ee
  have ee (x) (hx : x ∈ H) (y) (hy : y ∈ H) : defect c g x y = 0 := by
    simpa only [defect, ge x hx, ge y hy, ge _ (H.mul_mem hx hy)] using hf x hx y hy
  have eo (x) (hx : x ∈ H) : defect c g t x = 0 := by
    rw [defect, gt, ge x hx, go x hx]; abel
  have e0 (x) (hx : x ∈ J) (y) (hy : y ∈ H) : defect c g x y = 0 := by
    by_cases he : x ∈ H
    · exact ee _ he _ hy
    have hz := (parity hi (J.inv_mem ht) hx).mpr (by simp [ht', he])
    have q := defect_two hc g t (t⁻¹ * x) y
    rw [eo _ (H.mul_mem hz hy), ee _ hz _ hy, eo _ hz, mul_inv_cancel_left,
      smul_zero, add_zero, add_zero] at q
    exact q.symm
  have er := right_const (defect_two hc g) e0 ht ht' hi
  obtain ⟨a, ha⟩ := ho H (fun x => defect c g x t) (by
    intro x hx y hy
    have q := defect_two hc g x y t
    rw [er (h hx) (J.mul_mem (h hy) ht) (by simp [H.mul_mem_cancel_left hy, ht']),
      e0 x (h hx) y hy, add_zero] at q
    exact q.symm)
  let u (x : G) := g x - if x ∈ H then 0 else a
  have u0 (x) (hx : x ∈ J) (y) (hy : y ∈ H) : defect c u x y = 0 := by
    have q := e0 x hx y hy
    simp only [defect, u, H.mul_mem_cancel_right hy, ite_eq_left hy, sub_zero]
    rw [← q]; unfold defect; abel
  have ur := right_const (defect_two hc u) u0 ht ht' hi
  have ut (x) (hx : x ∈ H) : defect c u x t = 0 := by
    have ne : x * t ∉ H := by rw [H.mul_mem_cancel_left hx]; exact ht'
    simp only [defect, u, ite_eq_left hx, ite_eq_right ht', ite_eq_right ne, sub_zero, smul_sub]
    calc
      _ = defect c g x t - (x • a - a) := by unfold defect; abel
      _ = 0 := sub_eq_zero.mpr (ha x hx)
  have tu (x) (hx : x ∈ J) (ne : x ∉ H) : defect c u x t = defect c u t t := by
    have hz := (parity hi (J.inv_mem ht) hx).mpr (by simp [ht', ne])
    have q := defect_two hc u t (t⁻¹ * x) t
    rw [ur ht (J.mul_mem (h hz) ht) (by simp [H.mul_mem_cancel_left hz, ht']),
      ut _ hz, u0 t ht _ hz, mul_inv_cancel_left, smul_zero, add_zero, add_zero] at q
    exact q.symm
  have formula (x) (hx : x ∈ J) (y) (hy : y ∈ J) :
      defect c u x y = if x ∈ H ∨ y ∈ H then 0 else defect c u t t := by
    by_cases he : y ∈ H
    · simp [he, u0 x hx y he]
    rw [ur hx hy he]
    by_cases he' : x ∈ H
    · simp [he', ut x he']
    simp [he, he', tu x hx he']
  refine ⟨u, defect c u t t, ?_, formula⟩
  intro x hx
  have q := defect_two hc u x t t
  rw [u0 x hx _ ((parity hi ht ht).mpr Iff.rfl), zero_add,
    formula (x * t) (J.mul_mem hx ht) t ht, formula x hx t ht, parity hi hx ht] at q
  by_cases he : x ∈ H <;> simpa [ht', he] using q

private theorem step [Finite G] {places : Set (A →+ ℤ)} (hc : Two c)
    (hv : ∀ v ∈ places, ∀ x y, v (c x y) = 0)
    (ho : ExactOne G A) (hn : NormLaw G A places) (hi : H.relIndex J = 2) (h : H ≤ J)
    (f : G → A) (hf : ∀ x ∈ H, ∀ y ∈ H, defect c f x y = 0) :
    ∃ u, ∀ x ∈ J, ∀ y ∈ J, defect c u x y = 0 := by
  classical
  obtain ⟨t, ht, ht', _⟩ := Subgroup.relIndex_eq_two_iff_exists_notMem_and.mp hi
  obtain ⟨u, a, ha, hu⟩ := flatten hc ho hi h ht ht' f hf
  have he (v) (vP : v ∈ places) (x) (hx : x ∈ J) (nx : x ∉ H)
      (vx : ∀ z : A, v (x • z) = v z) : Even (v a) := by
    let y := x * x
    have hy : y ∈ H := (parity hi hx hx).mpr Iff.rfl
    have vy (z : A) : v (y • z) = v z := by rw [show y = x * x from rfl, mul_smul, vx, vx]
    have hpow (n : ℕ) : v (u (y ^ n)) = n * v (u y) := by
      induction n with
      | zero =>
        have e := congrArg v (hu 1 J.one_mem 1 J.one_mem)
        simpa [defect, hv _ vP, H.one_mem] using e
      | succ n ih =>
        have e := congrArg v (hu y (h hy) _ (h (H.pow_mem hy n)))
        simp only [defect, map_sub, map_add, vy, hv _ vP, hy, true_or, ite_true, map_zero, ih] at e
        rw [pow_succ', Nat.cast_succ, add_mul, one_mul]
        omega
    have hzero := hpow (orderOf y)
    rw [pow_orderOf_eq_one, ← pow_zero y, hpow 0, Nat.cast_zero, zero_mul] at hzero
    have hy0 := (mul_eq_zero.mp hzero.symm).resolve_left
      (by exact_mod_cast (orderOf_pos y).ne' : (orderOf y : ℤ) ≠ 0)
    have e := congrArg v (hu x hx x hx)
    simp only [defect, map_sub, map_add, vx, hv _ vP, nx, or_self, ite_false] at e
    change v (u (x * x)) = 0 at hy0
    exact ⟨v (u x), by omega⟩
  obtain ⟨z, hz, haz⟩ := hn H J h hi t ht ht' a ha he
  refine ⟨fun x => u x - if x ∈ H then 0 else z, ?_⟩
  intro x hx y hy
  have e := hu x hx y hy
  unfold defect at e ⊢
  simp only [parity hi hx hy]
  by_cases ex : x ∈ H
  · simp only [ex, true_or, ite_true] at e
    by_cases ey : y ∈ H
    · simpa [ex, ey] using e
    simp only [ex, ey, iff_false, not_true_eq_false, ite_true, ite_false, smul_sub, hz x ex]
    calc
      _ = u x + x • u y - u (x * y) - c x y := by abel
      _ = 0 := e
  have xz : x • z = t • z := by
    have ee := hz _ ((parity hi (J.inv_mem ht) hx).mpr (by simp [ht', ex]))
    rw [mul_smul, inv_smul_eq_iff] at ee
    exact ee
  by_cases ey : y ∈ H
  · simp only [ex, ey, or_true, iff_true, ite_true, ite_false, sub_zero] at e ⊢
    rw [← e]; abel
  simp only [ex, ey, or_self, iff_self, ite_true, ite_false, sub_zero, smul_sub, xz, haz] at e ⊢
  calc
    _ = u x + x • u y - u (x * y) - c x y - (z + t • z) := by abel
    _ = 0 := sub_eq_zero.mpr e

private theorem split [Finite G] {places : Set (A →+ ℤ)} (hg : IsPGroup 2 G) (hc : Two c)
    (hv : ∀ v ∈ places, ∀ x y, v (c x y) = 0)
    (ho : ExactOne G A) (hn : NormLaw G A places) :
    ∃ u : G → A, ∀ x y, u x + x • u y - u (x * y) = c x y := by
  suffices ∀ n : ℕ, ∀ J : Subgroup G, Nat.card J = 2 ^ n →
      ∃ u, ∀ x ∈ J, ∀ y ∈ J, defect c u x y = 0 by
    obtain ⟨n, hn'⟩ := hg.exists_card_eq
    obtain ⟨u, hu⟩ := this n ⊤ (by simpa using hn')
    exact ⟨u, fun x y => sub_eq_zero.mp (hu x (Subgroup.mem_top _) y (Subgroup.mem_top _))⟩
  intro n
  induction n with
  | zero =>
    intro J hJ
    have e : J = ⊥ := by simpa using hJ
    subst J
    refine ⟨fun _ => c 1 1, ?_⟩
    simp [defect]
  | succ n ih =>
    intro J hJ
    obtain ⟨H, hcH, h⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two J
      (show 2 ^ n ∣ Nat.card J by rw [hJ, pow_succ]; exact dvd_mul_right _ _)
    have hi : H.relIndex J = 2 := by
      have e := H.relIndex_mul_card J
      rw [inf_eq_left.mpr h, hcH, hJ, pow_succ'] at e
      exact Nat.eq_of_mul_eq_mul_right (by positivity) e
    obtain ⟨f, hf⟩ := ih H hcH
    exact step hc hv ho hn hi h f hf

end Descent

section Hilbert

open Additive
variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

@[reducible] private def unitsAction : DistribMulAction (L ≃ₐ[K] L) (Additive Lˣ) where
  smul x v := ofMul (x • v.toMul)
  one_smul v := congrArg ofMul (one_smul _ v.toMul)
  mul_smul x y v := congrArg ofMul (mul_smul x y v.toMul)
  smul_zero x := congrArg ofMul (smul_one x : x • (1 : Lˣ) = 1)
  smul_add x a b := congrArg ofMul (smul_mul' x a.toMul b.toMul)

attribute [local instance] unitsAction

private theorem hilbert : ExactOne (L ≃ₐ[K] L) (Additive Lˣ) := by
  classical
  intro H b hb
  let _ := Fintype.ofFinite H
  let r (x : H) := ((b x.val).toMul : L)
  have li : LinearIndependent L (fun x : H => (x.val : L → L)) :=
    LinearIndependent.comp (linearIndependent_monoidHom L L) (fun x : H => x.val)
      (fun x y e => Subtype.ext (DFunLike.ext _ _ (fun z => DFunLike.congr_fun e z)))
  obtain ⟨z, hz⟩ : ∃ z : L, ∑ x : H, r x * x.val z ≠ 0 := by
    by_contra! h
    have e : ∑ x : H, r x • (x.val : L → L) = 0 := by
      ext z
      simpa [Finset.sum_apply] using h z
    exact Units.ne_zero _ ((Fintype.linearIndependent_iff.mp li r e) 1)
  let w := Units.mk0 _ hz
  refine ⟨ofMul w⁻¹, ?_⟩
  intro x hx
  let u : H := ⟨x, hx⟩
  have eq (y : H) : r u * x (r y) = r (u * y) := by
    change _ = ((b (x * y.val)).toMul : L)
    rw [hb x hx _ y.prop]
    rfl
  have e : (b x).toMul * (x • w) = w := by
    apply Units.ext
    change r u * x (∑ y : H, r y * y.val z) = ∑ y : H, r y * y.val z
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_bijective (fun y => u * y) (Group.mulLeft_bijective u) _ _ ?_
    intro y
    rw [map_mul, ← mul_assoc, eq]
    rfl
  apply toMul.injective
  change (b x).toMul = x • w⁻¹ / w⁻¹
  rw [smul_inv', div_inv_eq_mul, mul_comm, ← div_eq_mul_inv, eq_div_iff_mul_eq']
  exact e

end Hilbert

section Bounds

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

private def Separate (G : Type) [Group G] [DistribMulAction G A] {I : Type} (s : I → A) :=
  (∀ i, ∀ g : G, g • s i = s i) ∧
  ∀ i j, ∀ z : A, (∀ g : G, g • z = z) → s i - s j = z + z → i = j

private def Genus (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] :=
  ∃ s : Fin 256 → A, Separate G s ∧ ∀ i, ∃ y, s i = y + y

private def LocalBound (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] :=
  ∀ (I : Type) [Finite I] (x : I → A), (∀ i, ∀ g : G, ∃ y, g • x i - x i = y + y) →
    ∃ (n : ℕ) (s : Fin (2 ^ n) → A), Separate G s ∧
      ∃ r : I × Fin (2 ^ n) → Fin (2 ^ (n + 8)), ∀ i j, r i = r j →
        ∃ z, x i.1 + s i.2 - (x j.1 + s j.2) = z + z

private structure Sign (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] where
  e : Bit →+ A
  inj : Function.Injective e
  fixed : ∀ (g : G) (k : Bit), g • e k = e k
  onto : ∀ a : A, a + a = 0 → ∃ k, e k = a

variable {I : Type}

private theorem lower (e : Sign G A) (h : Genus G A) :
    ∃ f : Fin 256 → G → Bit, Function.Injective f ∧ ∀ i x y, f i (x * y) = f i x + f i y := by
  obtain ⟨s, hs, hy⟩ := h
  choose y hy using hy
  have ee (i : Fin 256) (g : G) : ∃ k, e.e k = g • y i - y i := by
    apply e.onto
    rw [sub_add_sub_comm, ← smul_add, ← hy, hs.1, sub_self]
  choose f hf using ee
  refine ⟨f, ?_, ?_⟩
  · intro i j eq
    apply hs.2 i j (y i - y j) _ (by rw [sub_add_sub_comm, hy, hy])
    intro g
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, ← hf, ← hf, eq]
  · intro i x y'
    apply e.inj
    have m := congrArg (fun a : A => x • a) (hf i y')
    simp only [e.fixed, smul_sub] at m
    rw [map_add, hf, hf i x, m, mul_smul]; abel

private theorem twice (e : Sign G A) (b : Bit) : e.e b + e.e b = 0 := by
  rw [← map_add, show b + b = 0 by revert b; decide, map_zero]

private theorem liftOne [Finite G] (e : Sign G A) (hg : IsPGroup 2 G)
    {places : Set (A →+ ℤ)} (ho : ExactOne G A) (hn : NormLaw G A places)
    (c : G → G → Bit) (hc : ∀ x y z, c x (y * z) + c y z = c (x * y) z + c x y) :
    ∃ (u : G → A) (a : A), (∀ x y, u x + x • u y - u (x * y) = e.e (c x y)) ∧
      ∀ g : G, g • a - a = u g + u g := by
  have hh : Two (fun x y => e.e (c x y)) := by
    intro x y z
    rw [e.fixed, ← map_add, hc, map_add]
  obtain ⟨u, hu⟩ := split hg hh (fun v _ x y => by
    have t := congrArg v (twice e (c x y))
    rw [map_add, map_zero] at t
    omega) ho hn
  have h (x y : G) : u (x * y) + u (x * y) = (u x + u x) + x • (u y + u y) := by
    have h' := twice e (c x y)
    rw [← hu, sub_add_sub_comm, sub_eq_zero, add_add_add_comm, ← smul_add] at h'
    exact h'.symm
  obtain ⟨a, ha⟩ := ho ⊤ (fun g => u g + u g) (fun x _ y _ => h x y)
  exact ⟨u, a, hu, fun g => (ha g (Subgroup.mem_top g)).symm⟩

private theorem upper [Finite G] [Finite I] (e : Sign G A) (hg : IsPGroup 2 G)
    {places : Set (A →+ ℤ)} (ho : ExactOne G A) (hn : NormLaw G A places)
    (hl : LocalBound G A) (c : I → G → G → Bit) (hi : Function.Injective c)
    (hc : ∀ i x y z, c i x (y * z) + c i y z = c i (x * y) z + c i x y) :
    Nat.card I ≤ 2 ^ (Nat.card G + 8) := by
  classical
  choose u x hu hx using fun i => liftOne e hg ho hn (c i) (hc i)
  obtain ⟨n, s, hs, r, hr⟩ := hl I x (fun i g => ⟨_, hx i g⟩)
  let P := I × Fin (2 ^ n)
  let j (i : P) := (show r i ∈ Set.range r from ⟨i, rfl⟩).choose
  have hj (i : P) : r i = r (j i) := (Set.mem_range_self (f := r) i).choose_spec.symm
  have hj' (i l : P) (h : r i = r l) : j i = j l := by
    let f (b : Set.range r) := b.property.choose
    exact congrArg f (Subtype.ext h : (⟨r i, Set.mem_range_self i⟩ : Set.range r) =
      ⟨r l, Set.mem_range_self l⟩)
  choose z hz using fun i => hr i (j i) (hj i)
  have he (i : P) (g : G) : ∃ k, e.e k =
      (u i.1 g - u (j i).1 g) - (g • z i - z i) := by
    apply e.onto
    rw [sub_add_sub_comm, sub_eq_zero, sub_add_sub_comm, sub_add_sub_comm,
      ← hx, ← hx, ← smul_add, ← hz, smul_sub, smul_add, smul_add, hs.1, hs.1]
    abel
  choose b hb using he
  have inj : Function.Injective (fun i : P => (r i, b i)) := by
    intro i l h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have eq (g : G) : u i.1 g - u l.1 g = g • (z i - z l) - (z i - z l) := by
      have d := hb i g
      rw [h2, hb l g, hj' _ _ h1] at d
      rw [smul_sub]
      calc
        _ = ((u i.1 g - u (j l).1 g) - (g • z i - z i)) -
            ((u l.1 g - u (j l).1 g) - (g • z l - z l)) +
              (g • z i - g • z l - (z i - z l)) := by abel
        _ = _ := by rw [d, sub_self, zero_add]
    have hl' : i.1 = l.1 := by
      apply hi
      funext g k
      apply e.inj
      rw [← hu, ← hu, ← sub_eq_zero]
      calc
        _ = u i.1 g - u l.1 g + g • (u i.1 k - u l.1 k) -
            (u i.1 (g * k) - u l.1 (g * k)) := by rw [smul_sub]; abel
        _ = 0 := by rw [eq, eq, eq, smul_sub g (k • (z i - z l)), mul_smul]; abel
    apply Prod.ext hl'
    apply hs.2 _ _ (z i - z l)
    · intro g
      have m := eq g
      rw [hl', sub_self, eq_comm, sub_eq_zero] at m
      exact m
    have t := hz i
    rw [hj' _ _ h1, hl'] at t
    rw [sub_add_sub_comm, ← t, ← hz]; abel
  have bound := Nat.card_le_card_of_injective _ inj
  change Nat.card (I × Fin (2 ^ n)) ≤ Nat.card (Fin (2 ^ (n + 8)) × (G → Bit)) at bound
  have hb' : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, hb', Nat.card_fin, Nat.card_fin,
    ← pow_add, show n + 8 + Nat.card G = Nat.card G + 8 + n by omega, pow_add _ _ n] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

open Additive

attribute [local instance] unitsAction

variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero L]

private def fieldSign : Sign (L ≃ₐ[K] L) (Additive Lˣ) := by
  let f (b : Bit) := ofMul (if b = 0 then (1 : Lˣ) else -1)
  have cases' (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide
  have e0 : (f 0).toMul = 1 := by simp [f]
  have e1 : (f 1).toMul = -1 := by simp [f]
  have ha (x y : Bit) : f (x + y) = f x + f y := by
    apply toMul.injective
    rw [toMul_add]
    rcases cases' x with rfl | rfl <;> rcases cases' y with rfl | rfl <;>
      simp [show (1 : Bit) + 1 = 0 by decide, e0, e1]
  refine ⟨⟨⟨f, toMul.injective e0⟩, ha⟩, ?_, ?_, ?_⟩
  · intro x y h
    have eq := congrArg (fun a : Additive Lˣ => (a.toMul : L)) (show f x = f y from h)
    rcases cases' x with rfl | rfl <;> rcases cases' y with rfl | rfl <;>
      first | rfl | norm_num [e0, e1] at eq
  · intro g b
    apply toMul.injective
    apply Units.ext
    change g ((f b).toMul : L) = ((f b).toMul : L)
    rcases cases' b with rfl | rfl <;> simp [e0, e1]
  · intro a h
    have eq : (a.toMul : L) ^ 2 = 1 := by
      rw [pow_two]
      exact congrArg (fun a : Additive Lˣ => (a.toMul : L)) h
    rcases sq_eq_one_iff.mp eq with e | e
    · refine ⟨0, toMul.injective (Units.ext ?_)⟩
      change ((f 0).toMul : L) = _
      rw [e0, e, Units.val_one]
    · refine ⟨1, toMul.injective (Units.ext ?_)⟩
      change ((f 1).toMul : L) = _
      rw [e1, e, Units.val_neg, Units.val_one]

end Bounds

section GrowthOfPGroups

open Finset

open Module
private abbrev V (G : Type) := G → Bit

variable {G : Type} [Group G] {d : ℕ}

private def diff (g : G) : V G →ₗ[Bit] V G where
  toFun f x := f (x * g) - f x
  map_add' f h := by ext x; simp; abel
  map_smul' c f := by ext x; simp [mul_sub]

private def grad (s : Fin d → G) : V G →ₗ[Bit] (Fin d → V G) where
  toFun f i x := f (s i * x) - f x
  map_add' f h := by ext i x; simp; abel
  map_smul' c f := by ext i x; simp [mul_sub]

/-- Polynomial functions defined by iterated right differences. -/
private def filt (G : Type) [Group G] : ℕ → Submodule Bit (V G)
  | 0 => ⊥
  | n + 1 => ⨅ g : G, (filt G n).comap (diff g)

private def Constant (f : V G) := ∀ x, f x = f 1

private def Connected (s : Fin d → G) := ∀ f, grad s f = 0 → Constant f

private def FewRelations (s : Fin d → G) :=
  ∃ T : (Fin d → V G) →ₗ[Bit] (Fin (d + 8) → V G),
    (∀ m u, (∀ i, u i ∈ filt G m) → T u = 0 → ∃ f, grad s f = u) ∧
    (∀ u, (∀ i, Constant (u i)) → T u = 0) ∧
    (∀ u (g : G) j, diff g (T u j) = T (fun i => diff g (u i)) j)

private theorem mem_filt {f : V G} {n : ℕ} :
    f ∈ filt G (n + 1) ↔ ∀ g : G, diff g f ∈ filt G n := by
  simp only [filt, Submodule.mem_iInf, Submodule.mem_comap]

private theorem mem_one {f : V G} : f ∈ filt G 1 ↔ Constant f := by
  rw [mem_filt]
  constructor
  · intro h x
    have hx : diff x f = 0 := by simpa [filt] using h x
    simpa [diff, sub_eq_zero] using congrFun hx 1
  · intro h g
    rw [filt, Submodule.mem_bot]
    ext x
    change f (x * g) - f x = 0
    rw [h (x * g), h x, sub_self]

private theorem raise_grad {s : Fin d → G} (hs : Connected s) (n : ℕ) (f : V G)
    (h : ∀ i, grad s f i ∈ filt G n) : f ∈ filt G (n + 1) := by
  induction n generalizing f with
  | zero =>
    apply mem_one.mpr
    exact hs f (funext fun i => by simpa [filt] using h i)
  | succ n ih =>
    apply mem_filt.mpr
    intro g
    apply ih
    intro i
    have he : grad s (diff g f) i = diff g (grad s f i) := by
      ext x
      simp [grad, diff, mul_assoc]
      abel
    rw [he]
    exact mem_filt.mp (h i) g

private def forget {n r : ℕ} : (Fin r → filt G n) →ₗ[Bit] (Fin r → V G) :=
  LinearMap.pi fun i => (filt G n).subtype.comp (LinearMap.proj i)

/-- A relation map drops the filtration by one, whereas a primitive for
a gradient raises it by one. Rank - nullity gives the growth recurrence. -/
private theorem dim_est [Finite G] (s : Fin d → G) (hs : Connected s)
    (ht : FewRelations s) (n : ℕ) :
    d * finrank Bit (filt G (n + 1)) ≤
    (d + 8) * finrank Bit (filt G n) + finrank Bit (filt G (n + 2)) := by
  obtain ⟨T, hex, hc, he⟩ := ht
  have hlow (m : ℕ) (u : Fin d → V G) (hu : ∀ i, u i ∈ filt G (m + 1)) :
      ∀ j, T u j ∈ filt G m := by
    induction m generalizing u with
    | zero =>
      rw [hc u fun i => mem_one.mp (hu i)]
      exact fun _ => Submodule.zero_mem _
    | succ m ih =>
      intro j
      rw [mem_filt]
      intro g
      rw [he]
      exact ih _ (fun i => mem_filt.mp (hu i) g) j
  let B : (Fin d → filt G (n + 1)) →ₗ[Bit] (Fin (d + 8) → filt G n) :=
    LinearMap.pi fun j => LinearMap.codRestrict (filt G n)
      ((LinearMap.proj j).comp (T.comp forget)) (fun u => hlow n _ (fun i => (u i).2) j)
  let A := (grad s).comp (filt G (n + 2)).subtype
  let C : LinearMap.ker B →ₗ[Bit] (Fin d → V G) := forget.comp (LinearMap.ker B).subtype
  have hinj : Function.Injective C := by
    intro u v h
    exact Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  have hle : LinearMap.range C ≤ LinearMap.range A := by
    rintro _ ⟨u, rfl⟩
    have bu : B u.val = 0 := u.property
    have hzero : T (C u) = 0 := funext fun j => congrArg Subtype.val (congrFun bu j)
    obtain ⟨f, hf⟩ := hex (n + 1) (C u) (fun i => (u.val i).2) hzero
    have hh : f ∈ filt G (n + 2) := by
      apply raise_grad hs (n + 1)
      intro i
      rw [hf]
      exact (u.val i).2
    exact ⟨⟨f, hh⟩, hf⟩
  have hker : finrank Bit (LinearMap.ker B) ≤ finrank Bit (filt G (n + 2)) := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact (Submodule.finrank_mono hle).trans A.finrank_range_le
  have h := Nat.add_le_add (LinearMap.range B).finrank_le hker
  rw [B.finrank_range_add_finrank_ker] at h
  simpa only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h

private theorem gs [Finite G] (s : Fin d → G) (hd : 8 ≤ d) (hs : Connected s)
    (ht : FewRelations s) : False := by
  let a (n : ℕ) := finrank Bit (filt G n)
  have h0 : a 0 = 0 := by unfold a; rw [filt]; exact finrank_bot _ _
  have h1 : 0 < a 1 := by
    apply Module.finrank_pos_iff.mpr
    let u : filt G 1 := ⟨fun _ => 1, mem_one.mpr (fun _ => rfl)⟩
    refine ⟨u, 0, ?_⟩
    intro he
    exact one_ne_zero (show (1 : Bit) = 0 from congrFun (congrArg Subtype.val he) 1)
  have hg (n : ℕ) : 4 * a n < a (n + 1) := by
    induction n with
    | zero => rw [h0, mul_zero]; exact h1
    | succ n ih =>
      change 4 * a (n + 1) < a (n + 2)
      have hv : d * a (n + 1) ≤ (d + 8) * a n + a (n + 2) := dim_est s hs ht n
      have h' := Nat.mul_le_mul_left (d - 8) (show a n ≤ a (n + 1) by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at h'
      rw [Nat.add_mul] at hv
      have := Nat.mul_le_mul_right (a (n + 1)) hd
      omega
  have hu (n : ℕ) : n ≤ a n := by
    induction n with
    | zero => omega
    | succ n ih => have := hg n; omega
  have := (hu (finrank Bit (V G) + 1)).trans (Submodule.finrank_le _)
  omega

/-- Upper bound on the rank of the second cohomology group, expressed by
linear tests on inhomogeneous two - cocycles with trivial coefficients. -/
private def H2Bound (G : Type) [Group G] (r : ℕ) :=
  ∃ D : (G → V G) →ₗ[Bit] (Fin r → Bit), ∀ c : G → V G,
    (∀ x y z, c x (y * z) + c y z = c (x * y) z + c x y) → D c = 0 →
      ∃ f : V G, ∀ x y, c x y = f (x * y) - f x - f y

private def Independent (s : Fin d → G) :=
  ∀ a : Fin d → Bit, ∃ f : V G, ∀ i x, f (s i * x) - f x = a i

private abbrev E (G : Type) (d : ℕ) := Fin d → V G

private def shift (g : G) : E G d →ₗ[Bit] E G d where
  toFun u i x := u i (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def delta (g : G) : E G d →ₗ[Bit] E G d := shift g - LinearMap.id

private theorem split_grad (s : Fin d → G) :
    ∃ p : E G d →ₗ[Bit] V G, ∀ f, grad s (p (grad s f)) = grad s f := by
  let F := grad s
  obtain ⟨j, hj⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  obtain ⟨p, hp⟩ := j.exists_extend
  refine ⟨p, fun f => ?_⟩
  have he : p (F f) = j (F.rangeRestrict f) := DFunLike.congr_fun hp (F.rangeRestrict f)
  change F (p (F f)) = F f
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hj (F.rangeRestrict f))

private def coc (p : E G d →ₗ[Bit] V G) : E G d →ₗ[Bit] (G → V G) where
  toFun u x y := p (delta y u) x - p (delta y u) 1
  map_add' u v := by ext x y; simp; abel
  map_smul' a u := by ext x y; simp [mul_sub]

private theorem of_exact_deltas {s : Fin d → G} (hs : Connected s) (hi : Independent s)
    (p : E G d →ₗ[Bit] V G) (hp : ∀ f, grad s (p (grad s f)) = grad s f)
    (u : E G d) (h : ∀ g, ∃ f, grad s f = delta g u)
    (D : (G → V G) →ₗ[Bit] (Fin (d + 8) → Bit))
    (hD : ∀ c, (∀ x y z, c x (y * z) + c y z = c (x * y) z + c x y) → D c = 0 →
      ∃ f : V G, ∀ x y, c x y = f (x * y) - f x - f y)
    (hz : D (coc p u) = 0) : ∃ f, grad s f = u := by
  let P := fun y => p (delta y u)
  have hg (y : G) : grad s (P y) = delta y u := by
    obtain ⟨f, hf⟩ := h y
    unfold P
    rw [← hf, hp]
  have hg' (y : G) (i : Fin d) (x : G) :
      P y (s i * x) - P y x = u i (x * y) - u i x :=
    congrFun (congrFun (hg y) i) x
  have hcc (x y z : G) : coc p u x (y * z) + coc p u y z =
      coc p u (x * y) z + coc p u x y := by
    let w := fun a => P (y * z) a - P z (a * y) - P y a
    have hw : grad s w = 0 := by
      ext i a
      change w (s i * a) - w a = 0
      unfold w
      rw [mul_assoc]
      have ht := hg' (y * z) i a
      rw [← mul_assoc] at ht
      linear_combination ht - hg' z i (a * y) - hg' y i a
    have ha := hs w hw x
    simp only [w, one_mul] at ha
    change P (y * z) x - P (y * z) 1 + (P z y - P z 1) =
      P z (x * y) - P z 1 + (P y x - P y 1)
    linear_combination ha
  obtain ⟨f, hf⟩ := hD _ hcc hz
  obtain ⟨f', hf'⟩ := hi (fun i => u i 1 - f (s i))
  refine ⟨f + f', ?_⟩
  ext i x
  have ht := hg' x i 1
  rw [mul_one, one_mul] at ht
  have he : P x (s i) - P x 1 = _ := hf (s i) x
  change (f (s i * x) + f' (s i * x)) - (f x + f' x) = u i x
  linear_combination ht - he + hf' i x

private theorem few_of_h2 {s : Fin d → G} (hs : Connected s) (hi : Independent s)
    (h₂ : H2Bound G (d + 8)) : FewRelations s := by
  obtain ⟨p, hp⟩ := split_grad s
  obtain ⟨D, hD⟩ := h₂
  let T : E G d →ₗ[Bit] E G (d + 8) :=
    LinearMap.pi fun j => LinearMap.pi fun g =>
      (LinearMap.proj j).comp (D.comp ((coc p).comp (shift g)))
  have hshift (u : E G d) (g : G) (j : Fin (d + 8)) :
      diff g (T u j) = T (delta g u) j := by
    ext x
    have hr : shift x (delta g u) = shift (x * g) u - shift x u := by
      ext i z
      change u i (z * x * g) - u i (z * x) = u i (z * (x * g)) - u i (z * x)
      rw [mul_assoc]
    change D (coc p (shift (x * g) u)) j - D (coc p (shift x u)) j =
      D (coc p (shift x (delta g u))) j
    rw [hr, map_sub, map_sub]; rfl
  refine ⟨T, ?_, ?_, hshift⟩
  · intro m
    induction m with
    | zero =>
      intro u hu _
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact (funext fun i => (show u i = 0 by simpa [filt] using hu i)).symm
    | succ m ih =>
      intro u hu ht
      apply of_exact_deltas hs hi p hp u _ D hD
      · have he : shift 1 u = u := by ext i x; change u i (x * 1) = _; rw [mul_one]
        rw [← he] at *
        exact funext fun j => congrFun (congrFun ht j) 1
      · intro g
        apply ih (delta g u) (fun i => mem_filt.mp (hu i) g)
        ext j x
        rw [← hshift, ht]; simp
  · intro u hu
    ext j g
    have hzero : coc p (shift g u) = 0 := by
      ext x y
      have he : delta y (shift g u) = 0 := by
        ext i z
        change u i (z * y * g) - u i (z * g) = 0
        rw [hu i _, hu i (z * g), sub_self]
      change p (delta y (shift g u)) x - p (delta y (shift g u)) 1 = 0
      rw [he, map_zero]; simp
    change D (coc p (shift g u)) j = 0
    rw [hzero, map_zero]; rfl

private def chars (G : Type) [Group G] : Submodule Bit (V G) where
  carrier := {f | ∀ x y, f (x * y) = f x + f y}
  add_mem' := by
    intro f h hf hh x y
    change f (x * y) + h (x * y) = f x + h x + (f y + h y)
    rw [hf x y, hh x y]; abel
  zero_mem' := by intro x y; simp
  smul_mem' := by
    intro b f hf x y
    change b * f (x * y) = b * f x + b * f y
    rw [hf x y, mul_add]

private def number (G : Type) [Group G] := finrank Bit (chars G)

omit [Group G] in
private theorem coords [Finite G] (n : ℕ) (W : Submodule Bit (V G)) (hn : finrank Bit W = n) :
    ∃ s : Fin n → G, ∀ f ∈ W, (∀ i, f (s i) = 0) → f = 0 := by
  induction n generalizing W with
  | zero =>
    have : Subsingleton W := not_nontrivial_iff_subsingleton.mp (fun hh =>
      (Module.finrank_pos_iff.mpr hh : 0 < finrank Bit W).ne' hn)
    exact ⟨Fin.elim0, fun f hf _ => congrArg Subtype.val
      (Subsingleton.elim (⟨f, hf⟩ : W) 0)⟩
  | succ n ih =>
    have hn' : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < finrank Bit W)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨x, hx⟩ : ∃ x, w.val x ≠ 0 := by
      by_contra! h
      exact hw (Subtype.ext (funext h))
    let p : W →ₗ[Bit] Bit := (LinearMap.proj x).comp W.subtype
    have hp : p ≠ 0 := fun e => hx (DFunLike.congr_fun e w)
    have ht : finrank Bit ((LinearMap.ker p).map W.subtype) = n := by
      rw [Submodule.finrank_map_subtype_eq]
      have := Module.Dual.finrank_ker_add_one_of_ne_zero hp
      omega
    obtain ⟨s, hs⟩ := ih _ ht
    refine ⟨Fin.cons x s, ?_⟩
    intro f hf he
    apply hs
    · exact ⟨⟨f, hf⟩, LinearMap.mem_ker.mpr (by simpa [p] using he 0), rfl⟩
    · intro i; simpa using he i.succ

private def testSpace (s : Fin d → G) : Submodule Bit (V G) :=
  (LinearMap.ker (grad s)) ⊓ LinearMap.ker (LinearMap.proj 1)

private def act (s : Fin d → G) (g : G) (u : testSpace s) : testSpace s := by
  refine ⟨fun x => u.val (x * g) - u.val g, ?_, ?_⟩
  · apply LinearMap.mem_ker.mpr
    ext i x
    have h : grad s u.val = 0 := u.prop.1
    have he : u.val (s i * (x * g)) - u.val (x * g) = 0 := congrFun (congrFun h i) (x * g)
    change (u.val (s i * x * g) - u.val g) - (u.val (x * g) - u.val g) = 0
    rwa [mul_assoc, sub_sub_sub_cancel_right]
  · change u.val (1 * g) - u.val g = 0
    simp

/-- A nonconstant function invariant under the chosen generators produces a
nonzero character vanishing there, by the fixed point theorem for 2 - groups. -/
private theorem connected_of_coords [Finite G] (hg : IsPGroup 2 G) (s : Fin d → G)
    (hs : ∀ f ∈ chars G, (∀ i, f (s i) = 0) → f = 0) : Connected s := by
  let _ : MulAction G (testSpace s) :=
    { smul := act s
      one_smul := by
        intro u
        have h : u.val 1 = 0 := u.prop.2
        exact Subtype.ext (funext fun x => by change u.val (x * 1) - u.val 1 = u.val x; simp [h])
      mul_smul := by
        intro g h u
        apply Subtype.ext
        ext x
        change u.val (x * (g * h)) - u.val (g * h) =
          (u.val (x * g * h) - u.val h) - (u.val (g * h) - u.val h)
        rw [mul_assoc, sub_sub_sub_cancel_right] }
  intro f hf
  by_contra hn
  let u : testSpace s := ⟨fun x => f x - f 1, by
    constructor
    · apply LinearMap.mem_ker.mpr
      ext i x
      change (f (s i * x) - f 1) - (f x - f 1) = 0
      rw [sub_sub_sub_cancel_right]; exact congrFun (congrFun hf i) x
    · change f 1 - f 1 = 0; simp⟩
  have hu : u ≠ 0 := by
    intro eq
    exact hn (fun x => sub_eq_zero.mp (congrFun (congrArg Subtype.val eq) x))
  have : Nontrivial (testSpace s) := ⟨u, 0, hu⟩
  have hcard : 2 ∣ Nat.card (testSpace s) := by
    let _ := Fintype.ofFinite (testSpace s)
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Bit), ZMod.card]
    exact dvd_pow_self _ (Module.finrank_pos.ne')
  have hz : (0 : testSpace s) ∈ MulAction.fixedPoints G (testSpace s) := by
    intro g
    apply Subtype.ext
    ext x
    exact sub_zero (0 : Bit)
  obtain ⟨v, hv, hne⟩ :=
    hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point (testSpace s) hcard hz
  apply hne.symm
  apply Subtype.ext
  apply hs v.val
  · intro x y
    have he : v.val (x * y) - v.val y = v.val x := congrFun (congrArg Subtype.val (hv y)) x
    exact sub_eq_iff_eq_add.mp he
  · intro i
    have h : grad s v.val = 0 := v.prop.1
    have hv1 : v.val 1 = 0 := v.prop.2
    have he : v.val (s i * 1) - v.val 1 = 0 := congrFun (congrFun h i) 1
    simpa [hv1] using he

private theorem gs_card [Finite G] (hg : IsPGroup 2 G) (hd : 8 ≤ number G)
    (hr : H2Bound G (number G + 8)) : False := by
  obtain ⟨s, hs⟩ := coords (number G) (chars G) rfl
  have hc := connected_of_coords hg s hs
  apply gs s hd hc
  apply few_of_h2 hc _ hr
  let e : chars G →ₗ[Bit] (Fin (number G) → Bit) :=
    LinearMap.pi fun i => (LinearMap.proj (s i)).comp (chars G).subtype
  have he : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro x hx
    exact Subtype.ext (hs x.val x.prop (congrFun hx))
  have he' : Function.Surjective e :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_pi, Fintype.card_fin]; rfl : finrank Bit (chars G) =
        finrank Bit (Fin (number G) → Bit))).mp he
  intro a
  obtain ⟨f, rfl⟩ := he' a
  exact ⟨f.val, fun i x => by rw [f.prop (s i) x, add_sub_cancel_right]; rfl⟩

/-- Inhomogeneous two - cocycles for the trivial action. -/
private def cycles (G : Type) [Group G] : Submodule Bit (G → V G) where
  carrier := {c | ∀ x y z, c x (y * z) + c y z = c (x * y) z + c x y}
  zero_mem' := by intro x y z; simp
  add_mem' := by
    intro f h hf hh x y z
    simp only [Pi.add_apply]
    linear_combination hf x y z + hh x y z
  smul_mem' := by
    intro a f hf x y z
    simp only [Pi.smul_apply, ← smul_add, hf x y z]

private def boundary (G : Type) [Group G] : V G →ₗ[Bit] cycles G where
  toFun f := ⟨fun x y => f (x * y) - f x - f y, by
    intro x y z
    simp only [mul_assoc]
    abel⟩
  map_add' f g := by apply Subtype.ext; ext x y; simp; abel
  map_smul' a f := by apply Subtype.ext; ext x y; simp [mul_sub]

private theorem bound_of_cycles [Finite G]
    (h : finrank Bit (cycles G) ≤ Nat.card G + 8) : H2Bound G (number G + 8) := by
  let B := LinearMap.range (boundary G)
  have hk : LinearMap.ker (boundary G) = chars G := by
    ext f
    rw [LinearMap.mem_ker]
    constructor
    · intro he x y
      have hv : f (x * y) - f x - f y = 0 := congrFun (congrFun (congrArg Subtype.val he) x) y
      rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hv
      exact hv
    · intro hf
      apply Subtype.ext
      ext x y
      change f (x * y) - f x - f y = 0
      rw [hf x y]; abel
  have hb : finrank Bit B + number G = Nat.card G := by
    let _ := Fintype.ofFinite G
    have he := (boundary G).finrank_range_add_finrank_ker
    rw [hk, Module.finrank_pi, ← Nat.card_eq_fintype_card] at he
    exact he
  have hd : finrank Bit (cycles G ⧸ B) ≤ finrank Bit (Fin (number G + 8) → Bit) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    have := B.finrank_quotient_add_finrank
    omega
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨D, hD⟩ := (j.comp B.mkQ).exists_extend
  refine ⟨D, ?_⟩
  intro c hc he
  let u : cycles G := ⟨c, hc⟩
  have hzero : B.mkQ u = 0 := by
    apply hj
    rw [map_zero]
    exact (DFunLike.congr_fun hD u).symm.trans he
  have hu : u ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hzero
  obtain ⟨f, hf⟩ := hu
  exact ⟨f, fun x y => congrFun (congrFun (congrArg Subtype.val hf.symm) x) y⟩

/-- Finite 2 - groups with at least eight independent mod - two characters
have more than `|G| + 8` independent two - cocycles. -/
private theorem gs_cycles [Finite G] (hg : IsPGroup 2 G) (hd : 8 ≤ number G) :
    Nat.card G + 8 < finrank Bit (cycles G) :=
  lt_of_not_ge fun h => gs_card hg hd (bound_of_cycles h)

end GrowthOfPGroups

section Assembly

open Additive

attribute [local instance] unitsAction

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private def inside (L : Type) [Field L] [Algebra K L] (s : Kˣ) : Additive Lˣ :=
  ofMul (Units.map (algebraMap K L).toMonoidHom s)

private theorem inside_separate [FiniteDimensional K L] [IsGalois K L] {I : Type} {s : I → Kˣ}
    (hs : ∀ i j, ∀ z : K, (s i : K) = s j * z ^ 2 → i = j) :
    Separate (L ≃ₐ[K] L) (fun i => inside L (s i)) := by
  constructor
  · intro i g
    apply toMul.injective
    exact Units.ext (g.commutes _)
  intro i j z hz he
  have hf (g : L ≃ₐ[K] L) : g (z.toMul : L) = (z.toMul : L) :=
    congrArg (fun v : Additive Lˣ => (v.toMul : L)) (hz g)
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr hf
  apply hs i j a
  apply (algebraMap K L).injective
  rw [map_mul, map_pow, ha, sq, mul_comm]
  exact congrArg (fun v : Additive Lˣ => (v.toMul : L)) (sub_eq_iff_eq_add.mp he)

private theorem half {a : Additive Lˣ} {z : L} (h : (a.toMul : L) = z ^ 2) : ∃ y, a = y + y :=
  ⟨ofMul (Units.mk0 z fun e => a.toMul.ne_zero (by rw [h, e, zero_pow two_ne_zero])),
    toMul.injective (Units.ext (h.trans (sq z)))⟩

/-- In characteristic zero, no finite Galois 2-extension satisfies the genus, norm and class
conditions together. -/
theorem false_of_radicands_of_norms_of_classes [CharZero L] [FiniteDimensional K L] [IsGalois K L]
    (hg : IsPGroup 2 (L ≃ₐ[K] L))
    (hgenus : ∃ s : Fin 256 → Kˣ, (∀ i j, ∀ z : K, (s i : K) = s j * z ^ 2 → i = j) ∧
      ∀ i, ∃ y : L, algebraMap K L (s i) = y ^ 2)
    (hnorm : ∃ v : Set (Lˣ →* Multiplicative ℤ), ∀ H J : Subgroup (L ≃ₐ[K] L), H ≤ J →
      H.relIndex J = 2 → ∀ t ∈ J, t ∉ H → ∀ a : Lˣ, (∀ g ∈ J, g • a = a) →
        (∀ f ∈ v, ∀ g ∈ J, g ∉ H → (∀ z : Lˣ, f (g • z) = f z) → Even (f a).toAdd) →
          ∃ z : Lˣ, (∀ g ∈ H, g • z = z) ∧ a = z * t • z)
    (hclass : ∀ (I : Type) [Finite I] (x : I → Lˣ),
      (∀ i, ∀ g : L ≃ₐ[K] L, ∃ y : L, g (x i : L) = x i * y ^ 2) →
        ∃ (n : ℕ) (s : Fin (2 ^ n) → Kˣ), (∀ i j, ∀ z : K, (s i : K) = s j * z ^ 2 → i = j) ∧
          ∃ r : I × Fin (2 ^ n) → Fin (2 ^ (n + 8)), ∀ p q, r p = r q → ∃ z : L,
            (x p.1 : L) * algebraMap K L (s p.2) / (x q.1 * algebraMap K L (s q.2)) = z ^ 2) :
    False := by
  let G := L ≃ₐ[K] L
  have hk : Nat.card Bit = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card _
  have hgenus' : Genus G (Additive Lˣ) := by
    obtain ⟨s, hs, hy⟩ := hgenus
    exact ⟨_, inside_separate hs, fun i => half (hy i).choose_spec⟩
  have hclass' : LocalBound G (Additive Lˣ) := by
    intro I _ x hx
    obtain ⟨n, s, hs, r, hr⟩ := hclass I (fun i => (x i).toMul) (fun i g => by
      obtain ⟨y, hy⟩ := hx i g
      refine ⟨(y.toMul : L), ?_⟩
      rw [sq, mul_comm]
      exact congrArg (fun v : Additive Lˣ => (v.toMul : L)) (sub_eq_iff_eq_add.mp hy))
    refine ⟨n, _, inside_separate hs, r, fun p q h => ?_⟩
    obtain ⟨z, hz⟩ := hr p q h
    refine half (z := z) ?_
    rw [← hz, toMul_sub, Units.val_div_eq_div_val]
    rfl
  have hnorm' : ∃ v, NormLaw G (Additive Lˣ) v := by
    obtain ⟨v, hv⟩ := hnorm
    refine ⟨MonoidHom.toAdditiveLeft '' v, ?_⟩
    intro H J hHJ hi t ht nt a ha he
    obtain ⟨z, hz, hz'⟩ := hv H J hHJ hi t ht nt a.toMul (fun g hg => congrArg toMul (ha g hg))
      (fun f hf g hg ng hfg => he _ (Set.mem_image_of_mem _ hf) g hg ng
        fun z => congrArg Multiplicative.toAdd (hfg z.toMul))
    exact ⟨ofMul z, fun g hg => congrArg ofMul (hz g hg), congrArg ofMul hz'⟩
  have hlow : 8 ≤ number G := by
    obtain ⟨f, hf, hh⟩ := lower (fieldSign K L) hgenus'
    let q : Fin 256 → chars G := fun i => ⟨f i, hh i⟩
    have he := Nat.card_le_card_of_injective q (fun i j hij => hf (congrArg Subtype.val hij))
    rw [Nat.card_fin, Module.natCard_eq_pow_finrank (K := Bit), hk] at he
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  have hupp : Module.finrank Bit (cycles G) ≤ Nat.card G + 8 := by
    obtain ⟨v, hv⟩ := hnorm'
    have he := upper (fieldSign K L) hg hilbert hv hclass'
      (fun u : cycles G => u.val) Subtype.val_injective (fun u => u.prop)
    rw [Module.natCard_eq_pow_finrank (K := Bit), hk] at he
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  exact (gs_cycles hg hlow).not_ge hupp

end Assembly

end

end MathlibExt.NumberTheory.MartinetTotallyRealTowers.Internal
