/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Atoms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Infinite groups with exactly three maximal subgroups

G. M. Bergman's question is whether an infinite finitely generated group can have only finitely
many maximal subgroups. It can, and three is a possible number: `threeMaximalSubgroupsFinite` is
the proposition that no infinite finitely generated group has exactly three maximal subgroups, and
`threeMaximalSubgroupsFinite_refuted` disproves it.

Kourovka Notebook, 21st issue, Problem 17.17 (not read; unverified).

UnsolvedMath record UM-00701319 (`KOU-17.17`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

M. Ershov and A. Jaikin-Zapirain, Groups of positive weighted deficiency and their applications,
J. Reine Angew. Math. 677 (2013), 71-134, Section 7 (not read; unverified).
-/

namespace MathlibExt.GroupTheory.ThreeMaximalSubgroupsInfiniteKourovka17Problem17Wanted

open Module (finrank)

/-- **Bergman's question for three maximal subgroups.** The proposition that no infinite finitely
generated group has exactly three maximal subgroups, where a maximal subgroup is a coatom of the
lattice of subgroups. G. M. Bergman asked more generally whether an infinite finitely generated
group can have only finitely many of them. -/
@[expose] public def threeMaximalSubgroupsFinite : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → {M : Subgroup G | IsCoatom M}.ncard = 3 → Finite G

section Polynomial

variable {Γ : Type} [Group Γ]

-- Right translation of functions on a group.
private def shift (g : Γ) : (Γ → ZMod 2) →ₗ[ZMod 2] (Γ → ZMod 2) :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) (· * g)

private theorem shift_apply (g : Γ) (f : Γ → ZMod 2) (u : Γ) : shift g f u = f (u * g) := rfl

private theorem shift_one (f : Γ → ZMod 2) : shift 1 f = f := by
  ext; simp [shift_apply]

private theorem shift_mul (g h : Γ) (f : Γ → ZMod 2) : shift (g * h) f = shift g (shift h f) := by
  ext; simp [shift_apply, mul_assoc]

variable (Γ) in
-- The functions that any `n` successive differences kill: those of degree less than `n`.
private def poly : ℕ → Submodule (ZMod 2) (Γ → ZMod 2)
  | 0 => ⊥
  | n + 1 => ⨅ g, (poly n).comap (shift g - LinearMap.id)

private theorem mem_poly_succ {n : ℕ} {f : Γ → ZMod 2} :
    f ∈ poly Γ (n + 1) ↔ ∀ g, shift g f - f ∈ poly Γ n := by
  simp [poly]

private theorem poly_mono : Monotone (poly Γ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => exact bot_le
  | succ n ih => exact fun f hf => mem_poly_succ.2 fun g => ih (mem_poly_succ.1 hf g)

private theorem shift_mem_poly {n : ℕ} {f : Γ → ZMod 2} (hf : f ∈ poly Γ n) (g : Γ) :
    shift g f ∈ poly Γ n := by
  simpa using add_mem (mem_poly_succ.1 (poly_mono n.le_succ hf) g) hf

-- The elements whose translations change `f` only by members of a translation-invariant space.
private def stab (U : Submodule (ZMod 2) (Γ → ZMod 2)) (hU : ∀ g, ∀ f ∈ U, shift g f ∈ U)
    (f : Γ → ZMod 2) : Subgroup Γ where
  carrier := {g | shift g f - f ∈ U}
  one_mem' := by simp [shift_one]
  mul_mem' {g h} hg hh := by
    have : shift (g * h) f - f = shift g (shift h f - f) + (shift g f - f) := by
      rw [shift_mul, map_sub, sub_add_sub_cancel]
    rw [Set.mem_ofPred_eq, this]
    exact add_mem (hU g _ hh) hg
  inv_mem' {g} hg := by
    have : shift g⁻¹ f - f = -shift g⁻¹ (shift g f - f) := by
      rw [map_sub, ← shift_mul, inv_mul_cancel, shift_one, neg_sub]
    rw [Set.mem_ofPred_eq, this]
    exact neg_mem (hU g⁻¹ _ hg)

private theorem mem_stab {U : Submodule (ZMod 2) (Γ → ZMod 2)}
    {hU : ∀ g, ∀ f ∈ U, shift g f ∈ U} {f : Γ → ZMod 2} {g : Γ} :
    g ∈ stab U hU f ↔ shift g f - f ∈ U := Iff.rfl

variable (Γ) in
-- The elements whose differences lower every degree by at least `n`.
private def deep (n : ℕ) : Subgroup Γ :=
  ⨅ (m : ℕ) (f : poly Γ (m + n)), stab (poly Γ m) (fun g _ h => shift_mem_poly h g) f

private theorem mem_deep {n : ℕ} {g : Γ} :
    g ∈ deep Γ n ↔ ∀ m, ∀ f ∈ poly Γ (m + n), shift g f - f ∈ poly Γ m := by
  simp [deep, Subgroup.mem_iInf, mem_stab]

private instance deep_normal (n : ℕ) : (deep Γ n).Normal where
  conj_mem d hd g := mem_deep.2 fun m f hf => by
    have h := shift_mem_poly (mem_deep.1 hd m _ (shift_mem_poly hf g⁻¹)) g
    rwa [map_sub, ← shift_mul, ← shift_mul, ← shift_mul, mul_inv_cancel, shift_one] at h

private theorem commutator_mem_deep {n : ℕ} {d : Γ} (hd : d ∈ deep Γ n) (g : Γ) :
    d * g * (g * d)⁻¹ ∈ deep Γ (n + 1) := mem_deep.2 fun m f hf => by
  obtain ⟨e, rfl⟩ : ∃ e, f = shift (g * d) e :=
    ⟨shift (g * d)⁻¹ f, by rw [← shift_mul, mul_inv_cancel, shift_one]⟩
  have he : e ∈ poly Γ (m + n + 1) := by
    have h := shift_mem_poly hf (g * d)⁻¹
    rwa [← shift_mul, inv_mul_cancel, shift_one, ← add_assoc] at h
  have h₁ := mem_deep.1 hd m _ (mem_poly_succ.1 he g)
  have h₂ := mem_poly_succ.1 (mem_deep.1 hd (m + 1) e (by rwa [add_right_comm])) g
  convert sub_mem h₁ h₂ using 1
  rw [← shift_mul, inv_mul_cancel_right, shift_mul, shift_mul, map_sub, map_sub]
  abel

private theorem mul_self_mem_deep {n : ℕ} {d : Γ} (hd : d ∈ deep Γ n) :
    d * d ∈ deep Γ (n + 1) := mem_deep.2 fun m f hf => by
  convert mem_poly_succ.1 (mem_deep.1 hd (m + 1) f (by rwa [add_right_comm, add_assoc])) d using 1
  ext u
  simp only [Pi.sub_apply, shift_apply, mul_assoc]
  linear_combination (f (u * d) - f u) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

-- A subgroup that lies in no proper subgroup containing all squares supplements each `deep Γ n`.
private theorem sup_deep_eq_top {H : Subgroup Γ}
    (hH : ∀ L : Subgroup Γ, H ≤ L → (∀ g, g * g ∈ L) → L = ⊤) (n : ℕ) : H ⊔ deep Γ n = ⊤ := by
  induction n with
  | zero =>
    exact eq_top_iff.2 <| le_sup_of_le_right fun g _ => (mem_deep (n := 0)).2 fun m f hf =>
      sub_mem (shift_mem_poly hf g) hf
  | succ n ih =>
    refine hH _ le_sup_left fun g => ?_
    obtain ⟨h, hh, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
      (ih ▸ Subgroup.mem_top g : g ∈ H ⊔ deep Γ n)
    rw [show h * d * (h * d) = h * h * ((d * h⁻¹ * (h⁻¹ * d)⁻¹)⁻¹ * (d * d)) by group]
    exact Subgroup.mul_mem_sup (mul_mem hh hh)
      (mul_mem (inv_mem (commutator_mem_deep hd _)) (mul_self_mem_deep hd))

end Polynomial

section Growth

private abbrev F := FreeGroup Bool

variable {r : ℕ → F}

variable (r) in
private abbrev relations : Subgroup F := Subgroup.normalClosure (Set.range r)

variable (r) in
-- The functions that come from the group with relators `r`.
private def periodic : Submodule (ZMod 2) (F → ZMod 2) :=
  ⨅ g ∈ relations r, LinearMap.ker (shift g - LinearMap.id)

private theorem mem_periodic {f : F → ZMod 2} :
    f ∈ periodic r ↔ ∀ g ∈ relations r, shift g f = f := by
  simp [periodic, sub_eq_zero]

private theorem shift_mem_periodic (g : F) (f : F → ZMod 2) (hf : f ∈ periodic r) :
    shift g f ∈ periodic r := mem_periodic.2 fun s hs => by
  have h := mem_periodic.1 hf (g⁻¹ * s * g)
    (by simpa using Subgroup.normalClosure_normal.conj_mem s hs g⁻¹)
  rw [← shift_mul, show s * g = g * (g⁻¹ * s * g) by group, shift_mul, h]

-- A function fixed by the relators is periodic if all its differences are.
private theorem periodic_of_fixed {f : F → ZMod 2} (h : ∀ i, shift (r i) f = f)
    (h' : ∀ g, shift g f - f ∈ periodic r) : f ∈ periodic r := by
  have hle : relations r ≤ stab ⊥ (by simp) f := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨_, ⟨i, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hg
    obtain ⟨c, rfl⟩ := isConj_iff.1 hc
    have h₁ := mem_periodic.1 (h' c⁻¹) (r i) (Subgroup.subset_normalClosure ⟨i, rfl⟩)
    rw [map_sub, h, sub_left_inj] at h₁
    rw [SetLike.mem_coe, mem_stab, Submodule.mem_bot, shift_mul, shift_mul, h₁, ← shift_mul,
      mul_inv_cancel, shift_one, sub_self]
  exact mem_periodic.2 fun g hg => sub_eq_zero.1 (hle hg)

private theorem shift_sub_mem {U : Submodule (ZMod 2) (F → ZMod 2)}
    (hU : ∀ g, ∀ f ∈ U, shift g f ∈ U) {f : F → ZMod 2}
    (h : ∀ j, shift (.of j) f - f ∈ U) (g : F) : shift g f - f ∈ U := by
  have hle : (⊤ : Subgroup F) ≤ stab U hU f := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact h j
  exact hle (Subgroup.mem_top g)

-- On a free group, the differences along the generators can be prescribed.
private theorem exists_primitive (c : ZMod 2) (φ : Bool → F → ZMod 2) :
    ∃ f : F → ZMod 2, f 1 = c ∧ ∀ j, shift (.of j) f - f = φ j := by
  let σ (j : Bool) : Equiv.Perm (F × ZMod 2) :=
    { toFun p := (p.1 * .of j, p.2 + φ j p.1)
      invFun p := (p.1 * (.of j)⁻¹, p.2 - φ j (p.1 * (.of j)⁻¹))
      left_inv p := by simp
      right_inv p := by simp }
  let A : F →* (Equiv.Perm (F × ZMod 2))ᵐᵒᵖ := FreeGroup.lift fun j => .op (σ j)
  have hA (g : F) : ∀ p, ((A g).unop p).1 = p.1 * g := by
    induction g using FreeGroup.induction_on with
    | one => simp
    | of j => simp [A, σ]
    | inv_of j _ => simp [A, σ, Equiv.Perm.inv_def]
    | mul x y hx hy => simp [hx, hy, mul_assoc]
  refine ⟨fun g => ((A g).unop (1, c)).2, by simp, fun j => ?_⟩
  ext u
  have : (A (.of j)).unop = σ j := by simp [A]
  simp [shift_apply, this, σ, hA]

variable (r) in
-- The functions of degree less than `n` that come from the group with relators `r`.
private def low (n : ℕ) : Submodule (ZMod 2) (F → ZMod 2) := poly F n ⊓ periodic r

variable (r) in
-- The functions of degree at most `n` whose differences are periodic.
private def pre (n : ℕ) : Submodule (ZMod 2) (F → ZMod 2) :=
  poly F (n + 1) ⊓ ⨅ g, (periodic r).comap (shift g - LinearMap.id)

private theorem mem_pre {n : ℕ} {f : F → ZMod 2} :
    f ∈ pre r n ↔ f ∈ poly F (n + 1) ∧ ∀ g, shift g f - f ∈ periodic r := by
  simp [pre]

variable (r) in
-- The value at the identity and the differences along the generators.
private def grad (n : ℕ) : pre r n →ₗ[ZMod 2] ZMod 2 × (Bool → low r n) :=
  (LinearMap.proj 1 ∘ₗ (pre r n).subtype).prod <| LinearMap.pi fun j =>
    ((shift (.of j) - LinearMap.id) ∘ₗ (pre r n).subtype).codRestrict (low r n) fun f =>
      ⟨mem_poly_succ.1 (mem_pre.1 f.2).1 _, (mem_pre.1 f.2).2 _⟩

private theorem grad_bijective (n : ℕ) : Function.Bijective (grad r n) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, hf⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₃ := shift_sub_mem (U := ⊥) (by simp) (f := f) fun j =>
      (Submodule.mem_bot _).2 (congrArg Subtype.val (congrFun h₂ j))
    ext g
    have h₄ := congrFun ((Submodule.mem_bot _).1 (h₃ g)) 1
    have h₅ : f 1 = 0 := h₁
    simpa [shift_apply, h₅] using h₄
  · rintro ⟨c, φ⟩
    obtain ⟨f, h₁, h₂⟩ := exists_primitive c fun j => φ j
    exact ⟨⟨f, mem_pre.2 ⟨mem_poly_succ.2 (shift_sub_mem (fun g f hf => shift_mem_poly hf g)
      fun j => h₂ j ▸ (φ j).2.1), shift_sub_mem shift_mem_periodic fun j => h₂ j ▸ (φ j).2.2⟩⟩,
      Prod.ext h₁ (funext fun j => Subtype.ext (h₂ j))⟩

private instance finite_low (n : ℕ) : Module.Finite (ZMod 2) (low r n) := by
  induction n with
  | zero => exact Submodule.finiteDimensional_of_le (S₂ := ⊥) inf_le_left
  | succ n ih =>
    have := Module.Finite.of_injective (grad r n) (grad_bijective n).1
    exact Submodule.finiteDimensional_of_le (S₂ := pre r n) fun f hf =>
      mem_pre.2 ⟨hf.1, fun g => sub_mem (shift_mem_periodic g f hf.2) hf.2⟩

private instance finite_pre (n : ℕ) : Module.Finite (ZMod 2) (pre r n) :=
  .of_injective (grad r n) (grad_bijective n).1

private theorem finrank_pre (n : ℕ) :
    finrank (ZMod 2) (pre r n) = 1 + 2 * finrank (ZMod 2) (low r n) := by
  rw [(LinearEquiv.ofBijective _ (grad_bijective n)).finrank_eq, Module.finrank_prod,
    Module.finrank_self, Module.finrank_pi_fintype, Fintype.sum_bool, two_mul]

-- Relators of growing depth impose few conditions on functions of a given degree.
private theorem finrank_low_succ (hr : ∀ i, r i ∈ deep F (i + 6)) (n : ℕ) :
    1 + 2 * finrank (ZMod 2) (low r n) ≤ finrank (ZMod 2) (low r (n + 1)) +
      ∑ j : Fin (n - 5), finrank (ZMod 2) (low r (j + 1)) := by
  have key {i j : ℕ} (hij : n ≤ i + j + 5) {f : F → ZMod 2} (hf : f ∈ poly F (n + 1)) :
      shift (r i) f - f ∈ poly F j :=
    mem_deep.1 (hr i) _ _ (poly_mono (by omega) hf)
  let θ : pre r n →ₗ[ZMod 2] (j : Fin (n - 5)) → low r (j + 1) := LinearMap.pi fun j =>
    ((shift (r (n - 6 - j)) - LinearMap.id) ∘ₗ (pre r n).subtype).codRestrict _ fun f =>
      ⟨key (by omega) (mem_pre.1 f.2).1, (mem_pre.1 f.2).2 _⟩
  have h₁ : (LinearMap.ker θ).map (pre r n).subtype ≤ low r (n + 1) := by
    rintro _ ⟨⟨f, hf⟩, hθ, rfl⟩
    obtain ⟨hf₁, hf₂⟩ := mem_pre.1 hf
    refine ⟨hf₁, periodic_of_fixed (fun i => sub_eq_zero.1 ?_) hf₂⟩
    by_cases hi : n - 5 ≤ i
    · exact key (j := 0) (by omega) hf₁
    · obtain ⟨j, hj, rfl⟩ : ∃ j < n - 5, i = n - 6 - j := ⟨n - 6 - i, by omega, by omega⟩
      exact congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 hθ) ⟨j, hj⟩)
  have h₂ := Submodule.finrank_mono h₁
  have h₃ := LinearMap.finrank_range_add_finrank_ker θ
  have h₄ := Submodule.finrank_le (LinearMap.range θ)
  rw [Submodule.finrank_map_subtype_eq] at h₂
  rw [finrank_pre] at h₃
  rw [Module.finrank_pi_fintype] at h₄
  omega

-- A sequence that satisfies the inequality of `finrank_low_succ` is unbounded.
private theorem le_of_recurrence {b : ℕ → ℕ} (h₀ : b 0 = 0)
    (h : ∀ n, 1 + 2 * b n ≤ b (n + 1) + ∑ j : Fin (n - 5), b (j + 1)) (n : ℕ) : n ≤ b n := by
  have key (n : ℕ) : 3 * b n + 2 ≤ 2 * b (n + 1) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hsum (m : ℕ) (hm : m ≤ n) : ∑ j ∈ Finset.range m, b (j + 1) ≤ 3 * b m := by
        induction m with
        | zero => simp
        | succ m ihm =>
          have := ih m hm
          have := ihm (by omega)
          rw [Finset.sum_range_succ]
          omega
      have h₁ := h n
      rw [Fin.sum_univ_eq_sum_range (fun j => b (j + 1))] at h₁
      have h₂ := hsum (n - 5) (by omega)
      have h₃ : 6 * b (n - 5) ≤ b n := by
        rcases lt_or_ge n 5 with hn | hn
        · simp [show n - 5 = 0 by omega, h₀]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
          have : 3 * b m + 2 ≤ 2 * b (m + 1) := ih _ (by omega)
          have : 3 * b (m + 1) + 2 ≤ 2 * b (m + 2) := ih _ (by omega)
          have : 3 * b (m + 2) + 2 ≤ 2 * b (m + 3) := ih _ (by omega)
          have : 3 * b (m + 3) + 2 ≤ 2 * b (m + 4) := ih _ (by omega)
          have : 3 * b (m + 4) + 2 ≤ 2 * b (m + 5) := ih _ (by omega)
          rw [Nat.add_sub_cancel]
          omega
      omega
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := key n
    omega

private theorem infinite_quotient (hr : ∀ i, r i ∈ deep F (i + 6)) :
    Infinite (F ⧸ relations r) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (F ⧸ relations r)
  let π : (F ⧸ relations r → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (QuotientGroup.mk (s := relations r))
  have hπ (n : ℕ) : low r n ≤ LinearMap.range π := by
    rintro f ⟨-, hf⟩
    refine ⟨fun q => q.liftOn' f fun a b hab => ?_, rfl⟩
    simpa [shift_apply] using
      (congrFun (mem_periodic.1 hf _ (QuotientGroup.leftRel_apply.1 hab)) a).symm
  have h := le_of_recurrence (b := fun n => finrank (ZMod 2) (low r n))
    (by rw [low, poly, bot_inf_eq, finrank_bot]) (finrank_low_succ hr)
    (Fintype.card (F ⧸ relations r) + 1)
  have h' := (Submodule.finrank_mono (hπ (Fintype.card (F ⧸ relations r) + 1))).trans
    (LinearMap.finrank_range_le π)
  rw [Module.finrank_fintype_fun_eq_card] at h'
  omega

end Growth

section Coatoms

private abbrev V := Multiplicative (ZMod 2 × ZMod 2)

-- The parities of the exponent sums of the two generators.
private def parity : F →* V := FreeGroup.lift fun j => .ofAdd (if j then (0, 1) else (1, 0))

-- A subgroup containing all squares contains the words of even exponent sums.
private theorem ker_parity_le {L : Subgroup F} (hL : ∀ g, g * g ∈ L) : parity.ker ≤ L := by
  have : L.Normal := ⟨fun l hl g => by
    simpa [mul_assoc] using L.mul_mem (L.mul_mem (hL (g * l)) (L.inv_mem hl)) (L.inv_mem (hL g))⟩
  have hsq (a : F ⧸ L) : a * a = 1 :=
    a.induction_on fun g => (QuotientGroup.eq_one_iff _).2 (hL g)
  have hinv (a : F ⧸ L) : a⁻¹ = a := inv_eq_of_mul_eq_one_left (hsq a)
  let : CommGroup (F ⧸ L) :=
    { (inferInstance : Group (F ⧸ L)) with
      mul_comm a b := by rw [← hinv (a * b), mul_inv_rev, hinv, hinv] }
  let := AddCommGroup.zmodModule (n := 2) (G := Additive (F ⧸ L)) fun a =>
    (two_nsmul a).trans (hsq a)
  let x (j : Bool) : Additive (F ⧸ L) := .ofMul (QuotientGroup.mk (.of j))
  let θ : V →* F ⧸ L := AddMonoidHom.toMultiplicativeLeft
    ((LinearMap.toSpanSingleton (ZMod 2) _ (x false)).coprod
      (LinearMap.toSpanSingleton (ZMod 2) _ (x true))).toAddMonoidHom
  have hθ : QuotientGroup.mk' L = θ.comp parity := by
    ext j
    cases j <;> simp [θ, parity, x]
  intro g hg
  rw [← QuotientGroup.ker_mk' L, hθ, MonoidHom.mem_ker, MonoidHom.comp_apply,
    MonoidHom.mem_ker.1 hg, map_one]

private theorem deep_two_le_ker (φ : F →* Multiplicative (ZMod 2)) : deep F 2 ≤ φ.ker :=
  fun g hg => by
    have h := mem_deep.1 hg 0 (fun u => (φ u).toAdd) <| mem_poly_succ.2 fun a =>
      mem_poly_succ.2 fun b => by
        convert zero_mem (poly F 0)
        ext
        simp [shift_apply]
    simpa [shift_apply] using congrFun ((Submodule.mem_bot _).1 h) 1

private theorem deep_two_le_ker_parity : deep F 2 ≤ parity.ker := fun _ hg =>
  Prod.ext (deep_two_le_ker ((AddMonoidHom.fst _ _).toMultiplicative.comp parity) hg)
    (deep_two_le_ker ((AddMonoidHom.snd _ _).toMultiplicative.comp parity) hg)

private theorem closure_sup_deep {u : Bool → F} (hu : ∀ j, parity (u j) = parity (.of j)) (n : ℕ) :
    Subgroup.closure (Set.range u) ⊔ deep F n = ⊤ := by
  refine sup_deep_eq_top (fun L hL hsq => ?_) n
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  have h₁ : u j ∈ L := hL (Subgroup.subset_closure ⟨j, rfl⟩)
  have h₂ : (u j)⁻¹ * .of j ∈ L := ker_parity_le hsq <| by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hu, inv_mul_cancel]
  simpa using mul_mem h₁ h₂

-- Relators of growing depth can make any two elements with the parities of the generators
-- generate the quotient.
private theorem exists_relators : ∃ r : ℕ → F, (∀ i, r i ∈ deep F (i + 6)) ∧
    ∀ u : Bool → F, (∀ j, parity (u j) = parity (.of j)) →
      Subgroup.closure (Set.range u) ⊔ relations r = ⊤ := by
  let T := {u : Bool → F // ∀ j, parity (u j) = parity (.of j)} × F
  have : Nonempty T := ⟨⟨.of, fun _ => rfl⟩, 1⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T
  have h (i : ℕ) := Subgroup.mem_sup_of_normal_right.1 <|
    closure_sup_deep (e i).1.2 (i + 6) ▸ Subgroup.mem_top (e i).2
  choose w hw r hr hwr using h
  refine ⟨r, hr, fun u hu => eq_top_iff.2 fun z _ => ?_⟩
  obtain ⟨i, hi⟩ := he (⟨u, hu⟩, z)
  have h₁ := hw i
  have h₂ : w i * r i = z := by rw [hwr, hi]
  rw [hi] at h₁
  exact h₂ ▸ Subgroup.mul_mem_sup h₁ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

private theorem ncard_coatoms : {M : Subgroup V | IsCoatom M}.ncard = 3 := by
  have hc (a : V) (ha : a ≠ 1) : IsCoatom (Subgroup.zpowers a) := by
    have h := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, orderOf_eq_prime (by rw [pow_two, IsKleinFour.mul_self]) ha,
      IsKleinFour.card_four] at h
    exact Subgroup.isCoatom_of_index_prime (by
      rw [show (Subgroup.zpowers a).index = 2 by omega]
      exact Nat.prime_two)
  have : {M : Subgroup V | IsCoatom M} = Subgroup.zpowers '' {a | a ≠ 1} := by
    ext M
    refine ⟨fun hM => ?_, fun ⟨a, ha, h⟩ => h ▸ hc a ha⟩
    obtain ⟨a, ha, ha'⟩ : ∃ a ∈ M, a ≠ 1 := by
      refine M.bot_or_exists_ne_one.resolve_left ?_
      rintro rfl
      have ha : (.ofAdd (1, 0) : V) ≠ 1 := by decide
      rcases hM.le_iff.1 (bot_le (a := Subgroup.zpowers (.ofAdd (1, 0) : V))) with h | h
      · exact (hc _ ha).1 h
      · exact ha (Subgroup.zpowers_eq_bot.1 h)
    exact ⟨a, ha', ((hc a ha').le_iff.1 (Subgroup.zpowers_le.2 ha)).resolve_left hM.1 |>.symm⟩
  rw [this, Set.InjOn.ncard_image]
  · rw [Set.ncard_eq_toFinset_card']
    decide
  · intro a ha b hb h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (h ▸ Subgroup.mem_zpowers a)
    rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [zpow_mul, zpow_two, IsKleinFour.mul_self, one_zpow] at hk
      exact absurd hk.symm ha
    · rw [zpow_add_one, zpow_mul, zpow_two, IsKleinFour.mul_self, one_zpow, one_mul] at hk
      exact hk.symm

end Coatoms

/--
**Not every finitely generated group with three maximal subgroups is finite.** Some infinite
finitely generated group has exactly three maximal subgroups. Hence a finitely generated group can
be infinite while having only finitely many maximal subgroups, which answers G. M. Bergman's
question.

Source: Kourovka Notebook, 21st issue, Problem 17.17 (not read; unverified).

Source: M. Ershov and A. Jaikin-Zapirain, Groups of positive weighted deficiency and their
applications, J. Reine Angew. Math. 677 (2013), 71-134, Section 7 (not read; unverified).
-/
public theorem threeMaximalSubgroupsFinite_refuted : ¬ threeMaximalSubgroupsFinite := by
  intro h
  obtain ⟨r, hr, hgen⟩ := exists_relators
  have := infinite_quotient hr
  have hN : relations r ≤ parity.ker := Subgroup.normalClosure_le_normal <| by
    rintro _ ⟨i, rfl⟩
    exact deep_two_le_ker_parity <| mem_deep.2 fun m f hf =>
      mem_deep.1 (hr i) m f (poly_mono (by omega) hf)
  let ρ : F ⧸ relations r →* V := QuotientGroup.lift _ parity hN
  have hρ : Function.Surjective ρ := .of_comp (g := QuotientGroup.mk) fun v =>
    ⟨.of false ^ v.toAdd.1.val * .of true ^ v.toAdd.2.val, by
      change parity _ = v
      simp only [parity, map_mul, map_pow, FreeGroup.lift_apply_of]
      revert v
      decide⟩
  have htop (H : Subgroup (F ⧸ relations r)) (hH : H.map ρ = ⊤) : H = ⊤ := by
    have h (j : Bool) : ∃ u : F, parity u = parity (.of j) ∧ QuotientGroup.mk u ∈ H := by
      obtain ⟨w, hw, h⟩ : parity (.of j) ∈ H.map ρ := hH ▸ Subgroup.mem_top _
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
      exact ⟨u, h, hw⟩
    choose u hu hu' using h
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective _) ?_
    rw [Subgroup.comap_top, eq_top_iff, ← hgen u hu, sup_le_iff, Subgroup.closure_le]
    exact ⟨by rintro _ ⟨j, rfl⟩; exact hu' j,
      (QuotientGroup.ker_mk' (relations r)).ge.trans (Subgroup.ker_le_comap _ _)⟩
  have hset : {M : Subgroup (F ⧸ relations r) | IsCoatom M} =
      Subgroup.comap ρ '' {M | IsCoatom M} := by
    ext M
    refine ⟨fun hM => ?_, fun ⟨K, hK, h⟩ => h ▸ Subgroup.isCoatom_comap_of_surjective hρ hK⟩
    obtain ⟨K, hK, hMK⟩ := (eq_top_or_exists_le_coatom (M.map ρ)).resolve_left (mt (htop M) hM.1)
    exact ⟨K, hK, (hM.le_iff.1 (Subgroup.map_le_iff_le_comap.1 hMK)).resolve_left
      (Subgroup.isCoatom_comap_of_surjective hρ hK).1⟩
  have := h (F ⧸ relations r) inferInstance (by
    rw [hset, Set.ncard_image_of_injective _ (Subgroup.comap_injective hρ), ncard_coatoms])
  exact not_finite (F ⧸ relations r)

end MathlibExt.GroupTheory.ThreeMaximalSubgroupsInfiniteKourovka17Problem17Wanted
