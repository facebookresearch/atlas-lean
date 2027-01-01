/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupLawsSharedDefs
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.SetTheory.Cardinal.Free

/-!
# Independent bases of quasi-identities of non-abelian free groups (Kourovka Problem 5.51)

Index the quasi-identities of the free group by all primes, allowing repetitions. For the
quasi-identity `R ⇒ w = 1` at `p`, use a fresh variable `z` to form
`R ∧ z ^ p = 1 ⇒ w ^ m * z = 1`. Here `m` is a positive exponent that kills the image of `w`
in the abelianization of the group presented by `R`.

Setting the old variables to `1` excludes elements of order `p`. This works for every prime,
so setting `z = 1` recovers the original quasi-identities. On the other hand, in the cyclic
group of order `p` the choice of exponents makes every other quasi-identity in the basis hold.
The argument needs just one free generator to embed the integers.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.51 (D. M.
Smirnov) (not read; unverified). UnsolvedMath record UM-00700332 (`KOU-5.51`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The resolution credited in the original theorem docstring
is A. I. Budkin, Independent axiomatizability of quasivarieties of groups, Math. Notes 31 (1982),
413-417 (not read; unverified).
-/

namespace MathlibExt.GroupTheory.QuasiIdentityBasisFreeGroupKourovka5Problem51Wanted

open MathlibExt.GroupTheory.GroupLawsShared
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

/-- Kourovka 5.51 (D. M. Smirnov): the quasi-identities of a non-abelian free group (`FreeGroup α`
with at least two generators) have an independent basis. -/
@[expose] public def nonAbelianFreeGroupQuasiIdentitiesIndependentBasis : Prop :=
  ∀ α : Type, (∃ a b : α, a ≠ b) → HasIndependentQuasiIdentityBasis (FreeGroup α)

private theorem exists_surjective_quasiTheory (G : Type) [Group G] :
    ∃ q : Nat.Primes → quasiTheory G, Function.Surjective q := by
  let decode : (Σ n : ℕ, List (FreeGroup (Fin n)) × FreeGroup (Fin n)) → QuasiIdentity :=
    fun ⟨n, R, w⟩ ↦ ⟨n, R, w⟩
  have hd : Function.Surjective decode := fun ⟨n, R, w⟩ ↦ ⟨⟨n, R, w⟩, rfl⟩
  have : Countable QuasiIdentity := hd.countable
  have : Nonempty (quasiTheory G) := ⟨⟨⟨0, [], 1⟩, fun x _ ↦ map_one (FreeGroup.lift x)⟩⟩
  obtain ⟨e⟩ := nonempty_embedding_nat (quasiTheory G)
  exact ⟨_, Function.invFun_surjective (e.trans (Infinite.natEmbedding Nat.Primes)).injective⟩

/-- The integer coordinates detect the free part of a finitely generated abelian group. -/
private theorem isOfFinOrder_of_forall_hom_eq_one {A : Type} [CommGroup A] [Group.FG A] (a : A)
    (h : ∀ f : A →* Multiplicative ℤ, f a = 1) : IsOfFinOrder a := by
  obtain ⟨ι, J, _, _, p, hp, e, ⟨φ⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have hfst : (φ a).1 = 1 := by
    funext j
    exact h ((Pi.evalMonoidHom (fun _ : J ↦ Multiplicative ℤ) j).comp
      ((MonoidHom.fst _ _).comp φ.toMonoidHom))
  rw [← orderOf_pos_iff, ← φ.orderOf_eq, orderOf_pos_iff, IsOfFinOrder.prod_iff, hfst]
  exact ⟨IsOfFinOrder.one, isOfFinOrder_of_finite _⟩

/-- A single positive power of the conclusion works in every abelian group. -/
private theorem exists_abelian_exponent {α : Type} (a : α) (q : QuasiIdentity)
    (hq : q.HoldsIn (FreeGroup α)) :
    ∃ m : ℕ, 0 < m ∧ ∀ (G : Type) [CommGroup G] (x : Fin q.n → G),
      (∀ w ∈ q.premises, FreeGroup.lift x w = 1) → FreeGroup.lift x q.conclusion ^ m = 1 := by
  let R : Set (FreeGroup (Fin q.n)) := {w | w ∈ q.premises}
  let π := Group.Abelianization.of.comp (PresentedGroup.mk R)
  have : Group.FG (PresentedGroup R) := Group.fg_of_surjective (PresentedGroup.mk_surjective R)
  have : Group.FG (Group.Abelianization (PresentedGroup R)) :=
    Group.fg_of_surjective (Group.Abelianization.surjective_of _)
  have hfin : IsOfFinOrder (π q.conclusion) := by
    apply isOfFinOrder_of_forall_hom_eq_one
    intro f
    -- Map the integers into the free group, sending 1 to the chosen generator.
    change (f (π q.conclusion)).toAdd = 0
    rw [← IsMulTorsionFree.zpow_eq_one_iff_right (FreeGroup.of_ne_one a)]
    let g := (zpowersHom _ (FreeGroup.of a)).comp (f.comp π)
    change g q.conclusion = 1
    rw [← FreeGroup.lift.apply_symm_apply g]
    apply hq
    intro w hw
    rw [FreeGroup.lift.apply_symm_apply]
    simp [g, π, PresentedGroup.one_of_mem (show w ∈ R from hw)]
  obtain ⟨m, hm, hpow⟩ := hfin.exists_pow_eq_one
  refine ⟨m, hm, ?_⟩
  intro G _ x hx
  let g := Group.Abelianization.lift (PresentedGroup.toGroup (rels := R) (f := x) hx)
  change g (π q.conclusion) ^ m = 1
  rw [← map_pow, hpow, map_one]

private def tagged (q : QuasiIdentity) (p : Nat.Primes) (m : ℕ) : QuasiIdentity where
  n := q.n + 1
  premises := FreeGroup.of 0 ^ p.val :: q.premises.map (FreeGroup.map Fin.succ)
  conclusion := FreeGroup.map Fin.succ q.conclusion ^ m * FreeGroup.of 0

/-- The fresh variable at position zero lets one implication impose two conditions. -/
private theorem holds_tagged_iff (q : QuasiIdentity) (p : Nat.Primes) (m : ℕ)
    (G : Type) [Group G] :
    (tagged q p m).HoldsIn G ↔ (∀ z : G, z ^ p.val = 1 → z = 1) ∧
      ∀ x : Fin q.n → G, (∀ w ∈ q.premises, FreeGroup.lift x w = 1) →
        FreeGroup.lift x q.conclusion ^ m = 1 := by
  have shift (z : G) (x : Fin q.n → G) (w : FreeGroup (Fin q.n)) :
      FreeGroup.lift (Fin.cons z x : Fin (q.n + 1) → G) (FreeGroup.map Fin.succ w) =
        FreeGroup.lift x w :=
    FreeGroup.lift_unique ((FreeGroup.lift (Fin.cons z x : Fin (q.n + 1) → G)).comp
      (FreeGroup.map Fin.succ)) (by simp)
  unfold QuasiIdentity.HoldsIn tagged
  rw [Fin.forall_fin_succ_pi]
  simp only [List.forall_mem_cons, List.forall_mem_map, map_mul, map_pow, FreeGroup.lift_apply_of,
    Fin.cons_zero, shift]
  constructor
  · intro h
    constructor
    · intro z hz
      have h1 : FreeGroup.lift (1 : Fin q.n → G) = 1 := FreeGroup.ext_hom _ _ (by simp)
      simpa [h1] using h z 1 ⟨hz, by simp [h1]⟩
    · intro x hx
      simpa using h 1 x ⟨one_pow _, hx⟩
  · rintro ⟨hp, hm⟩ z x ⟨hz, hx⟩
    rw [hp z hz, hm x hx, one_mul]

private theorem eq_one_of_prime_tests {G : Type} [Group G]
    (h : ∀ p : Nat.Primes, ∀ z : G, z ^ p.val = 1 → z = 1)
    {m : ℕ} (hm : 0 < m) {z : G} (hz : z ^ m = 1) : z = 1 := by
  induction m using induction_on_primes with
  | zero => exact (lt_irrefl _ hm).elim
  | one => simpa using hz
  | prime_mul p n hp ih =>
    apply ih (Nat.pos_of_ne_zero (right_ne_zero_of_mul hm.ne'))
    apply h ⟨p, hp⟩
    rw [← pow_mul, Nat.mul_comm]
    exact hz

/--
Resolved true: Budkin, Independent
axiomatizability of quasivarieties of groups (Math. Notes 31 (1982), 413-417). Source: E. I. Khukhro
and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.51 (D. M. Smirnov); resolution: A.
I. Budkin, Independent axiomatizability of quasivarieties of groups, Math. Notes 31 (1982), 413-417,
Kourovka Archive, Problem 5.51 (Budkin), https://doi.org/10.1007/BF01372348.
-/
public theorem nonAbelianFreeGroupQuasiIdentitiesIndependentBasis_holds :
    nonAbelianFreeGroupQuasiIdentitiesIndependentBasis := by
  rintro α ⟨a, _, _⟩
  obtain ⟨q, hq⟩ := exists_surjective_quasiTheory (FreeGroup α)
  choose m hm hab using fun p ↦ exists_abelian_exponent a (q p).val (q p).property
  let b (p : Nat.Primes) := tagged (q p).val p (m p)
  refine ⟨Set.range b, ?_, ?_⟩
  · intro r
    constructor
    · intro h
      apply h (FreeGroup α)
      rintro _ ⟨p, rfl⟩
      refine (holds_tagged_iff _ _ _ _).mpr ⟨fun _ ↦ (pow_eq_one_iff_left p.2.ne_zero).mp, ?_⟩
      intro x hx
      have hvalid : (q p).val.HoldsIn (FreeGroup α) := (q p).property
      rw [hvalid x hx, one_pow]
    · intro hr G _ hG
      have tests (p : Nat.Primes) := (holds_tagged_iff _ _ _ _).mp (hG (b p) ⟨p, rfl⟩)
      obtain ⟨p, hp⟩ := hq ⟨r, hr⟩
      rw [← show (q p).val = r from congrArg Subtype.val hp]
      intro x hx
      exact eq_one_of_prime_tests (fun t ↦ (tests t).1) (hm p) ((tests p).2 x hx)
  · rintro _ ⟨p, rfl⟩ h
    -- The group of order p fails the p-test and satisfies every other test.
    have hpow (z : Multiplicative (ZMod p.val)) : z ^ p.val = 1 :=
      ZModModule.char_nsmul_eq_zero p.val z.toAdd
    have hrest : Models (Set.range b \ {b p}) (Multiplicative (ZMod p.val)) := by
      rintro _ ⟨⟨t, rfl⟩, ht⟩
      have hne : t.val ≠ p.val := fun e ↦ ht (congrArg b (Subtype.ext e))
      refine (holds_tagged_iff _ _ _ _).mpr ⟨?_, hab t _⟩
      intro z hz
      exact (pow_eq_one_iff_of_coprime ((Nat.coprime_primes t.2 p.2).mpr hne)).mp ⟨hz, hpow z⟩
    have hp := ((holds_tagged_iff _ _ _ _).mp (h _ hrest)).1
    have : Fact (1 < p.val) := ⟨p.2.one_lt⟩
    exact one_ne_zero (show (1 : ZMod p.val) = 0 from hp (Multiplicative.ofAdd 1) (hpow _))

end MathlibExt.GroupTheory.QuasiIdentityBasisFreeGroupKourovka5Problem51Wanted
