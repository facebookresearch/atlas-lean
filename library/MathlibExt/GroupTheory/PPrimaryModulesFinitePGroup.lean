/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.Subgroup.Basic
import MathlibExt.RepresentationTheory.PGroupFixedVector
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# Modules over a finite `p`-group with no invariants

Let `G` be a finite `p`-group acting on an abelian group `A` by additive maps.

* If every element of `A` has `p`-power order and `A` has no nonzero `G`-invariant element, then
  `A = 0` (`IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero`).
* If `pⁿ A = 0` for some `n` and the coinvariants vanish, that is, the elements `g • a - a` generate
  `A`, then `A = 0` (`IsPGroup.eq_zero_of_closure_smul_sub_eq_top`).

The first assertion reduces to the `p`-torsion subgroup `A[p]`, a vector space over `ZMod p`, where
a nonzero vector has a nonzero invariant
(`Representation.exists_ne_zero_forall_apply_eq_of_isPGroup`).
The second applies the first to `Hom(A, ZMod p)`, whose invariants vanish, and gives `A = pA`, hence
`A = pⁿ A = 0`. The exponent bound is needed: `{±1}` acting on `ℚ₂/ℤ₂` by `a ↦ -a` has vanishing
coinvariants.

## Main results

* `IsPGroup.eq_zero_of_forall_smul_eq_self_imp_eq_zero`
* `IsPGroup.eq_zero_of_closure_smul_sub_eq_top`
* `IsPGroup.eq_zero_of_invariants_or_coinvariants`: both assertions together, for a `p`-primary
  `A`.
-/

@[expose] public section

namespace IsPGroup

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
variable {A : Type*} [AddCommGroup A] [DistribMulAction G A]

-- The `p`-torsion subgroup `A[p] = {a | p • a = 0}`.
private def pTorsion (p : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {a | p • a = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  neg_mem' {a} ha := by simp_all

omit hp in
private lemma mem_pTorsion {a : A} : a ∈ pTorsion p A ↔ p • a = 0 := Iff.rfl

-- `A[p]` as a vector space over `ZMod p`.
private abbrev pTorsionModule : Module (ZMod p) (pTorsion p A) :=
  AddCommGroup.zmodModule fun x => Subtype.ext x.2

omit hp [Finite G] in
private lemma smul_mem_pTorsion (g : G) {a : A} (ha : a ∈ pTorsion p A) :
    g • a ∈ pTorsion p A := by
  rw [mem_pTorsion, ← smul_comm, (mem_pTorsion).1 ha, smul_zero]

-- The action of `G` on `A[p]` as a representation over `ZMod p`.
private def pTorsionRep : @Representation (ZMod p) G (pTorsion p A) _ _ _ pTorsionModule :=
  letI := pTorsionModule (p := p) (A := A)
  { toFun g :=
      (({ toFun x := ⟨g • (x : A), smul_mem_pTorsion g x.2⟩
          map_zero' := Subtype.ext (smul_zero g)
          map_add' x y := Subtype.ext (smul_add g (x : A) y) } :
          pTorsion p A →+ pTorsion p A)).toZModLinearMap p
    map_one' := by ext x; exact one_smul G (x : A)
    map_mul' g h := by ext x; exact mul_smul g h (x : A) }

/-- **A `p`-primary module over a finite `p`-group with no invariants is zero.** Let `G` be a
finite `p`-group acting on an abelian group `A` by additive maps, every element of which has
`p`-power order. If `0` is the only `G`-invariant element of `A`, then `A = 0`. -/
theorem eq_zero_of_forall_smul_eq_self_imp_eq_zero (hG : IsPGroup p G)
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0)
    (hfix : ∀ a : A, (∀ g : G, g • a = a) → a = 0) (a : A) : a = 0 := by
  by_contra ha
  classical
  -- an element of order `p`
  have hex : ∃ n, p ^ n • a = 0 := hprim a
  let n := Nat.find hex
  have hn : p ^ n • a = 0 := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    apply ha
    simpa [h0] using hn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn0
  have hb : p ^ m • a ≠ 0 := Nat.find_min hex (by omega)
  have hbp : p ^ m • a ∈ pTorsion p A := by
    rw [mem_pTorsion, smul_smul, ← pow_succ', ← hm, hn]
  let _ := pTorsionModule (p := p) (A := A)
  obtain ⟨w, hw0, hwfix⟩ :=
    Representation.exists_ne_zero_forall_apply_eq_of_isPGroup (k := ZMod p) hG pTorsionRep
      (v := ⟨p ^ m • a, hbp⟩) (fun h => hb (congrArg Subtype.val h))
  apply hw0
  apply Subtype.ext
  exact hfix (w : A) fun g => congrArg Subtype.val (hwfix g)

-- `G` acts on `Hom(A, ZMod p)` by `(g • φ) a = φ (g⁻¹ • a)`.
private def homSmul (g : G) (φ : A →+ ZMod p) : A →+ ZMod p where
  toFun a := φ (g⁻¹ • a)
  map_zero' := by simp
  map_add' a b := by simp

omit [Finite G] in
private lemma homSmul_apply (g : G) (φ : A →+ ZMod p) (a : A) :
    homSmul g φ a = φ (g⁻¹ • a) := rfl

@[instance_reducible]
private def homAction : DistribMulAction G (A →+ ZMod p) where
  smul := homSmul
  one_smul φ := by
    ext a
    change homSmul 1 φ a = φ a
    simp [homSmul_apply]
  mul_smul g h φ := by
    ext a
    change homSmul (g * h) φ a = homSmul g (homSmul h φ) a
    simp [homSmul_apply, mul_smul]
  smul_zero g := by
    ext a
    change homSmul g 0 a = 0
    simp [homSmul_apply]
  smul_add g φ ψ := by
    ext a
    change homSmul g (φ + ψ) a = homSmul g φ a + homSmul g ψ a
    simp [homSmul_apply]

-- A nonzero vector over `ZMod p` is detected by a linear form.
private lemma exists_linearMap_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {v : V}
    (hv : v ≠ 0) : ∃ φ : V →ₗ[ZMod p] ZMod p, φ v ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hv ((Module.forall_dual_apply_eq_zero_iff (ZMod p) v).1 hall)

-- An abelian group `A` with `Hom(A, ZMod p) = 0` satisfies `A = pA`.
omit [Finite G] in
private lemma exists_nsmul_eq_of_hom_eq_zero (h : ∀ φ : A →+ ZMod p, φ = 0) (a : A) :
    ∃ b : A, p • b = a := by
  by_contra hne
  push Not at hne
  let S : AddSubgroup A := (nsmulAddMonoidHom p : A →+ A).range
  have hS : ∀ x : A ⧸ S, p • x = 0 := fun x => by
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨y, rfl⟩
  have hq : (QuotientAddGroup.mk a : A ⧸ S) ≠ 0 := by
    rw [Ne, QuotientAddGroup.eq_zero_iff]
    rintro ⟨b, hb⟩
    exact hne b hb
  obtain ⟨φ, hφ⟩ :=
    @exists_linearMap_ne_zero p hp (A ⧸ S) _ (AddCommGroup.zmodModule hS) _ hq
  exact hφ (congrArg (fun ψ : A →+ ZMod p => ψ a)
    (h (φ.toAddMonoidHom.comp (QuotientAddGroup.mk' S))))

/-- **A module of bounded `p`-power exponent over a finite `p`-group with no coinvariants is
zero.** Let `G` be a finite `p`-group acting on an abelian group `A` by additive maps, with
`pⁿ A = 0` for some `n`. If the elements `g • a - a` generate `A`, that is, the coinvariants
`A / I_G A` vanish, then `A = 0`. -/
theorem eq_zero_of_closure_smul_sub_eq_top (hG : IsPGroup p G) {n : ℕ}
    (hexp : ∀ a : A, p ^ n • a = 0)
    (hcoinv : AddSubgroup.closure {x : A | ∃ (g : G) (a : A), x = g • a - a} = ⊤) (a : A) :
    a = 0 := by
  -- every homomorphism `A → ZMod p` vanishes
  have hhom : ∀ φ : A →+ ZMod p, φ = 0 := by
    let _ := homAction (G := G) (A := A) (p := p)
    refine eq_zero_of_forall_smul_eq_self_imp_eq_zero hG (fun φ => ⟨1, ?_⟩) (fun φ hφ => ?_)
    · ext x
      simp
    · -- an invariant homomorphism kills the generators `g • a - a`
      have hker : AddSubgroup.closure {x : A | ∃ (g : G) (a : A), x = g • a - a} ≤ φ.ker := by
        rw [AddSubgroup.closure_le]
        rintro x ⟨g, b, rfl⟩
        have hg : homSmul g⁻¹ φ b = φ b := congrArg (fun ψ : A →+ ZMod p => ψ b) (hφ g⁻¹)
        rw [homSmul_apply, inv_inv] at hg
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub]
        rw [sub_eq_zero]
        exact hg
      rw [hcoinv] at hker
      ext x
      exact hker (AddSubgroup.mem_top x)
  -- hence `A = p A`, so `A = pⁿ A = 0`
  have hdiv : ∀ k : ℕ, ∀ x : A, ∃ y : A, p ^ k • y = x := by
    intro k
    induction k with
    | zero => exact fun x => ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := exists_nsmul_eq_of_hom_eq_zero hhom y
      exact ⟨z, by rw [pow_succ, mul_smul, hz, hy]⟩
  obtain ⟨y, hy⟩ := hdiv n a
  rw [← hy, hexp]

/-- **Modules over a finite `p`-group with no invariants or no coinvariants are zero.** Let `p` be
a prime, `G` a finite `p`-group and `A` an abelian group on which `G` acts by additive maps, every
element of which has `p`-power order. If `0` is the only `G`-invariant element of `A`, then
`A = 0`. If moreover `pⁿ A = 0` for some `n` and the elements `g • a - a` generate `A`, that is, the
coinvariants `A / I_G A` vanish, then `A = 0`.

Source: J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition, version 2.3 (May 2020), Chapter I, §6, Proposition (1.6.12) and its proof, p. 70, which
states both assertions for every `p`-primary `A`. The bounded exponent in the second assertion is
added here, as that assertion fails without it: `{±1}` acting on `ℚ₂/ℤ₂` by `a ↦ -a` has vanishing
coinvariants. -/
theorem eq_zero_of_invariants_or_coinvariants (hG : IsPGroup p G)
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    ((∀ a : A, (∀ g : G, g • a = a) → a = 0) → ∀ a : A, a = 0) ∧
      ∀ n : ℕ, (∀ a : A, p ^ n • a = 0) →
        AddSubgroup.closure {x : A | ∃ (g : G) (a : A), x = g • a - a} = ⊤ → ∀ a : A, a = 0 :=
  ⟨fun hfix => eq_zero_of_forall_smul_eq_self_imp_eq_zero hG hprim hfix,
    fun _ hexp hcoinv => eq_zero_of_closure_smul_sub_eq_top hG hexp hcoinv⟩

end IsPGroup
