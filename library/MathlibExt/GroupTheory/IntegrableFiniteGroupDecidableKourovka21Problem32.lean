/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.Transfer
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Integrability of finite groups is decidable (Kourovka Notebook Problem 21.32)

A finite group is *integrable* when it is isomorphic to the derived subgroup of some finite group.
This file proves `integrabilityDecidable_holds`: the set of integrable group tables
(`IsIntegrableGroupTable`) is decidable in the sense of `ComputablePred`
(`integrabilityDecidable`).

The proof bounds the order of an integral and then searches through all candidates of bounded
order.

* Bound. Let `G` of order `n` be isomorphic to the derived subgroup of a finite group `H`. For every
  commutator of `H` choose two elements of `H` whose commutator it is; the subgroup `M` they
  generate has `[M, M] = [H, H]` and at most `2 * n` generators, so its center has index
  `m ≤ n ^ (2 * n)` (by `Subgroup.quotientCenterEmbedding`). By the transfer, `x ↦ x ^ m` is a
  homomorphism from `M` to its center.
  Characters `Z(M) → ℂˣ`, one for each element of `[M, M]`, give a homomorphism
  `π : Z(M) → A = ([M, M] → ℂˣ)` that is injective on `Z(M) ∩ [M, M]`. The kernel `P` of
  `(a, x) ↦ a ^ m * π (x ^ m)` on `A × M`, divided by the central subgroup of the pairs
  `(π z⁻¹, z)` with `z ∈ Z(M)`, has derived subgroup isomorphic to `[M, M]` and order at most
  `m * m ^ n`. So an integrable `G` has an integral of order at most `(n ^ (2 * n)) ^ (n + 1)`.
* Search. A table is integrable if and only if it is a group table and, for some `k` up to this
  bound, some group table on `Fin k` (coded by a natural number below `k ^ (k * k)`) admits an
  injective homomorphism from the given group (coded by a number below `k ^ n`) whose image
  contains every commutator and lies in every subset (coded by a number below `2 ^ k`) that is
  closed under multiplication and contains every commutator. This predicate is built from bounded
  quantifiers and primitive recursive functions, so it is primitive recursive.

The bound is much cruder than the one of Kalithasan and Thomas (their Theorem 3.3), but it
suffices for decidability; the complexity question is not formalized.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 21.32 (P. J. Cameron). UnsolvedMath record
UM-00002541 (`KOU-21.32`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0; resolution: S. Kalithasan
and V. Z.
Thomas, On the decidability of the integrability of finite groups, preprint, arXiv:2602.18829
(2026), Theorem 3.3 and its Corollary.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32Wanted

/-- **Integrable group tables.** A finite list $t = (t_0, \dots, t_{n-1})$ of finite lists of
natural numbers is an integrable group table when there is a group structure on
$\{0, \dots, n-1\}$ such that, for all $i, j < n$, the product of $i$ and $j$ is the entry of $t_i$
at index $j$, counting from $0$, and some finite group $H$ has derived subgroup $[H, H]$ isomorphic
to this group. Only the entries of $t_i$ at indices $j < n$ are read: an entry missing from a short
row is read as $0$, and entries of a row beyond index $n - 1$ are ignored (so $[[0, 1]]$ is the
table of the one-element group). -/
def IsIntegrableGroupTable (t : List (List ℕ)) : Prop :=
  ∃ inst : Group (Fin t.length),
    (∀ i j : Fin t.length, ((inst.mul i j : Fin t.length) : ℕ) = (t.getD i []).getD j 0) ∧
    -- The isomorphism is for `inst`: `Fin t.length` also has its own `Mul` (modulo the length).
    ∃ (H : Type) (_ : Group H) (_ : Finite H),
      Nonempty (@MulEquiv (commutator H) (Fin t.length) _ inst.toMul)

/-- **Kourovka Problem 21.32 (decidability of integrability).** The statement that integrable group
tables form a decidable set: some computable function decides, for every finite list
$t = (t_0, \dots, t_{n-1})$ of finite lists of natural numbers, whether $t$ is an integrable group
table, that is, whether there is a group structure on $\{0, \dots, n-1\}$ in which, for all
$i, j < n$, the product of $i$ and $j$ is the entry of $t_i$ at index $j$, counting from $0$ (an
entry missing from a short row is read as $0$ and entries beyond index $n - 1$ are ignored), and
which is isomorphic to the derived subgroup of some finite group. -/
def integrabilityDecidable : Prop :=
  ComputablePred IsIntegrableGroupTable

open Subgroup
open scoped commutatorElement

/-- A homomorphism that maps `[P, P]` onto `[Q, Q]` and is injective on `[P, P]` identifies the
derived subgroups. -/
private lemma commEquivOfMap {P Q : Type*} [Group P] [Group Q] (f : P →* Q)
    (hr : (commutator P).map f = commutator Q) (hk : ∀ x ∈ commutator P, f x = 1 → x = 1) :
    Nonempty (commutator P ≃* commutator Q) := by
  let g : commutator P →* Q := f.comp (commutator P).subtype
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_one]
    intro x hx
    exact Subtype.ext (hk x x.2 hx)
  have hr' : g.range = commutator Q := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hr]
  exact ⟨(MonoidHom.ofInjective hg).trans (MulEquiv.subgroupCongr hr')⟩

/-- A surjective homomorphism that is injective on `[P, P]` identifies the derived subgroups. -/
private lemma commEquivOfSurj {P Q : Type*} [Group P] [Group Q] (f : P →* Q)
    (hf : Function.Surjective f) (hk : ∀ x ∈ commutator P, f x = 1 → x = 1) :
    Nonempty (commutator P ≃* commutator Q) :=
  commEquivOfMap f (map_commutator_of_surjective hf) hk

/-- Homomorphisms map derived subgroups into derived subgroups. -/
private lemma map_mem_commutator {P Q : Type*} [Group P] [Group Q] (f : P →* Q) {x : P}
    (hx : x ∈ commutator P) : f x ∈ commutator Q := by
  have : (commutator P).map f ≤ commutator Q := by
    rw [map_commutator_eq, _root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact this ⟨x, hx, rfl⟩

/-- Every unit of `ℂ` has an `m`-th root for `0 < m`. -/
private lemma exists_root (m : ℕ) (hm : 0 < m) (u : ℂˣ) : ∃ v : ℂˣ, v ^ m = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ) hm
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hz
    exact u.ne_zero hz.symm
  exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩

open scoped IsMulCommutative in
/-- If the center of a finite group `M` has index `m`, some finite group of order at most
`m * m ^ |[M, M]|` has derived subgroup isomorphic to `[M, M]`: the kernel of
`(a, x) ↦ a ^ m * π (x ^ m)` on `([M, M] → ℂˣ) × M`, divided by the pairs `(π z⁻¹, z)` with
`z` central, where `π` is built from characters of the center. -/
private lemma exists_small_integral (M : Type) [Group M] [Finite M] :
    ∃ (L : Type) (_ : Group L) (_ : Finite L),
      Nat.card L ≤ (center M).index * (center M).index ^ Nat.card (commutator M) ∧
      Nonempty (commutator L ≃* commutator M) := by
  classical
  set m := (center M).index with hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
  have : NeZero (Monoid.exponent (center M)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hchar : ∀ z : center M, z ≠ 1 → ∃ χ : center M →* ℂˣ, χ z ≠ 1 := fun z hz =>
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (center M) ℂ hz
  choose χ hχ using hchar
  let χ' : commutator M → center M →* ℂˣ := fun d =>
    if h : ∃ hd : (d : M) ∈ center M, (⟨d, hd⟩ : center M) ≠ 1 then χ _ h.choose_spec else 1
  let A := commutator M → ℂˣ
  let π : center M →* A := MonoidHom.pi χ'
  have hπ : ∀ z : center M, (z : M) ∈ commutator M → π z = 1 → z = 1 := by
    intro z hz hπz
    by_contra hne
    have h : ∃ hd : ((⟨z, hz⟩ : commutator M) : M) ∈ center M,
        (⟨(⟨z, hz⟩ : commutator M), hd⟩ : center M) ≠ 1 := ⟨z.2, hne⟩
    have := congrFun hπz ⟨z, hz⟩
    change χ' ⟨z, hz⟩ z = 1 at this
    simp only [χ', dite_eq_left h] at this
    exact hχ _ h.choose_spec this
  let τ := MonoidHom.transferCenterPow M
  have hτ : ∀ z : center M, τ z = z ^ m := fun z => Subtype.ext (by simp [τ, hm])
  let Θ : A × M →* A := (powMonoidHom m).comp (MonoidHom.fst A M) *
    (π.comp τ).comp (MonoidHom.snd A M)
  have hΘ : ∀ p : A × M, Θ p = p.1 ^ m * π (τ p.2) := fun p => rfl
  let P := Θ.ker
  let κ : center M →* A × M := (π⁻¹).prod (center M).subtype
  have hκ : ∀ z, κ z ∈ P := by
    intro z
    rw [MonoidHom.mem_ker, hΘ]
    simp [κ, hτ, inv_pow]
  let κ' : center M →* P := κ.codRestrict P hκ
  let K := κ'.range
  have hKn : K.Normal := by
    constructor
    rintro _ ⟨z, rfl⟩ p
    refine ⟨z, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simp [κ', κ, mul_comm (p : A × M).1]
    · simp only [κ', κ, MonoidHom.codRestrict_apply, MonoidHom.prod_apply, Subgroup.coe_mul,
        Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, Subgroup.coe_subtype]
      rw [Subgroup.mem_center_iff.mp z.2 (p : A × M).2]
      group
  let L := P ⧸ K
  -- the second projection
  let snd' : P →* M := (MonoidHom.snd A M).comp P.subtype
  have hroot : ∀ a : A, ∃ r : A, r ^ m = a := by
    intro a
    choose rt hrt using exists_root m hm0
    exact ⟨fun d => rt (a d), funext fun d => by rw [Pi.pow_apply]; exact hrt _⟩
  choose root hroot using fun x : M => hroot (π (τ x))⁻¹
  have hrootP : ∀ x : M, ((root x, x) : A × M) ∈ P := by
    intro x
    rw [MonoidHom.mem_ker, hΘ, hroot, inv_mul_cancel]
  have hfst : ∀ p ∈ commutator P, (p : A × M).1 = 1 := by
    intro p hp
    have := Group.Abelianization.commutator_le_ker ((MonoidHom.fst A M).comp P.subtype) hp
    simpa using this
  have e1 : Nonempty (commutator P ≃* commutator M) := by
    refine commEquivOfSurj snd' (fun x => ⟨⟨(root x, x), hrootP x⟩, rfl⟩) ?_
    intro p hp h1
    exact Subtype.ext (Prod.ext (hfst p hp) h1)
  have e2 : Nonempty (commutator P ≃* commutator L) := by
    refine commEquivOfSurj (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) ?_
    intro p hp h1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    obtain ⟨z, rfl⟩ := h1
    have h2 : (z : M) ∈ commutator M := map_mem_commutator snd' hp
    have h3 : π z = 1 := by
      have := hfst _ hp
      simpa [κ', κ] using this
    rw [hπ z h2 h3, map_one]
  obtain ⟨e1⟩ := e1
  obtain ⟨e2⟩ := e2
  let T := {b : A // b ^ m = 1}
  have hmemF : ∀ (x : M) (b : T), ((root x * b.1, x) : A × M) ∈ P := by
    intro x b
    rw [MonoidHom.mem_ker, hΘ, mul_pow, b.2, mul_one, hroot, inv_mul_cancel]
  let F : (M ⧸ center M) × T → L := fun qb =>
    QuotientGroup.mk (⟨(root qb.1.out * qb.2.1, qb.1.out), hmemF _ _⟩ : P)
  have hF : Function.Surjective F := by
    intro l
    induction l using QuotientGroup.induction_on with | H p => ?_
    obtain ⟨⟨a, x⟩, hp⟩ := p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (center M) x
    have hp' : a ^ m * π (τ x) = 1 := by rw [MonoidHom.mem_ker, hΘ] at hp; exact hp
    have hr : root (Quotient.out (x : M ⧸ center M)) ^ m = (π (τ x) * π h ^ m)⁻¹ := by
      rw [hroot, hh, map_mul, hτ, map_mul, map_pow]
    refine ⟨((x : M ⧸ center M),
      ⟨a * (π h)⁻¹ * (root (Quotient.out (x : M ⧸ center M)))⁻¹, ?_⟩), ?_⟩
    · rw [mul_pow, mul_pow, inv_pow, inv_pow, hr, inv_inv, mul_comm (π (τ x)), mul_assoc,
        inv_mul_cancel_left, hp']
    · apply QuotientGroup.eq.2
      refine ⟨h⁻¹, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simp [κ', κ]
      · simp only [κ', κ, MonoidHom.codRestrict_apply, MonoidHom.prod_apply, Subgroup.coe_mul,
          Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, Subgroup.coe_subtype]
        rw [hh]
        group
  have : NeZero m := ⟨hm0.ne'⟩
  let ι : T → (commutator M → rootsOfUnity m ℂ) := fun b d =>
    ⟨b.1 d, (mem_rootsOfUnity _ _).2 (by
      have := congrFun b.2 d
      rwa [Pi.pow_apply, Pi.one_apply] at this)⟩
  have hι : Function.Injective ι := by
    intro b b' h
    apply Subtype.ext
    funext d
    have := congrArg (fun f => ((f d : rootsOfUnity m ℂ) : ℂˣ)) h
    simpa [ι] using this
  have : Finite T := Finite.of_injective ι hι
  have : Finite L := Finite.of_surjective F hF
  have hT : Nat.card T ≤ m ^ Nat.card (commutator M) :=
    calc Nat.card T ≤ Nat.card (commutator M → rootsOfUnity m ℂ) :=
          Nat.card_le_card_of_injective ι hι
      _ = m ^ Nat.card (commutator M) := by rw [Nat.card_fun, Complex.card_rootsOfUnity]
  refine ⟨L, inferInstance, inferInstance, ?_, ⟨e2.symm.trans e1⟩⟩
  calc Nat.card L ≤ Nat.card ((M ⧸ center M) × T) := Nat.card_le_card_of_surjective F hF
    _ = m * Nat.card T := by rw [Nat.card_prod]; rfl
    _ ≤ m * m ^ Nat.card (commutator M) := Nat.mul_le_mul_left _ hT

/-- If `M` is generated by the family `g`, the index of the center is at most
`|[M, M]| ^ |ι|`: by `Subgroup.quotientCenterEmbedding`, `x` is determined modulo the center by the
commutators `⁅x, g i⁆`. This is the finite-family variant of `Subgroup.index_center_le_pow`
(`Mathlib.GroupTheory.Commutator.Finite`), which bounds the index by
`|commutatorSet M| ^ Group.rank M`; it is kept local because that module is not in this file's
import closure, and concludes with `|[M, M]|` rather than `|commutatorSet M|`. -/
private lemma index_center_le {M : Type*} [Group M] {ι : Type*} [Finite ι] (g : ι → M)
    (hg : closure (Set.range g) = ⊤) [Finite (commutator M)] :
    (center M).index ≤ Nat.card (commutator M) ^ Nat.card ι := by
  have hsub : commutatorSet M ⊆ (commutator M : Set M) := by
    rintro _ ⟨a, b, rfl⟩
    exact commutator_mem_commutator (mem_top a) (mem_top b)
  have : Finite (commutatorSet M) := Finite.Set.subset _ hsub
  calc (center M).index ≤ Nat.card (Set.range g → commutatorSet M) :=
        Nat.card_le_card_of_injective _ (quotientCenterEmbedding hg).injective
    _ = Nat.card (commutatorSet M) ^ Nat.card (Set.range g) := Nat.card_fun
    _ ≤ Nat.card (commutator M) ^ Nat.card (Set.range g) :=
        Nat.pow_le_pow_left (Nat.card_mono (Set.toFinite _) hsub) _
    _ ≤ Nat.card (commutator M) ^ Nat.card ι :=
        Nat.pow_le_pow_right Nat.card_pos
          (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

/-- A finite group `H` has a subgroup with the same derived subgroup whose center has index at
most `|[H, H]| ^ (2 * |[H, H]|)`: the subgroup generated by two elements for each commutator. -/
private lemma exists_fg_subgroup {H : Type*} [Group H] [Finite H] :
    ∃ M : Subgroup H, Nonempty (commutator M ≃* commutator H) ∧
      (center M).index ≤ Nat.card (commutator H) ^ (2 * Nat.card (commutator H)) := by
  classical
  have hw : ∀ g : commutator H, ∃ p : H × H, (g : H) ∈ commutatorSet H → ⁅p.1, p.2⁆ = g := by
    intro g
    by_cases h : (g : H) ∈ commutatorSet H
    · obtain ⟨a, b, hab⟩ := h
      exact ⟨(a, b), fun _ => hab⟩
    · exact ⟨(1, 1), fun h' => absurd h' h⟩
  choose w hw using hw
  let gen : commutator H × Bool → H := fun p => if p.2 then (w p.1).1 else (w p.1).2
  obtain ⟨M, hMdef⟩ : ∃ M : Subgroup H, M = closure (Set.range gen) := ⟨_, rfl⟩
  have hM : ⁅M, M⁆ = commutator H := by
    apply le_antisymm
    · rw [_root_.commutator_def]
      exact Subgroup.commutator_mono le_top le_top
    · rw [commutator_eq_closure, closure_le]
      rintro _ ⟨a, b, rfl⟩
      have hmem : ⁅a, b⁆ ∈ commutator H := commutator_mem_commutator (mem_top a) (mem_top b)
      have : ⁅(w ⟨_, hmem⟩).1, (w ⟨_, hmem⟩).2⁆ = ⁅a, b⁆ := hw ⟨_, hmem⟩ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, ← this, hMdef]
      exact commutator_mem_commutator (subset_closure ⟨(⟨_, hmem⟩, true), rfl⟩)
        (subset_closure ⟨(⟨_, hmem⟩, false), rfl⟩)
  have e1 : Nonempty (commutator M ≃* commutator H) := by
    refine commEquivOfMap M.subtype ?_ ?_
    · rw [Subgroup.map_subtype_commutator, hM]
    · intro x _ hx
      exact Subtype.ext hx
  refine ⟨M, e1, ?_⟩
  obtain ⟨e1⟩ := e1
  let g' : commutator H × Bool → M := fun p => ⟨gen p, hMdef ▸ subset_closure ⟨p, rfl⟩⟩
  have hg' : closure (Set.range g') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have : M ≤ (closure (Set.range g')).map M.subtype := by
      conv_lhs => rw [hMdef]
      rw [closure_le]
      rintro _ ⟨p, rfl⟩
      exact ⟨g' p, subset_closure ⟨p, rfl⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := this hx
    simpa using hy
  have := index_center_le g' hg'
  rw [Nat.card_congr e1.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm] at this
  exact this

/-- If `G` of order `n` is isomorphic to the derived subgroup of a finite group, it is isomorphic
to the derived subgroup of a finite group of order at most `(n ^ (2 * n)) ^ (n + 1)`. -/
private lemma exists_bounded_integral {G : Type} [Group G] {H : Type} [Group H] [Finite H]
    (e : commutator H ≃* G) :
    ∃ (L : Type) (_ : Group L) (_ : Finite L),
      Nat.card L ≤ (Nat.card G ^ (2 * Nat.card G)) ^ (Nat.card G + 1) ∧
      Nonempty (commutator L ≃* G) := by
  obtain ⟨M, ⟨e1⟩, hidx⟩ := exists_fg_subgroup (H := H)
  obtain ⟨L, _, _, hL, ⟨e2⟩⟩ := exists_small_integral M
  refine ⟨L, inferInstance, inferInstance, ?_, ⟨(e2.trans e1).trans e⟩⟩
  have hn : Nat.card (commutator H) = Nat.card G := Nat.card_congr e.toEquiv
  have hn' : Nat.card (commutator M) = Nat.card G := (Nat.card_congr e1.toEquiv).trans hn
  rw [hn] at hidx
  rw [hn'] at hL
  calc Nat.card L ≤ (center M).index * (center M).index ^ Nat.card G := hL
    _ = (center M).index ^ (Nat.card G + 1) := by rw [pow_succ']
    _ ≤ _ := Nat.pow_le_pow_left hidx _

/-- `E` restricted to `{0, …, N - 1}` is the multiplication table of a group. -/
private def IsTab (N : ℕ) (E : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < N, ∀ j < N, E i j < N) ∧
  (∀ i < N, ∀ j < N, ∀ l < N, E (E i j) l = E i (E j l)) ∧
  ∃ u < N, (∀ i < N, E u i = i) ∧ ∀ i < N, ∃ j < N, E j i = u

/-- `F` is an injective homomorphism from the table `Et` on `{0, …, n - 1}` to the table `Ec` on
`{0, …, k - 1}` whose image contains every commutator and lies in every subset, coded by the
binary digits of a number `s < 2 ^ k`, that is closed under multiplication and contains every
commutator. Inverses and the identity are described through the equations they satisfy. -/
private def Good (n k : ℕ) (Et Ec : ℕ → ℕ → ℕ) (F : ℕ → ℕ) : Prop :=
  (∀ i < n, ∀ j < n, F (Et i j) = Ec (F i) (F j)) ∧
  (∀ i < n, ∀ j < n, F i = F j → i = j) ∧
  (∀ a < k, ∀ b < k, ∀ a' < k, ∀ b' < k, ∀ x < k, Ec x x = x → Ec a' a = x → Ec b' b = x →
      ∃ i < n, F i = Ec (Ec (Ec a b) a') b') ∧
  ∀ s < 2 ^ k,
    (∀ a < k, ∀ b < k, s / 2 ^ a % 2 = 1 → s / 2 ^ b % 2 = 1 → s / 2 ^ Ec a b % 2 = 1) →
    (∀ a < k, ∀ b < k, ∀ a' < k, ∀ b' < k, ∀ x < k, Ec x x = x → Ec a' a = x → Ec b' b = x →
        s / 2 ^ Ec (Ec (Ec a b) a') b' % 2 = 1) →
    ∀ i < n, s / 2 ^ F i % 2 = 1

/-- Bounded quantification over `N` is quantification over a type equivalent to `Fin N`. -/
private lemma forall_lt_equiv {L : Type*} {N : ℕ} (e : L ≃ Fin N) {P : ℕ → Prop} :
    (∀ i < N, P i) ↔ ∀ a : L, P (e a) :=
  ⟨fun h a => h _ (e a).2, fun h i hi => by simpa using h (e.symm ⟨i, hi⟩)⟩

/-- Bounded existential quantification over `N` is quantification over a type equivalent to
`Fin N`. -/
private lemma exists_lt_equiv {L : Type*} {N : ℕ} (e : L ≃ Fin N) {P : ℕ → Prop} :
    (∃ i < N, P i) ↔ ∃ a : L, P (e a) :=
  ⟨fun ⟨i, hi, h⟩ => ⟨e.symm ⟨i, hi⟩, by simpa using h⟩, fun ⟨a, h⟩ => ⟨_, (e a).2, h⟩⟩

/-- The multiplication table of a group, transported to `Fin N`, is a group table. -/
private lemma isTab_of_equiv {L : Type*} [Group L] {N : ℕ} (e : L ≃ Fin N) {E : ℕ → ℕ → ℕ}
    (hE : ∀ a b, E (e a) (e b) = e (a * b)) : IsTab N E := by
  unfold IsTab
  simp only [forall_lt_equiv e, exists_lt_equiv e, hE, Fin.is_lt, implies_true, true_and,
    mul_assoc, Fin.val_inj, Equiv.apply_eq_iff_eq]
  exact ⟨1, by simp, fun a => ⟨a⁻¹, by simp⟩⟩

/-- A group table defines a group structure on `Fin N`. -/
private lemma group_of_isTab {N : ℕ} {E : ℕ → ℕ → ℕ} (h : IsTab N E) :
    ∃ inst : Group (Fin N), ∀ i j : Fin N, ((inst.mul i j : Fin N) : ℕ) = E i j := by
  obtain ⟨hcl, hassoc, u, hu, hul, hinv⟩ := h
  choose inv hinvlt hinveq using hinv
  refine ⟨@Group.ofLeftAxioms (Fin N) ⟨fun a b => ⟨E a b, hcl _ a.2 _ b.2⟩⟩
    ⟨fun a => ⟨inv a a.2, hinvlt _ _⟩⟩ ⟨⟨u, hu⟩⟩ ?_ ?_ ?_, fun i j => rfl⟩
  · intro a b c
    exact Fin.ext (hassoc _ a.2 _ b.2 _ c.2)
  · intro a
    exact Fin.ext (hul _ a.2)
  · intro a
    exact Fin.ext (hinveq _ a.2)

/-- `Good`, read through equivalences with `Fin n` and `Fin k`. -/
private lemma good_iff {G L : Type*} [Group G] [Group L] {n k : ℕ} (eG : G ≃ Fin n)
    (eL : L ≃ Fin k) {Et Ec : ℕ → ℕ → ℕ} (hEt : ∀ a b, Et (eG a) (eG b) = eG (a * b))
    (hEc : ∀ a b, Ec (eL a) (eL b) = eL (a * b)) (φ : G → L) {F : ℕ → ℕ}
    (hφ : ∀ g, F (eG g) = eL (φ g)) :
    Good n k Et Ec F ↔
      (∀ g h, φ (g * h) = φ g * φ h) ∧ Function.Injective φ ∧
      (∀ a b : L, ∃ g, φ g = ⁅a, b⁆) ∧
      ∀ S : Set L, (∀ a b, a ∈ S → b ∈ S → a * b ∈ S) → (∀ a b : L, ⁅a, b⁆ ∈ S) →
        ∀ g, φ g ∈ S := by
  unfold Good
  simp only [forall_lt_equiv eG, forall_lt_equiv eL, exists_lt_equiv eG, hEt, hEc, hφ,
    Fin.val_inj, Equiv.apply_eq_iff_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro h a b
      obtain ⟨g, hg⟩ := h a b a⁻¹ b⁻¹ 1 (mul_one 1) (inv_mul_cancel a) (inv_mul_cancel b)
      exact ⟨g, hg.trans (commutatorElement_def a b).symm⟩
    · intro h a b a' b' x hx ha hb
      obtain rfl : x = 1 := mul_eq_left.mp hx
      obtain rfl := eq_inv_of_mul_eq_one_left ha
      obtain rfl := eq_inv_of_mul_eq_one_left hb
      obtain ⟨g, hg⟩ := h a b
      exact ⟨g, hg.trans (commutatorElement_def a b)⟩
  · constructor
    · intro h S hS hC g
      classical
      let g' : Fin k → Fin 2 := fun i => if eL.symm i ∈ S then 1 else 0
      have hs : ∀ a, (finFunctionFinEquiv g' : ℕ) / 2 ^ (eL a : ℕ) % 2 = 1 ↔ a ∈ S := by
        intro a
        rw [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
        by_cases ha : a ∈ S <;> simp [g', ha]
      refine (hs _).1 (h _ (finFunctionFinEquiv g').2 (fun a b ha hb => (hs _).2
        (hS a b ((hs a).1 ha) ((hs b).1 hb))) ?_ g)
      intro a b a' b' x hx ha hb
      obtain rfl : x = 1 := mul_eq_left.mp hx
      obtain rfl := eq_inv_of_mul_eq_one_left ha
      obtain rfl := eq_inv_of_mul_eq_one_left hb
      exact (hs _).2 (by simpa [commutatorElement_def] using hC a b)
    · intro h s _ hS hC g
      refine h {a | s / 2 ^ (eL a : ℕ) % 2 = 1} hS (fun a b => ?_) g
      have := hC a b a⁻¹ b⁻¹ 1 (mul_one 1) (inv_mul_cancel a) (inv_mul_cancel b)
      simpa [commutatorElement_def] using this

/-- An injective homomorphism onto the derived subgroup gives an isomorphism. -/
private lemma comm_equiv_of_good {G L : Type*} [Group G] [Group L] (φ : G → L)
    (hmul : ∀ g h, φ (g * h) = φ g * φ h) (hinj : Function.Injective φ)
    (hc : ∀ a b : L, ∃ g, φ g = ⁅a, b⁆)
    (hS : ∀ S : Set L, (∀ a b, a ∈ S → b ∈ S → a * b ∈ S) → (∀ a b : L, ⁅a, b⁆ ∈ S) →
      ∀ g, φ g ∈ S) :
    Nonempty (commutator L ≃* G) := by
  let ψ : G →* L := MonoidHom.mk' φ hmul
  have hr : ψ.range = commutator L := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      exact hS (commutator L) (fun a b ha hb => mul_mem ha hb)
        (fun a b => commutator_mem_commutator (mem_top a) (mem_top b)) g
    · rw [commutator_eq_closure, closure_le]
      rintro _ ⟨a, b, rfl⟩
      obtain ⟨g, hg⟩ := hc a b
      exact ⟨g, hg⟩
  exact ⟨((MonoidHom.ofInjective (f := ψ) hinj).trans (MulEquiv.subgroupCongr hr)).symm⟩

/-- An isomorphism from the derived subgroup gives a map with the properties of `Good`. -/
private lemma good_of_comm_equiv {G L : Type*} [Group G] [Group L] (ψ : commutator L ≃* G) :
    (∀ g h, (ψ.symm (g * h) : L) = ψ.symm g * ψ.symm h) ∧
      Function.Injective (fun g => (ψ.symm g : L)) ∧
      (∀ a b : L, ∃ g, (ψ.symm g : L) = ⁅a, b⁆) ∧
      ∀ S : Set L, (∀ a b, a ∈ S → b ∈ S → a * b ∈ S) → (∀ a b : L, ⁅a, b⁆ ∈ S) →
        ∀ g, (ψ.symm g : L) ∈ S := by
  refine ⟨fun g h => by simp, fun g h hgh => ψ.symm.injective (Subtype.ext hgh), fun a b =>
    ⟨ψ ⟨⁅a, b⁆, commutator_mem_commutator (mem_top a) (mem_top b)⟩, by simp⟩, ?_⟩
  intro S hS hC g
  have h1 : (1 : L) ∈ S := by simpa using hC 1 1
  let S' : Submonoid L := ⟨⟨S, fun ha hb => hS _ _ ha hb⟩, h1⟩
  have : (closure (commutatorSet L)).toSubmonoid ≤ S' := by
    rw [closure_toSubmonoid, Submonoid.closure_le]
    rintro x (⟨a, b, rfl⟩ | ⟨a, b, hab⟩)
    · exact hC a b
    · have : x = ⁅b, a⁆ := by rw [← inv_inv x, ← hab, commutatorElement_inv]
      rw [this]
      exact hC b a
  have hg : (ψ.symm g : L) ∈ closure (commutatorSet L) := by
    rw [← commutator_eq_closure]
    exact (ψ.symm g).2
  exact this hg

/-- The entry of a table at row `i` and column `j`, read as in `IsIntegrableGroupTable`. -/
private def entry (t : List (List ℕ)) (i j : ℕ) : ℕ := (t.getD i []).getD j 0

/-- The entry at row `i` and column `j` of the table on `Fin k` coded by `c`: digit `j + k * i` of
`c` in base `k`. -/
private def codeEntry (k c i j : ℕ) : ℕ := c / k ^ (j + k * i) % k

/-- The bounded search that decides integrability. -/
private def Dec (t : List (List ℕ)) : Prop :=
  IsTab t.length (entry t) ∧ ∃ k < (t.length ^ (2 * t.length)) ^ (t.length + 1) + 1,
    ∃ c < k ^ (k * k), IsTab k (codeEntry k c) ∧
    ∃ f < k ^ t.length, Good t.length k (entry t) (codeEntry k c) (fun i => f / k ^ i % k)

/-- An integral `L` gives codes for its table and for an embedding satisfying `Good`. -/
private lemma backward_core {G L : Type*} [Group G] [Group L] [Finite L] {n : ℕ}
    (eG : G ≃ Fin n) {Et : ℕ → ℕ → ℕ} (hEt : ∀ a b, Et (eG a) (eG b) = eG (a * b))
    (ψ : commutator L ≃* G) :
    ∃ c < Nat.card L ^ (Nat.card L * Nat.card L), IsTab (Nat.card L) (codeEntry (Nat.card L) c) ∧
      ∃ f < Nat.card L ^ n,
        Good n (Nat.card L) Et (codeEntry (Nat.card L) c)
          (fun i => f / Nat.card L ^ i % Nat.card L) := by
  let eL := Finite.equivFin L
  let g : Fin (Nat.card L * Nat.card L) → Fin (Nat.card L) := fun p =>
    eL (eL.symm (finProdFinEquiv.symm p).1 * eL.symm (finProdFinEquiv.symm p).2)
  have hcode : ∀ a b : L,
      codeEntry (Nat.card L) (finFunctionFinEquiv g) (eL a) (eL b) = eL (a * b) := by
    intro a b
    have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv g)
      (finProdFinEquiv (eL a, eL b))
    rw [Equiv.symm_apply_apply, finProdFinEquiv_apply_val] at this
    dsimp only at this
    simp only [codeEntry]
    rw [← this]
    simp only [g, Equiv.symm_apply_apply]
  refine ⟨finFunctionFinEquiv g, (finFunctionFinEquiv g).2, isTab_of_equiv eL hcode, ?_⟩
  let f' : Fin n → Fin (Nat.card L) := fun i => eL (ψ.symm (eG.symm i) : L)
  refine ⟨finFunctionFinEquiv f', (finFunctionFinEquiv f').2, ?_⟩
  refine (good_iff eG eL hEt hcode (fun g => (ψ.symm g : L)) ?_).2 (good_of_comm_equiv ψ)
  intro i
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv f') (eG i)
  rw [Equiv.symm_apply_apply] at this
  simpa [f'] using this.symm

/-- Integrability is equivalent to the bounded search. -/
private lemma dec_iff (t : List (List ℕ)) : IsIntegrableGroupTable t ↔ Dec t := by
  constructor
  · rintro ⟨instG, hG, H, instH, hH, ⟨e⟩⟩
    have htab : IsTab t.length (entry t) :=
      @isTab_of_equiv (Fin t.length) instG _ (Equiv.refl _) _ (fun a b => (hG a b).symm)
    obtain ⟨L, instL, hL, hcard, ⟨ψ⟩⟩ :=
      @exists_bounded_integral (Fin t.length) instG H instH hH e
    refine ⟨htab, Nat.card L, ?_, ?_⟩
    · simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      omega
    exact @backward_core (Fin t.length) L instG instL hL _ (Equiv.refl _) _
      (fun a b => (hG a b).symm) ψ
  · rintro ⟨htab, k, -, c, -, hctab, f, -, hgood⟩
    obtain ⟨instG, hG⟩ := group_of_isTab htab
    obtain ⟨instL, hL⟩ := group_of_isTab hctab
    have hk0 : 0 < k := by
      obtain ⟨-, -, u, hu, -⟩ := hctab
      omega
    refine ⟨instG, hG, Fin k, instL, inferInstance, ?_⟩
    let φ : Fin t.length → Fin k := fun g => ⟨f / k ^ (g : ℕ) % k, Nat.mod_lt _ hk0⟩
    obtain ⟨hmul, hinj, hc, hS⟩ := (@good_iff (Fin t.length) (Fin k) instG instL _ _
      (Equiv.refl _) (Equiv.refl _) _ _ (fun a b => (hG a b).symm) (fun a b => (hL a b).symm)
      φ _ (fun g => rfl)).1 hgood
    exact @comm_equiv_of_good (Fin t.length) (Fin k) instG instL φ hmul hinj hc hS

open Primrec

/-- Bounded universal quantification preserves primitive recursiveness. -/
private lemma pp_forall {α : Type} [Primcodable α] {R : α → ℕ → Prop}
    (hR : PrimrecPred fun p : α × ℕ => R p.1 p.2) {N : α → ℕ} (hN : Primrec N) :
    PrimrecPred fun a => ∀ x < N a, R a x :=
  ((PrimrecRel.forall_mem_list (R := fun x a => R a x) (hR.comp (snd.pair fst))).comp
    (list_range.comp hN) Primrec.id).of_eq (by simp)

/-- Bounded existential quantification preserves primitive recursiveness. -/
private lemma pp_exists {α : Type} [Primcodable α] {R : α → ℕ → Prop}
    (hR : PrimrecPred fun p : α × ℕ => R p.1 p.2) {N : α → ℕ} (hN : Primrec N) :
    PrimrecPred fun a => ∃ x < N a, R a x :=
  ((PrimrecRel.exists_mem_list (R := fun x a => R a x) (hR.comp (snd.pair fst))).comp
    (list_range.comp hN) Primrec.id).of_eq (by simp)

/-- Implication preserves primitive recursiveness. -/
private lemma pp_imp {α : Type} [Primcodable α] {p q : α → Prop} (hp : PrimrecPred p)
    (hq : PrimrecPred q) : PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun a => by tauto

/-- Equality of primitive recursive functions is primitive recursive. -/
private lemma pp_eq {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a = g a :=
  Primrec.eq.comp hf hg

/-- Comparison of primitive recursive functions is primitive recursive. -/
private lemma pp_lt {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a < g a :=
  Primrec.nat_lt.comp hf hg

/-- Powers of natural numbers are primitive recursive. -/
private lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Composable primitive recursiveness of a binary operation depending on a parameter. -/
private def PR3 {α : Type} [Primcodable α] (E : α → ℕ → ℕ → ℕ) : Prop :=
  ∀ {β : Type} [Primcodable β] {a : β → α} {i j : β → ℕ}, Primrec a → Primrec i → Primrec j →
    Primrec fun b => E (a b) (i b) (j b)

/-- Composable primitive recursiveness of a unary operation depending on a parameter. -/
private def PR2 {α : Type} [Primcodable α] (F : α → ℕ → ℕ) : Prop :=
  ∀ {β : Type} [Primcodable β] {a : β → α} {i : β → ℕ}, Primrec a → Primrec i →
    Primrec fun b => F (a b) (i b)

/-- Being a group table is primitive recursive in the parameters. -/
private lemma pp_isTab {α : Type} [Primcodable α] {N : α → ℕ} {E : α → ℕ → ℕ → ℕ}
    (hN : Primrec N) (hE : PR3 E) : PrimrecPred fun a => IsTab (N a) (E a) := by
  unfold IsTab
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)
  · refine pp_forall ?_ hN
    refine pp_forall ?_ (hN.comp fst)
    exact pp_lt (hE (fst.comp fst) (snd.comp fst) snd) (hN.comp (fst.comp fst))
  · refine pp_forall ?_ hN
    refine pp_forall ?_ (hN.comp fst)
    refine pp_forall ?_ (hN.comp (fst.comp fst))
    have a := fst.comp (fst.comp (fst.comp (Primrec.id (α := ((α × ℕ) × ℕ) × ℕ))))
    exact pp_eq (hE a (hE a (snd.comp (fst.comp fst)) (snd.comp fst)) snd)
      (hE a (snd.comp (fst.comp fst)) (hE a (snd.comp fst) snd))
  · refine pp_exists ?_ hN
    refine PrimrecPred.and ?_ ?_
    · refine pp_forall ?_ (hN.comp fst)
      exact pp_eq (hE (fst.comp fst) (snd.comp fst) snd) snd
    · refine pp_forall ?_ (hN.comp fst)
      refine pp_exists ?_ (hN.comp (fst.comp fst))
      exact pp_eq (hE (fst.comp (fst.comp fst)) snd (snd.comp fst)) (snd.comp (fst.comp fst))

/-- `Good` is primitive recursive in the parameters. -/
private lemma pp_good {α : Type} [Primcodable α] {n k : α → ℕ} {Et Ec : α → ℕ → ℕ → ℕ}
    {F : α → ℕ → ℕ} (hn : Primrec n) (hk : Primrec k) (hEt : PR3 Et) (hEc : PR3 Ec)
    (hF : PR2 F) : PrimrecPred fun a => Good (n a) (k a) (Et a) (Ec a) (F a) := by
  unfold Good
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_))
  · refine pp_forall ?_ hn
    refine pp_forall ?_ (hn.comp fst)
    exact pp_eq (hF (fst.comp fst) (hEt (fst.comp fst) (snd.comp fst) snd)) (hEc (fst.comp fst) (hF
        (fst.comp fst) (snd.comp fst)) (hF (fst.comp fst) snd))
  · refine pp_forall ?_ hn
    refine pp_forall ?_ (hn.comp fst)
    exact pp_imp (pp_eq (hF (fst.comp fst) (snd.comp fst)) (hF (fst.comp fst) snd)) (pp_eq
        (snd.comp fst) snd)
  · refine pp_forall ?_ hk
    refine pp_forall ?_ (hk.comp fst)
    refine pp_forall ?_ (hk.comp (fst.comp fst))
    refine pp_forall ?_ (hk.comp (fst.comp (fst.comp fst)))
    refine pp_forall ?_ (hk.comp (fst.comp (fst.comp (fst.comp fst))))
    refine pp_imp (pp_eq (hEc (fst.comp (fst.comp (fst.comp (fst.comp fst)))) snd snd) snd) (pp_imp
        (pp_eq (hEc (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp (fst.comp fst))
        (snd.comp (fst.comp (fst.comp (fst.comp fst))))) snd) (pp_imp (pp_eq (hEc (fst.comp
        (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst) (snd.comp (fst.comp (fst.comp fst))))
        snd) ?_))
    refine pp_exists ?_ (hn.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
    exact pp_eq (hF (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))) snd) (hEc (fst.comp
        (fst.comp (fst.comp (fst.comp (fst.comp fst))))) (hEc (fst.comp (fst.comp (fst.comp
        (fst.comp (fst.comp fst))))) (hEc (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp
        fst))))) (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))) (snd.comp (fst.comp
        (fst.comp (fst.comp fst))))) (snd.comp (fst.comp (fst.comp fst)))) (snd.comp (fst.comp
        fst)))
  · refine pp_forall ?_ (primrec_pow.comp (const 2) hk)
    refine pp_imp ?_ (pp_imp ?_ ?_)
    · refine pp_forall ?_ (hk.comp fst)
      refine pp_forall ?_ (hk.comp (fst.comp fst))
      exact pp_imp (pp_eq (nat_mod.comp (nat_div.comp (snd.comp (fst.comp fst)) (primrec_pow.comp
          (const 2) (snd.comp fst))) (const 2)) (const 1)) (pp_imp (pp_eq (nat_mod.comp
          (nat_div.comp (snd.comp (fst.comp fst)) (primrec_pow.comp (const 2) snd)) (const 2))
          (const 1)) (pp_eq (nat_mod.comp (nat_div.comp (snd.comp (fst.comp fst)) (primrec_pow.comp
          (const 2) (hEc (fst.comp (fst.comp fst)) (snd.comp fst) snd))) (const 2)) (const 1)))
    · refine pp_forall ?_ (hk.comp fst)
      refine pp_forall ?_ (hk.comp (fst.comp fst))
      refine pp_forall ?_ (hk.comp (fst.comp (fst.comp fst)))
      refine pp_forall ?_ (hk.comp (fst.comp (fst.comp (fst.comp fst))))
      refine pp_forall ?_ (hk.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
      exact pp_imp (pp_eq (hEc (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))) snd snd)
          snd) (pp_imp (pp_eq (hEc (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
          (snd.comp (fst.comp fst)) (snd.comp (fst.comp (fst.comp (fst.comp fst))))) snd) (pp_imp
          (pp_eq (hEc (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))) (snd.comp fst)
          (snd.comp (fst.comp (fst.comp fst)))) snd) (pp_eq (nat_mod.comp (nat_div.comp (snd.comp
          (fst.comp (fst.comp (fst.comp (fst.comp fst))))) (primrec_pow.comp (const 2) (hEc
          (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))) (hEc (fst.comp (fst.comp
          (fst.comp (fst.comp (fst.comp fst))))) (hEc (fst.comp (fst.comp (fst.comp (fst.comp
          (fst.comp fst))))) (snd.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp (fst.comp
          (fst.comp fst)))) (snd.comp (fst.comp fst))) (snd.comp fst)))) (const 2)) (const 1))))
    · refine pp_forall ?_ (hn.comp fst)
      exact (pp_eq (nat_mod.comp (nat_div.comp (snd.comp fst) (primrec_pow.comp (const 2) (hF
          (fst.comp fst) snd))) (const 2)) (const 1))

/-- Reading a table entry is primitive recursive. -/
private lemma pr3_entry {α : Type} [Primcodable α] {T : α → List (List ℕ)} (hT : Primrec T) :
    PR3 fun a => entry (T a) := by
  intro β _ a i j ha hi hj
  exact (list_getD 0).comp ((list_getD []).comp (hT.comp ha) hi) hj

/-- Decoding a table entry is primitive recursive. -/
private lemma pr3_code {α : Type} [Primcodable α] {K C : α → ℕ} (hK : Primrec K)
    (hC : Primrec C) : PR3 fun a => codeEntry (K a) (C a) := by
  intro β _ a i j ha hi hj
  exact nat_mod.comp (nat_div.comp (hC.comp ha) (primrec_pow.comp (hK.comp ha)
    (nat_add.comp hj (nat_mul.comp (hK.comp ha) hi)))) (hK.comp ha)

/-- The bounded search is primitive recursive. -/
private lemma pp_dec : PrimrecPred Dec := by
  unfold Dec
  refine PrimrecPred.and (pp_isTab list_length (pr3_entry Primrec.id)) ?_
  refine pp_exists ?_ (nat_add.comp (primrec_pow.comp (primrec_pow.comp list_length
    (nat_mul.comp (const 2) list_length)) (nat_add.comp list_length (const 1))) (const 1))
  refine pp_exists ?_ (primrec_pow.comp snd (nat_mul.comp snd snd))
  refine PrimrecPred.and (pp_isTab (snd.comp fst) (pr3_code (snd.comp fst) snd)) ?_
  refine pp_exists ?_ (primrec_pow.comp (snd.comp fst) (list_length.comp (fst.comp fst)))
  refine pp_good (α := ((List (List ℕ) × ℕ) × ℕ) × ℕ) (n := fun p => p.1.1.1.length)
    (k := fun p => p.1.1.2)
    (Et := fun p => entry p.1.1.1) (Ec := fun p => codeEntry p.1.1.2 p.1.2)
    (F := fun p i => p.2 / p.1.1.2 ^ i % p.1.1.2) (list_length.comp (fst.comp (fst.comp fst)))
    (snd.comp (fst.comp fst)) (pr3_entry (fst.comp (fst.comp fst)))
    (pr3_code (snd.comp (fst.comp fst)) (snd.comp fst)) ?_
  intro β _ a i ha hi
  exact nat_mod.comp (nat_div.comp (snd.comp ha) (primrec_pow.comp
    (snd.comp (fst.comp (fst.comp ha))) hi)) (snd.comp (fst.comp (fst.comp ha)))

/--
**Decidability of the integrability of group tables (Kourovka 21.32), as a statement.** Integrable
group tables form a decidable set: some computable function decides, for every finite list
$t = (t_0, \dots, t_{n-1})$ of finite lists of natural numbers, whether there is a group structure
on $\{0, \dots, n-1\}$ in which, for all $i, j < n$, the product of $i$ and $j$ is the entry of
$t_i$ at index $j$, counting from $0$ (an entry missing from a short row is read as $0$ and entries
beyond index $n - 1$ are ignored), and which is isomorphic to the derived subgroup of some finite
group. That is, the decidability part of Kourovka Problem 21.32 has a positive answer.

Kalithasan and Thomas bound the order of some integral of an integrable finite group $G$ (their
Theorem 3.3 and its Corollary), which makes the problem decidable; the 21st issue of the Kourovka
Notebook marks 21.32 solved ("Yes, it is decidable, in nondeterministic quasi-polynomial time").
The complexity bound is not formalized.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 21.32 (P. J. Cameron); resolution:
S. Kalithasan and V. Z. Thomas, On the decidability of the integrability of finite groups, preprint,
arXiv:2602.18829 (2026), Theorem 3.3 (an integrable finite group G has an integral, a group with
derived subgroup ≅ G, of order bounded in terms of |Aut(G)|, |Z(G)|, μ(G) and d(Z(G))) and its
Corollary: integrability of a finite group is decidable; Kourovka Notebook (21st issue), Problem
21.32: Yes, it is decidable, in nondeterministic quasi-polynomial time,
https://arxiv.org/abs/2602.18829.
-/
public theorem integrabilityDecidable_holds : integrabilityDecidable :=
  (pp_dec.of_eq fun t => (dec_iff t).symm).computablePred

end MathlibExt.GroupTheory.IntegrableFiniteGroupDecidableKourovka21Problem32Wanted
