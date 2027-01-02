/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import MathlibExt.GroupTheory.SupersolubleCyclicSeries
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Complement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Automorphism groups preserving a chain of subgroups of prime indices

A group of automorphisms of a finite group is supersoluble when it preserves each member of some
chain of subgroups that descends from the whole group to the trivial one through prime indices.
The members of the chain need not be normal. This is the assertion of Problem 4.71 of the Kourovka
Notebook.

Supersoluble means `IsSupersoluble`, the existence of a finite chain of normal subgroups with
cyclic factors, from `MathlibExt.GroupTheory.SupersolubleCyclicSeries`.

Source: Kourovka Notebook, 21st issue, Problem 4.71 (not read; unverified); resolution: L. A.
Shemetkov, Graduated formations of groups, Math. USSR-Sb. 23 (1974), 593-611,
https://doi.org/10.1070/SM1974v023n04ABEH002184. UnsolvedMath record UM-00700278 (`KOU-4.71`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InvariantPrimeIndexSeriesSupersolubleKourovka4Problem71Wanted

open MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
  (IsSupersoluble)

/-- **Kourovka Problem 4.71 (invariant series of prime indices).** The proposition that every group
$A$ of automorphisms of a finite group $G$ is supersoluble as soon as there are subgroups
$S_0, S_1, \dots, S_k$ of $G$, with $S_0 = G$ and $S_k = 1$, such that each $S_{i+1}$ is contained
in $S_i$ with prime index and each automorphism in $A$ maps every $S_i$ into itself. The $S_i$ are
not required to be normal in $G$. Supersoluble means having a finite chain of normal subgroups, from
the trivial subgroup to the whole group, with cyclic factors.

Source: Kourovka Notebook, 21st issue, Problem 4.71 (not read; unverified); resolution: L. A.
Shemetkov, Graduated formations of groups, Math. USSR-Sb. 23 (1974), 593-611,
https://doi.org/10.1070/SM1974v023n04ABEH002184. -/
def invariantPrimeIndexSeriesSupersoluble : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (A : Subgroup (MulAut G)) (k : ℕ) (s : ℕ → Subgroup G),
    s 0 = ⊤ → s k = ⊥ → (∀ i < k, s (i + 1) ≤ s i ∧ ((s (i + 1)).relIndex (s i)).Prime) →
    (∀ i ≤ k, ∀ a ∈ A, ∀ g ∈ s i, a g ∈ s i) → IsSupersoluble A

open Subgroup

variable {A : Type*} [Group A]

/-! ### Series of normal subgroups with cyclic factors -/

/-- `S ≤ T` are normal subgroups of `A` with `T / S` cyclic. -/
private def CyclicStep (S T : Subgroup A) : Prop :=
  S ≤ T ∧ S.Normal ∧ T.Normal ∧ ∃ x ∈ T, ∀ t ∈ T, ∃ n : ℤ, t * x ^ n ∈ S

/-- A finite ascending chain of normal subgroups of `A` with cyclic factors leads from `S` to
`T`. -/
private abbrev CyclicSeries : Subgroup A → Subgroup A → Prop := Relation.ReflTransGen CyclicStep

private lemma CyclicStep.of_hom {S T : Subgroup A} (hST : S ≤ T) (hS : S.Normal) (hT : T.Normal)
    {K : Type*} [Group K] [IsCyclic K] (f : T →* K) (hf : ∀ t, f t = 1 → (t : A) ∈ S) :
    CyclicStep S T := by
  obtain ⟨⟨_, x, rfl⟩, hx⟩ := IsCyclic.exists_generator (α := f.range)
  refine ⟨hST, hS, hT, x, x.2, fun t ht => ?_⟩
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hx ⟨f ⟨t, ht⟩, ⟨t, ht⟩, rfl⟩)
  have h : f x ^ n = f ⟨t, ht⟩ := congrArg Subtype.val hn
  exact ⟨-n, hf (⟨t, ht⟩ * x ^ (-n)) (by rw [map_mul, map_zpow, ← h, zpow_neg, mul_inv_cancel])⟩

private lemma CyclicStep.of_relIndex {S T : Subgroup A} (hST : S ≤ T) (hS : S.Normal)
    (hT : T.Normal) {p : ℕ} (hp : p.Prime) (h : S.relIndex T ∣ p) : CyclicStep S T := by
  have := Fact.mk hp
  have : IsCyclic (T ⧸ S.subgroupOf T) := isCyclic_of_card_dvd_prime h
  exact .of_hom hST hS hT (QuotientGroup.mk' (S.subgroupOf T)) fun t ht =>
    (QuotientGroup.eq_one_iff t).mp ht

private lemma CyclicStep.inf {S T : Subgroup A} (h : CyclicStep S T) (H : Subgroup A) [H.Normal] :
    CyclicStep (S ⊓ H) (T ⊓ H) := by
  obtain ⟨hST, hS, hT, x, hx, hg⟩ := h
  let f : (T ⊓ H : Subgroup A) →* zpowers (QuotientGroup.mk' S x) :=
    ((QuotientGroup.mk' S).comp (T ⊓ H).subtype).codRestrict _ fun t => by
      obtain ⟨n, hn⟩ := hg t t.2.1
      refine mem_zpowers_iff.mpr ⟨-n, ?_⟩
      rw [← map_zpow]
      refine QuotientGroup.eq.mpr ?_
      simpa [mul_assoc] using hS.conj_mem _ hn (x ^ n)
  exact .of_hom (inf_le_inf_right _ hST) inferInstance inferInstance f fun t ht =>
    ⟨(QuotientGroup.eq_one_iff _).mp (congrArg Subtype.val ht), t.2.2⟩

private lemma CyclicSeries.inf {S T : Subgroup A} (h : CyclicSeries S T) (H : Subgroup A)
    [H.Normal] : CyclicSeries (S ⊓ H) (T ⊓ H) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (h.inf H)

private lemma CyclicSeries.exists_seq {S T : Subgroup A} (h : CyclicSeries S T) :
    ∃ (k : ℕ) (s : ℕ → Subgroup A), s 0 = S ∧ s k = T ∧ ∀ i < k, s i ≤ s (i + 1) ∧ (s i).Normal ∧
      ∃ x ∈ s (i + 1), s (i + 1) = closure {x} ⊔ s i := by
  induction h with
  | refl => exact ⟨0, fun _ => S, rfl, rfl, by simp⟩
  | @tail U V _ h ih =>
    obtain ⟨k, s, h0, hk, hs⟩ := ih
    obtain ⟨hle, hU, -, x, hx, hg⟩ := h
    refine ⟨k + 1, fun i => if i ≤ k then s i else V, by simp [h0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · simpa [hi.le, Nat.succ_le_of_lt hi] using hs i hi
    · simp only [le_refl, ite_true, hk, Nat.not_succ_le_self, ite_false]
      refine ⟨hle, hU, x, hx, le_antisymm (fun t ht => ?_) (sup_le (by simpa using hx) hle)⟩
      obtain ⟨n, hn⟩ := hg t ht
      have h1 : x ^ (-n) ∈ closure {x} ⊔ U := mem_sup_left (zpow_mem (subset_closure rfl) _)
      simpa using mul_mem (mem_sup_right hn : _ ∈ closure {x} ⊔ U) h1

/-! ### Actions by endomorphisms -/

section Action

variable {G : Type*} [Group G] (φ : A →* Monoid.End G)

private lemma act_mul (a b : A) (g : G) : φ (a * b) g = φ a (φ b g) := by rw [map_mul]; rfl

private lemma act_inv (a : A) (g : G) : φ a (φ a⁻¹ g) = g := by rw [← act_mul]; simp

private lemma inv_act (a : A) (g : G) : φ a⁻¹ (φ a g) = g := by rw [← act_mul]; simp

/-- The subgroup `X` is mapped into itself by the action `φ`. -/
private def Invariant (X : Subgroup G) : Prop := ∀ a, ∀ g ∈ X, φ a g ∈ X

/-- The elements of `A` that fix every element of `H`. -/
private def fixer (H : Subgroup G) : Subgroup A where
  carrier := {a | ∀ g ∈ H, φ a g = g}
  one_mem' := by simp
  mul_mem' ha hb g hg := by rw [act_mul, hb g hg, ha g hg]
  inv_mem' {a} ha g hg := by
    have := inv_act φ a g
    rwa [ha g hg] at this

/-- The action induced on an invariant subgroup. -/
private def restrictAction (X : Subgroup G) (hX : Invariant φ X) : A →* Monoid.End X where
  toFun a := ((φ a).comp X.subtype).codRestrict X fun x => hX a x x.2
  map_one' := by
    refine MonoidHom.ext fun x => Subtype.ext ?_
    change φ 1 (x : G) = x
    simp
  map_mul' a b := MonoidHom.ext fun x => Subtype.ext (act_mul φ a b x)

/-- The action induced on the quotient by an invariant normal subgroup. -/
private def quotientAction (M : Subgroup G) [M.Normal] (hM : Invariant φ M) :
    A →* Monoid.End (G ⧸ M) where
  toFun a := QuotientGroup.map M M (φ a) (hM a)
  map_one' := by
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with | H g => ?_
    change (QuotientGroup.mk (φ 1 g) : G ⧸ M) = QuotientGroup.mk g
    simp
  map_mul' a b := by
    refine MonoidHom.ext fun x => ?_
    induction x using QuotientGroup.induction_on with | H g => ?_
    exact congrArg _ (act_mul φ a b g)

variable {φ}

private lemma mem_fixer_quotientAction {M : Subgroup G} [M.Normal] {hM : Invariant φ M} {a : A} :
    a ∈ fixer (quotientAction φ M hM) ⊤ ↔ ∀ g, φ a g * g⁻¹ ∈ M := by
  have h (g : G) : (QuotientGroup.mk (φ a g) : G ⧸ M) = QuotientGroup.mk g ↔ φ a g * g⁻¹ ∈ M := by
    rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  refine ⟨fun ha g => (h g).mp (ha (g : G ⧸ M) (mem_top _)), fun ha x _ => ?_⟩
  induction x using QuotientGroup.induction_on with | H g => ?_
  exact (h g).mpr (ha g)

private lemma invariant_top : Invariant φ ⊤ := fun _ _ _ => mem_top _

private lemma Invariant.inf {X Y : Subgroup G} (hX : Invariant φ X) (hY : Invariant φ Y) :
    Invariant φ (X ⊓ Y) := fun a g hg => ⟨hX a g hg.1, hY a g hg.2⟩

private lemma Invariant.fixer_normal {H : Subgroup G} (hH : Invariant φ H) :
    (fixer φ H).Normal := by
  refine ⟨fun c hc a g hg => ?_⟩
  rw [act_mul, act_mul, hc _ (hH _ _ hg), act_inv]

private lemma Invariant.centralizer {H : Subgroup G} (hH : Invariant φ H) :
    Invariant φ (centralizer (H : Set G)) := by
  intro a g hg
  rw [mem_centralizer_iff] at hg ⊢
  intro h hh
  rw [← act_inv φ a h, ← map_mul, ← map_mul, hg _ (hH _ _ hh)]

private lemma Invariant.normalCore {H : Subgroup G} (hH : Invariant φ H) :
    Invariant φ H.normalCore := by
  intro a g hg b
  rw [← act_inv φ a b, ← map_inv, ← map_mul, ← map_mul]
  exact hH a _ (hg _)

private lemma act_pow {a : A} {x d : G} (hd : φ a d = d) (hx : φ a x = d * x) (n : ℕ) :
    φ (a ^ n) x = d ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', act_mul, ih, map_mul, map_pow, hd, hx, pow_succ, mul_assoc]

private lemma act_commutator {a b : A} (h : ∀ g, φ a (φ b g) = φ b (φ a g)) (g : G) :
    φ (a * b * a⁻¹ * b⁻¹) g = g := by
  rw [act_mul, act_mul, act_mul, h, act_inv, act_inv]

end Action

/-! ### Invariant chains of prime indices -/

section PrimeIndexChain

variable {G : Type*} [Group G] {φ : A →* Monoid.End G}

/-- The invariant subgroup `X` has a chain of invariant subgroups down to the trivial subgroup,
each of prime index in the preceding one. -/
private inductive PrimeIndexChain (φ : A →* Monoid.End G) : Subgroup G → Prop
  | bot : PrimeIndexChain φ ⊥
  | step {X Y : Subgroup G} : Y ≤ X → Invariant φ X → (Y.relIndex X).Prime →
      PrimeIndexChain φ Y → PrimeIndexChain φ X

private lemma relIndex_dvd_index_of_normal_right [Finite G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N ∣ H.index := by
  obtain ⟨c, hc⟩ := relIndex_dvd_index_of_normal N H
  refine ⟨c, Nat.eq_of_mul_eq_mul_left (n := N.relIndex H)
    (Nat.pos_of_ne_zero index_ne_zero_of_finite) ?_⟩
  rw [← index_inf, inf_comm, index_inf, hc]
  ring

private lemma relIndex_dvd_relIndex_of_le_normalizer [Finite G] (H : Subgroup G) {N K : Subgroup G}
    (hNK : N ≤ K) (hN : K ≤ normalizer N) : H.relIndex N ∣ H.relIndex K := by
  have := (normal_subgroupOf_iff_le_normalizer hNK).mpr hN
  rw [← relIndex_subgroupOf hNK]
  exact relIndex_dvd_index_of_normal_right _ _

private lemma inf_relIndex_inf_left (H K L : Subgroup G) :
    (L ⊓ H).relIndex (L ⊓ K) = H.relIndex (L ⊓ K) := by
  rw [← inf_relIndex_right, ← inf_inf_distrib_left, inf_left_comm, inf_relIndex_right]

/-- A subgroup of prime index is maximal. -/
private lemma le_of_relIndex_dvd_prime {H J K : Subgroup G} (hHJ : H ≤ J) (hJK : J ≤ K) {p : ℕ}
    (hp : p.Prime) (h : H.relIndex K ∣ p) {g : G} (hg : g ∈ J) (hg' : g ∉ H) : K ≤ J := by
  rw [← relIndex_mul_relIndex H J K hHJ hJK] at h
  have h1 := ((Nat.dvd_prime hp).mp ((dvd_mul_right _ _).trans h)).resolve_left
    fun h => hg' (relIndex_eq_one.mp h hg)
  rw [h1] at h
  exact relIndex_eq_one.mp (Nat.dvd_one.mp
    ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by simpa using h)))

namespace PrimeIndexChain

private lemma invariant {X : Subgroup G} (h : PrimeIndexChain φ X) : Invariant φ X := by
  cases h with
  | bot => rintro a g rfl; simp
  | step _ h _ _ => exact h

private lemma of_dvd {X Y : Subgroup G} (hYX : Y ≤ X) (hX : Invariant φ X) {p : ℕ} (hp : p.Prime)
    (h : Y.relIndex X ∣ p) (hY : PrimeIndexChain φ Y) : PrimeIndexChain φ X := by
  rcases (Nat.dvd_prime hp).mp h with h | h
  · rwa [← le_antisymm hYX (relIndex_eq_one.mp h)]
  · exact .step hYX hX (h ▸ hp) hY

private lemma of_seq (k : ℕ) (s : ℕ → Subgroup G) (hk : s k = ⊥)
    (hs : ∀ i < k, s (i + 1) ≤ s i ∧ ((s (i + 1)).relIndex (s i)).Prime)
    (hi : ∀ i ≤ k, Invariant φ (s i)) : PrimeIndexChain φ (s 0) := by
  induction k generalizing s with
  | zero => rw [hk]; exact .bot
  | succ k ih =>
    exact .step (hs 0 k.succ_pos).1 (hi 0 (Nat.zero_le _)) (hs 0 k.succ_pos).2
      (ih (fun i => s (i + 1)) hk (fun i h => hs (i + 1) (Nat.succ_lt_succ h))
        fun i h => hi (i + 1) (Nat.succ_le_succ h))

private lemma inf [Finite G] {X N : Subgroup G} (h : PrimeIndexChain φ X) (hN : Invariant φ N)
    (hX : X ≤ normalizer N) : PrimeIndexChain φ (N ⊓ X) := by
  induction h with
  | bot => simpa using PrimeIndexChain.bot
  | @step X Y hYX hXi hp _ ih =>
    refine .of_dvd (inf_le_inf_left _ hYX) (hN.inf hXi) hp ?_ (ih (hYX.trans hX))
    rw [inf_relIndex_inf_left]
    refine relIndex_dvd_relIndex_of_le_normalizer _ inf_le_right
      (le_normalizer_iff.mpr fun x hx n hn => ⟨le_normalizer_iff.mp hX x hx n hn.1, ?_⟩)
    exact X.mul_mem (X.mul_mem hx hn.2) (X.inv_mem hx)

variable {G₂ : Type*} [Group G₂] {ψ : A →* Monoid.End G₂}

private lemma map {X : Subgroup G} (h : PrimeIndexChain φ X) (f : G →* G₂)
    (hf : ∀ a g, f (φ a g) = ψ a (f g)) : PrimeIndexChain ψ (X.map f) := by
  induction h with
  | bot => simpa using PrimeIndexChain.bot
  | @step X Y hYX hXi hp _ ih =>
    refine .of_dvd (map_mono hYX) ?_ hp ?_ ih
    · rintro a _ ⟨g, hg, rfl⟩
      exact ⟨φ a g, hXi a g hg, hf a g⟩
    · rw [← relIndex_comap]
      exact relIndex_dvd_of_le_left X (le_comap_map f Y)

private lemma comap {X : Subgroup G} (h : PrimeIndexChain φ X) (f : G₂ →* G)
    (hi : Function.Injective f) (hf : ∀ a g, f (ψ a g) = φ a (f g)) (hX : X ≤ f.range) :
    PrimeIndexChain ψ (X.comap f) := by
  induction h with
  | bot => rw [MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff f).mpr hi]; exact .bot
  | @step X Y hYX hXi hp _ ih =>
    refine .of_dvd (comap_mono hYX) (fun a g hg => ?_) hp ?_ (ih (hYX.trans hX))
    · change f _ ∈ X
      rw [hf]
      exact hXi a _ hg
    · rw [relIndex_comap, map_comap_eq_self hX]

end PrimeIndexChain

/-- The elements of `A` which some element of `Y` is paired with in `P`. -/
private def related (P : Subgroup (A × G)) (Y : Subgroup G) : Subgroup A :=
  (P ⊓ Y.comap (MonoidHom.snd A G)).map (MonoidHom.fst A G)

private lemma mem_related {P : Subgroup (A × G)} {Y : Subgroup G} {a : A} :
    a ∈ related P Y ↔ ∃ g ∈ Y, (a, g) ∈ P :=
  ⟨fun ⟨⟨_, g⟩, hg, h⟩ => ⟨g, hg.2, h ▸ hg.1⟩, fun ⟨g, hg, h⟩ => ⟨(a, g), ⟨h, hg⟩, rfl⟩⟩

/-- A chain of a commutative subgroup of `G` gives a series of the subgroup of `A` related to it, if
invariant subgroups of `G` are related to normal subgroups of `A`. -/
private lemma PrimeIndexChain.cyclicSeries_related [Finite G] {X : Subgroup G}
    (h : PrimeIndexChain φ X) (hc : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) {P : Subgroup (A × G)}
    (hn : ∀ Y, Invariant φ Y → (related P Y).Normal) :
    CyclicSeries (related P ⊥) (related P X) := by
  induction h with
  | bot => exact .refl
  | @step X Y hYX hXi hp hY ih =>
    refine (ih fun x hx y hy => hc x (hYX hx) y (hYX hy)).tail (.of_relIndex
      (map_mono (inf_le_inf_left P (comap_mono hYX))) (hn _ hY.invariant) (hn _ hXi) hp ?_)
    rw [related, related, ← relIndex_comap]
    refine (relIndex_dvd_of_le_left _ (le_comap_map _ _)).trans ?_
    rw [inf_relIndex_inf_left, relIndex_comap]
    have hle : (P ⊓ X.comap (MonoidHom.snd A G)).map (MonoidHom.snd A G) ≤ X :=
      map_le_iff_le_comap.mpr inf_le_right
    exact relIndex_dvd_relIndex_of_le_normalizer _ hle (le_normalizer_iff.mpr fun x hx y hy => by
      rwa [hc x hx y (hle hy), mul_inv_cancel_right])

end PrimeIndexChain

/-! ### A core-free invariant subgroup of prime index -/

section CoreFree

variable {G : Type*} [Group G] {φ : A →* Monoid.End G} {H : Subgroup G}

private lemma not_sq_index_dvd_card [Finite G] (hp : H.index.Prime) (hc : H.normalCore = ⊥) :
    ¬ H.index ^ 2 ∣ Nat.card G := by
  intro h
  rw [normalCore_eq_ker, MonoidHom.ker_eq_bot_iff] at hc
  have h1 := h.trans (card_dvd_of_injective _ hc)
  rw [Nat.card_perm, ← index_eq_card, sq, ← Nat.mul_factorial_pred hp.ne_zero,
    Nat.mul_dvd_mul_iff_left hp.pos, hp.dvd_factorial] at h1
  have := hp.pos
  omega

private lemma card_sylow [Finite G] (hp : H.index.Prime) (hc : H.normalCore = ⊥)
    (P : Sylow H.index G) : Nat.card P = H.index := by
  have := Fact.mk hp
  obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
  match n, hn with
  | 0, hn =>
    refine absurd ?_ P.not_dvd_index
    rw [P.1.card_eq_one.mp (by simpa using hn), index_bot]
    exact H.index_dvd_card
  | 1, hn => simpa using hn
  | n + 2, hn =>
    exact absurd (((pow_dvd_pow _ (by omega)).trans hn.symm.dvd).trans (card_subgroup_dvd_card _))
      (not_sq_index_dvd_card hp hc)

/-- A Sylow subgroup for the prime `|G : H|` contains a representative of each coset of `H`. -/
private lemma exists_mul_eq [Finite G] (hp : H.index.Prime) (hc : H.normalCore = ⊥)
    (P : Sylow H.index G) (g : G) : ∃ x ∈ P, ∃ h ∈ H, x * h = g := by
  have h1 : (Nat.card P.1).Coprime (Nat.card H) := by
    rw [card_sylow hp hc, hp.coprime_iff_not_dvd]
    intro h
    refine not_sq_index_dvd_card hp hc ?_
    rw [← H.card_mul_index, sq]
    exact Nat.mul_dvd_mul_right h _
  obtain ⟨⟨x, h⟩, rfl⟩ := (isComplement'_of_coprime
    (by rw [← H.card_mul_index, card_sylow hp hc, mul_comm]) h1).2 g
  exact ⟨x, x.2, h, h.2, rfl⟩

/-- The pairs `(a, z)` such that `a` acts on `G` as conjugation by `z`. -/
private def conjPairs (φ : A →* Monoid.End G) : Subgroup (A × G) where
  carrier := {u | ∀ v, φ u.1 v = u.2 * v * u.2⁻¹}
  one_mem' v := by simp
  mul_mem' {u w} hu hw v := by rw [Prod.fst_mul, act_mul, hw, hu]; simp [mul_assoc]
  inv_mem' {u} hu v := by
    have h := inv_act φ u.1 (u.2⁻¹ * v * u.2)
    rw [hu] at h
    rw [Prod.fst_inv, ← mul_inv_cancel_left u.2 v]
    simpa [mul_assoc] using h

private lemma Invariant.related_conjPairs_normal {Y : Subgroup G} (hY : Invariant φ Y) :
    (related (conjPairs φ) Y).Normal := by
  refine ⟨fun c hc a => ?_⟩
  obtain ⟨z, hz, h⟩ := mem_related.mp hc
  refine mem_related.mpr ⟨φ a z, hY a z hz, fun v => ?_⟩
  rw [act_mul, act_mul, h, map_mul, map_mul, act_inv, map_inv]

/-- An element of `A` acts on `G` as conjugation by an element of `H` if, up to an inner
automorphism, it fixes pointwise a Sylow subgroup for the prime `|G : H|`. -/
private lemma mem_related_conjPairs [Finite G] (hH : Invariant φ H) (hp : H.index.Prime)
    (hc : H.normalCore = ⊥) (P : Sylow H.index G) {a : A} (g : G)
    (hg : ∀ x ∈ P, g * φ a x * g⁻¹ = x) : a ∈ related (conjPairs φ) H := by
  have := Fact.mk hp
  have : IsCyclic P := isCyclic_of_prime_card (card_sylow hp hc P)
  obtain ⟨x₀, hx₀, h, hh, rfl⟩ := exists_mul_eq hp hc P g
  -- `P` is commutative, so the factor of `g` in `P` can be dropped
  have h1 : ∀ x ∈ P, h * φ a x * h⁻¹ = x := fun x hx => by
    have h2 : h * φ a x * h⁻¹ = x₀⁻¹ * (x₀ * h * φ a x * (x₀ * h)⁻¹) * x₀ := by group
    have h3 : x * x₀ = x₀ * x := congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : P) ⟨x₀, hx₀⟩)
    rw [h2, hg x hx, mul_assoc, h3, inv_mul_cancel_left]
  have h2 : ∀ u, u⁻¹ * (h * φ a u * h⁻¹) ∈ H := fun u => by
    obtain ⟨x, hx, k, hk, rfl⟩ := exists_mul_eq hp hc P u
    have h3 : (x * k)⁻¹ * (h * φ a (x * k) * h⁻¹) =
        k⁻¹ * (x⁻¹ * (h * φ a x * h⁻¹)) * (h * φ a k * h⁻¹) := by rw [map_mul]; group
    rw [h3, h1 x hx, inv_mul_cancel, mul_one]
    exact H.mul_mem (H.inv_mem hk) (H.mul_mem (H.mul_mem hh (hH a k hk)) (H.inv_mem hh))
  refine mem_related.mpr ⟨h⁻¹, H.inv_mem hh, fun v => ?_⟩
  have h3 : v⁻¹ * (h * φ a v * h⁻¹) ∈ H.normalCore := fun b => by
    have h4 : b * (v⁻¹ * (h * φ a v * h⁻¹)) * b⁻¹ = ((v * b⁻¹)⁻¹ * (h * φ a (v * b⁻¹) * h⁻¹)) *
        (b⁻¹⁻¹ * (h * φ a b⁻¹ * h⁻¹))⁻¹ := by rw [map_mul]; group
    rw [h4]
    exact H.mul_mem (h2 _) (H.inv_mem (h2 _))
  rw [hc, mem_bot, inv_mul_eq_one] at h3
  nth_rw 2 [h3]
  group

/-- The pairs `(a, σ)` such that `σ` is the restriction to `P` of the action of `a` followed by an
inner automorphism of `G`. -/
private def restrictionPairs (φ : A →* Monoid.End G) (P : Subgroup G) :
    Subgroup (A × MulAut P) where
  carrier := {u | ∃ g, ∀ x : P, (u.2 x : G) = g * φ u.1 x * g⁻¹}
  one_mem' := ⟨1, fun x => by simp⟩
  mul_mem' := by
    rintro ⟨a, σ⟩ ⟨b, τ⟩ ⟨g, hg⟩ ⟨k, hk⟩
    refine ⟨g * φ a k, fun x => ?_⟩
    change ((σ (τ x) : P) : G) = _
    rw [hg, hk, map_mul, map_mul, map_inv, Prod.fst_mul, act_mul]
    group
  inv_mem' := by
    rintro ⟨a, σ⟩ ⟨g, hg⟩
    refine ⟨(φ a⁻¹ g)⁻¹, fun x => ?_⟩
    have h1 := hg (σ⁻¹ x)
    rw [MulAut.apply_inv_self] at h1
    change ((σ⁻¹ x : P) : G) = (φ a⁻¹ g)⁻¹ * φ a⁻¹ x * (φ a⁻¹ g)⁻¹⁻¹
    rw [h1, map_mul, map_mul, inv_act, map_inv (φ a⁻¹) g]
    simp [mul_assoc]

private lemma exists_mem_restrictionPairs [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (a : A) : ∃ σ, (a, σ) ∈ restrictionPairs φ P.1 := by
  have hs : Function.Surjective (φ a) := fun g => ⟨_, act_inv φ a g⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (P.mapSurjective hs) P
  have hg' : ∀ x ∈ P, g * φ a x * g⁻¹ ∈ P := fun x hx => by
    rw [← hg]
    exact ⟨φ a x, ⟨x, hx, rfl⟩, rfl⟩
  let f : P →* P := (((MulAut.conj g).toMonoidHom.comp (φ a)).comp P.1.subtype).codRestrict P.1
    fun x => hg' x x.2
  have hf : Function.Injective f := fun x y h => by
    have h1 : g * φ a x * g⁻¹ = g * φ a y * g⁻¹ := congrArg Subtype.val h
    have h2 := mul_left_cancel (mul_right_cancel h1)
    exact Subtype.ext (by rw [← inv_act φ a x, h2, inv_act])
  exact ⟨MulEquiv.ofBijective f (Finite.injective_iff_bijective.mp hf), g, fun x => rfl⟩

/-- Modulo the elements acting on `G` as conjugation by an element of `H`, the group `A` is
cyclic. -/
private lemma cyclicStep_related_conjPairs [Finite G] (hH : Invariant φ H) (hp : H.index.Prime)
    (hc : H.normalCore = ⊥) : CyclicStep (related (conjPairs φ) H) ⊤ := by
  have := Fact.mk hp
  let P : Sylow H.index G := Classical.choice inferInstance
  have hP : Nat.card P = H.index := card_sylow hp hc P
  have : IsCyclic P := isCyclic_of_prime_card hP
  have : IsCyclic (MulAut P) := by
    have e := IsCyclic.mulAutMulEquiv P
    rw [hP] at e
    exact isCyclic_of_surjective e.symm e.symm.surjective
  obtain ⟨⟨_, ⟨c, σ⟩, hσ, rfl⟩, hg⟩ := IsCyclic.exists_generator
    (α := (restrictionPairs φ P.1).map (MonoidHom.snd A (MulAut P.1)))
  refine ⟨le_top, hH.related_conjPairs_normal, inferInstance, c, mem_top _, fun t _ => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_mem_restrictionPairs (φ := φ) P t
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hg ⟨τ, _, hτ, rfl⟩)
  have h1 : σ ^ n = τ := congrArg Subtype.val hn
  obtain ⟨g, h2⟩ := mul_mem hτ (zpow_mem hσ (-n))
  refine ⟨-n, mem_related_conjPairs hH hp hc P g fun x hx => (h2 ⟨x, hx⟩).symm.trans ?_⟩
  simp [← h1]

/-- If `H` has prime index and trivial core, then the group of actions on `G` of the elements fixing
`H` pointwise has a series of normal subgroups of `A` with cyclic factors. -/
private lemma cyclicSeries_of_normalCore_eq_bot [Finite G] (hp : H.index.Prime)
    (hc : H.normalCore = ⊥) (hch : PrimeIndexChain φ H) :
    CyclicSeries (fixer φ ⊤) (fixer φ H) := by
  have hH := hch.invariant
  have := hH.fixer_normal
  have h1 := (cyclicStep_related_conjPairs hH hp hc).inf (fixer φ H)
  rw [top_inf_eq] at h1
  refine .tail ?_ h1
  have h2 := (hch.inf hH.centralizer (le_normalizer_iff.mpr fun h hh k hk => by
      rwa [mem_centralizer_iff.mp hk h hh, mul_inv_cancel_right])).cyclicSeries_related
    (fun x hx y hy => mem_centralizer_iff.mp hy.1 x hx.2) (P := conjPairs φ)
    fun Y hY => hY.related_conjPairs_normal
  convert h2 using 1
  · ext c
    simp only [mem_related, mem_bot, exists_eq_left]
    exact ⟨fun h v => by simp [h v (mem_top v)], fun h v _ => by simpa using h v⟩
  · ext c
    refine ⟨fun ⟨h, hcH⟩ => ?_, fun h => ?_⟩
    · obtain ⟨z, hz, h⟩ := mem_related.mp h
      refine mem_related.mpr ⟨z, ⟨mem_centralizer_iff.mpr fun t ht => ?_, hz⟩, h⟩
      have h3 := h t
      rwa [hcH t ht, eq_mul_inv_iff_mul_eq] at h3
    · obtain ⟨z, hz, h⟩ := mem_related.mp h
      refine ⟨mem_related.mpr ⟨z, hz.2, h⟩, fun t ht => ?_⟩
      rw [h t, ← mem_centralizer_iff.mp hz.1 t ht, mul_inv_cancel_right]

end CoreFree

/-! ### Actions on elementary abelian sections -/

section ElementaryAbelian

/-- An automorphism `α` of a nontrivial finite commutative group of prime exponent `q` with
`α ^ (q - 1) = 1` maps some nontrivial element to a power of itself. -/
private lemma exists_map_eq_pow {q : ℕ} (hq : q.Prime) {W : Type*} [CommGroup W] [Finite W]
    [Nontrivial W] (hW : ∀ w : W, w ^ q = 1) (α : MulAut W) (hα : α ^ (q - 1) = 1) :
    ∃ m : ℕ, ∃ w ≠ 1, α w = w ^ m := by
  have := Fact.mk hq
  let _ : Module (ZMod q) (Additive W) := AddCommGroup.zmodModule (n := q) hW
  let F : MulAut W →* Module.End (ZMod q) (Additive W) :=
    { toFun β := β.toMonoidHom.toAdditive.toZModLinearMap q
      map_one' := rfl
      map_mul' _ _ := rfl }
  let f := F α
  have hf : f ^ (q - 1) = 1 := by rw [← map_pow, hα, map_one]
  have h1 : minpoly (ZMod q) f ∣ Polynomial.X ^ q - Polynomial.X := by
    have h2 : f ^ (q - 1 + 1) = f := by rw [pow_succ, hf, one_mul]
    rw [Nat.sub_one_add_one hq.ne_zero] at h2
    exact minpoly.dvd _ _ (by simp [h2])
  have h2 : (minpoly (ZMod q) f).Splits := by
    have h3 := FiniteField.splits_X_pow_card_sub_X (K := ZMod q) (p := q)
    rw [ZMod.card, Algebra.algebraMap_self, Polynomial.map_id] at h3
    exact h3.of_dvd (Polynomial.X_pow_sub_X_ne_zero hq.one_lt) h1
  obtain ⟨μ, hμ⟩ := h2.exists_eval_eq_zero
    (minpoly.degree_pos (Algebra.IsIntegral.isIntegral f)).ne'
  obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_of_isRoot hμ).exists_hasEigenvector
  have h3 := hv.apply_eq_smul
  rw [← ZMod.natCast_zmod_val μ, Nat.cast_smul_eq_nsmul] at h3
  exact ⟨μ.val, v.toMul, hv.2, h3⟩

/-- Let `B ≠ 1` be a normal elementary abelian `q`-subgroup of a finite group `Q`, and let `R` be a
normal subgroup of `Q` such that `Q / R` is abelian of exponent dividing `q - 1` and every element
of `R` has a `q`-power power centralizing `B`. Then `B` contains a normal subgroup of `Q` of order
`q`. -/
private lemma exists_normal_card_eq {Q : Type*} [Group Q] [Finite Q] {q : ℕ} (hq : q.Prime)
    {B R : Subgroup Q} (hBn : B.Normal) (hRn : R.Normal) (hB : B ≠ ⊥) (hBq : ∀ b ∈ B, b ^ q = 1)
    (hBc : ∀ b ∈ B, ∀ b' ∈ B, b * b' = b' * b)
    (hR : ∀ a, a ^ (q - 1) ∈ R) (hR' : ∀ a t, a * t * a⁻¹ * t⁻¹ ∈ R)
    (hRB : ∀ r ∈ R, ∃ n, ∀ b ∈ B, r ^ q ^ n * b * (r ^ q ^ n)⁻¹ = b) :
    ∃ W : Subgroup Q, W.Normal ∧ W ≤ B ∧ Nat.card W = q := by
  have := Fact.mk hq
  obtain ⟨W, ⟨hW, hWB, hW1⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
    (fun W : Subgroup Q => W.Normal ∧ W ≤ B ∧ W ≠ ⊥) ⟨B, hBn, le_rfl, hB⟩
  have hmin' : ∀ V : Subgroup Q, V.Normal → V ≤ W → ∀ w ∈ V, w ≠ 1 → W ≤ V :=
    fun V hV h1 w hw hw1 => hmin ⟨hV, h1.trans hWB, fun h => hw1 (by simpa [h] using hw)⟩ h1
  have : Nontrivial W := (nontrivial_iff_ne_bot W).mpr hW1
  have hWq : ∀ w : W, w ^ q = 1 := fun w => Subtype.ext (hBq w (hWB w.2))
  let _ : CommGroup W :=
    { mul_comm := fun x y => Subtype.ext (hBc x (hWB x.2) y (hWB y.2)) }
  -- a `q`-group acting on the `q`-group `W` fixes a nontrivial element, so `R` centralizes `W`
  have hRW : ∀ r ∈ R, ∀ w ∈ W, r * w * r⁻¹ = w := by
    let ρ : R →* MulAut W := MulAut.conjNormal.comp R.subtype
    have hρ : IsPGroup q ρ.range := by
      rintro ⟨_, r, rfl⟩
      obtain ⟨n, hn⟩ := hRB r r.2
      refine ⟨n, Subtype.ext (MulEquiv.ext fun w => Subtype.ext ?_)⟩
      change ((ρ r ^ q ^ n) w : Q) = w
      rw [← map_pow]
      exact hn w (hWB w.2)
    have h1 : q ∣ Nat.card W := by
      obtain ⟨w, hw⟩ := exists_ne (1 : W)
      rw [← orderOf_eq_prime (hWq w) hw]
      exact orderOf_dvd_natCard w
    obtain ⟨w, hw, hw1⟩ := hρ.exists_fixed_point_of_prime_dvd_card_of_fixed_point W h1 (a := 1)
      fun σ => map_one σ.1
    have h2 : W ≤ centralizer (R : Set Q) := (hmin' (W ⊓ centralizer (R : Set Q)) inferInstance
      inf_le_left w ⟨w.2, mem_centralizer_iff.mpr fun r hr => mul_inv_eq_iff_eq_mul.mp
        (congrArg Subtype.val (hw ⟨_, ⟨r, hr⟩, rfl⟩))⟩
      (fun h => hw1 (Subtype.ext h.symm))).trans inf_le_right
    intro r hr v hv
    rw [mem_centralizer_iff.mp (h2 hv) r hr, mul_inv_cancel_right]
  -- hence `Q` acts on `W` through commuting maps, all of them power maps
  have hpow : ∀ a : Q, ∃ m : ℕ, ∀ w ∈ W, a * w * a⁻¹ = w ^ m := fun a => by
    obtain ⟨m, w, hw1, hw⟩ := exists_map_eq_pow hq hWq (MulAut.conjNormal a) (by
      rw [← map_pow]
      exact MulEquiv.ext fun w => Subtype.ext (hRW _ (hR a) w w.2))
    let E : Subgroup Q := ((MulAut.conjNormal a : MulAut W).toMonoidHom.eqLocus
      (powMonoidHom m)).map W.subtype
    have hE : E.Normal := ⟨by
      rintro _ ⟨x, hx, rfl⟩ t
      refine ⟨⟨_, hW.conj_mem x x.2 t⟩, Subtype.ext ?_, rfl⟩
      have hx' : a * x * a⁻¹ = (x : Q) ^ m := congrArg Subtype.val hx
      change a * (t * x * t⁻¹) * a⁻¹ = (t * x * t⁻¹) ^ m
      rw [conj_pow, ← hRW _ (hR' a t) _ (hW.conj_mem _ (pow_mem x.2 m) t), ← hx']
      group⟩
    refine ⟨m, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hmin' E hE (map_subtype_le _) w ⟨w, hw, rfl⟩
      (fun h => hw1 (Subtype.ext h)) hx
    exact congrArg Subtype.val hy
  obtain ⟨w, hw⟩ := exists_ne (1 : W)
  have hw' : (w : Q) ≠ 1 := fun h => hw (Subtype.ext h)
  have hz : (zpowers (w : Q)).Normal := ⟨by
    rintro _ ⟨n, rfl⟩ a
    obtain ⟨m, hm⟩ := hpow a
    refine ⟨m * n, ?_⟩
    change (w : Q) ^ (m * n : ℤ) = a * (w : Q) ^ n * a⁻¹
    rw [← conj_zpow, hm w w.2, zpow_mul, zpow_natCast]⟩
  refine ⟨W, hW, hWB, ?_⟩
  rw [le_antisymm (hmin' _ hz (zpowers_le.mpr w.2) w (mem_zpowers _) hw') (zpowers_le.mpr w.2),
    Nat.card_zpowers]
  exact orderOf_eq_prime (hBq w (hWB w.2)) hw'

/-- If `B / D` is an elementary abelian `q`-group, `A / R` is abelian of exponent dividing `q - 1`,
and every element of `R` has a `q`-power power centralizing `B / D`, then `B / D` has a series of
normal subgroups of `A` with cyclic factors. -/
private lemma cyclicSeries_of_elementaryAbelian [Finite A] {q : ℕ} (hq : q.Prime) {R : Subgroup A}
    (hRn : R.Normal) (hR : ∀ a, a ^ (q - 1) ∈ R) (hR' : ∀ a t, a * t * a⁻¹ * t⁻¹ ∈ R)
    {B : Subgroup A} (hB : B.Normal) (D : Subgroup A) (hD : D.Normal) (hDB : D ≤ B)
    (hBq : ∀ b ∈ B, b ^ q ∈ D) (hBc : ∀ b ∈ B, ∀ b' ∈ B, b * b' * b⁻¹ * b'⁻¹ ∈ D)
    (hRB : ∀ r ∈ R, ∃ n, ∀ b ∈ B, r ^ q ^ n * b * (r ^ q ^ n)⁻¹ * b⁻¹ ∈ D) :
    CyclicSeries D B := by
  induction D using WellFoundedGT.induction with
  | ind D ih =>
    rcases hDB.eq_or_lt with rfl | hlt
    · exact .refl
    let π := QuotientGroup.mk' D
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective D
    have hk : ∀ x, π x = 1 ↔ x ∈ D := fun x => QuotientGroup.eq_one_iff x
    obtain ⟨V, hV, hVB, hVq⟩ := exists_normal_card_eq (Q := A ⧸ D) hq (B := B.map π) (R := R.map π)
      (hB.map π hπ) (hRn.map π hπ)
      (fun h => hlt.not_ge fun x hx => (hk x).mp (by simpa [h] using mem_map_of_mem π hx))
      (by rintro _ ⟨b, hb, rfl⟩; rw [← map_pow]; exact (hk _).mpr (hBq b hb))
      (by
        rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
        have h := (hk _).mpr (hBc b hb c hc)
        rwa [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
          mul_inv_eq_iff_eq_mul] at h)
      (fun a => by
        obtain ⟨a, rfl⟩ := hπ a
        exact ⟨_, hR a, map_pow _ _ _⟩)
      (fun a t => by
        obtain ⟨a, rfl⟩ := hπ a
        obtain ⟨t, rfl⟩ := hπ t
        exact ⟨_, hR' a t, by simp⟩)
      (by
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨n, hn⟩ := hRB r hr
        refine ⟨n, ?_⟩
        rintro _ ⟨b, hb, rfl⟩
        have h := (hk _).mpr (hn b hb)
        rw [map_mul, map_inv, mul_inv_eq_one] at h
        simpa using h)
    have hDV : D ≤ V.comap π := fun x hx => by
      change π x ∈ V
      rw [(hk x).mpr hx]
      exact one_mem V
    have hVB' : V.comap π ≤ B := fun x hx => by
      obtain ⟨b, hb, h⟩ := hVB hx
      simpa using B.mul_mem hb (hDB ((hk (b⁻¹ * x)).mp (by simp [h])))
    have hcard : D.relIndex (V.comap π) = q := by
      have h := relIndex_ker (V.comap π) π
      rwa [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective hπ, hVq] at h
    refine .head (.of_relIndex hDV hD inferInstance hq hcard.dvd) (ih _ (hDV.lt_of_ne fun h => ?_)
      inferInstance hVB' (fun b hb => hDV (hBq b hb)) (fun b hb c hc => hDV (hBc b hb c hc))
      fun r hr => (hRB r hr).imp fun n hn b hb => hDV (hn b hb))
    rw [← h, relIndex_self] at hcard
    exact hq.one_lt.ne hcard

variable {G : Type*} [Group G] {φ : A →* Monoid.End G}

/-- A group acting on a group of prime order `q` acts through an abelian group of exponent dividing
`q - 1`. -/
private lemma pow_and_commutator_mem_fixer {q : ℕ} (hq : q.Prime) (hG : Nat.card G = q) :
    (∀ a, a ^ (q - 1) ∈ fixer φ ⊤) ∧ ∀ a t, a * t * a⁻¹ * t⁻¹ ∈ fixer φ ⊤ := by
  subst hG
  have := Fact.mk hq
  have : IsCyclic G := isCyclic_of_prime_card rfl
  let _ : MulDistribMulAction A G :=
    { smul a g := φ a g
      one_smul g := by change φ 1 g = g; simp
      mul_smul a b g := act_mul φ a b g
      smul_mul a g h := map_mul (φ a) g h
      smul_one a := map_one (φ a) }
  let ρ : A →* (ZMod (Nat.card G))ˣ :=
    (IsCyclic.mulAutMulEquiv G).toMonoidHom.comp (MulDistribMulAction.toMulAut A G)
  have hρ : ∀ a, ρ a = 1 → a ∈ fixer φ ⊤ := fun a h g _ =>
    DFunLike.congr_fun ((IsCyclic.mulAutMulEquiv G).map_eq_one_iff.mp h) g
  refine ⟨fun a => hρ _ ?_, fun a t => hρ _ ?_⟩
  · rw [map_pow, ZMod.units_pow_card_sub_one_eq_one]
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm, mul_inv_cancel_right,
      mul_inv_cancel]

/-- If an elementary abelian `q`-subgroup `X` of `G` has an invariant chain of prime indices, then
`A` acts on `X` as an extension of a `q`-group by an abelian group of exponent dividing `q - 1`. -/
private lemma PrimeIndexChain.exists_normal [Finite G] {X : Subgroup G} (h : PrimeIndexChain φ X)
    {q : ℕ} (hq : q.Prime) (hX : ∀ x ∈ X, x ^ q = 1) (hc : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x) :
    ∃ R : Subgroup A, R.Normal ∧ (∀ a, a ^ (q - 1) ∈ R) ∧ (∀ a t, a * t * a⁻¹ * t⁻¹ ∈ R) ∧
      ∀ r ∈ R, ∃ n, r ^ q ^ n ∈ fixer φ X := by
  induction h with
  | bot => exact ⟨⊤, inferInstance, fun _ => mem_top _, fun _ _ => mem_top _, fun r _ =>
      ⟨0, by rintro g rfl; simp⟩⟩
  | @step X Y hYX hXi hp hY ih =>
    obtain ⟨R, hRn, hR1, hR2, hR3⟩ := ih (fun x hx => hX x (hYX hx))
      fun x hx y hy => hc x (hYX hx) y (hYX hy)
    have hYn : (Y.subgroupOf X).Normal := (normal_subgroupOf_iff_le_normalizer hYX).mpr
      (le_normalizer_iff.mpr fun x hx y hy => by
        rwa [hc x hx y (hYX hy), mul_inv_cancel_right])
    have hYi : Invariant (restrictAction φ X hXi) (Y.subgroupOf X) := fun a x hx =>
      hY.invariant a x hx
    have hcard : Nat.card (X ⧸ Y.subgroupOf X) = q := by
      change Y.relIndex X = q
      have : Nontrivial (X ⧸ Y.subgroupOf X) := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
      obtain ⟨g, hg⟩ := exists_ne (1 : X ⧸ Y.subgroupOf X)
      have h1 : orderOf g ∣ Y.relIndex X := orderOf_dvd_natCard g
      have h2 : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one (by
        induction g using QuotientGroup.induction_on with | H x => ?_
        rw [← QuotientGroup.mk_pow, show x ^ q = 1 from Subtype.ext (hX x x.2),
          QuotientGroup.mk_one])
      have h3 := mt orderOf_eq_one_iff.mp hg
      rw [← ((Nat.dvd_prime hp).mp h1).resolve_left h3, ((Nat.dvd_prime hq).mp h2).resolve_left h3]
    set K := fixer (quotientAction (restrictAction φ X hXi) _ hYi) ⊤ with hK
    have hKn : K.Normal := invariant_top.fixer_normal
    obtain ⟨h1, h2⟩ := pow_and_commutator_mem_fixer
      (φ := quotientAction (restrictAction φ X hXi) _ hYi) hq hcard
    refine ⟨R ⊓ K, inferInstance, fun a => ⟨hR1 a, h1 a⟩, fun a t => ⟨hR2 a t, h2 a t⟩,
      fun r hr => ?_⟩
    obtain ⟨n, hn⟩ := hR3 r hr.1
    refine ⟨n + 1, fun x hx => ?_⟩
    have h3 : φ (r ^ q ^ n) x * x⁻¹ ∈ Y :=
      mem_fixer_quotientAction.mp (pow_mem hr.2 (q ^ n)) ⟨x, hx⟩
    rw [pow_succ, pow_mul, act_pow (hn _ h3) (by simp), hX _ (hYX h3), one_mul]

end ElementaryAbelian

/-! ### An invariant normal subgroup below a subgroup of prime index -/

section InvariantNormal

variable {G : Type*} [Group G] {φ : A →* Monoid.End G} {H M : Subgroup G}

private lemma fixer_inf_fixer_normal [M.Normal] (hH : Invariant φ H) (hM : Invariant φ M) :
    (fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤).Normal := by
  have := hH.fixer_normal
  have := (invariant_top (φ := quotientAction φ M hM)).fixer_normal
  infer_instance

private lemma mem_related_graph {B : Subgroup A} {f : B →* G} {Y : Subgroup G} {b : A} :
    b ∈ related (B.subtype.prod f).range Y ↔ ∃ h : b ∈ B, f ⟨b, h⟩ ∈ Y :=
  mem_related.trans ⟨fun ⟨_, hy, ⟨c, h⟩⟩ => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    exact ⟨c.2, hy⟩, fun ⟨h, hy⟩ => ⟨_, hy, ⟨b, h⟩, rfl⟩⟩

/-- The case of `cyclicSeries_of_minimal` where `M` is central. -/
private lemma cyclicSeries_of_le_center [Finite G] [M.Normal] (hH : Invariant φ H)
    (hp : H.index.Prime) (hM : Invariant φ M) (hMH : M ≤ H) (hMZ : M ≤ center G)
    (hch : PrimeIndexChain φ M) :
    CyclicSeries (fixer φ ⊤) (fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤) := by
  obtain ⟨g, -, hg⟩ := IsConcreteLE.not_le_iff_exists.mp fun h : ⊤ ≤ H =>
    hp.ne_one (index_eq_one.mpr (top_le_iff.mp h))
  have hBn := fixer_inf_fixer_normal hH hM
  set B := fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤ with hB
  have hBM : ∀ b ∈ B, ∀ v, φ b v * v⁻¹ ∈ M := fun b hb => mem_fixer_quotientAction.mp hb.2
  have hcomm : ∀ b ∈ B, ∀ v w, w * (φ b v * v⁻¹) = φ b v * v⁻¹ * w := fun b hb v =>
    mem_center_iff.mp (hMZ (hBM b hb v))
  -- the displacements by `b` form a homomorphism which is trivial on `H`
  let δ (b : B) : G →* G := MonoidHom.mk' (fun v => φ b v * v⁻¹) fun v w => by
    rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc _ w⁻¹, ← hcomm b b.2 w, mul_assoc]
  have hδ (b : B) (Y : Subgroup G) (h : δ b g ∈ Y) (v : G) : δ b v ∈ Y :=
    le_of_relIndex_dvd_prime (H := H) (J := Y.comap (δ b)) (fun v hv => by
      change φ b v * v⁻¹ ∈ Y
      rw [b.2.1 v hv, mul_inv_cancel]
      exact one_mem Y) le_top hp (by rw [relIndex_top_right]) h hg (mem_top v)
  let f : B →* G := MonoidHom.mk' (fun b => δ b g) fun b c => by
    change φ (b * c : A) g * g⁻¹ = φ b g * g⁻¹ * (φ c g * g⁻¹)
    have h := b.2.1 _ (hMH (hBM c c.2 g))
    rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
    rw [act_mul, h, mul_assoc, ← hcomm c c.2]
  have h := hch.cyclicSeries_related (fun x hx y _ => (mem_center_iff.mp (hMZ hx) y).symm)
    (P := (B.subtype.prod f).range) fun Y hY => ⟨fun b hb a => by
      obtain ⟨hb, h⟩ := mem_related_graph.mp hb
      refine mem_related_graph.mpr ⟨hBn.conj_mem b hb a, ?_⟩
      have h1 := hY a _ (hδ ⟨b, hb⟩ Y h (φ a⁻¹ g))
      change φ a (φ b (φ a⁻¹ g) * (φ a⁻¹ g)⁻¹) ∈ Y at h1
      rwa [map_mul, map_inv (φ a), act_inv, ← act_mul, ← act_mul] at h1⟩
  convert h using 1
  · ext b
    rw [mem_related_graph]
    refine ⟨fun hb => ⟨⟨fun v _ => hb v (mem_top v), mem_fixer_quotientAction.mpr fun v => ?_⟩, ?_⟩,
      fun ⟨hb, h⟩ v _ => mul_inv_eq_one.mp (hδ ⟨b, hb⟩ ⊥ h v)⟩
    · rw [hb v (mem_top v), mul_inv_cancel]; exact one_mem _
    · exact mul_inv_eq_one.mpr (hb g (mem_top g))
  · ext b
    exact ⟨fun hb => mem_related_graph.mpr ⟨hb, hBM b hb g⟩, fun hb => (mem_related_graph.mp hb).1⟩

/-- The case of `cyclicSeries_of_minimal` where `M` is elementary abelian and `H` contains its
centralizer. -/
private lemma cyclicSeries_of_centralizer_le [Finite A] [Finite G] [M.Normal] (hH : Invariant φ H)
    (hM : Invariant φ M) (hMH : M ≤ H) (hMc : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hch : PrimeIndexChain φ M) {q : ℕ} (hq : q.Prime) (hMq : ∀ x ∈ M, x ^ q = 1)
    (hL : centralizer (M : Set G) ≤ H) :
    CyclicSeries (fixer φ ⊤) (fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤) := by
  obtain ⟨R, hRn, hR1, hR2, hR3⟩ := hch.exists_normal hq hMq hMc
  have hBn := fixer_inf_fixer_normal hH hM
  set B := fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤ with hB
  have hBM : ∀ b ∈ B, ∀ g, φ b g * g⁻¹ ∈ M := fun b hb => mem_fixer_quotientAction.mp hb.2
  refine cyclicSeries_of_elementaryAbelian hq hRn hR1 hR2 hBn _ invariant_top.fixer_normal
    (fun b hb => ⟨fun g _ => hb g (mem_top g), mem_fixer_quotientAction.mpr fun g => by
      rw [hb g (mem_top g), mul_inv_cancel]; exact one_mem _⟩) ?_ ?_ ?_
  · intro b hb g _
    rw [act_pow (hb.1 _ (hMH (hBM b hb g))) (by simp), hMq _ (hBM b hb g), one_mul]
  · have h1 : ∀ b ∈ B, ∀ c ∈ B, ∀ g, φ b (φ c g) = φ c g * g⁻¹ * (φ b g * g⁻¹) * g :=
      fun b hb c hc g => by
        nth_rw 1 [← inv_mul_cancel_right (φ c g) g]
        rw [map_mul, hb.1 _ (hMH (hBM c hc g))]
        simp [mul_assoc]
    intro b hb c hc g _
    refine act_commutator (fun g => ?_) g
    rw [h1 b hb c hc, h1 c hc b hb, hMc _ (hBM c hc g) _ (hBM b hb g)]
  · intro r hr
    obtain ⟨n, hn⟩ := hR3 r hr
    refine ⟨n, fun b hb g _ => ?_⟩
    generalize r ^ q ^ n = a at hn
    have hai : ∀ m ∈ M, φ a⁻¹ m = m := (inv_mem hn : a⁻¹ ∈ fixer φ M)
    suffices h : ∀ g, φ (a * b * a⁻¹) g = φ b g by rw [act_mul, h, act_inv]
    intro g
    -- `a⁻¹` moves `g` by an element of the centralizer of `M`, which `b` fixes
    have h1 : φ a⁻¹ g * g⁻¹ ∈ centralizer (M : Set G) := mem_centralizer_iff.mpr fun m hm => by
      have h2 := hai _ (by simpa using (inferInstance : M.Normal).conj_mem m hm g⁻¹ :
        g⁻¹ * m * g ∈ M)
      rw [map_mul, map_mul, hai m hm, map_inv] at h2
      have h3 : m * (φ a⁻¹ g * g⁻¹) = φ a⁻¹ g * ((φ a⁻¹ g)⁻¹ * m * φ a⁻¹ g) * g⁻¹ := by group
      rw [h3, h2]
      group
    have h2 : φ b (φ a⁻¹ g) = φ b g * g⁻¹ * φ a⁻¹ g := by
      have h3 := hb.1 _ (hL h1)
      rw [map_mul, map_inv (φ b) g, mul_inv_eq_iff_eq_mul] at h3
      rw [h3, ← inv_mul_cancel_right (φ b g) g, ← mul_assoc,
        ← mem_centralizer_iff.mp h1 _ (hBM b hb g)]
      simp [mul_assoc]
    rw [act_mul, act_mul, h2, map_mul, hn _ (hBM b hb g), act_inv, inv_mul_cancel_right]

/-- Let `H` have prime index and let `M ≤ H` be a minimal invariant normal subgroup of `G` whose
centralizer is `G` or lies in `H`. Then the group of actions on `G` of the elements that fix `H`
pointwise and act trivially on `G / M` has a series of normal subgroups of `A` with cyclic
factors. -/
private lemma cyclicSeries_of_minimal [Finite A] [Finite G] [hMn : M.Normal] (hp : H.index.Prime)
    (hch : PrimeIndexChain φ H) (hM : Invariant φ M) (hMH : M ≤ H) (hM1 : M ≠ ⊥)
    (hmin : ∀ V : Subgroup G, V.Normal → Invariant φ V → V ≤ M → V = ⊥ ∨ M ≤ V)
    (hL : centralizer (M : Set G) = ⊤ ∨ centralizer (M : Set G) ≤ H) :
    CyclicSeries (fixer φ ⊤) (fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤) := by
  have hH := hch.invariant
  have hchM : PrimeIndexChain φ M := by
    have h1 := hch.inf hM le_normalizer_of_normal
    rwa [inf_eq_left.mpr hMH] at h1
  rcases hL with hL | hL
  · exact cyclicSeries_of_le_center hH hp hM hMH (centralizer_eq_top_iff_subset.mp hL) hchM
  rcases hmin (M ⊓ centralizer (M : Set G)) inferInstance (hM.inf hM.centralizer)
    inf_le_left with hZ | hZ
  · have h1 : fixer φ H ⊓ fixer (quotientAction φ M hM) ⊤ = fixer φ ⊤ := by
      refine le_antisymm (fun b hb g _ => ?_) fun b hb => ⟨fun g _ => hb g (mem_top g),
        mem_fixer_quotientAction.mpr fun g => by
          rw [hb g (mem_top g), mul_inv_cancel]; exact one_mem _⟩
      have h3 : φ b g * g⁻¹ ∈ M ⊓ centralizer (M : Set G) :=
        ⟨mem_fixer_quotientAction.mp hb.2 g, mem_centralizer_iff.mpr fun m hm => by
          have h5 := hb.1 _ (hMH (by simpa using hMn.conj_mem m hm g⁻¹ : g⁻¹ * m * g ∈ M))
          rw [map_mul, map_mul, hb.1 m (hMH hm), map_inv] at h5
          have h6 : m * (φ b g * g⁻¹) = φ b g * ((φ b g)⁻¹ * m * φ b g) * g⁻¹ := by group
          rw [h6, h5]
          group⟩
      rwa [hZ, mem_bot, mul_inv_eq_one] at h3
    rw [h1]
  have hMc : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := fun x hx y hy =>
    mem_centralizer_iff.mp (hZ hy).2 x hx
  -- `M` has prime exponent
  obtain ⟨q, hq, hqM⟩ := Nat.exists_prime_and_dvd (M.one_lt_card_iff_ne_bot.mpr hM1).ne'
  have := Fact.mk hq
  obtain ⟨m, hm⟩ := exists_prime_orderOf_dvd_card' q hqM
  let T : Subgroup G :=
    { carrier := {x | x ∈ M ∧ x ^ q = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [(show Commute x y from hMc x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hT : T.Normal := ⟨fun x hx g => ⟨hMn.conj_mem x hx.1 g, by
    rw [conj_pow, hx.2, mul_one, mul_inv_cancel]⟩⟩
  rcases hmin T hT (fun a x hx => ⟨hM a x hx.1, by rw [← map_pow, hx.2, map_one]⟩)
    (fun x hx => hx.1) with h1 | h1
  · have h2 : (m : G) ∈ T := ⟨m.2, by rw [← hm, ← coe_pow, pow_orderOf_eq_one, coe_one]⟩
    rw [h1, mem_bot, OneMemClass.coe_eq_one] at h2
    rw [h2, orderOf_one] at hm
    exact absurd hm hq.one_lt.ne
  · exact cyclicSeries_of_centralizer_le hH hM hMH hMc hchM hq (fun x hx => (h1 hx).2) hL

end InvariantNormal

/-! ### The theorem -/

/-- If `G` has an invariant chain of prime indices, then the group of actions of `A` on `G` has a
series of normal subgroups with cyclic factors. -/
private theorem PrimeIndexChain.cyclicSeries_top.{u} [Finite A] {G : Type u} [Group G] [Finite G]
    {φ : A →* Monoid.End G} (h : PrimeIndexChain φ ⊤) : CyclicSeries (fixer φ ⊤) ⊤ := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    subst hn
    generalize hX : (⊤ : Subgroup G) = X at h
    cases h with
    | bot =>
      have h1 : fixer φ ⊥ = ⊤ := by
        rw [eq_top_iff]
        rintro a - g rfl
        simp
      rw [h1]
    | @step _ H _ _ hp hch =>
      subst hX
      have hchG := PrimeIndexChain.step le_top invariant_top hp hch
      rw [relIndex_top_right] at hp
      have hH := hch.invariant
      have hHn := hH.fixer_normal
      have hH1 : H ≠ ⊤ := fun h => hp.ne_one (index_eq_one.mpr h)
      -- the action on a proper invariant subgroup
      have hres : ∀ X : Subgroup G, X ≠ ⊤ → PrimeIndexChain φ X → CyclicSeries (fixer φ X) ⊤ :=
        fun X hX hchX => by
          have h1 := hchX.comap (ψ := restrictAction φ X hchX.invariant) X.subtype
            X.subtype_injective (fun a g => rfl) (by rw [range_subtype])
          rw [← subgroupOf, subgroupOf_self] at h1
          convert ih (Nat.card X) (by simpa using card_lt_of_lt (lt_top_iff_ne_top.mpr hX)) h1 rfl
            using 1
          ext a
          exact ⟨fun h g _ => Subtype.ext (h g g.2), fun h g hg =>
            congrArg Subtype.val (h ⟨g, hg⟩ (mem_top _))⟩
      by_cases hcore : H.normalCore = ⊥
      · exact (cyclicSeries_of_normalCore_eq_bot hp hcore hch).trans (hres H hH1 hch)
      obtain ⟨M, ⟨hMn, hM, hMH, hM1⟩, hmin⟩ := exists_minimal_of_wellFoundedLT
        (fun M : Subgroup G => M.Normal ∧ Invariant φ M ∧ M ≤ H ∧ M ≠ ⊥)
        ⟨H.normalCore, inferInstance, hH.normalCore, H.normalCore_le, hcore⟩
      by_cases hL : centralizer (M : Set G) = ⊤ ∨ centralizer (M : Set G) ≤ H
      · -- the action on `G / M`
        have hs : CyclicSeries (fixer (quotientAction φ M hM) ⊤) ⊤ := by
          refine ih (Nat.card (G ⧸ M)) ?_ (φ := quotientAction φ M hM) ?_ rfl
          · rw [← M.card_mul_index, index_eq_card]
            exact lt_mul_of_one_lt_left Nat.card_pos (M.one_lt_card_iff_ne_bot.mpr hM1)
          · have h2 := hchG.map (ψ := quotientAction φ M hM) (QuotientGroup.mk' M) (fun a g => rfl)
            rwa [map_top_of_surjective _ (QuotientGroup.mk'_surjective M)] at h2
        replace hs := hs.inf (fixer φ H)
        rw [top_inf_eq, inf_comm] at hs
        exact ((cyclicSeries_of_minimal hp hch hM hMH hM1 (fun V h1 h2 h3 =>
          or_iff_not_imp_left.mpr fun h4 => hmin ⟨h1, h2, h3.trans hMH, h4⟩ h3) hL).trans hs).trans
            (hres H hH1 hch)
      · -- the actions on the centralizer of `M` and on `H` determine that on `G`
        push Not at hL
        obtain ⟨g, hgL, hgH⟩ := IsConcreteLE.not_le_iff_exists.mp hL.2
        have hchL := hchG.inf hM.centralizer le_normalizer_of_normal
        rw [inf_top_eq] at hchL
        have hs := (hres _ hL.1 hchL).inf (fixer φ H)
        have h1 : fixer φ (centralizer (M : Set G)) ⊓ fixer φ H = fixer φ ⊤ := by
          refine le_antisymm (fun a ha v hv => ?_) fun a ha => ⟨fun v _ => ha v (mem_top v),
            fun v _ => ha v (mem_top v)⟩
          exact le_of_relIndex_dvd_prime (H := H) (J := (φ a : G →* G).eqLocus (MonoidHom.id G))
            ha.2 le_top hp (by rw [relIndex_top_right]) (ha.1 g hgL) hgH hv
        rw [top_inf_eq, h1] at hs
        exact hs.trans (hres H hH1 hch)

/-- **Shemetkov's theorem on automorphism groups preserving a prime-index series.** Let $A$ be a
group of automorphisms of a finite group $G$. Suppose that some finite chain of subgroups descends
from $G$ to the trivial subgroup, each of prime index in the one before it, and that every
automorphism in $A$ maps each subgroup of the chain into itself. Then $A$ is supersoluble: it has a
finite chain of normal subgroups, from the trivial subgroup to $A$, with cyclic factors. The
subgroups of $G$ in the chain need not be normal in $G$. This is the assertion of Problem 4.71 of
the Kourovka Notebook.

Source: Kourovka Notebook, 21st issue, Problem 4.71 (not read; unverified); resolution: L. A.
Shemetkov, Graduated formations of groups, Math. USSR-Sb. 23 (1974), 593-611,
https://doi.org/10.1070/SM1974v023n04ABEH002184. -/
theorem invariantPrimeIndexSeriesSupersoluble_holds :
    invariantPrimeIndexSeriesSupersoluble := by
  intro G _ _ A k s h0 hk hs hinv
  let φ : A →* Monoid.End G := MulDistribMulAction.toMonoidEnd A G
  have h1 : PrimeIndexChain φ ⊤ := h0 ▸ .of_seq k s hk hs fun i hi a => hinv i hi a a.2
  have h2 : fixer φ ⊤ = ⊥ := eq_bot_iff.mpr fun a ha =>
    Subtype.ext (MulEquiv.ext fun g => ha g (mem_top g))
  exact (h2 ▸ h1.cyclicSeries_top).exists_seq

end MathlibExt.GroupTheory.InvariantPrimeIndexSeriesSupersolubleKourovka4Problem71Wanted
