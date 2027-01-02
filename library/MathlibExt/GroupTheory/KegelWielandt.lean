/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.SchurZassenhaus
import MathlibExt.GroupTheory.BurnsidePaqb

/-!
# The Kegel–Wielandt theorem

A finite group which is the product of two nilpotent subgroups is solvable. The two factors may have
any orders, and neither is assumed to be normal.

## Main result

* `KegelWielandt.isSolvable_of_isNilpotent`: if every element of a finite group `G` is a product
  `a * b` with `a ∈ A` and `b ∈ B`, where the subgroups `A` and `B` are nilpotent, then `G` is
  solvable.

## References

* H. Wielandt, *Über Produkte von nilpotenten Gruppen*, Illinois J. Math. 2 (1958), 611–618.
* O. H. Kegel, *Produkte nilpotenter Gruppen*, Arch. Math. (Basel) 12 (1961), 90–93.
-/

open Subgroup
open scoped Pointwise commutatorElement

namespace KegelWielandt

/-! ### Products of two subgroups -/

section Products

variable {G : Type*} [Group G] {A B X Y : Subgroup G}

private theorem card_mul_mul_card_inf (A B : Subgroup G) :
    Nat.card ((A : Set G) * (B : Set G) : Set G) * Nat.card (A ⊓ B : Subgroup G) =
      Nat.card A * Nat.card B := by
  have h₁ : MulAction.stabilizer A ((1 : G) : G ⧸ B) = B.subgroupOf A := by
    ext a
    rw [MulAction.mem_stabilizer_iff, mem_subgroupOf, Subgroup.smul_def,
      MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq]
    simp
  have h₂ : (A : Set G).image (QuotientGroup.mk : G → G ⧸ B) =
      MulAction.orbit A ((1 : G) : G ⧸ B) := by
    ext q
    simp [MulAction.mem_orbit_iff, Subgroup.smul_def]
  rw [card_mul_eq_card_subgroup_mul_card_quotient, h₂, Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer, h₁, mul_assoc, inf_comm, ← relIndex, relIndex_mul_card, mul_comm]

/-- `A` and `B` permute: `BA ⊆ AB`. -/
private def Permutes (A B : Subgroup G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B, b * a = a' * b'

private theorem Permutes.symm (h : Permutes A B) : Permutes B A := by
  intro b hb a ha
  obtain ⟨a', ha', b', hb', e⟩ := h a⁻¹ (inv_mem ha) b⁻¹ (inv_mem hb)
  exact ⟨b'⁻¹, inv_mem hb', a'⁻¹, inv_mem ha', by
    rw [← mul_inv_rev, ← e, mul_inv_rev, inv_inv, inv_inv]⟩

private theorem Permutes.sup_left (h : Permutes A X) (h' : Permutes B X) : Permutes (A ⊔ B) X := by
  have hgen : ∀ x ∈ (A : Set G) ∪ B, ∀ b ∈ X, ∃ x' ∈ A ⊔ B, ∃ b' ∈ X, b * x = x' * b' := by
    rintro x (hx | hx) b hb
    · obtain ⟨a, ha, b', hb', e⟩ := h x hx b hb
      exact ⟨a, mem_sup_left ha, b', hb', e⟩
    · obtain ⟨a, ha, b', hb', e⟩ := h' x hx b hb
      exact ⟨a, mem_sup_right ha, b', hb', e⟩
  intro x hx
  rw [sup_eq_closure] at hx
  induction hx using closure_induction'' with
  | one => exact fun b hb => ⟨1, one_mem _, b, hb, by simp⟩
  | mem x hx => exact hgen x hx
  | inv_mem x hx => exact hgen _ (hx.imp (inv_mem ·) (inv_mem ·))
  | mul x y _ _ hx hy =>
    intro b hb
    obtain ⟨x', hx', b', hb', e⟩ := hx b hb
    obtain ⟨y', hy', b'', hb'', e'⟩ := hy b' hb'
    exact ⟨x' * y', mul_mem hx' hy', b'', hb'', by rw [← mul_assoc, e, mul_assoc, e', mul_assoc]⟩

private theorem Permutes.card_sup (h : Permutes A B) :
    Nat.card (A ⊔ B : Subgroup G) * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  have hset : ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) := by
    refine subset_antisymm (fun x hx => ?_) ?_
    · rw [SetLike.mem_coe, sup_eq_closure_mul] at hx
      have hmul : ∀ x ∈ (A : Set G) * (B : Set G), x⁻¹ ∈ (A : Set G) * (B : Set G) := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        obtain ⟨a', ha', b', hb', e⟩ := h a⁻¹ (inv_mem ha) b⁻¹ (inv_mem hb)
        exact ⟨a', ha', b', hb', by simpa using e.symm⟩
      induction hx using closure_induction'' with
      | one => exact ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
      | mem x hx => exact hx
      | inv_mem x hx => exact hmul x hx
      | mul x y _ _ hx hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        obtain ⟨c, hc, d, hd, rfl⟩ := hy
        obtain ⟨c', hc', b', hb', e⟩ := h c hc b hb
        refine ⟨a * c', mul_mem ha hc', b' * d, mul_mem hb' hd, ?_⟩
        calc a * c' * (b' * d) = a * (c' * b') * d := by group
          _ = _ := by rw [← e]; group
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem (mem_sup_left ha) (mem_sup_right hb)
  have h₁ := card_mul_mul_card_inf A B
  rwa [← hset] at h₁

/-- `A` and `B` permute if they lie in a subgroup `H` with `|H| |A ∩ B| ≤ |A| |B|`. -/
private theorem permutes_of_card_le [Finite G] {H : Subgroup G} (hA : A ≤ H) (hB : B ≤ H)
    (h : Nat.card H * Nat.card (A ⊓ B : Subgroup G) ≤ Nat.card A * Nat.card B) :
    Permutes A B := by
  have h₁ : (A : Set G) * (B : Set G) ⊆ (H : Set G) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (hA ha) (hB hb)
  have h₂ := Set.eq_of_subset_of_ncard_le h₁ (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.le_of_mul_le_mul_right ((card_mul_mul_card_inf A B).symm ▸ h) Nat.card_pos)
    (Set.toFinite _)
  intro a ha b hb
  obtain ⟨a', ha', b', hb', e⟩ := h₂.symm.subset (mul_mem (hB hb) (hA ha))
  exact ⟨a', ha', b', hb', e.symm⟩

private theorem permutes_of_le_normalizer (h : B ≤ normalizer (A : Set G)) : Permutes A B :=
  fun a ha b hb => ⟨b * a * b⁻¹, (mem_normalizer_iff.1 (h hb) a).1 ha, b, hb, by group⟩

private theorem Permutes.smul (h : Permutes A B) (g : G) :
    Permutes (MulAut.conj g • A) (MulAut.conj g • B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  obtain ⟨a', ha', b', hb', e⟩ := h a ha b hb
  exact ⟨_, ⟨a', ha', rfl⟩, _, ⟨b', hb', rfl⟩, by simpa [map_mul] using congrArg (MulAut.conj g) e⟩

private theorem smul_eq_self {g : G} (hg : g ∈ normalizer (A : Set G)) : MulAut.conj g • A = A := by
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem]
  simpa [MulAut.smul_def] using (mem_normalizer_iff''.1 hg x).symm

private theorem card_smul (g : G) (A : Subgroup G) :
    Nat.card (MulAut.conj g • A : Subgroup G) = Nat.card A :=
  (Nat.card_congr (equivSMul (MulAut.conj g) A).toEquiv).symm

private theorem mem_normalizer_of_smul_le [Finite G] {g : G} (hg : MulAut.conj g • A ≤ A) :
    g ∈ normalizer (A : Set G) := by
  have h := eq_of_le_of_card_ge hg (card_smul g A).ge
  refine mem_normalizer_iff.2 fun x => ⟨fun hx => hg ⟨x, hx, rfl⟩, fun hx => ?_⟩
  rw [← h] at hx
  obtain ⟨y, hy, e⟩ := hx
  have : y = x := by simpa using e
  exact this ▸ hy

/-- If `G = AB`, where `A` normalizes `X` and `B` normalizes `Y`, then `X` permutes with all
conjugates of `Y` as soon as it permutes with `Y`. -/
private theorem Permutes.all_conj (hG : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b)
    (hA : A ≤ normalizer (X : Set G)) (hB : B ≤ normalizer (Y : Set G)) (h : Permutes X Y)
    (g : G) : Permutes X (MulAut.conj g • Y) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hG g
  have h₁ := h.smul a
  rwa [smul_eq_self (hA ha), ← smul_eq_self (hB hb), ← mul_smul, ← map_mul] at h₁

end Products

/-! ### Kegel's lemma -/

section Kegel

variable {G : Type*} [Group G]

private theorem isSolvable_of_le {H K : Subgroup G} (h : H ≤ K) (hK : Group.IsSolvable K) :
    Group.IsSolvable H :=
  Group.isSolvable_of_isSolvable_injective (f := inclusion h) (inclusion_injective h)

private theorem nat_eq_pq {n p q : ℕ} (hn : n ≠ 0) (hpq : p ≠ q)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → r = p ∨ r = q) :
    n = p ^ n.factorization p * q ^ n.factorization q := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Finset.prod_subset (s₂ := {p, q})]
  · rw [Finset.prod_pair hpq]
  · intro r hr
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hr
    simpa using h r hr.1 hr.2.1
  · intro r _ hr
    rw [Finsupp.notMem_support_iff.1 hr, pow_zero]

/-- The order of `H` is divisible by no prime other than `p` and `q`. -/
private def IsPQ (p q : ℕ) (H : Subgroup G) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ Nat.card H → r = p ∨ r = q

private theorem IsPQ.isSolvable [Finite G] {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {H : Subgroup G}
    (h : IsPQ p q H) : Group.IsSolvable H := by
  have := Fintype.ofFinite H
  by_cases hpq : p = q
  · subst hpq
    refine BurnsidePaqb.burnside_paqb p p (Nat.card H).primeFactorsList.length 0 hp hp ?_
    rw [← Nat.card_eq_fintype_card, pow_zero, mul_one]
    exact Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun hr hrd =>
      (h _ hr hrd).elim id id
  · refine BurnsidePaqb.burnside_paqb p q ((Nat.card H).factorization p)
      ((Nat.card H).factorization q) hp hq ?_
    rw [← Nat.card_eq_fintype_card]
    exact nat_eq_pq Nat.card_pos.ne' hpq h

private theorem IsPQ.of_le_sup [Finite G] {p q : ℕ} {X Y Z : Subgroup G} (hX : IsPQ p q X)
    (hY : IsPQ p q Y) (h : Permutes X Y) (hZ : Z ≤ X ⊔ Y) : IsPQ p q Z := by
  intro r hr hrd
  exact ((Nat.Prime.dvd_mul hr).1 ((hrd.trans (card_dvd_of_le hZ)).trans ⟨_, h.card_sup.symm⟩)).elim
    (hX r hr) (hY r hr)

/-- If `G` has no nontrivial solvable normal subgroup, then a normal subgroup `N` of `G` has no
nontrivial normal `{p, q}`-subgroup `T`. -/
private theorem IsPQ.eq_bot [Finite G]
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) {N T : Subgroup G} [hN : N.Normal] (hTN : T ≤ N)
    (hNT : N ≤ normalizer (T : Set G)) (hT : IsPQ p q T) : T = ⊥ := by
  -- `R` is a largest normal `{p, q}`-subgroup of `N`; it is normal in `G`
  obtain ⟨R, hTR, hR⟩ := (Set.toFinite {R : Subgroup G | R ≤ N ∧ N ≤ normalizer (R : Set G) ∧
    IsPQ p q R}).exists_le_maximal ⟨hTN, hNT, hT⟩
  obtain ⟨hRN, hNR, hRp⟩ := hR.prop
  have hRn : R.Normal := by
    refine normalizer_eq_top_iff.1 (top_le_iff.1 fun g _ => mem_normalizer_of_smul_le ?_)
    have hgN : MulAut.conj g • R ≤ N := by
      rintro _ ⟨x, hx, rfl⟩
      exact hN.conj_mem x (hRN hx) g
    have hgR : N ≤ normalizer ((MulAut.conj g • R : Subgroup G) : Set G) := by
      refine fun n hn => mem_normalizer_of_smul_le ?_
      have hn' : g⁻¹ * n * g ∈ normalizer (R : Set G) := hNR (by simpa using hN.conj_mem n hn g⁻¹)
      rw [← mul_smul, ← map_mul, show n * g = g * (g⁻¹ * n * g) by group, map_mul, mul_smul,
        smul_eq_self hn']
    refine le_sup_right.trans (hR.le_of_ge (y := R ⊔ MulAut.conj g • R) ⟨sup_le hRN hgN,
      fun n hn => mem_normalizer_of_smul_le ?_, hRp.of_le_sup (fun r hr hrd => hRp r hr
        (by rwa [card_smul] at hrd)) (permutes_of_le_normalizer (hgN.trans hNR)) le_rfl⟩
      le_sup_left)
    rw [smul_sup, smul_eq_self (hNR hn), smul_eq_self (hgR hn)]
  exact le_bot_iff.1 (hTR.trans (hrad R hRn (hRp.isSolvable hp hq)).le)

/-- **Kegel's lemma** for groups without nontrivial solvable normal subgroups: if the
`{p, q}`-subgroup `X` permutes with all conjugates of the `{p, q}`-subgroup `Y`, then the normal
closures of `X` and `Y` commute. -/
private theorem kegel [Finite G] (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {X Y : Subgroup G} (hX : IsPQ p q X)
    (hY : IsPQ p q Y) (hXY : ∀ g : G, Permutes X (MulAut.conj g • Y)) :
    normalClosure (X : Set G) ≤ centralizer (normalClosure (Y : Set G) : Set G) := by
  obtain ⟨Z, hXZ, hZ⟩ := (Set.toFinite {Z : Subgroup G | IsPQ p q Z ∧
    ∀ g : G, Permutes Z (MulAut.conj g • Y)}).exists_le_maximal ⟨hX, hXY⟩
  obtain ⟨hZ₁, hZ₂⟩ := hZ.prop
  set N := normalClosure (Y : Set G) with hN
  -- by maximality `N` normalizes `Z`
  have hNZ : N ≤ normalizer (Z : Set G) := by
    refine (closure_le _).2 fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨g, rfl⟩ := isConj_iff.1 hyx
    have hxY : g * y * g⁻¹ ∈ MulAut.conj g • Y := ⟨y, hy, rfl⟩
    generalize g * y * g⁻¹ = x at hxY
    have hsub : Z ⊔ MulAut.conj x • Z ≤ Z ⊔ MulAut.conj g • Y := by
      refine sup_le le_sup_left ?_
      rintro _ ⟨z, hz, rfl⟩
      exact mul_mem (mul_mem (mem_sup_right hxY) (mem_sup_left hz)) (inv_mem (mem_sup_right hxY))
    refine mem_normalizer_of_smul_le (le_sup_right.trans (hZ.le_of_ge
      ⟨hZ₁.of_le_sup (fun r hr hrd => hY r hr (by rwa [card_smul] at hrd)) (hZ₂ g) hsub,
        fun h => (hZ₂ h).sup_left ?_⟩ le_sup_left))
    have := (hZ₂ (x⁻¹ * h)).smul x
    rwa [← mul_smul, ← map_mul, mul_inv_cancel_left] at this
  -- so `Z ∩ N` is a normal `{p, q}`-subgroup of `N`, hence trivial
  have hinf : Z ⊓ N = ⊥ := by
    refine IsPQ.eq_bot hrad hp hq (N := N) inf_le_right (fun n hn => ?_)
      fun r hr hrd => hZ₁ r hr (hrd.trans (card_dvd_of_le inf_le_left))
    exact mem_normalizer_iff.2 fun x => Iff.and (mem_normalizer_iff.1 (hNZ hn) x)
      (mem_normalizer_iff.1 (le_normalizer hn) x)
  have hcent : Z ≤ centralizer (N : Set G) := by
    refine fun z hz => mem_centralizer_iff.2 fun y hy => ?_
    have h : ⁅z, y⁆ ∈ Z ⊓ N := by
      refine ⟨?_, N.mul_mem ((inferInstance : N.Normal).conj_mem y hy z) (N.inv_mem hy)⟩
      rw [commutatorElement_def, mul_assoc, mul_assoc]
      exact Z.mul_mem hz (by
        simpa [mul_assoc] using (mem_normalizer_iff.1 (hNZ hy) _).1 (Z.inv_mem hz))
    rw [hinf, mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h.symm
  exact normalClosure_le_normal (hXZ.trans hcent)

end Kegel

private theorem isNilpotent_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K)
    (hK : Group.IsNilpotent K) : Group.IsNilpotent H :=
  isNilpotent_of_ker_le_center (inclusion h) ((ker_inclusion h).le.trans bot_le)

private theorem isNilpotent_subgroupOf {G : Type*} [Group G] {H : Subgroup G}
    (hH : Group.IsNilpotent H) (K : Subgroup G) : Group.IsNilpotent (H.subgroupOf K) := by
  have := isNilpotent_of_le (inf_le_left : H ⊓ K ≤ H) hH
  rw [← inf_subgroupOf_right]
  exact Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe inf_le_right).symm

/-! ### The minimal counterexample -/

/-- `G = AB` is a counterexample of least order. -/
private structure Ctx {G : Type} [Group G] [Finite G] (A B : Subgroup G) : Prop where
  ih : ∀ (H : Type) [Group H] [Finite H], Nat.card H < Nat.card G → ∀ A B : Subgroup H,
    Group.IsNilpotent A → Group.IsNilpotent B → (∀ h : H, ∃ a ∈ A, ∃ b ∈ B, h = a * b) →
      Group.IsSolvable H
  not_isSolvable : ¬ Group.IsSolvable G
  nilA : Group.IsNilpotent A
  nilB : Group.IsNilpotent B
  mul : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b

/-- `F` is the product of its intersections with `A` and `B`. -/
private def Factorized {G : Type*} [Group G] (A B F : Subgroup G) : Prop :=
  ∀ g ∈ F, ∃ a ∈ A ⊓ F, ∃ b ∈ B ⊓ F, g = a * b

namespace Ctx

variable {G : Type} [Group G] [Finite G] {A B : Subgroup G}

private theorem symm (h : Ctx A B) : Ctx B A where
  ih := h.ih
  not_isSolvable := h.not_isSolvable
  nilA := h.nilB
  nilB := h.nilA
  mul g := by
    obtain ⟨a, ha, b, hb, e⟩ := h.mul g⁻¹
    exact ⟨b⁻¹, inv_mem hb, a⁻¹, inv_mem ha, by rw [← mul_inv_rev, ← e, inv_inv]⟩

private theorem solvable_of_factorized (h : Ctx A B) {F : Subgroup G} (hF : Factorized A B F)
    (hne : F ≠ ⊤) : Group.IsSolvable F := by
  refine h.ih F (lt_of_le_of_ne (card_le_card_group F) fun e => hne (eq_top_of_card_eq F e))
    (A.subgroupOf F) (B.subgroupOf F) (isNilpotent_subgroupOf h.nilA F)
    (isNilpotent_subgroupOf h.nilB F) ?_
  rintro ⟨g, hg⟩
  obtain ⟨a, ha, b, hb, e⟩ := hF g hg
  exact ⟨⟨a, ha.2⟩, ha.1, ⟨b, hb.2⟩, hb.1, Subtype.ext e⟩

private theorem quotient_solvable (h : Ctx A B) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) :
    Group.IsSolvable (G ⧸ N) := by
  have hnil {C : Subgroup G} (hC : Group.IsNilpotent C) :
      Group.IsNilpotent (C.map (QuotientGroup.mk' N)) :=
    Group.nilpotent_of_surjective _ ((QuotientGroup.mk' N).subgroupMap_surjective C)
  refine h.ih (G ⧸ N) ?_ (A.map (QuotientGroup.mk' N)) (B.map (QuotientGroup.mk' N))
    (hnil h.nilA) (hnil h.nilB) fun q => ?_
  · rw [card_eq_card_quotient_mul_card_subgroup N]
    exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot N).2 hN)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨a, ha, b, hb, rfl⟩ := h.mul g
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, map_mul _ _ _⟩

/-- `G` has no nontrivial solvable normal subgroup. -/
private theorem rad (h : Ctx A B) (N : Subgroup G) (hN : N.Normal) (hNs : Group.IsSolvable N) :
    N = ⊥ := by
  by_contra hne
  have := h.quotient_solvable N hne
  exact h.not_isSolvable (Group.isSolvable_of_subgroup_quotient N)

private theorem sup_eq_top (h : Ctx A B) (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : A ⊔ N = ⊤ := by
  have hF : Factorized A B ((A ⊔ N) ⊓ (B ⊔ N)) := by
    intro g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := h.mul g
    have ha' : a ∈ B ⊔ N := by
      simpa using mul_mem hg.2 ((B ⊔ N).inv_mem (mem_sup_left (T := N) hb))
    have hb' : b ∈ A ⊔ N := by
      simpa using mul_mem ((A ⊔ N).inv_mem (mem_sup_left (T := N) ha)) hg.1
    exact ⟨a, ⟨ha, mem_sup_left ha, ha'⟩, b, ⟨hb, hb', mem_sup_left hb⟩, rfl⟩
  by_contra hne
  have hs := h.solvable_of_factorized hF fun e => hne (top_le_iff.1 (e ▸ inf_le_left))
  exact hN (h.rad N inferInstance (isSolvable_of_le (le_inf le_sup_right le_sup_right) hs))

/-- Two commuting normal subgroups cannot both be nontrivial. -/
private theorem no_commuting (h : Ctx A B) {C D : Subgroup G} [C.Normal] [D.Normal]
    (hCD : C ≤ centralizer (D : Set G)) : C = ⊥ ∨ D = ⊥ := by
  by_contra! hne
  have h₁ : C ⊓ D = ⊥ := h.rad _ inferInstance <| Group.isSolvable_of_comm fun a b =>
    Subtype.ext (mem_centralizer_iff.1 (hCD a.2.1) b b.2.2).symm
  have := h.quotient_solvable D hne.2
  refine hne.1 (h.rad C inferInstance (Group.isSolvable_of_isSolvable_injective
    (f := (QuotientGroup.mk' D).comp C.subtype) ?_))
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  rintro ⟨x, hx⟩ hxk
  have hxD : x ∈ C ⊓ D := ⟨hx, by simpa [MonoidHom.mem_ker] using hxk⟩
  rw [h₁, mem_bot] at hxD
  exact Subtype.ext hxD

/-- Nontrivial `{p, q}`-subgroups `X` and `Y`, normalized by `A` and by `B`, never permute. -/
private theorem no_permute (h : Ctx A B) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {X Y : Subgroup G}
    (hX : IsPQ p q X) (hY : IsPQ p q Y) (hAX : A ≤ normalizer (X : Set G))
    (hBY : B ≤ normalizer (Y : Set G)) (hXY : Permutes X Y) : X = ⊥ ∨ Y = ⊥ :=
  (h.no_commuting (kegel h.rad hp hq hX hY (hXY.all_conj h.mul hAX hBY))).imp
    (fun e => le_bot_iff.1 (le_normalClosure.trans e.le))
    fun e => le_bot_iff.1 (le_normalClosure.trans e.le)

end Ctx

/-! ### Sylow subgroups of solvable groups -/

private theorem commutator_lt {G : Type*} [Group G] {K : Subgroup G} (h : Group.IsSolvable K)
    (hne : K ≠ ⊥) : ⁅K, K⁆ < K := by
  have : Nontrivial K := (nontrivial_iff_ne_bot K).2 hne
  have hl := map_subtype_lt_map_subtype.2 (Group.IsSolvable.commutator_lt_top_of_nontrivial K)
  rwa [map_subtype_commutator, Subgroup.map_top, range_subtype] at hl

/-- A nontrivial finite solvable group has a nontrivial normal subgroup of prime power order. -/
private theorem exists_normal_pgroup (F : Type*) [Group F] [Finite F] [Nontrivial F]
    (hF : Group.IsSolvable F) :
    ∃ r : ℕ, r.Prime ∧ ∃ N : Subgroup F, N.Normal ∧ N ≠ ⊥ ∧ IsPGroup r N := by
  -- a minimal nontrivial normal subgroup `K` is abelian
  obtain ⟨K, hK⟩ := (Set.toFinite {K : Subgroup F | K.Normal ∧ K ≠ ⊥}).exists_minimal
    ⟨⊤, inferInstance, top_ne_bot⟩
  obtain ⟨hKn, hKne⟩ := hK.prop
  have hKs : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective K.subtype_injective
  have hc : ⁅K, K⁆ = ⊥ := by
    by_contra hne
    exact (commutator_lt hKs hKne).not_ge (hK.le_of_le ⟨inferInstance, hne⟩ (commutator_le_self K))
  have hcomm : ∀ a b : K, a * b = b * a := fun a b => Subtype.ext <|
    commutatorElement_eq_one_iff_mul_comm.1 (mem_bot.1 (hc ▸ commutator_mem_commutator a.2 b.2))
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.1 hKne)
  have : Fact r.Prime := ⟨hr⟩
  let R : Sylow r K := default
  have hRn : (R : Subgroup K).Normal := ⟨fun a ha g => by
    rwa [hcomm g a, mul_assoc, mul_inv_cancel, mul_one]⟩
  have hRc : (R : Subgroup K).Characteristic := R.characteristic_of_normal hRn
  refine ⟨r, hr, (R : Subgroup K).map K.subtype, inferInstance, fun h => ?_,
    R.isPGroup.map K.subtype⟩
  exact R.ne_bot_of_dvd_card hrd ((map_eq_bot_iff_of_injective _ K.subtype_injective).1 h)

/-- For distinct primes `p` and `q`, a finite solvable group has a subgroup whose order is the
product of the `p`-part and the `q`-part of the order of the group. -/
private theorem exists_hall (n : ℕ) : ∀ (F : Type) [Group F] [Finite F], Group.IsSolvable F →
    Nat.card F ≤ n → ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ∃ H : Subgroup F,
      Nat.card H = p ^ (Nat.card F).factorization p * q ^ (Nat.card F).factorization q := by
  induction n with
  | zero => exact fun F _ _ _ hn => absurd hn Nat.card_pos.not_ge
  | succ n ih =>
  intro F _ _ hF hn p q hp hq hpq
  by_cases hnt : Nontrivial F
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨⊥, by simp⟩
  obtain ⟨r, hr, N, hNn, hNne, hNr⟩ := exists_normal_pgroup F hF
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.1 hNr
  have hcard := card_eq_card_quotient_mul_card_subgroup N
  have hlt : Nat.card (F ⧸ N) < Nat.card F := by
    rw [hcard]
    exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot N).2 hNne)
  obtain ⟨H, hH⟩ := ih (F ⧸ N) inferInstance (by omega) hp hq hpq
  -- the preimage `K` of `H` has the right order, up to the factor `|N|`
  let K := H.comap (QuotientGroup.mk' N)
  have hNK : N ≤ K := fun x hx => by
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact one_mem H
  have hK : Nat.card K = Nat.card H * r ^ c := by
    have h₁ : K.index = H.index := index_comap_of_surjective H (QuotientGroup.mk'_surjective N)
    have h₂ : 0 < K.index := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
    refine Nat.eq_of_mul_eq_mul_right h₂ ?_
    rw [card_mul_index, hcard, hc, ← H.card_mul_index, h₁, mul_right_comm]
  have hfac (s : ℕ) : (Nat.card F).factorization s =
      (Nat.card (F ⧸ N)).factorization s + if s = r then c else 0 := by
    rw [hcard, hc, Nat.factorization_mul Nat.card_pos.ne' (pow_ne_zero _ hr.ne_zero),
      Finsupp.add_apply, hr.factorization_pow, Finsupp.single_apply]
    simp only [eq_comm]
  by_cases hrp : p = r
  · refine ⟨K, ?_⟩
    rw [hK, hH, hfac, hfac, ite_eq_left hrp, ite_eq_right fun e => hpq (hrp.trans e.symm), ← hrp,
      pow_add]
    ring
  by_cases hrq : q = r
  · refine ⟨K, ?_⟩
    rw [hK, hH, hfac, hfac, ite_eq_right hrp, ite_eq_left hrq, ← hrq, pow_add]
    ring
  -- otherwise `N` has a complement in `K`
  rw [hfac, hfac, ite_eq_right hrp, ite_eq_right hrq, add_zero, add_zero, ← hH]
  have hN' : Nat.card (N.subgroupOf K) = r ^ c := by
    rw [← hc]; exact Nat.card_congr (subgroupOfEquivOfLe hNK).toEquiv
  have hi : (N.subgroupOf K).index = Nat.card H := by
    refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := N.subgroupOf K)) ?_
    rw [card_mul_index, hK, hN', mul_comm]
  obtain ⟨L, hL⟩ := exists_right_complement'_of_coprime (N := N.subgroupOf K) (by
    rw [hN', hi, hH]
    exact (((Nat.coprime_primes hr hp).2 (Ne.symm hrp)).pow _ _).mul_right
      (((Nat.coprime_primes hr hq).2 (Ne.symm hrq)).pow _ _))
  refine ⟨L.map K.subtype, ?_⟩
  rw [card_map_of_injective K.subtype_injective, ← hL.symm.index_eq_card, hi]

/-- In a finite solvable group a Sylow `p`-subgroup permutes with a conjugate of any Sylow
`q`-subgroup. -/
private theorem exists_permutes {F : Type} [Group F] [Finite F] (hF : Group.IsSolvable F) {p q : ℕ}
    [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q) (P : Sylow p F) (Q : Sylow q F) :
    ∃ g : F, Permutes (P : Subgroup F) (MulAut.conj g • (Q : Subgroup F)) := by
  obtain ⟨H, hH⟩ := exists_hall _ F hF le_rfl hp.out hq.out hpq
  have h0 {s : ℕ} (hs : s.Prime) (k : ℕ) : s ^ k ≠ 0 := pow_ne_zero k hs.ne_zero
  have hvp : (Nat.card H).factorization p = (Nat.card F).factorization p := by
    rw [hH, Nat.factorization_mul (h0 hp.out _) (h0 hq.out _), Finsupp.add_apply,
      hp.out.factorization_pow, hq.out.factorization_pow, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hpq, add_zero]
  have hvq : (Nat.card H).factorization q = (Nat.card F).factorization q := by
    rw [hH, Nat.factorization_mul (h0 hp.out _) (h0 hq.out _), Finsupp.add_apply,
      hp.out.factorization_pow, hq.out.factorization_pow, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hpq.symm, zero_add]
  -- Sylow subgroups `P₁` and `Q₁` of `H` are Sylow subgroups of `F`, and `H = P₁ Q₁`
  have hsyl {s : ℕ} [Fact s.Prime]
      (h : (Nat.card H).factorization s = (Nat.card F).factorization s) (S : Sylow s H) :
      Nat.card ((S : Subgroup H).map H.subtype) = s ^ (Nat.card F).factorization s := by
    rw [card_map_of_injective H.subtype_injective, S.card_eq_multiplicity, h]
  let P₁ : Sylow p H := default
  let Q₁ : Sylow q H := default
  have h₁ : Permutes ((P₁ : Subgroup H).map H.subtype) ((Q₁ : Subgroup H).map H.subtype) := by
    refine permutes_of_card_le (map_subtype_le _) (map_subtype_le _) ?_
    rw [disjoint_iff.1 (IsPGroup.disjoint_of_ne p q hpq _ _ (P₁.isPGroup.map _)
      (Q₁.isPGroup.map _)), card_bot, mul_one, hsyl hvp, hsyl hvq, hH]
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq F (Sylow.ofCard _ (hsyl hvp P₁)) P
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq F Q (Sylow.ofCard _ (hsyl hvq Q₁))
  have h₂ := h₁.smul x
  refine ⟨x * y, ?_⟩
  rw [map_mul, mul_smul, ← Sylow.coe_subgroup_smul, hy, ← hx, Sylow.coe_subgroup_smul,
    Sylow.coe_ofCard, Sylow.coe_ofCard]
  exact h₂

/-! ### Sylow subgroups of nilpotent subgroups -/

section Syl

variable {G : Type*} [Group G] {A T : Subgroup G} {p q : ℕ}

/-- A Sylow `p`-subgroup of `A`, as a subgroup of `G`. -/
private noncomputable def syl (p : ℕ) (A : Subgroup G) : Subgroup G :=
  ((default : Sylow p A) : Subgroup A).map A.subtype

private theorem syl_le (p : ℕ) (A : Subgroup G) : syl p A ≤ A := map_subtype_le _

private theorem syl_isPGroup (p : ℕ) (A : Subgroup G) : IsPGroup p (syl p A) :=
  (default : Sylow p A).isPGroup.map A.subtype

private theorem subgroupOf_syl (p : ℕ) (A : Subgroup G) :
    (syl p A).subgroupOf A = ((default : Sylow p A) : Subgroup A) :=
  comap_map_eq_self_of_injective A.subtype_injective _

variable [Finite G]

private theorem card_syl (p : ℕ) [Fact p.Prime] (A : Subgroup G) :
    Nat.card (syl p A) = p ^ (Nat.card A).factorization p := by
  rw [syl, card_map_of_injective A.subtype_injective]
  exact Sylow.card_eq_multiplicity _

private theorem syl_eq_bot_iff (p : ℕ) [hp : Fact p.Prime] (A : Subgroup G) :
    syl p A = ⊥ ↔ ¬ p ∣ Nat.card A := by
  rw [← card_eq_one, card_syl, Nat.pow_eq_one, or_iff_right hp.out.ne_one,
    Nat.factorization_eq_zero_iff]
  have := (Nat.card_pos (α := A)).ne'
  have := hp.out
  tauto

private theorem not_dvd_syl_relIndex (p : ℕ) [Fact p.Prime] (A : Subgroup G) :
    ¬ p ∣ (syl p A).relIndex A := by
  rw [relIndex, subgroupOf_syl]
  exact Sylow.not_dvd_index _

variable [Fact p.Prime] [Fact q.Prime]

private theorem le_normalizer_syl (hA : Group.IsNilpotent A) : A ≤ normalizer (syl p A : Set G) :=
  (normal_subgroupOf_iff_le_normalizer (syl_le p A)).1 (subgroupOf_syl p A ▸ inferInstance)

private theorem le_syl (hA : A ≤ normalizer (syl p A : Set G)) (hTA : T ≤ A) (hT : IsPGroup p T) :
    T ≤ syl p A := by
  obtain ⟨S, hS⟩ := (hT.comap_subtype : IsPGroup p (T.subgroupOf A)).exists_le_sylow
  have := Sylow.unique_of_normal (default : Sylow p A)
    (subgroupOf_syl p A ▸ (normal_subgroupOf_iff_le_normalizer (syl_le p A)).2 hA)
  rw [Subsingleton.elim S default] at hS
  exact fun t ht => ⟨⟨t, hTA ht⟩, hS ht, rfl⟩

private theorem mem_syl (hA : Group.IsNilpotent A) {x : G} (hx : x ∈ A) (hn : orderOf x = p) :
    x ∈ syl p A :=
  le_syl (le_normalizer_syl hA) (zpowers_le.2 hx)
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hn, pow_one])) (mem_zpowers x)

/-- Distinct Sylow subgroups of a nilpotent subgroup centralize each other. -/
private theorem syl_comm (hA : Group.IsNilpotent A) (hpq : p ≠ q) :
    syl p A ≤ centralizer (syl q A : Set G) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_centralizer_iff]
  rintro _ ⟨y, hy, rfl⟩
  exact congrArg Subtype.val (commute_of_normal_of_disjoint _ _ inferInstance inferInstance
    (IsPGroup.disjoint_of_ne p q hpq _ _ (Sylow.isPGroup _) (Sylow.isPGroup _)) x y hx hy).symm.eq

/-- The normalizer of a subgroup normalizes its normal Sylow subgroups. -/
private theorem le_normalizer_syl_of_le {F : Subgroup G} (hA : A ≤ normalizer (syl p A : Set G))
    (h : F ≤ normalizer (A : Set G)) : F ≤ normalizer (syl p A : Set G) := by
  refine fun g hg => mem_normalizer_of_smul_le (le_syl hA ?_ ((syl_isPGroup p A).map _))
  exact (pointwise_smul_le_pointwise_smul_iff.2 (syl_le p A)).trans (smul_eq_self (h hg)).le

omit [Fact q.Prime] in
private theorem isPQ_left (hT : IsPGroup p T) : IsPQ p q T := by
  intro r hr hrd
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hT
  rw [hn] at hrd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Fact.out).1 (hr.dvd_of_dvd_pow hrd))

omit [Fact p.Prime] in
private theorem isPQ_right (hT : IsPGroup q T) : IsPQ p q T :=
  fun r hr hrd => (isPQ_left (q := p) hT r hr hrd).symm

omit [Finite G] in
private theorem le_normalizer_of_le_centralizer {X Y Z : Subgroup G} (hXY : X ≤ Y)
    (hZ : Z ≤ centralizer (Y : Set G)) : Z ≤ normalizer (X : Set G) :=
  hZ.trans ((centralizer_le hXY).trans (centralizer_le_normalizer _))

end Syl

namespace Ctx

variable {G : Type} [Group G] [Finite G] {A B : Subgroup G} {p q : ℕ} [hp : Fact p.Prime]
  [hq : Fact q.Prime]

private theorem card_mul (h : Ctx A B) :
    Nat.card G * Nat.card (A ⊓ B : Subgroup G) = Nat.card A * Nat.card B := by
  rw [← card_mul_mul_card_inf, Set.eq_univ_of_forall (s := (A : Set G) * (B : Set G)) fun g => ?_,
    Nat.card_univ]
  obtain ⟨a, ha, b, hb, rfl⟩ := h.mul g
  exact ⟨a, ha, b, hb, rfl⟩

/-- **Wielandt's lemma**: Sylow `p`-subgroups of the two factors permute. -/
private theorem permutes_syl (h : Ctx A B) (p : ℕ) [hp : Fact p.Prime] :
    Permutes (syl p A) (syl p B) := by
  obtain ⟨P, hP⟩ := (syl_isPGroup p A).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (syl_isPGroup p B).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  obtain ⟨b, hb, a, ha, rfl⟩ := h.symm.mul g
  -- a common Sylow subgroup of `G` contains both
  have hRA : syl p A ≤ (a • P : Sylow p G) := by
    rw [Sylow.coe_subgroup_smul, ← smul_eq_self (le_normalizer_syl h.nilA ha)]
    exact pointwise_smul_le_pointwise_smul_iff.2 hP
  have hRB : syl p B ≤ (a • P : Sylow p G) := by
    rw [← inv_smul_eq_iff.2 (hg.symm.trans (mul_smul b a P)), Sylow.coe_subgroup_smul,
      ← smul_eq_self (le_normalizer_syl h.nilB (inv_mem hb))]
    exact pointwise_smul_le_pointwise_smul_iff.2 hQ
  refine permutes_of_card_le hRA hRB ?_
  have h₁ := congrArg (fun n => n.factorization p) h.card_mul
  simp only [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply] at h₁
  rw [Sylow.card_eq_multiplicity, card_syl, card_syl, ← pow_add, ← h₁, pow_add]
  refine Nat.mul_le_mul_left _ ?_
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (syl_isPGroup p A).to_inf_left
  rw [hn]
  refine Nat.pow_le_pow_right hp.out.pos
    ((hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 (hn ▸ card_dvd_of_le ?_))
  exact inf_le_inf (syl_le p A) (syl_le p B)

/-- The factors have coprime orders. -/
private theorem not_dvd (h : Ctx A B) (hpA : p ∣ Nat.card A) : ¬ p ∣ Nat.card B := by
  intro hpB
  rcases h.no_permute hp.out hp.out (isPQ_left (syl_isPGroup p A)) (isPQ_left (syl_isPGroup p B))
    (le_normalizer_syl h.nilA) (le_normalizer_syl h.nilB) (h.permutes_syl p) with h₁ | h₁
  · exact (syl_eq_bot_iff p A).1 h₁ hpA
  · exact (syl_eq_bot_iff p B).1 h₁ hpB

private theorem inf_eq_bot (h : Ctx A B) : A ⊓ B = ⊥ := by
  rw [← card_eq_one]
  by_contra hne
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact r.Prime := ⟨hr⟩
  exact h.not_dvd (hrd.trans (card_dvd_of_le inf_le_left)) (hrd.trans (card_dvd_of_le inf_le_right))

private theorem card_eq (h : Ctx A B) : Nat.card G = Nat.card A * Nat.card B := by
  rw [← h.card_mul, h.inf_eq_bot, card_bot, mul_one]

private theorem index_eq (h : Ctx A B) : A.index = Nat.card B :=
  Nat.eq_of_mul_eq_mul_left Nat.card_pos (A.card_mul_index.trans h.card_eq)

private theorem ne_top (h : Ctx A B) : A ≠ ⊤ := by
  rintro rfl
  have := h.nilA
  exact h.not_isSolvable (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
    fun x => ⟨⟨x, mem_top x⟩, rfl⟩)

private theorem ne_bot (h : Ctx A B) : A ≠ ⊥ := by
  rintro rfl
  exact h.symm.ne_top (index_eq_one.1 (by rw [h.symm.index_eq, card_bot]))

private theorem isSimpleGroup (h : Ctx A B) : IsSimpleGroup G := by
  have : Nontrivial G := by
    by_contra hG
    rw [not_nontrivial_iff_subsingleton] at hG
    exact h.not_isSolvable inferInstance
  refine ⟨fun N hN => or_iff_not_imp_left.2 fun hN' => index_eq_one.1 ?_⟩
  -- `|G : N|` divides `|A|` and `|B|`
  have hdvd {C : Subgroup G} (hC : C ⊔ N = ⊤) : N.index ∣ Nat.card C := by
    rw [← relIndex_top_right, ← hC, relIndex_sup_right]
    exact relIndex_dvd_card N C
  by_contra hne
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact r.Prime := ⟨hr⟩
  exact h.not_dvd (hrd.trans (hdvd (h.sup_eq_top N hN')))
    (hrd.trans (hdvd (h.symm.sup_eq_top N hN')))

private theorem center_eq_bot (h : Ctx A B) : center G = ⊥ :=
  h.rad _ inferInstance (Group.isSolvable_of_comm fun a b =>
    Subtype.ext (mem_center_iff.1 b.2 a))

/-- `|B|` has a prime divisor different from `p`. -/
private theorem exists_prime_ne (h : Ctx A B) (p : ℕ) [hp : Fact p.Prime] :
    ∃ q, q.Prime ∧ q ∣ Nat.card B ∧ q ≠ p := by
  classical
  by_contra! hne
  have := h.isSimpleGroup
  have := h.nilA
  have := Fintype.ofFinite G
  -- otherwise a central element `z ≠ 1` of `A` has a conjugacy class of prime power size
  have hBc : Nat.card B = p ^ (Nat.card B).primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun hq hqd => hne _ hq hqd
  have : Nontrivial A := (nontrivial_iff_ne_bot A).2 h.ne_bot
  obtain ⟨⟨z, hz⟩, hz1⟩ := ne_bot_iff_exists_ne_one.1 (Group.IsNilpotent.center_ne_bot (G := A))
  have hg1 : (z : G) ≠ 1 := fun h1 => hz1 (Subtype.ext (Subtype.ext h1))
  have hAC : A ≤ centralizer {(z : G)} := fun a ha =>
    mem_centralizer_singleton_iff.2 (congrArg Subtype.val (mem_center_iff.1 hz ⟨a, ha⟩))
  have hcard := BurnsidePaqb.conjClass_card_mul_centralizer_card (z : G)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, mul_comm] at hcard
  have hi : (BurnsidePaqb.conjClass (z : G)).card = (centralizer {(z : G)}).index :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hcard.trans (card_mul_index _).symm)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (hBc ▸ h.index_eq ▸ index_dvd_of_le hAC)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [pow_zero, index_eq_one] at hk
    have : (z : G) ∈ center G := mem_center_iff.2 fun y =>
      mem_centralizer_singleton_iff.1 (hk ▸ mem_top y)
    rw [h.center_eq_bot, mem_bot] at this
    exact hg1 this
  · obtain ⟨r, hr, hcardr⟩ := BurnsidePaqb.cor6_of_prime_pow_class (z : G) hg1
      ⟨p, k, hp.out.prime, hk0, by rw [hi, hk]⟩
    have : Fact r.Prime := ⟨hr⟩
    have : IsCyclic G := isCyclic_of_prime_card (p := r) (by rw [Nat.card_eq_fintype_card, hcardr])
    exact h.not_isSolvable (Group.isSolvable_of_comm fun a b =>
      (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b)

/-- The Sylow `p`-subgroup of `A` as a Sylow subgroup of `G`, for `p ∤ |B|`. -/
private noncomputable def sylG (h : Ctx A B) (hpB : ¬ p ∣ Nat.card B) : Sylow p G :=
  Sylow.ofCard (syl p A) (by
    rw [card_syl, h.card_eq, Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpB, add_zero])

private theorem coe_sylG (h : Ctx A B) (hpB : ¬ p ∣ Nat.card B) :
    (h.sylG hpB : Subgroup G) = syl p A := Sylow.coe_ofCard _ _

/-- No solvable subgroup contains Sylow subgroups of `G` from both factors. -/
private theorem no_common (h : Ctx A B) (hpA : p ∣ Nat.card A) (hqB : q ∣ Nat.card B)
    {F : Subgroup G} (hF : Group.IsSolvable F) (hPF : syl p A ≤ F) (hQF : syl q B ≤ F) :
    False := by
  have hpB := h.not_dvd hpA
  have hqA := h.symm.not_dvd hqB
  have hpq : p ≠ q := by rintro rfl; exact hqA hpA
  obtain ⟨f, hf⟩ := exists_permutes hF hpq ((h.sylG hpB).subtype (by rwa [h.coe_sylG]))
    ((h.symm.sylG hqA).subtype (by rwa [h.symm.coe_sylG]))
  have h₁ : Permutes (syl p A) (MulAut.conj (f : G) • syl q B) := by
    rintro x hx _ ⟨y, hy, rfl⟩
    obtain ⟨a', ha', _, ⟨c', hc', rfl⟩, e⟩ := hf ⟨x, hPF hx⟩
      (mem_subgroupOf.2 (by rwa [h.coe_sylG]))
      (f * ⟨y, hQF hy⟩ * f⁻¹) ⟨⟨y, hQF hy⟩, mem_subgroupOf.2 (by rwa [h.symm.coe_sylG]), rfl⟩
    exact ⟨a', h.coe_sylG hpB ▸ mem_subgroupOf.1 ha', (f : G) * c' * (f : G)⁻¹,
      ⟨c', h.symm.coe_sylG hqA ▸ mem_subgroupOf.1 hc', rfl⟩, congrArg Subtype.val e⟩
  have h₂ : Permutes (syl p A) (syl q B) := by
    obtain ⟨a, ha, b, hb, e⟩ := h.mul (f : G)
    rw [e, map_mul, mul_smul, smul_eq_self (le_normalizer_syl h.nilB hb)] at h₁
    have := h₁.smul a⁻¹
    rwa [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul,
      smul_eq_self (le_normalizer_syl h.nilA (inv_mem ha))] at this
  rcases h.no_permute hp.out hq.out (isPQ_left (syl_isPGroup p A)) (isPQ_right (syl_isPGroup q B))
    (le_normalizer_syl h.nilA) (le_normalizer_syl h.nilB) h₂ with h₃ | h₃
  · exact (syl_eq_bot_iff p A).1 h₃ hpA
  · exact (syl_eq_bot_iff q B).1 h₃ hqB

/-- A Sylow subgroup of `A` normalizes no nontrivial `q`-subgroup of `G`, for `q ∣ |B|`. -/
private theorem eq_bot_of_syl_le_normalizer (h : Ctx A B) (hpA : p ∣ Nat.card A)
    (hqB : q ∣ Nat.card B) {X : Subgroup G} (hX : IsPGroup q X)
    (hPX : syl p A ≤ normalizer (X : Set G)) : X = ⊥ := by
  by_contra hXne
  let P := syl p A
  let Y := syl q B
  have hPA : A ≤ normalizer (P : Set G) := le_normalizer_syl h.nilA
  have hYB : B ≤ normalizer (Y : Set G) := le_normalizer_syl h.nilB
  -- `P` normalizes the conjugates of `P`-invariant subgroups by elements of `A`
  have hconj {T : Subgroup G} (hT : P ≤ normalizer (T : Set G)) {a : G} (ha : a ∈ A) :
      P ≤ normalizer ((MulAut.conj a • T : Subgroup G) : Set G) := by
    intro z hz
    apply mem_normalizer_of_smul_le
    have h₁ : a⁻¹ * z * a ∈ P := by simpa using (mem_normalizer_iff.1 (hPA (inv_mem ha)) z).1 hz
    rw [← mul_smul, ← map_mul, show z * a = a * (a⁻¹ * z * a) by group, map_mul, mul_smul,
      smul_eq_self (hT h₁)]
  -- the largest `P`-invariant subgroup `Z` of `Y` is not trivial
  let Z : Subgroup G := sSup {T | T ≤ Y ∧ P ≤ normalizer (T : Set G)}
  have hmax {T : Subgroup G} (h₁ : T ≤ Y) (h₂ : P ≤ normalizer (T : Set G)) : T ≤ Z :=
    le_sSup ⟨h₁, h₂⟩
  have hZY : Z ≤ Y := sSup_le fun T hT => hT.1
  have hPZ : P ≤ normalizer (Z : Set G) := by
    intro z hz
    apply mem_normalizer_of_smul_le
    rw [pointwise_smul_subset_iff]
    refine sSup_le fun T hT => ?_
    rw [subset_pointwise_smul_iff, inv_inv, smul_eq_self (hT.2 hz)]
    exact hmax hT.1 hT.2
  have hZne : Z ≠ ⊥ := by
    obtain ⟨Q, hQ⟩ := hX.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (h.symm.sylG (h.symm.not_dvd hqB)) Q
    obtain ⟨a, ha, b, hb, rfl⟩ := h.mul g
    rw [← hg, Sylow.coe_subgroup_smul, h.symm.coe_sylG, map_mul, mul_smul, smul_eq_self (hYB hb),
      subset_pointwise_smul_iff, ← map_inv] at hQ
    intro h₀
    have h₁ := h₀ ▸ hmax hQ (hconj hPX (inv_mem ha))
    rw [le_bot_iff, ← Subgroup.smul_bot (MulAut.conj a⁻¹), smul_left_cancel_iff] at h₁
    exact hXne h₁
  -- the normalizer of `Z` is factorized
  have hfac : Factorized A B (normalizer (Z : Set G)) := by
    intro n hn
    obtain ⟨a, ha, b, hb, rfl⟩ := h.mul n
    have h₁ : MulAut.conj b • Z = MulAut.conj a⁻¹ • Z := by
      rw [map_inv, eq_inv_smul_iff, ← mul_smul, ← map_mul, smul_eq_self hn]
    have h₂ : b ∈ normalizer (Z : Set G) := by
      refine mem_normalizer_of_smul_le (hmax ?_ (h₁ ▸ hconj hPZ (inv_mem ha)))
      exact (pointwise_smul_le_pointwise_smul_iff.2 hZY).trans (smul_eq_self (hYB hb)).le
    exact ⟨a, ⟨ha, by simpa using mul_mem hn (inv_mem h₂)⟩, b, ⟨hb, h₂⟩, rfl⟩
  have htop : normalizer (Z : Set G) ≠ ⊤ := fun h₀ => hZne (h.rad Z (normalizer_eq_top_iff.1 h₀)
    (isSolvable_of_le (hZY.trans (syl_le q B)) (by have := h.nilB; infer_instance)))
  -- it contains `P` and the other Sylow subgroups of `B`
  obtain ⟨r, hr, hrB, hrq⟩ := h.exists_prime_ne q
  have : Fact r.Prime := ⟨hr⟩
  exact h.no_common hpA hrB (h.solvable_of_factorized hfac htop) hPZ
    (le_normalizer_of_le_centralizer hZY (syl_comm h.nilB hrq))

end Ctx

/-! ### Normalizers of the factors -/

section Normalizers

variable {G : Type*} [Group G] {A B F H K X Y : Subgroup G}

private theorem normalizer_le_normalizer_centralizer (X : Subgroup G) :
    normalizer (X : Set G) ≤ normalizer (centralizer (X : Set G) : Set G) := by
  refine le_normalizer_iff.2 fun g hg x hx => ?_
  have h := map_centralizer_le_centralizer_image (X : Set G) (MulAut.conj g).toMonoidHom
    ⟨x, hx, rfl⟩
  rwa [show (MulAut.conj g).toMonoidHom '' X = X from congrArg SetLike.coe (smul_eq_self hg)] at h

private theorem le_normalizer_commutator (h : F ≤ normalizer (K : Set G)) :
    F ≤ normalizer ((⁅K, K⁆ : Subgroup G) : Set G) := by
  refine le_normalizer_iff.2 fun g hg => ?_
  have hle : ⁅K, K⁆ ≤ (⁅K, K⁆ : Subgroup G).comap (MulAut.conj g).toMonoidHom := by
    refine commutator_le.2 fun x hx y hy => ?_
    rw [mem_comap, map_commutatorElement]
    exact commutator_mem_commutator ((mem_normalizer_iff.1 (h hg) x).1 hx)
      ((mem_normalizer_iff.1 (h hg) y).1 hy)
  exact fun x hx => hle hx

/-- `K ≤ H` if for every prime divisor `p` of `|K|` some subgroup of `H` has index prime to `p` in
`K`. -/
private theorem le_of_forall_prime
    (h : ∀ p, p.Prime → p ∣ Nat.card K → ∃ P ≤ H, ¬ p ∣ P.relIndex K) : K ≤ H := by
  rw [← relIndex_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpi⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨P, hP, hn⟩ := h p hp (hpi.trans (relIndex_dvd_card H K))
  exact hn (hpi.trans (relIndex_dvd_of_le_left K hP))

private theorem le_of_syl_le [Finite G] (h : ∀ (p : ℕ) [Fact p.Prime], syl p K ≤ H) : K ≤ H :=
  le_of_forall_prime fun p hp _ => have := Fact.mk hp; ⟨_, h p, not_dvd_syl_relIndex p K⟩

/-- An element of order prime to the index of a normal subgroup lies in this subgroup. -/
private theorem mem_of_coprime (hK : K ≤ normalizer (H : Set G)) {x : G} (hx : x ∈ K)
    (hc : Nat.Coprime (H.relIndex K) (orderOf x)) : x ∈ H := by
  have := normal_subgroupOf_of_le_normalizer hK
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hc
  rw [← hk]
  exact pow_mem (mem_subgroupOf.1 (pow_index_mem (H.subgroupOf K) ⟨x, hx⟩)) k

variable [Finite G]

private theorem relIndex_sup_of_permutes (h : Permutes X Y) :
    X.relIndex (X ⊔ Y) = X.relIndex Y := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.card_pos (α := X))
    (Nat.card_pos (α := (X ⊓ Y : Subgroup G)))) ?_
  have h₁ := relIndex_mul_card X (X ⊔ Y)
  have h₂ := relIndex_mul_card X Y
  rw [inf_eq_left.2 le_sup_left] at h₁
  rw [← mul_assoc, h₁, h.card_sup, ← h₂]
  ring

/-- If `F` is factorized and `K` is a normal subgroup of `F`, then `|K : A ∩ K|` divides `|B|`. -/
private theorem Factorized.relIndex_dvd (hf : Factorized A B F) (hKF : K ≤ F)
    (hn : F ≤ normalizer (K : Set G)) : A.relIndex K ∣ Nat.card B := by
  have hUV : Permutes (A ⊓ F) (B ⊓ F) := fun a ha b hb => hf _ (mul_mem hb.2 ha.2)
  have e : (A ⊓ F) ⊔ (B ⊓ F) = F := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) fun g hg => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := hf g hg
    exact mul_mem (mem_sup_left ha) (mem_sup_right hb)
  have h₁ : (A ⊓ F).relIndex K = A.relIndex K := by
    rw [← inf_relIndex_right, inf_assoc, inf_eq_right.2 hKF, inf_relIndex_right]
  rw [← h₁, ← relIndex_sup_of_permutes (permutes_of_le_normalizer (inf_le_right.trans hn)).symm]
  refine (Dvd.intro _ (relIndex_mul_relIndex _ _ F le_sup_left (sup_le inf_le_right hKF))).trans ?_
  have h₂ := relIndex_sup_of_permutes hUV
  rw [e] at h₂
  rw [h₂]
  exact (relIndex_dvd_card _ _).trans (card_dvd_of_le inf_le_left)

end Normalizers

namespace Ctx

variable {G : Type} [Group G] [Finite G] {A B F : Subgroup G} {p q : ℕ} [hp : Fact p.Prime]
  [hq : Fact q.Prime]

private theorem centralizer_syl_le (h : Ctx A B) (hpA : p ∣ Nat.card A) :
    centralizer (syl p A : Set G) ≤ A := by
  refine le_of_forall_prime fun q hq hqC => ?_
  have : Fact q.Prime := ⟨hq⟩
  set C := centralizer (syl p A : Set G)
  have hqB : ¬ q ∣ Nat.card B := fun hqB => (syl_eq_bot_iff q C).1
    (h.eq_bot_of_syl_le_normalizer hpA hqB (syl_isPGroup q C)
      (le_normalizer_of_le_centralizer (syl_le q C) (le_centralizer_iff.1 le_rfl))) hqC
  by_cases e : q = p
  · subst e
    refine ⟨syl q C, ?_, not_dvd_syl_relIndex q C⟩
    have h₁ := (syl_isPGroup q C).inf_normalizer_sylow (h.sylG hqB)
    rw [← Sylow.coe_coe, h.coe_sylG, inf_eq_left.2 ((syl_le q C).trans
      (centralizer_le_normalizer _)), eq_comm, inf_eq_left] at h₁
    exact h₁.trans (syl_le q A)
  · refine ⟨syl q A, syl_le q A, fun hd => (h.sylG hqB).not_dvd_index ?_⟩
    rw [h.coe_sylG]
    exact hd.trans (relIndex_dvd_index_of_le (syl_comm h.nilA e))

private theorem normalizer_syl_le (h : Ctx A B) (hpA : p ∣ Nat.card A) :
    normalizer (syl p A : Set G) ≤ normalizer (A : Set G) := by
  have e : A = syl p A ⊔ centralizer (syl p A : Set G) := by
    refine le_antisymm (le_of_syl_le fun q _ => ?_) (sup_le (syl_le p A) (h.centralizer_syl_le hpA))
    by_cases e : q = p
    · subst e; exact le_sup_left
    · exact (syl_comm h.nilA e).trans le_sup_right
  intro g hg
  apply mem_normalizer_of_smul_le
  rw [e, smul_sup, smul_eq_self hg, smul_eq_self (normalizer_le_normalizer_centralizer _ hg)]

/-- The normalizer of a subgroup `X` of a Sylow subgroup of `A` is controlled by `N(A)`. -/
private theorem exists_mul_mem_normalizer (h : Ctx A B) {X : Subgroup G} (hX : X ≤ syl p A) {g : G}
    (hg : g ∈ normalizer (X : Set G)) :
    ∃ c ∈ centralizer (X : Set G), c * g ∈ normalizer (A : Set G) := by
  obtain ⟨q, hq, hqA, hqp⟩ := h.symm.exists_prime_ne p
  have : Fact q.Prime := ⟨hq⟩
  let S := h.sylG (h.not_dvd hqA)
  have hS : (S : Subgroup G) ≤ centralizer (X : Set G) := by
    rw [h.coe_sylG]
    exact (syl_comm h.nilA hqp).trans (centralizer_le hX)
  have hgS : ((g • S : Sylow q G) : Subgroup G) ≤ centralizer (X : Set G) := by
    rw [Sylow.coe_subgroup_smul, ← smul_eq_self (normalizer_le_normalizer_centralizer X hg)]
    exact pointwise_smul_le_pointwise_smul_iff.2 hS
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq (centralizer (X : Set G)) ((g • S).subtype hgS)
    (S.subtype hS)
  rw [Sylow.smul_subtype] at hc
  have h₁ : ((c : G) * g) • S = S := by rw [mul_smul]; exact Sylow.subtype_injective hc
  have h₂ := Sylow.smul_eq_iff_mem_normalizer.1 h₁
  rw [← Sylow.coe_coe, h.coe_sylG] at h₂
  exact ⟨c, c.2, h.normalizer_syl_le hqA h₂⟩

/-- A factorized proper subgroup which contains a Sylow subgroup of `A` normalizes `A`. -/
private theorem le_normalizer_of_factorized (h : Ctx A B) (hF : Factorized A B F) (hne : F ≠ ⊤)
    (hpA : p ∣ Nat.card A) (hpF : syl p A ≤ F) : F ≤ normalizer (A : Set G) := by
  have hs := h.solvable_of_factorized hF hne
  -- the normal closure `H` of the Sylow subgroup in `F`
  let H : Subgroup G := ⨆ f : F, MulAut.conj (f : G) • syl p A
  have hH {g : G} (hg : g ∈ F) : MulAut.conj g • syl p A ≤ H :=
    le_iSup (fun f : F => MulAut.conj (f : G) • syl p A) ⟨g, hg⟩
  have hHF : H ≤ F := iSup_le fun f => conj_smul_le_of_le hpF f
  have hFH : F ≤ normalizer (H : Set G) := by
    refine fun g hg => mem_normalizer_of_smul_le ?_
    rw [pointwise_smul_subset_iff]
    refine iSup_le fun f => ?_
    rw [subset_pointwise_smul_iff, inv_inv, ← mul_smul, ← map_mul]
    exact hH (mul_mem hg f.2)
  -- for `q ∣ |B|`, the `q`-subgroups of `H` centralize the normal subgroups of `F` inside `A`
  have hcent {L Q : Subgroup G} {q : ℕ} [Fact q.Prime] (hL : L ≤ A)
      (hFL : F ≤ normalizer (L : Set G)) (hqB : q ∣ Nat.card B) (hQH : Q ≤ H)
      (hQ : IsPGroup q Q) : Q ≤ centralizer (L : Set G) := by
    rw [le_centralizer_iff]
    refine le_of_syl_le fun t _ => ?_
    rw [le_centralizer_iff]
    have hLt := le_normalizer_syl (p := t) (isNilpotent_of_le hL h.nilA)
    have htA := le_syl (le_normalizer_syl h.nilA) ((syl_le t L).trans hL) (syl_isPGroup t L)
    set C := centralizer (syl t L : Set G)
    have hnC : syl p A ≤ normalizer (C : Set G) :=
      (hpF.trans (le_normalizer_syl_of_le hLt hFL)).trans (normalizer_le_normalizer_centralizer _)
    have hHC : H ≤ C ⊔ syl p A := by
      refine iSup_le fun f => ?_
      obtain ⟨c, hc, hcf⟩ := h.exists_mul_mem_normalizer htA (le_normalizer_syl_of_le hLt hFL f.2)
      have e := smul_eq_self
        (le_normalizer_syl_of_le (le_normalizer_syl (p := p) h.nilA) le_rfl hcf)
      rw [map_mul, mul_smul, ← eq_inv_smul_iff, ← map_inv] at e
      rw [e]
      rintro _ ⟨x, hx, rfl⟩
      have hc' := mem_sup_left (T := syl p A) (inv_mem hc)
      exact mul_mem (mul_mem hc' (mem_sup_right hx)) (inv_mem hc')
    -- `C` has index a power of `p` in `C ⊔ syl p A`
    intro x hx
    obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.1 hQ ⟨x, hx⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 (syl_isPGroup p A)
    refine mem_of_coprime (sup_le le_normalizer hnC) (hHC (hQH hx)) ?_
    rw [relIndex_sup_of_permutes (permutes_of_le_normalizer hnC), ← Subgroup.orderOf_mk x hx, hn]
    have hpq : p ≠ q := by rintro rfl; exact h.not_dvd hpA hqB
    exact Nat.Coprime.coprime_dvd_left (hm ▸ relIndex_dvd_card C _)
      (((Nat.coprime_primes hp.out Fact.out).2 hpq).pow m n)
  -- descend along the derived series of `H`
  have key : ∀ K ≤ H, F ≤ normalizer (K : Set G) → K ≤ A := by
    intro K
    induction K using WellFoundedLT.induction with | ind K ih =>
    intro hKH hFK
    by_cases hb : K = ⊥
    · exact hb ▸ bot_le
    have hK' : ⁅K, K⁆ ≤ A := ih _ (commutator_lt (isSolvable_of_le (hKH.trans hHF) hs) hb)
      ((commutator_le_self K).trans hKH) (le_normalizer_commutator hFK)
    rw [← relIndex_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqi⟩ := Nat.exists_prime_and_dvd hne
    have : Fact q.Prime := ⟨hq⟩
    have hqB := hqi.trans (hF.relIndex_dvd (hKH.trans hHF) hFK)
    -- the Sylow `q`-subgroup of `K` is central in `K`
    have hQ := hcent hK' (le_normalizer_commutator hFK) hqB ((syl_le q K).trans hKH)
      (syl_isPGroup q K)
    have hQK : K ≤ normalizer (syl q K : Set G) := by
      refine le_normalizer_iff.2 fun k hk x hx => ?_
      have hz : ⁅k, x⁆ ∈ ⁅K, K⁆ := commutator_mem_commutator hk (syl_le q K hx)
      have hzx : Commute ⁅k, x⁆ x := mem_centralizer_iff.1 (hQ hx) _ hz
      have e : k * x * k⁻¹ = ⁅k, x⁆ * x := by rw [commutatorElement_def, inv_mul_cancel_right]
      obtain ⟨n, hn⟩ := syl_isPGroup q K ⟨x, hx⟩
      have hn' : x ^ q ^ n = 1 := congrArg Subtype.val hn
      have h₁ := conj_pow (i := q ^ n) (a := k) (b := x)
      rw [e, hzx.mul_pow, hn', mul_one, mul_one, mul_inv_cancel] at h₁
      have h₂ : ⁅k, x⁆ = 1 := orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
        ((hq.coprime_iff_not_dvd.2 (h.symm.not_dvd hqB)).pow_left n)
        (orderOf_dvd_of_pow_eq_one h₁) (A.orderOf_dvd_natCard (hK' hz)))
      rwa [e, h₂, one_mul]
    exact (syl_eq_bot_iff q K).1 (h.eq_bot_of_syl_le_normalizer hpA hqB (syl_isPGroup q K)
      (hpF.trans (le_normalizer_syl_of_le hQK hFK))) (hqi.trans (relIndex_dvd_card A K))
  refine fun g hg => h.normalizer_syl_le hpA (mem_normalizer_of_smul_le ?_)
  exact le_syl (le_normalizer_syl h.nilA) ((hH hg).trans (key H le_rfl hFH))
    ((syl_isPGroup p A).map _)

end Ctx

/-! ### Centralizers of elements of the factors -/

/-- In a nilpotent subgroup normalizers grow. -/
private theorem lt_inf_normalizer {G : Type*} [Group G] {P X : Subgroup G}
    (hP : Group.IsNilpotent P) (hXP : X < P) : X < P ⊓ normalizer (X : Set G) := by
  refine lt_of_le_of_ne (le_inf hXP.le le_normalizer) fun e => ?_
  have hlt : X.subgroupOf P < ⊤ :=
    lt_top_iff_ne_top.2 fun h => hXP.not_ge (subgroupOf_eq_top.1 h)
  refine (Group.normalizerCondition_of_isNilpotent _ hlt).not_ge fun g hg => ?_
  rw [mem_subgroupOf, e]
  refine ⟨g.2, mem_normalizer_iff.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (mem_normalizer_iff.1 hg ⟨x, hXP.le hx⟩).1 hx
  · have hxP : x ∈ P := by
      have := P.mul_mem (P.mul_mem (P.inv_mem g.2) (hXP.le hx)) g.2
      simpa [mul_assoc] using this
    exact (mem_normalizer_iff.1 hg ⟨x, hxP⟩).2 hx

namespace Ctx

variable {G : Type} [Group G] [Finite G] {A B : Subgroup G} {p q : ℕ} [hp : Fact p.Prime]
  [hq : Fact q.Prime]

/-- If `x ∈ A` normalizes `B`, then its centralizer is factorized. -/
private theorem factorized_centralizer (h : Ctx A B) {x : G} (hx : x ∈ A)
    (hxB : x ∈ normalizer (B : Set G)) : Factorized A B (centralizer {x}) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := h.mul g
  have e : a⁻¹ * x * a * x⁻¹ = b * (x * b⁻¹ * x⁻¹) := by
    calc a⁻¹ * x * a * x⁻¹ = a⁻¹ * (x * (a * b)) * b⁻¹ * x⁻¹ := by group
      _ = _ := by rw [← mem_centralizer_singleton_iff.1 hg]; group
  have h₁ : a⁻¹ * x * a * x⁻¹ ∈ A ⊓ B :=
    ⟨A.mul_mem (A.mul_mem (A.mul_mem (A.inv_mem ha) hx) ha) (A.inv_mem hx),
      e ▸ B.mul_mem hb ((mem_normalizer_iff.1 hxB _).1 (B.inv_mem hb))⟩
  rw [h.inf_eq_bot, mem_bot, mul_inv_eq_one, mul_assoc, inv_mul_eq_iff_eq_mul] at h₁
  have ha' : a ∈ centralizer {x} := mem_centralizer_singleton_iff.2 h₁.symm
  exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, by simpa using mul_mem (inv_mem ha') hg⟩, rfl⟩

private theorem centralizer_le_of_mem_normalizer (h : Ctx A B) {x : G} (hx : x ∈ syl p A)
    (hx1 : x ≠ 1) (hxB : x ∈ normalizer (B : Set G)) :
    centralizer {x} ≤ normalizer (A : Set G) := by
  obtain ⟨r, hr, hrA, hrp⟩ := h.symm.exists_prime_ne p
  have : Fact r.Prime := ⟨hr⟩
  refine h.le_normalizer_of_factorized (h.factorized_centralizer (syl_le p A hx) hxB) (fun e => ?_)
    hrA ((syl_comm h.nilA hrp).trans (centralizer_le (Set.singleton_subset_iff.2 hx)))
  have hZ : x ∈ center G :=
    mem_center_iff.2 fun g => mem_centralizer_singleton_iff.1 (e ▸ mem_top g)
  rw [h.center_eq_bot, mem_bot] at hZ
  exact hx1 hZ

/-- Elements of `N(A)` of order prime to `|B|` lie in `A`. -/
private theorem mem_of_mem_normalizer (h : Ctx A B) {x : G} (hx : x ∈ normalizer (A : Set G))
    (hc : Nat.Coprime (Nat.card B) (orderOf x)) : x ∈ A :=
  mem_of_coprime le_rfl hx
    (hc.coprime_dvd_left (h.index_eq ▸ relIndex_dvd_index_of_le le_normalizer))

/-- An element of prime order `q ∣ |B|` is conjugate under `A` to an element of `B`. -/
private theorem exists_conj_mem_syl (h : Ctx A B) (hqB : q ∣ Nat.card B) {y : G}
    (hy : orderOf y = q) : ∃ a ∈ A, a * y * a⁻¹ ∈ syl q B := by
  have hq' : IsPGroup q (zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  obtain ⟨Q, hQ⟩ := hq'.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q (h.symm.sylG (h.symm.not_dvd hqB))
  obtain ⟨b, hb, a, ha, rfl⟩ := h.symm.mul g
  have e : MulAut.conj a • (Q : Subgroup G) = syl q B := by
    rw [← smul_eq_self (le_normalizer_syl h.nilB (inv_mem hb)),
      ← h.symm.coe_sylG (h.symm.not_dvd hqB), ← hg,
      Sylow.coe_subgroup_smul, ← mul_smul, ← map_mul, inv_mul_cancel_left]
  exact ⟨a, ha, e ▸ ⟨y, hQ (mem_zpowers y), rfl⟩⟩

/-- If the centralizer of `x` does not normalize `A`, then only its elements in `A` do. -/
private theorem centralizer_inf_normalizer_le (h : Ctx A B) {x : G} (hx : x ∈ syl p A) (hx1 : x ≠ 1)
    (hbad : ¬ centralizer {x} ≤ normalizer (A : Set G)) :
    centralizer {x} ⊓ normalizer (A : Set G) ≤ A := by
  set M := normalizer (A : Set G)
  intro z hz
  refine h.mem_of_mem_normalizer hz.2 (Nat.coprime_of_dvd fun q hq hqB hqz => hbad ?_)
  have : Fact q.Prime := ⟨hq⟩
  -- some power `w` of `z` has order `q`; conjugate it into `B` by an element `a` of `A`
  have ho : orderOf (z ^ (orderOf z / q)) = q :=
    orderOf_pow_orderOf_div (orderOf_pos z).ne' hqz
  have hw := pow_mem hz (orderOf z / q)
  generalize z ^ (orderOf z / q) = w at ho hw
  obtain ⟨a, ha, hwa⟩ := h.exists_conj_mem_syl hqB ho
  have haM : a ∈ M := le_normalizer ha
  have hconj {u v : G} (huv : v ∈ centralizer {u}) :
      a * v * a⁻¹ ∈ centralizer {a * u * a⁻¹} := by
    rw [mem_centralizer_singleton_iff] at *
    calc a * v * a⁻¹ * (a * u * a⁻¹) = a * (v * u) * a⁻¹ := by group
      _ = _ := by rw [huv]; group
  have hne {u : G} (hu : u ≠ 1) : a * u * a⁻¹ ≠ 1 := fun e => hu (conj_eq_one_iff.1 e)
  -- then the conjugate of `x` normalizes `B`, and so its centralizer normalizes `A`
  have h₁ := h.symm.centralizer_le_of_mem_normalizer hwa (hne fun e => by
    rw [e, orderOf_one] at ho; exact hq.one_lt.ne ho) (mul_mem (mul_mem haM hw.2) (inv_mem haM))
  have h₂ := h.centralizer_le_of_mem_normalizer
    ((mem_normalizer_iff.1 (le_normalizer_syl h.nilA ha) _).1 hx) (hne hx1) (h₁ (hconj
      (mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 hw.1).symm)))
  intro g hg
  have := mul_mem (mul_mem (inv_mem haM) (h₂ (hconj hg))) haM
  simpa [mul_assoc] using this

end Ctx

/-! ### An application of the focal subgroup theorem -/

section Focal

variable {G : Type*} [Group G] [Finite G] {A Q : Subgroup G} {p r q : ℕ} [hp : Fact p.Prime]
  [hr : Fact r.Prime] [hq : Fact q.Prime]

/-- Let `S` and `R` be commuting Sylow subgroups for the primes `p` and `r`, both in a nilpotent
subgroup `A` which contains the normalizer of `S`. Then the normal closure of a `q`-subgroup, for
`q ≠ r`, has order prime to `r`. -/
private theorem not_dvd_card_normalClosure (S : Sylow p G) (R : Sylow r G)
    (hA : Group.IsNilpotent A) (hNS : normalizer (S : Set G) ≤ A) (hRA : (R : Subgroup G) ≤ A)
    (hRS : (R : Subgroup G) ≤ centralizer (S : Set G)) (hQ : IsPGroup q Q) (hqr : q ≠ r) :
    ¬ r ∣ Nat.card (normalClosure (Q : Set G)) := by
  set K := normalClosure (Q : Set G)
  have hi : ¬ r ∣ (R : Subgroup G).relIndex K := by
    rw [← relIndex_sup_of_permutes (permutes_of_le_normalizer le_normalizer_of_normal).symm]
    exact fun hd => R.not_dvd_index (hd.trans (relIndex_dvd_index_of_le le_sup_left))
  let D : Sylow r K := (show IsPGroup r ((R : Subgroup G).subgroupOf K) from
    R.isPGroup.comap_subtype).toSylow hi
  have hDR : (D : Subgroup K).map K.subtype ≤ (R : Subgroup G) := map_comap_le _ _
  -- the transfer from `K` to `D` modulo its focal subgroup is trivial, as `K` is generated by
  -- `q`-elements
  have hker : D.transferFocal.ker = ⊤ := by
    have hle : K ≤ D.transferFocal.ker.map K.subtype := by
      refine (closure_le _).2 fun x hx => ?_
      obtain ⟨y, hy, hyx⟩ := Group.mem_conjugatesOfSet_iff.1 hx
      obtain ⟨g, rfl⟩ := isConj_iff.1 hyx
      obtain ⟨n, hn⟩ := hQ ⟨y, hy⟩
      have hx1 : (g * y * g⁻¹) ^ q ^ n = 1 := by
        rw [conj_pow, show y ^ q ^ n = 1 from congrArg Subtype.val hn, mul_one, mul_inv_cancel]
      let x' : K := ⟨g * y * g⁻¹, subset_closure hx⟩
      obtain ⟨m, hm⟩ := D.isPGroup.to_quotient D.focalSubgroupOf (D.transferFocal x')
      refine ⟨x', MonoidHom.mem_ker.2 (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
        (((Nat.coprime_primes hq.out hr.out).2 hqr).pow n m) (orderOf_dvd_of_pow_eq_one ?_)
        (orderOf_dvd_of_pow_eq_one hm))), rfl⟩
      rw [← map_pow, show x' ^ q ^ n = 1 from Subtype.ext hx1, map_one]
    refine top_le_iff.1 fun y _ => ?_
    obtain ⟨z, hz, e⟩ := hle y.2
    exact (show z = y from Subtype.ext e) ▸ hz
  -- so `D` is its own focal subgroup; fusion in `D` is controlled by `N(S) ≤ A`
  have hstep {L : Subgroup G} (hL : (D : Subgroup K).map K.subtype ≤ L) :
      (D : Subgroup K).map K.subtype ≤ ⁅L, A⁆ := by
    have he := ker_transferFocal_inf_eq_focalSubgroup D
    rw [hker, top_inf_eq] at he
    rw [he, map_le_iff_le_comap, focalSubgroup_def, closure_le]
    rintro _ ⟨hx', x, hx, u, rfl⟩
    have hy : u * x * u⁻¹ ∈ (D : Subgroup K) := by
      have e : u * x * u⁻¹ = ⁅x, u⁆⁻¹ * x := by rw [commutatorElement_def]; group
      rw [e]; exact mul_mem (inv_mem hx') hx
    obtain ⟨n, hn, e⟩ := S.conj_eq_normalizer_conj_of_mem_centralizer x (u : G)⁻¹
      (hRS (hDR ⟨x, hx, rfl⟩)) (by rw [inv_inv]; exact hRS (hDR ⟨_, hy, rfl⟩))
    rw [inv_inv] at e
    rw [SetLike.mem_coe, mem_comap, map_commutatorElement]
    have e' : ⁅(x : G), (u : G)⁆ = ⁅(x : G), n⁻¹⁆ := by
      calc ⁅(x : G), (u : G)⁆ = x * ((u : G) * x * (u : G)⁻¹)⁻¹ := by
              rw [commutatorElement_def]; group
        _ = _ := by rw [e, commutatorElement_def]; group
    exact e' ▸ commutator_mem_commutator (hL ⟨x, hx, rfl⟩) (A.inv_mem (hNS hn))
  have hall (n : ℕ) : (D : Subgroup K).map K.subtype ≤ A.lowerCentralSeries n := by
    induction n with
    | zero => exact hDR.trans hRA
    | succ n ih => rw [lowerCentralSeries_succ]; exact hstep ih
  obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries A).1 hA
  have hbot := hn ▸ hall n
  rw [le_bot_iff, map_eq_bot_iff_of_injective _ K.subtype_injective] at hbot
  exact fun hd => D.ne_bot_of_dvd_card hd hbot

/-- In the same situation `R` normalizes a Sylow `q`-subgroup. -/
private theorem exists_le_normalizer_sylow (S : Sylow p G) (R : Sylow r G)
    (hA : Group.IsNilpotent A) (hNS : normalizer (S : Set G) ≤ A) (hRA : (R : Subgroup G) ≤ A)
    (hRS : (R : Subgroup G) ≤ centralizer (S : Set G)) (hqr : q ≠ r) :
    ∃ Q : Sylow q G, (R : Subgroup G) ≤ normalizer (Q : Set G) := by
  let Q : Sylow q G := default
  let K := normalClosure (Q : Set G)
  have hK := not_dvd_card_normalClosure S R hA hNS hRA hRS Q.isPGroup hqr
  -- the number of Sylow `q`-subgroups divides `|K|`, so it is prime to `r`
  have hc : ¬ r ∣ Nat.card (Sylow q G) := by
    have e := relIndex_sup_of_permutes (permutes_of_le_normalizer (A := K)
      (B := normalizer (Q : Set G)) le_normalizer_of_normal).symm
    rw [Q.normalizer_sup_eq_top' (show (Q : Subgroup G) ≤ K from le_normalClosure),
      relIndex_top_right] at e
    rw [Q.card_eq_index_normalizer, e]
    exact fun hd => hK (hd.trans (relIndex_dvd_card _ K))
  obtain ⟨T, hT⟩ := R.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card (Sylow q G) hc
  exact ⟨T, fun x hx => Sylow.smul_eq_iff_mem_normalizer.1 (hT ⟨x, hx⟩)⟩

end Focal

namespace Ctx

variable {G : Type} [Group G] [Finite G] {A B : Subgroup G} {p q : ℕ} [hp : Fact p.Prime]
  [hq : Fact q.Prime]

/-- Centralizers of nontrivial subgroups of a Sylow subgroup of `A` normalize `A`. -/
private theorem centralizer_le_of_le_syl (h : Ctx A B) {X : Subgroup G} (hX : X ≤ syl p A)
    (hX1 : X ≠ ⊥) : centralizer (X : Set G) ≤ normalizer (A : Set G) := by
  by_contra hbad
  set P := syl p A
  set M := normalizer (A : Set G)
  have hPnil : Group.IsNilpotent P := (syl_isPGroup p A).isNilpotent
  have hpA : p ∣ Nat.card A := by
    by_contra hd
    exact hX1 (le_bot_iff.1 (hX.trans ((syl_eq_bot_iff p A).2 hd).le))
  -- take `X` maximal; some `y ≠ 1` in `X` centralizes a larger subgroup `S` of `P`
  obtain ⟨Y, hXY, hY⟩ := (Set.toFinite {Y : Subgroup G | Y ≤ P ∧ Y ≠ ⊥ ∧
    ¬ centralizer (Y : Set G) ≤ M}).exists_le_maximal ⟨hX, hX1, hbad⟩
  obtain ⟨hYP, hY1, hYbad⟩ := hY.prop
  have hlt : Y < P := lt_of_le_of_ne hYP fun e => hYbad (e ▸ (centralizer_le_normalizer _).trans
    (h.normalizer_syl_le hpA))
  have hltN := lt_inf_normalizer hPnil hlt
  obtain ⟨y, hyY, hy1, hyN⟩ : ∃ y ∈ Y, y ≠ 1 ∧ P ⊓ normalizer (Y : Set G) ≤ centralizer {y} := by
    set N := P ⊓ normalizer (Y : Set G)
    have : Group.IsNilpotent N := isNilpotent_of_le inf_le_left hPnil
    have : (Y.subgroupOf N).Normal := normal_subgroupOf_of_le_normalizer inf_le_right
    obtain ⟨⟨y, hy⟩, hy1⟩ := ne_bot_iff_exists_ne_one.1
      (Group.IsNilpotent.inf_center_ne_bot_of_normal (H := Y.subgroupOf N)
        fun e => hY1 (by rwa [subgroupOf_eq_bot, disjoint_iff, inf_eq_left.2 hltN.le] at e))
    exact ⟨y, hy.1, fun e => hy1 (Subtype.ext (Subtype.ext e)), fun g hg =>
      mem_centralizer_singleton_iff.2 (congrArg Subtype.val (mem_center_iff.1 hy.2 ⟨g, hg⟩))⟩
  set C := centralizer {y}
  have hCbad : ¬ C ≤ M := fun hC =>
    hYbad ((centralizer_le (Set.singleton_subset_iff.2 hyY)).trans hC)
  have hCM := h.centralizer_inf_normalizer_le (hYP hyY) hy1 hCbad
  let S := P ⊓ C
  have hYS : Y < S := hltN.trans_le (le_inf inf_le_left hyN)
  have hSM : centralizer (S : Set G) ≤ M := by
    by_contra hS
    exact hYS.not_ge (hY.le_of_ge ⟨inf_le_left, ne_bot_of_gt hYS, hS⟩ hYS.le)
  have hNS : C ⊓ normalizer (S : Set G) ≤ A := by
    refine fun g hg => hCM ⟨hg.1, ?_⟩
    obtain ⟨c, hc, hcg⟩ := h.exists_mul_mem_normalizer (inf_le_left : S ≤ syl p A) hg.2
    exact (M.mul_mem_cancel_left (hSM hc)).1 hcg
  -- so `S` is a Sylow subgroup of `C`
  have hSi : ¬ p ∣ S.relIndex C := by
    have hSp : IsPGroup p (S.subgroupOf C) := (syl_isPGroup p A).to_inf_left.comap_subtype
    obtain ⟨T, hT⟩ := hSp.exists_le_sylow
    have hST : S ≤ (T : Subgroup C).map C.subtype := fun s hs => ⟨⟨s, hs.2⟩, hT hs, rfl⟩
    have hTC : (T : Subgroup C).map C.subtype ≤ C := map_subtype_le _
    have e : S = (T : Subgroup C).map C.subtype := by
      by_contra hne
      have hTp := T.isPGroup.map C.subtype
      have hlt' := lt_inf_normalizer hTp.isNilpotent (lt_of_le_of_ne hST hne)
      refine hlt'.not_ge (le_inf ?_ (inf_le_left.trans hTC))
      exact le_syl (le_normalizer_syl h.nilA) ((inf_le_inf_right _ hTC).trans hNS) hTp.to_inf_left
    rw [relIndex, e, subgroupOf, comap_map_eq_self_of_injective C.subtype_injective]
    exact T.not_dvd_index
  have hAC {r : ℕ} [Fact r.Prime] (hr : r ≠ p) : syl r A ≤ C :=
    (syl_comm h.nilA hr).trans (centralizer_le (Set.singleton_subset_iff.2 (hYP hyY)))
  -- hence `C ≤ A`, a contradiction
  refine hCbad ((le_of_forall_prime fun q hq hqC => ?_).trans le_normalizer)
  have : Fact q.Prime := ⟨hq⟩
  by_cases e : q = p
  · subst e
    exact ⟨S, inf_le_left.trans (syl_le q A), hSi⟩
  by_cases hqB : q ∣ Nat.card B
  swap
  · refine ⟨syl q A, syl_le q A, fun hd => (h.sylG hqB).not_dvd_index ?_⟩
    rw [h.coe_sylG]
    exact hd.trans (relIndex_dvd_index_of_le (hAC e))
  exfalso
  obtain ⟨r, hr, hrA, hrp⟩ := h.symm.exists_prime_ne p
  have : Fact r.Prime := ⟨hr⟩
  have hrB := h.not_dvd hrA
  -- some Sylow `q`-subgroup of `C` is normalized by a Sylow subgroup of `A`
  have hRC : ((h.sylG hrB : Sylow r G) : Subgroup G) ≤ C := by rw [h.coe_sylG]; exact hAC hrp
  have hR {x : C} : x ∈ ((h.sylG hrB).subtype hRC : Subgroup C) ↔ (x : G) ∈ syl r A := by
    rw [← h.coe_sylG hrB]; rfl
  have hSp : IsPGroup p (S.subgroupOf C) := (syl_isPGroup p A).to_inf_left.comap_subtype
  have hNS' : normalizer ((hSp.toSylow hSi : Sylow p C) : Set C) ≤ A.subgroupOf C := by
    refine fun g hg => hNS ⟨g.2, mem_normalizer_of_smul_le ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (mem_normalizer_iff.1 hg ⟨s, hs.2⟩).1 hs
  obtain ⟨Q, hQ⟩ := exists_le_normalizer_sylow (q := q) _ ((h.sylG hrB).subtype hRC)
    (isNilpotent_subgroupOf h.nilA C) hNS' (fun x hx => syl_le r A (hR.1 hx))
    (fun x hx => mem_centralizer_iff.2 fun s hs => Subtype.ext
      (mem_centralizer_iff.1 (syl_comm h.nilA hrp (hR.1 hx)) s (mem_subgroupOf.1 hs).1))
    fun e => hrB (e ▸ hqB)
  have hQ1 := h.eq_bot_of_syl_le_normalizer hrA hqB (Q.isPGroup.map C.subtype) fun x hx =>
    le_normalizer_map C.subtype ⟨⟨x, hAC hrp hx⟩, hQ (hR.2 hx), rfl⟩
  exact Q.ne_bot_of_dvd_card hqC ((map_eq_bot_iff_of_injective _ C.subtype_injective).1 hQ1)

/-! ### The final count -/

/-- `A` meets its conjugates by elements outside `N(A)` trivially, and even `N(A)` does. -/
private theorem eq_one_of_conj_mem (h : Ctx A B) {g a : G} (hg : g ∉ normalizer (A : Set G))
    (ha : a ∈ A) (hga : g⁻¹ * a * g ∈ normalizer (A : Set G)) : a = 1 := by
  by_contra ha1
  set M := normalizer (A : Set G)
  have horder (x : G) : orderOf (g⁻¹ * x * g) = orderOf x := by
    simpa using orderOf_injective (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective x
  -- conjugates by `g` of elements of `A` which lie in `N(A)` lie in `A`
  have hconj {x : G} (hx : x ∈ A) (hxM : g⁻¹ * x * g ∈ M) : g⁻¹ * x * g ∈ A := by
    refine h.mem_of_mem_normalizer hxM (Nat.coprime_of_dvd fun q hq hqB hqx => ?_)
    have : Fact q.Prime := ⟨hq⟩
    exact h.symm.not_dvd hqB ((horder x ▸ hqx).trans (A.orderOf_dvd_natCard hx))
  -- let `y` be a power of `a` of prime order `r`, and `s ≠ r` another prime divisor of `|A|`
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 ha1)
  have : Fact r.Prime := ⟨hr⟩
  have hyo : orderOf (a ^ (orderOf a / r)) = r := orderOf_pow_orderOf_div (orderOf_pos a).ne' hra
  have hyA := pow_mem ha (orderOf a / r)
  have hyM : g⁻¹ * a ^ (orderOf a / r) * g ∈ M := by
    have e := conj_pow (i := orderOf a / r) (a := g⁻¹) (b := a)
    rw [inv_inv] at e
    exact e ▸ pow_mem hga _
  generalize a ^ (orderOf a / r) = y at hyo hyA hyM
  have hy' := mem_syl h.nilA (hconj hyA hyM) ((horder y).trans hyo)
  obtain ⟨s, hs, hsA, hsr⟩ := h.symm.exists_prime_ne r
  have : Fact s.Prime := ⟨hs⟩
  -- the conjugate of the Sylow `s`-subgroup of `A` centralizes that of `y`, so it lies in `A`
  have hC : centralizer {g⁻¹ * y * g} ≤ M := by
    have h₁ := h.centralizer_le_of_le_syl (zpowers_le.2 hy') fun e => hr.one_lt.ne' <| by
      rw [zpowers_eq_bot] at e
      rw [← hyo, ← horder y, e, orderOf_one]
    refine le_trans (fun x hx => mem_centralizer_iff.2 ?_) h₁
    rintro _ ⟨n, rfl⟩
    exact (Commute.zpow_left (mem_centralizer_singleton_iff.1 hx).symm n).eq
  refine hg (inv_mem_iff.1 (h.normalizer_syl_le hsA (mem_normalizer_of_smul_le (le_syl
    (le_normalizer_syl h.nilA) ?_ ((syl_isPGroup s A).map _)))))
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (MulAut.conj g⁻¹) x = g⁻¹ * x * g := by rw [MulAut.conj_apply, inv_inv]
  change (MulAut.conj g⁻¹) x ∈ A
  rw [hx']
  refine hconj (syl_le s A hx) (hC (mem_centralizer_singleton_iff.2 ?_))
  have hxy := mem_centralizer_iff.1 (syl_comm h.nilA hsr hx) y (mem_syl h.nilA hyA hyo)
  calc g⁻¹ * x * g * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g := by group
    _ = _ := by rw [← hxy]; group

private theorem card_lt (h : Ctx A B) : Nat.card A < Nat.card B := by
  have hM : normalizer (A : Set G) ≠ ⊤ := by
    have := h.isSimpleGroup
    rw [Ne, normalizer_eq_top_iff]
    exact fun hn => hn.eq_bot_or_eq_top.elim h.ne_bot h.ne_top
  obtain ⟨g, hg⟩ : ∃ g, g ∉ normalizer (A : Set G) := by
    by_contra! hall
    exact hM ((eq_top_iff' _).2 hall)
  -- `A` acts freely on the cosets of `N(A)` other than `N(A)`
  have := Fintype.ofFinite A
  have := Fintype.ofFinite (G ⧸ normalizer (A : Set G))
  have hlt := Fintype.card_lt_of_injective_of_notMem
    (fun a : A => (((a : G) * g : G) : G ⧸ normalizer (A : Set G)))
    (fun a b e => ?_) (b := ((1 : G) : G ⧸ normalizer (A : Set G))) ?_
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
    exact hlt.trans_le (Nat.le_of_dvd Nat.card_pos (h.index_eq ▸ index_dvd_of_le le_normalizer))
  · have h₁ := QuotientGroup.eq.1 e
    refine Subtype.ext (inv_mul_eq_one.1 (h.eq_one_of_conj_mem hg (mul_mem (inv_mem a.2) b.2) ?_))
    simpa [mul_assoc] using h₁
  · rintro ⟨a, e⟩
    have h₁ := QuotientGroup.eq.1 e
    rw [mul_one, inv_mem_iff] at h₁
    exact hg (by simpa using mul_mem (inv_mem (le_normalizer a.2)) h₁)

private theorem elim (h : Ctx A B) : False := h.card_lt.asymm h.symm.card_lt

end Ctx

/-- The theorem for groups in the lowest universe. -/
private theorem isSolvable_zero (n : ℕ) : ∀ (G : Type) [Group G] [Finite G], Nat.card G < n →
    ∀ A B : Subgroup G, Group.IsNilpotent A → Group.IsNilpotent B →
      (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) → Group.IsSolvable G := by
  induction n with
  | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro G _ _ hG A B hA hB hAB
    by_contra hs
    exact Ctx.elim (A := A) (B := B)
      ⟨fun H _ _ hH => ih H (hH.trans_le (Nat.lt_succ_iff.1 hG)), hs, hA, hB, hAB⟩

/-- **Kegel–Wielandt theorem on products of nilpotent groups.** Let $G$ be a finite group, and let
$A$ and $B$ be nilpotent subgroups of $G$ with $G = AB$, that is, every element of $G$ is a product
$ab$ with $a \in A$ and $b \in B$. Then $G$ is solvable.

Source: H. Wielandt, *Über Produkte von nilpotenten Gruppen*, Illinois J. Math. 2 (1958), 611–618;
O. H. Kegel, *Produkte nilpotenter Gruppen*, Arch. Math. (Basel) 12 (1961), 90–93. Formalized
here. -/
public theorem isSolvable_of_isNilpotent {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hA : Group.IsNilpotent A) (hB : Group.IsNilpotent B)
    (hAB : ∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) : Group.IsSolvable G := by
  -- transport to a group of permutations of `Fin n`
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let f : G →* Equiv.Perm (Fin n) := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)
  have hf : Function.Injective f := e.permCongrHom.injective.comp MulAction.toPerm_injective
  let φ : G ≃* f.range := f.ofInjective hf
  have hnil {C : Subgroup G} (hC : Group.IsNilpotent C) :
      Group.IsNilpotent (C.map φ.toMonoidHom) :=
    Group.nilpotent_of_surjective _ (φ.toMonoidHom.subgroupMap_surjective C)
  have := isSolvable_zero _ f.range (Nat.lt_succ_self _) _ _ (hnil hA) (hnil hB) fun x => by
    obtain ⟨g, rfl⟩ := φ.surjective x
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
    exact ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, map_mul φ a b⟩
  exact Group.isSolvable_of_isSolvable_injective (f := φ.toMonoidHom) φ.injective

end KegelWielandt
