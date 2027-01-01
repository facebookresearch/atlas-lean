/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.MinimalLocalNonSubformationKourovka9Problem60

/-!
# Tests for minimal local non-H-subformations (Kourovka Problem 9.60)

The refutation is written out in full, and iterated: some local formations form a strictly
descending sequence outside a fixed local formation. The definition of a minimal local
non-`𝔊`-subformation is met by the finite `p`-groups when `𝔊` consists of the trivial groups, so the
refuted proposition holds for this pair, and it is not met by the class of all finite groups.
-/

open MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51Wanted
open MathlibExt.GroupTheory.FiniteGroupFormationShared
open MathlibExt.GroupTheory.MinimalLocalNonSubformationKourovka9Problem60Wanted

private theorem exists_without_minimal : ∃ 𝔉 𝔊 : FiniteGroupClass,
    IsLocalFormation 𝔉 ∧ IsLocalFormation 𝔊 ∧ ¬ ClassLE 𝔉 𝔊 ∧
      ∀ 𝔐 : FiniteGroupClass, IsLocalFormation 𝔐 → ClassLE 𝔐 𝔉 → ¬ ClassLE 𝔐 𝔊 →
        ∃ 𝔏 : FiniteGroupClass, IsLocalFormation 𝔏 ∧ ClassLE 𝔏 𝔐 ∧ ¬ ClassLE 𝔐 𝔏 ∧
          ¬ ClassLE 𝔏 𝔊 := by
  by_contra h
  refine minimalLocalNonSubformationExists_refuted fun 𝔉 𝔊 h𝔉 h𝔊 hle => ?_
  by_contra hmin
  refine h ⟨𝔉, 𝔊, h𝔉, h𝔊, hle, fun 𝔐 h𝔐 h1 h2 => ?_⟩
  by_contra h𝔏
  exact hmin ⟨𝔐, h𝔐, h1, h2, fun 𝔏 h3 h4 h5 => by_contra fun h6 => h𝔏 ⟨𝔏, h3, h4, h5, h6⟩⟩

example : ∃ (𝔊 : FiniteGroupClass) (𝔐 : ℕ → FiniteGroupClass), IsLocalFormation 𝔊 ∧
    ∀ n, IsLocalFormation (𝔐 n) ∧ ¬ ClassLE (𝔐 n) 𝔊 ∧ ClassLE (𝔐 (n + 1)) (𝔐 n) ∧
      ¬ ClassLE (𝔐 n) (𝔐 (n + 1)) := by
  obtain ⟨𝔉, 𝔊, h𝔉, h𝔊, hle, h⟩ := exists_without_minimal
  let Good := {𝔐 : FiniteGroupClass // IsLocalFormation 𝔐 ∧ ClassLE 𝔐 𝔉 ∧ ¬ ClassLE 𝔐 𝔊}
  choose next h1 h2 h3 h4 using fun 𝔐 : Good => h 𝔐.1 𝔐.2.1 𝔐.2.2.1 𝔐.2.2.2
  let step : Good → Good := fun 𝔐 =>
    ⟨next 𝔐, h1 𝔐, fun G _ _ hG => 𝔐.2.2.1 G (h2 𝔐 G hG), h4 𝔐⟩
  let seq : ℕ → Good := fun n => step^[n] ⟨𝔉, h𝔉, fun _ _ _ hG => hG, hle⟩
  have hseq : ∀ n, seq (n + 1) = step (seq n) := fun n => Function.iterate_succ_apply' step n _
  refine ⟨𝔊, fun n => (seq n).1, h𝔊, fun n => ⟨(seq n).2.1, (seq n).2.2.2, ?_, ?_⟩⟩
  · change ClassLE (seq (n + 1)).1 (seq n).1
    rw [hseq]
    exact h2 (seq n)
  · change ¬ ClassLE (seq n).1 (seq (n + 1)).1
    rw [hseq]
    exact h3 (seq n)

private def trivialGroups : FiniteGroupClass := fun G _ _ => Subsingleton G

private def pGroups (p : ℕ) : FiniteGroupClass := fun G _ _ => IsPGroup p G

private theorem trivialGroups_isLocalFormation : IsLocalFormation trivialGroups := by
  refine ⟨⟨fun G H _ _ _ _ f hf (_ : Subsingleton G) => hf.subsingleton, ?_⟩,
    inferInstanceAs (Subsingleton Unit), fun G _ _ h => ?_⟩
  · intro G _ _ N₁ N₂ _ _ h₁ h₂
    have h₁ : N₁ = ⊤ := QuotientGroup.subsingleton_iff.1 h₁
    have h₂ : N₂ = ⊤ := QuotientGroup.subsingleton_iff.1 h₂
    exact QuotientGroup.subsingleton_iff.2 (by rw [h₁, h₂, inf_top_eq])
  · have h1 : frattini G = ⊤ := QuotientGroup.subsingleton_iff.1 h
    have h2 : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating (by rw [h1, sup_top_eq])
    exact (Subgroup.subsingleton_iff (G := G)).1 (subsingleton_of_bot_eq_top h2)

private theorem pGroups_isLocalFormation (p : ℕ) [hp : Fact p.Prime] :
    IsLocalFormation (pGroups p) := by
  refine ⟨⟨fun G H _ _ _ _ f hf h => h.of_surjective f hf, ?_⟩, fun x => ⟨0, by simp⟩, ?_⟩
  · intro G _ _ N₁ N₂ _ _ h₁ h₂ x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha⟩ := h₁ x
    obtain ⟨b, hb⟩ := h₂ x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at ha hb
    refine ⟨a + b, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨?_, ?_⟩
    · rw [pow_add, pow_mul]
      exact N₁.pow_mem ha _
    · rw [pow_add, mul_comm, pow_mul]
      exact N₂.pow_mem hb _
  · -- A maximal subgroup containing a Sylow subgroup would have index prime to `p`.
    intro G _ _ h
    let P : Sylow p G := default
    have hP : (P : Subgroup G) = ⊤ := by
      by_contra hne
      obtain ⟨S, hS, hPS⟩ := (eq_top_or_exists_le_coatom (P : Subgroup G)).resolve_left hne
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 h
      have h1 : S.index ∣ p ^ n := by
        rw [← hn, ← Subgroup.index_eq_card]
        exact Subgroup.index_dvd_of_le (frattini_le_coatom hS)
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 h1
      have h2 : k ≠ 0 := by
        rintro rfl
        exact hS.1 (Subgroup.index_eq_one.1 (by rw [hk, pow_zero]))
      exact P.not_dvd_index ((hk ▸ dvd_pow_self p h2 : p ∣ S.index).trans
        (Subgroup.index_dvd_of_le hPS))
    have h3 := P.isPGroup
    rw [hP] at h3
    exact h3.of_surjective (Subgroup.topEquiv (G := G)).toMonoidHom Subgroup.topEquiv.surjective

-- A nontrivial group in a local formation of `p`-groups has a quotient of order `p`. The quotient
-- of any `p`-group by its Frattini subgroup is a subdirect product of groups of order `p`.
private theorem pGroups_minimal (p : ℕ) [hp : Fact p.Prime] :
    IsMinimalLocalNonSubformation (pGroups p) (fun _ _ _ => True) trivialGroups := by
  refine ⟨pGroups_isLocalFormation p, fun _ _ _ _ => trivial, fun h => ?_, fun 𝔏 h𝔏 hle hne => ?_⟩
  · have h1 : pGroups p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
    have h2 : Subsingleton (Multiplicative (ZMod p)) := h _ h1
    exact not_subsingleton _ h2
  · intro G _ _ hG
    by_contra hnt
    have : Nontrivial G := not_subsingleton_iff_nontrivial.1 hnt
    obtain ⟨S, hS, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
    have maximal : ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → ∀ S : Subgroup H,
        IsCoatom S → S.Normal ∧ Nat.card (H ⧸ S) = p := fun H _ _ hH S hS => by
      have := hH.isNilpotent
      exact ⟨Subgroup.NormalizerCondition.normal_of_coatom S
        Group.normalizerCondition_of_isNilpotent hS,
        (IsPGroup.isCoatom_iff_index_eq_prime hH).1 hS⟩
    obtain ⟨hSn, hSp⟩ := maximal G (hle G hG) S hS
    have h𝔏S : 𝔏 (G ⧸ S) := h𝔏.1.1 G _ _ (QuotientGroup.mk'_surjective S) hG
    refine hne fun H _ _ hH => ?_
    have hinf : ∀ s : Finset (Subgroup H), (∀ S ∈ s, IsCoatom S) →
        ∃ _ : (s.inf id).Normal, 𝔏 (H ⧸ s.inf id) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.inf_empty]
        exact ⟨inferInstance, h𝔏.1.1 G _ 1 (fun x => ⟨1, (QuotientGroup.subsingleton_quotient_top
          (G := H)).elim _ _⟩) hG⟩
      | insert S' s _ ih =>
        intro hs
        obtain ⟨hn, h1⟩ := ih fun S hS => hs S (Finset.mem_insert_of_mem hS)
        obtain ⟨hn', hp'⟩ := maximal H hH S' (hs S' (Finset.mem_insert_self _ _))
        rw [Finset.inf_insert]
        let e := mulEquivOfPrimeCardEq hSp hp'
        exact ⟨inferInstanceAs (S' ⊓ s.inf id).Normal,
          h𝔏.1.2 H S' _ (h𝔏.1.1 _ _ e.toMonoidHom e.surjective h𝔏S) h1⟩
    classical
    let := Fintype.ofFinite (Subgroup H)
    obtain ⟨hn, h1⟩ := hinf (Finset.univ.filter IsCoatom) (by simp)
    have hle' : (Finset.univ.filter IsCoatom).inf id ≤ frattini H :=
      le_iInf₂ fun S hS => Finset.inf_le (f := id) (by simpa using hS)
    exact h𝔏.2.2 H (h𝔏.1.1 _ _ (QuotientGroup.map _ _ (MonoidHom.id H) hle')
      (QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _) h1)

example : ∃ 𝔐, IsMinimalLocalNonSubformation 𝔐 (fun _ _ _ => True) trivialGroups :=
  ⟨pGroups 2, pGroups_minimal 2⟩

example : ¬ IsMinimalLocalNonSubformation (fun _ _ _ => True) (fun _ _ _ => True)
    trivialGroups := by
  intro h
  refine (pGroups_minimal 2).2.2.1 (h.2.2.2 _ (pGroups_isLocalFormation 2)
    (fun _ _ _ _ => trivial) fun h3 => ?_)
  have h4 : IsPGroup 2 (Multiplicative (ZMod 3)) := h3 _ trivial
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 h4
  have h5 : 3 = 2 ^ n := by simpa using hn
  cases n with
  | zero => simp at h5
  | succ n => omega
