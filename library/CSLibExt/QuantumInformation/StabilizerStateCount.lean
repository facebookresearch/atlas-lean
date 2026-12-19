/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import CSLibExt.Coding.PauliGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The number of stabilizer states

`stabilizerStateCount_eq` proves that the number of `n`-qubit stabilizer states, counted up to
global phase, is
`2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)`, with
`Real.logb 2 N_n / n ^ 2 → 1 / 2`.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.QuantumInformation.StabilizerStateCountWanted

open Cslib.StabilizerGroupWanted
open Cslib.CodingTheory

/-- **The number of `n`-qubit stabilizer states up to global phase.** The type of `n`-qubit
stabilizer states is the subtype of vectors admitting some stabilizer group
(`Cslib.StabilizerGroupWanted.IsStabilizerState`); two states are identified when they differ by
a global phase, that is `φ = c • ψ` for some `c : ℂ` with `‖c‖ = 1`, the uniqueness relation of
`Cslib.StabilizerGroupWanted.stabilizer_group_state`. The count is the `Nat.card` of the `Quot`
by this relation (hence `0` if there were infinitely many classes). -/
noncomputable def stabilizerStateCount (n : ℕ) : ℕ :=
  Nat.card (Quot fun ψ φ : {ψ : (Fin n → ZMod 2) → ℂ // ∃ S : Subgroup (PauliGroup n),
    IsStabilizerState S ψ} =>
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ.val = c • ψ.val)

section Helpers

open PauliGroup Finset
open scoped Matrix

variable {n : ℕ}

private abbrev V (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

private theorem faithful {S : Subgroup (PauliGroup n)}
    (h : (⟨2, 0, 0⟩ : PauliGroup n) ∉ S) :
    Set.InjOn vec (S : Set (PauliGroup n)) := by
  have scalar : ∀ P ∈ S, P.vec = 0 → P = 1 := by
    rintro ⟨k, x, z⟩ hp hv
    have hx : x = 0 := congrArg Prod.fst hv
    have hz : z = 0 := congrArg Prod.snd hv
    subst x z
    have e : (⟨k, 0, 0⟩ : PauliGroup n) * ⟨k, 0, 0⟩ = ⟨k + k, 0, 0⟩ := by
      apply PauliGroup.ext
      · change k + k + 2 * (((0 : Fin n → ZMod 2) ⬝ᵥ 0).val : ZMod 4) = k + k
        simp
      · exact zero_add _
      · exact zero_add _
    have hh := S.mul_mem hp hp
    rw [e] at hh
    fin_cases k
    · rfl
    · exact (h hh).elim
    · exact (h hp).elim
    · exact (h hh).elim
  intro P hp Q hq he
  apply inv_mul_eq_one.mp
  apply scalar _ (S.mul_mem (S.inv_mem hp) hq)
  rw [vec_mul, ← he, ← vec_mul, inv_mul_cancel]
  rfl

private theorem stable {S : Subgroup (PauliGroup n)}
    (h : (⟨2, 0, 0⟩ : PauliGroup n) ∉ S) : IsStabilizerGroup S := by
  refine ⟨fun a b ha hb => faithful h (S.mul_mem ha hb) (S.mul_mem hb ha) ?_, h⟩
  rw [vec_mul, vec_mul, add_comm]

private def binary (S : Subgroup (PauliGroup n)) : Submodule (ZMod 2) (V n) where
  carrier := vec '' (S : Set (PauliGroup n))
  zero_mem' := ⟨1, S.one_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨P, hp, rfl⟩ ⟨Q, hq, rfl⟩
    exact ⟨P * Q, S.mul_mem hp hq, vec_mul P Q⟩
  smul_mem' := by
    intro c v hv
    fin_cases c
    · change (0 : ZMod 2) • v ∈ _
      rw [zero_smul]
      exact ⟨1, S.one_mem, rfl⟩
    · change (1 : ZMod 2) • v ∈ _
      rwa [one_smul]

private noncomputable def perp (S : Subgroup (PauliGroup n)) :=
  (symplecticForm n).orthogonal (binary S)

private theorem isotropic {S : Subgroup (PauliGroup n)} (hs : IsStabilizerGroup S) :
    binary S ≤ perp S := by
  rintro _ ⟨P, hp, rfl⟩ _ ⟨Q, hq, rfl⟩
  exact (PauliGroup.commute_iff Q P).mp (hs.1 Q P hq hp)

-- The binary image lies in its symplectic orthogonal, so its rank is at most n.
private theorem sizes {S : Subgroup (PauliGroup n)} (hs : IsStabilizerGroup S)
    {r : ℕ} (hr : Nat.card S = 2 ^ r) :
    r ≤ n ∧ Nat.card (binary S) = 2 ^ r ∧ Nat.card (perp S) = 2 ^ (2 * n - r) := by
  have hc : Nat.card (binary S) = 2 ^ r := by
    rw [← hr]
    exact Nat.card_congr (Equiv.Set.imageOfInjOn _ _ (faithful hs.2)).symm
  have dim (W : Submodule (ZMod 2) (V n)) :
      Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
    classical
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hd := Nat.pow_right_injective (by decide : 1 < 2) ((dim (binary S)).symm.trans hc)
  have hv : Module.finrank (ZMod 2) (V n) = 2 * n := by
    simp [V, Module.finrank_prod, two_mul]
  have hsum := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := symplecticForm n) (binary S)
  rw [(nondegenerate_symplecticForm (n := n)).ker_eq_bot, inf_bot_eq, finrank_bot,
    add_zero, hv, hd] at hsum
  have hle := Submodule.finrank_mono (isotropic hs)
  change r + Module.finrank (ZMod 2) (perp S) = 2 * n at hsum
  rw [hd] at hle
  change r ≤ Module.finrank (ZMod 2) (perp S) at hle
  refine ⟨by omega, hc, ?_⟩
  rw [dim, show 2 * n - r = Module.finrank (ZMod 2) (perp S) by omega]

private noncomputable def total (d : ℕ) : ℕ :=
  2 ^ d * ∏ k ∈ range d, (2 ^ (d - k) + 1)

private theorem step (d : ℕ) :
    total (d + 1) = 2 * (2 ^ (d + 1) + 1) * total d := by
  unfold total
  rw [prod_range_succ', pow_succ]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  ring

private noncomputable def elems {α : Type} [Finite α] (p : α → Prop) : Finset α := by
  classical
  letI := Fintype.ofFinite α
  exact univ.filter p

@[simp] private theorem mem_elems {α : Type} [Finite α] {p : α → Prop} {x : α} :
    x ∈ elems p ↔ p x := by
  classical
  simp [elems]

private theorem card_elems {α : Type} [Finite α] (p : α → Prop) :
    (elems p).card = Nat.card {x // p x} := by
  calc
    _ = Nat.card ↥(elems p) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_elems)

private noncomputable def choices (S : Subgroup (PauliGroup n)) :=
  elems fun P : PauliGroup n => P * P = 1 ∧ P.vec ∈ perp S ∧ P.vec ∉ binary S

private theorem phases (v : V n) :
    (elems fun P : PauliGroup n => P * P = 1 ∧ P.vec = v).card = 2 := by
  let p (b : ZMod 2) (k : ZMod 4) := k + k + 2 * (b.val : ZMod 4) = 0
  have hc : ∀ b : ZMod 2, (univ.filter (p b)).card = 2 := by
    unfold p
    decide
  refine Eq.trans ?_ (hc (v.2 ⬝ᵥ v.1))
  symm
  refine card_bij' (fun k _ => ⟨k, v.1, v.2⟩) (fun P _ => P.phase) ?_ ?_ ?_ ?_
  · intro k hk
    refine mem_elems.mpr ⟨?_, rfl⟩
    apply PauliGroup.ext
    · exact (mem_filter.mp hk).2
    · exact CSS.add_self_eq_zero _
    · exact CSS.add_self_eq_zero _
  · intro P hp
    obtain ⟨hsq, rfl⟩ := mem_elems.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact congrArg PauliGroup.phase hsq
  · intros
    rfl
  · intro P hp
    rw [← (mem_elems.mp hp).2]
    rfl

private theorem choice_count {S : Subgroup (PauliGroup n)} (hs : IsStabilizerGroup S)
    {r : ℕ} (hr : Nat.card S = 2 ^ r) :
    (choices S).card = (2 ^ (2 * n - r) - 2 ^ r) * 2 := by
  classical
  let A := elems fun v => v ∈ perp S
  let B := elems fun v => v ∈ binary S
  have hsub : B ⊆ A := fun _ h => mem_elems.mpr (isotropic hs (mem_elems.mp h))
  have hm : Set.MapsTo (vec (n := n)) ↑(choices S) ((A \ B : Finset (V n)) : Set (V n)) := by
    intro P h
    obtain ⟨_, hp, hn⟩ := mem_elems.mp h
    exact mem_sdiff.mpr ⟨mem_elems.mpr hp, fun hh => hn (mem_elems.mp hh)⟩
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ = ∑ _v ∈ A \ B, 2 := by
      apply sum_congr rfl
      intro v hv
      refine Eq.trans ?_ (phases v)
      congr 1
      ext P
      simp only [choices, mem_filter, mem_elems]
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hv
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ mem_elems.mp ha,
        fun he => hb (mem_elems.mpr (h.2 ▸ he))⟩, h.2⟩⟩
    _ = _ := by
      have ha : A.card = Nat.card (perp S) := card_elems _
      have hb : B.card = Nat.card (binary S) := card_elems _
      rw [sum_const, smul_eq_mul, card_sdiff_of_subset hsub, ha, hb,
        (sizes hs hr).2.1, (sizes hs hr).2.2]

private noncomputable def members (S : Subgroup (PauliGroup n)) := elems fun P => P ∈ S

private theorem members_card (S : Subgroup (PauliGroup n)) :
    (members S).card = Nat.card S := card_elems _

-- Adjoining P doubles the order. The new coset has no scalar elements.
private theorem enlarge {S : Subgroup (PauliGroup n)} (hs : IsStabilizerGroup S)
    {P : PauliGroup n} (hp : P ∈ choices S) :
    ∃ U : Subgroup (PauliGroup n), IsStabilizerGroup U ∧ Nat.card U = Nat.card S * 2 ∧
      ∀ T : Subgroup (PauliGroup n), U ≤ T ↔ S ≤ T ∧ P ∈ T := by
  obtain ⟨hsq, ho, hout⟩ := mem_elems.mp hp
  have comm : ∀ a ∈ S, a * P = P * a := fun a ha =>
    (PauliGroup.commute_iff a P).mpr (ho _ ⟨a, ha, rfl⟩)
  have pinv := inv_eq_of_mul_eq_one_right hsq
  let U : Subgroup (PauliGroup n) :=
    { carrier := {a | a ∈ S ∨ ∃ b ∈ S, b * P = a}
      one_mem' := Or.inl S.one_mem
      mul_mem' := by
        rintro a b (ha | ⟨c, hc, rfl⟩) (hb | ⟨d, hd, rfl⟩)
        · exact Or.inl (S.mul_mem ha hb)
        · exact Or.inr ⟨_, S.mul_mem ha hd, mul_assoc _ _ _⟩
        · exact Or.inr ⟨_, S.mul_mem hc hb, by rw [mul_assoc, comm b hb, mul_assoc]⟩
        · left
          rw [← mul_assoc, mul_assoc c P d, ← comm d hd, ← mul_assoc, mul_assoc, hsq, mul_one]
          exact S.mul_mem hc hd
      inv_mem' := by
        rintro a (ha | ⟨b, hb, rfl⟩)
        · exact Or.inl (S.inv_mem ha)
        · exact Or.inr ⟨_, S.inv_mem hb, by rw [mul_inv_rev, pinv, comm _ (S.inv_mem hb)]⟩ }
  have outside (b : PauliGroup n) (hb : b ∈ S) (a : PauliGroup n)
      (ha : a.vec ∈ binary S) (he : b * P = a) : False := by
    apply hout
    rw [show P = b⁻¹ * a by rw [← he, inv_mul_cancel_left], vec_mul]
    exact (binary S).add_mem ⟨_, S.inv_mem hb, rfl⟩ ha
  refine ⟨U, stable ?_, ?_, ?_⟩
  · rintro (h | ⟨b, hb, he⟩)
    · exact hs.2 h
    · exact outside b hb ⟨2, 0, 0⟩ (binary S).zero_mem he
  · rw [← members_card, ← members_card]
    have he : members U = members S ∪ (members S).image (· * P) := by
      ext a
      simp only [members, mem_elems, mem_union, mem_image]
      rfl
    have hd : Disjoint (members S) ((members S).image (· * P)) := by
      rw [disjoint_left]
      intro a ha hh
      obtain ⟨b, hb, he⟩ := mem_image.mp hh
      exact outside b (mem_elems.mp hb) a ⟨a, mem_elems.mp ha, rfl⟩ he
    rw [he, card_union_of_disjoint hd, card_image_of_injective _ (mul_left_injective P),
      mul_two]
  · intro T
    constructor
    · exact fun h => ⟨fun _ ha => h (Or.inl ha), h (Or.inr ⟨1, S.one_mem, one_mul _⟩)⟩
    · rintro ⟨h, ht⟩ a (ha | ⟨b, hb, rfl⟩)
      · exact h ha
      · exact T.mul_mem (h hb) ht

private noncomputable def completions (S : Subgroup (PauliGroup n)) :=
  elems fun T : Subgroup (PauliGroup n) => IsStabilizerGroup T ∧ Nat.card T = 2 ^ n ∧ S ≤ T

private theorem arithmetic {r d n : ℕ} (hn : r + (d + 1) = n) :
    (2 ^ (2 * n - r) - 2 ^ r) * 2 * total d =
      total (d + 1) * (2 ^ n - 2 ^ r) := by
  have he : 2 ^ (2 * n - r) - 2 ^ r = (2 ^ (d + 1) + 1) * (2 ^ n - 2 ^ r) := by
    rw [Nat.mul_sub, show 2 * n - r = n + (d + 1) by omega, pow_add]
    apply Nat.sub_eq_of_eq_add
    have hpow : 2 ^ n = 2 ^ r * 2 ^ (d + 1) := by rw [← pow_add, hn]
    rw [hpow]
    have hle : (2 ^ (d + 1) + 1) * 2 ^ r ≤
        (2 ^ (d + 1) + 1) * (2 ^ r * 2 ^ (d + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
    have heq : 2 ^ r * 2 ^ (d + 1) * 2 ^ (d + 1) + (2 ^ (d + 1) + 1) * 2 ^ r =
        (2 ^ (d + 1) + 1) * (2 ^ r * 2 ^ (d + 1)) + 2 ^ r := by ring
    omega
  rw [he, step]
  ring

-- Count incidences between a new signed generator and a full group containing it.
private theorem count (d : ℕ) {S : Subgroup (PauliGroup n)} (hs : IsStabilizerGroup S)
    {r : ℕ} (hr : Nat.card S = 2 ^ r) (hn : r + d = n) :
    (completions S).card = total d := by
  classical
  induction d generalizing S r with
  | zero =>
    have he : completions S = {S} := by
      have hc : Nat.card S = 2 ^ n := by rw [hr, show r = n by omega]
      ext T
      rw [completions, mem_elems, mem_singleton]
      exact ⟨fun h => (Subgroup.eq_of_le_of_card_ge h.2.2 (by rw [hc, h.2.1])).symm,
        by rintro rfl; exact ⟨hs, hc, le_rfl⟩⟩
    simp [he, total]
  | succ d ih =>
    let R := fun (P : PauliGroup n) (T : Subgroup (PauliGroup n)) => P ∈ T
    have hl (P) (hp : P ∈ choices S) :
        ((completions S).bipartiteAbove R P).card = total d := by
      obtain ⟨U, hu, hc, hle⟩ := enlarge hs hp
      have he : (completions S).bipartiteAbove R P = completions U := by
        ext T
        simp only [mem_bipartiteAbove, completions, mem_elems, hle, R, and_assoc]
      rw [he]
      exact ih hu (r := r + 1) (by rw [hc, hr, pow_succ]) (by omega)
    have ht (T) (hT : T ∈ completions S) :
        ((choices S).bipartiteBelow R T).card = 2 ^ n - 2 ^ r := by
      obtain ⟨hst, hc, hle⟩ := mem_elems.mp hT
      have he : (choices S).bipartiteBelow R T = members T \ members S := by
        ext P
        simp only [mem_bipartiteBelow, choices, members, mem_sdiff, mem_elems, R]
        constructor
        · exact fun h => ⟨h.2, fun hps => h.1.2.2 ⟨P, hps, rfl⟩⟩
        · rintro ⟨hp, hps⟩
          refine ⟨⟨(stabilizer_group_state T hst).1 P hp, ?_, ?_⟩, hp⟩
          · rintro _ ⟨Q, hq, rfl⟩
            exact (PauliGroup.commute_iff Q P).mp (hst.1 Q P (hle hq) hp)
          · rintro ⟨Q, hq, heq⟩
            exact hps ((faithful hst.2 (hle hq) hp heq) ▸ hq)
      have hsub : members S ⊆ members T := fun _ h => mem_elems.mpr (hle (mem_elems.mp h))
      rw [he, card_sdiff_of_subset hsub, members_card, members_card, hc, hr]
    have h := card_mul_eq_card_mul R hl ht
    rw [choice_count hs hr, arithmetic hn] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show r < n by omega))) h.symm

private abbrev State (n : ℕ) :=
  {ψ : (Fin n → ZMod 2) → ℂ // ∃ S : Subgroup (PauliGroup n), IsStabilizerState S ψ}

private def phaseRel (ψ φ : State n) := ∃ c : ℂ, ‖c‖ = 1 ∧ φ.val = c • ψ.val

private abbrev Full (n : ℕ) :=
  {S : Subgroup (PauliGroup n) // IsStabilizerGroup S ∧ Nat.card S = 2 ^ n ∧ ⊥ ≤ S}

private noncomputable def fixers (ψ : (Fin n → ZMod 2) → ℂ) :
    Subgroup (PauliGroup n) where
  carrier := {P | P.toMatrix *ᵥ ψ = ψ}
  one_mem' := by simp [toMatrix_one]
  mul_mem' := by
    intro P Q hp hq
    change P.toMatrix *ᵥ ψ = ψ at hp
    change Q.toMatrix *ᵥ ψ = ψ at hq
    change (P * Q).toMatrix *ᵥ ψ = ψ
    rw [toMatrix_mul, ← Matrix.mulVec_mulVec, hq, hp]
  inv_mem' := by
    intro P hp
    change P.toMatrix *ᵥ ψ = ψ at hp
    change P⁻¹.toMatrix *ᵥ ψ = ψ
    calc
      _ = P⁻¹.toMatrix *ᵥ (P.toMatrix *ᵥ ψ) := by rw [hp]
      _ = ψ := by rw [Matrix.mulVec_mulVec, ← toMatrix_mul, inv_mul_cancel,
        toMatrix_one, Matrix.one_mulVec]

-- The entire subgroup fixing a normalized state is forced by its one-dimensional code space.
private theorem recover {S : Subgroup (PauliGroup n)} {ψ : (Fin n → ZMod 2) → ℂ}
    (h : IsStabilizerState S ψ) : Nat.card S = 2 ^ n ∧ fixers ψ = S := by
  have hn : ψ ≠ 0 := by
    intro he
    simpa [he] using h.2.1
  obtain ⟨r, _, _, _, _, hc, hd, _⟩ := (stabilizer_group_state S h.1).2
  rw [h.2.2, finrank_span_singleton hn] at hd
  have he : n - r = 0 := Nat.pow_right_injective (by decide : 1 < 2)
    (hd.symm.trans (pow_zero 2).symm)
  have hr := (sizes h.1 hc).1
  rw [show r = n by omega] at hc
  refine ⟨hc, ?_⟩
  have hle : S ≤ fixers ψ := by
    have hm : ψ ∈ stabilizerCodeSpace S := h.2.2.symm ▸ Submodule.mem_span_singleton_self ψ
    simp only [stabilizerCodeSpace, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero] at hm
    exact fun P hp => hm ⟨P, hp⟩
  have hs : IsStabilizerGroup (fixers ψ) := by
    apply stable
    intro hp
    change (Complex.I ^ (2 : ZMod 4).val • CSS.pauli (0 : Fin n → ZMod 2) 0) *ᵥ ψ = ψ at hp
    have hz : CSS.pauli (0 : Fin n → ZMod 2) 0 = 1 := by
      simpa [toMatrix, show (1 : PauliGroup n).phase = 0 from rfl,
        show (1 : PauliGroup n).x = 0 from rfl, show (1 : PauliGroup n).z = 0 from rfl]
        using (toMatrix_one (n := n))
    rw [show (2 : ZMod 4).val = 2 by decide, Complex.I_sq, hz, Matrix.smul_mulVec,
      Matrix.one_mulVec, neg_one_smul] at hp
    apply hn
    funext i
    have hi : -ψ i = ψ i := congrFun hp i
    exact neg_eq_self.mp hi
  obtain ⟨k, _, _, _, _, hk, _⟩ := (stabilizer_group_state _ hs).2
  apply (Subgroup.eq_of_le_of_card_ge hle _).symm
  rw [hk, hc]
  exact Nat.pow_le_pow_right (by decide) (sizes hs hk).1

private theorem representative (S : Full n) :
    ∃ ψ : State n, IsStabilizerState S.val ψ.val ∧
      ∀ φ : State n, IsStabilizerState S.val φ.val → phaseRel ψ φ := by
  obtain ⟨r, _, _, _, _, hc, _, h⟩ := (stabilizer_group_state S.val S.property.1).2
  obtain ⟨ψ, hp, hu⟩ := h (Nat.pow_right_injective (by decide : 1 < 2)
    (hc.symm.trans S.property.2.1))
  exact ⟨⟨ψ, S.val, hp⟩, hp, fun φ => hu φ.val⟩

private noncomputable def groupOf (ψ : State n) : Full n :=
  ⟨fixers ψ.val, by
    obtain ⟨S, hs⟩ := ψ.property
    rw [(recover hs).2]
    exact ⟨hs.1, (recover hs).1, bot_le⟩⟩

private noncomputable def classify : Quot (phaseRel (n := n)) → Full n :=
  Quot.lift groupOf (by
    rintro ψ φ ⟨c, hc, he⟩
    have hne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    apply Subtype.ext
    change fixers ψ.val = fixers φ.val
    rw [he]
    ext P
    change P.toMatrix *ᵥ ψ.val = ψ.val ↔ P.toMatrix *ᵥ (c • ψ.val) = c • ψ.val
    rw [Matrix.mulVec_smul]
    exact (smul_right_injective _ hne).eq_iff.symm)

private theorem formula (n : ℕ) : stabilizerStateCount n = total n := by
  have hb : Function.Bijective (classify (n := n)) := by
    constructor
    · intro x y
      induction x using Quot.ind with
      | _ ψ =>
      induction y using Quot.ind with
      | _ φ =>
      intro he
      have e : fixers ψ.val = fixers φ.val := congrArg Subtype.val he
      obtain ⟨S, hs⟩ := ψ.property
      obtain ⟨T, ht⟩ := φ.property
      rw [(recover hs).2, (recover ht).2] at e
      subst T
      obtain ⟨χ, _, hu⟩ := representative (n := n) ⟨S, hs.1, (recover hs).1, bot_le⟩
      exact (Quot.sound (hu ψ hs)).symm.trans (Quot.sound (hu φ ht))
    · intro S
      obtain ⟨ψ, hp, _⟩ := representative S
      exact ⟨Quot.mk _ ψ, Subtype.ext (recover hp).2⟩
  have hbot : IsStabilizerGroup (⊥ : Subgroup (PauliGroup n)) := by
    apply stable
    intro he
    exact (by decide : (2 : ZMod 4) ≠ 0) (congrArg PauliGroup.phase (Subgroup.mem_bot.mp he))
  calc
    _ = Nat.card (Full n) := Nat.card_congr (Equiv.ofBijective _ hb)
    _ = (completions (⊥ : Subgroup (PauliGroup n))).card := (card_elems _).symm
    _ = total n := count n hbot (r := 0) (by simp) (Nat.zero_add _)

-- Each new factor contributes between n + 2 and n + 3 to the logarithm.
private theorem log_bounds (n : ℕ) :
    (n : ℝ) ^ 2 / 2 ≤ Real.logb 2 (total n : ℝ) ∧
    Real.logb 2 (total n : ℝ) ≤ (n : ℝ) ^ 2 / 2 + 3 * n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have ht : 0 < (total n : ℝ) := by
      exact_mod_cast (show 0 < total n by unfold total; positivity)
    have hb : (1 : ℝ) < 2 := by norm_num
    have hp : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ hb.le
    have hlo := Real.logb_le_logb_of_le hb (by positivity : (0 : ℝ) < 2 ^ (n + 1))
      (show (2 : ℝ) ^ (n + 1) ≤ 2 ^ (n + 1) + 1 by linarith)
    have hhi := Real.logb_le_logb_of_le hb (by positivity : (0 : ℝ) < 2 ^ (n + 1) + 1)
      (show (2 : ℝ) ^ (n + 1) + 1 ≤ 2 ^ (n + 1 + 1) by rw [pow_succ _ (n + 1)]; linarith)
    rw [Real.logb_pow, Real.logb_self_eq_one hb] at hlo hhi
    rw [step]
    push_cast
    rw [Real.logb_mul (by positivity) ht.ne', Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one hb]
    push_cast at hlo hhi
    constructor <;> linarith

private theorem growth :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 (stabilizerStateCount n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hu : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 3 / n)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ)).const_add (1 / 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [formula, le_div_iff₀ (by positivity)]
    linarith [(log_bounds n).1]
  · filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    rw [formula, div_le_iff₀ (by positivity)]
    refine (log_bounds n).2.trans (le_of_eq ?_)
    have h : (n : ℝ) ≠ 0 := by positivity
    field_simp

end Helpers

/-- **The number of `n`-qubit stabilizer states.** Counted up to global phase, the number is
`N_n = 2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)` for every `n`, and
`Real.logb 2 N_n / n ^ 2 → 1 / 2`, i.e. `N_n = 2 ^ ((1 / 2 + o(1)) * n ^ 2)`.

Source: S. Aaronson and D. Gottesman, _Improved simulation of stabilizer circuits_,
Phys. Rev. A 70 (2004), 052328, arXiv:quant-ph/0406196, Section II, Proposition 2 and its proof. -/
public theorem stabilizerStateCount_eq :
  (∀ n, stabilizerStateCount n = 2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)) ∧
  Filter.Tendsto (fun n : ℕ => Real.logb 2 (stabilizerStateCount n : ℝ) / (n : ℝ) ^ 2)
    Filter.atTop (nhds (1 / 2 : ℝ))
    := ⟨formula, growth⟩

end WantedExt.QuantumInformation.StabilizerStateCountWanted
