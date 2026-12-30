/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.RelationModule
public import MathlibExt.GroupTheory.Freiheitssatz

/-!
# Pinching words in a graph of groups with one vertex
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Approx

section Retract

-- A retract of a finitely presented group is finitely presented.
theorem isFinitelyPresented_of_retract {P L : Type*} [Group P] [Group L]
    [hP : Group.IsFinitelyPresented P] (ρ : P →* L) (σ : L →* P) (h : ∀ x, ρ (σ x) = x) :
    Group.IsFinitelyPresented L := by
  classical
  have hsurj : Function.Surjective ρ := fun x => ⟨σ x, h x⟩
  refine Group.IsFinitelyPresented.of_surjective ρ hsurj ?_
  obtain ⟨n, φ, hφ, -⟩ := hP.out
  set A : Set P := Set.range fun i => φ (FreeGroup.of i) * (σ (ρ (φ (FreeGroup.of i))))⁻¹
  refine ⟨A, Set.finite_range _, le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    simp [MonoidHom.mem_ker, h]
  · set N := Subgroup.normalClosure A
    have key : ∀ p : P, p * (σ (ρ p))⁻¹ ∈ N := by
      intro p
      obtain ⟨w, rfl⟩ := hφ p
      have h1 : (QuotientGroup.mk' N).comp φ =
          (QuotientGroup.mk' N).comp ((σ.comp ρ).comp φ) := by
        apply FreeGroup.ext_hom
        intro i
        simp only [MonoidHom.comp_apply]
        rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact Subgroup.subset_normalClosure ⟨i, rfl⟩
      have h2 := congrArg (fun f => f w) h1
      simp only [MonoidHom.comp_apply] at h2
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h2
      exact h2
    intro p hp
    have := key p
    rwa [MonoidHom.mem_ker.mp hp, map_one, inv_one, mul_one] at this

end Retract

section ActAut

open RelationModule

variable {L : Type*} [Group L] {E : Type*} [MulAction L E]

-- Permuting letters gives an action by automorphisms of the free group.
variable (L E) in
def actAut : L →* MulAut (FreeGroup E) where
  toFun g :=
    { toFun := actHom g
      invFun := actHom g⁻¹
      left_inv := fun x => by
        rw [← MonoidHom.comp_apply, ← actHom_mul, inv_mul_cancel, actHom_one, MonoidHom.id_apply]
      right_inv := fun x => by
        rw [← MonoidHom.comp_apply, ← actHom_mul, mul_inv_cancel, actHom_one, MonoidHom.id_apply]
      map_mul' := map_mul _ }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change actHom 1 x = x
    rw [actHom_one, MonoidHom.id_apply]
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    change actHom (g * h) x = actHom g (actHom h x)
    rw [actHom_mul, MonoidHom.comp_apply]

-- The underlying homomorphism is the action on words.
theorem actAut_apply (g : L) (x : FreeGroup E) : actAut L E g x = actHom g x := rfl

-- On a generator the induced action agrees with the action on its letter.
theorem actHom_of (g : L) (e : E) : actHom g (FreeGroup.of e) = FreeGroup.of (g • e) := by
  simp [actHom]

private theorem actHom_mk (g : L) (w : List (E × Bool)) :
    actHom g (FreeGroup.mk w) = FreeGroup.mk (w.map fun p => (g • p.1, p.2)) := by
  simp [actHom, FreeGroup.map.mk]

-- Words in the edges with the vertex action on letters.
variable (L E) in
abbrev SD := FreeGroup E ⋊[actAut L E] L

end ActAut

section Pinch

open RelationModule MathlibExt.GroupTheory.Internal.Freiheitssatz

variable {L : Type*} [Group L] {I : Type*} (l : I → L) (Q : Subgroup L) (B : I → Subgroup L)

-- Disjoint union of coset spaces, one for each edge orbit.
abbrev Edge := Σ i, L ⧸ B i

-- Alternating words given by signed letters paired with elements of the base subgroup.
abbrev Alt (I : Type*) (Q : Subgroup L) := List ((I × Bool) × Q)

variable {P : Type*} [Group P] (ι : Q →* P) (τ : I → P)

-- Evaluation of a word alternating between the base subgroup and stable letters.
def ev : Q → Alt I Q → P
  | q, [] => ι q
  | q, ((i, b), q') :: W => ι q * (if b then τ i else (τ i)⁻¹) * ev q' W

private def letters : L → Alt I Q → List (Edge B × Bool)
  | _, [] => []
  | g, ((i, b), q') :: W =>
      (⟨i, ((if b then g else g * (l i)⁻¹ : L) : L ⧸ B i)⟩, b) ::
        letters (g * (if b then l i else (l i)⁻¹) * q') W

private theorem letters_smul (g x : L) (W : Alt I Q) :
    letters l Q B (g * x) W = (letters l Q B x W).map fun p => (g • p.1, p.2) := by
  induction W generalizing x with
  | nil => rfl
  | cons a W ih =>
    obtain ⟨⟨i, b⟩, q'⟩ := a
    cases b
    · simp only [letters, List.map_cons, Bool.false_eq_true, ite_false]
      rw [show g * x * (l i)⁻¹ * (q' : L) = g * (x * (l i)⁻¹ * q') by simp only [mul_assoc], ih,
        mul_assoc]
      rfl
    · simp only [letters, List.map_cons, ite_true]
      rw [show g * x * l i * (q' : L) = g * (x * l i * q') by simp only [mul_assoc], ih]
      rfl

private theorem isReduced_letters_smul (g x : L) (W : Alt I Q) :
    FreeGroup.IsReduced (letters l Q B (g * x) W) ↔ FreeGroup.IsReduced (letters l Q B x W) := by
  rw [letters_smul]
  exact isReduced_map_iff (fun e => g • e) (MulAction.injective g) _

variable (Θ : P →* SD L (Edge B)) (hΘι : ∀ q : Q, Θ (ι q) = SemidirectProduct.inr (q : L))
  (hΘτ : ∀ i, Θ (τ i) = ⟨FreeGroup.of ⟨i, ((1 : L) : L ⧸ B i)⟩, l i⟩)

include hΘι hΘτ in
private theorem step_ev (q : Q) (i : I) (b : Bool) :
    (Θ (ι q * (if b then τ i else (τ i)⁻¹))).left = FreeGroup.mk
        [((⟨i, ((if b then (q : L) else q * (l i)⁻¹ : L) : L ⧸ B i)⟩ : Edge B), b)] ∧
      (Θ (ι q * (if b then τ i else (τ i)⁻¹))).right =
        (q : L) * (if b then l i else (l i)⁻¹) := by
  have h1 : ∀ g : L, g • (⟨i, ((1 : L) : L ⧸ B i)⟩ : Edge B) = ⟨i, (g : L ⧸ B i)⟩ := by
    intro g
    rw [Sigma.smul_mk]
    congr 1
    change ((g * 1 : L) : L ⧸ B i) = _
    rw [mul_one]
  cases b
  · constructor
    · simp only [Bool.false_eq_true, ite_false]
      rw [_root_.map_mul, _root_.map_inv, hΘι, hΘτ, SemidirectProduct.mul_left,
        SemidirectProduct.left_inr, SemidirectProduct.right_inr, SemidirectProduct.inv_left,
        one_mul, actAut_apply, actAut_apply, ← MonoidHom.comp_apply, ← actHom_mul, _root_.map_inv,
        actHom_of, h1]
      simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    · simp only [Bool.false_eq_true, ite_false]
      rw [_root_.map_mul, _root_.map_inv, hΘι, hΘτ, SemidirectProduct.mul_right,
        SemidirectProduct.right_inr, SemidirectProduct.inv_right]
  · constructor
    · simp only [ite_true]
      rw [_root_.map_mul, hΘι, hΘτ, SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, one_mul, actAut_apply, actHom_of, h1]
      rfl
    · simp only [ite_true]
      rw [_root_.map_mul, hΘι, hΘτ, SemidirectProduct.mul_right, SemidirectProduct.right_inr]

include hΘι hΘτ in
private theorem left_ev (q : Q) (W : Alt I Q) :
    (Θ (ev Q ι τ q W)).left = FreeGroup.mk (letters l Q B q W) := by
  induction W generalizing q with
  | nil =>
    simp only [ev, letters, hΘι]
    rfl
  | cons a W ih =>
    obtain ⟨⟨i, b⟩, q'⟩ := a
    obtain ⟨h1, h2⟩ := step_ev l Q B ι τ Θ hΘι hΘτ q i b
    simp only [ev, letters]
    rw [_root_.map_mul, SemidirectProduct.mul_left, h1, h2, ih, actAut_apply, letters_smul,
      actHom_mk]
    exact FreeGroup.mul_mk

private theorem ev_mul (a b : Q) (W : Alt I Q) : ev Q ι τ (a * b) W = ι a * ev Q ι τ b W := by
  cases W with
  | nil => simp [ev]
  | cons c W => simp [ev, mul_assoc]

variable (hBQ : ∀ i, ∀ b ∈ B i, b ∈ Q) (hBQ' : ∀ i, ∀ b ∈ B i, (l i)⁻¹ * b * l i ∈ Q)
  (hrel : ∀ i b (hb : b ∈ B i), ι ⟨b, hBQ i b hb⟩ * τ i = τ i * ι ⟨(l i)⁻¹ * b * l i, hBQ' i b hb⟩)

include hrel in
private theorem exists_shorter
    (W : Alt I Q) (q : Q) (hW : ¬ FreeGroup.IsReduced (letters l Q B q W)) :
    ∃ (q' : Q) (W' : Alt I Q), W'.length < W.length ∧ ev Q ι τ q W = ev Q ι τ q' W' := by
  induction W generalizing q with
  | nil => exact absurd FreeGroup.IsReduced.nil hW
  | cons a W ih =>
    obtain ⟨⟨i, b⟩, q₁⟩ := a
    by_cases hred : FreeGroup.IsReduced (letters l Q B q₁ W)
    · -- the first two letters cancel
      rcases W with _ | ⟨⟨⟨j, c⟩, q₂⟩, W⟩
      · exact absurd FreeGroup.IsReduced.singleton hW
      · rw [← isReduced_letters_smul l Q B ((q : L) * (if b then l i else (l i)⁻¹))] at hred
        simp only [letters] at hW hred
        rw [FreeGroup.isReduced_cons_cons] at hW
        have hcancel := not_and'.mp hW hred
        push Not at hcancel
        obtain ⟨heq, hbc⟩ := hcancel
        obtain ⟨hij, hcos⟩ := Sigma.mk.inj_iff.mp heq
        subst hij
        rw [heq_iff_eq, QuotientGroup.eq] at hcos
        cases b <;> cases c <;> simp only [ne_eq, not_true_eq_false, Bool.false_eq_true,
          Bool.true_eq_false, not_false_eq_true, ite_false, ite_true] at hbc hcos
        · -- `l⁻¹ q₁ l` with `q₁ ∈ B`
          have hq₁ : (q₁ : L) ∈ B i := by
            have : (↑q * (l i)⁻¹)⁻¹ * (↑q * (l i)⁻¹ * ↑q₁) = (q₁ : L) := by group
            rwa [this] at hcos
          refine ⟨q * ⟨(l i)⁻¹ * q₁ * l i, hBQ' i _ hq₁⟩ * q₂, W, by simp, ?_⟩
          have h : ι q₁ * τ i = _ := hrel i q₁ hq₁
          rw [mul_assoc, ev_mul, ev_mul]
          simp only [ev, Bool.false_eq_true, ite_false, ite_true]
          rw [h]
          simp only [mul_assoc, inv_mul_cancel_left]
        · -- `l q₁ l⁻¹ ∈ B`
          have hq₁ : l i * q₁ * (l i)⁻¹ ∈ B i := by
            have : (↑q)⁻¹ * (↑q * l i * ↑q₁ * (l i)⁻¹) = l i * (q₁ : L) * (l i)⁻¹ := by group
            rwa [this] at hcos
          refine ⟨q * ⟨l i * q₁ * (l i)⁻¹, hBQ i _ hq₁⟩ * q₂, W, by simp, ?_⟩
          have h := hrel i _ hq₁
          have h2 : (⟨(l i)⁻¹ * (l i * q₁ * (l i)⁻¹) * l i, hBQ' i _ hq₁⟩ : Q) = q₁ :=
            Subtype.ext (by group)
          rw [h2] at h
          rw [mul_assoc, ev_mul, ev_mul]
          simp only [ev, Bool.false_eq_true, ite_false, ite_true]
          rw [eq_mul_inv_of_mul_eq h]
          simp only [mul_assoc]
    · obtain ⟨q', W', hlen, hev⟩ := ih q₁ hred
      refine ⟨q, ((i, b), q') :: W', by simpa using hlen, ?_⟩
      simp only [ev, hev]

-- Under the pinch relations, trivial edge word puts the evaluation in the base image.
include hΘι hΘτ hBQ hBQ' hrel in
theorem exists_eq_of_left (W : Alt I Q) (q : Q) (h : (Θ (ev Q ι τ q W)).left = 1) :
    ∃ q' : Q, ev Q ι τ q W = ι q' := by
  classical
  induction hn : W.length using Nat.strong_induction_on generalizing W q with
  | _ n ih =>
    by_cases hred : FreeGroup.IsReduced (letters l Q B q W)
    · rw [left_ev l Q B ι τ Θ hΘι hΘτ] at h
      have h2 := congrArg FreeGroup.toWord h
      rw [FreeGroup.toWord_mk, hred.reduce_eq, FreeGroup.toWord_one] at h2
      rcases W with _ | ⟨⟨⟨i, b⟩, q₁⟩, W⟩
      · exact ⟨q, rfl⟩
      · simp [letters] at h2
    · obtain ⟨q', W', hlen, hev⟩ := exists_shorter l Q B ι τ hBQ hBQ' hrel W q hred
      rw [hev] at h ⊢
      exact ih W'.length (hn ▸ hlen) W' q' h rfl

-- When the base and stable letters generate, every element has an alternating word.
theorem exists_ev (hgen : Subgroup.closure (Set.range ι ∪ Set.range τ) = ⊤) (p : P) :
    ∃ q W, p = ev Q ι τ q W := by
  have hp : p ∈ Subgroup.closure (Set.range ι ∪ Set.range τ) := hgen ▸ Subgroup.mem_top p
  have hτ : ∀ i (b : Bool) q W, (if b then τ i else (τ i)⁻¹) * ev Q ι τ q W =
      ev Q ι τ 1 (((i, b), q) :: W) := by
    intro i b q W
    simp [ev]
  induction hp using Subgroup.closure_induction_left with
  | one => exact ⟨1, [], by simp [ev]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨q, W, rfl⟩ := ih
    rcases hx with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨a * q, W, (ev_mul Q ι τ a q W).symm⟩
    · exact ⟨1, _, hτ i true q W⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨q, W, rfl⟩ := ih
    rcases hx with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨a⁻¹ * q, W, by rw [ev_mul, _root_.map_inv]⟩
    · exact ⟨1, _, hτ i false q W⟩

-- Faithfulness of the representation by edge words and group elements.
include hΘι hΘτ hBQ hBQ' hrel in
theorem injective_of_pinch (hgen : Subgroup.closure (Set.range ι ∪ Set.range τ) = ⊤) :
    Function.Injective Θ := by
  rw [injective_iff_map_eq_one]
  intro p hp
  obtain ⟨q, W, rfl⟩ := exists_ev Q ι τ hgen p
  obtain ⟨q', hq'⟩ := exists_eq_of_left l Q B ι τ Θ hΘι hΘτ hBQ hBQ' hrel W q (by rw [hp]; rfl)
  rw [hq', hΘι] at hp
  have h1 := congrArg SemidirectProduct.right hp
  rw [SemidirectProduct.right_inr, SemidirectProduct.one_right] at h1
  rw [hq', show q' = 1 from Subtype.ext h1, _root_.map_one]

end Pinch

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.Approx
