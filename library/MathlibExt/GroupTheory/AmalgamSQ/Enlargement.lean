/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.ActionImage
public import MathlibExt.GroupTheory.AmalgamSQ.Quotient

/-!
# Adjoining a direct factor to one side of an amalgam

For the original factors `A` and `B` use the action of `(A × D) *_C B`
on the cosets of `C`. The extra group `D` centralizes the edge stabilizer,
and every nonidentity element of `D` moves the base edge out of the orbit of `A`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

open Monoid PushoutI CosetTree

namespace Enlargement

variable (G : Fin 2 → Type) (D : Type)

/-- Replace the first group by its direct product with the extra group. -/
def factor (i : Fin 2) : Type := Fin.cases (G 0 × D) (fun j => G j.succ) i

variable [∀ i, Group (G i)] [Group D]

instance factorGroup : ∀ i, Group (factor G D i) :=
  Fin.cases (inferInstanceAs (Group (G 0 × D))) (fun j => inferInstanceAs (Group (G j.succ)))

/-- Inclusion of the old factors. -/
def incl : ∀ i, G i →* factor G D i :=
  Fin.cases (MonoidHom.inl (G 0) D) (fun j => MonoidHom.id (G j.succ))

variable {G} {C : Type} [Group C] (φ : ∀ i, C →* G i)

/-- The common subgroup has trivial extra coordinate. -/
def maps (i : Fin 2) : C →* factor G D i := (incl G D i).comp (φ i)

variable {φ}

theorem injective (hφ : ∀ i, Function.Injective (φ i)) : ∀ i, Function.Injective (maps D φ i) := by
  rw [Fin.forall_fin_two]
  exact ⟨fun _ _ he => hφ 0 (congrArg (Prod.fst : G 0 × D → G 0) he), hφ 1⟩

variable (φ)

/-- Map of the original pushout into the image of the enlarged action. -/
def source : PushoutI φ →* Image (maps D φ) :=
  (project (maps D φ)).comp
    (lift (fun i => (of i).comp (incl G D i)) (base (maps D φ)) (fun i =>
      of_comp_eq_base (φ := maps D φ) i))

/-- Map of the new direct factor into the image of the action. -/
def extra : D →* Image (maps D φ) :=
  (factorMap (maps D φ) 0).comp (MonoidHom.inr (G 0) D)

/-- Map of an original factor into the image of the action. -/
def ordinary (i : Fin 2) : G i →* Image (maps D φ) :=
  (factorMap (maps D φ) i).comp (incl G D i)

/-- On each factor the source map is the ordinary inclusion followed by the action,
by `Monoid.PushoutI.lift_of`. -/
theorem source_of (i : Fin 2) (x : G i) :
    source D φ (of i x) = ordinary D φ i x := by
  exact congrArg (project (maps D φ)) (lift_of (φ := φ)
    (fun i => (of i).comp (incl G D i)) (base (maps D φ))
    (fun i => of_comp_eq_base (φ := maps D φ) i) x)

theorem span (K : Subgroup (Image (maps D φ))) (ha : (ordinary D φ 0).range ≤ K)
    (hb : (ordinary D φ 1).range ≤ K) (hd : (extra D φ).range ≤ K) : K = ⊤ := by
  have hall : ∀ i, ∀ x : factor G D i, factorMap (maps D φ) i x ∈ K := by
    rw [Fin.forall_fin_two]
    constructor
    · intro x
      obtain ⟨a, d⟩ := (show G 0 × D from x)
      have hh := K.mul_mem (ha (show ordinary D φ 0 a ∈ _ from ⟨a, rfl⟩))
        (hd (show extra D φ d ∈ _ from ⟨d, rfl⟩))
      let f : G 0 × D →* Image (maps D φ) := factorMap (maps D φ) 0
      change f (a, 1) * f (1, d) ∈ K at hh
      change f (a, d) ∈ K
      simpa only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul] using hh
    · exact fun x => hb ⟨x, rfl⟩
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨p, rfl⟩ := project_onto (maps D φ) g
  induction p using PushoutI.induction_on with
  | of i a => exact hall i a
  | base c =>
    rw [← of_apply_eq_base (maps D φ) 0]
    exact hall 0 _
  | mul a b ha hb => rw [map_mul]; exact K.mul_mem ha hb

theorem central (d : D) (g : Image (maps D φ))
    (h : g • origin (maps D φ) = origin (maps D φ)) :
    g * extra D φ d = extra D φ d * g := by
  obtain ⟨c, rfl⟩ := image_stabilizer _ _ h
  rw [← of_apply_eq_base (maps D φ) 0]
  let f : G 0 × D →* Image (maps D φ) := factorMap (maps D φ) 0
  change f (φ 0 c, 1) * f (1, d) = f (1, d) * f (φ 0 c, 1)
  simp only [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

variable {φ}

/-- For injective common subgroup maps, an ordinary factor element fixes the
enlarged base edge exactly when it lies in the original subgroup image.
Apply `CosetTree.factor_fixes` and cancel the inclusion of the factor. -/
theorem fixes (hφ : ∀ i, Function.Injective (φ i)) (i : Fin 2) (x : G i) :
    ordinary D φ i x • origin (maps D φ) = origin (maps D φ) ↔ x ∈ (φ i).range := by
  rw [ordinary, MonoidHom.comp_apply, factor_fixes (injective D hφ)]
  constructor
  · rintro ⟨c, hc⟩
    have hinj : ∀ i, Function.Injective (incl G D i) := by
      rw [Fin.forall_fin_two]
      exact ⟨fun _ _ he => congrArg (Prod.fst : G 0 × D → G 0) he, Function.injective_id⟩
    exact ⟨c, hinj i hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

theorem special (hφ : ∀ i, Function.Injective (φ i)) {d : D} (hd : d ≠ 1) (a : G 0) :
    ordinary D φ 0 a • origin (maps D φ) ≠ extra D φ d • origin (maps D φ) := by
  intro he
  obtain ⟨c, hc⟩ := (factor_edges (injective D hφ) 0 (a, 1) (1, d)).mp he
  have ht := congrArg (Prod.snd : G 0 × D → D) hc
  change (1 : D) = (1 : D)⁻¹ * d at ht
  exact hd (by simpa using ht.symm)

private theorem ordinary_edges (hφ : ∀ i, Function.Injective (φ i)) (a b : G 0) :
    ordinary D φ 0 a • origin (maps D φ) = ordinary D φ 0 b • origin (maps D φ) ↔
      a⁻¹ * b ∈ (φ 0).range := by
  rw [← fixes D hφ, map_mul, map_inv, mul_smul, inv_smul_eq_iff, eq_comm]

/-- The enlarged action associated to an amalgam over a finite subgroup, proper
on both sides and of index different from two in the first factor. -/
def action [Finite C] (hφ : ∀ i, Function.Injective (φ i)) (hp : ∀ i, (φ i).range ≠ ⊤)
    (hi : (φ 0).range.index ≠ 2) :
    Enlarged (PushoutI φ) D (Image (maps D φ)) (Edge (maps D φ)) where
  source := source D φ
  extra := extra D φ
  A := (ordinary D φ 0).range
  B := (ordinary D φ 1).range
  left := by
    rintro _ ⟨a, rfl⟩
    exact ⟨_, source_of D φ 0 a⟩
  right := by
    rintro _ ⟨b, rfl⟩
    exact ⟨_, source_of D φ 1 b⟩
  span := span D φ
  F := turns (maps D φ)
  conn := connected _
  tree := acyclic (injective D hφ)
  act := image_preserves _
  o := origin _
  trans := image_transitive _
  finite := image_finite _
  turnA := by
    rintro _ ⟨a, rfl⟩
    exact factor_turn _ 0 (incl G D 0 a)
  turnB := by
    rintro _ ⟨b, rfl⟩
    exact factor_turn _ 1 (incl G D 1 b)
  pair := by
    obtain ⟨a, b, ha, hb, h, h'⟩ := two_choices (hp 0) hi
    refine ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, mt (fixes D hφ 0 a).mp ha,
      mt (fixes D hφ 0 b).mp hb, mt (ordinary_edges D hφ a b).mp h, ?_⟩
    rw [← map_inv, ← map_inv, ne_eq, ordinary_edges D hφ, inv_inv]
    exact h'
  second := by
    obtain ⟨b, _, hb⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr (hp 1))
    exact ⟨_, ⟨b, rfl⟩, mt (fixes D hφ 1 b).mp hb⟩
  central := central D φ
  special := by
    intro d hd
    constructor
    · apply factor_turn (maps D φ) 0 (MonoidHom.inr (G 0) D d)
      have h := special D hφ hd 1
      rw [map_one, one_smul] at h
      exact h.symm
    · rintro _ ⟨a, rfl⟩
      exact special D hφ hd a

end Enlargement
end MathlibExt.GroupTheory.AmalgamSQ
