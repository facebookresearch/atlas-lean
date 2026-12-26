/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat

/-!
# Extension along a regular pairing with simplexwise conditions

The rank filtration attaches whole simplices by their indicated horns. A
condition checked on simplices of the old stage and each attached simplex
then holds on the pushout, even when the attaching maps identify faces.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace SSet.Subcomplex.PairingCore

variable {X Y : SSet.{u}} {A : X.Subcomplex}

/-- The values of two maps on each simplex of every dimension satisfy `R`. -/
@[expose] public def Related (R : ∀ m : ℕ, X _⦋m⦌ → Y _⦋m⦌ → Prop) {V : SSet.{u}}
    (f : V ⟶ X) (g : V ⟶ Y) : Prop :=
  ∀ (m : ℕ) (x : V _⦋m⦌), R m (f.app _ x) (g.app _ x)

/-- Every related map on the horn extends over `c` subject to the same relation. -/
@[expose] public def CanFill (R : ∀ m : ℕ, X _⦋m⦌ → Y _⦋m⦌ → Prop)
    {d : ℕ} (i : Fin (d + 2)) (c : Δ[d + 1] ⟶ X) : Prop :=
  ∀ a : (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).toSSet ⟶ Y,
    Related R (Λ[d + 1, i].ι ≫ c) a →
    ∃ b : Δ[d + 1] ⟶ Y, Λ[d + 1, i].ι ≫ b = a ∧ Related R c b

variable {R : ∀ m : ℕ, X _⦋m⦌ → Y _⦋m⦌ → Prop}
    {P : A.Pairing} [P.IsProper] (f : P.RankFunction ℕ)

private lemma succ (j : ℕ)
    (step : ∀ c : f.Cell j, CanFill R c.index c.map)
    (a : (f.filtration j).toSSet ⟶ Y) (ha : Related R (f.filtration j).ι a) :
    ∃ b : (f.filtration (j + 1)).toSSet ⟶ Y,
      homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫ b = a ∧
        Related R (f.filtration (j + 1)).ι b := by
  choose l hl hr using fun c : f.Cell j => step c (c.mapHorn ≫ a) (by
    rw [show Λ[c.dim + 1, c.index].ι ≫ c.map = c.mapHorn ≫ (f.filtration j).ι
      from c.mapHorn_ι.symm]
    exact fun m x => ha m (c.mapHorn.app _ x))
  have e : f.t j ≫ a = f.m j ≫ Sigma.desc l := by
    apply Sigma.hom_ext
    intro c
    rw [← Category.assoc, ← Category.assoc, c.ι_t, c.ι_m, Category.assoc]
    exact (hl c).symm.trans (by rw [show c.ιSigmaStdSimplex ≫ Sigma.desc l = l c
      from Sigma.ι_comp_desc _ _])
  let b := (f.isPushout j).desc a (Sigma.desc l) e
  have h : homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫ b = a :=
    (f.isPushout j).inl_desc _ _ _
  refine ⟨b, h, fun m x => ?_⟩
  rcases (f.range_homOfLE_app_union_range_b_app j (op ⦋m⦌)).symm.le
      (Set.mem_univ x) with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · have h' := ha m y
    rw [← h] at h'
    exact h'
  · obtain ⟨c, y, rfl⟩ := f.ιSigmaStdSimplex_jointly_surjective z
    have h' : c.ιSigmaStdSimplex ≫ f.b j ≫ b = l c := by
      rw [show f.b j ≫ b = Sigma.desc l from (f.isPushout j).inr_desc _ _ _]
      exact Sigma.ι_comp_desc _ _
    have h'' := hr c m y
    rw [← h', ← c.mapToSucc_ι, ← c.ι_b] at h''
    exact h''

private lemma filtration_extension
    (step : ∀ j, ∀ c : f.Cell j, CanFill R c.index c.map)
    (a : A.toSSet ⟶ Y) (ha : Related R A.ι a) :
    ∃ b : X ⟶ Y, A.ι ≫ b = a ∧ Related R (𝟙 X) b := by
  let G (j : ℕ) := {g : (f.filtration j).toSSet ⟶ Y // Related R (f.filtration j).ι g}
  let g : ∀ j, G j := Nat.rec (motive := G)
    ⟨homOfLE f.filtration_bot.le ≫ a, fun m x => ha m ((homOfLE f.filtration_bot.le).app _ x)⟩
    fun j h => ⟨(succ f j (step j) h.val h.property).choose,
      (succ f j (step j) h.val h.property).choose_spec.2⟩
  have compat {i j : ℕ} (h : i ≤ j) :
      homOfLE (f.filtration_monotone h) ≫ (g j).val = (g i).val := by
    induction h with
    | refl => exact Category.id_comp _
    | @step j hj ih =>
      have e : homOfLE (f.filtration_monotone (Nat.le_succ j)) ≫ (g (j+1)).val =
          (g j).val := (succ f j (step j) (g j).val (g j).property).choose_spec.1
      rw [← ih, ← e, ← Category.assoc]
      rfl
  let t : Cocone f.relativeCellComplex.F :=
    { pt := Y
      ι := { app j := (g j).val
             naturality := fun i j h => (compat (leOfHom h)).trans (Category.comp_id _).symm } }
  let b := f.relativeCellComplex.isColimit.desc t
  have hb (j : ℕ) : (f.filtration j).ι ≫ b = (g j).val :=
    f.relativeCellComplex.isColimit.fac t j
  refine ⟨b, ?_, fun m x => ?_⟩
  · have h := congrArg (homOfLE (f.le_filtration 0) ≫ ·) (hb 0)
    rw [← Category.assoc] at h
    exact h.trans (show homOfLE (f.le_filtration 0) ≫ homOfLE f.filtration_bot.le ≫ a = a by
      rw [← Category.assoc]
      exact Category.id_comp _)
  · obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj
        (op ⦋m⦌)) f.relativeCellComplex.isColimit) x
    have h := (g j).property m y
    rw [← hb j] at h
    exact h

/-- Given a regular pairing of `A`, extend a map on `A` satisfying `R` if
every paired horn admits extensions satisfying `R`. The preimage of `A`
in each attaching simplex is contained in the horn. -/
public theorem extend (p : A.PairingCore) [p.IsRegular]
    (a : A.toSSet ⟶ Y) (ha : Related R A.ι a)
    (step : ∀ s : p.ι, A.preimage (yonedaEquiv.symm (p.simplex s)) ≤
      Λ[p.dim s + 1, p.index s] → CanFill R (p.index s) (yonedaEquiv.symm (p.simplex s))) :
    ∃ b : X ⟶ Y, A.ι ≫ b = a ∧ Related R (𝟙 X) b := by
  let f := p.pairing.rankFunction
  refine filtration_extension f (fun j c => ?_) a ha
  have h : A.preimage c.map ≤ c.horn :=
    (preimage_monotone _ (f.le_filtration j)).trans c.preimage_filtration_map.le
  suffices A.preimage c.map ≤ Λ[c.dim + 1, c.index] → CanFill R c.index c.map from this h
  obtain ⟨s, hs⟩ := c
  obtain ⟨x, rfl⟩ := p.equivII.surjective s
  let c : f.Cell j := ⟨p.equivII x, hs⟩
  have e : c.map = yonedaEquiv.symm (p.simplex x) := by
    apply congrArg yonedaEquiv.symm
    apply (S.ext_iff _ _).mp
    exact congrArg (fun z : A.N => z.toS) ((Subcomplex.N.cast_eq_self (p.pairing.p c.s).val
      (p.pairing.dim_p c.s)).trans (p.type₁_pairing x).symm)
  have hδ := c.map_app_objEquiv_symm_δ_index
  rw [e] at hδ
  have hi : c.index = p.index x :=
    ((S.IsUniquelyCodimOneFace.iff _ _).mp (p.isUniquelyCodimOneFace x)).unique hδ rfl
  change A.preimage c.map ≤ Λ[c.dim + 1, c.index] → CanFill R c.index c.map
  rw [e, hi]
  exact step x

end SSet.Subcomplex.PairingCore
