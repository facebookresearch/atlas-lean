/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.PairingExtension
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Prefixing nerve simplices by an initial object

The pairs are indexed by nondegenerate chains that start away from the
initial object. The unique incoming arrow from the initial object
distinguishes the zeroth face even when chains have nonidentity loops.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace SSet.NerveInitial

variable {C : Type} [Category.{0} C] {o : C} (h : IsInitial o) {n : ℕ}

private abbrev chains (D : Type) [Category.{0} D] := SSet.uliftFunctor.{u}.obj (nerve D)

private abbrev vertex (c : C) :=
  Subcomplex.ofSimplex (X := chains.{u} C) (ULift.up (ComposableArrows.mk₀ c))

private def prepend (x : chains.{u} C _⦋n⦌) : chains.{u} C _⦋n + 1⦌ :=
  ULift.up (x.down.precomp (h.to x.down.left))

private lemma tail_prepend (x : chains.{u} C _⦋n⦌) :
    (chains.{u} C).δ 0 (prepend h x) = x :=
  congrArg ULift.up (ComposableArrows.precomp_δ₀ _ _)

private lemma eq_prepend {x : chains.{u} C _⦋n + 1⦌} (hx : x.down.left = o) :
    x = prepend h ((chains.{u} C).δ 0 x) := by
  apply ULift.ext
  refine ComposableArrows.ext_succ hx (ComposableArrows.precomp_δ₀ _ _).symm ?_
  subst o
  exact h.hom_ext _ _

private lemma tail_σ {n : ℕ} (i : Fin (n + 1)) (x : chains.{u} C _⦋n + 1⦌) :
    (chains.{u} C).δ 0 ((chains.{u} C).σ i.succ x) = (chains.{u} C).σ i ((chains.{u} C).δ 0 x) :=
  ConcreteCategory.congr_hom ((chains.{u} C).δ_comp_σ_of_le (Fin.zero_le i.castSucc)) x

private lemma prepend_nonDegenerate (x : chains.{u} C _⦋n⦌)
    (hx : x ∈ (chains.{u} C).nonDegenerate _) (ho : x.down.left ≠ o) :
    prepend h x ∈ (chains.{u} C).nonDegenerate _ := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
  simp only [Set.mem_iUnion, Set.mem_range]
  rintro ⟨i, y, e⟩
  have hy : (chains.{u} C).δ 0 ((chains.{u} C).σ i y) = x :=
    (congrArg ((chains.{u} C).δ 0) e).trans (tail_prepend h x)
  cases i using Fin.cases with
  | zero =>
    have eye : (chains.{u} C).δ 0 ((chains.{u} C).σ 0 y) = y :=
      ConcreteCategory.congr_hom ((chains.{u} C).δ_comp_σ_self (i := (0 : Fin (n + 1)))) y
    have ey : y = x := eye.symm.trans hy
    subst y
    exact ho (congrArg (fun t : chains.{u} C _⦋n + 1⦌ => t.down.left) e)
  | succ i =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [tail_σ] at hy
      exact hx (hy ▸ (chains.{u} C).σ_mem_degenerate i ((chains.{u} C).δ 0 y))

include h in
private lemma tail_nonDegenerate {x : chains.{u} C _⦋n + 1⦌}
    (hx : x ∈ (chains.{u} C).nonDegenerate _) (ho : x.down.left = o) :
    (chains.{u} C).δ 0 x ∈ (chains.{u} C).nonDegenerate _ := by
  cases n with
  | zero => simp
  | succ n =>
    rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ]
    simp only [Set.mem_iUnion, Set.mem_range]
    rintro ⟨i, y, hy⟩
    have e : (chains.{u} C).σ i.succ (prepend h y) = x := by
      refine (eq_prepend h (x := (chains.{u} C).σ i.succ (prepend h y)) ?_).trans ?_
      · change (prepend h y).down.obj (i.succ.predAbove 0) = o
        simp
        rfl
      · rw [tail_σ, tail_prepend, hy, ← eq_prepend h ho]
    exact hx (e ▸ (chains.{u} C).σ_mem_degenerate i.succ (prepend h y))

include h in
private lemma tail_ne {x : chains.{u} C _⦋n + 1⦌}
    (hx : x ∈ (chains.{u} C).nonDegenerate _) (ho : x.down.left = o) :
    ((chains.{u} C).δ 0 x).down.left ≠ o := by
  intro he
  let y := (chains.{u} C).δ 0 x
  have e : (chains.{u} C).σ 0 y = x := by
    rw [eq_prepend h (x := (chains.{u} C).σ 0 y) he, eq_prepend h ho]
    exact congrArg (prepend h) (show (chains.{u} C).δ 0 ((chains.{u} C).σ 0 y) = y from
      ConcreteCategory.congr_hom ((chains.{u} C).δ_comp_σ_self (i := (0 : Fin (n + 1)))) y)
  exact hx (e ▸ (chains.{u} C).σ_mem_degenerate 0 y)

private structure Tail (o : C) where
  dim : ℕ
  x : chains.{u} C _⦋dim⦌
  nd : x ∈ (chains.{u} C).nonDegenerate _
  ne : x.down.left ≠ o

private lemma Tail.inj {s t : Tail.{u} o} (he : S.mk s.x = S.mk t.x) : s = t := by
  obtain ⟨m, x, _, _⟩ := s
  obtain ⟨n, y, _, _⟩ := t
  obtain rfl : m = n := (S.mk.inj he).1
  obtain rfl : x = y := (S.ext_iff _ _).mp he
  rfl

private abbrev pairing : (vertex.{u} o).PairingCore where
  ι := Tail.{u} o
  dim s := s.dim
  simplex s := prepend h s.x
  index _ := 0
  nonDegenerate₁ s := prepend_nonDegenerate h s.x s.nd s.ne
  nonDegenerate₂ s := by rw [tail_prepend]; exact s.nd
  notMem₁ s := by
    intro hs
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hs
    apply s.ne
    have e := congrArg (fun x : chains.{u} C _⦋s.dim + 1⦌ =>
      ((chains.{u} C).δ 0 x).down.left) hf
    rw [tail_prepend] at e
    exact e.symm
  notMem₂ s := by
    rw [tail_prepend]
    intro hs
    obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hs
    exact s.ne (congrArg (fun x : chains.{u} C _⦋s.dim⦌ => x.down.left) hf.symm)
  injective_type₁' := by
    rintro ⟨m, x, _, _⟩ ⟨n, y, _, _⟩ he
    obtain rfl : m = n := Nat.succ.inj (S.mk.inj he).1
    have e : prepend h x = prepend h y := (S.ext_iff _ _).mp he
    have e' := congrArg ((chains.{u} C).δ 0) e
    rw [tail_prepend, tail_prepend] at e'
    subst y
    rfl
  injective_type₂' := by
    intro s t he
    rw [tail_prepend, tail_prepend] at he
    exact Tail.inj he
  type₁_ne_type₂' s t he := by
    rw [tail_prepend] at he
    exact t.ne (congrArg (fun z : (chains.{u} C).S => z.simplex.down.left) he.symm)
  surjective' z := by
    obtain ⟨m, x, hx, hm, rfl⟩ := Subcomplex.N.mk_surjective z
    by_cases e : x.down.left = o
    · cases m with
      | zero =>
        exfalso
        apply hm
        have he : x = ULift.up (ComposableArrows.mk₀ o) :=
          ULift.ext (ComposableArrows.ext₀ e)
        rw [he]
        exact Subcomplex.mem_ofSimplex_obj _
      | succ m =>
        refine ⟨⟨m, (chains.{u} C).δ 0 x, tail_nonDegenerate h hx e, tail_ne h hx e⟩,
          Or.inl ((S.ext_iff _ _).mpr (eq_prepend h e))⟩
    · refine ⟨⟨m, x, hx, e⟩, Or.inr ?_⟩
      rw [tail_prepend]
      rfl

private lemma face_index (x : chains.{u} C _⦋n⦌) (i : Fin (n + 2))
    (hi : ((chains.{u} C).δ i (prepend h x)).down.left ≠ o) : i = 0 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    exfalso
    apply hi
    change (prepend h x).down.obj (i.succ.succAbove 0) = o
    simp
    rfl

private instance : (pairing.{u} h).IsProper where
  isUniquelyCodimOneFace s := by
    apply (S.IsUniquelyCodimOneFace.iff _ _).mpr
    refine ⟨0, rfl, fun i hi => ?_⟩
    change (chains.{u} C).δ i (prepend h s.x) = (chains.{u} C).δ 0 (prepend h s.x) at hi
    apply face_index h s.x
    rw [hi, tail_prepend]
    exact s.ne

private def rank : (pairing.{u} h).WeakRankFunction ℕ where
  rank _ := 0
  lt := by
    rintro ⟨m, x, hx, ho⟩ ⟨n, y, hy, hp⟩ ⟨hne, hlt⟩ hd
    obtain rfl : m = n := hd
    obtain ⟨f, hf, eq⟩ := N.le_iff_exists_mono.mp hlt.le
    change ⦋m⦌ ⟶ ⦋m + 1⦌ at f
    obtain ⟨i, rfl⟩ := @SimplexCategory.eq_δ_of_mono m f hf
    change (chains.{u} C).δ i (prepend h y) = (chains.{u} C).δ 0 (prepend h x) at eq
    rw [tail_prepend] at eq
    obtain rfl := face_index h y i (eq.symm ▸ ho)
    rw [tail_prepend] at eq
    subst y
    exact (hne rfl).elim

open Subcomplex.PairingCore

include h in
/-- In the lifted nerve of a small category with initial object `o`, a map
on the vertex `o` satisfying `R` extends if the zero horns on all chains
starting at `o` and leaving it on the first edge can be filled subject to `R`. -/
public theorem extend {Y : SSet.{u}}
    {R : ∀ m : ℕ, (SSet.uliftFunctor.{u}.obj (nerve C)) _⦋m⦌ → Y _⦋m⦌ → Prop}
    {a : (Subcomplex.ofSimplex (X := SSet.uliftFunctor.{u}.obj (nerve C))
      (ULift.up (ComposableArrows.mk₀ o))).toSSet ⟶ Y}
    (ha : Related R (Subcomplex.ι _) a)
    (step : ∀ (m : ℕ) (x : (SSet.uliftFunctor.{u}.obj (nerve C)) _⦋m + 1⦌),
      x.down.left = o → x.down.obj 1 ≠ o → CanFill R 0 (yonedaEquiv.symm x)) :
    ∃ b : SSet.uliftFunctor.{u}.obj (nerve C) ⟶ Y,
      (Subcomplex.ι _) ≫ b = a ∧ Related R (𝟙 _) b := by
  let _ := (rank.{u} h).isRegular
  apply (pairing.{u} h).extend a ha
  intro s _
  refine step s.dim (prepend h s.x) rfl ?_
  have he : ((chains.{u} C).δ 0 (prepend h s.x)).down.left ≠ o := by
    rw [tail_prepend]
    exact s.ne
  exact he

end SSet.NerveInitial
