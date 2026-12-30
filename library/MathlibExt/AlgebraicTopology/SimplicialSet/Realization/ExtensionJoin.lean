/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.SimplexExtensions
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-!
# The join of a simplex with its extensions

Let `cut : K ⟶ Δ[1]` be a map of simplicial sets and `x` a simplex of `K`. The join of `x` with the
simplicial set of its extensions by vertices over one maps to `K`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace SSet

open BasePullback Connection OrdinalSum

namespace ExtensionJoin

/-- The simplicial operator from `[n]` to `[1]` sending the last vertex to one and the other
vertices to zero. -/
abbrev lastMap (n : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ := SimplexCategory.toMk₁ (Fin.last n).castSucc

variable {K : SSet.{u}} (cut : K ⟶ Δ[1]) {n : ℕ} (x : K _⦋n⦌)

/-- The join of a simplex `x` of `K` with the simplicial set of its extensions by vertices over one,
as a partial join over `Δ[n + 1]`. -/
abbrev extJoin : SSet.{u} :=
  partialJoin (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut x)

variable {cut x}

/-- For the map `Δ[n + 1] ⟶ Δ[1]` given by `lastMap (n + 1)`, the vertices of a simplex `φ` in the
image of an operator `α` lie over one if and only if `φ` sends them to the last vertex of
`Δ[n + 1]`. -/
lemma back_iff {k l : ℕ} {φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌} {α : ⦋l⦌ ⟶ ⦋k⦌} :
    Back (SSet.stdSimplex.{u}.map (lastMap (n + 1))) φ α.op ↔ ∀ i, φ (α i) = Fin.last (n + 1) :=
  forall_congr' fun i => (SimplexCategory.toMk₁_apply_eq_one_iff _ (φ (α i))).trans
    (Fin.castSucc_le_castSucc_iff.trans Fin.last_le_iff)

/-- For a simplex `φ` of `Δ[n + 1]`, the simplicial operator to `[n]` whose value at a vertex is the
minimum of `n` and the value of `φ`. -/
def front {k : ℕ} (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌) : ⦋k⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun j => ⟨min (φ j) n, by omega⟩, fun i j hij => by
    have h : ((φ i : Fin (n + 2)) : ℕ) ≤ φ j := stdSimplex.monotone_apply φ hij
    exact min_le_min h le_rfl⟩

/-- The operator `front φ` has the same value as `φ` at a vertex which `φ` does not send to the last
vertex. -/
lemma front_val {k : ℕ} (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌) (j : Fin (k + 1))
    (h : φ j ≠ Fin.last (n + 1)) : ((front φ j : Fin (n + 1)) : ℕ) = φ j := by
  have h1 : (φ j : ℕ) < n + 1 := Fin.val_lt_last h
  exact min_eq_left (Nat.lt_succ_iff.mp h1)

/-- The operator from a simplex to the sum of its front and back. -/
private def split {k : ℕ} (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌) : ⦋k⦌ ⟶ ⦋n + 1 + k⦌ :=
  SimplexCategory.mkHom ⟨fun j => if φ j = Fin.last (n + 1) then inr n k j
    else inl n k (front φ j), fun i j hij => by
      have h : φ i ≤ φ j := stdSimplex.monotone_apply φ hij
      change (if φ i = Fin.last (n + 1) then (inr n k i : Fin (n + 1 + k + 1))
        else inl n k (front φ i)) ≤ if φ j = Fin.last (n + 1) then inr n k j
          else inl n k (front φ j)
      split_ifs with h₁ h₂ h₂
      · exact (inr n k).toOrderHom.monotone hij
      · exact absurd (Fin.last_le_iff.mp (h₁ ▸ h)) h₂
      · exact (inl_lt_inr _ _).le
      · exact (inl n k).toOrderHom.monotone ((front φ).toOrderHom.monotone hij)⟩

private lemma split_back {k : ℕ} {φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌} {j : Fin (k + 1)}
    (h : φ j = Fin.last (n + 1)) : split φ j = inr n k j := ite_eq_left h

private lemma split_front {k : ℕ} {φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌} {j : Fin (k + 1)}
    (h : φ j ≠ Fin.last (n + 1)) : split φ j = inl n k (front φ j) := ite_eq_right h

/-- A retraction onto the back vertices. -/
private lemma exists_retraction {k : ℕ} (φ : (Δ[n + 1] : SSet.{u}) _⦋k⦌)
    (h : ∃ j, φ j = Fin.last (n + 1)) :
    ∃ α : ⦋k⦌ ⟶ ⦋k⦌, (∀ i, φ (α i) = Fin.last (n + 1)) ∧
      ∀ i, φ i = Fin.last (n + 1) → α i = i := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun j => φ j = Fin.last (n + 1)
  have hS : S.Nonempty := h.imp fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  let j₀ := S.min' hS
  have hj₀ : φ j₀ = Fin.last (n + 1) := (Finset.mem_filter.mp (S.min'_mem hS)).2
  refine ⟨SimplexCategory.mkHom ⟨fun j => max j j₀, fun i j hij => max_le_max hij le_rfl⟩,
    fun i => ?_, fun i hi => ?_⟩
  · have h1 : φ j₀ ≤ φ (max i j₀) := stdSimplex.monotone_apply φ (le_max_right i j₀)
    rw [hj₀] at h1
    exact Fin.last_le_iff.mp h1
  · exact max_eq_left (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))

/-- The simplex `y` of `K` is represented by the simplex `s` of the join of `x` with its extensions:
restricted to vertices of `s` away from the last vertex of the base, `y` is given by `x`, and
together with vertices over the last vertex of the base it is given by the corresponding extension
of `x`. -/
structure Represents {k : ℕ} (s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1)))
    (extensions cut x) (op ⦋k⦌)) (y : K _⦋k⦌) : Prop where
  /-- Let the values of `α` lie over the last vertex of the base. Let every value `γ i` be a value
  `α b`, with `ν i` the added vertex `b`, or lie away from the last vertex, with `ν i` the vertex
  `front s.base (γ i)` of `x`. Then the restriction of `y` along `γ` is the restriction along `ν` of
  the extension of `x` which `s` gives at `α`. -/
  back : ∀ {l l' : ℕ} (γ : ⦋l⦌ ⟶ ⦋k⦌) (α : ⦋l'⦌ ⟶ ⦋k⦌)
    (hα : Back (SSet.stdSimplex.{u}.map (lastMap (n + 1))) s.base α.op) (ν : ⦋l⦌ ⟶ ⦋n + 1 + l'⦌),
    (∀ i, (∃ b, ν i = inr n l' b ∧ α b = γ i) ∨
      (stdSimplex.objEquiv s.base (γ i) ≠ Fin.last (n + 1) ∧
        ν i = inl n l' (front s.base (γ i)))) →
    K.map γ.op y = K.map ν.op (s.over α.op hα).1
  /-- Let the values of `γ` lie away from the last vertex of the base. Then the restriction of `y`
  along `γ` is the restriction of `x` along `γ ≫ front s.base`. -/
  front : ∀ {l : ℕ} (γ : ⦋l⦌ ⟶ ⦋k⦌), (∀ i, stdSimplex.objEquiv s.base (γ i) ≠ Fin.last (n + 1)) →
    K.map γ.op y = K.map (γ ≫ front s.base).op x

/-- Two simplices of `K` represented by the same simplex of the join are equal. -/
lemma Represents.eq {k : ℕ} {s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1)))
    (extensions cut x) (op ⦋k⦌)} {y y' : K _⦋k⦌} (h : Represents s y) (h' : Represents s y') :
    y = y' := by
  rw [← K.map_id_apply _ y, ← K.map_id_apply _ y', ← op_id]
  by_cases hb : ∃ j, stdSimplex.objEquiv s.base j = Fin.last (n + 1)
  · obtain ⟨α, hα, hα'⟩ := exists_retraction s.base hb
    have hν (i : Fin (k + 1)) : (∃ b, split s.base i = inr n k b ∧ α b = (𝟙 ⦋k⦌ : ⦋k⦌ ⟶ ⦋k⦌) i) ∨
        (stdSimplex.objEquiv s.base ((𝟙 ⦋k⦌ : ⦋k⦌ ⟶ ⦋k⦌) i) ≠ Fin.last (n + 1) ∧
          split s.base i = inl n k (ExtensionJoin.front s.base ((𝟙 ⦋k⦌ : ⦋k⦌ ⟶ ⦋k⦌) i))) := by
      by_cases hi : stdSimplex.objEquiv s.base i = Fin.last (n + 1)
      · exact .inl ⟨i, split_back hi, hα' i hi⟩
      · exact .inr ⟨hi, split_front hi⟩
    exact (h.back (𝟙 _) α (back_iff.mpr hα) _ hν).trans
      (h'.back (𝟙 _) α (back_iff.mpr hα) _ hν).symm
  · push Not at hb
    exact (h.front (𝟙 _) hb).trans (h'.front (𝟙 _) hb).symm

private lemma Represents.map {k k' : ℕ}
    {s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1)))
    (extensions cut x) (op ⦋k⦌)} {y : K _⦋k⦌} (h : Represents s y) (θ : ⦋k'⦌ ⟶ ⦋k⦌) :
    Represents (s.res θ.op) (K.map θ.op y) where
  back γ α hα ν hν := by
    rw [← Functor.map_comp_apply, ← op_comp]
    refine h.back (γ ≫ θ) (α ≫ θ) (back_map θ.op hα) ν fun i => ?_
    rcases hν i with ⟨b, h₁, h₂⟩ | h'
    · exact .inl ⟨b, h₁, congrArg θ h₂⟩
    · exact .inr h'
  front γ hγ := by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact h.front (γ ≫ θ) hγ

/-- Every simplex of the join of `x` with its extensions represents a simplex of `K`. -/
lemma exists_represents {k : ℕ} (s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1)))
    (extensions cut x) (op ⦋k⦌)) : ∃ y : K _⦋k⦌, Represents s y := by
  by_cases hb : ∃ j, stdSimplex.objEquiv s.base j = Fin.last (n + 1)
  · obtain ⟨α₀, hα₀, hα₀'⟩ := exists_retraction s.base hb
    refine ⟨K.map (split s.base).op (s.over α₀.op (back_iff.mpr hα₀)).1, ?_, ?_⟩
    · intro l l' γ α hα ν hν
      have hα' := back_iff.mp hα
      have h1 : s.over α.op hα = (extensions cut x).map α.op (s.over α₀.op (back_iff.mpr hα₀)) := by
        have h2 : Back (SSet.stdSimplex.{u}.map (lastMap (n + 1))) s.base (α₀.op ≫ α.op) :=
          back_comp (back_iff.mpr hα₀) α
        rw [← s.over_map α₀.op _ α h2]
        refine s.over_congr (Quiver.Hom.unop_inj ?_) _ _
        exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
          (hα₀' (α i) (hα' i)).symm))
      rw [h1]
      change _ = K.map ν.op (K.map (shift n α).op _)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
      suffices hs : γ ≫ split s.base = ν ≫ shift n α by rw [hs]
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      change split s.base (γ i) = shift n α (ν i)
      rcases hν i with ⟨b, h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, shift_inr, h₂]
        refine split_back ?_
        rw [← h₂]; exact hα' b
      · rw [h₂, shift_inl]
        exact split_front h₁
    · intro l γ hγ
      rw [← Functor.map_comp_apply, ← op_comp]
      have h1 : γ ≫ split s.base = (γ ≫ front s.base) ≫ inl n k := by
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
        exact split_front (hγ i)
      rw [h1, op_comp, Functor.map_comp_apply]
      congr 1
      exact (s.over α₀.op (back_iff.mpr hα₀)).2.1
  · push Not at hb
    refine ⟨K.map (front s.base).op x, fun γ α hα => ?_, fun γ _ => ?_⟩
    · exact absurd (back_iff.mp hα 0) (hb _)
    · rw [← Functor.map_comp_apply, ← op_comp]

/-- Let `x` be a simplex of `K` with no vertex over one. A vertex of a simplex represented by a
simplex `s` of the join of `x` with its extensions lies over one if and only if it lies over the
last vertex of the base of the join. -/
lemma Represents.vert_iff (hx : ∀ a, vert cut x a ≠ 1) {k : ℕ}
    {s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut x) (op ⦋k⦌)}
    {y : K _⦋k⦌} (h : Represents s y) (j : Fin (k + 1)) :
    vert cut y j = 1 ↔ stdSimplex.objEquiv s.base j = Fin.last (n + 1) := by
  let γ : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const _ _ j
  have h1 : vert cut y j = vert cut (K.map γ.op y) 0 := (vert_map cut γ y 0).symm
  by_cases hj : stdSimplex.objEquiv s.base j = Fin.last (n + 1)
  · have h2 := h.back γ γ (back_iff.mpr fun _ => hj) (inr n 0) fun i => .inl ⟨i, rfl, rfl⟩
    rw [h1, h2, vert_map]
    exact iff_of_true ((s.over γ.op _).2.2 0) hj
  · rw [h1, h.front γ fun _ => hj, vert_map]
    exact iff_of_false (hx _) hj

/-- A simplex represented by a simplex `s` of the join of `x` with its extensions is degenerate
along vertices lying over the same vertex of the base, if this vertex is not the last one. -/
lemma Represents.constOn {k : ℕ}
    {s : PartialJoinSimplex (SSet.stdSimplex.{u}.map (lastMap (n + 1))) (extensions cut x) (op ⦋k⦌)}
    {y : K _⦋k⦌} (h : Represents s y) {a b : Fin (k + 1)}
    (hab : stdSimplex.objEquiv s.base a = stdSimplex.objEquiv s.base b)
    (ha : stdSimplex.objEquiv s.base a ≠ Fin.last (n + 1)) : ConstOn y a b := by
  intro hle
  have hmono : Monotone (stdSimplex.objEquiv s.base) := stdSimplex.monotone_apply s.base
  have e : s.res (collapse a b hle).op = s := by
    refine PartialJoinSimplex.ext (stdSimplex.ext _ _ fun j => ?_) fun {l} α h₁ h₂ => ?_
    · change stdSimplex.objEquiv s.base (collapse a b hle j) = stdSimplex.objEquiv s.base j
      rw [collapse_apply]
      split_ifs with hj
      · exact le_antisymm (hmono hj.1) ((hmono hj.2).trans_eq hab.symm)
      · rfl
    · refine s.over_congr (Quiver.Hom.unop_inj ?_) _ _
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
      change collapse a b hle (α.unop i) = α.unop i
      rw [collapse_apply]
      refine ite_eq_right fun hj => ?_
      have h3 : stdSimplex.objEquiv s.base (α.unop i) = Fin.last (n + 1) :=
        (back_iff (φ := s.base) (α := α.unop)).mp h₂ i
      have h4 := hmono hj.2
      rw [h3, ← hab] at h4
      exact ha (Fin.last_le_iff.mp h4)
  have h1 := h.map (collapse a b hle)
  rw [e] at h1
  exact h1.eq h

variable (cut x)

/-- The map to `K` from the join of a simplex `x` with its extensions, sending a simplex of the join
to the simplex of `K` which it represents. -/
def realizeJoin : extJoin cut x ⟶ K where
  app k := ↾fun s => (exists_represents (k := k.unop.len) s).choose
  naturality k l θ := by
    obtain ⟨⟨k⟩⟩ := k
    obtain ⟨⟨l⟩⟩ := l
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact (exists_represents (k := l) (PartialJoinSimplex.res s θ)).choose_spec.eq
      ((exists_represents (k := k) s).choose_spec.map θ.unop)

/-- A simplex of the join of `x` with its extensions represents its image under `realizeJoin cut x`.
-/
lemma represents_realizeJoin {k : ℕ} (s : (extJoin cut x) _⦋k⦌) :
    Represents s ((realizeJoin cut x).app _ s) := (exists_represents (k := k) s).choose_spec

end ExtensionJoin

end SSet
