/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney
public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.FrontLevelled

/-!
# Extensions of a simplex

The extensions of an `n`-simplex `x` of a simplicial set `K` over `Δ[1]` by vertices over one form a
simplicial set, whose `k`-simplices are simplices of `K` of dimension `n + 1 + k`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace SSet

open BasePullback Connection AlgebraicTopology.AlexanderWhitney

namespace OrdinalSum

/-- The simplicial operator from `[n]` to `[n + 1 + k]` onto the first `n + 1` vertices. -/
abbrev inl (n k : ℕ) : ⦋n⦌ ⟶ ⦋n + 1 + k⦌ :=
  frontInclusion n (k + 1) (n + 1 + k) (by omega)

/-- The simplicial operator from `[k]` to `[n + 1 + k]` onto the last `k + 1` vertices. -/
abbrev inr (n k : ℕ) : ⦋k⦌ ⟶ ⦋n + 1 + k⦌ :=
  backInclusion (n + 1) k (n + 1 + k) rfl

private lemma inr_apply {n k : ℕ} (b : Fin (k + 1)) :
    inr n k b = (Fin.natAdd (n + 1) b : Fin (n + 1 + (k + 1))) := Fin.ext (Nat.add_comm _ _)

/-- Every vertex of `[n + 1 + k]` is one of the first `n + 1` vertices or one of the last `k + 1`
vertices. -/
lemma sum_cases {n k : ℕ} (x : Fin (n + 1 + k + 1)) :
    (∃ a, x = inl n k a) ∨ ∃ b, x = inr n k b := by
  refine Fin.addCases (m := n + 1) (n := k + 1) (motive := fun x => (∃ a, x = inl n k a) ∨
    ∃ b, x = inr n k b) (fun a => .inl ⟨a, rfl⟩) (fun b => .inr ⟨b, (inr_apply b).symm⟩) x

/-- The first `n + 1` vertices of `[n + 1 + k]` are smaller than the last `k + 1` vertices. -/
lemma inl_lt_inr {n k : ℕ} (a : Fin (n + 1)) (b : Fin (k + 1)) : inl n k a < inr n k b := by
  change (a : ℕ) < b + (n + 1)
  omega

/-- The operator `inl n k` is injective. This is a corollary of `SimplexCategory.mono_iff_injective`
and `AlgebraicTopology.AlexanderWhitney.frontInclusion_mono`. -/
lemma inl_injective (n k : ℕ) : Function.Injective (inl n k) :=
  SimplexCategory.mono_iff_injective.mp (frontInclusion_mono n (k + 1) (n + 1 + k) (by omega))

private lemma sum_hom_ext {n k N : ℕ} {f g : ⦋n + 1 + k⦌ ⟶ ⦋N⦌} (h₁ : inl n k ≫ f = inl n k ≫ g)
    (h₂ : inr n k ≫ f = inr n k ≫ g) : f = g := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  rcases sum_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact congr($h₁ a)
  · exact congr($h₂ b)

/-- The function on the vertices of `[n + 1 + k]` with values `a` on the first `n + 1` vertices and
`b` on the last `k + 1` vertices. -/
def glueFun {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (x : Fin (n + 1 + k + 1)) : Fin (N + 1) :=
  Fin.append (m := n + 1) (n := k + 1) (α := Fin (N + 1)) (fun i => a i) (fun i => b i) x

private lemma glueFun_inl {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (i : Fin (n + 1)) :
    glueFun a b (inl n k i) = a i :=
  Fin.append_left (fun i : Fin (n + 1) => (a i : Fin (N + 1))) (fun i : Fin (k + 1) => b i) i

private lemma glueFun_inr {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (i : Fin (k + 1)) :
    glueFun a b (inr n k i) = b i := by
  rw [inr_apply]
  exact Fin.append_right (fun i : Fin (n + 1) => (a i : Fin (N + 1))) (fun i => b i) i

/-- The simplicial operator from `[n + 1 + k]` with values `a` on the first `n + 1` vertices and `b`
on the last `k + 1` vertices, if every value of `a` is at most every value of `b`. -/
def glue {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (h : ∀ i j, a i ≤ b j) :
    ⦋n + 1 + k⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom ⟨glueFun a b, by
      intro x y hxy
      rcases sum_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases sum_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [glueFun_inl, glueFun_inl]
        exact a.toOrderHom.monotone hxy
      · rw [glueFun_inl, glueFun_inr]
        exact h i j
      · exact absurd hxy (not_le.mpr (inl_lt_inr j i))
      · rw [glueFun_inr, glueFun_inr]
        exact b.toOrderHom.monotone (Nat.le_of_add_le_add_right hxy)⟩

/-- The operator `glue a b h` has the values of `a` on the first `n + 1` vertices. -/
lemma glue_inl {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (h) (i : Fin (n + 1)) :
    glue a b h (inl n k i) = a i := glueFun_inl a b i

/-- The operator `glue a b h` has the values of `b` on the last `k + 1` vertices. -/
lemma glue_inr {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (h) (i : Fin (k + 1)) :
    glue a b h (inr n k i) = b i := glueFun_inr a b i

/-- The composite of `inl n k` with `glue a b h` is `a`. -/
lemma inl_glue {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (h) : inl n k ≫ glue a b h = a :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => glue_inl a b h i))

private lemma inr_glue {n k N : ℕ} (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (h) : inr n k ≫ glue a b h = b :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => glue_inr a b h i))

/-- The simplicial operator from `[n + 1 + l]` to `[n + 1 + k]` which is the identity on the first
`n + 1` vertices and `θ` on the last ones. -/
def shift (n : ℕ) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) : ⦋n + 1 + l⦌ ⟶ ⦋n + 1 + k⦌ :=
  glue (inl n k) (θ ≫ inr n k) fun i j => (inl_lt_inr i (θ j)).le

private lemma inl_shift (n : ℕ) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    inl n l ≫ shift n θ = inl n k := inl_glue _ _ _

private lemma inr_shift (n : ℕ) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) : inr n l ≫ shift n θ = θ ≫ inr n k :=
  inr_glue _ _ _

/-- The operator `shift n θ` is the identity on the first `n + 1` vertices. -/
lemma shift_inl (n : ℕ) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (i) : shift n θ (inl n l i) = inl n k i :=
  glue_inl _ _ _ i

/-- The operator `shift n θ` is `θ` on the last `l + 1` vertices. -/
lemma shift_inr (n : ℕ) {k l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (i) : shift n θ (inr n l i) = inr n k (θ i) :=
  glue_inr _ _ _ i

/-- The composite of `shift n θ` with `glue a b h` is `glue a (θ ≫ b) h'`. -/
lemma shift_glue {n k l N : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (a : ⦋n⦌ ⟶ ⦋N⦌) (b : ⦋k⦌ ⟶ ⦋N⦌) (h) (h') :
    shift n θ ≫ glue a b h = glue a (θ ≫ b) h' := by
  refine sum_hom_ext ?_ ?_
  · rw [← Category.assoc, inl_shift, inl_glue, inl_glue]
  · rw [← Category.assoc, inr_shift, Category.assoc, inr_glue, inr_glue]

end OrdinalSum

open OrdinalSum

section Constant

variable {K : SSet.{u}}

/-- Vertices along which a simplex is constant have the same image in the nondegenerate simplex. -/
private lemma eq_of_constOn {n m : ℕ} {y : K _⦋n⦌} (s : ⦋n⦌ ⟶ ⦋m⦌) [Epi s] {y' : K _⦋m⦌}
    (hy' : y' ∈ K.nonDegenerate m) (e : y = K.map s.op y') {a b : Fin (n + 1)} (hab : a ≤ b)
    (h : ConstOn y a b) : s a = s b := by
  classical
  have hs := SimplexCategory.epi_iff_surjective.mp ‹Epi s›
  choose p hp using hs
  let q : Fin (m + 1) → Fin (n + 1) := fun x => if x = s b then b else p x
  have hq (x) : s (q x) = x := by
    change s (if x = s b then b else p x) = x
    split_ifs with hx
    exacts [hx.symm, hp x]
  let t : ⦋m⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom ⟨q, fun x x' hx => by
    by_contra! hlt
    have h1 : s (q x') ≤ s (q x) := s.toOrderHom.monotone hlt.le
    rw [hq, hq] at h1
    rw [le_antisymm hx h1] at hlt
    exact lt_irrefl _ hlt⟩
  have ht : t ≫ s = 𝟙 _ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hq))
  let u : ⦋m⦌ ⟶ ⦋m⦌ := t ≫ collapse a b hab ≫ s
  have hu : K.map u.op y' = y' := by
    have h1 : K.map (collapse a b hab).op y = y := h hab
    change K.map (t ≫ collapse a b hab ≫ s).op y' = y'
    rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, ← e, h1, e,
      ← Functor.map_comp_apply, ← op_comp, ht, op_id, Functor.map_id_apply]
  have := K.mono_of_nonDegenerate ⟨y', hy'⟩ u y' hu
  have hid : u = 𝟙 _ := SimplexCategory.eq_id_of_mono u
  have h2 : s (collapse a b hab (q (s b))) = s b := congr($hid (s b))
  have h3 : q (s b) = b := ite_eq_left rfl
  rw [h3, collapse_apply] at h2
  rwa [ite_eq_left ⟨hab, le_rfl⟩] at h2

/-- Let `y` be a simplex of a simplicial set. Two simplicial operators send `y` to the same simplex
if, at every vertex, their values agree or `y` is degenerate along the vertices between them. -/
lemma map_eq_of_constOn {n l : ℕ} (y : K _⦋n⦌) (γ γ' : ⦋l⦌ ⟶ ⦋n⦌)
    (h : ∀ i, γ i = γ' i ∨ ConstOn y (min (γ i) (γ' i)) (max (γ i) (γ' i))) :
    K.map γ.op y = K.map γ'.op y := by
  obtain ⟨m, s, hs, ⟨y', hy'⟩, e⟩ := K.exists_nonDegenerate y
  have h1 : γ ≫ s = γ' ≫ s := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change s (γ i) = s (γ' i)
    rcases h i with h | h
    · rw [h]
    · have h2 := eq_of_constOn s hy' e min_le_max h
      rcases le_total (γ i) (γ' i) with h3 | h3
      · rwa [min_eq_left h3, max_eq_right h3] at h2
      · rw [min_eq_right h3, max_eq_left h3] at h2
        exact h2.symm
  rw [e, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h1]

end Constant

/-- For a map `cut : K ⟶ Δ[1]` and an `n`-simplex `x` of `K`, the simplicial set of the extensions
of `x` by vertices over one. Its `k`-simplices are the simplices of `K` of dimension `n + 1 + k`
whose first `n + 1` vertices span `x` and whose last `k + 1` vertices lie over one. -/
def extensions {K : SSet.{u}} (cut : K ⟶ Δ[1]) {n : ℕ} (x : K _⦋n⦌) : SSet.{u} where
  obj k := {z : K _⦋n + 1 + k.unop.len⦌ // K.map (inl n k.unop.len).op z = x ∧
    ∀ j, vert cut z (inr n k.unop.len j) = 1}
  map {k l} θ := ↾fun z => ⟨K.map (shift n θ.unop).op z.1, by
    rw [← Functor.map_comp_apply, ← op_comp, inl_shift]; exact z.2.1, fun j => by
    rw [vert_map, shift_inr]; exact z.2.2 _⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    have h : shift n (𝟙 k).unop = 𝟙 _ := sum_hom_ext (by rw [inl_shift, Category.comp_id])
      (by rw [inr_shift, Category.comp_id]; exact Category.id_comp _)
    change K.map (shift n (𝟙 k).unop).op z.1 = z.1
    rw [h, op_id, Functor.map_id_apply]
  map_comp {k l m} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    have h : shift n (θ ≫ θ').unop = shift n θ'.unop ≫ shift n θ.unop := by
      refine sum_hom_ext ?_ ?_
      · rw [inl_shift, ← Category.assoc, inl_shift, inl_shift]
      · rw [inr_shift, ← Category.assoc, inr_shift, Category.assoc, inr_shift]
        exact Category.assoc _ _ _
    change K.map (shift n (θ ≫ θ').unop).op z.1 = K.map _ (K.map _ z.1)
    rw [h, op_comp, Functor.map_comp_apply]

end SSet
