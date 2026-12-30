/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.AdjointModel
public import Mathlib.Algebra.Lie.SerreConstruction

/-!
# The adjoint representation of the Serre Lie algebra `e₈`

The operators of `AdjointModel` satisfy the Serre relations, which defines a representation of
`LieAlgebra.e₈ ℂ` on the space `Ad`. The Chevalley generators generate the Lie algebra.
-/

@[expose] public section

open Module Set

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The Lie algebra `e₈` over `ℂ`, given by the Serre construction. -/
abbrev L := LieAlgebra.e₈ ℂ

/-- The Cartan matrix of type `E₈`. -/
abbrev C : Matrix (Fin 8) (Fin 8) ℤ := CartanMatrix.E 8

section Generators
open CartanMatrix

-- The projection from the free Lie algebra on the generators.
private noncomputable def freeProj : FreeLieAlgebra ℂ (Generators (Fin 8)) →ₗ⁅ℂ⁆ L :=
  (Relations.toIdeal ℂ C).mkQ

private theorem freeProj_surjective : Function.Surjective freeProj :=
  LieIdeal.surjective_mkQ (Relations.toIdeal ℂ C)

private theorem freeProj_eq_zero {x} : freeProj x = 0 ↔ x ∈ Relations.toIdeal ℂ C :=
  LieIdeal.mkQ_eq_zero (Relations.toIdeal ℂ C)

/-- The Chevalley generator `h i` of the Serre Lie algebra. -/
@[no_expose]
noncomputable def gH (i : Fin 8) : L := freeProj (FreeLieAlgebra.of ℂ (Generators.H i))

/-- The Chevalley generator `e i` of the Serre Lie algebra. -/
@[no_expose]
noncomputable def gE (i : Fin 8) : L := freeProj (FreeLieAlgebra.of ℂ (Generators.E i))

/-- The Chevalley generator `f i` of the Serre Lie algebra. -/
@[no_expose]
noncomputable def gF (i : Fin 8) : L := freeProj (FreeLieAlgebra.of ℂ (Generators.F i))

private theorem freeProj_rel {x : FreeLieAlgebra ℂ (Generators (Fin 8))}
    (hx : x ∈ Relations.toSet ℂ C) :
    freeProj x = 0 :=
  freeProj_eq_zero.2 (LieSubmodule.subset_lieSpan hx)

/-- The generators `h i` and `h j` commute. -/
theorem lie_gH_gH (i j : Fin 8) : ⁅gH i, gH j⁆ = 0 := by
  have := freeProj_rel (x := Relations.HH ℂ (i, j)) (by simp [Relations.toSet])
  simp only [Relations.HH, Function.uncurry, Function.comp] at this
  rwa [LieHom.map_lie] at this

/-- The bracket of `e i` and `f j` is `h i` if `i = j` and zero otherwise. -/
theorem lie_gE_gF (i j : Fin 8) : ⁅gE i, gF j⁆ = if i = j then gH i else 0 := by
  have := freeProj_rel (x := Relations.EF ℂ (i, j)) (by simp [Relations.toSet])
  simp only [Relations.EF, Function.uncurry, Function.comp] at this
  split_ifs at this ⊢ with h
  · rw [map_sub, LieHom.map_lie, sub_eq_zero] at this
    subst h
    exact this
  · rw [LieHom.map_lie] at this
    exact this

/-- The bracket of `h i` and `e j` is the Cartan matrix entry `C i j` times `e j`. -/
theorem lie_gH_gE (i j : Fin 8) : ⁅gH i, gE j⁆ = (C i j : ℂ) • gE j := by
  have := freeProj_rel (x := Relations.HE ℂ C (i, j)) (by simp [Relations.toSet])
  simp only [Relations.HE, Function.uncurry, Function.comp] at this
  rw [map_sub, LieHom.map_lie, sub_eq_zero, ← Int.cast_smul_eq_zsmul ℂ, map_smul] at this
  exact this

/-- The bracket of `h i` and `f j` is minus the Cartan matrix entry `C i j` times `f j`. -/
theorem lie_gH_gF (i j : Fin 8) : ⁅gH i, gF j⁆ = -((C i j : ℂ) • gF j) := by
  have := freeProj_rel (x := Relations.HF ℂ C (i, j)) (by simp [Relations.toSet])
  simp only [Relations.HF, Function.uncurry, Function.comp] at this
  rw [map_add, LieHom.map_lie, ← eq_neg_iff_add_eq_zero, ← Int.cast_smul_eq_zsmul ℂ,
    map_smul] at this
  exact this

/-- The generators `e i` and `f i` generate the Lie algebra `e₈`. -/
theorem gen_L : LieSubalgebra.lieSpan ℂ L (range gE ∪ range gF) = ⊤ := by
  set S := LieSubalgebra.lieSpan ℂ L (range gE ∪ range gF) with hS
  have hE : ∀ i, gE i ∈ S := fun i => LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hF : ∀ i, gF i ∈ S := fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)
  have hH : ∀ i, gH i ∈ S := fun i => by
    have := S.lie_mem (hE i) (hF i)
    rwa [lie_gE_gF, ite_eq_left rfl] at this
  let g : FreeLieAlgebra ℂ (Generators (Fin 8)) →ₗ⁅ℂ⁆ S := FreeLieAlgebra.lift ℂ fun
    | Generators.H i => ⟨gH i, hH i⟩
    | Generators.E i => ⟨gE i, hE i⟩
    | Generators.F i => ⟨gF i, hF i⟩
  have hg : S.incl.comp g = freeProj := by
    refine FreeLieAlgebra.hom_ext fun x => ?_
    rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
    cases x <;> rfl
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := freeProj_surjective x
  rw [← hg]
  exact (g y).2

/-- The simple roots. -/
def al (i : Fin 8) : Q := Pi.single i 1

/-- The simple roots are roots. -/
theorem isRoot_al (i : Fin 8) : IsRoot (al i) := by revert i; decide

/-- The pairings of the simple roots are the entries of the Cartan matrix. -/
theorem ip_al_al (i j : Fin 8) : ip (al i) (al j) = C i j := by
  fin_cases i <;> fin_cases j <;> decide

-- The action of the generators on the adjoint module.
private noncomputable def genAct : Generators (Fin 8) → Module.End ℂ Ad
  | Generators.H i => K (vec (al i))
  | Generators.E i => X (al i)
  | Generators.F i => -X (-al i)

-- The action of the free Lie algebra on the adjoint module.
private noncomputable def freeAct : FreeLieAlgebra ℂ (Generators (Fin 8)) →ₗ⁅ℂ⁆ Module.End ℂ Ad :=
  FreeLieAlgebra.lift ℂ genAct

private theorem brk (f g : Module.End ℂ Ad) : ⁅f, g⁆ = f ∘ₗ g - g ∘ₗ f := rfl

/-- For roots `a` and `b` pairing to `-1` the Lie bracket `⁅X a, X b⁆` is `eps a b • X (a + b)`. -/
theorem brk_X_X_add {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : ip a b = -1) :
    ⁅X a, X b⁆ = eps a b • X (a + b) := (brk _ _).trans (lie_X_X_add ha hb hab)

/-- For a root `a` the Lie bracket `⁅X a, X (-a)⁆` is `-K (vec a)`. -/
theorem brk_X_X_neg {a : Q} (ha : IsRoot a) : ⁅X a, X (-a)⁆ = - K (vec a) :=
  (brk _ _).trans (lie_X_X_neg ha)

/-- For roots `a` and `b` with nonnegative pairing the Lie bracket `⁅X a, X b⁆` is zero. -/
theorem brk_X_X_zero {a b : Q} (ha : IsRoot a) (hb : IsRoot b) (hab : 0 ≤ ip a b) :
    ⁅X a, X b⁆ = 0 := (brk _ _).trans (lie_X_X_zero ha hb hab)

/-- For a root `a` the Lie bracket `⁅K u, X a⁆` is `pr a u • X a`. -/
theorem brk_K_X (u : Fin 8 → ℂ) {a : Q} (ha : IsRoot a) : ⁅K u, X a⁆ = pr a u • X a :=
  (brk _ _).trans (lie_K_X u ha)

private theorem C_offdiag (i j : Fin 8) (h : i ≠ j) : C i j = 0 ∨ C i j = -1 := by
  revert h; fin_cases i <;> fin_cases j <;> decide

-- The Serre relation for two roots whose pairing is `0` or `-1`.
private theorem serre_X {a b : Q} (ha : IsRoot a) (hb : IsRoot b) {c : ℤ} (hc : ip a b = c)
    (h : c = 0 ∨ c = -1) :
    ((LieAlgebra.ad ℂ (Module.End ℂ Ad) (X a)) ^ (-c).toNat) ⁅X a, X b⁆ = 0 := by
  rcases h with h | h
  · rw [brk_X_X_zero ha hb (by omega), map_zero]
  · subst h
    have h1 : (-(-1 : ℤ)).toNat = 1 := rfl
    rw [h1, pow_one, LieAlgebra.ad_apply, brk_X_X_add ha hb hc, lie_smul,
      brk_X_X_zero ha ((isRoot_add ha hb).2 hc) (by rw [ip_add_right, ha.ip_self, hc]; norm_num),
      smul_zero]

private theorem ad_neg_pow (x y : Module.End ℂ Ad) (n : ℕ) :
    ((LieAlgebra.ad ℂ (Module.End ℂ Ad) (-x)) ^ n) y =
      (-1 : ℂ) ^ n • ((LieAlgebra.ad ℂ (Module.End ℂ Ad) x) ^ n) y := by
  have h : LieAlgebra.ad ℂ (Module.End ℂ Ad) (-x) =
      (-1 : ℂ) • LieAlgebra.ad ℂ (Module.End ℂ Ad) x := by rw [neg_smul, one_smul, map_neg]
  rw [h, smul_pow, LinearMap.smul_apply]

private theorem map_ad_pow (x y : FreeLieAlgebra ℂ (Generators (Fin 8))) (n : ℕ) :
    freeAct (((LieAlgebra.ad ℂ _ x) ^ n) y) =
      ((LieAlgebra.ad ℂ _ (freeAct x)) ^ n) (freeAct y) := by
  rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
  exact Function.Semiconj.iterate_right (fun z => LieHom.map_lie freeAct x z) n y

private theorem freeAct_of (x) : freeAct (FreeLieAlgebra.of ℂ x) = genAct x := by
  rw [freeAct, FreeLieAlgebra.lift_of_apply]

-- The operators on the adjoint module satisfy the Serre relations.
private theorem freeAct_rel {x : FreeLieAlgebra ℂ (Generators (Fin 8))}
    (hx : x ∈ Relations.toSet ℂ C) :
    freeAct x = 0 := by
  simp only [Relations.toSet, mem_union, mem_range] at hx
  rcases hx with ((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
    ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩
  · simp only [Relations.HH, Function.uncurry, Function.comp, LieHom.map_lie, freeAct_of, genAct]
    rw [brk, K_K, sub_self]
  · simp only [Relations.EF, Function.uncurry, Function.comp]
    split_ifs with h
    · subst h
      simp only [map_sub, LieHom.map_lie, freeAct_of, genAct]
      rw [lie_neg, brk_X_X_neg (isRoot_al i), neg_neg, sub_self]
    · simp only [LieHom.map_lie, freeAct_of, genAct]
      rw [lie_neg, brk_X_X_zero (isRoot_al i) (isRoot_al j).neg, neg_zero]
      rw [ip_neg_right, ip_al_al]
      rcases C_offdiag i j h with h | h <;> rw [h] <;> norm_num
  · simp only [Relations.HE, Function.uncurry, Function.comp, map_sub, LieHom.map_lie, freeAct_of,
      genAct, map_zsmul]
    rw [brk_K_X _ (isRoot_al j), pr_vec, ip_comm, ip_al_al, Int.cast_smul_eq_zsmul, sub_self]
  · simp only [Relations.HF, Function.uncurry, Function.comp, map_add, LieHom.map_lie, freeAct_of,
      genAct, map_zsmul]
    rw [lie_neg, brk_K_X _ (isRoot_al j).neg, pr_vec, ip_neg_left, ip_comm, ip_al_al, Int.cast_neg,
      neg_smul, Int.cast_smul_eq_zsmul, neg_neg, smul_neg, add_neg_cancel]
  · by_cases h : i = j
    · subst h
      simp only [Relations.adE, Function.uncurry, Function.comp, lie_self, map_zero]
    · simp only [Relations.adE, Function.uncurry, Function.comp]
      rw [map_ad_pow]
      simp only [LieHom.map_lie, freeAct_of, genAct]
      exact serre_X (isRoot_al i) (isRoot_al j) (ip_al_al i j) (C_offdiag i j h)
  · by_cases h : i = j
    · subst h
      simp only [Relations.adF, Function.uncurry, Function.comp, lie_self, map_zero]
    · simp only [Relations.adF, Function.uncurry, Function.comp]
      rw [map_ad_pow]
      simp only [LieHom.map_lie, freeAct_of, genAct]
      rw [ad_neg_pow, neg_lie, lie_neg, neg_neg, serre_X (isRoot_al i).neg (isRoot_al j).neg
        (by rw [ip_neg_left, ip_neg_right, neg_neg, ip_al_al]) (C_offdiag i j h), smul_zero]

private theorem toIdeal_le_ker : Relations.toIdeal ℂ C ≤ freeAct.ker := by
  rw [Relations.toIdeal, LieSubmodule.lieSpan_le]
  intro x hx
  exact LieHom.mem_ker.2 (freeAct_rel hx)

/-- The adjoint action of the Serre Lie algebra `e₈` on the space `Ad`. -/
@[no_expose]
noncomputable def act : L →ₗ⁅ℂ⁆ Module.End ℂ Ad where
  __ := (Relations.toIdeal ℂ C).toSubmodule.liftQ (freeAct : _ →ₗ[ℂ] Module.End ℂ Ad)
    (fun _ hx => LinearMap.mem_ker.2 (LieHom.mem_ker.1 (toIdeal_le_ker hx)))
  map_lie' := by
    intro x y
    obtain ⟨x, rfl⟩ := freeProj_surjective x
    obtain ⟨y, rfl⟩ := freeProj_surjective y
    rw [← LieHom.map_lie]
    exact LieHom.map_lie freeAct x y

/-- The generator `h i` acts by the Cartan operator of the simple root `i`. -/
theorem act_gH (i) : act (gH i) = K (vec (al i)) := freeAct_of _

/-- The generator `e i` acts by the root operator of the simple root `i`. -/
theorem act_gE (i) : act (gE i) = X (al i) := freeAct_of _

/-- The generator `f i` acts by minus the root operator of the negative simple root `i`. -/
theorem act_gF (i) : act (gF i) = -X (-al i) := freeAct_of _

end Generators

end MathlibExt.Algebra.Lie.E8TensorSquare
