/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic.Abel
import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat

/-!
# The bar counit on an unbounded bar resolution

Let `C` be preadditive with countable coproducts and, for the cone
comparison, binary biproducts. For an additive endofunctor `G` preserving
countable coproducts and a transformation `ε : G ⟶ 𝟭 C`, the augmented bar
total in degree `i` is the direct sum of `G^n X^(i+n)` for `n ≥ 0`. Its
length-zero term is the augmentation target. The differential on a nonempty
word is the first face minus the differential on the remaining word. This
includes the sign on the internal differential.

For the bar on the bar, suppose the two counit maps `G² ⟶ G` have a common
natural section. Right-end insertion contracts each associated graded piece
for the filtration by inner length. The error lowers that length, so the
inverse of one minus the error is a finite sum on each bidegree. This proves
that the second augmentation remains a quasi-isomorphism under any additive
functor to an abelian category. For extension and restriction of scalars, the
section inserts the unit between the free factor and its coefficient.
-/

@[expose] public noncomputable section

namespace CategoryTheory.BarTotal

open Limits Preadditive

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] (G : C ⥤ C) (X : CochainComplex C ℤ)

/-- Length `n` of the augmented total in degree `i`, with `n` successive applications of `G`. -/
abbrev word : ℕ → ℤ → C :=
  Nat.rec X.X fun _ W i => G.obj (W (i + 1))

variable [HasColimitsOfShape (Discrete ℕ) C]

/-- Direct sum of all lengths of the augmented bar in degree `i`. -/
abbrev total (i : ℤ) : C := ∐ fun n => word G X n i

/-- Inclusion of one length in the direct sum. -/
def inc (i : ℤ) (n : ℕ) : word G X n i ⟶ total G X i :=
  Sigma.ι (fun m => word G X m i) n

variable [hG : PreservesColimitsOfShape (Discrete ℕ) G]

/-- Prepend a layer of `G` to the words in the total one degree higher. -/
def cons (i : ℤ) : G.obj (total G X (i + 1)) ⟶ total G X i :=
  Cofan.IsColimit.desc
    (isColimitOfHasCoproductOfPreservesColimit G (fun n => word G X n (i + 1)))
    (fun n => inc G X i (n + 1))

/-- On a summand, `cons` is its successor inclusion by `Cofan.IsColimit.fac`. -/
@[reassoc]
lemma inc_cons (i : ℤ) (n : ℕ) :
    G.map (inc G X (i + 1) n) ≫ cons G X i = inc G X i (n + 1) :=
  Cofan.IsColimit.fac (isColimitOfHasCoproductOfPreservesColimit G
    (fun n => word G X n (i + 1))) (fun m => inc G X i (m + 1)) n


/-- Projection onto the empty word. -/
def first (i : ℤ) : total G X i ⟶ X.X i :=
  Sigma.desc (f := fun n => word G X n i) (fun n => match n with
    | 0 => 𝟙 _
    | _ + 1 => 0)

/-- Projection onto nonempty words, retaining their outer layer. -/
def rest (i : ℤ) : total G X i ⟶ G.obj (total G X (i + 1)) :=
  Sigma.desc (f := fun n => word G X n i) (fun n => match n with
    | 0 => 0
    | n + 1 => G.map (inc G X (i + 1) n))

omit hG in
/-- Empty words project identically by `Sigma.ι_comp_desc`. -/
@[reassoc (attr := simp)]
lemma inc_first (i : ℤ) : inc G X i 0 ≫ first G X i = 𝟙 (X.X i) := by
  unfold inc first
  rw [Sigma.ι_comp_desc]
  rfl

omit hG in
/-- Empty words have no nonempty component by `Sigma.ι_comp_desc`. -/
@[reassoc (attr := simp)]
lemma inc_rest (i : ℤ) : inc G X i 0 ≫ rest G X i = 0 := by
  unfold inc rest
  rw [Sigma.ι_comp_desc]

/-- Prepending a layer gives zero empty component by `Sigma.ι_comp_desc`. -/
@[reassoc (attr := simp)]
lemma cons_first (i : ℤ) : cons G X i ≫ first G X i = 0 := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G
    (fun n => word G X n (i + 1)))
  intro n
  change G.map (inc G X (i + 1) n) ≫ _ = _
  rw [inc_cons_assoc]
  unfold inc first
  rw [Sigma.ι_comp_desc]
  simp

/-- Projection recovers the prepended word by `Sigma.ι_comp_desc`. -/
@[reassoc (attr := simp)]
lemma cons_rest (i : ℤ) : cons G X i ≫ rest G X i = 𝟙 _ := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G
    (fun n => word G X n (i + 1)))
  intro n
  change G.map (inc G X (i + 1) n) ≫ _ = G.map (inc G X (i + 1) n) ≫ _
  rw [inc_cons_assoc]
  unfold inc rest
  rw [Sigma.ι_comp_desc]
  rw [Category.comp_id]
  rfl

/-- The total splits into the empty and nonempty words. -/
lemma decompose (i : ℤ) :
    first G X i ≫ inc G X i 0 + rest G X i ≫ cons G X i = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  change inc G X i n ≫ _ = inc G X i n ≫ _
  cases n with
  | zero => simp
  | succ n => rw [← inc_cons]; simp

variable {G} (ε : G ⟶ 𝟭 C)

/-- Differential restricted to one length, defined before descending to the sum. -/
def part : ∀ (n : ℕ) (i : ℤ), word G X n i ⟶ total G X (i + 1)
  | 0, i => X.d i (i + 1) ≫ inc G X (i + 1) 0
  | n + 1, i => ε.app _ ≫ inc G X (i + 1) n - G.map (part n (i + 1)) ≫ cons G X (i + 1)

/-- Augmented bar differential, recursively alternating the counit faces and ending
with the signed coefficient differential. -/
def d (i : ℤ) : total G X i ⟶ total G X (i + 1) :=
  Sigma.desc fun n => part X ε n i

/-- On empty words the coefficient differential acts without sign by `Sigma.ι_comp_desc`. -/
@[reassoc]
lemma inc_d (i : ℤ) :
    inc G X i 0 ≫ d X ε i = X.d i (i + 1) ≫ inc G X (i + 1) 0 := by
  unfold d inc
  rw [Sigma.ι_comp_desc, part]
  rfl

/-- The first face has positive sign. All terms acting on the tail change sign. -/
@[reassoc]
lemma cons_d (i : ℤ) : cons G X i ≫ d X ε i =
    ε.app _ - G.map (d X ε (i + 1)) ≫ cons G X (i + 1) := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G
    (fun n => word G X n (i + 1)))
  intro n
  change G.map (inc G X (i + 1) n) ≫ _ = G.map (inc G X (i + 1) n) ≫ _
  rw [inc_cons_assoc, comp_sub, ε.naturality, ← G.map_comp_assoc]
  unfold inc d
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, part]
  rfl

variable [G.Additive]

/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. For `ε : G ⟶ 𝟭 C`, the composite of consecutive augmented bar differentials is zero. -/
@[reassoc (attr := simp)]
lemma d_d (i : ℤ) : d X ε i ≫ d X ε (i + 1) = 0 := by
  apply Sigma.hom_ext
  intro n
  change inc G X i n ≫ _ = _
  rw [comp_zero]
  induction n generalizing i with
  | zero => rw [inc_d_assoc, inc_d, X.d_comp_d_assoc, zero_comp]
  | succ n ih =>
    rw [← inc_cons, Category.assoc, cons_d_assoc, sub_comp, Category.assoc, cons_d,
      comp_sub (G.map (d X ε (i + 1))), ε.naturality, Functor.id_map, sub_sub_cancel,
      ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, ih, G.map_zero, zero_comp]

/-- The differential on the unaugmented total `G (total i)`. The subtracted
face removes the outer layer only on words with a nonempty tail. -/
def barD (i : ℤ) : G.obj (total G X i) ⟶ G.obj (total G X (i + 1)) :=
  G.map (d X ε i) - ε.app (total G X i) ≫ rest G X i

omit [G.Additive] in
/-- Projecting the augmented differential onto nonempty words gives the
negative of the shifted bar differential after projection. -/
@[reassoc]
lemma d_rest (i : ℤ) : d X ε i ≫ rest G X (i + 1) =
    -(rest G X i ≫ barD X ε (i + 1)) := by
  rw [← Category.id_comp (d X ε i), ← decompose G X i]
  simp only [add_comp, Category.assoc, inc_d, cons_d, sub_comp, inc_rest, comp_zero,
    cons_rest, Category.comp_id, zero_add, barD, comp_sub, neg_sub]

/-- The comparison from the unaugmented total to its coefficient complex. -/
def aug (i : ℤ) : G.obj (total G X i) ⟶ X.X i := ε.app _ ≫ first G X i

omit [G.Additive] in
/-- The empty component of the differential consists of the internal
differential and the augmentation. -/
lemma d_first (i : ℤ) : d X ε i ≫ first G X (i + 1) =
    first G X i ≫ X.d i (i + 1) + rest G X i ≫ aug X ε (i + 1) := by
  rw [← Category.id_comp (d X ε i), ← decompose G X i]
  simp only [add_comp, Category.assoc, inc_d, cons_d, sub_comp, inc_first, cons_first,
    comp_zero, sub_zero, aug]
  rw [Category.comp_id]

/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. For `ε : G ⟶ 𝟭 C`, the composite of consecutive unaugmented bar differentials is zero. -/
@[reassoc (attr := simp)]
lemma barD_barD (i : ℤ) : barD X ε i ≫ barD X ε (i + 1) = 0 := by
  rw [barD, sub_comp, Category.assoc, ← neg_neg (rest G X i ≫ barD X ε (i + 1))]
  rw [← d_rest, barD, comp_sub, ← G.map_comp, d_d, G.map_zero,
    ε.naturality_assoc, Functor.id_map, comp_neg]
  abel

omit [G.Additive] in
/-- The augmentation intertwines the differentials. -/
@[reassoc]
lemma barD_aug (i : ℤ) : barD X ε i ≫ aug X ε (i + 1) = aug X ε i ≫ X.d i (i + 1) := by
  rw [barD, sub_comp, Category.assoc, aug, ε.naturality_assoc, Functor.id_map,
    d_first, comp_add, aug, aug, Category.assoc, add_sub_cancel_right]

/-- Unaugmented direct-sum bar complex with term
`G (∐ n, G^n X^(i+n))` in degree `i`. -/
abbrev bar : CochainComplex C ℤ :=
  CochainComplex.of _ (barD X ε) (barD_barD X ε)

/-- The bar augmentation as a cochain map. -/
def augmentation : bar X ε ⟶ X :=
  CochainComplex.ofHom (fun i => aug X ε i) (fun i => by
    change _ = CochainComplex.of.d (fun j => G.obj (total G X j)) (barD X ε) i (i + 1) ≫ _
    rw [CochainComplex.of_d, barD_aug])

section RightEnd

variable (σ : ∀ i, X.X i ⟶ G.obj (X.X i))

/-- Signed insertion at the right end of a length-`n` augmented word.
Each additional outer layer reverses the sign. -/
def insertion : ∀ n (i : ℤ), word G X n (i + 1) ⟶ total G X i
  | 0, i => σ (i + 1) ≫ G.map (inc G X (i + 1) 0) ≫ cons G X i
  | n + 1, i => -(G.map (insertion n (i + 1)) ≫ cons G X i)

/-- Right-end insertion on the sum, with the positive sign at the augmentation target. -/
def insert (i : ℤ) : total G X (i + 1) ⟶ total G X i :=
  Sigma.desc fun n => insertion X σ n i

omit [G.Additive] in
/-- On the empty word insertion uses the chosen map `σ`, by `Sigma.ι_comp_desc`. -/
@[reassoc]
lemma inc_insert (i : ℤ) : inc G X (i + 1) 0 ≫ insert X σ i =
    σ (i + 1) ≫ G.map (inc G X (i + 1) 0) ≫ cons G X i := by
  unfold inc insert
  rw [Sigma.ι_comp_desc, insertion]
  rfl

omit [G.Additive] in
/-- Insertion after prepending a layer moves inside that layer and changes sign. -/
@[reassoc]
lemma cons_insert (i : ℤ) : cons G X (i + 1) ≫ insert X σ i =
    -(G.map (insert X σ (i + 1)) ≫ cons G X i) := by
  apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit G
    (fun n => word G X n (i + 1 + 1)))
  intro n
  change G.map (inc G X (i + 1 + 1) n) ≫ _ = G.map (inc G X (i + 1 + 1) n) ≫ _
  rw [inc_cons_assoc, comp_neg, ← G.map_comp_assoc]
  unfold inc insert
  rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc, insertion]

/-- The error in the contracting homotopy equation in degree `i + 1`. -/
def defect (i : ℤ) : total G X (i + 1) ⟶ total G X (i + 1) :=
  𝟙 (total G X (i + 1)) - (insert X σ i ≫ d X ε i + d X ε (i + 1) ≫ insert X σ (i + 1))

omit [G.Additive] in
/-- A section of the counit leaves only the commutator with the internal
differential on the empty column. -/
lemma inc_defect (hσ : ∀ j, σ j ≫ ε.app (X.X j) = 𝟙 _) (i : ℤ) :
    inc G X (i + 1) 0 ≫ defect X ε σ i =
      (σ (i + 1) ≫ G.map (X.d (i + 1) (i + 1 + 1)) -
        X.d (i + 1) (i + 1 + 1) ≫ σ (i + 1 + 1)) ≫
          G.map (inc G X (i + 1 + 1) 0) ≫ cons G X (i + 1) := by
  rw [defect, comp_sub, Category.comp_id, comp_add, inc_insert_assoc, inc_d_assoc,
    cons_d, comp_sub (G.map _), ε.naturality, Functor.id_map, ← G.map_comp_assoc,
    inc_d, G.map_comp, comp_sub, ← Category.assoc, hσ, inc_insert,
    sub_comp]
  erw [Category.id_comp]
  simp only [Category.assoc]
  abel

/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. For `ε : G ⟶ 𝟭 C` and degreewise maps `σ i : X.X i ⟶ G.obj (X.X i)`, prepending a layer
then applying the insertion defect equals applying `G` to the defect one degree higher and
then prepending the layer. -/
lemma cons_defect (i : ℤ) : cons G X (i + 1) ≫ defect X ε σ i =
    G.map (defect X ε σ (i + 1)) ≫ cons G X (i + 1) := by
  rw [defect, comp_sub, Category.comp_id, comp_add, cons_insert_assoc, cons_d_assoc,
    neg_comp, Category.assoc, cons_d, comp_sub (G.map _), ε.naturality, Functor.id_map,
    sub_comp, Category.assoc, cons_insert, comp_neg]
  simp only [defect, Functor.map_sub, Functor.map_id, Functor.map_add, Functor.map_comp,
    sub_comp, add_comp, Category.id_comp, Category.assoc]
  rw [neg_sub, sub_neg_eq_add, ← add_assoc, sub_add_cancel]

end RightEnd

section Double

/-- Component of the double total with inner length `m` and augmented outer length `n`.
The inner term includes the free layer before the `m` inner letters. -/
abbrev block (G : C ⥤ C) (X : CochainComplex C ℤ) (m : ℕ) : ℕ → ℤ → C :=
  Nat.rec (fun i => G.obj (word G X m i)) (fun _ W i => G.obj (W (i + 1)))

/-- Inclusion of the length-`m` inner term in outer word `n`. -/
def inner (m : ℕ) : ∀ n i, block G X m n i ⟶ word G (bar X ε) n i
  | 0, i => G.map (inc G X i m)
  | n + 1, i => G.map (inner m n (i + 1))

/-- Inclusion of a bidegree in the augmented total on the unaugmented bar. -/
def cell (m n : ℕ) (i : ℤ) : block G X m n i ⟶ total G (bar X ε) i :=
  inner X ε m n i ≫ inc G (bar X ε) i n

/-- Prepending an outer layer to a bidegree increases only its outer length. -/
lemma cell_succ (m n : ℕ) (i : ℤ) :
    cell X ε m (n + 1) i = G.map (cell X ε m n (i + 1)) ≫ cons G (bar X ε) i := by
  unfold cell
  rw [inner, G.map_comp, Category.assoc, inc_cons]

variable (δ : G ⟶ G ⋙ G)

/-- Apply the natural transformation `δ` to the leftmost layer of the inner bar. -/
def sectionAt (i : ℤ) : (bar X ε).X i ⟶ G.obj ((bar X ε).X i) := δ.app (total G X i)

/-- Defect of right-end insertion on the double bar, measured in degree `i + 1`. -/
def error (i : ℤ) := defect (bar X ε) ε (sectionAt X ε δ) i

/-- The error made when moving a right-end insertion through a single
multiplication, on two consecutive free layers. -/
def correction (V : C) : G.obj (G.obj V) ⟶ G.obj (G.obj V) :=
  ε.app (G.obj V) ≫ (show G.obj V ⟶ G.obj (G.obj V) from δ.app V) - 𝟙 (G.obj (G.obj V))

omit hG [G.Additive] [HasColimitsOfShape (Discrete ℕ) C] in
private lemma correction_natural {V W : C} (f : V ⟶ W) :
    G.map (G.map f) ≫ correction ε δ W = correction ε δ V ≫ G.map (G.map f) := by
  unfold correction
  rw [comp_sub, sub_comp, Category.comp_id, Category.id_comp, ε.naturality_assoc,
    Functor.id_map, δ.naturality, Functor.comp_map, Category.assoc]

variable (h₁ : ∀ V, δ.app V ≫ ε.app (G.obj V) = 𝟙 _)
  (h₂ : ∀ V, δ.app V ≫ G.map (ε.app V) = 𝟙 _)

include h₂ in
private lemma commute (i : ℤ) :
    sectionAt X ε δ i ≫ G.map ((bar X ε).d i (i + 1)) -
      (bar X ε).d i (i + 1) ≫ sectionAt X ε δ (i + 1) =
    G.map (rest G X i) ≫ correction ε δ (total G X (i + 1)) := by
  have hd : (bar X ε).d i (i + 1) = barD X ε i :=
    CochainComplex.of_d _ (barD X ε) _
  rw [hd]
  unfold sectionAt
  rw [barD, G.map_sub, comp_sub, sub_comp, δ.naturality, Functor.comp_map, G.map_comp,
    ← Category.assoc (δ.app _) (G.map (ε.app _)), h₂, Category.id_comp,
    correction, comp_sub, Category.comp_id, ε.naturality_assoc, Functor.id_map, Category.assoc]
  rw [sub_sub_eq_add_sub, sub_add_eq_add_sub, sub_right_comm, add_sub_cancel_left]

include h₁ h₂ in
private lemma empty_error (i : ℤ) :
    inc G (bar X ε) (i + 1) 0 ≫ error X ε δ i =
      G.map (rest G X (i + 1)) ≫ correction ε δ (total G X (i + 1 + 1)) ≫
        G.map (inc G (bar X ε) (i + 1 + 1) 0) ≫ cons G (bar X ε) (i + 1) := by
  rw [error, inc_defect _ _ _ (fun j => h₁ (total G X j)), commute X ε δ h₂,
    Category.assoc]

include h₁ h₂ in
/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. If `δ` is a common natural section of both counit maps from `G²` to `G`, the right-end
homotopy error vanishes on inner length zero for every outer length and degree. -/
lemma zero_error (n : ℕ) (i : ℤ) : cell X ε 0 n (i + 1) ≫ error X ε δ i = 0 := by
  induction n generalizing i with
  | zero =>
    rw [cell, inner, Category.assoc, empty_error X ε δ h₁ h₂,
      ← G.map_comp_assoc, inc_rest, G.map_zero, zero_comp]
  | succ n ih =>
    rw [cell_succ, Category.assoc, error, cons_defect, ← G.map_comp_assoc]
    change G.map (cell X ε 0 n _ ≫ error X ε δ (i + 1)) ≫ _ = _
    rw [ih, G.map_zero, zero_comp]

include h₁ h₂ in
/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. Suppose `δ` is a common natural section of both counit maps from `G²` to `G`. In degree
`i + 1` there is a morphism from block `(m + 1, n)` to block `(m, n + 1)` whose composite with
the latter inclusion equals the former inclusion followed by the right-end homotopy error. -/
lemma lower_error (m n : ℕ) (i : ℤ) :
    ∃ a : block G X (m + 1) n (i + 1) ⟶ block G X m (n + 1) (i + 1),
      cell X ε (m + 1) n (i + 1) ≫ error X ε δ i = a ≫ cell X ε m (n + 1) (i + 1) := by
  induction n generalizing i with
  | zero =>
    refine ⟨correction ε δ (word G X m (i + 1 + 1)), ?_⟩
    rw [cell_succ, cell, inner, Category.assoc, empty_error X ε δ h₁ h₂,
      ← inc_cons, ← G.map_comp_assoc, Category.assoc, cons_rest, Category.comp_id,
      ← Category.assoc, correction_natural, cell, inner, G.map_comp, Category.assoc,
      Category.assoc]
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (i + 1)
    refine ⟨G.map a, ?_⟩
    rw [cell_succ, Category.assoc, error, cons_defect, ← G.map_comp_assoc]
    change G.map (cell X ε (m + 1) n _ ≫ error X ε δ (i + 1)) ≫ _ = _
    rw [ha, G.map_comp, Category.assoc, cell_succ X ε m (n + 1)]

/-- Each outer word on the bar complex is a coproduct over inner length,
by `isColimitOfHasCoproductOfPreservesColimit` and
`isColimitCofanMkObjOfIsColimit` for successive layers. -/
def innerSum : ∀ (n : ℕ) (i : ℤ),
    IsColimit (Cofan.mk (word G (bar X ε) n i) (fun m => inner X ε m n i) :
      Cofan (fun m => block G X m n i))
  | 0, i => isColimitOfHasCoproductOfPreservesColimit G (fun m => word G X m i)
  | n + 1, i => isColimitCofanMkObjOfIsColimit G (fun m => block G X m n (i + 1))
      (fun m => inner X ε m n (i + 1)) (innerSum n (i + 1))

/-- Maps out of the double total are determined on bidegrees by
`Sigma.hom_ext` and `Cofan.IsColimit.hom_ext`. -/
lemma cell_ext (i : ℤ) {Z : C} {f g : total G (bar X ε) i ⟶ Z}
    (h : ∀ m n, cell X ε m n i ≫ f = cell X ε m n i ≫ g) : f = g := by
  apply Sigma.hom_ext
  intro n
  apply Cofan.IsColimit.hom_ext (innerSum X ε n i)
  intro m
  have hm := h m n
  rw [cell, Category.assoc, Category.assoc] at hm
  exact hm

/-- Descend a family of maps defined on the bidegrees of the double total. -/
def cellDesc (i : ℤ) {Z : C} (f : ∀ m n, block G X m n i ⟶ Z) :
    total G (bar X ε) i ⟶ Z :=
  Sigma.desc fun n => Cofan.IsColimit.desc (innerSum X ε n i) (fun m => f m n)

/-- Evaluation of a map defined by `cellDesc` uses `Sigma.ι_comp_desc`
and `Cofan.IsColimit.fac`. -/
lemma cell_desc (i : ℤ) {Z : C} (f : ∀ m n, block G X m n i ⟶ Z) (m n : ℕ) :
    cell X ε m n i ≫ cellDesc X ε i f = f m n := by
  unfold cell inc cellDesc
  rw [Category.assoc, Sigma.ι_comp_desc]
  exact Cofan.IsColimit.fac (innerSum X ε n i) (fun r => f r n) m

include h₁ h₂ in
/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. If `δ` is a common natural section of both counit maps from `G²` to `G`, the identity
minus the right-end homotopy error on the double total is invertible in every degree. -/
theorem isIso_one_sub_error (i : ℤ) :
    IsIso (𝟙 (total G (bar X ε) (i + 1)) - error X ε δ i) := by
  let step (m n : ℕ) := (lower_error X ε δ h₁ h₂ m n i).choose
  have lower (m n : ℕ) : cell X ε (m + 1) n (i + 1) ≫ error X ε δ i =
      step m n ≫ cell X ε m (n + 1) (i + 1) :=
    (lower_error X ε δ h₁ h₂ m n i).choose_spec
  let v : ∀ m n, block G X m n (i + 1) ⟶ total G (bar X ε) (i + 1) :=
    Nat.rec (motive := fun m => ∀ n, block G X m n (i + 1) ⟶ total G (bar X ε) (i + 1))
      (fun n => cell X ε 0 n (i + 1))
      (fun m prev n => cell X ε (m + 1) n (i + 1) + step m n ≫ prev (n + 1))
  have recStep (m n : ℕ) : v (m + 1) n =
      cell X ε (m + 1) n (i + 1) + step m n ≫ v m (n + 1) := rfl
  let u := 𝟙 (total G (bar X ε) (i + 1)) - error X ε δ i
  have base (n : ℕ) : cell X ε 0 n (i + 1) ≫ u = cell X ε 0 n (i + 1) := by
    unfold u
    rw [comp_sub, Category.comp_id, zero_error X ε δ h₁ h₂, sub_zero]
  have succ (m n : ℕ) : cell X ε (m + 1) n (i + 1) ≫ u =
      cell X ε (m + 1) n (i + 1) - step m n ≫ cell X ε m (n + 1) (i + 1) := by
    unfold u
    rw [comp_sub, Category.comp_id, lower]
  change IsIso u
  refine ⟨cellDesc X ε (i + 1) v, ?_, ?_⟩
  · apply cell_ext
    intro m n
    rw [← Category.assoc, Category.comp_id]
    cases m with
    | zero => rw [base, cell_desc]; rfl
    | succ m =>
      rw [succ, sub_comp, Category.assoc, cell_desc, cell_desc, recStep, add_sub_cancel_right]
  · apply cell_ext
    intro m n
    rw [← Category.assoc, cell_desc, Category.comp_id]
    induction m generalizing n with
    | zero => exact base n
    | succ m ih =>
      rw [recStep, add_comp, Category.assoc, ih, succ, sub_add_cancel]

end Double

section Cone

/-- The augmented direct sum with its signed differential. -/
abbrev augmented : CochainComplex C ℤ := CochainComplex.of _ (d X ε) (d_d X ε)

variable [HasBinaryBiproducts C]

open CochainComplex

/-- The empty word and the remaining words identify the augmented total in
degree `i` with the two terms of the cone on the augmentation. -/
def coneComponent (i : ℤ) :
    total G X i ≅ (mappingCone (augmentation X ε)).X i where
  hom := rest G X i ≫ (mappingCone.inl (augmentation X ε)).v (i + 1) i (by simp) +
    first G X i ≫ (mappingCone.inr (augmentation X ε)).f i
  inv := (mappingCone.fst (augmentation X ε)).1.v i (i + 1) rfl ≫ cons G X i +
    (mappingCone.snd (augmentation X ε)).v i i (add_zero i) ≫ inc G X i 0
  hom_inv_id := by
    simp only [add_comp, comp_add, Category.assoc, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, mappingCone.inr_f_fst_v_assoc,
      mappingCone.inr_f_snd_v_assoc, zero_comp, comp_zero, add_zero, zero_add]
    rw [add_comm, decompose]
  inv_hom_id := by
    simp only [add_comp, comp_add, Category.assoc, cons_rest_assoc, inc_first_assoc,
      inc_rest_assoc, cons_first_assoc, zero_comp, comp_zero, add_zero, zero_add]
    erw [Category.id_comp]
    exact mappingCone.id_X (augmentation X ε) i (i + 1) rfl

/-- The augmented total is the cochain mapping cone of the augmentation,
with empty words in the target summand. -/
def coneIso : augmented X ε ≅ mappingCone (augmentation X ε) :=
  HomologicalComplex.Hom.isoOfComponents (coneComponent X ε) (by
    intro i j h
    obtain rfl : i + 1 = j := h
    have hd : (augmented X ε).d i (i + 1) = d X ε i := CochainComplex.of_d _ _ _
    have hb : (bar X ε).d (i + 1) (i + 1 + 1) = barD X ε (i + 1) :=
      CochainComplex.of_d _ (barD X ε) _
    rw [hd]
    dsimp only [coneComponent]
    rw [add_comp, Category.assoc, mappingCone.inl_v_d _ _ _ (i + 1 + 1) _ (by simp),
      hb, Category.assoc, mappingCone.inr_f_d, comp_add,
      ← Category.assoc (d X ε i), d_rest, ← Category.assoc (d X ε i), d_first]
    simp only [augmentation, CochainComplex.ofHom, neg_comp, add_comp, Category.assoc]
    erw [comp_sub]
    abel)

end Cone

section Cycles

variable {D : Type*} [Category* D] [Preadditive D] (H : C ⥤ D) [H.Additive]
  (δ : G ⟶ G ⋙ G) (h₁ : ∀ V, δ.app V ≫ ε.app (G.obj V) = 𝟙 _)
  (h₂ : ∀ V, δ.app V ≫ G.map (ε.app V) = 𝟙 _)

omit [G.Additive] in
/-- Let `C` be preadditive with countable coproducts, `G` an endofunctor preserving them, and
`H` an additive functor to a preadditive category. For any degreewise insertion maps `σ`,
subtracting the boundary of the right-end insertion from a cycle after applying `H` gives
the composite of that cycle with the image of the defect under `H`. -/
lemma cycleStep (σ : ∀ i, X.X i ⟶ G.obj (X.X i)) (i : ℤ) {A : D}
    (z : A ⟶ H.obj (total G X (i + 1))) (hz : z ≫ H.map (d X ε (i + 1)) = 0) :
    z - (z ≫ H.map (insert X σ i)) ≫ H.map (d X ε i) = z ≫ H.map (defect X ε σ i) := by
  simp only [defect, H.map_sub, H.map_id, H.map_add, H.map_comp, comp_sub,
    Category.comp_id, comp_add, Category.assoc]
  rw [← Category.assoc z (H.map (d X ε (i + 1))), hz, zero_comp, add_zero]

include h₁ h₂ in
/-- Let `C` be preadditive with countable coproducts and `G` an additive endofunctor preserving
them. Suppose `δ` is a common natural section of both counit maps from `G²` to `G`. After any
additive functor `H` to a preadditive category, each generalized cycle `z` from `A` in degree
`i + 1` of the augmented second bar has a lift `w` from `A` in degree `i` whose composite with
the image of the differential under `H` is `z`. -/
theorem liftCycle (i : ℤ) {A : D}
    (z : A ⟶ H.obj (total G (bar X ε) (i + 1)))
    (hz : z ≫ H.map (d (bar X ε) ε (i + 1)) = 0) :
    ∃ w : A ⟶ H.obj (total G (bar X ε) i), w ≫ H.map (d (bar X ε) ε i) = z := by
  let Y := bar X ε
  let s := insert Y (sectionAt X ε δ)
  let u (j : ℤ) := 𝟙 (total G Y (j + 1)) - error X ε δ j
  have hu (j : ℤ) : u j = s j ≫ d Y ε j + d Y ε (j + 1) ≫ s (j + 1) := by
    unfold u error defect
    rw [sub_sub_cancel]
  have (j : ℤ) : IsIso (u j) := isIso_one_sub_error X ε δ h₁ h₂ j
  have hc : u i ≫ d Y ε (i + 1) = d Y ε (i + 1) ≫ u (i + 1) := by
    simp [hu, add_comp, comp_add]
  let y := z ≫ inv (H.map (u i))
  have hy : y ≫ H.map (u i) = z := by simp [y]
  have cy : y ≫ H.map (d Y ε (i + 1)) = 0 := by
    rw [← cancel_mono (H.map (u (i + 1))), Category.assoc, ← H.map_comp, ← hc,
      H.map_comp, ← Category.assoc, hy, hz, zero_comp]
  refine ⟨y ≫ H.map (s i), ?_⟩
  unfold u error at hy
  rw [H.map_sub, H.map_id, comp_sub, Category.comp_id,
    ← cycleStep Y ε H _ i y cy, sub_sub_cancel] at hy
  exact hy

end Cycles

section Comparison

variable {D : Type*} [Category* D] [Abelian D]

open CochainComplex

variable [HasBinaryBiproducts C] (H : C ⥤ D) [H.Additive]

/-- Let `C` be preadditive with binary biproducts and countable coproducts, and let `G` be an
additive endofunctor preserving countable coproducts. For an additive functor `H` to an abelian
category, the image of the bar augmentation for `ε : G ⟶ 𝟭 C` is a quasi-isomorphism exactly
when the image of the augmented total is acyclic. -/
lemma quasiIso_iff_augmented :
    QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map (augmentation X ε)) ↔
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (augmented X ε)).Acyclic := by
  rw [CochainComplex.quasiIso_iff_acyclic_mappingCone]
  let e := (H.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (coneIso X ε) ≪≫
    mappingCone.mapHomologicalComplexIso (augmentation X ε) H
  constructor
  · exact fun h i => (quasiIsoAt_iff_exactAt e.inv i (h i)).mp inferInstance
  · exact fun h i => (quasiIsoAt_iff_exactAt e.hom i (h i)).mp inferInstance

/-- Let `C` be preadditive with binary biproducts and countable coproducts, and let `G` be an
additive endofunctor preserving countable coproducts. If the two counit maps from `G²` to `G`
have a common natural section, the augmentation on the bar of `X` becomes a quasi-isomorphism
under any additive functor to an abelian category. -/
theorem quasiIso_second (δ : G ⟶ G ⋙ G) (h₁ : ∀ V, δ.app V ≫ ε.app (G.obj V) = 𝟙 _)
    (h₂ : ∀ V, δ.app V ≫ G.map (ε.app V) = 𝟙 _) :
    QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (augmentation (bar X ε) ε)) := by
  rw [quasiIso_iff_augmented]
  intro j
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, i + 1 = j := ⟨j - 1, by simp⟩
  rw [HomologicalComplex.exactAt_iff_exact_up_to_refinements _ i _ (i + 1 + 1)
    (by simp) (by simp)]
  intro A z hz
  have hd (t : ℤ) : (augmented (bar X ε) ε).d t (t + 1) = d (bar X ε) ε t :=
    CochainComplex.of_d _ (d (bar X ε) ε) _
  rw [Functor.mapHomologicalComplex_obj_d, hd] at hz
  obtain ⟨w, hw⟩ := liftCycle X ε H δ h₁ h₂ i z hz
  refine ⟨A, 𝟙 _, inferInstance, w, ?_⟩
  rw [Category.id_comp, Functor.mapHomologicalComplex_obj_d, hd]
  exact hw.symm

end Comparison

end CategoryTheory.BarTotal
