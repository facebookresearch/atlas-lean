/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Near cycles of an actual decreasing cochain diagram

For a decreasing diagram `F`, the near cycles at filtration degree `p`,
cochain degree `n`, and offset `r` are the kernel of the differential followed
by the quotient by `F (p + r)`. The construction uses the original structure
maps of `F`. Increasing the offset gives a monic inverse tower, and inclusion
of filtration pieces gives maps between these towers.

The adjacent-filtration map also lands in the next offset. Its composite with
the inverse-tower transition is the map at the same offset. No completeness,
spectral sequence, stationary-cycle, or derived-limit hypothesis is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CochainComplex.DecreasingDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C]
  (F : ℤᵒᵖ ⥤ CochainComplex C ℤ)

/-- The original inclusion from the later filtration piece. -/
def inclusion (p q : ℤ) (hpq : p ≤ q) : F.obj (op q) ⟶ F.obj (op p) :=
  F.map ((homOfLE hpq).op)

/-- The inclusion of a filtration piece into itself is the identity. -/
@[simp]
theorem inclusion_self (p : ℤ) : inclusion F p p le_rfl = 𝟙 _ := by
  change F.map (𝟙 (op p)) = 𝟙 _
  exact F.map_id _

/-- Inclusions of filtration pieces compose. -/
@[reassoc]
theorem inclusion_comp (p q t : ℤ) (hpq : p ≤ q) (hqt : q ≤ t) :
    inclusion F q t hqt ≫ inclusion F p q hpq =
      inclusion F p t (hpq.trans hqt) := by
  dsimp only [inclusion]
  rw [← F.map_comp]
  rfl

/-- The quotient of the original degree object by the later structure map. -/
abbrev quotient (p : ℤ) (r : ℕ) (n : ℤ) : C :=
  cokernel ((inclusion F p (p + (r : ℤ)) (by omega)).f n)

/-- The differential tested in the quotient at the later filtration cut. -/
def nearCycleTest (p : ℤ) (r : ℕ) (n : ℤ) :
    (F.obj (op p)).X n ⟶ quotient F p r (n + 1) :=
  (F.obj (op p)).d n (n + 1) ≫
    cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1))

/-- Near cycles are the native kernel of the actual differential test. -/
abbrev nearCycles (p : ℤ) (r : ℕ) (n : ℤ) : C :=
  kernel (nearCycleTest F p r n)

/-- The original map of near cycles into the filtration piece. -/
abbrev ι (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F p r n ⟶ (F.obj (op p)).X n :=
  kernel.ι (nearCycleTest F p r n)

/-- The differential of a near cycle vanishes in the quotient by the later filtration piece. -/
@[reassoc (attr := simp)]
theorem ι_d_π (p : ℤ) (r : ℕ) (n : ℤ) :
    ι F p r n ≫ (F.obj (op p)).d n (n + 1) ≫
      cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f (n + 1)) = 0 :=
  kernel.condition (nearCycleTest F p r n)

/-- A map whose differential vanishes in the actual quotient lifts uniquely
through the native near-cycle kernel. -/
abbrev lift {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    (a : W ⟶ (F.obj (op p)).X n) (ha : a ≫ nearCycleTest F p r n = 0) :
    W ⟶ nearCycles F p r n :=
  kernel.lift (nearCycleTest F p r n) a ha

/-- The lift of a map that passes the near-cycle test recovers that map. -/
@[reassoc (attr := simp)]
theorem lift_ι {W : C} (p : ℤ) (r : ℕ) (n : ℤ)
    (a : W ⟶ (F.obj (op p)).X n) (ha : a ≫ nearCycleTest F p r n = 0) :
    lift F p r n a ha ≫ ι F p r n = a :=
  kernel.lift_ι _ _ _

/-- Structure maps induce the actual comparison of the two quotients. -/
def quotientMap (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    quotient F q s n ⟶ quotient F p r n :=
  cokernel.map ((inclusion F q (q + (s : ℤ)) (by omega)).f n)
    ((inclusion F p (p + (r : ℤ)) (by omega)).f n)
    ((inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut).f n)
    ((inclusion F p q hpq).f n) (by
      change (inclusion F q (q + (s : ℤ)) (by omega) ≫ inclusion F p q hpq).f n =
        (inclusion F (p + (r : ℤ)) (q + (s : ℤ)) hcut ≫
          inclusion F p (p + (r : ℤ)) (by omega)).f n
      rw [inclusion_comp, inclusion_comp])

/-- The map of quotients commutes with the quotient projections and the inclusion of filtration
pieces. -/
@[reassoc (attr := simp)]
theorem quotientMap_π (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    cokernel.π ((inclusion F q (q + (s : ℤ)) (by omega)).f n) ≫
      quotientMap F p q r s hpq hcut n =
        (inclusion F p q hpq).f n ≫
          cokernel.π ((inclusion F p (p + (r : ℤ)) (by omega)).f n) := by
  simp only [quotientMap, cokernel.map, cokernel.π_desc]

/-- The original structure map restricts to near cycles whenever both the
filtration piece and the later cutoff are included in the target pieces. -/
def map (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    nearCycles F q s n ⟶ nearCycles F p r n :=
  kernel.map (nearCycleTest F q s n) (nearCycleTest F p r n)
    ((inclusion F p q hpq).f n) (quotientMap F p q r s hpq hcut (n + 1)) (by
      have hpr : p ≤ p + (r : ℤ) := by omega
      calc
        nearCycleTest F q s n ≫ quotientMap F p q r s hpq hcut (n + 1) =
            (F.obj (op q)).d n (n + 1) ≫
              ((inclusion F p q hpq).f (n + 1) ≫
                cokernel.π ((inclusion F p (p + (r : ℤ)) hpr).f (n + 1))) := by
          simp only [nearCycleTest, Category.assoc, quotientMap_π]
        _ = ((F.obj (op q)).d n (n + 1) ≫
            (inclusion F p q hpq).f (n + 1)) ≫
              cokernel.π ((inclusion F p (p + (r : ℤ)) hpr).f (n + 1)) :=
          (Category.assoc _ _ _).symm
        _ = ((inclusion F p q hpq).f n ≫ (F.obj (op p)).d n (n + 1)) ≫
            cokernel.π ((inclusion F p (p + (r : ℤ)) hpr).f (n + 1)) := by
          rw [← (inclusion F p q hpq).comm n (n + 1)]
        _ = (inclusion F p q hpq).f n ≫ nearCycleTest F p r n := by
          simp only [nearCycleTest, Category.assoc])

/-- The map of near cycles commutes with the maps into the filtration pieces. -/
@[reassoc (attr := simp)]
theorem map_ι (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ) :
    map F p q r s hpq hcut n ≫ ι F p r n =
      ι F q s n ≫ (inclusion F p q hpq).f n := by
  simp only [map, kernel.map, kernel.lift_ι]

/-- The map of near cycles for unchanged indices is the identity. -/
@[simp]
theorem map_self (p : ℤ) (r : ℕ) (n : ℤ) :
    map F p p r r le_rfl le_rfl n = 𝟙 _ := by
  apply (cancel_mono (ι F p r n)).1
  simp only [map_ι, inclusion_self, HomologicalComplex.id_f,
    Category.comp_id, Category.id_comp]

/-- The maps of near cycles for two successive changes of indices compose to the map for the
composite change. -/
@[reassoc]
theorem map_comp (p q t : ℤ) (r s u : ℕ) (hpq : p ≤ q) (hqt : q ≤ t)
    (hcut₁ : p + (r : ℤ) ≤ q + (s : ℤ))
    (hcut₂ : q + (s : ℤ) ≤ t + (u : ℤ)) (n : ℤ) :
    map F q t s u hqt hcut₂ n ≫ map F p q r s hpq hcut₁ n =
      map F p t r u (hpq.trans hqt) (hcut₁.trans hcut₂) n := by
  apply (cancel_mono (ι F p r n)).1
  simp only [Category.assoc, map_ι_assoc, map_ι]
  change ι F t u n ≫ (inclusion F q t hqt ≫ inclusion F p q hpq).f n =
    ι F t u n ≫ (inclusion F p t (hpq.trans hqt)).f n
  rw [inclusion_comp]

/-- Monicity of an original degree inclusion implies monicity of its
restriction to near cycles. -/
theorem map_mono_of_mono_inclusion (p q : ℤ) (r s : ℕ) (hpq : p ≤ q)
    (hcut : p + (r : ℤ) ≤ q + (s : ℤ)) (n : ℤ)
    (hmono : Mono ((inclusion F p q hpq).f n)) :
    Mono (map F p q r s hpq hcut n) := by
  letI := hmono
  exact mono_of_mono_fac (map_ι F p q r s hpq hcut n)

/-- Offset transitions are monic without a monicity assumption on `F`. -/
theorem transition_mono (p : ℤ) (r s : ℕ) (hrs : r ≤ s) (n : ℤ) :
    Mono (map F p p r s le_rfl (by omega) n) := by
  have h := map_ι F p p r s le_rfl (by omega) n
  simp only [inclusion_self, HomologicalComplex.id_f, Category.comp_id] at h
  exact mono_of_mono_fac h

/-- The native inverse sequence of near cycles at one filtration and cochain
degree. Its transitions are the original kernel restrictions. -/
def tower (p n : ℤ) : ℕᵒᵖ ⥤ C where
  obj i := nearCycles F p i.unop n
  map {i j} f := map F p p j.unop i.unop le_rfl
    (by have h := leOfHom f.unop; omega) n
  map_id i := map_self F p i.unop n
  map_comp {i j k} f g := (map_comp F p p p k.unop j.unop i.unop le_rfl le_rfl
    (by have h := leOfHom g.unop; omega)
    (by have h := leOfHom f.unop; omega) n).symm

/-- Inclusion of filtration pieces gives a map of the actual inverse towers. -/
def towerMap (p q : ℤ) (hpq : p ≤ q) (n : ℤ) : tower F q n ⟶ tower F p n where
  app i := map F p q i.unop i.unop hpq (by omega) n
  naturality i j f := by
    have hj : j.unop ≤ i.unop := leOfHom f.unop
    have offsetP : p + (j.unop : ℤ) ≤ p + (i.unop : ℤ) := by omega
    have offsetQ : q + (j.unop : ℤ) ≤ q + (i.unop : ℤ) := by omega
    have cutoffI : p + (i.unop : ℤ) ≤ q + (i.unop : ℤ) := by omega
    have cutoffJ : p + (j.unop : ℤ) ≤ q + (j.unop : ℤ) := by omega
    have cutoff : p + (j.unop : ℤ) ≤ q + (i.unop : ℤ) := cutoffJ.trans offsetQ
    change map F q q j.unop i.unop le_rfl offsetQ n ≫
        map F p q j.unop j.unop hpq cutoffJ n =
      map F p q i.unop i.unop hpq cutoffI n ≫
        map F p p j.unop i.unop le_rfl offsetP n
    have leftComposite : map F q q j.unop i.unop le_rfl offsetQ n ≫
        map F p q j.unop j.unop hpq cutoffJ n = map F p q j.unop i.unop hpq cutoff n :=
      map_comp F p q q j.unop j.unop i.unop hpq le_rfl cutoffJ offsetQ n
    have rightComposite : map F p q i.unop i.unop hpq cutoffI n ≫
        map F p p j.unop i.unop le_rfl offsetP n = map F p q j.unop i.unop hpq cutoff n :=
      map_comp F p p q j.unop i.unop i.unop le_rfl hpq offsetP cutoffI n
    exact leftComposite.trans rightComposite.symm

/-- The map of towers for an unchanged filtration index is the identity. -/
@[simp]
theorem towerMap_self (p n : ℤ) : towerMap F p p le_rfl n = 𝟙 _ := by
  ext i
  change map F p p i.unop i.unop le_rfl le_rfl n = 𝟙 (nearCycles F p i.unop n)
  exact map_self F p i.unop n

/-- The maps of towers compose along increasing filtration indices. -/
@[reassoc]
theorem towerMap_comp (p q t : ℤ) (hpq : p ≤ q) (hqt : q ≤ t) (n : ℤ) :
    towerMap F q t hqt n ≫ towerMap F p q hpq n =
      towerMap F p t (hpq.trans hqt) n := by
  ext i
  have cutoffPQ : p + (i.unop : ℤ) ≤ q + (i.unop : ℤ) := by omega
  have cutoffQT : q + (i.unop : ℤ) ≤ t + (i.unop : ℤ) := by omega
  change map F q t i.unop i.unop hqt cutoffQT n ≫
      map F p q i.unop i.unop hpq cutoffPQ n =
    map F p t i.unop i.unop (hpq.trans hqt) (cutoffPQ.trans cutoffQT) n
  exact map_comp F p q t i.unop i.unop i.unop hpq hqt cutoffPQ cutoffQT n

/-- The adjacent inclusion preserves the next, not merely the current, cut. -/
def adjacentStep (p : ℤ) (r : ℕ) (n : ℤ) :
    nearCycles F (p + 1) r n ⟶ nearCycles F p (r + 1) n :=
  map F p (p + 1) (r + 1) r (by omega) (by omega) n

/-- The adjacent step commutes with the maps into the filtration pieces. -/
@[reassoc (attr := simp)]
theorem adjacentStep_ι (p : ℤ) (r : ℕ) (n : ℤ) :
    adjacentStep F p r n ≫ ι F p (r + 1) n =
      ι F (p + 1) r n ≫ (inclusion F p (p + 1) (by omega)).f n :=
  map_ι F p (p + 1) (r + 1) r (by omega) (by omega) n

/-- The stronger adjacent map and the inverse transition give the same-index
tower inclusion. No cofinal derived-limit isomorphism is assumed. -/
theorem adjacentStep_transition (p : ℤ) (r : ℕ) (n : ℤ) :
    adjacentStep F p r n ≫ map F p p r (r + 1) le_rfl (by omega) n =
      (towerMap F p (p + 1) (by omega) n).app (op r) := by
  have hp : p ≤ p + 1 := by omega
  have offsetP : p + (r : ℤ) ≤ p + ((r + 1 : ℕ) : ℤ) := by omega
  have cutoff : p + ((r + 1 : ℕ) : ℤ) ≤ (p + 1) + (r : ℤ) := by omega
  change map F p (p + 1) (r + 1) r hp cutoff n ≫
      map F p p r (r + 1) le_rfl offsetP n =
    map F p (p + 1) r r hp (offsetP.trans cutoff) n
  exact map_comp F p p (p + 1) r (r + 1) r le_rfl hp offsetP cutoff n

end CochainComplex.DecreasingDiagram
