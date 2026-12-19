/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Functor.OfSequence
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public meta import Mathlib.Tactic

/-!
# Period-two triangular extension towers of arbitrary modules

For a ring \(R\), modules \(M,N\), an endomorphism \(t:M\to M\), and
\(w_0,w_1:N\to M\), the middle tower has constant objects \(M\oplus N\)
and successor map \((m,n)\mapsto(t(m)+w_i(n),n)\), with \(i\) the parity
of the source index. The left tower has bonding map \(t\).

The finite-period relation on the initial component is
\(m-t^2(m)-w_0(n)-t(w_1(n))=0\). Its actual module kernel supplies the
initial and odd components of a backward period-two cone. Ring and
module-carrier universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodTwo

variable {R : Type uR} [Ring R]

/-- **The original middle module.** For \(M,N\) in the chosen module
category over \(R\), this is the actual product module \(M\times N\).
The ring and carrier universes are independent.

Source: derived here. -/
abbrev middle (M N : ModuleCat.{vM} R) : ModuleCat.{vM} R := ModuleCat.of R (M × N)

/-- **First actual projection.** For the same two modules, this is the
linear projection \(M\times N\to M\), with no finiteness hypothesis.

Source: derived here. -/
def first (M N : ModuleCat.{vM} R) : middle M N ⟶ M :=
  ModuleCat.ofHom (LinearMap.fst R M N)

/-- **Second actual projection.** For the same two modules, this is the
linear projection \(M\times N\to N\).

Source: derived here. -/
def second (M N : ModuleCat.{vM} R) : middle M N ⟶ N :=
  ModuleCat.ofHom (LinearMap.snd R M N)

/-- **The original period-two word.** For actual maps \(w_0,w_1:N\to M\),
select \(w_0\) at even indices and \(w_1\) at odd indices.

Source: derived here. -/
def word {M N : ModuleCat.{vM} R} (w₀ w₁ : N ⟶ M) (n : ℕ) : N ⟶ M :=
  if n % 2 = 0 then w₀ else w₁

/-- **The initial word value.** For the same \(w_0,w_1\), index zero
selects \(w_0\).

Source: derived here. -/
@[simp]
theorem word_zero {M N : ModuleCat.{vM} R} (w₀ w₁ : N ⟶ M) : word w₀ w₁ 0 = w₀ := rfl

/-- **The next word value.** For the same \(w_0,w_1\), index one selects
\(w_1\).

Source: derived here. -/
@[simp]
theorem word_one {M N : ModuleCat.{vM} R} (w₀ w₁ : N ⟶ M) : word w₀ w₁ 1 = w₁ := rfl

/-- **Actual two-periodicity.** The selected map at \(n+2\) is the map at
\(n\), for arbitrary maps between the original two modules.

Source: derived here. -/
@[simp]
theorem word_add_two {M N : ModuleCat.{vM} R} (w₀ w₁ : N ⟶ M) (n : ℕ) :
    word w₀ w₁ (n + 2) = word w₀ w₁ n := by
  simp only [word, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

/-- **An actual triangular bonding map.** For \(t:M\to M\), the word
\(w_0,w_1:N\to M\), and index \(n\), map \((m,c)\) to
\((t(m)+w_{n\bmod2}(c),c)\). These are linear maps over an arbitrary ring.

Source: derived here. -/
def bond (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) (n : ℕ) :
    middle M N ⟶ middle M N :=
  ModuleCat.ofHom
    { toFun := fun z => (t.hom z.1 + (word w₀ w₁ n).hom z.2, z.2)
      map_add' := by
        intro a b
        apply Prod.ext
        · change t.hom (a.1 + b.1) + (word w₀ w₁ n).hom (a.2 + b.2) = _
          simp only [map_add]
          abel
        · rfl
      map_smul' := by
        intro r a
        apply Prod.ext
        · change t.hom (r • a.1) + (word w₀ w₁ n).hom (r • a.2) = _
          rw [map_smul, map_smul, smul_add]
        · rfl }

/-- **The original middle tower.** With the preceding actual data,
use the triangular maps as successor morphisms of a sequential inverse tower.
No limit model or expected isomorphism is assumed.

Source: derived here. -/
def tower (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    ℕᵒᵖ ⥤ ModuleCat.{vM} R :=
  Functor.ofOpSequence (X := fun _ => middle M N) (bond M N t w₀ w₁)

/-- **The original homogeneous left tower.** For the actual endomorphism
\(t\) of \(M\), every successor map is \(t\). Its limit is retained as an
actual object; vanishing will be a separate hypothesis or theorem.

Source: derived here. -/
def leftTower (M : ModuleCat.{vM} R) (t : M ⟶ M) : ℕᵒᵖ ⥤ ModuleCat.{vM} R :=
  Functor.ofOpSequence (X := fun _ => M) (fun _ => t)

/-- **Actual middle successor reader.** The native successor morphism
of the original middle tower is exactly the supplied triangular bond.

Source: derived here. -/
@[simp]
theorem tower_step (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) (n : ℕ) :
    (tower M N t w₀ w₁).map (homOfLE (Nat.le_succ n)).op = bond M N t w₀ w₁ n :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- **Actual homogeneous successor reader.** Every native successor
morphism of the left tower is exactly \(t\).

Source: derived here. -/
@[simp]
theorem leftTower_step (M : ModuleCat.{vM} R) (t : M ⟶ M) (n : ℕ) :
    (leftTower M t).map (homOfLE (Nat.le_succ n)).op = t :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- **The actual finite-period relation.** On \(M\times N\), use the
linear map \((m,c)\mapsto m-t(t(m))-w_0(c)-t(w_1(c))\).
This is \((1-t^2)m-(w_0+w_1t)c\) in categorical composition notation.

Source: derived here. -/
def relation (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    middle M N ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun z => z.1 - t.hom (t.hom z.1) - w₀.hom z.2 - t.hom (w₁.hom z.2)
      map_add' := by
        intro a b
        change (a.1 + b.1) - t.hom (t.hom (a.1 + b.1)) - w₀.hom (a.2 + b.2) -
          t.hom (w₁.hom (a.2 + b.2)) = _
        simp only [map_add]
        abel
      map_smul' := by
        intro r a
        change r • a.1 - t.hom (t.hom (r • a.1)) - w₀.hom (r • a.2) -
          t.hom (w₁.hom (r • a.2)) = _
        simp only [map_smul, smul_sub] }

/-- **The actual module kernel of the period relation.** Retain the
submodule of pairs satisfying the displayed relation, in the same carrier
universe. The native categorical kernel comparison is available for this map.

Source: derived here. -/
abbrev kernelModule (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    ModuleCat.{vM} R := ModuleCat.of R (relation M N t w₀ w₁).hom.ker

/-- **Initial component from the actual kernel.** Include a relation pair
\((m,c)\) into the original middle module.

Source: derived here. -/
def evenComponent (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    kernelModule M N t w₀ w₁ ⟶ middle M N :=
  ModuleCat.ofHom (relation M N t w₀ w₁).hom.ker.subtype

/-- **Backward odd component from the actual kernel.** For a relation
pair \((m,c)\), use \((t(m)+w_1(c),c)\) as its odd component. This is the
explicit backward period-two recurrence.

Source: derived here. -/
def oddComponent (M N : ModuleCat.{vM} R) (t : M ⟶ M) (w₀ w₁ : N ⟶ M) :
    kernelModule M N t w₀ w₁ ⟶ middle M N :=
  ModuleCat.ofHom
    { toFun := fun z => (t.hom z.val.1 + w₁.hom z.val.2, z.val.2)
      map_add' := by
        intro a b
        apply Prod.ext
        · change t.hom (a.val.1 + b.val.1) + w₁.hom (a.val.2 + b.val.2) = _
          simp only [map_add]
          abel
        · rfl
      map_smul' := by
        intro r a
        apply Prod.ext
        · change t.hom (r • a.val.1) + w₁.hom (r • a.val.2) = _
          rw [map_smul, map_smul, smul_add]
        · rfl }

/-- **Odd-to-even backward recurrence.** For any actual relation pair,
the odd component followed by the even bond recovers the original pair.
Its first-coordinate proof is the defining kernel relation.

Source: derived here. -/
theorem oddComponent_evenBond (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) :
    oddComponent M N t w₀ w₁ ≫ bond M N t w₀ w₁ 0 = evenComponent M N t w₀ w₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · change t.hom (t.hom z.val.1 + w₁.hom z.val.2) + w₀.hom z.val.2 = z.val.1
    rw [map_add]
    have hz : z.val.1 - t.hom (t.hom z.val.1) - w₀.hom z.val.2 -
        t.hom (w₁.hom z.val.2) = 0 := z.property
    have hs : z.val.1 - (t.hom (t.hom z.val.1) + t.hom (w₁.hom z.val.2) +
        w₀.hom z.val.2) = 0 := by
      convert hz using 1 <;> abel
    exact (sub_eq_zero.mp hs).symm
  · rfl

/-- **Even-to-odd backward recurrence.** The initial component followed
by the odd bond is exactly the explicit odd component, over the same arbitrary ring.

Source: derived here. -/
theorem evenComponent_oddBond (M N : ModuleCat.{vM} R) (t : M ⟶ M)
    (w₀ w₁ : N ⟶ M) :
    evenComponent M N t w₀ w₁ ≫ bond M N t w₀ w₁ 1 = oddComponent M N t w₀ w₁ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl

end CategoryTheory.Limits.PeriodTwo
