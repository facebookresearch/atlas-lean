/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CompleteFilteredExactness
public import MathlibExt.Algebra.Category.Grp.AddCommGrpProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Completeness and exactness for a product-tail filtration

A product chart gives a decreasing filtration by the kernels of its finite-prefix
projections. For every family of compatible classes in the quotient tower there is
an element of the original product with every prescribed quotient class.

A map that commutes with the prefix projections preserves this filtration.
For a short complex, filtered corrections then give exactness using the original
differentials and the original product charts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace AddCommGrpCat

variable {X : AddCommGrpCat.{u}} (A : ℕ → AddCommGrpCat.{u}) (χ : X ≅ ∏ᶜ A)

/-- The finite-prefix projection in the given product chart. -/
def productChartPrefixProjection (n : ℕ) :
    X ⟶ ∏ᶜ (fun i : Fin n => A i.val) :=
  χ.hom ≫ Pi.map' (fun i : Fin n => i.val) (fun _ => 𝟙 _)

/-- Reading a finite-prefix coordinate agrees with reading the original coordinate. -/
theorem productChartPrefixProjection_π (n : ℕ) (i : Fin n) :
    productChartPrefixProjection A χ n ≫ Pi.π (fun j : Fin n => A j.val) i =
      χ.hom ≫ Pi.π A i.val := by
  simp only [productChartPrefixProjection, Category.assoc,
    Pi.map'_comp_π, Category.comp_id]

/-- The decreasing filtration by layers with zero coordinates before the cutoff. -/
def productTailFiltration (s : ℤ) : AddSubgroup X :=
  (productChartPrefixProjection A χ s.toNat).hom.ker

private theorem product_eq_zero_of_projections
    {ι : Type} (B : ι → AddCommGrpCat.{u}) [HasProduct B]
    (x : ↥(∏ᶜ B : AddCommGrpCat.{u})) (h : ∀ i : ι, (Pi.π B i).hom x = 0) :
    x = 0 := by
  let e := AddCommGrpCat.piIsoPi B
  let y : ∀ i : ι, B i := e.hom.hom x
  have hback : e.inv.hom y = x := ConcreteCategory.congr_hom e.hom_inv_id x
  have hy : y = 0 := by
    funext i
    calc
      y i = (Pi.π B i).hom (e.inv.hom y) := (AddCommGrpCat.piIsoPi_inv_apply B y i).symm
      _ = 0 := by simpa only [hback] using h i
  exact hback.symm.trans ((congrArg (fun t : ∀ i : ι, B i => e.inv.hom t) hy).trans
    (map_zero e.inv.hom))

/-- A point lies in the product tail exactly when every coordinate in the prefix vanishes. -/
theorem mem_productTailFiltration_iff (s : ℤ) (x : X) :
    x ∈ productTailFiltration A χ s ↔
      ∀ i : ℕ, i < s.toNat → (χ.hom ≫ Pi.π A i).hom x = 0 := by
  let B : Fin s.toNat → AddCommGrpCat.{u} := fun i => A i.val
  let p := productChartPrefixProjection A χ s.toNat
  change p.hom x = 0 ↔ _
  have hread (i : Fin s.toNat) :
      (Pi.π B i).hom (p.hom x) = (χ.hom ≫ Pi.π A i.val).hom x :=
    ConcreteCategory.congr_hom (productChartPrefixProjection_π A χ s.toNat i) x
  constructor
  · intro hx i hi
    let j : Fin s.toNat := ⟨i, hi⟩
    exact (hread j).symm.trans (by rw [hx, map_zero])
  · intro hx
    exact product_eq_zero_of_projections B (p.hom x)
      (fun i => (hread i).trans (hx i.val i.isLt))

/-- Increasing the prefix cutoff decreases its kernel. -/
theorem productTailFiltration_antitone : Antitone (productTailFiltration A χ) := by
  intro s t h x hx
  apply (mem_productTailFiltration_iff A χ s x).2
  intro i hi
  exact (mem_productTailFiltration_iff A χ t x).1 hx i
    (lt_of_lt_of_le hi (Int.toNat_le_toNat h))

/-- The zero-length prefix yields the full group. -/
theorem productTailFiltration_exhaustive (x : X) : ∃ s : ℤ, x ∈ productTailFiltration A χ s := by
  refine ⟨0, (mem_productTailFiltration_iff A χ 0 x).2 ?_⟩
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

/-- The product tail is separated because each coordinate occurs in a finite prefix. -/
theorem productTailFiltration_iInf : (⨅ s : ℤ, productTailFiltration A χ s) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x hx
  have hzero : χ.hom.hom x = 0 := by
    apply product_eq_zero_of_projections A
    intro i
    have hi : x ∈ productTailFiltration A χ ((i + 1 : ℕ) : ℤ) :=
      AddSubgroup.mem_iInf.mp hx ((i + 1 : ℕ) : ℤ)
    exact (mem_productTailFiltration_iff A χ ((i + 1 : ℕ) : ℤ) x).1 hi i (Nat.lt_succ_self i)
  have hback : χ.inv.hom (χ.hom.hom x) = x :=
    ConcreteCategory.congr_hom χ.hom_inv_id x
  exact AddSubgroup.mem_bot.mpr
    (hback.symm.trans ((congrArg χ.inv.hom hzero).trans (map_zero χ.inv.hom)))

/-- The product-tail filtration is complete: every family of compatible classes in its
quotients comes from an element of the original product. -/
theorem productTailFiltration_isComplete :
    AddSubgroup.IsCompleteFiltration (productTailFiltration A χ)
      (productTailFiltration_antitone A χ) := by
  let F := productTailFiltration A χ
  let hF : Antitone F := productTailFiltration_antitone A χ
  change AddSubgroup.IsCompleteFiltration F hF
  intro q hq
  have repr (n : ℕ) : ∃ x : X, (x : X ⧸ F (n : ℤ)) = q n :=
    QuotientAddGroup.mk'_surjective (F (n : ℤ)) (q n)
  let v (n : ℕ) : X := Classical.choose (repr n)
  have hv (n : ℕ) : (v n : X ⧸ F (n : ℤ)) = q n := Classical.choose_spec (repr n)
  have hadj (n : ℕ) : v (n + 1) - v n ∈ F (n : ℤ) := by
    have h := hq n
    rw [← hv (n + 1), ← hv n] at h
    change (v (n + 1) : X ⧸ F (n : ℤ)) = (v n : X ⧸ F (n : ℤ)) at h
    exact QuotientAddGroup.eq_iff_sub_mem.mp h
  have hstep (i n : ℕ) (hi : i < n) :
      (χ.hom ≫ Pi.π A i).hom (v (n + 1)) = (χ.hom ≫ Pi.π A i).hom (v n) := by
    have h := (mem_productTailFiltration_iff A χ (n : ℤ) (v (n + 1) - v n)).1 (hadj n) i hi
    exact sub_eq_zero.mp (by simpa only [map_sub] using h)
  have hstable (i n : ℕ) (hn : i + 1 ≤ n) :
      (χ.hom ≫ Pi.π A i).hom (v n) = (χ.hom ≫ Pi.π A i).hom (v (i + 1)) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
        exact (hstep i n (Nat.lt_of_succ_le hn)).trans ih
  let x : ∀ i : ℕ, A i := fun i => (χ.hom ≫ Pi.π A i).hom (v (i + 1))
  let u : X := χ.inv.hom ((AddCommGrpCat.piIsoPi A).inv.hom x)
  have hread (i : ℕ) : (χ.hom ≫ Pi.π A i).hom u = x i := by
    have hχ : χ.hom.hom u = (AddCommGrpCat.piIsoPi A).inv.hom x :=
      ConcreteCategory.congr_hom χ.inv_hom_id ((AddCommGrpCat.piIsoPi A).inv.hom x)
    change (Pi.π A i).hom (χ.hom.hom u) = x i
    calc
      _ = (Pi.π A i).hom ((AddCommGrpCat.piIsoPi A).inv.hom x) :=
        congrArg (fun t => (Pi.π A i).hom t) hχ
      _ = x i := AddCommGrpCat.piIsoPi_inv_apply A x i
  refine ⟨u, fun n => ?_⟩
  have hdiff : u - v n ∈ F (n : ℤ) := by
    apply (mem_productTailFiltration_iff A χ (n : ℤ) (u - v n)).2
    intro i hi
    rw [map_sub, hread]
    exact sub_eq_zero.mpr (hstable i n (Nat.succ_le_of_lt hi)).symm
  exact (QuotientAddGroup.eq_iff_sub_mem.mpr hdiff).trans (hv n)

/-- A map that commutes with finite-prefix projections sends each product tail into the
corresponding product tail. The square uses the original map and the induced map on prefixes. -/
theorem maps_productTailFiltration_of_prefix_comm
    {Y : AddCommGrpCat.{u}} (B : ℕ → AddCommGrpCat.{u}) (ψ : Y ≅ ∏ᶜ B) (f : X ⟶ Y)
    (hprefix : ∀ n : ℕ, ∃ fₙ : (∏ᶜ (fun i : Fin n => A i.val)) ⟶ ∏ᶜ (fun i : Fin n => B i.val),
      f ≫ productChartPrefixProjection B ψ n = productChartPrefixProjection A χ n ≫ fₙ)
    (s : ℤ) {x : X} (hx : x ∈ productTailFiltration A χ s) :
    f.hom x ∈ productTailFiltration B ψ s := by
  obtain ⟨g, hg⟩ := hprefix s.toNat
  have hx₀ : (productChartPrefixProjection A χ s.toNat).hom x = 0 := hx
  change (productChartPrefixProjection B ψ s.toNat).hom (f.hom x) = 0
  have h :
      (productChartPrefixProjection B ψ s.toNat).hom (f.hom x) =
        g.hom ((productChartPrefixProjection A χ s.toNat).hom x) :=
    ConcreteCategory.congr_hom hg x
  exact h.trans ((congrArg (fun y => g.hom y) hx₀).trans (map_zero g.hom))

end AddCommGrpCat

namespace CategoryTheory.ShortComplex

open AddCommGrpCat

/-- Filtered corrections give exactness in the original short complex when its two input
terms carry product charts and the differential induces the specified finite-prefix squares. -/
theorem ab_exact_of_product_tail_corrections (S : ShortComplex AddCommGrpCat.{u})
    (A B : ℕ → AddCommGrpCat.{u}) (χ₁ : S.X₁ ≅ ∏ᶜ A) (χ₂ : S.X₂ ≅ ∏ᶜ B)
    (hprefix : ∀ n : ℕ, ∃ fₙ : (∏ᶜ (fun i : Fin n => A i.val)) ⟶ ∏ᶜ (fun i : Fin n => B i.val),
      S.f ≫ productChartPrefixProjection B χ₂ n = productChartPrefixProjection A χ₁ n ≫ fₙ)
    (hcorrect : ∀ (s : ℤ) (z : S.X₂), z ∈ productTailFiltration B χ₂ s → S.g.hom z = 0 →
      ∃ x ∈ productTailFiltration A χ₁ (s - 1),
        z - S.f.hom x ∈ productTailFiltration B χ₂ (s + 1)) :
    S.Exact :=
  S.ab_exact_of_complete_filtered_corrections
    (productTailFiltration A χ₁) (productTailFiltration B χ₂)
    (productTailFiltration_antitone A χ₁) (productTailFiltration_antitone B χ₂)
    (fun s _ hx => maps_productTailFiltration_of_prefix_comm A χ₁ B χ₂ S.f hprefix s hx)
    (productTailFiltration_isComplete A χ₁)
    (productTailFiltration_iInf B χ₂)
    (productTailFiltration_exhaustive B χ₂)
    hcorrect

end CategoryTheory.ShortComplex
