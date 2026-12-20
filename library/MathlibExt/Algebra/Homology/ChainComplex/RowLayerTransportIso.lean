/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialClassMap

/-!
# Actual row isomorphisms on row-layer homology

The existing row-layer transport sends an actual isomorphism of rows to an
isomorphism of row-layer homology. Its displayed inverse uses the original
inverse row map, and composition retains the existing native transport.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

section Transport

variable {Q R : ChainComplex (ChainComplex C ℤ) ℕ} {k : ℕ}
  [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]
  [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]

/-- An actual row isomorphism gives its native row-layer homology isomorphism. -/
def rowLayerHomologyTransportIso (e : Q.X k ≅ R.X k) (p : ℤ) :
    ((rowLayerBicomplex Q k).total (ComplexShape.down ℤ)).homology (p + k) ≅
      ((rowLayerBicomplex R k).total (ComplexShape.down ℤ)).homology (p + k) where
  hom := rowLayerHomologyTransport (Q := Q) (R := R) (k := k) e.hom p
  inv := rowLayerHomologyTransport (Q := R) (R := Q) (k := k) e.inv p
  hom_inv_id := by
    rw [← rowLayerHomologyTransport_comp, e.hom_inv_id, rowLayerHomologyTransport_id]
  inv_hom_id := by
    rw [← rowLayerHomologyTransport_comp, e.inv_hom_id, rowLayerHomologyTransport_id]

/-- The displayed forward map is the existing actual row transport. -/
@[simp]
lemma rowLayerHomologyTransportIso_hom (e : Q.X k ≅ R.X k) (p : ℤ) :
    (rowLayerHomologyTransportIso e p).hom =
      rowLayerHomologyTransport (Q := Q) (R := R) (k := k) e.hom p := rfl

/-- The displayed inverse is transport of the actual inverse row map. -/
@[simp]
lemma rowLayerHomologyTransportIso_inv (e : Q.X k ≅ R.X k) (p : ℤ) :
    (rowLayerHomologyTransportIso e p).inv =
      rowLayerHomologyTransport (Q := R) (R := Q) (k := k) e.inv p := rfl

/-- Taking the inverse row isomorphism takes the inverse homology isomorphism. -/
lemma rowLayerHomologyTransportIso_symm (e : Q.X k ≅ R.X k) (p : ℤ) :
    rowLayerHomologyTransportIso e.symm p = (rowLayerHomologyTransportIso e p).symm := by
  apply Iso.ext
  rfl

end Transport

section Composition

variable {Q R T : ChainComplex (ChainComplex C ℤ) ℕ} {k : ℕ}
  [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]
  [(rowLayerBicomplex R k).HasTotal (ComplexShape.down ℤ)]
  [(rowLayerBicomplex T k).HasTotal (ComplexShape.down ℤ)]

/-- Composition of actual row isomorphisms retains native transport composition. -/
lemma rowLayerHomologyTransportIso_trans (e : Q.X k ≅ R.X k)
    (e' : R.X k ≅ T.X k) (p : ℤ) :
    rowLayerHomologyTransportIso (e ≪≫ e') p =
      rowLayerHomologyTransportIso e p ≪≫ rowLayerHomologyTransportIso e' p := by
  apply Iso.ext
  exact rowLayerHomologyTransport_comp e.hom e'.hom p

end Composition

end ChainComplex
