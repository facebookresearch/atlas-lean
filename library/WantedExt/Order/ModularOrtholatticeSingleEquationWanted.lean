/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Order.ModularOrtholatticeSingleEquationWanted

universe u

/-- **A single equation for a finite system in modular ortholattices.**
For every finite conjunction $\pi(\bar x)$ of equations between terms in a finite
tuple of variables, there is a term $t(\bar x)$ in the same variables such that
$\pi(\bar a)$ holds if and only if $t(\bar a)=1$, in every modular ortholattice
and at every assignment $\bar a$. The empty conjunction is true at every assignment.

The modularity hypothesis requires the bounded lattice to satisfy
$x \vee (y \wedge z) = (x \vee y) \wedge z$ whenever $x \le z$. The
orthocomplementation hypotheses require an order-reversing involution
$x \mapsto x^\perp$ with $x \wedge x^\perp = 0$ and $x \vee x^\perp = 1$.

Source: Christian Herrmann, Yasuyuki Tsukamoto and Martin Ziegler,
*On the consistency problem for modular lattices and related structures*,
International Journal of Algebra and Computation 26(8) (2016), 1573–1595,
doi:10.1142/S0218196716500697; arXiv:1607.03315v1, §§2, 8 (Fact 26). -/
theorem_wanted exists_term_for_finite_system (n m : ℕ) :
    let lang : FirstOrder.Language.{0, 0} :=
      { Functions := fun k =>
          match k with
          | 0 => Bool
          | 1 => Unit
          | 2 => Bool
          | _ + 3 => Empty
        Relations := fun _ => Empty }
    ∀ s r : Fin m → lang.Term (Fin n),
      ∃ t : lang.Term (Fin n),
        ∀ (L : BddLat.{u}) [_hmod : IsModularLattice L]
          (c : L → L) (_hanti : Antitone c) (_hinv : Function.Involutive c)
          (_hzero : ∀ x : L, x ⊓ c x = ⊥) (_hone : ∀ x : L, x ⊔ c x = ⊤)
          (a : Fin n → L),
          letI : lang.Structure L :=
            { funMap := fun {k} =>
                match k with
                | 0 => fun b _ => if b then ⊤ else ⊥
                | 1 => fun _ v => c (v 0)
                | 2 => fun b v => if b then v 0 ⊔ v 1 else v 0 ⊓ v 1
                | _ + 3 => fun f => Empty.elim f
              RelMap := fun {_} r => Empty.elim r }
          (∀ i : Fin m, (s i).realize a = (r i).realize a) ↔ t.realize a = ⊤

end WantedExt.Order.ModularOrtholatticeSingleEquationWanted
