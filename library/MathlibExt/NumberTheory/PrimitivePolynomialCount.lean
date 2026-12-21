/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Finite.PrimitivePolynomial
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Counting primitive polynomials by the images of their roots

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 3, Theorem 3.15.
-/

namespace Polynomial

/-- **The number of primitive polynomials of each degree.**
For a prime $p$ and positive integer $n$, let $c$ count the monic irreducible polynomials $f$
of degree $n$ over $\mathbb F_p$ for which the residue of $X$ in $\mathbb F_p[X]/(f)$ has
multiplicative order $p^n-1$. Then $nc=\varphi(p^n-1)$, where $\varphi$ is Euler's totient.
The factor $n$ counts the embeddings of each root field into the field of $p^n$ elements.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 3](https://math.mit.edu/classes/18.783/2025/LectureNotes3.pdf), Fall 2025, Theorem 3.15, p. 3. -/
public theorem card_primitive_polynomials_natDegree (p n : ℕ) [hp : Fact p.Prime] (hn : n ≠ 0) :
    n * Nat.card {f : (ZMod p)[X] // f.IsPrimitivePolynomial ∧ f.natDegree = n} =
      (p ^ n - 1).totient := by
  classical
  let K := ZMod p
  let E := GaloisField p n
  let P := {f : K[X] // f.IsPrimitivePolynomial ∧ f.natDegree = n}
  let H (f : P) := AdjoinRoot f.1 →ₐ[K] E
  let Q := p^n-1
  have hpos : 0 < Q := Nat.sub_pos_of_lt (Nat.one_lt_pow hn hp.out.one_lt)
  have rankE : Module.finrank K E = n := GaloisField.finrank p hn
  have rankF (f : P) : Module.finrank K (AdjoinRoot f.1) = n :=
    finrank_quotient_span_eq_natDegree.trans f.2.2
  have cardH (f : P) : Nat.card (H f) = n := by
    let := (⟨f.2.1.irreducible⟩ : Fact (Irreducible f.1))
    exact (FiniteField.natCard_algHom_of_finrank_dvd (F := K) (K := AdjoinRoot f.1) (L := E)
      (by rw [rankF,rankE])).trans (rankF f)
  let val : (Σ f : P, H f) → E := fun u => u.2 (AdjoinRoot.root u.1.1)
  have ordV (u : Σ f : P, H f) : orderOf (val u) = Q := by
    let := (⟨u.1.2.1.irreducible⟩ : Fact (Irreducible u.1.1))
    rw [show orderOf (val u) = _ from orderOf_injective u.2.toMonoidHom u.2.injective _]
    simpa [K,Q,Nat.card_zmod,u.1.2.2] using u.1.2.1.root_orderOf
  have minV (u : Σ f : P, H f) : u.1.1 = minpoly K (val u) :=
    minpoly.eq_of_irreducible_of_monic u.1.2.1.irreducible
      (AdjoinRoot.aeval_algHom_eq_zero _ _) u.1.2.1.monic
  have inj : Function.Injective val := by
    rintro ⟨f,φ⟩ ⟨g,ψ⟩ h
    obtain rfl : f = g := Subtype.ext ((minV ⟨f,φ⟩).trans ((congrArg (minpoly K) h).trans
      (minV ⟨g,ψ⟩).symm))
    have hh : φ = ψ := AdjoinRoot.algHom_ext h
    cases hh; rfl
  have : Finite (Σ f : P, H f) := Finite.of_injective val inj
  have neH (f : P) : Nonempty (H f) := (Nat.card_pos_iff.mp (by rwa [cardH, Nat.pos_iff_ne_zero])).1
  have : Finite P := Finite.of_surjective Sigma.fst (fun f => ⟨⟨f,(neH f).some⟩,rfl⟩)
  let U := {u : Eˣ // orderOf u = Q}
  let funU (u : Σ f : P, H f) : U :=
    ⟨Units.mk0 (val u) (by intro he; have hh := ordV u; rw [he,orderOf_zero] at hh; omega),
      by rw [← orderOf_units]; exact ordV u⟩
  have surj : Function.Surjective funU := by
    intro x
    let z : E := x.1
    have hz : orderOf z = Q := orderOf_units.trans x.2
    let f := minpoly K z
    have hi := Algebra.IsIntegral.isIntegral (R := K) z
    have hf : f.Monic := minpoly.monic hi
    have hirr : Irreducible f := minpoly.irreducible hi
    let := (⟨hirr⟩ : Fact (Irreducible f))
    let g : AdjoinRoot f →ₐ[K] E := AdjoinRoot.liftAlgHom f (Algebra.ofId K E) z (minpoly.aeval K z)
    have hg : g (AdjoinRoot.root f) = z := AdjoinRoot.liftAlgHom_root ..
    have hroot : orderOf (AdjoinRoot.root f) = Q :=
      (orderOf_injective g.toMonoidHom g.injective _).symm.trans ((congrArg orderOf hg).trans hz)
    have : Finite (AdjoinRoot f) := Finite.of_injective g g.injective
    have hr0 : AdjoinRoot.root f ≠ 0 := by intro h; rw [h,orderOf_zero] at hroot; omega
    let r := Units.mk0 (AdjoinRoot.root f) hr0
    have hrc := Nat.le_of_dvd (Nat.card_pos (α := (AdjoinRoot f)ˣ)) (orderOf_dvd_natCard r)
    have hcard : Nat.card (AdjoinRoot f) = p^f.natDegree := by
      rw [← FiniteField.pow_finrank_eq_natCard p]
      exact congrArg (p ^ ·) (finrank_quotient_span_eq_natDegree (f := f))
    have ho : orderOf r = Q := (orderOf_units (y := r)).symm.trans hroot
    rw [ho, Nat.card_units,hcard] at hrc
    have deg : f.natDegree = n := by
      apply le_antisymm ((minpoly.natDegree_le (A := K) z).trans_eq rankE)
      by_contra! hl
      have hh : p^f.natDegree < p^n := Nat.pow_lt_pow_right hp.out.one_lt hl
      dsimp [Q] at hrc hpos; omega
    have prim : f.IsPrimitivePolynomial := ⟨hf,hirr,by simpa [K,Q,deg] using hroot⟩
    refine ⟨⟨⟨f,prim,deg⟩,g⟩,Subtype.ext (Units.ext ?_)⟩
    exact hg
  have e := Equiv.ofBijective funU ⟨fun a b h => inj (congrArg (fun u : U => (u.1 : E)) h),surj⟩
  have (f : P) : Finite (H f) := (Nat.card_pos_iff.mp (by rwa [cardH, Nat.pos_iff_ne_zero])).2
  let := Fintype.ofFinite P
  let := Fintype.ofFinite E
  have hU : Fintype.card Eˣ = Q := by
    rw [Fintype.card_eq_nat_card, Nat.card_units,GaloisField.card p n hn]
  calc
    n * Nat.card P = Nat.card (Σ f : P, H f) := by
      rw [Nat.card_sigma]; simp [cardH,Nat.card_eq_fintype_card,mul_comm]
    _ = Nat.card U := Nat.card_congr e
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact IsCyclic.card_orderOf_eq_totient (hU ▸ dvd_rfl)

end Polynomial
