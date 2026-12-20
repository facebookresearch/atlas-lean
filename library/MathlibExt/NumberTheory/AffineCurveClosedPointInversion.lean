/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic

/-!
# Closed points and extension-field counts on an affine plane curve

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV §9.
-/

namespace MvPolynomial
open Module
variable {p : ℕ} [Fact p.Prime]
private abbrev k (p : ℕ) := ZMod p
private abbrev P (p : ℕ) := MvPolynomial (Fin 2) (ZMod p)
private noncomputable abbrev J (f : P p) := Ideal.span {f}
private abbrev A (f : P p) := (P p) ⧸ J f
private abbrev pts (f : P p) (m : ℕ) := {x : Fin 2 → GaloisField p m // aeval x f = 0}
private abbrev Hom (f : P p) (m : ℕ) := A f →ₐ[k p] GaloisField p m
private abbrev Cpts (f : P p) (d : ℕ) :=
  {I : Ideal (A f) // I.IsMaximal ∧ finrank (k p) (A f ⧸ I) = d}
private noncomputable def ev {f : P p} {m : ℕ} (x : pts f m) : Hom f m :=
  Ideal.Quotient.liftₐ (J f) (aeval x.val) (fun a ha => by
    have hd := Ideal.mem_span_singleton.mp ha; obtain ⟨z,rfl⟩ := hd
    rw [map_mul,x.2,zero_mul])
private noncomputable def points (f : P p) (m : ℕ) : pts f m ≃ Hom f m := by
  let mk := Ideal.Quotient.mkₐ (k p) (J f)
  let co (h : Hom f m) := fun i : Fin 2 => h (mk (X i))
  have eq (h : Hom f m) : aeval (co h) = h.comp mk := (aeval_unique (h.comp mk)).symm
  let back (h : Hom f m) : pts f m := ⟨co h,by
    rw [eq]; change h ((Ideal.Quotient.mk (J f)) f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),map_zero]⟩
  refine {toFun := ev, invFun := back, left_inv := ?_, right_inv := ?_}
  · intro x; apply Subtype.ext; funext i; change (aeval x.val) (X i) = x.val i; exact aeval_X ..
  · intro h; apply AlgHom.ext; intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective (k p) (J f) y
    change aeval (co h) z = _; rw [eq]; rfl
private noncomputable def fib (f : P p) (m : ℕ) (I : Ideal (A f)) [I.IsMaximal] :
    {h : Hom f m // RingHom.ker h = I} ≃ ((A f ⧸ I) →ₐ[k p] GaloisField p m) := by
  let mk := Ideal.Quotient.mkₐ (k p) I
  let := Ideal.Quotient.field I
  let down (h : {h : Hom f m // RingHom.ker h = I}) := Ideal.Quotient.liftₐ I h.val
    (fun a ha => (RingHom.mem_ker).mp (show a ∈ RingHom.ker h.val by rw [h.2]; exact ha))
  let up (v : (A f ⧸ I) →ₐ[k p] GaloisField p m) : {h : Hom f m // RingHom.ker h = I} :=
    ⟨v.comp mk,by
      ext a; change v (mk a) = 0 ↔ a ∈ I
      rw [map_eq_zero]; exact Ideal.Quotient.eq_zero_iff_mem⟩
  refine {
    toFun := down
    invFun := up
    left_inv := fun _ => Subtype.ext (Ideal.Quotient.liftₐ_comp ..)
    right_inv := ?_ }
  intro h; ext z; obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective (k p) I z; rfl
private lemma ker_max {f : P p} {m : ℕ} (h : Hom f m) : (RingHom.ker h).IsMaximal := by
  let := RingHom.ker_isPrime h
  let : Finite (A f ⧸ RingHom.ker h) := Finite.of_injective _ (Ideal.kerLiftAlg_injective h)
  exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr
    (Finite.isField_of_domain (A f ⧸ RingHom.ker h))
private lemma counted {f : P p} (m : ℕ) (hm : 0 < m) (I : Ideal (A f)) (hi : I.IsMaximal) :
    Nat.card {h : Hom f m // RingHom.ker h = I} =
      if finrank (k p) (A f ⧸ I) ∣ m then finrank (k p) (A f ⧸ I) else 0 := by
  let := hi; let := Ideal.Quotient.field I
  let := finite_of_finite_type_of_isJacobsonRing (k p) (A f ⧸ I)
  let := Module.finite_of_finite (k p) (M := A f ⧸ I)
  rw [Nat.card_congr (fib f m I)]; split_ifs with h
  · apply FiniteField.natCard_algHom_of_finrank_dvd; rwa [GaloisField.finrank p hm.ne']
  · have : IsEmpty ((A f ⧸ I) →ₐ[k p] GaloisField p m) := ⟨fun g => h (by
      have hh := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨g⟩
      rwa [GaloisField.finrank p hm.ne'] at hh)⟩
    simp
private lemma closedDegreeDvd {f : P p} {m : ℕ} (hm : 0 < m) (h : Hom f m) :
    finrank (k p) (A f ⧸ RingHom.ker h) ∈ m.divisors := by
  let := ker_max h; let := Ideal.Quotient.field (RingHom.ker h)
  have d := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨Ideal.kerLiftAlg h⟩
  rw [GaloisField.finrank p hm.ne'] at d; exact Nat.mem_divisors.mpr ⟨d,hm.ne'⟩
private noncomputable def partition (f : P p) (m : ℕ) (hm : 0 < m) :
    Hom f m ≃ (Σ d : m.divisors, Σ I : Cpts f d.val, {h : Hom f m // RingHom.ker h = I.val}) where
  toFun h := ⟨⟨_,closedDegreeDvd hm h⟩,⟨_,ker_max h,rfl⟩,⟨h,rfl⟩⟩
  invFun h := h.2.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨d,hd⟩,⟨I,hi,hdeg⟩,⟨h,e⟩⟩
    change RingHom.ker h = I at e; subst I
    change finrank (k p) (A f ⧸ RingHom.ker h) = d at hdeg; subst d; rfl
private lemma finite_hom (f : P p) (m : ℕ) : Finite (Hom f m) := Finite.of_equiv _ (points f m)
private lemma finite_closed (f : P p) (d : ℕ) (hd : 0 < d) : Finite (Cpts f d) := by
  let := finite_hom f d
  let g (h : Hom f d) := RingHom.ker h
  have sur (I : Cpts f d) : Nonempty {h : Hom f d // g h = I.val} := by
    have c := counted (f := f) d hd I.val I.2.1; rw [I.2.2,ite_eq_left (dvd_refl d)] at c
    apply (Nat.card_pos_iff.mp ?_).1
    change 0 < Nat.card {h : Hom f d // RingHom.ker h = I.val}; rw [c]; exact hd
  exact Finite.of_injective (fun I => (sur I).some.val) (fun i j e => Subtype.ext
    ((sur i).some.2.symm.trans ((congrArg g e).trans (sur j).some.2)))
private lemma pointCount (f : P p) (m : ℕ) (hm : 0 < m) :
    Nat.card (pts f m) = ∑ d ∈ m.divisors, d * Nat.card (Cpts f d) := by
  classical
  let := finite_hom f m
  let (d : m.divisors) : Finite (Cpts f d.val) := finite_closed f _ (Nat.pos_of_mem_divisors d.2)
  let (d : m.divisors) : Fintype (Cpts f d.val) := Fintype.ofFinite _
  rw [Nat.card_congr (points f m),Nat.card_congr (partition f m hm),Nat.card_sigma]
  conv_rhs => rw [← Finset.sum_attach]
  change (∑ d : m.divisors, _) = ∑ d : m.divisors, _
  apply Finset.sum_congr rfl; intro d hd; rw [Nat.card_sigma]
  have eq (I : Cpts f d.val) : Nat.card {h : Hom f m // RingHom.ker h = I.val} = d.val := by
    rw [counted m hm I.val I.2.1,I.2.2,ite_eq_left (Nat.dvd_of_mem_divisors d.2)]
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_comm ..

/-- **Closed-point residue degrees determine, and are determined by, the plane curve point counts.**
Let $p$ be a prime, let $f\in\mathbb F_p[X,Y]$ be arbitrary (possibly zero or constant), and let
$R=\mathbb F_p[X,Y]/(f)$. For $m>0$ let $N_m$ be the number of zeros of $f$ in
$\mathbb F_{p^m}^2$, and for $d>0$ let $c_d$ be the number of maximal ideals $M$ of $R$ of residue
degree $d$, that is, with $\dim_{\mathbb F_p} R/M=d$. Then:
* for every $d>0$ there are only finitely many maximal ideals of $R$ of residue degree $d$;
* for every $m>0$, evaluation gives a bijection $e$ from the zeros of $f$ in
  $\mathbb F_{p^m}^2$ onto the $\mathbb F_p$-algebra maps $R\to\mathbb F_{p^m}$, with $e(x)$
  sending the classes of $X$ and $Y$ to the two coordinates of $x$; and for each maximal ideal
  $M$ of $R$ of residue degree $d$, the number of zeros $x$ for which $e(x)$ has kernel $M$ is
  $d$ if $d\mid m$ and $0$ otherwise;
* for every $m>0$, $N_m=\sum_{d\mid m} d\,c_d$;
* for every $m>0$, $m\,c_m=\sum_{ab=m}\mu(a)\,N_b$, with $\mu$ the Möbius function.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV §9, proof of Proposition 9.8, pp. 153–154. The inverse formula is derived here.
The kernel count itself does not require nonsingularity. -/
public theorem affine_plane_curve_closed_point_degree_inversion (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) :
    let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span {f}
    let R := MvPolynomial (Fin 2) (ZMod p) ⧸ I
    let N := fun m : ℕ => Nat.card {x : Fin 2 → GaloisField p m // aeval x f = 0}
    let c := fun d : ℕ => Nat.card {M : Ideal R // M.IsMaximal ∧ finrank (ZMod p) (R ⧸ M) = d}
    (∀ d : ℕ, 0 < d → Finite {M : Ideal R // M.IsMaximal ∧ finrank (ZMod p) (R ⧸ M) = d}) ∧
      (∀ m : ℕ, 0 < m → ∃ e : {x : Fin 2 → GaloisField p m // aeval x f = 0} ≃
          (R →ₐ[ZMod p] GaloisField p m),
        (∀ x j, e x (Ideal.Quotient.mk I (X j)) = x.val j) ∧
        ∀ M : Ideal R, M.IsMaximal → let d := finrank (ZMod p) (R ⧸ M)
          Nat.card {x : {v : Fin 2 → GaloisField p m // aeval v f = 0} //
            RingHom.ker (e x) = M} = if d ∣ m then d else 0) ∧
      (∀ m : ℕ, 0 < m → N m = ∑ d ∈ m.divisors, d * c d) ∧
      ∀ m : ℕ, 0 < m → (m : ℤ) * c m = ∑ a ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius a.1 * (N a.2 : ℤ) := by
  classical
  intro I R N c; refine ⟨finite_closed f, ?_, pointCount f, ?_⟩
  · intro m hm; let e := points f m; refine ⟨e, fun x j => aeval_X x.val j, ?_⟩
    intro M hM; let b := Equiv.subtypeEquiv e (p := fun x => RingHom.ker (e x) = M)
      (q := fun h => RingHom.ker h = M) (fun _ => Iff.rfl)
    exact (Nat.card_congr b).trans (counted m hm M hM)
  · have base (m : ℕ) (hm : 0 < m) : ∑ d ∈ m.divisors, (d : ℤ) * c d = (N m : ℤ) := by
      exact_mod_cast (pointCount f m hm).symm
    intro m hm; exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp base m hm).symm
end MvPolynomial
