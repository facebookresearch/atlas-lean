/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.RingTheory.Conductor
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # The cyclic quartic order obtained by identifying two primes above eleven -/

namespace MetaMathlibExt
open Polynomial Module NumberField IntermediateField Ideal
private abbrev q {S : Type*} [Ring S] (x : S) :=
  x ^ 4 + 5 * x + 5

private lemma powers {S : Type*} [CommRing S] (z : S)
    (H : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0) :
    let x := z ^ 2 - z
    x ^ 2 = -1 - z - 3 * z ^ 3 ∧
      x ^ 3 = -6 - 2 * z - 3 * z ^ 2 - 4 * z ^ 3 ∧
        q x = 0 ∧ 11 * z = -14 - 9 * x + 4 * x ^ 2 - 3 * x ^ 3 := by
  intro x; dsimp only [x, q]; refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination H
  · linear_combination (z ^ 2 - 4 * z + 6) * H
  · linear_combination (z ^ 4 - 5 * z ^ 3 + 10 * z ^ 2 - 10 * z + 5) * H
  · linear_combination (3 * z ^ 2 - 12 * z + 14) * H

private lemma lin {S : Type*} [CommRing S] (z : S) (h : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0)
    (a b c d : ℤ) (m : ℤ) (H : b + c + 7 * d = 11 * m) :
    (a : S) + b * z + c * z ^ 2 + d * z ^ 3 ∈ Algebra.adjoin ℤ {z ^ 2 - z} := by
  let x := z ^ 2 - z; let A := Algebra.adjoin ℤ { x };
  have xA : x ∈ A := Algebra.subset_adjoin (by simp)
  have eq :
    (a : S) + b * z + c * z ^ 2 + d * z ^ 3 =
      ((a - 14 * m + 9 * d : ℤ) : S) + ((c - 9 * m + 6 * d : ℤ) : S) * x +
          ((4 * m - 3 * d : ℤ) : S) * x ^ 2 +
        ((2 * d - 3 * m : ℤ) : S) * x ^ 3 := by
    obtain ⟨e, f, _, _⟩ := powers z h;
    rw [e, f]; dsimp only [x]; push_cast
    have T := congrArg (Int.cast : ℤ → S) H; push_cast at T; linear_combination z * T
  rw [eq];
  exact
    A.add_mem
      (A.add_mem (A.add_mem (A.intCast_mem _) (A.mul_mem (A.intCast_mem _) xA))
        (A.mul_mem (A.intCast_mem _) (A.pow_mem xA _)))
      (A.mul_mem (A.intCast_mem _) (A.pow_mem xA _))

private lemma diagonal {S : Type*} [CommRing S] (z : S) (a b : S →+* ZMod 11) (A : a z = 3)
    (B : b z = 9) (O : Subalgebra ℤ S) (mem : ∀ x : S, x ∈ O ↔ a x = b x) :
    let I := RingHom.ker a;
    let J := RingHom.ker b
    I.IsMaximal ∧
      J.IsMaximal ∧
        I ≠ J ∧
          O.toSubring.toAddSubgroup.index = 11 ∧
            (∀ x : S, x ∈ I * J ↔ ∀ y : S, x * y ∈ O) ∧
              Function.Surjective (a.prod b) ∧
                (∃ e : S ⧸ (I * J) ≃+* ZMod 11 × ZMod 11,
                    ∀ x : S, e (Ideal.Quotient.mk _ x) = (a x, b x)) ∧
                  (a.prod b) '' (O : Set S) = {t | t.1 = t.2} := by
  classical
  let primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P := a.prod b; let I := RingHom.ker a; let J := RingHom.ker b;
  let k := a.toAddMonoidHom - b.toAddMonoidHom
  have sur : Function.Surjective P := by
    rintro ⟨u, v⟩; let d : ZMod 11 := 2 * (v - u); let c := u - 3 * d
    refine ⟨(c.val : S) + (d.val : S) * z, Prod.ext ?_ ?_⟩
    · change a (_ + _ * z) = u;
      simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, A]; dsimp [c]; ring
    · change b (_ + _ * z) = v;
      simp only [map_add, map_mul, map_natCast, ZMod.natCast_zmod_val, B]; dsimp [c, d];
      linear_combination (v - u) * (by decide : (11 : ZMod 11) = 0)
  have sa : Function.Surjective a := fun y ↦ by
    obtain ⟨x, E⟩ := sur (y, 0);
    exact ⟨x, congrArg Prod.fst E⟩
  have sb : Function.Surjective b := fun y ↦ by
    obtain ⟨x, E⟩ := sur (0, y);
    exact ⟨x, congrArg Prod.snd E⟩
  obtain ⟨v, V⟩ := sur (1, 0); have one : a v = 1 := congrArg Prod.fst V;
  have zero : b v = 0 := congrArg Prod.snd V
  have ij : I ≠ J := fun E ↦ by
    have H : v ∈ I := E ▸ (show v ∈ J from zero);
    exact (one_ne_zero : (1 : ZMod 11) ≠ 0) (one.symm.trans H)
  have cop : I ⊔ J = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr;
    rw [show (1 : S) = (1 - v) + v by ring];
    exact
      Ideal.add_mem _
        (Ideal.mem_sup_left (show 1 - v ∈ I by change a (1 - v) = 0; simp [one]))
        (Ideal.mem_sup_right zero)
  have prod : I * J = RingHom.ker P := by
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr cop)]; ext x;
    exact ⟨fun ⟨h, k⟩ ↦ Prod.ext h k, fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
  have equal : O.toSubring.toAddSubgroup = k.ker := by
    ext x;
    exact (mem x).trans sub_eq_zero.symm
  have onto : Function.Surjective k := by
    intro z; obtain ⟨x, E⟩ := sur (z, 0); use x;
    change a x - b x = z;
    rw [show a x = z from congrArg Prod.fst E, show b x = 0 from congrArg Prod.snd E,
      sub_zero]
  refine
    ⟨RingHom.ker_isMaximal_of_surjective a sa, RingHom.ker_isMaximal_of_surjective b sb, ij,
      ?_, ?_, sur, ?_, ?_⟩
  · rw [equal, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto,
      AddSubgroup.card_top, Nat.card_zmod]
  · intro x; rw [prod]; constructor
    · intro h y; have A : a x = 0 := congrArg Prod.fst h;
      have B : b x = 0 := congrArg Prod.snd h; apply (mem _).mpr; simp [A, B]
    · intro h; have E := (mem _).mp (h 1); simp only [mul_one] at E;
      have Z := (mem _).mp (h v); simp only [map_mul, one, zero, mul_one, mul_zero] at Z;
      exact Prod.ext Z (E.symm.trans Z)
  · rw [prod]; exact ⟨RingHom.quotientKerEquivOfSurjective sur, by intro x; rfl⟩
  · ext ⟨u, v⟩; constructor
    · rintro ⟨x, H, E⟩;
      exact (congrArg Prod.fst E).symm.trans (((mem _).mp H).trans (congrArg Prod.snd E))
    · intro H; change u = v at H; subst v; obtain ⟨x, E⟩ := sur (u, u);
      refine ⟨x, (mem _).mpr ((congrArg Prod.fst E).trans (congrArg Prod.snd E).symm), E⟩

/-- **Two residue maps determine a cyclic quartic order of index eleven.**
If $ζ$ is a primitive fifth root of unity and $θ=ζ²-ζ$, then $θ$ has minimal polynomial
$X⁴+5X+5$ and generates the fifth cyclotomic field. In its ring of integers, the two primes
where $ζ$ reduces to 3 and 9 have product equal to the conductor of the order generated by $θ$.
Reduction identifies the quotient of the integer ring with a product of two copies of the field
of eleven elements. The image of the order is the diagonal, and its additive index is eleven.

Source: K. Conrad, [*Galois groups of cubics and quartics*](https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquartic.pdf),
Table 9, p. 13 and Example A.2, pp. 17–18. The cyclotomic generator and order are derived here. -/
public theorem the_two_primes_glued_by_the_cyclic_quartic_order_of_index_eleven {K : Type*}
    [Field K] [CharZero K] [IsCyclotomicExtension { 5 } ℚ K] (ζ : K)
    (hζ : IsPrimitiveRoot ζ 5) :
    let z := hζ.toInteger;
    let θ := z ^ 2 - z;
    let O := Algebra.adjoin ℤ { θ }
    minpoly ℚ (θ : K) = X ^ 4 + 5 * X + 5 ∧
      ℚ⟮(θ : K)⟯ = ⊤ ∧
        O.toSubring.toAddSubgroup.index = 11 ∧
          ∃ a b : 𝓞 K →+* ZMod 11,
            a z = 3 ∧
              b z = 9 ∧
                (∀ y : 𝓞 K, y ∈ O ↔ a y = b y) ∧
                  (RingHom.ker a).IsMaximal ∧
                    (RingHom.ker b).IsMaximal ∧
                      RingHom.ker a ≠ RingHom.ker b ∧
                        conductor ℤ θ = RingHom.ker a * RingHom.ker b ∧
                          (∃ e : 𝓞 K ⧸ conductor ℤ θ ≃+* ZMod 11 × ZMod 11,
                              ∀ y : 𝓞 K, e (Ideal.Quotient.mk _ y) = (a y, b y)) ∧
                            (a.prod b) '' (O : Set (𝓞 K)) = {t | t.1 = t.2} := by
  classical
  let finiteCyclotomic : FiniteDimensional ℚ K := (hζ.powerBasis ℚ).finite
  intro z θ O; let P := hζ.integralPowerBasis;
  have gen : P.gen = z := hζ.integralPowerBasis_gen
  have dim : P.dim = 4 := hζ.integralPowerBasis_dim.trans (by decide)
  have mp : minpoly ℤ P.gen = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    have Z : z ^ 5 = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
    have H : z ≠ 1 := hζ.toInteger_isPrimitiveRoot.ne_one (by decide)
    have ann : aeval P.gen (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) = 0 := by
      simp only [map_add, map_pow, map_one, aeval_X, gen]
      exact
        (mul_eq_zero.mp
              (show (z - 1) * (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = 0 by
                linear_combination Z)).resolve_left
          (sub_ne_zero.mpr H)
    symm;
    apply
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (RingOfIntegers.isIntegral _))
        (by monicity!) (minpoly.isIntegrallyClosed_dvd (RingOfIntegers.isIntegral _) ann)
    rw [P.natDegree_minpoly, dim]; compute_degree
  have rel : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 := by
    have Q := minpoly.aeval ℤ P.gen;
    rw [mp] at Q; simpa only [map_add, map_pow, map_one, aeval_X, gen] using Q
  obtain ⟨_, _, ann, inv⟩ := powers z rel
  have top : ℚ⟮(θ : K)⟯ = ⊤ := by
    let A := ℚ⟮(θ : K)⟯; let x : A := ⟨θ, mem_adjoin_simple_self ℚ (θ : K)⟩
    let y : A := (-14 - 9 * x + 4 * x ^ 2 - 3 * x ^ 3) / 11
    have h : (y : K) = ζ := by
      have e := congrArg (fun z : 𝓞 K ↦ (z : K)) inv;
      change 11 * ζ = -14 - 9 * (θ : K) + 4 * (θ : K) ^ 2 - 3 * (θ : K) ^ 3 at e;
      change ((-14 - 9 * (θ : K) + 4 * (θ : K) ^ 2 - 3 * (θ : K) ^ 3) : K) / 11 = ζ;
      linear_combination -e / 11
    have mem : ζ ∈ A := h ▸ y.property
    have H := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ
    have le := Algebra.adjoin_le (S := A.toSubalgebra) (Set.singleton_subset_iff.mpr mem)
    rw [H] at le; exact top_unique (fun z _ ↦ le (show z ∈ (⊤ : Subalgebra ℚ K) from trivial))
  have min : minpoly ℚ (θ : K) = q X := by
    have ev := congrArg (fun z : 𝓞 K ↦ (z : K)) ann
    have M : (q (X : ℚ[X])).Monic := by dsimp [q]; monicity!
    symm;
    apply
      eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K))) M
    · apply minpoly.dvd; simp only [q, map_add, map_mul, map_pow, map_ofNat, aeval_X];
      exact ev
    · rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : K)), top,
        finrank_top',
        IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat (by decide : 0 < 5))];
      dsimp only [q]; compute_degree; decide
  have lift (r : ZMod 11) (H : r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = 0) :
    ∃ a : 𝓞 K →+* ZMod 11, a z = r := by
    have ev : aeval r (minpoly ℤ P.gen) = 0 := by rw [mp]; simpa using H
    exact ⟨(P.lift r ev).toRingHom, gen ▸ P.lift_gen r ev⟩
  obtain ⟨a, A⟩ := lift 3 (by decide); obtain ⟨b, B⟩ := lift 9 (by decide)
  have mem (y : 𝓞 K) : y ∈ O ↔ a y = b y := by
    constructor
    · intro h; apply Algebra.adjoin_induction (p := fun w _ ↦ a w = b w) _ _ _ _ h
      · rintro _ rfl; change a (z ^ 2 - z) = b (z ^ 2 - z);
        rw [map_sub, map_sub, map_pow, map_pow, A, B]; decide
      · intro r; simp
      · intro w v _ _ H J; simp [H, J]
      · intro w v _ _ H J; simp [H, J]
    · intro h; let e := P.basis.reindex (finCongr dim);
      have basis (i : Fin 4) : e i = z ^ i.val := by
        rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, gen]; rfl
      let c := e.repr y; have rep := e.sum_repr y; rw [Fin.sum_univ_four] at rep
      have rep' : y = (c 0 : 𝓞 K) + c 1 * z + c 2 * z ^ 2 + c 3 * z ^ 3 := by
        simpa [basis, zsmul_eq_mul, c, Fin.isValue] using rep.symm
      rw [rep', map_add, map_add, map_add, map_add, map_add, map_add] at h
      simp only [map_intCast, map_pow, map_mul, A, B] at h
      have W : ((c 1 + c 2 + 7 * c 3 : ℤ) : ZMod 11) = 0 := by
        push_cast;
        linear_combination
          (-2) * h -
            (by decide : (11 : ZMod 11) = 0) *
              (127 * (c 3 : ZMod 11) + 13 * (c 2 : ZMod 11) + (c 1 : ZMod 11))
      obtain ⟨m, E⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp W
      rw [rep']; exact lin z rel _ _ _ _ m E
  obtain ⟨mA, mB, diff, idx, cond, _, quot, diag⟩ := diagonal z a b A B O mem
  have eq : conductor ℤ θ = RingHom.ker a * RingHom.ker b := by ext x; exact (cond x).symm
  exact ⟨min, top, idx, a, b, A, B, mem, mA, mB, diff, eq, eq ▸ quot, diag⟩

end MetaMathlibExt
