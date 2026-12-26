/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Simultaneous generators for products of finite fields

## References

* J. S. Milne, *Fields and Galois Theory*, Chapter 8.
-/
namespace FiniteField
open Function MvPolynomial Ideal Module
open scoped BigOperators
variable {k L : Type*} [Field k] [Field L] [Algebra k L] {m r : ℕ}
private abbrev V (L : Type*) (m : ℕ) :=
  Fin m → L

private abbrev ev (k : Type*) [Field k] {L : Type*} [CommRing L] [Algebra k L] {m : ℕ}
    (v : V L m) :=
  aeval (R := k) v

private abbrev gen (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L] {m : ℕ}
    (v : V L m) :=
  Surjective (ev k v)

private noncomputable abbrev kern (k : Type*) [Field k] {L : Type*} [Field L]
    [Algebra k L] {m : ℕ} (v : V L m) :=
  RingHom.ker (ev k v).toRingHom

private lemma evComm (g : Gal(L/k)) (v : V L m) :
    g.toAlgHom.comp (ev k v) = ev k (g ∘ v) :=
  MvPolynomial.algHom_ext fun j => by simp [ev]

private lemma kerOrbit {u v : V L m} (hu : gen k u) (hv : gen k v) :
    kern k u = kern k v ↔ ∃ g : Gal(L/k), g ∘ u = v := by
  constructor
  · intro e
    let a : (MvPolynomial (Fin m) k ⧸ kern k u) ≃ₐ[k] L :=
      Ideal.quotientKerAlgEquivOfSurjective (f := ev k u) hu
    let b : (MvPolynomial (Fin m) k ⧸ kern k v) ≃ₐ[k] L :=
      Ideal.quotientKerAlgEquivOfSurjective (f := ev k v) hv
    let c := Ideal.quotientEquivAlgOfEq k e
    refine ⟨(a.symm.trans c).trans b, funext fun j => ?_⟩
    have h : a (Ideal.Quotient.mk _ (X j)) = u j := aeval_X u j
    rw [Function.comp_apply, ← h]
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]; exact aeval_X v j
  · rintro ⟨g, rfl⟩; ext f; change ev k u f = 0 ↔ ev k (g ∘ u) f = 0; rw [← evComm]
    change _ ↔ g (ev k u f) = 0; simp

private abbrev flip (v : Fin r → V L m) (j : Fin m) (i : Fin r) :=
  v i j

private lemma evFlip (v : Fin r → V L m) (f : MvPolynomial (Fin m) k) (i : Fin r) :
    ev k (flip v) f i = ev k (v i) f := by
  have e : (Pi.evalAlgHom k (fun _ : Fin r => L) i).comp (ev k (flip v)) = ev k (v i) :=
    MvPolynomial.algHom_ext fun j => by simp [ev, flip]
  exact DFunLike.congr_fun e f

private lemma crt (v : Fin r → V L m) :
    Surjective (ev k (flip v)) ↔ (∀ i, gen k (v i)) ∧ Injective (fun i => kern k (v i)) := by
  classical
  constructor
  · intro sur; refine ⟨fun i y => ?_, ?_⟩
    · obtain ⟨f, h⟩ := sur (fun _ => y)
      exact ⟨f, (evFlip v f i).symm.trans (congrFun h i)⟩
    · intro i j eq; by_contra ne; obtain ⟨f, hf⟩ := sur (Pi.single j 1)
      have a := (evFlip v f i).symm.trans (congrFun hf i)
      have b := (evFlip v f j).symm.trans (congrFun hf j)
      rw [Pi.single_eq_of_ne ne] at a; rw [Pi.single_eq_same] at b
      have h : f ∈ kern k (v i) := a; change kern k (v i) = kern k (v j) at eq
      rw [eq] at h; exact one_ne_zero (b.symm.trans h)
  · rintro ⟨row, diff⟩ w; choose f hf using fun i => row i (w i)
    have mx (i) := RingHom.ker_isMaximal_of_surjective (ev k (v i)).toRingHom (row i)
    obtain ⟨g, h⟩ :=
      Ideal.exists_forall_sub_mem_ideal (I := fun i => kern k (v i))
        (fun i j ij => Ideal.isCoprime_of_isMaximal (diff.ne ij)) f
    refine ⟨g, funext fun i => ?_⟩; rw [evFlip, ← hf i]; apply sub_eq_zero.mp
    rw [← map_sub]; exact h i

private abbrev Good (k L : Type*) [Field k] [Field L] [Algebra k L] (m : ℕ) :=
  { v : V L m // gen k v }

private noncomputable abbrev Lab (k L : Type*) [Field k] [Field L] [Algebra k L]
    (m : ℕ) :=
  Set.range (fun v : Good k L m => kern k v.val)

private lemma param :
    ∃ e : Good k L m ≃ Lab k L m × Gal(L/k), ∀ v, kern k v.val = (e v).1.val := by
  classical
  let rep (j : Lab k L m) := j.property.choose
  have rker (j : Lab k L m) : kern k (rep j).val = j.val := j.property.choose_spec
  let fn (w : Lab k L m × Gal(L/k)) : Good k L m :=
    ⟨w.2 ∘ (rep w.1).val, by
      change Surjective (ev k (w.2 ∘ _)); rw [← evComm]
      exact w.2.surjective.comp (rep w.1).2⟩
  have label (w) : kern k (fn w).val = w.1.val := by
    rw [← rker]
    exact ((kerOrbit (rep w.1).2 (fn w).2).mpr ⟨w.2, rfl⟩).symm
  have inj : Injective fn := by
    rintro ⟨j, g⟩ ⟨l, h⟩ e
    have same : j = l :=
      Subtype.ext
        ((label _).symm.trans
          ((congrArg (fun v : Good k L m => kern k v.val) e).trans (label _)))
    subst l; congr 1; apply AlgEquiv.ext; intro x; obtain ⟨f, rfl⟩ := (rep j).2 x
    have ev := congrArg Subtype.val e; change g ∘ (rep j).val = h ∘ (rep j).val at ev
    have z := congrArg (fun t => (FiniteField.ev k t) f) ev; rwa [← evComm, ← evComm] at z
  have sur : Surjective fn := by
    intro v; let j : Lab k L m := ⟨kern k v.val, v, rfl⟩
    obtain ⟨g, hg⟩ := (kerOrbit (rep j).2 v.2).mp (rker j); exact ⟨(j, g), Subtype.ext hg⟩
  let e := Equiv.ofBijective fn ⟨inj, sur⟩; refine ⟨e.symm, fun v => ?_⟩
  have eq := label (e.symm v)
  rwa [show fn (e.symm v) = v from e.apply_symm_apply _] at eq

private noncomputable def pc (k L : Type*) [Field k] [Field L] [Algebra k L] (r m : ℕ) :=
  Nat.card { w : Fin r → V L m // Surjective (ev k (flip w)) }

private lemma counts [Finite L] [Finite k] :
    let M := Nat.card (Lab k L m)
    let d := Module.finrank k L
    Nat.card (Good k L m) = M * d ∧ pc k L r m = M.descFactorial r * d ^ r := by
  classical
  intro M d; have kft := Fintype.ofFinite k; have lft := Fintype.ofFinite L
  let P := Good k L m; let I := Lab k L m; let G := Gal(L/k)
  have gcard : Nat.card G = d := IsGalois.card_aut_eq_finrank k L
  obtain ⟨e, he⟩ := param (k := k) (L := L) (m := m)
  refine ⟨(Nat.card_congr e).trans (by rw [Nat.card_prod, gcard]), ?_⟩
  let T := { w : Fin r → V L m // Surjective (ev k (flip w)) }
  let f (w : T) (i : Fin r) : P := ⟨w.val i, ((crt w.val).mp w.2).1 i⟩
  let send (w : T) : (Fin r ↪ I) × (Fin r → G) :=
    (⟨fun i => (e (f w i)).1, by
        intro i j h; apply ((crt w.val).mp w.2).2
        exact (he (f w i)).trans ((congrArg Subtype.val h).trans (he (f w j)).symm)⟩,
      fun i => (e (f w i)).2)
  have inj : Injective send := by
    intro u v eq; apply Subtype.ext; funext i
    have eq' : e (f u i) = e (f v i) :=
      Prod.ext (congrArg (fun x : (Fin r ↪ I) × (Fin r → G) => x.1 i) eq)
        (congrArg (fun x : (Fin r ↪ I) × (Fin r → G) => x.2 i) eq)
    exact congrArg Subtype.val (e.injective eq')
  have onto : Surjective send := by
    rintro ⟨a, b⟩; let w (i : Fin r) := e.symm (a i, b i)
    have key (i) : kern k (w i).val = (a i).val := by
      rw [he]
      change ((e (e.symm _)).1).val = _; rw [e.apply_symm_apply]
    let v : T :=
      ⟨fun i => (w i).val,
        (crt _).mpr
          ⟨fun i => (w i).2, fun i j eq =>
            a.injective (Subtype.ext ((key i).symm.trans (eq.trans (key j))))⟩⟩
    exact
      ⟨v,
        Prod.ext
          (Function.Embedding.ext fun i =>
            congrArg Prod.fst (e.apply_symm_apply (a i, b i)))
          (funext fun i => congrArg Prod.snd (e.apply_symm_apply (a i, b i)))⟩
  change Nat.card T = _
  rw [Nat.card_congr (Equiv.ofBijective send ⟨inj, onto⟩), Nat.card_prod, Nat.card_fun,
    gcard, Nat.card_fin]
  congr 1; let iFt := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
  simp only [M, I, Nat.card_eq_fintype_card]

private noncomputable abbrev TField (k : Type*) [Field k] {L : Type*} [Field L]
    [Algebra k L] (v : V L m) :=
  IntermediateField.adjoin k (Set.range v)

private noncomputable abbrev deg (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L]
    (v : V L m) :=
  Module.finrank k (TField k v)

private lemma full [Finite L] (v : V L m) : gen k v ↔ deg k v = Module.finrank k L := by
  change Surjective (ev k v) ↔ _; rw [← AlgHom.range_eq_top, aeval_range]
  have eq : Algebra.adjoin k (Set.range v) = (TField k v).toSubalgebra :=
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
        (fun x _ => Algebra.IsAlgebraic.isAlgebraic x)).symm
  rw [eq]; change _ ↔ _; constructor
  · intro h
    have z : TField k v = ⊤ := by apply IntermediateField.toSubalgebra_injective; exact h
    change finrank k (TField k v) = _; rw [z, IntermediateField.finrank_top']
  · intro h
    have z : TField k v = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_le le_top
        (by rw [IntermediateField.finrank_top']; exact h.ge)
    rw [z]; rfl

private lemma fixedDeg [Fintype k] [Finite L] (v : V L m) (n : ℕ) :
    (∀ j, (v j) ^ (Fintype.card k ^ n) = v j) ↔ deg k v ∣ n := by
  let S := TField k v; let φ := frobeniusAlgEquivOfAlgebraic k S
  have val (x : S) : (φ ^ n) x = x ^ (Fintype.card k ^ n) := by
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]
  rw [show deg k v = orderOf φ from (orderOf_frobeniusAlgEquivOfAlgebraic k S).symm,
    orderOf_dvd_iff_pow_eq_one]
  have vr (j : Fin m) : v j ∈ S := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  constructor
  · intro h; apply AlgEquiv.ext; intro x; apply Subtype.ext
    let g : S →ₐ[k] L := S.val.comp (φ ^ n).toAlgHom
    have eqg : g = S.val :=
      IntermediateField.adjoin_algHom_ext k fun y hy => by
        obtain ⟨j, rfl⟩ := hy
        change ((φ ^ n) ⟨v j, vr j⟩).val = v j; rw [val]; exact h j
    exact DFunLike.congr_fun eqg x
  · intro h j; have e := val ⟨v j, vr j⟩; rw [h] at e; exact (congrArg Subtype.val e).symm

open _root_.Polynomial in
private lemma fixedCard [Fintype k] [Finite L] (n : ℕ) (hn : 0 < n)
    (dvd : n ∣ Module.finrank k L) :
    Nat.card { x : L // x ^ (Fintype.card k ^ n) = x } = Fintype.card k ^ n := by
  classical
  let _finiteGeneratorCountFintype := Fintype.ofFinite L
  let q := Fintype.card k; let d := Module.finrank k L
  let f (i : ℕ) : L[X] := Polynomial.X ^ (q ^ i) - Polynomial.X
  have big : (f d).Splits := by
    change
      _root_.Polynomial.Splits
        ((Polynomial.X : Polynomial L) ^ ((Fintype.card k) ^ (Module.finrank k L)) -
          Polynomial.X)
    rw [← Module.card_eq_pow_finrank]
    simpa only [Nat.card_eq_fintype_card] using
      (_root_.Polynomial.splits_X_pow_nat_card_sub_X (K := L))
  have ni : 1 < q ^ n := Nat.one_lt_pow hn.ne' Fintype.one_lt_card
  have di : 1 < q ^ d :=
    Nat.one_lt_pow (Nat.ne_of_gt Module.finrank_pos) Fintype.one_lt_card
  have spl :=
    big.of_dvd (Polynomial.X_pow_sub_X_ne_zero di)
      (dvd_pow_pow_sub_self_of_dvd (r := (Polynomial.X : L[X])) (p := q) dvd)
  obtain ⟨p, char, z, hp, card⟩ := FiniteField.card' k
  let pf : Fact p.Prime := ⟨hp⟩
  have hc : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hz : (z : ℕ) ≠ 0 := by
    intro h; rw [h, pow_zero] at card
    exact Fintype.one_lt_card.ne card.symm
  have hdiv : p ∣ q ^ n := by
    change p ∣ (Fintype.card k) ^ n; rw [card]
    exact (dvd_pow_self p hz).trans (dvd_pow_self _ hn.ne')
  have sq := galois_poly_separable (K := L) p (q ^ n) hdiv
  have eq : (f n).rootSet L = {x : L | x ^ (q ^ n) = x} := by
    ext x
    simp [_root_.Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_X_ne_zero ni), f,
      sub_eq_zero]
  change Nat.card ↥({x : L | x ^ (q ^ n) = x}) = _
  rw [← eq, Nat.card_eq_fintype_card,
    _root_.Polynomial.card_rootSet_eq_natDegree sq (by simpa using spl)]
  exact Polynomial.natDegree_X_pow_sub_X ni

private lemma inversion [Fintype k] [Finite L] (m : ℕ) :
    let d := finrank k L
    let q := Fintype.card k
    (∑ z ∈ d.divisorsAntidiagonal,
        (ArithmeticFunction.moebius z.1 : ℤ) * (q : ℤ) ^ (z.2 * m)) =
      Nat.card (Good k L m) := by
  classical
  intro d q; let num (e : ℕ) := Nat.card { v : V L m // deg k v = e }
  have formula (n : ℕ) (hn : 0 < n) (hd : n ∣ d) :
    ∑ e ∈ n.divisors, num e = q ^ (n * m) := by
    let U := { v : V L m // deg k v ∣ n }
    let T := (e : n.divisors) × { v : V L m // deg k v = e.val }
    let a : T ≃ U :=
      { toFun := fun ⟨e, v⟩ => ⟨v.val, by rw [v.2]; exact (Nat.mem_divisors.mp e.2).1⟩,
        invFun := fun v =>
          ⟨⟨deg k v.val, Nat.mem_divisors.mpr ⟨v.2, hn.ne'⟩⟩, v.val, rfl⟩,
        left_inv := by rintro ⟨⟨e, he⟩, v, h⟩; change deg k v = e at h; subst e; rfl,
        right_inv := fun _ => rfl }
    let b : U ≃ (Fin m → { x : L // x ^ (q ^ n) = x }) :=
      { toFun := fun v j => ⟨v.val j, (fixedDeg v.val n).mpr v.2 j⟩,
        invFun := fun w => ⟨fun j => (w j).val, (fixedDeg _ n).mp fun j => (w j).2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have cc := Nat.card_congr (a.trans b)
    rw [Nat.card_sigma, Nat.card_fun, Nat.card_fin, fixedCard n hn hd, ← pow_mul] at cc
    rw [← Finset.sum_attach n.divisors num]; exact cc
  have eq :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f := fun n => (num n : ℤ)) (g :=
          fun n => (q : ℤ) ^ (n * m)) {n | n ∣ d} (fun _ _ h t => h.trans t)).mp
      (by intro n hn hd; exact_mod_cast formula n hn hd) d Module.finrank_pos (dvd_refl d)
  convert eq using 1
  exact_mod_cast
    (Nat.card_congr (Equiv.subtypeEquivRight (full (k := k) (L := L) (m := m))))

/-- **Generating a product of finite fields by simultaneous Frobenius orbits.**
Let $k$ be a finite field with $q$ elements and $L/k$ an extension of degree $d$. Elements
$w_1,\dots,w_m$ of $L^r$ generate $L^r$ as a $k$-algebra exactly when each of the $r$ coordinate
families generates $L$ and no two of them are conjugate under a common power of Frobenius. If
$dM=\sum_{e\mid d}\mu(e)\,q^{md/e}$, the number of generating families is
$M(M-1)\cdots(M-r+1)\,d^r$. For $L=\mathbb F_4$, $k=\mathbb F_2$ and $r=2$ there are $120$
generating pairs and no single generator.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10, after Corollary 8.8, Remark 8.12 and §§8.14–15, pp. 107–109. The finite-field criterion, Möbius count and numerical specialization are derived here.
-/
public theorem finite_field_product_generators_by_frobenius_orbits (k L : Type*) [Field k]
    [Field L] [Algebra k L] [Fintype k] [Finite L] (m r : ℕ) :
    let d := finrank k L
    let q := Fintype.card k
    let generates (w : Fin r → Fin m → L) :=
      Algebra.adjoin k (Set.range (fun j i => w i j)) = ⊤
    (∀ w,
        generates w ↔
          (∀ i, Algebra.adjoin k (Set.range (w i)) = ⊤) ∧
            ∀ i j : Fin r, i ≠ j → ∀ n : ℕ, ¬∀ h, w i h ^ (q ^ n) = w j h) ∧
      ∃ M : ℕ,
        (M : ℤ) * d =
            ∑ z ∈ d.divisorsAntidiagonal,
              (ArithmeticFunction.moebius z.1 : ℤ) * (q : ℤ) ^ (z.2 * m) ∧
          Nat.card { w // generates w } = M.descFactorial r * d ^ r ∧
            ((q = 2 ∧ d = 2 ∧ r = 2) →
              (m = 1 → Nat.card { w // generates w } = 0) ∧
                (m = 2 → Nat.card { w // generates w } = 120)) := by
  classical
  intro d q generates
  have eq (w : Fin r → V L m) : generates w ↔ Surjective (ev k (flip w)) := by
    change Algebra.adjoin k _ = _ ↔ _
    rw [← MvPolynomial.aeval_range, AlgHom.range_eq_top]
  have degCount := counts (k := k) (L := L) (m := m) (r := r)
  let M := Nat.card (Lab k L m)
  have cc : Nat.card { w // generates w } = M.descFactorial r * d ^ r :=
    (Nat.card_congr (Equiv.subtypeEquivRight eq)).trans degCount.2
  have inv := inversion (k := k) (L := L) m
  have md :
    (M : ℤ) * d =
      ∑ z ∈ d.divisorsAntidiagonal,
        (ArithmeticFunction.moebius z.1 : ℤ) * (q : ℤ) ^ (z.2 * m) :=
    by rw [inv, degCount.1]; norm_cast
  refine ⟨?_, M, md, cc, ?_⟩
  · intro w; rw [eq, crt]; simp_rw [← MvPolynomial.aeval_range, AlgHom.range_eq_top]
    constructor
    · rintro ⟨hr, hi⟩; refine ⟨hr, ?_⟩; intro i j ij n e; apply ij; apply hi
      apply (kerOrbit (hr i) (hr j)).mpr; use (frobeniusAlgEquivOfAlgebraic k L) ^ n
      funext h; change ((frobeniusAlgEquivOfAlgebraic k L) ^ n) (w i h) = _
      rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate]; exact e h
    · rintro ⟨hr, dis⟩; refine ⟨hr, ?_⟩; intro i j h; by_contra ij
      obtain ⟨g, hg⟩ := (kerOrbit (hr i) (hr j)).mp h
      obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k L).2 g
      apply dis i j ij n; intro t; have z := congrFun hg t
      simpa only [Function.comp_apply, AlgEquiv.coe_pow,
        coe_frobeniusAlgEquivOfAlgebraic_iterate] using z
  · rintro ⟨hq, hd, hr⟩; rw [hq, hd] at md; rw [cc, hr, hd]; constructor
    · intro hm; rw [hm] at md
      norm_num [show Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} by decide,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two] at md
      have hM : M = 1 := by omega
      rw [hM]; decide
    · intro hm; rw [hm] at md
      norm_num [show Nat.divisorsAntidiagonal 2 = {(1, 2), (2, 1)} by decide,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two] at md
      have hM : M = 6 := by omega
      rw [hM]; decide


end FiniteField
