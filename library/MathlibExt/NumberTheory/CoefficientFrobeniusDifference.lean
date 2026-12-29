/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# Frobenius difference equations on the unramified coefficient disc

## References

* J. S. Milne, *Class Field Theory*, I, Lemma 3.11.
-/
namespace PowerSeries
open Polynomial
variable (k : Type*) [Field k] [Fintype k]
private abbrev A :=
  AlgebraicClosure k

private noncomputable abbrev σ :=
  (FiniteField.frobeniusAlgHom k (A k)).toRingHom

private noncomputable abbrev Φ :=
  PowerSeries.map (σ k)

private lemma fixed (x : A k) : σ k x = x ↔ ∃ a : k, algebraMap k (A k) a = x := by
  let f := (Polynomial.X ^ Fintype.card k - Polynomial.X : k[X])
  have nz : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
  have spl : f.Splits := by
    apply Polynomial.splits_iff_card_roots.mpr; dsimp only [f]
    rw [FiniteField.roots_X_pow_card_sub_X,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact Fintype.one_lt_card),
      Polynomial.natDegree_X_pow]
    rfl
  have id := spl.roots_map (algebraMap k (A k)); dsimp only [f] at id
  rw [FiniteField.roots_X_pow_card_sub_X] at id
  constructor
  · intro h
    have root : x ∈ (f.map (algebraMap k (A k))).roots :=
      (Polynomial.mem_roots_map_of_injective (algebraMap k (A k)).injective nz).mpr
        (by simpa [f] using sub_eq_zero.mpr h)
    rw [show (f.map _).roots = _ from id] at root; simpa using root
  · rintro ⟨a, rfl⟩; exact (FiniteField.frobeniusAlgHom k (A k)).commutes a

private lemma scalar (c d : A k) : ∃ x : A k, σ k x - c * x = d := by
  let f : (A k)[X] :=
    Polynomial.X ^ (Fintype.card k) - (Polynomial.C c * Polynomial.X + Polynomial.C d)
  have lo : (Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree ≤ 1 := by
    compute_degree
  have dg : f.natDegree = Fintype.card k := by
    dsimp only [f]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (lo.trans_lt (by rw [Polynomial.natDegree_X_pow]; exact Fintype.one_lt_card)),
      Polynomial.natDegree_X_pow]
  obtain ⟨x, h⟩ :=
    IsAlgClosed.exists_root f
      (fun z =>
        by
        have zz : f.natDegree = 0 := by
          simpa [Polynomial.natDegree] using congrArg (WithBot.unbotD 0) z
        have := Fintype.one_lt_card (α := k); omega)
  exact
    ⟨x, by
      change x ^ Fintype.card k - c * x = d; have e := h
      rw [Polynomial.IsRoot.def] at e; simp [f] at e; linear_combination e⟩

private lemma coeffFixed (x : PowerSeries (A k)) :
    Φ k x = x ↔ ∃ a : PowerSeries k, PowerSeries.map (algebraMap k (A k)) a = x := by
  constructor
  · intro h
    have e (n : ℕ) : ∃ a : k, algebraMap k (A k) a = coeff n x :=
      (fixed k _).mp (by simpa [Φ, coeff_map] using congrArg (coeff n) h)
    choose a ha using e; exact ⟨PowerSeries.mk a, by ext n; simpa [coeff_map] using ha n⟩
  · rintro ⟨a, rfl⟩; ext n; simp only [Φ, coeff_map]
    exact (FiniteField.frobeniusAlgHom k (A k)).commutes _

private lemma solveAdd (b : PowerSeries (A k)) : ∃ x, Φ k x - x = b := by
  choose x hx using fun n => scalar k 1 (coeff n b)
  exact ⟨mk x, by ext n; simpa [Φ, coeff_map] using hx n⟩

private lemma solveMul (b : (PowerSeries (A k))ˣ) :
    ∃ x : (PowerSeries (A k))ˣ, Units.map (Φ k).toMonoidHom x / x = b := by
  let q := Fintype.card k
  have nq : 0 < q - 1 := by have := Fintype.one_lt_card (α := k); omega
  have c0 := (isUnit_iff_constantCoeff.mp b.isUnit).ne_zero
  obtain ⟨x0, eq⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff b.val) nq
  have nx : x0 ≠ 0 := by rintro rfl; rw [zero_pow nq.ne'] at eq; exact c0 eq.symm
  let pick (d : A k) := (scalar k (constantCoeff b.val) d).choose
  let x (n : ℕ) : A k :=
    Nat.strongRecOn n fun m prev =>
      if m = 0 then x0 else pick (∑ i : Fin m, prev i i.isLt * coeff (m - i.val) b.val)
  have step (n) :
    x n = if n = 0 then x0 else pick (∑ i : Fin n, x i.val * coeff (n - i.val) b.val) :=
    by unfold x; rw [Nat.strongRecOn_eq]
  have zx : x 0 = x0 := by rw [step]; simp
  let f := PowerSeries.mk x
  have u : IsUnit f :=
    isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr
        (by simpa [f, ← coeff_zero_eq_constantCoeff_apply, zx] using nx))
  refine ⟨u.unit, (div_eq_iff_eq_mul).mpr (Units.ext ?_)⟩; change Φ k f = b.val * f
  rw [mul_comm]; ext n
  rw [coeff_map, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [f, coeff_mk, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zx]; simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    change x0 ^ q = x0 * _; rw [show q = q - 1 + 1 by omega, pow_succ, eq, mul_comm]
  · have h :=
      (scalar k (constantCoeff b.val)
          (∑ i : Fin n, x i.val * coeff (n - i.val) b.val)).choose_spec
    change σ k (pick _) - _ * pick _ = _ at h; have st := step n
    simp only [hn, ite_false] at st; rw [← st] at h
    rw [Fin.sum_univ_eq_sum_range (fun i => x i * coeff (n - i) b.val) n] at h
    linear_combination h

private abbrev J (F : Type*) [Field F] (n : ℕ) :=
  PowerSeries F ⧸ Ideal.span {(PowerSeries.X : PowerSeries F) ^ n}

private noncomputable abbrev proj (F : Type*) [Field F] (n : ℕ) :=
  Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries F) ^ n})

private lemma jeq {F : Type*} [Field F] (n : ℕ) (a b : PowerSeries F) :
    proj F n a = proj F n b ↔ ∀ i : Fin n, coeff i.val a = coeff i.val b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp [sub_eq_zero, Fin.forall_iff]

private noncomputable def coords (F : Type*) [Field F] (n : ℕ) : J F n ≃ (Fin n → F) := by
  classical
  let rep :=
    Function.surjInv
      (Ideal.Quotient.mk_surjective (I :=
        Ideal.span {(PowerSeries.X : PowerSeries F) ^ n}))
  let lift (f : Fin n → F) := PowerSeries.mk (fun i => if h : i < n then f ⟨i, h⟩ else 0)
  exact
    { toFun := fun a i => coeff i.val (rep a), invFun := fun f => proj F n (lift f),
      left_inv := fun a => by
        rw [← show proj F n (rep a) = a from Function.surjInv_eq _ _]; apply (jeq ..).mpr
        intro i
        simpa [lift] using (jeq ..).mp (Function.surjInv_eq _ (proj F n (rep a))) i,
      right_inv := fun f => by
        funext i
        have e :=
          (jeq ..).mp
            (Function.surjInv_eq
              (Ideal.Quotient.mk_surjective (I :=
                Ideal.span {(PowerSeries.X : PowerSeries F) ^ n}))
              (proj F n (lift f)))
            i
        simpa [lift] using e }

private lemma coords_mk (F : Type*) [Field F] (n : ℕ) (a : PowerSeries F) (i : Fin n) :
    coords F n (proj F n a) i = coeff i.val a :=
  (jeq ..).mp
    (Function.surjInv_eq
      (Ideal.Quotient.mk_surjective (I :=
        Ideal.span {(PowerSeries.X : PowerSeries F) ^ n}))
      (proj F n a))
    i

private noncomputable def jmap {F L : Type*} [Field F] [Field L] (h : F →+* L) (n : ℕ) :
    J F n →+* J L n :=
  Ideal.Quotient.lift _ ((proj L n).comp (PowerSeries.map h))
    (by intro x hx; rcases Ideal.mem_span_singleton.mp hx with ⟨y, rfl⟩; simp [proj])

private lemma jmap_mk {F L : Type*} [Field F] [Field L] (h : F →+* L) (n : ℕ)
    (a : PowerSeries F) : jmap h n (proj F n a) = proj L n (PowerSeries.map h a) :=
  rfl

private lemma jcoord {F L : Type*} [Field F] [Field L] (h : F →+* L) (n : ℕ) (a : J F n)
    (i : Fin n) : coords L n (jmap h n a) i = h (coords F n a i) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [jmap_mk, coords_mk, coords_mk, coeff_map]

private lemma unitJ {F : Type*} [Field F] (n : ℕ) (a : J F (n + 1)) :
    IsUnit a ↔ coords F (n + 1) a 0 ≠ 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a; rw [coords_mk]
  change IsUnit (proj _ _ f) ↔ coeff 0 f ≠ 0; rw [coeff_zero_eq_constantCoeff_apply]
  constructor
  · intro h; obtain ⟨v, hv⟩ := h.exists_right_inv
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    have e : proj F (n + 1) (f * v) = proj F (n + 1) 1 := by
      rw [map_one, map_mul]
      exact hv
    have c := (jeq ..).mp e 0; change coeff 0 (f * v) = coeff 0 (1 : PowerSeries F) at c
    simp only [coeff_zero_eq_constantCoeff_apply, map_mul, map_one] at c
    exact left_ne_zero_of_mul (c.trans_ne one_ne_zero)
  · intro h; exact (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)).map _

private lemma jUnitSurj {F : Type*} [Field F] (n : ℕ) :
    Function.Surjective (Units.map (proj F (n + 1)).toMonoidHom) := by
  intro b; obtain ⟨x, h⟩ := Ideal.Quotient.mk_surjective b.val
  have u : IsUnit (x : PowerSeries F) := by
    apply isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr; have e := (unitJ n b.val).mp b.isUnit
    rw [← h, coords_mk] at e; simpa using e
  exact ⟨u.unit, Units.ext h⟩

private noncomputable def fixedCoords (n : ℕ) :
    { a : J (A k) n // jmap (σ k) n a = a } ≃ (Fin n → k) :=
  Equiv.symm <|
    Equiv.ofBijective
      (fun v =>
        (⟨(coords (A k) n).symm (fun i => algebraMap k (A k) (v i)), by
            apply (coords (A k) n).injective; funext i
            rw [jcoord, Equiv.apply_symm_apply]
            exact (FiniteField.frobeniusAlgHom k (A k)).commutes _⟩ :
          { a : J (A k) n // jmap (σ k) n a = a }))
      (by
        constructor
        · intro v w h
          have eq :=
            congrArg
              (fun a : { a : J (A k) n // jmap (σ k) n a = a } => coords (A k) n a.val) h
          simp only [Equiv.apply_symm_apply] at eq; funext i
          exact (algebraMap k (A k)).injective (congrFun eq i)
        · rintro ⟨a, ha⟩
          have H (i : Fin n) :=
            (fixed k _).mp
              ((jcoord (σ k) n a i).symm.trans
                (congrArg (fun b => coords (A k) n b i) ha))
          choose v hv using H; refine ⟨v, Subtype.ext ((coords (A k) n).injective ?_)⟩
          simp only [Equiv.apply_symm_apply]; exact funext hv)

private noncomputable def fixedUnitCoords (n : ℕ) :
    { u : (J (A k) (n + 1))ˣ // Units.map (jmap (σ k) (n + 1)).toMonoidHom u = u } ≃
      kˣ × (Fin n → k) := by
  let E := fixedCoords k (n + 1)
  let T := (Fin.consEquiv (fun _ : Fin (n + 1) => k))
  let g (v : kˣ × (Fin n → k)) := E.symm (T (v.1.val, v.2))
  have head (v : kˣ × (Fin n → k)) :
    coords (A k) (n + 1) (g v).val 0 = algebraMap k (A k) v.1.val := by
    change coords _ _ ((coords _ _).symm _) 0 = _; rw [Equiv.apply_symm_apply]; rfl
  have uu (v) : IsUnit (g v).val :=
    (unitJ _ _).mpr (by rw [head, _root_.map_ne_zero]; exact Units.ne_zero _)
  apply Equiv.symm
  apply
    Equiv.ofBijective
      (fun v =>
        (⟨(uu v).unit, Units.ext (g v).property⟩ :
          { u : (J (A k) (n + 1))ˣ //
            Units.map (jmap (σ k) (n + 1)).toMonoidHom u = u }))
  constructor
  · intro v w h
    have eq : g v = g w :=
      Subtype.ext (congrArg (fun a => ((a.val : (J (A k) (n + 1))ˣ).val)) h)
    have z := T.injective (E.symm.injective eq)
    exact
      Prod.ext (Units.ext (congrArg Prod.fst z))
        (congrArg (Prod.snd : k × (Fin n → k) → _) z)
  · rintro ⟨u, hu⟩
    let a : { a : J (A k) (n + 1) // jmap (σ k) (n + 1) a = a } :=
      ⟨u.val, congrArg Units.val hu⟩
    obtain ⟨⟨c, t⟩, hc⟩ := T.surjective (E a); have eq := (E.symm_apply_eq).mpr hc
    have e : coords (A k) (n + 1) u.val 0 = algebraMap k (A k) c := by
      change coords _ _ a.val 0 = _; rw [← eq]
      change coords _ _ ((coords _ _).symm _) 0 = _; rw [Equiv.apply_symm_apply]; rfl
    have nc := (unitJ n u.val).mp u.isUnit; rw [e, _root_.map_ne_zero] at nc
    exact ⟨(Units.mk0 c nc, t), Subtype.ext (Units.ext (congrArg Subtype.val eq))⟩

private noncomputable def addFiber {G : Type*} [AddCommGroup G] (f : G →+ G)
    (s : Function.Surjective f) (b : G) : { x // f x = b } ≃ { x // f x = 0 } :=
  let y := (s b).choose
  have e := (s b).choose_spec
  { toFun := fun x =>
      ⟨x.val - y, by rw [map_sub, x.property, show f y = b from e, sub_self]⟩
    invFun := fun x => ⟨x.val + y, by rw [map_add, x.property, zero_add]; exact e⟩
    left_inv := fun x => Subtype.ext (sub_add_cancel ..)
    right_inv := fun x => Subtype.ext (add_sub_cancel_right ..) }

private noncomputable def mulFiber {G : Type*} [CommGroup G] (f : G →* G)
    (s : Function.Surjective f) (b : G) : { x // f x = b } ≃ { x // f x = 1 } :=
  let y := (s b).choose
  have e := (s b).choose_spec
  { toFun := fun x =>
      ⟨x.val / y, by rw [_root_.map_div, x.property, show f y = b from e, div_self']⟩
    invFun := fun x => ⟨x.val * y, by rw [map_mul, x.property, one_mul]; exact e⟩
    left_inv := fun x => Subtype.ext (div_mul_cancel ..)
    right_inv := fun x => Subtype.ext (mul_div_cancel_right ..) }

private def langHom {C : Type*} [CommGroup C] (g : C →* C) : C →* C
    where
  toFun x := g x / x
  map_one' := by simp
  map_mul' x y := by rw [map_mul, div_mul_div_comm]

private lemma jfibers (n : ℕ) :
    (∀ b : J (A k) (n + 1),
        Nat.card { x : J (A k) (n + 1) // jmap (σ k) (n + 1) x - x = b } =
          (Fintype.card k) ^ (n + 1)) ∧
      (∀ b : (J (A k) (n + 1))ˣ,
        Nat.card
            { x : (J (A k) (n + 1))ˣ //
              Units.map (jmap (σ k) (n + 1)).toMonoidHom x / x = b } =
          (Fintype.card k - 1) * (Fintype.card k) ^ n) := by
  classical
  let f := jmap (σ k) (n + 1)
  let a : J (A k) (n + 1) →+ J (A k) (n + 1) := f.toAddMonoidHom - AddMonoidHom.id _
  let m : (J (A k) (n + 1))ˣ →* (J (A k) (n + 1))ˣ :=
    langHom (C := (J (A k) (n + 1))ˣ) (Units.map f.toMonoidHom)
  have sa : Function.Surjective a := by
    intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b; obtain ⟨x, hx⟩ := solveAdd k b
    exact ⟨proj _ _ x, by change proj _ _ (Φ k x) - proj _ _ x = _; rw [← map_sub, hx]⟩
  have sm : Function.Surjective m := by
    intro b; obtain ⟨b, rfl⟩ := jUnitSurj n b
    obtain ⟨x, hx⟩ := solveMul k b
    refine ⟨Units.map (proj (A k) (n + 1)).toMonoidHom x, ?_⟩; rw [← hx, _root_.map_div]
    rfl
  constructor
  · intro b; change Nat.card { x // a x = b } = _; rw [Nat.card_congr (addFiber a sa b)]
    have E :=
      (Equiv.subtypeEquivRight (fun x => show a x = 0 ↔ f x = x from sub_eq_zero)).trans
        (fixedCoords k (n + 1))
    rw [Nat.card_congr E, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_fin]
  · intro b; change Nat.card { x // m x = b } = _; rw [Nat.card_congr (mulFiber m sm b)]
    have E :=
      (Equiv.subtypeEquivRight
            (fun x => show m x = 1 ↔ Units.map f.toMonoidHom x = x from div_eq_one)).trans
        (fixedUnitCoords k n)
    rw [Nat.card_congr E, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]

/-- **Coefficient Frobenius difference and quotient equations over a finite field.**
Let σ act on the coefficients of power series over an algebraic closure of a field of q
elements, leaving the parameter fixed. Both x ↦ σ(x)−x and u ↦ σ(u)/u on units are surjective.
The fixed series and fixed units come from the base field. Modulo Tⁿ⁺¹ each additive fiber has
qⁿ⁺¹ elements and each unit fiber has (q−1)qⁿ.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, I, Lemma 3.11 and its proof, pp. 40–41, states the two surjections and their kernels on the completed unramified integer ring. The coefficient-series realization and the unit-fiber count are derived here.
-/
public theorem coefficient_frobenius_difference_and_unit_quotient_surjective :
    let F := AlgebraicClosure k
    let φ := PowerSeries.map (FiniteField.frobeniusAlgHom k F).toRingHom
    let ι := PowerSeries.map (algebraMap k F)
    Function.Surjective (fun x => φ x - x) ∧
      Function.Surjective (fun u => Units.map φ.toMonoidHom u / u) ∧
        (∀ x, φ x = x ↔ x ∈ Set.range ι) ∧
          (∀ u, Units.map φ.toMonoidHom u = u ↔ u ∈ Set.range (Units.map ι.toMonoidHom)) ∧
            ∀ n : ℕ,
              let I := Ideal.span {(PowerSeries.X : PowerSeries F) ^ (n + 1)}
              ∃ θ : (PowerSeries F ⧸ I) →+* (PowerSeries F ⧸ I),
                (∀ x, θ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (φ x)) ∧
                  (∀ b, Nat.card { x // θ x - x = b } = (Fintype.card k) ^ (n + 1)) ∧
                    (∀ b,
                      Nat.card { x // Units.map θ.toMonoidHom x / x = b } =
                        (Fintype.card k - 1) * (Fintype.card k) ^ n) := by
  refine
    ⟨solveAdd k, solveMul k, coeffFixed k, ?_, fun n =>
      ⟨jmap (σ k) _, fun _ => rfl, jfibers k n⟩⟩
  intro u; constructor
  · intro hu; obtain ⟨x, hx⟩ := (coeffFixed k u.val).mp (congrArg Units.val hu)
    have cc := (isUnit_iff_constantCoeff.mp u.isUnit).ne_zero
    rw [← hx, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply] at cc
    have z :=
      isUnit_iff_constantCoeff.mpr
        (isUnit_iff_ne_zero.mpr ((_root_.map_ne_zero _).mp cc))
    exact ⟨z.unit, Units.ext hx⟩
  · rintro ⟨u, rfl⟩; apply Units.ext; exact (coeffFixed k _).mpr ⟨u.val, rfl⟩


end PowerSeries
