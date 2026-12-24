/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic

/-!
# Layers retained after base change in a prime-power cyclotomic tower

## References

* J. S. Milne, *Algebraic Number Theory*, Exercise 6-3.
-/
open Polynomial Module
open scoped IntermediateField
namespace IntermediateField
private lemma twoPowIrr {K : Type*} [Field K] (i : K) (hi : i ^ 2 = -1) (n : ℕ) {a : K}
    (h : ∀ b : K, b ^ 2 ≠ a) : Irreducible (X ^ (2 ^ n) - C a) := by
  induction n generalizing K with
  | zero => simpa using irreducible_X_sub_C a
  | succ n ih =>
    have irr := irreducible_X_pow_sub_C_of_prime Nat.prime_two h
    let fact : Fact (Irreducible (X ^ 2 - C a)) := ⟨irr⟩
    rw [pow_succ]; apply irreducible_X_pow_mul_sub_C irr
    apply ih (algebraMap K _ i) (by rw [← map_pow, hi, map_neg, map_one]); intro b e
    have v := congrArg (Algebra.norm K) e
    rw [map_pow, norm_root_X_pow_sub_C (by decide : 2 ≠ 0)] at v
    apply h (i * Algebra.norm K b); rw [mul_pow, hi, v]; ring

private lemma eqP {Ω : Type*} [Field Ω] {N : ℕ} (hn : 0 < N) {z : Ω}
    (hz : IsPrimitiveRoot z N) (a b : ℕ) : z ^ a = z ^ b ↔ (a : ZMod N) = (b : ZMod N) := by
  let u := (hz.isUnit hn.ne').unit
  have p : IsPrimitiveRoot u N := IsPrimitiveRoot.coe_units_iff.mp hz
  rw [ZMod.natCast_eq_natCast_iff, p.eq_orderOf]; change (u : Ω) ^ a = (u : Ω) ^ b ↔ _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    pow_eq_pow_iff_modEq]

private lemma intersection {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (A T : IntermediateField k Ω) (le : T ≤ A) (z : Ω) {d : ℕ} {t : T}
    (zd : z ^ d = t.val) (dn : 0 < d) (h : (minpoly A z).natDegree = d)
    (incl : T ≤ k⟮z⟯) : k⟮z⟯ ⊓ A = T := by
  refine le_antisymm ?_ (le_inf incl le); intro x hx
  let B := T⟮z⟯
  have big : k⟮z⟯ ≤ B.restrictScalars k :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self T z)
  let f := (X ^ d - C t : T[X]); have mon : f.Monic := monic_X_pow_sub_C _ dn.ne'
  have root : aeval z f = 0 := by simp [f, zd]
  have iz : IsIntegral T z := ⟨f, mon, root⟩
  let pb := adjoin.powerBasis iz
  have bd : pb.dim ≤ d := by
    change (minpoly T z).natDegree ≤ _
    exact
      (natDegree_le_of_dvd (minpoly.dvd T z root) mon.ne_zero).trans
        (natDegree_X_pow_sub_C t).le
  obtain ⟨q, qdeg, eq⟩ := pb.exists_eq_aeval (⟨x, big hx.1⟩ : B); let φ := inclusion le
  have e : (aeval z) (q.map φ.toRingHom - C (⟨x, hx.2⟩ : A)) = 0 := by
    have vv := congrArg B.val eq; rw [← Polynomial.aeval_algHom_apply] at vv
    rw [map_sub, aeval_C, aeval_def, eval₂_map]; exact sub_eq_zero.mpr vv.symm
  have eq0 : q.map φ.toRingHom - C (⟨x, hx.2⟩ : A) = 0 := by
    by_contra nz
    have dg := natDegree_le_of_dvd (minpoly.dvd A z e) nz; rw [h] at dg
    have lt := lt_of_lt_of_le qdeg bd
    have up := natDegree_sub_le (q.map φ.toRingHom) (C (⟨x, hx.2⟩ : A))
    rw [natDegree_C, Nat.max_zero, natDegree_map] at up; omega
  have co := congrArg (fun f : A[X] => f.coeff 0) (sub_eq_zero.mp eq0)
  simp only [coeff_map, coeff_C_zero] at co
  have val : (q.coeff 0).val = x := congrArg Subtype.val co; exact val ▸ (q.coeff 0).prop

private lemma orderBase (p a : ℕ) (hp : p.Prime) (ha : a = if p = 2 then 2 else 1)
    (h : ℕ) : orderOf (((1 + p ^ a : ℕ) : ZMod (p ^ (h + a)))) = p ^ h := by
  have ineq : a + 2 ≤ p * a := by
    have two := hp.two_le
    split at ha <;> subst a <;> simp_all; omega
  simpa only [Int.cast_one, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
    ZMod.orderOf_one_add_mul_prime_pow hp a ineq 1 (by exact_mod_cast hp.not_dvd_one) h

private lemma towerAux {Ω : Type*} [Field Ω] [CharZero Ω] (A : IntermediateField ℚ Ω)
    (p a h : ℕ) (hp : p.Prime) (ha : a = if p = 2 then 2 else 1) (z : Ω)
    (hz : IsPrimitiveRoot z (p ^ (h + a))) (base : z ^ (p ^ h) ∈ A) :
    ∃ j ≤ h,
      (∀ i ≤ h, z ^ (p ^ (h - i)) ∈ A ↔ i ≤ j) ∧
        ℚ⟮z⟯ ⊓ A = ℚ⟮z ^ (p ^ (h - j))⟯ ∧
          finrank A (A⟮z⟯) = p ^ (h - j) ∧
            ∃ g : Gal(A⟮z⟯/A),
              g (AdjoinSimple.gen A z) =
                  (AdjoinSimple.gen A z) ^ ((1 + p ^ a) ^ (p ^ j)) ∧
                orderOf g = p ^ (h - j) ∧ Subgroup.zpowers g = ⊤ := by
  classical
  let P (i : ℕ) := z ^ (p ^ (h - i)) ∈ A; let J := (Finset.range (h + 1)).filter P
  have ne : J.Nonempty := ⟨0, by simp [J, P, base]⟩
  let j := J.max' ne; have hj := J.max'_mem ne; change j ∈ J at hj
  obtain ⟨jh, haveU⟩ := Finset.mem_filter.mp hj
  have jle : j ≤ h := by simpa using (Finset.mem_range.mp jh)
  let d := p ^ (h - j); let u := z ^ d; have keep : u ∈ A := haveU
  let q (i : ℕ) := z ^ (p ^ (h - i))
  have rel (i k : ℕ) (hik : i ≤ k) (kh : k ≤ h) : q i = q k ^ (p ^ (k - i)) := by
    dsimp [q]; rw [← pow_mul, ← pow_add]; congr 2; omega
  have max (i) (ih : i ≤ h) : q i ∈ A ↔ i ≤ j := by
    constructor
    · intro m
      exact
        Finset.le_max' J i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), m⟩)
    · intro ij; rw [rel i j ij jle]; exact A.toSubalgebra.pow_mem keep _
  let D := A⟮z⟯; let Z : D := AdjoinSimple.gen A z
  have ap : 1 ≤ a := by split at ha <;> omega
  have order (i : ℕ) (ih : i ≤ h) : IsPrimitiveRoot (q i) (p ^ (i + a)) :=
    hz.pow (pow_pos hp.pos _) (by rw [← pow_add]; congr 1; omega)
  have baseP : z ^ (p ^ (h + a - 1)) ∈ A := by
    rw [show h + a - 1 = h + (a - 1) by
    omega, pow_add, pow_mul]
    exact A.toSubalgebra.pow_mem base _
  have pp : IsPrimitiveRoot (z ^ (p ^ (h + a - 1))) p :=
    hz.pow (pow_pos hp.pos _) (by rw [← pow_succ]; congr 1; omega)
  have irr : Irreducible (X ^ d - C (⟨u, keep⟩ : A)) := by
    by_cases done : j = h
    · simpa [d, done] using irreducible_X_sub_C (⟨u, keep⟩ : A)
    have ns (v : A) : v ^ p ≠ ⟨u, keep⟩ := by
      intro e; have vp : v.val ^ p = u := congrArg Subtype.val e
      have vu : v.val ≠ 0 := by
        intro zero; rw [zero, zero_pow hp.ne_zero] at vp
        exact (pow_ne_zero _ (hz.ne_zero (pow_ne_zero _ hp.ne_zero))) vp.symm
      have hor : q (j + 1) ^ p = u := by
        simpa only [Nat.add_sub_cancel_left, pow_one] using
          (rel j (j + 1) (by omega) (by omega)).symm
      have nn : NeZero p := ⟨hp.ne_zero⟩
      obtain ⟨k, _, hk⟩ :=
        pp.eq_pow_of_pow_eq_one (ξ := q (j + 1) / v.val)
          (by
            rw [div_pow, hor, vp,
              div_self (pow_ne_zero _ (hz.ne_zero (pow_ne_zero _ hp.ne_zero)))])
      have mem := A.mul_mem (A.toSubalgebra.pow_mem baseP k) v.prop
      rw [hk, div_mul_cancel₀ _ vu] at mem; have := (max (j + 1) (by omega)).mp mem; omega
    by_cases p2 : p = 2
    · subst p; have aa : a = 2 := by simpa using ha
      subst a
      have i2 :=
        (order 0 (Nat.zero_le _)).pow (by decide)
          (show (2 : ℕ) ^ (0 + 2) = 2 * 2 by decide)
      let i : A := ⟨q 0, by simpa [q] using base⟩
      exact twoPowIrr i (Subtype.ext i2.eq_neg_one_of_two_right) _ ns
    · exact irreducible_X_pow_sub_C_of_prime_pow_of_ne_two hp p2 _ ns
  have dpos : 0 < d := pow_pos hp.pos _
  have ev : aeval z (X ^ d - C (⟨u, keep⟩ : A)) = 0 := by simp [u]
  have mon := monic_X_pow_sub_C (⟨u, keep⟩ : A) dpos.ne'
  have iz : IsIntegral A z := ⟨_, mon, ev⟩
  have mp := minpoly.eq_of_irreducible_of_monic irr ev mon
  have md : (minpoly A z).natDegree = d := by rw [← mp, natDegree_X_pow_sub_C]
  have deg : finrank A D = d := (adjoin.finrank iz).trans md
  have incl : ℚ⟮u⟯ ≤ A := adjoin_simple_le_iff.mpr keep
  have incZ : ℚ⟮u⟯ ≤ ℚ⟮z⟯ :=
    adjoin_simple_le_iff.mpr ((ℚ⟮z⟯).toSubalgebra.pow_mem (mem_adjoin_simple_self ℚ z) d)
  refine
    ⟨j, jle, max,
      intersection A ℚ⟮u⟯ incl z (t := ⟨u, mem_adjoin_simple_self ℚ u⟩) rfl dpos md incZ,
      deg, ?_⟩
  let c := (1 + p ^ a) ^ (p ^ j)
  have cp : (q j) ^ c = q j := by
    have eq := pow_orderOf_eq_one (((1 + p ^ a : ℕ) : ZMod (p ^ (j + a))))
    rw [orderBase p a hp ha j] at eq
    apply
      ((eqP (pow_pos hp.pos _) (order j jle) c 1).mpr (by simpa [c] using eq)).trans
        (pow_one _)
  let pb := adjoin.powerBasis iz
  have zmp : minpoly A Z = X ^ d - C (⟨u, keep⟩ : A) := by
    rw [mp]
    exact (minpoly.algHom_eq D.val D.val.injective Z).symm
  have rz : aeval (Z ^ c) (minpoly A pb.gen) = 0 := by
    change aeval (Z ^ c) (minpoly A Z) = 0; rw [zmp]
    simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]; apply Subtype.ext
    change (z ^ c) ^ d = u; rw [pow_right_comm]; exact cp
  have finiteD := adjoin.finiteDimensional iz; let f := pb.lift (Z ^ c) rz
  let e := Algebra.IsAlgebraic.algEquivEquivAlgHom A D; let g := e.symm f
  have gz : g Z = Z ^ c := by
    change (e (e.symm f)) Z = _; rw [e.apply_symm_apply]
    exact pb.lift_gen _ _
  have act (k : ℕ) : (g ^ k) Z = Z ^ (c ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, gz, ← pow_mul, pow_succ']
  have od := pow_orderOf_eq_one g; have val := DFunLike.congr_fun od Z; rw [act] at val
  change Z ^ (c ^ orderOf g) = Z at val
  have op := orderBase p a hp ha h
  have cj : orderOf ((c : ℕ) : ZMod (p ^ (h + a))) = d := by
    dsimp [c]
    rw [Nat.cast_pow,
      orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (op ▸ pow_dvd_pow p jle), op,
      Nat.pow_div jle hp.pos]
  have dv : d ∣ orderOf g := by
    rw [← cj, orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow]
    have zval : z ^ (c ^ orderOf g) = z ^ 1 := by rw [pow_one]; exact congrArg D.val val
    simpa only [Nat.cast_one] using (eqP (pow_pos hp.pos _) hz _ _).mp zval
  have nr : NeZero (p ^ (h + a)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have cyc := hz.intermediateField_adjoin_isCyclotomicExtension A
  have gg : IsGalois A D := IsCyclotomicExtension.isGalois {p ^ (h + a)} A D
  have card := (IsGalois.card_aut_eq_finrank A D).trans deg
  have odEq :=
    le_antisymm (card ▸ orderOf_le_card (x := g)) (Nat.le_of_dvd (orderOf_pos g) dv)
  exact
    ⟨g, gz, odEq, (Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, odEq, card]))⟩

/-- **The cyclotomic layers retained after adjoining a number field.**
Let $K$ be a number field, $p$ prime, $a=1$ for odd $p$ and $a=2$ for $p=2$, $\zeta$ a primitive
$p^r$th root of unity with $r\ge a$, $L_i=\mathbb Q(\zeta^{p^{r-i}})$ and $A=KL_a$. There is $s$
with $a\le s\le r$ such that $L_i\subseteq A$ exactly when $i\le s$, and $L_r\cap A=L_s$. The
extension $A(\zeta)/A$ is cyclic of degree $p^{r-s}$, generated by
$\zeta\mapsto\zeta^{(1+p^a)^{p^{s-a}}}$.

Source: posed as an exercise in J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08, Exercise 6-3, p. 104, with Milne’s solution on p. 156. The exact intersection, degree and generator formulas are derived here.
-/
public theorem relative_cyclotomic_layers_over_a_number_field {Ω : Type*} [Field Ω]
    [CharZero Ω] (K : IntermediateField ℚ Ω) (p r : ℕ) (hp : p.Prime) (z : Ω)
    (hz : IsPrimitiveRoot z (p ^ r)) :
    let a := if p = 2 then 2 else 1
    let L (i : ℕ) := ℚ⟮z ^ (p ^ (r - i))⟯
    let A := K ⊔ L a
    a ≤ r →
      ∃ s,
        a ≤ s ∧
          s ≤ r ∧
            (∀ i ≤ r, L i ≤ A ↔ i ≤ s) ∧
              L r ⊓ A = L s ∧
                finrank A (A⟮z⟯) = p ^ (r - s) ∧
                  ∃ g : Gal(A⟮z⟯/A),
                    g (AdjoinSimple.gen A z) =
                        (AdjoinSimple.gen A z) ^ ((1 + p ^ a) ^ (p ^ (s - a))) ∧
                      orderOf g = p ^ (r - s) ∧ Subgroup.zpowers g = ⊤ := by
  intro a L A ar; let h := r - a; have ra : h + a = r := Nat.sub_add_cancel ar
  have base : z ^ (p ^ h) ∈ A :=
    (show L a ≤ A from le_sup_right) (mem_adjoin_simple_self ℚ (z ^ (p ^ h)))
  obtain ⟨j, jh, jmax, ji, jd, jg⟩ :=
    towerAux A p a h hp rfl z (by simpa only [ra] using hz) base
  have eq : r - (j + a) = h - j := by omega
  refine ⟨j + a, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro i ir; change ℚ⟮z ^ (p ^ (r - i))⟯ ≤ A ↔ _; rw [adjoin_simple_le_iff]
    by_cases ai : a ≤ i
    · have e : r - i = h - (i - a) := by omega
      rw [e, jmax (i - a) (by omega)]; omega
    · have e : r - i = h + (a - i) := by omega
      exact
        ⟨fun _ => by omega, fun _ => by
          rw [e, pow_add, pow_mul]
          exact A.toSubalgebra.pow_mem base _⟩
  · simpa [L, eq] using ji
  · simpa only [eq] using jd
  · simpa only [eq, Nat.add_sub_cancel] using jg


end IntermediateField
