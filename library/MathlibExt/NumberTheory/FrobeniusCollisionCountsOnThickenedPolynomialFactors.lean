/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib

/-! # Frobenius on quotients by powers of irreducible polynomials -/
namespace MetaMathlibExt
namespace ThickenedFactors
noncomputable section
open Finset Polynomial
private variable {K : Type*} [Field K] {I : Type*} [Fintype I]

private abbrev Q (f : K[X]) :=
  AdjoinRoot f

omit [Fintype I] in
private lemma pw (f : I → K[X]) (M : ∀ i, (f i).Monic) (H : ∀ i, Irreducible (f i))
    (J : Function.Injective f) : Pairwise (Function.onFun IsCoprime f) := by
  intro i j N;
  apply (H i).coprime_iff_not_dvd.mpr; intro D;
  exact
    N (J (Polynomial.eq_of_monic_of_associated (M i) (M j) ((H i).associated_of_dvd (H j) D)))

private def crt (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f)) :
    Q (∏ i, f i) ≃+* ((i : I) → Q (f i)) := by
  classical
  let J (i : I) : Ideal K[X] := Ideal.span {f i};
  have W : Pairwise (Function.onFun IsCoprime J) := fun i j N ↦
    (Ideal.isCoprime_span_singleton_iff ..).mpr (P N)
  have E : Ideal.span {∏ i, f i} = ⨅ i, J i := by
    ext x; rw [Ideal.mem_span_singleton, Ideal.mem_iInf]; constructor
    · intro D i; exact Ideal.mem_span_singleton.mpr ((dvd_prod_of_mem f (mem_univ i)).trans D)
    · intro D; apply Finset.prod_dvd_of_coprime
      · exact fun i _ j _ h ↦ P h
      · exact fun i _ ↦ Ideal.mem_span_singleton.mp (D i)
  exact (Ideal.quotEquivOfEq E).trans (Ideal.quotientInfRingEquivPiQuotient J W)

private lemma crtMk (f : I → K[X]) (P : Pairwise (Function.onFun IsCoprime f)) (g : K[X])
    (i : I) : crt f P (AdjoinRoot.mk _ g) i = AdjoinRoot.mk (f i) g :=
  rfl

private lemma qcard [Fintype K] {f : K[X]} (M : f.Monic) :
    Nat.card (Q f) = Fintype.card K ^ f.natDegree := by
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux' M).equivFun.toEquiv, Nat.card_fun,
    Nat.card_fin, Nat.card_eq_fintype_card]

private variable [Fintype K]

private abbrev q (K : Type*) [Fintype K] :=
  Fintype.card K

private abbrev fr (K R : Type*) [Field K] [Fintype K] [CommRing R] [Algebra K R] (j : ℕ) :
    R →ₐ[K] R :=
  (FiniteField.frobeniusAlgHom K R) ^ j

private lemma fp {R : Type*} [CommRing R] [Algebra K R] (j : ℕ) (x : R) :
    fr K R j x = x ^ ((q K) ^ j) := by
  induction j with
  | zero => simp [fr]
  | succ j ih =>
    change ((FiniteField.frobeniusAlgHom K R) ^ (j + 1)) x = _
    rw [pow_succ', AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ih, pow_succ, pow_mul]

private lemma subpow {R : Type*} [CommRing R] [Algebra K R] (j : ℕ) (x y : R) :
    (x - y) ^ ((q K) ^ j) = x ^ ((q K) ^ j) - y ^ ((q K) ^ j) := by rw [← fp, map_sub, fp, fp]

private abbrev fix (K R : Type*) [Fintype K] [Monoid R] (k : ℕ) :=
  { x : R // x ^ ((q K) ^ k) = x }

private def red {f g : K[X]} (D : g ∣ f) : Q f →+* Q g :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr D)

omit [Fintype K] in
private lemma rm {f g : K[X]} (D : g ∣ f) (u : K[X]) :
    red D (AdjoinRoot.mk f u) = AdjoinRoot.mk g u :=
  rfl

omit [Fintype K] in
private lemma surRed {f g : K[X]} (D : g ∣ f) : Function.Surjective (red D) := by
  intro x;
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x; exact ⟨_, rm D u⟩

omit [Fintype K] in
private lemma nil {f : K[X]} {e : ℕ} (E : 0 < e) (x : Q (f ^ e))
    (H : red (dvd_pow_self f E.ne') x = 0) : x ^ e = 0 := by
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective x; rw [rm, AdjoinRoot.mk_eq_zero] at H;
  rw [← map_pow, AdjoinRoot.mk_eq_zero]; exact pow_dvd_pow_of_dvd H e

omit [Field K] in
private lemma fiter {R : Type*} [CommMonoid R] {x : R} (k j : ℕ) (H : x ^ ((q K) ^ k) = x) :
    x ^ ((q K) ^ (k * j)) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, H]

private lemma liftFix {f : K[X]} (e k : ℕ) (E : 0 < e) (K0 : 0 < k) :
    Nat.card (fix K (Q (f ^ e)) k) = Nat.card (fix K (Q f) k) := by
  let p := red (dvd_pow_self f E.ne'); let T := q K ^ (k * e);
  have G : e ≤ T := by
    have h : e ≤ k * e := Nat.le_mul_of_pos_left _ K0;
    exact le_trans h (Nat.lt_pow_self Fintype.one_lt_card).le
  have kill (z : Q (f ^ e)) (H : p z = 0) : z ^ T = 0 := by
    obtain ⟨j, J⟩ := Nat.exists_eq_add_of_le G; rw [J, pow_add, nil E z H, zero_mul]
  let F : fix K (Q (f ^ e)) k → fix K (Q f) k := fun x ↦ ⟨p x.val, by rw [← map_pow, x.prop]⟩
  apply Nat.card_eq_of_bijective F; constructor
  · intro x y H; have E : p x.val = p y.val := congrArg Subtype.val H;
    have Z := kill (x.val - y.val) (by rw [map_sub, E, sub_self]);
    rw [subpow (K := K) (k * e), fiter k e x.prop, fiter k e y.prop] at Z;
    exact Subtype.ext (sub_eq_zero.mp Z)
  · intro x; obtain ⟨w, W⟩ := surRed (dvd_pow_self f E.ne') x.val; change p w = x.val at W;
    have Z := kill (w ^ ((q K) ^ k) - w) (by rw [map_sub, map_pow, W, x.prop, sub_self]);
    rw [subpow (K := K) (k * e)] at Z;
    have X : (w ^ T) ^ ((q K) ^ k) = w ^ T := by rw [pow_right_comm]; exact sub_eq_zero.mp Z
    exact
      ⟨⟨w ^ T, X⟩,
        Subtype.ext (by change p (w ^ T) = x.val; rw [map_pow, W]; exact fiter k e x.prop)⟩

private lemma fieldFix {f : K[X]} (M : f.Monic) (H : Irreducible f) (k : ℕ) :
    Nat.card (fix K (Q f) k) = q K ^ (f.natDegree.gcd k) := by
  classical
  let ir : Fact (Irreducible f) := ⟨H⟩; let E := Q f;
  let ft : Finite E := Finite.of_equiv _ (AdjoinRoot.powerBasisAux' M).equivFun.symm.toEquiv;
  let fin := Fintype.ofFinite E; let l := q K ^ k - 1;
  have L : l + 1 = q K ^ k := by
    dsimp [l]; have := Nat.one_le_pow k (q K) Fintype.card_pos;
    omega
  let G := (powMonoidHom (α := Eˣ) l).ker;
  let b : Option G → fix K E k := fun z ↦
    match z with
    | none => ⟨0, zero_pow (by positivity)⟩
    | some u =>
      ⟨u.val.val, by
        rw [← L, pow_succ];
        have V : u.val.val ^ l = 1 := congrArg Units.val u.prop; rw [V, one_mul]⟩
  have B : Function.Bijective b := by
    constructor
    · rintro (_ | u) (_ | v) W; · rfl
      · exact (v.val.ne_zero (congrArg Subtype.val W).symm).elim
      · exact (u.val.ne_zero (congrArg Subtype.val W)).elim
      · exact congrArg some (Subtype.ext (Units.ext (congrArg Subtype.val W)))
    · intro x; by_cases Z : x.val = 0; · exact ⟨none, Subtype.ext Z.symm⟩
      let u := Units.mk0 x.val Z;
      have Y : u ^ l = 1 := by
        apply Units.ext; change x.val ^ l = 1;
        apply mul_right_cancel₀ Z; simpa only [← pow_succ, one_mul, L] using x.prop
      exact ⟨some ⟨u, Y⟩, Subtype.ext rfl⟩
  rw [← Nat.card_eq_of_bijective b B];
  have V : Nat.card (Option G) = Nat.card G + 1 := by simp [Nat.card_eq_fintype_card]
  rw [V, IsCyclic.card_powMonoidHom_ker, Nat.card_units, qcard M,
    Nat.pow_sub_one_gcd_pow_sub_one];
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ Fintype.card_pos)

private lemma ceiling (e t : ℕ) (E : 0 < e) (T : 0 < t) (m : ℕ) :
    ((e - 1) / t + 1 ≤ m) ↔ e ≤ t * m := by
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul T, mul_comm m t]; omega

omit [Fintype K] in
private lemma powDvd {f g : K[X]} (F : Irreducible f) (e t : ℕ) (E : 0 < e) (T : 0 < t) :
    f ^ e ∣ g ^ t ↔ f ^ ((e - 1) / t + 1) ∣ g := by
  by_cases Z : g = 0; · simp [Z, zero_pow T.ne']
  have V := FiniteMultiplicity.of_prime_left F.prime Z;
  have W := FiniteMultiplicity.of_prime_left F.prime (pow_ne_zero t Z);
  rw [W.pow_dvd_iff_le_multiplicity, V.pow_dvd_iff_le_multiplicity, multiplicity_pow F.prime,
    ceiling e t E T]

private lemma uniform {R S : Type*} [AddGroup R] [AddGroup S] [Finite R] [Finite S]
    (h : R →+ S) (H : Function.Surjective h) (P : S → Prop) :
    Nat.card { x : R // P (h x) } = Nat.card { z : S // P z } * Nat.card h.ker := by
  classical
  let v : { x : R // P (h x) } → { z : S // P z } := fun x ↦ ⟨h x.val, x.prop⟩
  have e (z : { z : S // P z }) : { x // v x = z } ≃ { x : R // h x = z.val } :=
    ⟨fun x ↦ ⟨x.val.val, congrArg Subtype.val x.prop⟩, fun x ↦
      ⟨⟨x.val, by rw [x.prop]; exact z.prop⟩, Subtype.ext x.prop⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have b (z : { z : S // P z }) : { x // v x = z } ≃ h.ker := by
    let a := (H z.val).choose;
    have A : h a = z.val := (H z.val).choose_spec; refine (e z).trans ?_; rw [← A];
    exact h.fiberEquivKer a
  exact
    Nat.card_congr
        (((Equiv.sigmaFiberEquiv v).symm.trans (Equiv.sigmaCongrRight b)).trans
          (Equiv.sigmaEquivProd _ _)) |>.trans
      (Nat.card_prod ..)

private lemma loc (f : K[X]) (M : f.Monic) (H : Irreducible f) (e s k : ℕ) (E : 0 < e)
    (K0 : 0 < k) :
    Nat.card { x : Q (f ^ e) // x ^ ((q K) ^ (s + k)) = x ^ ((q K) ^ s) } =
      q K ^ (f.natDegree * (e - ((e - 1) / (q K ^ s) + 1)) + f.natDegree.gcd k) := by
  classical
  let t := q K ^ s; let c := (e - 1) / t + 1;
  have T : 0 < t := by dsimp [t]; exact pow_pos Fintype.card_pos _
  have C : 0 < c := Nat.succ_pos _;
  have CE : c ≤ e := (ceiling e t E T e).mpr (Nat.le_mul_of_pos_left e T);
  let p := red (pow_dvd_pow f CE); have ps : Function.Surjective p := surRed _
  have fE : Finite (Q (f ^ e)) :=
    Finite.of_equiv _ (AdjoinRoot.powerBasisAux' (M.pow e)).equivFun.symm.toEquiv;
  have fC : Finite (Q (f ^ c)) :=
    Finite.of_equiv _ (AdjoinRoot.powerBasisAux' (M.pow c)).equivFun.symm.toEquiv
  have ker : Nat.card p.toAddMonoidHom.ker = q K ^ (f.natDegree * (e - c)) := by
    let h : Q (f ^ e) →+ Q (f ^ c) := p.toAddMonoidHom;
    have A : h.range = ⊤ := AddMonoidHom.range_eq_top.mpr ps
    have V := h.ker.index_mul_card;
    rw [AddSubgroup.index_ker, A, Nat.card_congr AddSubgroup.topEquiv.toEquiv,
      qcard (M.pow c), qcard (M.pow e), natDegree_pow, natDegree_pow] at V
    change Nat.card h.ker = _
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fintype.card_pos (α := K)) (c * f.natDegree));
    rw [V, ← pow_add]; congr 1; rw [mul_comm f.natDegree, ← Nat.add_mul, Nat.add_sub_of_le CE]
  have zero (z : Q (f ^ e)) : z ^ t = 0 ↔ p z = 0 := by
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective z; change _ ↔ red _ _ = 0;
    rw [← map_pow, AdjoinRoot.mk_eq_zero, rm, AdjoinRoot.mk_eq_zero]; exact powDvd H e t E T
  have eq (x : Q (f ^ e)) : x ^ (q K ^ (s + k)) = x ^ t ↔ (p x) ^ (q K ^ k) = p x := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := (p x) ^ (q K ^ k)), ← map_pow, ← map_sub, ← zero,
      subpow (K := K) s];
    rw [← pow_mul, ← pow_add, Nat.add_comm k s]
  have Z := uniform p.toAddMonoidHom ps (fun z ↦ z ^ (q K ^ k) = z);
  change
    Nat.card { x : Q (f ^ e) // (p x) ^ (q K ^ k) = p x } =
      Nat.card (fix K (Q (f ^ c)) k) * Nat.card p.toAddMonoidHom.ker at Z
  rw [Nat.card_congr
      ((Equiv.refl _).subtypeEquiv (q := fun x : Q (f ^ e) ↦ (p x) ^ (q K ^ k) = p x) eq),
    Z, ker];
  change Nat.card (fix K (Q (f ^ c)) k) * _ = _
  rw [liftFix c k C K0, fieldFix M H, pow_add, mul_comm]

private lemma generator (f : K[X]) (H : Irreducible f) (e s k : ℕ) (E : 0 < e) (B : 0 < k) :
    (AdjoinRoot.root (f ^ e)) ^ (q K ^ (s + k)) = (AdjoinRoot.root (f ^ e)) ^ (q K ^ s) ↔
      e ≤ q K ^ s ∧ f.natDegree ∣ k := by
  let t := q K ^ s; let g : K[X] := X ^ (q K ^ k) - X;
  have T : 0 < t := pow_pos Fintype.card_pos _;
  have Q : 1 < q K ^ k := Nat.one_lt_pow B.ne' Fintype.one_lt_card
  obtain ⟨p, char⟩ := CharP.exists K; let ch : CharP K p := char;
  have D : p ∣ q K := (CharP.cast_eq_zero_iff K p _).mp (FiniteField.cast_card_eq_zero K)
  have S : g.Separable := galois_poly_separable p _ (D.trans (dvd_pow_self _ B.ne'));
  have V : f ∣ g ↔ f.natDegree ∣ k := by
    rw [H.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_eq_fintype_card]
  have Z : (X ^ (q K ^ (s + k)) - X ^ t : K[X]) = g ^ t := by
    rw [subpow (K := K) s];
    dsimp only [t]; rw [← pow_mul, ← pow_add, Nat.add_comm k s]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_pow, AdjoinRoot.mk_eq_mk, Z, powDvd H e t E T];
  let c := (e - 1) / t + 1; have C : 0 < c := Nat.succ_pos _;
  have U : c ≤ 1 ↔ e ≤ t := by simpa only [mul_one] using ceiling e t E T 1
  constructor
  · intro L; have W : f ∣ g := (dvd_pow_self f C.ne').trans L; refine ⟨U.mp ?_, V.mp W⟩;
    by_contra! N; have R : f ^ 2 ∣ g := (pow_dvd_pow f (by omega : 2 ≤ c)).trans L;
    exact H.not_isUnit (S.squarefree f (by simpa only [pow_two] using R))
  · rintro ⟨A, L⟩; have C1 : c = 1 := by have := U.mpr A; omega
    change f ^ c ∣ g; rw [C1, pow_one]; exact V.mpr L

end
end ThickenedFactors
open ThickenedFactors Polynomial Finset

/-- **Frobenius collisions on thickened polynomial factors.**

Factor a monic polynomial over a field of $q$ elements into distinct monic irreducibles,
with positive multiplicities $e_i$ and degrees $d_i$. In the quotient, the number of
classes on which Frobenius agrees after $s$ and $s+k$ steps, for $k>0$, is $q$ raised to
$$\sum_i \bigl(d_i(e_i-\lceil e_i/q^s\rceil)+\gcd(d_i,k)\bigr).$$
For the class of the variable itself the two steps agree exactly when every multiplicity
is at most $q^s$ and every factor degree divides $k$. Thus multiplicities govern the
initial segment and residue-field degrees govern the period.

Source: Victor Shoup, [A Computational Introduction to Number Theory and Algebra](https://shoup.net/ntb/ntb-v2.pdf#page=561),
second edition, §20.5, Exercise 20.13(a), p. 543. The irreducible factors of a difference
of Frobenius powers are posed as an exercise. The count for all classes in the quotient
with repeated factors is derived here. -/
public theorem frobenius_collision_counts_on_thickened_polynomial_factors (K : Type*)
    [Field K] [Fintype K] (r : ℕ) (f : Fin r → K[X]) (M : ∀ i, (f i).Monic)
    (H : ∀ i, Irreducible (f i)) (J : Function.Injective f) (e : Fin r → ℕ) (E : ∀ i, 0 < e i)
    (s k : ℕ) (B : 0 < k) :
    let q := Fintype.card K;
    let h := ∏ i, (f i) ^ (e i);
    let d (i : Fin r) := (f i).natDegree
    Nat.card { x : AdjoinRoot h // x ^ (q ^ (s + k)) = x ^ (q ^ s) } =
        q ^ (∑ i : Fin r, (d i * (e i - ((e i - 1) / (q ^ s) + 1)) + (d i).gcd k)) ∧
      ((AdjoinRoot.root h) ^ (q ^ (s + k)) = (AdjoinRoot.root h) ^ (q ^ s) ↔
        ∀ i : Fin r, e i ≤ q ^ s ∧ d i ∣ k) := by
  intro q h d; let u (i : Fin r) := (f i) ^ (e i);
  let C := crt u (fun i j N ↦ ((pw f M H J) N).pow);
  have P (i : Fin r) : C (AdjoinRoot.root h) i = AdjoinRoot.root (u i) := rfl
  constructor
  · have eq (x : AdjoinRoot h) :
      x ^ (q ^ (s + k)) = x ^ (q ^ s) ↔ ∀ i, (C x i) ^ (q ^ (s + k)) = (C x i) ^ (q ^ s) := by
      rw [← C.injective.eq_iff, map_pow, map_pow]; exact funext_iff
    let b :=
      C.toEquiv.subtypeEquiv (p := fun x ↦ x ^ (q ^ (s + k)) = x ^ (q ^ s)) (q := fun z ↦
        ∀ i, (z i) ^ (q ^ (s + k)) = (z i) ^ (q ^ s)) eq
    let z :=
      b.trans
        (Equiv.subtypePiEquivPi (p := fun (i : Fin r) (x : Q (u i)) ↦
          x ^ (q ^ (s + k)) = x ^ (q ^ s)));
    rw [Nat.card_congr z, Nat.card_pi, ← prod_pow_eq_pow_sum]; apply prod_congr rfl;
    intro i _; exact loc (f i) (M i) (H i) (e i) s k (E i) B
  · rw [← C.injective.eq_iff, map_pow, map_pow, funext_iff]; apply forall_congr'; intro i;
    change
      (C (AdjoinRoot.root h) i) ^ (q ^ (s + k)) = (C (AdjoinRoot.root h) i) ^ (q ^ s) ↔ _;
    rw [P]; exact generator (f i) (H i) (e i) s k (E i) B

end MetaMathlibExt
