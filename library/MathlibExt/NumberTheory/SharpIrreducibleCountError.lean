/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Prime.Pow
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic

open Polynomial Finset

namespace MetaMathlibExt
namespace SharpIrreducibleCount

variable (F : Type*) [Field F] [Finite F]

private abbrev K := AlgebraicClosure F

noncomputable local instance closureDecEq : DecidableEq (K F) := Classical.decEq _

private noncomputable def rootsOf (f : F[X]) : Finset (K F) :=
  (f.rootSet (K F)).toFinite.toFinset

private noncomputable def layer (n : ℕ) := rootsOf F (X ^ Nat.card F ^ n - X)

private noncomputable def lower (n : ℕ) : Finset (K F) := by
  classical exact n.primeFactors.biUnion fun p => layer F (n / p)

private lemma poly_ne {n : ℕ} (hn : 0 < n) : (X ^ Nat.card F ^ n - X : F[X]) ≠ 0 :=
  X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' Finite.one_lt_card)

omit [Finite F] in
private lemma roots_card {f : F[X]} (hs : f.Separable) : (rootsOf F f).card = f.natDegree := by
  classical
  simpa [rootsOf, ← Nat.card_eq_finsetCard, Nat.card_eq_fintype_card] using
    Polynomial.card_rootSet_eq_natDegree (K := K F) hs (IsAlgClosed.splits _)

private lemma layer_card {n : ℕ} (hn : 0 < n) : (layer F n).card = Nat.card F ^ n := by
  let ft : Fintype F := Fintype.ofFinite F
  obtain ⟨p,hp⟩ := CharP.exists F
  let ch : CharP F p := hp
  have fp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨m,_,he⟩ := FiniteField.card F p
  have hd : p ∣ Nat.card F := by rw [Nat.card_eq_fintype_card, he]; exact dvd_pow_self _ m.ne_zero
  exact (roots_card F (galois_poly_separable p _ (hd.trans (dvd_pow_self _ hn.ne')))).trans
    (natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' Finite.one_lt_card))

private lemma mem_layer {n : ℕ} (hn : 0 < n) (x : K F) :
    x ∈ layer F n ↔ (minpoly F x).natDegree ∣ n := by
  classical
  have hi := minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := F) x)
  simp only [layer, rootsOf, Set.Finite.mem_toFinset, mem_rootSet_of_ne (poly_ne F hn)]
  rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
  exact ⟨minpoly.dvd F x, fun h => by obtain ⟨g,hg⟩ := h; rw [hg,map_mul,minpoly.aeval,zero_mul]⟩

private lemma layer_mono {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (h : d ∣ n) :
    layer F d ⊆ layer F n := fun x hx => (mem_layer F hn x).2 (((mem_layer F hd x).1 hx).trans h)

private lemma layer_inter {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    layer F a ∩ layer F b = layer F (a.gcd b) := by
  classical
  ext x
  rw [mem_inter, mem_layer F ha, mem_layer F hb, mem_layer F (Nat.gcd_pos_of_pos_left _ ha)]
  exact Nat.dvd_gcd_iff.symm

private lemma lower_sub {n : ℕ} (hn : 0 < n) : lower F n ⊆ layer F n := by
  classical
  intro x hx
  obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx
  have hd := Nat.dvd_of_mem_primeFactors hp
  exact layer_mono F (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.prime_of_mem_primeFactors hp).pos)
    hn (Nat.div_dvd_of_dvd hd) h

private lemma exact_degree {n : ℕ} (hn : 0 < n) (x : K F) :
    x ∈ layer F n \ lower F n ↔ (minpoly F x).natDegree = n := by
  classical
  rw [mem_sdiff, mem_layer F hn]
  let d := (minpoly F x).natDegree
  have hd : 0 < d := (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).natDegree_pos
  constructor
  · rintro ⟨⟨k,hk⟩,h⟩
    by_contra hne
    have hk1 : k ≠ 1 := by rintro rfl; simp_all
    obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd hk1
    have eq : n = p * (d*u) := by change n = d*k at hk; rw [hk,hu]; ring
    have eu : n/p = d*u := by rw [eq,Nat.mul_div_cancel_left _ hp.pos]
    apply h
    exact mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨hp,⟨_,eq⟩,hn.ne'⟩,
      (mem_layer F (Nat.div_pos (Nat.le_of_dvd hn ⟨_,eq⟩) hp.pos) x).2 ⟨u,eu⟩⟩
  · intro he
    rw [he]
    refine ⟨dvd_rfl,?_⟩
    rintro hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpos := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)) hpp.pos
    have hdv := (mem_layer F hpos x).1 hx
    rw [he] at hdv
    exact (Nat.div_lt_self hn hpp.one_lt).not_ge (Nat.le_of_dvd hpos hdv)

private abbrev Monics (n : ℕ) := {f : F[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n}

private lemma complement {n : ℕ} (hn : 0 < n) :
    (lower F n).card + n * Nat.card (Monics F n) = Nat.card F ^ n := by
  classical
  let E := layer F n \ lower F n
  let P := E.image (minpoly F)
  have hm (f) : f ∈ P ↔ f.Monic ∧ Irreducible f ∧ f.natDegree = n := by
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have hi := Algebra.IsIntegral.isIntegral (R := F) x
      exact ⟨minpoly.monic hi,minpoly.irreducible hi,(exact_degree F hn x).1 hx⟩
    · rintro ⟨hf,hi,hd⟩
      have hcard : (rootsOf F f).card = n :=
        (roots_card F (PerfectField.separable_of_irreducible hi)).trans hd
      obtain ⟨x,hx⟩ := card_pos.mp (hcard ▸ hn)
      have he : f = minpoly F x := minpoly.eq_of_irreducible_of_monic hi
        ((mem_rootSet_of_ne hi.ne_zero).mp (by simpa [rootsOf] using hx)) hf
      exact mem_image.mpr ⟨x,(exact_degree F hn x).2 (he ▸ hd),he.symm⟩
  have pc : Nat.card (Monics F n) = P.card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => (hm f).symm)
  have hfiber (f) (hf : f ∈ P) : E.filter (fun x => minpoly F x = f) = rootsOf F f := by
    obtain ⟨h₁,h₂,h₃⟩ := (hm f).1 hf
    ext x
    rw [mem_filter, rootsOf, Set.Finite.mem_toFinset, mem_rootSet_of_ne h₂.ne_zero]
    constructor
    · rintro ⟨_,rfl⟩
      exact minpoly.aeval F x
    · intro h
      obtain rfl := minpoly.eq_of_irreducible_of_monic h₂ h h₁
      exact ⟨(exact_degree F hn x).2 h₃,rfl⟩
  have hcount : E.card = P.card * n := by
    calc
      E.card = ∑ f ∈ P, (E.filter (fun x => minpoly F x = f)).card :=
        card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem _ hx)
      _ = ∑ _ ∈ P, n := sum_congr rfl fun f hf =>
        (congrArg Finset.card (hfiber f hf)).trans
          ((roots_card F (PerfectField.separable_of_irreducible ((hm f).1 hf).2.1)).trans
            ((hm f).1 hf).2.2)
      _ = _ := by simp
  have h := card_sdiff_add_card_eq_card (lower_sub F hn)
  rw [← layer_card F hn, pc, mul_comm n, ← hcount]
  change (lower F n).card + E.card = _
  simpa [E, Nat.add_comm] using h

private lemma pair_coordinates {n p t : ℕ} (hp : p ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
    (hne : p ≠ t) : ∃ u > 0, n = p*t*u ∧ n/p = t*u ∧ n / t = p*u := by
  obtain ⟨pp,pd,hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
  obtain ⟨u,hu⟩ := ((Nat.coprime_primes pp tp).2 hne).mul_dvd_of_dvd_of_dvd pd td
  refine ⟨u,by by_contra! h; simp_all,hu,?_,?_⟩
  · rw [hu,mul_assoc,Nat.mul_div_cancel_left _ pp.pos]
  · rw [hu,mul_comm p t,mul_assoc,Nat.mul_div_cancel_left _ tp.pos]

private lemma nearby {n t : ℕ} (hn : 1 < n) (ht : t ∈ n.primeFactors) (hne : n.minFac ≠ t)
    (hg : n / n.minFac < n / t + 3) :
    n.primeFactors = {n.minFac,t} ∧ (n ≠ 6 → n / t + 2 ≤ n / n.minFac) := by
  let p := n.minFac
  have hp : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
  obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpt : p < t := (Nat.minFac_le_of_dvd tp.two_le td).lt_of_ne hne
  obtain ⟨u,hu,eq,A,B⟩ := pair_coordinates hp ht hne
  change n/p < n / t + 3 at hg
  have epos : 0 < t - p := by omega
  have gap : n/p = n / t + (t-p)*u := by rw [A,B,← Nat.add_mul]; congr 1; omega
  have hu2 : u ≤ 2 := by nlinarith
  have ps : n.primeFactors = {p,t} := by
    ext z
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hz
      obtain ⟨zp,zd,_⟩ := Nat.mem_primeFactors.mp hz
      rw [eq] at zd
      rcases zp.dvd_mul.mp zd with h | h
      · rcases zp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq zp pp).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq zp tp).mp h)
      · have hl := Nat.le_of_dvd hu h
        have hmin := Nat.minFac_le_of_dvd zp.two_le (Nat.dvd_of_mem_primeFactors hz)
        change p ≤ z at hmin
        have := pp.two_le
        omega
    · rintro (rfl | rfl) <;> assumption
  refine ⟨ps,?_⟩
  change n ≠ 6 → n / t + 2 ≤ n / p
  intro h6
  by_contra! h
  have hmul : (t-p)*u = 1 := by nlinarith
  have e₁ : t-p = 1 := by nlinarith
  have e₂ : u = 1 := by nlinarith
  have ep := pp.eq_two_or_odd
  have et := tp.eq_two_or_odd
  have pp2 : 2 ≤ p := pp.two_le
  have tt : t = p+1 := by omega
  have p2 : p = 2 := by rcases ep with ep | ep <;> rcases et with et | et <;> omega
  have t3 : t = 3 := by omega
  exact h6 (by simpa [p2,t3,e₂] using eq)

private lemma min_mem {n : ℕ} (hn : 1 < n) : n.minFac ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩

private lemma lpos {n p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n / p :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.dvd_of_mem_primeFactors hp)) (Nat.prime_of_mem_primeFactors hp).pos

omit [Finite F] in
private lemma incl_layer {n p : ℕ} (hp : p ∈ n.primeFactors) : layer F (n/p) ⊆ lower F n :=
  fun _ hx => mem_biUnion.mpr ⟨p,hp,hx⟩

private lemma lower_eq {n : ℕ} (hn : 1 < n) :
    (lower F n).card = Nat.card F ^ (n / n.minFac) ↔ IsPrimePow n := by
  classical
  let p := n.minFac
  have hp := min_mem hn
  have A := layer_card F (lpos hp)
  have sub := incl_layer F hp
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  constructor
  · intro h
    have he : lower F n = layer F (n/p) := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
    suffices n.primeFactors = {p} by simp [this]
    apply eq_singleton_iff_unique_mem.mpr ⟨hp,?_⟩
    intro t ht
    by_contra hne
    obtain ⟨u,hu,_,ha,hb⟩ := pair_coordinates hp ht (Ne.symm hne)
    have inc : layer F (n / t) ⊆ layer F (n/p) := he ▸ incl_layer F ht
    have inter := layer_inter F (lpos ht) (lpos hp)
    rw [Finset.inter_eq_left.mpr inc] at inter
    have hh := congrArg Finset.card inter
    rw [layer_card F (lpos ht),layer_card F (Nat.gcd_pos_of_pos_left _ (lpos ht)),hb,ha,
      Nat.gcd_mul_right] at hh
    have cp := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors ht)).mpr (Ne.symm hne)
    change p.Coprime t at cp
    rw [cp.gcd_eq_one] at hh
    have x := Nat.pow_right_injective (Finite.one_lt_card (α := F)) hh
    have pp := (Nat.prime_of_mem_primeFactors hp).two_le
    dsimp [p] at *
    nlinarith
  · intro h
    obtain ⟨t,ht⟩ := Finset.card_eq_one.mp h
    have : t = n.minFac := by simpa [ht,eq_comm] using hp
    subst t
    simp [lower,ht,A]

private lemma series_lt (q b : ℕ) (hq : 2 ≤ q) : ∑ i ∈ range b, q^i < q^b := by
  induction b with
  | zero => simp
  | succ b h => rw [Finset.sum_range_succ,pow_succ]; nlinarith [Nat.one_le_pow b q (by omega)]

private lemma upper_far {n : ℕ} (hn : 1 < n)
    (hf : ∀ t ∈ n.primeFactors, t ≠ n.minFac → n / t + 3 ≤ n / n.minFac) :
    (Nat.card F)^2 * (lower F n).card < ((Nat.card F)^2 + Nat.card F - 1) *
      (Nat.card F)^(n / n.minFac) := by
  classical
  let q := Nat.card F
  let p := n.minFac
  let a := n/p
  have hq : 2 ≤ q := Finite.one_lt_card
  have hp := min_mem hn
  have ha := layer_card F (lpos hp)
  change (layer F a).card = q^a at ha
  let U := (range (a-2)).biUnion (layer F)
  by_cases he : ∀ t ∈ n.primeFactors, t = p
  · have hh : n.primeFactors = {p} := eq_singleton_iff_unique_mem.mpr ⟨hp,he⟩
    have heq : lower F n = layer F a := by simp [lower,hh,a]
    rw [heq,ha]
    change q^2 * q^a < (q^2+q-1) * q^a
    gcongr
    omega
  push Not at he
  obtain ⟨t,ht,htp⟩ := he
  have gap : n / t + 3 ≤ a := hf t ht htp
  have bound : lower F n ⊆ layer F a ∪ U := by
    intro x hx
    obtain ⟨r,hr,hx⟩ := mem_biUnion.mp hx
    by_cases eq : r=p
    · subst r; exact mem_union_left _ hx
    · have h : n / r + 3 ≤ a := hf r hr eq
      exact mem_union_right _ (mem_biUnion.mpr ⟨n / r, mem_range.mpr (by omega), hx⟩)
  have h₁ := (card_le_card bound).trans (card_union_le ..)
  have h₂ : U.card ≤ ∑ i ∈ range (a-2), q^i := by
    refine (card_biUnion_le).trans (sum_le_sum fun i _ => ?_)
    rcases i with _ | i
    · simp [layer,rootsOf]
    · exact (layer_card F (Nat.succ_pos _)).le
  have h₃ := series_lt q (a-2) hq
  have eq : q^a = q^2 * q^(a-2) := by
    have ha3 : 3 ≤ a := (Nat.le_add_left _ _).trans gap
    have he : 2 + (a-2) = a := Nat.add_sub_of_le (show 2 ≤ a by omega)
    rw [← pow_add,he]
  have hh : (lower F n).card < q^a + q^(a-2) := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hh (by positivity : 0 < q^2)
  change q^2 * (lower F n).card < (q^2+q-1)*q^a
  calc
    _ < q^2 * q^a + q^a := by rw [mul_add,← eq] at hm; exact hm
    _ = (q^2 + 1) * q^a := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private lemma upper_near {n t : ℕ} (hn : 1 < n) (h6 : n ≠ 6) (ht : t ∈ n.primeFactors)
    (hne : n.minFac ≠ t) (hg : n / n.minFac < n / t + 3) :
    (Nat.card F)^2 * (lower F n).card < ((Nat.card F)^2 + Nat.card F - 1) *
      (Nat.card F)^(n / n.minFac) := by
  classical
  obtain ⟨hs,hgap⟩ := nearby hn ht hne hg
  have hp := min_mem hn
  let q := Nat.card F
  let a := n / n.minFac
  let b := n / t
  let X := layer F a
  let Y := layer F b
  have hx : X.card = q^a := layer_card F (lpos hp)
  have hy : Y.card = q^b := layer_card F (lpos ht)
  have hu : lower F n = X ∪ Y := by simp [lower,hs,X,Y,a,b]
  have hi : 0 < (X ∩ Y).card := by
    rw [layer_inter F (lpos hp) (lpos ht),layer_card F (Nat.gcd_pos_of_pos_left _ (lpos hp))]
    exact pow_pos (by have := Finite.one_lt_card (α := F); omega) _
  have hxy := card_union_add_card_inter X Y
  have hq : 2 ≤ q := Finite.one_lt_card
  have hlt : (X ∪ Y).card < q^a + q^b := by omega
  have hpow : q^2*q^b ≤ q^a := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    have := hgap h6
    omega
  rw [hu]
  change q^2*(X ∪ Y).card < (q^2+q-1)*q^a
  calc
    _ < q^2 * (q^a+q^b) := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    _ ≤ (q^2+1)*q^a := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private lemma sixth : (Nat.card F)^2 * (lower F 6).card =
    ((Nat.card F)^2 + Nat.card F - 1) * (Nat.card F)^3 := by
  classical
  have he : lower F 6 = layer F 3 ∪ layer F 2 := by
    have h : (6:ℕ).primeFactors = {2,3} := by
      change (2*3 : ℕ).primeFactors = _
      rw [Nat.primeFactors_mul (by decide) (by decide), Nat.Prime.primeFactors Nat.prime_two,
        Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
      decide
    simp [lower,h]
  have h := card_union_add_card_inter (layer F 3) (layer F 2)
  rw [← he,layer_inter F (by decide : 0<3) (by decide : 0<2)] at h
  norm_num [layer_card] at h
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  have hsub : 1 ≤ (Nat.card F)^2 + Nat.card F := by omega
  zify [hsub] at h hq ⊢
  nlinarith [congrArg (fun z : ℤ => (Nat.card F : ℤ)^2*z) h]

end SharpIrreducibleCount

open SharpIrreducibleCount in
/-- **A sharp error bound for counting monic irreducible polynomials.**
Assume the field is finite of order q and the degree n is at least two. Let I be the number of
monic irreducibles of degree n, and A the size of the largest proper subfield of $\mathbb F_{q^n}$
containing $\mathbb F_q$, namely q raised to the quotient of n by its smallest prime factor.
The deficit qⁿ−nI is at least
A and at most (1+1/q−1/q²)A. Lower equality holds exactly for prime-power degrees, and upper
equality exactly in degree six. Thus the upper multiplier cannot be decreased for any fixed q.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018),
[Appendix C, Theorem C.7](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=281) and
[Exercise C.1, p. 282](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=282).
The exercise asks for an improved estimate. The sharp constant and equality cases are derived
here. -/
public theorem a_sharp_error_bound_for_counting_monic_irreducibles
    (F : Type*) [Field F] [Finite F] {n : ℕ} (hn : 2 ≤ n) :
    let q := Nat.card F
    let A := q^(n / n.minFac)
    let I := Nat.card {f : F[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n}
    let D := q^n - n*I
    A ≤ D ∧ q^2*D ≤ (q^2+q-1)*A ∧ (A = D ↔ IsPrimePow n) ∧
      (q^2*D = (q^2+q-1)*A ↔ n=6) := by
  dsimp only
  have hc := complement F (by omega : 0<n)
  have hD : Nat.card F^n - n*Nat.card (Monics F n) = (lower F n).card := by omega
  rw [show Nat.card F ^ n - n * Nat.card {f : F[X] // f.Monic ∧ Irreducible f ∧ f.natDegree = n} =
    (lower F n).card from hD]
  have hp := min_mem hn
  refine ⟨(layer_card F (lpos hp)) ▸ card_le_card (incl_layer F hp), ?_,
    eq_comm.trans (lower_eq F hn), ?_⟩
  all_goals
    by_cases hs : n=6
    · subst n
      norm_num [sixth]
    · have hlt : (Nat.card F)^2*(lower F n).card <
          ((Nat.card F)^2 + Nat.card F - 1)*(Nat.card F)^(n / n.minFac) := by
        by_cases h : ∀ t ∈ n.primeFactors, t ≠ n.minFac → n / t + 3 ≤ n / n.minFac
        · exact upper_far F hn h
        push Not at h
        obtain ⟨t,ht,he,hg⟩ := h
        exact upper_near F hn hs ht he.symm hg
      first | exact hlt.le | simp [hlt.ne,hs]

end MetaMathlibExt
