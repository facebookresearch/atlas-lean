/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Witness counts in truncated polynomial rings
-/

namespace TruncatedWitnesses
open Polynomial AdjoinRoot Finset

variable {K : Type*} [Field K]
private abbrev R (K : Type*) [Field K] (n : ℕ) :=
  AdjoinRoot ((X : Polynomial K) ^ n)

private noncomputable abbrev t (K : Type*) [Field K] (n : ℕ) :=
  root ((X : Polynomial K) ^ n)

private lemma cardR [Fintype K] (n : ℕ) : Nat.card (R K n) = (Fintype.card K) ^ n := by
  let B := powerBasis' (show ((X : Polynomial K) ^ n).Monic from monic_X.pow n)
  rw [Nat.card_congr B.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
    powerBasis'_dim, natDegree_X_pow, Nat.card_eq_fintype_card]

private instance finiteTruncated [Finite K] (n : ℕ) : Finite (R K n) := by
  let instTruncatedCoefficientFintype : Fintype K := Fintype.ofFinite K
  exact Nat.finite_of_card_ne_zero (by rw [cardR]; positivity)

private lemma nil (n : ℕ) : t K n ^ n = 0 := by
  dsimp only [t]; rw [← mk_X, ← map_pow]
  exact mk_self

private lemma unit_of_not {n : ℕ} {x : R K n} (h : ¬t K n ∣ x) : IsUnit x := by
  obtain ⟨f, rfl⟩ := mk_surjective x
  have cp : IsCoprime (X : Polynomial K) f :=
    (irreducible_X.isCoprime_or_dvd f).resolve_right
      (fun e => h (by simpa only [mk_X] using map_dvd (mk ((X : Polynomial K) ^ n)) e))
  have z := (cp.symm.pow_right (n := n)).map (mk ((X : Polynomial K) ^ n))
  rw [mk_self] at z; exact z.isUnit_of_dvd (dvd_zero _)

private noncomputable abbrev I (K : Type*) [Field K] (n k : ℕ) : AddSubgroup (R K n) :=
  (Ideal.span ({t K n ^ k} : Set (R K n))).toAddSubgroup

private lemma memI {n k : ℕ} {x : R K n} : x ∈ I K n k ↔ t K n ^ k ∣ x :=
  Ideal.mem_span_singleton

private lemma mono {k n : ℕ} (h : k ≤ n) :
    Ideal.span ({(X : Polynomial K) ^ n} : Set (Polynomial K)) ≤
      Ideal.span ({X ^ k} : Set (Polynomial K)) :=
  Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)

private noncomputable abbrev red {k n : ℕ} (h : k ≤ n) : R K n →+* R K k :=
  Ideal.Quotient.factor (mono h)

private lemma cardI [Fintype K] (n k : ℕ) (h : k ≤ n) :
    Nat.card (I K n k) = (Fintype.card K) ^ (n - k) := by
  let f : R K n →+* R K k := red h
  have s : Function.Surjective f := Ideal.Quotient.factor_surjective _
  have eq : f.toAddMonoidHom.ker = I K n k := by
    ext x; obtain ⟨g, rfl⟩ := mk_surjective x
    change mk ((X : Polynomial K) ^ k) g = 0 ↔ _; rw [mk_eq_zero, memI]
    constructor
    · intro e; simpa only [map_pow, mk_X] using map_dvd (mk ((X : Polynomial K) ^ n)) e
    · rintro ⟨y, e⟩; have z := congrArg f e
      change mk ((X : Polynomial K) ^ k) g = _ at z; rw [map_mul, map_pow] at z
      change mk ((X : Polynomial K) ^ k) g = t K k ^ k * f y at z
      rw [nil, zero_mul] at z; exact mk_eq_zero.mp z
  have idx : (I K n k).index = (Fintype.card K) ^ k := by
    rw [← eq, AddSubgroup.index_ker,
      show f.toAddMonoidHom.range = ⊤ from AddMonoidHom.range_eq_top.mpr s]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans (cardR k)
  have c := (I K n k).index_mul_card; rw [idx, cardR] at c
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (Fintype.card K) ^ k by positivity)
  rw [← pow_add, Nat.add_sub_of_le h]; exact c

private lemma ann (n k : ℕ) (h : k ≤ n) (x : R K n) :
    t K n ^ k * x = 0 ↔ x ∈ I K n (n - k) := by
  obtain ⟨a, rfl⟩ := mk_surjective x; rw [memI]; constructor
  · intro e
    have z : ((X : Polynomial K) ^ n) ∣ X ^ k * a :=
      mk_eq_zero.mp (by rw [map_mul, map_pow, mk_X]; exact e)
    have v : (X : Polynomial K) ^ (n - k) ∣ a := by
      apply (mul_dvd_mul_iff_left (pow_ne_zero k X_ne_zero)).mp; convert z using 1
      rw [← pow_add, Nat.add_sub_of_le h]
    simpa only [map_pow, mk_X] using map_dvd (mk ((X : Polynomial K) ^ n)) v
  · rintro ⟨y, e⟩; rw [e, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h, nil, zero_mul]

private abbrev layer {n : ℕ} (k : ℕ) (x : R K n) : Prop :=
  x ∈ I K n k ∧ x ∉ I K n (k + 1)

private lemma writeUnit {n k : ℕ} {x : R K n} (h : layer k x) :
    ∃ u : (R K n)ˣ, x = t K n ^ k * u := by
  obtain ⟨v, rfl⟩ := memI.mp h.1
  have uv : IsUnit v :=
    unit_of_not
      (by
        rintro ⟨c, rfl⟩; apply h.2; apply memI.mpr
        exact ⟨c, by rw [pow_succ, mul_assoc]⟩)
  exact ⟨uv.unit, by rw [uv.unit_spec]⟩

open Classical in
private lemma lowest {n : ℕ} {x : R K n} (h : x ≠ 0) : ∃! k : Fin n, layer k.val x := by
  let M := Nat.findGreatest (fun k => t K n ^ k ∣ x) n
  have z : t K n ^ M ∣ x :=
    Nat.findGreatest_spec (P := fun k => t K n ^ k ∣ x) (m := 0) (Nat.zero_le n) (by simp)
  have lt : M < n :=
    lt_of_le_of_ne (Nat.findGreatest_le _)
      (by intro e; rw [e, nil, zero_dvd_iff] at z; exact h z)
  have no : ¬t K n ^ (M + 1) ∣ x := by
    intro d
    have := Nat.le_findGreatest (P := fun k => t K n ^ k ∣ x) (show M + 1 ≤ n by omega) d
    omega
  refine ⟨⟨M, lt⟩, ⟨memI.mpr z, fun q => no (memI.mp q)⟩, ?_⟩; intro k h; apply Fin.ext
  apply le_antisymm (Nat.le_findGreatest k.isLt.le (memI.mp h.1)); by_contra! l
  exact h.2 (memI.mpr ((pow_dvd_pow _ (show k.val + 1 ≤ M by omega)).trans z))

private abbrev W {n : ℕ} (x y : R K n) :=
  { v : R K n × R K n // x = v.1 * y ∧ y = v.2 * x }

private abbrev L (K : Type*) [Field K] (n k : ℕ) :=
  { x : R K n // layer k x }

private lemma nonzero {n k : ℕ} {x : R K n} (h : layer k x) : x ≠ 0 := fun e =>
  h.2 (e ▸ (I K n (k + 1)).zero_mem)

private lemma transfer {n k : ℕ} {x y : R K n} (h : layer k x) (v : W x y) : layer k y := by
  have go {a b : R K n} (l : ℕ) (d : a ∣ b) (z : a ∈ I K n l) : b ∈ I K n l :=
    memI.mpr ((memI.mp z).trans d)
  have ab : x ∣ y := ⟨v.1.2, v.2.2.trans (mul_comm ..)⟩
  have ba : y ∣ x := ⟨v.1.1, v.2.1.trans (mul_comm ..)⟩
  exact ⟨go _ ab h.1, fun z => h.2 (go _ ba z)⟩

private lemma particular {n k : ℕ} {x y : R K n} (hx : layer k x) (hy : layer k y) :
    ∃ c : (R K n)ˣ, x = (c : R K n) * y := by
  obtain ⟨u, h⟩ := writeUnit hx; obtain ⟨v, j⟩ := writeUnit hy; refine ⟨u * v⁻¹, ?_⟩
  rw [h, j, Units.val_mul]
  calc
    _ = t K n ^ k * ↑u * ((↑v⁻¹ : R K n) * ↑v) := by rw [v.inv_mul, mul_one]
    _ = _ := by ring

private lemma coset {n k : ℕ} (hk : k ≤ n) {x y c0 : R K n} (hy : layer k y)
    (eq : x = c0 * y) (c : R K n) : x = c * y ↔ t K n ^ (n - k) ∣ c - c0 := by
  obtain ⟨u, v⟩ := writeUnit hy; rw [eq, ← memI, ← ann _ _ hk]
  have e : ((c - c0) * y = 0) ↔ t K n ^ k * (c - c0) = 0 := by
    rw [v,
      show (c - c0) * (t K n ^ k * (u : R K n)) = (t K n ^ k * (c - c0)) * (u : R K n) by
        ring]
    exact
      ⟨fun h => by
        calc
          _ = (t K n ^ k * (c - c0)) * ((u : R K n) * ↑u⁻¹) := by rw [u.mul_inv, mul_one]
          _ = 0 := by rw [← mul_assoc, h, zero_mul],
        fun h => by rw [h, zero_mul]⟩
  rw [← e, sub_mul, sub_eq_zero, eq_comm]

private lemma mustUnit {n k : ℕ} {x y c : R K n} (hx : layer k x) (hy : layer k y)
    (hc : x = c * y) : IsUnit c := by
  apply unit_of_not; intro d; apply hx.2
  apply memI.mpr; rw [hc, pow_succ]
  exact mul_dvd_mul (memI.mp hy.1) d |>.trans (dvd_of_eq (mul_comm ..))

private noncomputable def shiftEq {n k : ℕ} {x y c0 : R K n} (hk : k ≤ n) (hy : layer k y)
    (eq : x = c0 * y) : { c : R K n // x = c * y } ≃ I K n (n - k)
    where
  toFun c := ⟨c.1 - c0, memI.mpr ((coset hk hy eq c.1).mp c.2)⟩
  invFun z := ⟨z.1 + c0, (coset hk hy eq _).mpr (by simpa using memI.mp z.2)⟩
  left_inv _ := Subtype.ext (sub_add_cancel ..)
  right_inv _ := Subtype.ext (add_sub_cancel_right ..)

private lemma single [Fintype K] {n k : ℕ} (hk : k ≤ n) {x y : R K n} (hx : layer k x)
    (hy : layer k y) : Nat.card { c : R K n // x = c * y } = Fintype.card K ^ k := by
  obtain ⟨u, h⟩ := particular hx hy
  rw [Nat.card_congr (shiftEq hk hy h), cardI _ _ (Nat.sub_le ..), Nat.sub_sub_self hk]

private lemma pairs [Fintype K] {n k : ℕ} (hk : k ≤ n) {x y : R K n} (hx : layer k x)
    (hy : layer k y) : Nat.card (W x y) = Fintype.card K ^ (2 * k) := by
  let e : W x y ≃ { c : R K n // x = c * y } × { d : R K n // y = d * x } :=
    { toFun := fun v => (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩),
      invFun := fun v => ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, single hk hx hy, single hk hy hx, two_mul, pow_add]

private lemma invPairs [Fintype K] {n k : ℕ} (hk : k ≤ n) {x y : R K n} (hx : layer k x)
    (hy : layer k y) :
    Nat.card { v : R K n × R K n // (x = v.1 * y ∧ y = v.2 * x) ∧ v.1 * v.2 = 1 } =
      Fintype.card K ^ k := by
  classical
  let e :
    { v : R K n × R K n // (x = v.1 * y ∧ y = v.2 * x) ∧ v.1 * v.2 = 1 } →
      { c : R K n // x = c * y } :=
    fun v => ⟨v.1.1, v.2.1.1⟩
  refine (Nat.card_eq_of_bijective e ?_).trans (single hk hx hy); constructor
  · rintro ⟨⟨c, d⟩, a⟩ ⟨⟨f, g⟩, b⟩ z; obtain rfl : c = f := congrArg Subtype.val z
    apply Subtype.ext; change (c, d) = (c, g); congr 1
    apply (mustUnit hx hy a.1.1).mul_right_inj.mp; exact a.2.trans b.2.symm
  · rintro ⟨c, h⟩; obtain ⟨u, rfl⟩ := mustUnit hx hy h
    refine ⟨⟨(↑u, ↑u⁻¹), ⟨h, ?_⟩, u.mul_inv⟩, rfl⟩
    rw [h, ← mul_assoc, u.inv_mul, one_mul]

private lemma layerCard [Fintype K] {n k : ℕ} (hk : k < n) :
    Nat.card (L K n k) = (Fintype.card K - 1) * Fintype.card K ^ (n - (k + 1)) := by
  classical
  let instRingElements : Fintype (R K n) := Fintype.ofFinite _
  let A (l : ℕ) : Finset (R K n) := univ.filter fun x => x ∈ I K n l
  have cnt (l : ℕ) (p : l ≤ n) : (A l).card = Fintype.card K ^ (n - l) := by
    rw [← cardI n l p]; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have sub : A (k + 1) ⊆ A k := by
    intro x h
    exact
      mem_filter.mpr
        ⟨mem_univ _,
          memI.mpr ((pow_dvd_pow _ (Nat.le_succ k)).trans (memI.mp (mem_filter.mp h).2))⟩
  have eq : univ.filter (layer (K := K) (n := n) k) = A k \ A (k + 1) := by
    ext x
    simp [layer, A]
  change Nat.card { x : R K n // layer k x } = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, eq, card_sdiff_of_subset sub,
    cnt k hk.le, cnt _ hk]
  rw [show n - k = n - (k + 1) + 1 by omega, pow_succ, Nat.sub_one_mul,
    mul_comm (Fintype.card K)]

private abbrev Total (K : Type*) [Field K] (n : ℕ) :=
  { v : (R K n × R K n) × (R K n × R K n) //
    v.1.1 ≠ 0 ∧ v.1.2 ≠ 0 ∧ v.1.1 = v.2.1 * v.1.2 ∧ v.1.2 = v.2.2 * v.1.1 }

private abbrev Block (K : Type*) [Field K] (n k : ℕ) :=
  Σ x : L K n k, Σ y : L K n k, W x.val y.val

private def forget {n : ℕ} (u : Σ k : Fin n, Block K n k.val) : Total K n :=
  ⟨((u.2.1.val, u.2.2.1.val), u.2.2.2.val), nonzero u.2.1.property,
    nonzero u.2.2.1.property, u.2.2.2.property⟩

private lemma forgetBij (n : ℕ) : Function.Bijective (@forget K _ n) := by
  constructor
  · rintro ⟨k, ⟨⟨x, hx⟩, ⟨⟨y, hy⟩, ⟨v, hv⟩⟩⟩⟩ ⟨j, ⟨⟨x', hx'⟩, ⟨⟨y', hy'⟩, ⟨v', hv'⟩⟩⟩⟩ h
    have eq := congrArg Subtype.val h; change ((x, y), v) = ((x', y'), v') at eq; cases eq
    have e : k = j := (lowest (nonzero hx)).unique hx hx'; cases e; rfl
  · rintro ⟨⟨⟨x, y⟩, v⟩, hx, hy, hv⟩; obtain ⟨k, h, _⟩ := lowest hx
    let z : W x y := ⟨v, hv⟩; exact ⟨⟨k, ⟨⟨x, h⟩, ⟨⟨y, transfer h z⟩, z⟩⟩⟩, rfl⟩

private lemma countBlock [Fintype K] (n : ℕ) (k : Fin n) :
    Nat.card (Block K n k.val) =
      (Fintype.card K - 1) ^ 2 * Fintype.card K ^ (2 * n - 2) := by
  classical
  let instLayer : Fintype (L K n k.val) := Fintype.ofFinite _
  have c := layerCard (K := K) k.isLt; change Nat.card (L K n k.val) = _ at c
  have row (x : L K n k.val) :
    Nat.card (Σ y : L K n k.val, W x.val y.val) =
      Nat.card (L K n k.val) * Fintype.card K ^ (2 * k.val) := by
    rw [Nat.card_sigma]
    simp only [pairs k.isLt.le x.property (Subtype.property _), sum_const, card_univ,
      smul_eq_mul, Nat.card_eq_fintype_card]
  change Nat.card (Σ x : L K n k.val, Σ y : L K n k.val, W x.val y.val) = _
  rw [Nat.card_sigma]; simp only [row, sum_const, card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, c]
  have e : 2 * (n - (k.val + 1)) + 2 * k.val = 2 * n - 2 := by omega
  calc
    _ =
        (Fintype.card K - 1) ^ 2 *
          (Fintype.card K ^ (2 * (n - (k.val + 1))) * Fintype.card K ^ (2 * k.val)) :=
      by rw [Nat.mul_comm 2 (n - (k.val + 1)), pow_mul]; ring
    _ = _ := by rw [← pow_add, e]

private lemma total [Fintype K] (n : ℕ) :
    Nat.card (Total K n) = n * (Fintype.card K - 1) ^ 2 * Fintype.card K ^ (2 * n - 2) := by
  classical
  have f (k : Fin n) : Finite (Block K n k.val) := by dsimp [Block]; infer_instance
  rw [← Nat.card_eq_of_bijective forget (forgetBij (K := K) n), Nat.card_sigma]
  simp only [countBlock, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma emptyLeft {n : ℕ} {y : R K n} (hy : y ≠ 0) : IsEmpty (W 0 y) :=
  ⟨fun w => hy (w.2.2.trans (mul_zero _))⟩

private lemma emptyRight {n : ℕ} {x : R K n} (hx : x ≠ 0) : IsEmpty (W x 0) :=
  ⟨fun w => hx (w.2.1.trans (mul_zero _))⟩

private lemma zeroCount [Fintype K] (n : ℕ) :
    Nat.card (W (0 : R K n) 0) = Fintype.card K ^ (2 * n) := by
  let e : W (0 : R K n) 0 ≃ R K n × R K n :=
    { toFun := Subtype.val, invFun := fun v => ⟨v, by simp⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, cardR, two_mul, pow_add]

private lemma coefficients {n k : ℕ} (hk : k < n) (p : K[X]) :
    layer k (mk ((X : K[X]) ^ n) p) ↔ (∀ i < k, p.coeff i = 0) ∧ p.coeff k ≠ 0 := by
  have part (l : ℕ) (h : l ≤ n) :
    mk ((X : K[X]) ^ n) p ∈ I K n l ↔ ∀ i < l, p.coeff i = 0 := by
    rw [← X_pow_dvd_iff, memI]; constructor
    · rintro ⟨v, e⟩; let f : R K n →+* R K l := red h; have a := congrArg f e
      change mk ((X : K[X]) ^ l) p = _ at a; rw [map_mul, map_pow] at a
      change mk ((X : K[X]) ^ l) p = t K l ^ l * f v at a; rw [nil, zero_mul] at a
      exact mk_eq_zero.mp a
    · intro e; simpa only [map_pow, mk_X] using map_dvd (mk ((X : K[X]) ^ n)) e
  change (_ ∧ ¬_) ↔ _; rw [part _ hk.le, part _ hk]; constructor
  · rintro ⟨a, b⟩; refine ⟨a, fun c => b ?_⟩; intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact a i h
    · exact c
  · rintro ⟨a, b⟩; exact ⟨a, fun h => b (h k (Nat.lt_succ_self _))⟩

/-- **Mutual divisibility in a truncated polynomial ring.**
Let $R=\mathbf F_q[t]/(t^N)$ for a natural number $N$ (at $N = 0$, $R$ is the zero ring with no
nonzero elements, so $0$ nonzero quadruples and $q^0 = 1$ pair at $x = y = 0$). Consider the
equations $x=cy$
and $y=dx$ in $R$. For nonzero $x,y$, witnesses exist precisely when the
first nonzero coefficients of $x$ and $y$ have the same index $k$. In this
case the possible values of $c$ form a single class modulo $t^{N-k}$,
as do those of $d$. All are units. There are $q^{2k}$ pairs $(c,d)$, or
$q^k$ if $cd=1$ is required. Exactly one zero among $x,y$ gives no pairs;
$x=y=0$ gives $q^{2N}$ unrestricted pairs.

Each of the $N$ possible values of $k$ contributes $(q-1)^2q^{2N-2}$
quadruples. The total with $x,y\ne0$ is therefore $N(q-1)^2q^{2N-2}$.
For $q=3$ and $N=7$ it is $14880348$.

Source: B. Poonen, [Hilbert’s Tenth Problem over rings of number-theoretic interest](https://math.mit.edu/~poonen/papers/aws2003.pdf#page=14),
§13, step (4), p. 14. Mutual divisibility expresses equality of valuations
in the notes. The finite witness counts here are for the truncated ring. -/
public theorem mutual_divisibility_witnesses_in_truncated_function_field_rings (K : Type*)
    [Field K] [Fintype K] (N : ℕ) :
    let A := AdjoinRoot ((X : K[X]) ^ N)
    let t := AdjoinRoot.root ((X : K[X]) ^ N)
    let q := Fintype.card K
    let S (k : ℕ) (x : A) := t ^ k ∣ x ∧ ¬t ^ (k + 1) ∣ x
    let V (x y : A) := { p : A × A // x = p.1 * y ∧ y = p.2 * x }
    let T : Type _ :=
      { v : (A × A) × (A × A) //
        v.1.1 ≠ 0 ∧ v.1.2 ≠ 0 ∧ v.1.1 = v.2.1 * v.1.2 ∧ v.1.2 = v.2.2 * v.1.1 }
    (∀ (p : K[X]) (k : Fin N),
        S k (AdjoinRoot.mk ((X : K[X]) ^ N) p) ↔
          (∀ i < k.val, p.coeff i = 0) ∧ p.coeff k ≠ 0) ∧
      (∀ x : A, x ≠ 0 → ∃! k : Fin N, S k x) ∧
        (∀ x y : A, x ≠ 0 → y ≠ 0 → (Nonempty (V x y) ↔ ∃ k : Fin N, S k x ∧ S k y)) ∧
          (∀ (k : Fin N) (x y : A),
              S k x →
                S k y →
                  Nat.card (V x y) = q ^ (2 * k.val) ∧
                    Nat.card
                          { p : A × A // (x = p.1 * y ∧ y = p.2 * x) ∧ p.1 * p.2 = 1 } =
                        q ^ k.val ∧
                      (∀ c d : A, x = c * y → y = d * x → IsUnit c ∧ IsUnit d) ∧
                        ∃ c0 d0 : A,
                          x = c0 * y ∧
                            y = d0 * x ∧
                              (∀ c : A, x = c * y ↔ t ^ (N - k.val) ∣ c - c0) ∧
                                (∀ d : A, y = d * x ↔ t ^ (N - k.val) ∣ d - d0)) ∧
            (∀ x : A, x ≠ 0 → IsEmpty (V 0 x) ∧ IsEmpty (V x 0)) ∧
              Nat.card (V 0 0) = q ^ (2 * N) ∧
                (∀ k : Fin N,
                    Nat.card
                        (Σ x : { v : A // S k v },
                          Σ y : { v : A // S k v }, V x.val y.val) =
                      (q - 1) ^ 2 * q ^ (2 * N - 2)) ∧
                  Nat.card T = N * (q - 1) ^ 2 * q ^ (2 * N - 2) ∧
                    (q = 3 → N = 7 → Nat.card T = 14880348) := by
  intro A tt q S V T
  have ident : S = (fun k (x : R K N) => layer k x) := by
    funext k x; apply propext
    exact and_congr memI.symm (not_congr memI.symm)
  rw [ident]
  have c := total (K := K) N
  refine
    ⟨fun p k => coefficients k.isLt p, fun x h => lowest h, ?_, ?_, fun _ h =>
      ⟨emptyLeft h, emptyRight h⟩, zeroCount _, countBlock (K := K) N, c, ?_⟩
  · intro x y hx _; constructor
    · rintro ⟨v⟩; obtain ⟨k, h, _⟩ := lowest hx; exact ⟨k, h, transfer h v⟩
    · rintro ⟨k, h, j⟩; obtain ⟨c, e⟩ := particular h j; obtain ⟨d, f⟩ := particular j h
      exact ⟨⟨(c, d), e, f⟩⟩
  · intro k x y a b; obtain ⟨c, e⟩ := particular a b; obtain ⟨d, f⟩ := particular b a
    exact
      ⟨pairs k.isLt.le a b, invPairs k.isLt.le a b, fun _ _ h j =>
        ⟨mustUnit a b h, mustUnit b a j⟩, c, d, e, f, coset k.isLt.le b e,
        coset k.isLt.le a f⟩
  · intro h j; change Fintype.card K = 3 at h; exact c.trans (by rw [h, j]; decide)


end TruncatedWitnesses
