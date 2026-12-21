/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Tensor trace congruences at two split primes
-/
namespace TensorTraceCongruences
open Matrix Polynomial Finset
open scoped Kronecker
private abbrev I :=
  Fin 18

private def power (i : I) : ℕ :=
  i.val + 5

private def m (i : I) : ℕ :=
  2 ^ power i

private def smallExp (i : I) : ℕ :=
  (power i + 1) / 2

private def cut (i : I) (b : Bool) : ℕ :=
  if b then smallExp i else power i

private abbrev R (i : I) :=
  ZMod (m i)

private instance instNZ (i : I) : NeZero (m i) :=
  ⟨pow_ne_zero _ (by decide)⟩

private def comp {K : Type*} [CommRing K] (p a : K) : Matrix (Fin 2) (Fin 2) K :=
  !![0, -p; 1, a]

private noncomputable def cp {K : Type*} [CommRing K] (p a b : K) : K[X] :=
  ((comp p a) ⊗ₖ (comp p b)).charpoly

private lemma characteristic {K : Type*} [CommRing K] (p a b : K) :
    cp p a b =
      X ^ 4 - C (a * b) * X ^ 3 + C (p * (a ^ 2 + b ^ 2) - 2 * p ^ 2) * X ^ 2 -
          C (p ^ 2 * a * b) * X +
        C (p ^ 4) := by
  let e : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv
  let t := ((comp p a) ⊗ₖ (comp p b))
  have eq :
    Matrix.reindex e e t =
      !![0, 0, 0, p ^ 2; 0, 0, -p, -p * b; 0, -p, 0, -a * p; 1, b, a, a * b] := by
    ext r c; fin_cases r <;> fin_cases c
    · exact (by ring : (0 : K) * (0 : K) = 0)
    · exact (by ring : (0 : K) * ((-p) : K) = 0)
    · exact (by ring : ((-p) : K) * (0 : K) = 0)
    · exact (by ring : ((-p) : K) * ((-p) : K) = p ^ 2)
    · exact (by ring : (0 : K) * (1 : K) = 0)
    · exact (by ring : (0 : K) * (b : K) = 0)
    · exact (by ring : ((-p) : K) * (1 : K) = -p)
    · exact (by ring : ((-p) : K) * (b : K) = -p * b)
    · exact (by ring : (1 : K) * (0 : K) = 0)
    · exact (by ring : (1 : K) * ((-p) : K) = -p)
    · exact (by ring : (a : K) * (0 : K) = 0)
    · exact (by ring : (a : K) * ((-p) : K) = -a * p)
    · exact (by ring : (1 : K) * (1 : K) = 1)
    · exact (by ring : (1 : K) * (b : K) = b)
    · exact (by ring : (a : K) * (1 : K) = a)
    · exact (by ring : (a : K) * (b : K) = a * b)
  change t.charpoly = _; rw [← Matrix.charpoly_reindex e t, eq]; unfold Matrix.charpoly
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.charmatrix_apply]
  norm_num [Fin.succAbove, Matrix.of_apply]; simp only [map_ofNat]; ring

private def prodT {K : Type*} [CommRing K] (tag : Bool) : K :=
  if tag then 1 else -2

private def sumT {K : Type*} [CommRing K] (tag : Bool) : K :=
  if tag then 2 else 5

private def second {K : Type*} [CommRing K] (tag : Bool) : K :=
  if tag then 2 else -4

private lemma factors {K : Type*} [CommRing K] (p : K) (hp : IsUnit p) (tag : Bool)
    (x y : K) :
    cp p x y = cp p 2 (second tag) ↔
      x * y = 4 * prodT tag ∧ x ^ 2 + y ^ 2 = 4 * sumT tag := by
  have pp : (2 : K) * second tag = 4 * prodT tag := by
    cases tag <;> norm_num [second, prodT]
  have ss : (2 : K) ^ 2 + second tag ^ 2 = 4 * sumT tag := by
    cases tag <;> norm_num [second, sumT]
  rw [characteristic, characteristic]; simp only [mul_assoc (p ^ 2) _ _, pp, ss]
  constructor
  · intro e; have a := congrArg (fun f : K[X] => f.coeff 3) e
    have b := congrArg (fun f : K[X] => f.coeff 2) e
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X_pow,
      coeff_C] at a b
    norm_num at a b; refine ⟨a, hp.mul_left_cancel b⟩
  · rintro ⟨a, b⟩; rw [a, b]

private def reduced {K : Type*} [CommRing K] (b : Bool) (x y : K) : Prop :=
  x * y = prodT b ∧ x ^ 2 + y ^ 2 = sumT b

private instance instReduced {K : Type*} [CommRing K] [DecidableEq K] (b : Bool)
    (x y : K) : Decidable (reduced b x y) := by unfold reduced; infer_instance

private def unitTest (i : I) (x : R i) : Prop :=
  ¬2 ∣ x.val

private instance instUnitTest (i : I) (x : R i) : Decidable (unitTest i x) := by
  unfold unitTest; infer_instance

private lemma unitIff (i : I) (x : R i) : IsUnit x ↔ unitTest i x := by
  have e :=
    ZMod.isUnit_natCast_iff_not_dvd_pow (a := x.val) Nat.prime_two
      (show 0 < power i by unfold power; omega)
  change IsUnit (x.val : R i) ↔ unitTest i x at e
  simpa only [ZMod.natCast_zmod_val] using e

private def low (i : I) : R i →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ m i from dvd_pow_self _ (by unfold power; omega)) _

private lemma parity (i : I) (x : R i) : low i x ≠ 0 ↔ unitTest i x := by
  have e : low i x = (x.val : ZMod 2) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [e]; exact not_congr (ZMod.natCast_eq_zero_iff ..)

private lemma sides (i : I) (b : Bool) {x y : R i} (h : reduced b x y) :
    if b then unitTest i x ∧ unitTest i y else (unitTest i x ↔ ¬unitTest i y) := by
  obtain ⟨a, c⟩ := h
  have a' : low i x * low i y = prodT b := by
    rw [← map_mul, a]; cases b
    · exact (map_neg (low i) (2 : R i)).trans (congrArg Neg.neg (map_ofNat (low i) 2))
    · exact map_one _
  have c' : (low i x) ^ 2 + (low i y) ^ 2 = sumT b := by
    rw [← map_pow, ← map_pow, ← map_add, c]; cases b
    · exact map_ofNat _ 5
    · exact map_ofNat _ 2
  cases b
  · change unitTest i x ↔ ¬unitTest i y; rw [← parity, ← parity]
    exact
      (by decide +kernel :
          ∀ a b : ZMod 2, a * b = -2 → a ^ 2 + b ^ 2 = 5 → (a ≠ 0 ↔ ¬b ≠ 0))
        _ _ a' c'
  · change unitTest i x ∧ unitTest i y; rw [← parity, ← parity]
    exact
      (by decide +kernel : ∀ a b : ZMod 2, a * b = 1 → a ^ 2 + b ^ 2 = 2 → a ≠ 0 ∧ b ≠ 0)
        _ _ a' c'

private lemma squareDvd (i : I) (x : ℕ) : m i ∣ x ^ 2 ↔ 2 ^ smallExp i ∣ x := by
  by_cases z : x = 0; · simp [z]
  unfold m smallExp
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (pow_ne_zero _ z),
    Nat.prime_two.pow_dvd_iff_le_factorization z, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul]
  omega

private def project (i : I) (b : Bool) : R i →+* ZMod (2 ^ cut i b) :=
  ZMod.castHom
    (pow_dvd_pow 2 (show cut i b ≤ power i by unfold cut smallExp; split <;> omega)) _

private lemma nil (i : I) (x : R i) : x ^ 2 = 0 ↔ project i true x = 0 := by
  have g : project i true x = (x.val : ZMod (2 ^ cut i true)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [g, ZMod.natCast_eq_zero_iff]; change _ ↔ 2 ^ smallExp i ∣ x.val; rw [← squareDvd]
  rw [← ZMod.natCast_eq_zero_iff (x.val ^ 2) (m i), Nat.cast_pow, ZMod.natCast_zmod_val]

private lemma distinctTrace {K : Type*} [CommRing K] (x y : K) (u : IsUnit x)
    (v : IsUnit (x ^ 2 - 4)) (pr : x * y = -2) : x ^ 2 + y ^ 2 = 5 ↔ x ^ 2 = 1 := by
  have eq := congrArg (fun a : K => a ^ 2) pr; change (x * y) ^ 2 = (-2 : K) ^ 2 at eq
  constructor
  · intro h; apply sub_eq_zero.mp; apply v.mul_right_cancel
    linear_combination x ^ 2 * h - eq
  · intro h; apply (u.pow 2).mul_left_cancel; linear_combination (x ^ 2 - 4) * h + eq

private lemma scalarCriterion (i : I) (b : Bool) (x y : R i) (hx : unitTest i x)
    (pr : x * y = prodT b) : x ^ 2 + y ^ 2 = sumT b ↔ (project i b x) ^ 2 = 1 := by
  have ux := (unitIff i x).2 hx
  cases b
  · have cx : IsUnit (x ^ 2 - 4) := by
      apply (unitIff ..).2
      rw [← parity, map_sub, map_pow, map_ofNat]
      have t : low i x ≠ 0 := (parity i x).2 hx
      exact (by decide +kernel : ∀ a : ZMod 2, a ≠ 0 → a ^ 2 - 4 ≠ 0) _ t
    have g : project i false x = x := by
      have h := map_natCast (project i false) x.val
      rw [ZMod.natCast_zmod_val] at h; exact h.trans (ZMod.natCast_zmod_val _)
    rw [g]; exact distinctTrace x y ux cx pr
  · have prod : x * y = 1 := pr; have pr2 := congrArg (fun z : R i => z ^ 2) prod
    have e : ((project i true x) ^ 2 = 1) ↔ (x ^ 2 - 1) ^ 2 = 0 := by
      rw [nil, map_sub, map_pow, map_one, sub_eq_zero]
    rw [e]; change x ^ 2 + y ^ 2 = 2 ↔ (x ^ 2 - 1) ^ 2 = 0; constructor
    · intro h; linear_combination x ^ 2 * h - pr2
    · intro h; apply (ux.pow 2).mul_left_cancel; linear_combination h + pr2

private def roots (q : ℕ) : Finset ℕ :=
  {1, q / 2 - 1, q / 2 + 1, q - 1}

private def sq (q x : ℕ) : Prop :=
  (x : ZMod q) ^ 2 = 1

private instance instSq (q x : ℕ) : Decidable (sq q x) := by unfold sq; infer_instance

private def layer (q : ℕ) : Prop :=
  (roots q).card = 4 ∧
    (∀ x ∈ roots q, x < q ∧ ¬2 ∣ x ∧ sq q x) ∧
      (∀ x ∈ roots q,
        ∀ d : Fin 2, sq (q * 2) (x + q * d.val) → x + q * d.val ∈ roots (q * 2))

private instance instLayer (q : ℕ) : Decidable (layer q) := by
  unfold layer
  infer_instance

private lemma layers : ∀ j : Fin 20, layer (2 ^ (j.val + 3)) := by decide +kernel

private lemma rootTest (r x : ℕ) (hr : r ≤ 19) (hx : x < 2 ^ (r + 3)) :
    sq (2 ^ (r + 3)) x ↔ x ∈ roots (2 ^ (r + 3)) := by
  constructor
  · induction r generalizing x with
    | zero =>
      exact (by decide +kernel : ∀ u : Fin 8, sq 8 u.val → u.val ∈ roots 8) ⟨x, hx⟩
    | succ r ih =>
      intro h; let q := 2 ^ (r + 3); have pos : 0 < q := by positivity
      have hq : 2 ^ (r + 1 + 3) = q * 2 := pow_succ ..; rw [hq] at hx h ⊢
      have e : sq q (x % q) := by
        have z := congrArg (ZMod.castHom (dvd_mul_right q 2) (ZMod q)) h
        change ((x % q : ℕ) : ZMod q) ^ 2 = 1
        simpa only [map_pow, map_natCast, map_one, ZMod.natCast_mod] using z
      have mem := ih (x % q) (by omega) (Nat.mod_lt x pos) e
      let d : Fin 2 :=
        ⟨x / q, (Nat.div_lt_iff_lt_mul pos).2 (by simpa only [Nat.mul_comm] using hx)⟩
      have eq : x % q + q * d.val = x := Nat.mod_add_div ..
      have l : layer q := layers ⟨r, by omega⟩; rw [← eq] at h ⊢; exact l.2.2 _ mem d h
  · intro h; exact ((layers ⟨r, by omega⟩).2.1 _ h).2.2

private def scale (i : I) (b : Bool) : ℕ :=
  2 ^ cut i b

private def copies (i : I) (b : Bool) : ℕ :=
  2 ^ (power i - cut i b)

private lemma parameters :
    ∀ i : I,
      ∀ b : Bool,
        3 ≤ cut i b ∧ cut i b ≤ 22 ∧ scale i b * copies i b = m i ∧ 2 ∣ scale i b :=
  by decide +kernel

private lemma rootAt (i : I) (b : Bool) : layer (scale i b) := by
  have a := parameters i b
  let r : Fin 20 := ⟨cut i b - 3, by omega⟩
  have e : r.val + 3 = cut i b := by change cut i b - 3 + 3 = _; omega
  have h := layers r; rw [e] at h; exact h

private lemma smallCorrect (i : I) (b : Bool) (x : R i) :
    (project i b x) ^ 2 = 1 ↔ x.val % scale i b ∈ roots (scale i b) := by
  have a := parameters i b; let n := cut i b - 3
  have g : n + 3 = cut i b := by unfold n; omega
  let q := 2 ^ cut i b; have qpos : 0 < q := by unfold q; positivity
  have e :=
    rootTest n (x.val % q) (by unfold n; omega) (by rw [g]; exact Nat.mod_lt _ qpos)
  rw [g] at e
  have h : project i b x = (x.val : ZMod (2 ^ cut i b)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  change (project i b x) ^ 2 = 1 ↔ x.val % q ∈ roots (2 ^ cut i b); rw [h, ← e]
  unfold sq q; rw [ZMod.natCast_mod]

private def singles (i : I) (b : Bool) : Finset (R i) :=
  univ.filter (fun x => (project i b x) ^ 2 = 1)

private lemma oddSingle (i : I) (b : Bool) {x : R i} (hx : x ∈ singles i b) :
    unitTest i x := by
  have e := ((rootAt i b).2.1 _ ((smallCorrect ..).1 (mem_filter.mp hx).2)).2.1
  unfold unitTest; intro hd; apply e
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (parameters i b).2.2.2]
  exact Nat.mod_eq_zero_of_dvd hd

private lemma singlesCard (i : I) (b : Bool) : (singles i b).card = 4 * copies i b := by
  let q := scale i b; let d := copies i b
  have pos : 0 < q := by unfold q scale; positivity
  have eq : q * d = m i := (parameters i b).2.2.1
  have hc : ((roots q) ×ˢ (range d)).card = 4 * d := by
    rw [card_product, card_range, (rootAt i b).1]
  change _ = 4 * d; rw [← hc]; apply card_bij (fun x _ => (x.val % q, x.val / q))
  · intro x hx; apply mem_product.mpr
    exact
      ⟨(smallCorrect ..).1 (mem_filter.mp hx).2,
        mem_range.mpr
          ((Nat.div_lt_iff_lt_mul pos).2 (by rw [Nat.mul_comm, eq]; exact x.val_lt))⟩
  · intro x _ y _ e; obtain ⟨a, b⟩ := Prod.mk.inj e; apply ZMod.val_injective
    have g := Nat.mod_add_div x.val q; rw [a, b, Nat.mod_add_div] at g; exact g.symm
  · rintro ⟨x, t⟩ h; obtain ⟨hx, ht⟩ := mem_product.mp h
    have xx : x < q := ((rootAt i b).2.1 x hx).1; have lt : t < d := mem_range.mp ht
    have le := Nat.mul_le_mul_left q (show t + 1 ≤ d by omega)
    have small : x + q * t < m i := by rw [← eq]; nlinarith
    let v : R i := (x + q * t : ℕ)
    have val : v.val = x + q * t := ZMod.val_natCast_of_lt small
    have modq : v.val % q = x := by
      rw [val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt xx]
    refine
      ⟨v,
        mem_filter.mpr
          ⟨mem_univ _,
            (smallCorrect ..).2 (by change v.val % q ∈ roots q; rw [modq]; exact hx)⟩,
        Prod.ext modq ?_⟩
    change v.val / q = t
    rw [val, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt xx, zero_add]

private def redSet (i : I) (b : Bool) : Finset (R i × R i) :=
  univ.filter (fun z => reduced b z.1 z.2)

private def oriented (i : I) (b : Bool) : Finset (R i × R i) :=
  (redSet i b).filter (fun z => unitTest i z.1)

private lemma orientedSize (i : I) (b : Bool) :
    (oriented i b).card = (singles i b).card := by
  apply card_bij (fun z _ => z.1)
  · intro z h; obtain ⟨a, u⟩ := mem_filter.mp h; obtain ⟨pr, ss⟩ := (mem_filter.mp a).2
    exact mem_filter.mpr ⟨mem_univ _, (scalarCriterion i b _ _ u pr).1 ss⟩
  · rintro ⟨x, y⟩ a ⟨z, t⟩ b eq; change x = z at eq; subst z; refine Prod.ext rfl ?_
    apply ((unitIff ..).2 (mem_filter.mp a).2).mul_left_cancel
    exact
      ((mem_filter.mp (mem_filter.mp a).1).2.1).trans
        ((mem_filter.mp (mem_filter.mp b).1).2.1).symm
  · intro x h; have ux := oddSingle i b h
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp ((unitIff i x).2 ux); let y := v * prodT b
    have e : x * y = prodT b := by unfold y; rw [← mul_assoc, hv, one_mul]
    exact
      ⟨(x, y),
        mem_filter.mpr
          ⟨mem_filter.mpr
              ⟨mem_univ _, e, (scalarCriterion i b _ _ ux e).2 (mem_filter.mp h).2⟩,
            ux⟩,
        rfl⟩

private lemma redSize (i : I) (b : Bool) :
    (redSet i b).card = (if b then 1 else 2) * (4 * copies i b) := by
  have swap {x y : R i} (h : reduced b x y) : reduced b y x :=
    ⟨(mul_comm ..).trans h.1, (add_comm ..).trans h.2⟩
  have h := (orientedSize i b).trans (singlesCard i b); cases b
  · let rev := (redSet i false).filter (fun z => ¬unitTest i z.1)
    have eq : rev.card = (oriented i false).card := by
      apply card_bij (fun z _ => (z.2, z.1))
      · intro z hz; obtain ⟨a, u⟩ := mem_filter.mp hz; have g := (mem_filter.mp a).2
        have ss := sides i false g; change unitTest i z.1 ↔ ¬unitTest i z.2 at ss
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, swap g⟩, by tauto⟩
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ eq; exact Prod.ext (Prod.mk.inj eq).2 (Prod.mk.inj eq).1
      · intro z hz; obtain ⟨a, u⟩ := mem_filter.mp hz; have g := (mem_filter.mp a).2
        have ss := sides i false g
        refine
          ⟨(z.2, z.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, swap g⟩, ss.mp u⟩, rfl⟩
    have z :=
      card_filter_add_card_filter_not (s := redSet i false) (fun z => unitTest i z.1)
    change (oriented i false).card + rev.card = _ at z; rw [eq, h] at z
    change _ = 2 * (4 * copies i false); omega
  · have eq : oriented i true = redSet i true :=
      filter_eq_self.mpr (fun _ hz => (sides i true (mem_filter.mp hz).2).1)
    rw [← eq, h]; simp

private def big (i : I) : ℕ :=
  4 * m i

private abbrev B (i : I) :=
  ZMod (big i)

private instance instBig (i : I) : NeZero (big i) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne _)⟩

private def full {K : Type*} [CommRing K] (b : Bool) (x y : K) : Prop :=
  x * y = 4 * prodT b ∧ x ^ 2 + y ^ 2 = 4 * sumT b

private instance instFull {K : Type*} [CommRing K] [DecidableEq K] (b : Bool) (x y : K) :
    Decidable (full b x y) := by unfold full; infer_instance

private def allPairs (i : I) (b : Bool) : Finset (B i × B i) :=
  univ.filter (fun z => full b z.1 z.2)

private lemma divFour (i : I) (x y : ℤ) :
    4 * (x : B i) = 4 * (y : B i) ↔ (x : R i) = (y : R i) := by
  have cut : ((big i : ℕ) : ℤ) = 4 * (m i : ℤ) := by simp [big]
  rw [← show ((4 * x : ℤ) : B i) = 4 * (x : B i) by push_cast; rfl, ←
    show ((4 * y : ℤ) : B i) = 4 * (y : B i) by push_cast; rfl,
    ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub, ← mul_sub,
    cut, Int.mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)]

private lemma liftPair (i : I) (b : Bool) (a c : ℕ) :
    full b (2 * (a : B i)) (2 * (c : B i)) ↔ reduced b (a : R i) (c : R i) := by
  have p := divFour i ((a : ℤ) * c) (prodT b)
  have s := divFour i ((a : ℤ) ^ 2 + (c : ℤ) ^ 2) (sumT b)
  have cp {K : Type} [CommRing K] : ((prodT b : ℤ) : K) = prodT b := by
    cases b <;> norm_num [prodT]
  have cs {K : Type} [CommRing K] : ((sumT b : ℤ) : K) = sumT b := by
    cases b <;> norm_num [sumT]
  simp only [Int.cast_mul, Int.cast_natCast, cp] at p
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, cs] at s
  unfold full reduced
  rw [show 2 * (a : B i) * (2 * c) = 4 * (a * c) by ring,
    show (2 * (a : B i)) ^ 2 + (2 * c) ^ 2 = 4 * (a ^ 2 + c ^ 2) by
  ring]
  exact and_congr p s

private lemma evenHigh (i : I) (b : Bool) (x y : B i) (h : full b x y) :
    2 ∣ x.val ∧ 2 ∣ y.val := by
  let f := ZMod.castHom (show 4 ∣ big i from dvd_mul_right ..) (ZMod 4)
  have g := congrArg f h.2
  have e : (f x) ^ 2 + (f y) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow, ← map_add, h.2, map_mul, map_ofNat,
      show (4 : ZMod 4) = 0 by decide, zero_mul]
  have hx (x : B i) : (f x).val = x.val % 4 := by
    have z := map_natCast f x.val
    rw [ZMod.natCast_zmod_val] at z; rw [z, ZMod.val_natCast]
  have pair :=
    (by decide +kernel : ∀ a c : ZMod 4, a ^ 2 + c ^ 2 = 0 → 2 ∣ a.val ∧ 2 ∣ c.val) _ _ e
  rw [hx, hx] at pair; omega

private def pack (i : I) (x : R i) (a : Fin 2) : B i :=
  (2 * (x.val + m i * a.val) : ℕ)

private lemma packVal (i : I) (x : R i) (a : Fin 2) :
    (pack i x a).val = 2 * (x.val + m i * a.val) := by
  apply ZMod.val_natCast_of_lt
  have hx := x.val_lt; have h := Nat.mul_le_mul_left (m i) (show a.val + 1 ≤ 2 by omega)
  unfold big; nlinarith

private lemma packLift (i : I) (b : Bool) (x y : R i) (a c : Fin 2) :
    full b (pack i x a) (pack i y c) ↔ reduced b x y := by
  unfold pack; push_cast
  have h := liftPair i b (x.val + m i * a.val) (y.val + m i * c.val)
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val] using h

private lemma packInj (i : I) {x y : R i} {a b : Fin 2} (h : pack i x a = pack i y b) :
    x = y ∧ a = b := by
  have e := congrArg ZMod.val h; rw [packVal, packVal] at e
  have e1 : x.val + m i * a.val = y.val + m i * b.val := by omega
  have g := congrArg (· % m i) e1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.val_lt,
    Nat.mod_eq_of_lt y.val_lt] at g
  refine ⟨ZMod.val_injective _ g, Fin.ext ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos (m i)); omega

private lemma unpack (i : I) (x : B i) (h : 2 ∣ x.val) :
    ∃ y : R i, ∃ b : Fin 2, pack i y b = x := by
  let n := x.val / 2; have e : 2 * n = x.val := Nat.mul_div_cancel' h
  have lt : n < 2 * m i := by have l := x.val_lt; change x.val < 4 * m i at l; omega
  let b : Fin 2 := ⟨n / m i, (Nat.div_lt_iff_lt_mul (NeZero.pos _)).2 lt⟩
  refine ⟨(n : ℕ), b, ZMod.val_injective _ ?_⟩; rw [packVal, ZMod.val_natCast]
  change 2 * (n % m i + m i * (n / m i)) = x.val; rw [Nat.mod_add_div, e]

private lemma fullCard (i : I) (b : Bool) : (allPairs i b).card = (redSet i b).card * 4 := by
  have c :
    ((redSet i b) ×ˢ (univ : Finset (Fin 2 × Fin 2))).card = (redSet i b).card * 4 := by
    rw [card_product]; rfl
  rw [← c]; symm; apply card_bij (fun z _ => (pack i z.1.1 z.2.1, pack i z.1.2 z.2.2))
  · rintro ⟨⟨x, y⟩, a, c⟩ h
    exact
      mem_filter.mpr ⟨mem_univ _, (packLift ..).2 (mem_filter.mp (mem_product.mp h).1).2⟩
  · rintro ⟨⟨x, y⟩, a, c⟩ _ ⟨⟨u, v⟩, d, e⟩ _ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨rfl, rfl⟩ := packInj i h1; obtain ⟨rfl, rfl⟩ := packInj i h2; rfl
  · rintro ⟨x, y⟩ h; have hh := (mem_filter.mp h).2
    obtain ⟨hx, hy⟩ := evenHigh i b x y hh; obtain ⟨u, a, rfl⟩ := unpack i x hx
    obtain ⟨v, c, rfl⟩ := unpack i y hy
    exact
      ⟨((u, v), (a, c)),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (packLift ..).1 hh⟩, mem_univ _⟩,
        rfl⟩

private def primeAt (b : Bool) : ℕ :=
  (if b then 12 else 6) + 1

private lemma isUnitPrime (i : I) (b : Bool) : IsUnit (primeAt b : B i) := by
  have eq : big i = 2 ^ (i.val + 7) := by
    unfold big m power
    rw [show i.val + 7 = i.val + 5 + 2 by omega, pow_add]; ring
  change IsUnit ((primeAt b : ℕ) : ZMod (big i))
  rw [eq, ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by omega)]
  cases b <;> decide

private lemma actualSize (i : I) (b : Bool) :
    (allPairs i b).card = if b then 16 * 2 ^ (power i / 2) else 32 := by
  rw [fullCard, redSize]
  exact
    (by decide +kernel :
        ∀ i : I,
          ∀ b : Bool,
            (if b then 1 else 2) * (4 * copies i b) * 4 =
              if b then 16 * 2 ^ (power i / 2) else 32)
      i b

private instance instPrimeNZ (b : Bool) : NeZero (primeAt b) :=
  ⟨by cases b <;> decide⟩

private def parameter (b c : Bool) : ℕ :=
  if b then (if c then 10 else 4) else (if c then 5 else 3)

private def traceAt (b c : Bool) : ℤ :=
  let p := primeAt b
  let w : ZMod p := parameter b c
  (p : ℤ) -
    ((univ.filter
          (fun z : ZMod p × ZMod p =>
            z.2 ^ 2 + z.1 * z.2 = z.1 ^ 3 + (1 + w) * z.1 ^ 2 + w * z.1)).card :
      ℤ)

private lemma input :
    ∀ b : Bool,
      (∀ c : Bool,
          let w : ZMod (primeAt b) := parameter b c
          w ^ 2 - w + 1 = 0) ∧
        traceAt b false = 2 ∧ traceAt b true = second b :=
  by decide +kernel

private lemma halfTest (i : I) (b : Bool) (x y : ℕ) (odd : ¬2 ∣ x) :
    full b (2 * (x : B i)) (2 * (y : B i)) ↔
      (x : R i) * y = prodT b ∧ (x : ZMod (2 ^ cut i b)) ^ 2 = 1 := by
  rw [liftPair]
  have u : unitTest i (x : R i) :=
    (unitIff ..).1
      ((ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two
            (show 0 < power i by unfold power; omega)).2
        odd)
  unfold reduced; apply and_congr_right; intro pr
  have h := scalarCriterion i b _ (y : R i) u pr; simpa only [map_natCast] using h

private lemma membership (i : I) (b : Bool) (x y : B i) :
    (x, y) ∈ allPairs i b ↔ full b x y := by
  simp only [allPairs, mem_filter, mem_univ, true_and]

/-- **Trace ambiguity in tensor products of local quadratic factors.** Put
$\eta=(1+\sqrt{-3})/2$, so $\eta^2-\eta+1=0$. Use the elliptic curve
$E_\eta:y^2+xy=x^3+(1+\eta)x^2+\eta x$. At $p=7$ the reductions at $w=3,5$ have traces
$2,-4$; at $p=13$ the reductions at $w=4,10$ both have trace two. Fix $7\le k\le24$. In
$R=\mathbf Z/2^k\mathbf Z$ let $A_p(a)=\begin{pmatrix}0&-p\\1&a\end{pmatrix}$. For the
actual traces $a_0,b_0$ at each prime, ask for all ordered traces $a,b\in R$ for which
$A_p(a)\otimes A_p(b)$ has the same characteristic polynomial as $A_p(a_0)\otimes A_p(b_0)$
in $R[T]$.

At seven there are exactly 32 choices, independent of $k$; at thirteen there are $16\cdot
2^{\lfloor(k-2)/2\rfloor}$. Indeed, the nonconstant trace data are $ab$ and $a^2+b^2$. With
$m=k-2$, both traces must be even. At seven, dividing both by two leaves exactly one odd
coordinate $u$, satisfying $u^2\equiv1\pmod{2^m}$; the other coordinate is $-2/u$ modulo
$2^m$. At thirteen both divided traces are odd, are inverses modulo $2^m$, and the first one
satisfies $u^2\equiv1\pmod{2^{\lceil m/2\rceil}}$. This is recovery of quadratic trace data
from a finite tensor polynomial, not an assertion about global representations.

Source: Dinakar Ramakrishnan, [Modular forms over CM fields](https://swc-math.github.io/aws/2001/01RamakrishnanPD.pdf#page=3), course description for the Arizona Winter School 2001, §2, pp. 2–3, explicit curve and tensor product construction; §3, pp. 3–4, degree-four local polynomial. The companion factors and this finite reconstruction calculation are derived here, not the global lifting proposed in the course.
-/
public theorem
  two_adic_trace_ambiguity_for_tensor_products_of_conjugate_frobenius_polynomials
    (i : Fin 18) (b : Bool) :
    let p : ℕ := (if b then 12 else 6) + 1
    let w (c : Bool) : ZMod p :=
      ((if b then (if c then 10 else 4) else (if c then 5 else 3)) : ℕ)
    let t (c : Bool) : ℤ :=
      (p : ℤ) -
        ((univ.filter
              (fun z : ZMod p × ZMod p =>
                z.2 ^ 2 + z.1 * z.2 = z.1 ^ 3 + (1 + w c) * z.1 ^ 2 + w c * z.1)).card :
          ℤ)
    let m := i.val + 5
    let q := 2 ^ m
    let N := 4 * q
    let R := ZMod N
    let A (a : R) : Matrix (Fin 2) (Fin 2) R := !![0, -(p : R); 1, a]
    let P (x y : R) : R[X] := ((A x) ⊗ₖ (A y)).charpoly
    (∀ c : Bool, (w c) ^ 2 - w c + 1 = 0) ∧
      t false = 2 ∧
        t true = (if b then 2 else -4) ∧
          N = 2 ^ (i.val + 7) ∧
            ∃ S : Finset (R × R),
              (∀ a d : R, (a, d) ∈ S ↔ P a d = P (t false) (t true)) ∧
                S.card = (if b then 16 * 2 ^ (m / 2) else 32) ∧
                  (∀ a d : R, (a, d) ∈ S → 2 ∣ a.val ∧ 2 ∣ d.val) ∧
                    ∀ x y : ℕ,
                      ¬2 ∣ x →
                        ((2 * (x : R), 2 * (y : R)) ∈ S ↔
                          (x : ZMod q) * y = (if b then 1 else -2) ∧
                            (x : ZMod (2 ^ (if b then (m + 1) / 2 else m))) ^ 2 = 1) := by
  intro p w t m q N R A P
  refine
    ⟨(input b).1, (input b).2.1, (input b).2.2, ?_, allPairs i b, ?_, actualSize i b, ?_,
      ?_⟩
  · change 4 * 2 ^ (i.val + 5) = 2 ^ (i.val + 7)
    rw [show i.val + 7 = i.val + 5 + 2 by omega, pow_add]; ring
  · intro a d
    have eq : (traceAt b true : B i) = second b := by
      rw [(input b).2.2]
      cases b <;> norm_num [second]
    change
      (a, d) ∈ allPairs i b ↔
        cp (primeAt b : B i) a d =
          cp (primeAt b : B i) (traceAt b false : B i) (traceAt b true : B i)
    rw [(input b).2.1, Int.cast_ofNat, eq, factors _ (isUnitPrime i b) b a d]
    exact membership i b a d
  · intro a d h; exact evenHigh i b a d ((membership i b a d).1 h)
  · intro x y odd; change (2 * (x : B i), 2 * (y : B i)) ∈ allPairs i b ↔ _
    rw [membership]; exact halfTest i b x y odd


end TensorTraceCongruences
