/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ShafarevichRelationRank.Generators
public import MathlibExt.NumberTheory.ShafarevichRelationRank.KummerClasses
import MathlibExt.NumberTheory.FrobeniusDensity
import MathlibExt.NumberTheory.NumberField.SemilocalCoinduced

/-!
# Local characters and norms in cyclic unramified extensions
-/

/-! ## Products over cyclic groups -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {G B : Type} [Group G] [Fintype G] [CommGroup B] [MulDistribMulAction G B]
omit [MulDistribMulAction G B] in
/-- The product of a function from a finite cyclic group to a commutative group is the product of
its values at the successive powers of a generator, starting at exponent zero and stopping just
before its order. -/
public lemma prod_over_powers {s : G} (hs : ∀ x : G, x ∈ Subgroup.zpowers s) (f : G → B) :
    (∏ i ∈ Finset.range (orderOf s), f (s ^ i)) = ∏ x, f x := by
  rw [← Fin.prod_univ_eq_prod_range]
  apply Fintype.prod_bijective (fun i : Fin (orderOf s) => s ^ i.val) _ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin]
  exact ⟨fun i j h => Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h),
    (orderOf_eq_card_of_forall_mem_zpowers hs).trans Nat.card_eq_fintype_card⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Translation on fibres of a homomorphism -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable {p : ℕ} {H Q : Type} [Group H] [Group Q] {q : H →* Q} {b : H → ZMod p}

/-- `Translates q b` is the condition that translating any argument of `b` on either side by
an element `y` of the kernel of `q` changes the value of `b` by `b y - b 1`. -/
@[expose] public def Translates (q : H →* Q) (b : H → ZMod p) : Prop :=
  ∀ x y, q y = 1 → b (x * y) - b x = b y - b 1 ∧ b (y * x) - b x = b y - b 1

/-- A function with the translation property is constant on conjugacy classes of elements in the
kernel. -/
public theorem Translates.conj (hb : Translates q b) (x y : H) (hy : q y = 1) :
    b (x * y * x⁻¹) = b y := by
  have h : q (x * y * x⁻¹) = 1 := by simp [hy]
  have h' := (hb x _ h).2
  rw [inv_mul_cancel_right] at h'
  exact sub_left_injective (h'.symm.trans (hb x y hy).1)

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Transport of valuations -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [Field M] [Algebra K M] [NumberField M]

open scoped NumberField.PlaceTransport in
private theorem valuation_transport (v w : HeightOneSpectrum (𝓞 M)) (x : Gal(M/K))
    (hx : x • v.asIdeal = w.asIdeal) (u : Mˣ) :
    w.valuationOfNeZero (x • u) = v.valuationOfNeZero u := by
  have h : x • v = w := HeightOneSpectrum.ext ((PlaceTransport.smul_asIdeal_eq_map x v).trans hx)
  rw [← WithZero.coe_inj, w.valuationOfNeZero_eq, v.valuationOfNeZero_eq]
  exact PlaceTransport.valuation_apply_of_smul_eq h u.val

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Counting the possible levels of ramification -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open Finset

private def levels (p t m : ℕ) := ((range (p * t)).filter (fun l => l ≡ t [MOD m])).filter (¬ p ∣ ·)

private lemma card_levels_le {p t m e : ℕ} (hp : 0 < p)
    (he : t + e * m = p * t) : (levels p t m).card ≤ e := by
  let S := (range (p * t)).filter (fun l => l ≡ t [MOD m])
  let A := S.filter (· < t)
  let B := S.filter (p ∣ ·)
  have hAB : A.card ≤ B.card := by
    refine card_le_card_of_injOn (fun l => p * l) ?_
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h)
    intro l hl
    obtain ⟨hl, ht⟩ := mem_filter.mp hl
    have hcong := (mem_filter.mp hl).2
    have hpt : p * t ≡ t [MOD m] := by rw [← he, Nat.ModEq, Nat.add_mul_mod_self_right]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left ht hp),
      (hcong.mul_left p).trans hpt⟩, dvd_mul_right _ _⟩
  have hupper : (S.filter (¬ · < t)).card ≤ e := by
    have hsub : S.filter (¬ · < t) ⊆ (range e).image (fun j => t + j * m) := by
      intro l hl
      obtain ⟨hl, ht⟩ := mem_filter.mp hl
      obtain ⟨hlt, hcong⟩ := mem_filter.mp hl
      have htl := Nat.le_of_not_gt ht
      obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le htl
      subst l
      have hd : m ∣ a := (Nat.modEq_zero_iff_dvd.mp
        (Nat.ModEq.add_left_cancel' t (by simpa using hcong)))
      obtain ⟨j, rfl⟩ := hd
      rw [mem_range, ← he, Nat.add_lt_add_iff_left, Nat.mul_comm m] at hlt
      exact mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_of_mul_lt_mul_right hlt),
        by rw [Nat.mul_comm m]⟩
    exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  have h₁ : A.card + (S.filter (¬ · < t)).card = S.card := card_filter_add_card_filter_not _
  have h₂ : B.card + (levels p t m).card = S.card := card_filter_add_card_filter_not _
  omega

variable {X : Type}

/-- A bound by depth and branching for an ultrametric given by a finite descending family of
relations. The relation at the last level is equality. -/
private theorem count_filtration (R : ℕ → X → X → Prop) (q : ℕ → ℕ) (N : ℕ)
    (href : ∀ d x, R d x x) (hsymm : ∀ d x y, R d x y → R d y x)
    (htrans : ∀ d x y z, R d x y → R d y z → R d x z)
    (hsep : ∀ x y, R N x y → x = y)
    (hbranch : ∀ d < N, ∀ t : Finset X, (∀ x ∈ t, ∀ y ∈ t, R d x y) →
      (∀ x ∈ t, ∀ y ∈ t, R (d+1) x y → x = y) → t.card ≤ q d)
    (k : ℕ) (hk : k ≤ N) (s : Finset X) (hs : ∀ x ∈ s, ∀ y ∈ s, R k x y) :
    s.card ≤ ∏ d ∈ Ico k N, q d := by
  classical
  induction hk using Nat.decreasingInduction generalizing s with
  | self =>
    rw [Ico_self, prod_empty]
    exact card_le_one.mpr fun x hx y hy => hsep x y (hs x hx y hy)
  | of_succ k hk ih =>
    let fiber (x : s) := s.filter (R (k + 1) x.val)
    have hmem (x : s) : x.val ∈ fiber x := mem_filter.mpr ⟨x.2, href _ _⟩
    have hf (x y : s) (h : R (k + 1) x.val y.val) : fiber x = fiber y := by
      ext z
      simp only [fiber, mem_filter]
      exact and_congr_right fun _ => ⟨htrans _ _ _ _ (hsymm _ _ _ h), htrans _ _ _ _ h⟩
    let U := univ.image fiber
    have hex (t : U) : ∃ x : s, fiber x = t.val := by
      obtain ⟨x, _, hx⟩ := mem_image.mp t.property
      exact ⟨x, hx⟩
    choose r hr using hex
    let a : U → X := fun t => (r t).val
    have has (t : U) : a t ∈ s := (r t).2
    have hi {t u : U} (h : R (k+1) (a t) (a u)) : t = u :=
      Subtype.ext ((hr t).symm.trans ((hf (r t) (r u) h).trans (hr u)))
    have hb : U.card ≤ q k := by
      have hai : Function.Injective a := fun t u h => hi (by rw [h]; exact href _ _)
      have hb := hbranch k hk (univ.image a) (by
        intro x hx y hy
        obtain ⟨t, _, rfl⟩ := mem_image.mp hx
        obtain ⟨u, _, rfl⟩ := mem_image.mp hy
        exact hs _ (has _) _ (has _)) (by
        intro x hx y hy h
        obtain ⟨t, _, rfl⟩ := mem_image.mp hx
        obtain ⟨u, _, rfl⟩ := mem_image.mp hy
        exact congrArg a (hi h))
      rwa [card_image_of_injective _ hai, card_univ, Fintype.card_coe] at hb
    have hcov : s ⊆ U.biUnion id := by
      intro x hx
      exact mem_biUnion.mpr ⟨fiber ⟨x,hx⟩, mem_image_of_mem _ (mem_univ _), hmem ⟨x,hx⟩⟩
    rw [prod_eq_prod_Ico_succ_bot hk]
    calc
      _ ≤ _ := card_le_card hcov
      _ ≤ ∑ t ∈ U, t.card := card_biUnion_le
      _ ≤ ∑ _t ∈ U, ∏ d ∈ Ico (k+1) N, q d := by
        apply sum_le_sum
        intro t ht
        obtain ⟨x, _, rfl⟩ := mem_image.mp ht
        apply ih
        intro y hy z hz
        exact htrans _ _ _ _ (hsymm _ _ _ (mem_filter.mp hy).2) (mem_filter.mp hz).2
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hb

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Orders at a prime and leading residues -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open WithZero
open scoped WithZero

variable {M : Type} [Field M] (v : Valuation M ℤᵐ⁰)

private noncomputable def ord (x : M) : ℤ := - WithZero.log (v x)

private theorem ord_spec {x : M} (hx : x ≠ 0) : v x = exp (-ord v x) := by
  rw [ord, neg_neg, WithZero.exp_log (show v x ≠ 0 from (map_ne_zero v).mpr hx)]

private theorem ord_eq {x : M} {n : ℤ} (h : v x = exp (-n)) : ord v x = n := by
  simp [ord, h]

private theorem ord_div {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) : ord v (x/y) = ord v x - ord v y := by
  apply ord_eq
  rw [map_div₀, ord_spec v hx, ord_spec v hy, neg_sub, ← exp_sub, neg_sub_neg]

private theorem ord_pow {x : M} (hx : x ≠ 0) (k : ℕ) : ord v (x^k) = k * ord v x := by
  apply ord_eq
  rw [map_pow, ord_spec v hx, ← exp_nsmul, nsmul_eq_mul, mul_neg]

private theorem val_one {x : M} (h : v (x - 1) < 1) : v x = 1 := by
  have e := v.map_sub_eq_of_lt_right (x := x-1) (y := (-1 : M)) (by simpa)
  simpa using e

private theorem close_div {x y : M} (hy : v y = 1) : v (x/y - 1) = v (x-y) := by
  have h : y ≠ 0 := (map_ne_zero v).mp (hy ▸ one_ne_zero)
  rw [div_sub_one h, map_div₀, hy, div_one]

private theorem edge {x y : M} (hy : y ≠ 0) :
    v (x / y - 1) < 1 ↔ v (x - y) < v y := by
  have hv : 0 < v y := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hy)
  rw [div_sub_one hy, map_div₀, div_lt_iff₀ hv, one_mul]

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## The p-th power map at a root of unity -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open WithZero Polynomial Finset
open scoped WithZero

variable {M : Type} [Field M] {p : ℕ} [Fact p.Prime]
variable (v : Valuation M ℤᵐ⁰) {z : M}

private lemma val_root_of_unity (hz : IsPrimitiveRoot z p) : v z = 1 := by
  have h : v z ^ p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  exact (pow_left_inj₀ zero_le zero_le_one (Fact.out : p.Prime).ne_zero).mp
    (h.trans (one_pow _).symm)

omit [Fact p.Prime] in
private lemma pow_sub_le {x : M} (hx : v x = 1) (n : ℕ) : v (x ^ n - 1) ≤ v (x - 1) := by
  rw [← geom_sum_mul, map_mul]
  apply le_trans _ (one_mul (v (x - 1))).le
  exact mul_le_mul_of_nonneg_right (v.map_sum_le fun i _ => by rw [map_pow, hx, one_pow]) zero_le

private lemma val_primitive_sub (hz : IsPrimitiveRoot z p) {i : ℕ} (hi : 0 < i) (hip : i < p) :
    v (z ^ i - 1) = v (z - 1) := by
  have hu := val_root_of_unity v hz
  have hprim := hz.pow_of_coprime i ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hi hip)).symm
  obtain ⟨n, _, hn⟩ := hprim.eq_pow_of_pow_eq_one hz.pow_eq_one
  exact le_antisymm (pow_sub_le v hu _) (by
    simpa only [hn] using pow_sub_le v (show v (z ^ i) = 1 by rw [map_pow, hu, one_pow]) n)

private lemma cyclo_prod (hz : IsPrimitiveRoot z p) :
    (∏ i ∈ (range p).erase 0, (1 - z ^ i)) = (p : M) := by
  have hc : (X - 1 : M[X]) ≠ 0 := X_sub_C_ne_zero (1 : M) |>.trans_eq (by simp)
  have h : (∑ i ∈ range p, (X : M[X]) ^ i) =
      ∏ i ∈ (range p).erase 0, (X - C (z ^ i)) := by
    apply mul_right_cancel₀ hc
    rw [geom_sum_mul]
    have he := prod_erase_mul (range p) (fun i => (X - C (z ^ i) : M[X]))
      (mem_range.mpr (Fact.out : p.Prime).pos)
    simp only [pow_zero, map_one] at he
    rw [he]
    simpa using X_pow_sub_C_eq_prod hz (Fact.out : p.Prime).pos (one_pow p : (1 : M) ^ p = 1)
  have he := congrArg (Polynomial.eval 1) h
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_prod] using he.symm

private lemma val_cyclo (hz : IsPrimitiveRoot z p) : v (p : M) = v (z - 1) ^ (p - 1) := by
  classical
  rw [← cyclo_prod hz, map_prod]
  have h0 := mem_range.mpr (Fact.out : p.Prime).pos
  calc
    _ = ∏ _i ∈ (range p).erase 0, v (z - 1) := by
      refine prod_congr rfl (fun i hi => ?_)
      rw [v.map_sub_swap]
      exact val_primitive_sub v hz (Nat.pos_of_ne_zero (mem_erase.mp hi).1)
        (mem_range.mp (mem_erase.mp hi).2)
    _ = _ := by rw [prod_const, card_erase_of_mem h0, card_range]

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Leading terms at a discrete valuation -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open WithZero
open scoped WithZero

variable {M : Type} [Field M] (v : Valuation M ℤᵐ⁰)

private def Close (x y : M) : Prop := v (x - y) < v y

variable {v} {x y z w : M}

private theorem Close.val (h : Close v x y) : v x = v y := by
  simpa only [sub_add_cancel] using v.map_add_eq_of_lt_right h

private theorem Close.ne (h : Close v x y) : y ≠ 0 := by
  intro he
  have hl : 0 < v y := lt_of_le_of_lt zero_le h
  rw [he, map_zero] at hl
  exact lt_irrefl _ hl

private theorem Close.symm (h : Close v x y) : Close v y x := by
  rw [Close, v.map_sub_swap, h.val]
  exact h

private theorem Close.trans (h : Close v x y) (h' : Close v y z) : Close v x z := by
  rw [Close, show x - z = (x - y) + (y - z) by abel]
  exact v.map_add_lt (lt_of_lt_of_eq h h'.val) h'

private theorem Close.refl (v : Valuation M ℤᵐ⁰) (hx : x ≠ 0) : Close v x x := by
  rw [Close, sub_self, map_zero]
  exact pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hx)

private theorem Close.mul (h : Close v x y) (h' : Close v z w) : Close v (x * z) (y * w) := by
  rw [Close, show x*z-y*w = (x-y)*z + y*(z-w) by ring, map_mul]
  apply v.map_add_lt
  · rw [map_mul, h'.val]
    exact mul_lt_mul_of_pos_right h (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr h'.ne))
  · rw [map_mul]
    exact mul_lt_mul_of_pos_left h' (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr h.ne))

private theorem Close.inv (h : Close v x y) : Close v x⁻¹ y⁻¹ := by
  rw [Close, map_inv₀]
  have hy := h.ne
  have hx := h.symm.ne
  rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by field_simp]
  rw [map_div₀, map_mul, v.map_sub_swap, ← h.val]
  have hp := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hx)
  rw [div_lt_iff₀ (mul_pos hp hp), inv_mul_cancel_left₀ hp.ne']
  exact lt_of_lt_of_eq h h.val.symm

private theorem Close.div (h : Close v x y) (h' : Close v z w) : Close v (x / z) (y / w) := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

private theorem Close.prod {ι : Type} (s : Finset ι) {f g : ι → M}
    (h : ∀ i ∈ s, Close v (f i) (g i)) : Close v (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  have e : Close v (∏ i : s, f i) (∏ i : s, g i) :=
    Finset.prod_hom_rel (Close.refl v one_ne_zero) (fun i _ _ ih => (h i i.property).mul ih)
  simpa only [Finset.prod_coe_sort] using e

private theorem Close.pow (h : Close v x y) (n : ℕ) : Close v (x ^ n) (y ^ n) := by
  simpa only [Finset.prod_const, Finset.card_range] using
    Close.prod (v := v) (f := fun _ => x) (g := fun _ => y) (Finset.range n) (fun _ _ => h)

private theorem Close.relative (h : Close v x y) : v (x / y - 1) < 1 := (edge v h.ne).mpr h

variable (v) {p : ℕ} [Fact p.Prime]

private lemma leading_pow (hz : IsPrimitiveRoot z p) (hx : v (z - 1) < v (x - 1)) :
    Close v (x ^ p - 1) ((x - 1) ^ p) := by
  open Polynomial in
    have h : x ^ p - 1 = ∏ i ∈ Finset.range p, (x - z ^ i) := by
      simpa [eval_prod] using congrArg (Polynomial.eval x)
        (X_pow_sub_C_eq_prod hz (Fact.out : p.Prime).pos (one_pow p : (1 : M) ^ p = 1))
  have ht (i : ℕ) : Close v (x - z ^ i) (x - 1) := by
    have he := (pow_sub_le v (val_root_of_unity v hz) i).trans_lt hx
    rw [Close, show x - z ^ i - (x - 1) = 1 - z ^ i by ring, v.map_sub_swap]
    exact he
  simpa only [h, Finset.prod_const, Finset.card_range] using
    Close.prod (Finset.range p) (fun i _ => ht i)

omit [Fact p.Prime] in
private lemma geom_close (hx : v (x - 1) < 1) (n : ℕ) :
    v ((∑ i ∈ Finset.range n, x ^ i) - n) < 1 := by
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    using v.map_sum_lt (f := fun i => x ^ i - 1) (s := Finset.range n) one_ne_zero
      (fun i _ => (pow_sub_le v (val_one v hx) i).trans_lt hx)

omit [Fact p.Prime] in
private lemma linear_term (hx : v (x - 1) < 1) (hne : x ≠ 1) {n : ℕ} (hn : v n = 1) :
    Close v (x ^ n - 1) ((n : M) * (x - 1)) := by
  rw [← geom_sum_mul]
  have h : Close v (∑ i ∈ Finset.range n, x ^ i) n := by rw [Close, hn]; exact geom_close v hx n
  exact h.mul (Close.refl v (sub_ne_zero.mpr hne))

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Leading terms of Kummer eigenvectors in a finite extension -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open WithZero
open scoped WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : ℕ} [Fact p.Prime]

private structure LocalData (F M : Type) [Field F] [Field M] [Algebra F M] (p : ℕ)
    [Fact p.Prime] where
  v : Valuation M ℤᵐ⁰
  z : M
  hz : IsPrimitiveRoot z p
  D : Subgroup Gal(M/F)
  I : Subgroup Gal(M/F)
  conj : ∀ x ∈ D, ∀ y ∈ I, x⁻¹ * y * x ∈ I
  invariant : ∀ x ∈ D, ∀ a, v (x a) = v a
  inertia : ∀ x ∈ I, ∀ a, v a ≤ 1 → v (x a - a) < 1
  iz : ∀ x ∈ I, x z = z
  h : ℕ
  t : ℕ
  m : ℕ
  e : ℕ
  f : ℕ
  hh : 0 < h

  ht : t + e * m = p * t
  depth : v (z - 1) = exp (-((h * t : ℕ) : ℤ))
  fixed : ∀ a : M, a ≠ 0 → (∀ x ∈ I, x a = a) → (h : ℤ) ∣ ord v a
  approximate : ∀ a : M, a ≠ 0 → (h : ℤ) ∣ ord v a →
    ∃ b : M, (∀ x ∈ I, x b = b) ∧ Close v a b
  trace : ∀ a : M, a ≠ 0 → (∀ x ∈ I, x a = a) → (∀ x ∈ D, Close v (x a) a) →
    ((h * m : ℕ) : ℤ) ∣ ord v a
  residue : ∀ S : Finset M, (∀ a ∈ S, v a ≤ 1 ∧ ∀ x ∈ D, v (x a - a) < 1) →
    (∀ a ∈ S, ∀ b ∈ S, v (a - b) < 1 → a = b) → S.card ≤ p ^ f
  digit : ∀ n : ℕ, 0 < n → n < p → v (z - 1) < 1 → v n = 1
  digit_frob : ∀ n : ℕ, v (z - 1) < 1 → v ((n : M)^p - n) < 1

namespace LocalData

variable (L : LocalData F M p)

private noncomputable abbrev ω := L.hz.autToPow F

private def Admissible (a : M) : Prop :=
  a ≠ 0 ∧ (∀ x ∈ L.I, x (a ^ p) = a ^ p) ∧
    ∀ g ∈ L.D, ∀ x ∈ L.I, x (g a / a ^ (L.ω g : ZMod p).val) = g a / a ^ (L.ω g : ZMod p).val

private def Represents (χ : L.I → ZMod p) (a : M) : Prop :=
  a ≠ 0 ∧ ∀ x : L.I, x.val a = L.z ^ (χ x).val * a

private def Good (χ : L.I → ZMod p) : Prop :=
  ∀ g (hg : g ∈ L.D), ∀ x : L.I, χ ⟨g⁻¹ * x.val * g, L.conj _ hg x.val x.2⟩ = χ x

variable {L} {a b : M} {χ ψ : L.I → ZMod p}

private lemma rep_div (ha : L.Represents χ a) (hb : L.Represents ψ b) :
    L.Represents (χ - ψ) (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, fun x => ?_⟩
  have hsum : L.z ^ ((χ - ψ) x).val * L.z ^ (ψ x).val = L.z ^ (χ x).val := by
    rw [← pow_add, ← pow_mod_orderOf, ← L.hz.eq_orderOf,
      ← ZMod.val_add, Pi.sub_apply, sub_add_cancel]
  rw [map_div₀, ha.2, hb.2, ← hsum]
  have h0 := pow_ne_zero (ψ x).val (L.hz.ne_zero (Fact.out : p.Prime).ne_zero)
  have h1 := hb.1
  field_simp

private lemma rep_adjust (ha : L.Represents χ a) (hb : ∀ x ∈ L.I, x b = b) (hb0 : b ≠ 0) :
    L.Represents χ (a / b) := by
  refine ⟨div_ne_zero ha.1 hb0, fun x => ?_⟩
  rw [map_div₀, ha.2, hb _ x.2, mul_div_assoc]

private lemma good_sub (hχ : L.Good χ) (hψ : L.Good ψ) : L.Good (χ - ψ) := by
  intro g hg x
  rw [Pi.sub_apply, hχ g hg, hψ g hg, Pi.sub_apply]

private lemma admissible_of_rep (ha : L.Represents χ a) (hc : L.Good χ) : L.Admissible a := by
  refine ⟨ha.1, fun x hx => ?_, fun g hg x hx => ?_⟩
  · rw [map_pow, ha.2 ⟨x,hx⟩, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, L.hz.pow_eq_one,
      one_pow, one_mul]
  · have he : x (g a) = g ((g⁻¹ * x * g) a) := by simp
    have h0 := ha.1
    rw [map_div₀, he, ha.2 ⟨_, L.conj _ hg _ hx⟩, hc g hg ⟨x, hx⟩, map_mul, map_pow,
      ← L.hz.autToPow_spec F g, map_pow, ha.2 ⟨x,hx⟩, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm]
    have hn := L.hz.ne_zero (Fact.out : p.Prime).ne_zero
    unfold ω
    field_simp

private lemma deep_trivial (ha : L.Represents χ a) (hunit : L.v a = 1)
    (hd : L.v (a - 1) ≤ L.v (L.z - 1)) : χ = 0 := by
  have hz := L.hz.ne_one (Fact.out : p.Prime).one_lt
  have hpos := pos_iff_ne_zero.mpr ((map_ne_zero L.v).mpr (sub_ne_zero.mpr hz))
  funext x
  by_contra hne
  have hp : 0 < (χ x).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr hne)
  have hu := L.inertia x.val x.2 ((a - 1) / (L.z - 1)) (by
    rw [map_div₀, div_le_iff₀ hpos, one_mul]; exact hd)
  rw [map_div₀ x.val, map_sub x.val, map_one, map_sub x.val, map_one, L.iz x.val x.2, ← sub_div,
    sub_sub_sub_cancel_right, ha.2 x,
    show L.z ^ (χ x).val * a - a = (L.z ^ (χ x).val - 1) * a by ring,
    map_div₀, map_mul, hunit, mul_one, val_primitive_sub L.v L.hz hp (ZMod.val_lt _),
    div_self hpos.ne'] at hu
  exact lt_irrefl _ hu

end LocalData

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Depth of a quotient of local eigenvectors -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

open WithZero
open scoped WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : ℕ} [Fact p.Prime]
variable (L : LocalData F M p)

private def Near (d : ℕ) (χ ψ : L.I → ZMod p) : Prop :=
  ∃ a, L.Represents (χ - ψ) a ∧ L.v a = 1 ∧ L.v (a - 1) ≤ exp (-(d : ℤ))

variable {L} {a b : M} {d : ℕ} {χ ψ κ : L.I → ZMod p}

private lemma near_refl (L : LocalData F M p) (d : ℕ) (χ : L.I → ZMod p) : L.Near d χ χ := by
  refine ⟨1, ⟨one_ne_zero, ?_⟩, map_one _, ?_⟩
  · intro x
    simp
  · simp

private lemma Near.trans_reverse (h : L.Near d χ κ) (h' : L.Near d ψ κ) : L.Near d χ ψ := by
  obtain ⟨a, ha, hv, hd⟩ := h
  obtain ⟨b, hb, hv', hd'⟩ := h'
  have e := rep_div ha hb
  rw [sub_sub_sub_cancel_right] at e
  refine ⟨a / b, e, by rw [map_div₀, hv, hv', div_one], ?_⟩
  rw [close_div L.v hv']
  simpa only [sub_sub_sub_cancel_right] using L.v.map_sub_le hd hd'

private lemma Near.symm (h : L.Near d χ ψ) : L.Near d ψ χ := (near_refl _ _ _).trans_reverse h

private lemma Near.trans (h : L.Near d χ ψ) (h' : L.Near d ψ κ) : L.Near d χ κ :=
  h.trans_reverse h'.symm

private lemma Near.separate (h : L.Near (L.h * L.t) χ ψ) : χ = ψ := by
  obtain ⟨a, ha, hunit, hd⟩ := h
  rw [← L.depth] at hd
  exact sub_eq_zero.mp (deep_trivial ha hunit hd)

private lemma next_of_lt (ha : L.Represents (χ - ψ) a) (hv : L.v a = 1)
    (hd : L.v (a - 1) < exp (-(d : ℤ))) : L.Near (d + 1) χ ψ := by
  refine ⟨a, ha, hv, ?_⟩
  by_cases h : a - 1 = 0
  · rw [h, map_zero]; exact zero_le
  rw [ord_spec L.v h, exp_lt_exp] at hd
  rw [ord_spec L.v h, exp_le_exp]
  omega

private lemma near_zero (ha : L.Represents χ a) (hb : L.Represents ψ b)
    (h : (L.h : ℤ) ∣ ord L.v a - ord L.v b) : L.Near 0 χ ψ := by
  rw [← ord_div _ ha.1 hb.1] at h
  obtain ⟨t, ht, he⟩ := L.approximate _ (div_ne_zero ha.1 hb.1) h
  have hc := he.relative
  refine ⟨_, rep_adjust (rep_div ha hb) ht he.ne, val_one _ hc, ?_⟩
  rw [Nat.cast_zero, neg_zero, exp_zero]
  exact hc.le

private lemma next_of_dvd (ha : L.Represents (χ - ψ) a) (hv : L.v a = 1)
    (hd : L.v (a - 1) = exp (-(d : ℤ))) (hm : L.h ∣ d) : L.Near (d + 1) χ ψ := by
  have hn : a - 1 ≠ 0 := (map_ne_zero L.v).mp (hd.symm ▸ exp_pos.ne')
  obtain ⟨t, ht, he⟩ := L.approximate _ hn (by rw [ord_eq _ hd]; exact_mod_cast hm)
  have hsmall : L.v (a - (t + 1)) < exp (-(d : ℤ)) := by
    rw [← hd, show a - (t + 1) = a - 1 - t by abel, he.val]
    exact he
  have hl : exp (-(d : ℤ)) ≤ 1 := by rw [← exp_zero, exp_le_exp]; omega
  have hu : L.v (t + 1) = 1 := by
    have h : Close L.v (t + 1) a := by
      rw [Close, L.v.map_sub_swap, hv]
      exact hsmall.trans_le hl
    exact h.val.trans hv
  have hn' : t + 1 ≠ 0 := (map_ne_zero L.v).mp (by rw [hu]; exact one_ne_zero)
  refine next_of_lt (rep_adjust ha (b := t + 1) ?_ hn') ?_ ?_
  · intro g hg
    rw [map_add, map_one, ht _ hg]
  · rw [map_div₀, hv, hu, div_one]
  · rw [close_div _ hu]; exact hsmall

private lemma positive_depth (ha : L.Represents (χ - ψ) a) (hv : L.v a = 1)
    (hd : L.v (a - 1) ≤ exp (-(d : ℤ))) (hn : ¬L.Near (d + 1) χ ψ) :
    L.v (a - 1) = exp (-(d : ℤ)) ∧ ¬L.h ∣ d ∧ L.v (a - 1) < 1 := by
  have he := le_antisymm hd (le_of_not_gt (fun h => hn (next_of_lt ha hv h)))
  have hm : ¬ L.h ∣ d := fun h => hn (next_of_dvd ha hv he h)
  refine ⟨he, hm, ?_⟩
  have hd0 : d ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  rw [he, ← exp_zero, exp_lt_exp]
  omega

private lemma leading_action (ha : L.Admissible a) (h : L.v (a - 1) = exp (-(d : ℤ)))
    (hm : ¬ L.h ∣ d) (ha' : L.v (a - 1) < 1) (hz : L.v (L.z - 1) < 1)
    (g : Gal(M/F)) (hg : g ∈ L.D) :
    Close L.v (g (a - 1)) (((L.ω g : ZMod p).val : M) * (a - 1)) := by
  let k := (L.ω g : ZMod p).val
  have hk : 0 < k := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (L.ω g).ne_zero)
  have ha0 := ha.1
  have hne : a ≠ 1 := fun e => by
    rw [e, sub_self, map_zero] at h
    exact exp_pos.ne h
  have hu : L.v a = 1 := val_one _ ha'
  have hku : L.v (k : M) = 1 := L.digit k hk (ZMod.val_lt _) hz
  have hlin := linear_term _ ha' hne hku
  have hval : L.v (a ^ k - 1) = L.v (a - 1) := by rw [hlin.val, map_mul, hku, one_mul]
  have hab : L.v (g a - a ^ k) < L.v (a - 1) := by
    have hle : L.v (g a - a ^ k) ≤ L.v (a - 1) := by
      have e := L.invariant g hg (a - 1)
      rw [map_sub, map_one] at e
      simpa only [sub_sub_sub_cancel_right] using L.v.map_sub_le e.le hval.le
    refine hle.lt_of_ne ?_
    intro he
    have h1 : L.v (g a / a ^ k - 1) = exp (-(d : ℤ)) := by
      rw [close_div _ (by rw [map_pow, hu, one_pow]), he, h]
    have hd := L.fixed (g a / a ^ k - 1) ((map_ne_zero _).mp (by rw [h1]; exact exp_pos.ne'))
      (fun x hx => by rw [map_sub, map_one, ha.2.2 _ hg _ hx])
    rw [ord_eq _ h1] at hd
    exact hm (by exact_mod_cast hd)
  apply Close.trans _ hlin
  rw [Close, map_sub g, map_one, sub_sub_sub_cancel_right, hval]
  exact hab

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

end

/-! ## The possible positive depths -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

open WithZero Finset
open scoped WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : ℕ} [Fact p.Prime]
variable {L : LocalData F M p} {a b : M} {d : ℕ}

private lemma close_apply {x y : M} (h : Close L.v x y) {g : Gal(M/F)} (hg : g ∈ L.D) :
    Close L.v (g x) (g y) := by
  rw [Close, ← map_sub g, L.invariant _ hg, L.invariant _ hg]
  exact h

private lemma frobenius_leading (ha : L.Admissible a) (h : L.v (a - 1) = exp (-(d : ℤ)))
    (hm : ¬ L.h ∣ d) (ha' : L.v (a - 1) < 1) (hz : L.v (L.z - 1) < L.v (a - 1))
    (g : Gal(M/F)) (hg : g ∈ L.D) :
    Close L.v (g (a ^ p - 1)) (((L.ω g : ZMod p).val : M) * (a ^ p - 1)) := by
  have hz' := hz.trans ha'
  let k := (L.ω g : ZMod p).val
  have hk : 0 < k := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (L.ω g).ne_zero)
  have hku : L.v (k : M) = 1 := L.digit k hk (ZMod.val_lt _) hz'
  have hkc : Close L.v ((k : M)^p) k := by rw [Close, hku]; exact L.digit_frob k hz'
  have he := leading_pow L.v L.hz hz
  have he' := (leading_action ha h hm ha' hz' g hg).pow p
  rw [mul_pow] at he'
  have hx := close_apply he hg
  rw [map_pow g] at hx
  exact (hx.trans he').trans (hkc.mul he.symm)

private lemma allowed_index (ha : L.Admissible a) (h : L.v (a - 1) = exp (-(d : ℤ)))
    (hm : ¬ L.h ∣ d) (ha' : L.v (a - 1) < 1) (hd : d < L.h * L.t) :
    ∃ l ∈ levels p L.t L.m, L.h * l = p * d := by
  have hz : L.v (L.z - 1) < L.v (a - 1) := by rw [L.depth, h, exp_lt_exp]; omega
  have hz0 := sub_ne_zero.mpr (L.hz.ne_one (Fact.out : p.Prime).one_lt)
  have he := leading_pow L.v L.hz hz
  have hne := he.symm.ne
  have hfix (x) (hx : x ∈ L.I) : x (a ^ p - 1) = a ^ p - 1 := by
    rw [map_sub, ha.2.1 _ hx, map_one]
  have ho : ord L.v (a ^ p - 1) = ((p * d : ℕ) : ℤ) := by
    apply ord_eq
    rw [he.val, map_pow, h, ← exp_nsmul, nsmul_eq_mul, mul_neg, Nat.cast_mul]
  have hv : L.h ∣ p * d := by
    rw [← Int.natCast_dvd_natCast, ← ho]
    exact L.fixed _ hne hfix
  obtain ⟨l, hl⟩ := hv
  have hcong : l ≡ L.t [MOD L.m] := by
    have htr : ((L.h * L.m : ℕ) : ℤ) ∣ ord L.v ((a ^ p - 1) / (L.z - 1)) := by
      refine L.trace _ (div_ne_zero hne hz0) ?_ ?_
      · intro x hx
        rw [map_div₀, hfix _ hx, map_sub, map_one, L.iz _ hx]
      · intro g hg
        let k := (L.ω g : ZMod p).val
        have hk : 0 < k := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (L.ω g).ne_zero)
        have hu : L.v (k : M) = 1 := L.digit _ hk (ZMod.val_lt _) (hz.trans ha')
        have hz' : Close L.v (g (L.z - 1)) ((k : M) * (L.z - 1)) := by
          rw [map_sub, map_one, ← L.hz.autToPow_spec F g]
          exact linear_term _ (hz.trans ha') (L.hz.ne_one (Fact.out : p.Prime).one_lt) hu
        have hh := (frobenius_leading ha h hm ha' hz g hg).div hz'
        rw [map_div₀]
        have hk0 : (k : M) ≠ 0 := (map_ne_zero _).mp (by rw [hu]; exact one_ne_zero)
        change Close _ _ ((k : M) * _ / ((k : M) * _)) at hh
        rwa [mul_div_mul_left _ _ hk0] at hh
    rw [ord_div _ hne hz0, ho, hl, ord_eq _ L.depth] at htr
    exact (Nat.ModEq.mul_left_cancel' L.hh.ne' (Nat.modEq_iff_dvd.mpr htr)).symm
  refine ⟨l, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, hcong⟩, ?_⟩, hl.symm⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := L.h)
    rw [← hl, mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hd (Fact.out : p.Prime).pos
  · rintro ⟨j, rfl⟩
    rw [mul_left_comm L.h] at hl
    exact hm ⟨j, Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos hl⟩

private lemma relative_residue (ha : L.Admissible a) (hb : L.Admissible b)
    (h : L.v (a - 1) = exp (-(d : ℤ))) (h' : L.v (b - 1) = exp (-(d : ℤ)))
    (hm : ¬ L.h ∣ d) (ha' : L.v (a - 1) < 1) (hd : d < L.h * L.t)
    (g : Gal(M/F)) (hg : g ∈ L.D) :
    L.v (g ((a - 1) / (b - 1)) - (a - 1) / (b - 1)) < 1 := by
  have hz : L.v (L.z - 1) < L.v (a - 1) := by rw [L.depth, h, exp_lt_exp]; omega
  have hb' : L.v (b - 1) < 1 := by rwa [h', ← h]
  have hh := (leading_action ha h hm ha' (hz.trans ha') g hg).div
    (leading_action hb h' hm hb' (hz.trans ha') g hg)
  have hk : 0 < (L.ω g : ZMod p).val := Nat.pos_of_ne_zero
    ((ZMod.val_eq_zero _).not.mpr (L.ω g).ne_zero)
  have hku := L.digit _ hk (ZMod.val_lt _) (hz.trans ha')
  have hk0 := (map_ne_zero L.v).mp (hku.trans_ne one_ne_zero)
  rw [mul_div_mul_left _ _ hk0, ← map_div₀ g, Close, map_div₀ L.v,
    h, h', div_self exp_pos.ne'] at hh
  exact hh

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

end

/-! ## Counting possible leading residues of local Kummer classes -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

open WithZero Finset
open scoped WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : ℕ} [Fact p.Prime]
variable (L : LocalData F M p)

private noncomputable def steps : Finset ℕ :=
  (range (L.h * L.t)).filter (fun d => ∃ l ∈ levels p L.t L.m, L.h * l = p * d)

private lemma steps_le : L.steps.card ≤ L.e := by
  classical
  have h (d : L.steps) : ∃ l ∈ levels p L.t L.m, L.h * l = p * d.val :=
    (mem_filter.mp d.property).2
  choose f hf hf' using h
  have hi : Function.Injective f := fun x y he => Subtype.ext
    (Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
      ((hf' x).symm.trans ((congrArg (L.h * ·) he).trans (hf' y))))
  have hle : univ.image f ⊆ levels p L.t L.m := by
    intro x hx
    obtain ⟨d, _, rfl⟩ := mem_image.mp hx
    exact hf d
  have he := card_le_card hle
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe] at he
  exact he.trans (card_levels_le (Fact.out : p.Prime).pos L.ht)

private lemma branch_bound (d : ℕ) (hd : d < L.h * L.t) (T : Finset (L.I → ZMod p))
    (hgood : ∀ χ ∈ T, L.Good χ) (hnear : ∀ χ ∈ T, ∀ ψ ∈ T, L.Near d χ ψ)
    (hsep : ∀ χ ∈ T, ∀ ψ ∈ T, L.Near (d + 1) χ ψ → χ = ψ) :
    T.card ≤ if d ∈ L.steps then p ^ L.f else 1 := by
  classical
  by_cases h1 : T.card ≤ 1
  · split
    · exact h1.trans (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    · exact h1
  obtain ⟨χ, hχ, ψ, hψ, hne⟩ := one_lt_card.mp (lt_of_not_ge h1)
  choose a ha hv hr using fun t : T => hnear t.val t.property χ hχ
  let i : T := ⟨ψ, hψ⟩
  have hp (t : T) (ht : t.val ≠ χ) :
      L.v (a t - 1) = exp (-(d : ℤ)) ∧ ¬L.h ∣ d ∧ L.v (a t - 1) < 1 :=
    positive_depth (ha t) (hv t) (hr t) (fun h => ht (hsep t.val t.2 _ hχ h))
  have hadm (t : T) := admissible_of_rep (ha t) (good_sub (hgood t.val t.2) (hgood χ hχ))
  obtain ⟨he, hm, hlt⟩ := hp i hne.symm
  have hs : d ∈ L.steps := mem_filter.mpr ⟨mem_range.mpr hd,
    allowed_index (hadm i) he hm hlt hd⟩
  rw [ite_eq_left hs]
  let b := a i - 1
  have hb : L.v b = exp (-(d : ℤ)) := he
  have hb' : 0 < L.v b := hb.symm ▸ exp_pos
  let f (t : T) := (a t - 1) / b
  have ht (t : T) : L.v (f t) ≤ 1 := by
    rw [show f t = _ from rfl, map_div₀, div_le_iff₀ hb', one_mul, hb]
    exact hr t
  have hinv (t : T) (g : Gal(M/F)) (hg : g ∈ L.D) : L.v (g (f t) - f t) < 1 := by
    by_cases heq : t.val = χ
    · have hh : L.v (f t) < 1 := by
        by_contra! hle
        have hval := le_antisymm (ht t) hle
        unfold f at hval
        rw [map_div₀, div_eq_one_iff_eq hb'.ne', hb] at hval
        have hfix (x) (hx : x ∈ L.I) : x (a t - 1) = a t - 1 := by
          rw [map_sub, map_one, (ha t).2 ⟨x,hx⟩, heq, sub_self]
          simp
        have hdiv := L.fixed _ ((map_ne_zero _).mp (hval.trans_ne exp_pos.ne')) hfix
        rw [ord_eq _ hval] at hdiv
        exact hm (by exact_mod_cast hdiv)
      exact L.v.map_sub_lt ((L.invariant _ hg _).trans_lt hh) hh
    · obtain ⟨he', _, hlt'⟩ := hp t heq
      exact relative_residue (hadm t) (hadm i) he' he hm hlt' hd g hg
  have hi (t u : T) (h : L.v (f t - f u) < 1) : t = u := by
    apply Subtype.ext
    apply hsep _ t.2 _ u.2
    have H := rep_div (ha t) (ha u)
    rw [sub_sub_sub_cancel_right] at H
    refine next_of_lt H (by rw [map_div₀, hv, hv, div_one]) ?_
    unfold f at h
    rw [← sub_div, sub_sub_sub_cancel_right, map_div₀, div_lt_iff₀ hb', one_mul, hb] at h
    rw [close_div L.v (hv u)]
    exact h
  have hfi : Function.Injective f := fun t u h =>
      hi t u (by rw [h, sub_self, map_zero]; exact zero_lt_one)
  have hu := L.residue (univ.image f) (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact ⟨ht t, hinv t⟩) (by
    intro x hx y hy h
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact congrArg f (hi t u h))
  rwa [card_image_of_injective _ hfi, card_univ, Fintype.card_coe] at hu

private lemma unit_count (S : Finset (L.I → ZMod p)) (hgood : ∀ χ ∈ S, L.Good χ)
    (hs : ∀ χ ∈ S, ∀ ψ ∈ S, L.Near 0 χ ψ) : S.card ≤ p ^ (L.e * L.f) := by
  classical
  let X := S
  let R := fun d (x y : X) => L.Near d x.val y.val
  let q := fun d => if d ∈ L.steps then p ^ L.f else 1
  have hb (d) (hd : d < L.h * L.t) (T : Finset X) (hnear : ∀ x ∈ T, ∀ y ∈ T, R d x y)
      (hsep : ∀ x ∈ T, ∀ y ∈ T, R (d + 1) x y → x = y) : T.card ≤ q d := by
    have h := L.branch_bound d hd (T.image Subtype.val) (by
      intro x hx
      obtain ⟨x, _, rfl⟩ := mem_image.mp hx
      exact hgood _ x.2) (by
      intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact hnear u hu w hw) (by
      intro x hx y hy h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      exact congrArg Subtype.val (hsep u hu w hw h))
    rwa [card_image_of_injective _ Subtype.val_injective] at h
  have h := count_filtration R q (L.h * L.t) (fun _ _ => near_refl _ _ _)
    (fun _ _ _ h => Near.symm h) (fun _ _ _ _ h h' => Near.trans h h')
    (fun _ _ h => Subtype.ext (Near.separate h)) hb 0 (Nat.zero_le _) univ
    (fun x _ y _ => hs _ x.2 _ y.2)
  rw [card_univ, Fintype.card_coe, ← range_eq_Ico] at h
  refine h.trans ?_
  unfold q
  rw [← prod_filter, prod_const, ← pow_mul, mul_comm L.f]
  have hs' : (range (L.h * L.t)).filter (· ∈ L.steps) ⊆ L.steps :=
    fun _ h => (mem_filter.mp h).2
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right _ ((card_le_card hs').trans L.steps_le))

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

end

/-! ## Counting invariant characters on inertia -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

open WithZero Finset IntermediateField
open scoped WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M] {p : ℕ} [Fact p.Prime]
variable (L : LocalData F M p)

private lemma exists_rep [FiniteDimensional F M] (χ : L.I → ZMod p)
    (hχ : ∀ x y, χ (x * y) = χ x + χ y) : ∃ a, L.Represents χ a := by
  let K := fixedField L.I
  let e := IntermediateField.fixingSubgroupEquiv K
  let i := (MulEquiv.subgroupCongr (fixingSubgroup_fixedField L.I).symm).trans e
  let f : Gal(M/K) → Mˣ := fun x => Units.mk0 (L.z ^ (χ (i.symm x)).val)
    (pow_ne_zero _ (L.hz.ne_zero (Fact.out : p.Prime).ne_zero))
  have he (x : L.I) (a : M) : i x a = x.val a := rfl
  have h : groupCohomology.IsMulCocycle₁ f := by
    intro x y
    obtain ⟨x, rfl⟩ := i.surjective x
    obtain ⟨y, rfl⟩ := i.surjective y
    apply Units.ext
    change L.z ^ (χ (i.symm (i x * i y))).val = i x (L.z ^ (χ (i.symm (i y))).val) *
      L.z ^ (χ (i.symm (i x))).val
    obtain ⟨_, _, hadd⟩ := log_pow L.hz
    rw [← map_mul, i.symm_apply_apply, i.symm_apply_apply, i.symm_apply_apply, hχ, hadd,
      map_pow, he, L.iz x.val x.2, mul_comm]
  obtain ⟨a, ha⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f h
  refine ⟨a, a.ne_zero, fun x => ?_⟩
  have hx := congrArg Units.val (div_eq_iff_eq_mul.mp (ha (i x)))
  change i x a = L.z ^ (χ (i.symm (i x))).val * a at hx
  rwa [he, i.symm_apply_apply] at hx

variable {L} {a : M}

private noncomputable def orderDigit (L : LocalData F M p) (a : M) : ZMod p :=
  ((p : ℤ) * ord L.v a / L.h : ℤ)

private lemma orderDigit_spec (ha : L.Admissible a) : (L.h : ℤ) ∣ (p : ℤ) * ord L.v a := by
  rw [← ord_pow _ ha.1]
  exact L.fixed _ (pow_ne_zero _ ha.1) ha.2.1

private lemma orderDigit_sub {b : M} (ha : L.Admissible a) (hb : L.Admissible b)
    (h : L.orderDigit a = L.orderDigit b) : (L.h : ℤ) ∣ ord L.v a - ord L.v b := by
  unfold orderDigit at h
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨-k, mul_left_cancel₀ hp ?_⟩
  have hh := congrArg ((L.h : ℤ) * ·) hk
  rw [mul_sub, Int.mul_ediv_cancel' (orderDigit_spec hb),
    Int.mul_ediv_cancel' (orderDigit_spec ha)] at hh
  linear_combination -hh

private lemma digit_zero (ha : L.Admissible a) (g : Gal(M/F)) (hg : g ∈ L.D)
    (hne : L.ω g ≠ 1) : L.orderDigit a = 0 := by
  let k := (L.ω g : ZMod p).val
  have h := L.fixed _ (div_ne_zero ((map_ne_zero g).mpr ha.1) (pow_ne_zero k ha.1)) (ha.2.2 g hg)
  rw [ord_div _ ((map_ne_zero g).mpr ha.1) (pow_ne_zero k ha.1), ord_pow _ ha.1 k,
    show ord L.v (g a) = ord L.v a by rw [ord, ord, L.invariant g hg]] at h
  obtain ⟨t, ht⟩ := h
  have hh : (L.h : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr L.hh.ne'
  have hmul : (1 - (k : ℤ)) * (p * ord L.v a / (L.h : ℤ)) = p * t := by
    apply mul_left_cancel₀ hh
    rw [mul_left_comm, Int.mul_ediv_cancel' (orderDigit_spec ha)]
    linear_combination (p : ℤ) * ht
  have he := congrArg (fun t : ℤ => (t : ZMod p)) hmul
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, k, ZMod.natCast_zmod_val] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (fun h => hne (Units.ext h.symm)))

open scoped Classical in
private theorem count_inertia [FiniteDimensional F M] (L : LocalData F M p) (δ : Prop)
    (hd : (∀ g ∈ L.D, L.ω g = 1) → δ) (S : Finset (L.I → ZMod p))
    (hgood : ∀ χ ∈ S, L.Good χ) (hadd : ∀ χ ∈ S, ∀ x y, χ (x * y) = χ x + χ y) :
    S.card ≤ p ^ (L.e * L.f + if δ then 1 else 0) := by
  classical
  choose! a ha using fun χ hχ => L.exists_rep χ (hadd χ hχ)
  have hadm (χ) (hχ : χ ∈ S) := admissible_of_rep (ha χ hχ) (hgood χ hχ)
  let f := fun χ => L.orderDigit (a χ)
  have hnear (χ) (hχ : χ ∈ S) (ψ) (hψ : ψ ∈ S) (he : f χ = f ψ) :=
    near_zero (ha χ hχ) (ha ψ hψ) (orderDigit_sub (hadm χ hχ) (hadm ψ hψ) he)
  by_cases h : δ
  · rw [ite_eq_left h, pow_succ, mul_comm]
    let T := fun i => S.filter (fun χ => f χ = i)
    have hb (i) : (T i).card ≤ p ^ (L.e * L.f) := by
      refine L.unit_count _ (fun χ hχ => hgood χ (mem_filter.mp hχ).1) ?_
      intro χ hχ ψ hψ
      exact hnear χ (mem_filter.mp hχ).1 ψ (mem_filter.mp hψ).1
        ((mem_filter.mp hχ).2.trans (mem_filter.mp hψ).2.symm)
    have hcov : S ⊆ univ.biUnion T := fun χ hχ => mem_biUnion.mpr
      ⟨f χ, mem_univ _, mem_filter.mpr ⟨hχ, rfl⟩⟩
    calc
      _ ≤ _ := card_le_card hcov
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _i : ZMod p, p ^ (L.e * L.f) := sum_le_sum fun i _ => hb i
      _ = _ := by rw [sum_const, smul_eq_mul, card_univ, ZMod.card]
  · rw [ite_eq_right h, add_zero]
    have hne := mt hd h
    push Not at hne
    obtain ⟨g, hg, hω⟩ := hne
    refine L.unit_count S hgood (fun χ hχ ψ hψ => hnear χ hχ ψ hψ ?_)
    exact (digit_zero (hadm χ hχ) _ hg hω).trans (digit_zero (hadm ψ hψ) _ hg hω).symm

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local.LocalData

end

/-! ## Invariant leading residues in a number field -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open NumberField IsDedekindDomain WithZero
open scoped Pointwise WithZero

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
variable (w : HeightOneSpectrum (𝓞 M))

omit [NumberField F] in
private lemma invariant_at (g : Gal(M/F)) (hg : g • w.asIdeal = w.asIdeal) (a : M) :
    w.valuation M (g a) = w.valuation M a := by
  by_cases ha : a = 0
  · simp [ha]
  have h := valuation_transport w w g hg (Units.mk0 a ha)
  exact (w.valuationOfNeZero_eq _).symm.trans
    ((WithZero.coe_inj.mpr h).trans (w.valuationOfNeZero_eq _))

private lemma mem_iff_close (a : 𝓞 M) :
    w.valuation M (algebraMap (𝓞 M) M a) < 1 ↔ a ∈ w.asIdeal :=
  w.valuation_lt_one_iff_mem (K := M) a

omit [NumberField F] in
private lemma inertia_at (g : Gal(M/F)) (hg : g ∈ w.asIdeal.inertia Gal(M/F))
    (a : M) (ha : w.valuation M a ≤ 1) : w.valuation M (g a - a) < 1 := by
  obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer ha 1
  have hc := invariant_at w g (w.asIdeal.inertia_le_stabilizer hg) (b - a)
  rw [map_sub g] at hc
  have he : w.valuation M (g (b : M) - (b : M)) < 1 := by
    have hh := (mem_iff_close w (g • b - b)).mpr (Ideal.mem_inertia.mp hg b)
    rw [map_sub (algebraMap (𝓞 M) M)] at hh
    exact hh
  have h1 : w.valuation M ((b : M) - a) < 1 := hb
  have h2 : w.valuation M (g (b : M) - g a) < 1 := hc.trans_lt h1
  simpa only [sub_sub_sub_cancel_left, sub_add_sub_cancel] using
    w.valuation M |>.map_add_lt ((w.valuation M).map_sub_lt he h2) h1

attribute [local instance] Ideal.Quotient.field

private lemma lift_fixed_residue (v : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal]
    (H : Type) [Group H] [Finite H] [MulSemiringAction H (𝓞 M)]
    [SMulCommClass H (𝓞 F) (𝓞 M)] [Algebra.IsInvariant (𝓞 F) (𝓞 M) H]
    (a : 𝓞 M) (ha : ∀ g : H, g • w.asIdeal = w.asIdeal → g • a - a ∈ w.asIdeal) :
    ∃ b : 𝓞 F, algebraMap (𝓞 F) (𝓞 M) b - a ∈ w.asIdeal := by
  let k := 𝓞 F ⧸ v.asIdeal
  let l := 𝓞 M ⧸ w.asIdeal
  have : Finite k := inferInstanceAs (Finite (𝓞 F ⧸ v.asIdeal))
  have : Finite l := inferInstanceAs (Finite (𝓞 M ⧸ w.asIdeal))
  have : IsGalois k l := by infer_instance
  let α : l := Ideal.Quotient.mk w.asIdeal a
  have he : α ∈ (⊥ : IntermediateField k l) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.stabilizerHom_surjective H v.asIdeal w.asIdeal x
    exact (Ideal.Quotient.stabilizerHom_apply _ _ _ g a).trans
      (Ideal.Quotient.eq.mpr (ha _ g.property))
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp he
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨t, Ideal.Quotient.eq.mp ?_⟩
  exact hb

private lemma base_representative [IsGalois F M] (v : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] (a : M) (ha : w.valuation M a ≤ 1)
    (h : ∀ g : Gal(M/F), g • w.asIdeal = w.asIdeal → w.valuation M (g a - a) < 1) :
    ∃ t : 𝓞 F, w.valuation M (algebraMap F M t - a) < 1 := by
  have : IsGaloisGroup Gal(M/F) (𝓞 F) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ F M
  obtain ⟨b, hb⟩ := w.exists_valuation_sub_lt_of_integer ha 1
  have hb' : w.valuation M ((b : M) - a) < 1 := hb
  have hi (g : Gal(M/F)) (hg : g • w.asIdeal = w.asIdeal) :
      g • b - b ∈ w.asIdeal := by
    apply (mem_iff_close w _).mp
    rw [map_sub (algebraMap (𝓞 M) M)]
    change w.valuation M (g (b : M) - (b : M)) < 1
    have hg' := (invariant_at w g hg (b - a)).trans_lt hb'
    rw [map_sub g] at hg'
    have h' := (w.valuation M).map_sub_lt ((w.valuation M).map_add_lt hg' (h g hg)) hb'
    simpa only [sub_add_sub_cancel, sub_sub_sub_cancel_right] using h'
  obtain ⟨t, ht⟩ := lift_fixed_residue w v Gal(M/F) b hi
  have h' := (mem_iff_close w _).mpr ht
  rw [map_sub (algebraMap (𝓞 M) M)] at h'
  have he := (w.valuation M).map_add_lt h' hb'
  rw [sub_add_sub_cancel] at he
  exact ⟨t, he⟩

private lemma residue_count [IsGalois F M] (v : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal]
    (S : Finset M) (hs : ∀ a ∈ S, w.valuation M a ≤ 1 ∧
      ∀ g : Gal(M/F), g • w.asIdeal = w.asIdeal → w.valuation M (g a - a) < 1)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, w.valuation M (a - b) < 1 → a = b) :
    S.card ≤ Ideal.absNorm v.asIdeal := by
  choose r hr using fun x : S => base_representative w v x.val (hs _ x.property).1
    (hs _ x.property).2
  let f (x : S) := Ideal.Quotient.mk v.asIdeal (r x)
  have hinj : Function.Injective f := by
    intro a b he
    have h : r a - r b ∈ v.asIdeal := Ideal.Quotient.eq.mp he
    rw [Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal), Ideal.mem_under] at h
    have ht := (mem_iff_close w _).mpr h
    rw [map_sub (algebraMap (𝓞 F) (𝓞 M)),
      map_sub (algebraMap (𝓞 M) M)] at ht
    change w.valuation M (algebraMap F M (r a) - algebraMap F M (r b)) < 1 at ht
    apply Subtype.ext
    apply hsep _ a.2 _ b.2
    have h' := (w.valuation M).map_sub_lt ht ((w.valuation M).map_sub_lt (hr a) (hr b))
    rwa [show algebraMap F M (r a) - algebraMap F M (r b) -
      (algebraMap F M (r a) - a.val - (algebraMap F M (r b) - b.val)) = a.val - b.val by abel] at h'
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at h
  rw [Ideal.absNorm_eq_natCard]
  exact h

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Orders of elements fixed by an inertia subgroup -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open NumberField IsDedekindDomain WithZero IntermediateField
open scoped Pointwise WithZero

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] [IsGalois F M]
variable (w : HeightOneSpectrum (𝓞 M))

private lemma ramification_eq (H : Subgroup Gal(M/F)) (hH : H ≤ w.asIdeal.inertia Gal(M/F)) :
    w.asIdeal.ramificationIdx (𝓞 (fixedField H)) = Nat.card H := by
  let K := fixedField H
  have : NumberField K := NumberField.of_module_finite F K
  have : IsGaloisGroup H K M := by
    have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
    exact IsGaloisGroup.of_mulEquiv_algEquiv
      ((MulEquiv.subgroupCongr (fixingSubgroup_fixedField H).symm).trans K.fixingSubgroupEquiv)
      (fun _ _ => rfl)
  have : IsGaloisGroup H (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  have e : w.asIdeal.inertia H = ⊤ := top_unique (fun x _ => Ideal.mem_inertia.mpr
    (fun t => Ideal.mem_inertia.mp (hH x.2) t))
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := H) (w.asIdeal.under (𝓞 K)) w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal H, e, Subgroup.card_top] at h
  exact h.symm

private lemma fixed_order (H : Subgroup Gal(M/F)) (hH : H ≤ w.asIdeal.inertia Gal(M/F))
    (a : M) (ha : a ≠ 0) (hf : ∀ g ∈ H, g a = a) :
    (Nat.card H : ℤ) ∣ ord (w.valuation M) a := by
  let K := fixedField H
  have : NumberField K := NumberField.of_module_finite F K
  let v := w.under (𝓞 K)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let t : K := ⟨a, (mem_fixedField_iff H a).mpr hf⟩
  have hne : t ≠ 0 := fun e => ha (congrArg Subtype.val e)
  refine ⟨ord (v.valuation K) t, ord_eq _ ?_⟩
  have e := HeightOneSpectrum.valuation_liesOver M v w t
  rw [ramification_eq w H hH, ord_spec _ hne, ← exp_nsmul, nsmul_eq_mul, mul_neg] at e
  exact e.symm

private lemma approximate_order (H : Subgroup Gal(M/F)) (hH : H ≤ w.asIdeal.inertia Gal(M/F))
    (a : M) (ha : a ≠ 0) (h : (Nat.card H : ℤ) ∣ ord (w.valuation M) a) :
    ∃ b : M, (∀ g ∈ H, g b = b) ∧ Close (w.valuation M) a b := by
  let K := fixedField H
  have : NumberField K := NumberField.of_module_finite F K
  have : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  let v := w.under (𝓞 K)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨n, hn⟩ := h
  obtain ⟨t, ht⟩ := v.valuation_surjective K (exp (-n))
  let b := algebraMap K M t
  have he : w.valuation M b = w.valuation M a := by
    have e := HeightOneSpectrum.valuation_liesOver M v w t
    rw [ramification_eq w H hH, ht, ← exp_nsmul, nsmul_eq_mul, mul_neg] at e
    rw [ord_spec _ ha, hn]
    exact e.symm
  have hb : b ≠ 0 := (map_ne_zero _).mp (he.trans_ne ((map_ne_zero _).mpr ha))
  have hu : w.valuation M (a / b) = 1 := by rw [map_div₀, he, div_self ((map_ne_zero _).mpr ha)]
  have hfix (g : Gal(M/K)) (_ : g • w.asIdeal = w.asIdeal) :
      w.valuation M (g (a / b) - a / b) < 1 := by
    have hg : g.restrictScalars F ∈ H := by
      rw [← fixingSubgroup_fixedField H]
      exact (K.fixingSubgroupEquiv.symm g).property
    exact inertia_at w (g.restrictScalars F) (hH hg) _ hu.le
  obtain ⟨r, hr⟩ := base_representative w v _ hu.le hfix
  have hc : Close (w.valuation M) (algebraMap K M r) (a / b) := by rw [Close, hu]; exact hr
  refine ⟨algebraMap K M r * b, ?_, ?_⟩
  · intro g hg
    exact (mem_fixedField_iff H _).mp (K.mul_mem (show (r : K).val ∈ K from (r : K).2) t.2) g hg
  · simpa only [div_mul_cancel₀ _ hb] using hc.symm.mul (Close.refl _ hb)

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## The prime subfield at a prime above p -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open NumberField IsDedekindDomain WithZero
open scoped Pointwise WithZero

variable {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M]
    {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (𝓞 M))

private lemma prime_lt {z : M} (hz : IsPrimitiveRoot z p) (h : w.valuation M (z - 1) < 1) :
    (p : 𝓞 M) ∈ w.asIdeal := by
  apply (mem_iff_close w _).mp
  rw [map_natCast, val_cyclo _ hz]
  exact pow_lt_one₀ zero_le h (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'

attribute [local instance] Ideal.Quotient.field

private lemma small_digit (hp : (p : 𝓞 M) ∈ w.asIdeal) (n : ℕ) (hn : 0 < n) (hnp : n < p) :
    w.valuation M n = 1 := by
  have he : (p : 𝓞 M ⧸ w.asIdeal) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have : CharP (𝓞 M ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 he
  let φ := ZMod.castHom (dvd_refl p) (𝓞 M ⧸ w.asIdeal)
  have hne : (n : 𝓞 M ⧸ w.asIdeal) ≠ 0 := by
    rw [← map_natCast φ]
    exact (map_ne_zero φ).mpr ((ZMod.natCast_eq_zero_iff n p).not.mpr
      (Nat.not_dvd_of_pos_of_lt hn hnp))
  have h : (n : 𝓞 M) ∉ w.asIdeal := fun h => hne (by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr h)
  simpa only [map_natCast] using (w.valuation_eq_one_iff_notMem (K := M)).mpr h

private lemma frob_digit (hp : (p : 𝓞 M) ∈ w.asIdeal) (n : ℕ) :
    w.valuation M ((n : M) ^ p - n) < 1 := by
  have he : (p : 𝓞 M ⧸ w.asIdeal) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hp
  have : CharP (𝓞 M ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 he
  let φ := ZMod.castHom (dvd_refl p) (𝓞 M ⧸ w.asIdeal)
  have hx := congrArg φ (ZMod.pow_card (n : ZMod p))
  rw [map_pow, map_natCast] at hx
  have h : (n : 𝓞 M) ^ p - n ∈ w.asIdeal := Ideal.Quotient.eq.mp (by
    rw [map_pow, map_natCast]; exact hx)
  have h' := (mem_iff_close w _).mpr h
  rwa [map_sub (algebraMap (𝓞 M) M), map_pow, map_natCast] at h'

open scoped Classical in
private noncomputable def absoluteIndex (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if (p : 𝓞 F) ∈ v.asIdeal then v.asIdeal.ramificationIdx ℤ else 0

open scoped Classical in
private noncomputable def absoluteDegree (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if (p : 𝓞 F) ∈ v.asIdeal then v.asIdeal.inertiaDeg ℤ else Ideal.absNorm v.asIdeal

private lemma over_rat (p : ℕ) [Fact p.Prime] : ∃ v : HeightOneSpectrum ℤ,
    v.asIdeal = Ideal.span {(p : ℤ)} ∧ v.valuation ℚ p = exp (-1 : ℤ) := by
  have hp := (Fact.out : p.Prime)
  have hn : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)},
    (Int.ideal_span_isMaximal_of_prime p).isPrime,
    Ideal.span_singleton_eq_bot.not.mpr hn⟩
  refine ⟨v, rfl, ?_⟩
  have h := v.valuation_of_algebraMap (K := ℚ) (p : ℤ)
  rw [v.intValuation_singleton hn rfl] at h
  simpa using h

private lemma norm_le_pow (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) :
    Ideal.absNorm v.asIdeal ≤ p ^ absoluteDegree p v := by
  classical
  unfold absoluteDegree
  split
  · rename_i h
    have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp
        (Fact.out : p.Prime))).mpr (by simpa using h)
    rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) v.asIdeal,
      Ideal.absNorm_span_singleton]
    simp
  · exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le

private lemma ord_prime (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)) :
    v.valuation F p = exp (-(absoluteIndex p v : ℤ)) := by
  classical
  unfold absoluteIndex
  split
  · rename_i h
    obtain ⟨r, hr, hv⟩ := over_rat p
    have : v.asIdeal.LiesOver r.asIdeal := by
      rw [hr]
      exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp
        (Fact.out : p.Prime))).mpr (by simpa using h)
    have he := HeightOneSpectrum.valuation_liesOver F r v (p : ℚ)
    rw [hv, ← exp_nsmul, nsmul_eq_mul, mul_neg, mul_one, map_natCast] at he
    exact he.symm
  · rename_i h
    rw [Nat.cast_zero, neg_zero, exp_zero]
    simpa only [map_natCast] using (v.valuation_eq_one_iff_notMem (K := F)).mpr h

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Averaging a leading term over the cyclotomic inertia quotient -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open IsDedekindDomain NumberField WithZero
open scoped Pointwise WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M]

private lemma fixed_average (J : Subgroup Gal(M/F)) {Q : Type} [Group Q] [Finite Q]
    (q : J →* Q) (hq : Function.Surjective q) (v : Valuation M ℤᵐ⁰)
    (hu : v (Nat.card Q : M) = 1)
    (a : M) (ha : a ≠ 0) (hf : ∀ x : J, q x = 1 → x.val a = a)
    (hc : ∀ x : J, Close v (x.val a) a) :
    ∃ b : M, b ≠ 0 ∧ (∀ x ∈ J, x b = b) ∧ v b = v a := by
  let := Fintype.ofFinite Q
  choose r hr using hq
  let b := ∑ i, (r i).val a
  have he : Close v b (Nat.card Q * a) := by
    have hv := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr ha)
    have h := v.map_sum_lt hv.ne' (s := Finset.univ) (f := fun i => (r i).val a - a)
      (fun i _ => hc (r i))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card] at h
    rw [Close, map_mul, hu, one_mul]
    exact h
  have hb := he.val.trans (by rw [map_mul, hu, one_mul])
  refine ⟨b, (map_ne_zero _).mp (hb.trans_ne ((map_ne_zero v).mpr ha)), ?_, hb⟩
  intro g hg
  let σ : J := ⟨g, hg⟩
  unfold b
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (q σ)) _ _ (fun i => ?_)
  let u := r (q σ * i)
  have hu' : q u = q σ * i := hr _
  have h := hf (u⁻¹ * (σ * r i)) (by rw [map_mul, map_inv, map_mul, hu', hr i, inv_mul_cancel])
  have h' := congrArg (fun x => u.val x) h
  change (u * (u⁻¹ * (σ * r i))).val a = u.val a at h'
  rw [mul_inv_cancel_left] at h'
  exact h'

variable [NumberField F] [NumberField M] [IsGalois F M] {p : ℕ} [Fact p.Prime]
  (w : HeightOneSpectrum (𝓞 M)) {z : M} (hz : IsPrimitiveRoot z p)

private noncomputable abbrev subInertia := w.asIdeal.inertia Gal(M/F) ⊓ (hz.autToPow F).ker
private noncomputable abbrev inertiaMap := (hz.autToPow F).domRestrict (w.asIdeal.inertia Gal(M/F))

omit [NumberField F] [NumberField M] [IsGalois F M] in
private lemma inertia_count : Nat.card (subInertia (F := F) w hz) *
    Nat.card (inertiaMap (F := F) w hz).range =
    Nat.card (w.asIdeal.inertia Gal(M/F)) := by
  let J := w.asIdeal.inertia Gal(M/F)
  let I := subInertia (F := F) w hz
  have h : I ≤ J := inf_le_left
  have e : (inertiaMap (F := F) w hz).ker = I.subgroupOf J := by
    ext x
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  have he := (inertiaMap (F := F) w hz).ker.card_mul_index
  rw [Subgroup.index_ker, e, Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv] at he
  exact he

omit [NumberField F] [IsGalois F M] in
private lemma val_range : w.valuation M (Nat.card (inertiaMap (F := F) w hz).range : M) = 1 := by
  by_cases hv : w.valuation M (z - 1) < 1
  · apply small_digit w (prime_lt w hz hv) _ Nat.card_pos
    refine lt_of_le_of_lt (Subgroup.card_le_card_group _) ?_
    rw [Nat.card_units, Nat.card_zmod]
    exact Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
  · have he (g : w.asIdeal.inertia Gal(M/F)) : hz.autToPow F g.val = 1 := by
      have hu := val_root_of_unity (w.valuation M) hz
      have h := inertia_at w g.val g.2 z hu.le
      rw [← hz.autToPow_spec F g.val] at h
      by_contra hn
      let k := (hz.autToPow F g.val : ZMod p).val
      have hk : 1 < k := by
        have h1 : k ≠ 1 := fun e => hn (Units.ext (ZMod.val_injective p
          (e.trans (ZMod.val_one _).symm)))
        have h0 : k ≠ 0 := (ZMod.val_eq_zero _).not.mpr (Units.ne_zero _)
        omega
      have eq : z ^ k - z = (z ^ (k-1) - 1) * z := by
        rw [sub_mul, ← pow_succ, Nat.sub_add_cancel hk.le, one_mul]
      change w.valuation M (z ^ k - z) < 1 at h
      have hl : k < p := ZMod.val_lt _
      rw [eq, map_mul, hu, mul_one, val_primitive_sub _ hz (by omega) (by omega)] at h
      exact hv h
    have hbot : (inertiaMap (F := F) w hz).range = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Subgroup.mem_bot.mpr (he x)
    rw [hbot, Subgroup.card_bot, Nat.cast_one, map_one]

private lemma trace_order (a : M) (ha : a ≠ 0) (hf : ∀ x ∈ subInertia (F := F) w hz, x a = a)
    (hc : ∀ x ∈ MulAction.stabilizer Gal(M/F) w.asIdeal, Close (w.valuation M) (x a) a) :
    (Nat.card (w.asIdeal.inertia Gal(M/F)) : ℤ) ∣ ord (w.valuation M) a := by
  let J := w.asIdeal.inertia Gal(M/F)
  let q := inertiaMap (F := F) w hz
  obtain ⟨b, hb, he, hv⟩ := fixed_average J q.rangeRestrict q.rangeRestrict_surjective
    (w.valuation M) (val_range (F := F) w hz) a ha
    (fun x hx => hf x.val ⟨x.2, congrArg Subtype.val hx⟩)
    (fun x => hc _ (w.asIdeal.inertia_le_stabilizer x.2))
  have h := fixed_order w J le_rfl b hb he
  rwa [ord, hv] at h

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## The local counting data at a prime of a finite Galois extension -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open IsDedekindDomain NumberField WithZero
open scoped Pointwise WithZero

variable {F M : Type} [Field F] [Field M] [Algebra F M] [NumberField F] [NumberField M]
    [IsGalois F M] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 M))
    [w.asIdeal.LiesOver v.asIdeal] {p : ℕ} [Fact p.Prime] {z : M} (hz : IsPrimitiveRoot z p)

omit [NumberField F] [NumberField M] [IsGalois F M] in
private lemma fixes_z (x : Gal(M/F)) : hz.autToPow F x = 1 ↔ x z = z := by
  constructor
  · intro hx
    rw [← hz.autToPow_spec F x, hx, Units.val_one, ZMod.val_one, pow_one]
  · intro hx
    apply Units.ext
    apply ZMod.val_injective
    apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hz.autToPow_spec F x, hx, Units.val_one, ZMod.val_one, pow_one]

omit [NumberField F] [NumberField M] [IsGalois F M] in
private lemma conj_mem (g : Gal(M/F)) (hg : g • w.asIdeal = w.asIdeal)
    (y : Gal(M/F)) (hy : y ∈ subInertia (F := F) w hz) :
    g⁻¹ * y * g ∈ subInertia (F := F) w hz := by
  have hy' : hz.autToPow F y = 1 := hy.2
  have hker : hz.autToPow F (g⁻¹ * y * g) = 1 := by simp [hy']
  refine ⟨?_, hker⟩
  have h : g⁻¹ • w.asIdeal = w.asIdeal := inv_smul_eq_iff.mpr hg.symm
  have hh := Ideal.inertia_smul g⁻¹ w.asIdeal
  rw [h] at hh
  exact hh.ge ⟨y, hy.1, by simp⟩

private noncomputable def rootDepth :=
  (ord (w.valuation M) (z - 1) / Nat.card (subInertia (F := F) w hz) : ℤ).toNat

private lemma depth_eq : w.valuation M (z - 1) = exp (-((Nat.card (subInertia (F := F) w hz) *
    rootDepth (F := F) w hz : ℕ) : ℤ)) := by
  have hne := sub_ne_zero.mpr (hz.ne_one (Fact.out : p.Prime).one_lt)
  have hdiv := fixed_order w (subInertia (F := F) w hz) inf_le_left (z - 1) hne
    (fun x hx => by rw [map_sub, map_one, (fixes_z hz x).mp hx.2])
  have hv := (w.valuation M).map_sub_le (val_root_of_unity _ hz).le (map_one _).le
  rw [ord_spec _ hne, ← exp_zero, exp_le_exp] at hv
  have hpos : 0 ≤ ord (w.valuation M) (z - 1) := by omega
  rw [rootDepth, Nat.cast_mul, Int.toNat_of_nonneg (Int.ediv_nonneg hpos (by positivity)),
    Int.mul_ediv_cancel' hdiv]
  exact ord_spec _ hne

private lemma prime_order_eq : rootDepth (F := F) w hz + absoluteIndex p v *
    Nat.card (inertiaMap (F := F) w hz).range = p * rootDepth (F := F) w hz := by
  have : IsGaloisGroup Gal(M/F) (𝓞 F) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ F M
  have he := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/F)) v.asIdeal w.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(M/F)] at he
  have eq := HeightOneSpectrum.valuation_liesOver M v w (p : F)
  rw [ord_prime, map_natCast, val_cyclo _ hz, depth_eq (F := F) w hz, ← he,
    ← inertia_count (F := F) w hz, ← exp_nsmul, ← exp_nsmul, exp_inj,
    nsmul_eq_mul, nsmul_eq_mul, mul_neg, mul_neg, neg_inj, ← Nat.cast_mul, ← Nat.cast_mul,
    Int.natCast_inj] at eq
  let h := Nat.card (subInertia (F := F) w hz)
  let m := Nat.card (inertiaMap (F := F) w hz).range
  let t := rootDepth (F := F) w hz
  have e : h * (m * absoluteIndex p v) = h * ((p - 1) * t) := by
    rw [← mul_assoc, mul_left_comm h (p - 1)]
    exact eq
  have hpos : 0 < h := Nat.card_pos
  have hh := Nat.eq_of_mul_eq_mul_left hpos e
  change t + absoluteIndex p v * m = p * t
  have ht : (p - 1).succ = p := Nat.sub_add_cancel (Fact.out : p.Prime).pos
  rw [mul_comm (absoluteIndex p v), hh, add_comm, ← Nat.succ_mul, ht]

private noncomputable def forPrime : LocalData F M p where
  v := w.valuation M
  z := z
  hz := hz
  D := MulAction.stabilizer Gal(M/F) w.asIdeal
  I := subInertia w hz
  conj := fun g hg y hy => conj_mem w hz g hg y hy
  invariant := fun g hg a => invariant_at w g hg a
  inertia := fun x hx => inertia_at w x hx.1
  iz := fun x hx => (fixes_z hz x).mp hx.2
  h := Nat.card (subInertia (F := F) w hz)
  t := rootDepth (F := F) w hz
  m := Nat.card (inertiaMap (F := F) w hz).range
  e := absoluteIndex p v
  f := absoluteDegree p v
  hh := Nat.card_pos

  ht := prime_order_eq v w hz
  depth := depth_eq w hz
  fixed := fixed_order w _ inf_le_left
  approximate := approximate_order w _ inf_le_left
  trace := by
    rw [inertia_count w hz]
    exact trace_order w hz
  residue := fun S hs he => (residue_count w v S hs he).trans (norm_le_pow p v)
  digit := fun n hn hnp h => small_digit w (prime_lt w hz h) n hn hnp
  digit_frob := fun n h => frob_digit w (prime_lt w hz h) n

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Restricting inertia and decomposition groups in cyclotomic base change -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise

variable (F : Type) {K M : Type} [Field F] [Field K] [Field M]
  [NumberField F] [NumberField K] [NumberField M] [Algebra F K] [Algebra F M]
  [IsGalois F K] [IsGalois F M] {p : ℕ} [Fact p.Prime]

section
variable [Algebra K M] [IsScalarTower F K M]

private lemma maps_of_tower (P : Ideal (𝓞 K)) (R : Ideal (𝓞 M)) [R.IsPrime] [R.LiesOver P] :
    let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := M) K
    (R.inertia Gal(M/F)).map r = P.inertia Gal(K/F) ∧
    (MulAction.stabilizer Gal(M/F) R).map r = MulAction.stabilizer Gal(K/F) P := by
  intro r
  have : IsGaloisGroup Gal(M/F) (𝓞 F) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ F M
  let H := _root_.fixingSubgroup Gal(M/F) (Set.range (algebraMap (𝓞 K) (𝓞 M)))
  have : IsGaloisGroup H (𝓞 K) (𝓞 M) :=
    IsGaloisGroup.of_isScalarTower Gal(M/F) (𝓞 F) (𝓞 M) (𝓞 K)
  have hH : H ≤ r.ker := by
    unfold H r
    rw [IsFractionRing.fixingSubgroup_range_algebraMap Gal(M/F) K M, AlgEquiv.ker_restrictNormalHom]
    exact le_rfl
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective M
  have hc (g : Gal(M/F)) (x : 𝓞 K) :
      algebraMap (𝓞 K) (𝓞 M) (r g • x) = g • algebraMap (𝓞 K) (𝓞 M) x :=
    RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes g K x)
  exact ⟨Ideal.map_inertia_of_surjective r H P R hr hH hc,
    Ideal.map_stabilizer_of_surjective r H P R hr hH hc⟩

end

omit [NumberField M] [IsGalois F M] in
private lemma embed_cyclotomic {z : M} (hz : IsPrimitiveRoot z p) {u : K} (hu : IsPrimitiveRoot u p)
    (hgen : ∀ x : Gal(K/F), x u = u → x = 1) : Nonempty (K →ₐ[F] M) := by
  have he : F⟮u⟯ = ⊤ := by
    have h : F⟮u⟯.fixingSubgroup = ⊥ := eq_bot_iff.mpr (fun x hx => Subgroup.mem_bot.mpr
      (hgen _ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hx _
        (mem_adjoin_simple_self F u))))
    rw [← IsGalois.fixedField_fixingSubgroup F⟮u⟯, h, IntermediateField.fixedField_bot]
  have : IsCyclotomicExtension {p} F F⟮u⟯ := hu.intermediateField_adjoin_isCyclotomicExtension F
  have : IsCyclotomicExtension {p} F F⟮z⟯ := hz.intermediateField_adjoin_isCyclotomicExtension F
  let e := IsCyclotomicExtension.algEquiv {p} F F⟮u⟯ F⟮z⟯
  let i : K ≃ₐ[F] F⟮u⟯ := (topEquiv (F := F) (E := K)).symm.trans (equivOfEq he.symm)
  exact ⟨F⟮z⟯.val.comp (i.trans e).toAlgHom⟩

variable {F}

private lemma split_of_stabilizer (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 M))
    [w.asIdeal.LiesOver v.asIdeal] {z : M} (hz : IsPrimitiveRoot z p)
    (h : ∀ g ∈ MulAction.stabilizer Gal(M/F) w.asIdeal, hz.autToPow F g = 1) :
    Saturation.CycloSplit F p v := by
  intro K _ _ _ _ u hu hgen
  obtain ⟨i⟩ := embed_cyclotomic F hz hu hgen
  let : Algebra K M := i.toRingHom.toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq (fun x => (i.commutes x).symm)
  let P := w.asIdeal.under (𝓞 K)
  have : w.asIdeal.LiesOver P := ⟨rfl⟩
  refine ⟨P, ⟨Ideal.IsPrime.under _ _, Ideal.LiesOver.tower_bot w.asIdeal P v.asIdeal⟩, ?_⟩
  intro g hg
  obtain ⟨x, hx, rfl⟩ := (maps_of_tower F P w.asIdeal).2.ge
    (show g ∈ MulAction.stabilizer Gal(K/F) P from hg)
  apply hgen
  apply (algebraMap K M).injective
  have hpow : (algebraMap K M u) ^ p = 1 := by rw [← map_pow, hu.pow_eq_one, map_one]
  obtain ⟨j, -, hj⟩ := hz.eq_pow_of_pow_eq_one hpow
  change algebraMap K M (x.restrictNormal K u) = _
  rw [AlgEquiv.restrictNormal_commutes, ← hj, map_pow, (fixes_z hz x).mp (h x hx)]

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## A bound on restrictions of characters to inertia -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.Local

open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

private lemma detects {H G Q : Type} [Group H] [Group G] [Group Q]
    (r : H →* G) {q : G →* Q} (J : Subgroup H) (ω : H →* (ZMod p)ˣ)
    (hq : J.map r ≤ q.ker) {b c : G → ZMod p} (hb : Translates q b) (hc : Translates q c)
    (he : ∀ x ∈ J ⊓ ω.ker, b (r x) - b 1 = c (r x) - c 1)
    (x : H) (hx : x ∈ J) : b (r x) - b 1 = c (r x) - c 1 := by
  have h : q (r x) = 1 := hq ⟨x, hx, rfl⟩
  have hpow (d : G → ZMod p) (hd : Translates q d) (n : ℕ) :
      d (r (x ^ n)) - d 1 = n • (d (r x) - d 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, map_mul, add_smul, one_smul, ← ih]
      linear_combination (hd (r (x ^ n)) _ h).1
  have h1 : x ^ (p - 1) ∈ J ⊓ ω.ker := by
    refine ⟨J.pow_mem hx _, ?_⟩
    change ω (x ^ (p - 1)) = 1
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by rw [Nat.card_units, Nat.card_zmod]
    rw [map_pow, ← hcard]
    exact pow_card_eq_one'
  have h' := he _ h1
  rw [hpow b hb, hpow c hc, nsmul_eq_mul, nsmul_eq_mul] at h'
  exact mul_left_cancel₀ ((ZMod.natCast_eq_zero_iff (p - 1) p).not.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos))) h'

variable {F E M : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E]

open scoped Classical in
private lemma bound_at_root [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    [Algebra E M] [IsScalarTower F E M] (v : HeightOneSpectrum (𝓞 F))
    (P : Ideal (𝓞 E)) (w : HeightOneSpectrum (𝓞 M)) [w.asIdeal.LiesOver v.asIdeal]
    [w.asIdeal.LiesOver P] {z : M} (hz : IsPrimitiveRoot z p)
    {Q : Type} [Group Q] (q : Gal(E/F) →* Q) (hq : P.inertia Gal(E/F) ≤ q.ker)
    {ι : Type} [Finite ι] (b : ι → Gal(E/F) → ZMod p) (hb : ∀ i, Translates q (b i)) :
    Nat.card (Set.range (fun i => fun x : P.inertia Gal(E/F) => b i x - b i 1)) ≤
      p ^ (absoluteIndex p v * absoluteDegree p v +
        if Saturation.CycloSplit F p v then 1 else 0) := by
  classical
  let L := forPrime v w hz
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := M) E
  let J := w.asIdeal.inertia Gal(M/F)
  have he : J.map r = P.inertia Gal(E/F) := (maps_of_tower F P w.asIdeal).1
  have hk : J.map r ≤ q.ker := he ▸ hq
  have hq' (x : L.I) : q (r x.val) = 1 := hk ⟨x.val, x.2.1, rfl⟩
  let a (i : ι) := fun x : L.I => b i (r x.val) - b i 1
  have hgood (i) : L.Good (a i) := by
    intro g hg x
    change b i (r (g⁻¹ * x.val * g)) - b i 1 = b i (r x.val) - b i 1
    rw [map_mul, map_mul, map_inv]
    simpa using congrArg (fun t => t - b i 1) ((hb i).conj (r g)⁻¹ (r x.val) (hq' x))
  have hadd (i) (x y : L.I) : a i (x * y) = a i x + a i y := by
    unfold a
    rw [Subgroup.coe_mul, map_mul]
    linear_combination (hb i (r x.val) (r y.val) (hq' y)).1
  have hδ : (∀ g ∈ L.D, L.ω g = 1) → Saturation.CycloSplit F p v :=
    split_of_stabilizer v w hz
  let T := Set.range a
  have hT : T.Finite := Set.finite_range _
  have hresult := L.count_inertia _ hδ hT.toFinset (by
    intro χ hχ
    obtain ⟨i, rfl⟩ := hT.mem_toFinset.mp hχ
    exact hgood i) (by
    intro χ hχ
    obtain ⟨i, rfl⟩ := hT.mem_toFinset.mp hχ
    exact hadd i)
  let u := fun i => fun x : P.inertia Gal(E/F) => b i x - b i 1
  choose s hs using fun x : Set.range u => x.property
  let t : Set.range u → ↥hT.toFinset := fun x => ⟨a (s x), hT.mem_toFinset.mpr ⟨s x, rfl⟩⟩
  have ht : Function.Injective t := by
    intro x y hxy
    have e : a (s x) = a (s y) := congrArg Subtype.val hxy
    apply Subtype.ext
    rw [← hs x, ← hs y]
    funext g
    obtain ⟨j, hj, hj'⟩ := he.ge g.2
    change b (s x) g.val - b (s x) 1 = b (s y) g.val - b (s y) 1
    rw [← hj']
    exact detects r J (hz.autToPow F) hk (hb _) (hb _) (fun k h => congrFun e ⟨k, h⟩) j hj
  have h := Nat.card_le_card_of_injective t ht
  rw [Nat.card_eq_fintype_card (α := ↥hT.toFinset), Fintype.card_coe] at h
  exact h.trans hresult

end MathlibExt.NumberTheory.ShafarevichRelationRank.Local

end

/-! ## Inertial restrictions at a finite set of primes -/

section

open NumberField IsDedekindDomain

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

variable (E : Type) [Field E] [Algebra F E] [NumberField E]

/-- The set of automorphisms lying in some inertia subgroup at a nonzero finite prime of the
extension. -/
@[expose] public def InertialElements : Set Gal(E/F) :=
  {x | ∃ (P : Ideal (𝓞 E)), P.IsPrime ∧ P ≠ ⊥ ∧ x ∈ P.inertia Gal(E/F)}

/-- Restriction to the union of inertia subgroups, after subtracting the value at the identity. -/
@[expose] public def inertialValues (b : Gal(E/F) → ZMod p) : InertialElements F E → ZMod p :=
  fun x => b x.1 - b 1

variable {F E p}

omit [NumberField F] [NumberField E] in
/-- Adding an additive character unramified outside S preserves the property of being constant
with the identity value on every inertia subgroup outside S. -/
public theorem UnramifiedOutside.add_char {S : Finset (HeightOneSpectrum (𝓞 F))}
    {b : Gal(E/F) → ZMod p} (hb : UnramifiedOutside F p E S b) (χ : Additive Gal(E/F) →+ ZMod p)
    (hχ : UnramifiedOutside F p E S (fun x => χ (Additive.ofMul x))) :
    UnramifiedOutside F p E S (fun x => b x + χ (Additive.ofMul x)) := by
  intro v hv P hP x hx
  exact congrArg₂ (· + ·) (hb v hv P hP x hx) (hχ v hv P hP x hx)

variable (F p E)

open scoped Classical in
private noncomputable def localWeight (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  (if (p : 𝓞 F) ∈ v.asIdeal then v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ else 0) +
    (if Saturation.CycloSplit F p v then 1 else 0)

private theorem sum_localWeight_le (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, localWeight F p v ≤ weight F p S := by
  classical
  unfold localWeight weight
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  apply Nat.add_le_add_right
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : I.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let J := I.primesOver (𝓞 F)
  let : Fintype J := (IsDedekindDomain.primesOver_finite I (𝓞 F)).fintype
  let D := S.filter (fun v => (p : 𝓞 F) ∈ v.asIdeal)
  have hJ (v : D) : v.val.asIdeal ∈ J := by
    refine ⟨inferInstance, (Ideal.liesOver_span_iff v.val.isPrime.ne_top
      (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime))).mpr ?_⟩
    simpa using (Finset.mem_filter.mp v.property).2
  let f : D → J := fun v => ⟨v.val.asIdeal, hJ v⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (HeightOneSpectrum.ext (congrArg Subtype.val h))
  let g : J → ℕ := fun q => q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ
  calc
    _ = ∑ v : D, g (f v) := (Finset.sum_attach D
      (fun v => v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ)).symm
    _ = ∑ v ∈ Finset.univ.image f, g v := (Finset.sum_image hf.injOn).symm
    _ ≤ ∑ v : J, g v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Module.finrank ℤ (𝓞 F) := Ideal.sum_ramification_inertia_eq_finrank I (𝓞 F)
    _ = _ := RingOfIntegers.rank F

open scoped Pointwise

private theorem single_prime_count [IsGalois F E]
    (v : HeightOneSpectrum (𝓞 F)) (P : Ideal (𝓞 E)) (hP : P ∈ v.asIdeal.primesOver (𝓞 E))
    {Q : Type} [Group Q] (q : Gal(E/F) →* Q) (hq : P.inertia Gal(E/F) ≤ q.ker)
    {ι : Type} [Finite ι] (b : ι → Gal(E/F) → ZMod p) (hb : ∀ i, Translates q (b i)) :
    Nat.card (Set.range (fun i => fun x : P.inertia Gal(E/F) => b i x - b i 1)) ≤
      p ^ localWeight F p v := by
  classical
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure F) p
  let i := IsAlgClosed.lift (M := AlgebraicClosure F) (R := F) (S := E)
  let K := IntermediateField.adjoin F ({z} : Set (AlgebraicClosure F))
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral z)
  have : IsCyclotomicExtension {p} F K := hz.intermediateField_adjoin_isCyclotomicExtension F
  have : IsGalois F K := IsCyclotomicExtension.isGalois {p} F K
  have : IsGalois F i.fieldRange := IsGalois.of_algEquiv i.equivFieldRange
  have : FiniteDimensional F i.fieldRange :=
      LinearEquiv.finiteDimensional i.equivFieldRange.toLinearEquiv
  let L := i.fieldRange ⊔ K
  have : FiniteDimensional F L := by unfold L; infer_instance
  have : NumberField L := NumberField.of_module_finite F L
  have : IsGalois F L :=
      { to_isSeparable := inferInstance, to_normal := by unfold L; infer_instance }
  let j := (IntermediateField.inclusion (show i.fieldRange ≤ L from le_sup_left)).comp
    i.equivFieldRange.toAlgHom
  let : Algebra E L := j.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have : P.IsPrime := hP.1
  have : P.LiesOver v.asIdeal := hP.2
  have hne := Ideal.ne_bot_of_mem_primesOver v.ne_bot hP
  have : P.IsMaximal := hP.1.isMaximal hne
  obtain ⟨R, hR, hRP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let w : HeightOneSpectrum (𝓞 L) := ⟨R, hR.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot hne R⟩
  have : w.asIdeal.LiesOver P := hRP
  have : w.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans R P v.asIdeal
  let ζ : L := ⟨z, (show K ≤ L from le_sup_right) (IntermediateField.mem_adjoin_simple_self F z)⟩
  have hζ' : IsPrimitiveRoot ζ p := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap L (AlgebraicClosure F)) (ζ := ζ) hz
      (algebraMap L (AlgebraicClosure F)).injective
  have h := Local.bound_at_root v P w hζ' q hq b hb
  have he : localWeight F p v = Local.absoluteIndex p v * Local.absoluteDegree p v +
      if Saturation.CycloSplit F p v then 1 else 0 := by
    unfold localWeight Local.absoluteIndex Local.absoluteDegree
    split <;> simp
  rw [he]
  exact h

/-- Let p be prime, E/F a finite Galois extension of number fields and S a finite set of finite
primes of F. Suppose a homomorphism from Gal(E/F) kills inertia at every nonzero prime of E.
In a finite family of functions to ℤ/pℤ with the translation property for that homomorphism,
unramified outside S, the number of distinct normalized restrictions to inertial elements is at
most p raised to the weight of S. -/
public theorem local_count [IsGalois F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) {Q : Type} [Group Q] (q : Gal(E/F) →* Q)
    (hq : ∀ (P : Ideal (𝓞 E)) [P.IsPrime], P ≠ ⊥ → P.inertia Gal(E/F) ≤ q.ker)
    {ι : Type} [Finite ι] (b : ι → Gal(E/F) → ZMod p) (hb : ∀ i, Translates q (b i))
    (hS : ∀ i, UnramifiedOutside F p E S (b i)) :
    Nat.card (Set.range (fun i => inertialValues F p E (b i))) ≤ p ^ weight F p S := by
  classical
  have : IsGaloisGroup Gal(E/F) (𝓞 F) (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ F E
  have hex (v : S) : ∃ P, P ∈ v.val.asIdeal.primesOver (𝓞 E) := by
    obtain ⟨P, hP, h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 E) v.val.asIdeal (by
        intro x hx
        have hx' : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))
          ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
        exact hx' ▸ v.val.asIdeal.zero_mem)
    exact ⟨P, hP, ⟨h.symm⟩⟩
  choose P hP using hex
  have hk (v : S) : (P v).inertia Gal(E/F) ≤ q.ker :=
    have := (hP v).1
    hq _ (Ideal.ne_bot_of_mem_primesOver v.val.ne_bot (hP v))
  let w (v : S) (i : ι) (x : (P v).inertia Gal(E/F)) := b i x - b i 1
  let t (i : ι) := inertialValues F p E (b i)
  let u (i : ι) := fun v : S => Set.rangeFactorization (w v) i
  have hu {i j} (h : u i = u j) : t i = t j := by
    funext x
    obtain ⟨x, R, hR, hn, hx⟩ := x
    let v : HeightOneSpectrum (𝓞 F) := ⟨R.under (𝓞 F), inferInstance,
      fun e => hn (Ideal.eq_bot_of_under_eq_bot e)⟩
    have hRv : R ∈ v.asIdeal.primesOver (𝓞 E) := ⟨hR, ⟨rfl⟩⟩
    change b i x - b i 1 = b j x - b j 1
    by_cases hv : v ∈ S
    · let v' : S := ⟨v, hv⟩
      have : (P v').IsPrime := (hP v').1
      have : (P v').LiesOver v.asIdeal := (hP v').2
      have : R.LiesOver v.asIdeal := hRv.2
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (P v') R Gal(E/F)
      rw [← hg, Ideal.inertia_smul] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      change b i (g * y * g⁻¹) - b i 1 = b j (g * y * g⁻¹) - b j 1
      rw [(hb i).conj _ _ (hk v' hy), (hb j).conj _ _ (hk v' hy)]
      exact congrFun (congrArg Subtype.val (congrFun h v')) ⟨y, hy⟩
    · rw [hS i v hv R hRv x hx, hS j v hv R hRv x hx, sub_self, sub_self]
  choose r hr using fun x : Set.range t => x.property
  have hinj : Function.Injective (fun x => u (r x)) := fun x y h =>
    Subtype.ext ((hr x).symm.trans ((hu h).trans (hr y)))
  refine (Nat.card_le_card_of_injective _ hinj).trans ?_
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ v : S, p ^ localWeight F p v.val := Finset.prod_le_prod
      (fun v _ => single_prime_count F p E v (P v) (hP v) q (hk v) b hb)
    _ = p ^ ∑ v ∈ S, localWeight F p v := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (p ^ ·) (Finset.sum_attach S (localWeight F p))
    _ ≤ _ := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (sum_localWeight_le F p S)

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Bounding the index of norms for a cyclic group of prime order -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open Finset Saturation
open Polynomial (X X_sub_C_ne_zero aeval aeval_X)

variable {p : ℕ} [Fact p.Prime]

private lemma geom_identity (p : ℕ) [Fact p.Prime] :
    (X - 1 : Polynomial (ZMod p)) ^ (p - 1) = ∑ i ∈ range p, X ^ i := by
  have hc : (X - 1 : Polynomial (ZMod p)) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
  apply mul_right_cancel₀ hc
  rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos, geom_sum_mul,
    sub_pow_char, one_pow]

variable {U : Type} [CommGroup U]

private abbrev Powers (p : ℕ) (U : Type) [CommGroup U] := pPowers p (⊤ : Subgroup U)

private def diff (σ : U →* U) : U →* U := σ / MonoidHom.id _

private lemma diff_apply (σ : U →* U) (x : U) : diff σ x = σ x / x := rfl

private lemma eval_diff {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (σ : U →* U) (r : U → V) (hr : ∀ x y, r (x / y) = r x - r y)
    (φ : Module.End (ZMod p) V) (hφ : ∀ t, φ (r t) = r (σ t)) (x : U) :
    r ((diff σ)^[p-1] x) = ∑ i ∈ range p, r (σ^[i] x) := by
  have hpow (n : ℕ) : (φ ^ n) (r x) = r (σ^[n] x) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hφ, Function.iterate_succ_apply']
  have hd (n : ℕ) : ((φ - 1) ^ n) (r x) = r ((diff σ)^[n] x) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.sub_apply, one_apply_eq_self,
        hφ, Function.iterate_succ_apply', diff_apply, hr]
  have h := congrArg (aeval φ) (geom_identity p)
  simp only [map_pow, map_sub, aeval_X, map_one, map_sum] at h
  rw [← hd, h, LinearMap.sum_apply]
  simp only [hpow]

private lemma mod_pow_diff (p : ℕ) [Fact p.Prime] (σ : U →* U) (x : U) :
    (diff σ)^[p-1] x / (∏ i ∈ range p, σ^[i] x) ∈ Powers p U := by
  let W := Powers p U
  let π := QuotientGroup.mk' W
  let V := Additive (U ⧸ W)
  let : Module (ZMod p) V := AddCommGroup.zmodModule (n := p) (G := V) (by
    intro y
    obtain ⟨z, rfl⟩ := Additive.ofMul.surjective y
    rw [← ofMul_pow]
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← QuotientGroup.mk_pow]
    exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr ⟨a, Subgroup.mem_top _, rfl⟩))
  have he : W ≤ W.comap σ := by
    rintro _ ⟨t, _, rfl⟩
    exact ⟨σ t, Subgroup.mem_top _, (map_pow σ t p).symm⟩
  let φ : Module.End (ZMod p) V := AddMonoidHom.toZModLinearMap p
    (MonoidHom.toAdditive (QuotientGroup.map W W σ he))
  let r : U → V := fun t => Additive.ofMul (π t)
  have hr (s t : U) : r (s / t) = r s - r t := by unfold r; rw [map_div, ofMul_div]
  apply QuotientGroup.eq_iff_div_mem.mp
  apply Additive.ofMul.injective
  change r _ = r _
  rw [eval_diff σ r hr φ (fun _ => rfl) x]
  unfold r
  rw [map_prod, ofMul_prod]

private def step (d : U →* U) (D : Subgroup U) (k : ℕ) := (Subgroup.map d)^[k] D

private lemma step_mem {d : U →* U} {D : Subgroup U} (k : ℕ) {x : U} (hx : x ∈ step d D k) :
    ∃ u ∈ D, d^[k] u = x := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, rfl⟩
  | succ k ih =>
    rw [step, Function.iterate_succ_apply'] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := ih hy
    exact ⟨z, hz, Function.iterate_succ_apply' d k _⟩

private lemma step_index {d : U →* U} {D : Subgroup U} (h : D.map d ≤ D)
    (hf : (D.map d).relIndex D ≠ 0) (k : ℕ) :
    (step d D k).relIndex D ≠ 0 ∧ (step d D k).relIndex D ≤ (D.map d).relIndex D ^ k := by
  induction k with
  | zero => simp [step]
  | succ k ih =>
    have hl : step d D k ≤ D := by
      clear ih
      induction k with
      | zero => exact le_rfl
      | succ n hi =>
        rw [step, Function.iterate_succ_apply']
        exact (Subgroup.map_mono hi).trans h
    have hm : (step d D k).map d ≤ D.map d := Subgroup.map_mono hl
    have he : ((step d D k).map d).relIndex (D.map d) =
        (step d D k ⊔ d.ker).relIndex D := by
      rw [← Subgroup.relIndex_comap, Subgroup.comap_map_eq]
    have hne := (Subgroup.relIndex_eq_zero_of_le_left
      (show step d D k ≤ step d D k ⊔ d.ker from le_sup_left)).mt ih.1
    have he' : step d D (k+1) = (step d D k).map d := Function.iterate_succ_apply' _ k D
    rw [he', ← Subgroup.relIndex_mul_relIndex _ _ _ hm h, he, pow_succ]
    exact ⟨mul_ne_zero hne hf, Nat.mul_le_mul_right _
      ((Subgroup.relIndex_le_of_le_left le_sup_left ih.1).trans ih.2)⟩

private lemma step_le_powers (σ : U →* U) (D : Subgroup U)
    (hs : ∀ x ∈ D, σ x ∈ D) (hN : ∀ x ∈ D, (∏ i ∈ range p, σ^[i] x) = 1) :
    step (diff σ) D (p - 1) ≤ pPowers p D := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := step_mem _ ha
  let ρ : D →* D := (σ.comp D.subtype).codRestrict D (fun x => hs x.val x.2)
  let z : D := ⟨x, hx⟩
  obtain ⟨y, -, hy⟩ := mod_pow_diff p ρ z
  have h (k : ℕ) : D.subtype (ρ^[k] z) = σ^[k] x ∧
      D.subtype ((diff ρ)^[k] z) = (diff σ)^[k] x := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', diff_apply, map_div,
        show ∀ u, D.subtype (ρ u) = σ (D.subtype u) from fun _ => rfl, ih.1, ih.2, and_self]
  have e := congrArg D.subtype hy
  rw [powMonoidHom_apply, map_pow, map_div, map_prod, (h _).2] at e
  simp only [fun i => (h i).1, hN x hx, div_one] at e
  exact ⟨y.val, y.2, e⟩

private lemma pow_index_image (d : U →* U) (p : ℕ) :
    (pPowers p d.range).relIndex d.range * (Powers p U).relIndex d.ker = (Powers p U).index := by
  have he : pPowers p d.range = (Powers p U).map d := by
    change d.range.map _ = Subgroup.map d (Subgroup.map _ ⊤)
    rw [Subgroup.map_map, ← Subgroup.map_top d, Subgroup.map_map]
    congr 1
    ext u
    exact (map_pow d u p).symm
  rw [he, ← Subgroup.index_comap, Subgroup.comap_map_eq, mul_comm,
    ← Subgroup.relIndex_sup_left d.ker (Powers p U)]
  exact Subgroup.relIndex_mul_index le_sup_left

private lemma factor_p {A B C : Subgroup U} (h : A ≤ B) (h' : B ≤ C) (hf : A.relIndex C ≠ 0)
    {x : U} (hx : x ∈ B) (hp : x ^ p ∈ A) (hn : x ∉ A) :
    p * B.relIndex C ≤ A.relIndex C := by
  have he := Subgroup.relIndex_mul_relIndex _ _ _ h h'
  rw [← he] at hf ⊢
  refine Nat.mul_le_mul_right _ ?_
  let π := QuotientGroup.mk' A
  have ho : orderOf (π x) = p := orderOf_eq_prime (by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr hp)
    ((QuotientGroup.eq_one_iff _).not.mpr hn)
  have hle : Subgroup.zpowers (π x) ≤ B.map π := Subgroup.zpowers_le.mpr ⟨x, hx, rfl⟩
  have hc : A.relIndex B = Nat.card (B.map π) := by
    rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']
  have hpos : 0 < Nat.card (B.map π) := hc ▸ Nat.pos_of_ne_zero (left_ne_zero_of_mul hf)
  have : Finite (B.map π) := (Nat.card_pos_iff.mp hpos).2
  rw [hc, ← ho, ← Nat.card_zpowers]
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)

private lemma fixed_loss {V : Subgroup U} (hf : (pPowers p V).relIndex V ≠ 0)
    {x : U} (hx : x ^ p ∈ V) (hn : x ^ p ∉ pPowers p V) :
    p * (Powers p U).relIndex V ≤ (pPowers p V).relIndex V := by
  have h : pPowers p V ≤ Powers p U ⊓ V := le_inf (Subgroup.map_mono le_top) pow_le
  have he : (Powers p U ⊓ V).relIndex V = (Powers p U).relIndex V := by
    rw [← Subgroup.relIndex_inf_mul_relIndex, inf_idem, Subgroup.relIndex_self, mul_one]
  rw [← he]
  exact factor_p h inf_le_right hf ⟨⟨x, Subgroup.mem_top _, rfl⟩, hx⟩ ⟨_, hx, rfl⟩ hn

omit [Fact p.Prime] in
private lemma differential_index (N d : U →* U) (h : N.ker = d.range)
    (hpow : ∀ x ∈ d.ker, N x = x ^ p) :
    (d.range.map d).relIndex d.range = (pPowers p d.ker).relIndex N.range := by
  have he : pPowers p d.ker = d.ker.map N := by
    apply le_antisymm
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, hpow a ha⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, (hpow a ha).symm⟩
  rw [he, ← Subgroup.index_comap, ← Subgroup.index_comap, Subgroup.comap_map_eq,
    Subgroup.comap_map_eq, h, sup_comm]

private lemma numerical {s n a b c d k l : ℕ}
    (h₁ : a * b = c) (h₂ : d * k = l) (h₃ : a ≤ d ^ (p - 1))
    (h₄ : p * b ≤ l) (h₅ : p ^ (s * p) ≤ c * p ^ (n * (p - 1)))
    (h₆ : l ≤ p ^ s) : k < p ^ n := by
  have hp := (Fact.out : p.Prime).one_lt
  have hp' : 0 < p := by omega
  by_contra! h
  have e : p ^ (s * p) * p ≤ p ^ (s * p) := calc
    _ ≤ c * p ^ (n * (p - 1)) * p := Nat.mul_le_mul_right _ h₅
    _ = a * (p ^ n) ^ (p - 1) * (p * b) := by rw [← h₁, pow_mul]; ring
    _ ≤ d ^ (p - 1) * k ^ (p - 1) * l := Nat.mul_le_mul
      (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h _)) h₄
    _ = l ^ p := by rw [← mul_pow, h₂, ← pow_succ, Nat.sub_add_cancel hp']
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h₆ _
  exact (lt_mul_of_one_lt_right (pow_pos hp' _) hp).not_ge e

private lemma quotient_bound (σ N : U →* U) (s n : ℕ)
    (hN : ∀ x, N x = ∏ i ∈ range p, σ^[i] x) (hd : N.ker = (diff σ).range)
    (hinv : N.range ≤ (diff σ).ker) (hpow : ∀ x ∈ (diff σ).ker, N x = x ^ p)
    (hx : ∃ x : U, x ^ p ∈ (diff σ).ker ∧ x ^ p ∉ pPowers p (diff σ).ker)
    (hU : p ^ (s * p) ≤ (Powers p U).index * p ^ (n * (p - 1)))
    (hV : (pPowers p (diff σ).ker).relIndex (diff σ).ker = p ^ s) :
    N.range.relIndex (diff σ).ker ≠ 0 ∧ N.range.relIndex (diff σ).ker < p ^ n := by
  let d := diff σ
  let D := d.range
  have hle : pPowers p d.ker ≤ N.range := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hpow _ hu⟩
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ hle hinv
  have hf : (pPowers p d.ker).relIndex d.ker ≠ 0 := hV.trans_ne
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hf' := hmul.trans_ne hf
  have hD : D.map d ≤ D := Subgroup.map_le_range d D
  have hfd : (D.map d).relIndex D ≠ 0 := (differential_index N d hd hpow).trans_ne
    (left_ne_zero_of_mul hf')
  have hs (u) (hu : u ∈ D) : σ u ∈ D := by
    have h : d u ∈ D := ⟨u, rfl⟩
    simpa only [d, diff_apply, div_mul_cancel] using D.mul_mem h hu
  have htr (u) (hu : u ∈ D) : (∏ i ∈ range p, σ^[i] u) = 1 := by
    rw [← hN]
    exact MonoidHom.mem_ker.mp (hd.symm ▸ hu)
  have hstep := step_index hD hfd (p - 1)
  have hineq := (Subgroup.relIndex_le_of_le_left (step_le_powers σ D hs htr) hstep.1).trans hstep.2
  obtain ⟨x, hxp, hx'⟩ := hx
  refine ⟨right_ne_zero_of_mul hf', numerical (pow_index_image d p) hmul ?_
    (fixed_loss hf hxp hx') hU hV.le⟩
  rwa [differential_index N d hd hpow] at hineq

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Indices of power subgroups -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open Saturation

variable {U V : Type} [CommGroup U] [CommGroup V]

private noncomputable def slots (p : ℕ) (B : Subgroup U) := (pPowers p B).relIndex B

private lemma slots_top (p : ℕ) (U : Type) [CommGroup U] :
    slots p (⊤ : Subgroup U) = (Powers p U).index := Subgroup.relIndex_top_right _

private lemma map_powers (p : ℕ) (f : U →* V) (B : Subgroup U) :
    pPowers p (B.map f) = (pPowers p B).map f := by
  unfold pPowers
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext u
  exact (map_pow f u p).symm

private lemma slots_map (p : ℕ) (f : U →* V) (hf : Function.Injective f) (B : Subgroup U) :
    slots p (B.map f) = slots p B := by
  unfold slots
  rw [map_powers, Subgroup.relIndex_map_map_of_injective _ _ hf]

private lemma slots_range (p : ℕ) (f : U →* V) (hf : Function.Injective f) :
    slots p f.range = (Powers p U).index := by
  rw [← Subgroup.map_top f, slots_map p f hf, slots_top]

private lemma index_subgroup (p : ℕ) (H : Subgroup U) : (Powers p H).index = slots p H := by
  rw [← slots_range p H.subtype H.subtype_injective, H.range_subtype]

private lemma index_equiv (p : ℕ) (e : U ≃* V) : (Powers p U).index = (Powers p V).index := by
  rw [← slots_range p e.toMonoidHom e.injective, MonoidHom.range_eq_top.mpr e.surjective,
    slots_top]

private lemma finite_cyclic_index (p : ℕ) (U : Type) [CommGroup U] [IsCyclic U] [Finite U]
    (h : p ∣ Nat.card U) : (Powers p U).index = p := by
  let f := powMonoidHom (α := U) p
  have he := f.ker.index_mul_card
  rw [Subgroup.index_ker, IsCyclic.card_powMonoidHom_ker U p, Nat.gcd_eq_right h] at he
  unfold Powers pPowers
  rw [Subgroup.map_top]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.range))
  rw [mul_comm, Subgroup.index_mul_card, he]

variable (p : ℕ) [Fact p.Prime]

private lemma cyclic_index [IsMulTorsionFree U] [IsCyclic U] (B : Subgroup U) (hne : B ≠ ⊥) :
    slots p B = p := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := B)
  let g := z.val
  have hB : B = Subgroup.zpowers g := by
    refine le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.mpr z.2)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hz ⟨x, hx⟩)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hg : g ≠ 1 := fun h => hne (by rw [hB, h, Subgroup.zpowers_one_eq_bot])
  let π := QuotientGroup.mk' (pPowers p B)
  have hk : π.ker = pPowers p B := QuotientGroup.ker_mk' _
  have h0 : π g ≠ 1 := by
    intro h
    obtain ⟨u, hu, he⟩ := show g ∈ pPowers p B from hk ▸ MonoidHom.mem_ker.mpr h
    rw [hB] at hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [powMonoidHom_apply, ← zpow_natCast, ← zpow_mul] at he
    have e : g ^ (k * (p : ℤ) - 1) = 1 := by rw [zpow_sub, he, zpow_one, mul_inv_cancel]
    have e' := sub_eq_zero.mp ((IsMulTorsionFree.zpow_eq_one_iff.mp e).resolve_left hg)
    have hdiv : (p : ℤ) ∣ 1 := ⟨k, by rw [mul_comm, e']⟩
    have hn : p ∣ 1 := by exact_mod_cast hdiv
    exact (Fact.out : p.Prime).not_dvd_one hn
  have he : π g ^ p = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, hk]
    exact ⟨g, z.2, rfl⟩
  unfold slots
  rw [← hk, Subgroup.relIndex_ker, congrArg (Subgroup.map π) hB, MonoidHom.map_zpowers,
    Nat.card_zpowers]
  exact orderOf_eq_prime he h0

private lemma factor_slots [IsMulTorsionFree V] (B : Subgroup U) (f : U →* V) :
    slots p B = slots p (B ⊓ f.ker) * slots p (B.map f) := by
  let A := pPowers p B
  have h : A ≤ B := pow_le
  have he : pPowers p (B ⊓ f.ker) = A ⊓ (B ⊓ f.ker) := by
    refine le_antisymm (le_inf (Subgroup.map_mono inf_le_left) pow_le) ?_
    rintro _ ⟨⟨u, hu, rfl⟩, -, hv⟩
    change f (u ^ p) = 1 at hv
    rw [map_pow,
      pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero] at hv
    exact ⟨u, ⟨hu, hv⟩, rfl⟩
  have hi : (A ⊓ (B ⊓ f.ker)).relIndex (B ⊓ f.ker) = A.relIndex (B ⊓ f.ker) := by
    rw [← Subgroup.relIndex_inf_mul_relIndex, inf_idem, Subgroup.relIndex_self, mul_one]
  have hj : (A ⊔ f.ker).relIndex B = (A ⊔ (B ⊓ f.ker)).relIndex B := by
    have e : (A ⊔ f.ker) ⊓ B = A ⊔ (B ⊓ f.ker) := by
      refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_right _) (sup_le h inf_le_left))
      rintro x ⟨hx, hx'⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Subgroup.mem_sup.mp hx
      exact Subgroup.mem_sup.mpr ⟨u, hu, v, ⟨(B.mul_mem_cancel_left (h hu)).mp hx', hv⟩, rfl⟩
    rw [← e, ← Subgroup.relIndex_inf_mul_relIndex, inf_idem, Subgroup.relIndex_self, mul_one]
  unfold slots
  rw [he, hi, map_powers, ← Subgroup.relIndex_comap, Subgroup.comap_map_eq, hj,
    ← Subgroup.relIndex_sup_left (B ⊓ f.ker) A]
  exact (Subgroup.relIndex_mul_relIndex A (A ⊔ (B ⊓ f.ker)) B le_sup_left
    (sup_le h inf_le_left)).symm

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The index of p-th powers in a group of S-units -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Saturation

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
private lemma prod_index (U V : Type) [CommGroup U] [CommGroup V] :
    (Powers p (U × V)).index = (Powers p U).index * (Powers p V).index := by
  rw [← Subgroup.index_prod]
  congr 1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x,y⟩, -, rfl⟩
    exact ⟨⟨x, Subgroup.mem_top _, rfl⟩, ⟨y, Subgroup.mem_top _, rfl⟩⟩
  · rintro ⟨u,v⟩ ⟨⟨x, -, hx⟩, ⟨y, -, hy⟩⟩
    exact ⟨(x,y), Subgroup.mem_top _, Prod.ext hx hy⟩

private lemma free_index (I : Type) [Fintype I] :
    (Powers p (I → Multiplicative ℤ)).index = p ^ Fintype.card I := by
  let Z := Multiplicative ℤ
  have he : Powers p (I → Z) = Subgroup.pi Set.univ (fun _ : I => Powers p Z) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, -, rfl⟩ i _
      exact ⟨x i, Subgroup.mem_top _, rfl⟩
    · intro v hv
      choose x _ hx using fun i => (show ∃ x ∈ (⊤ : Subgroup Z), powMonoidHom p x = v i from
        hv i (Set.mem_univ _))
      exact ⟨x, Subgroup.mem_top _, funext hx⟩
  have hZ : (Powers p Z).index = p := by
    rw [← slots_top]
    exact cyclic_index p _ top_ne_bot
  rw [he, Subgroup.index_pi]
  simp [hZ]

variable (K : Type) [Field K] [NumberField K]

open NumberField.Units in
private lemma index_units {z : K} (hz : IsPrimitiveRoot z p) :
    (Powers p (𝓞 K)ˣ).index = p ^ Fintype.card (InfinitePlace K) := by
  let e := dirichletDecomp K
  let B := torsion K × (Fin (rank K) → Multiplicative ℤ)
  let f : B →* (𝓞 K)ˣ := {
    toFun := fun u => Additive.toMul (e (Additive.ofMul u.1, fun i => (u.2 i).toAdd))
    map_one' := e.map_zero
    map_mul' := fun a b => e.map_add (Additive.ofMul a.1, fun i => (a.2 i).toAdd)
      (Additive.ofMul b.1, fun i => (b.2 i).toAdd) }
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun u => ?_⟩
    · exact e.injective (show e (Additive.ofMul a.1, fun i => (a.2 i).toAdd) =
          e (Additive.ofMul b.1, fun i => (b.2 i).toAdd) from h)
    · obtain ⟨⟨x,y⟩, h⟩ := e.surjective (Additive.ofMul u)
      exact ⟨(x.toMul, fun i => Multiplicative.ofAdd (y i)), h⟩
  have hd : p ∣ Nat.card (torsion K) := dvd_torsionOrder_of_isPrimitiveRoot hz
  rw [← index_equiv p (MulEquiv.ofBijective f hf), prod_index, free_index,
    finite_cyclic_index p _ hd, Fintype.card_fin, ← pow_succ', rank,
    Nat.sub_add_cancel (Fintype.card_pos (α := InfinitePlace K))]

private abbrev Place (K : Type) [Field K] := HeightOneSpectrum (𝓞 K)

private noncomputable abbrev SU (S : Finset (Place K)) := (S : Set (Place K)).unit K

variable {K p}

private lemma mem_SU {S : Finset (Place K)} {x : Kˣ} :
    x ∈ SU K S ↔ ∀ v : Place K, v ∉ S → v.valuationOfNeZero x = 1 := by
  change (∀ v : Place K, v ∉ S → v.valuation K (x : K) = 1) ↔ _
  simp_rw [← WithZero.coe_inj (a := _) (b := (1 : Multiplicative ℤ)),
    HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]

private lemma su_mono {S T : Finset (Place K)} (h : S ⊆ T) : SU K S ≤ SU K T := by
  intro u hu
  exact mem_SU.mpr fun v hv => mem_SU.mp hu v (fun h' => hv (h h'))

private lemma empty_SU (K : Type) [Field K] [NumberField K] :
    SU K ∅ = (Units.map (algebraMap (𝓞 K) K).toMonoidHom).range := by
  let i := algebraMap (𝓞 K) K
  have hi := FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hu (u : Kˣ) (h : u ∈ SU K ∅) : ∃ x, i x = u.val :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one K u.val fun v =>
      (h v (Finset.notMem_empty _)).le
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨a, ha⟩ := hu x hx
    obtain ⟨b, hb⟩ := hu _ ((SU K ∅).inv_mem hx)
    have hab : a * b = 1 := by
      apply hi
      change i (a * b) = i 1
      rw [map_mul, ha, hb, map_one, Units.mul_inv]
    exact ⟨⟨a, b, hab, (mul_comm _ _).trans hab⟩, Units.ext ha⟩
  · rintro _ ⟨u, rfl⟩
    exact mem_SU.mpr fun v _ => v.valuation_of_unit_eq u

private lemma su_insert [DecidableEq (Place K)] (v : Place K) (S : Finset (Place K)) (hv : v ∉ S) :
    SU K (insert v S) ⊓ (v.valuationOfNeZero (K := K)).ker = SU K S := by
  refine le_antisymm (fun x hx => mem_SU.mpr (fun w hw => ?_))
    (le_inf (su_mono (Finset.subset_insert _ _)) (fun x hx => mem_SU.mp hx _ hv))
  by_cases h : w = v
  · subst w; exact hx.2
  exact mem_SU.mp hx.1 w (by simp [h, hw])

private lemma val_nontriv [DecidableEq (Place K)] (v : Place K) (S : Finset (Place K)) :
    (SU K (insert v S)).map v.valuationOfNeZero ≠ ⊥ := by
  obtain ⟨a, ha, h⟩ := exists_supported K v.asIdeal v.ne_bot
  let u : Kˣ := Units.mk0 a (fun e => ha (RingOfIntegers.ext e))
  have hu : u ∈ SU K (insert v S) := by
    refine mem_SU.mpr (fun w hw => (val_iff K w (u := u) (b := a) rfl).mpr (fun e => ?_))
    have he := (h _ w.isPrime).mp e
    exact hw (Finset.mem_insert.mpr (Or.inl (HeightOneSpectrum.ext he.symm)))
  intro h0
  have e : v.valuationOfNeZero u ∈ (⊥ : Subgroup (Multiplicative ℤ)) := h0 ▸
    (show v.valuationOfNeZero u ∈ (SU K (insert v S)).map v.valuationOfNeZero from ⟨u, hu, rfl⟩)
  exact (val_iff K v (u := u) (b := a) rfl).mp e ((h _ v.isPrime).mpr rfl)

private lemma su_slots {z : K} (hz : IsPrimitiveRoot z p) (S : Finset (Place K)) :
    slots p (SU K S) = p ^ (Fintype.card (InfinitePlace K) + S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [empty_SU, slots_range p _ (Units.map_injective
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)), index_units p K hz, Finset.card_empty, add_zero]
  | @insert v S hv ih =>
    rw [factor_slots p _ v.valuationOfNeZero, su_insert _ _ hv, ih,
      cyclic_index p _ (val_nontriv v S), Finset.card_insert_of_notMem hv, ← add_assoc, pow_succ]

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Finite sets of places outside which all divisors are principal -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open IsDedekindDomain NumberField
open scoped nonZeroDivisors Pointwise

variable {K : Type} [Field K] [NumberField K]

private lemma finite_support (x : Kˣ) : {v : Place K | v.valuationOfNeZero x ≠ 1}.Finite := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (𝓞 K) x.val
  have ha : a ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by rw [← h, map_zero, zero_div])
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ((Ideal.finite_factors (show Ideal.span {a} ≠ 0 by simpa)).union
    (Ideal.finite_factors (show Ideal.span {b} ≠ 0 by simpa))).subset ?_
  intro v hv
  by_contra h'
  simp only [Set.mem_union, Set.mem_ofPred, Ideal.dvd_span_singleton, not_or] at h'
  apply hv
  rw [← WithZero.coe_inj, v.valuationOfNeZero_eq, WithZero.coe_one, ← h, map_div₀,
    v.valuation_eq_one_iff_notMem.mpr h'.1, v.valuation_eq_one_iff_notMem.mpr h'.2, div_one]

private def Large (S : Finset (Place K)) : Prop :=
  ∀ v : Place K, v ∉ S → ∀ n : Multiplicative ℤ, ∃ a : Kˣ,
    v.valuationOfNeZero a = n ∧ ∀ w : Place K, w ∉ S → w ≠ v → w.valuationOfNeZero a = 1

private lemma Large.mono {S T : Finset (Place K)} (h : Large S) (hle : S ⊆ T) : Large T := by
  intro v hv n
  obtain ⟨a, ha, ha'⟩ := h v (fun e => hv (hle e)) n
  exact ⟨a, ha, fun w hw => ha' w (fun e => hw (hle e))⟩

private lemma generator (v : Place K) (J : Ideal (𝓞 K)) (hJ : J ≠ 0) (hv : ¬ v.asIdeal ∣ J)
    (a : 𝓞 K) (ha : a ≠ 0) (he : v.asIdeal * J = Ideal.span {a}) :
    ∃ u : Kˣ, v.valuationOfNeZero u = Multiplicative.ofAdd (-1) ∧
      ∀ w : Place K, ¬ w.asIdeal ∣ J → w ≠ v → w.valuationOfNeZero u = 1 := by
  let u : Kˣ := Units.mk0 a (fun e => ha (RingOfIntegers.ext e))
  refine ⟨u, ?_, fun w hw hne => ?_⟩
  · rw [← WithZero.coe_inj, v.valuationOfNeZero_eq]
    change v.valuation K (algebraMap (𝓞 K) K a) = WithZero.exp (-1)
    rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha, ← he,
      multiplicity_mul v.prime (FiniteMultiplicity.of_prime_left v.prime
        (mul_ne_zero v.ne_bot hJ)), multiplicity_eq_zero_of_not_dvd hv,
      multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.ne_bot), add_zero,
      Nat.cast_one]
  · apply (Saturation.val_iff K w (u := u) (b := a) rfl).mpr
    rw [← Ideal.dvd_span_singleton, ← he]
    intro h
    have hd := (w.prime.dvd_or_dvd h).resolve_right hw
    exact hne (HeightOneSpectrum.ext ((v.isPrime.isMaximal v.ne_bot).eq_of_le w.isPrime.ne_top
      (Ideal.dvd_iff_le.mp hd)).symm)

private lemma exists_large (K : Type) [Field K] [NumberField K] : ∃ S : Finset
    (Place K), Large S := by
  classical
  choose J hJ using (ClassGroup.mk0_surjective (R := 𝓞 K))
  have hn (c) : (J c).val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (J c).2
  let T := ⋃ c, {v : Place K | v.asIdeal ∣ (J c).val}
  have hT : T.Finite := Set.finite_iUnion (fun c => Ideal.finite_factors (hn c))
  have h (v : Place K) (hv : v ∉ hT.toFinset) (c) : ¬ v.asIdeal ∣ (J c).val :=
    fun e => hv (hT.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨c, e⟩))
  refine ⟨hT.toFinset, fun v hv n => ?_⟩
  let I : (Ideal (𝓞 K))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  let c := (ClassGroup.mk0 I)⁻¹
  have e : ClassGroup.mk0 I = (ClassGroup.mk0 (J c))⁻¹ := by rw [hJ, show c = _ from rfl, inv_inv]
  obtain ⟨a, ha, he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp e
  obtain ⟨u, hu, hu'⟩ := generator v _ (hn c) (h v hv c) _ ha he
  refine ⟨u ^ (-n.toAdd), ?_, fun w hw hwv => ?_⟩
  · rw [map_zpow, hu]
    apply Multiplicative.toAdd.injective
    simp
  · rw [map_zpow, hu' w (h w hw c) hwv, one_zpow]

private lemma Large.represent {S : Finset (Place K)} (h : Large S) (T : Finset (Place K))
    (f : Place K → Multiplicative ℤ) (hf : ∀ v ∉ T, f v = 1) :
    ∃ a : Kˣ, ∀ v : Place K, v ∉ S → v.valuationOfNeZero a = f v := by
  classical
  have h' (v : Place K) : ∃ a : Kˣ, ∀ w : Place K, w ∉ S →
      w.valuationOfNeZero a = if v = w then f v else 1 := by
    by_cases hv : v ∈ S
    · exact ⟨1, fun w hw => by simp [show v ≠ w by rintro rfl; contradiction]⟩
    obtain ⟨a, ha, ha'⟩ := h v hv (f v)
    refine ⟨a, fun w hw => ?_⟩
    split_ifs with e
    · subst w; exact ha
    · exact ha' w hw (Ne.symm e)
  choose a ha using h'
  refine ⟨∏ v ∈ T, a v, fun w hw => ?_⟩
  rw [map_prod]
  simp_rw [fun v => ha v w hw]
  rw [Finset.prod_ite_eq']
  split_ifs with hwt
  · rfl
  · exact (hf _ hwt).symm

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The finite places above a given set -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] (L : Type) [Field L]
  [Algebra K L]

private lemma exists_aboveAt (v : Place K) : ∃ w : Place L, w.under (𝓞 K) = v := by
  obtain ⟨P, hP, hp⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
    HeightOneSpectrum.ext hp.over.symm⟩

private noncomputable def aboveAt (v : Place K) : Place L := (exists_aboveAt L v).choose

private lemma under_aboveAt (v : Place K) : (aboveAt L v).under (𝓞 K) = v :=
  (exists_aboveAt L v).choose_spec

private lemma over_lies (v : Place K) : (aboveAt L v).asIdeal.LiesOver v.asIdeal :=
  ⟨congrArg HeightOneSpectrum.asIdeal (under_aboveAt L v).symm⟩

variable {L}

omit [NumberField K] in
private lemma under_lies (v : Place K) (w : Place L) (h : w.under (𝓞 K) = v) :
    w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal h.symm⟩

omit [NumberField K] in
private lemma under_smul (g : Gal(L/K)) (w : Place L) :
    (g • w.asIdeal).under (𝓞 K) = w.asIdeal.under (𝓞 K) := by
  ext t
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under]
  have e : g⁻¹ • algebraMap (𝓞 K) (𝓞 L) t = algebraMap (𝓞 K) (𝓞 L) t :=
    RingOfIntegers.ext (g⁻¹.commutes t)
  rw [e]

private noncomputable def move (g : Gal(L/K)) (w : Place L) : Place L :=
  ⟨g • w.asIdeal, Ideal.IsPrime.smul g, by
    have : (g • w.asIdeal).LiesOver (w.under (𝓞 K)).asIdeal := ⟨(under_smul g w).symm⟩
    exact Ideal.ne_bot_of_liesOver_of_ne_bot (w.under (𝓞 K)).ne_bot _⟩

omit [NumberField K] in
private lemma under_move (g : Gal(L/K)) (w : Place L) : (move g w).under (𝓞 K) = w.under (𝓞 K) :=
  HeightOneSpectrum.ext (under_smul g w)

variable (L) [NumberField L] [IsGalois K L]

open Classical in
private noncomputable def fibre (v : Place K) :=
  Finset.univ.image (fun g : Gal(L/K) => move g (aboveAt L v))

private lemma mem_fibre (v : Place K) (w : Place L) : w ∈ fibre L v ↔ w.under (𝓞 K) = v := by
  classical
  have := over_lies L v
  constructor
  · intro h
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp h
    rw [under_move, under_aboveAt]
  · intro h
    have := under_lies v w h
    obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (aboveAt L v).asIdeal
      w.asIdeal Gal(L/K)
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, HeightOneSpectrum.ext hg⟩

open Classical in
private noncomputable def above (S : Finset (Place K)) : Finset (Place L) := S.biUnion (fibre L)

private lemma mem_above (S : Finset (Place K)) (w : Place L) :
    w ∈ above L S ↔ w.under (𝓞 K) ∈ S := by
  simp [above, mem_fibre]

private def Split (v : Place K) : Prop :=
  ∀ g : Gal(L/K), g • (aboveAt L v).asIdeal = (aboveAt L v).asIdeal → g = 1

open Classical in
private noncomputable def bad (S : Finset (Place K)) := S.filter (fun v => ¬Split L v)

omit [IsGalois K L] in
open Classical in
private lemma split_card (v : Place K) (h : Split L v) : (fibre L v).card = Nat.card Gal(L/K) := by
  unfold fibre
  rw [Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
  intro g k he
  have e : g • (aboveAt L v).asIdeal = k • (aboveAt L v).asIdeal :=
    congrArg HeightOneSpectrum.asIdeal he
  exact (inv_mul_eq_one.mp (h (k⁻¹ * g) (by rw [mul_smul, e, inv_smul_smul]))).symm

open Classical in
private lemma above_lower (S : Finset (Place K)) :
    S.card * Nat.card Gal(L/K) ≤ (above L S).card + (bad L S).card * (Nat.card Gal(L/K) - 1) := by
  have hd : (↑S : Set (Place K)).PairwiseDisjoint (fibre L) := by
    intro v _ u _ hne
    exact Finset.disjoint_left.mpr (fun w hw hw' => hne
      (((mem_fibre L v w).mp hw).symm.trans ((mem_fibre L u w).mp hw')))
  let p := Nat.card Gal(L/K)
  change S.card * p ≤ (S.biUnion (fibre L)).card + (bad L S).card * (p - 1)
  rw [Finset.card_biUnion hd, ← smul_eq_mul, ← Finset.sum_const, bad, ← smul_eq_mul,
    ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun v _ => ?_)
  by_cases h : Split L v
  · rw [split_card L v h, ite_eq_right (not_not.mpr h), add_zero]
  · have hc : 0 < (fibre L v).card := Finset.card_pos.mpr
      ⟨aboveAt L v, (mem_fibre L v _).mpr (under_aboveAt L v)⟩
    rw [ite_eq_left h]; omega

omit [IsGalois K L] [NumberField L] in
private lemma fixed_of_not_split {p : ℕ} [Fact p.Prime] (hp : Nat.card Gal(L/K) = p)
    (v : Place K) (h : ¬Split L v) (g : Gal(L/K)) :
    g • (aboveAt L v).asIdeal = (aboveAt L v).asIdeal := by
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hp.symm ▸ (Fact.out : p.Prime)⟩
  let D := MulAction.stabilizer Gal(L/K) (aboveAt L v).asIdeal
  rcases D.eq_bot_or_eq_top_of_prime_card with he | he
  · exact False.elim (h fun x hx => Subgroup.mem_bot.mp (he ▸ (show x ∈ D from hx)))
  · exact show g ∈ D from he.symm ▸ Subgroup.mem_top g

private lemma stable_above (S : Finset (Place K)) (g : Gal(L/K)) (x : Lˣ) (hx : x ∈ SU L
    (above L S)) :
    g • x ∈ SU L (above L S) := by
  refine mem_SU.mpr (fun w hw => ?_)
  have e : g • (move g⁻¹ w).asIdeal = w.asIdeal := smul_inv_smul g _
  rw [valuation_transport _ _ _ e]
  exact mem_SU.mp hx _ (fun h => hw ((mem_above L S _).mpr (by
    rw [mem_above, under_move] at h; exact h)))

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Descent of divisors and Hilbert 90 for S-units -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]

private noncomputable def inc (K L : Type) [Field K] [Field L] [Algebra K L] : Kˣ →* Lˣ :=
  Units.map (algebraMap K L).toMonoidHom

omit [NumberField K] [NumberField L] in
private lemma inc_inj : Function.Injective (inc K L) := Units.map_injective
    (algebraMap K L).injective

omit [NumberField K] [NumberField L] in
private lemma inc_fixed (g : Gal(L/K)) (x : Kˣ) : g • inc K L x = inc K L x := Units.ext
    (g.commutes x)

private lemma val_inc (v : Place K) (w : Place L) (h : w.under (𝓞 K) = v) (x : Kˣ) :
    w.valuationOfNeZero (inc K L x) = v.valuationOfNeZero x ^ w.asIdeal.ramificationIdx (𝓞 K) := by
  have := under_lies v w h
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_pow,
    HeightOneSpectrum.valuationOfNeZero_eq]
  exact (HeightOneSpectrum.valuation_liesOver L v w x.val).symm

variable [IsGalois K L]

private lemma descends (x : Lˣ) (hx : ∀ g : Gal(L/K), g • x = x) : ∃ u : Kˣ, inc K L u = x := by
  have h : x.val ∈ (⊥ : IntermediateField K L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    exact fun g => congrArg Units.val (hx g)
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp h
  have hz' : z ≠ 0 := fun e => x.ne_zero (by rw [← hz, e, map_zero])
  exact ⟨Units.mk0 z hz', Units.ext hz⟩

private lemma mem_above_iff {S : Finset (Place K)} {x : Kˣ} :
    inc K L x ∈ SU L (above L S) ↔ x ∈ SU K S := by
  constructor
  · intro h
    refine mem_SU.mpr fun v hv => ?_
    have := over_lies L v
    have he := mem_SU.mp h (aboveAt L v) (by rw [mem_above, under_aboveAt]; exact hv)
    rw [val_inc L v _ (under_aboveAt L v)] at he
    exact (pow_eq_one_iff_left (Ideal.ramificationIdx_pos_of_isDedekindDomain'
      (aboveAt L v).asIdeal v.ne_bot).ne').mp he
  · intro h
    refine mem_SU.mpr fun w hw => ?_
    rw [mem_above] at hw
    rw [val_inc L (w.under (𝓞 K)) w rfl, mem_SU.mp h _ hw, one_pow]

private def Outside (S : Finset (Place K)) : Prop :=
  ∀ w : Place L, w.under (𝓞 K) ∉ S → w.asIdeal.ramificationIdx (𝓞 K) = 1

variable {L} {S : Finset (Place K)}

private lemma Outside.correct (hu : Outside L S) (h : Large S) (y : Lˣ)
    (hy : ∀ g : Gal(L/K), (g • y) / y ∈ SU L (above L S)) :
    ∃ a : Kˣ, y / inc K L a ∈ SU L (above L S) := by
  classical
  let T := (finite_support y).toFinset.image (HeightOneSpectrum.under (𝓞 K))
  let f := fun v : Place K => (aboveAt L v).valuationOfNeZero y
  have hf (v : Place K) (hv : v ∉ T) : f v = 1 := by
    by_contra hn
    exact hv (Finset.mem_image.mpr ⟨aboveAt L v, (finite_support y).mem_toFinset.mpr hn,
      under_aboveAt L v⟩)
  obtain ⟨a, ha⟩ := h.represent T f hf
  refine ⟨a, mem_SU.mpr fun w hw => ?_⟩
  let v := w.under (𝓞 K)
  have hv := (mem_above L S w).not.mp hw
  have := over_lies L v
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (aboveAt L v).asIdeal
    w.asIdeal Gal(L/K)
  have e := mem_SU.mp (hy g) w hw
  rw [map_div, valuation_transport _ _ g hg, div_eq_one] at e
  rw [map_div, val_inc L v w rfl, hu w hv, pow_one, ha v hv, div_eq_one]
  exact e.symm

private lemma translates_su {g : Gal(L/K)} (hg : ∀ x, x ∈ Subgroup.zpowers g) {y : Lˣ}
    (hy : (g • y) / y ∈ SU L (above L S)) (k : Gal(L/K)) :
    (k • y) / y ∈ SU L (above L S) := by
  let U := SU L (above L S)
  let D : Subgroup Gal(L/K) := {
    carrier := {a | (a • y) / y ∈ U}
    one_mem' := by
      change (1 : Gal(L/K)) • y / y ∈ U
      rw [one_smul, div_self']
      exact U.one_mem
    mul_mem' := by
      intro a b ha hb
      change a • y / y ∈ U at ha
      change b • y / y ∈ U at hb
      have e := U.mul_mem (stable_above L S a _ hb) ha
      rw [smul_div', div_mul_div_cancel, ← mul_smul] at e
      exact e
    inv_mem' := by
      intro a ha
      change a • y / y ∈ U at ha
      have e := U.inv_mem (stable_above L S a⁻¹ _ ha)
      rw [smul_div', inv_smul_smul, inv_div] at e
      exact e }
  exact (show Subgroup.zpowers g ≤ D from Subgroup.zpowers_le.mpr hy) (hg k)

private lemma su_hilbert90 [IsCyclic Gal(L/K)] (hu : Outside L S) (h : Large S)
    {g : Gal(L/K)} (hg : ∀ x, x ∈ Subgroup.zpowers g) (x : Lˣ) (hx : x ∈ SU L (above L S))
    (hN : (∏ k : Gal(L/K), k • x) = 1) :
    ∃ u ∈ SU L (above L S), (g • u) / u = x := by
  have hn : Algebra.norm K x.val = 1 := by
    apply (algebraMap K L).injective
    rw [Algebra.norm_eq_prod_automorphisms, map_one]
    have e := congrArg Units.val hN
    rw [Units.coe_prod] at e
    exact e
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hg hn
  have he : g • y⁻¹ / y⁻¹ = x := by
    rw [smul_inv', inv_div_inv]
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact hy
  obtain ⟨a, ha⟩ := hu.correct h y⁻¹ (translates_su hg (by rw [he]; exact hx))
  exact ⟨_, ha, by rw [smul_div', inc_fixed, div_div_div_cancel_right, he]⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The first norm inequality for cyclic Kummer extensions -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Saturation

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {p : ℕ} [Fact p.Prime]

private lemma twice_infinite (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p) :
    Fintype.card (InfinitePlace K) * 2 = Module.finrank ℚ K := by
  have : IsTotallyComplex K := by
    constructor
    intro w
    apply InfinitePlace.not_isReal_iff_isComplex.mp
    intro hw
    let f := InfinitePlace.embedding_of_isReal hw
    apply hz.ne_one (Fact.out : p.Prime).one_lt
    exact f.injective (ho.pow_injective (by
      change f z ^ p = f 1 ^ p
      rw [← map_pow, hz.pow_eq_one, map_one, one_pow]))
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    ← InfinitePlace.card_add_two_mul_card_eq_rank, IsTotallyComplex.nrRealPlaces_eq_zero,
    zero_add, zero_add, Nat.mul_comm]

private lemma slots_up (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p) (hp : Nat.card Gal(L/K) = p)
    (S : Finset (Place K)) :
    p ^ ((Fintype.card (InfinitePlace K) + S.card) * p) ≤
      (Powers p (SU L (above L S))).index * p ^ ((bad L S).card * (p - 1)) := by
  have hz' := hz.map_of_injective (algebraMap K L).injective
  have hinf : Fintype.card (InfinitePlace K) * p = Fintype.card (InfinitePlace L) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
    rw [mul_right_comm, twice_infinite ho hz, twice_infinite ho hz', ← hp,
      IsGalois.card_aut_eq_finrank, Module.finrank_mul_finrank]
  rw [index_subgroup, su_slots hz', ← pow_add, add_mul, hinf, add_assoc]
  have h := above_lower L S
  rw [hp] at h
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.add_le_add_left h _)

variable (S : Finset (Place K)) (g : Gal(L/K))

private noncomputable def turn : SU L (above L S) →* SU L (above L S) where
  toFun u := ⟨g • u.val, stable_above L S g _ u.2⟩
  map_one' := Subtype.ext (smul_one _)
  map_mul' _ _ := Subtype.ext (smul_mul' _ _ _)

private noncomputable def injSU (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    SU K S →* SU L (above L S) where
  toFun u := ⟨inc K L u.val, (mem_above_iff L).mpr u.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

private lemma injSU_inj : Function.Injective (injSU S L) := fun _ _ h =>
  Subtype.ext (inc_inj L (congrArg Subtype.val h))

private noncomputable def normSU (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    SU L (above L S) →* SU L (above L S) := ∏ k : Gal(L/K), turn S k

private lemma normSU_val (x : SU L (above L S)) :
    (normSU S L x).val = ∏ k : Gal(L/K), k • x.val := by
  change (SU L (above L S)).subtype (normSU S L x) = _
  rw [normSU, MonoidHom.finsetProd_apply, map_prod]
  rfl

private lemma normSU_fixed (x : SU L (above L S)) : g • (normSU S L x).val =
    (normSU S L x).val := by
  rw [normSU_val]
  change MulDistribMulAction.toMonoidHom Lˣ g _ = _
  rw [map_prod]
  exact (Fintype.prod_congr _ (fun k => (g * k) • x.val) (fun k => (mul_smul g k _).symm)).trans
    (Equiv.prod_comp (Equiv.mulLeft g) (fun k => k • x.val))

variable {S g}

private lemma fixed_iff (hg : ∀ k, k ∈ Subgroup.zpowers g) (x : SU L (above L S)) :
    x ∈ (diff (turn S g)).ker ↔ ∀ k : Gal(L/K), k • x.val = x.val := by
  rw [MonoidHom.mem_ker, diff_apply, div_eq_one]
  constructor
  · intro h k
    have e : g ∈ MulAction.stabilizer Gal(L/K) x.val := congrArg Subtype.val h
    exact (Subgroup.zpowers_le.mpr e) (hg k)
  · exact fun h => Subtype.ext (h g)

private lemma fixed_eq (hg : ∀ k, k ∈ Subgroup.zpowers g) (S : Finset (Place K)) :
    (diff (turn S g)).ker = (injSU S L).range := by
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨y, hy⟩ := descends L x.val ((fixed_iff hg x).mp hx)
    have hy' : y ∈ SU K S := (mem_above_iff L).mp (hy.symm ▸ x.property)
    exact ⟨⟨y, hy'⟩, Subtype.ext hy⟩
  · rintro _ ⟨y, rfl⟩
    exact (fixed_iff hg _).mpr (fun k => inc_fixed L k _)

private lemma kernel_eq [IsCyclic Gal(L/K)] (hg : ∀ k, k ∈ Subgroup.zpowers g)
    (h : Large S) (hu : Outside L S) : (normSU S L).ker = (diff (turn S g)).range := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have e := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    rw [normSU_val] at e
    obtain ⟨u, hu', he⟩ := su_hilbert90 hu h hg _ x.2 e
    exact ⟨⟨u, hu'⟩, Subtype.ext he⟩
  · rintro _ ⟨y, rfl⟩
    rw [MonoidHom.mem_ker, diff_apply, map_div, div_eq_one]
    apply Subtype.ext
    rw [normSU_val, normSU_val]
    change (∏ k : Gal(L/K), k • (g • y.val)) = _
    simp_rw [← mul_smul]
    exact Equiv.prod_comp (Equiv.mulRight g) (fun k => k • y.val)

omit [Fact p.Prime] in
private lemma normSU_cycle (hp : Nat.card Gal(L/K) = p) (hg : ∀ k, k ∈ Subgroup.zpowers g)
    (x : SU L (above L S)) : normSU S L x = ∏ i ∈ Finset.range p, (turn S g)^[i] x := by
  have e (i : ℕ) : ((turn S g)^[i] x).val = (g ^ i) • x.val := by
    induction i with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih]; rfl
  apply Subtype.ext
  rw [normSU_val]
  change _ = (SU L (above L S)).subtype (∏ i ∈ Finset.range p, (turn S g)^[i] x)
  rw [map_prod]
  simp_rw [Subgroup.coe_subtype, e]
  rw [← hp, ← orderOf_eq_card_of_forall_mem_zpowers hg]
  exact (prod_over_powers hg (fun k => k • x.val)).symm

omit [Fact p.Prime] in
private lemma normSU_pow (hp : Nat.card Gal(L/K) = p) (hg : ∀ k, k ∈ Subgroup.zpowers g)
    (x : SU L (above L S)) (hx : x ∈ (diff (turn S g)).ker) : normSU S L x = x ^ p := by
  apply Subtype.ext
  rw [normSU_val, Subgroup.coe_pow]
  have he := (fixed_iff hg _).mp hx
  simp only [he, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hp]

private lemma extra_class {z : K} (hz : IsPrimitiveRoot z p) (hp : Nat.card Gal(L/K) = p)
    (hg : ∀ k, k ∈ Subgroup.zpowers g) (h : Large S) (hu : Outside L S) :
    ∃ x : SU L (above L S), x ^ p ∈ (diff (turn S g)).ker ∧
      x ^ p ∉ pPowers p (diff (turn S g)).ker := by
  let U := SU L (above L S)
  let d := diff (turn S g)
  let ζ := inc K L (Units.mk0 z (hz.ne_zero (Fact.out : p.Prime).ne_zero))
  have hz' : IsPrimitiveRoot (ζ : L) p := hz.map_of_injective (algebraMap K L).injective
  have hζ : ζ ^ p = 1 := Units.ext hz'.pow_eq_one
  have hmem : ζ ∈ U := by
    refine mem_SU.mpr (fun v _ => (pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).mp ?_)
    rw [← map_pow, hζ, map_one]
  let t : U := ⟨ζ, hmem⟩
  have ht : t ∈ d.ker := (fixed_iff hg _).mpr (fun k => inc_fixed L k _)
  have he : t ^ p = 1 := Subtype.ext hζ
  have ht' : t ∈ (normSU S L).ker := (normSU_pow hp hg t ht).trans he
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card hp
  rw [kernel_eq hg h hu] at ht'
  obtain ⟨x, hx⟩ := ht'
  have e : d x = t := hx
  refine ⟨x, ?_, ?_⟩
  · change d (x ^ p) = 1
    rw [map_pow, e, he]
  · rintro ⟨y, hy, hy'⟩
    change y ^ p = x ^ p at hy'
    have e' : (x / y) ^ p = 1 := by rw [div_pow, hy', div_self']
    obtain ⟨j, -, hj⟩ := hz'.eq_pow_of_pow_eq_one (ξ := ((x / y).val : L))
      (congrArg (fun a : U => (a.val : L)) e')
    have hj' : t ^ j = x / y := Subtype.ext (Units.ext hj)
    have hxy : x / y ∈ d.ker := hj' ▸ d.ker.pow_mem ht j
    change d (x / y) = 1 at hxy
    rw [map_div, e, show d y = 1 from hy, div_one] at hxy
    exact hz'.ne_one (Fact.out : p.Prime).one_lt (congrArg (fun a : U => (a.val : L)) hxy)

private noncomputable def norms (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (S : Finset (Place K)) : Subgroup (SU K S) := (normSU S L).range.comap (injSU S L)

private lemma mem_norms {x : SU K S} : x ∈ norms L S ↔
    ∃ y ∈ SU L (above L S), (∏ k : Gal(L/K), k • y) = inc K L x.val := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.val, y.2, (normSU_val S y).symm.trans (congrArg Subtype.val hy)⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨⟨y, hy⟩, Subtype.ext ((normSU_val S _).trans e)⟩

private lemma norm_index (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p) (hp
    : Nat.card Gal(L/K) = p)
    (h : Large S) (hu : Outside L S) :
    (norms L S).index ≠ 0 ∧ (norms L S).index < p ^ (bad L S).card := by
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  rw [norms, Subgroup.index_comap, ← fixed_eq hg]
  apply quotient_bound (turn S g) (normSU S L) (Fintype.card (InfinitePlace K) + S.card) _
    (normSU_cycle hp hg) (kernel_eq hg h hu) _ (normSU_pow hp hg) (extra_class hz hp hg h hu)
    (slots_up ho hz hp S)
  · change slots p (diff (turn S g)).ker = _
    rw [fixed_eq hg, slots_range p _ (injSU_inj S), index_subgroup, su_slots hz]
  · rintro _ ⟨y, rfl⟩
    exact (fixed_iff hg _).mpr fun k => normSU_fixed S k y

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Degree-one primes not splitting in a given Galois extension -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain FrobeniusDensity Filter Topology
open scoped Pointwise

private theorem missing_double (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    (T : Finset ℕ) : ∃ ℓ ∉ T, degOneCount L ℓ < 2 * degOneCount K ℓ := by
  by_contra! h
  obtain ⟨a, -, ha⟩ := (degOneSum_add_log_isBigO K T).exists_pos
  obtain ⟨b, -, hb⟩ := (degOneSum_add_log_isBigO L T).exists_pos
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s := self_mem_nhdsWithin
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev.mono fun s hs => sub_pos.mpr hs⟩
    have h₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_self] using h₀.sub_const 1
  have ht' := (Real.tendsto_log_nhdsGT_zero.comp ht).eventually (eventually_lt_atBot (-2*a-b))
  obtain ⟨s, hs, h₁, h₂, h₃⟩ := (hev.and (ha.bound.and (hb.bound.and ht'))).exists
  simp only [Real.norm_eq_abs, abs_one, mul_one, abs_le, Function.comp_apply] at h₁ h₂ h₃
  have e := Summable.tsum_le_tsum (f := fun ℓ : ℕ => (2 : ℝ) *
      ((if ℓ ∈ T then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)))
    (fun ℓ => ?_) ((summable_degOne_term K T hs).mul_left 2) (summable_degOne_term L T hs)
  · rw [tsum_mul_left] at e
    linarith only [e, h₁.1, h₂.2, h₃]
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    split_ifs with hℓ
    · rw [mul_zero]
    · exact_mod_cast h ℓ hℓ

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma decomp_card (v : Place K) (w : Place L) (h : w.under (𝓞 K) = v) :
    Nat.card (MulAction.stabilizer Gal(L/K) w.asIdeal) =
      w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) := by
  have := under_lies v w h
  rw [Ideal.card_stabilizer_eq v.asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K)]

private lemma split_degree (v : Place K) (hs : Split L v) (w : Place L) (hw : w.under (𝓞 K) = v) :
    w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have hD : MulAction.stabilizer Gal(L/K) (aboveAt L v).asIdeal = ⊥ :=
    bot_unique (fun g hg => Subgroup.mem_bot.mpr (hs g hg))
  have hc := decomp_card v _ (under_aboveAt L v)
  rw [hD, Subgroup.card_bot] at hc
  have := over_lies L v
  have := under_lies v w hw
  rw [← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ (aboveAt L v).asIdeal Gal(L/K)]
  exact Nat.eq_one_of_dvd_one ((dvd_mul_left _ _).trans hc.symm.dvd)

private lemma splits_of_degree (v : Place K) (w : Place L) (hw : w.under (𝓞 K) = v)
    (he : w.asIdeal.ramificationIdx (𝓞 K) = 1) (hf : w.asIdeal.inertiaDeg (𝓞 K) = 1) :
    Split L v := by
  have := over_lies L v
  have := under_lies v w hw
  have hc := Ideal.card_stabilizer_eq (G := Gal(L/K)) v.asIdeal (aboveAt L v).asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(L/K),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K), he, hf, one_mul] at hc
  intro g hg
  exact Subgroup.mem_bot.mp ((Subgroup.card_eq_one.mp hc) ▸
    (show g ∈ MulAction.stabilizer Gal(L/K) (aboveAt L v).asIdeal from hg))

private def Deg (K : Type) [Field K] (ℓ : ℕ) : Set (Ideal (𝓞 K)) :=
  {q | q ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K) ∧ Nat.card ((𝓞 K) ⧸ q) = ℓ}

private lemma rat_ne {ℓ : ℕ} (hℓ : ℓ.Prime) : ratPrimeIdeal ℓ ≠ ⊥ := by
  simp [ratPrimeIdeal, hℓ.ne_zero]

private def primeOf {ℓ : ℕ} (hℓ : ℓ.Prime) (x : Deg K ℓ) : Place K :=
  ⟨x.val, x.property.1.1, Ideal.ne_bot_of_mem_primesOver (rat_ne hℓ) x.property.1⟩

private lemma double_count {ℓ : ℕ} (hℓ : ℓ.Prime) (hG : 1 < Nat.card Gal(L/K))
    (hs : ∀ v : Place K, Ideal.absNorm v.asIdeal = ℓ → Split L v) :
    2 * degOneCount K ℓ ≤ degOneCount L ℓ := by
  classical
  let m (x : Gal(L/K) × Deg K ℓ) := move x.1 (aboveAt L (primeOf hℓ x.2))
  have hm (x : Gal(L/K) × Deg K ℓ) : (m x).under (𝓞 K) = primeOf hℓ x.2 :=
    (under_move _ _).trans (under_aboveAt _ _)
  have hn (x : Deg K ℓ) : Ideal.absNorm (primeOf hℓ x).asIdeal = ℓ :=
    (Ideal.absNorm_eq_natCard _).trans x.2.2
  have hmem (x : Gal(L/K) × Deg K ℓ) : (m x).asIdeal ∈ Deg L ℓ := by
    let v := primeOf hℓ x.2
    have := under_lies v (m x) (hm x)
    have : v.asIdeal.LiesOver (ratPrimeIdeal ℓ) := x.2.2.1.2
    refine ⟨⟨(m x).isPrime, Ideal.LiesOver.trans _ v.asIdeal _⟩, ?_⟩
    rw [← Ideal.absNorm_eq_natCard, ← Ideal.absNorm_pow_inertiaDeg v.asIdeal (m x).asIdeal,
      split_degree v (hs _ (hn _)) _ (hm x), pow_one]
    exact hn _
  let f : Gal(L/K) × Deg K ℓ → Deg L ℓ := fun x => ⟨_, hmem x⟩
  have hi : Function.Injective f := by
    rintro ⟨g,x⟩ ⟨k,y⟩ e
    have he : m (g,x) = m (k,y) := HeightOneSpectrum.ext (congrArg Subtype.val e)
    have hxy := (hm (g,x)).symm.trans ((congrArg (HeightOneSpectrum.under (𝓞 K)) he).trans
      (hm (k,y)))
    have hxy' : x = y := Subtype.ext (congrArg HeightOneSpectrum.asIdeal hxy)
    subst y
    have he' : g • (aboveAt L (primeOf hℓ x)).asIdeal = k • (aboveAt L (primeOf hℓ x)).asIdeal :=
      congrArg HeightOneSpectrum.asIdeal he
    have hgk := hs _ (hn x) (k⁻¹ * g) (by rw [mul_smul, he', inv_smul_smul])
    exact Prod.ext (inv_mul_eq_one.mp hgk).symm rfl
  have hf : (Deg L ℓ).Finite := (Ring.HasFiniteQuotients.finite_absNorm_eq ℓ).subset
    (fun q h => (Ideal.absNorm_eq_natCard q).trans h.2)
  have : Finite (Deg L ℓ) := hf.to_subtype
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at h
  rw [degOneCount_of_prime K hℓ, degOneCount_of_prime L hℓ, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact (Nat.mul_le_mul_right _ (show 2 ≤ Nat.card Gal(L/K) from hG)).trans h

private lemma exists_nonsplit (hG : 1 < Nat.card Gal(L/K)) (S : Finset (Place K)) :
    ∃ v : Place K, v ∉ S ∧ (Ideal.absNorm v.asIdeal).Prime ∧ ¬Split L v := by
  classical
  obtain ⟨ℓ, hℓ, he⟩ := missing_double K L (S.image (fun v => Ideal.absNorm v.asIdeal))
  have hp : ℓ.Prime := by
    by_contra hn
    rw [degOneCount_of_not_prime K hn, mul_zero] at he
    exact Nat.not_lt_zero _ he
  by_contra! h
  exact he.not_ge (double_count hp hG fun w hw => h w (fun hw' => hℓ
    (Finset.mem_image.mpr ⟨w, hw', hw⟩)) (hw.symm ▸ hp))

private lemma exists_detecting_prime {M : Type} [Field M] [NumberField M] [Algebra L M]
    [IsGalois L M]
    (hG : 1 < Nat.card Gal(M/L)) (S : Finset (Place K)) (hu : Outside L S) :
    ∃ w : Place L, w.under (𝓞 K) ∉ S ∧ Split L (w.under (𝓞 K)) ∧ ¬Split M w := by
  obtain ⟨w, hw, hp, h⟩ := exists_nonsplit hG (above L S)
  rw [mem_above] at hw
  let v := w.under (𝓞 K)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hf := (hp.pow_eq_iff.mp (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal)).2
  exact ⟨w, hw, splits_of_degree v w rfl (hu w hw) hf, h⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The p-th power condition on the leading residue of an S-unit -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Local Saturation

variable {K : Type} [Field K] [NumberField K] (p : ℕ) (v : Place K)

private noncomputable def nearPowers : Subgroup Kˣ where
  carrier := {x | ∃ t : K, Close (v.valuation K) (t ^ p) x.val}
  one_mem' := ⟨1, by rw [one_pow]; exact Close.refl _ one_ne_zero⟩
  mul_mem' := by
    rintro u w ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a*b, by rw [mul_pow]; exact ha.mul hb⟩
  inv_mem' := by
    rintro u ⟨a, ha⟩
    exact ⟨a⁻¹, by rw [inv_pow, Units.val_inv_eq_inv_val]; exact ha.inv⟩

private lemma pow_mem_near (x : Kˣ) : x ^ p ∈ nearPowers p v :=
  ⟨x.val, Close.refl _ (pow_ne_zero _ x.ne_zero)⟩

private lemma close_mem_near {x : Kˣ} (h : Close (v.valuation K) 1 x.val) : x ∈ nearPowers p v :=
  ⟨1, by rw [one_pow]; exact h⟩

variable {p v} {S : Finset (Place K)}

private lemma valuation_unit {x : Kˣ} (hx : v.valuationOfNeZero x = 1)
    : v.valuation K x.val = 1 := by
  rw [← v.valuationOfNeZero_eq, hx, WithZero.coe_one]

attribute [local instance] Ideal.Quotient.field

private lemma residue_generator (v : Place K) :
    ∃ b : Kˣ, ∀ x : Kˣ, v.valuationOfNeZero x = 1 →
      ∃ n : ℕ, Close (v.valuation K) (b.val ^ n) x.val := by
  let k := 𝓞 K ⧸ v.asIdeal
  have : Finite k := inferInstanceAs (Finite (𝓞 K ⧸ v.asIdeal))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective g.val
  have hb0 : (b : K) ≠ 0 := by
    intro e
    have h : b = 0 := RingOfIntegers.ext e
    exact g.ne_zero (by rw [← hb, h, map_zero])
  refine ⟨Units.mk0 b hb0, fun x hx => ?_⟩
  have he := valuation_unit hx
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer he.le 1
  have hc : Close (v.valuation K) (a : K) x.val := by rw [Close, he]; exact ha
  have h0 : Ideal.Quotient.mk v.asIdeal a ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← mem_iff_close v a]
    exact not_lt.mpr (hc.val.trans he).ge
  obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr
    (hg (Units.mk0 _ h0))
  have hba : b ^ n - a ∈ v.asIdeal := Ideal.Quotient.eq.mp (by
    rw [map_pow, hb]; exact congrArg Units.val hn)
  have he' := (mem_iff_close v _).mpr hba
  rw [map_sub (algebraMap (𝓞 K) K), map_pow] at he'
  refine ⟨n, Close.trans ?_ hc⟩
  rw [Close, hc.val, he]
  exact he'

private lemma near_index (p : ℕ) [Fact p.Prime] (hv : v ∉ S) :
    (nearPowers p v).relIndex (SU K S) ≤ p := by
  obtain ⟨b, hb⟩ := residue_generator v
  let π := QuotientGroup.mk' (nearPowers p v)
  have hk : π.ker = nearPowers p v := QuotientGroup.ker_mk' _
  have hle : (SU K S).map π ≤ Subgroup.zpowers (π b) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hb x (mem_SU.mp hx _ hv)
    have he : π (b ^ n) = π x := by
      apply QuotientGroup.eq_iff_div_mem.mpr
      apply close_mem_near
      apply Close.symm
      rw [Close, map_one, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
      exact hn.relative
    rw [← he, map_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hpow : π b ^ p = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, hk]
    exact pow_mem_near _ _ _
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hpos : 0 < Nat.card (Subgroup.zpowers (π b)) := by
    rw [Nat.card_zpowers]
    exact Nat.pos_of_dvd_of_pos hd (Fact.out : p.Prime).pos
  have : Finite (Subgroup.zpowers (π b)) := (Nat.card_pos_iff.mp hpos).2
  rw [← hk, Subgroup.relIndex_ker]
  refine (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)).trans ?_
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd (Fact.out : p.Prime).pos hd

private noncomputable def atAll (p : ℕ) (T : Finset (Place K)) :=
  ⨅ v : T, nearPowers p v.val

variable {T : Finset (Place K)}

private lemma mem_atAll {x : Kˣ} : x ∈ atAll p T ↔ ∀ v ∈ T, x ∈ nearPowers p v := by
  simp [atAll, Subgroup.mem_iInf]

private lemma pow_le_atAll (p : ℕ) (S T : Finset (Place K)) : pPowers p (SU K S) ≤ atAll p T := by
  rintro _ ⟨x, _, rfl⟩
  exact mem_atAll.mpr fun v _ => pow_mem_near _ _ _

private lemma atAll_index (p : ℕ) [Fact p.Prime] (h : Disjoint S T) :
    (atAll p T).relIndex (SU K S) ≤ p ^ T.card := by
  refine (Subgroup.relIndex_iInf_le (fun v : T => nearPowers p v.val)).trans ?_
  have he : (∏ _v : T, p) = p ^ T.card := by simp
  rw [← he]
  exact Finset.prod_le_prod fun v _ => near_index p (fun hv => Finset.disjoint_left.mp h hv v.2)

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Detecting a nontrivial Kummer class at an auxiliary split prime -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Local
open scoped Pointwise WithZero

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {p : ℕ} [Fact p.Prime]

private lemma extension_power {z : K} (hz : IsPrimitiveRoot z p) (u : Kˣ) (h : ∀ a
    : K, a ^ p ≠ u.val) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M)
      (_ : Polynomial.IsSplittingField K M (Polynomial.X ^ p - Polynomial.C u.val)),
      Nat.card Gal(M/K) = p ∧ ∃ a : M, a ^ p = algebraMap K M u.val ∧
        ∀ g : Gal(M/K), g a = a → g = 1 := by
  open Polynomial in
    let M := SplittingField (X ^ p - C u.val)
    have : NumberField M := NumberField.of_module_finite K M
    have hζ : (primitiveRoots p K).Nonempty :=
      ⟨z, (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr hz⟩
    have hi := (irreducible_X_pow_sub_C_iff_of_prime (Fact.out : p.Prime)).mpr h
    have : IsGalois K M := isGalois_of_isSplittingField_X_pow_sub_C hζ hi M
    let a := rootOfSplitsXPowSubC (NeZero.pos p) u.val M
    have ha : a ^ p = algebraMap K M u.val := rootOfSplitsXPowSubC_pow u.val M
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (IsGalois.card_aut_eq_finrank K M).trans (finrank_of_isSplittingField_X_pow_sub_C hζ hi M),
      a, ha, fun g hg => ?_⟩
    have e : g.toAlgHom = (1 : Gal(M/K)).toAlgHom :=
      AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_root_eq_top_of_isSplittingField hζ hi ha)
        (fun t ht => by obtain rfl := Set.mem_singleton_iff.mp ht; exact hg)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun e x

private lemma extension_close (v : Place K) (w : Place L) (h : w.under (𝓞 K) = v) {x y : K} :
    Close (w.valuation L) (algebraMap K L x) (algebraMap K L y) ↔ Close (v.valuation K) x y := by
  have := under_lies v w h
  rw [Close, ← map_sub (algebraMap K L), ← HeightOneSpectrum.valuation_liesOver L v w,
    ← HeightOneSpectrum.valuation_liesOver L v w, Close]
  exact pow_lt_pow_iff_left₀ zero_le zero_le
    (Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot).ne'

private lemma extension_unit (v : Place K) (w : Place L) (h : w.under (𝓞 K) = v)
    {x : K} (hx : v.valuation K x = 1) : w.valuation L (algebraMap K L x) = 1 := by
  have := under_lies v w h
  rw [← HeightOneSpectrum.valuation_liesOver L v w, hx, one_pow]

omit [Fact p.Prime] in
private lemma unit_prime_up (v : Place K) (w : Place L) (h : w.under (𝓞 K) = v)
    (hp : v.valuation K (p : K) = 1) : w.valuation L (p : L) = 1 := by
  simpa only [map_natCast] using extension_unit v w h hp

omit [Fact p.Prime] in
private lemma close_pow_unique {M : Type} [Field M] (v : Valuation M ℤᵐ⁰) (hp : v (p : M) = 1)
    {x y : M} (h : Close v x y) (e : x ^ p = y ^ p) : x = y := by
  have he : (x / y) ^ p = 1 := by rw [div_pow, e, div_self (pow_ne_zero _ h.ne)]
  by_contra hne
  have h₁ := linear_term v h.relative (mt (div_eq_one_iff_eq h.ne).mp hne) hp
  exact h₁.symm.ne (sub_eq_zero.mpr he)

private lemma close_root {M : Type} [Field M] (v : Valuation M ℤᵐ⁰) {z : M}
    (hz : IsPrimitiveRoot z p) {x y : M} (h : Close v (x ^ p) (y ^ p)) :
    ∃ i : ℕ, Close v x (z ^ i * y) := by
  have ht : x ^ p - y ^ p = ∏ i ∈ Finset.range p, (x - z ^ i * y) := by
    open Polynomial in
      simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval x)
        (X_pow_sub_C_eq_prod hz (Fact.out : p.Prime).pos (rfl : y ^ p = y ^ p))
  by_contra! hn
  apply not_le.mpr (show v (x ^ p - y ^ p) < v (y ^ p) from h)
  have hprod : v (y ^ p) = ∏ _i ∈ Finset.range p, v y := by rw [map_pow,
    Finset.prod_const, Finset.card_range]
  rw [ht, map_prod, hprod]
  refine Finset.prod_le_prod (fun i _ => ?_)
  have he := not_lt.mp (show ¬ v (x - z ^ i * y) < v (z ^ i * y) from hn i)
  rwa [map_mul, map_pow, val_root_of_unity v hz, one_pow, one_mul] at he

private lemma fixes_near_power {z : K} (hz : IsPrimitiveRoot z p) (v : Place K) (w : Place L)
    (h : w.under (𝓞 K) = v) (hp : v.valuation K (p : K) = 1) {u : Kˣ}
    (hu : u ∈ nearPowers p v) {a : L} (ha : a ^ p = algebraMap K L u.val)
    (g : Gal(L/K)) (hg : g • w.asIdeal = w.asIdeal) : g a = a := by
  obtain ⟨b, hb⟩ := hu
  have e := (extension_close v w h).mpr hb
  rw [map_pow, ← ha] at e
  obtain ⟨i, hi⟩ := close_root (w.valuation L) (hz.map_of_injective (algebraMap K L).injective) e
  have hc : Close (w.valuation L) (algebraMap K L b) (g (algebraMap K L z ^ i * a)) := by
    have h₁ := invariant_at w g hg (algebraMap K L b - algebraMap K L z ^ i * a)
    rw [map_sub g, g.commutes] at h₁
    rw [Close, h₁, invariant_at w g hg]
    exact hi
  have he : Close (w.valuation L) (algebraMap K L z ^ i * g a) (algebraMap K L z ^ i * a) := by
    rw [map_mul, map_pow, g.commutes] at hc
    exact hc.symm.trans hi
  have ep : g a ^ p = a ^ p := by rw [← map_pow, ha, g.commutes]
  have hne : algebraMap K L z ≠ 0 := (map_ne_zero _).mpr (hz.ne_zero (Fact.out : p.Prime).ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero i hne)
  exact close_pow_unique _ (unit_prime_up v w h hp) he (by rw [mul_pow, mul_pow, ep])

private lemma detects_power [IsGalois K L] {z : K} (hz : IsPrimitiveRoot z p)
    {S : Finset (Place K)} (hu : Outside L S)
    (hp : ∀ v : Place K, v ∉ S → v.valuation K (p : K) = 1)
    (x : Kˣ) (hx : ∀ b : L, b ^ p ≠ algebraMap K L x.val) :
    ∃ v ∉ S, Split L v ∧ x ∉ nearPowers p v := by
  have hz' := hz.map_of_injective (algebraMap K L).injective
  obtain ⟨M, _, _, _, _, _, hM, a, ha, hgen⟩ := extension_power hz' (inc K L x) hx
  obtain ⟨w, hw, hs, hn⟩ := exists_detecting_prime
    (show 1 < Nat.card Gal(M/L) from (Fact.out : p.Prime).one_lt.trans_eq hM.symm) S hu
  refine ⟨_, hw, hs, fun h => hn (fun g hg => hgen g ?_)⟩
  have h' : inc K L x ∈ nearPowers p w := by
    obtain ⟨b, hb⟩ := h
    have e := (extension_close (w.under (𝓞 K)) w rfl).mpr hb
    rw [map_pow] at e
    exact ⟨_, e⟩
  exact fixes_near_power hz' w _ (under_aboveAt M w)
    (unit_prime_up (w.under (𝓞 K)) w rfl (hp _ hw)) h' ha g hg

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## An auxiliary set of split primes imposing independent conditions on S-units -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Saturation

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {p : ℕ} [Fact p.Prime] {S T : Finset (Place K)}

private lemma su_power {x : Kˣ} (hx : x ∈ SU K S) {y : K} (he : y ^ p = x.val) :
    x ∈ pPowers p (SU K S) := by
  have h0 : y ≠ 0 := fun h => x.ne_zero (by rw [← he, h, zero_pow (Fact.out : p.Prime).ne_zero])
  let u := Units.mk0 y h0
  have hu : u ^ p = x := Units.ext he
  refine ⟨u, mem_SU.mpr fun v hv => ?_, hu⟩
  apply (pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).mp
  rw [← map_pow, hu, mem_SU.mp hx _ hv]

private lemma relIndex_reps {G : Type} [CommGroup G] (A B : Subgroup G) :
    ∃ f : ↥(B.map (QuotientGroup.mk' A)) → G, (∀ j, f j ∈ B) ∧
      (∀ i j, f i / f j ∈ A → i = j) ∧
      Nat.card (B.map (QuotientGroup.mk' A)) = A.relIndex B := by
  let π := QuotientGroup.mk' A
  choose f hf hf' using fun j : B.map π => Subgroup.mem_map.mp j.2
  refine ⟨f, hf, fun i j h => Subtype.ext ((hf' i).symm.trans
    ((QuotientGroup.eq_iff_div_mem.mpr h).trans (hf' j))), ?_⟩
  rw [← Subgroup.relIndex_ker, QuotientGroup.ker_mk']

private lemma ratio_classes {z : K} (hz : IsPrimitiveRoot z p) {g : Gal(L/K)}
    (hg : ∀ k, k ∈ Subgroup.zpowers g) (B : Subgroup Kˣ) (hB : B ≤ SU K S)
    (h : ∀ x ∈ B, ∃ y : L, y ^ p = algebraMap K L x.val) :
    (pPowers p (SU K S)).relIndex B ≤ p := by
  obtain ⟨x, hx, hsep, hc⟩ := relIndex_reps (pPowers p (SU K S)) B
  choose y hy using fun j => h (x j) (hx j)
  have hn (i) : y i ≠ 0 := by
    intro e
    have h' := hy i
    rw [e, zero_pow (Fact.out : p.Prime).ne_zero] at h'
    exact (map_ne_zero _).mpr (x i).ne_zero h'.symm
  have hz' := hz.map_of_injective (algebraMap K L).injective
  have hr (i) : (g (y i) / y i) ^ p = 1 := by
    rw [div_pow, ← map_pow, hy, g.commutes, div_self ((map_ne_zero _).mpr (x i).ne_zero)]
  choose k hk hk' using fun i => hz'.eq_pow_of_pow_eq_one (hr i)
  let f := fun i => (⟨k i, hk i⟩ : Fin p)
  have hi : Function.Injective f := by
    intro i j he
    have e : g (y i) / y i = g (y j) / y j := by
      rw [← hk' i, ← hk' j, show k i = k j from congrArg Fin.val he]
    have hg' : g ∈ MulAction.stabilizer Gal(L/K) (y i / y j) := by
      change g (y i / y j) = _
      rw [map_div₀, div_eq_div_iff ((map_ne_zero g).mpr (hn j)) (hn j)]
      exact ((div_eq_div_iff (hn i) (hn j)).mp e).trans (mul_comm _ _)
    have he' : y i / y j ∈ (⊥ : IntermediateField K L) := by
      rw [IsGalois.mem_bot_iff_fixed]
      exact fun t => (Subgroup.zpowers_le.mpr hg') (hg t)
    obtain ⟨u, hu⟩ := IntermediateField.mem_bot.mp he'
    apply hsep i j
    apply su_power ((SU K S).div_mem (hB (hx i)) (hB (hx j))) (y := u)
    apply (algebraMap K L).injective
    rw [map_pow, hu, div_pow, hy, hy, Units.val_div_eq_div_val, map_div₀]
  rw [← hc]
  exact (Nat.card_le_card_of_injective f hi).trans_eq (Nat.card_fin p)

private lemma atAll_nonzero {z : K} (hz : IsPrimitiveRoot z p) (S T : Finset (Place K)) :
    (atAll p T ⊓ SU K S).relIndex (SU K S) ≠ 0 := by
  have he := su_slots hz S
  exact mt (Subgroup.relIndex_eq_zero_of_le_left (le_inf (pow_le_atAll p S T) pow_le))
    (he.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

private lemma intersect_index {G : Type} [CommGroup G] (A B : Subgroup G) :
    (A ⊓ B).relIndex B = A.relIndex B := by
  rw [← Subgroup.relIndex_inf_mul_relIndex, inf_idem, Subgroup.relIndex_self, mul_one]

private lemma additional_prime {z : K} (hz : IsPrimitiveRoot z p)
    (hp : Nat.card Gal(L/K) = p) (hu : Outside L S)
    (hS : ∀ v : Place K, v ∉ S → v.valuation K (p : K) = 1)
    (hdis : Disjoint S T) (hlt : T.card + 1 < Fintype.card (InfinitePlace K) + S.card) :
    ∃ v ∉ S, Split L v ∧ ∃ x ∈ SU K S, x ∈ atAll p T ∧ x ∉ nearPowers p v := by
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  let B := atAll p T ⊓ SU K S
  have hex : ∃ x ∈ B, ∀ y : L, y ^ p ≠ algebraMap K L x.val := by
    by_contra! he
    have hle := ratio_classes hz hg B (S := S) inf_le_right he
    have hle' : B.relIndex (SU K S) ≤ p ^ T.card := by
      rw [show B = _ from rfl, intersect_index]; exact atAll_index p hdis
    have h := Nat.mul_le_mul hle hle'
    rw [Subgroup.relIndex_mul_relIndex _ _ _ (le_inf (pow_le_atAll p S T) pow_le) inf_le_right,
      ← pow_succ'] at h
    exact h.not_gt ((Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt).trans_eq
      (su_slots hz S).symm)
  obtain ⟨x, hx, hy⟩ := hex
  obtain ⟨v, hv, hs, hn⟩ := detects_power hz hu hS x hy
  exact ⟨v, hv, hs, x, hx.2, hx.1, hn⟩

private def IndependentAt (p : ℕ) (S T : Finset (Place K)) : Prop :=
  ∀ R ⊆ T, p ^ R.card ≤ (atAll p R).relIndex (SU K S)

private lemma extend_independent [DecidableEq (Place K)] {z : K} (hz : IsPrimitiveRoot z p)
    (h : IndependentAt p S T) {v : Place K} {x : Kˣ} (hx : x ∈ SU K S)
    (ht : x ∈ atAll p T) (hv : x ∉ nearPowers p v) : IndependentAt p S (insert v T) := by
  intro R hR
  by_cases hvr : v ∈ R
  · let A := atAll p R ⊓ SU K S
    let B := atAll p (R.erase v) ⊓ SU K S
    have hsub : R.erase v ⊆ T := fun w hw => (Finset.mem_insert.mp
      (hR (Finset.mem_of_mem_erase hw))).resolve_left (Finset.mem_erase.mp hw).1
    have hab : A ≤ B := fun _ hu => ⟨mem_atAll.mpr fun w hw =>
      mem_atAll.mp hu.1 _ (Finset.mem_of_mem_erase hw), hu.2⟩
    have hb : x ∈ B := ⟨mem_atAll.mpr (fun w hw => mem_atAll.mp ht _ (hsub hw)), hx⟩
    have hx' : x ^ p ∈ A := ⟨mem_atAll.mpr (fun w _ => pow_mem_near _ _ _),
      (SU K S).pow_mem hx p⟩
    have e := factor_p hab inf_le_right (atAll_nonzero hz S R) hb hx'
      (fun he => hv (mem_atAll.mp he.1 _ hvr))
    unfold A B at e
    rw [intersect_index, intersect_index] at e
    exact (show p ^ R.card = p * p ^ (R.erase v).card by rw [← pow_succ',
      Finset.card_erase_add_one hvr]).le.trans ((Nat.mul_le_mul_left _ (h _ hsub)).trans e)
  · exact h R (fun w hw => (Finset.mem_insert.mp (hR hw)).resolve_left
      (fun e => hvr (e ▸ hw)))

private lemma auxiliary {z : K} (hz : IsPrimitiveRoot z p) (hp : Nat.card Gal(L/K) = p)
    (hu : Outside L S) (hS : ∀ v : Place K, v ∉ S → v.valuation K (p : K) = 1) :
    ∃ T : Finset (Place K), Disjoint S T ∧ (∀ v ∈ T, Split L v) ∧ IndependentAt p S T ∧
      T.card + 1 = Fintype.card (InfinitePlace K) + S.card := by
  classical
  let s := Fintype.card (InfinitePlace K) + S.card
  have he (n : ℕ) (hn : n < s) : ∃ T : Finset (Place K), Disjoint S T ∧
      (∀ v ∈ T, Split L v) ∧ IndependentAt p S T ∧ T.card = n := by
    induction n with
    | zero =>
      refine ⟨∅, by simp, by simp, fun R hr => ?_, rfl⟩
      rw [Finset.subset_empty.mp hr, Finset.card_empty, pow_zero, ← intersect_index]
      exact Nat.pos_of_ne_zero (atAll_nonzero hz _ _)
    | succ n ih =>
      obtain ⟨T, hd, hf, hi, hc⟩ := ih (by omega)
      obtain ⟨v, hv, hsplit, x, hx, ht, hnv⟩ := additional_prime hz hp hu hS hd (hc.symm ▸ hn)
      have hv' : v ∉ T := fun h => hnv (mem_atAll.mp ht v h)
      refine ⟨insert v T, Finset.disjoint_insert_right.mpr ⟨hv, hd⟩, ?_,
        extend_independent hz hi hx ht hnv, by rw [Finset.card_insert_of_notMem hv', hc]⟩
      intro w hw
      exact (Finset.mem_insert.mp hw).elim (fun h => h.symm ▸ hsplit) (hf w)
  have hs : 0 < s := Nat.add_pos_left Fintype.card_pos _
  obtain ⟨T, hd, hf, hi, hc⟩ := he (s-1) (by omega)
  exact ⟨T, hd, hf, hi, hc ▸ by omega⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Norms at ramified primes and separation by decomposition groups -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Local Saturation
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {p : ℕ} [Fact p.Prime] {S T : Finset (Place K)}

private lemma full_inertia (hp : Nat.card Gal(L/K) = p) (w : Place L)
    (hr : w.asIdeal.ramificationIdx (𝓞 K) ≠ 1) (g : Gal(L/K)) :
    g ∈ w.asIdeal.inertia Gal(L/K) := by
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hp.symm ▸ (Fact.out : p.Prime)⟩
  rcases (w.asIdeal.inertia Gal(L/K)).eq_bot_or_eq_top_of_prime_card with h | h
  · exact False.elim (hr (Ideal.ramificationIdx_eq_one_iff.mpr
      (isUnramifiedAt_of_inertia_eq_bot K L _ h)))
  · rw [h]; exact Subgroup.mem_top _

omit [IsGalois K L] [Fact p.Prime] in
private lemma norm_valuation (w : Place L) (h : ∀ g : Gal(L/K), g • w.asIdeal = w.asIdeal)
    (hp : Nat.card Gal(L/K) = p) {x : Kˣ} {y : Lˣ}
    (hn : (∏ g : Gal(L/K), g • y) = inc K L x) :
    w.valuationOfNeZero (inc K L x) = w.valuationOfNeZero y ^ p := by
  rw [← hn, map_prod]
  simp_rw [fun g => valuation_transport w w g (h g) y]
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hp]

private lemma near_of_ramified_norm (hp : Nat.card Gal(L/K) = p) (v : Place K) (w : Place L)
    (hw : w.under (𝓞 K) = v) (hr : w.asIdeal.ramificationIdx (𝓞 K) ≠ 1)
    {x : Kˣ} {y : Lˣ} (hx : v.valuationOfNeZero x = 1)
    (hn : (∏ g : Gal(L/K), g • y) = inc K L x) : x ∈ nearPowers p v := by
  have := under_lies v w hw
  have hI := full_inertia hp w hr
  have hD (g : Gal(L/K)) : g • w.asIdeal = w.asIdeal := w.asIdeal.inertia_le_stabilizer (hI g)
  have hy : w.valuation L y.val = 1 := by
    have he := norm_valuation w hD hp hn
    rw [val_inc L v w hw, hx, one_pow] at he
    exact valuation_unit ((pow_eq_one_iff_left (Fact.out : p.Prime).ne_zero).mp he.symm)
  obtain ⟨b, hb⟩ := base_representative w v y.val hy.le
    (fun g _ => inertia_at w g (hI g) _ hy.le)
  have hc (g : Gal(L/K)) : Close (w.valuation L) (algebraMap K L b) (g • y : Lˣ).val := by
    change Close _ _ (g y.val)
    rw [Close, invariant_at w g (hD g), hy, ← g.commutes (b : K), ← map_sub g,
      invariant_at w g (hD g)]
    exact hb
  have e := Close.prod Finset.univ (fun g _ => hc g)
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hp, ← Units.coe_prod,
    hn, ← map_pow] at e
  exact ⟨b, (extension_close v w hw).mp e⟩

private lemma unramified_of_unit {u : Kˣ} {a : L} (ha : a ^ p = algebraMap K L u.val)
    (hgen : ∀ g : Gal(L/K), g a = a → g = 1) (v : Place K) (w : Place L)
    (hw : w.under (𝓞 K) = v) (hv : v.valuationOfNeZero u = 1)
    (hp : v.valuation K (p : K) = 1) : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hval : w.valuation L a = 1 := by
    apply (pow_left_inj₀ zero_le zero_le_one (Fact.out : p.Prime).ne_zero).mp
    rw [← map_pow, ha, extension_unit v w hw (valuation_unit hv), one_pow]
  apply Ideal.ramificationIdx_eq_one_iff.mpr
  apply isUnramifiedAt_of_inertia_eq_bot K L
  refine bot_unique (fun g hg => Subgroup.mem_bot.mpr (hgen _ ?_))
  apply close_pow_unique (w.valuation L) (unit_prime_up v w hw hp)
  · rw [Close, hval]; exact inertia_at w g hg a hval.le
  · rw [← map_pow, ha, g.commutes]

open Classical in
private lemma norm_obstruction (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p) (hp
    : Nat.card Gal(L/K) = p)
    (h : Large S) (hd : Disjoint S T) (hi : IndependentAt p S T) (hs : ∀ v ∈ S, Split L v)
    (hu : Outside L (S ∪ T)) : False := by
  classical
  let R := T.filter (fun v => ∃ w : Place L, w.under (𝓞 K) = v ∧
    w.asIdeal.ramificationIdx (𝓞 K) ≠ 1)
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hu' : Outside L (S ∪ R) := by
    intro w hw
    by_contra he
    have hw' := (Finset.notMem_union.mp hw)
    by_cases hv : w.under (𝓞 K) ∈ T
    · exact hw'.2 (Finset.mem_filter.mpr ⟨hv, w, rfl, he⟩)
    · exact he (hu w (Finset.notMem_union.mpr ⟨hw'.1, hv⟩))
  have hs' : bad L (S ∪ R) ⊆ R := by
    intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp hv).resolve_left (mt (hs v) hn)
  have hle : SU K S ≤ SU K (S ∪ R) := su_mono Finset.subset_union_left
  obtain ⟨hne, hlt⟩ := norm_index ho hz hp (h.mono Finset.subset_union_left) hu'
  let B := norms L (S ∪ R)
  let f := Subgroup.inclusion hle
  have hbf : B.comap f ≤ (atAll p R).comap (SU K S).subtype := by
    intro x hx
    obtain ⟨y, -, hy⟩ := mem_norms.mp (show f x ∈ B from hx)
    refine mem_atAll.mpr fun v hv => ?_
    obtain ⟨hvt, w, hw, hr⟩ := Finset.mem_filter.mp hv
    exact near_of_ramified_norm hp v w hw hr (mem_SU.mp x.2 v
      (fun hvs => Finset.disjoint_left.mp hd hvs hvt)) hy
  have hz' : B.relIndex ⊤ ≠ 0 := by rw [Subgroup.relIndex_top_right]; exact hne
  have hfi : (B.comap f).index ≠ 0 := by
    rw [Subgroup.index_comap]
    exact mt (Subgroup.relIndex_eq_zero_of_le_right le_top) hz'
  have hi' : (atAll p R).relIndex (SU K S) ≤ (B.comap f).index := by
    have e := Subgroup.index_comap (atAll p R) (SU K S).subtype
    rw [Subgroup.range_subtype] at e
    rw [← e]
    rw [← Subgroup.relIndex_top_right, ← Subgroup.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_left hbf (by rw [Subgroup.relIndex_top_right]; exact hfi)
  have he : (B.comap f).index ≤ B.index := by
    rw [Subgroup.index_comap, ← Subgroup.relIndex_top_right B]
    exact Subgroup.relIndex_le_of_le_right le_top hz'
  exact hlt.not_ge ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Finset.card_le_card hs')).trans ((hi R hR).trans (hi'.trans he)))

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## Separation of Kummer classes by decomposition characters -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Local Saturation
open scoped Pointwise

variable {K L M : Type} [Field K] [Field L] [Field M] [NumberField K] [NumberField L]
  [NumberField M] [Algebra K L] [Algebra K M] [IsGalois K L] [IsGalois K M]
  {p : ℕ} [Fact p.Prime] {S T : Finset (Place K)}

private lemma split_at (v : Place K) (P : Ideal (𝓞 M)) [P.IsPrime] [P.LiesOver v.asIdeal]
    (hP : ∀ g : Gal(M/K), g • P = P → g = 1) : Split M v := by
  have := over_lies M v
  obtain ⟨y, hy⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (aboveAt M v).asIdeal P Gal(M/K)
  intro g hg
  have e := hP (y * g * y⁻¹) (by rw [← hy, mul_smul, inv_smul_smul, mul_smul, hg])
  exact (mul_right_inj y).mp (by rw [mul_one, ← mul_inv_eq_one]; exact e)

private lemma split_subextension [Algebra M L] [IsScalarTower K M L] {z : K} (hz
    : IsPrimitiveRoot z p)
    {u : Kˣ} {a : L} {b : M} (ha : a ^ p = algebraMap K L u.val)
    (hb : b ^ p = algebraMap K M u.val) (hgen : ∀ g : Gal(M/K), g b = b → g = 1)
    (v : Place K) (h : ∀ g : Gal(L/K),
      g • (aboveAt L v).asIdeal = (aboveAt L v).asIdeal → g a = a) :
    Split M v := by
  let P := (aboveAt L v).asIdeal
  let Q := P.under (𝓞 M)
  have : P.LiesOver v.asIdeal := over_lies L v
  have : P.LiesOver Q := ⟨rfl⟩
  have : Q.LiesOver v.asIdeal := Ideal.LiesOver.tower_bot P Q v.asIdeal
  refine split_at v Q (fun g hg => ?_)
  obtain ⟨x, hx, rfl⟩ := (maps_of_tower K Q P).2.ge
    (show g ∈ MulAction.stabilizer Gal(M/K) Q from hg)
  apply hgen
  apply (algebraMap M L).injective
  change algebraMap M L (x.restrictNormal M b) = _
  rw [AlgEquiv.restrictNormal_commutes]
  have h0 : a ^ p ≠ 0 := ha.trans_ne ((map_ne_zero _).mpr u.ne_zero)
  have he : (algebraMap M L b / a) ^ p = 1 := by
    rw [div_pow, ← map_pow, hb, ← IsScalarTower.algebraMap_apply, ← ha, div_self h0]
  obtain ⟨n, -, hn⟩ := (hz.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one he
  have hb' := (eq_div_iff (show a ≠ 0 from fun e => h0
    (by rw [e, zero_pow (Fact.out : p.Prime).ne_zero]))).mp hn
  rw [← hb', map_mul, map_pow, x.commutes, h x hx]

open Classical in
private lemma local_global (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p)
    (h : Large S) (hd : Disjoint S T) (hi : IndependentAt p S T)
    (hS : ∀ v : Place K, v ∉ S → v.valuation K (p : K) = 1)
    {u : Kˣ} (hu : u ∈ SU K (S ∪ T)) {a : L} (ha : a ^ p = algebraMap K L u.val)
    (hs : ∀ v ∈ S, ∀ g : Gal(L/K), g • (aboveAt L v).asIdeal = (aboveAt L v).asIdeal → g a = a) :
    u ∈ pPowers p (SU K (S ∪ T)) := by
  by_contra hn
  have hno (x : K) : x ^ p ≠ u.val := fun e => hn (su_power hu e)
  obtain ⟨M, _, _, _, _, _, hp, b, hb, hgen⟩ := extension_power hz u hno
  have hex : Nonempty (M →ₐ[K] L) := by
    open Polynomial in
      refine ⟨IsSplittingField.lift M (X ^ p - C u.val) ?_⟩
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (hz.map_of_injective (algebraMap K L).injective) ha
  obtain ⟨i⟩ := hex
  let : Algebra M L := i.toRingHom.toAlgebra
  have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  refine norm_obstruction ho hz hp h hd hi (fun v hv =>
    split_subextension hz ha hb hgen _ (hs v hv)) ?_
  intro w hw
  exact unramified_of_unit hb hgen _ w rfl (mem_SU.mp hu _ hw) (hS _ (Finset.notMem_union.mp hw).1)

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The number of decomposition characters with prescribed order conditions -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Local
open scoped WithZero Pointwise

variable {K M : Type} [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] [IsGalois K M] {p : ℕ} [Fact p.Prime]

attribute [local instance] Ideal.Quotient.field

private lemma decomp_generator (v : Place K) (w : Place M) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ g : Gal(M/K), ∀ k : Gal(M/K), k • w.asIdeal = w.asIdeal →
      ∃ n : ℕ, k * (g ^ n)⁻¹ ∈ w.asIdeal.inertia Gal(M/K) := by
  have : IsGaloisGroup Gal(M/K) (𝓞 K) (𝓞 M) := IsGaloisGroup.of_isFractionRing _ _ _ K M
  let k := 𝓞 K ⧸ v.asIdeal
  let l := 𝓞 M ⧸ w.asIdeal
  have : Finite k := inferInstanceAs (Finite (𝓞 K ⧸ v.asIdeal))
  have : Finite l := inferInstanceAs (Finite (𝓞 M ⧸ w.asIdeal))
  let r := Ideal.Quotient.stabilizerHom w.asIdeal v.asIdeal Gal(M/K)
  obtain ⟨s, hs⟩ := IsCyclic.exists_monoid_generator (α := Gal(l/k))
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective Gal(M/K) v.asIdeal w.asIdeal s
  refine ⟨g.val, fun x hx => ?_⟩
  let t : MulAction.stabilizer Gal(M/K) w.asIdeal := ⟨x,hx⟩
  obtain ⟨n, hn⟩ := hs (r t)
  change s ^ n = r t at hn
  have hr : r (t * (g ^ n)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, show r g = s from hg, hn, mul_inv_cancel]
  refine ⟨n, Ideal.mem_inertia.mpr fun a => Ideal.Quotient.eq.mp ?_⟩
  have he := Ideal.Quotient.stabilizerHom_apply w.asIdeal v.asIdeal Gal(M/K) (t * (g ^ n)⁻¹) a
  rw [show Ideal.Quotient.stabilizerHom w.asIdeal v.asIdeal Gal(M/K)
    (t * (g ^ n)⁻¹) = 1 from hr] at he
  exact he.symm

variable (v : Place K) (w : Place M) [w.asIdeal.LiesOver v.asIdeal]

omit [IsGalois K M] in
private lemma match_order {x : Kˣ} {a : M} (ha : a ^ p = algebraMap K M x.val)
    (hx : ∃ c : Multiplicative ℤ, v.valuationOfNeZero x = c ^ p) :
    ∃ b : K, b ≠ 0 ∧ w.valuation M a = w.valuation M (algebraMap K M b) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨b, hb⟩ := v.valuation_surjective K (↑c)
  have hb0 : b ≠ 0 := fun h => WithZero.coe_ne_zero (hb.symm.trans (by rw [h, map_zero]))
  refine ⟨b, hb0, (pow_left_inj₀ zero_le zero_le (Fact.out : p.Prime).ne_zero).mp ?_⟩
  rw [← map_pow, ha, ← HeightOneSpectrum.valuation_liesOver M v w,
    ← HeightOneSpectrum.valuation_liesOver M v w, hb, ← v.valuationOfNeZero_eq, hc,
    WithZero.coe_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

variable {ι : Type} [Finite ι] (x : ι → Kˣ) (a : ι → M) (χ : ι → Additive Gal(M/K) →+ ZMod p)

open Classical in
private lemma inertia_bound {z : K} (hz : IsPrimitiveRoot z p) (δ : Prop)
    (ha : ∀ i, a i ^ p = algebraMap K M (x i).val)
    (hχ : ∀ i (g : Gal(M/K)), g (a i) = (algebraMap K M z) ^ (χ i (.ofMul g)).val * a i)
    (hx : ¬δ → ∀ i, ∃ c : Multiplicative ℤ, v.valuationOfNeZero (x i) = c ^ p) :
    Nat.card (Set.range fun i => fun g : w.asIdeal.inertia Gal(M/K) => χ i (.ofMul g.val)) ≤
      p ^ (absoluteIndex p v * absoluteDegree p v + if δ then 1 else 0) := by
  classical
  have hz' := hz.map_of_injective (algebraMap K M).injective
  let L := forPrime v w hz'
  let b (i) (g : L.I) := χ i (.ofMul g.val)
  let T := (Set.finite_range b).toFinset
  have hgood : ∀ f ∈ T, L.Good f := by
    intro f hf
    obtain ⟨i, rfl⟩ := (Set.finite_range b).mem_toFinset.mp hf
    intro g hg t
    change χ i (.ofMul (g⁻¹ * t.val * g)) = χ i (.ofMul t.val)
    rw [ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg]
    abel
  have hbound : T.card ≤ p ^ (L.e * L.f + if δ then 1 else 0) := by
    by_cases hδ : δ
    · refine L.count_inertia δ (fun _ => hδ) T hgood ?_
      intro f hf
      obtain ⟨i, rfl⟩ := (Set.finite_range b).mem_toFinset.mp hf
      intro s t
      exact map_add (χ i) (.ofMul s.val) (.ofMul t.val)
    · rw [ite_eq_right hδ, add_zero]
      have hu (i) : ∃ y, L.Represents (b i) y ∧ L.v y = 1 := by
        have hn : a i ≠ 0 := fun h => (map_ne_zero _).mpr (x i).ne_zero (by
          rw [← ha i, h, zero_pow (Fact.out : p.Prime).ne_zero])
        have hr : L.Represents (b i) (a i) := ⟨hn, fun t => hχ i t.val⟩
        obtain ⟨r, hr0, he⟩ := match_order v w (ha i) (hx hδ i)
        have hn' := (map_ne_zero (algebraMap K M)).mpr hr0
        refine ⟨_, LocalData.rep_adjust hr (fun g _ => g.commutes r) hn', ?_⟩
        change w.valuation M _ = _
        rw [map_div₀, he, div_self ((map_ne_zero _).mpr hn')]
      refine L.unit_count T hgood ?_
      intro f hf g hg
      obtain ⟨i, rfl⟩ := (Set.finite_range b).mem_toFinset.mp hf
      obtain ⟨j, rfl⟩ := (Set.finite_range b).mem_toFinset.mp hg
      obtain ⟨r, hr, hr'⟩ := hu i
      obtain ⟨s, hs, hs'⟩ := hu j
      exact LocalData.near_zero hr hs (by simp [ord, hr', hs'])
  let c (i) (g : w.asIdeal.inertia Gal(M/K)) := χ i (.ofMul g.val)
  choose s hs using fun t : Set.range c => t.2
  let f : Set.range c → ↥T := fun t => ⟨b (s t), (Set.finite_range b).mem_toFinset.mpr
    ⟨s t, rfl⟩⟩
  have hi : Function.Injective f := by
    intro t u h
    have e : b (s t) = b (s u) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← hs t, ← hs u]
    funext g
    have hg : g.val ∈ L.I := ⟨g.2, (fixes_z hz' g.val).mpr (g.val.commutes z)⟩
    exact congrFun e ⟨g.val, hg⟩
  have hb := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥T), Fintype.card_coe] at hb
  exact hb.trans hbound

open Classical in
private lemma decomposition_bound {z : K} (hz : IsPrimitiveRoot z p) (δ : Prop)
    (ha : ∀ i, a i ^ p = algebraMap K M (x i).val)
    (hχ : ∀ i (g : Gal(M/K)), g (a i) = (algebraMap K M z) ^ (χ i (.ofMul g)).val * a i)
    (hx : ¬δ → ∀ i, ∃ c : Multiplicative ℤ, v.valuationOfNeZero (x i) = c ^ p) :
    Nat.card (Set.range fun i => fun g : MulAction.stabilizer Gal(M/K) w.asIdeal =>
      χ i (.ofMul g.val)) ≤
      p ^ (absoluteIndex p v * absoluteDegree p v + (if δ then 1 else 0) + 1) := by
  classical
  obtain ⟨g, hg⟩ := decomp_generator v w
  let c (i) (k : MulAction.stabilizer Gal(M/K) w.asIdeal) := χ i (.ofMul k.val)
  let b (i) (k : w.asIdeal.inertia Gal(M/K)) := χ i (.ofMul k.val)
  choose s hs using fun t : Set.range c => t.2
  let f (t : Set.range c) := (Set.rangeFactorization b (s t), χ (s t) (.ofMul g))
  have hi : Function.Injective f := by
    intro t u e
    have e₁ : b (s t) = b (s u) := congrArg Subtype.val (congrArg Prod.fst e)
    have e₂ : χ (s t) (.ofMul g) = χ (s u) (.ofMul g) := congrArg Prod.snd e
    apply Subtype.ext
    rw [← hs t, ← hs u]
    funext k
    obtain ⟨n, hn⟩ := hg k.val k.2
    have h := congrFun e₁ ⟨_, hn⟩
    change χ (s t) (.ofMul (k.val * (g ^ n)⁻¹)) = χ (s u) (.ofMul (k.val * (g ^ n)⁻¹)) at h
    rw [ofMul_mul, ofMul_inv, ofMul_pow, map_add, map_add, map_neg, map_neg, map_nsmul,
      map_nsmul, e₂, add_left_inj] at h
    exact h
  have he := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod, Nat.card_zmod] at he
  rw [pow_succ]
  exact he.trans (Nat.mul_le_mul_right _ (inertia_bound v w x a χ hz δ ha hχ hx))

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The global bound for Kummer classes satisfying the cyclic valuation conditions -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Local Saturation IntermediateField
open scoped Pointwise

variable {K L M : Type} [Field K] [Field L] [Field M] [NumberField K] [NumberField L]
  [NumberField M] [Algebra K L] [Algebra K M] [IsGalois K L] [IsGalois K M]
  {p : ℕ} [Fact p.Prime] {S T : Finset (Place K)} {ι : Type} [Finite ι]

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma get_char {z : K} (hz : IsPrimitiveRoot z p) {a : M} {x : Kˣ}
    (ha : a ^ p = algebraMap K M x.val) :
    ∃ χ : Additive Gal(M/K) →+ ZMod p, ∀ g : Gal(M/K),
      g a = (algebraMap K M z) ^ (χ (.ofMul g)).val * a := by
  have hne : a ≠ 0 := fun h => (map_ne_zero _).mpr x.ne_zero
    (by rw [← ha, h, zero_pow (Fact.out : p.Prime).ne_zero])
  have hz' := hz.map_of_injective (algebraMap K M).injective
  have hf (g : Gal(M/K)) (_ : g (algebraMap K M z) = algebraMap K M z) : g (a ^ p) = a ^ p := by
    rw [ha, g.commutes]
  have he (g t : Gal(M/K)) (ht : t (algebraMap K M z) = algebraMap K M z) :
      t (g a / a ^ (hz'.autToPow K g : ZMod p).val) =
        g a / a ^ (hz'.autToPow K g : ZMod p).val := by
    have e := (fixes_z hz' g).mpr (g.commutes z)
    rw [e, Units.val_one, ZMod.val_one, pow_one]
    have hp : (g a / a) ^ p = 1 := by
      rw [div_pow, ← map_pow, hf g (g.commutes z), div_self (pow_ne_zero _ hne)]
    obtain ⟨j, -, hj⟩ := hz'.eq_pow_of_pow_eq_one hp
    rw [← hj, map_pow, ht]
  obtain ⟨χ, hχ⟩ := character_of_eigenradical K M hz' hne hf he
  exact ⟨χ, fun g => ((eq_div_iff hne).mp (hχ g (g.commutes z))).symm⟩

private lemma radical_layer {z : K} (hz : IsPrimitiveRoot z p) (x : ι → Kˣ) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsGalois K M)
      (a : ι → M) (χ : ι → Additive Gal(M/K) →+ ZMod p),
      (∀ i, a i ^ p = algebraMap K M (x i).val) ∧
      ∀ i (g : Gal(M/K)), g (a i) = (algebraMap K M z) ^ (χ i (.ofMul g)).val * a i := by
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) (x i).val) (Fact.out : p.Prime).pos
  let N := adjoin K (Set.range w)
  let M := normalClosure K N (AlgebraicClosure K)
  have : FiniteDimensional K N :=
      finiteDimensional_adjoin fun t _ => Algebra.IsIntegral.isIntegral t
  have : FiniteDimensional K M := by unfold M; infer_instance
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois K M :=
      { to_isSeparable := inferInstance, to_normal := by unfold M; infer_instance }
  let a (i) : M := ⟨w i, le_normalClosure N (subset_adjoin _ _ (Set.mem_range_self i))⟩
  have ha (i) : a i ^ p = algebraMap K M (x i).val := by
    apply (algebraMap M (AlgebraicClosure K)).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hw i
  choose χ hχ using fun i => get_char hz (x := x i) (ha i)
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, a, χ, ha, hχ⟩

private lemma sum_absolute (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
    (S : Finset (Place K)) :
    ∑ v ∈ S, absoluteIndex p v * absoluteDegree p v ≤ Module.finrank ℚ K := by
  classical
  have h := sum_localWeight_le K p S
  unfold localWeight weight at h
  rw [Finset.sum_add_distrib, add_le_add_iff_right] at h
  refine le_trans (Finset.sum_le_sum (fun v _ => ?_)) h
  unfold absoluteIndex absoluteDegree
  split <;> simp

open Classical in
private lemma total_slots (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p) (L : Type)
    [Field L] [Algebra K L] (S : Finset (Place K)) :
    (∑ v ∈ S, (absoluteIndex p v * absoluteDegree p v + (if Split L v then 1 else 0) + 1)) +
      (bad L S).card ≤ (Fintype.card (InfinitePlace K) + S.card) * 2 := by
  classical
  have hc : (bad L S).card = ∑ v ∈ S, if ¬Split L v then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; rfl
  rw [hc, ← Finset.sum_add_distrib]
  calc
    _ = ∑ v ∈ S, (absoluteIndex p v * absoluteDegree p v + 2) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : Split L v <;> simp [h]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, add_mul, twice_infinite ho hz]
      exact Nat.add_le_add_right (sum_absolute K p S) _

open Classical in
private lemma second_count (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p) (h : Large S)
    (hd : Disjoint S T) (hi : IndependentAt p S T)
    (hS : ∀ v : Place K, v ∉ S → v.valuation K (p : K) = 1)
    (L : Type) [Field L] [Algebra K L]
    (x : ι → Kˣ) (hx : ∀ i, x i ∈ SU K (S ∪ T))
    (hu : ∀ v ∈ S, ¬Split L v → ∀ i, ∃ c : Multiplicative ℤ, v.valuationOfNeZero (x i) = c ^ p)
    (hdist : ∀ i j, x i / x j ∈ pPowers p (SU K (S ∪ T)) → i = j) :
    Nat.card ι * p ^ (bad L S).card ≤ p ^ ((Fintype.card (InfinitePlace K) + S.card) * 2) := by
  classical
  obtain ⟨M, _, _, _, _, a, χ, ha, hχ⟩ := radical_layer hz x
  let c (v : Place K) (i) (g : MulAction.stabilizer Gal(M/K) (aboveAt M v).asIdeal) :=
    χ i (.ofMul g.val)
  let f (i) := fun v : S => Set.rangeFactorization (c v.val) i
  have hinj : Function.Injective f := by
    intro i j he
    have hn (k) : a k ≠ 0 := fun e => (map_ne_zero _).mpr (x k).ne_zero
      (by rw [← ha k, e, zero_pow (Fact.out : p.Prime).ne_zero])
    apply hdist
    apply local_global ho hz h hd hi hS ((SU K (S ∪ T)).div_mem (hx i) (hx j))
      (a := a i / a j) (by rw [div_pow, ha, ha, Units.val_div_eq_div_val, map_div₀])
    intro v hv g hg
    have e : c v i = c v j := congrArg Subtype.val (congrFun he ⟨v,hv⟩)
    have he' : χ i (.ofMul g) = χ j (.ofMul g) := congrFun e ⟨g,hg⟩
    rw [map_div₀, hχ i, hχ j, he', mul_div_mul_left _ _ (pow_ne_zero _
      ((map_ne_zero _).mpr (hz.ne_zero (Fact.out : p.Prime).ne_zero)))]
  let w := fun v : Place K => absoluteIndex p v * absoluteDegree p v +
    (if Split L v then 1 else 0) + 1
  have hcard : Nat.card ι ≤ p ^ (∑ v ∈ S, w v) := by
    refine (Nat.card_le_card_of_injective f hinj).trans ?_
    rw [Nat.card_pi, ← Finset.sum_attach S w, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun v _ => by
      have := over_lies M v.val
      exact decomposition_bound v.val (aboveAt M v.val) x a χ hz _ ha hχ (hu v.val v.2)
  refine (Nat.mul_le_mul_right _ hcard).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (total_slots ho hz L S)

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end

/-! ## The norm condition in an unramified cyclic Kummer extension of prime degree -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

open NumberField IsDedekindDomain Saturation
open scoped Pointwise

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L] {p : ℕ} [Fact p.Prime] {S T : Finset (Place K)}

private noncomputable def admissible (L : Type) [Field L] [Algebra K L]
    (p : ℕ) (S R : Finset (Place K)) : Subgroup (SU K R) where
  carrier := {x | ∀ v ∈ S, ¬Split L v → ∃ c : Multiplicative ℤ, v.valuationOfNeZero x.val = c ^ p}
  one_mem' := fun v _ _ => ⟨1, by rw [Subgroup.coe_one, map_one, one_pow]⟩
  mul_mem' := by
    intro x y hx hy v hv h
    obtain ⟨b, hb⟩ := hx v hv h
    obtain ⟨c, hc⟩ := hy v hv h
    exact ⟨b*c, by rw [Subgroup.coe_mul, map_mul, hb, hc, mul_pow]⟩
  inv_mem' := by
    intro x hx v hv h
    obtain ⟨b, hb⟩ := hx v hv h
    exact ⟨b⁻¹, by rw [Subgroup.coe_inv, map_inv, hb, inv_pow]⟩

private lemma norms_le (hp : Nat.card Gal(L/K) = p)
    (hu : ∀ w : Place L, w.asIdeal.ramificationIdx (𝓞 K) = 1) (S R : Finset (Place K)) :
    norms L R ≤ admissible L p S R := by
  intro x hx v hv hs
  obtain ⟨y, -, hy⟩ := mem_norms.mp hx
  have e := norm_valuation (aboveAt L v) (fixed_of_not_split L hp v hs) hp hy
  rw [val_inc L v _ (under_aboveAt L v), hu, pow_one] at e
  exact ⟨_, e⟩

omit [Fact p.Prime] in
private lemma pow_mem_norms (hp : Nat.card Gal(L/K) = p) (R : Finset (Place K)) (x : SU K R) :
    x ^ p ∈ norms L R := by
  apply mem_norms.mpr
  refine ⟨inc K L x.val, (mem_above_iff L).mpr x.2, ?_⟩
  simp_rw [fun g => inc_fixed L g x.val]
  rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hp,
    Subgroup.coe_pow, map_pow]

private lemma compare_indices {G : Type} [CommGroup G] {P B N : Subgroup G} {n : ℕ}
    (hp : P.index ≠ 0) (hpn : P ≤ N) (hnb : N ≤ B)
    (hn : N.index ≠ 0) (hu : N.index < p ^ n)
    (hb : P.relIndex B * p ^ n ≤ p * P.index) (x : G) (hx : x ∈ B) (he : x ^ p ∈ N) :
    x ∈ N := by
  have h := Subgroup.relIndex_mul_index (hpn.trans hnb)
  have hpos : 0 < P.relIndex B := Nat.pos_of_ne_zero (left_ne_zero_of_mul (h.trans_ne hp))
  have hle : p ^ n ≤ p * B.index := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rwa [mul_left_comm, h]
  by_contra hnot
  rw [← Subgroup.relIndex_top_right] at hn
  have he' := factor_p hnb le_top hn hx he hnot
  rw [Subgroup.relIndex_top_right, Subgroup.relIndex_top_right] at he'
  exact hu.not_ge (hle.trans he')

open Classical in
private lemma admissible_norm (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p)
    (hp : Nat.card Gal(L/K) = p) (hu : ∀ w : Place L, w.asIdeal.ramificationIdx (𝓞 K) = 1)
    (h : Large S) (hS : ∀ v : Place K, v ∉ S → v.valuation K (p : K) = 1)
    (hd : Disjoint S T) (hi : IndependentAt p S T) (ht : ∀ v ∈ T, Split L v)
    (hc : T.card + 1 = Fintype.card (InfinitePlace K) + S.card) :
    admissible L p S (S ∪ T) ≤ norms L (S ∪ T) := by
  classical
  let R := S ∪ T
  let G := SU K R
  let B := admissible L p S R
  let P := Powers p G
  have hpn : P ≤ norms L R := by
    rintro _ ⟨x, -, rfl⟩
    exact pow_mem_norms hp _ _
  have hP : P.index = p ^ (Fintype.card (InfinitePlace K) + R.card) :=
    (index_subgroup p G).trans (su_slots hz R)
  have hne : P.index ≠ 0 := hP.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have heq : bad L R = bad L S := by
    ext v
    simp only [bad, R, Finset.mem_filter, Finset.mem_union]
    exact ⟨fun hv => ⟨hv.1.resolve_right (mt (ht v) hv.2), hv.2⟩,
      fun hv => ⟨Or.inl hv.1, hv.2⟩⟩
  obtain ⟨hn, hn'⟩ := norm_index ho hz hp (h.mono (show S ⊆ R from Finset.subset_union_left))
    (fun w _ => hu w)
  rw [heq] at hn'
  have hb : P.relIndex B * p ^ (bad L S).card ≤ p * P.index := by
    obtain ⟨r, hr, hs, hcard⟩ := relIndex_reps P B
    have : Finite (G ⧸ P) := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hne)).2
    have hdist (i j) (e : (r i).val / (r j).val ∈ pPowers p G) : i = j := by
      obtain ⟨a, ha, he⟩ := e
      exact hs _ _ ⟨⟨a, ha⟩, Subgroup.mem_top _, Subtype.ext he⟩
    have hbound := second_count ho hz h hd hi hS L (fun i => (r i).val) (fun i => (r i).2)
      (fun v hv hv' i => hr i v hv hv') hdist
    rw [hcard] at hbound
    rw [hP, ← pow_succ']
    have e : Fintype.card (InfinitePlace K) + R.card + 1 =
        (Fintype.card (InfinitePlace K) + S.card) * 2 := by
      unfold R
      rw [Finset.card_union_of_disjoint hd]; omega
    rw [e]
    exact hbound
  intro x hx
  exact compare_indices hne hpn (norms_le hp hu S R) hn hn' hb x hx (pow_mem_norms hp R x)

/-- Let L/K be a Galois extension of number fields of odd prime degree p, unramified at the
finite primes, with K containing a primitive p-th root of unity. A nonzero element of L fixed
by the Galois group is a norm if its multiplicative valuation is a p-th power at every finite
prime fixed by the whole group. -/
public lemma cyclic_norm (ho : Odd p) {z : K} (hz : IsPrimitiveRoot z p)
    (hp : Nat.card Gal(L/K) = p)
    (hu : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P)
    (u : Lˣ) (hf : ∀ g : Gal(L/K), g • u = u)
    (hv : ∀ v : HeightOneSpectrum (𝓞 L),
      (∀ g : Gal(L/K), g • v.asIdeal = v.asIdeal) →
      ∃ a : Multiplicative ℤ, v.valuationOfNeZero u = a ^ p) :
    ∃ y : Lˣ, (∏ g : Gal(L/K), g • y) = u := by
  classical
  have he (w : Place L) : w.asIdeal.ramificationIdx (𝓞 K) = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr (hu _ w.ne_bot)
  obtain ⟨x, rfl⟩ := descends L u hf
  obtain ⟨S₀, h₀⟩ := exists_large K
  let q := Units.mk0 (p : K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  let S := S₀ ∪ (finite_support x).toFinset ∪ (finite_support q).toFinset
  have hx : x ∈ SU K S := mem_SU.mpr fun v h => by
    by_contra h'
    exact h (Finset.mem_union_left _ (Finset.mem_union_right _
      ((finite_support x).mem_toFinset.mpr h')))
  have hS (v : Place K) (h : v ∉ S) : v.valuation K (p : K) = 1 := by
    apply valuation_unit (x := q)
    by_contra h'
    exact h (Finset.mem_union_right _ ((finite_support q).mem_toFinset.mpr h'))
  have h := h₀.mono (show S₀ ⊆ S from Finset.subset_union_left.trans Finset.subset_union_left)
  obtain ⟨T, hd, ht, hi, hc⟩ := auxiliary hz hp (show Outside L S from fun w _ => he w) hS
  let y : SU K (S ∪ T) := ⟨x, su_mono Finset.subset_union_left hx⟩
  have hy : y ∈ admissible L p S (S ∪ T) := by
    intro v _ hns
    have e := hv (aboveAt L v) (fixed_of_not_split L hp v hns)
    rw [val_inc L v _ (under_aboveAt L v), he, pow_one] at e
    exact e
  obtain ⟨b, -, hb⟩ := mem_norms.mp (admissible_norm ho hz hp he h hS hd hi ht hc hy)
  exact ⟨b, hb⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank.NormBound

end
