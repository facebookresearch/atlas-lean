/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib

/-! # Saturated chains ending at a fixed rank-two quotient -/

namespace MetaMathlibExt

open Finset

private abbrev flag (p n : ℕ) (G : Type*) [AddCommGroup G] :=
  { f : Fin n → AddSubgroup G // Monotone f ∧ ∀ i, Nat.card (f i) = p ^ i.val }

private def transport {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (p n : ℕ) :
    flag p n G ≃ flag p n H :=
  let u := e.mapAddSubgroup
  { toFun := fun f ↦
      ⟨u ∘ f.val, u.monotone.comp f.prop.1, fun i ↦
        (Nat.card_congr (e.addSubgroupMap (f.val i)).symm.toEquiv).trans (f.prop.2 i)⟩
    invFun := fun f ↦
      ⟨u.symm ∘ f.val, u.symm.monotone.comp f.prop.1, fun i ↦
        (Nat.card_congr (e.symm.addSubgroupMap (f.val i)).symm.toEquiv).trans (f.prop.2 i)⟩
    left_inv := fun f ↦ Subtype.ext (funext fun i ↦ u.symm_apply_apply (f.val i))
    right_inv := fun f ↦ Subtype.ext (funext fun i ↦ u.apply_symm_apply (f.val i)) }

private def lastGroup {p n : ℕ} {G : Type*} [AddCommGroup G] (f : flag p (n + 1) G) :
    { H : AddSubgroup G // Nat.card H = p ^ n } :=
  ⟨f.val (Fin.last n), f.prop.2 _⟩

private def extendLast {p n : ℕ} {G : Type*} [AddCommGroup G]
    (H : { H : AddSubgroup G // Nat.card H = p ^ n }) (f : flag p n H.val) :
    flag p (n + 1) G :=
  ⟨Fin.snoc (fun i ↦ (f.val i).map H.val.subtype) H.val, by
    intro i j hij;
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc]; exact AddSubgroup.map_subtype_le _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact False.elim (by have := j.isLt; change n ≤ j.val at hij; omega)
      | cast i => simp only [Fin.snoc_castSucc]; exact AddSubgroup.map_mono (f.prop.1 hij),
    by
    intro i;
    induction i using Fin.lastCases with
    | last => simpa using H.prop
    | cast i =>
      rw [Fin.snoc_castSucc]
      exact
        (Nat.card_congr
              ((f.val i).equivMapOfInjective _ H.val.subtype_injective).symm.toEquiv).trans
          (f.prop.2 i)⟩

private noncomputable def peel (p n : ℕ) (G : Type*) [AddCommGroup G] :
    flag p (n + 1) G ≃ (Σ H : { H : AddSubgroup G // Nat.card H = p ^ n }, flag p n H.val) :=
  (Equiv.sigmaFiberEquiv lastGroup).symm.trans <|
    Equiv.sigmaCongrRight fun H ↦
      { toFun := fun ⟨f, h⟩ ↦
          ⟨fun i ↦ (f.val i.castSucc).addSubgroupOf H.val, fun _ _ hij ↦
            AddSubgroup.comap_mono (f.prop.1 (Fin.castSucc_le_castSucc_iff.mpr hij)), fun i ↦
            (Nat.card_congr
                  (AddSubgroup.addSubgroupOfEquivOfLe
                      (show f.val i.castSucc ≤ H.val from
                        h ▸ f.prop.1 (Fin.le_last i.castSucc))).toEquiv).trans
              (f.prop.2 _)⟩
        invFun := fun f ↦
          ⟨extendLast H f, Subtype.ext (by simp only [lastGroup, extendLast, Fin.snoc_last])⟩
        left_inv := by
          rintro ⟨f, h⟩; apply Subtype.ext; apply Subtype.ext; funext i
          induction i using Fin.lastCases with
          | last => simp only [extendLast, Fin.snoc_last]; exact (congrArg Subtype.val h).symm
          | cast i =>
            simp only [extendLast, Fin.snoc_castSucc]
            exact
              AddSubgroup.map_addSubgroupOf_eq_of_le (h ▸ f.prop.1 (Fin.le_last i.castSucc))
        right_inv := by
          intro f; apply Subtype.ext; funext i
          simp only [extendLast, Fin.snoc_castSucc];
          exact AddSubgroup.comap_map_eq_self_of_injective H.val.subtype_injective _ }

private abbrev V (p a b : ℕ) :=
  ZMod (p ^ a) × ZMod (p ^ b)

private def red (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod p :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_left _ _) _

private theorem red_surj (p k : ℕ) : Function.Surjective (red p k) :=
  ZMod.castHom_surjective _

private theorem prod_card (p a b : ℕ) : Nat.card (V p a b) = p ^ (a + b) := by
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, pow_add]

private theorem index_map {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime]
    (H : AddSubgroup G) (h : H.index = p) :
    ∃ f : G →+ ZMod p, Function.Surjective f ∧ f.ker = H := by
  let e :=
    (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card h)).symm.trans
      (ZMod.ringEquivCongr h).toAddEquiv
  let f := e.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  refine ⟨f, e.surjective.comp (QuotientAddGroup.mk'_surjective H), ?_⟩
  ext x; change e (QuotientAddGroup.mk' H x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective]; exact QuotientAddGroup.eq_zero_iff _

private def fL (p a b : ℕ) : V p (a + 1) b →+ ZMod p :=
  (red p a).toAddMonoidHom.comp (AddMonoidHom.fst _ _)

private def fR (p a b : ℕ) (v : ZMod p) : V p (a + 1) (b + 1) →+ ZMod p :=
  (red p b).toAddMonoidHom.comp (AddMonoidHom.snd _ _) -
    (AddMonoidHom.mulLeft v).comp (fL p a (b + 1))

private theorem all_homs {p a b : ℕ} [Fact p.Prime] (f : V p (a + 1) (b + 1) →+ ZMod p)
    (x : V p (a + 1) (b + 1)) : f x = red p a x.1 * f (1, 0) + red p b x.2 * f (0, 1) := by
  obtain ⟨x, y⟩ := x
  have h : (x, y) = x.val • ((1, 0) : V p (a + 1) (b + 1)) + y.val • (0, 1) := by
    ext <;> simp [nsmul_eq_mul]
  conv_lhs => rw [h, map_add, map_nsmul, map_nsmul]
  have redval {k : ℕ} (u : ZMod (p ^ (k + 1))) : red p k u = (u.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, map_natCast]
  simp only [nsmul_eq_mul, redval]

private def hm (p a b : ℕ) : Option (ZMod p) → AddSubgroup (V p (a + 1) (b + 1))
  | none => (fL p a (b + 1)).ker
  | some u => (fR p a b u).ker

private theorem hm_index (p a b : ℕ) (s : Option (ZMod p)) : (hm p a b s).index = p := by
  cases s with
  |
    none =>
    have sur : Function.Surjective (fL p a (b + 1)) := fun t ↦
      let ⟨x, h⟩ := red_surj p a t;
      ⟨(x, 0), h⟩
    rw [hm, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]
  | some
    u =>
    have sur : Function.Surjective (fR p a b u) := by
      intro t;
      obtain ⟨y, h⟩ := red_surj p b t; use (0, y); change red p b y - u * (red p a 0) = t;
      simpa using h
    rw [hm, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr sur,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]

private theorem hm_inj (p a b : ℕ) [Fact p.Prime] : Function.Injective (hm p a b) := by
  have L : ((0, 1) : V p (a + 1) (b + 1)) ∈ hm p a b none := map_zero (red p a)
  have N (v : ZMod p) : ((0, 1) : V p (a + 1) (b + 1)) ∉ hm p a b (some v) := by
    change ¬red p b 1 - v * (red p a 0) = 0; simp
  intro s t h; cases s <;> cases t
  · rfl
  · exact False.elim (N _ (h ▸ L))
  · exact False.elim (N _ (h.symm ▸ L))
  · rename_i x y; congr 1
    obtain ⟨z, hz⟩ := red_surj p b x
    have H : ((1, z) : V p (a + 1) (b + 1)) ∈ hm p a b (some x) := by
      change red p b z - x * (red p a 1) = 0; simp [hz]
    rw [h] at H; change red p b z - y * (red p a 1) = 0 at H; simpa [hz, sub_eq_zero] using H

private theorem hm_onto (p a b : ℕ) [Fact p.Prime] (H : AddSubgroup (V p (a + 1) (b + 1)))
    (h : H.index = p) : ∃ i, hm p a b i = H := by
  obtain ⟨f, sur, rfl⟩ := index_map H h
  let A := f (1, 0); let B := f (0, 1)
  by_cases hb : B = 0
  · have ha : A ≠ 0 := by
      intro h; obtain ⟨x, hx⟩ := sur 1; rw [all_homs] at hx;
      change _ * A + _ * B = 1 at hx; simp [hb, h] at hx
    use none; ext x; change red p a x.1 = 0 ↔ f x = 0
    rw [all_homs]; change _ ↔ _ * A + _ * B = 0; simp [hb, ha]
  · use some (-A / B); ext x; change red p b x.2 - (-A / B) * (red p a x.1) = 0 ↔ f x = 0
    rw [all_homs]; change _ ↔ _ * A + _ * B = 0
    field_simp; constructor <;> intro h <;> linear_combination h

private noncomputable def kerRed (p k : ℕ) [Fact p.Prime] :
    ZMod (p ^ k) ≃+ (red p k).toAddMonoidHom.ker := by
  let f := (red p k).toAddMonoidHom
  have e : f.ker.index = p := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (red_surj p k),
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, Nat.card_zmod]
  have h := f.ker.index_mul_card
  rw [e, Nat.card_zmod] at h
  have h := h.trans (show p ^ (k + 1) = p * p ^ k by ring)
  let c := Nat.eq_of_mul_eq_mul_left (Fact.out (p := p.Prime)).pos h
  exact (ZMod.ringEquivCongr c.symm).toAddEquiv.trans (zmodAddCyclicAddEquiv inferInstance)

private noncomputable def typeL (p a b : ℕ) [Fact p.Prime] : V p a b ≃+ (fL p a b).ker :=
  ((kerRed p a).prodCongr (AddEquiv.refl _)).trans
    { toFun := fun x ↦ ⟨(x.1.val, x.2), x.1.prop⟩
      invFun := fun x ↦ (⟨x.val.1, x.prop⟩, x.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

private noncomputable def typeR (p a b : ℕ) [Fact p.Prime] (ba : b ≤ a) (v : ZMod p) :
    V p (a + 1) b ≃+ (fR p a b v).ker := by
  let π := ZMod.castHom (Nat.pow_dvd_pow p (Nat.succ_le_succ ba)) (ZMod (p ^ (b + 1)))
  let T := (AddMonoidHom.mulLeft (v.val : ZMod (p ^ (b + 1)))).comp π.toAddMonoidHom
  have h (x : ZMod (p ^ (a + 1))) : red p b (T x) = v * red p a x := by
    change red p b ((v.val : ZMod (p ^ (b + 1))) * π x) = _
    rw [map_mul, map_natCast, ZMod.natCast_zmod_val]; congr 1
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  refine ((AddEquiv.refl _).prodCongr (kerRed p b)).trans ?_
  refine
    { toFun := fun x ↦ ⟨(x.1, T x.1 + x.2.val), ?_⟩
      invFun := fun x ↦ (x.val.1, ⟨x.val.2 - T x.val.1, ?_⟩)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · change red p b (T x.1 + x.2.val) - v * red p a x.1 = 0
    rw [map_add, h, show red p b x.2.val = 0 from x.2.prop]; ring
  · change red p b (x.val.2 - T x.val.1) = 0
    rw [map_sub, h]; exact x.prop
  · rintro ⟨x, y⟩; ext <;> simp
  · intro x; apply Subtype.ext; exact Prod.ext rfl (by simp)
  · intro x y; apply Subtype.ext; exact Prod.ext rfl (by simp; abel)

private theorem card_hm (p a b : ℕ) [Fact p.Prime] (s : Option (ZMod p)) :
    Nat.card (hm p a b s) = p ^ (a + b + 1) := by
  have h := (hm p a b s).index_mul_card; rw [hm_index, prod_card] at h
  apply Nat.eq_of_mul_eq_mul_left (Fact.out (p := p.Prime)).pos
  rw [h, show a + 1 + (b + 1) = (a + b + 1) + 1 by omega, pow_succ, mul_comm]

private noncomputable def charts (p a b : ℕ) [Fact p.Prime] :
    Option (ZMod p) ≃
      { H : AddSubgroup (V p (a + 1) (b + 1)) // Nat.card H = p ^ (a + b + 1) } :=
  Equiv.ofBijective (fun s ↦ ⟨hm p a b s, card_hm _ _ _ _⟩)
    ⟨fun _ _ h ↦ hm_inj _ _ _ (congrArg Subtype.val h),
      by
      rintro ⟨H, hH⟩; have w := H.index_mul_card
      rw [hH, prod_card] at w
      have w := w.trans (show p ^ (a + 1 + (b + 1)) = p ^ (a + b + 1) * p by ring)
      obtain ⟨i, e⟩ :=
        hm_onto p a b H
          (Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out (p := p.Prime)).pos _)
            (w.trans (Nat.mul_comm _ _)))
      exact ⟨i, Subtype.ext e⟩⟩

private noncomputable def C (p a b : ℕ) :=
  Nat.card (flag p (a + b) (V p a b))

private theorem recurrence (p a b : ℕ) [Fact p.Prime] (ba : b ≤ a) :
    C p (a + 1) (b + 1) = C p a (b + 1) + p * C p (a + 1) b := by
  classical
  let n := a + b + 1
  have eq : a + 1 + (b + 1) = n + 1 := by dsimp [n]; omega
  let W (s : Option (ZMod p)) := flag p n (hm p a b s)
  have E :
    Nat.card
        (Σ H : { H : AddSubgroup (V p (a + 1) (b + 1)) // Nat.card H = p ^ n },
          flag p n H.val) =
      Nat.card (Σ s : Option (ZMod p), W s) :=
    Nat.card_congr (Equiv.sigmaCongrLeft (β := fun H ↦ flag p n H.val) (charts p a b)).symm
  rw [C, eq, Nat.card_congr (peel p n _), E, Nat.card_sigma, Fintype.sum_option]
  have l : Nat.card (W none) = C p a (b + 1) := by
    rw [C, show a + (b + 1) = n by dsimp [n]; omega];
    exact Nat.card_congr (transport (typeL p a (b + 1)).symm p n)
  have rr (v) : Nat.card (W (some v)) = C p (a + 1) b := by
    rw [C, show a + 1 + b = n by dsimp [n]; omega];
    exact Nat.card_congr (transport (typeR p a b ba v).symm p n)
  simp only [l, rr, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id]

private theorem swap (p a b : ℕ) : C p a b = C p b a := by
  rw [C, C, Nat.add_comm b a];
  exact Nat.card_congr (transport AddEquiv.prodComm p (a + b))

private theorem bottom (p a : ℕ) [Fact p.Prime] : C p a 0 = 1 := by
  let sub : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  let e : V p a 0 ≃+ ZMod (p ^ a) :=
    { toFun := Prod.fst
      invFun := fun x ↦ (x, 0)
      left_inv := fun x ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [C, Nat.add_zero, Nat.card_congr (transport e p a)]
  let H (i : Fin a) := AddSubgroup.zmultiples ((p : ZMod (p ^ a)) ^ (a - i.val))
  have sz (i) : Nat.card (H i) = p ^ i.val := by
    have hp := Fact.out (p := p.Prime)
    dsimp only [H];
    rw [Nat.card_zmultiples, ← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne_zero),
      Nat.gcd_eq_right (Nat.pow_dvd_pow _ (Nat.sub_le _ _)),
      Nat.pow_div (Nat.sub_le _ _) hp.pos, Nat.sub_sub_self i.isLt.le]
  have mn : Monotone H := fun i j e ↦
    (IsAddCyclic.addSubgroup_le_iff_card_dvd).mpr (by rw [sz, sz]; exact Nat.pow_dvd_pow p e)
  let inhabitedFlag : Nonempty (flag p a (ZMod (p ^ a))) := ⟨⟨H, mn, sz⟩⟩
  let subsingletonFlag : Subsingleton (flag p a (ZMod (p ^ a))) :=
    ⟨fun f g ↦
      Subtype.ext
        (funext fun i ↦
          IsAddCyclic.addSubgroup_eq_iff_card_eq.mpr ((f.prop.2 i).trans (g.prop.2 i).symm))⟩
  exact Nat.card_unique

private def weight (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => (n.choose (i + 1) : ℤ) - n.choose i

private def pol (p n b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (b + 1), weight n i * (p : ℤ) ^ i

private theorem weight_add (n i : ℕ) :
    weight (n + 1) (i + 1) = weight n (i + 1) + weight n i := by
  cases i with
  | zero => simp [weight, Nat.choose_succ_succ]
  | succ i => simp only [weight, Nat.choose_succ_succ, Nat.cast_add]; ring

private theorem pol_add (p n b : ℕ) :
    pol p (n + 1) (b + 1) = pol p n (b + 1) + (p : ℤ) * pol p n b := by
  unfold pol
  rw [Finset.sum_range_succ' (fun i ↦ weight (n + 1) i * (p : ℤ) ^ i),
    Finset.sum_range_succ' (fun i ↦ weight n i * (p : ℤ) ^ i), Finset.mul_sum]
  simp only [weight_add, show ∀ k, weight k 0 = 1 from fun _ ↦ rfl, pow_zero, mul_one]
  rw [add_right_comm _ 1, ← Finset.sum_add_distrib]; congr 1
  apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring

private theorem pol_edge (p b : ℕ) : pol p (b + b + 1) (b + 1) = pol p (b + b + 1) b := by
  unfold pol; rw [Finset.sum_range_succ];
  suffices weight (b + b + 1) (b + 1) = 0 by simp [this]
  have h := Nat.choose_symm (show b ≤ b + b + 1 by omega)
  rw [show b + b + 1 - b = b + 1 by omega] at h; simp [weight, h]

private theorem closed (p a b : ℕ) [Fact p.Prime] (ba : b ≤ a) :
    (C p a b : ℤ) = pol p (a + b) b := by
  cases b with
  | zero => rw [bottom]; simp [pol, weight]
  | succ b =>
    cases a with
    | zero => omega
    | succ a =>
      have hab : b ≤ a := by omega
      rw [recurrence _ _ _ hab, Nat.cast_add, Nat.cast_mul, closed p (a + 1) b (by omega)]
      have A : a + 1 + b = a + b + 1 := by omega
      have B : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
      rw [A, B, pol_add]
      congr 1
      by_cases h : b + 1 ≤ a
      · exact closed p a (b + 1) h
      · have e : a = b := by omega
        subst a
        rw [swap, closed p (b + 1) b (by omega), pol_edge]; congr 1
termination_by a + b


/-- **Saturated Hecke chains with a fixed rank-two quotient**

Fix a prime and two lattices, one contained in the other, whose quotient is a product of cyclic
groups of orders given by two powers of that prime. The number of chains between them having
index equal to the prime at every step depends only on the two exponents. If the larger is a and
the smaller is b, the coefficient of the i-th prime power is the difference of two adjacent
binomial coefficients in degree a+b, from i=0 through b, with constant coefficient one.
The final lattice in the increasing chain is implicit. The conclusion also holds for additive
abelian groups with the same supplied quotient.

Source: Paul Garrett, [Distribution of determinant powers on p-adic matrices](https://www-users.cse.umn.edu/~garrett/m/v/det_power_distn.pdf#page=4),
§0.6, pp. 4–5, for the index-prime correspondence. The polynomial counts complete chains rather
than just the possible first intermediate lattices and is derived here. -/
public theorem saturated_hecke_chains_with_fixed_rank_two_quotient (p a b : ℕ) [Fact p.Prime]
    (ba : b ≤ a) {Λ : Type*} [AddCommGroup Λ] (L : AddSubgroup Λ)
    (e : (Λ ⧸ L) ≃+ (ZMod (p ^ a) × ZMod (p ^ b))) :
    let π := QuotientAddGroup.mk' L
    let chains :=
      { f : Fin (a + b) → Set.Ici L //
        Monotone f ∧ ∀ i, Nat.card ((f i).val.map π) = p ^ i.val }
    (Nat.card chains : ℤ) =
      ∑ i ∈ Finset.range (b + 1),
        ((if i = 0 then 1 else (((a + b).choose i : ℤ) - (a + b).choose (i - 1))) *
          (p : ℤ) ^ i) := by
  intro π chains
  let u := QuotientAddGroup.comapMk'OrderIso L
  let t : chains ≃ flag p (a + b) (Λ ⧸ L) :=
    { toFun := fun f ↦ ⟨u.symm ∘ f.val, u.symm.monotone.comp f.prop.1, f.prop.2⟩
      invFun := fun f ↦
        ⟨u ∘ f.val, u.monotone.comp f.prop.1, fun i ↦ by
          change Nat.card (u.symm (u (f.val i))) = _; rw [u.symm_apply_apply];
          exact f.prop.2 i⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ u.apply_symm_apply (f.val i))
      right_inv := fun f ↦ Subtype.ext (funext fun i ↦ u.symm_apply_apply (f.val i)) }
  rw [Nat.card_congr (t.trans (transport e p (a + b)))]
  change (C p a b : ℤ) = _; rw [closed _ _ _ ba]; apply Finset.sum_congr rfl
  intro i _; cases i <;> simp [weight]

end MetaMathlibExt
