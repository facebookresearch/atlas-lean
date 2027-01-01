/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Annihilators for the twelfth-power tame symbol at thirteen
-/

namespace TameAnnihilator
open AddSubgroup Finset
private abbrev PlaneZ :=
  ℤ × ℤ

private abbrev inc : ℤ →+ PlaneZ :=
  AddMonoidHom.inl ..

private abbrev snd : PlaneZ →+ ℤ :=
  AddMonoidHom.snd ..

private noncomputable def tri (u v r : ℕ) : AddSubgroup PlaneZ
    where
  carrier := {z | ∃ i j : ℤ, z.1 = u * i + r * j ∧ z.2 = v * j}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨i, j, h, k⟩ ⟨i', j', h', k'⟩
    exact
      ⟨i + i', j + j', by change a.1 + b.1 = _; rw [h, h']; ring, by
        change a.2 + b.2 = _
        rw [k, k']; ring⟩
  neg_mem' := by
    rintro a ⟨i, j, h, k⟩
    exact ⟨-i, -j, by change -a.1 = _; rw [h]; ring, by change -a.2 = _; rw [k]; ring⟩

private lemma intSub (S : AddSubgroup ℤ) : S = zmultiples (S.index : ℤ) := by
  let I : Ideal ℤ := S.toIntSubmodule; let a := Submodule.IsPrincipal.generator I
  have e : zmultiples a = S := by
    rw [← Ideal.span_singleton_toAddSubgroup_eq_zmultiples]
    exact
      congrArg Submodule.toAddSubgroup (Submodule.IsPrincipal.span_singleton_generator I)
  have ix := congrArg AddSubgroup.index e; rw [Int.index_zmultiples] at ix
  rw [← ix, Int.zmultiples_natAbs, e]

private lemma horiz (u v r : ℕ) (hv : 0 < v) :
    (tri u v r).comap inc = zmultiples (u : ℤ) := by
  ext x; rw [Int.mem_zmultiples_iff]
  change (∃ i j : ℤ, x = u * i + r * j ∧ 0 = v * j) ↔ _; constructor
  · rintro ⟨i, j, h, k⟩
    have jz := (mul_eq_zero.mp k.symm).resolve_left (by exact_mod_cast hv.ne')
    exact ⟨i, by simpa [jz] using h⟩
  · rintro ⟨i, e⟩; exact ⟨i, 0, by simpa using e, by ring⟩

private lemma vert (u v r : ℕ) : (tri u v r).map snd = zmultiples (v : ℤ) := by
  ext y; rw [Int.mem_zmultiples_iff]; constructor
  · rintro ⟨⟨x, y⟩, ⟨i, j, h, k⟩, rfl⟩; exact ⟨j, k⟩
  · rintro ⟨j, rfl⟩; exact ⟨(r * j, v * j), ⟨0, j, by simp, rfl⟩, rfl⟩

private lemma idx (S : AddSubgroup PlaneZ) :
    S.index = (S.comap inc).index * (S.map snd).index := by
  have sy : Function.Surjective snd := fun y => ⟨(0, y), rfl⟩
  have incEq : inc.range = snd.ker := by
    ext ⟨x, y⟩
    change (∃ t : ℤ, (t, 0) = (x, y)) ↔ y = 0; simp [eq_comm]
  rw [index_comap, incEq, index_map, AddMonoidHom.range_eq_top.mpr sy, index_top, mul_one,
    ← relIndex_sup_left, relIndex_mul_index le_sup_left]

private lemma idxTri (u v r : ℕ) (hv : 0 < v) : (tri u v r).index = u * v := by
  rw [idx, horiz _ _ _ hv, vert, Int.index_zmultiples, Int.index_zmultiples]; simp

private lemma rep (S : AddSubgroup PlaneZ) (hn : 0 < S.index) :
    let u := (S.comap inc).index
    let v := (S.map snd).index
    ∃ r : ℕ, r < u ∧ S = tri u v r := by
  intro u v; have prod : S.index = u * v := idx S
  have hu : 0 < u := Nat.pos_of_ne_zero (fun e => by simp [e] at prod; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => by simp [e] at prod; omega)
  have hi (x : ℤ) : (x, 0) ∈ S ↔ (u : ℤ) ∣ x := by
    change x ∈ S.comap inc ↔ _
    rw [intSub (S.comap inc), Int.mem_zmultiples_iff]
  have vmem : (v : ℤ) ∈ S.map snd := by rw [intSub (S.map snd)]; exact mem_zmultiples _
  obtain ⟨⟨b, c⟩, bc, eq⟩ := vmem; change c = v at eq; subst c
  let r := (b % (u : ℤ)).toNat
  have pos := Int.emod_nonneg b (by exact_mod_cast hu.ne' : (u : ℤ) ≠ 0)
  have lt := Int.emod_lt_of_pos b (by exact_mod_cast hu : 0 < (u : ℤ))
  have re : (r : ℤ) = b % u := Int.toNat_of_nonneg pos; refine ⟨r, by omega, ?_⟩
  have rv : ((r : ℤ), (v : ℤ)) ∈ S := by
    have h := S.sub_mem bc ((hi _).mpr ⟨b / u, rfl⟩)
    convert h using 1
    ext <;> dsimp <;>
      first
      | omega
      | rw [re, Int.emod_def]
  ext ⟨x, y⟩; constructor
  · intro xy; have ym : y ∈ S.map snd := ⟨(x, y), xy, rfl⟩
    rw [intSub (S.map snd), Int.mem_zmultiples_iff] at ym; obtain ⟨j, hj⟩ := ym
    change y = (v : ℤ) * j at hj; have h0 := S.sub_mem xy (S.zsmul_mem rv j)
    have e : (x, y) - j • ((r : ℤ), (v : ℤ)) = (x - r * j, 0) := by
      ext <;> dsimp <;>
        first
        |
          (solve
            | ring)
        | rw [hj]; ring
    rw [e] at h0; obtain ⟨i, t⟩ := (hi _).mp h0; exact ⟨i, j, by linear_combination t, hj⟩
  · rintro ⟨i, j, h, k⟩
    have e := S.add_mem ((hi _).mpr (dvd_mul_right (u : ℤ) i)) (S.zsmul_mem rv j)
    convert e using 1
    ext <;> dsimp at * <;>
      first
      | linear_combination h
      | linear_combination k

private abbrev Z :=
  ZMod 12

private abbrev V :=
  Z × Z

private def reduce : PlaneZ →+ V :=
  (Int.castAddHom Z).prodMap (Int.castAddHom Z)

private lemma onto : Function.Surjective reduce := by
  rintro ⟨x, y⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y; exact ⟨(a, b), rfl⟩

private def det (x y : PlaneZ) : ℤ :=
  x.1 * y.2 - x.2 * y.1

private lemma orth (S : AddSubgroup PlaneZ) (n : ℕ) (eq : S.index = n) (hn : 0 < n)
    (z : PlaneZ) : z ∈ S ↔ ∀ x ∈ S, (n : ℤ) ∣ det x z := by
  have pos : 0 < S.index := eq ▸ hn; obtain ⟨r, rr, rep'⟩ := rep S pos
  let a : ℕ := (S.comap inc).index; let d : ℕ := (S.map snd).index
  have prod : a * d = n := (idx S).symm.trans eq
  have ad : (a : ℤ) * (d : ℤ) = n := by exact_mod_cast prod
  have da : (d : ℤ) ≠ 0 := by exact_mod_cast (right_ne_zero_of_mul (prod.trans_ne hn.ne'))
  have aa : (a : ℤ) ≠ 0 := by exact_mod_cast (left_ne_zero_of_mul (prod.trans_ne hn.ne'))
  change S = tri a d r at rep'; rw [rep']; constructor
  · rintro ⟨i, j, h, k⟩ x ⟨s, t, f, g⟩; refine ⟨s * j - t * i, ?_⟩; dsimp [det]
    rw [h, k, f, g, ← ad]; ring
  · intro h; obtain ⟨j, ej⟩ := h ((a : ℤ), 0) ⟨1, 0, by simp, by simp⟩
    obtain ⟨i, ei⟩ := h ((r : ℤ), (d : ℤ)) ⟨0, 1, by simp, by simp⟩; dsimp [det] at ej ei
    have zj : z.2 = (d : ℤ) * j := by
      apply mul_left_cancel₀ aa; rw [← mul_assoc, ad]
      simpa using ej
    refine ⟨-i, j, ?_, zj⟩; apply mul_left_cancel₀ da; rw [zj, ← ad] at ei
    linear_combination -ei

private def orient (x y : V) : Z :=
  x.1 * y.2 - x.2 * y.1

private def tame (x y : V) : Z :=
  6 * x.1 * y.1 + x.2 * y.1 - x.1 * y.2

private def shear : V ≃+ V :=
  { toFun := fun x => (x.1, x.2 + 6 * x.1), invFun := fun x => (x.1, x.2 - 6 * x.1),
    left_inv := by intro x; ext <;> simp, right_inv := by intro x; ext <;> simp,
    map_add' := by rintro ⟨a, b⟩ ⟨c, d⟩; ext <;> dsimp; ring }

private lemma annihilator (H : AddSubgroup V) (sz : Nat.card H = 12) (z : V) :
    (∀ x ∈ H, tame x z = 0) ↔ z ∈ H.map shear.toAddMonoidHom := by
  let S := H.comap reduce
  have ix : H.index = 12 := by
    have h := H.card_mul_index
    rw [sz, Nat.card_prod, Nat.card_zmod] at h; omega
  have normal (v : V) : v ∈ H ↔ ∀ x ∈ H, orient x v = 0 := by
    obtain ⟨w, rfl⟩ := onto v; change w ∈ S ↔ _
    rw [orth S 12 ((H.index_comap_of_surjective onto).trans ix) (by decide)]; constructor
    · intro h x hx; obtain ⟨u, rfl⟩ := onto x; have D := h u hx
      have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd (det u w) 12).mpr D
      simpa [orient, det, reduce] using eq
    · intro h u hu; have eq := h (reduce u) hu
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
      simpa [orient, det, reduce] using eq
  have eq (x : V) : tame x z = -orient x (shear.symm z) := by
    dsimp [tame, orient, shear]
    ring
  have r : z ∈ H.map shear.toAddMonoidHom ↔ shear.symm z ∈ H := by
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro h; exact ⟨_, h, shear.apply_symm_apply _⟩
  rw [r, normal]; simp only [eq, neg_eq_zero]

private def sizes : Fin 28 → ℕ :=
  ![1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 12, 12, 12, 12, 12, 12, 12, 12, 12,
    12, 12, 12]

private def shift (i : Fin 28) : ℕ :=
  if i.val < 1 then 0
  else
    if i.val < 3 then i.val - 1
    else
      if i.val < 6 then i.val - 3
      else if i.val < 10 then i.val - 6 else if i.val < 16 then i.val - 10 else i.val - 16

private noncomputable def grid (i : Fin 28) :=
  tri (sizes i) (12 / sizes i) (shift i)

private noncomputable def subgroupAt (i : Fin 28) : AddSubgroup V :=
  (grid i).map reduce

private lemma rightGrid (i : Fin 28) : (subgroupAt i).comap reduce = grid i := by
  have ix : (grid i).index = 12 := by
    rw [grid, idxTri]
    all_goals revert i; decide +kernel
  have ker : reduce.ker ≤ grid i := by
    rintro ⟨a, b⟩ h
    change ((a : Z), (b : Z)) = (0, 0) at h
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 12).mp (congrArg Prod.fst h)
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b 12).mp (congrArg Prod.snd h)
    have h' : (grid i).index • ((c, t) : PlaneZ) ∈ grid i := (grid i).nsmul_index_mem _
    rw [ix] at h'; convert h' using 1; ext <;> simp [hc, ht]
  exact (AddSubgroup.comap_map_eq_self ker)

private lemma gridEnum (H : AddSubgroup V) (sz : Nat.card H = 12) :
    ∃ i : Fin 28, subgroupAt i = H := by
  let S := H.comap reduce
  have ix : S.index = 12 := by
    rw [show S = H.comap reduce from rfl, H.index_comap_of_surjective onto]
    have h := H.card_mul_index; rw [sz, Nat.card_prod, Nat.card_zmod] at h; omega
  obtain ⟨b, hb, e⟩ := rep S (ix ▸ (by decide : 0 < 12))
  let a : ℕ := (S.comap inc).index; let d : ℕ := (S.map snd).index
  have ad : a * d = 12 := (idx S).symm.trans ix
  have da : 0 < d := Nat.pos_of_ne_zero (right_ne_zero_of_mul (ad.trans_ne (by decide)))
  have aa : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (ad.trans_ne (by decide)))
  have bound : a ≤ 12 := Nat.le_of_dvd (by decide) ⟨d, ad.symm⟩
  have eq : d = 12 / a := by rw [← ad, Nat.mul_div_cancel_left _ aa]
  have vals :
    ∀ a : Fin 13,
      ∀ b : Fin 12,
        0 < a.val →
          a.val ∣ 12 → b.val < a.val → ∃ i : Fin 28, sizes i = a.val ∧ shift i = b.val :=
    by decide +kernel
  obtain ⟨i, ai, bi⟩ := vals ⟨a, by omega⟩ ⟨b, by omega⟩ aa ⟨d, ad.symm⟩ hb
  refine ⟨i, ?_⟩; change (grid i).map reduce = H
  rw [show grid i = S by
      change tri (sizes i) (12 / sizes i) (shift i) = _
      rw [ai, bi, ← eq]; exact e.symm]
  exact H.map_comap_eq_self_of_surjective onto

private def members (i : Fin 28) : Finset V :=
  univ.filter
    (fun z : V =>
      12 / sizes i ∣ z.2.val ∧
        (sizes i : ℤ) ∣ (z.1.val : ℤ) - shift i * (z.2.val / (12 / sizes i) : ℕ))

private lemma member (i : Fin 28) (z : V) : z ∈ subgroupAt i ↔ z ∈ members i := by
  let a := sizes i; let d := 12 / a; let b := shift i
  have dp : 0 < d := (by decide +kernel : ∀ i : Fin 28, 0 < 12 / sizes i) i
  let u : PlaneZ := (z.1.val, z.2.val)
  have eq : reduce u = z := by ext <;> simp [u, reduce]
  rw [←
    show u ∈ (subgroupAt i).comap reduce ↔ z ∈ subgroupAt i from
      (show reduce u ∈ subgroupAt i ↔ _ by rw [eq]),
    rightGrid]
  simp only [members, mem_filter, mem_univ, true_and]
  change
    (∃ x y : ℤ, (z.1.val : ℤ) = a * x + b * y ∧ (z.2.val : ℤ) = d * y) ↔
      d ∣ z.2.val ∧ (a : ℤ) ∣ (z.1.val : ℤ) - b * (z.2.val / d : ℕ)
  constructor
  · rintro ⟨x, y, h, k⟩
    have dv : d ∣ z.2.val := by exact_mod_cast (show (d : ℤ) ∣ z.2.val from ⟨y, k⟩)
    have e : (z.2.val : ℤ) = d * ((z.2.val / d : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' dv).symm
    have ey : y = ((z.2.val / d : ℕ) : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast dp.ne' : (d : ℤ) ≠ 0) (k.symm.trans e)
    refine ⟨dv, x, ?_⟩; rw [← ey, h]; ring
  · rintro ⟨dv, x, h⟩
    exact
      ⟨x, (z.2.val / d : ℕ), by linear_combination h, by
        exact_mod_cast (Nat.mul_div_cancel' dv).symm⟩

private lemma subCard (i : Fin 28) : Nat.card (subgroupAt i) = 12 := by
  classical
  let f : (subgroupAt i) ≃ members i := Equiv.subtypeEquivRight (member i)
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (by decide +kernel : ∀ i : Fin 28, (members i).card = 12) i

private lemma subInj : Function.Injective subgroupAt := by
  intro i j h
  apply (by decide +kernel : ∀ i j : Fin 28, members i = members j → i = j) i j; ext z
  rw [← member, ← member, h]

private def fixed (i : Fin 28) : Bool :=
  decide (∀ z ∈ members i, Even z.1.val)

private def cyclicFlag (i : Fin 28) : Bool :=
  decide (∃ z ∈ members i, Nat.Coprime (z.1.val.gcd z.2.val) 12)

private lemma shearEq (z : V) : shear (shear z) = z := by revert z; decide +kernel

private lemma fixedIff (H : AddSubgroup V) (sz : Nat.card H = 12) :
    H.map shear.toAddMonoidHom = H ↔ ∀ x ∈ H, Even x.1.val := by
  constructor
  · intro h x hx
    have all : ∀ y ∈ H, tame y x = 0 := (annihilator H sz x).mpr (by rw [h]; exact hx)
    exact (by decide +kernel : ∀ z : V, tame z z = 0 → Even z.1.val) x (all x hx)
  · intro he; have point : ∀ z : V, Even z.1.val → shear z = z := by decide +kernel
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; change shear y ∈ H; rw [point y (he y hy)]; exact hy
    · intro hx; exact ⟨x, hx, point x (he x hx)⟩

private lemma fixFlag (i : Fin 28) :
    fixed i = true ↔ (subgroupAt i).map shear.toAddMonoidHom = subgroupAt i := by
  rw [fixedIff _ (subCard i)]; simp [fixed, member, Nat.even_iff]

private def order12 (x : V) : Prop :=
  ∀ j : Fin 12, j.val ≠ 0 → j.val • x ≠ 0

private lemma primitive (x : V) : Nat.Coprime (x.1.val.gcd x.2.val) 12 ↔ order12 x := by
  revert x; unfold order12; decide +kernel

private lemma cycFlag (i : Fin 28) :
    cyclicFlag i = true ↔ ∃ x ∈ subgroupAt i, addOrderOf x = 12 := by
  have ord (x : V) : order12 x ↔ addOrderOf x = 12 := by
    have tz : 12 • x = 0 := (by decide +kernel : ∀ v : V, (12 : ℕ) • v = 0) x
    have dv : addOrderOf x ∣ 12 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr tz
    have pos := Nat.pos_of_dvd_of_pos dv (by decide)
    constructor
    · intro h; by_contra ne; have le := Nat.le_of_dvd (by decide : 0 < 12) dv
      exact h ⟨addOrderOf x, by omega⟩ pos.ne' (addOrderOf_nsmul_eq_zero x)
    · intro eq j hj h; have q := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h; rw [eq] at q
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj) j.isLt q
  simp [cyclicFlag, member, primitive, ord]

private def other : Fin 28 → Fin 28 :=
  ![2, 1, 0, 13, 15, 11, 6, 9, 8, 7, 10, 5, 12, 3, 14, 4, 16, 23, 18, 25, 20, 27, 22, 17,
    24, 19, 26, 21]

private lemma swapGrid (i : Fin 28) :
    (subgroupAt i).map shear.toAddMonoidHom = subgroupAt (other i) := by
  ext z
  rw [show z ∈ (subgroupAt i).map shear.toAddMonoidHom ↔ shear z ∈ subgroupAt i by
      constructor
      · rintro ⟨w, m, rfl⟩; change shear (shear w) ∈ _; rw [shearEq]; exact m
      · intro m; exact ⟨_, m, shearEq z⟩,
    member, member]
  exact
    (by decide +kernel :
        ∀ j : Fin 28, ∀ v : V, shear v ∈ members j ↔ v ∈ members (other j))
      i z

private abbrev B :=
  ZMod 6 × ZMod 2

private def basisX (i : Fin 28) : V :=
  if i = 1 then (2, 0) else if i = 10 then (0, 2) else if i = 12 then (2, 2) else (2, 4)

private def basisY (i : Fin 28) : V :=
  if i = 10 then (6, 0) else (0, 6)

private def build (i : Fin 28) (v : B) : V :=
  v.1.val • basisX i + v.2.val • basisY i

private lemma fourCases (i : Fin 28) (h : fixed i = true ∧ cyclicFlag i = false) :
    Nonempty (B ≃+ subgroupAt i) := by
  have can :
    ∀ j : Fin 28,
      fixed j = true ∧ cyclicFlag j = false → j = 1 ∨ j = 10 ∨ j = 12 ∨ j = 14 :=
    by decide +kernel
  have ver (j : Fin 28) (z : j = 1 ∨ j = 10 ∨ j = 12 ∨ j = 14) :
    (∀ v : B, build j v ∈ members j) ∧
      (∀ v w : B, build j (v + w) = build j v + build j w) ∧
        ∀ v w : B, build j v = build j w → v = w :=
    by rcases z with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨mem, add, inj⟩ := ver i (can i h)
  let f : B →+ subgroupAt i :=
    { toFun := fun v => ⟨build i v, (member i _).mpr (mem v)⟩,
      map_zero' := by apply Subtype.ext; simp [build],
      map_add' := fun u v => Subtype.ext (add u v) }
  refine
    ⟨AddEquiv.ofBijective f
        ((Nat.bijective_iff_injective_and_card f).mpr
          ⟨fun u v eq => inj u v (congrArg Subtype.val eq), ?_⟩)⟩
  rw [subCard, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private def base : (ZMod 13)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

private def expHom : Multiplicative Z →* (ZMod 13)ˣ :=
  { toFun := fun x => base ^ x.toAdd.val, map_one' := by decide +kernel,
    map_mul' := by decide +kernel }

private lemma expBij : Function.Bijective expHom := by
  unfold Function.Bijective Function.Injective Function.Surjective; decide +kernel

private noncomputable def logBase : (ZMod 13)ˣ ≃* Multiplicative Z :=
  (MulEquiv.ofBijective expHom expBij).symm

private lemma symbol (a c : ℤ) (u v : (ZMod 13)ˣ) :
    (logBase ((-1) ^ (a * c) * u ^ c / v ^ a)).toAdd =
      tame ((a : Z), (logBase u).toAdd) ((c : Z), (logBase v).toAdd) := by
  have sign : (logBase (-1)).toAdd = 6 := by
    apply Multiplicative.ofAdd.injective
    change logBase (-1) = Multiplicative.ofAdd (6 : Z)
    exact logBase.symm.injective (by rw [logBase.symm_apply_apply]; decide +kernel)
  simp only [map_div, map_mul, map_zpow, toAdd_div, toAdd_mul, toAdd_zpow, zsmul_eq_mul,
    sign, tame, Int.cast_mul]
  ring

private instance thirteenTamePrime : Fact (Nat.Prime 13) :=
  ⟨by decide⟩

private abbrev K :=
  ℚ_[13]

private abbrev dataGroup :=
  Multiplicative ℤ × (ZMod 13)ˣ

private noncomputable def coord : dataGroup →* Multiplicative V
    where
  toFun x := Multiplicative.ofAdd ((x.1.toAdd : Z), (logBase x.2).toAdd)
  map_one' := by apply Multiplicative.toAdd.injective; ext <;> simp
  map_mul' x y := by apply Multiplicative.toAdd.injective; ext <;> simp [toAdd_mul]

private lemma localIso (f : Kˣ →* dataGroup) (ontoF : Function.Surjective f)
    (lift : ∀ u : Kˣ, f u = 1 → ∃ v : Kˣ, v ^ 12 = u) :
    let g := coord.comp f
    ∃ e : (Kˣ ⧸ (powMonoidHom 12 : Kˣ →* Kˣ).range) ≃* Multiplicative V,
      ∀ u : Kˣ, e (QuotientGroup.mk u) = g u := by
  intro g
  have sur : Function.Surjective g := by
    intro v
    obtain ⟨u, hu⟩ :=
      ontoF
        (Multiplicative.ofAdd (v.toAdd.1.val : ℤ),
          logBase.symm (Multiplicative.ofAdd v.toAdd.2))
    refine ⟨u, ?_⟩; apply Multiplicative.toAdd.injective
    change (((f u).1.toAdd : Z), (logBase (f u).2).toAdd) = _; rw [hu]; ext <;> simp
  have ker : g.ker = (powMonoidHom 12 : Kˣ →* Kˣ).range := by
    ext u; constructor
    · intro eq; change g u = 1 at eq
      have a := congrArg (fun z : Multiplicative V => z.toAdd.1) eq
      have b := congrArg (fun z : Multiplicative V => z.toAdd.2) eq
      change ((f u).1.toAdd : Z) = 0 at a; change (logBase (f u).2).toAdd = 0 at b
      obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp a
      have unit : (f u).2 = 1 :=
        logBase.injective (by rw [map_one]; exact congrArg Multiplicative.ofAdd b)
      obtain ⟨v, hv⟩ := ontoF (Multiplicative.ofAdd w, 1)
      have idata : f u = (Multiplicative.ofAdd w, 1) ^ 12 := by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective; change (f u).1.toAdd = 12 • w; rw [hw]
          ring
        · simpa using unit
      have k : f (u / v ^ 12) = 1 := by
        rw [map_div, map_pow, hv, idata]
        exact div_self' _
      obtain ⟨z, hz⟩ := lift (u / v ^ 12) k
      refine ⟨z * v, ?_⟩; change (z * v) ^ 12 = u; rw [mul_pow, hz, div_mul_cancel]
    · rintro ⟨a, rfl⟩; change g (a ^ 12) = 1; rw [map_pow]
      exact (by decide +kernel : ∀ z : Multiplicative V, z ^ 12 = 1) _
  let e :=
    (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective g sur)
  exact ⟨e, fun _ => rfl⟩

private lemma listAll :
    Nat.card { i : Fin 28 // fixed i = true } = 12 ∧
      Nat.card { i : Fin 28 // fixed i = true ∧ cyclicFlag i = true } = 8 ∧
        Nat.card { i : Fin 28 // fixed i = true ∧ cyclicFlag i = false } = 4 ∧
          Nat.card { i : Fin 28 // i < other i } = 8 :=
  by simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

/-- **The tame annihilator involution at thirteen.**
An index-$n$ lattice in the integer plane contains all $n$-multiples. A
vector belongs to it precisely when its determinant with each lattice
vector is divisible by $n$. For twelfth-power classes at thirteen, use the
valuation modulo twelve and the residue logarithm to base two. Use the
surjectivity of the valuation and normalized unit residue together, and
the existence of twelfth roots for principal units. The residue is taken
after dividing by the uniformizer to the valuation power.

For vectors $(a,b),(c,d)$ the logarithm of the tame symbol is
$6ac+bc-ad$ modulo twelve. The term $6ac$ comes from the sign. On the
28 order-twelve subgroups, the right annihilator is the shear sending
$(a,b)$ to $(a,b+6a)$. Its fixed subgroups are exactly those with only
even first coordinates. Twelve are fixed: eight cyclic and four
isomorphic to the product of cyclic groups of orders six and two. The
remaining subgroups form eight exchanged pairs.

Source: Sam Raskin, MIT 18.786, [problem set 3](https://ocw.mit.edu/courses/18-786-number-theory-ii-class-field-theory-spring-2016/291ee7c660151387138619f8a400fc87_MIT18_786S16_pset3.pdf#page=2),
problem 3(b–d), pp. 1–2, and [problem set 1](https://ocw.mit.edu/courses/18-786-number-theory-ii-class-field-theory-spring-2016/2cdadcae15accbbee3bc9e1e1bb12378_MIT18_786S16_pset1.pdf#page=1), problem 2(a–b).
The exercises pose the perfect tame pairing and its sign convention. The
annihilator and subgroup counts at thirteen are derived here. -/
public theorem tame_annihilator_involution_on_order_twelve_subgroups :
    (∀ (S : AddSubgroup (ℤ × ℤ)) (n : ℕ),
        S.index = n →
          0 < n →
            (∀ x : ℤ × ℤ, n • x ∈ S) ∧
              ∀ z : ℤ × ℤ, z ∈ S ↔ ∀ x ∈ S, (n : ℤ) ∣ x.1 * z.2 - x.2 * z.1) ∧
      (let _thirteenTamePrimeLocal : Fact (Nat.Prime 13) := ⟨by decide⟩
        ∃ log : (ZMod 13)ˣ ≃* Multiplicative (ZMod 12),
          (log (ZMod.unitOfCoprime 2 (by decide))).toAdd = 1 ∧
            ∀ f : ℚ_[13]ˣ →* (Multiplicative ℤ × (ZMod 13)ˣ),
              Function.Surjective f →
                (∀ u, f u = 1 → ∃ v : ℚ_[13]ˣ, v ^ 12 = u) →
                  (∀ u,
                      (f u).1.toAdd = u.val.valuation ∧
                        ∃ a : ℤ_[13]ˣ,
                          (a.val : ℚ_[13]) = u.val / (13 : ℚ_[13]) ^ u.val.valuation ∧
                            (f u).2.val = PadicInt.toZMod a.val) →
                    ∃ E :
                      (ℚ_[13]ˣ ⧸ (powMonoidHom 12 : ℚ_[13]ˣ →* ℚ_[13]ˣ).range) ≃*
                        Multiplicative (ZMod 12 × ZMod 12),
                      (∀ u,
                          (E (QuotientGroup.mk u)).toAdd =
                            ((u.val.valuation : ZMod 12), (log (f u).2).toAdd)) ∧
                        ∀ u v : ℚ_[13]ˣ,
                          let a := u.val.valuation
                          let c := v.val.valuation
                          let x := (E (QuotientGroup.mk u)).toAdd
                          let y := (E (QuotientGroup.mk v)).toAdd
                          (log ((-1) ^ (a * c) * (f u).2 ^ c / (f v).2 ^ a)).toAdd =
                            6 * x.1 * y.1 + x.2 * y.1 - x.1 * y.2) ∧
        let V := ZMod 12 × ZMod 12
        let B := ZMod 6 × ZMod 2
        ∃ (H : Fin 28 → AddSubgroup V) (σ : Fin 28 → Fin 28),
          Function.Injective H ∧
            (∀ j, Nat.card (H j) = 12) ∧
              (∀ S : AddSubgroup V, Nat.card S = 12 → ∃ j, H j = S) ∧
                (∀ i, σ (σ i) = i) ∧
                  (∀ i, ∀ z : V, z ∈ H (σ i) ↔ ∃ x ∈ H i, z = (x.1, x.2 + 6 * x.1)) ∧
                    (∀ i,
                        ∀ z : V,
                          z ∈ H (σ i) ↔
                            ∀ x ∈ H i, 6 * x.1 * z.1 + x.2 * z.1 - x.1 * z.2 = 0) ∧
                      (∀ i, σ i = i ↔ ∀ x ∈ H i, Even x.1.val) ∧
                        Nat.card { i // σ i = i } = 12 ∧
                          Nat.card { i // σ i = i ∧ ∃ x ∈ H i, addOrderOf x = 12 } = 8 ∧
                            Nat.card { i // σ i = i ∧ ¬∃ x ∈ H i, addOrderOf x = 12 } =
                                4 ∧
                              (∀ i,
                                  σ i = i →
                                    (¬∃ x ∈ H i, addOrderOf x = 12) →
                                      Nonempty (B ≃+ H i)) ∧
                                Nat.card { i // i < σ i } = 8 := by
  refine ⟨fun S n h hn => ⟨fun x => h ▸ S.nsmul_index_mem x, orth S n h hn⟩, ?_, ?_⟩
  · intro _thirteenTamePrimeLocal; refine ⟨logBase, ?_, ?_⟩
    · change (logBase base).toAdd = 1
      have h : logBase base = Multiplicative.ofAdd 1 :=
        logBase.symm.injective (by rw [logBase.symm_apply_apply]; decide +kernel)
      rw [h]; rfl
    · intro f sur lift data; obtain ⟨e, he⟩ := localIso f sur lift
      have rep (u : Kˣ) :
        (e (QuotientGroup.mk u)).toAdd =
          ((u.val.valuation : Z), (logBase (f u).2).toAdd) :=
        by rw [he]; change (((f u).1.toAdd : Z), _) = _; rw [(data u).1]
      refine ⟨e, rep, ?_⟩; intro u v a c x y; dsimp only [x, y]; rw [rep, rep]
      exact symbol a c (f u).2 (f v).2
  · intro _ _
    have fix (i : Fin 28) : other i = i ↔ fixed i = true := by
      rw [fixFlag, swapGrid]
      exact subInj.eq_iff.symm
    refine
      ⟨subgroupAt, other, subInj, subCard, gridEnum, by decide +kernel, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, listAll.2.2.2⟩
    · intro i z; rw [← swapGrid]; constructor
      · rintro ⟨x, h, rfl⟩; exact ⟨x, h, rfl⟩
      · rintro ⟨x, h, rfl⟩; exact ⟨x, h, rfl⟩
    · intro i z; rw [← swapGrid]; exact (annihilator _ (subCard i) z).symm
    · intro i; rw [fix, fixFlag, fixedIff _ (subCard i)]
    · simpa only [fix] using listAll.1
    · refine
        (Nat.card_congr
              (Equiv.subtypeEquivRight (q := fun i : Fin 28 =>
                fixed i = true ∧ cyclicFlag i = true)
                (fun i => and_congr (fix i) (cycFlag i).symm))).trans
          listAll.2.1
    · refine
        (Nat.card_congr
              (Equiv.subtypeEquivRight (q := fun i : Fin 28 =>
                fixed i = true ∧ cyclicFlag i = false)
                (fun i => and_congr (fix i) ?_))).trans
          listAll.2.2.1
      rw [← cycFlag i]; cases cyclicFlag i <;> decide
    · intro i h n; apply fourCases i; refine ⟨(fix i).mp h, ?_⟩
      cases eq : cyclicFlag i with
      | false => rfl
      | true => exact False.elim (n ((cycFlag i).mp eq))


end TameAnnihilator
