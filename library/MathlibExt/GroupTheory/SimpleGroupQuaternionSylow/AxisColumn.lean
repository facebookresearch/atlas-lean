/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SectionCharacter
public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.QuaternionLocal
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.ColumnTrace
import MathlibExt.RepresentationTheory.CharacterInvEqConj

/-!
# The principal column at an order-four quaternion axis

Average the ordinary column over the odd complement in the centralizer. Conjugating two
members of the same coset forces the conjugator to centralize its common two-part. This bounds
the squared norm of the principal column by four.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb Matrix

open Classical in
private theorem column_count {G : Type} [Group G] [Fintype G] (a b : G) :
    (∑ c : Irr G, Irr.charFun G c a * (starRingEnd ℂ) (Irr.charFun G c b)) =
      ((∑ x : G, if a * x = x * b then 1 else 0 : ℕ) : ℂ) := by
  classical
  have he := trace_left_right_columns (RingHom.id ℂ) (1 : Matrix G G ℂ) Finset.univ (fun i j ↦ by
    by_cases hij : i = j
    · subst j
      simpa only [Matrix.one_apply_eq, RingHom.id_apply, mul_one, mul_inv_cancel, ← sq] using
        (sum_deg_sq G).symm
    · simpa only [Matrix.one_apply_ne hij, RingHom.id_apply, mul_zero] using
        (regular_character_vanishes G (i * j⁻¹) (mt mul_inv_eq_one.mp hij)).symm) a b⁻¹
  have hi (c : Irr G) : Irr.charFun G c b⁻¹ = (starRingEnd ℂ) (Irr.charFun G c b) := by
    simp only [Irr.charFun_eq_repBundle_char, CharacterTheory.char_inv_eq_conj]
  simp only [hi, one_mul, RingHom.id_apply] at he
  rw [← he, Matrix.trace, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases h : a * x = x * b
  · simp [Matrix.diag, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, h]
  · have hh : a * x * b⁻¹ ≠ x := mt mul_inv_eq_iff_eq_mul.mp h
    simp [Matrix.diag, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, hh, h]

open Classical in
/-- **Ordinary column average on a finite family.** For a tuple $(u_i)$ in a finite group $G$,
put $s_\chi=\sum_i\chi(u_i)$. The sum of $|s_\chi|^2$ over all ordinary irreducibles counts
triples $(i,x,j)$ such that $u_i x=xu_j$. Repetitions in the tuple are permitted.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, ordinary column orthogonality (4.33))][dade1971simple]. -/
public theorem ordinary_column_energy {G Y : Type} [Group G] [Fintype G] [Fintype Y] (u : Y → G) :
    ∑ c : Irr G, Complex.normSq (∑ i : Y, Irr.charFun G c (u i)) =
      ((∑ i : Y, ∑ x : G, ∑ j : Y, if u i * x = x * u j then 1 else 0 : ℕ) : ℝ) := by
  classical
  let χ := Irr.charFun G
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Nat.cast_sum, Complex.ofReal_natCast, ← Complex.mul_conj,
    map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := G))]
  apply Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [Nat.cast_sum] using column_count (u i) (u j)

open Classical in
private theorem coset_count_bound {G Y : Type} [Group G] [Fintype G] [Fintype Y] (u : Y → G)
    (hu : Function.Injective u) (p : G) (m : ℕ) (he : ∀ i, u i ^ m = p) :
    (∑ i : Y, ∑ x : G, ∑ j : Y, if u i * x = x * u j then 1 else 0 : ℕ) ≤
      Fintype.card Y * Nat.card (Subgroup.centralizer ({p} : Set G)) := by
  classical
  let C := Subgroup.centralizer ({p} : Set G)
  have hxC (i j : Y) (x : G) (h : u i * x = x * u j) : x ∈ C := by
    have hd : (MulAut.conj x) (u j) = u i := mul_inv_eq_iff_eq_mul.mpr h.symm
    have hpow := congrArg (· ^ m) hd
    rw [← map_pow, he, he, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hpow
    exact Subgroup.mem_centralizer_singleton_iff.mpr hpow
  have hb (i : Y) (x : G) : (∑ j : Y, if u i * x = x * u j then 1 else 0 : ℕ) ≤
      if x ∈ C then 1 else 0 := by
    by_cases hx : x ∈ C
    · rw [ite_eq_left hx, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_le_one.mpr fun j hj l hl ↦ hu (mul_left_cancel
        ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hl).2))
    · simp only [ite_eq_right hx, ite_eq_right (fun h ↦ hx (hxC _ _ _ h)), Finset.sum_const_zero,
        le_refl]
  have hcard : (∑ x : G, if x ∈ C then 1 else 0 : ℕ) = Nat.card C := by
    rw [← Finset.sum_filter, Nat.card_eq_fintype_card]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (p := fun g : G ↦ g ∈ C)
        (by simp) (fun _ ↦ (1 : ℕ))
  calc _ ≤ ∑ _i : Y, ∑ x : G, if x ∈ C then 1 else 0 := Finset.sum_le_sum fun i _ ↦
         Finset.sum_le_sum fun x _ ↦ hb i x
       _ = _ := by simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, C]

/-- **Four as an upper bound for the quaternion-axis column.** Let $G$ have quaternion Sylow
two-subgroup $P\cong Q_8$. For any element $p$ of order four the sum of $|\chi(p)|^2$ over the
principal two-block is at most four. The local odd complement consists of elements commuting
with $p$. Every element of its translate by $p$ has the same power $p$, so conjugators between
two such elements belong to $C_G(p)$. No simplicity or perfectness assumption is needed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, the order-four section, Lemma 14.15 and (14.18)–(14.20))][dade1971simple]. -/
public theorem quaternion_axis_column_bound {G : Type} [Group G] [Fintype G] (P : Sylow 2 G)
    (e : (P : Subgroup G) ≃* QuaternionGroup 2) (p : G) (hp : orderOf p = 4)
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))] :
    ∑ c ∈ principalCongruenceClass G I, Complex.normSq (Irr.charFun G c p) ≤ 4 := by
  classical
  let C := Subgroup.centralizer ({p} : Set G)
  obtain ⟨S, hS, _, K, kn, ho, hcomp, _⟩ := quaternion_axis_centralizer P e p hp
  let f := C.subtype.comp K.subtype
  let u (k : K) := p * f k
  let n := Fintype.card K
  let χ := Irr.charFun G
  let B := principalCongruenceClass G I
  have h4 : p ^ 4 = 1 := hp ▸ pow_orderOf_eq_one p
  have hodd : Odd n := by simpa only [n, Nat.card_eq_fintype_card] using ho
  obtain ⟨s, hs⟩ := hodd
  have hpn : p ^ (n * n) = p := by
    rw [hs, show (2 * s + 1) * (2 * s + 1) = 4 * (s * s + s) + 1 by ring,
      pow_succ, pow_mul, h4, one_pow, one_mul]
  have hu (k : K) : u k ^ (n * n) = p := by
    have hcomm : Commute p (f k) := (Subgroup.mem_centralizer_singleton_iff.mp k.val.property).symm
    have hk : f k ^ n = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    rw [show u k = p * f k from rfl, hcomm.mul_pow, hpn, pow_mul, hk, one_pow, mul_one]
  have hinj : Function.Injective u := fun i j h ↦
    (C.subtype_injective.comp K.subtype_injective) (mul_left_cancel h)
  have hsc : Nat.card S = 4 := by rw [hS, Nat.card_zpowers, ← Subgroup.orderOf_coe, hp]
  have hCcard : Nat.card C = n * 4 := by
    simpa only [hsc, Nat.card_eq_fintype_card, n] using hcomp.card_mul_card.symm
  have hbound := coset_count_bound u hinj p _ hu
  rw [hCcard] at hbound
  let E (c : Irr G) := Complex.normSq (∑ i : K, χ c (u i))
  have hall : (∑ c : Irr G, E c) ≤ (n : ℝ) * (n * 4) := by
    rw [show ∑ c : Irr G, E c = _ from ordinary_column_energy u]
    exact_mod_cast hbound
  have hsub := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
    (fun c _ _ ↦ Complex.normSq_nonneg _) : ∑ c ∈ B, E c ≤ ∑ c, E c).trans hall
  have hv (c : Irr G) (hc : c ∈ B) : E c = (n : ℝ) ^ 2 * Complex.normSq (χ c p) := by
    have hval (i : K) : χ c (u i) = χ c p := principal_char_fourth_power_odd_factor I p h4 K ho i hc
    simp only [E, hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.normSq_mul,
      Complex.normSq_natCast, n, sq]
  rw [Finset.sum_congr rfl hv, ← Finset.mul_sum] at hsub
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp (by
    convert hsub using 1; ring)

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
