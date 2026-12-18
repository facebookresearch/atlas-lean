/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Int.Defs
public import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraph
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Factors
import Mathlib.RingTheory.ZMod.UnitsCyclic
import MathlibExt.NumberTheory.Digits.ExactCoveringSystemDigraphEcsdNegTwoNegTwoCycles

/-!
# Connectivity of exact covering system digraphs with slope −2

For even `a`, the graph with offsets `1, a` is connected exactly when `a - 1` is a
signed power of three. Prime divisors give the obstruction, and a cycle fills the
bounded interval to which inverse edges contract every vertex.

Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 15.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem prime_divisor_eq_three (a : ℤ) (ha : Even a)
    (hc : ∀ x y : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, a]) x y)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ (a - 1).natAbs) : p = 3 := by
  by_contra hp3
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have he : Even (a - 1) := even_iff_two_dvd.mpr (Int.natCast_dvd.mpr hd)
    exact (Int.not_even_iff_odd.mpr (ha.sub_odd odd_one)) he
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have htwo : (-2 : ZMod p) ≠ 0 := by
    rw [neg_ne_zero]
    exact fun h => hp2 ((Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp h) |>.resolve_left hp.ne_one)
  have hthree : (3 : ZMod p) ≠ 0 := by
    exact fun h => hp3 ((Nat.dvd_prime Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 p).mp h) |>.resolve_left hp.ne_one)
  have ha0 : (a : ZMod p) = 1 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - 1) p).mpr
      (Int.natCast_dvd.mpr hd)
    push_cast at hz
    exact sub_eq_zero.mp hz
  have step (x y : ℤ) (h : ecsdAdj ![-2, -2] ![1, a] x y) :
      (3 * (x : ZMod p) - 1 = 0) ↔ (3 * (y : ZMod p) - 1 = 0) := by
    have he : 3 * (y : ZMod p) - 1 = -2 * (3 * (x : ZMod p) - 1) := by
      rcases (ecsdAdj_two _ _ _ _ _ _).mp h with rfl | rfl <;>
        push_cast <;> try rw [ha0]
      all_goals ring
    rw [he, mul_eq_zero, or_iff_right htwo]
  have inv (x y : ℤ) (h : Relation.EqvGen (ecsdAdj ![-2, -2] ![1, a]) x y) :
      (3 * (x : ZMod p) - 1 = 0) ↔ (3 * (y : ZMod p) - 1 = 0) := by
    induction h with
    | rel x y h => exact step x y h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  let x : ℤ := ((3 : ZMod p)⁻¹).val
  have hx : 3 * (x : ZMod p) - 1 = 0 := by
    dsimp [x]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val, mul_inv_cancel₀ hthree, sub_self]
  have hz := (inv 0 x (hc 0 x)).mpr hx
  norm_num at hz

private theorem connected_to_interval (a : ℤ) (ha : Even a) (ha2 : 2 ≤ a) (x : ℤ) :
    ∃ y : ℤ, -(a - 1) ≤ 3 * y - 1 ∧ 3 * y - 1 ≤ 2 * (a - 1) ∧
      Relation.EqvGen (ecsdAdj ![-2, -2] ![1, a]) x y := by
  generalize hn : (6 * x - a - 1).natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hb : -(a - 1) ≤ 3 * x - 1 ∧ 3 * x - 1 ≤ 2 * (a - 1)
    · exact ⟨x, hb.1, hb.2, .refl x⟩
    have hm : a % 2 = 0 := Int.even_iff.mp ha
    let b : ℤ := if x % 2 = 0 then a else 1
    let y := (b - x) / 2
    have he : x = -2 * y + b := by
      dsimp [y, b]
      split_ifs <;> omega
    have hadj : ecsdAdj ![-2, -2] ![1, a] y x := by
      rw [ecsdAdj_two]
      dsimp [b] at he
      split_ifs at he
      · exact Or.inr he
      · exact Or.inl he
    have hy : (6 * y - a - 1).natAbs < n := by
      rw [← hn]
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      rcases le_total 0 (6 * x - a - 1) with hx | hx
      · rw [abs_of_nonneg hx]
        rcases le_total 0 (6 * y - a - 1) with hy | hy
        · rw [abs_of_nonneg hy]
          dsimp [b] at he
          split_ifs at he <;> omega
        · rw [abs_of_nonpos hy]
          dsimp [b] at he
          split_ifs at he <;> omega
      · rw [abs_of_nonpos hx]
        rcases le_total 0 (6 * y - a - 1) with hy | hy
        · rw [abs_of_nonneg hy]
          dsimp [b] at he
          split_ifs at he <;> omega
        · rw [abs_of_nonpos hy]
          dsimp [b] at he
          split_ifs at he <;> omega
    obtain ⟨z, hz1, hz2, hyz⟩ := ih _ hy y rfl
    exact ⟨z, hz1, hz2, .trans _ _ _ (.symm _ _ (.rel _ _ hadj)) hyz⟩

private theorem interval_connected (m : ℕ) (x y : ℤ)
    (hx : -(3 ^ (m + 1) : ℤ) ≤ 3 * x - 1 ∧ 3 * x - 1 ≤ 2 * 3 ^ (m + 1))
    (hy : -(3 ^ (m + 1) : ℤ) ≤ 3 * y - 1 ∧ 3 * y - 1 ≤ 2 * 3 ^ (m + 1)) :
    Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 1 + 3 ^ (m + 1)]) x y := by
  let t : ℕ := 3 ^ m
  let d : ℕ := 3 ^ (m + 1)
  let N : ℕ := 3 ^ (m + 2)
  have ht : 0 < t := pow_pos (by decide) _
  have hd : (d : ℤ) = 3 * t := by simp [d, t, pow_succ, mul_comm]
  have hN : (N : ℤ) = 3 * d := by
    change ((3 ^ (m + 1 + 1) : ℕ) : ℤ) = _
    simp [d, pow_succ, mul_comm]
  have hq : ((N : ℤ) - 1) / 3 = (d : ℤ) - 1 := by omega
  have ho : orderOf (-2 : ZMod N) = d := by
    have hh := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) (-1)
      (by norm_num) (m + 1)
    norm_num at hh
    exact hh
  let z : ℕ → ℤ := fun k => (-(-2) ^ k + ((d : ℤ) - 1)) % N - ((d : ℤ) - 1)
  let c := (List.range d).map z
  let f : ℤ → ℤ := fun v => (v + 1) / 3
  have hcycle : IsDigraphCycle (ecsdAdj ![-2, -2] ![0, (N : ℤ)]) c := by
    have hh := (ecsd_neg_two_neg_two_cycles N (show Odd N from (by decide : Odd (3 : ℕ)).pow))
      |>.2.2.2.2.2.1 (-1) (by omega) (by omega) (by decide) (by omega)
    have hg : Int.gcd (N : ℤ) (-1) = 1 := by rw [Int.gcd_neg, Int.gcd_one_right]
    rw [hg, Nat.div_one, ho] at hh
    simpa only [hq, neg_one_mul, c, z] using hh
  have info (v : ℤ) (hv : v ∈ c) :
      v = 3 * f v - 1 ∧ 1 - (t : ℤ) ≤ f v ∧ f v ≤ 2 * t := by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    have hpow : (-2 : ℤ) ^ k ≡ 1 [ZMOD 3] := by
      simpa using (show (-2 : ℤ) ≡ 1 [ZMOD 3] by decide).pow k
    have hmod : z k ≡ -1 [ZMOD 3] := by
      have hh := (Int.mod_modEq (-(-2) ^ k + ((d : ℤ) - 1)) (N : ℤ)).sub_right
        ((d : ℤ) - 1)
      have hh' : z k ≡ -(-2) ^ k [ZMOD 3] := by
        exact (Int.ModEq.of_dvd (by omega : (3 : ℤ) ∣ (N : ℤ))
          (by simpa only [add_sub_cancel_right] using hh))
      exact hh'.trans hpow.neg
    have hz : (z k + 1) % 3 = 0 := by
      change z k % 3 = (-1 : ℤ) % 3 at hmod
      omega
    have hdiv := Int.ediv_mul_add_emod (z k + 1) 3
    have hb0 := Int.emod_nonneg (-(-2) ^ k + ((d : ℤ) - 1)) (by omega : (N : ℤ) ≠ 0)
    have hb1 := Int.emod_lt_of_pos (-(-2) ^ k + ((d : ℤ) - 1)) (by omega : 0 < (N : ℤ))
    have hzdef : z k = (-(-2) ^ k + ((d : ℤ) - 1)) % N - ((d : ℤ) - 1) := rfl
    dsimp only [f]
    constructor
    · omega
    · omega
  have hnodup : (c.map f).Nodup := hcycle.2.1.map_on (by
    intro v hv w hw he
    have hv' := (info v hv).1
    have hw' := (info w hw).1
    omega)
  have hsub : (c.map f).toFinset ⊆ Finset.Icc (1 - (t : ℤ)) (2 * t) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.mem_Icc.mpr (info w hw).2
  have hcard : (Finset.Icc (1 - (t : ℤ)) (2 * t)).card = d := by
    rw [Int.card_Icc]
    omega
  have heq : (c.map f).toFinset = Finset.Icc (1 - (t : ℤ)) (2 * t) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, List.toFinset_card_of_nodup hnodup]
    simp [c]
  have hchain : (c.map f).IsChain
      (ecsdAdj ![-2, -2] ![1, 1 + 3 ^ (m + 1)]) := by
    apply (List.isChain_map f).mpr
    apply hcycle.2.2.left_of_append.imp_of_mem_imp
    intro v w hv hw he
    have hv' := (info v hv).1
    have hw' := (info w hw).1
    rw [ecsdAdj_two] at he ⊢
    rcases he with he | he
    · exact Or.inl (by omega)
    · exact Or.inr (by change f w = -2 * f v + (1 + (d : ℤ)); omega)
  have hp := (hchain.imp (fun _ _ h => Relation.EqvGen.rel _ _ h)).pairwise
  have hxm : x ∈ c.map f := by
    apply List.mem_toFinset.mp
    rw [heq]
    apply Finset.mem_Icc.mpr
    have hdc : (3 : ℤ) ^ (m + 1) = d := by simp [d]
    rw [hdc] at hx
    omega
  have hym : y ∈ c.map f := by
    apply List.mem_toFinset.mp
    rw [heq]
    apply Finset.mem_Icc.mpr
    have hdc : (3 : ℤ) ^ (m + 1) = d := by simp [d]
    rw [hdc] at hy
    omega
  exact hp.forall_of_forall_of_flip (fun v _ => .refl v)
    (hp.imp (fun h => Relation.EqvGen.symm _ _ h)) hxm hym

private theorem positive_power_connected (m : ℕ) :
    ∀ x y : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 1 + 3 ^ m]) x y := by
  have ha : Even (1 + (3 : ℤ) ^ m) := odd_one.add_odd (by decide : Odd (3 : ℤ)).pow
  have ha2 : (2 : ℤ) ≤ 1 + 3 ^ m := by
    have hh := pow_pos (by decide : (0 : ℤ) < 3) m
    omega
  intro x y
  obtain ⟨u, hu1, hu2, hxu⟩ := connected_to_interval (1 + 3 ^ m) ha ha2 x
  obtain ⟨v, hv1, hv2, hyv⟩ := connected_to_interval (1 + 3 ^ m) ha ha2 y
  have huv : Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 1 + 3 ^ m]) u v := by
    cases m with
    | zero =>
      have hu : u = 0 ∨ u = 1 := by norm_num at hu1 hu2; omega
      have hv : v = 0 ∨ v = 1 := by norm_num at hv1 hv2; omega
      have he : ecsdAdj ![-2, -2] ![1, (1 + 3 ^ 0 : ℤ)] 0 1 :=
        (ecsdAdj_two _ _ _ _ _ _).mpr (Or.inl (by norm_num))
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact .refl _
      · exact .rel _ _ he
      · exact .symm _ _ (.rel _ _ he)
      · exact .refl _
    | succ m =>
      exact interval_connected m u v ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  exact .trans _ _ _ hxu (.trans _ _ _ huv (.symm _ _ hyv))

private theorem zero_offset_connected (x : ℤ) :
    Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 0]) x 0 := by
  generalize hn : x.natAbs = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hb : -1 ≤ x ∧ x ≤ 1
    · have hx : x = -1 ∨ x = 0 ∨ x = 1 := by omega
      have h01 : ecsdAdj ![-2, -2] ![1, 0] 0 1 := by
        rw [ecsdAdj_two]
        norm_num
      have h1n : ecsdAdj ![-2, -2] ![1, 0] 1 (-1) := by
        rw [ecsdAdj_two]
        norm_num
      rcases hx with rfl | rfl | rfl
      · exact .trans _ _ _ (.symm _ _ (.rel _ _ h1n)) (.symm _ _ (.rel _ _ h01))
      · exact .refl _
      · exact .symm _ _ (.rel _ _ h01)
    let b : ℤ := if x % 2 = 0 then 0 else 1
    let y := (b - x) / 2
    have he : x = -2 * y + b := by
      dsimp [y, b]
      split_ifs <;> omega
    have hadj : ecsdAdj ![-2, -2] ![1, 0] y x := by
      rw [ecsdAdj_two]
      dsimp [b] at he
      split_ifs at he
      · exact Or.inr he
      · exact Or.inl he
    have hy : y.natAbs < n := by
      rw [← hn]
      apply Int.ofNat_lt.mp
      rw [Int.natCast_natAbs, Int.natCast_natAbs]
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          dsimp [b] at he
          split_ifs at he <;> omega
        · rw [abs_of_nonpos hy]
          dsimp [b] at he
          split_ifs at he <;> omega
      · rw [abs_of_nonpos hx]
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]
          dsimp [b] at he
          split_ifs at he <;> omega
        · rw [abs_of_nonpos hy]
          dsimp [b] at he
          split_ifs at he <;> omega
    exact .trans _ _ _ (.symm _ _ (.rel _ _ hadj)) (ih _ hy y rfl)

private theorem negative_power_connected (m : ℕ) :
    ∀ x y : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 1 - 3 ^ m]) x y := by
  cases m with
  | zero =>
    intro x y
    simpa only [pow_zero, sub_self] using Relation.EqvGen.trans x 0 y
      (zero_offset_connected x) (.symm _ _ (zero_offset_connected y))
  | succ m =>
    obtain ⟨e, _⟩ := ecsdAdj_shift_relIso ![-2, -2] ![1, 1 - (3 : ℤ) ^ (m + 1)]
      ((3 : ℤ) ^ m)
    have hrel (u v : ℤ) :
        ecsdAdj ![-2, -2] (fun i => ![1, 1 - (3 : ℤ) ^ (m + 1)] i -
          (![-2, -2] i - 1) * (3 : ℤ) ^ m) u v ↔
        ecsdAdj ![-2, -2] ![1, 1 + 3 ^ (m + 1)] u v := by
      have hh : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by ring
      simp only [ecsdAdj, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> rintro (h | h)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have map (u v : ℤ)
        (h : Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 1 + 3 ^ (m + 1)]) u v) :
        Relation.EqvGen (ecsdAdj ![-2, -2] ![1, 1 - 3 ^ (m + 1)]) (e.symm u) (e.symm v) := by
      induction h with
      | rel u v h => exact .rel _ _ (e.symm.map_rel_iff.mpr ((hrel u v).mpr h))
      | refl u => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
    intro x y
    simpa using map (e x) (e y) (positive_power_connected (m + 1) (e x) (e y))

/-- **Connectivity of $G(-2n + 1, -2n + a)$.** For an even integer $a$, the underlying undirected
graph of $G(-2n + 1, -2n + a)$ is connected iff $a = 1 + 3^m$ or $a = 1 - 3^m$ for some
integer $m \ge 0$.

Source: Dana Neidmann, *Exact Covering System Digraphs of Degree 2 and Non-Standard
Binary Representations of Integers*, INTEGERS 26 (2026), Article A107, Theorem 15
(`integers-2026-A107-thm-15`). -/
public theorem ecsd_one_component_iff (a : ℤ) (ha : Even a) :
    (∀ m n : ℤ, Relation.EqvGen (ecsdAdj ![-2, -2] ![1, a]) m n) ↔
      ∃ m : ℕ, a = 1 + 3 ^ m ∨ a = 1 - 3 ^ m := by
  constructor
  · intro hc
    have hd : (a - 1).natAbs ≠ 0 := by
      intro h
      have h0 := Int.natAbs_eq_zero.mp h
      have h1 : a = 1 := by omega
      subst a
      norm_num at ha
    have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hd
      (fun hp hdiv => prime_divisor_eq_three a ha hc _ hp hdiv)
    refine ⟨(a - 1).natAbs.primeFactorsList.length, ?_⟩
    have hh := Int.natCast_natAbs (a - 1)
    rw [hpow, Nat.cast_pow, Nat.cast_ofNat] at hh
    rcases le_total 0 (a - 1) with h | h
    · rw [abs_of_nonneg h] at hh
      exact Or.inl (by omega)
    · rw [abs_of_nonpos h] at hh
      exact Or.inr (by omega)
  · rintro ⟨m, rfl | rfl⟩
    · exact positive_power_connected m
    · exact negative_power_connected m

end

end MetaMathlibExt
