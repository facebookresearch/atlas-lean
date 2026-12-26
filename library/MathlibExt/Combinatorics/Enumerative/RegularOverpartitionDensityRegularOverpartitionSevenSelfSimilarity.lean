/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.RegularOverpartition
import MathlibExt.Combinatorics.Enumerative.RegularOverpartitionSeven
import MathlibExt.NumberTheory.SumSquares.RepresentationCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Self-similarity of 7-regular overpartition counts

For natural numbers `n` and `k`, scaling `4 * n + 3` by `7 ^ (2 * k)` leaves the number of
7-regular overpartitions unchanged modulo seven.

## References

* [Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*
  (Theorem 7)][muruganFathima2025regular]
-/

open Matrix

namespace MetaMathlibExt

private abbrev V (R : Type*) := Fin 6 → R
private abbrev M := Matrix (Fin 6) (Fin 6) ℤ
private abbrev F := ZMod 7
private instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private def red (x : V ℤ) : V F := fun i => x i
private def mag (x : F) : Fin 4 :=
  ⟨x.valMinAbs.natAbs, by rw [ZMod.valMinAbs_natAbs_eq_min]; have := x.val_lt; omega⟩
private def sign (x : F) : ℤ := if x.val ≤ 3 then 1 else -1
private lemma sign_mag (x : F) : (sign x : F) * ((mag x).val : F) = x := by decide +revert
private lemma sign_sq (x : F) : sign x * sign x = 1 := by decide +revert

-- Orthogonal similitudes of norm 49 with a prescribed rank-one reduction.
private def NeighborMatrix (u : V F) (B : M) (s : F) : Prop :=
  s ≠ 0 ∧ (∀ i j, B i j = B j i) ∧
  (∀ i j, ∑ l, B i l * B l j = if i = j then 49 else 0) ∧
  ∀ i j, (B i j : F) = s * u i * u j

-- Scale the direction so its centered representative has squared norm 7 or 14 when possible.
private def liftAt (v : V (Fin 4)) (t : ℤ) : V ℤ := fun i =>
  ((t : F) * ((v i).val : F)).valMinAbs
private def shortNorm (v : V (Fin 4)) (t : ℤ) := liftAt v t ⬝ᵥ liftAt v t
private def scaleFor (v : V (Fin 4)) : ℤ :=
  if shortNorm v 1 ≤ 14 then 1 else if shortNorm v 2 ≤ 14 then 2 else
    if shortNorm v 3 ≤ 14 then 3 else 1

-- In the last case the sorted magnitudes are 1,1,2,2,3,3. A second reflection
-- clears the factor two in the denominator of the first reflection.
private def neighbor (v : V (Fin 4)) : M := fun i j =>
  let t := scaleFor v
  let w := liftAt v t
  let d := shortNorm v t
  let a : V ℤ := ![1, -1, 0, 0, 1, -1]
  (if i = j then 7 else 0) -
    (if d = 28 then (w i * w j + 7 * a i * a j) / 2 else 14 / d * w i * w j)
private def multiplier (v : V (Fin 4)) : F :=
  let t := scaleFor v
  ((-(if shortNorm v t = 28 then 4 else 14 / shortNorm v t) * t ^ 2 : ℤ) : F)

private abbrev residues (v : V (Fin 4)) : V F := fun i => (v i).val

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the reflection identities on sorted sextuples of magnitudes in {0,1,2,3}.
private lemma sorted_check (a b c d e f : Fin 4) :
    let v : V (Fin 4) := ![a, b, c, d, e, f]
    a ≤ b → b ≤ c → c ≤ d → d ≤ e → e ≤ f → f ≠ 0 →
    residues v ⬝ᵥ residues v = 0 → NeighborMatrix (residues v) (neighbor v) (multiplier v) := by
  dsimp only
  unfold NeighborMatrix
  simp only [← sub_eq_zero (a := neighbor _ _ _) (b := neighbor _ _ _)]
  decide +revert

private lemma neighbor_transport {v : V F} {B : M} {s : F} (h : NeighborMatrix v B s)
    (p : Equiv.Perm (Fin 6)) (e : V ℤ) (he : ∀ i, e i * e i = 1) :
    NeighborMatrix (fun i => (e i : F) * v (p i)) (fun i j => e i * B (p i) (p j) * e j) s := by
  obtain ⟨hs, hsym, hsq, hred⟩ := h
  refine ⟨hs, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · dsimp only
    rw [hsym (p i) (p j)]
    ring
  · calc
      _ = e i * (∑ l, B (p i) (p l) * B (p l) (p j)) * e j := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l _
        linear_combination (e i * B (p i) (p l) * B (p l) (p j) * e j) * he l
      _ = _ := by
        rw [Equiv.sum_comp p (fun l => B (p i) l * B l (p j)), hsq]
        by_cases hij : i = j
        · subst j
          simp
          linear_combination 49 * he i
        · simp [hij]
  · push_cast
    rw [hred]
    ring

private lemma exists_neighbor (u : V F) (hu : u ≠ 0) (hiso : u ⬝ᵥ u = 0) :
    ∃ (B : M) (s : F), NeighborMatrix u B s := by
  let p := Tuple.sort (mag ∘ u)
  let v := (mag ∘ u) ∘ p
  have hm : Monotone v := Tuple.monotone_sort _
  have he (i) : (sign (u i) : F) * residues v (p.symm i) = u i := by
    simpa [v, residues, Function.comp_def] using sign_mag (u i)
  have hf : v 5 ≠ 0 := by
    intro h
    apply hu
    funext i
    have hv : v (p.symm i) = 0 := bot_unique ((hm (Fin.le_last _)).trans_eq h)
    simpa [residues, hv] using (he i).symm
  have hnorm : residues v ⬝ᵥ residues v = 0 := by
    rw [dotProduct, ← Equiv.sum_comp p.symm, ← hiso]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he i]
    have hs : (sign (u i) : F) * (sign (u i) : F) = 1 := by
      rw [← Int.cast_mul, sign_sq, Int.cast_one]
    linear_combination -(residues v (p.symm i)) ^ 2 * hs
  have hv : ![v 0, v 1, v 2, v 3, v 4, v 5] = v := by funext i; fin_cases i <;> rfl
  have hc := sorted_check (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  dsimp only at hc
  rw [hv] at hc
  have hg := hc (hm (by decide)) (hm (by decide)) (hm (by decide)) (hm (by decide))
    (hm (by decide)) hf hnorm
  exact ⟨_, _, (funext he) ▸
    neighbor_transport hg p.symm (fun i => sign (u i)) (fun i => sign_sq _)⟩

private lemma twice_neighbor {u B s} (h : NeighborMatrix u B s) (x : V ℤ) :
    B *ᵥ (B *ᵥ x) = (49 : ℤ) • x := by
  have hh : B * B = diagonal (fun _ => (49 : ℤ)) := by
    ext i j
    exact h.2.2.1 i j
  rw [mulVec_mulVec, hh]
  ext i
  simp [mulVec_diagonal]

private lemma neighbor_norm {u B s} (h : NeighborMatrix u B s) (x : V ℤ) :
    (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = 49 * (x ⬝ᵥ x) := by
  have ht : Bᵀ = B := Matrix.ext (fun i j => h.2.1 j i)
  have hd := dotProduct_transpose_mulVec B (B *ᵥ x) x
  rwa [ht, twice_neighbor h, dotProduct_smul, smul_eq_mul] at hd

private lemma neighbor_red {u B s} (h : NeighborMatrix u B s) (x : V ℤ) :
    red (B *ᵥ x) = (s * (u ⬝ᵥ red x)) • u := by
  funext i
  simp only [red, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, h.2.2.2,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma red_eq_lift {x y : V ℤ} (h : red x = red y) : ∃ z : V ℤ, x = y + (7 : ℤ) • z := by
  have hd (i) : (7 : ℤ) ∣ x i - y i := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    rw [Int.cast_sub]; exact sub_eq_zero.mpr (congrFun h i)
  choose z hz using hd
  exact ⟨z, funext fun i => by have := hz i; change x i = y i + 7 * z i; omega⟩

-- A primitive vector on the isotropic line lifts through the similitude. Subtract
-- one image with the same residue and use the norm modulo 49 to get orthogonality.
private lemma lift_neighbor {u B s} (h : NeighborMatrix u B s) (hu : u ≠ 0) (x : V ℤ)
    (hn : (49 : ℤ) ∣ x ⬝ᵥ x) {t : F} (ht : t ≠ 0) (hx : red x = t • u) :
    ∃ y : V ℤ, B *ᵥ y = x := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu
  let a := t / (s * u j)
  let e : V ℤ := Pi.single j (a.val : ℤ)
  have he : red e = Pi.single j a := by
    ext i
    by_cases hi : i = j <;> simp [red, e, hi]
  have he' : s * (u ⬝ᵥ red e) = t := by
    rw [he, dotProduct_single]
    dsimp [a]
    field_simp [h.1, hj]
  have hb : red (B *ᵥ e) = t • u := by rw [neighbor_red h, he']
  obtain ⟨z, hz⟩ := red_eq_lift (hx.trans hb.symm)
  have hd : (7 : ℤ) ∣ 2 * ((B *ᵥ e) ⬝ᵥ z) := by
    obtain ⟨m, hm⟩ := hn
    rw [hz, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, neighbor_norm h,
      dotProduct_comm z (B *ᵥ e)] at hm
    simp only [smul_eq_mul] at hm
    exact ⟨m - e ⬝ᵥ e - z ⬝ᵥ z, by linarith⟩
  have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  rw [Int.cast_mul] at hd'
  change _ * (Int.castRingHom F) ((B *ᵥ e) ⬝ᵥ z) = 0 at hd'
  rw [(Int.castRingHom F).map_dotProduct] at hd'
  change _ * (red (B *ᵥ e) ⬝ᵥ red z) = 0 at hd'
  rw [hb, smul_dotProduct, smul_eq_mul] at hd'
  have hz0 : u ⬝ᵥ red z = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hd').resolve_left (by decide))).resolve_left ht
  have hr : red (B *ᵥ z) = red 0 := by
    rw [neighbor_red h, hz0, mul_zero, zero_smul]
    ext i
    simp [red]
  obtain ⟨w, hw⟩ := red_eq_lift hr
  rw [zero_add] at hw
  have hw' := twice_neighbor h z
  rw [hw, mulVec_smul] at hw'
  have hw'' : B *ᵥ w = (7 : ℤ) • z := by
    funext i
    have := congrFun hw' i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    omega
  exact ⟨e + w, by rw [mulVec_add, hw'', ← hz]⟩

open Finset

-- Chevalley–Warning counts both the cone and its intersection with a hyperplane.
private lemma off_plane (y : V F) : 7 ∣ #{u : V F | u ⬝ᵥ u = 0 ∧ u ⬝ᵥ y ≠ 0} := by
  classical
  let Q : MvPolynomial (Fin 6) F := ∑ i, MvPolynomial.X i ^ 2
  let L : MvPolynomial (Fin 6) F := ∑ i, MvPolynomial.X i * MvPolynomial.C (y i)
  have hQ : Q.totalDegree ≤ 2 := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (MvPolynomial.totalDegree_pow _ _).trans (by simp))
  have hL : L.totalDegree ≤ 1 := (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp))
  have eQ (u : V F) : MvPolynomial.eval u Q = u ⬝ᵥ u := by simp [Q, dotProduct, sq]
  have eL (u : V F) : MvPolynomial.eval u L = u ⬝ᵥ y := by simp [L, dotProduct]
  have h₁ := char_dvd_card_solutions (f := Q) 7 (by simp; omega)
  have h₂ := char_dvd_card_solutions_of_add_lt (f₁ := Q) (f₂ := L) 7 (by simp; omega)
  simp only [Fintype.card_subtype, eQ, eL] at h₁ h₂
  have h := card_filter_add_card_filter_not (s := univ.filter (fun u : V F => u ⬝ᵥ u = 0))
    (fun u => u ⬝ᵥ y = 0)
  simp only [filter_filter] at h
  rw [← h] at h₁
  exact (Nat.dvd_add_right h₂).mp h₁

private abbrev Sol (n : ℕ) := ↥(SumSquares.solutions 6 n)
private noncomputable instance solFintype (n : ℕ) : Fintype (Sol n) :=
  (SumSquares.solutions_finite 6 n).fintype
private abbrev aligned (x u : V F) : Prop := ∃ t : F, t ≠ 0 ∧ x = t • u

private lemma fiber_count (n : ℕ) (u : V F) (hu : u ≠ 0) (hq : u ⬝ᵥ u = 0) :
    #{y : Sol n | u ⬝ᵥ red y.val ≠ 0} = #{x : Sol (49 * n) | aligned (red x.val) u} := by
  classical
  obtain ⟨B, s, h⟩ := exists_neighbor u hu hq
  have norm (y : Sol n) : (B *ᵥ y.val) ⬝ᵥ (B *ᵥ y.val) = ((49 * n : ℕ) : ℤ) := by
    rw [neighbor_norm h, SumSquares.mem_solutions.mp y.property]; push_cast; rfl
  apply card_bij (fun (y : Sol n) _ => (⟨B *ᵥ y.val, norm y⟩ : Sol (49 * n)))
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _, _, mul_ne_zero h.1 (mem_filter.mp hy).2,
      neighbor_red h y.val⟩
  · intro y _ z _ hyz
    have hc := congrArg (fun v : Sol (49 * n) => B *ᵥ v.val) hyz
    dsimp only at hc
    rw [twice_neighbor h, twice_neighbor h] at hc
    apply Subtype.ext
    funext i
    have := congrFun hc i
    change 49 * _ = 49 * _ at this
    omega
  · intro x hx
    obtain ⟨t, ht, htx⟩ := (mem_filter.mp hx).2
    have hn := SumSquares.mem_solutions.mp x.property
    push_cast at hn
    obtain ⟨y, hy⟩ := lift_neighbor h hu x.val ⟨n, hn⟩ ht htx
    have hn' := neighbor_norm h y
    rw [hy, hn] at hn'
    refine ⟨⟨y, show y ⬝ᵥ y = (n : ℤ) by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Subtype.ext hy⟩
    intro hz
    have hc := neighbor_red h y
    rw [hy, htx, hz, mul_zero, zero_smul] at hc
    exact (smul_ne_zero ht hu) hc

private abbrev directions := univ.filter (fun u : V F => u ≠ 0 ∧ u ⬝ᵥ u = 0)

private lemma aligned_count (x : V F) (hq : x ⬝ᵥ x = 0) :
    #(directions.filter (aligned x)) = if x = 0 then 0 else 6 := by
  classical
  split_ifs with hx
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨t, ht, he⟩ := (mem_filter.mp hu).2
    have hne := (mem_filter.mp (mem_filter.mp hu).1).2.1
    exact smul_ne_zero ht hne (he.symm.trans hx)
  · have h6 : #((univ : Finset F).erase 0) = 6 := by simp [ZMod.card]
    refine Eq.trans ?_ h6
    symm
    apply card_bij (fun t _ => t • x)
    · intro t ht
      have h := (mem_erase.mp ht).1
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, smul_ne_zero h hx, ?_⟩,
        t⁻¹, inv_ne_zero h, (inv_smul_smul₀ h x).symm⟩
      simp [smul_dotProduct, dotProduct_smul, hq]
    · exact fun _ _ _ _ h => smul_left_injective F hx h
    · intro u hu
      obtain ⟨t, ht, he⟩ := (mem_filter.mp hu).2
      exact ⟨t⁻¹, mem_erase.mpr ⟨inv_ne_zero ht, mem_univ _⟩, he ▸ inv_smul_smul₀ ht u⟩

-- Count the same incidences first by small vectors, then by primitive large vectors.
private lemma primitive_count (n : ℕ) : 7 ∣ #{x : Sol (49 * n) | red x.val ≠ 0} := by
  classical
  have hd (y : Sol n) : 7 ∣ #(directions.filter (fun u => u ⬝ᵥ red y.val ≠ 0)) := by
    convert off_plane (red y.val) using 2
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => h.2 (by simp [e]), h.1⟩, h.2⟩⟩
  have h : 7 ∣ ∑ y : Sol n, #(directions.filter (fun u => u ⬝ᵥ red y.val ≠ 0)) :=
    dvd_sum fun y _ => hd y
  have small := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := directions)
    (fun (y : Sol n) u => u ⬝ᵥ red y.val ≠ 0)
  have large := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := directions)
    (fun (x : Sol (49 * n)) u => aligned (red x.val) u)
  simp only [bipartiteAbove, bipartiteBelow] at small large
  rw [small, sum_congr rfl (fun u hu => fiber_count n u (mem_filter.mp hu).2.1
    (mem_filter.mp hu).2.2), ← large] at h
  have hu (x : Sol (49 * n)) : red x.val ⬝ᵥ red x.val = 0 := by
    change (Int.castRingHom F) ∘ x.val ⬝ᵥ (Int.castRingHom F) ∘ x.val = 0
    rw [← (Int.castRingHom F).map_dotProduct, SumSquares.mem_solutions.mp x.property,
      Int.coe_castRingHom]
    push_cast
    rw [show (49 : F) = 0 by decide, zero_mul]
  simp_rw [aligned_count _ (hu _)] at h
  have he : (∑ x : Sol (49 * n), if red x.val = 0 then 0 else 6) =
      #{x : Sol (49 * n) | red x.val ≠ 0} * 6 := by
    simp [card_filter, sum_mul, ite_mul]
  rw [he] at h
  exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 7)).mp h |>.resolve_right (by decide)

-- Vectors with zero reduction are precisely the sevenfold multiples of the smaller solutions.
private lemma scale_count (n : ℕ) : (Fintype.card (Sol (49 * n)) : F) = Fintype.card (Sol n) := by
  classical
  have himp : #(univ : Finset (Sol n)) = #{x : Sol (49 * n) | red x.val = 0} := by
    let f (y : Sol n) : Sol (49 * n) := ⟨(7 : ℤ) • y.val, by
      change ((7 : ℤ) • y.val) ⬝ᵥ (7 : ℤ) • y.val = _
      rw [smul_dotProduct, dotProduct_smul, SumSquares.mem_solutions.mp y.property]
      push_cast; simp only [smul_eq_mul]; ring⟩
    apply card_bij (fun y _ => f y)
    · intro y _
      apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      ext i
      change ((7 * y.val i : ℤ) : F) = 0
      push_cast; rw [show (7 : F) = 0 by decide, zero_mul]
    · intro a _ b _ he
      apply Subtype.ext; funext i
      have := congrArg (fun x : Sol (49 * n) => x.val i) he
      change 7 * a.val i = 7 * b.val i at this; omega
    · intro x hx
      obtain ⟨z, hz⟩ := red_eq_lift (x := x.val) (y := 0)
        ((mem_filter.mp hx).2.trans (funext fun i => by simp [red]))
      rw [zero_add] at hz
      have hn := SumSquares.mem_solutions.mp x.property
      rw [hz, smul_dotProduct, dotProduct_smul] at hn
      simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hn
      exact ⟨⟨z, show z ⬝ᵥ z = (n : ℤ) by omega⟩, mem_univ _, Subtype.ext hz.symm⟩
  have hs := card_filter_add_card_filter_not (s := (univ : Finset (Sol (49 * n))))
    (fun x => red x.val = 0)
  rw [← himp, card_univ, card_univ] at hs
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (primitive_count n)
  rw [← hs, Nat.cast_add, hz, add_zero]

open PowerSeries

private abbrev box (n : ℕ) := Icc (-(n : ℤ)) (n : ℤ)
private noncomputable def boxTheta (n : ℕ) : ℤ⟦X⟧ :=
  ∑ z ∈ box n, X ^ (z.natAbs ^ 2)

-- Truncating the one-square series lets us count six independent integer coordinates.
private lemma trunc_box (n : ℕ) :
    trunc (n + 1) squareThetaSeries = trunc (n + 1) (boxTheta n) := by
  ext m
  simp only [coeff_trunc]
  split_ifs with hm
  · simp only [squareThetaSeries, coeff_mk, boxTheta, map_sum, coeff_X_pow, sum_boole]
    apply congrArg (fun s : Finset ℤ => (s.card : ℤ))
    ext z
    have hz : m = z.natAbs ^ 2 ↔ z ^ 2 = (m : ℤ) := by
      rw [← Nat.cast_inj (R := ℤ), Nat.cast_pow, Int.natAbs_sq, eq_comm]
    simp only [box, mem_filter, mem_Icc, hz]
    have h₁ := Int.le_self_sq z
    have h₂ := Int.le_self_sq (-z)
    rw [neg_sq] at h₂
    omega
  · rfl

private lemma coeff_six (n : ℕ) :
    coeff n (squareThetaSeries ^ 6) = (Fintype.card (Sol n) : ℤ) := by
  classical
  have hc := congrArg (fun (P : Polynomial ℤ) => P.coeff n)
    (congrArg (fun (P : Polynomial ℤ) => trunc (n + 1) ((P : ℤ⟦X⟧) ^ 6)) (trunc_box n))
  simp only [trunc_trunc_pow, coeff_trunc, Nat.lt_succ_self, ite_true] at hc
  rw [hc]
  have hp : boxTheta n ^ 6 = ∏ _ : Fin 6, ∑ j : box n, (X : ℤ⟦X⟧) ^ (j.val.natAbs ^ 2) := by
    rw [prod_const, card_univ, Fintype.card_fin, sum_coe_sort (box n)
      (fun z => (X : ℤ⟦X⟧) ^ (z.natAbs ^ 2))]; rfl
  rw [hp, Fintype.prod_sum]
  simp only [prod_pow_eq_pow_sum, map_sum, coeff_X_pow, sum_boole]
  apply congrArg Nat.cast
  rw [← Fintype.card_subtype]
  let val (v : Fin 6 → box n) : V ℤ := fun i => (v i).val
  have eqn (v : Fin 6 → box n) : n = ∑ i, (v i).val.natAbs ^ 2 ↔ val v ⬝ᵥ val v = (n : ℤ) := by
    rw [← Nat.cast_inj (R := ℤ)]; push_cast
    simp [dotProduct, val, sq, eq_comm]
  apply Fintype.card_congr (Equiv.ofBijective (fun v =>
    (⟨val v.val, (eqn _).mp v.property⟩ : Sol n)) ?_)
  constructor
  · intro v w he
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun x : Sol n => x.val i) he))
  · intro x
    have hn := SumSquares.mem_solutions.mp x.property
    have hb (i) : x.val i ∈ box n := by
      have h := single_le_sum (s := univ) (fun j _ => mul_self_nonneg (x.val j)) (mem_univ i)
      change x.val i * x.val i ≤ x.val ⬝ᵥ x.val at h
      rw [hn, ← sq] at h
      have h₁ := Int.le_self_sq (x.val i)
      have h₂ := Int.le_self_sq (-x.val i)
      rw [neg_sq] at h₂
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    exact ⟨⟨fun i => ⟨x.val i, hb i⟩, (eqn _).mpr hn⟩, rfl⟩

private lemma count_step (n : ℕ) :
    Nat.ModEq 7 (regularOverpartitionCount 7 (49 * n)) (regularOverpartitionCount 7 n) := by
  have hc (m : ℕ) : (regularOverpartitionCount 7 m : F) =
      (-1 : F) ^ m * Fintype.card (Sol m) := by
    have h := congrArg (coeff m) regularOverpartition_seven_ramanujan_congruences.reduce_regular
    simpa only [coeff_map, coeff_genFun_regularOverpartition, Int.coe_castRingHom,
      Int.cast_natCast, coeff_rescale, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      coeff_six] using h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [hc, hc, scale_count, pow_mul, show (-1 : F) ^ 49 = -1 by decide]

/--
**Self-similarity modulo 7 of 7-regular overpartition counts.** Write $A_7(m)$ for the number
of overpartitions of $m$ none of whose parts is divisible by $7$. For all natural numbers $n$
and $k$, $A_7(7^{2k}(4n+3)) \equiv A_7(4n+3) \pmod 7$.

Source: Murugan P and Fathima S. N, *Arithmetic Density of Certain ℓ-Regular Overpartitions*,
INTEGERS 25 (2025), Article A3, Theorem 7.
-/
public theorem regularOverpartition_seven_self_similarity
    (n k : ℕ) :
    Nat.ModEq 7
      (regularOverpartitionCount 7 (7 ^ (2 * k) * (4 * n + 3)))
      (regularOverpartitionCount 7 (4 * n + 3)) := by
  induction k with
  | zero => simp only [Nat.mul_zero, pow_zero, one_mul, Nat.ModEq.refl]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, show (7 : ℕ) ^ 2 = 49 by decide,
      mul_comm (7 ^ (2 * k)) 49, mul_assoc]
    exact (count_step _).trans ih

end MetaMathlibExt
