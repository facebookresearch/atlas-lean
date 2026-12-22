/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Order.Atoms
import Mathlib.Logic.Encodable.Pi
import Mathlib.Order.Zorn
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal subgroups of infinite index in the integral special linear group

Let `t` be the upper shear adding the second coordinate to the first. We construct a subgroup
`H` which misses `t` but generates the whole group together with any positive power of `t`.
A subgroup maximal among those containing `H` and missing `t` is therefore maximal among
proper subgroups. It has infinite index, since a finite-index subgroup meets the positive
powers of every group element.

The matrices `g` for which both `g` and its inverse have nonzero entry `(1,0)` generate the
group: elementary row operations arrange the two nonvanishing conditions. For each such `g`
and each positive `m`, include a generator `t ^ k * g * t ^ k`, with `k` a multiple of `m`.
The centers `k` grow sufficiently far apart that a reduced word sends the second basis vector
into a box around its first letter's signed center. No such box contains the translate of the
basis vector by `t`. All estimates are on integral column vectors; no topology is needed.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteIndexMaximalSubgroupSLZKourovka2Problem55Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.55 (V. P.
Platonov). UnsolvedMath record UM-00700127 (`KOU-2.55`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Maximal subgroups are coatoms of the subgroup lattice; infinite index is `Subgroup.index = 0`. The
Notebook records only part (b) of Problem 2.55.
-/

/-- Kourovka 2.55(b) (V. P. Platonov): for every `n ≥ 2`, `SLₙ(ℤ)` has a maximal subgroup of
infinite index (`Subgroup.index` is `0` exactly for infinite index). -/
def specialLinearIntegersHasInfiniteIndexMaximalSubgroup : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ M : Subgroup (Matrix.SpecialLinearGroup (Fin n) ℤ), IsCoatom M ∧ M.index = 0

private theorem maximal_of_shear {G : Type*} [Group G] (t : G) (H : Subgroup G)
    (ht : t ∉ H) (hgen : ∀ (K : Subgroup G), H ≤ K → ∀ m : ℕ, 0 < m → t ^ m ∈ K → K = ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index = 0 := by
  classical
  let S := {K : Subgroup G | t ∉ K}
  have hbound : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ K ∈ c, ∃ U ∈ S, ∀ J ∈ c, J ≤ U := by
    intro c hc hchain K hK
    refine ⟨sSup c, ?_, fun _ => le_sSup⟩
    intro htU
    obtain ⟨J, hJ, htJ⟩ := (Subgroup.mem_sSup_of_directedOn ⟨K, hK⟩ hchain.directedOn).mp htU
    exact hc hJ htJ
  obtain ⟨M, hHM, hM⟩ := zorn_le_nonempty₀ S hbound H ht
  have hnot : t ∉ M := hM.prop
  have hne : M ≠ ⊤ := fun h => hnot (h ▸ Subgroup.mem_top t)
  refine ⟨M, ⟨hne, ?_⟩, ?_⟩
  · intro K hMK
    apply hgen K (hHM.trans hMK.le) 1 (by decide)
    rw [pow_one]
    by_contra htK
    exact hMK.not_ge (hM.le_of_ge htK hMK.le)
  · by_contra hi
    obtain ⟨m, hm, -, hpow⟩ := M.exists_pow_mem_of_index_ne_zero hi t
    exact hne (hgen M hHM m hm hpow)

variable {n : ℕ}

open Matrix.SpecialLinearGroup (transvection_inv transvection_add)

private abbrev I (n : ℕ) := Fin (n + 2)
private abbrev SL (n : ℕ) := Matrix.SpecialLinearGroup (I n) ℤ
private abbrev Vec (n : ℕ) := I n → ℤ
private abbrev sh {i j : I n} (h : i ≠ j) (z : ℤ) : SL n :=
  Matrix.SpecialLinearGroup.transvection h z
private abbrev up (n : ℕ) (z : ℤ) : SL n := sh (i := 0) (j := 1) Fin.zero_ne_one z
private abbrev down (n : ℕ) (z : ℤ) : SL n := sh (i := 1) (j := 0) (Ne.symm Fin.zero_ne_one) z

private theorem sh_left {i j : I n} (h : i ≠ j) (z : ℤ) (g : SL n) (r s : I n) :
    (sh h z * g) r s = g r s + if i = r then z * g j s else 0 := by
  change ((sh h z : Matrix (I n) (I n) ℤ) * g.val) r s = _
  rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mul, Matrix.one_mul]
  by_cases hi : i = r
  · subst r
    simp [Matrix.single_mul_apply_same]
  · simp [Matrix.single_mul_apply_of_ne, hi, Ne.symm hi]

private theorem sh_right {i j : I n} (h : i ≠ j) (z : ℤ) (g : SL n) (r s : I n) :
    (g * sh h z) r s = g r s + if j = s then g r i * z else 0 := by
  change (g.val * (sh h z : Matrix (I n) (I n) ℤ)) r s = _
  rw [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_add, Matrix.mul_one]
  by_cases hj : j = s
  · subst s
    simp [Matrix.mul_single_apply_same]
  · simp [Matrix.mul_single_apply_of_ne, hj, Ne.symm hj]

private theorem sh_entries {i j : I n} (h : i ≠ j) (z : ℤ) (r s : I n) :
    sh h z r s = (if r = s then 1 else 0) + if i = r ∧ j = s then z else 0 := by
  rw [Matrix.SpecialLinearGroup.transvection_coe]
  simp [Matrix.one_apply, Matrix.single_apply]

private def Good (g : SL n) : Prop := g 1 0 ≠ 0 ∧ g⁻¹ 1 0 ≠ 0

private theorem down_good (z : ℤ) (hz : z ≠ 0) : Good (down n z) := by
  simp [Good, down, transvection_inv, sh_entries, hz, (Ne.symm Fin.zero_ne_one)]

-- First capture every elementary shear. Then fix the first column and the inverse second row.
private theorem good_generate (K : Subgroup (SL n)) (hK : ∀ g, Good g → g ∈ K) : K = ⊤ := by
  have elementary {i j : I n} (h : i ≠ j) (z : ℤ) : sh h z ∈ K := by
    let u := sh h z
    let a := |u 1 0| + |u⁻¹ 1 0| + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have hd := hK _ (down_good a ha.ne')
    have h00 : u 0 0 = 1 := by simp [u, sh_entries]; grind
    have h11 : u⁻¹ 1 1 = 1 := by simp [u, transvection_inv, sh_entries]; grind
    have hgood : Good (down n a * u) := by
      constructor
      · simp only [down, sh_left, h00, mul_one, ↓reduceIte]
        unfold a
        linarith [neg_abs_le (u 1 0), abs_nonneg (u⁻¹ 1 0)]
      · simp only [mul_inv_rev, down, transvection_inv, sh_right, h11, one_mul, ↓reduceIte]
        unfold a
        linarith [le_abs_self (u⁻¹ 1 0), abs_nonneg (u 1 0)]
    simpa using K.mul_mem (K.inv_mem hd) (hK _ hgood)
  have finish (g : SL n) (hg : g 1 0 ≠ 0) : g ∈ K := by
    by_cases h : g⁻¹ 1 0 = 0
    · obtain ⟨j, hj⟩ : ∃ j, g⁻¹ 1 j ≠ 0 := by
        by_contra! hh
        have he := congrArg (fun a : SL n => a 1 1) (inv_mul_cancel g)
        change (∑ j, g⁻¹ 1 j * g j 1) = (1 : Matrix (I n) (I n) ℤ) 1 1 at he
        simp [hh] at he
      have hj0 : j ≠ 0 := by rintro rfl; contradiction
      obtain ⟨z, hz, hz'⟩ : ∃ z : ℤ, z ≠ 0 ∧ g 1 0 + (if j = 1 then z * g 0 0 else 0) ≠ 0 := by
        by_cases h1 : j = 1
        · by_cases he : g 1 0 + g 0 0 = 0
          · exact ⟨-1, by decide, by simp [h1]; omega⟩
          · exact ⟨1, by decide, by simpa [h1] using he⟩
        · exact ⟨1, by decide, by simpa [h1] using hg⟩
      have hu : Good (sh hj0 z * g) := by
        constructor
        · simpa only [sh_left] using hz'
        · simp only [mul_inv_rev, transvection_inv, sh_right, h, ↓reduceIte, zero_add]
          exact mul_ne_zero hj (neg_ne_zero.mpr hz)
      simpa using K.mul_mem (K.inv_mem (elementary hj0 z)) (hK _ hu)
    · exact hK _ ⟨hg, h⟩
  apply top_unique
  intro g _
  by_cases h : g 1 0 = 0
  · obtain ⟨j, hj⟩ : ∃ j, g j 0 ≠ 0 := by
      by_contra! hh
      have he := congrArg (fun a : SL n => a 0 0) (inv_mul_cancel g)
      change (∑ j, g⁻¹ 0 j * g j 0) = (1 : Matrix (I n) (I n) ℤ) 0 0 at he
      simp [hh] at he
    have h1 : (1 : I n) ≠ j := by rintro rfl; contradiction
    have hg := finish (sh h1 1 * g) (by simpa [sh_left, h] using hj)
    simpa using K.mul_mem (K.inv_mem (elementary h1 1)) hg
  · exact finish g h

private theorem up_pow (m : ℕ) : (up n 1) ^ m = up n m := by
  induction m with
  | zero => simp [up, Matrix.SpecialLinearGroup.transvection_coeff_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    exact (transvection_add ..).symm

private theorem up_vec (z : ℤ) (v : Vec n) : up n z • v = v + Pi.single 0 (z * v 1) := by
  funext i
  by_cases h : i = 0 <;>
    simp [up, Matrix.SpecialLinearGroup.smul_def, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.add_mulVec, Matrix.single_mulVec_eq, h]

private theorem shifted_entry (g : SL n) (s : ℤ) (v : Vec n) (i : I n) :
    (g • (up n s • v)) i = (g • v) i + g i 0 * (s * v 1) := by
  rw [up_vec]
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec_single,
    Matrix.col_apply, mul_comm]

private def mass (g : SL n) : ℤ := ∑ i, ∑ j, |g i j|

private theorem mass_row (g : SL n) (i : I n) : ∑ j, |g i j| ≤ mass g :=
  Finset.single_le_sum (f := fun k => ∑ j, |g k j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private theorem mass_entry (g : SL n) (i j : I n) : |g i j| ≤ mass g :=
  (Finset.single_le_sum (fun k _ => abs_nonneg (g i k)) (Finset.mem_univ j)).trans (mass_row g i)

private theorem mass_nonneg (g : SL n) : 0 ≤ mass g := (abs_nonneg _).trans (mass_entry g 0 0)

private def Box (b : ℤ) (v : Vec n) : Prop := v 1 ≠ 0 ∧ ∀ i, |v i| ≤ b * |v 1|

private theorem mass_bound (g : SL n) {b : ℤ} (hb : 0 ≤ b) {v : Vec n} (hv : Box b v)
    (i : I n) : |(g • v) i| ≤ mass g * (b * |v 1|) := by
  change |∑ j, g i j * v j| ≤ _
  calc
    _ ≤ ∑ j, |g i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |g i j| * (b * |v 1|) := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv.2 j) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact mass_row g i

-- A large translation makes the first column dominate all other contributions.
private theorem shift_box (g : SL n) (hg : g 1 0 ≠ 0) {r b s : ℤ}
    (hr : 2 * mass g + 2 ≤ r) (hb : 0 ≤ b) (hs : r * b < |s|)
    {v : Vec n} (hv : Box b v) : Box r (g • (up n s • v)) := by
  let y := g • (up n s • v)
  let R := |s| * |v 1|
  let E := mass g * (b * |v 1|)
  have hv1 := abs_pos.mpr hv.1
  have hfar : 2 * E < R := by
    have h := mul_lt_mul_of_pos_right (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (show 2 * mass g ≤ r by omega) hb) hs) hv1
    dsimp only [R, E]; linarith only [h]
  have hR : 0 ≤ R := mul_nonneg (abs_nonneg _) hv1.le
  have hE : 0 ≤ E := mul_nonneg (mass_nonneg _) (mul_nonneg hb hv1.le)
  have hrest (i : I n) : |(g • v) i| ≤ E := mass_bound g hb hv i
  have hcol : R ≤ |g 1 0| * R := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ |g 1 0| by have := abs_pos.mpr hg; omega) hR
  have hlow : R ≤ |y 1| + E := by
    have he : g 1 0 * (s * v 1) = y 1 - (g • v) 1 := by dsimp only [y]; rw [shifted_entry]; ring
    have h := abs_add_le (y 1) (-((g • v) 1))
    rw [← sub_eq_add_neg, abs_neg, ← he, abs_mul, abs_mul] at h
    exact hcol.trans (h.trans (add_le_add le_rfl (hrest 1)))
  have hy : 0 < |y 1| := by omega
  refine ⟨abs_pos.mp hy, fun i => ?_⟩
  change |y i| ≤ r * |y 1|
  calc
    |y i| ≤ E + |g i 0| * R := by
      dsimp only [y]; rw [shifted_entry]
      exact (abs_add_le ..).trans (add_le_add (hrest i) (by simp [R, abs_mul]))
    _ ≤ |y 1| + mass g * (2 * |y 1|) := by
      exact add_le_add (by omega) (mul_le_mul (mass_entry g i 0) (by omega) hR (mass_nonneg g))
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hr hy.le, hy]

-- Factorial centers are multiples of every requested step and far apart relative to the boxes.
private def center (p : ℕ) : ℕ := (p + 4).factorial
private def radius (p : ℕ) : ℤ := p + 2

private theorem center_large (p : ℕ) : radius p * radius p + 2 < (center p : ℤ) := by
  have h := Nat.self_le_factorial (p + 3)
  have hh := Nat.mul_le_mul_left (p + 4) h
  unfold center; rw [Nat.factorial_succ]; unfold radius
  push_cast
  exact_mod_cast (show (p + 2) * (p + 2) + 2 < (p + 4) * (p + 3).factorial by nlinarith)

private theorem center_gap {p q : ℕ} (h : p < q) :
    (center p : ℤ) + radius p * radius q + 2 < center q := by
  have hs : center p ≤ (q + 3).factorial := Nat.factorial_le (by omega)
  have hl : p + 4 ≤ (q + 3).factorial := (Nat.self_le_factorial (p + 4)).trans hs
  have hm := Nat.mul_le_mul_left (q + 3) hl
  have hh : center p + (p + 2) * (q + 2) + 2 < center q := by
    change _ < (q + 3 + 1).factorial; rw [Nat.factorial_succ]; nlinarith
  unfold radius
  exact_mod_cast hh

private theorem bounded_codes {A : Type*} [Countable A] (b : A → ℕ) :
    ∃ p : A → ℕ, Function.Injective p ∧ ∀ a, b a ≤ p a := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat A
  refine ⟨fun a => Nat.pair (e a) (b a), ?_, fun a => Nat.right_le_pair ..⟩
  intro a a' h
  exact he (by simpa using congrArg (fun k => (Nat.unpair k).1) h)

-- Remember the first letter so multiplication either cancels it or extends the reduced word.
private inductive Reduced {L G : Type*} [Group G] (a : L → G) (rev : L → L) :
    Option L → G → Prop
  | nil : Reduced a rev none 1
  | cons {o x} (l) : Reduced a rev o x → o ≠ some (rev l) → Reduced a rev (some l) (a l * x)

private theorem avoids_of_domains {G L X : Type*} [Group G] [MulAction G X]
    (a : L → G) (rev : L → L) (hi : ∀ l, a (rev l) = (a l)⁻¹)
    (U : Option L → Set X) (v : X) (hbase : v ∈ U none)
    (hstep : ∀ l o, o ≠ some (rev l) → ∀ x ∈ U o, a l • x ∈ U (some l))
    (t : G) (ht : ∀ o, t • v ∉ U o) : t ∉ Subgroup.closure (Set.range a) := by
  classical
  have prepend {o x} (hx : Reduced a rev o x) (l : L) : ∃ k, Reduced a rev k (a l * x) := by
    by_cases h : o = some (rev l)
    · subst o
      cases hx with
      | cons _ hy _ => exact ⟨_, by simpa only [hi, mul_inv_cancel_left] using hy⟩
    · exact ⟨_, .cons l hx h⟩
  intro h
  have hw : ∃ k, Reduced a rev k t := by
    refine Subgroup.closure_induction_left (p := fun x _ => ∃ k, Reduced a rev k x) ?_ ?_ ?_ h
    · exact ⟨_, .nil⟩
    · rintro _ ⟨l, rfl⟩ x _ ⟨o, hx⟩
      exact prepend hx l
    · rintro _ ⟨l, rfl⟩ x _ ⟨o, hx⟩
      simpa only [hi] using prepend hx (rev l)
  obtain ⟨o, ho⟩ := hw
  have sound {k x} (hx : Reduced a rev k x) : x • v ∈ U k := by
    induction hx with
    | nil => simpa using hbase
    | cons l _ hn ih => rw [mul_smul]; exact hstep l _ hn _ ih
  exact ht o (sound ho)

private abbrev Ticket (n : ℕ) := {g : SL n // Good g} × ℕ
private abbrev Letter (n : ℕ) := Ticket n × Bool
private def flip (l : Letter n) : Letter n := (l.1, !l.2)
private def signed (b : Bool) (z : ℤ) : ℤ := if b then z else -z
private def loc (p : Ticket n → ℕ) (l : Letter n) : ℤ := signed l.2 (center (p l.1))
private def mid (l : Letter n) : SL n := if l.2 then l.1.1.val else l.1.1.val⁻¹
private def sandwich (p : Ticket n → ℕ) (l : Letter n) : SL n :=
  up n (loc p l) * mid l * up n (loc p l)

private theorem sandwich_flip (p : Ticket n → ℕ) (l : Letter n) :
    sandwich p (flip l) = (sandwich p l)⁻¹ := by
  obtain ⟨i, b⟩ := l
  cases b <;> simp [sandwich, flip, loc, signed, mid, up, transvection_inv, mul_assoc]

private theorem wide {p q : ℕ} {a b : Bool} (h : p ≠ q ∨ a = b) :
    radius p * radius q < |signed a (center p) + signed b (center q)| := by
  rw [lt_abs]
  rcases lt_trichotomy p q with hp | rfl | hq
  · have hg := center_gap hp
    cases a <;> cases b <;> dsimp [signed] <;> omega
  · obtain rfl := h.resolve_left (not_ne_iff.mpr rfl)
    have hg := center_large p
    cases a <;> dsimp [signed] <;> omega
  · have hg := center_gap hq
    rw [mul_comm (radius q)] at hg
    cases a <;> cases b <;> dsimp [signed] <;> omega

private def seed (n : ℕ) : Vec n := Pi.single 1 1

private theorem seed_box : Box 1 (seed n) := by
  constructor
  · simp [seed]
  · intro i; by_cases h : i = 1 <;> simp [seed, h]

private def cell (p : Ticket n → ℕ) : Option (Letter n) → Set (Vec n)
  | none => {seed n}
  | some l => {x | ∃ w, Box (radius (p l.1)) w ∧ x = up n (loc p l) • w}

private theorem loc_large (p : Ticket n → ℕ) (l : Letter n) :
    radius (p l.1) + 1 < |loc p l| := by
  have hh := center_large (p l.1)
  have hp : 2 ≤ radius (p l.1) := by simp [radius]
  have habs : |loc p l| = (center (p l.1) : ℤ) := by
    obtain ⟨i, b⟩ := l; cases b <;> simp [loc, signed]
  rw [habs]; nlinarith [sq_nonneg (radius (p l.1) - 1)]

-- The unsigned label controls the modulus and the two matrix bounds at once.
private def budget (i : Ticket n) : ℕ :=
  (2 * (mass i.1.val + mass i.1.val⁻¹) + 2).natAbs + i.2 + 1

private theorem mid_bound (p : Ticket n → ℕ) (hb : ∀ i, budget i ≤ p i) (l : Letter n) :
    2 * mass (mid l) + 2 ≤ radius (p l.1) := by
  obtain ⟨i, b⟩ := l
  have h := hb i
  unfold budget at h
  have hx := mass_nonneg i.1.val
  have hy := mass_nonneg i.1.val⁻¹
  have he := Int.natCast_natAbs (2 * (mass i.1.val + mass i.1.val⁻¹) + 2)
  rw [abs_of_nonneg (by omega)] at he
  cases b <;> simp only [mid, Bool.false_eq_true, ↓reduceIte, radius] <;> omega

private theorem mid_good (l : Letter n) : mid l 1 0 ≠ 0 := by
  obtain ⟨i, b⟩ := l
  cases b
  · exact i.1.prop.2
  · exact i.1.prop.1

private theorem proper_sandwich (p : Ticket n → ℕ) (hp : Function.Injective p)
    (hb : ∀ i, budget i ≤ p i) : up n 1 ∉ Subgroup.closure (Set.range (sandwich p)) := by
  apply avoids_of_domains (sandwich p) flip (sandwich_flip p) (cell p) (seed n) rfl
  · intro l o h x hx
    have bound := mid_bound p hb l
    cases o with
    | none =>
      obtain rfl : x = seed n := hx
      refine ⟨_, shift_box (s := loc p l) (mid l) (mid_good l) bound (by decide) ?_ seed_box, ?_⟩
      · simpa only [mul_one] using (show radius (p l.1) < |loc p l| by have := loc_large p l; omega)
      · simp only [sandwich, mul_smul]
    | some j =>
      obtain ⟨w, hw, rfl⟩ := hx
      have diff : p l.1 ≠ p j.1 ∨ l.2 = j.2 := by
        by_contra! hf
        have he := hp hf.1
        obtain ⟨i, a⟩ := l; obtain ⟨k, b⟩ := j
        change i = k at he; subst k
        cases a <;> cases b <;> simp_all [flip]
      have sep : radius (p l.1) * radius (p j.1) < |loc p l + loc p j| := wide diff
      refine ⟨_, shift_box (mid l) (mid_good l) bound (by unfold radius; omega) sep hw, ?_⟩
      simp only [sandwich, mul_smul, transvection_add]
  · intro o ho
    cases o with
    | none =>
      have he : up n 1 • seed n = seed n := ho
      have hh := congrFun he 0
      simp [up_vec, seed] at hh
    | some l =>
      obtain ⟨w, hw, he⟩ := ho
      have h0 : 1 = w 0 + loc p l * w 1 := by simpa [up_vec, seed] using congrFun he 0
      have h1 : 1 = w 1 := by simpa [up_vec, seed, Ne.symm Fin.zero_ne_one] using congrFun he 1
      have hw0 := hw.2 0
      rw [← h1] at h0 hw0
      simp only [mul_one, abs_one] at h0 hw0
      have hg := loc_large p l
      have htri := abs_add_le (1 : ℤ) (-(w 0))
      rw [← sub_eq_add_neg, show 1 - w 0 = loc p l by omega, abs_neg, abs_one] at htri
      omega

private theorem rank_result (n : ℕ) : ∃ M : Subgroup (SL n), IsCoatom M ∧ M.index = 0 := by
  classical
  let : Countable (Matrix (I n) (I n) ℤ) :=
    inferInstanceAs (Countable (Fin (n + 2) → Fin (n + 2) → ℤ))
  let : Countable (SL n) := Subtype.val_injective.countable
  obtain ⟨p, hp, hb⟩ := bounded_codes (budget (n := n))
  apply maximal_of_shear (up n 1) _ (proper_sandwich p hp hb)
  intro K hHK m hm ht
  apply good_generate K
  intro g hg
  let i : Ticket n := (⟨g, hg⟩, m)
  have hmle : m ≤ p i := by
    have h := hb i
    change _ + m + 1 ≤ p i at h
    omega
  have hdiv : m ∣ center (p i) := Nat.dvd_factorial hm (by omega)
  obtain ⟨k, hk⟩ := hdiv
  have hshift : up n (center (p i)) ∈ K := by
    rw [← up_pow, hk, pow_mul]; exact K.pow_mem ht k
  have hword := hHK (Subgroup.subset_closure
    (show sandwich p (i, true) ∈ Set.range (sandwich p) from ⟨_, rfl⟩))
  change up n (center (p i)) * g * up n (center (p i)) ∈ K at hword
  simpa [mul_assoc] using K.mul_mem (K.inv_mem hshift) (K.mul_mem hword (K.inv_mem hshift))

/--
Resolved true: the Kourovka Archive answers 2.55(b) "Yes, it does", citing Margulis and Soifer
(1977); their theorem (as stated in the Introduction of arXiv:2609.25125) says that a finitely
generated linear group is either virtually solvable or has a maximal subgroup of infinite index, and
`SLₙ(ℤ)`, `n ≥ 2`, is finitely generated and not virtually solvable. Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.55 (V. P. Platonov); resolution: G.
A. Margulis and G. A. Soifer, Soviet Math. Dokl. 18 (1977), 847-851, Kourovka Archive, Problem 2.55:
Yes, it does (Margulis-Soifer); the Margulis-Soifer theorem as stated in the Introduction of
arXiv:2609.25125: a finitely generated linear group is either virtually solvable or contains a
maximal subgroup of infinite index, https://arxiv.org/abs/1401.0300v49.
-/
public theorem specialLinearIntegersHasInfiniteIndexMaximalSubgroup_holds :
    specialLinearIntegersHasInfiniteIndexMaximalSubgroup := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact rank_result k

end MathlibExt.GroupTheory.InfiniteIndexMaximalSubgroupSLZKourovka2Problem55Wanted
