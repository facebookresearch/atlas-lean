/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Dynamics.BirkhoffSum.NormedSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import all MathlibExt.Combinatorics.Tiling.PeriodicZ2.FiniteDifferences
import all MathlibExt.Combinatorics.Tiling.PeriodicZ2.Lattice

/-!
# Weak periodicity of translational tilings

Proof support for Bhattacharya's periodic tiling theorem. Dilation, averaging, and compactness
produce a tiling with a nonzero period on each coset of a finite-index subgroup.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

open scoped Pointwise BigOperators Topology

local notation "G" => ℤ × ℤ

namespace MathlibExt.PeriodicZ2

private def tiles {ι : Type*} [Fintype ι] (v : ι → G) (c : G → Bool) : Prop :=
  ∀ x, ∑ i, (c (x - v i)).toNat = 1

/-- For an injective finite indexing of the tile, an exact translational tiling is
equivalent to each lattice point being counted once by the Boolean indicator. -/
private lemma isComplement_range_iff_sum_toNat_eq_one {ι : Type*} [Fintype ι]
    (v : ι → G) (hv : Function.Injective v) (c : G → Bool) :
    AddSubgroup.IsComplement (Set.range v) {x | c x = true} ↔
      ∀ x, ∑ i, (c (x - v i)).toNat = 1 := by
  classical
  rw [AddSubgroup.isComplement_iff_existsUnique_neg_add_mem]
  refine forall_congr' fun x => ?_
  let e := Equiv.ofInjective v hv
  calc
    (∃! f : Set.range v, -(f : G) + x ∈ {y | c y = true}) ↔
        ∃! i, c (x - v i) = true :=
      (e.existsUnique_congr (fun i => by simp [e, sub_eq_add_neg, add_comm])).symm
    _ ↔ _ := by
      have hcount : (∑ i, (c (x - v i)).toNat) =
          (Finset.univ.filter fun i => c (x - v i) = true).card := by
        calc
          _ = ∑ i, (if c (x - v i) = true then 1 else 0 : ℕ) := by
            apply Finset.sum_congr rfl
            intro i _
            cases c (x - v i) <;> simp
          _ = _ := Finset.sum_boole _ _
      rw [hcount, Finset.card_eq_one_iff_existsUnique]
      simp

private def shiftEnd (R : Type*) [CommRing R] :
    Multiplicative G →* Module.End R (G → R) where
  toFun g :=
    { toFun := fun c x => c (x - g.toAdd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext c x
    simp
  map_mul' g h := by
    ext c x
    change c (x - (g.toAdd + h.toAdd)) = c (x - g.toAdd - h.toAdd)
    rw [sub_sub]

private noncomputable def conv (R : Type*) [CommRing R] :
    AddMonoidAlgebra R G →ₐ[R] Module.End R (G → R) :=
  AddMonoidAlgebra.lift R (Module.End R (G → R)) G (shiftEnd R)

private lemma conv_single (R : Type*) [CommRing R] (g : G) (a : R) (c : G → R) (x : G) :
    conv R (AddMonoidAlgebra.single g a) c x = a * c (x - g) := by
  simp [conv, shiftEnd]

private lemma conv_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (v : ι → G)
    (c : G → R) (x : G) :
    conv R (∑ i ∈ s, AddMonoidAlgebra.single (v i) 1) c x =
      ∑ i ∈ s, c (x - v i) := by
  simp [map_sum, conv_single]

private lemma conv_power_value {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (v : ι → G) (n : ℕ) (a : R) :
    conv R ((∑ i, AddMonoidAlgebra.single (v i) 1) ^ n) (fun _ => a) =
      fun _ => (Fintype.card ι : R) ^ n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul]
    change conv R (∑ i, AddMonoidAlgebra.single (v i) 1)
      (conv R ((∑ i, AddMonoidAlgebra.single (v i) 1) ^ n) (fun _ => a)) = _
    rw [ih]
    funext x
    rw [conv_sum]
    simp [pow_succ', mul_assoc]

private lemma prime_dilation {ι : Type*} [Fintype ι] (v : ι → G) (c : G → Bool)
    (hc : tiles v c) (p : ℕ) (hp : p.Prime) (hcard : Fintype.card ι < p)
    (hne : 0 < Fintype.card ι) : tiles (fun i => p • v i) c := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : ExpChar (AddMonoidAlgebra (ZMod p) G) p :=
    expChar_of_injective_ringHom (algebraMap (ZMod p)
      (AddMonoidAlgebra (ZMod p) G)).injective p
  let P : AddMonoidAlgebra (ZMod p) G := ∑ i, AddMonoidAlgebra.single (v i) 1
  let a : G → ZMod p := fun x => (Bool.toNat (c x) : ZMod p)
  have hPa : conv (ZMod p) P a = fun _ => 1 := by
    funext x
    rw [conv_sum]
    simpa [a, ← Nat.cast_sum] using congrArg (fun n : ℕ => (n : ZMod p)) (hc x)
  have hn : (Fintype.card ι : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hne hcard
  have hpower : conv (ZMod p) (P ^ p) a = fun _ => 1 := by
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    have hpp : P ^ p = P ^ (p - 1) * P := by
      calc
        P ^ p = P ^ ((p - 1) + 1) := congrArg (P ^ ·) hp1
        _ = _ := pow_succ _ _
    rw [hpp]
    rw [map_mul]
    change conv (ZMod p) (P ^ (p - 1)) (conv (ZMod p) P a) = _
    rw [hPa, conv_power_value]
    simp only [ZMod.pow_card_sub_one_eq_one hn, mul_one]
  have hPd : P ^ p = ∑ i, AddMonoidAlgebra.single (p • v i) (1 : ZMod p) := by
    dsimp [P]
    rw [sum_pow_char]
    simp only [AddMonoidAlgebra.single_pow, one_pow]
  intro x
  have hx := congrFun hpower x
  rw [hPd, conv_sum] at hx
  have hmod : (∑ i, Bool.toNat (c (x - p • v i))) % p = 1 % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    simpa [a, Nat.cast_sum] using hx
  have hb : ∑ i, Bool.toNat (c (x - p • v i)) < p := by
    calc
      (∑ i, Bool.toNat (c (x - p • v i))) ≤ ∑ _i : ι, 1 :=
        Finset.sum_le_sum fun i _ => Bool.toNat_le _
      _ = Fintype.card ι := by simp
      _ < p := hcard
  rwa [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hp.one_lt] at hmod

private lemma positive_dilation {ι : Type*} [Fintype ι] (v : ι → G) (c : G → Bool)
    (hc : tiles v c) (hne : 0 < Fintype.card ι) (r : ℕ) (hr : 0 < r)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ r → Fintype.card ι < p) :
    tiles (fun i => r • v i) c := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr1 : r = 1
    · simpa [hr1] using hc
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
    obtain ⟨a, ha⟩ := hpr
    have ha0 : 0 < a := by
      by_contra! h
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero h
      simp [ha0] at ha
      omega
    have hal : a < r := by
      rw [ha]
      exact lt_mul_of_one_lt_left ha0 hp.one_lt
    have hpa := ih a hal ha0 (fun q hq hqa =>
      hprime q hq (hqa.trans (ha ▸ dvd_mul_left a p)))
    have h := prime_dilation (fun i => a • v i) c hpa p hp
      (hprime p hp (ha ▸ dvd_mul_right p a)) hne
    simpa [ha, mul_smul] using h

private lemma arithmetic_dilation {ι : Type*} [Fintype ι] (v : ι → G) (c : G → Bool)
    (hc : tiles v c) (hne : 0 < Fintype.card ι) (j : ℕ) :
    tiles (fun i => (j * (Fintype.card ι).factorial + 1) • v i) c := by
  apply positive_dilation v c hc hne _ (Nat.zero_lt_succ _)
  intro p hp hpr
  by_contra! hle
  have hd : p ∣ (Fintype.card ι).factorial := Nat.dvd_factorial hp.pos hle
  have he : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hd j)).mpr hpr
  exact hp.not_dvd_one he

private lemma lineL_commute {A : Type*} [AddCommGroup A] (a b : G) :
    Commute (fwdDiff_aux.fwdDiffₗ G A a) (fwdDiff_aux.fwdDiffₗ G _ b) := by
  ext f x
  simp only [mul_apply_eq_comp]
  dsimp [fwdDiff_aux.fwdDiffₗ, fwdDiff]
  rw [add_right_comm x a b]
  abel

private lemma lineL_eq_zero {A : Type*} [AddCommGroup A] (g : G) (f : G → A) :
    fwdDiff_aux.fwdDiffₗ G A g f = 0 ↔ Function.Periodic f g := by
  constructor
  · intro h x
    exact sub_eq_zero.mp (congrFun h x)
  · intro h
    funext x
    exact sub_eq_zero.mpr (h x)

private lemma lineL_comp_periodic {A : Type*} [AddCommGroup A] (a b : G) (f : G → A)
    (hf : Function.Periodic f b) : Function.Periodic (fwdDiff_aux.fwdDiffₗ G A a f) b := by
  intro x
  simp only [fwdDiff_aux.fwdDiffₗ_apply, fwdDiff]
  rw [add_right_comm x b a, hf, hf]

private lemma fwdDiff_restrict {A : Type*} [AddCommGroup A] (f : G → A) (a x : G) (k : ℕ) (n : ℤ) :
    (fwdDiff (1 : ℤ))^[k] (fun j : ℤ => f (x + j • a)) n =
      (fwdDiff_aux.fwdDiffₗ G A a ^ k) f (x + n • a) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff, ih, ih, pow_succ', mul_apply_eq_comp,
      fwdDiff_aux.fwdDiffₗ_apply, fwdDiff]
    rw [add_smul, one_smul, add_assoc]

private def diffs {A : Type*} [AddCommGroup A] (l : List G) : Module.End ℤ (G → A) :=
  l.foldr (fun g D => fwdDiff_aux.fwdDiffₗ G _ g * D) 1

private lemma diffs_commute {A : Type*} [AddCommGroup A] (l : List G) (g : G) :
    Commute (diffs (A := A) l) (fwdDiff_aux.fwdDiffₗ G _ g) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons h l ih => exact (lineL_commute h g).mul_left ih

private lemma diffs_periodic {A : Type*} [AddCommGroup A] (l : List G) (g : G) (f : G → A)
    (hf : Function.Periodic f g) : Function.Periodic (diffs (A := A) l f) g := by
  induction l with
  | nil => exact hf
  | cons h l ih => exact lineL_comp_periodic h g (diffs (A := A) l f) ih

private lemma diffs_zero_of_mem {A : Type*} [AddCommGroup A] (l : List G) (g : G) (f : G → A)
    (hg : g ∈ l) (hf : Function.Periodic f g) : diffs (A := A) l f = 0 := by
  induction l with
  | nil => simp at hg
  | cons h l ih =>
    rcases List.mem_cons.mp hg with rfl | hg
    · exact (lineL_eq_zero g (diffs (A := A) l f)).mpr (diffs_periodic l g f hf)
    · change fwdDiff_aux.fwdDiffₗ G A h (diffs (A := A) l f) = 0
      rw [ih hg, map_zero]

private lemma periods_sup {A : Type*} (f : G → A) {h g a : G}
    (hf : Function.Periodic f h) (hg : Function.Periodic f g)
    (ha : a ∈ AddSubgroup.zmultiples h ⊔ AddSubgroup.zmultiples g) :
    Function.Periodic f a := by
  have hh : AddSubgroup.zmultiples h ≤ periods f := AddSubgroup.zmultiples_le.mpr hf
  have hg' : AddSubgroup.zmultiples g ≤ periods f := AddSubgroup.zmultiples_le.mpr hg
  exact (sup_le hh hg') ha

private lemma diffs_power {A : Type*} [AddCommGroup A] (l : List G) (f : G → A) (h a : G)
    (hf : Function.Periodic f h)
    (ha : ∀ g ∈ l, a ∈ AddSubgroup.zmultiples h ⊔ AddSubgroup.zmultiples g)
    (hd : diffs (A := A) l f = 0) : (fwdDiff_aux.fwdDiffₗ G A a ^ l.length) f = 0 := by
  induction l generalizing f with
  | nil => exact hd
  | cons g l ih =>
    have hl : Function.Periodic (diffs (A := A) l f) g := (lineL_eq_zero g _).mp hd
    have hla : fwdDiff_aux.fwdDiffₗ G A a (diffs (A := A) l f) = 0 := (lineL_eq_zero a _).mpr
      (periods_sup _ (diffs_periodic l h f hf) hl (ha g (by simp)))
    have hdl : diffs (A := A) l (fwdDiff_aux.fwdDiffₗ G A a f) = 0 := by
      rw [← mul_apply_eq_comp, (diffs_commute l a).eq, mul_apply_eq_comp]
      exact hla
    have hi := ih (fwdDiff_aux.fwdDiffₗ G A a f) (lineL_comp_periodic a h f hf)
      (fun g hg => ha g (List.mem_cons_of_mem _ hg)) hdl
    simpa only [List.length_cons, pow_succ, mul_apply_eq_comp] using hi

private lemma transverse (h : G) (hh : h ≠ 0) : det h (-h.2, h.1) ≠ 0 := by
  intro he
  have hx : h.1 = 0 := by
    dsimp [det] at he
    nlinarith [sq_nonneg h.1, sq_nonneg h.2]
  have hy : h.2 = 0 := by
    dsimp [det] at he
    nlinarith [sq_nonneg h.1, sq_nonneg h.2]
  exact hh (Prod.ext hx hy)

private lemma exists_common_transverse (h : G) (hh : h ≠ 0) (l : List G)
    (hl : ∀ g ∈ l, det h g ≠ 0) :
    ∃ a : G, det h a ≠ 0 ∧
      ∀ g ∈ l, a ∈ AddSubgroup.zmultiples h ⊔ AddSubgroup.zmultiples g := by
  induction l with
  | nil => exact ⟨(-h.2, h.1), transverse h hh, by simp⟩
  | cons g l ih =>
    obtain ⟨a, ha, hal⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    refine ⟨det h g • a, ?_, ?_⟩
    · rw [det_right_smul]
      exact mul_ne_zero (hl g (by simp)) ha
    · intro j hj
      rcases List.mem_cons.mp hj with hgj | hj
      · subst j
        rw [det_combination]
        apply AddSubgroup.add_mem
        · exact (show AddSubgroup.zmultiples h ≤
            AddSubgroup.zmultiples h ⊔ AddSubgroup.zmultiples g from le_sup_left)
            (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples h) _)
        · exact (show AddSubgroup.zmultiples g ≤
            AddSubgroup.zmultiples h ⊔ AddSubgroup.zmultiples g from le_sup_right)
            (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples g) _)
      · exact AddSubgroup.zsmul_mem _ (hal j hj) _

private lemma separated_representation {ι : Type*} (S : Finset ι)
    (p : ι → G) (f : ι → G → ℝ) (c : G → ℝ)
    (hp : ∀ i ∈ S, p i ≠ 0) (hf : ∀ i ∈ S, Function.Periodic (f i) (p i))
    (hpos : ∀ i ∈ S, ∀ x, 0 ≤ f i x) (hc : ∀ x, c x + ∑ i ∈ S, f i x = 1) :
    ∃ (T : Finset ι) (q : ι → G) (u : ι → G → ℝ),
      (∀ i ∈ T, q i ≠ 0) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → det (q i) (q j) ≠ 0) ∧
      (∀ i ∈ T, Function.Periodic (u i) (q i)) ∧
      (∀ i ∈ T, ∀ x, 0 ≤ u i x) ∧ (∀ x, c x + ∑ i ∈ T, u i x = 1) := by
  classical
  induction S using Finset.strongInductionOn generalizing p f with
  | _ S ih =>
    by_cases hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det (p i) (p j) ≠ 0
    · exact ⟨S, p, f, hp, hd, hf, hpos, hc⟩
    push Not at hd
    obtain ⟨i, hi, j, hj, hij, hd⟩ := hd
    obtain ⟨a, b, ha, hb, hab⟩ := common_period_of_det_zero (p i) (p j) (hp i hi) (hp j hj) hd
    let q := Function.update p i (a • p i)
    let u := Function.update f i (f i + f j)
    apply ih (S.erase j) (Finset.erase_ssubset hj) q u
    · intro k hk
      by_cases hki : k = i
      · subst k
        simp only [q, Function.update_self]
        exact smul_ne_zero ha (hp i hi)
      · simpa [q, hki] using hp k (Finset.mem_of_mem_erase hk)
    · intro k hk
      by_cases hki : k = i
      · subst k
        simp only [q, u, Function.update_self]
        apply (hf i hi).zsmul a |>.add
        rw [hab]
        exact (hf j hj).zsmul b
      · simpa [q, u, hki] using hf k (Finset.mem_of_mem_erase hk)
    · intro k hk x
      by_cases hki : k = i
      · subst k
        simpa [u] using add_nonneg (hpos i hi x) (hpos j hj x)
      · simpa [u, hki] using hpos k (Finset.mem_of_mem_erase hk) x
    · intro x
      have his : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
      have hu : ∑ k ∈ S.erase j, u k x = ∑ k ∈ S, f k x := by
        rw [← Finset.add_sum_erase _ _ his]
        have he : ∑ k ∈ (S.erase j).erase i, u k x =
            ∑ k ∈ (S.erase j).erase i, f k x := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [u, (Finset.mem_erase.mp hk).1]
        rw [he]
        simp only [u, Function.update_self, Pi.add_apply]
        rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ his]
        ring
      rw [hu]
      exact hc x

private noncomputable def realbit (c : G → Bool) : G → ℝ := fun x => Bool.toNat (c x)

private lemma realbit_mem (c : G → Bool) (x : G) : realbit c x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact Nat.cast_nonneg _
  · change (Bool.toNat (c x) : ℝ) ≤ 1
    exact_mod_cast Bool.toNat_le (c x)

private noncomputable def average (c : G → Bool) (v : G) (N n : ℕ) (x : G) : ℝ :=
  birkhoffAverage ℝ (fun y : G => y - N • v) (realbit c) (n + 1) (x - v)

private lemma average_formula (c : G → Bool) (v : G) (N n : ℕ) (x : G) :
    average c v N n x = ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), realbit c (x - (j * N + 1) • v) := by
  have hi (j : ℕ) : (fun y : G => y - N • v)^[j] (x - v) =
      x - (j * N + 1) • v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [Nat.succ_mul, add_nsmul, one_nsmul, sub_sub]
      congr 1
      abel
  simp only [average, birkhoffAverage, birkhoffSum, hi, smul_eq_mul]

private lemma average_mem (c : G → Bool) (v : G) (N n : ℕ) (x : G) :
    average c v N n x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [average_formula]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.zero_lt_succ n)
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hn.le)
      (Finset.sum_nonneg fun j _ => (realbit_mem c _).1)
  · apply (inv_mul_le_iff₀ hn).mpr
    calc
      (∑ j ∈ Finset.range (n + 1), realbit c (x - (j * N + 1) • v)) ≤
          ∑ _j ∈ Finset.range (n + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun j _ => (realbit_mem c _).2)
      _ = _ := by simp

private lemma average_sum {ι : Type*} [Fintype ι] (v : ι → G) (c : G → Bool)
    (hc : tiles v c) (hne : 0 < Fintype.card ι) (n : ℕ) (x : G) :
    ∑ i, average c (v i) (Fintype.card ι).factorial n x = 1 := by
  simp_rw [average_formula]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he (j : ℕ) : ∑ i, realbit c (x - (j * (Fintype.card ι).factorial + 1) • v i) = 1 := by
    simp only [realbit]
    exact_mod_cast arithmetic_dilation v c hc hne j x
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

private lemma average_zero (c : G → Bool) (N n : ℕ) (x : G) :
    average c 0 N n x = realbit c x := by
  rw [average_formula]
  simp only [smul_zero, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_mul]

private lemma average_almost_periodic (c : G → Bool) (v : G) (N : ℕ) (x : G) :
    Filter.Tendsto (fun n : ℕ => average c v N n (x - N • v) - average c v N n x)
      Filter.atTop (𝓝 0) := by
  have hb : Bornology.IsBounded (Set.range (realbit c)) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (Set.range_subset_iff.mpr (realbit_mem c))
  have hh := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb
    (fun y : G => y - N • v) (x - v)
  have hn : Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_add_atTop_nat 1
  simpa only [average, Function.comp_def, sub_right_comm x (N • v) v] using hh.comp hn

private lemma positive_representation {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → G) (c : G → Bool) (hc : tiles v c) :
    ∃ f : ι → G → ℝ,
      (∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, Function.Periodic (f i) ((Fintype.card ι).factorial • v i)) ∧
      (∀ x, ∑ i, f i x = 1) ∧ (∀ i, v i = 0 → f i = realbit c) := by
  classical
  let N := (Fintype.card ι).factorial
  let seq : ℕ → ι → G → Set.Icc (0 : ℝ) 1 := fun n i x =>
    ⟨average c (v i) N n x, average_mem c (v i) N n x⟩
  obtain ⟨z, r, hr, hz⟩ := CompactSpace.tendsto_subseq seq
  let f : ι → G → ℝ := fun i x => z i x
  have hf (i : ι) (x : G) : Filter.Tendsto (fun n => average c (v i) N (r n) x)
      Filter.atTop (𝓝 (f i x)) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      ((continuous_apply x).tendsto _ |>.comp ((continuous_apply i).tendsto _ |>.comp hz))
  refine ⟨f, fun i x => (z i x).2, ?_, ?_, ?_⟩
  · intro i x
    have h0 := (average_almost_periodic c (v i) N (x + N • v i)).comp hr.tendsto_atTop
    have h1 := (hf i x).sub (hf i (x + N • v i))
    have he : f i x - f i (x + N • v i) = 0 :=
      tendsto_nhds_unique h1 (by simpa only [Function.comp_def, add_sub_cancel_right] using h0)
    exact (sub_eq_zero.mp he).symm
  · intro x
    have hsum := tendsto_finsetSum Finset.univ (fun i _ => hf i x)
    have he (n : ℕ) : ∑ i, average c (v i) N (r n) x = 1 :=
      average_sum v c hc Fintype.card_pos (r n) x
    exact tendsto_nhds_unique hsum (by simpa only [he] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 1)))
  · intro i hi
    funext x
    have he : Filter.Tendsto (fun _ : ℕ => realbit c x) Filter.atTop (𝓝 (f i x)) := by
      simpa only [hi, average_zero] using hf i x
    exact tendsto_nhds_unique he tendsto_const_nhds

private lemma normalized_representation {ι : Type*} [Fintype ι]
    (v : ι → G) (hv : Function.Injective v) (o : ι) (ho : v o = 0)
    (c : G → Bool) (hc : tiles v c) :
    ∃ (T : Finset ι) (p : ι → G) (u : ι → G → ℝ),
      (∀ i ∈ T, p i ≠ 0) ∧
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j → det (p i) (p j) ≠ 0) ∧
      (∀ i ∈ T, Function.Periodic (u i) (p i)) ∧
      (∀ i ∈ T, ∀ x, 0 ≤ u i x) ∧
      (∀ x, realbit c x + ∑ i ∈ T, u i x = 1) := by
  classical
  let : Nonempty ι := ⟨o⟩
  obtain ⟨f, hf, hp, hs, hz⟩ := positive_representation v c hc
  let p : ι → G := fun i => (Fintype.card ι).factorial • v i
  apply separated_representation (Finset.univ.erase o) p f (realbit c)
  · intro i hi
    have hio := (Finset.mem_erase.mp hi).1
    have hvi : v i ≠ 0 := fun hh => hio (hv (hh.trans ho.symm))
    exact smul_ne_zero (Nat.factorial_ne_zero _) hvi
  · intro i _
    exact hp i
  · intro i _ x
    exact (hf i x).1
  · intro x
    have hh := hs x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ o), hz o ho] at hh
    exact hh

private abbrev Cube (ι : Type*) := (G → Bool) × (ι → G → Set.Icc (0 : ℝ) 1)

private def shiftCube {ι : Type*} (g : G) (z : Cube ι) : Cube ι :=
  (fun x => z.1 (x + g), fun i x => z.2 i (x + g))

private lemma shiftCube_add {ι : Type*} (a b : G) (z : Cube ι) :
    shiftCube a (shiftCube b z) = shiftCube (a + b) z := by
  ext <;> simp [shiftCube, add_left_comm, add_comm]

private lemma continuous_shiftCube {ι : Type*} (g : G) : Continuous (shiftCube (ι := ι) g) := by
  unfold shiftCube
  fun_prop

private def admissible {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → G) (p : κ → G) :
    Set (Cube κ) := {z | tiles v z.1 ∧
      (∀ i, Function.Periodic (z.2 i) (p i)) ∧
      ∀ x, realbit z.1 x + ∑ i, (z.2 i x : ℝ) = 1}

private lemma continuous_realbit_eval {κ : Type*} (x : G) :
    Continuous (fun z : Cube κ => realbit z.1 x) := by
  have hb : Continuous (fun b : Bool => (Bool.toNat b : ℝ)) := continuous_of_discreteTopology
  exact hb.comp ((continuous_apply x).comp continuous_fst)

private lemma closed_forall {A B : Type*} [TopologicalSpace A] (P : B → A → Prop)
    (hP : ∀ b, IsClosed {a | P b a}) : IsClosed {a | ∀ b, P b a} := by
  have he : {a | ∀ b, P b a} = ⋂ b, {a | P b a} := by ext; simp
  rw [he]
  exact isClosed_iInter hP

private lemma isClosed_admissible {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → G) (p : κ → G) :
    IsClosed (admissible v p) := by
  have ht : IsClosed {z : Cube κ | tiles v z.1} := by
    change IsClosed {z : Cube κ | ∀ x, ∑ i, Bool.toNat (z.1 (x - v i)) = 1}
    apply closed_forall
    intro x
    apply isClosed_eq _ continuous_const
    apply continuous_finsetSum
    intro i hi
    exact (continuous_of_discreteTopology : Continuous Bool.toNat).comp
      ((continuous_apply _).comp continuous_fst)
  have hp : IsClosed {z : Cube κ | ∀ i, Function.Periodic (z.2 i) (p i)} := by
    apply closed_forall
    intro i
    change IsClosed {z : Cube κ | ∀ x, z.2 i (x + p i) = z.2 i x}
    apply closed_forall
    intro x
    apply isClosed_eq <;> fun_prop
  have hs : IsClosed {z : Cube κ | ∀ x, realbit z.1 x + ∑ i, (z.2 i x : ℝ) = 1} := by
    apply closed_forall
    intro x
    apply isClosed_eq _ continuous_const
    apply (continuous_realbit_eval x).add
    apply continuous_finsetSum
    intro i hi
    fun_prop
  exact ht.inter (hp.inter hs)

private lemma shift_admissible {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → G) (p : κ → G)
    (g : G) {z : Cube κ} (hz : z ∈ admissible v p) : shiftCube g z ∈ admissible v p := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hh := hz.1 (x + g)
    simpa only [shiftCube, sub_add_eq_add_sub, add_right_comm x g] using hh
  · intro i x
    change z.2 i (x + p i + g) = z.2 i (x + g)
    rw [add_right_comm, hz.2.1 i]
  · intro x
    exact hz.2.2 (x + g)

private lemma nonempty_admissible {ι : Type*} [Fintype ι]
    (v : ι → G) (hv : Function.Injective v) (o : ι) (ho : v o = 0)
    (c : G → Bool) (hc : tiles v c) :
    ∃ (T : Finset ι) (p : T → G), (∀ i, p i ≠ 0) ∧
      (Pairwise fun i j => det (p i) (p j) ≠ 0) ∧ (admissible v p).Nonempty := by
  classical
  obtain ⟨T, p, u, hp, hsep, hu, hpos, hs⟩ := normalized_representation v hv o ho c hc
  refine ⟨T, fun i => p i, fun i => hp i i.2, ?_, ?_⟩
  · intro i j hij
    exact hsep i i.2 j j.2 (fun hh => hij (Subtype.ext hh))
  · have hle (i : T) (x : G) : u i x ≤ 1 := by
      have h1 := hs x
      have h2 := Finset.single_le_sum (fun j hj => hpos j hj x) i.2
      have h3 := (realbit_mem c x).1
      linarith
    refine ⟨(c, fun i x => ⟨u i x, hpos i i.2 x, hle i x⟩), hc, ?_, ?_⟩
    · intro i x
      exact Subtype.ext (hu i i.2 x)
    · intro x
      change realbit c x + ∑ i : T, u i x = 1
      rw [Finset.sum_coe_sort_eq_attach, Finset.sum_attach T (fun i => u i x)]
      exact hs x

private def minimalCandidate {κ : Type*} (Λ : AddSubgroup G)
    (X Y : Set (Cube κ)) : Prop :=
  Y ⊆ X ∧ IsClosed Y ∧ Y.Nonempty ∧
    ∀ g : Λ, ∀ z ∈ Y, shiftCube g z ∈ Y

private lemma exists_minimal_subspace {κ : Type*} (Λ : AddSubgroup G) (X : Set (Cube κ))
    (hX : IsClosed X) (hne : X.Nonempty)
    (hi : ∀ g : Λ, ∀ z ∈ X, shiftCube g z ∈ X) :
    ∃ Y, Minimal (minimalCandidate Λ X) Y := by
  classical
  let S : Set (Set (Cube κ)) := {Y | minimalCandidate Λ X Y}
  apply zorn_superset S
  intro c hc hchain
  by_cases he : c = ∅
  · subst c
    exact ⟨X, ⟨Set.Subset.rfl, hX, hne, hi⟩, by simp⟩
  have hn : c.Nonempty := Set.nonempty_iff_ne_empty.mpr he
  refine ⟨⋂₀ c, ?_, fun Y hY => Set.sInter_subset_of_mem hY⟩
  refine ⟨?_, isClosed_sInter (fun Y hY => (hc hY).2.1), ?_, ?_⟩
  · obtain ⟨Y, hY⟩ := hn
    exact (Set.sInter_subset_of_mem hY).trans (hc hY).1
  · let : Nonempty c := hn.coe_sort
    rw [Set.sInter_eq_iInter]
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · intro Y Z
      rcases hchain.total Y.2 Z.2 with h | h
      · exact ⟨Y, Set.Subset.rfl, h⟩
      · exact ⟨Z, h, Set.Subset.rfl⟩
    · intro Y
      exact (hc Y.2).2.2.1
    · intro Y
      exact (hc Y.2).2.1.isCompact
    · intro Y
      exact (hc Y.2).2.1
  · intro g z hz
    exact Set.mem_sInter.mpr (fun Y hY => (hc hY).2.2.2 g z (Set.mem_sInter.mp hz Y hY))

private lemma minimal_orbit_dense {κ : Type*} (Λ : AddSubgroup G) (X Y : Set (Cube κ))
    (hY : Minimal (minimalCandidate Λ X) Y) {z : Cube κ} (hz : z ∈ Y) :
    closure (Set.range (fun g : Λ => shiftCube g z)) = Y := by
  apply hY.eq_of_subset
  · refine ⟨?_, isClosed_closure, ?_, ?_⟩
    · apply Set.Subset.trans _ hY.prop.1
      apply closure_minimal _ hY.prop.2.1
      exact Set.range_subset_iff.mpr (fun g => hY.prop.2.2.2 g z hz)
    · exact (Set.range_nonempty (fun g : Λ => shiftCube g z)).closure
    · intro g w hw
      exact map_mem_closure (continuous_shiftCube g) hw
        (fun t ht => by
          obtain ⟨a, rfl⟩ := ht
          exact ⟨g + a, (shiftCube_add g a z).symm⟩)
  · apply closure_minimal _ hY.prop.2.1
    exact Set.range_subset_iff.mpr (fun g => hY.prop.2.2.2 g z hz)

private lemma minimal_cover {κ : Type*} (Λ : AddSubgroup G) (X Y : Set (Cube κ))
    (hY : Minimal (minimalCandidate Λ X) Y) (O : Set (Cube κ)) (hO : IsOpen O)
    (hne : (Y ∩ O).Nonempty) :
    ∃ S : Finset Λ, ∀ z ∈ Y, ∃ g ∈ S, shiftCube g z ∈ O := by
  have hcover : Y ⊆ ⋃ g : Λ, (shiftCube g) ⁻¹' O := by
    intro z hz
    obtain ⟨w, hwY, hwO⟩ := hne
    have hw := hwY
    rw [← minimal_orbit_dense Λ X Y hY hz] at hw
    obtain ⟨u, huO, hu⟩ := (mem_closure_iff_nhds.mp hw) O (hO.mem_nhds hwO)
    obtain ⟨g, rfl⟩ := hu
    exact Set.mem_iUnion.mpr ⟨g, huO⟩
  obtain ⟨S, hS⟩ := hY.prop.2.1.isCompact.elim_finite_subcover
    (fun g : Λ => (shiftCube g) ⁻¹' O)
    (fun g => hO.preimage (continuous_shiftCube g)) hcover
  refine ⟨S, fun z hz => ?_⟩
  obtain ⟨g, hg⟩ := Set.mem_iUnion.mp (hS hz)
  obtain ⟨hgs, hgz⟩ := Set.mem_iUnion.mp hg
  exact ⟨g, hgs, hgz⟩

private lemma circle_sum_zero {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → G) (p : κ → G)
    {z : Cube κ} (hz : z ∈ admissible v p) :
    (∑ i, (fun x : G => ((z.2 i x : ℝ) : AddCircle (1 : ℝ)))) = 0 := by
  funext x
  have h := hz.2.2 x
  have hsum : ∑ i, (z.2 i x : ℝ) = 1 - realbit z.1 x := by linarith
  rw [Finset.sum_apply]
  have he : (∑ i, ((z.2 i x : ℝ) : AddCircle (1 : ℝ))) =
      ((∑ i, (z.2 i x : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _).symm
  rw [he, hsum]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨1 - (Bool.toNat (z.1 x) : ℤ), ?_⟩
  simp only [realbit, zsmul_eq_mul, mul_one, Int.cast_sub, Int.cast_one, Int.cast_natCast]

private lemma component_zero_at_true {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → G) (p : κ → G) {z : Cube κ} (hz : z ∈ admissible v p)
    (x : G) (hx : z.1 x = true) (i : κ) : (z.2 i x : ℝ) = 0 := by
  have hs := hz.2.2 x
  have hbit : realbit z.1 x = 1 := by simp [realbit, hx, Bool.toNat]
  rw [hbit] at hs
  have hle : (z.2 i x : ℝ) ≤ ∑ j, (z.2 j x : ℝ) :=
    Finset.single_le_sum (fun j _ => (z.2 j x).2.1) (Finset.mem_univ i)
  have hnon := (z.2 i x).2.1
  linarith

private lemma uniform_component_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → G) (p : κ → G) (hp : ∀ i, p i ≠ 0)
    (hsep : Pairwise fun i j => det (p i) (p j) ≠ 0) (i : κ) :
    ∃ a : G, ∃ k : ℕ, det (p i) a ≠ 0 ∧ ∀ z ∈ admissible v p,
      (fwdDiff_aux.fwdDiffₗ G (AddCircle (1 : ℝ)) a ^ k)
        (fun x => ((z.2 i x : ℝ) : AddCircle (1 : ℝ))) = 0 := by
  classical
  let l : List G := ((Finset.univ.erase i).toList).map p
  have hl : ∀ g ∈ l, det (p i) g ≠ 0 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    exact hsep ((Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1.symm)
  obtain ⟨a, ha, hal⟩ := exists_common_transverse (p i) (hp i) l hl
  refine ⟨a, l.length, ha, ?_⟩
  intro z hz
  let f : κ → G → AddCircle (1 : ℝ) := fun j x => (z.2 j x : ℝ)
  have hf (j : κ) : Function.Periodic (f j) (p j) := fun x =>
    congrArg (fun t : Set.Icc (0 : ℝ) 1 => ((t : ℝ) : AddCircle (1 : ℝ))) (hz.2.1 j x)
  apply diffs_power l (f i) (p i) a (hf i) hal
  have hs : ∑ j, f j = 0 := circle_sum_zero v p hz
  have hsum := congrArg (fun u => diffs (A := AddCircle (1 : ℝ)) l u) hs
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hsum
  · exact hsum
  · intro j hj hji
    apply diffs_zero_of_mem l (p j) (f j) _ (hf j)
    exact List.mem_map.mpr ⟨j, Finset.mem_toList.mpr (by simp [hji]), rfl⟩
  · simp

private lemma line_infinite_zeros_of_minimal {κ : Type*}
    (Λ : AddSubgroup G) (hΛ : Λ.FiniteIndex) (X Y : Set (Cube κ))
    (hY : Minimal (minimalCandidate Λ X) Y) (i : κ) (p a : G)
    (hsub : Λ ≤ AddSubgroup.zmultiples p ⊔ AddSubgroup.zmultiples a)
    (hp : ∀ z ∈ Y, Function.Periodic (z.2 i) p)
    (x : G) (htrue : ∃ w ∈ Y, w.1 x = true)
    (hzero : ∀ w ∈ Y, w.1 x = true → (w.2 i x : ℝ) = 0)
    {z : Cube κ} (hz : z ∈ Y) :
    {n : ℤ | ((z.2 i (x + n • a) : ℝ) : AddCircle (1 : ℝ)) = 0}.Infinite := by
  classical
  let O : Set (Cube κ) := {w | w.1 x = true}
  have hO : IsOpen O := (isOpen_discrete ({true} : Set Bool)).preimage
    (show Continuous (fun w : Cube κ => w.1 x) by fun_prop)
  obtain ⟨S, hS⟩ := minimal_cover Λ X Y hY O hO htrue
  have he (n : ℤ) : ∃ g : S, z.1 (x + n • (Λ.index • a) + (g : Λ)) = true := by
    let gn : Λ := ⟨n • (Λ.index • a), Λ.zsmul_mem (Λ.nsmul_index_mem a) n⟩
    obtain ⟨g, hg, hgz⟩ := hS (shiftCube gn z) (hY.prop.2.2.2 gn z hz)
    refine ⟨⟨g, hg⟩, ?_⟩
    change z.1 ((x + g) + (n • (Λ.index • a))) = true at hgz
    simpa only [add_right_comm x] using hgz
  choose g hg using he
  obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber g
  let W : Set ℤ := g ⁻¹' {d}
  have hW : W.Infinite := Set.infinite_coe_iff.mp hd
  have hdm := hsub (d : Λ).2
  obtain ⟨y, hy, z', hz', hsum⟩ := AddSubgroup.mem_sup.mp hdm
  obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  obtain ⟨s, hs⟩ := AddSubgroup.mem_zmultiples_iff.mp hz'
  have hde : ((d : Λ) : G) = r • p + s • a := by
    rw [← hr, ← hs] at hsum
    exact hsum.symm
  have hN : (Λ.index : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hΛ.index_ne_zero
  apply Set.infinite_of_injOn_mapsTo (s := W) (f := fun n : ℤ => n * Λ.index + s) _ _ hW
  · intro m hm n hn heq
    exact mul_right_cancel₀ hN (add_right_cancel heq)
  · intro n hn
    have hgd : g n = d := hn
    have hc := hg n
    rw [hgd, hde] at hc
    have hc' : (shiftCube (n • (Λ.index • a) + (d : Λ)) z).1 x = true := by
      change z.1 (x + (n • (Λ.index • a) + (d : Λ))) = true
      simpa only [hde, add_assoc] using hc
    have hmem : n • (Λ.index • a) + ((d : Λ) : G) ∈ Λ :=
      Λ.add_mem (Λ.zsmul_mem (Λ.nsmul_index_mem a) n) (d : Λ).2
    have h0 := hzero (shiftCube (n • (Λ.index • a) + (d : Λ)) z)
      (hY.prop.2.2.2 ⟨_, hmem⟩ z hz) hc'
    change (z.2 i (x + (n • (Λ.index • a) + (d : Λ))) : ℝ) = 0 at h0
    rw [hde, ← natCast_zsmul, smul_smul] at h0
    have harg : x + ((n * (Λ.index : ℤ)) • a + (r • p + s • a)) =
        (x + (n * (Λ.index : ℤ) + s) • a) + r • p := by rw [add_smul]; abel
    rw [harg, (hp z hz).zsmul r] at h0
    change ((z.2 i (x + (n * (Λ.index : ℤ) + s) • a) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [h0]
    rfl

private lemma relative_periodic_from_line {A : Type*} (f : G → A) (p a x : G) (t : ℤ)
    (hp : Function.Periodic f p)
    (ht : Function.Periodic (fun n : ℤ => f (x + n • a)) t)
    (y g : G)
    (hy : y - x ∈ AddSubgroup.zmultiples p ⊔ AddSubgroup.zmultiples a)
    (hg : g ∈ AddSubgroup.zmultiples p ⊔ AddSubgroup.zmultiples (t • a)) :
    f (y + g) = f y := by
  obtain ⟨r, s, hys⟩ := two_span_decompose hy
  obtain ⟨u, v, hgs⟩ := two_span_decompose hg
  have hy' : y = x + s • a + r • p := by
    rw [sub_eq_iff_eq_add] at hys
    simpa [add_comm, add_left_comm, add_assoc] using hys
  rw [hy', hgs, smul_smul]
  have he : (x + s • a + r • p) + (u • p + (v * t) • a) =
      (x + (s + v * t) • a) + (r + u) • p := by
    rw [add_smul, add_smul]
    abel
  rw [he, hp.zsmul (r + u), hp.zsmul r]
  simpa only [zsmul_eq_mul, Int.cast_id] using ht.zsmul v s

private lemma occupied_relative_periods {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → G) (p : κ → G) (a : κ → G) (k : κ → ℕ)
    (ha : ∀ i, det (p i) (a i) ≠ 0)
    (hk : ∀ i, ∀ z ∈ admissible v p,
      (fwdDiff_aux.fwdDiffₗ G (AddCircle (1 : ℝ)) (a i) ^ k i)
        (fun x => ((z.2 i x : ℝ) : AddCircle (1 : ℝ))) = 0)
    (Λ : AddSubgroup G) (hΛ : Λ.FiniteIndex)
    (hsub : ∀ i, Λ ≤ AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (a i))
    (Y : Set (Cube κ)) (hY : Minimal (minimalCandidate Λ (admissible v p)) Y)
    {z : Cube κ} (hz : z ∈ Y) (x : G) (hx : z.1 x = true) (i : κ) :
    ∃ K : AddSubgroup G, K.FiniteIndex ∧ K ≤ Λ ∧
      ∀ y, y - x ∈ Λ → ∀ g ∈ K,
        ((z.2 i (y + g) : ℝ) : AddCircle (1 : ℝ)) = (z.2 i y : ℝ) := by
  have hzi := hY.prop.1 hz
  let f : G → AddCircle (1 : ℝ) := fun y => (z.2 i y : ℝ)
  have hzeros : {n : ℤ | f (x + n • a i) = 0}.Infinite :=
    line_infinite_zeros_of_minimal Λ hΛ (admissible v p) Y hY i (p i) (a i)
      (hsub i) (fun w hw => (hY.prop.1 hw).2.1 i) x ⟨z, hz, hx⟩
      (fun w hw hwx => component_zero_at_true v p (hY.prop.1 hw) x hwx i) hz
  have hdiff : (fwdDiff (1 : ℤ))^[k i] (fun n : ℤ => f (x + n • a i)) = 0 := by
    funext n
    rw [fwdDiff_restrict]
    have hd := hk i z hzi
    change (fwdDiff_aux.fwdDiffₗ G (AddCircle (1 : ℝ)) (a i) ^ k i) f = 0 at hd
    rw [hd]
    rfl
  obtain ⟨t, ht, hpt⟩ := circle_diff_periodic_of_infinite_zeros _ (k i) hdiff hzeros
  let H := AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (t • a i)
  have hH : H.FiniteIndex := finiteIndex_of_det
    (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples (p i)))
    (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples (t • a i)))
    (by rw [det_right_smul]; exact mul_ne_zero ht (ha i))
  let : Λ.FiniteIndex := hΛ
  let : H.FiniteIndex := hH
  refine ⟨Λ ⊓ H, inferInstance, inf_le_left, ?_⟩
  intro y hy g hg
  exact relative_periodic_from_line f (p i) (a i) x t
    (fun y => congrArg (fun r : Set.Icc (0 : ℝ) 1 => ((r : ℝ) : AddCircle (1 : ℝ)))
      (hzi.2.1 i y)) hpt y g (hsub i hy) hg.2

private lemma uniform_relative_periods {κ : Type*} [Finite κ] (Λ : AddSubgroup G)
    (hΛ : Λ.FiniteIndex) (c : G → Bool) (f : κ → G → AddCircle (1 : ℝ))
    (hlocal : ∀ x, c x = true → ∀ i,
      ∃ K : AddSubgroup G, K.FiniteIndex ∧ K ≤ Λ ∧
        ∀ y, y - x ∈ Λ → ∀ g ∈ K, f i (y + g) = f i y) :
    ∃ K : AddSubgroup G, K.FiniteIndex ∧ K ≤ Λ ∧
      ∀ x, c x = true → ∀ i, ∀ g ∈ K, f i (x + g) = f i x := by
  classical
  let : Λ.FiniteIndex := hΛ
  let : Fintype (G ⧸ Λ) := Fintype.ofFinite _
  have hq (q : G ⧸ Λ) (i : κ) :
      ∃ K : AddSubgroup G, K.FiniteIndex ∧ K ≤ Λ ∧
        ∀ x, (QuotientAddGroup.mk x : G ⧸ Λ) = q → c x = true →
          ∀ g ∈ K, f i (x + g) = f i x := by
    by_cases he : ∃ x, (QuotientAddGroup.mk x : G ⧸ Λ) = q ∧ c x = true
    · obtain ⟨x, hx, hcx⟩ := he
      obtain ⟨K, hK, hKL, hp⟩ := hlocal x hcx i
      refine ⟨K, hK, hKL, ?_⟩
      intro y hy hcy g hg
      exact hp y (QuotientAddGroup.eq_iff_sub_mem.mp (hy.trans hx.symm)) g hg
    · exact ⟨Λ, hΛ, le_rfl, fun x hx hcx => False.elim (he ⟨x, hx, hcx⟩)⟩
  choose K hK hKL hp using hq
  let L : AddSubgroup G := Λ ⊓ ⨅ q : G ⧸ Λ, ⨅ i : κ, K q i
  have hL : L.FiniteIndex := by
    have ht : (⨅ q : G ⧸ Λ, ⨅ i : κ, K q i).FiniteIndex :=
      AddSubgroup.finiteIndex_iInf (fun q => AddSubgroup.finiteIndex_iInf (hK q))
    let : (⨅ q : G ⧸ Λ, ⨅ i : κ, K q i).FiniteIndex := ht
    exact inferInstance
  refine ⟨L, hL, inf_le_left, ?_⟩
  intro x hcx i g hg
  apply hp (QuotientAddGroup.mk x) i x rfl hcx g
  exact (show L ≤ K (QuotientAddGroup.mk x) i from
    le_trans inf_le_right (iInf_le_of_le _ (iInf_le _ _))) hg

private lemma binary_of_circle_zero (r : Set.Icc (0 : ℝ) 1)
    (h : ((r : ℝ) : AddCircle (1 : ℝ)) = 0) : (r : ℝ) = 0 ∨ (r : ℝ) = 1 := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  simp only [zsmul_eq_mul, mul_one] at hn
  have h0 : (0 : ℤ) ≤ n := by exact_mod_cast hn ▸ r.2.1
  have h1 : n ≤ (1 : ℤ) := by exact_mod_cast hn ▸ r.2.2
  have he : n = 0 ∨ n = 1 := by omega
  rcases he with rfl | rfl
  · exact Or.inl (by simpa using hn.symm)
  · exact Or.inr (by simpa using hn.symm)

private lemma toNat_injective : Function.Injective Bool.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [Bool.toNat]

private lemma realbit_eq_iff (c : G → Bool) (x y : G) : realbit c x = realbit c y ↔ c x = c y := by
  constructor
  · intro h
    apply toNat_injective
    dsimp [realbit] at h
    exact_mod_cast h
  · intro h
    simp [realbit, h]

private lemma no_two_ones {κ : Type*} [Fintype κ] (u : κ → ℝ)
    (h0 : ∀ i, 0 ≤ u i) (hs : ∑ i, u i ≤ 1) (i j : κ) (hij : i ≠ j)
    (hi : u i = 1) (hj : u j = 1) : False := by
  classical
  have hji : j ∈ Finset.univ.erase i := by simp [hij.symm]
  have hl : u j ≤ ∑ k ∈ Finset.univ.erase i, u k :=
    Finset.single_le_sum (fun k _ => h0 k) hji
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
  linarith

private lemma separated_ones {κ : Type*} [Fintype κ]
    (u : κ → G → ℝ) (p : κ → G)
    (h0 : ∀ i x, 0 ≤ u i x) (hs : ∀ x, ∑ i, u i x ≤ 1)
    (hp : ∀ i, Function.Periodic (u i) (p i))
    (i j : κ) (hij : i ≠ j) (x y : G) (hi : u i x = 1) (hj : u j y = 1)
    (hd : y - x ∈ AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (p j)) : False := by
  obtain ⟨r, s, hrs⟩ := two_span_decompose hd
  have he : y - s • p j = x + r • p i := by
    rw [sub_eq_iff_eq_add] at hrs
    rw [hrs]
    abel
  have hji : u j (x + r • p i) = 1 := by
    rw [← he, sub_eq_add_neg, ← neg_smul, (hp j).zsmul (-s)]
    exact hj
  exact no_two_ones (fun k => u k (x + r • p i))
    (fun k => h0 k _) (hs _) i j hij (by rw [(hp i).zsmul r]; exact hi) hji

private lemma coset_binary_periods {κ : Type*} [Fintype κ]
    (c : G → Bool) (u : κ → G → ℝ) (p : κ → G)
    (hp0 : ∀ i, p i ≠ 0) (hsep : Pairwise fun i j => det (p i) (p j) ≠ 0)
    (hp : ∀ i, Function.Periodic (u i) (p i))
    (h0 : ∀ i x, 0 ≤ u i x) (hs : ∀ x, realbit c x + ∑ i, u i x = 1)
    (K : AddSubgroup G) (hK : K.FiniteIndex)
    (hb : ∀ x, c x = true → ∀ y, y - x ∈ K → ∀ i, u i y = 0 ∨ u i y = 1) :
    ∃ L : AddSubgroup G, L.FiniteIndex ∧ ∀ q : G ⧸ L,
      ∃ h : G, h ≠ 0 ∧ h ∈ L ∧
        ∀ x, (QuotientAddGroup.mk x : G ⧸ L) = q → c (x + h) = c x := by
  classical
  let H : κ → κ → AddSubgroup G := fun i j => if i = j then ⊤ else
    AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (p j)
  have hH : ∀ i j, (H i j).FiniteIndex := by
    intro i j
    by_cases hij : i = j
    · simp only [H, ite_eq_left hij]; infer_instance
    · simp only [H, ite_eq_right hij]
      exact finiteIndex_of_det
        (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples (p i)))
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples (p j))) (hsep hij)
  let L : AddSubgroup G := K ⊓ ⨅ i, ⨅ j, H i j
  have hL : L.FiniteIndex := by
    let : K.FiniteIndex := hK
    have ht := AddSubgroup.finiteIndex_iInf
      (fun i => AddSubgroup.finiteIndex_iInf (hH i))
    let : (⨅ i, ⨅ j, H i j).FiniteIndex := ht
    exact inferInstance
  have hLK : L ≤ K := inf_le_left
  have hLH (i j : κ) (hij : i ≠ j) : L ≤
      AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (p j) := by
    have hh : L ≤ H i j := le_trans inf_le_right (iInf_le_of_le i (iInf_le _ j))
    simpa only [H, ite_eq_right hij] using hh
  have hsum (x : G) : ∑ i, u i x ≤ 1 := by
    have hn := (realbit_mem c x).1
    have he := hs x
    linarith
  refine ⟨L, hL, ?_⟩
  intro q
  have hper (h : G) : L.index • h ∈ L := L.nsmul_index_mem h
  have hn : L.index ≠ 0 := hL.index_ne_zero
  by_cases he : ∃ y, (QuotientAddGroup.mk y : G ⧸ L) = q ∧ c y = true
  · obtain ⟨y, hy, hcy⟩ := he
    have hbin (x : G) (hx : (QuotientAddGroup.mk x : G ⧸ L) = q) (i : κ) :
        u i x = 0 ∨ u i x = 1 :=
      hb y hcy x (hLK (QuotientAddGroup.eq_iff_sub_mem.mp (hx.trans hy.symm))) i
    by_cases ho : ∃ j : κ, ∃ w, (QuotientAddGroup.mk w : G ⧸ L) = q ∧ u j w = 1
    · obtain ⟨j, w, hw, hjw⟩ := ho
      refine ⟨L.index • p j, smul_ne_zero hn (hp0 j), hper _, ?_⟩
      intro x hx
      have hxh : (QuotientAddGroup.mk (x + L.index • p j) : G ⧸ L) = q := by
        apply Eq.trans _ hx
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        simpa only [add_sub_cancel_left] using hper (p j)
      have hu (z : G) (hz : (QuotientAddGroup.mk z : G ⧸ L) = q) (i : κ) (hij : i ≠ j) :
          u i z = 0 := by
        rcases hbin z hz i with hh | hh
        · exact hh
        · exact False.elim (separated_ones u p h0 hsum hp j i hij.symm w z hjw hh
            (hLH j i hij.symm (QuotientAddGroup.eq_iff_sub_mem.mp (hz.trans hw.symm))))
      have hsu (z : G) (hz : (QuotientAddGroup.mk z : G ⧸ L) = q) :
          ∑ i, u i z = u j z := by
        apply Finset.sum_eq_single j
        · intro i hi hij; exact hu z hz i hij
        · simp
      have h1 := hs x
      have h2 := hs (x + L.index • p j)
      rw [hsu x hx] at h1
      rw [hsu _ hxh, (hp j).nsmul L.index] at h2
      apply (realbit_eq_iff c _ _).mp
      linarith
    · refine ⟨L.index • (1, 0), smul_ne_zero hn
        (by intro h; have := congrArg Prod.fst h; simp at this),
        hper _, ?_⟩
      intro x hx
      have hxh : (QuotientAddGroup.mk (x + L.index • (1, 0)) : G ⧸ L) = q := by
        apply Eq.trans _ hx
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        simpa only [add_sub_cancel_left] using hper (1, 0)
      have hu (z : G) (hz : (QuotientAddGroup.mk z : G ⧸ L) = q) (i : κ) : u i z = 0 :=
        (hbin z hz i).resolve_right (fun he => ho ⟨i, z, hz, he⟩)
      have h1 := hs x
      have h2 := hs (x + L.index • (1, 0))
      simp only [hu x hx, Finset.sum_const_zero, add_zero] at h1
      simp only [hu _ hxh, Finset.sum_const_zero, add_zero] at h2
      exact (realbit_eq_iff c _ _).mp (h2.trans h1.symm)
  · refine ⟨L.index • (1, 0), smul_ne_zero hn
        (by intro h; have := congrArg Prod.fst h; simp at this),
      hper _, ?_⟩
    intro x hx
    have hxh : (QuotientAddGroup.mk (x + L.index • (1, 0)) : G ⧸ L) = q := by
      apply Eq.trans _ hx
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      simpa only [add_sub_cancel_left] using hper (1, 0)
    have hx0 : c x = false := Bool.eq_false_iff.mpr (fun h => he ⟨x, hx, h⟩)
    have hx1 : c (x + L.index • (1, 0)) = false := Bool.eq_false_iff.mpr
      (fun h => he ⟨_, hxh, h⟩)
    exact hx1.trans hx0.symm

/-- An injectively indexed finite tile containing zero admits a replacement tiling with
a nonzero period on each coset of a finite-index subgroup. -/
private lemma weak_periodic_tiling {ι : Type*} [Finite ι]
    (v : ι → G) (hv : Function.Injective v) (o : ι) (ho : v o = 0)
    (c : G → Bool) (hc : AddSubgroup.IsComplement (Set.range v) {x | c x = true}) :
    ∃ d : G → Bool, AddSubgroup.IsComplement (Set.range v) {x | d x = true} ∧ ∃ L : AddSubgroup G, L.FiniteIndex ∧
      ∀ q : G ⧸ L, ∃ h : G, h ≠ 0 ∧ h ∈ L ∧
        ∀ x, (QuotientAddGroup.mk x : G ⧸ L) = q → d (x + h) = d x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hcCount : tiles v c := (isComplement_range_iff_sum_toNat_eq_one v hv c).mp hc
  obtain ⟨T, p, hp, hsep, hne⟩ := nonempty_admissible v hv o ho c hcCount
  have ha := fun i : T => uniform_component_power v p hp hsep i
  choose a k hdet hk using ha
  let H : T → AddSubgroup G := fun i =>
    AddSubgroup.zmultiples (p i) ⊔ AddSubgroup.zmultiples (a i)
  have hH (i : T) : (H i).FiniteIndex := finiteIndex_of_det
    (AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples (p i)))
    (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples (a i))) (hdet i)
  let Λ : AddSubgroup G := ⨅ i, H i
  have hΛ : Λ.FiniteIndex := AddSubgroup.finiteIndex_iInf hH
  have hsub (i : T) : Λ ≤ H i := iInf_le _ i
  obtain ⟨Y, hY⟩ := exists_minimal_subspace Λ (admissible v p)
    (isClosed_admissible v p) hne (fun g z hz => shift_admissible v p g hz)
  obtain ⟨z, hz⟩ := hY.prop.2.2.1
  have hzi := hY.prop.1 hz
  let f : T → G → AddCircle (1 : ℝ) := fun i x => (z.2 i x : ℝ)
  obtain ⟨K, hK, hKL, hper⟩ := uniform_relative_periods Λ hΛ z.1 f
    (fun x hx i => occupied_relative_periods v p a k hdet hk Λ hΛ hsub Y hY hz x hx i)
  have hbinary (x : G) (hx : z.1 x = true) (y : G) (hy : y - x ∈ K) (i : T) :
      (z.2 i y : ℝ) = 0 ∨ (z.2 i y : ℝ) = 1 := by
    apply binary_of_circle_zero
    have hh := hper x hx i (y - x) hy
    change ((z.2 i (x + (y - x)) : ℝ) : AddCircle (1 : ℝ)) =
      ((z.2 i x : ℝ) : AddCircle (1 : ℝ)) at hh
    rw [add_sub_cancel, component_zero_at_true v p hzi x hx i] at hh
    exact hh
  obtain ⟨L, hL, hcos⟩ := coset_binary_periods z.1 (fun i x => (z.2 i x : ℝ)) p hp hsep
    (fun i x => congrArg Subtype.val (hzi.2.1 i x)) (fun i x => (z.2 i x).2.1)
    hzi.2.2 K hK hbinary
  exact ⟨z.1, (isComplement_range_iff_sum_toNat_eq_one v hv z.1).mpr hzi.1, L, hL, hcos⟩

end MathlibExt.PeriodicZ2
