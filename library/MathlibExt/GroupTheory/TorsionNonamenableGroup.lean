/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Torsion
public import MathlibExt.GroupTheory.AmenableGroup
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A torsion group that is not amenable

There is a finitely generated residually finite torsion group that is perfect and not amenable
(`exists_fg_perfect_residuallyFinite_torsion_not_isAmenable`).

Let `Q` be a finite nontrivial perfect group, let `F` be the free product of three copies of `Q`,
and let `s 0, s 1, …` enumerate `F`. The group is the quotient `B` of `F` by the intersection of
all normal subgroups of finite index that contain every relator `s n ^ (|Q| * 2 ^ (n + 3))`. It is
residually finite, every element has finite order, and it is perfect because its three factors are.

The proof that `B` is not amenable counts cocycles over the field with two elements.

* Let `F` act on a finite set `X`. Functions `u i : X → A` into a vector space, one for each free
  factor, define a cocycle `F → X → A` whose value on an element `q` of the `i`-th factor is
  `x ↦ u i (q • x) - u i x`. Take for the `u i x` a basis of a space of dimension `3 |X|`. If no
  factor fixes a point, then the values on the factors span dimension at least `3 |X| / 2`.
* If the relators act trivially on `X`, then the value of the cocycle on `s n ^ (|Q| * 2 ^ (n + 3))`
  at `x` is a multiple of the sum over the orbit of `x` under `s n`. In characteristic two it
  vanishes unless this orbit has at least `2 ^ (n + 3)` points, so the `n`-th relator has at most
  `|X| / 2 ^ (n + 3)` nonzero values. Dividing by the values of all relators lowers the dimension by
  at most `|X| / 4` and gives a cocycle of `B` whose values on the factors span dimension at least
  `5 |X| / 4`.
* If `B` were amenable, take a Følner set `E` for the elements of the factors and a finite quotient
  `X` of `B` in which `E` embeds. For each point `x`, the values of the cocycle on the factors at
  the points of `E • x` are differences of its values at `x` on a set only slightly larger than `E`.
  The sets `E • x` cover `X` evenly, so the values on the factors would span dimension less than
  `5 |X| / 4`.

Credits:

* The construction of `B` follows J.-C. Schlage-Puchta, *A p-group with positive rank gradient*,
  Journal of Group Theory 15 (2012), 261–270 (not read; unverified): kill a power of every element
  in turn, with orders that grow so fast that all relators together cost little.
* The step from amenability to a bound on the cocycles rests on M. Abért, A. Jaikin-Zapirain and
  N. Nikolov, *The rank gradient from a combinatorial viewpoint*, Groups, Geometry, and Dynamics 5
  (2011), 213–230 (not read; unverified): amenability makes the rank gradient vanish.

The proofs in this file were written without reading either paper.
-/

@[expose] public section

open Monoid (CoprodI)
open scoped Pointwise symmDiff

namespace MathlibExt.GroupTheory.TorsionNonamenableGroup

/-! ### Cocycles of large rank obstruct amenability -/

-- Count a maximal independent family of values `d s x` along the translates of a Følner set.
private theorem not_isAmenable_of_cocycles {B : Type*} [Group B] (S : Finset B) (k : Type*)
    [Field k] (h : ∀ T : Finset B, ∃ (X : Type) (_ : Fintype X) (_ : MulAction B X) (A : Type)
      (_ : AddCommGroup A) (_ : Module k A) (_ : FiniteDimensional k A) (d : B → X → A),
      0 < Fintype.card X ∧ (∀ y : X, Set.InjOn (fun b : B => b⁻¹ • y) T) ∧
      (∀ g h x, d (g * h) x = d h x + d g (h • x)) ∧
      5 * Fintype.card X ≤ 4 * Set.finrank k {a | ∃ s ∈ S, ∃ x, d s x = a}) :
    ¬ IsAmenable B := by
  classical
  intro ham
  obtain ⟨E, hE, hEε⟩ := ham S (1 / (4 * (S.card + 1))) (by positivity)
  have hEpos : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  -- The values `d s (b • x)` for `s ∈ S` and `b ∈ E` are differences of values `d c x`, `c ∈ E'`.
  let E' : Finset B := E ∪ S.biUnion (fun s => s • E)
  have hE' : 4 * E'.card < 5 * E.card := by
    have h1 : E'.card ≤ E.card + ∑ s ∈ S, ((s • E) ∆ E).card := by
      have hsub : E' ⊆ E ∪ S.biUnion (fun s => (s • E) ∆ E) := by
        intro b hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact Finset.mem_union_left _ hb
        · by_cases hbE : b ∈ E
          · exact Finset.mem_union_left _ hbE
          · obtain ⟨s, hs, hbs⟩ := Finset.mem_biUnion.mp hb
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨s, hs, Finset.mem_symmDiff.mpr (Or.inl ⟨hbs, hbE⟩)⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _))
    have h2 : ∑ s ∈ S, (((s • E) ∆ E).card : ℝ) ≤
        ∑ s ∈ S, (1 / (4 * ((S.card : ℝ) + 1))) * E.card := by
      refine Finset.sum_le_sum fun s hs => ?_
      have := hEε s hs
      rw [div_lt_iff₀ hEpos] at this
      exact this.le
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (S.card : ℝ) * (1 / (4 * ((S.card : ℝ) + 1)) * E.card) < E.card / 4 := by
      have hS : (0 : ℝ) < (S.card : ℝ) + 1 := by positivity
      rw [show (S.card : ℝ) * (1 / (4 * ((S.card : ℝ) + 1)) * E.card) =
        (S.card / ((S.card : ℝ) + 1)) * (E.card / 4) by field_simp]
      have : (S.card : ℝ) / ((S.card : ℝ) + 1) < 1 := by
        rw [div_lt_one hS]
        linarith
      nlinarith
    have h4 : (E'.card : ℝ) ≤ E.card + ∑ s ∈ S, (((s • E) ∆ E).card : ℝ) := by
      exact_mod_cast h1
    have h5 : (4 * E'.card : ℝ) < 5 * E.card := by linarith
    exact_mod_cast h5
  obtain ⟨X, _, _, A, _, _, _, d, hX, hinj, hd, hrank⟩ := h E
  let V : Set A := {a | ∃ s ∈ S, ∃ x, d s x = a}
  obtain ⟨r, hr, f, hfV, hf⟩ : ∃ r, Set.finrank k V = r ∧ ∃ f : Fin r → A, (∀ i, f i ∈ V) ∧
      LinearIndependent k f := by
    obtain ⟨f, hfV, -, hf⟩ := Submodule.exists_fun_fin_finrank_span_eq k V
    exact ⟨_, rfl, f, hfV, hf⟩
  change 5 * Fintype.card X ≤ 4 * Set.finrank k V at hrank
  rw [hr] at hrank
  choose s hs y hy using hfV
  let J (x : X) : Finset (Fin r) := Finset.univ.filter fun i => ∃ b ∈ E, b • x = y i
  have hJ (x : X) : (J x).card ≤ E'.card := by
    have hli : LinearIndependent k (fun i : J x => f i.1) := hf.comp _ Subtype.val_injective
    have hle := linearIndependent_le_span_aux' _ hli
      (((E'.image fun b => d b x) : Finset A) : Set A) (by
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨b, hb, hbx⟩ := (Finset.mem_filter.mp hi).2
      have he : f i = d (s i * b) x - d b x := by
        rw [hd, hbx, add_sub_cancel_left, hy]
      have h1 : d (s i * b) x ∈ Submodule.span k (((E'.image fun b => d b x) : Finset A) : Set A) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨s i, hs i, Finset.smul_mem_smul_finset hb⟩))))
      have h2 : d b x ∈ Submodule.span k (((E'.image fun b => d b x) : Finset A) : Set A) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_union_left _ hb)))
      simp only [he]
      exact Submodule.sub_mem _ h1 h2)
    simp only [Fintype.card_coe, Finset.coe_sort_coe] at hle
    exact hle.trans Finset.card_image_le
  -- Every point of `X` lies in exactly `|E|` of the translates `E • x`.
  have hcount : ∑ x : X, (J x).card = r * E.card := by
    simp only [J, Finset.card_filter]
    rw [Finset.sum_comm]
    have hone (i : Fin r) : (∑ x : X, if ∃ b ∈ E, b • x = y i then 1 else 0) = E.card := by
      rw [← Finset.card_filter, ← Finset.card_image_of_injOn (hinj (y i))]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨b, hb, hbx⟩
        exact ⟨b, hb, by rw [← hbx, inv_smul_smul]⟩
      · rintro ⟨b, hb, hbx⟩
        exact ⟨b, hb, by rw [← hbx, smul_inv_smul]⟩
    rw [Finset.sum_congr rfl fun i _ => hone i]
    simp
  have hle : r * E.card ≤ Fintype.card X * E'.card := by
    rw [← hcount]
    refine (Finset.sum_le_sum fun x _ => hJ x).trans ?_
    simp
  have h6 : 5 * Fintype.card X * E.card ≤ 4 * (Fintype.card X * E'.card) := by
    calc 5 * Fintype.card X * E.card ≤ 4 * r * E.card := Nat.mul_le_mul_right _ hrank
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hle
  have h7 : 4 * (Fintype.card X * E'.card) < 5 * Fintype.card X * E.card := by
    calc 4 * (Fintype.card X * E'.card) = Fintype.card X * (4 * E'.card) := by ring
      _ < Fintype.card X * (5 * E.card) := Nat.mul_lt_mul_of_pos_left hE' hX
      _ = _ := by ring
  exact absurd h6 (not_le_of_gt h7)

/-! ### Cocycles on a free product -/

section Cocycle

variable {ι Q X A : Type*} [Group Q] [AddCommGroup A]

-- The free product of copies of `Q` indexed by `ι`, and its factors.
private abbrev FreePower (ι Q : Type*) [Group Q] := CoprodI fun _ : ι => Q

private def factor (i : ι) : Q →* FreePower ι Q := CoprodI.of (M := fun _ : ι => Q) (i := i)

private theorem factor_induction {motive : FreePower ι Q → Prop} (g : FreePower ι Q)
    (one : motive 1) (factor : ∀ i q, motive (factor i q))
    (mul : ∀ g h, motive g → motive h → motive (g * h)) : motive g :=
  CoprodI.induction_on g one factor mul

-- Translate the second coordinate by a function of the first one.
private def shift (u : X → A) : Equiv.Perm (X × A) where
  toFun p := (p.1, p.2 + u p.1)
  invFun p := (p.1, p.2 - u p.1)
  left_inv p := by simp
  right_inv p := by simp

private def onBase : Equiv.Perm X →* Equiv.Perm (X × A) where
  toFun σ := σ.prodCongr (Equiv.refl A)
  map_one' := by ext <;> rfl
  map_mul' _ _ := by ext <;> rfl

-- Each free factor acts on `X × A` by a conjugate of its action on `X`.
private def skew (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A) :
    FreePower ι Q →* Equiv.Perm (X × A) :=
  CoprodI.lift fun i =>
    (MulAut.conj (shift (u i))).toMonoidHom.comp (onBase.comp (a.comp (factor i)))

private def cocycle (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A) (g : FreePower ι Q)
    (x : X) : A := (skew a u g (x, 0)).2

private theorem skew_factor (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A) (i : ι) (q : Q)
    (x : X) (c : A) :
    skew a u (factor i q) (x, c) =
      (a (factor i q) x, c + (u i (a (factor i q) x) - u i x)) := by
  rw [skew, factor, CoprodI.lift_of]
  change (a (factor i q) x, c - u i x + u i (a (factor i q) x)) = _
  congr 1
  abel

private theorem skew_apply (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A)
    (g : FreePower ι Q) (x : X) (c : A) : skew a u g (x, c) = (a g x, c + cocycle a u g x) := by
  induction g using factor_induction generalizing x c with
  | one => simp [cocycle]
  | factor i q => simp only [cocycle, skew_factor, zero_add]
  | mul g h hg hh =>
    have h0 : cocycle a u (g * h) x = cocycle a u h x + cocycle a u g (a h x) := by
      rw [cocycle, map_mul, Equiv.Perm.mul_apply, hh, hg, zero_add]
    rw [map_mul, Equiv.Perm.mul_apply, hh, hg, h0, map_mul, Equiv.Perm.mul_apply, add_assoc]

private theorem cocycle_one (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A) (x : X) :
    cocycle a u 1 x = 0 := by simp [cocycle]

private theorem cocycle_factor (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A) (i : ι) (q : Q)
    (x : X) : cocycle a u (factor i q) x = u i (a (factor i q) x) - u i x := by
  rw [cocycle, skew_factor, zero_add]

private theorem cocycle_mul (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A)
    (g h : FreePower ι Q) (x : X) :
    cocycle a u (g * h) x = cocycle a u h x + cocycle a u g (a h x) := by
  rw [cocycle, map_mul, Equiv.Perm.mul_apply, skew_apply, skew_apply, zero_add]

private theorem cocycle_pow (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A)
    (g : FreePower ι Q) (n : ℕ) (x : X) :
    cocycle a u (g ^ n) x = ∑ j ∈ Finset.range n, cocycle a u g ((a g ^ j) x) := by
  induction n with
  | zero => simp [cocycle_one]
  | succ n ih => rw [pow_succ', cocycle_mul, ih, Finset.sum_range_succ, map_pow]

private theorem cocycle_map {A' : Type*} [AddCommGroup A'] (L : A →+ A')
    (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A) (g : FreePower ι Q) (x : X) :
    cocycle a (fun i y => L (u i y)) g x = L (cocycle a u g x) := by
  induction g using factor_induction generalizing x with
  | one => simp [cocycle_one]
  | factor i q => rw [cocycle_factor, cocycle_factor, map_sub]
  | mul g h hg hh => rw [cocycle_mul, cocycle_mul, hg, hh, map_add]

end Cocycle

/-! ### Relators of high order impose few conditions -/

-- In characteristic two, sums over a period divisible by `2 ^ e` vanish on short orbits, and they
-- are constant along each of the at most `|X| / 2 ^ e` long ones.
private theorem exists_orbitSum_values {X A : Type*} [Fintype X] [AddCommGroup A]
    (h2 : ∀ c : A, c + c = 0) (σ : Equiv.Perm X) (f : X → A) (e n : ℕ) (hn : n ≠ 0)
    (he : 2 ^ e ∣ n) (hσ : σ ^ n = 1) :
    ∃ V : Finset A, 2 ^ e * V.card ≤ Fintype.card X ∧
      ∀ x, ∑ j ∈ Finset.range n, f ((σ ^ j) x) = 0 ∨
        ∑ j ∈ Finset.range n, f ((σ ^ j) x) ∈ V := by
  classical
  let T (x : X) : A := ∑ j ∈ Finset.range n, f ((σ ^ j) x)
  have hstep (x : X) : T (σ x) = T x := by
    have h1 : T (σ x) = ∑ j ∈ Finset.range n, f ((σ ^ (j + 1)) x) := by
      simp only [T, pow_succ, Equiv.Perm.mul_apply]
    have h3 := Finset.sum_range_succ (fun j => f ((σ ^ j) x)) n
    rw [Finset.sum_range_succ' (fun j => f ((σ ^ j) x)) n] at h3
    simp only [hσ, pow_zero] at h3
    rw [h1]
    exact add_right_cancel h3
  have hiter (x : X) (j : ℕ) : T ((σ ^ j) x) = T x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih]
  refine ⟨(Finset.univ.image T).erase 0, ?_, fun x => ?_⟩
  · refine (Finset.mul_card_image_le_card_of_maps_to (s := Finset.univ.filter fun x => T x ≠ 0)
      (f := T) (t := (Finset.univ.image T).erase 0) ?_ (2 ^ e) ?_).trans (Finset.card_le_univ _)
    · intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2,
        Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    · intro c hc
      obtain ⟨hc0, hc⟩ := Finset.mem_erase.mp hc
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
      let c := Function.minimalPeriod σ x
      have hc_fix (j : ℕ) : (σ ^ (c * j)) x = x := by
        rw [pow_mul, Equiv.Perm.coe_pow]
        exact Function.IsFixedPt.iterate (by
          rw [Function.IsFixedPt, Equiv.Perm.coe_pow]
          exact Function.iterate_minimalPeriod) j
      obtain ⟨t, ht⟩ : c ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd (by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hσ]
        rfl)
      have hsum (t : ℕ) : ∑ j ∈ Finset.range (c * t), f ((σ ^ j) x) =
          t • ∑ j ∈ Finset.range c, f ((σ ^ j) x) := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_comm, pow_add, Equiv.Perm.mul_apply, hc_fix]
      have hodd : ¬ 2 ∣ t := by
        rintro ⟨r, rfl⟩
        apply hc0
        change ∑ j ∈ Finset.range n, f ((σ ^ j) x) = 0
        rw [ht, hsum, mul_comm, mul_nsmul, two_nsmul, h2]
      have hec : 2 ^ e ∣ c :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left _).dvd_of_dvd_mul_right (ht ▸ he)
      have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => hn (by rw [ht, h, zero_mul])
      refine (Nat.le_of_dvd hcpos hec).trans ?_
      have hinj : Set.InjOn (fun j : ℕ => (σ ^ j) x) (Finset.range c : Set ℕ) := by
        intro i hi j hj hij
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        simp only [Equiv.Perm.coe_pow] at hij
        exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij
      calc c = ((Finset.range c).image fun j : ℕ => (σ ^ j) x).card := by
            rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        _ ≤ _ := Finset.card_le_card fun y hy => by
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rwa [hiter]⟩, hiter x j⟩
  · by_cases hx : T x = 0
    · exact Or.inl hx
    · exact Or.inr (Finset.mem_erase.mpr ⟨hx, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)

private theorem exists_span_finrank_le {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] (m : ℕ)
    (V : ℕ → Finset A) (hV : ∀ n, 2 ^ (n + 3) * (V n).card ≤ m) :
    ∃ U : Submodule (ZMod 2) A, (∀ n, ∀ c ∈ V n, c ∈ U) ∧ 4 * Module.finrank (ZMod 2) U ≤ m := by
  classical
  refine ⟨Submodule.span (ZMod 2) ((Finset.range m).biUnion V : Finset A), fun n c hc => ?_, ?_⟩
  · apply Submodule.subset_span
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr ?_, hc⟩)
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 ^ (n + 3) * (V n).card := Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr ⟨c, hc⟩)
      _ ≤ m := hV n
  · have h1 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (((Finset.range m).biUnion V : Finset A) : Set A)) ≤
        ∑ n ∈ Finset.range m, m / 8 / 2 ^ n := by
      refine (finrank_span_finset_le_card _).trans (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun n _ => ?_))
      rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity)]
      calc (V n).card * (8 * 2 ^ n) = 2 ^ (n + 3) * (V n).card := by ring
        _ ≤ m := hV n
    have h2 := Nat.geom_sum_le (le_refl 2) (m / 8) m
    omega

/-! ### The values on the free factors have large rank -/

private theorem two_mul_finrank_le {ι Q X A : Type*} [Group Q] [AddCommGroup A] [Fintype ι]
    [Fintype X] [Module (ZMod 2) A] [FiniteDimensional (ZMod 2) A]
    (a : FreePower ι Q →* Equiv.Perm X) (u : ι → X → A)
    (hspan : Submodule.span (ZMod 2) (Set.range fun p : ι × X => u p.1 p.2) = ⊤)
    (hfree : ∀ i x, ∃ q : Q, a (factor i q) x ≠ x) :
    2 * Module.finrank (ZMod 2) A ≤ 2 * Set.finrank (ZMod 2)
      {c | ∃ i q x, u i (a (factor i q) x) - u i x = c} + Fintype.card ι * Fintype.card X := by
  classical
  let W := Submodule.span (ZMod 2) {c | ∃ i q x, u i (a (factor i q) x) - u i x = c}
  -- Modulo `W` the functions `u i` are constant on the orbits of the `i`-th factor.
  let T : Finset (A ⧸ W) := Finset.univ.biUnion fun i : ι =>
    Finset.univ.image fun x : X => W.mkQ (u i x)
  have hT : Submodule.span (ZMod 2) (T : Set (A ⧸ W)) = ⊤ := by
    rw [eq_top_iff, ← Submodule.range_mkQ W, LinearMap.range_eq_map, ← hspan, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩)
  have hcard (i : ι) : 2 * (Finset.univ.image fun x : X => W.mkQ (u i x)).card ≤
      Fintype.card X := by
    refine Finset.mul_card_image_le_card_of_maps_to
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) 2 ?_
    intro c hc
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨q, hq⟩ := hfree i x
    refine (Finset.card_pair hq).symm.le.trans (Finset.card_le_card fun y hy => ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨i, q, x, rfl⟩
    · rw [Finset.mem_singleton.mp hy]
  have hq : Module.finrank (ZMod 2) (A ⧸ W) ≤ T.card := by
    rw [← finrank_top (ZMod 2) (A ⧸ W), ← hT]
    exact finrank_span_finset_le_card T
  have h1 := W.finrank_quotient_add_finrank
  have h2 : 2 * T.card ≤ Fintype.card ι * Fintype.card X := by
    calc 2 * T.card ≤ 2 * ∑ i : ι, (Finset.univ.image fun x : X => W.mkQ (u i x)).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ i : ι, 2 * (Finset.univ.image fun x : X => W.mkQ (u i x)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i : ι, Fintype.card X := Finset.sum_le_sum fun i _ => hcard i
      _ = _ := by simp
  change 2 * _ ≤ 2 * Module.finrank (ZMod 2) W + _
  omega

private theorem five_mul_card_le {Q X : Type*} [Group Q] [Fintype X] [DecidableEq X]
    (a : FreePower (Fin 3) Q →* Equiv.Perm X) (hfree : ∀ i x, ∃ q : Q, a (factor i q) x ≠ x)
    (U : Submodule (ZMod 2) (Fin 3 × X → ZMod 2))
    (hU : 4 * Module.finrank (ZMod 2) U ≤ Fintype.card X) :
    5 * Fintype.card X ≤ 4 * Set.finrank (ZMod 2) {c | ∃ i q x,
      U.mkQ (Pi.single (i, a (factor i q) x) 1) - U.mkQ (Pi.single (i, x) 1) = c} := by
  have hspan : Submodule.span (ZMod 2)
      (Set.range fun p : Fin 3 × X => U.mkQ (Pi.single (p.1, p.2) 1)) = ⊤ := by
    have h1 : (Set.range fun p : Fin 3 × X => U.mkQ (Pi.single (p.1, p.2) 1)) =
        U.mkQ '' Set.range (Pi.basisFun (ZMod 2) (Fin 3 × X)) := by
      rw [← Set.range_comp]
      congr 1
      funext p
      simp
    rw [h1, ← Submodule.map_span, (Pi.basisFun (ZMod 2) (Fin 3 × X)).span_eq,
      ← LinearMap.range_eq_map, Submodule.range_mkQ]
  have h1 := two_mul_finrank_le a (fun i x => U.mkQ (Pi.single (i, x) 1)) hspan hfree
  have h2 := U.finrank_quotient_add_finrank
  have h3 : Module.finrank (ZMod 2) (Fin 3 × X → ZMod 2) = 3 * Fintype.card X := by simp
  rw [Fintype.card_fin] at h1
  omega

/-! ### The quotient -/

section Quotient

variable {ι Q : Type*} [Group Q]

private theorem closure_factor :
    Subgroup.closure (⋃ i, Set.range (factor (ι := ι) (Q := Q) i)) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_
  induction g using factor_induction with
  | one => exact one_mem _
  | factor i q => exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, q, rfl⟩)
  | mul g h hg hh => exact mul_mem (hg trivial) (hh trivial)

private instance freePower_isPerfect [Group.IsPerfect Q] : Group.IsPerfect (FreePower ι Q) where
  commutator_eq_top := by
    rw [eq_top_iff, ← closure_factor, Subgroup.closure_le]
    rintro _ ⟨_, ⟨i, rfl⟩, q, rfl⟩
    have h : (commutator Q).map (factor (ι := ι) i) ≤ commutator (FreePower ι Q) := by
      rw [map_commutator_eq]
      exact Subgroup.commutator_mono le_top le_top
    exact h ⟨q, Group.IsPerfect.mem_commutator, rfl⟩

private instance freePower_fg [Finite ι] [Finite Q] : Group.FG (FreePower ι Q) :=
  Group.fg_iff.mpr ⟨_, closure_factor, Set.finite_iUnion fun _ => Set.finite_range _⟩

private instance freePower_countable [Countable ι] [Countable Q] : Countable (FreePower ι Q) :=
  (Con.mk'_surjective (c := conGen (CoprodI.Rel fun _ : ι => Q))).countable

private noncomputable def relator (s : ℕ → FreePower ι Q) (n : ℕ) : FreePower ι Q :=
  s n ^ (Nat.card Q * 2 ^ (n + 3))

-- The intersection of all normal subgroups of finite index containing every relator.
private def residual (s : ℕ → FreePower ι Q) : Subgroup (FreePower ι Q) :=
  sInf {N | N.Normal ∧ N.FiniteIndex ∧ ∀ n, relator s n ∈ N}

private instance residual_normal (s : ℕ → FreePower ι Q) : (residual s).Normal := by
  rw [residual, sInf_eq_iInf']
  exact Subgroup.normal_iInf_normal fun N => N.2.1

private theorem residual_le_ker {s : ℕ → FreePower ι Q} {K : Type*} [Group K] [Finite K]
    (f : FreePower ι Q →* K) (h : ∀ n, f (relator s n) = 1) : residual s ≤ f.ker :=
  sInf_le ⟨inferInstance, inferInstance, h⟩

private theorem relator_mem_residual (s : ℕ → FreePower ι Q) (n : ℕ) :
    relator s n ∈ residual s := Subgroup.mem_sInf.mpr fun _ hN => hN.2.2 n

private theorem quotient_isMulTorsion [Finite Q] {s : ℕ → FreePower ι Q}
    (hs : Function.Surjective s) : IsMulTorsion (FreePower ι Q ⧸ residual s) := by
  intro b
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨n, rfl⟩ := hs g
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card Q * 2 ^ (n + 3),
    Nat.mul_pos Nat.card_pos (by positivity), ?_⟩
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (relator_mem_residual s n)

private instance quotient_residuallyFinite (s : ℕ → FreePower ι Q) :
    Group.ResiduallyFinite (FreePower ι Q ⧸ residual s) := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro b hb
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
  have hg : g ∉ residual s := fun h => hb ((QuotientGroup.eq_one_iff g).mpr h)
  rw [residual, Subgroup.mem_sInf] at hg
  push Not at hg
  obtain ⟨N, hN, hgN⟩ := hg
  have := hN.2.1
  refine ⟨N.map (QuotientGroup.mk' (residual s)),
    Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective _), ?_⟩
  rintro ⟨h, hh, he⟩
  apply hgN
  have h1 : h⁻¹ * g ∈ N := (sInf_le hN : residual s ≤ N) (QuotientGroup.eq.mp he)
  simpa using N.mul_mem hh h1

end Quotient

-- A finite subset of a residually finite group embeds in a finite quotient.
theorem exists_finiteIndex_injOn {B : Type*} [Group B] [Group.ResiduallyFinite B]
    (T : Finset B) : ∃ H : Subgroup B, H.Normal ∧ H.FiniteIndex ∧
      ∀ b ∈ T, ∀ c ∈ T, b⁻¹ * c ∈ H → b = c := by
  have h (g : B) : ∃ N : FiniteIndexNormalSubgroup B, g ≠ 1 → g ∉ N := by
    by_cases hg : g = 1
    · exact ⟨.ofSubgroup ⊤, fun h => absurd hg h⟩
    · obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
      exact ⟨N, fun _ => hN⟩
  choose N hN using h
  refine ⟨⨅ p : T × T, (N (p.1.1⁻¹ * p.2.1)).toSubgroup,
    Subgroup.normal_iInf_normal fun p => (N _).isNormal',
    Subgroup.finiteIndex_iInf fun p => (N _).isFiniteIndex', fun b hb c hc hbc => ?_⟩
  by_contra hne
  exact hN (b⁻¹ * c) (fun h => hne (inv_mul_eq_one.mp h))
    (Subgroup.mem_iInf.mp hbc (⟨b, hb⟩, ⟨c, hc⟩))

private theorem quotient_not_isAmenable {Q : Type} [Group Q] [Finite Q] [Nontrivial Q]
    (s : ℕ → FreePower (Fin 3) Q) : ¬ IsAmenable (FreePower (Fin 3) Q ⧸ residual s) := by
  classical
  let := Fintype.ofFinite Q
  let π := QuotientGroup.mk' (residual s)
  have hπ (n : ℕ) : π (relator s n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (relator_mem_residual s n)
  -- Folding the three factors together shows that each of them embeds in the quotient.
  let fold : FreePower (Fin 3) Q →* Q := CoprodI.lift fun _ => MonoidHom.id Q
  have hfold (i : Fin 3) (q : Q) : fold (factor i q) = q := CoprodI.lift_of _ _
  let foldB : FreePower (Fin 3) Q ⧸ residual s →* Q :=
    QuotientGroup.lift (residual s) fold (residual_le_ker fold fun n => by
      rw [relator, map_pow, pow_mul, pow_card_eq_one', one_pow])
  refine not_isAmenable_of_cocycles
    (Finset.univ.image fun p : Fin 3 × Q => π (factor p.1 p.2)) (ZMod 2) fun T => ?_
  obtain ⟨H₀, _, _, hH₀⟩ := exists_finiteIndex_injOn T
  let H := H₀ ⊓ foldB.ker
  have hH : H.Normal := inferInstance
  let X := (FreePower (Fin 3) Q ⧸ residual s) ⧸ H
  let := Fintype.ofFinite X
  let a : FreePower (Fin 3) Q →* Equiv.Perm X := (MulAction.toPermHom _ X).comp π
  have har (n : ℕ) : a (relator s n) = 1 := by rw [MonoidHom.comp_apply, hπ, map_one]
  let e (i : Fin 3) (x : X) : Fin 3 × X → ZMod 2 := Pi.single (i, x) 1
  -- Divide by the values of the universal cocycle on the relators.
  choose V hVcard hV using fun n : ℕ => exists_orbitSum_values
    (fun c : Fin 3 × X → ZMod 2 => funext fun p => CharTwo.add_self_eq_zero (c p)) (a (s n))
    (cocycle a e (s n)) (n + 3) (Nat.card Q * 2 ^ (n + 3))
    (Nat.mul_pos Nat.card_pos (by positivity)).ne' (Dvd.intro_left _ rfl)
    (by rw [← map_pow]; exact har n)
  obtain ⟨U, hVU, hU⟩ := exists_span_finrank_le _ V hVcard
  let u (i : Fin 3) (x : X) := U.mkQ (e i x)
  have hu (n : ℕ) (x : X) : cocycle a u (relator s n) x = 0 := by
    have h1 : cocycle a e (relator s n) x ∈ U := by
      rw [relator, cocycle_pow]
      rcases hV n x with h | h
      · rw [h]
        exact U.zero_mem
      · exact hVU n _ h
    exact (cocycle_map U.mkQ.toAddMonoidHom a e _ x).trans
      ((Submodule.Quotient.mk_eq_zero U).mpr h1)
  let Ψ : FreePower (Fin 3) Q ⧸ residual s →* Equiv.Perm (X × ((Fin 3 × X → ZMod 2) ⧸ U)) :=
    QuotientGroup.lift (residual s) (skew a u) (residual_le_ker (skew a u) fun n => by
      ext1 ⟨x, c⟩
      rw [skew_apply, har, hu, add_zero]
      rfl)
  have hΨ (g : FreePower (Fin 3) Q) (x : X) : (Ψ (π g) (x, 0)).2 = cocycle a u g x := rfl
  refine ⟨X, inferInstance, inferInstance, _, inferInstance, inferInstance, inferInstance,
    fun b x => (Ψ b (x, 0)).2, Fintype.card_pos, ?_, ?_, ?_⟩
  · intro y b hb c hc hbc
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    apply hH₀ b hb c hc
    have h1 : (b⁻¹ * h)⁻¹ * (c⁻¹ * h) ∈ H := QuotientGroup.eq.mp hbc
    have h2 : c⁻¹ * b ∈ H := by simpa [mul_assoc] using hH.conj_mem _ h1 (b⁻¹ * h)
    have h3 : (c⁻¹ * b)⁻¹ ∈ H₀ := H₀.inv_mem h2.1
    rwa [mul_inv_rev, inv_inv] at h3
  · intro b c x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (residual s) b
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective (residual s) c
    change (Ψ (π g * π h) (x, 0)).2 = (Ψ (π h) (x, 0)).2 + (Ψ (π g) (π h • x, 0)).2
    rw [← map_mul π, hΨ, hΨ, hΨ, cocycle_mul]
    rfl
  · have hset : {c | ∃ b ∈ Finset.univ.image fun p : Fin 3 × Q => π (factor p.1 p.2),
        ∃ x, (Ψ b (x, 0)).2 = c} = {c | ∃ i q x, u i (a (factor i q) x) - u i x = c} := by
      ext c
      constructor
      · rintro ⟨b, hb, x, hx⟩
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨p.1, p.2, x, by rw [← hx, hΨ, cocycle_factor]⟩
      · rintro ⟨i, q, x, hx⟩
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i, q)), x, by
          rw [← hx, hΨ, cocycle_factor]⟩
    rw [hset]
    refine five_mul_card_le a (fun i x => ?_) U hU
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    refine ⟨q, fun hx => hq ?_⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : (π (factor i q) * b)⁻¹ * b ∈ H := QuotientGroup.eq.mp hx
    have h2 : foldB ((π (factor i q) * b)⁻¹ * b) = 1 := h1.2
    have h3 : foldB (π (factor i q)) = q := hfold i q
    rwa [map_mul, map_inv, map_mul, h3, mul_inv_rev, mul_assoc, inv_mul_eq_one, eq_comm,
      mul_eq_right, inv_eq_one] at h2

-- A finitely generated residually finite torsion group that is perfect and not amenable.
theorem exists_fg_perfect_residuallyFinite_torsion_not_isAmenable :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ Group.IsPerfect G ∧ Group.ResiduallyFinite G ∧
      IsMulTorsion G ∧ ¬ IsAmenable G := by
  let Q := alternatingGroup (Fin 5)
  have : Nontrivial Q := alternatingGroup.nontrivial_of_three_le_card (by simp)
  have : Group.IsPerfect Q := ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat (FreePower (Fin 3) Q)
  exact ⟨FreePower (Fin 3) Q ⧸ residual s, inferInstance, inferInstance, inferInstance,
    inferInstance, quotient_isMulTorsion hs, quotient_not_isAmenable s⟩

end MathlibExt.GroupTheory.TorsionNonamenableGroup
