/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import MathlibExt.GroupTheory.PolynomialFunctions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import MathlibExt.GroupTheory.FreeGroup.PolynomialFunctions

/-!
# Periods of points under automorphisms of a free group

Every periodic point of an automorphism of the free group of rank `n` is fixed by the
`(3 ^ n)!`-th power of the automorphism.
-/

namespace MetaMathlibExt.FreeGroupOrbit.Internal

open MathlibExt.GroupTheory.PolynomialFunctions

section Iterated

variable {G : Type*} [Group G]

/-- The difference of `g` in the direction `h`, `w ↦ g (w * h) - g w`. -/
@[expose] public def diff (h : G) (g : G → ℤ) : G → ℤ := fun w => g (w * h) - g w

-- Iterated differences.
private def idiff : List G → (G → ℤ) → (G → ℤ)
  | [], g => g
  | h :: l, g => idiff l (diff h g)

private theorem diff_add (h : G) (a b : G → ℤ) : diff h (a + b) = diff h a + diff h b := by
  ext w; simp only [diff, Pi.add_apply]; ring

private theorem idiff_add (l : List G) (a b : G → ℤ) :
    idiff l (a + b) = idiff l a + idiff l b := by
  induction l generalizing a b with
  | nil => rfl
  | cons h l ih => rw [idiff, diff_add, ih]; rfl

private theorem idiff_zero (l : List G) : idiff l (0 : G → ℤ) = 0 := by
  have := idiff_add l (0 : G → ℤ) 0
  rwa [add_zero, left_eq_add] at this

private theorem mem_polyLT_iff {d : ℕ} {g : G → ℤ} :
    g ∈ polyLT G d ↔ ∀ l : List G, l.length = d → idiff l g = 0 := by
  induction d generalizing g with
  | zero =>
    rw [mem_polyLT_zero]
    constructor
    · rintro rfl l -
      exact idiff_zero l
    · intro h; exact h [] rfl
  | succ d ih =>
    rw [mem_polyLT_succ]
    constructor
    · intro h l hl
      obtain ⟨x, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      exact (ih.mp (h x)) l (by simpa using hl)
    · intro h x
      exact ih.mpr fun l hl => h (x :: l) (by simp [hl])

private theorem idiff_append (l l' : List G) (g : G → ℤ) :
    idiff (l ++ l') g = idiff l' (idiff l g) := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih => exact ih _

private theorem idiff_mem {d e : ℕ} {g : G → ℤ} (hg : g ∈ polyLT G (d + e)) {l : List G}
    (hl : l.length = d) : idiff l g ∈ polyLT G e := by
  rw [mem_polyLT_iff]
  intro l' hl'
  rw [← idiff_append]
  exact mem_polyLT_iff.mp hg _ (by simp [hl, hl'])

-- Differences are additive in the direction, up to a second difference.
private theorem diff_mul (h h' : G) (g : G → ℤ) :
    diff (h * h') g = diff h g + diff h' g + diff h (diff h' g) := by
  ext w; simp only [diff, Pi.add_apply, mul_assoc]; ring

-- The leading form of a polynomial function.
private def lead (g : G → ℤ) (l : List G) : ℤ := idiff l g 1

-- On lists of length `d`, the leading form of a polynomial function of degree at most `d` is
-- additive in each slot.
private theorem lead_slot {d : ℕ} {g : G → ℤ} (hg : g ∈ polyLT G (d + 1)) (l l' : List G)
    (hl : l.length + l'.length + 1 = d) (h h' : G) :
    lead g (l ++ (h * h') :: l') = lead g (l ++ h :: l') + lead g (l ++ h' :: l') := by
  unfold lead
  rw [idiff_append, idiff_append, idiff_append]
  change idiff l' (diff (h * h') _) 1 = idiff l' (diff h _) 1 + idiff l' (diff h' _) 1
  rw [diff_mul, idiff_add, idiff_add]
  have : idiff l' (diff h (diff h' (idiff l g))) = 0 := by
    have h1 := mem_polyLT_iff.mp hg (l ++ h' :: h :: l') (by simp; omega)
    rwa [idiff_append] at h1
  rw [this, add_zero, Pi.add_apply]

private theorem eq_lead {d : ℕ} {g : G → ℤ} (hg : g ∈ polyLT G (d + 1)) {l : List G}
    (hl : l.length = d) (w : G) : idiff l g w = lead g l := by
  have h1 : idiff l g ∈ polyLT G (0 + 1) := by
    rw [zero_add]; exact idiff_mem hg hl
  have h2 := congrFun (mem_polyLT_zero.mp (h1 w)) 1
  simp only [one_mul, Pi.zero_apply] at h2
  exact sub_eq_zero.mp h2

private theorem mem_of_lead_eq_zero {d : ℕ} {g : G → ℤ} (hg : g ∈ polyLT G (d + 1))
    (h : ∀ l : List G, l.length = d → lead g l = 0) : g ∈ polyLT G d := by
  rw [mem_polyLT_iff]
  intro l hl
  ext w
  rw [eq_lead hg hl w]
  exact h l hl

private theorem idiff_comp (α : G →* G) (g : G → ℤ) (l : List G) :
    idiff l (g ∘ α) = idiff (l.map α) g ∘ α := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    have : diff h (g ∘ α) = diff (α h) g ∘ α := by ext w; simp [diff]
    rw [idiff, this, ih]; rfl

private theorem lead_comp (α : G →* G) (g : G → ℤ) (l : List G) :
    lead (g ∘ α) l = lead g (l.map α) := by
  rw [lead, idiff_comp, Function.comp_apply, map_one, lead]

end Iterated

section Minkowski

variable {G : Type*} [Group G]

-- Integral forms on lists of length `d`, additive in each slot.
private def IsForm (d : ℕ) (B : List G → ℤ) : Prop :=
  ∀ l l' : List G, l.length + l'.length + 1 = d → ∀ h h', B (l ++ (h * h') :: l') =
    B (l ++ h :: l') + B (l ++ h' :: l')

-- Precomposition with `α` fixes every homomorphism to the group of order three. In other words, `α`
-- acts trivially on the first homology modulo three.
private def TrivialMod3 (α : Monoid.End G) : Prop :=
  ∀ χ : G →* Multiplicative (ZMod 3), ∀ x, χ (α x) = χ x

private theorem three_dvd_slot {d : ℕ} {B : List G → ℤ} (hB : IsForm d B) {α : Monoid.End G}
    (hα : TrivialMod3 α) (l l' : List G) (hl : l.length + l'.length + 1 = d) (h : G) :
    (3 : ℤ) ∣ B (l ++ α h :: l') - B (l ++ h :: l') := by
  have h1 : B (l ++ 1 :: l') = 0 := by
    have := hB l l' hl 1 1
    rw [mul_one] at this
    omega
  let χ : G →* Multiplicative (ZMod 3) :=
    { toFun := fun x => Multiplicative.ofAdd ((B (l ++ x :: l') : ℤ) : ZMod 3)
      map_one' := by rw [h1]; simp
      map_mul' := fun x y => by rw [hB l l' hl, Int.cast_add, ofAdd_add] }
  have h2 : ((B (l ++ α h :: l') : ℤ) : ZMod 3) = ((B (l ++ h :: l') : ℤ) : ZMod 3) :=
    Multiplicative.ofAdd.injective (hα χ h)
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mp h2.symm
  exact_mod_cast h3

private theorem three_dvd_form {d : ℕ} {B : List G → ℤ} (hB : IsForm d B) {α : Monoid.End G}
    (hα : TrivialMod3 α) (l : List G) (hl : l.length = d) :
    (3 : ℤ) ∣ B (l.map α) - B l := by
  have key : ∀ l l' : List G, l.length + l'.length = d →
      (3 : ℤ) ∣ B (l ++ l'.map α) - B (l ++ l') := by
    intro l l'
    induction l' generalizing l with
    | nil => intro _; simp
    | cons h l' ih =>
      intro hlen
      rw [List.length_cons] at hlen
      have h1 := three_dvd_slot hB hα l (l'.map α) (by simpa [add_assoc] using hlen) h
      have h2 := ih (l ++ [h]) (by simp; omega)
      rw [List.append_assoc, List.append_assoc, List.singleton_append,
        List.singleton_append] at h2
      rw [List.map_cons]
      have := dvd_add h1 h2
      rwa [sub_add_sub_cancel] at this
  exact key [] l (by simpa using hl)

private theorem isForm_comp {d : ℕ} {B : List G → ℤ} (hB : IsForm d B) (α : Monoid.End G) :
    IsForm d (fun l => B (l.map α)) := by
  intro l l' hl h h'
  simp only [List.map_append, List.map_cons, map_mul]
  exact hB _ _ (by simpa using hl) _ _

private theorem trivialMod3_pow {α : Monoid.End G} (hα : TrivialMod3 α) (i : ℕ) :
    TrivialMod3 (α ^ i : Monoid.End G) := by
  induction i with
  | zero => intro χ x; rfl
  | succ i ih =>
    intro χ x
    rw [pow_succ]
    exact (ih χ (α x)).trans (hα χ x)

private theorem map_pow_succ (α : Monoid.End G) (i : ℕ) (l : List G) :
    l.map (α ^ (i + 1) : Monoid.End G) = (l.map α).map (α ^ i : Monoid.End G) := by
  rw [List.map_map, pow_succ]; rfl

private theorem isForm_div {d : ℕ} {B C : List G → ℤ} {c : ℤ} (hc : c ≠ 0) (hB : IsForm d B)
    (h : ∀ l : List G, l.length = d → B l = c * C l) : IsForm d C := by
  intro l l' hl x y
  have e := hB l l' hl x y
  rw [h _ (by simp; omega), h _ (by simp; omega), h _ (by simp; omega), ← mul_add] at e
  exact mul_left_cancel₀ hc e

omit [Group G] in
private theorem exists_div {d : ℕ} {B : List G → ℤ} (c : ℤ)
    (h : ∀ l : List G, l.length = d → c ∣ B l) :
    ∃ C : List G → ℤ, ∀ l : List G, l.length = d → B l = c * C l := by
  classical
  refine ⟨fun l => if hl : l.length = d then (h l hl).choose else 0, fun l hl => ?_⟩
  simp only [hl, dite_true]
  exact (h l hl).choose_spec

-- Let `α` be trivial modulo three and `q` a prime. If the first `q` iterates of a form under `α`
-- add up to zero on the lists of length `d`, then three divides its values on these lists.
private theorem three_dvd_of_sum_eq_zero {d q : ℕ} (hq : q.Prime) {C : List G → ℤ}
    (hC : IsForm d C) {α : Monoid.End G} (hα : TrivialMod3 α)
    (hsum : ∀ l : List G, l.length = d →
      ∑ i ∈ Finset.range q, C (l.map (α ^ i : Monoid.End G)) = 0)
    (l : List G) (hl : l.length = d) : (3 : ℤ) ∣ C l := by
  by_cases h3 : q = 3
  · subst h3
    obtain ⟨E, hE⟩ := exists_div (B := fun l => C (l.map α) - C l) 3
      fun l hl => three_dvd_form hC hα l hl
    have hEf : IsForm d E := by
      refine isForm_div (B := fun l => C (l.map α) - C l) (c := 3) (by norm_num) ?_ hE
      intro m m' hm x y
      have e1 := isForm_comp hC α m m' hm x y
      have e2 := hC m m' hm x y
      exact (congrArg₂ (· - ·) e1 e2).trans (by ring)
    have h1 := hE l hl
    have h2 := hE (l.map α) (by simpa using hl)
    obtain ⟨c, hc⟩ := three_dvd_form hEf hα l hl
    have h0 := hsum l hl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, map_pow_succ α 1,
      pow_one, pow_zero, Monoid.End.coe_one, List.map_id] at h0
    exact ⟨-(E l + c), by linarith⟩
  · have hcop : IsCoprime (3 : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes Nat.prime_three hq).mpr (Ne.symm h3))
    refine hcop.dvd_of_dvd_mul_left ?_
    have h1 : (3 : ℤ) ∣ ∑ i ∈ Finset.range q,
        (C (l.map (α ^ i : Monoid.End G)) - C l) :=
      Finset.dvd_sum fun i _ => three_dvd_form hC (trivialMod3_pow hα i) l hl
    rw [Finset.sum_sub_distrib, hsum l hl, Finset.sum_const, Finset.card_range, zero_sub,
      nsmul_eq_mul, dvd_neg] at h1
    exact h1

private theorem form_fixed_of_prime {d q : ℕ} (hq : q.Prime) {B : List G → ℤ}
    (hB : IsForm d B) {α : Monoid.End G} (hα : TrivialMod3 α)
    (hfix : ∀ l : List G, l.length = d → B (l.map (α ^ q : Monoid.End G)) = B l)
    (l : List G) (hl : l.length = d) : B (l.map α) = B l := by
  let D : List G → ℤ := fun l => B (l.map α) - B l
  have hD : IsForm d D := by
    intro m m' hm x y
    have e1 := isForm_comp hB α m m' hm x y
    have e2 := hB m m' hm x y
    exact (congrArg₂ (· - ·) e1 e2).trans (by ring)
  have hsum : ∀ l : List G, l.length = d →
      ∑ i ∈ Finset.range q, D (l.map (α ^ i : Monoid.End G)) = 0 := by
    intro l hl
    have h1 : ∀ i, D (l.map (α ^ i : Monoid.End G)) =
        B (l.map (α ^ (i + 1) : Monoid.End G)) - B (l.map (α ^ i : Monoid.End G)) := by
      intro i
      simp only [D, List.map_map]
      rw [pow_succ']; rfl
    simp only [h1]
    rw [Finset.sum_range_sub (fun i => B (l.map (α ^ i : Monoid.End G))), hfix l hl]
    simp
  have hall : ∀ a : ℕ, ∀ l : List G, l.length = d → (3 : ℤ) ^ a ∣ D l := by
    intro a
    induction a with
    | zero => intro l _; simp
    | succ a ih =>
      obtain ⟨C, hC⟩ := exists_div (3 ^ a) ih
      have h3 : (3 : ℤ) ^ a ≠ 0 := by positivity
      have hCf := isForm_div h3 hD hC
      intro l hl
      have h := three_dvd_of_sum_eq_zero hq hCf hα (fun l hl => by
        have e := hsum l hl
        rw [Finset.sum_congr rfl fun i _ => hC (l.map (α ^ i : Monoid.End G)) (by simpa using hl),
          ← Finset.mul_sum] at e
        exact (mul_eq_zero.mp e).resolve_left h3) l hl
      rw [hC l hl, pow_succ]
      exact mul_dvd_mul_left _ h
  have h0 : D l = 0 := by
    by_contra hne
    have h1 := Int.natAbs_dvd_natAbs.mpr (hall (D l).natAbs l hl)
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h1
    exact absurd h2 (not_le.mpr (Nat.lt_pow_self (by norm_num)))
  exact sub_eq_zero.mp h0

-- Let `α` be trivial modulo three. A form on lists of length `d` which is fixed by a positive power
-- of `α` is fixed by `α`.
private theorem form_fixed {d : ℕ} {B : List G → ℤ} (hB : IsForm d B) (k : ℕ) (hk : 0 < k) :
    ∀ {α : Monoid.End G}, TrivialMod3 α →
    (∀ l : List G, l.length = d → B (l.map (α ^ k : Monoid.End G)) = B l) →
    ∀ l : List G, l.length = d → B (l.map α) = B l := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro α hα hfix
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h1 | h1
    · rw [← h1] at hfix
      simpa using hfix
    · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt h1)
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
      refine ih m ?_ hm hα ?_
      · exact lt_mul_of_one_lt_left hm hq.one_lt
      · refine form_fixed_of_prime hq hB (trivialMod3_pow hα m) fun l hl => ?_
        rw [← pow_mul, mul_comm m q]
        exact hfix l hl

end Minkowski

section Periodic

variable {G : Type*} [Group G]

private theorem isForm_lead {d : ℕ} {g : G → ℤ} (hg : g ∈ polyLT G (d + 1)) :
    IsForm d (lead g) := fun l l' hl h h' => lead_slot hg l l' hl h h'

private theorem lead_add (a b : G → ℤ) (l : List G) : lead (a + b) l = lead a l + lead b l := by
  rw [lead, idiff_add]; rfl

private theorem lead_sum (s : Finset ℕ) (f : ℕ → G → ℤ) (l : List G) :
    lead (∑ i ∈ s, f i) l = ∑ i ∈ s, lead (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [lead, idiff_zero]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lead_add, ih]

-- If `α` is trivial modulo three, a polynomial function whose first `k` iterates under `α` add up
-- to zero, for some `k > 0`, is zero.
private theorem eq_zero_of_orbit_sum {α : Monoid.End G} (hα : TrivialMod3 α) {k : ℕ} (hk : 0 < k)
    (d : ℕ) {g : G → ℤ} (hg : g ∈ polyLT G d)
    (hsum : ∑ i ∈ Finset.range k, g ∘ (α ^ i : Monoid.End G) = 0) : g = 0 := by
  induction d with
  | zero => exact mem_polyLT_zero.mp hg
  | succ d ih =>
    refine ih (mem_of_lead_eq_zero hg fun l hl => ?_)
    have hfix : g ∘ (α ^ k : Monoid.End G) = g := by
      ext w
      have h1 := congrFun hsum (α w)
      have h2 := congrFun hsum w
      rw [Finset.sum_apply, Pi.zero_apply] at h1 h2
      have h3 : ∀ i, (g ∘ (α ^ i : Monoid.End G)) (α w) =
          (g ∘ (α ^ (i + 1) : Monoid.End G)) w := by
        intro i
        rw [pow_succ]; rfl
      simp only [h3] at h1
      have h4 := Finset.sum_range_succ' (fun i => (g ∘ (α ^ i : Monoid.End G)) w) k
      rw [h1, Finset.sum_range_succ, h2] at h4
      simpa using h4
    have hlead : ∀ m : List G, m.length = d → lead g (m.map α) = lead g m := by
      refine form_fixed (isForm_lead hg) k hk hα fun m _ => ?_
      exact (lead_comp (α ^ k : Monoid.End G) g m).symm.trans
        (congrArg (fun f => lead f m) hfix)
    have hpow : ∀ i, ∀ m : List G, m.length = d →
        lead g (m.map (α ^ i : Monoid.End G)) = lead g m := by
      intro i
      induction i with
      | zero => intro m _; simp
      | succ i ihi =>
        intro m hm
        rw [map_pow_succ, ihi _ (by simpa using hm), hlead m hm]
    have h5 : lead (∑ i ∈ Finset.range k, g ∘ (α ^ i : Monoid.End G)) l = k * lead g l := by
      rw [lead_sum]
      have : ∀ i ∈ Finset.range k, lead (g ∘ (α ^ i : Monoid.End G)) l = lead g l := fun i _ =>
        (lead_comp (α ^ i : Monoid.End G) g l).trans (hpow i l hl)
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum] at h5
    have h6 : lead (0 : G → ℤ) l = 0 := by rw [lead, idiff_zero]; rfl
    rw [h6] at h5
    exact (mul_eq_zero.mp h5.symm).resolve_left (by exact_mod_cast hk.ne')

-- The range of an injective endomorphism of a finite free `ℤ`-module contains the `N`-th multiple
-- of every element, for some `N ≠ 0`.
private theorem exists_smul_mem_range {M : Type*} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] (Q : M →ₗ[ℤ] M) (hQ : Function.Injective Q) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ x, ∃ y, Q y = N • x := by
  have : Finite (M ⧸ LinearMap.range Q) :=
    Submodule.finiteQuotientOfFreeOfRankEq _ (LinearMap.finrank_range_of_inj hQ)
  refine ⟨Nat.card (M ⧸ LinearMap.range Q), by exact_mod_cast Nat.card_pos.ne', fun x => ?_⟩
  rw [natCast_zsmul]
  exact AddSubgroup.nsmul_index_mem (LinearMap.range Q).toAddSubgroup x

end Periodic

section FreeGroup

open FreeGroup

variable {n : ℕ}

private abbrev Fr (n : ℕ) := FreeGroup (Fin n)

-- Let `α` be an endomorphism of a free group of finite rank which is trivial modulo three. If every
-- polynomial function of degree less than `d` takes the same value at `u` and at its image under a
-- positive power of `α`, then each of them takes the same value at `u` and at `α u`.
private theorem eval_fixed_of_eval_periodic {α : Monoid.End (Fr n)} (hα : TrivialMod3 α) {k : ℕ}
    (hk : 0 < k) {d : ℕ} {u : Fr n}
    (hu : ∀ y ∈ polyLT (Fr n) d, y ((α ^ k : Monoid.End (Fr n)) u) = y u)
    {g : Fr n → ℤ} (hg : g ∈ polyLT (Fr n) d) : g (α u) = g u := by
  let Q : polyLT (Fr n) d →ₗ[ℤ] polyLT (Fr n) d :=
    { toFun := fun g => ⟨∑ i ∈ Finset.range k, g.1 ∘ (α ^ i : Monoid.End (Fr n)),
        Submodule.sum_mem _ fun i _ => comp_mem_polyLT (α ^ i : Monoid.End (Fr n)) g.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change ∑ i ∈ Finset.range k, (a.1 + b.1) ∘ (α ^ i : Monoid.End (Fr n)) = _ + _
        rw [← Finset.sum_add_distrib]; rfl
      map_smul' := fun c a => by
        apply Subtype.ext
        change ∑ i ∈ Finset.range k, (c • a.1) ∘ (α ^ i : Monoid.End (Fr n)) = c • _
        rw [Finset.smul_sum]; rfl }
  have hQ : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact Subtype.ext (eq_zero_of_orbit_sum hα hk d a.2 (congrArg Subtype.val ha))
  obtain ⟨N, hN, hr⟩ := exists_smul_mem_range Q hQ
  obtain ⟨y, hy⟩ := hr ⟨g, hg⟩
  have hval : ∀ w, N * g w = ∑ i ∈ Finset.range k, y.1 ((α ^ i : Monoid.End (Fr n)) w) := by
    intro w
    have := congrFun (congrArg Subtype.val hy) w
    change (∑ i ∈ Finset.range k, y.1 ∘ (α ^ i : Monoid.End (Fr n))) w = N * g w at this
    rw [← this, Finset.sum_apply]; rfl
  have hdiff : N * (g (α u) - g u) = 0 := by
    rw [mul_sub, hval, hval]
    have h1 : ∀ i, y.1 ((α ^ i : Monoid.End (Fr n)) (α u)) =
        y.1 ((α ^ (i + 1) : Monoid.End (Fr n)) u) := by
      intro i; rw [pow_succ]; rfl
    simp only [h1]
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun i => y.1 ((α ^ i : Monoid.End (Fr n)) u)), hu y.1 y.2]
    simp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hN)

-- A periodic point of an endomorphism of a free group of finite rank is fixed, if the endomorphism
-- is trivial modulo three.
private theorem fixed_of_periodic {α : Monoid.End (Fr n)} (hα : TrivialMod3 α) {k : ℕ}
    (hk : 0 < k) {u : Fr n} (hu : (α ^ k : Monoid.End (Fr n)) u = u) : α u = u := by
  by_contra hne
  obtain ⟨g, hg, hgne⟩ := exists_polyLT_ne (R := max (α u).norm u.norm)
    (le_max_left _ _) (le_max_right _ _) hne
  exact hgne (eval_fixed_of_eval_periodic hα hk (fun y _ => by rw [hu]) hg)

-- An automorphism as a monoid endomorphism.
private def toEnd (α : MulAut (Fr n)) : Monoid.End (Fr n) := α.toMonoidHom

private theorem toEnd_pow_apply (α : MulAut (Fr n)) (i : ℕ) (w : Fr n) :
    (toEnd α ^ i) w = (α ^ i) w := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih => rw [pow_succ, pow_succ]; exact ih (α w)

-- Precomposition with the `(3 ^ n)!`-th power of an automorphism of the free group of rank `n`
-- fixes every homomorphism to the group of order three.
private theorem trivialMod3_factorial (α : MulAut (Fr n)) :
    TrivialMod3 (toEnd α ^ (3 ^ n).factorial) := by
  classical
  let X := Fr n →* Multiplicative (ZMod 3)
  let e : X ≃ (Fin n → Multiplicative (ZMod 3)) := FreeGroup.lift.symm
  have : Fintype X := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card X = 3 ^ n := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_multiplicative, ZMod.card,
      Fintype.card_fin]
  let σ : Equiv.Perm X :=
    { toFun := fun χ => χ.comp (α : Fr n →* Fr n)
      invFun := fun χ => χ.comp (α.symm : Fr n →* Fr n)
      left_inv := fun χ => by ext x; simp
      right_inv := fun χ => by ext x; simp }
  have hσ : σ ^ (3 ^ n).factorial = 1 := by
    rw [← hcard, ← Fintype.card_perm]
    exact pow_card_eq_one
  have hpow : ∀ (i : ℕ) (χ : X) (x : Fr n),
      (σ ^ i) χ x = χ ((toEnd α ^ i) x) := by
    intro i
    induction i with
    | zero => intro χ x; rfl
    | succ i ih =>
      intro χ x
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ]
      exact ih χ (α x)
  intro χ x
  rw [← hpow, hσ]; rfl

-- The `(3 ^ n)!`-th power of an automorphism of the free group of rank `n` fixes every periodic
-- point.
public theorem pow_factorial_apply_of_periodic (α : MulAut (FreeGroup (Fin n))) {k : ℕ}
    (hk : 0 < k) {u : FreeGroup (Fin n)} (hu : (α ^ k) u = u) :
    (α ^ (3 ^ n).factorial) u = u := by
  have h := fixed_of_periodic (trivialMod3_factorial α) hk (u := u) (by
    rw [← pow_mul, toEnd_pow_apply, mul_comm, pow_mul]
    have : ∀ j : ℕ, ((α ^ k) ^ j) u = u := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, MulAut.mul_apply, hu, ih]
    exact this _)
  rwa [toEnd_pow_apply] at h

-- Let `R` be the larger one of the lengths of `u` and of its image under `α ^ (3 ^ n)!`. If `u` is
-- not periodic, then for every `p > 0` some polynomial function of degree at most `(2 * n + 1) * R`
-- separates `u` from its image under `α ^ p`.
public theorem exists_polyLT_orbit_ne (α : MulAut (FreeGroup (Fin n))) {u : FreeGroup (Fin n)}
    (hu : ∀ k, 0 < k → (α ^ k) u ≠ u) {p : ℕ} (hp : 0 < p) :
    ∃ g ∈ polyLT (FreeGroup (Fin n))
      ((2 * n + 1) * max ((α ^ (3 ^ n).factorial) u).norm u.norm + 1), g ((α ^ p) u) ≠ g u := by
  set K := (3 ^ n).factorial
  set d := (2 * n + 1) * max ((α ^ K) u).norm u.norm + 1
  by_contra! hall
  have hiter : ∀ m, ∀ g ∈ polyLT (Fr n) d, g ((α ^ (p * m)) u) = g u := by
    intro m
    induction m with
    | zero => intro g _; rfl
    | succ m ih =>
      intro g hg
      have hc := comp_mem_polyLT ((α ^ (p * m) : MulAut (Fr n)) : Fr n →* Fr n) hg
      have h2 := hall _ hc
      rw [mul_add, mul_one, pow_add, MulAut.mul_apply]
      exact h2.trans (ih g hg)
  have hψ : ∀ g ∈ polyLT (Fr n) d,
      g ((toEnd α ^ K) u) = g u := by
    intro g hg
    refine eval_fixed_of_eval_periodic (trivialMod3_factorial α) hp (fun y hy => ?_) hg
    rw [← pow_mul, toEnd_pow_apply, mul_comm]
    exact hiter K y hy
  rw [toEnd_pow_apply] at hψ
  by_cases hfix : (α ^ K) u = u
  · exact hu K (Nat.factorial_pos _) hfix
  · obtain ⟨g, hg, hne⟩ := exists_polyLT_ne (R := max ((α ^ K) u).norm u.norm)
      (le_max_left _ _) (le_max_right _ _) hfix
    exact hne (hψ g hg)

end FreeGroup

end MetaMathlibExt.FreeGroupOrbit.Internal
