/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# Minimal-switch donor quota histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan allows either secret to determine a reply. The normalized quota
histogram at the minimum switch count and its gap inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MinimalSwitchQuotaHistograms
open Polynomial Finset

/-- **Quota count polynomial for ranges of minimum-switch choices.** Within a gap
of $d$ edges joining opposite forced donors, a minimum-switch history changes donor
once. Relative to its smallest quota the first donor contributes each integer from
zero through $d-1$ once, whichever end it occupies. Multiply the factors for independent
gaps after removing all fixed contributions. The gain multiplies every bin equally.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan permits a reply from either secret. This quota histogram for
histories using the fewest donor changes is defined here. -/
noncomputable def histogram (g : ℂ) (L : List ℕ) : ℂ[X] :=
  C g*(L.map (fun d ↦ ∑ j∈range d,(X:ℂ[X])^j)).prod

/-- **An unnormalized minimum-switch quota histogram identifies all nontrivial gap widths.**
For encoded switching lists containing only widths at least two, equality of the
whole normalized-quota polynomial means equal reporting gains and the same multiset
of widths. Gains must be nonzero. Order and direction of the donor switches are
not measured. A width-one switch contributes no quota choice and is invisible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, p. 163. Vadhan poses the two-secret question problem. Recovery of the
switching widths from the histogram after subtracting the minimum possible quota is derived here.
-/
theorem recover (L M : List ℕ) (g G : ℂ) (pg : g ≠ 0) (pG : G ≠ 0)
    (valid : ∀ d ∈ L, 2 ≤ d) (alt : ∀ d ∈ M, 2 ≤ d) :
    (histogram g L=histogram G M ↔ g=G ∧ L.Perm M) ∧
      histogram g (1::L)=histogram g L := by
  classical
  let fac := fun d ↦ ∑ j∈range d,(X:ℂ[X])^j
  let raw := fun (S : List ℕ) ↦ (S.map fac).prod
  have fact (d : ℕ) (pd : 0<d) : (fac d).eval 0=1 := by
    dsimp [fac]; rw [eval_geom_sum]; rw [sum_eq_single_of_mem 0 (mem_range.mpr pd)]
    · simp
    · intro j _ ne; simp [zero_pow ne]
  have origin (S : List ℕ) (h : ∀ d∈S,2≤d) : (raw S).eval 0=1 := by
    induction S with
    | nil => simp [raw]
    | cons d S ih =>
      change ((fac d)*(raw S)).eval 0=1
      rw [eval_mul,fact d (by have := h d (by simp); omega),
        ih (fun k hk ↦ h k (by simp [hk])),one_mul]
  have root (d : ℕ) (hd : 2≤d) (z : ℂ) (prim : IsPrimitiveRoot z d) k :
      (fac k).eval z=0 ↔ d∣k := by
    dsimp only [fac]; rw [eval_geom_sum,←prim.pow_eq_one_iff_dvd]
    have eq := geom_sum_mul z k; constructor
    · intro h; rw [h,zero_mul] at eq; exact sub_eq_zero.mp eq.symm
    · intro h; rw [h,sub_self] at eq
      exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr (prim.ne_one (by omega)))
  have unique (n : ℕ) (S T : List ℕ) (len : S.length+T.length=n)
      (p : ∀ d∈S,2≤d) (q : ∀ d∈T,2≤d) (eq : raw S=raw T) : S.Perm T := by
    induction n using Nat.strong_induction_on generalizing S T with
    | ind n ih =>
      let K := (S++T).toFinset
      by_cases non : K.Nonempty
      · let d := K.max' non; have mem : d∈S ∨ d∈T := by simpa [K,d] using max'_mem K non
        have hd : 2≤d := mem.elim (p _) (q _)
        let z := Complex.exp (2*Real.pi*Complex.I/d)
        have prim : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp _ (by omega)
        have detect (U : List ℕ) (hu : ∀ k∈U,2≤k ∧ k≤d) : (raw U).eval z=0 ↔ d∈U := by
          dsimp only [raw]; rw [eval_list_prod,List.prod_eq_zero_iff,List.mem_map]; constructor
          · rintro ⟨f,hf,zero⟩; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
            have div := (root d hd z prim k).mp zero; obtain ⟨lo,hi⟩ := hu k hk
            have e := le_antisymm hi (Nat.le_of_dvd (by omega) div); simpa [e] using hk
          · intro h; exact ⟨fac d,List.mem_map.mpr ⟨d,h,rfl⟩,(root d hd z prim d).mpr dvd_rfl⟩
        have left := detect S (fun k hk ↦ ⟨p k hk,le_max' K _ (by simp [K,hk])⟩)
        have right := detect T (fun k hk ↦ ⟨q k hk,le_max' K _ (by simp [K,hk])⟩)
        rw [eq] at left; have both : d∈S ∧ d∈T := by tauto
        have es := List.perm_cons_erase both.1; have et := List.perm_cons_erase both.2
        have nz : fac d≠0 := by intro zero; have h := fact d (by omega); rw [zero] at h; simp at h
        have cancel : raw (S.erase d)=raw (T.erase d) := by
          apply mul_left_cancel₀ nz
          exact ((es.map fac).prod_eq).symm.trans (eq.trans (et.map fac).prod_eq)
        apply es.trans; apply List.Perm.trans _ et.symm; apply List.Perm.cons
        apply ih _ _ _ _ rfl (fun k h ↦ p k (List.mem_of_mem_erase h))
          (fun k h ↦ q k (List.mem_of_mem_erase h)) cancel
        rw [List.length_erase_of_mem both.1,List.length_erase_of_mem both.2]
        have s := List.length_pos_of_mem both.1; have t := List.length_pos_of_mem both.2; omega
      · have h : S=[] ∧ T=[] := by simpa [K] using non
        simp [h]
  constructor
  · constructor
    · intro eq; change C g*raw L=C G*raw M at eq
      have e := congrArg (eval 0) eq
      simp only [eval_mul,eval_C,origin L valid,origin M alt,mul_one] at e
      subst G; exact ⟨rfl,unique _ _ _ rfl valid alt (mul_left_cancel₀ (C_ne_zero.mpr pg) eq)⟩
    · rintro ⟨rfl,eq⟩; exact congrArg (C g*·) (eq.map fac).prod_eq
  · simp [histogram]

end MathlibExt.InformationTheory.MinimalSwitchQuotaHistograms
