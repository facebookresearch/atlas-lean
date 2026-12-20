/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Three atomic factorization profiles in the monoid one modulo five

## References

* F. Lemmermeyer, [*Elementary Number Theory*, Homework 1 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt01a.pdf),
  Spring 2006, problem 1, p. 1.
-/

namespace MetaMathlibExt

/-- **The monoid of positive integers congruent to one modulo five.**
Its elements are all natural numbers of the form $5k+1$, with ordinary multiplication.
Factorizations in the monoid can use only elements of this form.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 1 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt01a.pdf),
problem 1, p. 1, considers this monoid. -/
@[expose] public def oneModFiveMonoid : Submonoid ℕ where
  carrier := {n | n % 5 = 1}
  one_mem' := rfl
  mul_mem' := by intro a b ha hb; change a*b%5=1; rw [Nat.mul_mod,ha,hb]

private abbrev M := oneModFiveMonoid
private lemma unit_iff (a : M) : IsUnit a ↔ a.val=1 :=
  ⟨fun h ↦ Nat.isUnit_iff.mp (h.map M.subtype),fun h ↦ (show a=1 from Subtype.ext h) ▸ isUnit_one⟩

private def ok (n : ℕ) := n%5=1 ∧ 1<n ∧
  ∀ d ∈ List.range n, 1<d → d%5=1 → d ∣ n → n/d%5≠1
private instance (n : ℕ) : Decidable (ok n) := by unfold ok; infer_instance
private lemma ok_iff (n : ℕ) : ok n ↔ ∃ a : M, a.val=n ∧ Irreducible a := by
  constructor
  · rintro ⟨hm,hn,H⟩; let a : M := ⟨n,hm⟩
    refine ⟨a,rfl,⟨fun h ↦ ?_,?_⟩⟩
    · have hh := (unit_iff a).mp h; change n=1 at hh; omega
    · intro x y he; by_contra! hh
      have hx : x.val%5=1 := x.property; have hy : y.val%5=1 := y.property
      have hx1 : 1<x.val := by have h := mt (unit_iff x).mpr hh.1; omega
      have hy1 : 1<y.val := by have h := mt (unit_iff y).mpr hh.2; omega
      have hv : n=x.val*y.val := congrArg Subtype.val he
      have hxlt : x.val<n := by
        rw [hv]; simpa using Nat.mul_lt_mul_of_pos_left hy1 (by omega : 0<x.val)
      have hd := H x.val (List.mem_range.mpr hxlt) hx1 hx ⟨y.val,hv⟩
      apply hd; rwa [hv,Nat.mul_div_cancel_left _ (by omega)]
  · rintro ⟨a,rfl,ha⟩; have hm : a.val%5=1 := a.property
    have hne : a.val≠1 := fun h ↦ ha.not_isUnit ((unit_iff _).mpr h)
    refine ⟨hm,by omega,?_⟩; intro d hd hgt hr hdiv hdr
    let x : M := ⟨d,hr⟩; let y : M := ⟨a.val/d,hdr⟩
    have he : a=x*y := Subtype.ext ((Nat.mul_div_cancel' hdiv).symm)
    rcases ha.isUnit_or_isUnit he with h|h
    · have H := (unit_iff _).mp h; change d=1 at H; omega
    · have H := (unit_iff _).mp h; change a.val/d=1 at H
      have hh := Nat.mul_div_cancel' hdiv; rw [H,mul_one] at hh; have := List.mem_range.mp hd; omega

private def candidates (k n : ℕ) : List (List ℕ) := match k with
  | 0 => if n=1 then [[]] else []
  | k+1 => (if n=1 then [[]] else []) ++ ((List.range (n+1)).filter
      (fun d ↦ decide (d ∣ n) && decide (ok d))).flatMap
      (fun d ↦ (candidates k (n/d)).map (d :: ·))

private lemma size_bound (l : List ℕ) (h : ∀ a ∈ l, ok a) : 6^l.length ≤ l.prod := by
  induction l with
  | nil => decide
  | cons a l ih =>
    obtain ⟨hmod,hgt,_⟩ := h a (by simp); rw [List.prod_cons,List.length_cons,pow_succ,mul_comm]
    exact Nat.mul_le_mul (by omega) (ih (fun x hx ↦ h x (by simp [hx])))

private lemma sufficient (l : List ℕ) (k : ℕ) (hlen : l.length ≤ k) (h : ∀ a ∈ l, ok a) :
    l ∈ candidates k l.prod := by
  induction k generalizing l with
  | zero => have hl : l=[] := List.length_eq_zero_iff.mp (by omega); subst l; decide
  | succ k ih =>
    cases l with
    | nil => simp [candidates]
    | cons a l =>
      have ha := h a (by simp); have ht (x) (hx : x∈l) := h x (by simp [hx])
      have H := size_bound l ht
      have hp : 0<l.prod := lt_of_lt_of_le (by positivity : 0<6^l.length) H
      have hlt : a≤a*l.prod := by simpa using Nat.mul_le_mul_left a (show 1≤l.prod by omega)
      simp only [candidates,List.prod_cons,List.mem_append]; right; apply List.mem_flatMap.mpr
      refine ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
      · simp [ha]
      · apply List.mem_map.mpr; refine ⟨l,?_,rfl⟩
        rw [Nat.mul_div_cancel_left _ (by have := ha.2.1; omega)]
        exact ih l (by simpa using hlen) ht

private def fits (n : ℕ) (l : List ℕ) := l.Pairwise (· ≤ ·) ∧ l.prod=n ∧ ∀ a ∈ l, ok a
private instance (n : ℕ) (l : List ℕ) : Decidable (fits n l) := by unfold fits; infer_instance
private lemma census {n : ℕ} {out : List (List ℕ)} (hn : n ≤ 1936)
    (H : ∀ l ∈ candidates 4 n, l.Pairwise (· ≤ ·) → l ∈ out)
    (G : ∀ l ∈ out, fits n l) (l : List ℕ) : fits n l ↔ l ∈ out := by
  refine ⟨fun ⟨hs,hp,h⟩ ↦ ?_,G l⟩
  have hb := size_bound l h; have hl : l.length≤4 := by
    by_contra! hh; have := Nat.pow_le_pow_right (by decide : 0<6) (show 5≤l.length by omega)
    norm_num at this; omega
  exact H l (hp ▸ sufficient l 4 hl h) hs

/-- **Exact atomic factorizations of 336, 1296, and 1936 in the one-mod-five monoid.**
Let $M$ be the multiplicative monoid of positive integers congruent to one modulo five.
Listing irreducible factors in nondecreasing order, the lists for $336$ are $(6,56)$ and
$(16,21)$; those for $1296$ are $(16,81)$ and $(6,6,6,6)$; for $1936$ only $(11,11,16)$ occurs.

Source: F. Lemmermeyer, [*Elementary Number Theory*, Homework 1 solutions](http://www.fen.bilkent.edu.tr/~franz/nth06/hwnt01a.pdf),
problem 1, p. 1, gives these factorizations and the uniqueness for $1936$. Exhaustiveness for
$336$ and $1296$ is derived here. -/
public theorem one_mod_five_atomic_factorization_profiles (l : List ℕ) :
    let F (n : ℕ) := l.Pairwise (· ≤ ·) ∧ l.prod=n ∧
      ∀ d ∈ l, ∃ a : oneModFiveMonoid, a.val=d ∧ Irreducible a
    (F 336 ↔ l=[6,56] ∨ l=[16,21]) ∧ (F 1296 ↔ l=[16,81] ∨ l=[6,6,6,6]) ∧
      (F 1936 ↔ l=[11,11,16]) := by
  change (_ ∧ _ ∧ _) ; simp only [← ok_iff]
  have c₁ := census (n:=336) (out:=[[6,56],[16,21]]) (by decide) (by decide +kernel)
    (by decide +kernel) l
  have c₂ := census (n:=1296) (out:=[[16,81],[6,6,6,6]]) (by decide) (by decide +kernel)
    (by decide +kernel) l
  have c₃ := census (n:=1936) (out:=[[11,11,16]]) (by decide) (by decide +kernel)
    (by decide +kernel) l
  simpa only [fits,List.mem_cons,List.not_mem_nil,or_false] using And.intro c₁ (And.intro c₂ c₃)

end MetaMathlibExt
