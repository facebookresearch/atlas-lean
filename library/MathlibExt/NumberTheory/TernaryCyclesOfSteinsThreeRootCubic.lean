/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinTernary
open Function Finset

public abbrev Level := Fin 10
public abbrev R (k : Level) := ZMod (3 ^ (k.val + 1))
public def f {k : Level} (x : R k) : R k := x ^ 3 - 3 * x ^ 2 + 2 * x + 3
private lemma divides (k : Level) : 3 ∣ 3 ^ (k.val + 1) := by simp [pow_succ]
public def red (k : Level) : R k →+* ZMod 3 := ZMod.castHom (divides k) _
private lemma zeroImage (k : Level) (x : R k) : red k (f x) = 0 := by
  simp only [f,map_add,map_sub,map_pow,map_mul,map_ofNat]
  generalize red k x = a; fin_cases a <;> decide
private lemma unit (k : Level) (a : R k) (h : red k a ≠ 0) : IsUnit a := by
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 3)
    (Nat.succ_pos k.val)]
  intro d; apply h; rw [← ZMod.natCast_zmod_val a, map_natCast]
  exact (ZMod.natCast_eq_zero_iff ..).mpr d
private lemma injectOn (k : Level) (x y : R k) (h : red k x = red k y) (e : f x = f y) : x = y := by
  let g := x^2+x*y+y^2-3*(x+y)+2
  have g0 : red k g ≠ 0 := by
    dsimp [g]; simp only [map_add,map_sub,map_pow,map_mul,map_ofNat,h]
    generalize red k y=a; fin_cases a <;> decide
  have p : (x-y)*g = 0 := by dsimp [g]; unfold f at e; linear_combination e
  exact sub_eq_zero.mp ((unit k g g0).mul_left_inj.mp (p.trans (zero_mul g).symm))
public abbrev Mult (k : Level) := {x : R k // red k x = 0}
private def branch (k : Level) (a : ZMod 3) (x : Mult k) : Mult k :=
  ⟨f (x.val + (a.val : R k)),zeroImage ..⟩
private lemma branch_bij (k : Level) (a : ZMod 3) : Bijective (branch k a) := by
  apply Finite.injective_iff_bijective.mp; intro x y h; apply Subtype.ext
  apply add_right_cancel (b := (a.val : R k)); apply injectOn k
  · simp [x.property,y.property]
  · exact congrArg Subtype.val h
private lemma preimages (k : Level) (y : Mult k) (a : ZMod 3) :
    ∃! x : R k, red k x = a ∧ f x = y.val := by
  obtain ⟨b,hb⟩ := (branch_bij k a).surjective y
  refine ⟨b.val + (a.val : R k), ⟨by simp [b.property],congrArg Subtype.val hb⟩,?_⟩
  rintro x ⟨h,e⟩; apply injectOn k
  · simp [h,b.property]
  · exact e.trans (congrArg Subtype.val hb).symm
private def triple (k : Level) (i : Fin (3 ^ k.val)) : Mult k :=
  ⟨(↑(3 * i.val) : R k), by
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_right ..)⟩
private lemma multCard (k : Level) : Fintype.card (Mult k) = 3^k.val := by
  have small (i : Fin (3^k.val)) : 3*i.val < 3^(k.val+1) := by
    rw [pow_succ]; have := i.isLt; omega
  have val (i : Fin (3^k.val)) : (triple k i).val.val=3*i.val := by
    simp only [triple,ZMod.val_natCast,Nat.mod_eq_of_lt (small i)]
  have inj : Injective (triple k) := by
    intro i j h; have e := congrArg (fun x : Mult k => x.val.val) h
    change (triple k i).val.val=(triple k j).val.val at e; rw [val,val] at e
    exact Fin.ext (by omega)
  have sur : Surjective (triple k) := by
    rintro ⟨x,h⟩; have eq := h; rw [← ZMod.natCast_zmod_val x,map_natCast] at eq
    have dv := (ZMod.natCast_eq_zero_iff ..).mp eq
    have lim : x.val < 3^k.val*3 := lt_of_lt_of_eq x.val_lt (pow_succ ..)
    refine ⟨⟨x.val/3,by omega⟩,?_⟩; apply Subtype.ext; apply ZMod.val_injective _
    rw [val]; dsimp only; omega
  simpa using (Fintype.card_congr (Equiv.ofBijective (triple k) ⟨inj,sur⟩)).symm

public abbrev J (k : Level) := Fin (k.val+1)
public def len {k : Level} (j : J k) : ℕ := if j.val=0 then 1 else 2*3^(j.val-1)
public def start (k : Level) (j : J k) : R k :=
  23865 + (if j.val=0 then 0 else (3 : R k)^(k.val+1-j.val))
public abbrev Positions (k : Level) := (j : J k) × Fin (len j)
private lemma len_pos (k : Level) (j : J k) : 0 < len j := by unfold len; split <;> positivity
private lemma distinct : ∀ k : Level, Injective (len (k := k)) := by decide +kernel
private lemma total : ∀ k : Level, (∑ j : J k, len j)=3^k.val := by decide +kernel

private def seek {A : Type*} [DecidableEq A] (g : A → A) (t : A) : ℕ → A → Option ℕ
  | 0,_ => none
  | n+1,x => if g x=t then some 1 else (seek g t n (g x)).map (· + 1)
private lemma seek_ok {A : Type*} [DecidableEq A] (g : A → A) (t : A) (n : ℕ) (x : A) (d : ℕ)
    (h : seek g t n x = some d) : 0 < d ∧ g^[d] x=t ∧ ∀ i : ℕ, 0 < i → i < d → g^[i] x ≠ t := by
  induction n generalizing x d with
  | zero => simp [seek] at h
  | succ n ih =>
    rw [seek] at h; split at h
    · rename_i eq; have dh := Option.some.inj h; subst d
      exact ⟨by decide,eq,fun i hi lt => by omega⟩
    · rename_i ne; cases e : seek g t n (g x) with
      | none => simp [e] at h
      | some v =>
        rw [e] at h; have dh : v + 1 = d := Option.some.inj h; subst d
        obtain ⟨p,eq,low⟩ := ih (g x) v e
        refine ⟨by omega,?_,?_⟩
        · rw [iterate_succ_apply]; exact eq
        · intro i hi lt; obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
          rw [iterate_succ_apply]; by_cases z : j=0
          · subst j; exact ne
          · exact low j (by omega) (by omega)
private lemma periodFrom {A : Type*} [DecidableEq A] (g : A → A) (x : A) (n : ℕ)
    (h : seek g x n x = some n) : minimalPeriod g x = n := by
  obtain ⟨pos,eq,no⟩ := seek_ok g x n x n h
  have per : IsPeriodicPt g n x := eq
  exact (per.minimalPeriod_le pos).antisymm (by
    by_contra! small; exact no _ (per.minimalPeriod_pos pos) small (iterate_minimalPeriod ..))
-- The longest orbit has 13,122 points; the return test traverses each point once.
set_option maxRecDepth 50000 in
private lemma returns : ∀ (k : Level) (j : J k), seek f (start k j) (len j) (start k j) =
    some (len j) := by
  decide +kernel
private lemma lengths (k : Level) (j : J k) : minimalPeriod f (start k j) = len j :=
  periodFrom f (start k j) (len j) (returns k j)
private lemma startZero : ∀ (k : Level) (j : J k), red k (start k j)=0 := by decide +kernel
public def point (k : Level) (p : Positions k) : R k := f^[p.2.val] (start k p.1)
private lemma inImage (k : Level) (p : Positions k) : red k (point k p)=0 := by
  rcases p with ⟨j,i⟩; unfold point; cases e : i.val with
  | zero => exact startZero k j
  | succ n => rw [iterate_succ_apply']; exact zeroImage ..
private lemma uniquePos (k : Level) (x : R k) : red k x=0 ↔ ∃! p : Positions k, point k p=x := by
  let onCircle (p : Positions k) : Mult k := ⟨point k p,inImage k p⟩
  have inj : Injective onCircle := by
    rintro ⟨j,a⟩ ⟨l,b⟩ eq
    have h := congrArg Subtype.val eq
    change f^[a.val] (start k j) = f^[b.val] (start k l) at h
    have periodic (j : J k) : start k j ∈ periodicPts f :=
      minimalPeriod_pos_iff_mem_periodicPts.mp ((lengths k j).symm ▸ len_pos k j)
    have id := congrArg (minimalPeriod f) h
    rw [minimalPeriod_apply_iterate (periodic j), minimalPeriod_apply_iterate (periodic l),
      lengths,lengths] at id
    obtain rfl := distinct k id
    have ea : a.val < minimalPeriod f (start k j) := (lengths k j).symm ▸ a.isLt
    have eb : b.val < minimalPeriod f (start k j) := (lengths k j).symm ▸ b.isLt
    have ab := (iterate_eq_iterate_iff_of_lt_minimalPeriod ea eb).mp h
    obtain rfl := Fin.ext ab; rfl
  have cards : Fintype.card (Positions k)=Fintype.card (Mult k) := by
    rw [multCard,Fintype.card_sigma]; simpa using total k
  have sur := (Fintype.bijective_iff_injective_and_card onCircle).mpr ⟨inj,cards⟩
  constructor
  · intro h; obtain ⟨p,hp⟩ := sur.surjective ⟨x,h⟩
    refine ⟨p,congrArg Subtype.val hp,?_⟩; intro q hq; apply inj; apply Subtype.ext
    exact hq.trans (congrArg Subtype.val hp).symm
  · rintro ⟨p,hp,_⟩; rw [←hp]; exact inImage k p
public def rootData (k : Level) (a b c : R k) : Prop := ∀ x : R k, f x = 0 ↔ x = a ∨ x = b ∨ x = c
private lemma roots (k : Level) (a b c : R k) (ha : red k a = 0) (hb : red k b = 1)
    (hc : red k c = 2)
    (fa : f a = 0) (fb : f b = 0) (fc : f c = 0) : rootData k a b c := by
  intro x; constructor
  · intro h; have r : red k x=0 ∨ red k x=1 ∨ red k x=2 := by
      exact (by decide : ∀ y : ZMod 3, y=0 ∨ y=1 ∨ y=2) _
    rcases r with r|r|r
    · exact Or.inl (injectOn k x a (r.trans ha.symm) (h.trans fa.symm))
    · exact Or.inr (Or.inl (injectOn k x b (r.trans hb.symm) (h.trans fb.symm)))
    · exact Or.inr (Or.inr (injectOn k x c (r.trans hc.symm) (h.trans fc.symm)))
  · rintro (rfl|rfl|rfl) <;> assumption
end SteinTernary
open SteinTernary

/-- **Residue cycles of a cubic through the tenth power of three.**
For $1≤k≤10$, the cubic $x^3-3x^2+2x+3$ maps onto the multiples of three modulo
$3^k$, with one preimage in each class modulo three. On its image it has one fixed
point and one cycle of length $2·3^j$ for each $0≤j≤k-2$. Every other point enters
a cycle in one step. Modulo $59049$ the fixed point is $23865$ and the roots are
$3603,8762,46687$; modulo $81$ they are $14,31,39$.

Source: posed as an exercise in William Stein, *Algebraic Number Theory, a Computational Approach*,
[Ch. 20, second Exercise 14, p. 210](https://wstein.org/books/ant/ant.pdf#page=210).
The exercise asks for the roots to precision $3^4$. The higher-precision roots and
the structure of the cycles and their immediate predecessors are derived here. -/
public theorem residue_cycles_of_a_cubic_through_the_tenth_power_of_three :
    (∀ (k : Level) (x : R k), red k (f x)=0) ∧
    (∀ (k : Level) (y : Mult k) (a : ZMod 3), ∃! x : R k, red k x=a ∧ f x=y.val) ∧
    (∀ (k : Level) (j : J k), Function.minimalPeriod f (start k j)=len j) ∧
    (∀ (k : Level) (x : R k), red k x=0 ↔ ∃! p : Positions k, point k p=x) ∧
    f (23865 : R 9)=23865 ∧ rootData 9 3603 46687 8762 ∧ rootData 3 39 31 14 := by
  exact ⟨zeroImage,preimages,lengths,uniquePos,by decide +kernel,
    roots 9 3603 46687 8762 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    roots 3 39 31 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
end MetaMathlibExt
