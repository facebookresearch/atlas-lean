/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-!
# Cut obstructions for unpaired clock residues

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance between indexed words. Recovery
from unlabelled local pairs at surviving divisors is derived here.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.UnpairedResidueCutDecoder
open Finset Nat

/-- **Local meter agreement after forgetting which of two clocks gave each residue.**
Each surviving modulus reports both phase residues, but does not name the clocks. A rival
pair therefore matches in either order at each meter separately. The phases are natural
umbers and may lie outside the target period; global recovery is only up to that period
and a single exchange of clock names.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance for words over indexed symbols.
The locally unpaired residue observations are defined here. -/
def same (S : Finset ℕ) (a b x y : ℕ) := ∀ i∈S,
  (x≡a [MOD i] ∧ y≡b [MOD i]) ∨ (x≡b [MOD i] ∧ y≡a [MOD i])

private theorem fold (S : Finset ℕ) {a b : ℕ} (h : ∀ i ∈ S, a ≡ b [MOD i]) :
    a ≡ b [MOD S.lcm id] := by
  induction S using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one (a:=a) (b:=b))
  | @insert z s hz ih =>
    rw [lcm_insert]
    exact Nat.mod_lcm (h z (mem_insert_self ..)) (ih (fun i hi ↦ h i (mem_insert_of_mem hi)))

/-- **A missing period or a transferable cut is exactly what prevents anonymous clock recovery.**
Fix a target period $N$ and a surviving collection of divisor meters. Each meter reports
an unordered pair of residues of two phases $a,b$. Every compatible pair agrees with
the original modulo $N$ up to one global exchange precisely under both conditions below.
The surviving moduli must span the full period by least common multiple. In addition,
every partition of the surviving meters into sides of periods $u,v$ at which the phases
agree modulo $\gcd(u,v)$ must have a whole side on which they agree. Thus keeping full
period information for a named clock does not by itself protect an unlabelled pair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan describes adversarial changes to indexed symbols. The period
and cut obstructions for unordered meter outputs are proved here. -/
theorem criterion (S : Finset ℕ) (N a b : ℕ) (divide : ∀ i ∈ S, i ∣ N) :
    (∀ x y, same S a b x y → (x≡a [MOD N] ∧ y≡b [MOD N]) ∨ (x≡b [MOD N] ∧ y≡a [MOD N])) ↔
      S.lcm id=N ∧ ∀ A⊆S,let u := A.lcm id; let v := (S\A).lcm id
        a≡b [MOD Nat.gcd u v] → a≡b [MOD u] ∨ a≡b [MOD v] := by
  classical
  constructor
  · intro unique
    have divides : S.lcm id∣N := lcm_dvd divide
    have span : S.lcm id=N := by
      apply Nat.dvd_antisymm divides
      let x := S.lcm id+a
      have move : x≡a [MOD S.lcm id] := Nat.add_modEq_left
      have ok : same S a b x b := fun i hi ↦ Or.inl ⟨move.of_dvd (dvd_lcm hi),Nat.ModEq.refl _⟩
      have flat : x≡a [MOD N] := by
        rcases unique x b ok with h|h
        · exact h.1
        · exact h.1.trans h.2
      have z : S.lcm id≡0 [MOD N] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl a)
        (show S.lcm id+a≡0+a [MOD N] by simpa only [Nat.zero_add] using flat)
      exact Nat.modEq_zero_iff_dvd.mp z
    refine ⟨span,?_⟩; intro A sub u v compat
    let X := Nat.chineseRemainder' compat; let Y := Nat.chineseRemainder' compat.symm
    have consume (i) (hi : i∈S) : (i∣u ∧ i∈A) ∨ (i∣v ∧ i∉A) := by
      by_cases z : i∈A
      · exact Or.inl ⟨dvd_lcm z,z⟩
      · exact Or.inr ⟨dvd_lcm (mem_sdiff.mpr ⟨hi,z⟩),z⟩
    have ok : same S a b X Y := by
      intro i hi; rcases consume i hi with h|h
      · exact Or.inl ⟨X.prop.1.of_dvd h.1,Y.prop.1.of_dvd h.1⟩
      · exact Or.inr ⟨X.prop.2.of_dvd h.1,Y.prop.2.of_dvd h.1⟩
    have un : u∣N := lcm_dvd (fun i hi ↦ divide i (sub hi))
    have vn : v∣N := lcm_dvd (fun i hi ↦ divide i (mem_sdiff.mp hi).1)
    rcases unique X Y ok with h|h
    · exact Or.inr (((h.1.of_dvd vn).symm).trans X.prop.2)
    · exact Or.inl (X.prop.1.symm.trans (h.1.of_dvd un))
  · rintro ⟨span,cuts⟩ x y good
    let A := S.filter (fun i ↦ x≡a [MOD i] ∧ y≡b [MOD i]); let B := S\A
    let u := A.lcm id; let v := B.lcm id
    have right (i) (hi : i∈B) : x≡b [MOD i] ∧ y≡a [MOD i] := by
      rcases mem_sdiff.mp hi with ⟨m,z⟩
      exact (good i m).resolve_left (fun f ↦ z (mem_filter.mpr ⟨m,f⟩))
    have xa : x≡a [MOD u] := fold A (fun i hi ↦ (mem_filter.mp hi).2.1)
    have yb : y≡b [MOD u] := fold A (fun i hi ↦ (mem_filter.mp hi).2.2)
    have xb : x≡b [MOD v] := fold B (fun i hi ↦ (right i hi).1)
    have ya : y≡a [MOD v] := fold B (fun i hi ↦ (right i hi).2)
    have all : Nat.lcm u v=N := by
      change GCDMonoid.lcm (A.lcm id) (B.lcm id)=N
      rw [←lcm_union,show A∪B=S from union_sdiff_of_subset (filter_subset _ _),span]
    rw [←all]
    have eq := (xa.of_dvd (Nat.gcd_dvd_left u v)).symm.trans (xb.of_dvd (Nat.gcd_dvd_right u v))
    rcases cuts A (filter_subset _ _) eq with l|r
    · exact Or.inr ⟨Nat.mod_lcm (xa.trans l) xb,Nat.mod_lcm (yb.trans l.symm) ya⟩
    · exact Or.inl ⟨Nat.mod_lcm xa (xb.trans r.symm),Nat.mod_lcm yb (ya.trans r)⟩

end MathlibExt.InformationTheory.UnpairedResidueCutDecoder
