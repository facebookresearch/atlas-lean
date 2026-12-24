/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Classify equal ideal class numbers with different types at prime quaternion discriminants -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def p (i : Fin 34) : ℕ :=
  ![73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
      173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
    i

private def c (i : Fin 34) : ℕ :=
  (p i - 1 + 3 * (if p i % 4 = 1 then 0 else 2) + 4 * (if p i % 3 = 1 then 0 else 2)) / 12

private def u (i : Fin 34) : ℕ :=
  (if p i % 4 = 3 then MetaMathlibExt.gaussClassNumber (-(p i : ℤ)) else 0) +
    MetaMathlibExt.gaussClassNumber (-4 * (p i : ℤ))

private def t (i : Fin 34) : ℕ :=
  (2 * c i + u i) / 4

private def pairC (i j : Fin 34) : Prop :=
  p i < p j ∧ c i = c j ∧ t i ≠ t j

private def tabCA : Array ℕ :=
  #[6, 7, 8, 8, 8, 9, 9, 10, 9, 10, 11, 12, 12, 12, 13, 13, 13, 14, 15, 15, 16, 15, 17, 16,
    17, 17, 18, 19, 20, 19, 20, 21, 20, 22]

private def tabC (i : Fin 34) : ℕ :=
  tabCA[i.val]!

private def tabTA : Array ℕ :=
  #[4, 6, 7, 7, 5, 8, 7, 8, 6, 7, 8, 11, 8, 9, 10, 10, 8, 8, 13, 11, 13, 10, 15, 9, 11, 13,
    12, 13, 15, 12, 13, 18, 13, 18]

private def tabT (i : Fin 34) : ℕ :=
  tabTA[i.val]!

private def tabUA : Array ℕ :=
  #[4, 10, 12, 12, 4, 14, 10, 12, 6, 8, 10, 20, 8, 12, 14, 14, 6, 4, 22, 14, 20, 10, 26, 4,
    10, 18, 12, 14, 20, 10, 12, 30, 12, 28]

private def tabU (i : Fin 34) : ℕ :=
  tabUA[i.val]!

private def entry (d a b : ℤ) : ℤ × ℤ × ℤ :=
  (a, b, (b ^ 2 - d) / (4 * a))

private def valid (d : ℤ) (z : ℤ × ℤ × ℤ) : Prop :=
  BinaryQuadraticForm.IsGaussReduced z.1 z.2.1 z.2.2 ∧
    discrim z.1 z.2.1 z.2.2 = d ∧ Int.gcd (Int.gcd z.1 z.2.1 : ℤ) z.2.2 = 1

private instance decValid (d : ℤ) (z : ℤ × ℤ × ℤ) : Decidable (valid d z) := by
  unfold valid BinaryQuadraticForm.IsGaussReduced; infer_instance

private def lineC (d a : ℤ) : Finset ℤ :=
  (Finset.Icc (-a) a).filter (fun b ↦ valid d (entry d a b))

private def linesC (d : ℤ) : Finset ℤ :=
  Finset.Icc 1 ((-d).toNat.sqrt : ℤ)

private theorem gaussSum (d : ℤ) : gaussClassNumber d = ∑ a ∈ linesC d, (lineC d a).card := by
  let redD (a b c : ℤ) : Decidable (BinaryQuadraticForm.IsGaussReduced a b c) :=
    MetaMathlibExt.decidableIsGaussReduced a b c
  let lift (a : ℤ) : Finset (ℤ × ℤ × ℤ) := (lineC d a).image (entry d a)
  have shape :
    ((reducedFormsOfDiscriminant d).filter
        (fun q ↦ Int.gcd (Int.gcd q.1 q.2.1 : ℤ) q.2.2 = 1)) =
      (linesC d).biUnion lift := by
    ext z; constructor
    · intro hz; obtain ⟨hz, hg⟩ := Finset.mem_filter.mp hz;
      obtain ⟨hz, hr, hd⟩ := Finset.mem_filter.mp hz
      obtain ⟨a, ha, hz⟩ := Finset.mem_biUnion.mp hz;
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      exact
        Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hr, hd, hg⟩, rfl⟩⟩
    · intro hz; obtain ⟨a, ha, hz⟩ := Finset.mem_biUnion.mp hz;
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hb, hr, hd, hg⟩ := Finset.mem_filter.mp hb
      exact
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, hr, hd⟩,
            hg⟩
  have dis : (↑(linesC d) : Set ℤ).PairwiseDisjoint lift := by
    intro a _ b _ ne; apply Finset.disjoint_left.mpr; intro z za zb
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp za; obtain ⟨y, _, hy⟩ := Finset.mem_image.mp zb;
    exact ne (congrArg Prod.fst hy).symm
  unfold gaussClassNumber; rw [shape, Finset.card_biUnion dis]; apply Finset.sum_congr rfl;
  intro a _
  apply Finset.card_image_of_injOn; intro x _ y _ h;
  exact congrArg (fun v : ℤ × ℤ × ℤ ↦ v.2.1) h

private def formulaC (k : ℕ) : ℕ :=
  (if k % 4 = 3 then gaussClassNumber (-(k : ℤ)) else 0) + gaussClassNumber (-4 * (k : ℤ))

private theorem branch {m n z : ℕ} (h : m % 4 = 3) (y : gaussClassNumber (-(m : ℤ)) = z)
    (x : gaussClassNumber (-4 * (m : ℤ)) = n) : formulaC m = z + n := by
  unfold formulaC
  rw [ite_eq_left h, y, x]

private theorem other {m n : ℕ} (h : m % 4 ≠ 3) (x : gaussClassNumber (-4 * (m : ℤ)) = n) :
    formulaC m = n := by unfold formulaC; rw [ite_eq_right h, x, Nat.zero_add]

private theorem cnt292 : (∑ a ∈ linesC (-292), (lineC (-292) a).card) = 4 := by decide +kernel

private theorem hcl292 : gaussClassNumber (-292) = 4 :=
  (gaussSum (-292)).trans cnt292

private theorem h0 : u 0 = 4 := by
  have ep : p 0 = 73 := by decide
  have eq : u 0 = formulaC 73 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (73 : ℕ) = -292 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl292))

private theorem cnt79 : (∑ a ∈ linesC (-79), (lineC (-79) a).card) = 5 := by decide +kernel

private theorem hcl79 : gaussClassNumber (-79) = 5 :=
  (gaussSum (-79)).trans cnt79

private theorem cnt316 : (∑ a ∈ linesC (-316), (lineC (-316) a).card) = 5 := by decide +kernel

private theorem hcl316 : gaussClassNumber (-316) = 5 :=
  (gaussSum (-316)).trans cnt316

private theorem h1 : u 1 = 10 := by
  have ep : p 1 = 79 := by decide
  have eq : u 1 = formulaC 79 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (79 : ℕ) = -316 := by decide
  exact eq.trans (branch (by decide) hcl79 ((congrArg gaussClassNumber dd).trans hcl316))

private theorem cnt83 : (∑ a ∈ linesC (-83), (lineC (-83) a).card) = 3 := by decide +kernel

private theorem hcl83 : gaussClassNumber (-83) = 3 :=
  (gaussSum (-83)).trans cnt83

private theorem cnt332 : (∑ a ∈ linesC (-332), (lineC (-332) a).card) = 9 := by decide +kernel

private theorem hcl332 : gaussClassNumber (-332) = 9 :=
  (gaussSum (-332)).trans cnt332

private theorem h2 : u 2 = 12 := by
  have ep : p 2 = 83 := by decide
  have eq : u 2 = formulaC 83 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (83 : ℕ) = -332 := by decide
  exact eq.trans (branch (by decide) hcl83 ((congrArg gaussClassNumber dd).trans hcl332))

private theorem cnt356 : (∑ a ∈ linesC (-356), (lineC (-356) a).card) = 12 := by
  decide +kernel

private theorem hcl356 : gaussClassNumber (-356) = 12 :=
  (gaussSum (-356)).trans cnt356

private theorem h3 : u 3 = 12 := by
  have ep : p 3 = 89 := by decide
  have eq : u 3 = formulaC 89 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (89 : ℕ) = -356 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl356))

private theorem cnt388 : (∑ a ∈ linesC (-388), (lineC (-388) a).card) = 4 := by decide +kernel

private theorem hcl388 : gaussClassNumber (-388) = 4 :=
  (gaussSum (-388)).trans cnt388

private theorem h4 : u 4 = 4 := by
  have ep : p 4 = 97 := by decide
  have eq : u 4 = formulaC 97 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (97 : ℕ) = -388 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl388))

private theorem cnt404 : (∑ a ∈ linesC (-404), (lineC (-404) a).card) = 14 := by
  decide +kernel

private theorem hcl404 : gaussClassNumber (-404) = 14 :=
  (gaussSum (-404)).trans cnt404

private theorem h5 : u 5 = 14 := by
  have ep : p 5 = 101 := by decide
  have eq : u 5 = formulaC 101 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (101 : ℕ) = -404 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl404))

private theorem cnt103 : (∑ a ∈ linesC (-103), (lineC (-103) a).card) = 5 := by decide +kernel

private theorem hcl103 : gaussClassNumber (-103) = 5 :=
  (gaussSum (-103)).trans cnt103

private theorem cnt412 : (∑ a ∈ linesC (-412), (lineC (-412) a).card) = 5 := by decide +kernel

private theorem hcl412 : gaussClassNumber (-412) = 5 :=
  (gaussSum (-412)).trans cnt412

private theorem h6 : u 6 = 10 := by
  have ep : p 6 = 103 := by decide
  have eq : u 6 = formulaC 103 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (103 : ℕ) = -412 := by decide
  exact eq.trans (branch (by decide) hcl103 ((congrArg gaussClassNumber dd).trans hcl412))

private theorem cnt107 : (∑ a ∈ linesC (-107), (lineC (-107) a).card) = 3 := by decide +kernel

private theorem hcl107 : gaussClassNumber (-107) = 3 :=
  (gaussSum (-107)).trans cnt107

private theorem cnt428 : (∑ a ∈ linesC (-428), (lineC (-428) a).card) = 9 := by decide +kernel

private theorem hcl428 : gaussClassNumber (-428) = 9 :=
  (gaussSum (-428)).trans cnt428

private theorem h7 : u 7 = 12 := by
  have ep : p 7 = 107 := by decide
  have eq : u 7 = formulaC 107 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (107 : ℕ) = -428 := by decide
  exact eq.trans (branch (by decide) hcl107 ((congrArg gaussClassNumber dd).trans hcl428))

private theorem cnt436 : (∑ a ∈ linesC (-436), (lineC (-436) a).card) = 6 := by decide +kernel

private theorem hcl436 : gaussClassNumber (-436) = 6 :=
  (gaussSum (-436)).trans cnt436

private theorem h8 : u 8 = 6 := by
  have ep : p 8 = 109 := by decide
  have eq : u 8 = formulaC 109 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (109 : ℕ) = -436 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl436))

private theorem cnt452 : (∑ a ∈ linesC (-452), (lineC (-452) a).card) = 8 := by decide +kernel

private theorem hcl452 : gaussClassNumber (-452) = 8 :=
  (gaussSum (-452)).trans cnt452

private theorem h9 : u 9 = 8 := by
  have ep : p 9 = 113 := by decide
  have eq : u 9 = formulaC 113 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (113 : ℕ) = -452 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl452))

private theorem cnt127 : (∑ a ∈ linesC (-127), (lineC (-127) a).card) = 5 := by decide +kernel

private theorem hcl127 : gaussClassNumber (-127) = 5 :=
  (gaussSum (-127)).trans cnt127

private theorem cnt508 : (∑ a ∈ linesC (-508), (lineC (-508) a).card) = 5 := by decide +kernel

private theorem hcl508 : gaussClassNumber (-508) = 5 :=
  (gaussSum (-508)).trans cnt508

private theorem h10 : u 10 = 10 := by
  have ep : p 10 = 127 := by decide
  have eq : u 10 = formulaC 127 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (127 : ℕ) = -508 := by decide
  exact eq.trans (branch (by decide) hcl127 ((congrArg gaussClassNumber dd).trans hcl508))

private theorem cnt131 : (∑ a ∈ linesC (-131), (lineC (-131) a).card) = 5 := by decide +kernel

private theorem hcl131 : gaussClassNumber (-131) = 5 :=
  (gaussSum (-131)).trans cnt131

private theorem cnt524 : (∑ a ∈ linesC (-524), (lineC (-524) a).card) = 15 := by
  decide +kernel

private theorem hcl524 : gaussClassNumber (-524) = 15 :=
  (gaussSum (-524)).trans cnt524

private theorem h11 : u 11 = 20 := by
  have ep : p 11 = 131 := by decide
  have eq : u 11 = formulaC 131 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (131 : ℕ) = -524 := by decide
  exact eq.trans (branch (by decide) hcl131 ((congrArg gaussClassNumber dd).trans hcl524))

private theorem cnt548 : (∑ a ∈ linesC (-548), (lineC (-548) a).card) = 8 := by decide +kernel

private theorem hcl548 : gaussClassNumber (-548) = 8 :=
  (gaussSum (-548)).trans cnt548

private theorem h12 : u 12 = 8 := by
  have ep : p 12 = 137 := by decide
  have eq : u 12 = formulaC 137 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (137 : ℕ) = -548 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl548))

private theorem cnt139 : (∑ a ∈ linesC (-139), (lineC (-139) a).card) = 3 := by decide +kernel

private theorem hcl139 : gaussClassNumber (-139) = 3 :=
  (gaussSum (-139)).trans cnt139

private theorem cnt556 : (∑ a ∈ linesC (-556), (lineC (-556) a).card) = 9 := by decide +kernel

private theorem hcl556 : gaussClassNumber (-556) = 9 :=
  (gaussSum (-556)).trans cnt556

private theorem h13 : u 13 = 12 := by
  have ep : p 13 = 139 := by decide
  have eq : u 13 = formulaC 139 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (139 : ℕ) = -556 := by decide
  exact eq.trans (branch (by decide) hcl139 ((congrArg gaussClassNumber dd).trans hcl556))

private theorem cnt596 : (∑ a ∈ linesC (-596), (lineC (-596) a).card) = 14 := by
  decide +kernel

private theorem hcl596 : gaussClassNumber (-596) = 14 :=
  (gaussSum (-596)).trans cnt596

private theorem h14 : u 14 = 14 := by
  have ep : p 14 = 149 := by decide
  have eq : u 14 = formulaC 149 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (149 : ℕ) = -596 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl596))

private theorem cnt151 : (∑ a ∈ linesC (-151), (lineC (-151) a).card) = 7 := by decide +kernel

private theorem hcl151 : gaussClassNumber (-151) = 7 :=
  (gaussSum (-151)).trans cnt151

private theorem cnt604 : (∑ a ∈ linesC (-604), (lineC (-604) a).card) = 7 := by decide +kernel

private theorem hcl604 : gaussClassNumber (-604) = 7 :=
  (gaussSum (-604)).trans cnt604

private theorem h15 : u 15 = 14 := by
  have ep : p 15 = 151 := by decide
  have eq : u 15 = formulaC 151 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (151 : ℕ) = -604 := by decide
  exact eq.trans (branch (by decide) hcl151 ((congrArg gaussClassNumber dd).trans hcl604))

private theorem cnt628 : (∑ a ∈ linesC (-628), (lineC (-628) a).card) = 6 := by decide +kernel

private theorem hcl628 : gaussClassNumber (-628) = 6 :=
  (gaussSum (-628)).trans cnt628

private theorem h16 : u 16 = 6 := by
  have ep : p 16 = 157 := by decide
  have eq : u 16 = formulaC 157 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (157 : ℕ) = -628 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl628))

private theorem cnt163 : (∑ a ∈ linesC (-163), (lineC (-163) a).card) = 1 := by decide +kernel

private theorem hcl163 : gaussClassNumber (-163) = 1 :=
  (gaussSum (-163)).trans cnt163

private theorem cnt652 : (∑ a ∈ linesC (-652), (lineC (-652) a).card) = 3 := by decide +kernel

private theorem hcl652 : gaussClassNumber (-652) = 3 :=
  (gaussSum (-652)).trans cnt652

private theorem h17 : u 17 = 4 := by
  have ep : p 17 = 163 := by decide
  have eq : u 17 = formulaC 163 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (163 : ℕ) = -652 := by decide
  exact eq.trans (branch (by decide) hcl163 ((congrArg gaussClassNumber dd).trans hcl652))

private theorem cnt167 : (∑ a ∈ linesC (-167), (lineC (-167) a).card) = 11 := by
  decide +kernel

private theorem hcl167 : gaussClassNumber (-167) = 11 :=
  (gaussSum (-167)).trans cnt167

private theorem cnt668 : (∑ a ∈ linesC (-668), (lineC (-668) a).card) = 11 := by
  decide +kernel

private theorem hcl668 : gaussClassNumber (-668) = 11 :=
  (gaussSum (-668)).trans cnt668

private theorem h18 : u 18 = 22 := by
  have ep : p 18 = 167 := by decide
  have eq : u 18 = formulaC 167 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (167 : ℕ) = -668 := by decide
  exact eq.trans (branch (by decide) hcl167 ((congrArg gaussClassNumber dd).trans hcl668))

private theorem cnt692 : (∑ a ∈ linesC (-692), (lineC (-692) a).card) = 14 := by
  decide +kernel

private theorem hcl692 : gaussClassNumber (-692) = 14 :=
  (gaussSum (-692)).trans cnt692

private theorem h19 : u 19 = 14 := by
  have ep : p 19 = 173 := by decide
  have eq : u 19 = formulaC 173 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (173 : ℕ) = -692 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl692))

private theorem cnt179 : (∑ a ∈ linesC (-179), (lineC (-179) a).card) = 5 := by decide +kernel

private theorem hcl179 : gaussClassNumber (-179) = 5 :=
  (gaussSum (-179)).trans cnt179

private theorem cnt716 : (∑ a ∈ linesC (-716), (lineC (-716) a).card) = 15 := by
  decide +kernel

private theorem hcl716 : gaussClassNumber (-716) = 15 :=
  (gaussSum (-716)).trans cnt716

private theorem h20 : u 20 = 20 := by
  have ep : p 20 = 179 := by decide
  have eq : u 20 = formulaC 179 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (179 : ℕ) = -716 := by decide
  exact eq.trans (branch (by decide) hcl179 ((congrArg gaussClassNumber dd).trans hcl716))

private theorem cnt724 : (∑ a ∈ linesC (-724), (lineC (-724) a).card) = 10 := by
  decide +kernel

private theorem hcl724 : gaussClassNumber (-724) = 10 :=
  (gaussSum (-724)).trans cnt724

private theorem h21 : u 21 = 10 := by
  have ep : p 21 = 181 := by decide
  have eq : u 21 = formulaC 181 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (181 : ℕ) = -724 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl724))

private theorem cnt191 : (∑ a ∈ linesC (-191), (lineC (-191) a).card) = 13 := by
  decide +kernel

private theorem hcl191 : gaussClassNumber (-191) = 13 :=
  (gaussSum (-191)).trans cnt191

private theorem cnt764 : (∑ a ∈ linesC (-764), (lineC (-764) a).card) = 13 := by
  decide +kernel

private theorem hcl764 : gaussClassNumber (-764) = 13 :=
  (gaussSum (-764)).trans cnt764

private theorem h22 : u 22 = 26 := by
  have ep : p 22 = 191 := by decide
  have eq : u 22 = formulaC 191 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (191 : ℕ) = -764 := by decide
  exact eq.trans (branch (by decide) hcl191 ((congrArg gaussClassNumber dd).trans hcl764))

private theorem cnt772 : (∑ a ∈ linesC (-772), (lineC (-772) a).card) = 4 := by decide +kernel

private theorem hcl772 : gaussClassNumber (-772) = 4 :=
  (gaussSum (-772)).trans cnt772

private theorem h23 : u 23 = 4 := by
  have ep : p 23 = 193 := by decide
  have eq : u 23 = formulaC 193 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (193 : ℕ) = -772 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl772))

private theorem cnt788 : (∑ a ∈ linesC (-788), (lineC (-788) a).card) = 10 := by
  decide +kernel

private theorem hcl788 : gaussClassNumber (-788) = 10 :=
  (gaussSum (-788)).trans cnt788

private theorem h24 : u 24 = 10 := by
  have ep : p 24 = 197 := by decide
  have eq : u 24 = formulaC 197 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (197 : ℕ) = -788 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl788))

private theorem cnt199 : (∑ a ∈ linesC (-199), (lineC (-199) a).card) = 9 := by decide +kernel

private theorem hcl199 : gaussClassNumber (-199) = 9 :=
  (gaussSum (-199)).trans cnt199

private theorem cnt796 : (∑ a ∈ linesC (-796), (lineC (-796) a).card) = 9 := by decide +kernel

private theorem hcl796 : gaussClassNumber (-796) = 9 :=
  (gaussSum (-796)).trans cnt796

private theorem h25 : u 25 = 18 := by
  have ep : p 25 = 199 := by decide
  have eq : u 25 = formulaC 199 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (199 : ℕ) = -796 := by decide
  exact eq.trans (branch (by decide) hcl199 ((congrArg gaussClassNumber dd).trans hcl796))

private theorem cnt211 : (∑ a ∈ linesC (-211), (lineC (-211) a).card) = 3 := by decide +kernel

private theorem hcl211 : gaussClassNumber (-211) = 3 :=
  (gaussSum (-211)).trans cnt211

private theorem cnt844 : (∑ a ∈ linesC (-844), (lineC (-844) a).card) = 9 := by decide +kernel

private theorem hcl844 : gaussClassNumber (-844) = 9 :=
  (gaussSum (-844)).trans cnt844

private theorem h26 : u 26 = 12 := by
  have ep : p 26 = 211 := by decide
  have eq : u 26 = formulaC 211 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (211 : ℕ) = -844 := by decide
  exact eq.trans (branch (by decide) hcl211 ((congrArg gaussClassNumber dd).trans hcl844))

private theorem cnt223 : (∑ a ∈ linesC (-223), (lineC (-223) a).card) = 7 := by decide +kernel

private theorem hcl223 : gaussClassNumber (-223) = 7 :=
  (gaussSum (-223)).trans cnt223

private theorem cnt892 : (∑ a ∈ linesC (-892), (lineC (-892) a).card) = 7 := by decide +kernel

private theorem hcl892 : gaussClassNumber (-892) = 7 :=
  (gaussSum (-892)).trans cnt892

private theorem h27 : u 27 = 14 := by
  have ep : p 27 = 223 := by decide
  have eq : u 27 = formulaC 223 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (223 : ℕ) = -892 := by decide
  exact eq.trans (branch (by decide) hcl223 ((congrArg gaussClassNumber dd).trans hcl892))

private theorem cnt227 : (∑ a ∈ linesC (-227), (lineC (-227) a).card) = 5 := by decide +kernel

private theorem hcl227 : gaussClassNumber (-227) = 5 :=
  (gaussSum (-227)).trans cnt227

private theorem cnt908 : (∑ a ∈ linesC (-908), (lineC (-908) a).card) = 15 := by
  decide +kernel

private theorem hcl908 : gaussClassNumber (-908) = 15 :=
  (gaussSum (-908)).trans cnt908

private theorem h28 : u 28 = 20 := by
  have ep : p 28 = 227 := by decide
  have eq : u 28 = formulaC 227 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (227 : ℕ) = -908 := by decide
  exact eq.trans (branch (by decide) hcl227 ((congrArg gaussClassNumber dd).trans hcl908))

private theorem cnt916 : (∑ a ∈ linesC (-916), (lineC (-916) a).card) = 10 := by
  decide +kernel

private theorem hcl916 : gaussClassNumber (-916) = 10 :=
  (gaussSum (-916)).trans cnt916

private theorem h29 : u 29 = 10 := by
  have ep : p 29 = 229 := by decide
  have eq : u 29 = formulaC 229 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (229 : ℕ) = -916 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl916))

private theorem cnt932 : (∑ a ∈ linesC (-932), (lineC (-932) a).card) = 12 := by
  decide +kernel

private theorem hcl932 : gaussClassNumber (-932) = 12 :=
  (gaussSum (-932)).trans cnt932

private theorem h30 : u 30 = 12 := by
  have ep : p 30 = 233 := by decide
  have eq : u 30 = formulaC 233 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (233 : ℕ) = -932 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl932))

private theorem cnt239 : (∑ a ∈ linesC (-239), (lineC (-239) a).card) = 15 := by
  decide +kernel

private theorem hcl239 : gaussClassNumber (-239) = 15 :=
  (gaussSum (-239)).trans cnt239

private theorem cnt956 : (∑ a ∈ linesC (-956), (lineC (-956) a).card) = 15 := by
  decide +kernel

private theorem hcl956 : gaussClassNumber (-956) = 15 :=
  (gaussSum (-956)).trans cnt956

private theorem h31 : u 31 = 30 := by
  have ep : p 31 = 239 := by decide
  have eq : u 31 = formulaC 239 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (239 : ℕ) = -956 := by decide
  exact eq.trans (branch (by decide) hcl239 ((congrArg gaussClassNumber dd).trans hcl956))

private theorem cnt964 : (∑ a ∈ linesC (-964), (lineC (-964) a).card) = 12 := by
  decide +kernel

private theorem hcl964 : gaussClassNumber (-964) = 12 :=
  (gaussSum (-964)).trans cnt964

private theorem h32 : u 32 = 12 := by
  have ep : p 32 = 241 := by decide
  have eq : u 32 = formulaC 241 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (241 : ℕ) = -964 := by decide
  exact eq.trans (other (by decide) ((congrArg gaussClassNumber dd).trans hcl964))

private theorem cnt251 : (∑ a ∈ linesC (-251), (lineC (-251) a).card) = 7 := by decide +kernel

private theorem hcl251 : gaussClassNumber (-251) = 7 :=
  (gaussSum (-251)).trans cnt251

private theorem cnt1004 : (∑ a ∈ linesC (-1004), (lineC (-1004) a).card) = 21 := by
  decide +kernel

private theorem hcl1004 : gaussClassNumber (-1004) = 21 :=
  (gaussSum (-1004)).trans cnt1004

private theorem h33 : u 33 = 28 := by
  have ep : p 33 = 251 := by decide
  have eq : u 33 = formulaC 251 := congrArg formulaC ep
  have dd : (-4 : ℤ) * (251 : ℕ) = -1004 := by decide
  exact eq.trans (branch (by decide) hcl251 ((congrArg gaussClassNumber dd).trans hcl1004))

private theorem uEq (i : Fin 34) : u i = tabU i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31
  · exact h32
  · exact h33

private theorem cEq : ∀ i : Fin 34, c i = tabC i := by decide +kernel

private theorem tEq (i : Fin 34) : t i = tabT i := by
  unfold t; rw [uEq]
  exact (by decide +kernel : ∀ i : Fin 34, (2 * c i + tabU i) / 4 = tabT i) i

private def pairT (i j : Fin 34) : Bool :=
  decide (p i < p j ∧ tabC i = tabC j ∧ tabT i ≠ tabT j)

private theorem pairEq (i j : Fin 34) : pairC i j ↔ pairT i j = true := by
  simp only [pairC, pairT, decide_eq_true_eq, cEq, tEq]

private def pairB (i j : Fin 34) : Prop :=
  p i < p j ∧ tabC i = tabC j ∧ tabT i ≠ tabT j

private instance pairBDec (i j : Fin 34) : Decidable (pairB i j) := by
  unfold pairB
  infer_instance

private theorem allFast :
    (∀ i : Fin 34, 4 * tabT i = 2 * tabC i + tabU i) ∧
      (((Finset.univ : Finset (Fin 34 × Fin 34)).filter
              (fun z ↦
                decide (p z.1 < p z.2 ∧ tabC z.1 = tabC z.2 ∧ tabT z.1 ≠ tabT z.2) =
                  true)).card =
          21) ∧
        (∀ i j : Fin 34,
            pairB i j →
              Nat.dist (tabT i) (tabT j) ≤ 4 ∧
                (Nat.dist (tabT i) (tabT j) = 4 ↔
                  (p i = 179 ∧ p j = 193) ∨ (p i = 191 ∧ p j = 197))) ∧
          (∀ i : Fin 34,
              2 * tabT i - tabC i ≤ 15 ∧
                (2 * tabT i - tabC i = 15 ↔ p i = 239) ∧
                  tabC i - tabT i ≤ 7 ∧
                    (tabC i - tabT i = 7 ↔ p i ∈ ([193, 229, 233, 241] : List ℕ)) ∧
                      (2 * (2 * tabT i - tabC i) = tabC i ↔ p i = 139 ∨ p i = 227)) ∧
            (∀ i : Fin 34, p i = 179 → tabC i = 16 ∧ tabT i = 13) ∧
              (∀ i : Fin 34, p i = 193 → tabC i = 16 ∧ tabT i = 9) ∧
                (∀ i : Fin 34, p i = 191 → tabC i = 17 ∧ tabT i = 15) ∧
                  (∀ i : Fin 34, p i = 197 → tabC i = 17 ∧ tabT i = 11) :=
  by decide +kernel

private theorem actual :
    (∀ i : Fin 34, 4 * t i = 2 * c i + u i) ∧
      (((Finset.univ : Finset (Fin 34 × Fin 34)).filter
              (fun z ↦ decide (p z.1 < p z.2 ∧ c z.1 = c z.2 ∧ t z.1 ≠ t z.2) = true)).card =
          21) ∧
        (∀ i j : Fin 34,
            pairC i j →
              Nat.dist (t i) (t j) ≤ 4 ∧
                (Nat.dist (t i) (t j) = 4 ↔
                  (p i = 179 ∧ p j = 193) ∨ (p i = 191 ∧ p j = 197))) ∧
          (∀ i : Fin 34,
              2 * t i - c i ≤ 15 ∧
                (2 * t i - c i = 15 ↔ p i = 239) ∧
                  c i - t i ≤ 7 ∧
                    (c i - t i = 7 ↔ p i ∈ ([193, 229, 233, 241] : List ℕ)) ∧
                      (2 * (2 * t i - c i) = c i ↔ p i = 139 ∨ p i = 227)) ∧
            (∀ i : Fin 34, p i = 179 → c i = 16 ∧ t i = 13) ∧
              (∀ i : Fin 34, p i = 193 → c i = 16 ∧ t i = 9) ∧
                (∀ i : Fin 34, p i = 191 → c i = 17 ∧ t i = 15) ∧
                  (∀ i : Fin 34, p i = 197 → c i = 17 ∧ t i = 11) := by
  have e : pairC = pairB := by funext i j; apply propext; simp only [pairC, pairB, tEq, cEq]
  rw [show c = tabC from funext cEq, show t = tabT from funext tEq,
    show u = tabU from funext uEq, e];
  exact allFast

/-- **Classify equal ideal class numbers with different types at prime quaternion discriminants**

For a prime $73\le p\le251$, let $c$ be the Eichler class number of a definite maximal order
of discriminant $p$ as given by the class-number formula. Let $t$ be the type number given by
Deuring's formula $4t=2c+h(-4p)+[h(-p)]$, where the bracket is zero unless $p\equiv3\bmod4$,
and $h$ counts primitive reduced forms. The arithmetic assertions evaluate these two formulas.

Among the 34 primes there are 21 pairs with equal $c$ but unequal $t$. The largest difference
in $t$ is four, at $(179,193)$ with $c=16$ and types $13,9$, and at $(191,197)$ with $c=17$
and types $15,11$. The greatest $2t-c$ is 15, attained only at 239; the greatest $c-t$ is
seven, attained exactly at $193,229,233,241$. Only at 139 and 227 is $2(2t-c)=c$.

Source: John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf#page=571)
author edition v1.0.7u (5 August 2026), Proposition 30.9.2, pp. 551–552, and Theorem 30.1.5,
p. 531. The equal-class-number pairs, thresholds and extremizers are derived here. -/
public theorem
  equal_ideal_class_numbers_with_different_types_at_prime_quaternion_discriminants :
    let p (i : Fin 34) : ℕ :=
      ![73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
          167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]
        i
    let c (i : Fin 34) : ℕ :=
      (p i - 1 + 3 * (if p i % 4 = 1 then 0 else 2) + 4 * (if p i % 3 = 1 then 0 else 2)) / 12
    let u (i : Fin 34) : ℕ :=
      (if p i % 4 = 3 then MetaMathlibExt.gaussClassNumber (-(p i : ℤ)) else 0) +
        MetaMathlibExt.gaussClassNumber (-4 * (p i : ℤ))
    let t (i : Fin 34) : ℕ := (2 * c i + u i) / 4
    let pairC (i j : Fin 34) : Prop := p i < p j ∧ c i = c j ∧ t i ≠ t j
    (Finset.univ.image p = (Finset.Icc 73 251).filter Nat.Prime) ∧
      (∀ i : Fin 34, 4 * t i = 2 * c i + u i) ∧
        (((Finset.univ : Finset (Fin 34 × Fin 34)).filter
                (fun z ↦
                  decide (p z.1 < p z.2 ∧ c z.1 = c z.2 ∧ t z.1 ≠ t z.2) = true)).card =
            21) ∧
          (∀ i j : Fin 34,
              pairC i j →
                Nat.dist (t i) (t j) ≤ 4 ∧
                  (Nat.dist (t i) (t j) = 4 ↔
                    (p i = 179 ∧ p j = 193) ∨ (p i = 191 ∧ p j = 197))) ∧
            (∀ i : Fin 34,
                2 * t i - c i ≤ 15 ∧
                  (2 * t i - c i = 15 ↔ p i = 239) ∧
                    c i - t i ≤ 7 ∧
                      (c i - t i = 7 ↔ p i ∈ ([193, 229, 233, 241] : List ℕ)) ∧
                        (2 * (2 * t i - c i) = c i ↔ p i = 139 ∨ p i = 227)) ∧
              (∀ i : Fin 34, p i = 179 → c i = 16 ∧ t i = 13) ∧
                (∀ i : Fin 34, p i = 193 → c i = 16 ∧ t i = 9) ∧
                  (∀ i : Fin 34, p i = 191 → c i = 17 ∧ t i = 15) ∧
                    (∀ i : Fin 34, p i = 197 → c i = 17 ∧ t i = 11) := by
  intro p c u t pairC
  exact ⟨by decide +kernel, actual⟩

end MetaMathlibExt
