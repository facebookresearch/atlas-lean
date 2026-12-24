/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MurtyLengthMoments
/-- **Nonincreasing lists of bounded positive parts.** `legal b w` says that the list `w` is
nonincreasing, that its entries are positive and that its first entry is at most `b`; so every
entry of `w` is positive and at most `b`. The empty list satisfies `legal b` for every `b`. -/
public def legal : ℕ → List ℕ → Prop
  | _,[] => True
  | b,a::w => 0<a ∧ a≤b ∧ legal a w
/-- **Partitions with bounded parts.** `parts b n` lists the partitions of `n` into parts at
most `b`, each written as a nonincreasing list. It is computed by recursion on `b`: the lists
for parts at most `b - 1`, followed, when `b ≤ n`, by the lists for `n - b` with parts at most
`b`, each with `b` put in front. The first clause of the main theorem proves that `parts b n`
has no duplicates and contains exactly the lists `w` with sum `n` and `legal b w`. -/
@[expose] public def parts : ℕ → ℕ → List (List ℕ)
  | 0,n => if n=0 then [[]] else []
  | b+1,n => parts b n ++ if b+1≤n then (parts (b+1) (n-(b+1))).map (List.cons (b+1)) else []
termination_by b n => b+n
private lemma weaken {b : ℕ} {w : List ℕ} (h : legal b w) : legal (b+1) w := by
  cases w with
  | nil => trivial
  | cons a w => exact ⟨h.1,by have := h.2.1; omega,h.2.2⟩
private lemma enumerate (b n : ℕ) : (∀ w, w∈parts b n ↔ w.sum=n ∧ legal b w) ∧
    (parts b n).Nodup := by
  induction b,n using parts.induct with
  | case1 =>
    rw [parts,ite_eq_left rfl]; refine ⟨?_,by simp⟩; intro w; cases w with
    | nil => simp [legal]
    | cons a w => simp [legal]; omega
  | case2 n hz =>
    rw [parts,ite_eq_right hz]; refine ⟨?_,by simp⟩; intro w; cases w with
    | nil => simp [legal,Ne.symm hz]
    | cons a w => simp [legal]; omega
  | case3 b n left right =>
    by_cases hn:b+1≤n
    · rw [parts,ite_eq_left hn]; constructor
      · intro w; rw [List.mem_append,List.mem_map,left.1]; constructor
        · rintro (⟨sm,ok⟩|⟨t,ht,rfl⟩)
          · exact ⟨sm,weaken ok⟩
          · have e:=((right hn).1 t).mp ht; simp only [List.sum_cons]
            exact ⟨by omega,by exact ⟨by omega,le_rfl,e.2⟩⟩
        · rintro ⟨sm,ok⟩; cases w with
          | nil => exact Or.inl ⟨sm,trivial⟩
          | cons a w =>
            change 0<a ∧ a≤b+1 ∧ legal a w at ok
            by_cases e:a=b+1
            · subst a; right; refine ⟨w,((right hn).1 w).mpr ⟨?_,ok.2.2⟩,rfl⟩
              simp only [List.sum_cons] at sm; omega
            · exact Or.inl ⟨sm,by exact ⟨ok.1,by omega,ok.2.2⟩⟩
      · rw [List.nodup_append]
        refine ⟨left.2,(List.nodup_map_iff List.cons_injective).mpr (right hn).2,?_⟩
        intro w hw y hh eq; subst y; obtain ⟨t,_,rfl⟩:=List.mem_map.mp hh
        have v:=((left.1 _).mp hw).2; exact (Nat.not_succ_le_self b) v.2.1
    · rw [parts,ite_eq_right hn,List.append_nil]; refine ⟨?_,left.2⟩; intro w; rw [left.1]
      constructor
      · exact fun h => ⟨h.1,weaken h.2⟩
      · rintro ⟨sm,ok⟩; cases w with
        | nil => exact ⟨sm,trivial⟩
        | cons a w =>
          change 0<a ∧ a≤b+1 ∧ legal a w at ok
          have le : a≤b := by simp only [List.sum_cons] at sm; omega
          exact ⟨sm,by exact ⟨ok.1,le,ok.2.2⟩⟩
private abbrev R := ZMod 4
private def residue (w : List ℕ) : R := w.length
private def cnt (L : List (List ℕ)) (r : R) := L.countP (fun w => residue w=r)
private lemma countMap (L : List (List ℕ)) (a : ℕ) (r : R) : cnt (L.map (List.cons a)) r=cnt
    L (r-1) := by
  unfold cnt; rw [List.countP_map]; apply List.countP_congr; intro w _
  change decide (residue (a::w)=r)=true ↔ decide (residue w=r-1)=true
  rw [decide_eq_true_eq,decide_eq_true_eq,eq_sub_iff_add_eq]
  change ((w.length+1:ℕ):R)=r ↔ (w.length:R)+1=r; rw [Nat.cast_add_one]
private def odd (n : ℕ) := decide (n%2=1)
private lemma oddAdd (u v : ℕ) : odd (u+v)=(odd u ^^ odd v) := by
  unfold odd; by_cases h:u%2=1 <;> by_cases e:v%2=1 <;> simp [h,e] <;> omega
private abbrev V := BitVec 581
private abbrev Four := V × V × V × V
private def c0at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x2808f5d3678ef6ff54d00bd83e10f633fedd0fd67825c70b <<< 384) +
  (0x11 <<< 576)
private def c0at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x51ffa9f7f71374f16c5f6acbed16f63e3195fa9065956b12 <<< 384) +
  (0x18 <<< 576)
private def c0at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x7368d8abf33c9a6e1464a6e3bff05eda9685774112828d31 <<< 384) +
  (0x2 <<< 576)
private def c0at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xfb7e4c83b0603cf435b569a5c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0xe <<< 576)
private def checkpoint0 : Four := (c0at0,c0at1,c0at2,c0at3)
private def c1at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x6108f5d3678ef6ff54d00bd83e10f633fedd0fd67825c70b <<< 384) +
  (0xd <<< 576)
private def c1at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x1c1fa9f7f71374f16c5f6acbed16f63e3195fa9065956b12 <<< 384) +
  (0x16 <<< 576)
private def c1at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xc228d8abf33c9a6e1464a6e3bff05eda9685774112828d31 <<< 384)
private def c1at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xbbfe4c83b0603cf435b569a5c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0x1b <<< 576)
private def checkpoint1 : Four := (c1at0,c1at1,c1at2,c1at3)
private def c2at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x52d4bcd3678ef6ff54d00bd83e10f633fedd0fd67825c70b <<< 384) +
  (0x12 <<< 576)
private def c2at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0xb5f1e417f71374f16c5f6acbed16f63e3195fa9065956b12 <<< 384) +
  (0x17 <<< 576)
private def c2at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xce6a69ebf33c9a6e1464a6e3bff05eda9685774112828d31 <<< 384) +
  (0x14 <<< 576)
private def c2at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xc90b0c03b0603cf435b569a5c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0x8 <<< 576)
private def checkpoint2 : Four := (c2at0,c2at1,c2at2,c2at3)
private def c3at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x9b0b8f0f2e8ef6ff54d00bd83e10f633fedd0fd67825c70b <<< 384) +
  (0xf <<< 576)
private def c3at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0xd1f04df9baf374f16c5f6acbed16f63e3195fa9065956b12 <<< 384) +
  (0x1b <<< 576)
private def c3at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x487e65a9427c9a6e1464a6e3bff05eda9685774112828d31 <<< 384) +
  (0x18 <<< 576)
private def c3at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x39b87ef6f0e03cf435b569a5c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0x17 <<< 576)
private def checkpoint3 : Four := (c3at0,c3at1,c3at2,c3at3)
private def c4at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xe0b646d01d52bfff54d00bd83e10f633fedd0fd67825c70b <<< 384) +
  (0x8 <<< 576)
private def c4at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0xbcdc29f8131d39116c5f6acbed16f63e3195fa9065956b12 <<< 384) +
  (0x3 <<< 576)
private def c4at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x1cf2e3bd4e3e2b2e1464a6e3bff05eda9685774112828d31 <<< 384) +
  (0xa <<< 576)
private def c4at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xaba78e4582157c7435b569a5c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0x16 <<< 576)
private def checkpoint4 : Four := (c4at0,c4at1,c4at2,c4at3)
private def c5at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x75513d6dd48d8c231dd00bd83e10f633fedd0fd67825c70b <<< 384) +
  (0x1b <<< 576)
private def c5at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x9e444d4771c90ff21bf6acbed16f63e3195fa9065956b12 <<< 384) +
  (0x1a <<< 576)
private def c5at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x9c20b731c82a276ca524a6e3bff05eda9685774112828d31 <<< 384) +
  (0x1d <<< 576)
private def c5at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xc3861c5a72a60e81753569a5c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0x4 <<< 576)
private def checkpoint5 : Four := (c5at0,c5at1,c5at2,c5at3)
private def c6at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xcaa2a88aaf3045fc2e0c42d83e10f633fedd0fd67825c70b <<< 384) +
  (0x14 <<< 576)
private def c6at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x1efdf1ec1a30f4fe8851272bed16f63e3195fa9065956b12 <<< 384) +
  (0x9 <<< 576)
private def c6at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x8db737e39ca6a178a96617a3bff05eda9685774112828d31 <<< 384) +
  (0x2 <<< 576)
private def c6at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x4b4747be0b9fe3207c02925c1aba4bf14bab4b10ffcfc4a <<< 384) +
  (0x8 <<< 576)
private def checkpoint6 : Four := (c6at0,c6at1,c6at2,c6at3)
private def c7at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xeeed17793ad73e41e7d371047710f633fedd0fd67825c70b <<< 384) +
  (0xa <<< 576)
private def c7at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x510ee6f5af0899d2ec508ec5a0f6f63e3195fa9065956b12 <<< 384) +
  (0x1e <<< 576)
private def c7at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x180826741c74f5f42f721be10eb05eda9685774112828d31 <<< 384) +
  (0xf <<< 576)
private def c7at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x8ef8b34988986c2df7735bd0812ba4bf14bab4b10ffcfc4a <<< 384) +
  (0xe <<< 576)
private def checkpoint7 : Four := (c7at0,c7at1,c7at2,c7at3)
private def c8at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xc83333368524aba69c6eb8db44ccbf33fedd0fd67825c70b <<< 384) +
  (0x1e <<< 576)
private def c8at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x29b9a906b8112cea817ceac40918bbde3195fa9065956b12 <<< 384) +
  (0x12 <<< 576)
private def c8at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xeda5b3cb0de375267bfe9df502f2ef9a9685774112828d31 <<< 384) +
  (0x1a <<< 576)
private def c8at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xcabe39054faa040c656cab63f3dee43f14bab4b10ffcfc4a <<< 384) +
  (0x1c <<< 576)
private def checkpoint8 : Four := (c8at0,c8at1,c8at2,c8at3)
private def c9at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x854715e8a16b14550989c3668d138cefb7dd0fd67825c70b <<< 384) +
  (0x12 <<< 576)
private def c9at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x4575d1b1f7e23bf3344487e86d1912307c75fa9065956b12 <<< 384) +
  (0x1f <<< 576)
private def c9at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xad504666985c64b1fb2cc97984e6e3d827c5774112828d31 <<< 384) +
  (0x7 <<< 576)
private def c9at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x1a8c7d43c5e6c33e0d4d397c036d96ca543ab4b10ffcfc4a <<< 384) +
  (0x1 <<< 576)
private def checkpoint9 : Four := (c9at0,c9at1,c9at2,c9at3)
private def c10at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xad4b589c87b5301ab67a5681f6ae4530840146d67825c70b <<< 384) +
  (0x1c <<< 576)
private def c10at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x6c58bd7d8f557400235d32d000357631d59bb77065956b12 <<< 384) +
  (0xf <<< 576)
private def c10at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xb5ad06936df1f10eeabb49abd06a65cc2b87c60112828d31 <<< 384) +
  (0x1f <<< 576)
private def c10at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x9cf1ad7181a04972ca7f515d9172667926cff4310ffcfc4a <<< 384) +
  (0x4 <<< 576)
private def checkpoint10 : Four := (c10at0,c10at1,c10at2,c10at3)
private def c11at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xa8c57090cac116c49235e97263493e8d4dde750a3125c70b <<< 384) +
  (0x9 <<< 576)
private def c11at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x7d489450e3990cb76cae25c9b50d1b1db19a1e9e28756b12 <<< 384) +
  (0x9 <<< 576)
private def c11at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x71f51e6e2d0404a37f04583c50b83140ad93ca43a3c28d31 <<< 384) +
  (0xb <<< 576)
private def c11at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x8fd42b0c51920d344033966ff953f466d67c86c44f7cfc4a <<< 384) +
  (0x13 <<< 576)
private def checkpoint11 : Four := (c11at0,c11at1,c11at2,c11at3)
private def c12at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xeaa25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xafd0751ee2cd5bb0b4ebcd3ddcbaab6a3663bcd502f98e0b <<< 384) +
  (0x5 <<< 576)
private def c12at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd24b2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0xf66e8540cab4607b14196a3aa214ae25dcb67a9f819b26f2 <<< 384) +
  (0x1e <<< 576)
private def c12at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4ec5e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x5d61da3635f944568aa9cd83412fb192f91f4c57af803c71 <<< 384) +
  (0x8 <<< 576)
private def c12at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x110f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xbe833829d7efdd0604751c233e619c47446376773d89bcca <<< 384) +
  (0xc <<< 576)
private def checkpoint12 : Four := (c12at0,c12at1,c12at2,c12at3)
private def c13at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xa3a25801d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x1ddc720be74373bcf99febe3f8f51499a384c768cb26bdd7 <<< 384) +
  (0x6 <<< 576)
private def c13at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x9fab2082284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0xf2b90e66dba4495678d5128dede7b93c698e17b3e59a8f1c <<< 384) +
  (0x15 <<< 576)
private def c13at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0xff85e841657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xce22f6a2f1a15cabca5c382ed490a00579cd18db29943033 <<< 384) +
  (0x17 <<< 576)
private def c13at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x518f5feebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x61fc097ec4ca5b7bd4475865b42d5b752c42e468cd3ace3f <<< 384) +
  (0x1f <<< 576)
private def checkpoint13 : Four := (c13at0,c13at1,c13at2,c13at3)
private def c14at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x907e1101d57fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0x81dfc007e0567632d193a697de2b30d61c77528fb09b7408 <<< 384) +
  (0x17 <<< 576)
private def c14at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x36456d62284a3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x58f20ab15082584651f87e419550f6cf7e97a28b88b6eb1d <<< 384) +
  (0x1d <<< 576)
private def c14at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0xf3c75901657a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xd8dd65e1dd3598f3d2a178db213d35ba685a98097d18b627 <<< 384) +
  (0x12 <<< 576)
private def c14at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x237a1f6ebecbac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x994fd601f59d485e523a8857f06bd139eb708c495f253e8c <<< 384) +
  (0x8 <<< 576)
private def checkpoint14 : Four := (c14at0,c14at1,c14at2,c14at3)
private def c15at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x59a122dd9c7fa049524a24cd35c157319172661478d8b72e <<< 192) +
  (0xf7ae5c04525a7127d41d8e9b935f16083838ed7c257c0fb5 <<< 384) +
  (0x19 <<< 576)
private def c15at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x5244c48c65aa3a64142f8646383815935a3370488fe6f63e <<< 192) +
  (0x107aa0fa5455d36040e8576cf99c8e783164b5923d8e8631 <<< 384) +
  (0x1c <<< 576)
private def c15at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x75d35543d43a8ad427afb7f0174296f95c09327d5532957c <<< 192) +
  (0x8b98731e4e76b46716f9602661c8c017fde5899efdcae2ab <<< 384) +
  (0x7 <<< 576)
private def c15at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0xd3c96d9bfe4bac8a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x3e182eb22ae27909411f0e2a2059957f613c4b7b3704ac93 <<< 384) +
  (0x13 <<< 576)
private def checkpoint15 : Four := (c15at0,c15at1,c15at2,c15at3)
private def c16at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x221ceb02afa3e949524a24cd35c157319172661478d8b72e <<< 192) +
  (0x31602a75ce59c32bd3088b15bb535b7c1ee6c9339a8f9a52 <<< 384) +
  (0x6 <<< 576)
private def c16at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x3f68a08dcc447784142f8646383815935a3370488fe6f63e <<< 192) +
  (0xb43be872fe1ed7b7cbce467cd0b1e2b449d3fa612a973309 <<< 384) +
  (0x9 <<< 576)
private def c16at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x215fd357d8783b9427afb7f0174296f95c09327d5532957c <<< 192) +
  (0xb14d205b588927243a6da47e793580e208481c21ec5d6279 <<< 384) +
  (0x4 <<< 576)
private def c16at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x41d69d288cbeec0a727f7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x846389e5d251a67670481d0fa624454d257ac137f036c4b2 <<< 384) +
  (0x17 <<< 576)
private def checkpoint16 : Four := (c16at0,c16at1,c16at2,c16at3)
private def c17at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xb7fb90bf667cda951b4a24cd35c157319172661478d8b72e <<< 192) +
  (0x221fecbbb8285f2861048c00bedd73705392efedbec025a1 <<< 384) +
  (0x3 <<< 576)
private def c17at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x8a50cda1a845de6a59cf8646383815935a3370488fe6f63e <<< 192) +
  (0xf3ee4c33b6967dfccf19cd5ac1a1cb99251f82d665642410 <<< 384) +
  (0x1 <<< 576)
private def c17at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0xa18d87db5e6c37d696efb7f0174296f95c09327d5532957c <<< 192) +
  (0x1d4e1a8e0bcc31dba92e88eabd6d981f48bde98c79e273ee <<< 384) +
  (0x1c <<< 576)
private def c17at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x29f70f377c0d9eff32ff7c19e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0x4e67339e75065ec5af372c58b501c330f54885717a7a0380 <<< 384) +
  (0x1f <<< 576)
private def checkpoint17 : Four := (c17at0,c17at1,c17at2,c17at3)
private def c18at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x80805581dc1134a28966dcd35c157319172661478d8b72e <<< 192) +
  (0xd7faffc47ee62959fd073e0cb9c876fe7b9ea299981e01ee <<< 384) +
  (0x1a <<< 576)
private def c18at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x9d497899c569ba6bf021cba6383815935a3370488fe6f63e <<< 192) +
  (0x39e60be612d735746552c98d4a87da890c32ee1a1dd36be3 <<< 384) +
  (0x1a <<< 576)
private def c18at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0xb01a07090ae0b1c29aad06b0174296f95c09327d5532957c <<< 192) +
  (0x7196b68d3119629ebfd11ba991f95c475040a9798c4fe651 <<< 384) +
  (0x1f <<< 576)
private def c18at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0xeec56716ee126e4c400a3c99e000b0f1c95dcb075fd3caf3 <<< 192) +
  (0xa34ff99acf7df9925784f3278456d015733555433e3c89cc <<< 384) +
  (0x10 <<< 576)
private def checkpoint18 : Four := (c18at0,c18at1,c18at2,c18at3)
private def c19at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x2c47baab882668f7e1495e117cc157319172661478d8b72e <<< 192) +
  (0x8559aa216d99ef978b76a20f0bc471eb7e108a95d56a2730 <<< 384) +
  (0x17 <<< 576)
private def c19at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xd2ba6f807051d7479420624875d815935a3370488fe6f63e <<< 192) +
  (0x573281ee550291352dda63c64e5051af1d22c737711f1354 <<< 384) +
  (0x17 <<< 576)
private def c19at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x25a5169e8a32e54e1cb90af2a60296f95c09327d5532957c <<< 192) +
  (0xcbfac2559d1a584bec940d5602ba70d39418b184ccba13fc <<< 384)
private def c19at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x6489a0248633fc53b0b94e6ca080b0f1c95dcb075fd3caf3 <<< 192) +
  (0x115c04b2057943e9f0d30b945b29e1426010d33eee0ecd8a <<< 384) +
  (0x15 <<< 576)
private def checkpoint19 : Four := (c19at0,c19at1,c19at2,c19at3)
private def c20at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xa999ee437d5fd109af497ce4f1d1e319172661478d8b72e <<< 192) +
  (0x1cb704bb4bc65ce84db8d47e97c7c3e779058f1bfd666a44 <<< 384) +
  (0xf <<< 576)
private def c20at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xaa0d20736748627ff90c0649dc3658735a3370488fe6f63e <<< 192) +
  (0x9f4ab406eea596e0899b2b4ee41b55789604d62758327f98 <<< 384) +
  (0x1b <<< 576)
private def c20at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0xd00883219ba5659c48358ce6aa4027b95c09327d5532957c <<< 192) +
  (0xb2a760240eedec48d6415e131445e390b88c75dcd4475309 <<< 384) +
  (0x11 <<< 576)
private def c20at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x20cf2a684101947222a6bedfd275f071c95dcb075fd3caf3 <<< 192) +
  (0x9caf72f4578d99ed4aa8acc3a39a3e3d5147c01b68731db8 <<< 384) +
  (0x15 <<< 576)
private def checkpoint20 : Four := (c20at0,c20at1,c20at2,c20at3)
private def c21at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x47edb83a139a42e30f13ec7386c22dedd872661478d8b72e <<< 192) +
  (0x684e6972177f868e8d7db2b0e1b65fe4cb09880ef8e84248 <<< 384) +
  (0x11 <<< 576)
private def c21at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xc6c158c428bb75664c346b65b837f19d17d370488fe6f63e <<< 192) +
  (0xde6280d189f8767bbfe1cf0fac93ff3392d35d01492256b5 <<< 384) +
  (0x6 <<< 576)
private def c21at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x90fd768c0e1a740bc8e7d86a2c542bfbed49327d5532957c <<< 192) +
  (0x7738a5c9f61e67a2856d7cc64700f56f2bcf5948101f4bf4 <<< 384) +
  (0x10 <<< 576)
private def c21at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0xf0fd6e2ecb4d53404a872cc022c6828489ddcb075fd3caf3 <<< 192) +
  (0x436525d6d11d0f4c3f7006b804cdc68e8e38f14c7b569bc5 <<< 384) +
  (0x18 <<< 576)
private def checkpoint21 : Four := (c21at0,c21at1,c21at2,c21at3)
private def c22at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x6fe1f54e354466acb0e07994fd7fe432ebae2f1478d8b72e <<< 192) +
  (0xd0dd656592572e10a5388e4cf4c28995570a3a02fffd47c6 <<< 384) +
  (0xa <<< 576)
private def c22at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xefec3408500c3a955b2dde5dd51b959cbe3d3da88fe6f63e <<< 192) +
  (0xc836895cb8abed890dcfa249797df7bb389859d6c20447a5 <<< 384) +
  (0x9 <<< 576)
private def c22at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x88003679fbb7e1b4d97058b878d8adefe10b833d5532957c <<< 192) +
  (0x242a10c54fbd23e1540537f782fabe2a3d30ca0b3c8b8fac <<< 384) +
  (0x12 <<< 576)
private def c22at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x7680be1c8f0bd90c8db544e1b0d97237fb288b875fd3caf3 <<< 192) +
  (0xbbf617a66d55530d5907b735016a71d9768b2e334a0188e0 <<< 384) +
  (0x1 <<< 576)
private def checkpoint22 : Four := (c22at0,c22at1,c22at2,c22at3)
private def c23at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x6a6fdd427830407294afc66768989f8f22711cc831d8b72e <<< 192) +
  (0x1c770ed6a74dd3d6e547522e3a1d60d8f2c106014df140d3 <<< 384) +
  (0x10 <<< 576)
private def c23at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xfefc1d253cc0422214dec9446023f8b0da3c9446c206f63e <<< 192) +
  (0xeb7476c3f36f947f93b9ecc8468e796901bfb39dc6d3cc83 <<< 384) +
  (0x1e <<< 576)
private def c23at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x4c582e84bb4214194ccf492ff80af963671f8f7fe472957c <<< 192) +
  (0x61952a4598c2ead16c085a2f934963cd915ac4f4afc8a338 <<< 384) +
  (0x1d <<< 576)
private def c23at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x65a538615f399d4a07f983d3d8f8e0280b9bf9721f53caf3 <<< 192) +
  (0x267effb85c5b02ffee2c0b934031b02b6e00c680957eb9b7 <<< 384) +
  (0x1f <<< 576)
private def checkpoint23 : Four := (c23at0,c23at1,c23at2,c23at3)
private def c24at0 : V :=
  0x5f459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0x6d7ad8cc503c0d06b271e228d76b0a6859ccd5170204fe2e <<< 192) +
  (0xd1175619b06f35ec218c6abf0e9e5a20e9af5ff3024852df <<< 384) +
  (0x15 <<< 576)
private def c24at1 : V :=
  0xf390d83d325a73124d1abded081b018ec5857269de383e9e +
  (0x75da0c3515ed2eee6c6986b7773a4d88b710f0476be8bbde <<< 192) +
  (0xf966a6fe28dd3670a8063a1b0d8bba35ddd8d1861d378854 <<< 384) +
  (0xc <<< 576)
private def c24at2 : V :=
  0x36703ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0x60cceadca3bf54ecb962dc90e99d79b13393096be830243c <<< 192) +
  (0x805c21abe93f543cc74b12b182dfcece163f70834618287b <<< 384) +
  (0x16 <<< 576)
private def c24at3 : V :=
  0xec434c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x54f22b44d9444d7843bf099f1fca8809998409c16da68a73 <<< 192) +
  (0x66ffc07d0fb4237cbca0510217fd2ba15f241a5ed21176c8 <<< 384) +
  (0x1 <<< 576)
private def checkpoint24 : Four := (c24at0,c24at1,c24at2,c24at3)
private def c25at0 : V :=
  0x16459baeca3749ecf44650089e88374161bb2400816096b1 +
  (0xccc7fd955b2250aff05c4f6f324b59bcc2baeaacbdbcdf2 <<< 192) +
  (0xd4be13b8d57ab6abbb277d540f02164d3bb6b0baa999e15f <<< 384) +
  (0xc <<< 576)
private def c25at1 : V :=
  0xbe70d83d325a73124d1abded081b018ec5857269de383e9e +
  (0xa2c71304fd07c300a5fe0038c95a9102289d6b0fe91230 <<< 192) +
  (0xe15bdbe93a51ebd2e24e86f9911b9951b00f14e2d99088c <<< 384) +
  (0xd <<< 576)
private def c25at2 : V :=
  0x87303ceff5448110b29204f45802f248478b523a52b4fe0c +
  (0xca0de4867e74c11f997293d7c226826b3415de76e24287e <<< 192) +
  (0x4f27e7f537176b9032dbd060a832afcbc7724b56a8edd9b6 <<< 384) +
  (0xe <<< 576)
private def c25at3 : V :=
  0xacc34c0ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x34510a13ca61cb05938d4dd995864f3bf1a59bde9d15f886 <<< 192) +
  (0x7997ae2c626ed2de26d213034e1291d72fc4f1abfe19f5f2 <<< 384) +
  (0x15 <<< 576)
private def checkpoint25 : Four := (c25at0,c25at1,c25at2,c25at3)
private def c26at0 : V :=
  0x2599d2aeca3749ecf44650089e88374161bb2400816096b1 +
  (0x4d6fe256811d8084d7098982d5fa91d473d83b4db066042d <<< 192) +
  (0x45957c32ee5385f489f2739a6478c4f14ed61a4dae31bea9 <<< 384) +
  (0x2 <<< 576)
private def c26at1 : V :=
  0x179e95dd325a73124d1abded081b018ec5857269de383e9e +
  (0xd2cfe957fe7456d3298892cc407e15621531285362c57631 <<< 192) +
  (0xaaff229397fc7410ae7c9d326f48c4c45ae97f3308d5c48d <<< 384) +
  (0x3 <<< 576)
private def c26at2 : V :=
  0x8b728daff5448110b29204f45802f248478b523a52b4fe0c +
  (0xa7efaa39b45c9049e16a69c8898ffd99a2d6dd353aa8ae6a <<< 192) +
  (0xb84f697757f5a7411a116ba1219eecb4c404ea88ef768bf3 <<< 384) +
  (0x2 <<< 576)
private def c26at3 : V :=
  0xde360c8ab47e27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x47bdaee544eac82015f09debd1c0c5773697f3ff0f0a0835 <<< 192) +
  (0x73fd97056ca1027f95832b3cb7e2d8b596cc6cf1fe86032b <<< 384) +
  (0x4 <<< 576)
private def checkpoint26 : Four := (c26at0,c26at1,c26at2,c26at3)
private def c27at0 : V :=
  0xec46e172833749ecf44650089e88374161bb2400816096b1 +
  (0xfa7857d2eeb1a812013d018e988eb70a579784be25817f90 <<< 192) +
  (0x28958817a43fa8869f8e764105afb7a6e0fbbc0d3dcbc1ef <<< 384) +
  (0x2 <<< 576)
private def c27at1 : V :=
  0x739f3c337fba73124d1abded081b018ec5857269de383e9e +
  (0x1b4ac7958285f7664937fbe12cb26dd55ac23f4ad7fd1b1d <<< 192) +
  (0xe41a504e8a9308cc14d5c876a0702320395d711c4e1a964 <<< 384) +
  (0xc <<< 576)
private def c27at2 : V :=
  0xd6681ed44048110b29204f45802f248478b523a52b4fe0c +
  (0x89e4bdc69aaf5befda1d6935c97a08343769cca2ba7afae6 <<< 192) +
  (0x108e07db66f9a81e2b10ed5eb857e9e9cc06806c2cdbbcfb <<< 384) +
  (0x5 <<< 576)
private def c27at3 : V :=
  0x2e857e7ff4fe27be81026259713ff73f52ce1ea82c7b26d8 +
  (0x5a0e07d810ca82feb9090b9601f28131bcdb34cd672b9a2a <<< 192) +
  (0x787e94c3df8f42c2e471be5e5e8593e4645fc57460a2ee0e <<< 384) +
  (0x6 <<< 576)
private def checkpoint27 : Four := (c27at0,c27at1,c27at2,c27at3)
private def c28at0 : V :=
  0x97fb28adb0eb00ecf44650089e88374161bb2400816096b1 +
  (0xbc33982bb3d43399db882b8363385a7e7149a0f19a72ea77 <<< 192) +
  (0xcfc352c047f7414c1c9b9dd2592fbad49df1d4866b528135 <<< 384) +
  (0x9 <<< 576)
private def c28at1 : V :=
  0x1eb35832d6543ef24d1abded081b018ec5857269de383e9e +
  (0x34ea46b5a9c37738ba37c06274304119227570b9c0e4ae25 <<< 192) +
  (0x6c31243f3ac93a603c32a56086b55c15254966458b3e8c9b <<< 384) +
  (0x17 <<< 576)
private def c28at2 : V :=
  0x59ea07f948463050b29204f45802f248478b523a52b4fe0c +
  (0xdc9fe35ef11ec9ac4b394a5f2ea850c1c2c4591dabed7a34 <<< 192) +
  (0x1a68245783656915061b4d3ced3c8579579f31f1cfe216c4 <<< 384) +
  (0xb <<< 576)
private def c28at3 : V :=
  0xbc9a8ecc860b673e81026259713ff73f52ce1ea82c7b26d8 +
  (0xb455f7d1529d0c0f0301633a38534103f89dbe81a019f20b <<< 192) +
  (0x70ed7df7663a8bfa959212a702879d7d651e16ed623a60a7 <<< 384) +
  (0x11 <<< 576)
private def checkpoint28 : Four := (c28at0,c28at1,c28at2,c28at3)
private def c29at0 : V :=
  0x21c531079343330bd4650089e88374161bb2400816096b1 +
  (0xd2bb810845201612a8e20511bb165df1ef87262fbe3d5584 <<< 192) +
  (0xd26838679f48947b25510bb0f673903a226cb951562f704e <<< 384) +
  (0x3 <<< 576)
private def c29at1 : V :=
  0xab8b351eb255971c00fabded081b018ec5857269de383e9e +
  (0x2e6f430e6aaa14db3fedcfcd1d0642a73f16480e8f17b93c <<< 192) +
  (0xf7f8489739c9993b12653c8158757fea807a336ac0c5bb54 <<< 384) +
  (0x8 <<< 576)
private def c29at2 : V :=
  0xd9385375ce523c1203d204f45802f248478b523a52b4fe0c +
  (0xca131d17cdf5d28ea53467cb5740af0e7d1eb4b03e526ba3 <<< 192) +
  (0xcc2c3bda00f60d39de1fd583d6c9dcab16457175bbd7f0ae <<< 384) +
  (0x1 <<< 576)
private def c29at3 : V :=
  0xd4bb1cd376b815cbc1826259713ff73f52ce1ea82c7b26d8 +
  (0x24a19eba1eaa3e2669a03e3a029bcf79773eac72a553539 <<< 192) +
  (0x6e16b3f594682116d7a9fc1b4c9aa72d319e98613a7ed87d <<< 384) +
  (0x3 <<< 576)
private def checkpoint29 : Four := (c29at0,c29at1,c29at2,c29at3)
private def c30at0 : V :=
  0xbdefc6f70289faef8e9a19089e88374161bb2400816096b1 +
  (0xa4e13c913156105382c0e957d6571f81a2b44d84b59d1cb <<< 192) +
  (0x51c7fbd38ca7863eda85490bb49f9693ba1db2382e96b65a <<< 384) +
  (0x9 <<< 576)
private def c30at1 : V :=
  0xbc928026df79f31da914f00d081b018ec5857269de383e9e +
  (0xcb943b1ec053252edd9702b2172dd73e6e1d0e51860fb6cf <<< 192) +
  (0xd7df32ff3879336b2f140b4a8194500119007450ff65554f <<< 384) +
  (0x13 <<< 576)
private def c30at2 : V :=
  0xc8afd3a79adeba060f90b5b45802f248478b523a52b4fe0c +
  (0xc79555a433c370391ec5f955069a6a56d853137734d0e61c <<< 192) +
  (0x8a1de7e52d766ed701126c816a49bf76a13650fb9bc3a158 <<< 384) +
  (0x8 <<< 576)
private def c30at3 : V :=
  0x138974f2e4a7e578b37722d9713ff73f52ce1ea82c7b26d8 +
  (0x597ed47bec2ec35fdae58bc22b9afe5c9a51417cd1cfaf75 <<< 192) +
  (0x4a7ce00d9c5ee499ca0ac71e55736c9aacab341f5b29c8d <<< 384) +
  (0x1a <<< 576)
private def checkpoint30 : Four := (c30at0,c30at1,c30at2,c30at3)
private def c31at0 : V :=
  0x4a1ad904976e815247452ad4d788374161bb2400816096b1 +
  (0x5b2fbfe66feeb7015b867efc1d2f432ddec34553db8dd896 <<< 192) +
  (0x667c041b447c2b4ba12e3bccca0f3c8e157c0242ae44f728 <<< 384) +
  (0x1b <<< 576)
private def c31at1 : V :=
  0x82ced73f6a419e31cd1559e345fb018ec5857269de383e9e +
  (0xeec1591e7464c5d959a5826c834c5660fe00a3f592e5e4eb <<< 192) +
  (0x71316ad38a4cf306a38013fb449945e162717b79a76af1bd <<< 384) +
  (0x1c <<< 576)
private def c31at2 : V :=
  0xa23fda301a0cee8a8984b9f6e942f248478b523a52b4fe0c +
  (0xaa9be515be42fe74e76160340db989bf61450a8ac995f483 <<< 192) +
  (0x456a69f80ba78f509569bd4441d48082b3a730f88ebdeb8d <<< 384) +
  (0x8 <<< 576)
private def c31at3 : V :=
  0x2619a3c08c86776743c4502c31bff73f52ce1ea82c7b26d8 +
  (0xe39542eaf1299d27d86b3f3f238288b93390968f8aa290ba <<< 192) +
  (0x6ecaf0f08c00ccc6d6a448838eb0bbaabf269a8102ac1ed7 <<< 384) +
  (0x7 <<< 576)
private def checkpoint31 : Four := (c31at0,c31at1,c31at2,c31at3)
private def c32at0 : V :=
  0xb164d2c8fb27b4b53cf8e30be4547e4161bb2400816096b1 +
  (0x8f33d2585c2d4654ac8a72e12983986be69cab96beafbc65 <<< 192) +
  (0x1eac5641280b1595e13e35d258b3441c877a78236cbaffe4 <<< 384) +
  (0x13 <<< 576)
private def c32at1 : V :=
  0x825fb25f0cf76b09a0393de2ec154c6ec5857269de383e9e +
  (0x8022ce329474b32ddbebe1c356ceba20b678601af9150cae <<< 192) +
  (0x299da6376d863fe8accb93fd4055502ac16007835dbb8f6f <<< 384) +
  (0x1e <<< 576)
private def c32at2 : V :=
  0xea22a8bdf4b47658dd083fe2e5004308478b523a52b4fe0c +
  (0xac6af9730f53ed09046f121b318ffb60abdd34c16e86b576 <<< 192) +
  (0x729d7b91dfebaa9ed7e367884d06e862220b61ae5e8bd08d <<< 384) +
  (0x4 <<< 576)
private def c32at3 : V :=
  0xe9005205f4680f46d1dba09f434ab7bf52ce1ea82c7b26d8 +
  (0x71aa001296098308213cd73c3d7f49ee5e0451b3a6d71106 <<< 192) +
  (0xf72b78d7ef2e97e204f8229fd9bf63e9d289c87ddf87eb95 <<< 384) +
  (0x9 <<< 576)
private def checkpoint32 : Four := (c32at0,c32at1,c32at2,c32at3)
private def c33at0 : V :=
  0x6fb551d902c824c57aa538b62d8b4d9d28bb2400816096b1 +
  (0x9b706723c15a13c13e549309c104772dd618508f2d4b922e <<< 192) +
  (0xbdf28db5f47ea3a686805ab9ea768aabfcfb2650785e2869 <<< 384) +
  (0x1d <<< 576)
private def c33at1 : V :=
  0x74c98db13b22568364ae10ce8814e58088657269de383e9e +
  (0xf5cf814fd8012fefd9e0aaeaadbdc2582e7203582159a494 <<< 192) +
  (0xbfa2974862cbef80acda9092b380437588351198e9b93b84 <<< 384) +
  (0x16 <<< 576)
private def c33at2 : V :=
  0x20579eb0dcbb80fda2f5736e63144f4af6cb523a52b4fe0c +
  (0x4fbff3f28fee667aafa6d10049759b0fb720accff2d029f4 <<< 192) +
  (0xa3960b5a0362c8d8fe1174bc5a24d462b0924f980bda29f7 <<< 384) +
  (0xa <<< 576)
private def c33at3 : V :=
  0x915721f57bb3fd06262280b3f9c54a124e1ea82c7b26d8 +
  (0x43e2261101d843965dc8911e8e2bbf06acbf7131b57c8c6 <<< 192) +
  (0xf601248298e20592cad209f44cbce02dfc17164e0439d79 <<< 384) +
  (0xa <<< 576)
private def checkpoint33 : Four := (c33at0,c33at1,c33at2,c33at3)
private def c34at0 : V :=
  0x4149bf876bf7bce94be82d2858c24421b676d00816096b1 +
  (0x21c62752e17fb3ecf3ad930805124b013af40bf81ac8afa4 <<< 192) +
  (0x65b60ecc774550c71e2d4de00bae6927585c3b26c64d2845 <<< 384) +
  (0x1b <<< 576)
private def c34at1 : V :=
  0x18ced9e8422786aec8418f659497c181218b3f89de383e9e +
  (0x3310425448c002fd54f73836a9326333c288e3af0d0a1d55 <<< 192) +
  (0x75fd23247584ed1d9ec52835e0dc8b2984c6293f589995ad <<< 384) +
  (0x17 <<< 576)
private def c34at2 : V :=
  0x52731160dfae38ccc72148ec8b7d15efa89e37a52b4fe0c +
  (0x2a03f2c974c1c7cc4875ff8436ff0b7e01083d7dd53a2072 <<< 192) +
  (0xf3d3133465ab82d4fb6455c87b7b8af2797c34c96ee1aa46 <<< 384) +
  (0xd <<< 576)
private def c34at3 : V :=
  0x73fe080a33aeb785aa731289e3a25f960bb5e282c7b26d8 +
  (0x84de340b42666f2ea73f150725c5c8088a54e1bb797af99c <<< 192) +
  (0xd87e5f36a1a17cc6166b68b46f69b060318d953147638f46 <<< 384) +
  (0x17 <<< 576)
private def checkpoint34 : Four := (c34at0,c34at1,c34at2,c34at3)
private def c35at0 : V :=
  0x9b3a8ce7fd07ce4e9a8baf5bb308fc340102fedcc86096b1 +
  (0xe7f5546ce27d7c596470f3954a37b90988604c3a5126b365 <<< 192) +
  (0x22b4cf79891e3ff9cdc28194c006a9d1dab4d4d6dc22b4a8 <<< 384) +
  (0x16 <<< 576)
private def c35at1 : V :=
  0xba758743e3f5273a3c5f2fca8ade45ee3425d66793d83e9e +
  (0x2f18030851a532f4671f73c08c993f4ce3b51816b0db2d49 <<< 192) +
  (0xd4bfc35cf1526c6ded079961a958eb246970ac6a85928c15 <<< 384) +
  (0x7 <<< 576)
private def c35at2 : V :=
  0xc9714698b0a8628b55188895d21ba04083b2f738e3f4fe0c +
  (0x50c1f346e7edbd5b67c97e7d5b614d1a82ef97b78c2ddcfd <<< 192) +
  (0x156e1caddc07209a8601f6ecce437b688075bbb5faf13b1c <<< 384) +
  (0xd <<< 576)
private def c35at3 : V :=
  0xa214ec07f7f37cea35cbc53f5e03dc832fd43cdd6cfb26d8 +
  (0xd53d4828d7bcc3eff9eec53c17f0f799d0417686ccbf0290 <<< 192) +
  (0xc971a5b32fd661eeecccb937da6b8882c8056191eb4a97cb <<< 384) +
  (0x8 <<< 576)
private def checkpoint35 : Four := (c35at0,c35at1,c35at2,c35at3)
private def c36at0 : V :=
  0x46ff3908c67731884e7fb10046ff3908c67731884e7fb1 +
  (0x46ff3908c67731884e7fb10046ff3908c67731884e7fb1 <<< 192) +
  (0x46ff3908c67731884e7fb10046ff3908c67731884e7fb1 <<< 384) +
  (0x11 <<< 576)
private def c36at1 : V :=
  0xd373e4409777a4049337e000d373e4409777a4049337e +
  (0xd373e4409777a4049337e000d373e4409777a4049337e <<< 192) +
  (0xd373e4409777a4049337e000d373e4409777a4049337e <<< 384) +
  (0x1e <<< 576)
private def c36at2 : V :=
  0x19754e203b776e0239574c0019754e203b776e0239574c +
  (0x19754e203b776e0239574c0019754e203b776e0239574c <<< 192) +
  (0x19754e203b776e0239574c0019754e203b776e0239574c <<< 384) +
  (0xc <<< 576)
private def c36at3 : V :=
  0x3f6649012f7748113e7658003f6649012f7748113e7658 +
  (0x3f6649012f7748113e7658003f6649012f7748113e7658 <<< 192) +
  (0x3f6649012f7748113e7658003f6649012f7748113e7658 <<< 384) +
  (0x18 <<< 576)
private def checkpoint36 : Four := (c36at0,c36at1,c36at2,c36at3)
private def checkpoint := #[checkpoint0,checkpoint1,checkpoint2,checkpoint3,checkpoint4,
    checkpoint5,checkpoint6,
    checkpoint7,checkpoint8,checkpoint9,checkpoint10,checkpoint11,checkpoint12,
    checkpoint13,checkpoint14,checkpoint15,checkpoint16,checkpoint17,checkpoint18,
    checkpoint19,checkpoint20,checkpoint21,checkpoint22,checkpoint23,checkpoint24,
    checkpoint25,checkpoint26,checkpoint27,checkpoint28,checkpoint29,checkpoint30,
    checkpoint31,checkpoint32,checkpoint33,checkpoint34,checkpoint35,checkpoint36]
private def chop (w : Four) (j : ℕ) : Four := let (a,b,c,d):=w
  (a^^^(d<<<j),b^^^(a<<<j),c^^^(b<<<j),d^^^(c<<<j))
private def readV (w : Four) (r : R) : V := (![w.1,w.2.1,w.2.2.1,w.2.2.2]:Fin 4 → V)
    (Fin.ofNat 4 r.val)
private def strip : ℕ → Four
  | 0 => checkpoint[0]!
  | n+1 => if (n+1)%16=0 then checkpoint[(n+1)/16]! else chop (strip n) (580-n)
private lemma stripLaw (n : ℕ) (hn : n < 580) : strip (n + 1) = chop (strip n) (580 - n) := by
  by_cases h:(n+1)%16=0
  · let j : Fin 36 := ⟨n/16,by omega⟩
    have e : n=16*j.val+15 := by dsimp [j]; omega
    rw [e]; exact (by decide +kernel : ∀ j:Fin 36,let n:=16*j.val+15;strip (n+1)=chop
      (strip n) (580-n)) j
  · rw [strip,ite_eq_right h]
private def masks (b : ℕ) (r : R) := readV (strip (580-b)) r
private def bit (b n : ℕ) (r : R) := (masks b r).getLsbD n
private lemma maskLaw (j : Fin 580) (r : R) : masks (j.val+1) r=(masks j.val r ^^^ (masks
    (j.val+1) (r-1) <<< (j.val+1))) := by
  have eq:580-j.val=(580-(j.val+1))+1 := by omega
  have sub:580-(580-(j.val+1))=j.val+1 := by omega
  unfold masks; rw [eq,stripLaw _ (by omega),sub]
  generalize strip (580-(j.val+1))=w; rcases w with ⟨a,b,c,d⟩; fin_cases r
  · change a=(a^^^(d<<<(j.val+1)))^^^(d<<<(j.val+1)); simp [BitVec.xor_assoc]
  · change b=(b^^^(a<<<(j.val+1)))^^^(a<<<(j.val+1)); simp [BitVec.xor_assoc]
  · change c=(c^^^(b<<<(j.val+1)))^^^(b<<<(j.val+1)); simp [BitVec.xor_assoc]
  · change d=(d^^^(c<<<(j.val+1)))^^^(c<<<(j.val+1)); simp [BitVec.xor_assoc]
private lemma countParity (b n : ℕ) (r : R) (hb : b ≤ 580) (hn : n ≤ 580) : odd (cnt
    (parts b n) r)=bit b n r := by
  induction b,n using parts.induct generalizing r with
  | case1 => exact (by decide +kernel : ∀ r:R, odd (cnt (parts 0 0) r)=bit 0 0 r) r
  | case2 n hz =>
    let t:Fin 581:=⟨n,by omega⟩
    exact (by decide +kernel : ∀ (t:Fin 581) (r:R),odd (cnt (parts 0 t.val) r)=bit 0 t.val r) t r
  | case3 b n left right =>
    by_cases ok:b+1≤n
    · rw [parts,ite_eq_left ok]; unfold cnt; rw [List.countP_append]
      change odd (cnt (parts b n) r+cnt _ r)=_
      rw [oddAdd,countMap,left _ (by omega) hn,right ok _ hb (by omega)]
      have eq:=congrArg (fun z:V => z.getLsbD n) (maskLaw ⟨b,by omega⟩ r)
      change bit (b+1) n r = ((masks b r) ^^^ ((masks (b+1) (r-1)) <<< (b+1))).getLsbD n at eq
      rw [BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft] at eq
      simpa only [bit,show n<581 by omega,show ¬n<b+1 by omega,decide_true,decide_false,
        Bool.not_false,Bool.true_and] using eq.symm
    · rw [parts,ite_eq_right ok,List.append_nil,left _ (by omega) hn]; unfold bit
      have eq:=congrArg (fun z:V => z.getLsbD n) (maskLaw ⟨b,by omega⟩ r)
      change (masks (b+1) r).getLsbD n = ((masks b r) ^^^ ((masks (b+1) (r-1)) <<<
        (b+1))).getLsbD n at eq
      rw [BitVec.getLsbD_xor,BitVec.getLsbD_shiftLeft] at eq
      simpa [show n<b+1 by omega] using eq.symm
/-- **Partition statistics.** `statistics n` is the triple $(P,S,B)$ computed over the list
`parts (max n 580) n`: $P$ is its length, $S$ the sum of the lengths $l$ of its members and $B$
the sum of $\binom l2$ over them. No part of a partition of $n$ exceeds $n\le\max(n,580)$, so by
the first clause of the main theorem this list holds each partition of $n$ once: $P$ is the
number of partitions of $n$, $S$ the sum of their lengths and $B$ the sum of $\binom l2$. -/
@[expose] public def statistics (n : ℕ) : ℕ × ℕ × ℕ := let L:=parts (max n 580) n
  (L.length,(L.map List.length).sum,(L.map (fun w => w.length.choose 2)).sum)
/-- **Parity flags.** A triple of Booleans, used for the parities of $(P,S,B)$; `true` means
odd. -/
public abbrev Flags := Bool × Bool × Bool
/-- **Parity pattern.** `pattern n` records the parities of the three entries of
`statistics n`: each flag is `true` exactly when the corresponding entry is odd. -/
public def pattern (n : ℕ) : Flags := let a:=statistics n; (odd a.1,odd a.2.1,odd a.2.2)
private def predicted (n : ℕ) : Flags := let a:=bit 580 n 0; let b:=bit 580 n 1
  let c:=bit 580 n 2; let d:=bit 580 n 3
  (a ^^ b ^^ c ^^ d,b ^^ d,c ^^ d)
private lemma chooseParity (l : ℕ) : odd (l.choose 2)=decide (l%4≥2) := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases h:l<4
    · interval_cases l <;> decide
    · obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4≤l)
      have e:=ih q (by omega); rw [Nat.add_comm 4 q]
      have a : (q+4).choose 2=q.choose 2+4*q+6 := by
        have e0:=Nat.choose_succ_succ q 1; have e1:=Nat.choose_succ_succ (q+1) 1
        have e2:=Nat.choose_succ_succ (q+2) 1; have e3:=Nat.choose_succ_succ (q+3) 1
        change (q+1).choose 2=q.choose 1+q.choose 2 at e0
        change (q+2).choose 2=(q+1).choose 1+(q+1).choose 2 at e1
        change (q+3).choose 2=(q+2).choose 1+(q+2).choose 2 at e2
        change (q+4).choose 2=(q+3).choose 1+(q+3).choose 2 at e3
        simp only [Nat.choose_one_right] at e0 e1 e2 e3; omega
      rw [a,show (q+4)%4=q%4 by omega,←e]; unfold odd
      rw [show (q.choose 2+4*q+6)%2=(q.choose 2)%2 by omega]
private lemma flip : ∀ (r:R) (a b c d:Bool),
    ((a^^b^^c^^d)^^true,odd r.val^^(b^^d),decide (r.val≥2)^^(c^^d))=
    ((a^^decide (r=0))^^(b^^decide (r=1))^^(c^^decide (r=2))^^(d^^decide (r=3)),
      (b^^decide (r=1))^^(d^^decide (r=3)),(c^^decide (r=2))^^(d^^decide (r=3))) := by
        decide +kernel
private lemma countOne (w : List ℕ) (L : List (List ℕ)) (r : R) : odd (cnt (w::L) r)=(odd
    (cnt L r)^^decide (residue w=r)) := by
  unfold cnt; rw [List.countP_cons,oddAdd]; by_cases e:residue w=r <;> simp [e,odd]
private lemma collect (L : List (List ℕ)) :
    (odd L.length,odd (L.map List.length).sum,odd (L.map (fun w => w.length.choose 2)).sum)=
    (odd (cnt L 0) ^^ odd (cnt L 1) ^^ odd (cnt L 2) ^^ odd (cnt L 3),
      odd (cnt L 1) ^^ odd (cnt L 3),odd (cnt L 2) ^^ odd (cnt L 3)) := by
  induction L with
  | nil => decide
  | cons w L ih =>
    have a:=congrArg Prod.fst ih; have b:=congrArg (fun x:Flags => x.2.1) ih
    have c:=congrArg (fun x:Flags => x.2.2) ih
    change odd L.length=_ at a; change odd (L.map List.length).sum=_ at b
    change odd (L.map (fun t:List ℕ => t.length.choose 2)).sum=_ at c
    have p : odd w.length=odd (residue w).val := by
      unfold odd residue; rw [ZMod.val_natCast]; congr 2; omega
    rw [countOne w L 0,countOne w L 1,countOne w L 2,countOne w L 3]
    simp only [List.length_cons,List.map_cons,List.sum_cons,oddAdd,chooseParity,a,b,c,p]
    exact flip (residue w) (odd (cnt L 0)) (odd (cnt L 1)) (odd (cnt L 2)) (odd (cnt L 3))
private lemma predict (n : ℕ) (hn : n ≤ 580) : pattern n=predicted n := by
  unfold pattern statistics predicted; dsimp only; rw [max_eq_right hn,collect]
  simp_rw [countParity 580 n _ (by decide) hn]
/-- **The four moduli.** `modulus` lists the moduli $5,7,11,13$. -/
public def modulus : Fin 4 → ℕ := ![5,7,11,13]
/-- **The four endpoints.** `endpoint` lists $158,445,394,580$, one for each entry of
`modulus`. The main theorem proves that `endpoint i` is the least $N$ with `covers i N`. -/
public def endpoint : Fin 4 → ℕ := ![158,445,394,580]
/-- **The last missing pairs.** `late i` pairs a residue modulo `modulus i` with a parity
pattern: $(3;0,0,1)$, $(4;0,1,0)$, $(9;1,1,0)$ and $(8;0,1,0)$, writing $1$ for `true` (odd).
The main theorem proves that a residue and a pattern occur together at some $n$ below
`endpoint i` exactly when they differ from `late i`. -/
public def late : Fin 4 → ℕ × Flags := ![(3,false,false,true),(4,false,true,false),
  (9,true,true,false),(8,false,true,false)]
/-- **Joint coverage.** `covers i N` says that for every residue $r$ modulo `modulus i` and
every parity pattern `f`, some $n$ with $0\le n\le N$ and $n\equiv r$ modulo `modulus i` has
`pattern n = f`. -/
public def covers (i : Fin 4) (N : ℕ) := ∀ (r:Fin (modulus i)) (f:Flags),∃ n:Fin (N+1),
  n.val%modulus i=r.val ∧ pattern n.val=f
private def wit0 := #[10,15,45,25,0,145,115,60,21,26,31,11,41,36,1,6,47,27,57,2,37,7,32,12,8,
    158,78,28,3,18,
    38,43,9,19,79,64,24,4,49,29]
private def wit1 := #[21,70,126,28,0,7,49,56,8,15,57,22,134,36,1,29,9,65,79,2,37,23,51,16,10,
    66,31,101,3,
    143,38,17,151,109,445,11,53,4,32,39,40,19,243,103,5,33,159,12,34,27,153,160,13,83,76,6]
private def wit2 := #[55,66,154,11,0,33,77,88,34,265,45,133,67,23,1,12,112,167,57,2,13,145,
    123,68,47,80,245,
    25,3,14,146,69,59,15,224,103,37,4,92,48,247,27,126,236,5,148,38,16,171,50,94,28,61,72,
    127,6,40,84,205,106,95,7,51,29,8,19,184,30,41,173,63,85,9,141,31,42,20,119,394,185,10,
    65,142,98,87,219,32,43]
private def wit3 := #[117,26,78,130,0,143,104,39,40,27,79,131,53,14,1,105,171,15,184,2,41,119,
    210,54,55,120,
    94,42,3,250,107,16,342,147,108,30,95,4,186,17,356,70,31,135,5,18,161,239,97,19,45,58,
    240,201,32,6,59,124,241,46,20,7,111,85,8,125,580,255,216,99,73,60,9,191,100,22,35,152,
    399,48,10,465,153,101,114,23,49,88,128,50,154,11,24,193,63,232,207,129,142,25,90,181,
    38,12]
private def witness (i : Fin 4) (r : ℕ)
    (f : Flags) := ((![wit0,wit1,wit2,wit3]:Fin 4 → Array ℕ) i).getD
  (8*r+(if f.1 then 4 else 0)+(if f.2.1 then 2 else 0)+(if f.2.2 then 1 else 0)) 0
private lemma witnessLaw (i : Fin 4) (r : Fin (modulus i)) (f : Flags) : let n:=witness i r.val f
    n≤endpoint i ∧ n%modulus i=r.val ∧ predicted n=f ∧
    (n=endpoint i ↔ (r.val,f)=late i) :=
  (by decide +kernel : ∀ (i:Fin 4) (r:Fin (modulus i)) (f:Flags), let n:=witness i r.val f
    n≤endpoint i ∧ n%modulus i=r.val ∧ predicted n=f ∧ (n=endpoint i ↔ (r.val,f)=late i)) i r f
private lemma bound (i : Fin 4) : endpoint i≤580 := (by decide +kernel : ∀ i,endpoint i≤580) i
private lemma lastLaw (i : Fin 4)
    (n : ℕ) (hn : n < endpoint i) : (n%modulus i,pattern n)≠late i := by
  rw [predict _ (hn.le.trans (bound i))]
  exact (by decide +kernel : ∀ (i:Fin 4) (n:Fin (endpoint i)), (n.val%modulus i,
    predicted n.val)≠late i) i ⟨n,hn⟩
private lemma threshold (i : Fin 4) (N : ℕ) : covers i N ↔ endpoint i≤N := by
  constructor
  · intro h; by_contra! e
    have rlt : (late i).1<modulus i := (by decide +kernel : ∀ i,(late i).1<modulus i) i
    obtain ⟨n,eq,f⟩:=h ⟨(late i).1,rlt⟩ (late i).2; apply lastLaw i n.val (by omega)
    exact Prod.ext eq f
  · intro h r f; obtain ⟨u,v,w,_⟩:=witnessLaw i r f
    exact ⟨⟨witness i r f,by omega⟩,v,(predict _ (u.trans (bound i))).trans w⟩
end MurtyLengthMoments
open MurtyLengthMoments

/-- **First joint parity witnesses for partition lengths in four progressions.**
For a partition of $n$ of length $l$, sum $1,l,\binom l2$ over all partitions to
obtain $P,S,B$. For $M=5,7,11,13$ the least $N$ for which all eight parities of
$(P,S,B)$ occur in every residue class modulo $M$ at $0\le n\le N$ are respectively
$158,445,394,580$. Immediately before each endpoint the only missing combinations of
residue and parities are $(3;0,0,1),(4;0,1,0),(9;1,1,0),(8;0,1,0)$, respectively.

Source: M. Ram Murty, *Some Reflections on the Partition Function*, in B. Balasubramanyam et al.
(eds.), *Some Contributions to Number Theory and Beyond*, Fields Institute Communications 90,
Springer (2026),
[§11, eq. (13) and Theorems 4–5, pp. 48–50](https://www.queensu.ca/academia/ram-murty/sites/acadmurtwww/files/uploaded_files/Papers/Partitions.pdf#page=17). -/
public theorem first_joint_parity_witnesses_for_partition_lengths_in_four_progressions :
    (∀ (b n:ℕ), (∀ w,w∈parts b n ↔ w.sum=n ∧ legal b w) ∧ (parts b n).Nodup) ∧
    (∀ (i:Fin 4) (N:ℕ),covers i N ↔ endpoint i≤N) ∧
    (∀ (i:Fin 4) (r:Fin (modulus i)) (f:Flags), (∃ n:Fin (endpoint i), n.val%modulus i=r.val ∧
      pattern n.val=f) ↔ (r.val,f)≠late i) := by
  refine ⟨enumerate,threshold,?_⟩; intro i r f; constructor
  · rintro ⟨n,h,e⟩ bad; apply lastLaw i n.val n.isLt; exact (Prod.ext h e).trans bad
  · intro ne; obtain ⟨u,v,w,eq⟩:=witnessLaw i r f
    exact ⟨⟨witness i r f,lt_of_le_of_ne u (fun h => ne (eq.mp h))⟩,v,(predict _ (u.trans
      (bound i))).trans w⟩
end MetaMathlibExt
