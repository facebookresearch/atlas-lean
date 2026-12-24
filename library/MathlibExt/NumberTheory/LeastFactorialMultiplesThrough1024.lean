/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinFactorial
/-- Indices $0,\dots,1020$ of the integers $4,\dots,1024$. -/
public abbrev I := Fin 1021
/-- The integer `n i = i + 4` with index `i`. -/
public def n (i : I) := i.val+4
/-- The indices of the composite integers $n$ with $4\le n\le1024$. -/
public def composites := Finset.univ.filter fun i:I => ¬(n i).Prime
private def firstPart0 : Array ℕ := #[4,0,3,0,4,6,5,0,4,0,7,5,6,0,6,0,5,7,11,0,4,10,13,9,7,0,
    5,0,8,11,17,7,6,0,19,13,5,0,7,
    0,11,6,23,0,6,14,10,17,13,0,9,11,7,19,29,0,5,0,31,7,8,13,11,0]
private def firstPart1 : Array ℕ := #[17,23,7,0,6,0,37,10,19,11,13,0,6,9,41,0,7,17,43,29,11,0,
    6,13,23,31,47,19,8,0,14,11,10,
    0,17,0,13,7,53,0,9,0,11,37,7,0,19,23,29,13,59,17,5,22,61,41,31,15,7,0,8,43,13,0]
private def firstPart2 : Array ℕ := #[11,19,67,9,17,0,23,0,7,47,71,13,6,29,73,14,37,0,10,0,19,
    17,11,31,13,0,79,53,8,23,9,0,
    41,11,83,0,7,26,17,19,43,0,29,10,11,59,89,0,6,0,13,61,23,37,31,17,47,9,19,0,8,0,97,13]
private def firstPart3 : Array ℕ := #[14,0,11,0,10,67,101,29,17,41,103,23,13,19,7,0,53,71,107,
    43,9,31,109,73,11,17,37,0,8,
    10,113,0,19,0,23,11,29,0,13,47,59,79,17,0,6,0,22,12,61,14,41,19,31,83,15,0,7,23,127,
    17,10,0,43,37]
private def firstPart4 : Array ℕ := #[13,29,131,0,11,53,19,89,67,0,9,0,17,13,137,11,23,0,139,
    31,7,0,47,0,71,19,13,41,8,34,
    29,97,73,0,14,59,37,11,149,23,10,43,151,101,19,61,17,0,11,103,31,0,13,0,157,7,79,0,53,
    29,8,107,23,19]
private def firstPart5 : Array ℕ := #[9,13,163,109,41,47,11,0,83,37,167,67,7,0,26,113,17,31,
    19,21,43,23,173,0,29,0,10,13,11,
    0,59,71,89,17,179,0,6,38,181,22,13,73,61,0,23,41,37,53,31,0,17,15,47,29,9,0,19,127,
    191,0,8,11,193,43]
private def firstPart6 : Array ℕ := #[97,0,13,23,14,131,197,79,11,0,199,19,10,0,67,31,101,9,
    29,37,17,0,41,137,103,59,23,83,
    13,139,19,0,7,0,211,47,53,17,71,61,107,13,43,0,9,0,31,29,109,23,73,0,11,14,17,0,37,89,
    223,149,8,0,10,41]
private def firstPart7 : Array ℕ := #[113,151,227,13,19,0,229,17,23,0,11,0,29,31,233,0,13,67,
    47,157,59,43,79,19,17,53,239,0,
    8,37,241,23,22,97,12,0,61,163,14,0,41,29,19,11,31,71,83,0,15,167,251,0,7,101,23,26,
    127,0,17,73,12,19,257,103]
private def firstPart8 : Array ℕ := #[43,47,37,173,13,0,29,0,131,10,263,31,11,46,53,59,19,41,
    89,107,67,179,269,14,9,0,271,
    181,17,109,13,0,137,61,11,29,23,79,277,37,139,0,31,43,7,17,281,0,47,113,283,9,71,0,19,
    0,13,191,41,23,8,0,34,193]
private def firstPart9 : Array ℕ := #[29,83,97,53,73,13,293,0,14,31,59,197,37,0,11,17,149,199,
    23,0,10,0,43,67,151,22,101,0,
    19,29,61,47,17,0,307,41,11,0,103,0,31,23,311,89,13,20,313,19,157,37,7,0,79,211,317,
    127,53,14,29,71,8,0,107,0]
private def firstPart10 : Array ℕ := #[23,43,19,0,9,59,13,31,163,0,109,131,41,73,47,0,11,0,
    331,17,83,19,37,29,167,223,67,61,
    8,0,337,10,26,0,113,97,17,227,31,0,19,137,21,229,43,53,23,0,173,11,347,139,29,41,349,
    233,10,0,13,37,11,47,353,101]
private def firstPart11 : Array ℕ := #[59,0,71,79,89,31,17,13,179,239,359,0,6,103,38,241,181,
    29,22,0,13,15,73,43,61,0,367,14,
    23,67,41,0,37,19,53,0,31,149,373,83,17,107,15,0,47,251,29,151,9,0,379,23,19,0,127,109,
    191,17,383,59,10,0,11,257]
private def firstPart12 : Array ℕ := #[193,0,43,31,97,37,389,41,13,71,23,29,14,157,131,0,197,
    263,79,113,11,61,397,53,199,0,
    19,47,10,89,401,73,67,23,31,269,101,0,9,0,29,271,37,163,17,43,409,13,41,0,137,0,103,
    11,59,0,23,0,83,277,13,17,139,167]
private def firstPart13 : Array ℕ := #[19,31,419,0,7,58,421,281,211,26,47,22,53,283,17,37,71,
    0,61,19,107,0,13,0,43,41,431,0,
    9,173,433,34,31,79,29,67,109,97,23,15,73,0,439,293,11,0,14,0,17,59,443,0,37,127,89,11,
    223,47,149,179,8,23,449,31]
private def firstPart14 : Array ℕ := #[10,53,41,43,113,181,151,0,227,101,13,0,19,83,457,61,
    229,131,17,0,23,307,461,71,11,37,
    463,103,29,0,31,19,233,311,467,17,13,0,67,313,47,0,157,41,59,9,43,0,79,73,19,317,17,0,
    53,191,239,29,479,137,8,62,37,107]
private def firstPart15 : Array ℕ := #[241,193,23,0,22,19,97,0,12,139,487,13,61,0,163,89,14,
    109,491,0,41,197,29,47,19,43,11,
    0,31,331,71,199,83,0,499,37,15,13,167,59,251,67,503,53,7,0,101,337,23,0,26,29,127,113,
    509,0,17,0,73,31,12]
private def first (n : ℕ) : ℕ := ((#[firstPart0,firstPart1,firstPart2,firstPart3,firstPart4,
    firstPart5,firstPart6,
    firstPart7,firstPart8,firstPart9,firstPart10,firstPart11,firstPart12,firstPart13,
    firstPart14,firstPart15] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def lastPPart0 : Array ℕ := #[2,0,3,0,2,3,5,0,3,0,7,5,2,0,3,0,5,7,11,0,3,5,13,3,7,0,5,
    0,2,11,17,7,3,0,19,13,5,0,7,0,
    11,5,23,0,3,7,5,17,13,0,3,11,7,19,29,0,5,0,31,7,2,13,11,0]
private def lastPPart1 : Array ℕ := #[17,23,7,0,3,0,37,5,19,11,13,0,5,3,41,0,7,17,43,29,11,0,
    5,13,23,31,47,19,3,0,7,11,5,0,
    17,0,13,7,53,0,3,0,11,37,7,0,19,23,29,13,59,17,5,11,61,41,31,5,7,0,2,43,13,0]
private def lastPPart2 : Array ℕ := #[11,19,67,5,17,0,23,0,7,47,71,13,3,29,73,7,37,0,5,0,19,
    17,11,31,13,0,79,53,5,23,3,0,41,
    11,83,0,7,13,17,19,43,0,29,7,11,59,89,0,5,0,13,61,23,37,31,17,47,7,19,0,3,0,97,13]
private def lastPPart3 : Array ℕ := #[7,0,11,0,5,67,101,29,17,41,103,23,13,19,7,0,53,71,107,
    43,3,31,109,73,11,17,37,0,7,5,
    113,0,19,0,23,11,29,0,13,47,59,79,17,0,5,0,11,3,61,7,41,19,31,83,5,0,7,23,127,17,2,0,
    43,37]
private def lastPPart4 : Array ℕ := #[13,29,131,0,11,53,19,89,67,0,5,0,17,13,137,11,23,0,139,
    31,7,0,47,0,71,19,13,41,3,17,
    29,97,73,0,7,59,37,11,149,23,5,43,151,101,19,61,17,0,11,103,31,0,13,0,157,7,79,0,53,
    29,5,107,23,19]
private def lastPPart5 : Array ℕ := #[3,13,163,109,41,47,11,0,83,37,167,67,7,0,13,113,17,31,
    19,7,43,23,173,0,29,0,7,13,11,0,
    59,71,89,17,179,0,5,19,181,11,13,73,61,0,23,41,37,53,31,0,17,5,47,29,7,0,19,127,191,0,
    3,11,193,43]
private def lastPPart6 : Array ℕ := #[97,0,13,23,7,131,197,79,11,0,199,19,5,0,67,31,101,5,29,
    37,17,0,41,137,103,59,23,83,13,
    139,19,0,7,0,211,47,53,17,71,61,107,13,43,0,3,0,31,29,109,23,73,0,11,7,17,0,37,89,223,
    149,7,0,5,41]
private def lastPPart7 : Array ℕ := #[113,151,227,13,19,0,229,17,23,0,11,0,29,31,233,0,13,67,
    47,157,59,43,79,19,17,53,239,0,
    5,37,241,23,11,97,3,0,61,163,7,0,41,29,19,11,31,71,83,0,5,167,251,0,7,101,23,13,127,0,
    17,73,2,19,257,103]
private def lastPPart8 : Array ℕ := #[43,47,37,173,13,0,29,0,131,7,263,31,11,23,53,59,19,41,
    89,107,67,179,269,11,5,0,271,
    181,17,109,13,0,137,61,11,29,23,79,277,37,139,0,31,43,7,17,281,0,47,113,283,7,71,0,19,
    0,13,191,41,23,3,0,17,193]
private def lastPPart9 : Array ℕ := #[29,83,97,53,73,13,293,0,7,31,59,197,37,0,11,17,149,199,
    23,0,5,0,43,67,151,11,101,0,19,
    29,61,47,17,0,307,41,11,0,103,0,31,23,311,89,13,5,313,19,157,37,7,0,79,211,317,127,53,
    13,29,71,5,0,107,0]
private def lastPPart10 : Array ℕ := #[23,43,19,0,3,59,13,31,163,0,109,131,41,73,47,0,11,0,
    331,17,83,19,37,29,167,223,67,61,
    7,0,337,5,13,0,113,97,17,227,31,0,19,137,7,229,43,53,23,0,173,11,347,139,29,41,349,
    233,7,0,13,37,11,47,353,101]
private def lastPPart11 : Array ℕ := #[59,0,71,79,89,31,17,13,179,239,359,0,5,103,19,241,181,
    29,11,0,13,3,73,43,61,0,367,7,
    23,67,41,0,37,19,53,0,31,149,373,83,17,107,5,0,47,251,29,151,7,0,379,23,19,0,127,109,
    191,17,383,59,3,0,11,257]
private def lastPPart12 : Array ℕ := #[193,0,43,31,97,37,389,41,13,71,23,29,7,157,131,0,197,
    263,79,113,11,61,397,53,199,0,19,
    47,5,89,401,73,67,23,31,269,101,0,5,0,29,271,37,163,17,43,409,13,41,0,137,0,103,11,59,
    0,23,0,83,277,13,17,139,167]
private def lastPPart13 : Array ℕ := #[19,31,419,0,7,29,421,281,211,13,47,11,53,283,17,37,71,
    0,61,19,107,0,13,0,43,41,431,0,
    3,173,433,17,31,79,29,67,109,97,23,7,73,0,439,293,11,0,7,0,17,59,443,0,37,127,89,11,
    223,47,149,179,7,23,449,31]
private def lastPPart14 : Array ℕ := #[5,53,41,43,113,181,151,0,227,101,13,0,19,83,457,61,229,
    131,17,0,23,307,461,71,11,37,
    463,103,29,0,31,19,233,311,467,17,13,0,67,313,47,0,157,41,59,7,43,0,79,73,19,317,17,0,
    53,191,239,29,479,137,5,31,37,107]
private def lastPPart15 : Array ℕ := #[241,193,23,0,11,19,97,0,3,139,487,13,61,0,163,89,7,109,
    491,0,41,197,29,47,19,43,11,0,
    31,331,71,199,83,0,499,37,5,13,167,59,251,67,503,53,7,0,101,337,23,0,13,29,127,113,
    509,0,17,0,73,31,2]
private def lastP (n : ℕ) : ℕ := ((#[lastPPart0,lastPPart1,lastPPart2,lastPPart3,lastPPart4,
    lastPPart5,lastPPart6,
    lastPPart7,lastPPart8,lastPPart9,lastPPart10,lastPPart11,lastPPart12,lastPPart13,
    lastPPart14,lastPPart15] : Array (Array ℕ))[n/64]!).getD (n%64) 0
/-- A table entry; for composite `n i` the main theorem shows that `threshold i` is the least $k$
with `n i ∣ k!`. -/
public def threshold (i : I) := first i.val
/-- A table entry; for composite `n i` the main theorem shows that `largest i` is the largest
prime factor of `n i`. -/
public def largest (i : I) := lastP i.val
private def test (i : I) := let x:=n i; let k:=threshold i; let p:=largest i
  decide (x.Prime ∨ (0<k ∧ x∣k.factorial ∧ ¬x∣(k-1).factorial ∧ p.Prime ∧ p∣x ∧
    x.primeFactorsList.all (fun q => decide (q≤p))=true))
private lemma at0 : ∀ j:Fin 32,test (Fin.ofNat 1021 (0+j.val))=true := by decide +kernel
private lemma at32 : ∀ j:Fin 32,test (Fin.ofNat 1021 (32+j.val))=true := by decide +kernel
private lemma at64 : ∀ j:Fin 32,test (Fin.ofNat 1021 (64+j.val))=true := by decide +kernel
private lemma at96 : ∀ j:Fin 32,test (Fin.ofNat 1021 (96+j.val))=true := by decide +kernel
private lemma at128 : ∀ j:Fin 32,test (Fin.ofNat 1021 (128+j.val))=true := by decide +kernel
private lemma at160 : ∀ j:Fin 32,test (Fin.ofNat 1021 (160+j.val))=true := by decide +kernel
private lemma at192 : ∀ j:Fin 32,test (Fin.ofNat 1021 (192+j.val))=true := by decide +kernel
private lemma at224 : ∀ j:Fin 32,test (Fin.ofNat 1021 (224+j.val))=true := by decide +kernel
private lemma at256 : ∀ j:Fin 32,test (Fin.ofNat 1021 (256+j.val))=true := by decide +kernel
private lemma at288 : ∀ j:Fin 32,test (Fin.ofNat 1021 (288+j.val))=true := by decide +kernel
private lemma at320 : ∀ j:Fin 32,test (Fin.ofNat 1021 (320+j.val))=true := by decide +kernel
private lemma at352 : ∀ j:Fin 32,test (Fin.ofNat 1021 (352+j.val))=true := by decide +kernel
private lemma at384 : ∀ j:Fin 32,test (Fin.ofNat 1021 (384+j.val))=true := by decide +kernel
private lemma at416 : ∀ j:Fin 32,test (Fin.ofNat 1021 (416+j.val))=true := by decide +kernel
private lemma at448 : ∀ j:Fin 32,test (Fin.ofNat 1021 (448+j.val))=true := by decide +kernel
private lemma at480 : ∀ j:Fin 32,test (Fin.ofNat 1021 (480+j.val))=true := by decide +kernel
private lemma at512 : ∀ j:Fin 32,test (Fin.ofNat 1021 (512+j.val))=true := by decide +kernel
private lemma at544 : ∀ j:Fin 32,test (Fin.ofNat 1021 (544+j.val))=true := by decide +kernel
private lemma at576 : ∀ j:Fin 32,test (Fin.ofNat 1021 (576+j.val))=true := by decide +kernel
private lemma at608 : ∀ j:Fin 32,test (Fin.ofNat 1021 (608+j.val))=true := by decide +kernel
private lemma at640 : ∀ j:Fin 32,test (Fin.ofNat 1021 (640+j.val))=true := by decide +kernel
private lemma at672 : ∀ j:Fin 32,test (Fin.ofNat 1021 (672+j.val))=true := by decide +kernel
private lemma at704 : ∀ j:Fin 32,test (Fin.ofNat 1021 (704+j.val))=true := by decide +kernel
private lemma at736 : ∀ j:Fin 32,test (Fin.ofNat 1021 (736+j.val))=true := by decide +kernel
private lemma at768 : ∀ j:Fin 32,test (Fin.ofNat 1021 (768+j.val))=true := by decide +kernel
private lemma at800 : ∀ j:Fin 32,test (Fin.ofNat 1021 (800+j.val))=true := by decide +kernel
private lemma at832 : ∀ j:Fin 32,test (Fin.ofNat 1021 (832+j.val))=true := by decide +kernel
private lemma at864 : ∀ j:Fin 32,test (Fin.ofNat 1021 (864+j.val))=true := by decide +kernel
private lemma at896 : ∀ j:Fin 32,test (Fin.ofNat 1021 (896+j.val))=true := by decide +kernel
private lemma at928 : ∀ j:Fin 32,test (Fin.ofNat 1021 (928+j.val))=true := by decide +kernel
private lemma at960 : ∀ j:Fin 32,test (Fin.ofNat 1021 (960+j.val))=true := by decide +kernel
private lemma at992 : ∀ j:Fin 29,test (Fin.ofNat 1021 (992+j.val))=true := by decide +kernel
private lemma checked (i : I) : test i=true := by
  by_cases h0:i.val<32
  · let j:Fin 32:=⟨i.val-0,by omega⟩
    have e:Fin.ofNat 1021 (0+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at0 j
  by_cases h32:i.val<64
  · let j:Fin 32:=⟨i.val-32,by omega⟩
    have e:Fin.ofNat 1021 (32+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at32 j
  by_cases h64:i.val<96
  · let j:Fin 32:=⟨i.val-64,by omega⟩
    have e:Fin.ofNat 1021 (64+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at64 j
  by_cases h96:i.val<128
  · let j:Fin 32:=⟨i.val-96,by omega⟩
    have e:Fin.ofNat 1021 (96+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at96 j
  by_cases h128:i.val<160
  · let j:Fin 32:=⟨i.val-128,by omega⟩
    have e:Fin.ofNat 1021 (128+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at128 j
  by_cases h160:i.val<192
  · let j:Fin 32:=⟨i.val-160,by omega⟩
    have e:Fin.ofNat 1021 (160+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at160 j
  by_cases h192:i.val<224
  · let j:Fin 32:=⟨i.val-192,by omega⟩
    have e:Fin.ofNat 1021 (192+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at192 j
  by_cases h224:i.val<256
  · let j:Fin 32:=⟨i.val-224,by omega⟩
    have e:Fin.ofNat 1021 (224+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at224 j
  by_cases h256:i.val<288
  · let j:Fin 32:=⟨i.val-256,by omega⟩
    have e:Fin.ofNat 1021 (256+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at256 j
  by_cases h288:i.val<320
  · let j:Fin 32:=⟨i.val-288,by omega⟩
    have e:Fin.ofNat 1021 (288+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at288 j
  by_cases h320:i.val<352
  · let j:Fin 32:=⟨i.val-320,by omega⟩
    have e:Fin.ofNat 1021 (320+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at320 j
  by_cases h352:i.val<384
  · let j:Fin 32:=⟨i.val-352,by omega⟩
    have e:Fin.ofNat 1021 (352+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at352 j
  by_cases h384:i.val<416
  · let j:Fin 32:=⟨i.val-384,by omega⟩
    have e:Fin.ofNat 1021 (384+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at384 j
  by_cases h416:i.val<448
  · let j:Fin 32:=⟨i.val-416,by omega⟩
    have e:Fin.ofNat 1021 (416+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at416 j
  by_cases h448:i.val<480
  · let j:Fin 32:=⟨i.val-448,by omega⟩
    have e:Fin.ofNat 1021 (448+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at448 j
  by_cases h480:i.val<512
  · let j:Fin 32:=⟨i.val-480,by omega⟩
    have e:Fin.ofNat 1021 (480+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at480 j
  by_cases h512:i.val<544
  · let j:Fin 32:=⟨i.val-512,by omega⟩
    have e:Fin.ofNat 1021 (512+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at512 j
  by_cases h544:i.val<576
  · let j:Fin 32:=⟨i.val-544,by omega⟩
    have e:Fin.ofNat 1021 (544+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at544 j
  by_cases h576:i.val<608
  · let j:Fin 32:=⟨i.val-576,by omega⟩
    have e:Fin.ofNat 1021 (576+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at576 j
  by_cases h608:i.val<640
  · let j:Fin 32:=⟨i.val-608,by omega⟩
    have e:Fin.ofNat 1021 (608+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at608 j
  by_cases h640:i.val<672
  · let j:Fin 32:=⟨i.val-640,by omega⟩
    have e:Fin.ofNat 1021 (640+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at640 j
  by_cases h672:i.val<704
  · let j:Fin 32:=⟨i.val-672,by omega⟩
    have e:Fin.ofNat 1021 (672+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at672 j
  by_cases h704:i.val<736
  · let j:Fin 32:=⟨i.val-704,by omega⟩
    have e:Fin.ofNat 1021 (704+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at704 j
  by_cases h736:i.val<768
  · let j:Fin 32:=⟨i.val-736,by omega⟩
    have e:Fin.ofNat 1021 (736+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at736 j
  by_cases h768:i.val<800
  · let j:Fin 32:=⟨i.val-768,by omega⟩
    have e:Fin.ofNat 1021 (768+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at768 j
  by_cases h800:i.val<832
  · let j:Fin 32:=⟨i.val-800,by omega⟩
    have e:Fin.ofNat 1021 (800+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at800 j
  by_cases h832:i.val<864
  · let j:Fin 32:=⟨i.val-832,by omega⟩
    have e:Fin.ofNat 1021 (832+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at832 j
  by_cases h864:i.val<896
  · let j:Fin 32:=⟨i.val-864,by omega⟩
    have e:Fin.ofNat 1021 (864+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at864 j
  by_cases h896:i.val<928
  · let j:Fin 32:=⟨i.val-896,by omega⟩
    have e:Fin.ofNat 1021 (896+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at896 j
  by_cases h928:i.val<960
  · let j:Fin 32:=⟨i.val-928,by omega⟩
    have e:Fin.ofNat 1021 (928+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at928 j
  by_cases h960:i.val<992
  · let j:Fin 32:=⟨i.val-960,by omega⟩
    have e:Fin.ofNat 1021 (960+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
    exact e ▸ at960 j
  let j:Fin 29:=⟨i.val-992,by omega⟩
  have e:Fin.ofNat 1021 (992+j.val)=i := by apply Fin.ext; dsimp [j,Fin.ofNat]; omega
  exact e ▸ at992 j
private lemma witness (i : I) (hc : i ∈ composites) : (∀ k:ℕ, n i ∣ k.factorial ↔ threshold i ≤ k) ∧
    (largest i).Prime ∧ largest i∣n i ∧ ∀ p:ℕ,p.Prime → p∣n i → p≤largest i := by
  have d:=checked i; simp only [test,decide_eq_true_eq,List.all_eq_true] at d
  have h:=d.resolve_left (Finset.mem_filter.mp hc).2
  refine ⟨?_,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  · intro k; constructor
    · intro dv; by_contra! lt
      exact h.2.2.1 (dvd_trans dv (Nat.factorial_dvd_factorial (by omega)))
    · intro le; exact dvd_trans h.2.1 (Nat.factorial_dvd_factorial le)
  · intro p pp dv
    exact h.2.2.2.2.2 p ((Nat.mem_primeFactorsList_iff_dvd (by unfold n; omega) pp).2 dv)
private def groups (f : I → Bool) := (List.finRange 1021).filter fun i => !decide (n i).Prime && f i
end SteinFactorial
open SteinFactorial

/-- **Least factorial multiples of composite integers through 1024.**
For composite $4\le n\le1024$, let $s(n)$ be the least positive integer $k$ for which
$n\mid k!$, and $P(n)$ the largest prime factor of $n$. Of the 851 composite integers,
722 satisfy $s(n)=P(n)$ and 129 satisfy $s(n)>P(n)$. The greatest difference is 31,
only at $961=31^2$, where $s(961)=62$. Exactly 97 have $2s(n)=n$; the only cases
$2s(n)>n$ are $s(4)=4$ and $s(9)=6$. These finite refinements concern the first divisible
factorial rather than just the divisibility of $(n-1)!$.

Source: The underlying problem is posed as an exercise in William Stein,
*Elementary Number Theory: Primes, Congruences, and Secrets*, version of January 23, 2017,
[Exercise 2.14, p. 46](https://wstein.org/ent/ent.pdf#page=53). -/
public theorem least_factorial_multiples_of_composite_integers_through_1024 :
    (∀ i∈composites,(∀ k:ℕ,n i∣k.factorial ↔ threshold i≤k) ∧ (largest i).Prime ∧
      largest i∣n i ∧ ∀ p:ℕ,p.Prime → p∣n i → p≤largest i) ∧
    composites.card=851 ∧ (composites.filter fun i => threshold i=largest i).card=722 ∧
    (composites.filter fun i => largest i<threshold i).card=129 ∧
    (∀ i∈composites,threshold i-largest i≤31 ∧ (threshold i-largest i=31 ↔ n i=961)) ∧
    threshold 957=62 ∧ (composites.filter fun i => 2*threshold i=n i).card=97 ∧
    (∀ i∈composites,n i<2*threshold i ↔ n i=4 ∨ n i=9) ∧ threshold 0=4 ∧ threshold 5=6 := by
  refine ⟨witness,?_⟩; decide +kernel
end MetaMathlibExt
