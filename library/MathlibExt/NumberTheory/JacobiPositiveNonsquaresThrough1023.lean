/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinJacobi
/-- Indices of the 511 odd moduli from 3 to 1023. -/
public abbrev I := Fin 511
/-- The odd modulus $2i+3$ attached to index `i`, running from 3 to 1023. -/
public def n (i : I) := 2*i.val+3
/-- The squares of unit residues modulo `n i`: the values $a^2 \bmod n_i$ for $0\le a<n_i$
coprime to $n_i$. -/
public def squares (i : I) := ((Finset.range (n i)).filter fun a => a.Coprime (n i)).image
    (fun a => a^2%n i)
/-- The residues $0\le a<n_i$ whose Jacobi symbol $(a/n_i)$ is $+1$. -/
public def positive (i : I) := (Finset.range (n i)).filter fun a:ℕ => jacobiSym (a:ℤ) (n i)=1
private def symbol (a b : ℕ) : ℤ :=
  if _z:a=0 then 0 else if a=1 then 1 else if a%2=0 then
    let t:=symbol (a/2) b; if b%8=3 ∨ b%8=5 then -t else t
  else let t:=symbol (b%a) a; if a%4=3 ∧ b%4=3 then -t else t
termination_by a
decreasing_by all_goals first | omega | exact Nat.mod_lt _ (by omega)
private lemma agrees (a b : ℕ) (odd : b % 2 = 1) (hb : 1 < b) : symbol a b = jacobiSym a b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rw [symbol]; split <;> rename_i z
    · subst a; simp [jacobiSym.zero_left hb]
    split <;> rename_i one
    · subst a; simp
    split <;> rename_i even
    · rw [ih (a/2) (by omega) b odd hb]
      convert jacobiSym.even_odd (a:=(a:ℤ)) (b:=b) (by exact_mod_cast even) odd using 1; push_cast
      rfl
    · have o:a%2=1 := by omega
      rw [ih (b%a) (Nat.mod_lt _ (by omega)) a o (by omega),Int.natCast_mod,←jacobiSym.mod_left]
      exact jacobiSym.quadratic_reciprocity_if o odd
private def mask (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::l => (if x.Coprime n then 2^(x^2%n) else 0) ||| mask n l
private lemma memMask (n : ℕ) (l : List ℕ) (x : ℕ) : (mask n l).testBit x=true ↔ ∃ a∈l,a.Coprime n ∧
    a^2%n=x := by
  induction l with
  | nil => simp [mask]
  | cons a l ih => simp only [mask,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons,
      exists_eq_or_imp]; split <;> rename_i h <;> simp [h,Nat.testBit_two_pow]; tauto
private def smask (i : I) := mask (n i) (List.range (n i))
private lemma sqEq (i : I) (x : ℕ) : (smask i).testBit x=true ↔ x∈squares i := by
  simp only [smask,memMask,List.mem_range,squares,Finset.mem_image,Finset.mem_filter,
    Finset.mem_range]; grind
private lemma contained (i : I) : squares i⊆positive i := by
  rintro x hx; obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx; have hc:=(Finset.mem_filter.mp ha).2
  have pos : 0 < n i := by unfold n; omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),?_⟩
  rw [Int.natCast_mod,Int.natCast_pow,←jacobiSym.mod_left]
  exact jacobiSym.sq_one' (by simpa [Int.gcd_natCast_natCast] using hc)
private def scan (i : I) (m : ℕ) := let L:=List.range (n i)
  ((L.filter fun x => (symbol x (n i)==1)).length,(L.filter (fun x => m.testBit x)).length)
private lemma cf (L : List ℕ) (p : ℕ → Bool) (h : L.Nodup) : (L.filter p).length=(L.toFinset.filter
    (fun x => p x=true)).card := by
  rw [←List.toFinset_card_of_nodup (h.filter p)]; congr 1; ext x; simp
private lemma sizes (i : I) : scan i (smask i)=((positive i).card,(squares i).card) := by
  simp only [scan]; rw [cf _ _ List.nodup_range,cf _ _ List.nodup_range]; congr 1
  · congr 1; ext x; simp [positive,agrees x (n i) (by unfold n; omega) (by unfold n; omega)]
  · congr 1; ext x; simp only [List.toFinset_range,Finset.mem_filter,Finset.mem_range,sqEq]
    exact ⟨And.right,fun h => ⟨Finset.mem_range.mp (Finset.mem_filter.mp (contained i h)).1,h⟩⟩
private def posTabPart0 : Array ℕ := #[1,2,3,6,5,6,4,8,9,6,11,20,9,14,15,10,12,18,12,20,21,12,
    23,42,16,26,20,18,29,30,18,24,
    33,22,35,36,20,30,39,54,41,32,28,44,36,30,36,48,30,50,51,24,53,54,36,56,44,36,48,110,
    40,50,63,42]
private def posTabPart1 : Array ℕ := #[65,54,36,68,69,46,60,56,42,74,75,48,60,78,52,66,81,40,
    83,156,54,86,60,58,89,90,60,72,
    80,54,95,96,48,98,99,66,84,80,66,90,105,70,84,90,72,96,111,120,113,114,60,116,92,78,
    119,120,81,84,108,82,125,110,64,128]
private def posTabPart2 : Array ℕ := #[108,84,131,104,88,134,135,72,100,138,90,140,141,72,120,
    272,96,146,116,90,132,126,100,
    120,153,102,155,156,72,158,140,106,144,120,108,138,165,108,132,168,112,150,147,88,173,
    174,108,176,140,96,179,342,110,144,183,120,156,186,100,168,189,126,191,120]
private def posTabPart3 : Array ℕ := #[126,194,176,130,156,198,108,200,180,108,180,204,136,
    174,164,138,209,210,138,160,180,
    120,215,216,112,198,219,252,221,176,148,224,200,150,144,228,144,230,231,120,233,198,
    156,210,180,156,239,216,132,192,243,162,245,224,120,210,249,166,251,200,156,254,216,
    162]
private def posTabPart4 : Array ℕ := #[204,230,172,260,261,120,240,506,174,240,212,178,210,
    270,180,216,273,180,252,234,144,
    278,252,160,281,224,162,284,285,190,220,288,192,246,260,144,293,270,196,296,192,198,
    299,300,198,220,303,168,276,306,160,308,309,198,264,500,180,288,315,210,252,252,210,
    320]
private def posTabPart5 : Array ℕ := #[321,168,323,290,180,326,260,216,329,330,192,216,308,
    222,300,336,180,338,288,226,341,
    272,228,312,345,180,276,320,232,350,324,184,300,354,234,330,240,238,359,306,240,280,
    363,486,336,366,168,330,369,216,371,296,246,318,375,250,300,378,220,380,324,192,348,
    384]
private def posTabPart6 : Array ℕ := #[256,386,300,216,360,350,252,312,393,262,336,360,208,
    398,368,264,360,264,268,404,405,
    270,324,378,216,410,411,200,413,414,276,336,332,270,419,812,280,312,330,282,396,426,
    216,428,429,240,431,344,272,390,396,288,300,438,292,440,441,232,443,378,270,414,356,
    264]
private def posTabPart7 : Array ℕ := #[420,416,252,360,453,300,455,410,240,390,459,306,420,
    360,306,464,378,310,320,468,312,
    470,440,216,473,432,316,476,380,280,408,930,318,384,483,288,485,414,240,488,440,324,
    491,392,276,462,495,330,396,498,324,360,464,264,468,504,336,506,336,336,509,510,300]
private def posTab (n : ℕ) : ℕ := ((#[posTabPart0,posTabPart1,posTabPart2,posTabPart3,
    posTabPart4,posTabPart5,posTabPart6,
    posTabPart7] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def sqTabPart0 : Array ℕ := #[1,2,3,3,5,6,2,8,9,3,11,10,9,14,15,5,6,18,6,20,21,6,23,
    21,8,26,10,9,29,30,9,12,33,11,
    35,36,10,15,39,27,41,16,14,44,18,15,18,48,15,50,51,6,53,54,18,56,22,18,24,55,20,50,63,
    21]
private def sqTabPart1 : Array ℕ := #[65,27,18,68,69,23,30,28,21,74,75,24,30,78,26,33,81,10,
    83,78,27,86,30,29,89,90,30,36,
    40,27,95,96,12,98,99,33,42,40,33,45,105,35,42,45,36,48,111,30,113,114,15,116,46,39,
    119,120,81,42,54,41,125,55,16,128]
private def sqTabPart2 : Array ℕ := #[54,42,131,52,44,134,135,18,50,138,45,140,141,18,60,136,
    48,146,58,45,66,63,50,60,153,
    51,155,156,18,158,70,53,72,60,54,69,165,54,66,168,56,75,147,22,173,174,54,176,70,24,
    179,171,55,72,183,60,78,186,50,84,189,63,191,30]
private def sqTabPart3 : Array ℕ := #[63,194,88,65,78,198,27,200,90,54,90,204,68,87,82,69,209,
    210,69,80,90,30,215,216,28,99,
    219,63,221,88,74,224,100,75,36,228,72,230,231,30,233,99,78,105,90,78,239,108,33,96,
    243,81,245,112,30,105,249,83,251,100,78,254,108,81]
private def sqTabPart4 : Array ℕ := #[102,115,86,260,261,30,120,253,87,120,106,89,105,270,90,
    108,273,90,126,117,36,278,126,
    40,281,112,81,284,285,95,110,288,96,123,130,36,293,135,98,296,48,99,299,300,99,110,
    303,42,138,306,40,308,309,99,132,250,45,144,315,105,126,126,105,320]
private def sqTabPart5 : Array ℕ := #[321,42,323,145,45,326,130,108,329,330,48,54,154,111,150,
    336,90,338,144,113,341,136,
    114,156,345,45,138,160,116,350,162,46,150,354,117,165,60,119,359,153,120,140,363,243,
    168,366,42,165,369,54,371,148,123,159,375,125,150,378,55,380,162,48,174,384]
private def sqTabPart6 : Array ℕ := #[128,386,150,54,180,175,126,156,393,131,168,180,52,398,
    184,132,180,66,134,404,405,135,
    162,189,54,410,411,50,413,414,138,168,166,135,419,406,140,156,165,141,198,426,54,428,
    429,60,431,172,136,195,198,144,150,438,146,440,441,58,443,189,135,207,178,66]
private def sqTabPart7 : Array ℕ := #[210,208,63,180,453,150,455,205,60,195,459,153,210,180,
    153,464,189,155,80,468,156,470,
    220,54,473,216,158,476,190,70,204,465,159,192,483,72,485,207,60,488,220,162,491,196,
    69,231,495,165,198,498,162,90,232,66,234,504,168,506,84,168,509,510,75]
private def sqTab (n : ℕ) : ℕ := ((#[sqTabPart0,sqTabPart1,sqTabPart2,sqTabPart3,sqTabPart4,
    sqTabPart5,sqTabPart6,
    sqTabPart7] : Array (Array ℕ))[n/64]!).getD (n%64) 0
private def cert (i : I) := decide (scan i (smask i)=(posTab i.val,sqTab i.val))
private lemma at0 : ∀ j:Fin 4,cert (Fin.ofNat 511 (0+j.val))=true := by decide +kernel
private lemma at4 : ∀ j:Fin 4,cert (Fin.ofNat 511 (4+j.val))=true := by decide +kernel
private lemma at8 : ∀ j:Fin 4,cert (Fin.ofNat 511 (8+j.val))=true := by decide +kernel
private lemma at12 : ∀ j:Fin 4,cert (Fin.ofNat 511 (12+j.val))=true := by decide +kernel
private lemma at16 : ∀ j:Fin 4,cert (Fin.ofNat 511 (16+j.val))=true := by decide +kernel
private lemma at20 : ∀ j:Fin 4,cert (Fin.ofNat 511 (20+j.val))=true := by decide +kernel
private lemma at24 : ∀ j:Fin 4,cert (Fin.ofNat 511 (24+j.val))=true := by decide +kernel
private lemma at28 : ∀ j:Fin 4,cert (Fin.ofNat 511 (28+j.val))=true := by decide +kernel
private lemma at32 : ∀ j:Fin 4,cert (Fin.ofNat 511 (32+j.val))=true := by decide +kernel
private lemma at36 : ∀ j:Fin 4,cert (Fin.ofNat 511 (36+j.val))=true := by decide +kernel
private lemma at40 : ∀ j:Fin 4,cert (Fin.ofNat 511 (40+j.val))=true := by decide +kernel
private lemma at44 : ∀ j:Fin 4,cert (Fin.ofNat 511 (44+j.val))=true := by decide +kernel
private lemma at48 : ∀ j:Fin 4,cert (Fin.ofNat 511 (48+j.val))=true := by decide +kernel
private lemma at52 : ∀ j:Fin 4,cert (Fin.ofNat 511 (52+j.val))=true := by decide +kernel
private lemma at56 : ∀ j:Fin 4,cert (Fin.ofNat 511 (56+j.val))=true := by decide +kernel
private lemma at60 : ∀ j:Fin 4,cert (Fin.ofNat 511 (60+j.val))=true := by decide +kernel
private lemma at64 : ∀ j:Fin 4,cert (Fin.ofNat 511 (64+j.val))=true := by decide +kernel
private lemma at68 : ∀ j:Fin 4,cert (Fin.ofNat 511 (68+j.val))=true := by decide +kernel
private lemma at72 : ∀ j:Fin 4,cert (Fin.ofNat 511 (72+j.val))=true := by decide +kernel
private lemma at76 : ∀ j:Fin 4,cert (Fin.ofNat 511 (76+j.val))=true := by decide +kernel
private lemma at80 : ∀ j:Fin 4,cert (Fin.ofNat 511 (80+j.val))=true := by decide +kernel
private lemma at84 : ∀ j:Fin 4,cert (Fin.ofNat 511 (84+j.val))=true := by decide +kernel
private lemma at88 : ∀ j:Fin 4,cert (Fin.ofNat 511 (88+j.val))=true := by decide +kernel
private lemma at92 : ∀ j:Fin 4,cert (Fin.ofNat 511 (92+j.val))=true := by decide +kernel
private lemma at96 : ∀ j:Fin 4,cert (Fin.ofNat 511 (96+j.val))=true := by decide +kernel
private lemma at100 : ∀ j:Fin 4,cert (Fin.ofNat 511 (100+j.val))=true := by decide +kernel
private lemma at104 : ∀ j:Fin 4,cert (Fin.ofNat 511 (104+j.val))=true := by decide +kernel
private lemma at108 : ∀ j:Fin 4,cert (Fin.ofNat 511 (108+j.val))=true := by decide +kernel
private lemma at112 : ∀ j:Fin 4,cert (Fin.ofNat 511 (112+j.val))=true := by decide +kernel
private lemma at116 : ∀ j:Fin 4,cert (Fin.ofNat 511 (116+j.val))=true := by decide +kernel
private lemma at120 : ∀ j:Fin 4,cert (Fin.ofNat 511 (120+j.val))=true := by decide +kernel
private lemma at124 : ∀ j:Fin 4,cert (Fin.ofNat 511 (124+j.val))=true := by decide +kernel
private lemma at128 : ∀ j:Fin 4,cert (Fin.ofNat 511 (128+j.val))=true := by decide +kernel
private lemma at132 : ∀ j:Fin 4,cert (Fin.ofNat 511 (132+j.val))=true := by decide +kernel
private lemma at136 : ∀ j:Fin 4,cert (Fin.ofNat 511 (136+j.val))=true := by decide +kernel
private lemma at140 : ∀ j:Fin 4,cert (Fin.ofNat 511 (140+j.val))=true := by decide +kernel
private lemma at144 : ∀ j:Fin 4,cert (Fin.ofNat 511 (144+j.val))=true := by decide +kernel
private lemma at148 : ∀ j:Fin 4,cert (Fin.ofNat 511 (148+j.val))=true := by decide +kernel
private lemma at152 : ∀ j:Fin 4,cert (Fin.ofNat 511 (152+j.val))=true := by decide +kernel
private lemma at156 : ∀ j:Fin 4,cert (Fin.ofNat 511 (156+j.val))=true := by decide +kernel
private lemma at160 : ∀ j:Fin 4,cert (Fin.ofNat 511 (160+j.val))=true := by decide +kernel
private lemma at164 : ∀ j:Fin 4,cert (Fin.ofNat 511 (164+j.val))=true := by decide +kernel
private lemma at168 : ∀ j:Fin 4,cert (Fin.ofNat 511 (168+j.val))=true := by decide +kernel
private lemma at172 : ∀ j:Fin 4,cert (Fin.ofNat 511 (172+j.val))=true := by decide +kernel
private lemma at176 : ∀ j:Fin 4,cert (Fin.ofNat 511 (176+j.val))=true := by decide +kernel
private lemma at180 : ∀ j:Fin 4,cert (Fin.ofNat 511 (180+j.val))=true := by decide +kernel
private lemma at184 : ∀ j:Fin 4,cert (Fin.ofNat 511 (184+j.val))=true := by decide +kernel
private lemma at188 : ∀ j:Fin 4,cert (Fin.ofNat 511 (188+j.val))=true := by decide +kernel
private lemma at192 : ∀ j:Fin 4,cert (Fin.ofNat 511 (192+j.val))=true := by decide +kernel
private lemma at196 : ∀ j:Fin 4,cert (Fin.ofNat 511 (196+j.val))=true := by decide +kernel
private lemma at200 : ∀ j:Fin 4,cert (Fin.ofNat 511 (200+j.val))=true := by decide +kernel
private lemma at204 : ∀ j:Fin 4,cert (Fin.ofNat 511 (204+j.val))=true := by decide +kernel
private lemma at208 : ∀ j:Fin 4,cert (Fin.ofNat 511 (208+j.val))=true := by decide +kernel
private lemma at212 : ∀ j:Fin 4,cert (Fin.ofNat 511 (212+j.val))=true := by decide +kernel
private lemma at216 : ∀ j:Fin 4,cert (Fin.ofNat 511 (216+j.val))=true := by decide +kernel
private lemma at220 : ∀ j:Fin 4,cert (Fin.ofNat 511 (220+j.val))=true := by decide +kernel
private lemma at224 : ∀ j:Fin 4,cert (Fin.ofNat 511 (224+j.val))=true := by decide +kernel
private lemma at228 : ∀ j:Fin 4,cert (Fin.ofNat 511 (228+j.val))=true := by decide +kernel
private lemma at232 : ∀ j:Fin 4,cert (Fin.ofNat 511 (232+j.val))=true := by decide +kernel
private lemma at236 : ∀ j:Fin 4,cert (Fin.ofNat 511 (236+j.val))=true := by decide +kernel
private lemma at240 : ∀ j:Fin 4,cert (Fin.ofNat 511 (240+j.val))=true := by decide +kernel
private lemma at244 : ∀ j:Fin 4,cert (Fin.ofNat 511 (244+j.val))=true := by decide +kernel
private lemma at248 : ∀ j:Fin 4,cert (Fin.ofNat 511 (248+j.val))=true := by decide +kernel
private lemma at252 : ∀ j:Fin 4,cert (Fin.ofNat 511 (252+j.val))=true := by decide +kernel
private lemma at256 : ∀ j:Fin 4,cert (Fin.ofNat 511 (256+j.val))=true := by decide +kernel
private lemma at260 : ∀ j:Fin 4,cert (Fin.ofNat 511 (260+j.val))=true := by decide +kernel
private lemma at264 : ∀ j:Fin 4,cert (Fin.ofNat 511 (264+j.val))=true := by decide +kernel
private lemma at268 : ∀ j:Fin 4,cert (Fin.ofNat 511 (268+j.val))=true := by decide +kernel
private lemma at272 : ∀ j:Fin 4,cert (Fin.ofNat 511 (272+j.val))=true := by decide +kernel
private lemma at276 : ∀ j:Fin 4,cert (Fin.ofNat 511 (276+j.val))=true := by decide +kernel
private lemma at280 : ∀ j:Fin 4,cert (Fin.ofNat 511 (280+j.val))=true := by decide +kernel
private lemma at284 : ∀ j:Fin 4,cert (Fin.ofNat 511 (284+j.val))=true := by decide +kernel
private lemma at288 : ∀ j:Fin 4,cert (Fin.ofNat 511 (288+j.val))=true := by decide +kernel
private lemma at292 : ∀ j:Fin 4,cert (Fin.ofNat 511 (292+j.val))=true := by decide +kernel
private lemma at296 : ∀ j:Fin 4,cert (Fin.ofNat 511 (296+j.val))=true := by decide +kernel
private lemma at300 : ∀ j:Fin 4,cert (Fin.ofNat 511 (300+j.val))=true := by decide +kernel
private lemma at304 : ∀ j:Fin 4,cert (Fin.ofNat 511 (304+j.val))=true := by decide +kernel
private lemma at308 : ∀ j:Fin 4,cert (Fin.ofNat 511 (308+j.val))=true := by decide +kernel
private lemma at312 : ∀ j:Fin 4,cert (Fin.ofNat 511 (312+j.val))=true := by decide +kernel
private lemma at316 : ∀ j:Fin 4,cert (Fin.ofNat 511 (316+j.val))=true := by decide +kernel
private lemma at320 : ∀ j:Fin 4,cert (Fin.ofNat 511 (320+j.val))=true := by decide +kernel
private lemma at324 : ∀ j:Fin 4,cert (Fin.ofNat 511 (324+j.val))=true := by decide +kernel
private lemma at328 : ∀ j:Fin 4,cert (Fin.ofNat 511 (328+j.val))=true := by decide +kernel
private lemma at332 : ∀ j:Fin 4,cert (Fin.ofNat 511 (332+j.val))=true := by decide +kernel
private lemma at336 : ∀ j:Fin 4,cert (Fin.ofNat 511 (336+j.val))=true := by decide +kernel
private lemma at340 : ∀ j:Fin 4,cert (Fin.ofNat 511 (340+j.val))=true := by decide +kernel
private lemma at344 : ∀ j:Fin 4,cert (Fin.ofNat 511 (344+j.val))=true := by decide +kernel
private lemma at348 : ∀ j:Fin 4,cert (Fin.ofNat 511 (348+j.val))=true := by decide +kernel
private lemma at352 : ∀ j:Fin 4,cert (Fin.ofNat 511 (352+j.val))=true := by decide +kernel
private lemma at356 : ∀ j:Fin 4,cert (Fin.ofNat 511 (356+j.val))=true := by decide +kernel
private lemma at360 : ∀ j:Fin 4,cert (Fin.ofNat 511 (360+j.val))=true := by decide +kernel
private lemma at364 : ∀ j:Fin 4,cert (Fin.ofNat 511 (364+j.val))=true := by decide +kernel
private lemma at368 : ∀ j:Fin 4,cert (Fin.ofNat 511 (368+j.val))=true := by decide +kernel
private lemma at372 : ∀ j:Fin 4,cert (Fin.ofNat 511 (372+j.val))=true := by decide +kernel
private lemma at376 : ∀ j:Fin 4,cert (Fin.ofNat 511 (376+j.val))=true := by decide +kernel
private lemma at380 : ∀ j:Fin 4,cert (Fin.ofNat 511 (380+j.val))=true := by decide +kernel
private lemma at384 : ∀ j:Fin 4,cert (Fin.ofNat 511 (384+j.val))=true := by decide +kernel
private lemma at388 : ∀ j:Fin 4,cert (Fin.ofNat 511 (388+j.val))=true := by decide +kernel
private lemma at392 : ∀ j:Fin 4,cert (Fin.ofNat 511 (392+j.val))=true := by decide +kernel
private lemma at396 : ∀ j:Fin 4,cert (Fin.ofNat 511 (396+j.val))=true := by decide +kernel
private lemma at400 : ∀ j:Fin 4,cert (Fin.ofNat 511 (400+j.val))=true := by decide +kernel
private lemma at404 : ∀ j:Fin 4,cert (Fin.ofNat 511 (404+j.val))=true := by decide +kernel
private lemma at408 : ∀ j:Fin 4,cert (Fin.ofNat 511 (408+j.val))=true := by decide +kernel
private lemma at412 : ∀ j:Fin 4,cert (Fin.ofNat 511 (412+j.val))=true := by decide +kernel
private lemma at416 : ∀ j:Fin 4,cert (Fin.ofNat 511 (416+j.val))=true := by decide +kernel
private lemma at420 : ∀ j:Fin 4,cert (Fin.ofNat 511 (420+j.val))=true := by decide +kernel
private lemma at424 : ∀ j:Fin 4,cert (Fin.ofNat 511 (424+j.val))=true := by decide +kernel
private lemma at428 : ∀ j:Fin 4,cert (Fin.ofNat 511 (428+j.val))=true := by decide +kernel
private lemma at432 : ∀ j:Fin 4,cert (Fin.ofNat 511 (432+j.val))=true := by decide +kernel
private lemma at436 : ∀ j:Fin 4,cert (Fin.ofNat 511 (436+j.val))=true := by decide +kernel
private lemma at440 : ∀ j:Fin 4,cert (Fin.ofNat 511 (440+j.val))=true := by decide +kernel
private lemma at444 : ∀ j:Fin 4,cert (Fin.ofNat 511 (444+j.val))=true := by decide +kernel
private lemma at448 : ∀ j:Fin 4,cert (Fin.ofNat 511 (448+j.val))=true := by decide +kernel
private lemma at452 : ∀ j:Fin 4,cert (Fin.ofNat 511 (452+j.val))=true := by decide +kernel
private lemma at456 : ∀ j:Fin 4,cert (Fin.ofNat 511 (456+j.val))=true := by decide +kernel
private lemma at460 : ∀ j:Fin 4,cert (Fin.ofNat 511 (460+j.val))=true := by decide +kernel
private lemma at464 : ∀ j:Fin 4,cert (Fin.ofNat 511 (464+j.val))=true := by decide +kernel
private lemma at468 : ∀ j:Fin 4,cert (Fin.ofNat 511 (468+j.val))=true := by decide +kernel
private lemma at472 : ∀ j:Fin 4,cert (Fin.ofNat 511 (472+j.val))=true := by decide +kernel
private lemma at476 : ∀ j:Fin 4,cert (Fin.ofNat 511 (476+j.val))=true := by decide +kernel
private lemma at480 : ∀ j:Fin 4,cert (Fin.ofNat 511 (480+j.val))=true := by decide +kernel
private lemma at484 : ∀ j:Fin 4,cert (Fin.ofNat 511 (484+j.val))=true := by decide +kernel
private lemma at488 : ∀ j:Fin 4,cert (Fin.ofNat 511 (488+j.val))=true := by decide +kernel
private lemma at492 : ∀ j:Fin 4,cert (Fin.ofNat 511 (492+j.val))=true := by decide +kernel
private lemma at496 : ∀ j:Fin 4,cert (Fin.ofNat 511 (496+j.val))=true := by decide +kernel
private lemma at500 : ∀ j:Fin 4,cert (Fin.ofNat 511 (500+j.val))=true := by decide +kernel
private lemma at504 : ∀ j:Fin 4,cert (Fin.ofNat 511 (504+j.val))=true := by decide +kernel
private lemma at508 : ∀ j:Fin 3,cert (Fin.ofNat 511 (508+j.val))=true := by decide +kernel
/-- If the `m` consecutive indices from `s` on (reduced modulo 511) all pass the check `cert`,
then so does every index `i` with `s ≤ i` and `i < s + m`. -/
private lemma cert_of_block {s m : ℕ} (block : ∀ j : Fin m, cert (Fin.ofNat 511 (s + j.val)) = true)
    (i : I) (low : s ≤ i.val) (high : i.val < s + m) : cert i = true := by
  have e : Fin.ofNat 511 (s + (i.val - s)) = i := by apply Fin.ext; dsimp [Fin.ofNat]; omega
  exact e ▸ block ⟨i.val - s, by omega⟩
/-- For every `q < 127`, the four indices `4 * q + j` with `j < 4` pass the check `cert`;
these blocks cover the indices below 508. -/
private lemma cert_blocks (q : Fin 127) :
    ∀ j : Fin 4, cert (Fin.ofNat 511 (4 * q.val + j.val)) = true := by
  fin_cases q
  exacts [at0,at4,at8,at12,at16,at20,at24,at28,at32,at36,at40,at44,at48,at52,at56,at60,at64,at68,
    at72,at76,at80,at84,at88,at92,at96,at100,at104,at108,at112,at116,at120,at124,at128,at132,
    at136,at140,at144,at148,at152,at156,at160,at164,at168,at172,at176,at180,at184,at188,at192,
    at196,at200,at204,at208,at212,at216,at220,at224,at228,at232,at236,at240,at244,at248,at252,
    at256,at260,at264,at268,at272,at276,at280,at284,at288,at292,at296,at300,at304,at308,at312,
    at316,at320,at324,at328,at332,at336,at340,at344,at348,at352,at356,at360,at364,at368,at372,
    at376,at380,at384,at388,at392,at396,at400,at404,at408,at412,at416,at420,at424,at428,at432,
    at436,at440,at444,at448,at452,at456,at460,at464,at468,at472,at476,at480,at484,at488,at492,
    at496,at500,at504]
private lemma tab (i : I) : ((positive i).card,(squares i).card)=(posTab i.val,sqTab i.val) := by
  rw [←sizes]; apply of_decide_eq_true; change cert i=true
  by_cases h : i.val < 508
  · exact cert_of_block (cert_blocks ⟨i.val / 4, by omega⟩) i (by dsimp; omega) (by dsimp; omega)
  · exact cert_of_block at508 i (by omega) (by omega)
private lemma eqP : (fun i:I => (positive i).card)=(fun i:I => posTab i.val) :=
    funext fun i => congrArg Prod.fst (tab i)
private lemma eqS : (fun i:I => (squares i).card)=(fun i:I => sqTab i.val) :=
    funext fun i => congrArg Prod.snd (tab i)
/-- The number of residues modulo `n i` with Jacobi symbol $+1$ that are not squares of unit
residues. -/
public def missing (i : I) := (positive i \ squares i).card
private lemma eqM : missing=(fun i:I => posTab i.val-sqTab i.val) := by
  funext i; rw [missing,Finset.card_sdiff_of_subset (contained i),congrFun eqP i,congrFun eqS i]
end SteinJacobi
open SteinJacobi

/-- **Positive Jacobi symbols on nonsquares through modulus 1023.**
For each of the 511 odd integers $3\le n\le1023$, let $J_n$ be the unit residues of
Jacobi symbol $+1$, and $S_n$ the squares of unit residues. Then $S_n\subseteq J_n$.
The ratios $|J_n|/|S_n|=1,2,4$ occur at 175, 276 and 60 moduli respectively. There are
36825 pairs $(n,a)$ with $a\in J_n\setminus S_n$. The greatest number at one modulus is
465, attained only at $n=961$, with 930 positive symbols and 465 squares. The counts
refine the exercise asking for a positive Jacobi symbol on a nonsquare.

Source: The underlying problem is posed as an exercise in William Stein,
*Elementary Number Theory: Primes, Congruences, and Secrets*, version of January 23, 2017,
[Exercise 4.9(a,b), p. 91](https://wstein.org/ent/ent.pdf#page=98). -/
public theorem positive_jacobi_symbols_on_nonsquares_through_modulus_1023 :
    (∀ i:I,squares i ⊆ positive i) ∧ (∀ z:Fin 3,(Finset.univ.filter (fun i:I =>
      (positive i).card=2^z.val*(squares i).card)).card=(![175,276,60]:Fin 3 → ℕ) z) ∧
    (∑ i:I,missing i)=36825 ∧ (∀ i:I,missing i≤465 ∧ (missing i=465 ↔ n i=961)) ∧
    ((positive 479).card,(squares 479).card)=(930,465) := by
  refine ⟨contained,?_,?_,?_,tab 479 |>.trans (by decide +kernel)⟩
  · intro z; have e : ∀ i:I,(positive i).card=posTab i.val := congrFun eqP
    have f : ∀ i:I,(squares i).card=sqTab i.val := congrFun eqS
    simp_rw [e,f]; revert z; decide +kernel
  all_goals rw [eqM]; decide +kernel
end MetaMathlibExt
