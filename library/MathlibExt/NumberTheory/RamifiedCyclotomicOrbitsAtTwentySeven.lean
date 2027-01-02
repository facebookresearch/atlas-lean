/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
namespace StanfordJets
open Polynomial Matrix Function Finset
public abbrev F := ZMod 3
public abbrev I := Fin 18
public abbrev D := Fin 6
public abbrev J (s : I) := Fin (s.val+1)
public abbrev Jet (s : I) := J s → F
public def degree : D → ℕ := ![1,2,3,6,9,18]
public noncomputable def g : F[X] := 1-(1-X)^2
public noncomputable def T (s : I) (v : Jet s) (i : J s) : F :=
  ((Polynomial.ofFn (s.val+1) v).comp g).coeff i.val
public noncomputable def pts (s : I) (d : ℕ) := Nat.card {v : Jet s // minimalPeriod (T s) v = d}
public noncomputable def cycles (s : I) (d : ℕ) := pts s d / d
public def census : I → D → ℕ :=
  ![![3, 0, 0, 0, 0, 0],
    ![3, 3, 0, 0, 0, 0],
    ![9, 9, 0, 0, 0, 0],
    ![9, 9, 0, 9, 0, 0],
    ![9, 9, 6, 33, 0, 0],
    ![9, 36, 6, 105, 0, 0],
    ![9, 36, 24, 339, 0, 0],
    ![9, 36, 24, 1068, 0, 0],
    ![27, 108, 72, 3204, 0, 0],
    ![27, 108, 72, 3204, 0, 2187],
    ![27, 108, 72, 3204, 54, 8721],
    ![27, 108, 72, 9765, 54, 26217],
    ![27, 108, 72, 9765, 216, 85185],
    ![27, 108, 72, 9765, 216, 262332],
    ![27, 108, 234, 29367, 648, 786996],
    ![27, 108, 234, 29367, 648, 2381319],
    ![27, 108, 234, 29367, 2106, 7163559],
    ![27, 351, 234, 88335, 2106, 21492783]]
private abbrev M := Matrix I I F
private def readM (data : Array ℕ) (i j : I) : F := ((data.getD i.val 0 / 3^j.val : ℕ) : F)
private def powersAt0 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def powersAt1 : M := readM #[1,6,15,72,90,567,1026,4941,11502,54189,68283,428652,
    715878,3560436,7982550,38808315,
    51024897,309298662]
private def powersAt2 : M := readM #[1,3,9,30,105,252,819,2844,6813,22140,76869,184194,598644,
    2078217,4960116,16125885,
    55989954,134100279]
private def powersAt3 : M := readM #[1,6,15,78,87,582,1131,4542,11355,59040,59058,413343,
    767871,3248190,8384958,42223428,
    44706906,312900651]
private def powersAt4 : M := readM #[1,3,9,33,93,261,906,2532,7047,24537,68298,190755,661899,
    1848192,5144310,17847723,
    49855029,138713148]
private def powersAt5 : M := readM #[1,6,15,75,102,588,1188,4617,10935,56583,76878,424845,
    839187,3490695,8266860,40395456,
    52626024,301327047]
private def powersAt6 : M := readM #[1,3,9,27,81,243,729,2187,6561,19686,59073,177156,531522,
    1594971,4783212,14351094,
    43064217,129146724]
private def powersAt7 : M := readM #[1,6,15,72,90,567,1026,4941,11502,54195,68307,428667,
    715968,3560778,7983117,38813256,
    51023277,309310164]
private def powersAt8 : M := readM #[1,3,9,30,105,252,819,2844,6813,22143,76893,184203,598749,
    2077896,4960368,16121196,
    55981296,134107092]
private def powersAt9 : M := readM #[1,6,15,78,87,582,1131,4542,11355,59046,59055,413358,
    767715,3247782,8385540,42221166,
    44704635,312912006]
private def powersAt10 : M := readM #[1,3,9,33,93,261,906,2532,7047,24540,68286,190764,661722,
    1848594,5143842,17850228,
    49846206,138719466]
private def powersAt11 : M := readM #[1,6,15,75,102,588,1188,4617,10935,56589,76875,424860,
    839289,3491040,8267448,40393512,
    52623594,301337982]
private def powersAt12 : M := readM #[1,3,9,27,81,243,729,2187,6561,19689,59061,177165,531603,
    1594647,4783455,14353281,
    43055469,129153285]
private def powersAt13 : M := readM #[1,6,15,72,90,567,1026,4941,11502,54192,68295,428673,
    716058,3561093,7982955,38810907,
    51034050,309314376]
private def powersAt14 : M := readM #[1,3,9,30,105,252,819,2844,6813,22146,76881,184212,
    598575,2077818,4960620,16123797,
    55992078,134113905]
private def powersAt15 : M := readM #[1,6,15,78,87,582,1131,4542,11355,59043,59070,413364,
    767793,3248121,8385384,42225456,
    44715990,312916548]
private def powersAt16 : M := readM #[1,3,9,33,93,261,906,2532,7047,24534,68301,190773,661806,
    1848267,5144076,17851752,
    49837356,138706101]
private def powersAt17 : M := readM #[1,6,15,75,102,588,1188,4617,10935,56586,76890,424866,
    839121,3490629,8267280,40391568,
    52615332,301342356]
private def powersAt18 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def powers (n : ℕ) : M := (#[powersAt0,powersAt1,powersAt2,powersAt3,powersAt4,
    powersAt5,powersAt6,powersAt7,
    powersAt8,powersAt9,powersAt10,powersAt11,powersAt12,powersAt13,powersAt14,powersAt15,
    powersAt16,powersAt17,powersAt18] : Array M).getD n 0
private def BAt0 : M := readM #[1,3,9,36,81,405,729,2187,6561,26973,59778,296703,531441,
    1595781,4782969,20194758,
    43046721,215233605]
private def BAt1 : M := readM #[1,3,9,27,81,243,729,2241,6588,19683,59778,178605,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def BAt2 : M := readM #[1,3,9,36,81,423,729,2268,6561,27063,59049,295245,531441,
    1712421,4782969,20314314,
    43046721,220134672]
private def BAt3 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def BAt4 : M := readM #[1,3,9,36,81,423,729,2268,6561,27063,59049,295263,531441,
    1712583,4782969,20314485,
    43046721,220147893]
private def BAt5 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def B : D → M := ![BAt0, BAt1, BAt2, BAt3, BAt4, BAt5]
private def BinvAt0 : M := readM #[1,3,9,45,81,324,729,2187,6561,34263,60507,236196,531441,
    1595052,4782969,24446286,
    43046721,172186884]
private def BinvAt1 : M := readM #[1,3,9,27,81,243,729,2214,6615,19683,60507,177876,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def BinvAt2 : M := readM #[1,3,9,45,81,333,729,2349,6561,34443,59049,236196,531441,
    1653372,4782969,24506064,
    43046721,181811871]
private def BinvAt3 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def BinvAt4 : M := readM #[1,3,9,45,81,333,729,2349,6561,34443,59049,236205,531441,
    1653453,4782969,24506163,
    43046721,181818603]
private def BinvAt5 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def Binv : D → M := ![BinvAt0, BinvAt1, BinvAt2, BinvAt3, BinvAt4, BinvAt5]
private def CmatAt0 : M := readM #[1,3,15,27,81,243,1917,4131,12879,21384,62451,297432,
    1299078,2602530,8035038,14467005,
    51077385,180158499]
private def CmatAt1 : M := readM #[1,3,9,27,216,324,810,5913,8829,21870,160380,240570,591219,
    4709340,11160261,16163388,
    126409329,183347145]
private def CmatAt2 : M := readM #[1,3,15,33,87,249,1032,2193,11184,24597,59049,177147,
    1299132,2244348,8325909,18780066,
    45704169,131088780]
private def CmatAt3 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,157464,236196,531441,
    4251528,6377292,14348907,
    114791256,172186884]
private def CmatAt4 : M := readM #[1,3,15,33,87,249,1032,2193,11184,24603,59055,177153,708648,
    1594329,8326401,17715003,
    44645424,131093403]
private def CmatAt5 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def Cmat : D → M := ![CmatAt0, CmatAt1, CmatAt2, CmatAt3, CmatAt4, CmatAt5]
private def CinvAt0 : M := readM #[1,3,12,27,81,243,1917,4347,9828,21357,65340,238869,1359801,
    2130111,7028505,14414247,
    52618113,215298945]
private def CinvAt1 : M := readM #[1,3,9,27,216,351,837,5940,9477,22815,161109,258174,614763,
    4647483,14213421,16612452,
    124337511,193700403]
private def CinvAt2 : M := readM #[1,3,12,30,84,246,1245,2190,9237,22140,59049,177147,1299138,
    2480334,6909009,16360974,
    47180427,133746528]
private def CinvAt3 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,157464,255879,531441,
    4251528,6908733,14348907,
    114791256,186535791]
private def CinvAt4 : M := readM #[1,3,12,30,84,246,1245,2190,9237,22143,59052,177150,885765,
    1594326,6554685,16298040,
    46237557,132508632]
private def CinvAt5 : M := readM #[1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,
    1594323,4782969,14348907,
    43046721,129140163]
private def Cinv : D → M := ![CinvAt0, CinvAt1, CinvAt2, CinvAt3, CinvAt4, CinvAt5]
private def pivot : D → I → ℕ :=
  ![![18, 1, 4, 3, 6, 5, 14, 7, 10, 9, 12, 11, 18, 13, 16, 15, 18, 17],
    ![18, 3, 4, 11, 6, 7, 14, 9, 10, 18, 12, 13, 18, 15, 16, 18, 18, 18],
    ![18, 1, 10, 3, 12, 5, 18, 7, 16, 9, 18, 11, 18, 13, 18, 15, 18, 17],
    ![18, 9, 10, 18, 12, 13, 18, 15, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18],
    ![18, 1, 18, 3, 18, 5, 18, 7, 18, 9, 18, 11, 18, 13, 18, 15, 18, 17],
    ![18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]]
private def proj (d : D) : M := fun i j => if i.val=pivot d j then 1 else 0
private def low (a : M) := ∀ i j : I, i<j → a i j=0
private instance decLow (a : M) : Decidable (low a) :=
  @Fintype.decidableForallFintype I _ (fun i => @Fintype.decidableForallFintype I _
    (fun j => by
        letI : Decidable (a i j=0) := (inferInstance : DecidableEq F) (a i j) 0
        infer_instance) _) _
private def incl (s : I) : J s ↪ I := Fin.castLEEmb (by omega)
private def cut (s : I) (a : M) := a.submatrix (incl s) (incl s)
private lemma cutMul (s : I) (a b : M) (l : low a) : cut s (a*b) = cut s a * cut s b := by
  ext i j
  change (∑ k : I, a (incl s i) k * b k (incl s j)) = ∑ k : J s, a (incl s i) (incl s k)*b
    (incl s k) (incl s j)
  let f (k : I) := a (incl s i) k*b k (incl s j)
  change ∑ k : I, f k = ∑ k : J s, f (incl s k)
  rw [←Finset.sum_map univ (incl s) f]; symm
  apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx
  have ht : s.val < x.val := by
    by_contra! le; apply hx; exact Finset.mem_map.mpr ⟨⟨x.val,by omega⟩,mem_univ _,Fin.ext rfl⟩
  have hlt : incl s i < x := by change i.val<x.val; omega
  exact mul_eq_zero_of_left (l _ _ hlt) _
private lemma cutOne (s : I) : cut s 1=1 := by
  ext i j; simp [cut,Matrix.one_apply,(incl s).injective.eq_iff]
private lemma cutAdd (s : I) (a b : M) : cut s (a+b)=cut s a+cut s b := rfl
private def same (a b : M) := ∀ i j : I, a i j = b i j
private instance decSame (a b : M) : Decidable (same a b) :=
  @Fintype.decidableForallFintype I _ (fun i => @Fintype.decidableForallFintype I _
    (fun j => (inferInstance : DecidableEq F) (a i j) (b i j)) _) _
private lemma lowPow : low (powers 1) := by decide +kernel
private lemma first : powers 0 = 1 := Matrix.ext (by decide +kernel : same (powers 0) 1)
private lemma last : powers 18 = 1 := Matrix.ext (by decide +kernel : same (powers 18) 1)
private def next (n : ℕ) := same (powers (n+1)) (powers 1 * powers n)
private instance decNext (n : ℕ) : Decidable (next n) := by unfold next; infer_instance
private lemma next0 : next 0 := by decide +kernel
private lemma next1 : next 1 := by decide +kernel
private lemma next2 : next 2 := by decide +kernel
private lemma next3 : next 3 := by decide +kernel
private lemma next4 : next 4 := by decide +kernel
private lemma next5 : next 5 := by decide +kernel
private lemma next6 : next 6 := by decide +kernel
private lemma next7 : next 7 := by decide +kernel
private lemma next8 : next 8 := by decide +kernel
private lemma next9 : next 9 := by decide +kernel
private lemma next10 : next 10 := by decide +kernel
private lemma next11 : next 11 := by decide +kernel
private lemma next12 : next 12 := by decide +kernel
private lemma next13 : next 13 := by decide +kernel
private lemma next14 : next 14 := by decide +kernel
private lemma next15 : next 15 := by decide +kernel
private lemma next16 : next 16 := by decide +kernel
private lemma next17 : next 17 := by decide +kernel
private lemma iterPow (n : ℕ) (h : n < 18) : powers (n+1) = powers 1 * powers n := by
  apply Matrix.ext; interval_cases n <;> first
    | exact next0
    | exact next1
    | exact next2
    | exact next3
    | exact next4
    | exact next5
    | exact next6
    | exact next7
    | exact next8
    | exact next9
    | exact next10
    | exact next11
    | exact next12
    | exact next13
    | exact next14
    | exact next15
    | exact next16
    | exact next17
private def ent (i j : ℕ) := powers 1 (Fin.ofNat 18 i) (Fin.ofNat 18 j)
private def rule (j i : ℕ) := ent i (j+1) = if i=0 then 0 else
  2*ent (i-1) j - (if i=1 then 0 else ent (i-2) j)
private instance decRule (j i : ℕ) : Decidable (rule j i) := by unfold rule; infer_instance
private lemma powerCoeff (j i : ℕ) (bound : j < 18) (hi : i < 18) : (g^j).coeff i = ent i j := by
  induction j generalizing i with
  | zero =>
    simp only [pow_zero,Polynomial.coeff_one]; exact (by decide +kernel : ∀ t : I,
      (if t.val=0 then (1 : F) else 0) = ent t.val 0) ⟨i,hi⟩
  | succ j ih =>
    have recurrence : rule j i := (by decide +kernel : ∀ j : Fin 17, ∀ i : I, rule j.val i.val)
      ⟨j,by omega⟩ ⟨i,hi⟩
    change ent i (j+1) = _ at recurrence; rw [recurrence]
    have gp : g^(j+1) = C 2 * (g^j*X) - (g^j*X)*X := by
      rw [pow_succ]; unfold g; simp only [map_ofNat]; ring
    rw [gp,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp [Polynomial.coeff_mul_X,ih 0 (by omega) (by omega)]
      | succ i => simp [Polynomial.coeff_mul_X,ih (i+1) (by omega) (by omega),ih i (by omega)
        (by omega)]
private lemma matAt (s : I) (v : Jet s) : T s v = (cut s (powers 1)) *ᵥ v := by
  funext i; unfold T
  rw [Polynomial.ofFn_eq_sum_monomial,Polynomial.sum_comp,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl; intro j _
  rw [← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,
    Polynomial.coeff_C_mul]
  rw [powerCoeff j.val i.val (by omega) (by omega),mul_comm]
  apply congrArg (fun z => z*v j); unfold ent cut
  have el (k : J s) : Fin.ofNat 18 k.val = incl s k := by
    apply Fin.ext; change k.val%18=k.val; exact Nat.mod_eq_of_lt (by omega)
  rw [el,el]; rfl
private lemma iter (s : I) (n : ℕ) (h : n ≤ 18) (v : Jet s) :
    (T s)^[n] v = cut s (powers n) *ᵥ v := by
  induction n with
  | zero => simp [first,cutOne]
  | succ n ih => rw [Function.iterate_succ_apply',matAt,ih (by omega),Matrix.mulVec_mulVec,
      iterPow n (by omega),cutMul _ _ _ lowPow]
private def cert (d : D) :=
  low (B d) ∧ low (Binv d) ∧ low (Cmat d) ∧ low (Cinv d) ∧ low (powers (degree d)) ∧
  same (B d * Binv d) 1 ∧ same (Binv d * B d) 1 ∧ same (Cinv d * Cmat d) 1 ∧
  same (powers (degree d) * B d) (B d + Cmat d * proj d) ∧
  (∀ i j : I, pivot d i < 18 → pivot d i=pivot d j → i=j)
private instance decCert (d : D) : Decidable (cert d) := by unfold cert; infer_instance
private lemma ci0 : cert 0 := by decide +kernel
private lemma ci1 : cert 1 := by decide +kernel
private lemma ci2 : cert 2 := by decide +kernel
private lemma ci3 : cert 3 := by decide +kernel
private lemma ci4 : cert 4 := by decide +kernel
private lemma ci5 : cert 5 := by decide +kernel
private lemma certificates (d : D) : cert d := by
  fin_cases d <;> first | exact ci0 | exact ci1 | exact ci2 | exact ci3 | exact ci4 | exact ci5
private lemma free_criterion (s : I) (d : D) (v : Jet s) : cut s (proj d) *ᵥ v = 0 ↔
    ∀ j : J s, pivot d (incl s j) < s.val+1 → v j=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,inj⟩ := certificates d
  constructor
  · intro z j hj
    let i : J s := ⟨pivot d (incl s j),hj⟩
    have y := congrFun z i
    change (∑ k : J s, proj d (incl s i) (incl s k)*v k)=0 at y
    rw [Finset.sum_eq_single j] at y
    · simpa [proj,i,incl] using y
    · intro k _ kne; have e : pivot d (incl s j) ≠ pivot d (incl s k) := by
        intro eq; exact kne ((incl s).injective (inj _ _ (by omega) eq)).symm
      simp only [incl, Fin.castLEEmb_apply, ne_eq, proj, Fin.castLE_mk, ite_mul, one_mul,
        zero_mul, ite_eq_right_iff, i] at e ⊢
      exact fun h => (e h).elim
    · simp
  · intro z; funext i; change (∑ j, cut s (proj d) i j*v j) = 0
    apply Finset.sum_eq_zero; intro j _
    change (if (incl s i).val=pivot d (incl s j) then (1:F) else 0)*v j=0
    split
    · rename_i e; have h : (incl s i).val < s.val+1 := i.isLt; rw [z j (by omega),mul_zero]
    · rw [zero_mul]
private abbrev free (s : I) (d : D) := {j : J s // s.val+1 ≤ pivot d (incl s j)}
private def extend (s : I) (d : D) (f : free s d → F) (j : J s) : F :=
  if h : s.val+1 ≤ pivot d (incl s j) then f ⟨j,h⟩ else 0
private lemma fixTest (s : I) (d : D) (v : Jet s) :
    (T s)^[degree d] (cut s (B d) *ᵥ v) = cut s (B d) *ᵥ v ↔ cut s (proj d) *ᵥ v=0 := by
  obtain ⟨_,_,c,ci,p,_,_,inv,rel,_⟩ := certificates d
  have h := congrArg (cut s) (Matrix.ext rel)
  rw [cutMul _ _ _ p,cutAdd,cutMul _ _ _ c] at h
  have inv' := congrArg (cut s) (Matrix.ext inv); rw [cutMul _ _ _ ci,cutOne] at inv'
  rw [iter _ _ ((by decide : ∀ j : D, degree j ≤ 18) d),Matrix.mulVec_mulVec,h,Matrix.add_mulVec,
    ←Matrix.mulVec_mulVec,add_eq_left]; constructor
  · intro eq; have e := congrArg (fun x => cut s (Cinv d) *ᵥ x) eq
    change cut s (Cinv d) *ᵥ (cut s (Cmat d) *ᵥ (cut s (proj d) *ᵥ v)) = cut s (Cinv d) *ᵥ 0 at e
    rw [Matrix.mulVec_mulVec,inv',Matrix.one_mulVec,Matrix.mulVec_zero] at e; exact e
  · intro eq; rw [eq,Matrix.mulVec_zero]
private noncomputable def fixedEquiv (s : I) (d : D) :
    {v : Jet s // (T s)^[degree d] v=v} ≃ (free s d → F) := by
  obtain ⟨b,bi,_,_,_,r,l,_,_,_⟩ := certificates d
  have rb := congrArg (cut s) (Matrix.ext r); rw [cutMul _ _ _ b,cutOne] at rb
  have lb := congrArg (cut s) (Matrix.ext l); rw [cutMul _ _ _ bi,cutOne] at lb
  refine { toFun := fun v j => (cut s (Binv d) *ᵥ v.val) j.val
           invFun := fun f => ⟨cut s (B d) *ᵥ extend s d f,?inv⟩
           left_inv := ?left
           right_inv := ?right }
  case inv =>
    apply (fixTest ..).mpr; apply (free_criterion ..).mpr; intro j h
    simp [extend,not_le.mpr h]
  case right => intro f; funext j; simp [Matrix.mulVec_mulVec,lb,extend,j.property]
  case left =>
    intro v; apply Subtype.ext
    let x := cut s (Binv d) *ᵥ v.val
    have recover : cut s (B d) *ᵥ x=v.val := by simp [x,Matrix.mulVec_mulVec,rb]
    have eq : (T s)^[degree d] (cut s (B d) *ᵥ x) = cut s (B d) *ᵥ x := by
      rw [recover]; exact v.property
    have h := (free_criterion ..).mp ((fixTest ..).mp eq)
    change cut s (B d) *ᵥ extend s d (fun j => x j.val) = v.val
    apply Eq.trans _ recover; congr 1; funext j; unfold extend; split
    · rfl
    · rename_i nh; exact (h j (by omega)).symm
private def dim (s : I) (d : D) := (univ.filter (fun j : J s => s.val+1 ≤ pivot d (incl s j))).card
private noncomputable def fixed (s : I) (n : ℕ) := Nat.card {v : Jet s // (T s)^[n] v=v}
private lemma fixedCount (s : I) (d : D) : fixed s (degree d) = 3^(dim s d) := by
  rw [fixed,Nat.card_congr (fixedEquiv s d),Nat.card_fun]
  have a : Nat.card (free s d) = dim s d := by
    rw [free,dim,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [a,Nat.card_eq_fintype_card,ZMod.card]
private lemma fix_sum (s : I) (n : ℕ) (hn : n ≠ 0) : fixed s n = ∑ k ∈ n.divisors, pts s k := by
  classical
  unfold fixed pts; simp_rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter]; congr 1; apply Finset.filter_congr; intro v _
  rw [Nat.mem_divisors]; change IsPeriodicPt (T s) n v ↔ _
  simp [Function.isPeriodicPt_iff_minimalPeriod_dvd,hn]
private lemma slab (s : I) (d : D) : ∑ n ∈ (degree d).divisors, pts s n = 3^(dim s d) :=
  (fix_sum s (degree d) ((by decide : ∀ j : D, degree j ≠ 0) d)).symm.trans (fixedCount s d)
private lemma exhaust (s : I) (v : Jet s) : minimalPeriod (T s) v ∣ 18 := by
  apply Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
  change (T s)^[18] v=v; rw [iter _ _ (by decide),last,cutOne,Matrix.one_mulVec]
private lemma rel0 (s : I) : pts s 1 = 1*census s 0 := by
  have h := slab s 0
  have q : (degree (0:D)).divisors = ({1} : Finset ℕ) := by decide +kernel
  rw [q] at h
  have v := (by decide +kernel : ∀ s : I, 3^dim s 0 = 1*census s 0) s
  rw [v] at h; simp at h; omega
private lemma rel1 (s : I) : pts s 1 + pts s 2 = 1*census s 0 + 2*census s 1 := by
  have h := slab s 1
  have q : (degree (1:D)).divisors = ({1, 2} : Finset ℕ) := by decide +kernel
  rw [q] at h
  have v := (by decide +kernel : ∀ s : I, 3^dim s 1 = 1*census s 0 + 2*census s 1) s
  rw [v] at h; simp at h; omega
private lemma rel2 (s : I) : pts s 1 + pts s 3 = 1*census s 0 + 3*census s 2 := by
  have h := slab s 2
  have q : (degree (2:D)).divisors = ({1, 3} : Finset ℕ) := by decide +kernel
  rw [q] at h
  have v := (by decide +kernel : ∀ s : I, 3^dim s 2 = 1*census s 0 + 3*census s 2) s
  rw [v] at h; simp at h; omega
private lemma rel3 (s : I) : pts s 1 + pts s 2 + pts s 3 + pts s 6 = 1*census s 0 + 2*census
    s 1 + 3*census s 2 + 6*census s 3 := by
  have h := slab s 3
  have q : (degree (3:D)).divisors = ({1, 2, 3, 6} : Finset ℕ) := by decide +kernel
  rw [q] at h
  have v := (by decide +kernel : ∀ s : I, 3^dim s 3 = 1*census s 0 + 2*census s 1 + 3*census
    s 2 + 6*census s 3) s
  rw [v] at h; simp at h; omega
private lemma rel4 (s : I) : pts s 1 + pts s 3 + pts s 9 = 1*census s 0 + 3*census s 2 +
    9*census s 4 := by
  have h := slab s 4
  have q : (degree (4:D)).divisors = ({1, 3, 9} : Finset ℕ) := by decide +kernel
  rw [q] at h
  have v := (by decide +kernel : ∀ s : I, 3^dim s 4 = 1*census s 0 + 3*census s 2 + 9*census s 4) s
  rw [v] at h; simp at h; omega
private lemma rel5 (s : I) : pts s 1 + pts s 2 + pts s 3 + pts s 6 + pts s 9 + pts s 18 =
    1*census s 0 + 2*census s 1 + 3*census s 2 + 6*census s 3 + 9*census s 4 + 18*census s 5 := by
  have h := slab s 5
  have q : (degree (5:D)).divisors = ({1, 2, 3, 6, 9, 18} : Finset ℕ) := by decide +kernel
  rw [q] at h
  have v := (by decide +kernel : ∀ s : I, 3^dim s 5 = 1*census s 0 + 2*census s 1 + 3*census
    s 2 + 6*census s 3 + 9*census s 4 + 18*census s 5) s
  rw [v] at h; simp at h; omega
private lemma results (s : I) (d : D) : pts s (degree d) = degree d * census s d := by
  have h0 := rel0 s
  have h1 := rel1 s
  have h2 := rel2 s
  have h3 := rel3 s
  have h4 := rel4 s
  have h5 := rel5 s
  fin_cases d <;> simp [degree] <;> omega
private lemma number (s : I) (d : D) : cycles s (degree d) = census s d := by
  rw [cycles,results,Nat.mul_div_cancel_left _ ((by decide : ∀ j : D, 0<degree j) d)]
private lemma cyclo : (cyclotomic 27 F).comp (1-X) = X^18 := by
  have f := cyclotomic_prime_pow_eq_geom_sum (R := F) (n := 2) (by decide : Nat.Prime 3)
  rw [show 27 = 3 ^ (2+1) by decide, f]
  simp only [Nat.reducePow, sum_range_succ, range_one, sum_singleton, pow_zero, pow_one,
    add_comp, one_comp, pow_comp, X_comp]
  have w := sub_pow_char_pow (1:F[X]) X 2 (p := 3)
  norm_num at w; rw [w]; ring_nf
  have h3 : (3 : F[X]) = 0 := CharP.cast_eq_zero F[X] 3
  rw [h3]; ring
end StanfordJets
open StanfordJets Polynomial Function

-- Consequence of the last clause (not stated by any declaration): an orbit of length 18 appears
-- before one of length 9.
/-- **Ramified cyclotomic orbits at conductor 27.**
In $\mathbb F_3[t]$, $\Phi_{27}(1-t)=t^{18}$. For $1\le s\le18$, let $T_s$ be the map on
$\mathbb F_3[t]/(t^s)$ that substitutes $2t-t^2=1-(1-t)^2$ for $t$. Then every point of $T_s$ is
periodic, with least period dividing $18$. For each $\ell\in\{1,2,3,6,9,18\}$, let $c_s(\ell)$ be
the number of points of least period exactly $\ell$, divided by $\ell$ (the number of
$\ell$-cycles of $T_s$). That number of points equals $\ell\,c_s(\ell)$, and $c_s(\ell)$ is
given by the following table:

| $s$ | $\ell=1$ | $\ell=2$ | $\ell=3$ | $\ell=6$ | $\ell=9$ | $\ell=18$ |
|---|---|---|---|---|---|---|
| 1 | 3 | 0 | 0 | 0 | 0 | 0 |
| 2 | 3 | 3 | 0 | 0 | 0 | 0 |
| 3 | 9 | 9 | 0 | 0 | 0 | 0 |
| 4 | 9 | 9 | 0 | 9 | 0 | 0 |
| 5 | 9 | 9 | 6 | 33 | 0 | 0 |
| 6 | 9 | 36 | 6 | 105 | 0 | 0 |
| 7 | 9 | 36 | 24 | 339 | 0 | 0 |
| 8 | 9 | 36 | 24 | 1068 | 0 | 0 |
| 9 | 27 | 108 | 72 | 3204 | 0 | 0 |
| 10 | 27 | 108 | 72 | 3204 | 0 | 2187 |
| 11 | 27 | 108 | 72 | 3204 | 54 | 8721 |
| 12 | 27 | 108 | 72 | 9765 | 54 | 26217 |
| 13 | 27 | 108 | 72 | 9765 | 216 | 85185 |
| 14 | 27 | 108 | 72 | 9765 | 216 | 262332 |
| 15 | 27 | 108 | 234 | 29367 | 648 | 786996 |
| 16 | 27 | 108 | 234 | 29367 | 648 | 2381319 |
| 17 | 27 | 108 | 234 | 29367 | 2106 | 7163559 |
| 18 | 27 | 351 | 234 | 88335 | 2106 | 21492783 |

Moreover, $T_s$ has an $\ell$-cycle (that is, $c_s(\ell)>0$) if and only if $s$ is at least
$1,2,5,4,11,10$ for $\ell=1,2,3,6,9,18$ respectively.

Source: Brian Conrad, Stanford Math 154, *Integer ring of prime-power cyclotomic field*,
[opening paragraph (p. 1) and the paragraph after Lemma 0.2 (p. 2)](https://math.stanford.edu/~conrad/154Page/handouts/cycint.pdf#page=2).
Conrad identifies the prime-power cyclotomic basis and exponent action; the identity
$\Phi_{27}(1-t)=t^{18}$ over $\mathbb F_3$, the periodicity, the point and cycle counts and
their first occurrences are derived here. -/
public theorem ramified_cyclotomic_orbits_at_conductor_27 :
    (cyclotomic 27 F).comp (1-X) = X^18 ∧
    (∀ s : I, ∀ v : Jet s, minimalPeriod (T s) v ∣ 18) ∧
    (∀ s : I, ∀ d : D, pts s (degree d) = degree d * census s d ∧
      cycles s (degree d) = census s d) ∧
    (∀ s : I, ∀ d : D, 0 < cycles s (degree d) ↔
      (![1, 2, 5, 4, 11, 10] : D → ℕ) d ≤ s.val+1) := by
  refine ⟨cyclo,exhaust,fun s d => ⟨results s d,number s d⟩,?_⟩
  intro s d; rw [number]; exact (by decide +kernel : ∀ t : I, ∀ j : D,
    0 < census t j ↔ (![1, 2, 5, 4, 11, 10] : D → ℕ) j ≤ t.val+1) s d
end MetaMathlibExt
