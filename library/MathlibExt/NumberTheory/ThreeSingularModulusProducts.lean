/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic
namespace MetaMathlibExt
open Polynomial
private lemma remStep (f g h a : ℤ[X]) (s c : ℤ) (m n k d : ℕ)
    (deg : m = k + d) (ha : a.natDegree + n ≤ m) (hg : g.natDegree ≤ n) (hh : h.natDegree ≤ k)
    (eq : C s * f = C c * h + g * a) :
    s^n * resultant f g m n = c^n*(-1)^(m*n) * g.coeff n^d*resultant g h n k := by
  rw [← resultant_C_mul_left,eq,resultant_add_mul_left _ _ _ _ _ ha hg,
    resultant_C_mul_left,resultant_comm h g m n]
  conv_lhs => enter [2,2]; rw [deg,resultant_add_right_deg _ _ _ _ _ hh]
  ring
/-- The Hilbert class polynomial of discriminant $-47$. -/
public noncomputable def gzQuintic47 : ℤ[X] :=
  X ^ 5 + C (2257834125) * X ^ 4 + C (-9987963828125) * X ^ 3 + C (5115161850595703125) * X
      ^ 2 + C (-14982472850828613281250) * X + C (16042929600623870849609375)
/-- The Hilbert class polynomial of discriminant $-79$. -/
public noncomputable def gzQuintic79 : ℤ[X] :=
  X ^ 5 + C (1339190283240) * X ^ 4 + C (-6366718450945836) * X ^ 3 + C
      (1793441424178093483069839) * X ^ 2 + C (-5859423003994491322155950334) * X + C
      (5458041030919737322344464663391)
/-- The Hilbert class polynomial of discriminant $-103$. -/
public noncomputable def gzQuintic103 : ℤ[X] :=
  X ^ 5 + C (70292286280125) * X ^ 4 + C (85475283659296875) * X ^ 3 + C
      (4941005649165514137656250000) * X ^ 2 + C (13355527720114165506172119140625) * X + C
      (28826612937014029067466156005859375)
private noncomputable def gz47x79rem0 : ℤ[X]  :=
  C (-26149245) * X ^ 4 + C (124332162793) * X ^ 3 + C (-35078066560061080982) * X ^ 2 + C
      (114604964529928227620292) * X + C (-106754258767190265387635008)
private noncomputable def gz47x79quo0 : ℤ[X]  :=
  C (1)
private noncomputable def gz47x79rem1 : ℤ[X]  :=
  C (-25552324444737884389) * X ^ 3 + C (-130060947007270564380349860919) * X ^ 2 + C
      (425002192540121702186450115161934) * X + C (-395798958923246056619464497621672701)
private noncomputable def gz47x79quo1 : ℤ[X]  :=
  C (-26149245) * X + C (-35018814942394316593)
private noncomputable def gz47x79rem2 : ℤ[X]  :=
  C (-4866098563375344358026517036764252) * X ^ 2 + C
      (15901019151488982976511483005692633101) * X + C
      (-14808407544749050223050340887572396724808)
private noncomputable def gz47x79quo2 : ℤ[X]  :=
  C (7507572946347639322130745) * X + C (-38213469047201094067123772656721288)
private noncomputable def gz47x79rem3 : ℤ[X]  :=
  C (322997253539177) * X + C (100039912383305128)
private noncomputable def gz47x79quo3 : ℤ[X]  :=
  C (124340129271439712951768452627980636814446768624062028) * X + C
      (632889793691316447379376774376212767353682869870608199523627877)
private noncomputable def gz47x79rem4 : ℤ[X]  :=
  C (-1)
private noncomputable def gz47x79quo4 : ℤ[X]  :=
  C (-1571736471421171060676641548960216780931195100604) * X + C
      (5622789588333392569461219647343264201517134709182133)
private lemma gz47x79rem4Last :
    resultant gz47x79rem3 gz47x79rem4 1 0=-1 := by
  unfold gz47x79rem4; rw [resultant_C_right]; norm_num
private lemma gz47x79Step2_1 :
    resultant gz47x79rem2 gz47x79rem3 2 1 =
        -2107423455335039532391231209643959079381681129081907793603862035635856 := by
  have eq : C (104327225793851389052273837329:ℤ) * gz47x79rem2 = C
      (2107423455335039532391231209643959079381681129081907793603862035635856) * gz47x79rem4 +
      gz47x79rem3 * gz47x79quo4 := by
    unfold gz47x79rem2 gz47x79rem3 gz47x79quo4 gz47x79rem4
    simp only [map_neg, map_ofNat, map_one]; ring
  have hd : gz47x79quo4.natDegree+1≤2 := by
    have l : gz47x79quo4.natDegree≤1 := by
      unfold gz47x79quo4; compute_degree!
    omega
  have z := remStep gz47x79rem2 gz47x79rem3 gz47x79rem4 gz47x79quo4
      104327225793851389052273837329
      2107423455335039532391231209643959079381681129081907793603862035635856 2 1 0 2 rfl hd
    (by unfold gz47x79rem3; compute_degree!) (by unfold gz47x79rem4; compute_degree!) eq
  have lc : gz47x79rem3.coeff 1=322997253539177 := by
    unfold gz47x79rem3; simp [coeff_X]
  rw [lc,gz47x79rem4Last] at z; norm_num at z ⊢; omega
private lemma gz47x79Step3_2 :
    resultant gz47x79rem1 gz47x79rem2 3 2 = -((((67537892479 * 10 ^ 35 +
        65791512051634955834411987605664225) * 10 ^ 35 + 55895122626643940679413929772578238) *
        10 ^ 35 + 88145145146731569531419087820518438) * 10 ^ 35 +
        25712224699567464734408481416794249) := by
  have eq : C (23678915228483590251586867524089427858221136281819188692178225119504:ℤ) *
      gz47x79rem1 = C
      (275472816170768176967598762713599084389381707248342621550984526140252177479) *
      gz47x79rem3 + gz47x79rem2 * gz47x79quo3 := by
    unfold gz47x79rem1 gz47x79rem2 gz47x79quo3 gz47x79rem3
    simp only [map_neg, map_ofNat]; ring
  have hd : gz47x79quo3.natDegree+2≤3 := by
    have l : gz47x79quo3.natDegree≤1 := by
      unfold gz47x79quo3; compute_degree!
    omega
  have z := remStep gz47x79rem1 gz47x79rem2 gz47x79rem3 gz47x79quo3
      23678915228483590251586867524089427858221136281819188692178225119504
      275472816170768176967598762713599084389381707248342621550984526140252177479 3 2 1 2 rfl hd
    (by unfold gz47x79rem2; compute_degree!) (by unfold gz47x79rem3; compute_degree!) eq
  have lc : gz47x79rem2.coeff 2=-4866098563375344358026517036764252 := by
    unfold gz47x79rem2; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x79Step2_1] at z; norm_num at z ⊢; omega
private lemma gz47x79Step4_3 :
    resultant gz47x79rem0 gz47x79rem1 4 3 = -((((118999243959536094526624022974 * 10 ^ 35 +
        88643537128241421316812659023639447) * 10 ^ 35 + 38187823181109916443440608049380830) *
        10 ^ 35 + 57483641749551986345934526125384066) * 10 ^ 35 +
        19052866691504890271579160817703125) := by
  have eq : C (7336194208192687997262088570826178689:ℤ) * gz47x79rem0 = C
      (1021369246030847789450498882925) * gz47x79rem2 + gz47x79rem1 * gz47x79quo2 := by
    unfold gz47x79rem0 gz47x79rem1 gz47x79quo2 gz47x79rem2
    simp only [map_neg, map_ofNat]; ring
  have hd : gz47x79quo2.natDegree+3≤4 := by
    have l : gz47x79quo2.natDegree≤1 := by
      unfold gz47x79quo2; compute_degree!
    omega
  have z := remStep gz47x79rem0 gz47x79rem1 gz47x79rem2 gz47x79quo2
      7336194208192687997262088570826178689 1021369246030847789450498882925 4 3 2 2 rfl hd
    (by unfold gz47x79rem1; compute_degree!) (by unfold gz47x79rem2; compute_degree!) eq
  have lc : gz47x79rem1.coeff 3=-25552324444737884389 := by
    unfold gz47x79rem1; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x79Step3_2] at z; norm_num at z ⊢; omega
private lemma gz47x79Step5_4 :
    resultant gzQuintic79 gz47x79rem0 5 4 = -((((23769158316971 * 10 ^ 35 +
        87728451169633112934030949549661617) * 10 ^ 35 + 26342144353595885780502993258811973) *
        10 ^ 35 + 26460773333118633839537239683598982) * 10 ^ 35 +
        8469059258928123410589300496102893) := by
  have eq : C (683783014070025:ℤ) * gzQuintic79 = C (15896669) * gz47x79rem1 + gz47x79rem0 *
      gz47x79quo1 := by
    unfold gzQuintic79 gz47x79rem0 gz47x79quo1 gz47x79rem1
    simp only [map_neg, map_ofNat]; ring
  have hd : gz47x79quo1.natDegree+4≤5 := by
    have l : gz47x79quo1.natDegree≤1 := by
      unfold gz47x79quo1; compute_degree!
    omega
  have z := remStep gzQuintic79 gz47x79rem0 gz47x79rem1 gz47x79quo1 683783014070025 15896669
      5 4 3 2 rfl hd
    (by unfold gz47x79rem0; compute_degree!) (by unfold gz47x79rem1; compute_degree!) eq
  have lc : gz47x79rem0.coeff 4=-26149245 := by
    unfold gz47x79rem0; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x79Step4_3] at z; norm_num at z ⊢; omega
private lemma gz47x79Step5_5 :
    resultant gzQuintic47 gzQuintic79 5 5 = (((((83 * 10 ^ 35 +
        3579619971411509873583157186773326) * 10 ^ 35 + 29652868425320222236831911867846725) *
        10 ^ 35 + 19828951336288388415674013519545964) * 10 ^ 35 +
        40183674179145337554866901517785222) * 10 ^ 35 + 35545676707287554759153056340709451) :=
        by
  have eq : C (1:ℤ) * gzQuintic47 = C (51127) * gz47x79rem0+gzQuintic79*gz47x79quo0 := by
    unfold gzQuintic47 gzQuintic79 gz47x79quo0 gz47x79rem0
    simp only [map_neg, map_ofNat, map_one]; ring
  have hd : gz47x79quo0.natDegree+5≤5 := by
    have l : gz47x79quo0.natDegree≤0 := by
      unfold gz47x79quo0; compute_degree!
    omega
  have z := remStep gzQuintic47 gzQuintic79 gz47x79rem0 gz47x79quo0 1 51127 5 5 4 1 rfl hd
    (by unfold gzQuintic79; compute_degree!) (by unfold gz47x79rem0; compute_degree!) eq
  have lc : gzQuintic79.coeff 5=1 := by
    unfold gzQuintic79; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x79Step5_4] at z; norm_num at z ⊢; omega
private lemma result47x79 :
    resultant gzQuintic47 gzQuintic79 5 5 =
    29^11 * 41^9 * 43^8 * 47^4 * 107^4 * 109^4 * 113^2 * 127^3 * 137^3 * 139^2 * 193^3 *
        199^3 * 211^2 * 227^3 * 229^3 * 233^2 * 293^2 * 311^2 * 359^2 * 373^2 * 409^2 * 419^2 *
        443^2 * 449^2 * 461^2 * 463^2 := by
  rw [gz47x79Step5_5]; norm_num
private noncomputable def gz47x103rem0 : ℤ[X]  :=
  C (-63661296) * X ^ 4 + C (-77423545000) * X ^ 3 + C (-4475041905626946484375) * X ^ 2 + C
      (-12096028742304212255859375) * X + C (-26108106347534110238281250000)
private noncomputable def gz47x103quo0 : ℤ[X]  :=
  C (1)
private noncomputable def gz47x103rem1 : ℤ[X]  :=
  C (-92531166891497942) * X ^ 3 + C (-176872826745169662516581375) * X ^ 2 + C
      (-478118864709397523548129265625) * X + C (-1031918351128644172476486156250000)
private noncomputable def gz47x103quo1 : ℤ[X]  :=
  C (-7957662) * X + C (-559362255414794124625)
private noncomputable def gz47x103rem2 : ℤ[X]  :=
  C (-51340252547880290540612853) * X ^ 2 + C (-138781918508186283316281674725) * X + C
      (-299531729303225600245977022550000)
private noncomputable def gz47x103quo2 : ℤ[X]  :=
  C (1472663501176262592263208) * X + C (-2814986553422499682321790494393000)
private noncomputable def gz47x103rem3 : ℤ[X]  :=
  C (-951444917858584) * X + C (-461787278156445125)
private noncomputable def gz47x103quo3 : ℤ[X]  :=
  C (4750573476759563600337213121995023868248526) * X + C
      (9080682752301622958987198933002232934707507294496925)
private noncomputable def gz47x103rem4 : ℤ[X]  :=
  C (-1)
private noncomputable def gz47x103quo4 : ℤ[X]  :=
  C (48847422368256920952918532425239746780152) * X + C
      (108335075571327860604847256254828378872897775)
private lemma gz47x103rem4Last :
    resultant gz47x103rem3 gz47x103rem4 1 0=-1 := by
  unfold gz47x103rem4; rw [resultant_C_right]; norm_num
private lemma gz47x103Step2_1 :
    resultant gz47x103rem2 gz47x103rem3 2 1 =
        -221122568993117756339929503742308165189955794354412448490703125 := by
  have eq : C (905247431718927654972222485056:ℤ) * gz47x103rem2 = C
      (221122568993117756339929503742308165189955794354412448490703125) * gz47x103rem4 +
      gz47x103rem3 * gz47x103quo4 := by
    unfold gz47x103rem2 gz47x103rem3 gz47x103quo4 gz47x103rem4
    simp only [map_neg, map_ofNat, map_one]; ring
  have hd : gz47x103quo4.natDegree+1≤2 := by
    have l : gz47x103quo4.natDegree≤1 := by
      unfold gz47x103quo4; compute_degree!
    omega
  have z := remStep gz47x103rem2 gz47x103rem3 gz47x103rem4 gz47x103quo4
      905247431718927654972222485056
      221122568993117756339929503742308165189955794354412448490703125 2 1 0 2 rfl hd
    (by unfold gz47x103rem3; compute_degree!) (by unfold gz47x103rem4; compute_degree!) eq
  have lc : gz47x103rem3.coeff 1=-951444917858584 := by
    unfold gz47x103rem3; simp [coeff_X]
  rw [lc,gz47x103rem4Last] at z; norm_num at z ⊢; omega
private lemma gz47x103Step3_2 :
    resultant gz47x103rem1 gz47x103rem2 3 2 = -(((245430990583468039358 * 10 ^ 35 +
        38731592640590664040747598425546736) * 10 ^ 35 + 1664476481319140972655413005723264) *
        10 ^ 35 + 93929247285001949460281250000000000) := by
  have eq : C (2635821531680128664549372977784265650996996828799609:ℤ) * gz47x103rem1 = C
      (1710433386688587928825588750606339022619984918134057180000) * gz47x103rem3 + gz47x103rem2
      * gz47x103quo3 := by
    unfold gz47x103rem1 gz47x103rem2 gz47x103quo3 gz47x103rem3
    simp only [map_neg, map_ofNat]; ring
  have hd : gz47x103quo3.natDegree+2≤3 := by
    have l : gz47x103quo3.natDegree≤1 := by
      unfold gz47x103quo3; compute_degree!
    omega
  have z := remStep gz47x103rem1 gz47x103rem2 gz47x103rem3 gz47x103quo3
      2635821531680128664549372977784265650996996828799609
      1710433386688587928825588750606339022619984918134057180000 3 2 1 2 rfl hd
    (by unfold gz47x103rem2; compute_degree!) (by unfold gz47x103rem3; compute_degree!) eq
  have lc : gz47x103rem2.coeff 2=-51340252547880290540612853 := by
    unfold gz47x103rem2; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x103Step2_1] at z; norm_num at z ⊢; omega
private lemma gz47x103Step4_3 :
    resultant gz47x103rem0 gz47x103rem1 4 3 = -((((1954423893016666885084 * 10 ^ 35 +
        19072893454530105710313236901068769) * 10 ^ 35 + 21254420046760656292507792436601381) *
        10 ^ 35 + 6608161544302401757622251974515736) * 10 ^ 35 +
        38023793697357177734375000000000000) := by
  have eq : C (2140504211575561228622331147558841:ℤ) * gz47x103rem0 = C
      (9698111695632512819443238712421875) * gz47x103rem2 + gz47x103rem1 * gz47x103quo2 := by
    unfold gz47x103rem0 gz47x103rem1 gz47x103quo2 gz47x103rem2
    simp only [map_neg, map_ofNat]; ring
  have hd : gz47x103quo2.natDegree+3≤4 := by
    have l : gz47x103quo2.natDegree≤1 := by
      unfold gz47x103quo2; compute_degree!
    omega
  have z := remStep gz47x103rem0 gz47x103rem1 gz47x103rem2 gz47x103quo2
      2140504211575561228622331147558841 9698111695632512819443238712421875 4 3 2 2 rfl hd
    (by unfold gz47x103rem1; compute_degree!) (by unfold gz47x103rem2; compute_degree!) eq
  have lc : gz47x103rem1.coeff 3=-92531166891497942 := by
    unfold gz47x103rem1; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x103Step3_2] at z; norm_num at z ⊢; omega
private lemma gz47x103Step5_4 :
    resultant gzQuintic103 gz47x103rem0 5 4 = -((((5134818035785474697992369 * 10 ^ 35 +
        69149069520906182624952026505216093) * 10 ^ 35 + 5913508981547468632207813306567741) *
        10 ^ 35 + 61276868788577744796245691310740411) * 10 ^ 35 +
        6188587946235202252864837646484375) := by
  have eq : C (506595076049952:ℤ) * gzQuintic103 = C (454568984375) * gz47x103rem1 +
      gz47x103rem0 * gz47x103quo1 := by
    unfold gzQuintic103 gz47x103rem0 gz47x103quo1 gz47x103rem1
    simp only [map_neg, map_ofNat]; ring
  have hd : gz47x103quo1.natDegree+4≤5 := by
    have l : gz47x103quo1.natDegree≤1 := by
      unfold gz47x103quo1; compute_degree!
    omega
  have z := remStep gzQuintic103 gz47x103rem0 gz47x103rem1 gz47x103quo1 506595076049952
      454568984375 5 4 3 2 rfl hd
    (by unfold gz47x103rem0; compute_degree!) (by unfold gz47x103rem1; compute_degree!) eq
  have lc : gz47x103rem0.coeff 4=-63661296 := by
    unfold gz47x103rem0; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x103Step4_3] at z; norm_num at z ⊢; omega
private lemma gz47x103Step5_5 :
    resultant gzQuintic47 gzQuintic103 5 5 = (((((84258995082690326136 * 10 ^ 35 +
        99200195574615216850778143544988751) * 10 ^ 35 + 69723345147030353096785317747950118) *
        10 ^ 35 + 79560877475834712107001855674604958) * 10 ^ 35 +
        24351931657389592124226634873782049) * 10 ^ 35 + 16211643649148754775524139404296875) :=
        by
  have eq : C (1:ℤ) * gzQuintic47 = C (1104125) * gz47x103rem0+gzQuintic103*gz47x103quo0 := by
    unfold gzQuintic47 gzQuintic103 gz47x103quo0 gz47x103rem0
    simp only [map_neg, map_ofNat, map_one]; ring
  have hd : gz47x103quo0.natDegree+5≤5 := by
    have l : gz47x103quo0.natDegree≤0 := by
      unfold gz47x103quo0; compute_degree!
    omega
  have z := remStep gzQuintic47 gzQuintic103 gz47x103rem0 gz47x103quo0 1 1104125 5 5 4 1 rfl hd
    (by unfold gzQuintic103; compute_degree!) (by unfold gz47x103rem0; compute_degree!) eq
  have lc : gzQuintic103.coeff 5=1 := by
    unfold gzQuintic103; simp [coeff_X_pow,coeff_X]
  rw [lc,gz47x103Step5_4] at z; norm_num at z ⊢; omega
private lemma result47x103 :
    resultant gzQuintic47 gzQuintic103 5 5 =
    5^79 * 11^30 * 31^10 * 43^6 * 47^4 * 67^4 * 73^5 * 109^2 * 113^4 * 127^3 * 151^4 * 199^2
        * 227^2 * 257^3 * 569^2 * 577^2 * 599^2 := by
  rw [gz47x103Step5_5]; norm_num
private noncomputable def gz79x103rem0 : ℤ[X]  :=
  C (-6709645) * X ^ 4 + C (-8936904447) * X ^ 3 + C (-480621791008597403097) * X ^ 2 + C
      (-1300161553905237987817143) * X + C (-2804511023707980297799871568)
private noncomputable def gz79x103quo0 : ℤ[X]  :=
  C (1)
private noncomputable def gz79x103rem1 : ℤ[X]  :=
  C (-780697250996733256) * X ^ 3 + C (-8938213312800544246741908501) * X ^ 2 + C
      (-25196368617279721859727503376189) * X + C (-52631436705033821749002614706786729)
private noncomputable def gz79x103quo1 : ℤ[X]  :=
  C (-6709645) * X + C (-471636287169072401178)
private noncomputable def gz79x103rem2 : ℤ[X]  :=
  C (-11746525043271925939711225717) * X ^ 2 + C (-33112857900134391149175730799229) * X + C
      (-69167809813017705896522502319895793)
private noncomputable def gz79x103quo2 : ℤ[X]  :=
  C (5238201406663976307454120) * X + C (-59972231286148873509049994645002713)
private noncomputable def gz79x103rem3 : ℤ[X]  :=
  C (-1365761122143851) * X + C (-638459455002168114)
private noncomputable def gz79x103quo3 : ℤ[X]  :=
  C (9170479810046675736402187346670407958656344552) * X + C
      (104992920669800982232425604398605614668775450281568660593)
private noncomputable def gz79x103rem4 : ℤ[X]  :=
  C (-1)
private noncomputable def gz79x103quo4 : ℤ[X]  :=
  C (16042947224389913496520617809598574004616167) * X + C
      (37724573985780714670811287275630378526703703141)
private lemma gz79x103rem4Last :
    resultant gz79x103rem3 gz79x103rem4 1 0=-1 := by
  unfold gz79x103rem4; rw [resultant_C_right]; norm_num
private lemma gz79x103Step2_1 :
    resultant gz79x103rem2 gz79x103rem3 2 1 =
        -104933342825214797985341877807295077399968241965973120415445438319 := by
  have eq : C (1865303442759631090342337110201:ℤ) * gz79x103rem2 = C
      (104933342825214797985341877807295077399968241965973120415445438319) * gz79x103rem4 +
      gz79x103rem3 * gz79x103quo4 := by
    unfold gz79x103rem2 gz79x103rem3 gz79x103quo4 gz79x103rem4
    simp only [map_neg, map_ofNat, map_one]; ring
  have hd : gz79x103quo4.natDegree+1≤2 := by
    have l : gz79x103quo4.natDegree≤1 := by
      unfold gz79x103quo4; compute_degree!
    omega
  have z := remStep gz79x103rem2 gz79x103rem3 gz79x103rem4 gz79x103quo4
      1865303442759631090342337110201
      104933342825214797985341877807295077399968241965973120415445438319 2 1 0 2 rfl hd
    (by unfold gz79x103rem3; compute_degree!) (by unfold gz79x103rem4; compute_degree!) eq
  have lc : gz79x103rem3.coeff 1=-1365761122143851 := by
    unfold gz79x103rem3; simp [coeff_X]
  rw [lc,gz79x103rem4Last] at z; norm_num at z ⊢; omega
private lemma gz79x103Step3_2 :
    resultant gz79x103rem1 gz79x103rem2 3 2 = -(((2397605393990380398649075623142616 * 10 ^
        35 + 98785704951899441457579656149634) * 10 ^ 35 + 20566158024936779635086727927985852)
        * 10 ^ 35 + 17192000375779918699611771813556224) := by
  have eq : C (137980850592214521570392385862620094825378188546522164089:ℤ) * gz79x103rem1 =
      C (56148933068876147778516152546161840851536346472732872843453175488) * gz79x103rem3 +
      gz79x103rem2 * gz79x103quo3 := by
    unfold gz79x103rem1 gz79x103rem2 gz79x103quo3 gz79x103rem3
    simp only [map_neg, map_ofNat]; ring
  have hd : gz79x103quo3.natDegree+2≤3 := by
    have l : gz79x103quo3.natDegree≤1 := by
      unfold gz79x103quo3; compute_degree!
    omega
  have z := remStep gz79x103rem1 gz79x103rem2 gz79x103rem3 gz79x103quo3
      137980850592214521570392385862620094825378188546522164089
      56148933068876147778516152546161840851536346472732872843453175488 3 2 1 2 rfl hd
    (by unfold gz79x103rem2; compute_degree!) (by unfold gz79x103rem3; compute_degree!) eq
  have lc : gz79x103rem2.coeff 2=-11746525043271925939711225717 := by
    unfold gz79x103rem2; simp [coeff_X_pow,coeff_X]
  rw [lc,gz79x103Step2_1] at z; norm_num at z ⊢; omega
private lemma gz79x103Step4_3 :
    resultant gz79x103rem0 gz79x103rem1 4 3 = -((((6133693033639792467939102486086 * 10 ^ 35
        + 49871206397680942843407697735716462) * 10 ^ 35 + 15910640198297758061495444295926168)
        * 10 ^ 35 + 95044747003428458140173845604854015) * 10 ^ 35 +
        50593357643950772952136929914109375) := by
  have eq : C (609488197713856324878969183616361536:ℤ) * gz79x103rem0 = C
      (45634326326737450266409902083775825) * gz79x103rem2 + gz79x103rem1 * gz79x103quo2 := by
    unfold gz79x103rem0 gz79x103rem1 gz79x103quo2 gz79x103rem2
    simp only [map_neg, map_ofNat]; ring
  have hd : gz79x103quo2.natDegree+3≤4 := by
    have l : gz79x103quo2.natDegree≤1 := by
      unfold gz79x103quo2; compute_degree!
    omega
  have z := remStep gz79x103rem0 gz79x103rem1 gz79x103rem2 gz79x103quo2
      609488197713856324878969183616361536 45634326326737450266409902083775825 4 3 2 2 rfl hd
    (by unfold gz79x103rem1; compute_degree!) (by unfold gz79x103rem2; compute_degree!) eq
  have lc : gz79x103rem1.coeff 3=-780697250996733256 := by
    unfold gz79x103rem1; simp [coeff_X_pow,coeff_X]
  rw [lc,gz79x103Step3_2] at z; norm_num at z ⊢; omega
private lemma gz79x103Step5_4 :
    resultant gzQuintic103 gz79x103rem0 5 4 = -(((((33 * 10 ^ 35 +
        97175206524745866157124426348262761) * 10 ^ 35 + 8164440824967435044921531336954558) *
        10 ^ 35 + 61209421996495525313612975597666405) * 10 ^ 35 +
        8339865121159282692443283596324997) * 10 ^ 35 + 3894452940617038206267231390701943) :=
        by
  have eq : C (45019336026025:ℤ) * gzQuintic103 = C (474130934001) * gz79x103rem1 +
      gz79x103rem0 * gz79x103quo1 := by
    unfold gzQuintic103 gz79x103rem0 gz79x103quo1 gz79x103rem1
    simp only [map_neg, map_ofNat]; ring
  have hd : gz79x103quo1.natDegree+4≤5 := by
    have l : gz79x103quo1.natDegree≤1 := by
      unfold gz79x103quo1; compute_degree!
    omega
  have z := remStep gzQuintic103 gz79x103rem0 gz79x103rem1 gz79x103quo1 45019336026025
      474130934001 5 4 3 2 rfl hd
    (by unfold gz79x103rem0; compute_degree!) (by unfold gz79x103rem1; compute_degree!) eq
  have lc : gz79x103rem0.coeff 4=-6709645 := by
    unfold gz79x103rem0; simp [coeff_X_pow,coeff_X]
  rw [lc,gz79x103Step4_3] at z; norm_num at z ⊢; omega
private lemma gz79x103Step5_5 :
    resultant gzQuintic79 gzQuintic103 5 5 = ((((((38 * 10 ^ 35 +
        93938482468424558964418721758579845) * 10 ^ 35 + 4580343681628325498967240122382103) *
        10 ^ 35 + 65492242260825199142508375602682976) * 10 ^ 35 +
        72210994253173408029783853366022171) * 10 ^ 35 + 86825225268739445498865505504090506) *
        10 ^ 35 + 13113190483007599559223208269242799) := by
  have eq : C (1:ℤ) * gzQuintic79 = C (10276713) * gz79x103rem0+gzQuintic103*gz79x103quo0 := by
    unfold gzQuintic79 gzQuintic103 gz79x103quo0 gz79x103rem0
    simp only [map_neg, map_ofNat, map_one]; ring
  have hd : gz79x103quo0.natDegree+5≤5 := by
    have l : gz79x103quo0.natDegree≤0 := by
      unfold gz79x103quo0; compute_degree!
    omega
  have z := remStep gzQuintic79 gzQuintic103 gz79x103rem0 gz79x103quo0 1 10276713 5 5 4 1 rfl hd
    (by unfold gzQuintic103; compute_degree!) (by unfold gz79x103rem0; compute_degree!) eq
  have lc : gzQuintic103.coeff 5=1 := by
    unfold gzQuintic103; simp [coeff_X_pow,coeff_X]
  rw [lc,gz79x103Step5_4] at z; norm_num at z ⊢; omega
private lemma result79x103 :
    resultant gzQuintic79 gzQuintic103 5 5 =
    3^171 * 37^9 * 43^6 * 47^7 * 53^4 * 71^4 * 109^2 * 113^2 * 127^5 * 157^3 * 173^4 * 191^4
        * 197^2 * 211^3 * 463^3 * 521^2 * 827^2 * 881^2 := by
  rw [gz79x103Step5_5]; norm_num
section DivisorProduct
variable {G : Type*} [CommGroup G]
private def signSum (L : List (G × ℤ)) : ℤ := (L.map Prod.snd).sum
private def signedProd (L : List (G × ℤ)) : G := (L.map fun z ↦ z.1 ^ z.2).prod
private def box (A B : List (G × ℤ)) := A.flatMap fun a ↦ B.map fun b ↦ (a.1*b.1,a.2*b.2)
omit [CommGroup G] in
private lemma sigAppend (L M : List (G × ℤ)) : signSum (L ++ M) = signSum L + signSum M := by
  simp [signSum]
private lemma prodAppend (L M : List (G × ℤ)) : signedProd (L++M)=signedProd L*signedProd M := by
  simp [signedProd]
private lemma row (a : G × ℤ) (B : List (G × ℤ)) :
    let r := B.map (fun b ↦ (a.1*b.1,a.2*b.2))
    signSum r=a.2*signSum B ∧ signedProd r=a.1^(a.2*signSum B)*signedProd B^a.2 := by
  induction B with
  | nil => simp [signedProd,signSum]
  | cons b B ih =>
    obtain ⟨h,j⟩ := ih
    change a.2*b.2+signSum (B.map _) = _ ∧ (a.1*b.1)^(a.2*b.2)*signedProd (B.map _)= _
    rw [h,j]; change _=a.2*(b.2+signSum B) ∧ _=a.1^(a.2*(b.2+signSum B))*(b.1^b.2*signedProd B)^a.2
    constructor
    · ring
    · simp only [mul_add,zpow_add,mul_zpow,← zpow_mul]; simp [mul_comm,mul_left_comm,mul_assoc]
private lemma productBox (A B : List (G × ℤ)) :
    signSum (box A B)=signSum A*signSum B ∧
    signedProd (box A B)=signedProd A ^ signSum B * signedProd B ^ signSum A := by
  induction A with
  | nil => simp [box,signedProd,signSum]
  | cons a A ih =>
    obtain ⟨z,e⟩ := row a B; obtain ⟨u,v⟩ := ih
    change signSum (_++box A B)=_ ∧ signedProd (_++box A B)=_
    rw [sigAppend,prodAppend,z,e,u,v]; change _=(a.2+signSum A)*signSum B ∧
      _=(a.1^a.2*signedProd A)^signSum B*signedProd B^(a.2+signSum A)
    constructor
    · ring
    · simp only [mul_zpow,zpow_add,← zpow_mul]; simp [mul_comm,mul_left_comm,mul_assoc]
/-- The choices $(p^i,s^{e-i})$ for $0≤i≤e$. For $p$ prime and $s=±1$ they are the divisors of
$p^e$, each with the sign of its complementary divisor. -/
public def gzDivisorLayer (p : G) (s : ℤ) : ℕ → List (G × ℤ)
  | 0 => [(1,1)]
  | e+1 => (gzDivisorLayer p s e).map (fun z ↦ (z.1,z.2*s)) ++ [(p^(e+1),1)]
private lemma layerStep (p : G) (s : ℤ) (e : ℕ) :
    signSum (gzDivisorLayer p s (e+1))=signSum (gzDivisorLayer p s e)*s+1 ∧
    signedProd (gzDivisorLayer p s (e+1))=signedProd (gzDivisorLayer p s e)^s*p^(e+1) := by
  have mulSign (L : List (G × ℤ)) : signSum (L.map fun z ↦ (z.1,z.2*s))=signSum L*s ∧
      signedProd (L.map fun z ↦ (z.1,z.2*s))=signedProd L^s := by
    induction L with
    | nil => simp [signSum,signedProd]
    | cons z L ih => obtain ⟨a,b⟩ := ih
                     change z.2*s+signSum (L.map _)=(z.2+signSum L)*s ∧
                       z.1 ^ (z.2*s) * signedProd (L.map _)=(z.1^z.2*signedProd L)^s
                     rw [a,b,add_mul,mul_zpow,← zpow_mul]
                     exact ⟨rfl,rfl⟩
  obtain ⟨a,b⟩ := mulSign (gzDivisorLayer p s e)
  rw [gzDivisorLayer,sigAppend,prodAppend,a,b]; simp [signSum,signedProd]
private lemma negLayer (p : G) (k : ℕ) :
    signSum (gzDivisorLayer p (-1) (2*k))=1 ∧ signedProd (gzDivisorLayer p (-1) (2*k))=p^k ∧
    signSum (gzDivisorLayer p (-1) (2 * k + 1)) = 0 ∧ signedProd (gzDivisorLayer p (-1) (2 *
        k + 1)) = p^(k + 1) := by
  induction k with
  | zero => simp [gzDivisorLayer,signSum,signedProd]
  | succ k ih =>
    obtain ⟨_,_,a,b⟩ := ih; obtain ⟨c,d⟩ := layerStep p (-1) (2*k+1)
    obtain ⟨j,l⟩ := layerStep p (-1) (2*k+2)
    rw [a] at c; rw [b] at d; rw [c] at j; rw [d] at l; rw [Nat.mul_succ]
    simp only [zero_mul,mul_neg,zpow_neg_one] at *
    refine ⟨c,?_,j,?_⟩ <;> first | (rw [d]; rw [show 2*k+1+1=(k+1)+(k+1) by omega,pow_add]; group) |
      (rw [l]; group)
private lemma posSign (p : G) (e : ℕ) : signSum (gzDivisorLayer p 1 e)=e+1 := by
  induction e with | zero => rfl | succ e h => rw [(layerStep ..).1,h]; push_cast; ring
/-- Each entry $(p,s,e)$ contributes the choices $(p^i,s^{e-i})$ for $0≤i≤e$, combined
multiplicatively. For distinct prime bases and $s=±1$ these describe divisors weighted by
complementary signs. -/
public def gzDivisorChoices : List (G × ℤ × ℕ) → List (G × ℤ)
  | [] => [(1,1)]
  | (p,s,e)::L => box (gzDivisorLayer p s e) (gzDivisorChoices L)
private lemma background (L : List (G × ℤ × ℕ))
    (ok : ∀ u ∈ L, u.2.1 = 1 ∨ (u.2.1 = -1 ∧ Even u.2.2)) :
    signSum (gzDivisorChoices L)=((L.map (fun u ↦ if u.2.1=1 then (u.2.2:ℤ)+1 else 1)).prod) := by
  induction L with
  | nil => simp [gzDivisorChoices,signSum]
  | cons u L ih =>
    rw [gzDivisorChoices,(productBox ..).1,ih (fun z hz ↦ ok z (List.mem_cons_of_mem _ hz))]
    obtain h|⟨h,k,e⟩ := ok u (List.mem_cons_self ..)
    · simp [h,posSign]
    · simp [h,e,← two_mul,(negLayer ..).1]
end DivisorProduct

/-- The sign on a prime factor in the formula for the two odd discriminants, using Euler's
criterion at odd primes and the Kronecker supplement at two. -/
public def gzPrimeSign (d e : ℤ) (p : ℕ) : ℤ :=
  let a := if (p:ℤ) ∣ d then e else d
  if p=2 then (if a%8=1 ∨ a%8=7 then 1 else -1)
  else if a%p=0 then 0 else if ((a%p).toNat^(p/2))%p=1 then 1 else -1
/-- The signed divisor product on a positive integer in the difference formula. -/
public def gzLocalFactor (d e : ℤ) (m : ℕ) : ℚ :=
  ∏ t ∈ m.divisorsAntidiagonal,(t.1:ℚ)^((t.2.primeFactorsList.map (gzPrimeSign d e)).prod)
/-- The half-product, indexed by positive odd integers with square below the discriminant
product. In our three examples the negative indices give the same product and zero does
not occur. -/
public def gzOddHalf (a b : ℕ) : ℚ :=
  ∏ i ∈ Finset.range ((a*b).sqrt/2+1),
    if (2*i+1)^2<a*b then gzLocalFactor (-(a:ℤ)) (-(b:ℤ)) ((a*b-(2*i+1)^2)/4) else 1

/-- The prime factorization for the pair of discriminants minus 47 and minus 79. -/
public def gzFactors47x79 : List (ℕ × ℕ) :=
  [(29, 11), (41, 9), (43, 8), (47, 4), (107, 4), (109, 4), (113, 2), (127, 3), (137, 3),
      (139, 2), (193, 3), (199, 3), (211, 2), (227, 3), (229, 3), (233, 2), (293, 2), (311, 2),
      (359, 2), (373, 2), (409, 2), (419, 2), (443, 2), (449, 2), (461, 2), (463, 2)]
private lemma numeric47x79 : gzOddHalf 47 79 = ((gzFactors47x79.map (fun z : ℕ × ℕ ↦
    z.1^z.2)).prod:ℕ) := by
  decide +kernel
private lemma primeList47x79 : (gzFactors47x79.map Prod.fst).Nodup ∧ ∀ u ∈ gzFactors47x79,
    u.1.Prime ∧ 0<u.2 := by
  decide +kernel
/-- The prime factorization for the pair of discriminants minus 47 and minus 103. -/
public def gzFactors47x103 : List (ℕ × ℕ) :=
  [(5, 79), (11, 30), (31, 10), (43, 6), (47, 4), (67, 4), (73, 5), (109, 2), (113, 4),
      (127, 3), (151, 4), (199, 2), (227, 2), (257, 3), (569, 2), (577, 2), (599, 2)]
private lemma numeric47x103 : gzOddHalf 47 103 = ((gzFactors47x103.map (fun z : ℕ × ℕ ↦
    z.1^z.2)).prod:ℕ) := by
  decide +kernel
private lemma primeList47x103 : (gzFactors47x103.map Prod.fst).Nodup ∧ ∀ u ∈
    gzFactors47x103, u.1.Prime ∧ 0<u.2 := by
  decide +kernel
/-- The prime factorization for the pair of discriminants minus 79 and minus 103. -/
public def gzFactors79x103 : List (ℕ × ℕ) :=
  [(3, 171), (37, 9), (43, 6), (47, 7), (53, 4), (71, 4), (109, 2), (113, 2), (127, 5),
      (157, 3), (173, 4), (191, 4), (197, 2), (211, 3), (463, 3), (521, 2), (827, 2), (881, 2)]
private lemma numeric79x103 : gzOddHalf 79 103 = ((gzFactors79x103.map (fun z : ℕ × ℕ ↦
    z.1^z.2)).prod:ℕ) := by
  decide +kernel
private lemma primeList79x103 : (gzFactors79x103.map Prod.fst).Nodup ∧ ∀ u ∈
    gzFactors79x103, u.1.Prime ∧ 0<u.2 := by
  decide +kernel
/-- **Prime factorizations of three resultants of quintic class polynomials.**
Let $H_{-47}$, $H_{-79}$, $H_{-103}$ be the Hilbert class polynomials, which are monic
quintics with integer coefficients; their coefficients are taken as known. For each pair, the
resultant of the two, the product of all 25 differences of a root of one and a root of the other,
is positive and equals the Gross–Zagier half-product `gzOddHalf` over the positive odd indices for
that pair of discriminants; the product over the odd indices of both signs is its square:
$\operatorname{Res}(H_{-47},H_{-79})=29^{11}41^{9}43^{8}47^{4}107^{4}109^{4}113^{2}127^{3}137^{3}$
$139^{2}193^{3}199^{3}211^{2}227^{3}229^{3}233^{2}293^{2}311^{2}359^{2}373^{2}409^{2}419^{2}443^{2}$
$449^{2}461^{2}463^{2}$;
$\operatorname{Res}(H_{-47},H_{-103})=5^{79}11^{30}31^{10}43^{6}47^{4}67^{4}73^{5}109^{2}113^{4}$
$127^{3}151^{4}199^{2}227^{2}257^{3}569^{2}577^{2}599^{2}$;
$\operatorname{Res}(H_{-79},H_{-103})=3^{171}37^{9}43^{6}47^{7}53^{4}71^{4}109^{2}113^{2}127^{5}$
$157^{3}173^{4}191^{4}197^{2}211^{3}463^{3}521^{2}827^{2}881^{2}$.
In the signed product over the choice list `gzDivisorChoices` each entry $(p,s,e)$ contributes the
choices $(p^i,s^{e-i})$ for $0≤i≤e$, combined multiplicatively; for distinct prime bases and $s=±1$
these describe divisors weighted by complementary signs. Two or more entries of sign $-1$ and odd
exponent make the product trivial; with exactly one, the others having sign $1$, or sign $-1$ and
even exponent, only its base contributes. The resultants are computed exactly from these integer
polynomials, not from numerical approximations to roots.

Source: posed as an exercise in Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring
2017, Problem Set 11, Problem 4(d)–(g), pp. 7–8, accompanying Lecture 21, §21.2,
<https://math.mit.edu/classes/18.783/2017/ProblemSet11.pdf#page=8>. The singular-moduli formula
is supplied in the problem; the selected discriminants, signs and factorizations are derived. -/
public theorem three_quintic_singular_modulus_difference_products :
    (∀ (G : Type*) [CommGroup G] (p q : G) (a b : ℕ) (L : List (G × ℤ × ℕ)),
      let P (f : List (G × ℤ × ℕ)) := ((gzDivisorChoices f).map (fun z ↦ z.1^z.2)).prod
      P ((p,-1,2*a+1)::(q,-1,2*b+1)::L) = 1 ∧
      ((∀ u ∈ L, u.2.1 = 1 ∨ (u.2.1 = -1 ∧ Even u.2.2)) →
        P ((p, -1, 2 * a + 1)::L) = (p^(a + 1)) ^ ((L.map (fun u ↦ if u.2.1 = 1 then
            (u.2.2:ℤ) + 1 else 1)).prod))) ∧
    (let factors := gzFactors47x79; let N : ℕ := (factors.map (fun z : ℕ × ℕ ↦ z.1^z.2)).prod
     (factors.map Prod.fst).Nodup ∧ (∀ u ∈ factors,u.1.Prime ∧ 0<u.2) ∧
       resultant gzQuintic47 gzQuintic79 5 5=(N:ℤ) ∧ gzOddHalf 47 79=(N:ℚ)) ∧
    (let factors := gzFactors47x103; let N : ℕ := (factors.map (fun z : ℕ × ℕ ↦ z.1^z.2)).prod
     (factors.map Prod.fst).Nodup ∧ (∀ u ∈ factors,u.1.Prime ∧ 0<u.2) ∧
       resultant gzQuintic47 gzQuintic103 5 5=(N:ℤ) ∧ gzOddHalf 47 103=(N:ℚ)) ∧
    (let factors := gzFactors79x103; let N : ℕ := (factors.map (fun z : ℕ × ℕ ↦ z.1^z.2)).prod
     (factors.map Prod.fst).Nodup ∧ (∀ u ∈ factors,u.1.Prime ∧ 0<u.2) ∧
       resultant gzQuintic79 gzQuintic103 5 5=(N:ℤ) ∧ gzOddHalf 79 103=(N:ℚ)) := by
  refine ⟨?_,
    ⟨primeList47x79.1,primeList47x79.2,
      (result47x79).trans (by decide +kernel),numeric47x79⟩,
    ⟨primeList47x103.1,primeList47x103.2,
      (result47x103).trans (by decide +kernel),numeric47x103⟩,
    ⟨primeList79x103.1,primeList79x103.2,
      (result79x103).trans (by decide +kernel),numeric79x103⟩⟩
  intro G _ p q a b L; dsimp only
  change signedProd _=1 ∧ _
  obtain ⟨_,_,sa,pa⟩ := negLayer p a; obtain ⟨_,_,sb,_⟩ := negLayer q b
  constructor
  · rw [gzDivisorChoices,(productBox ..).2,sa,gzDivisorChoices,(productBox ..).1,sb]
    simp
  · intro ok; change signedProd _=_
    rw [gzDivisorChoices,(productBox ..).2,sa,pa,background L ok]; simp

end MetaMathlibExt
