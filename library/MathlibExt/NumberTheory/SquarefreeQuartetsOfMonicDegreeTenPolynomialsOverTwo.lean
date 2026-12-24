/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Squarefree quartets of monic degree-ten polynomials over two -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def bit (a i : ℕ) : ZMod 2 :=
  if a.testBit i then 1 else 0

private noncomputable def pol (a : ℕ) : Polynomial (ZMod 2) :=
  Polynomial.C (bit a 0) * Polynomial.X ^ 0 + Polynomial.C (bit a 1) * Polynomial.X ^ 1 +
          Polynomial.C (bit a 2) * Polynomial.X ^ 2 +
        Polynomial.C (bit a 3) * Polynomial.X ^ 3 +
      Polynomial.C (bit a 4) * Polynomial.X ^ 4 +
    Polynomial.C (bit a 5) * Polynomial.X ^ 5

private noncomputable def f (u v : Fin 32) : Polynomial (ZMod 2) :=
  (pol (u.val + 32)) ^ 2 + Polynomial.X * (pol v.val) ^ 2

private def table (m : Fin 30) (i : Fin 3) : ℕ :=
  (![![300, 166, 136], ![300, 166, 136], ![300, 166, 136], ![300, 166, 136], ![456, 182, 168],
        ![212, 182, 168], ![300, 182, 168], ![324, 182, 168], ![456, 170, 144],
        ![200, 170, 144], ![456, 170, 144], ![200, 170, 144], ![324, 182, 168],
        ![300, 182, 168], ![300, 166, 136], ![300, 166, 136], ![490, 184, 172],
        ![198, 184, 172], ![456, 182, 168], ![212, 182, 168], ![306, 174, 152],
        ![306, 174, 152], ![456, 168, 140], ![198, 168, 140], ![306, 186, 176],
        ![324, 186, 176], ![324, 186, 176], ![306, 186, 176], ![456, 168, 140],
        ![198, 168, 140]] :
      Fin 30 → Fin 3 → ℕ)
    m i

private abbrev F :=
  ZMod 2

private abbrev R :=
  Polynomial F

private abbrev T :=
  Fin 32 × Fin 32

private noncomputable def wide (a : Fin 11 → F) : R :=
  Polynomial.C (a 0) * Polynomial.X ^ 0 + Polynomial.C (a 1) * Polynomial.X ^ 1 +
                    Polynomial.C (a 2) * Polynomial.X ^ 2 +
                  Polynomial.C (a 3) * Polynomial.X ^ 3 +
                Polynomial.C (a 4) * Polynomial.X ^ 4 +
              Polynomial.C (a 5) * Polynomial.X ^ 5 +
            Polynomial.C (a 6) * Polynomial.X ^ 6 +
          Polynomial.C (a 7) * Polynomial.X ^ 7 +
        Polynomial.C (a 8) * Polynomial.X ^ 8 +
      Polynomial.C (a 9) * Polynomial.X ^ 9 +
    Polynomial.C (a 10) * Polynomial.X ^ 10

private def conv (a b : ℕ) : Fin 11 → F :=
  ![(bit a 0 * bit b 0), (bit a 0 * bit b 1 + bit a 1 * bit b 0),
    (bit a 0 * bit b 2 + bit a 1 * bit b 1 + bit a 2 * bit b 0),
    (bit a 0 * bit b 3 + bit a 1 * bit b 2 + bit a 2 * bit b 1 + bit a 3 * bit b 0),
    (bit a 0 * bit b 4 + bit a 1 * bit b 3 + bit a 2 * bit b 2 + bit a 3 * bit b 1 +
      bit a 4 * bit b 0),
    (bit a 0 * bit b 5 + bit a 1 * bit b 4 + bit a 2 * bit b 3 + bit a 3 * bit b 2 +
        bit a 4 * bit b 1 +
      bit a 5 * bit b 0),
    (bit a 1 * bit b 5 + bit a 2 * bit b 4 + bit a 3 * bit b 3 + bit a 4 * bit b 2 +
      bit a 5 * bit b 1),
    (bit a 2 * bit b 5 + bit a 3 * bit b 4 + bit a 4 * bit b 3 + bit a 5 * bit b 2),
    (bit a 3 * bit b 5 + bit a 4 * bit b 4 + bit a 5 * bit b 3),
    (bit a 4 * bit b 5 + bit a 5 * bit b 4), (bit a 5 * bit b 5)]

private def pad (a : ℕ) : Fin 11 → F :=
  ![bit a 0, bit a 1, bit a 2, bit a 3, bit a 4, bit a 5, 0, 0, 0, 0, 0]

private def oneV : Fin 11 → F :=
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem sumW (a b : Fin 11 → F) : wide (a + b) = wide a + wide b := by
  simp only [wide, Pi.add_apply, map_add]; ring

private theorem oneW : wide oneV = 1 := by norm_num [wide, oneV]

private theorem padW (a : ℕ) : wide (pad a) = pol a := by simp [wide, pad, pol]

private theorem prodW (a b : ℕ) : pol a * pol b = wide (conv a b) := by
  simp [wide, conv, pol]; ring

private theorem bez (a b x y : ℕ) (h : ∀ i : Fin 11, conv x a i + conv y b i = oneV i) :
    IsCoprime (pol a) (pol b) := by
  refine ⟨pol x, pol y, ?_⟩
  rw [prodW, prodW, ← sumW, show conv x a + conv y b = oneV from funext h, oneW]

private theorem divides (a x y : ℕ) (h : ∀ i : Fin 11, pad a i = conv x y i) :
    pol x ∣ pol a := by use pol y; rw [prodW, ← padW a, show pad a = conv x y from funext h]

private theorem polcf (a n : ℕ) : (pol a).coeff n = if n < 6 then bit a n else 0 := by
  by_cases hn : n < 6
  · interval_cases n <;> simp [pol]
  · simp only [pol, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow];
    split_ifs <;>
      first
      | omega
      | simp_all

private theorem notUnit (a : ℕ) (h : 1 < a) (l : a < 64) : ¬IsUnit (pol a) := by
  obtain ⟨i, ip, e⟩ :=
    (by decide +kernel :
        ∀ a : Fin 64, 1 < a.val → ∃ i : Fin 6, 0 < i.val ∧ bit a.val i.val ≠ 0)
      ⟨a, l⟩ h
  intro hu; have deg := (Polynomial.isUnit_iff_degree_eq_zero.mp hu);
  have v : (pol a).coeff i.val = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt (by rw [deg]; exact_mod_cast ip)
  simp only [polcf, i.isLt, ite_true] at v; exact e v

private def flagW : Fin 32 → ℕ :=
  ![2863311530, 376007062, 2183669890, 3814432126, 2181572610, 4294967294, 2862787242,
    2519294358, 2183669890, 4294967294, 2726996010, 2489936278, 2326438570, 2252941590,
    2183661698, 4294967294, 2183669890, 3348870526, 2829757098, 2523490710, 2854914730,
    2522966422, 2181572610, 4294967294, 2726996010, 2456373654, 2183667842, 4294967294,
    2183669890, 4294967294, 715827882, 2252941590]

private def good (u v : Fin 32) : Bool :=
  (flagW u).testBit v.val

private def certG0 : Array ℕ :=
  #[96, 64, 5122, 1985, 4612, 1346, 13314, 1730, 4360, 578, 21506, 1476, 12804, 1860, 29698,
    1223, 4240, 1096, 37890, 967, 20996, 322, 46082, 708, 12552, 1610, 54274, 450, 29188, 836,
    62466, 193]

private def certG1 : Array ℕ :=
  #[97, 64, 1025, 6083, 513, 14275, 10179, 1411, 257, 30659, 26563, 899, 18371, 1222, 707,
    22467, 129, 63427, 59331, 838, 51139, 1805, 451, 55235, 34755, 1675, 1611, 38851, 1357,
    47043, 42947, 4319]

private def certG2 : Array ℕ :=
  #[98, 64, 5186, 6019, 9282, 4741, 5062, 833, 17474, 30595, 4426, 706, 9158, 449, 29762,
    4495, 33858, 4241, 29638, 1613, 8522, 1352, 46146, 55171, 17350, 1229, 54338, 29317,
    58434, 46979, 4318, 1994]

private def certG3 : Array ℕ :=
  #[99, 64, 1089, 1921, 1603, 641, 961, 4935, 1863, 13127, 321, 1543, 1415, 4557, 9031, 385,
    1999, 129, 25415, 1291, 1227, 29511, 775, 12749, 711, 259, 8653, 21319, 17223, 519, 193,
    1039]

private def certG4 : Array ℕ :=
  #[100, 64, 5250, 5891, 4676, 14083, 4998, 4871, 8772, 4361, 13190, 1990, 4556, 1605, 4494,
    22275, 16964, 63235, 4242, 1225, 12748, 29447, 46210, 55043, 8652, 837, 54402, 12553,
    4316, 46851, 21382, 710]

private def certG5 : Array ℕ :=
  #[101, 64, 1153, 1793, 577, 1474, 897, 769, 1413, 257, 1607, 1029, 449, 962, 385, 834, 709,
    1549, 129, 1870, 1933, 1679, 517, 322, 1101, 647, 1359, 1992, 193, 1230, 1293, 1736]

private def certG6 : Array ℕ :=
  #[102, 64, 5314, 1857, 9410, 705, 13506, 1347, 17602, 1092, 21698, 321, 25794, 1479, 29890,
    1732, 33986, 580, 38082, 4243, 42178, 451, 46274, 839, 50370, 1993, 54466, 964, 58562,
    193, 62658, 1609]

private def certG7 : Array ℕ :=
  #[103, 64, 1217, 5955, 1667, 4805, 10051, 1602, 835, 30531, 8901, 4427, 18243, 515, 1989,
    12997, 1355, 21189, 59203, 129, 17093, 1035, 8523, 55107, 34627, 450, 259, 29381, 1803,
    4317, 25285, 901]

private def certG8 : Array ℕ :=
  #[104, 64, 5378, 5635, 4740, 4613, 4870, 1219, 4424, 30211, 4362, 1991, 4492, 834, 29954,
    12805, 8520, 20997, 29446, 451, 4244, 1354, 46338, 54787, 4312, 1608, 54530, 29189, 29316,
    46595, 12554, 711]

private def certG9 : Array ℕ :=
  #[105, 64, 1281, 1537, 641, 513, 769, 1858, 321, 706, 257, 578, 385, 1797, 1669, 1988, 1417,
    1163, 1099, 1480, 129, 1612, 1033, 1224, 193, 1356, 901, 1931, 837, 450, 1739, 964]

private def certG10 : Array ℕ :=
  #[106, 64, 5442, 1601, 9538, 1090, 13634, 4999, 17730, 13191, 21826, 835, 25922, 707, 4558,
    962, 34114, 322, 12750, 1226, 42306, 4245, 46402, 1998, 50498, 193, 54594, 21383, 8654,
    1864, 62786, 1486]

private def certG11 : Array ℕ :=
  #[107, 64, 1345, 5699, 1987, 13891, 9795, 897, 1671, 30275, 26179, 1220, 17987, 1031, 449,
    22083, 839, 63043, 58947, 708, 50755, 129, 1807, 54851, 34371, 4313, 519, 38467, 1423,
    46659, 42563, 259]

private def certG12 : Array ℕ :=
  #[108, 64, 5506, 1729, 4804, 577, 13698, 961, 8900, 321, 21890, 4363, 12996, 1350, 30082,
    449, 17092, 1614, 38274, 1996, 21188, 838, 4246, 1483, 25284, 1102, 54658, 193, 29380,
    12555, 62850, 1228]

private def certG13 : Array ℕ :=
  #[109, 64, 1409, 5827, 705, 4677, 9923, 5063, 1221, 4425, 8773, 257, 18115, 1604, 9159,
    4559, 1997, 12751, 8521, 517, 16965, 29639, 129, 54979, 34499, 836, 1673, 4315, 17351,
    46787, 8655, 1037]

private def certG14 : Array ℕ :=
  #[110, 64, 5570, 5763, 9666, 13955, 4934, 1986, 17858, 30339, 13126, 1349, 9030, 4493,
    30146, 22147, 34242, 63107, 29510, 1615, 25414, 709, 46530, 4247, 17222, 1231, 4314,
    38531, 58818, 46723, 21318, 450]

private def certG15 : Array ℕ :=
  #[111, 64, 1473, 1665, 1795, 1218, 833, 1027, 899, 1348, 1927, 1606, 1095, 385, 515, 1287,
    451, 775, 1869, 322, 967, 580, 1741, 129, 1995, 710, 193, 1421, 259, 1165, 647, 1547]

private def certG16 : Array ℕ :=
  #[112, 64, 5634, 5123, 4868, 13315, 4614, 705, 4488, 29699, 12806, 449, 4364, 835, 30210,
    21507, 4304, 62467, 29190, 1995, 12556, 1359, 46594, 54275, 4248, 1612, 54786, 37891,
    29444, 46083, 20998, 1227]

private def certG17 : Array ℕ :=
  #[113, 64, 1537, 1025, 769, 1986, 513, 4807, 385, 12999, 1479, 4555, 257, 1927, 8903, 1671,
    193, 1608, 25287, 1293, 1229, 29383, 8651, 647, 129, 1096, 967, 21191, 17095, 12747, 839,
    322]

private def certG18 : Array ℕ :=
  #[114, 64, 5698, 1089, 9794, 961, 13890, 1474, 17986, 834, 22082, 1222, 26178, 578, 30274,
    321, 34370, 193, 38466, 710, 42562, 1739, 46658, 450, 50754, 4249, 54850, 1355, 58946,
    1997, 63042, 1869]

private def certG19 : Array ℕ :=
  #[115, 64, 1601, 5187, 1347, 5061, 9283, 1795, 1223, 29763, 9157, 1669, 17475, 1413, 899,
    4431, 1039, 4305, 58435, 519, 17349, 259, 837, 54339, 33859, 129, 709, 29637, 451, 46147,
    8527, 1996]

private def certG20 : Array ℕ :=
  #[116, 64, 5762, 1217, 4932, 1858, 13954, 1987, 9028, 1604, 22146, 962, 13124, 4365, 30338,
    706, 17220, 1357, 38530, 193, 21316, 1101, 46722, 12557, 25412, 580, 4250, 1741, 29508,
    322, 63106, 451]

private def certG21 : Array ℕ :=
  #[117, 64, 1665, 5315, 833, 13507, 9411, 1346, 1797, 29891, 25795, 1415, 17603, 257, 1029,
    21699, 901, 62659, 58563, 4307, 50371, 450, 711, 54467, 33987, 1998, 129, 38083, 517,
    46275, 42179, 1614]

private def certG22 : Array ℕ :=
  #[118, 64, 5826, 5251, 9922, 4997, 4678, 4743, 18114, 4489, 4554, 1988, 8774, 1606, 4430,
    13189, 34498, 21381, 4306, 1230, 8650, 29319, 46786, 54403, 16966, 838, 54978, 4251, 8526,
    46211, 12746, 708]

private def certG23 : Array ℕ :=
  #[119, 64, 1729, 1153, 1411, 897, 577, 641, 707, 385, 449, 515, 1991, 1092, 321, 1476, 1931,
    836, 193, 1673, 1547, 1864, 259, 964, 1291, 1807, 1225, 129, 1615, 1352, 1035, 775]

private def certG24 : Array ℕ :=
  #[120, 64, 5890, 1473, 4996, 833, 14082, 4615, 4552, 12807, 22274, 1989, 13188, 321, 4366,
    1220, 8648, 1611, 12558, 964, 21380, 29191, 46850, 193, 12744, 1099, 55042, 20999, 4252,
    1870, 63234, 709]

private def certG25 : Array ℕ :=
  #[121, 64, 1793, 5571, 897, 4933, 9667, 513, 449, 30147, 9029, 1350, 17859, 4429, 257,
    13125, 1993, 21317, 58819, 1610, 17221, 710, 1421, 4311, 34243, 1226, 8525, 29509, 129,
    46531, 25413, 1033]

private def certG26 : Array ℕ :=
  #[122, 64, 5954, 5507, 10050, 13699, 4806, 1603, 18242, 30083, 12998, 4491, 8902, 1348,
    30530, 21891, 34626, 62851, 29382, 1992, 25286, 836, 4310, 54659, 17094, 451, 55106,
    38275, 59202, 4253, 21190, 1224]

private def certG27 : Array ℕ :=
  #[123, 64, 1857, 1409, 1219, 1730, 705, 1090, 1287, 962, 1031, 385, 1543, 1990, 1349, 578,
    647, 450, 1675, 259, 519, 901, 193, 1803, 775, 1933, 1163, 322, 1483, 129, 1613, 838]

private def certG28 : Array ℕ :=
  #[124, 64, 6018, 5379, 5060, 4869, 4742, 1218, 9156, 29955, 4490, 707, 4428, 1607, 30594,
    4367, 17348, 12559, 29318, 450, 4308, 1356, 46978, 54531, 8524, 839, 55170, 29445, 29636,
    46339, 4254, 1999]

private def certG29 : Array ℕ :=
  #[125, 64, 1921, 1281, 961, 769, 641, 1667, 1605, 1860, 385, 1732, 321, 899, 835, 257, 1165,
    1486, 1037, 1423, 193, 1994, 1231, 1102, 1805, 517, 451, 708, 1549, 580, 129, 1354]

private def certG30 : Array ℕ :=
  #[126, 64, 6082, 1345, 10178, 1602, 14274, 577, 18370, 449, 22466, 1095, 26562, 1221, 30658,
    1863, 34754, 711, 38850, 837, 42946, 193, 47042, 1736, 51138, 322, 55234, 1480, 59330,
    967, 63426, 4255]

private def certG31 : Array ℕ :=
  #[127, 64, 1985, 5443, 1027, 13635, 9539, 4679, 515, 4553, 25923, 834, 17731, 706, 8775,
    21827, 259, 62787, 8649, 1228, 50499, 4309, 1609, 54595, 34115, 1417, 1679, 12745, 16967,
    46403, 42307, 129]

private def cert (n : ℕ) : ℕ :=
  let bank : Fin 32 → Array ℕ :=
    ![certG0, certG1, certG2, certG3, certG4, certG5, certG6, certG7, certG8, certG9, certG10,
      certG11, certG12, certG13, certG14, certG15, certG16, certG17, certG18, certG19,
      certG20, certG21, certG22, certG23, certG24, certG25, certG26, certG27, certG28,
      certG29, certG30, certG31];
  (bank (Fin.ofNat 32 (n / 32)))[n % 32]!

private def test (u v : Fin 32) : Prop :=
  let t := cert (32 * u.val + v.val);
  let x := t % 64;
  let y := (t >>> 6) % 64;
  let z := t >>> 12;
  if good u v then ∀ i : Fin 11, conv x (u.val + 32) i + conv y v.val i = oneV i
  else
    1 < x ∧
      x < 64 ∧
        (∀ i : Fin 11, pad (u.val + 32) i = conv x y i) ∧
          ∀ i : Fin 11, pad v.val i = conv x z i

private theorem test0 : ∀ v : Fin 32, test 0 v := by unfold test; decide +kernel

private theorem test1 : ∀ v : Fin 32, test 1 v := by unfold test; decide +kernel

private theorem test2 : ∀ v : Fin 32, test 2 v := by unfold test; decide +kernel

private theorem test3 : ∀ v : Fin 32, test 3 v := by unfold test; decide +kernel

private theorem test4 : ∀ v : Fin 32, test 4 v := by unfold test; decide +kernel

private theorem test5 : ∀ v : Fin 32, test 5 v := by unfold test; decide +kernel

private theorem test6 : ∀ v : Fin 32, test 6 v := by unfold test; decide +kernel

private theorem test7 : ∀ v : Fin 32, test 7 v := by unfold test; decide +kernel

private theorem test8 : ∀ v : Fin 32, test 8 v := by unfold test; decide +kernel

private theorem test9 : ∀ v : Fin 32, test 9 v := by unfold test; decide +kernel

private theorem test10 : ∀ v : Fin 32, test 10 v := by unfold test; decide +kernel

private theorem test11 : ∀ v : Fin 32, test 11 v := by unfold test; decide +kernel

private theorem test12 : ∀ v : Fin 32, test 12 v := by unfold test; decide +kernel

private theorem test13 : ∀ v : Fin 32, test 13 v := by unfold test; decide +kernel

private theorem test14 : ∀ v : Fin 32, test 14 v := by unfold test; decide +kernel

private theorem test15 : ∀ v : Fin 32, test 15 v := by unfold test; decide +kernel

private theorem test16 : ∀ v : Fin 32, test 16 v := by unfold test; decide +kernel

private theorem test17 : ∀ v : Fin 32, test 17 v := by unfold test; decide +kernel

private theorem test18 : ∀ v : Fin 32, test 18 v := by unfold test; decide +kernel

private theorem test19 : ∀ v : Fin 32, test 19 v := by unfold test; decide +kernel

private theorem test20 : ∀ v : Fin 32, test 20 v := by unfold test; decide +kernel

private theorem test21 : ∀ v : Fin 32, test 21 v := by unfold test; decide +kernel

private theorem test22 : ∀ v : Fin 32, test 22 v := by unfold test; decide +kernel

private theorem test23 : ∀ v : Fin 32, test 23 v := by unfold test; decide +kernel

private theorem test24 : ∀ v : Fin 32, test 24 v := by unfold test; decide +kernel

private theorem test25 : ∀ v : Fin 32, test 25 v := by unfold test; decide +kernel

private theorem test26 : ∀ v : Fin 32, test 26 v := by unfold test; decide +kernel

private theorem test27 : ∀ v : Fin 32, test 27 v := by unfold test; decide +kernel

private theorem test28 : ∀ v : Fin 32, test 28 v := by unfold test; decide +kernel

private theorem test29 : ∀ v : Fin 32, test 29 v := by unfold test; decide +kernel

private theorem test30 : ∀ v : Fin 32, test 30 v := by unfold test; decide +kernel

private theorem test31 : ∀ v : Fin 32, test 31 v := by unfold test; decide +kernel

private theorem allT (u v : Fin 32) : test u v := by
  fin_cases u
  · exact test0 v
  · exact test1 v
  · exact test2 v
  · exact test3 v
  · exact test4 v
  · exact test5 v
  · exact test6 v
  · exact test7 v
  · exact test8 v
  · exact test9 v
  · exact test10 v
  · exact test11 v
  · exact test12 v
  · exact test13 v
  · exact test14 v
  · exact test15 v
  · exact test16 v
  · exact test17 v
  · exact test18 v
  · exact test19 v
  · exact test20 v
  · exact test21 v
  · exact test22 v
  · exact test23 v
  · exact test24 v
  · exact test25 v
  · exact test26 v
  · exact test27 v
  · exact test28 v
  · exact test29 v
  · exact test30 v
  · exact test31 v

private theorem cop (u v : Fin 32) :
    IsCoprime (pol (u.val + 32)) (pol v.val) ↔ good u v = true := by
  have t := allT u v; unfold test at t; dsimp only at t
  by_cases h : good u v = true
  · simp only [h, ite_true] at t; exact ⟨fun _ ↦ h, fun _ ↦ bez _ _ _ _ t⟩
  · simp only [h] at t; obtain ⟨p, q, hx, hy⟩ := t
    exact
      ⟨fun hh ↦
        False.elim (notUnit _ p q (hh.isRelPrime (divides _ _ _ hx) (divides _ _ _ hy))),
        fun no ↦ False.elim (h no)⟩

private theorem fgood (u v : Fin 32) : Squarefree (f u v) ↔ good u v = true := by
  let a := pol (u.val + 32); let b := pol v.val
  have zeroD (t : R) : (t ^ 2).derivative = 0 := by
    rw [Polynomial.derivative_pow]
    simp only [Nat.cast_ofNat, show (2 : F) = 0 by decide, Polynomial.C_0, zero_mul]
  have df : (f u v).derivative = b ^ 2 := by
    unfold f
    rw [Polynomial.derivative_add, Polynomial.derivative_mul, zeroD, zeroD,
      Polynomial.derivative_X];
    simp [b]
  rw [← PerfectField.separable_iff_squarefree, Polynomial.separable_def, df];
  change IsCoprime (a ^ 2 + Polynomial.X * b ^ 2) (b ^ 2) ↔ _
  rw [mul_comm Polynomial.X, IsCoprime.add_mul_left_left_iff,
    IsCoprime.pow_left_iff (by
  decide : 0 < 2), IsCoprime.pow_right_iff (by decide : 0 < 2)]
  exact cop u v

private def shift (u c : Fin 32) : Fin 32 :=
  Fin.ofNat 32 (u.val ^^^ c.val)

private theorem addP (a b c : ℕ) (h : ∀ j : Fin 6, bit c j.val = bit a j.val + bit b j.val) :
    pol c = pol a + pol b := by
  unfold pol
  rw [show bit c 0 = bit a 0 + bit b 0 from h 0, show bit c 1 = bit a 1 + bit b 1 from h 1,
    show bit c 2 = bit a 2 + bit b 2 from h 2, show bit c 3 = bit a 3 + bit b 3 from h 3,
    show bit c 4 = bit a 4 + bit b 4 from h 4, show bit c 5 = bit a 5 + bit b 5 from h 5];
  simp only [map_add]; ring

private theorem moved (u v c : Fin 32) : f u v + pol c.val ^ 2 = f (shift u c) v := by
  have e : pol ((shift u c).val + 32) = pol (u.val + 32) + pol c.val :=
    addP _ _ _
      ((by decide +kernel :
          ∀ u c : Fin 32,
            ∀ j : Fin 6,
              bit ((shift u c).val + 32) j.val = bit (u.val + 32) j.val + bit c.val j.val)
        u c)
  unfold f; rw [e, add_pow_char _ _ 2]; ring

private theorem oneP : pol 1 = 1 := by
  unfold pol
  rw [show bit 1 0 = 1 by decide +kernel, show bit 1 1 = 0 by decide +kernel,
    show bit 1 2 = 0 by decide +kernel, show bit 1 3 = 0 by decide +kernel,
    show bit 1 4 = 0 by decide +kernel, show bit 1 5 = 0 by decide +kernel];
  simp

private theorem moved1 (u v : Fin 32) : f u v + 1 = f (shift u 1) v := by
  simpa [oneP] using moved u v 1

private noncomputable def expanded (u v : Fin 32) : R :=
  Polynomial.C (bit u.val 0) * Polynomial.X ^ 0 +
                      Polynomial.C (bit v.val 0) * Polynomial.X ^ 1 +
                    Polynomial.C (bit u.val 1) * Polynomial.X ^ 2 +
                  Polynomial.C (bit v.val 1) * Polynomial.X ^ 3 +
                Polynomial.C (bit u.val 2) * Polynomial.X ^ 4 +
              Polynomial.C (bit v.val 2) * Polynomial.X ^ 5 +
            Polynomial.C (bit u.val 3) * Polynomial.X ^ 6 +
          Polynomial.C (bit v.val 3) * Polynomial.X ^ 7 +
        Polynomial.C (bit u.val 4) * Polynomial.X ^ 8 +
      Polynomial.C (bit v.val 4) * Polynomial.X ^ 9 +
    Polynomial.C (1) * Polynomial.X ^ 10

private theorem doubleP (a : ℕ) :
    (pol a) ^ 2 =
      Polynomial.C (bit a 0) * Polynomial.X ^ 0 + Polynomial.C (bit a 1) * Polynomial.X ^ 2 +
              Polynomial.C (bit a 2) * Polynomial.X ^ 4 +
            Polynomial.C (bit a 3) * Polynomial.X ^ 6 +
          Polynomial.C (bit a 4) * Polynomial.X ^ 8 +
        Polynomial.C (bit a 5) * Polynomial.X ^ 10 :=
  by unfold pol; simp only [add_pow_char _ _ 2, mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul]

private theorem expand (u v : Fin 32) : f u v = expanded u v := by
  have lo : ∀ j : Fin 5, bit (u.val + 32) j.val = bit u.val j.val :=
    (by decide +kernel : ∀ u : Fin 32, ∀ j : Fin 5, bit (u.val + 32) j.val = bit u.val j.val)
      u
  have hi : bit (u.val + 32) 5 = 1 :=
    (by decide +kernel : ∀ u : Fin 32, bit (u.val + 32) 5 = 1) u
  have top : bit v.val 5 = 0 := (by decide +kernel : ∀ v : Fin 32, bit v.val 5 = 0) v
  unfold f expanded;
  rw [doubleP, doubleP, hi, top, show bit (u.val + 32) 0 = bit u.val 0 from lo 0,
    show bit (u.val + 32) 1 = bit u.val 1 from lo 1,
    show bit (u.val + 32) 2 = bit u.val 2 from lo 2,
    show bit (u.val + 32) 3 = bit u.val 3 from lo 3,
    show bit (u.val + 32) 4 = bit u.val 4 from lo 4];
  simp only [map_zero, map_one]; ring

private theorem fc (u v : Fin 32) (j : ℕ) :
    (f u v).coeff j =
      if j = 10 then 1
      else if j < 10 then bit (if j % 2 = 0 then u.val else v.val) (j / 2) else 0 := by
  rw [expand]; unfold expanded;
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_add];
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : j ≤ 10
  · interval_cases j <;> norm_num
  · simp only [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j ≠ 3 by omega, show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega,
      show j ≠ 7 by omega, show j ≠ 8 by omega, show j ≠ 9 by omega, show j ≠ 10 by omega,
      show ¬j < 10 by omega, ite_false, add_zero]

private theorem digits (x : Fin 5 → F) : ∃! u : Fin 32, ∀ i : Fin 5, bit u.val i.val = x i :=
  by revert x; unfold ExistsUnique; decide +kernel

private theorem rangeF (p : R) : (p.Monic ∧ p.natDegree = 10) ↔ ∃! t : T, f t.1 t.2 = p := by
  constructor
  · rintro ⟨hm, hd⟩; obtain ⟨u, hu, uu⟩ := digits (fun i ↦ p.coeff (2 * i.val));
    obtain ⟨v, hv, uv⟩ := digits (fun i ↦ p.coeff (2 * i.val + 1))
    have e : p.coeff 10 = 1 := hd ▸ hm.coeff_natDegree
    have find (a b : Fin 32) (eq : f a b = p) :
      (∀ i : Fin 5, bit a.val i.val = p.coeff (2 * i.val)) ∧
        ∀ i : Fin 5, bit b.val i.val = p.coeff (2 * i.val + 1) := by
      constructor
      · intro i; rw [← eq, fc];
        simp only [show 2 * i.val ≠ 10 by omega, show 2 * i.val < 10 by omega,
          show (2 * i.val) % 2 = 0 by omega, show 2 * i.val / 2 = i.val by omega, ite_false,
          ite_true]
      · intro i; rw [← eq, fc];
        simp only [show 2 * i.val + 1 ≠ 10 by omega, show 2 * i.val + 1 < 10 by omega,
          show (2 * i.val + 1) % 2 ≠ 0 by omega, show (2 * i.val + 1) / 2 = i.val by omega,
          ite_false, ite_true]
    refine ⟨(u, v), ?_, ?_⟩
    · apply AddMonoidAlgebra.ext; apply DFunLike.ext
      intro j; rw [fc]; by_cases eq : j = 10
      · subst j; simpa only [ite_true] using e.symm
      · by_cases lt : j < 10
        · let i : Fin 5 := ⟨j / 2, by omega⟩; by_cases ev : j % 2 = 0
          · simp only [eq, lt, ev, ite_false, ite_true];
            exact (hu i).trans (congrArg p.coeff (show 2 * i.val = j by dsimp [i]; omega))
          · simp only [eq, lt, ev, ite_false, ite_true];
            exact (hv i).trans (congrArg p.coeff (show 2 * i.val + 1 = j by dsimp [i]; omega))
        · simp only [eq, lt, ite_false];
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (n := j) (by omega)).symm
    · rintro ⟨a, b⟩ h; obtain ⟨ea, eb⟩ := find a b h; exact Prod.ext (uu _ ea) (uv _ eb)
  · rintro ⟨t, rfl, _⟩;
    have hi : (f t.1 t.2).natDegree ≤ 10 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        (fun n hn ↦ by
    rw [fc]; simp [show n ≠ 10 by omega, show ¬n < 10 by omega])
    have nc : (f t.1 t.2).coeff 10 = 1 := by rw [fc]; simp
    have hd := (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hi (nc.trans_ne one_ne_zero));
    exact
      ⟨by change (f t.1 t.2).leadingCoeff = 1; rw [← Polynomial.coeff_natDegree, hd, nc], hd⟩

private def tab : Fin 30 → Fin 3 → ℕ :=
  table

private def statistic (m : Fin 30) (j : Fin 3) : ℕ :=
  let c := Fin.ofNat 32 (m.val + 2);
  ((univ : Finset T).filter
      (fun t ↦
        good t.1 t.2 && good (shift t.1 c) t.2 && (j.val == 0 || good (shift t.1 1) t.2) &&
          (j.val != 2 || good (shift (shift t.1 1) c) t.2))).card

private theorem count0 : ∀ j : Fin 3, statistic 0 j = tab 0 j := by decide +kernel

private theorem count1 : ∀ j : Fin 3, statistic 1 j = tab 1 j := by decide +kernel

private theorem count2 : ∀ j : Fin 3, statistic 2 j = tab 2 j := by decide +kernel

private theorem count3 : ∀ j : Fin 3, statistic 3 j = tab 3 j := by decide +kernel

private theorem count4 : ∀ j : Fin 3, statistic 4 j = tab 4 j := by decide +kernel

private theorem count5 : ∀ j : Fin 3, statistic 5 j = tab 5 j := by decide +kernel

private theorem count6 : ∀ j : Fin 3, statistic 6 j = tab 6 j := by decide +kernel

private theorem count7 : ∀ j : Fin 3, statistic 7 j = tab 7 j := by decide +kernel

private theorem count8 : ∀ j : Fin 3, statistic 8 j = tab 8 j := by decide +kernel

private theorem count9 : ∀ j : Fin 3, statistic 9 j = tab 9 j := by decide +kernel

private theorem count10 : ∀ j : Fin 3, statistic 10 j = tab 10 j := by decide +kernel

private theorem count11 : ∀ j : Fin 3, statistic 11 j = tab 11 j := by decide +kernel

private theorem count12 : ∀ j : Fin 3, statistic 12 j = tab 12 j := by decide +kernel

private theorem count13 : ∀ j : Fin 3, statistic 13 j = tab 13 j := by decide +kernel

private theorem count14 : ∀ j : Fin 3, statistic 14 j = tab 14 j := by decide +kernel

private theorem count15 : ∀ j : Fin 3, statistic 15 j = tab 15 j := by decide +kernel

private theorem count16 : ∀ j : Fin 3, statistic 16 j = tab 16 j := by decide +kernel

private theorem count17 : ∀ j : Fin 3, statistic 17 j = tab 17 j := by decide +kernel

private theorem count18 : ∀ j : Fin 3, statistic 18 j = tab 18 j := by decide +kernel

private theorem count19 : ∀ j : Fin 3, statistic 19 j = tab 19 j := by decide +kernel

private theorem count20 : ∀ j : Fin 3, statistic 20 j = tab 20 j := by decide +kernel

private theorem count21 : ∀ j : Fin 3, statistic 21 j = tab 21 j := by decide +kernel

private theorem count22 : ∀ j : Fin 3, statistic 22 j = tab 22 j := by decide +kernel

private theorem count23 : ∀ j : Fin 3, statistic 23 j = tab 23 j := by decide +kernel

private theorem count24 : ∀ j : Fin 3, statistic 24 j = tab 24 j := by decide +kernel

private theorem count25 : ∀ j : Fin 3, statistic 25 j = tab 25 j := by decide +kernel

private theorem count26 : ∀ j : Fin 3, statistic 26 j = tab 26 j := by decide +kernel

private theorem count27 : ∀ j : Fin 3, statistic 27 j = tab 27 j := by decide +kernel

private theorem count28 : ∀ j : Fin 3, statistic 28 j = tab 28 j := by decide +kernel

private theorem count29 : ∀ j : Fin 3, statistic 29 j = tab 29 j := by decide +kernel

private theorem getCount (m : Fin 30) (j : Fin 3) : statistic m j = tab m j := by
  fin_cases m
  · exact count0 j
  · exact count1 j
  · exact count2 j
  · exact count3 j
  · exact count4 j
  · exact count5 j
  · exact count6 j
  · exact count7 j
  · exact count8 j
  · exact count9 j
  · exact count10 j
  · exact count11 j
  · exact count12 j
  · exact count13 j
  · exact count14 j
  · exact count15 j
  · exact count16 j
  · exact count17 j
  · exact count18 j
  · exact count19 j
  · exact count20 j
  · exact count21 j
  · exact count22 j
  · exact count23 j
  · exact count24 j
  · exact count25 j
  · exact count26 j
  · exact count27 j
  · exact count28 j
  · exact count29 j

private theorem extStats (m : Fin 30) :
    let A := tab m 0
    let C := tab m 2
    let n := m.val + 2
    198 ≤ A ∧ A ≤ 490 ∧ (A = 490 ↔ n = 18) ∧
            (A = 198 ↔ n ∈ ({19, 25, 31} : Finset ℕ)) ∧ 136 ≤ C ∧ C ≤ 176 ∧
            (C = 136 ↔ n ∈ ({2, 3, 4, 5, 16, 17} : Finset ℕ)) ∧
            (C = 176 ↔ n ∈ ({26, 27, 28, 29} : Finset ℕ)) := by
  revert m
  decide +kernel

open Classical in
/-- **Squarefree quartets of monic degree-ten polynomials over two**

Over the field of two elements, every monic polynomial of degree ten has a unique form
$f=A^2+tB^2$, with $A$ monic of degree five and $\deg B < 5$ (including $B=0$).
There are 512 squarefree polynomials in this family. For each nonconstant $c$ of degree
at most four, count the squarefree pairs $f,f+c^2$, then require squarefreeness of $f+1$,
and finally of $f+1+c^2$ as well.

Write $m=\sum c_i2^i$ for $c=\sum c_i t^i$. The pair count is largest at $m=18$ (490) and
smallest at $19,25,31$ (198). The quartet count is largest at $26,27,28,29$ (176) and
smallest at $2,3,4,5,16,17$ (136). At 6 and 10 the pair counts both equal 456, but the
three- and four-translate counts are $182,168$ and $170,144$, respectively.

Source: Bjorn Poonen, [Sieve methods for varieties over finite fields and arithmetic schemes](https://math.mit.edu/~poonen/papers/sieve.pdf#page=3),
Journal de Théorie des Nombres de Bordeaux 19(1) (2007), §§4–5, pp. 3–4 of the author's copy, for
squarefreeness over a polynomial ring. The simultaneous finite counts for degree-ten polynomials
are derived here. -/
public theorem squarefree_quartets_of_monic_degree_ten_polynomials_over_two :
    let bit (a i : ℕ) : ZMod 2 := if a.testBit i then 1 else 0
    let pol (a : ℕ) : Polynomial (ZMod 2) :=
      Polynomial.C (bit a 0) * Polynomial.X ^ 0 + Polynomial.C (bit a 1) * Polynomial.X ^ 1 +
              Polynomial.C (bit a 2) * Polynomial.X ^ 2 +
            Polynomial.C (bit a 3) * Polynomial.X ^ 3 +
          Polynomial.C (bit a 4) * Polynomial.X ^ 4 +
        Polynomial.C (bit a 5) * Polynomial.X ^ 5
    let f (u v : Fin 32) : Polynomial (ZMod 2) :=
      (pol (u.val + 32)) ^ 2 + Polynomial.X * (pol v.val) ^ 2
    let table (m : Fin 30) (i : Fin 3) : ℕ :=
      (![![300, 166, 136], ![300, 166, 136], ![300, 166, 136], ![300, 166, 136],
            ![456, 182, 168], ![212, 182, 168], ![300, 182, 168], ![324, 182, 168],
            ![456, 170, 144], ![200, 170, 144], ![456, 170, 144], ![200, 170, 144],
            ![324, 182, 168], ![300, 182, 168], ![300, 166, 136], ![300, 166, 136],
            ![490, 184, 172], ![198, 184, 172], ![456, 182, 168], ![212, 182, 168],
            ![306, 174, 152], ![306, 174, 152], ![456, 168, 140], ![198, 168, 140],
            ![306, 186, 176], ![324, 186, 176], ![324, 186, 176], ![306, 186, 176],
            ![456, 168, 140], ![198, 168, 140]] :
          Fin 30 → Fin 3 → ℕ)
        m i
    (∀ p : Polynomial (ZMod 2),
        (p.Monic ∧ p.natDegree = 10) ↔ ∃! t : Fin 32 × Fin 32, f t.1 t.2 = p) ∧
      ((univ : Finset (Fin 32 × Fin 32)).filter (fun t ↦ Squarefree (f t.1 t.2))).card = 512 ∧
        ∀ m : Fin 30,
          let z := pol (m.val + 2) ^ 2;
          let a :=
            univ.filter
              (fun t : Fin 32 × Fin 32 ↦ Squarefree (f t.1 t.2) ∧ Squarefree (f t.1 t.2 + z));
          let b := a.filter (fun t ↦ Squarefree (f t.1 t.2 + 1));
          let c := b.filter (fun t ↦ Squarefree (f t.1 t.2 + 1 + z));
          a.card = table m 0 ∧ b.card = table m 1 ∧ c.card = table m 2 ∧
            198 ≤ a.card ∧ a.card ≤ 490 ∧ (a.card = 490 ↔ m.val + 2 = 18) ∧
            (a.card = 198 ↔ m.val + 2 ∈ ({19, 25, 31} : Finset ℕ)) ∧ 136 ≤ c.card ∧ c.card ≤ 176 ∧
            (c.card = 136 ↔ m.val + 2 ∈ ({2, 3, 4, 5, 16, 17} : Finset ℕ)) ∧
            (c.card = 176 ↔ m.val + 2 ∈ ({26, 27, 28, 29} : Finset ℕ)) := by
  intro bit pol f table
  refine ⟨rangeF, ?_, ?_⟩
  · have e : f = MetaMathlibExt.f := rfl; rw [e]; simp_rw [fgood]; decide +kernel
  · intro m z a b c; let t : Fin 32 := ⟨m.val + 2, by omega⟩;
    have e (u v : Fin 32) : Squarefree (f u v + z) ↔ good (shift u t) v = true := by
      change Squarefree (MetaMathlibExt.f u v + MetaMathlibExt.pol t.val ^ 2) ↔ _;
      rw [moved, fgood]
    have g (u v : Fin 32) : Squarefree (f u v + 1) ↔ good (shift u 1) v = true := by
      change Squarefree (MetaMathlibExt.f u v + 1) ↔ _; rw [moved1, fgood]
    have h (u v : Fin 32) :
      Squarefree (f u v + 1 + z) ↔ good (shift (shift u 1) t) v = true := by
      change Squarefree (MetaMathlibExt.f u v + 1 + MetaMathlibExt.pol t.val ^ 2) ↔ _;
      rw [moved1, moved, fgood]
    have v (u v : Fin 32) : Squarefree (f u v) ↔ good u v = true := fgood u v
    have eqT : Fin.ofNat 32 (m.val + 2) = t := by
      apply Fin.ext
      change (m.val + 2) % 32 = m.val + 2; omega
    have rep (j : Fin 3) : (![a, b, c] j).card = statistic m j := by
      unfold statistic
      dsimp only; rw [eqT]; congr 1; ext u;
      fin_cases j <;>
          simp only [a, b, c, mem_filter, mem_univ, true_and, e, g, h, v, Bool.and_eq_true,
            Bool.or_eq_true] <;>
        simp
    have ha : a.card = tab m 0 := (rep 0).trans (getCount m 0)
    have hb : b.card = tab m 1 := (rep 1).trans (getCount m 1)
    have hc : c.card = tab m 2 := (rep 2).trans (getCount m 2)
    refine ⟨ha, hb, hc, ?_⟩
    rw [ha, hc]; exact extStats m

end MetaMathlibExt
