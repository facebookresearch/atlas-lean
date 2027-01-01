/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.ResidueClass
import Mathlib

/-! # A finite crossover in the prime race modulo four -/

namespace MetaMathlibExt

open Finset

private def trial : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
    41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173]

private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trial.all (fun p ↦ p == n || n % p != 0)

private theorem small_spec {n : ℕ} (bound : n ≤ 30000) : smallPrime n = true ↔ n.Prime := by
  have table : ∀ p : Fin 174, p.val.Prime → p.val ∈ trial := by decide +kernel
  have primeTable : ∀ p ∈ trial, Nat.Prime p := by decide +kernel
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hn, h⟩; by_contra notPrime
    have sq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have lt : n.minFac < 174 := by nlinarith
    have prm := Nat.minFac_prime (by omega : n ≠ 1)
    rcases h _ (table ⟨_, lt⟩ prm) with e | e
    · exact notPrime (e ▸ prm)
    · exact e (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n))
  · intro h; refine ⟨h.two_le, ?_⟩; intro p hp
    by_cases eq : p ∣ n
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (primeTable p hp) h).mp eq)
    · exact Or.inr (Nat.dvd_iff_mod_eq_zero.not.mp eq)

private def testPrime (n : ℕ) : Bool :=
  if n ≤ 30000 then smallPrime n else decide n.Prime

private theorem test_spec (n : ℕ) : testPrime n = true ↔ n.Prime := by
  unfold testPrime; split <;> rename_i h
  · exact small_spec h
  · simp

private abbrev score (n a : ℕ) := Nat.primeCountingMod n 4 a
private def inc (n a : ℕ) : ℕ := if testPrime n && (n % 4 == a % 4) then 1 else 0
private theorem next (n a : ℕ) : score (n+1) a = score n a + inc (n+1) a := by
  have hi : inc (n + 1) a = (if (n + 1).Prime ∧ n + 1 ≡ a [MOD 4] then 1 else 0) := by
    unfold inc
    by_cases h : (n+1).Prime ∧ (n+1) % 4 = a % 4 <;>
      simp [Bool.and_eq_true,test_spec,Nat.ModEq,h]
  simp only [score, Nat.primeCountingMod_eq_card_filter_range, ←Nat.count_eq_card_filter_range, hi]
  exact Nat.count_succ _ _
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ
private def data (n : ℕ) : Row :=
  (score n 1,score n 3,Nat.count (fun x ↦ 0<x ∧ score x 3<score x 1) (n+1),
   Nat.count (fun x ↦ 0<x ∧ score x 1=score x 3) (n+1),
   Nat.count (fun x ↦ 0<x ∧ score x 1<score x 3) (n+1))
private def step (x : ℕ) (s : Row) : Row :=
  let a := s.1 + inc x 1; let b := s.2.1 + inc x 3
  (a,b,s.2.2.1+(if b<a then 1 else 0),s.2.2.2.1+(if a=b then 1 else 0),
    s.2.2.2.2+(if a<b then 1 else 0))
private theorem step_data (n : ℕ) : step (n+1) (data n) = data (n+1) := by
  simp only [step,data,←next,Nat.count_succ _ (n+1),Nat.zero_lt_succ,true_and]
private def scan : ℕ → ℕ → Row → Row
  | 0,_,s => s
  | k+1,x,s => scan k (x+1) (step (x+1) s)
private theorem scan_data (k x : ℕ) : scan k x (data x) = data (x+k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [scan,step_data,ih];congr 1;omega

private def verify (x : ℕ) (s : Row) : List (ℕ × Row) → Bool
  | [] => true
  | (y,t) :: rest => decide (x ≤ y) && decide (scan (y-x) x s = t) && verify y t rest

private theorem verify_sound (xs : List (ℕ × Row)) (x : ℕ) (s : Row) (h : data x = s)
    (hv : verify x s xs = true) : ∀ z ∈ xs, data z.1 = z.2 := by
  induction xs generalizing x s with
  | nil => simp
  | cons z zs ih =>
    rcases z with ⟨y,t⟩
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
    have eq : data y = t := by
      have H := scan_data (y-x) x
      rw [show x+(y-x)=y by omega,h] at H
      exact H.symm.trans hv.1.2
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact eq
    · exact ih y t eq hv.2 w hw

private theorem atZero : data 0 = (0, 0, 0, 0, 0) := by decide +kernel

private def samples2048 : List (ℕ × Row) := [
    (128, (14, 16, 0, 8, 120)),
    (256, (24, 29, 0, 8, 248)),
    (384, (35, 40, 0, 8, 376)),
    (512, (45, 51, 0, 10, 502)),
    (640, (54, 60, 0, 10, 630)),
    (768, (64, 70, 0, 10, 758)),
    (896, (74, 79, 0, 10, 886)),
    (1024, (83, 88, 0, 10, 1014)),
    (1152, (92, 97, 0, 10, 1142)),
    (1280, (102, 104, 0, 10, 1270)),
    (1408, (109, 112, 0, 10, 1398)),
    (1536, (116, 125, 0, 10, 1526)),
    (1664, (125, 135, 0, 10, 1654)),
    (1792, (135, 142, 0, 10, 1782)),
    (1920, (142, 150, 0, 10, 1910)),
    (2048, (149, 159, 0, 10, 2038))]

private theorem at2048 : data 2048 = (149, 159, 0, 10, 2038) := by
  have h : verify 0 (0, 0, 0, 0, 0) samples2048 = true := by decide +kernel
  exact verify_sound _ _ _ atZero h (2048, _) (by decide +kernel)

private def samples4096 : List (ℕ × Row) := [
    (2176, (159, 166, 0, 10, 2166)),
    (2304, (167, 174, 0, 10, 2294)),
    (2432, (176, 183, 0, 10, 2422)),
    (2560, (183, 191, 0, 10, 2550)),
    (2688, (190, 199, 0, 10, 2678)),
    (2816, (201, 207, 0, 10, 2806)),
    (2944, (208, 215, 0, 10, 2934)),
    (3072, (216, 222, 0, 10, 3062)),
    (3200, (222, 229, 0, 10, 3190)),
    (3328, (230, 237, 0, 10, 3318)),
    (3456, (237, 244, 0, 10, 3446)),
    (3584, (246, 255, 0, 10, 3574)),
    (3712, (255, 262, 0, 10, 3702)),
    (3840, (262, 269, 0, 10, 3830)),
    (3968, (268, 280, 0, 10, 3958)),
    (4096, (276, 287, 0, 10, 4086))]

private theorem at4096 : data 4096 = (276, 287, 0, 10, 4086) := by
  have h : verify 2048 (149, 159, 0, 10, 2038) samples4096 = true := by decide +kernel
  exact verify_sound _ _ _ at2048 h (4096, _) (by decide +kernel)

private def samples6144 : List (ℕ × Row) := [
    (4224, (283, 294, 0, 10, 4214)),
    (4352, (292, 301, 0, 10, 4342)),
    (4480, (299, 307, 0, 10, 4470)),
    (4608, (306, 316, 0, 10, 4598)),
    (4736, (314, 324, 0, 10, 4726)),
    (4864, (320, 330, 0, 10, 4854)),
    (4992, (328, 338, 0, 10, 4982)),
    (5120, (335, 349, 0, 10, 5110)),
    (5248, (341, 355, 0, 10, 5238)),
    (5376, (347, 360, 0, 10, 5366)),
    (5504, (356, 370, 0, 10, 5494)),
    (5632, (361, 377, 0, 10, 5622)),
    (5760, (372, 384, 0, 10, 5750)),
    (5888, (380, 394, 0, 10, 5878)),
    (6016, (383, 401, 0, 10, 6006)),
    (6144, (392, 408, 0, 10, 6134))]

private theorem at6144 : data 6144 = (392, 408, 0, 10, 6134) := by
  have h : verify 4096 (276, 287, 0, 10, 4086) samples6144 = true := by decide +kernel
  exact verify_sound _ _ _ at4096 h (6144, _) (by decide +kernel)

private def samples8192 : List (ℕ × Row) := [
    (6272, (399, 416, 0, 10, 6262)),
    (6400, (409, 424, 0, 10, 6390)),
    (6528, (415, 427, 0, 10, 6518)),
    (6656, (422, 434, 0, 10, 6646)),
    (6784, (431, 441, 0, 10, 6774)),
    (6912, (437, 451, 0, 10, 6902)),
    (7040, (444, 460, 0, 10, 7030)),
    (7168, (449, 466, 0, 10, 7158)),
    (7296, (455, 473, 0, 10, 7286)),
    (7424, (463, 477, 0, 10, 7414)),
    (7552, (473, 484, 0, 10, 7542)),
    (7680, (481, 491, 0, 10, 7670)),
    (7808, (488, 498, 0, 10, 7798)),
    (7936, (496, 505, 0, 10, 7926)),
    (8064, (502, 510, 0, 10, 8054)),
    (8192, (509, 518, 0, 10, 8182))]

private theorem at8192 : data 8192 = (509, 518, 0, 10, 8182) := by
  have h : verify 6144 (392, 408, 0, 10, 6134) samples8192 = true := by decide +kernel
  exact verify_sound _ _ _ at6144 h (8192, _) (by decide +kernel)

private def samples10000 : List (ℕ × Row) := [
    (8320, (518, 525, 0, 10, 8310)),
    (8448, (524, 532, 0, 10, 8438)),
    (8576, (530, 537, 0, 10, 8566)),
    (8704, (540, 543, 0, 10, 8694)),
    (8832, (546, 553, 0, 10, 8822)),
    (8960, (553, 559, 0, 10, 8950)),
    (9088, (559, 567, 0, 10, 9078)),
    (9216, (567, 574, 0, 10, 9206)),
    (9344, (575, 581, 0, 10, 9334)),
    (9472, (583, 589, 0, 10, 9462)),
    (9600, (587, 596, 0, 10, 9590)),
    (9728, (596, 602, 0, 10, 9718)),
    (9856, (603, 611, 0, 10, 9846)),
    (9984, (609, 619, 0, 10, 9974)),
    (10000, (609, 619, 0, 10, 9990))]

private theorem at10000 : data 10000 = (609, 619, 0, 10, 9990) := by
  have h : verify 8192 (509, 518, 0, 10, 8182) samples10000 = true := by decide +kernel
  exact verify_sound _ _ _ at8192 h (10000, _) (by decide +kernel)

private def samples10240 : List (ℕ × Row) := [
    (10128, (614, 627, 0, 10, 10118)),
    (10240, (620, 633, 0, 10, 10230))]

private theorem at10240 : data 10240 = (620, 633, 0, 10, 10230) := by
  have h : verify 10000 (609, 619, 0, 10, 9990) samples10240 = true := by decide +kernel
  exact verify_sound _ _ _ at10000 h (10240, _) (by decide +kernel)

private def samples12288 : List (ℕ × Row) := [
    (10368, (629, 641, 0, 10, 10358)),
    (10496, (635, 647, 0, 10, 10486)),
    (10624, (642, 652, 0, 10, 10614)),
    (10752, (646, 663, 0, 10, 10742)),
    (10880, (652, 669, 0, 10, 10870)),
    (11008, (659, 676, 0, 10, 10998)),
    (11136, (664, 684, 0, 10, 11126)),
    (11264, (672, 689, 0, 10, 11254)),
    (11392, (678, 695, 0, 10, 11382)),
    (11520, (682, 706, 0, 10, 11510)),
    (11648, (688, 710, 0, 10, 11638)),
    (11776, (694, 714, 0, 10, 11766)),
    (11904, (701, 724, 0, 10, 11894)),
    (12032, (707, 732, 0, 10, 12022)),
    (12160, (717, 737, 0, 10, 12150)),
    (12288, (724, 744, 0, 10, 12278))]

private theorem at12288 : data 12288 = (724, 744, 0, 10, 12278) := by
  have h : verify 10240 (620, 633, 0, 10, 10230) samples12288 = true := by decide +kernel
  exact verify_sound _ _ _ at10240 h (12288, _) (by decide +kernel)

private def samples14336 : List (ℕ × Row) := [
    (12416, (732, 749, 0, 10, 12406)),
    (12544, (740, 757, 0, 10, 12534)),
    (12672, (749, 764, 0, 10, 12662)),
    (12800, (755, 770, 0, 10, 12790)),
    (12928, (763, 776, 0, 10, 12918)),
    (13056, (771, 783, 0, 10, 13046)),
    (13184, (775, 793, 0, 10, 13174)),
    (13312, (781, 798, 0, 10, 13302)),
    (13440, (787, 804, 0, 10, 13430)),
    (13568, (794, 810, 0, 10, 13558)),
    (13696, (802, 816, 0, 10, 13686)),
    (13824, (809, 823, 0, 10, 13814)),
    (13952, (817, 830, 0, 10, 13942)),
    (14080, (822, 836, 0, 10, 14070)),
    (14208, (828, 842, 0, 10, 14198)),
    (14336, (833, 847, 0, 10, 14326))]

private theorem at14336 : data 14336 = (833, 847, 0, 10, 14326) := by
  have h : verify 12288 (724, 744, 0, 10, 12278) samples14336 = true := by decide +kernel
  exact verify_sound _ _ _ at12288 h (14336, _) (by decide +kernel)

private def samples16384 : List (ℕ × Row) := [
    (14464, (840, 855, 0, 10, 14454)),
    (14592, (846, 862, 0, 10, 14582)),
    (14720, (855, 866, 0, 10, 14710)),
    (14848, (861, 877, 0, 10, 14838)),
    (14976, (866, 886, 0, 10, 14966)),
    (15104, (873, 890, 0, 10, 15094)),
    (15232, (880, 896, 0, 10, 15222)),
    (15360, (888, 905, 0, 10, 15350)),
    (15488, (895, 912, 0, 10, 15478)),
    (15616, (901, 918, 0, 10, 15606)),
    (15744, (907, 928, 0, 10, 15734)),
    (15872, (913, 934, 0, 10, 15862)),
    (16000, (920, 941, 0, 10, 15990)),
    (16128, (927, 949, 0, 10, 16118)),
    (16256, (934, 954, 0, 10, 16246)),
    (16384, (941, 958, 0, 10, 16374))]

private theorem at16384 : data 16384 = (941, 958, 0, 10, 16374) := by
  have h : verify 14336 (833, 847, 0, 10, 14326) samples16384 = true := by decide +kernel
  exact verify_sound _ _ _ at14336 h (16384, _) (by decide +kernel)

private def samples18432 : List (ℕ × Row) := [
    (16512, (948, 963, 0, 10, 16502)),
    (16640, (953, 970, 0, 10, 16630)),
    (16768, (960, 977, 0, 10, 16758)),
    (16896, (962, 985, 0, 10, 16886)),
    (17024, (968, 993, 0, 10, 17014)),
    (17152, (976, 998, 0, 10, 17142)),
    (17280, (979, 1006, 0, 10, 17270)),
    (17408, (988, 1013, 0, 10, 17398)),
    (17536, (994, 1021, 0, 10, 17526)),
    (17664, (1000, 1028, 0, 10, 17654)),
    (17792, (1008, 1033, 0, 10, 17782)),
    (17920, (1011, 1041, 0, 10, 17910)),
    (18048, (1019, 1048, 0, 10, 18038)),
    (18176, (1028, 1053, 0, 10, 18166)),
    (18304, (1037, 1059, 0, 10, 18294)),
    (18432, (1044, 1065, 0, 10, 18422))]

private theorem at18432 : data 18432 = (1044, 1065, 0, 10, 18422) := by
  have h : verify 16384 (941, 958, 0, 10, 16374) samples18432 = true := by decide +kernel
  exact verify_sound _ _ _ at16384 h (18432, _) (by decide +kernel)

private def samples20480 : List (ℕ × Row) := [
    (18560, (1053, 1071, 0, 10, 18550)),
    (18688, (1057, 1075, 0, 10, 18678)),
    (18816, (1064, 1081, 0, 10, 18806)),
    (18944, (1067, 1086, 0, 10, 18934)),
    (19072, (1073, 1091, 0, 10, 19062)),
    (19200, (1079, 1096, 0, 10, 19190)),
    (19328, (1086, 1103, 0, 10, 19318)),
    (19456, (1094, 1110, 0, 10, 19446)),
    (19584, (1102, 1119, 0, 10, 19574)),
    (19712, (1108, 1122, 0, 10, 19702)),
    (19840, (1114, 1128, 0, 10, 19830)),
    (19968, (1122, 1134, 0, 10, 19958)),
    (20096, (1128, 1142, 0, 10, 20086)),
    (20224, (1137, 1148, 0, 10, 20214)),
    (20352, (1144, 1153, 0, 10, 20342)),
    (20480, (1151, 1160, 0, 10, 20470))]

private theorem at20480 : data 20480 = (1151, 1160, 0, 10, 20470) := by
  have h : verify 18432 (1044, 1065, 0, 10, 18422) samples20480 = true := by decide +kernel
  exact verify_sound _ _ _ at18432 h (20480, _) (by decide +kernel)

private def samples22528 : List (ℕ × Row) := [
    (20608, (1156, 1166, 0, 10, 20598)),
    (20736, (1160, 1173, 0, 10, 20726)),
    (20864, (1167, 1178, 0, 10, 20854)),
    (20992, (1172, 1187, 0, 10, 20982)),
    (21120, (1178, 1194, 0, 10, 21110)),
    (21248, (1184, 1203, 0, 10, 21238)),
    (21376, (1189, 1207, 0, 10, 21366)),
    (21504, (1195, 1217, 0, 10, 21494)),
    (21632, (1205, 1223, 0, 10, 21622)),
    (21760, (1212, 1228, 0, 10, 21750)),
    (21888, (1217, 1237, 0, 10, 21878)),
    (22016, (1224, 1241, 0, 10, 22006)),
    (22144, (1230, 1251, 0, 10, 22134)),
    (22272, (1235, 1257, 0, 10, 22262)),
    (22400, (1241, 1265, 0, 10, 22390)),
    (22528, (1248, 1268, 0, 10, 22518))]

private theorem at22528 : data 22528 = (1248, 1268, 0, 10, 22518) := by
  have h : verify 20480 (1151, 1160, 0, 10, 20470) samples22528 = true := by decide +kernel
  exact verify_sound _ _ _ at20480 h (22528, _) (by decide +kernel)

private def samples24576 : List (ℕ × Row) := [
    (22656, (1254, 1276, 0, 10, 22646)),
    (22784, (1262, 1283, 0, 10, 22774)),
    (22912, (1267, 1289, 0, 10, 22902)),
    (23040, (1275, 1295, 0, 10, 23030)),
    (23168, (1280, 1304, 0, 10, 23158)),
    (23296, (1287, 1309, 0, 10, 23286)),
    (23424, (1293, 1314, 0, 10, 23414)),
    (23552, (1298, 1319, 0, 10, 23542)),
    (23680, (1307, 1327, 0, 10, 23670)),
    (23808, (1314, 1332, 0, 10, 23798)),
    (23936, (1323, 1339, 0, 10, 23926)),
    (24064, (1331, 1344, 0, 10, 24054)),
    (24192, (1340, 1351, 0, 10, 24182)),
    (24320, (1344, 1356, 0, 10, 24310)),
    (24448, (1349, 1364, 0, 10, 24438)),
    (24576, (1355, 1369, 0, 10, 24566))]

private theorem at24576 : data 24576 = (1355, 1369, 0, 10, 24566) := by
  have h : verify 22528 (1248, 1268, 0, 10, 22518) samples24576 = true := by decide +kernel
  exact verify_sound _ _ _ at22528 h (24576, _) (by decide +kernel)

private def samples26624 : List (ℕ × Row) := [
    (24704, (1358, 1376, 0, 10, 24694)),
    (24832, (1365, 1379, 0, 10, 24822)),
    (24960, (1370, 1386, 0, 10, 24950)),
    (25088, (1377, 1391, 0, 10, 25078)),
    (25216, (1383, 1397, 0, 10, 25206)),
    (25344, (1390, 1404, 0, 10, 25334)),
    (25472, (1397, 1412, 0, 10, 25462)),
    (25600, (1402, 1415, 0, 10, 25590)),
    (25728, (1410, 1421, 0, 10, 25718)),
    (25856, (1416, 1428, 0, 10, 25846)),
    (25984, (1422, 1435, 0, 10, 25974)),
    (26112, (1428, 1441, 0, 10, 26102)),
    (26240, (1436, 1446, 0, 10, 26230)),
    (26368, (1444, 1451, 0, 10, 26358)),
    (26496, (1449, 1459, 0, 10, 26486)),
    (26624, (1456, 1461, 0, 10, 26614))]

private theorem at26624 : data 26624 = (1456, 1461, 0, 10, 26614) := by
  have h : verify 24576 (1355, 1369, 0, 10, 24566) samples26624 = true := by decide +kernel
  exact verify_sound _ _ _ at24576 h (26624, _) (by decide +kernel)

private def samples26860 : List (ℕ × Row) := [
    (26752, (1466, 1469, 0, 10, 26742)),
    (26860, (1472, 1472, 0, 28, 26832))]

private theorem at26860 : data 26860 = (1472, 1472, 0, 28, 26832) := by
  have h : verify 26624 (1456, 1461, 0, 10, 26614) samples26860 = true := by decide +kernel
  exact verify_sound _ _ _ at26624 h (26860, _) (by decide +kernel)

private def samples26861 : List (ℕ × Row) := [
    (26861, (1473, 1472, 1, 28, 26832))]

private theorem at26861 : data 26861 = (1473, 1472, 1, 28, 26832) := by
  have h : verify 26860 (1472, 1472, 0, 28, 26832) samples26861 = true := by decide +kernel
  exact verify_sound _ _ _ at26860 h (26861, _) (by decide +kernel)

private def samples26862 : List (ℕ × Row) := [
    (26862, (1473, 1472, 2, 28, 26832))]

private theorem at26862 : data 26862 = (1473, 1472, 2, 28, 26832) := by
  have h : verify 26861 (1473, 1472, 1, 28, 26832) samples26862 = true := by decide +kernel
  exact verify_sound _ _ _ at26861 h (26862, _) (by decide +kernel)

private def samples26863 : List (ℕ × Row) := [
    (26863, (1473, 1473, 2, 29, 26832))]

private theorem at26863 : data 26863 = (1473, 1473, 2, 29, 26832) := by
  have h : verify 26862 (1473, 1472, 2, 28, 26832) samples26863 = true := by decide +kernel
  exact verify_sound _ _ _ at26862 h (26863, _) (by decide +kernel)

private def samples28672 : List (ℕ × Row) := [
    (26991, (1478, 1481, 2, 70, 26919)),
    (27119, (1484, 1489, 2, 70, 27047)),
    (27247, (1486, 1495, 2, 70, 27175)),
    (27375, (1492, 1500, 2, 70, 27303)),
    (27503, (1498, 1505, 2, 70, 27431)),
    (27631, (1503, 1511, 2, 70, 27559)),
    (27759, (1511, 1516, 2, 70, 27687)),
    (27887, (1515, 1527, 2, 70, 27815)),
    (28015, (1523, 1532, 2, 70, 27943)),
    (28143, (1528, 1540, 2, 70, 28071)),
    (28271, (1531, 1545, 2, 70, 28199)),
    (28399, (1537, 1551, 2, 70, 28327)),
    (28527, (1544, 1557, 2, 70, 28455)),
    (28655, (1551, 1568, 2, 70, 28583)),
    (28672, (1554, 1569, 2, 70, 28600))]

private theorem at28672 : data 28672 = (1554, 1569, 2, 70, 28600) := by
  have h : verify 26863 (1473, 1473, 2, 29, 26832) samples28672 = true := by decide +kernel
  exact verify_sound _ _ _ at26863 h (28672, _) (by decide +kernel)

private def samples30000 : List (ℕ × Row) := [
    (28800, (1559, 1576, 2, 70, 28728)),
    (28928, (1565, 1583, 2, 70, 28856)),
    (29056, (1572, 1586, 2, 70, 28984)),
    (29184, (1578, 1593, 2, 70, 29112)),
    (29312, (1583, 1601, 2, 70, 29240)),
    (29440, (1588, 1610, 2, 70, 29368)),
    (29568, (1592, 1615, 2, 70, 29496)),
    (29696, (1599, 1621, 2, 70, 29624)),
    (29824, (1604, 1625, 2, 70, 29752)),
    (29952, (1610, 1631, 2, 70, 29880)),
    (30000, (1611, 1633, 2, 70, 29928))]

private theorem at30000 : data 30000 = (1611, 1633, 2, 70, 29928) := by
  have h : verify 28672 (1554, 1569, 2, 70, 28600) samples30000 = true := by decide +kernel
  exact verify_sound _ _ _ at28672 h (30000, _) (by decide +kernel)

private theorem census {n : ℕ} {s : Row} (h : data n = s) :
    ((range (n + 1)).filter fun x ↦ 0 < x ∧ score x 3 < score x 1).card = s.2.2.1 ∧
    ((range (n + 1)).filter fun x ↦ 0 < x ∧ score x 1 = score x 3).card = s.2.2.2.1 ∧
    ((range (n + 1)).filter fun x ↦ 0 < x ∧ score x 1 < score x 3).card = s.2.2.2.2 := by
  subst s; simp only [data, Nat.count_eq_card_filter_range, and_self]

/-- **The first lead for primes congruent to one modulo four**

Write $π_a(x)$ for the number of primes $p≤x$ with $p≡a$ modulo four. Among the integers
$1≤x≤30000$, the inequality $π_1(x)>π_3(x)$ holds exactly at 26861 and 26862. There are
70 ties and 29928 endpoints with $π_3(x)>π_1(x)$. Each integer counts once, not just primes.
The two scores go from $(1472,1472)$ at 26860 to $(1473,1473)$ at 26863.

Source: Andrew Granville and Greg Martin, [Prime number races](https://arxiv.org/pdf/math/0408319#page=3),
pp. 2–3, Table 1 and the first crossover. The complete census through 30000 is computed here. -/
public theorem first_modulo_four_prime_lead_and_ties :
    let a (x : ℕ) := Nat.primeCountingMod x 4 1
    let b (x : ℕ) := Nat.primeCountingMod x 4 3
    ((range 30001).filter fun x ↦ 0 < x ∧ b x < a x) = {26861,26862} ∧
      ((range 30001).filter fun x ↦ 0 < x ∧ a x = b x).card = 70 ∧
      ((range 30001).filter fun x ↦ 0 < x ∧ a x < b x).card = 29928 ∧
      (a 10000,b 10000)=(609,619) ∧ (a 26860,b 26860)=(1472,1472) ∧
      (a 26861,b 26861)=(1473,1472) ∧ (a 26862,b 26862)=(1473,1472) ∧
      (a 26863,b 26863)=(1473,1473) ∧ (a 30000,b 30000)=(1611,1633) := by
  intro a b
  let S := (range 30001).filter fun x ↦ 0<x ∧ b x<a x
  have C := census at30000
  have card : S.card = 2 := C.1
  have project (n : ℕ) (s : Row) (h : data n=s) : (a n,b n)=(s.1,s.2.1) :=
    congrArg (fun z : Row ↦ (z.1,z.2.1)) h
  have h1 := project _ _ at26861; have h2 := project _ _ at26862
  have mem (n : ℕ) (hn : n=26861 ∨ n=26862) : n ∈ S := by
    apply mem_filter.mpr
    rcases hn with rfl | rfl
    · refine ⟨mem_range.mpr (by decide), by decide, ?_⟩
      rw [(Prod.mk.inj h1).1, (Prod.mk.inj h1).2]; decide
    · refine ⟨mem_range.mpr (by decide), by decide, ?_⟩
      rw [(Prod.mk.inj h2).1, (Prod.mk.inj h2).2]; decide
  refine ⟨?_,?_,?_,project _ _ at10000,project _ _ at26860,h1,h2,
    project _ _ at26863,project _ _ at30000⟩
  · change S = _
    apply Eq.symm; apply eq_of_subset_of_card_le
    · intro n hn; exact mem n (by simpa using hn)
    · rw [card, card_pair (by decide : (26861 : ℕ) ≠ 26862)]
  · exact C.2.1
  · exact C.2.2

end MetaMathlibExt
