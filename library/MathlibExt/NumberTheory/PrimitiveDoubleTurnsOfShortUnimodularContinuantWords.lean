/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Primitive double turns of short unimodular continuant words -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def advance (m : ℤ × ℤ × ℤ × ℤ) (d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (m.2.2.1, m.2.2.2, d * m.2.2.1 - m.1, d * m.2.2.2 - m.2.1)

private def productW (v : List ℤ) : ℤ × ℤ × ℤ × ℤ :=
  v.foldl advance (1, 0, 0, 1)

private def rot (v : List ℤ) (i : ℕ) : List ℤ :=
  v.drop i ++ v.take i

private def first (v : List ℤ) : Bool :=
  (List.range (v.length - 1)).all (fun i ↦ decide (v < rot v (i + 1)))

private def weight (v : List ℤ) : ℤ :=
  (v.map (fun d ↦ 3 - d)).sum

private def ok (n : ℕ) (s : ℤ) (v : List ℤ) : Prop :=
  v.length = n ∧
    (∀ d ∈ v, -1 ≤ d ∧ d ≤ 2) ∧ productW v = (1, 0, 0, 1) ∧ first v = true ∧ weight v = s

private abbrev M :=
  ℤ × ℤ × ℤ × ℤ

private def mm (a b : M) : M :=
  (a.1 * b.1 + a.2.1 * b.2.2.1, a.1 * b.2.1 + a.2.1 * b.2.2.2,
    a.2.2.1 * b.1 + a.2.2.2 * b.2.2.1, a.2.2.1 * b.2.1 + a.2.2.2 * b.2.2.2)

private def unitM : M :=
  (1, 0, 0, 1)

private def inv (a : M) : M :=
  (a.2.2.2, -a.2.1, -a.2.2.1, a.1)

private def detM (a : M) : ℤ :=
  a.1 * a.2.2.2 - a.2.1 * a.2.2.1

private theorem mul1 (a : M) : mm a unitM = a := by
  rcases a with ⟨a, b, c, d⟩
  simp [mm, unitM]

private theorem oneMul (a : M) : mm unitM a = a := by
  rcases a with ⟨a, b, c, d⟩
  simp [mm, unitM]

private theorem assocM (a b c : M) : mm (mm a b) c = mm a (mm b c) := by
  ext <;> simp [mm] <;> ring

private theorem stepM (a b : M) (d : ℤ) : advance (mm a b) d = mm (advance a d) b := by
  ext <;> simp [advance, mm] <;> ring

private theorem prodCat (v u : List ℤ) : productW (v ++ u) = mm (productW u) (productW v) := by
  have h (l : List ℤ) (a b : M) : l.foldl advance (mm a b) = mm (l.foldl advance a) b := by
    induction l generalizing a with
    | nil => rfl
    | cons x l ih => simp only [List.foldl_cons, stepM, ih]
  change (v ++ u).foldl advance unitM = mm (u.foldl advance unitM) (v.foldl advance unitM)
  rw [List.foldl_append, ← h, oneMul]

private theorem detOne (v : List ℤ) : detM (productW v) = 1 := by
  have h (w : List ℤ) (a : M) : detM (w.foldl advance a) = detM a := by
    induction w generalizing a with
    | nil => rfl
    | cons d w ih => simp only [List.foldl_cons, ih]; unfold detM advance; dsimp only; ring
  exact (h v unitM).trans rfl

private theorem mate (v u : List ℤ) :
    productW (v ++ u) = unitM ↔ productW u = inv (productW v) := by
  rw [prodCat]; let a := productW v; let b := productW u; change mm b a = unitM ↔ b = inv a
  have dd : detM a = 1 := detOne v
  have e : mm a (inv a) = unitM ∧ mm (inv a) a = unitM := by
    rcases a with ⟨x, y, z, t⟩
    change x * t - y * z = 1 at dd; constructor <;> ext <;> simp [mm, inv, unitM] <;> linarith
  constructor
  · intro h;
    calc
      b = mm b unitM := (mul1 _).symm
      _ = mm (mm b a) (inv a) := by rw [assocM, e.1]
      _ = inv a := by rw [h, oneMul]
  · intro hb; rw [hb]; exact e.2

private def decode : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n + 1, t => (((t % 4 : ℕ) : ℤ) - 1) :: decode n (t / 4)

private theorem specD (n t : ℕ) :
    (decode n t).length = n ∧ ∀ d ∈ decode n t, -1 ≤ d ∧ d ≤ 2 := by
  induction n generalizing t with
  | zero => simp [decode]
  | succ n ih =>
    obtain ⟨l, h⟩ := ih (t / 4); simp only [decode, List.length_cons, l, true_and];
    intro d hd; rcases List.mem_cons.mp hd with rfl | h'
    · omega
    · exact h _ h'

private theorem repr (v : List ℤ) (h : ∀ d ∈ v, -1 ≤ d ∧ d ≤ 2) :
    ∃ t : ℕ, t < 4 ^ v.length ∧ decode v.length t = v := by
  induction v with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons d w ih =>
    have hd := h d (by
    simp); obtain ⟨t, ht, hw⟩ := ih (fun x hx ↦ h x (by simp [hx]))
    let a : ℕ := (d + 1).toNat
    have ah : a < 4 := by dsimp [a]; omega
    refine ⟨a + 4 * t, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]; omega
    · simp only [List.length_cons, decode]; have hm : (a + 4 * t) % 4 = a := by omega
      have hq : (a + 4 * t) / 4 = t := by omega
      rw [hm, hq, hw]; congr 1; dsimp [a]; omega

private def key (a : M) : ℕ :=
  ((13 * a.1 + 37 * a.2.1 + 71 * a.2.2.1 + 101 * a.2.2.2) % 127).toNat

private def pool2G0 : Array (List ℕ) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [5, 12], [], []]

private def pool2G1 : Array (List ℕ) :=
  #[[], [], [], [], [2], [0], [], [], [], [], [], [], [], [], [], []]

private def pool2G2 : Array (List ℕ) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]

private def pool2G3 : Array (List ℕ) :=
  #[[], [], [6], [], [], [], [], [], [], [], [8], [], [], [], [], []]

private def pool2G4 : Array (List ℕ) :=
  #[[], [], [], [], [], [9], [], [], [], [], [], [], [], [], [], []]

private def pool2G5 : Array (List ℕ) :=
  #[[10], [], [], [3], [1], [], [], [7], [], [], [], [11], [], [], [], [15]]

private def pool2G6 : Array (List ℕ) :=
  #[[], [], [], [], [], [], [], [4], [], [], [], [], [], [], [14], []]

private def pool2G7 : Array (List ℕ) :=
  #[[], [], [], [], [], [], [], [], [], [], [], [], [], [13], []]

private def pool2 (n : ℕ) : (List ℕ) :=
  let bank : Fin 8 → Array (List ℕ) :=
    ![pool2G0, pool2G1, pool2G2, pool2G3, pool2G4, pool2G5, pool2G6, pool2G7];
  (bank (Fin.ofNat 8 (n / 16)))[n % 16]!

private def pool3G0 : Array (List ℕ) :=
  #[[], [], [32], [3], [], [], [], [], [5, 20, 29], [], [], [55], [], [42], [], []]

private def pool3G1 : Array (List ℕ) :=
  #[[], [33], [], [45], [27], [25], [14, 63], [], [], [19], [62], [], [10, 50], [], [61], []]

private def pool3G2 : Array (List ℕ) :=
  #[[34], [], [6, 21, 36, 60], [28], [18], [], [], [], [2], [], [], [], [], [], [],
    [15, 17, 35, 56]]

private def pool3G3 : Array (List ℕ) :=
  #[[], [], [43], [], [], [], [], [], [], [], [16, 57], [], [7, 22, 37, 52], [], [], []]

private def pool3G4 : Array (List ℕ) :=
  #[[], [], [9, 40], [46], [], [51, 58], [], [], [], [48], [], [], [], [1], [], []]

private def pool3G5 : Array (List ℕ) :=
  #[[59], [31], [], [], [26], [24], [23, 38, 53], [], [], [], [], [], [], [], [], []]

private def pool3G6 : Array (List ℕ) :=
  #[[], [], [44], [12], [], [], [], [41], [8], [], [], [], [30], [4], [], []]

private def pool3G7 : Array (List ℕ) :=
  #[[39, 54], [], [0, 49], [47], [], [11], [], [], [], [], [], [], [13], [], []]

private def pool3 (n : ℕ) : (List ℕ) :=
  let bank : Fin 8 → Array (List ℕ) :=
    ![pool3G0, pool3G1, pool3G2, pool3G3, pool3G4, pool3G5, pool3G6, pool3G7];
  (bank (Fin.ofNat 8 (n / 16)))[n % 16]!

private def pool4G0 : Array (List ℕ) :=
  #[[], [], [93, 153, 198, 213, 228], [32, 103, 118, 125], [], [13, 112], [78, 177], [],
    [42, 105, 168], [], [18], [63, 188], [75, 162, 191], [187, 238], [183],
    [12, 56, 67, 130, 179, 193, 202]]

private def pool4G1 : Array (List ℕ) :=
  #[[], [94, 142, 154, 199, 214, 221, 229, 241, 244], [], [10, 97], [175], [122, 173], [120],
    [50], [24, 62, 69, 84, 144, 223], [167, 182], [], [], [59, 110, 159, 206, 219], [72, 184],
    [200], []]

private def pool4G2 : Array (List ℕ) :=
  #[[95, 155, 156, 215, 216, 230, 245], [], [43, 106, 169, 232], [],
    [31, 91, 143, 151, 166, 181, 211, 242, 248], [61], [], [126], [27, 87, 102, 117, 147],
    [3, 66, 129, 192], [4], [6, 21, 36, 81], [23, 38, 53, 83], [55], [11, 98],
    [30, 90, 135, 150, 165, 180, 210, 231, 246, 249]]

private def pool4G3 : Array (List ℕ) :=
  #[[19], [], [60, 239], [], [], [], [190], [35, 243, 252], [], [],
    [29, 89, 134, 149, 164, 205, 209, 250], [], [74, 107, 161, 170, 233], [16, 68],
    [51, 247, 253], []]

private def pool4G4 : Array (List ℕ) :=
  #[[], [77, 176], [58, 109, 185, 236], [2, 65, 128], [], [28, 88, 133, 148, 208, 251, 254],
    [], [203], [48], [99, 157, 217], [79, 178], [127], [255],
    [26, 71, 86, 101, 116, 146, 220], [], []]

private def pool4G5 : Array (List ℕ) :=
  #[[34, 132], [], [], [40], [123, 174, 222], [121, 172], [171, 201, 234], [47], [204], [],
    [195], [163], [8], [1, 64, 119, 136], [124], []]

private def pool4G6 : Array (List ℕ) :=
  #[[189], [137, 224], [], [17, 46, 196], [], [138, 225], [115], [186, 237], [57, 108],
    [33, 139, 226], [5, 20, 80, 140], [7, 22, 37, 52, 82], [39, 54, 73, 160], [41, 104, 227],
    [], [45, 49]]

private def pool4G7 : Array (List ℕ) :=
  #[[15, 114, 235], [], [25, 70, 85, 92, 100, 145, 152, 158, 197, 212, 218], [], [131, 194],
    [111], [], [0, 9, 96], [], [], [14, 113], [44], [76], [141, 207, 240], []]

private def pool4 (n : ℕ) : (List ℕ) :=
  let bank : Fin 8 → Array (List ℕ) :=
    ![pool4G0, pool4G1, pool4G2, pool4G3, pool4G4, pool4G5, pool4G6, pool4G7];
  (bank (Fin.ofNat 8 (n / 16)))[n % 16]!

private def pool5G0 : Array (List ℕ) :=
  #[[787], [252, 653, 752], [227, 544, 574, 634, 685, 802, 811, 829, 874, 937, 970, 1000],
    [93, 153, 198, 213, 228, 333, 432, 491, 695, 1023], [72], [33, 413, 473, 780],
    [143, 242, 670, 730], [652], [16, 187, 238, 442, 493, 697, 748, 952], [735],
    [31, 91, 151, 166, 181, 211, 331, 418, 717], [],
    [127, 367, 607, 667, 727, 742, 757, 847, 946],
    [5, 12, 20, 80, 257, 264, 270, 320, 369, 516, 522, 609, 768, 774, 789, 804, 849],
    [77, 176, 221, 883],
    [34, 119, 188, 249, 359, 374, 412, 472, 539, 599, 614, 629, 638, 659, 794, 827, 839, 854,
      869, 878, 884, 914]]

private def pool5G1 : Array (List ℕ) :=
  #[[73, 160, 483], [635, 686, 807, 822, 875, 926, 938, 986, 1001],
    [24, 69, 84, 142, 144, 195, 241, 324, 477, 531],
    [59, 67, 110, 130, 193, 272, 350, 410, 455, 470, 485, 500, 590, 689], [2, 65, 128, 959],
    [0, 460, 507, 957], [505, 530, 733], [28, 88, 133, 148, 159, 200, 208, 219, 328],
    [121, 172, 298, 361, 424, 541, 601, 646, 661, 676, 721, 841, 928],
    [35, 207, 575, 747, 951, 971, 1016], [254, 508, 529, 989], [],
    [74, 92, 152, 161, 197, 212, 332, 461, 702, 812, 830, 943],
    [49, 124, 189, 313, 364, 604, 664, 709, 724, 761, 844],
    [141, 240, 247, 528, 636, 739, 825, 876], [301, 649, 736]]

private def pool5G2 : Array (List ℕ) :=
  #[[687, 803, 889, 939, 940, 1002], [44, 156, 216, 392, 562],
    [39, 54, 239, 387, 443, 450, 494, 698, 749, 953, 974, 1004], [462],
    [275, 431, 627, 683, 746, 767, 867, 927, 935, 950, 987, 1017], [179, 201, 895], [220],
    [781, 880], [75, 162, 175, 427, 490, 679, 694, 931],
    [103, 118, 283, 343, 358, 373, 403, 538, 583, 598, 613, 628, 658, 766, 784, 793, 838, 853,
      868, 913, 1011],
    [41, 104, 140, 284, 344, 389, 404, 463, 464, 584],
    [43, 60, 106, 169, 190, 232, 286, 346, 391, 406, 421, 436, 456, 466, 526, 586, 625, 673,
      759, 778, 814, 865],
    [68, 171, 234, 423, 438, 675, 911, 995, 1010], [],
    [111, 205, 351, 411, 471, 486, 501, 591, 690, 765],
    [379, 430, 619, 682, 745, 799, 859, 910, 919, 934, 949, 979, 1003, 1009, 1018]]

private def pool5G3 : Array (List ℕ) :=
  #[[167, 182, 305, 419], [716],
    [6, 21, 36, 81, 258, 321, 384, 524, 567, 776, 909, 963, 1008],
    [202, 479, 559, 764, 907, 994], [47, 163, 395, 482, 499], [196, 248, 290, 908],
    [19, 269, 368, 521, 608, 773, 788, 831, 848], [231, 246, 435], [786, 894], [184, 191],
    [8, 260, 371, 378, 429, 512, 555, 558, 611, 618, 681, 744, 791, 798, 806, 821, 851, 858,
      903, 906, 918, 933, 948, 978, 993, 1019],
    [719],
    [61, 126, 315, 366, 457, 495, 606, 666, 699, 711, 726, 741, 750, 756, 846, 945, 954, 990,
      1005],
    [29, 89, 120, 134, 149, 164, 209, 297, 307, 329, 360, 399, 416, 498, 540, 600, 645, 660,
      720, 840],
    [288], [316, 712]]

private def pool5G4 : Array (List ℕ) :=
  #[[78, 177, 819, 887], [56, 203, 452, 476, 551, 557, 566, 669, 729, 899, 905, 962, 992],
    [251, 701, 762],
    [27, 87, 102, 117, 147, 273, 282, 327, 342, 357, 372, 402, 537, 561, 582, 597, 612, 657,
      792, 837, 852, 912],
    [],
    [9, 96, 261, 276, 336, 377, 428, 511, 513, 554, 576, 617, 680, 797, 800, 857, 902, 917,
      932, 977],
    [398, 497], [55, 451, 639, 879], [157, 217, 547, 556, 904],
    [302, 487, 502, 650, 691, 737, 782, 881, 890, 941], [671, 731], [818, 893],
    [50, 975, 1020],
    [62, 123, 136, 174, 253, 312, 363, 426, 458, 489, 543, 603, 663, 678, 693, 708, 723, 843,
      930, 972],
    [], [397, 496, 734]]

private def pool5G5 : Array (List ℕ) :=
  #[[10, 95, 97, 115, 155, 215, 230, 245, 262, 277, 292, 335, 337, 355, 376, 434, 514, 535,
      550, 553, 565, 577, 595, 616, 640, 796, 835, 856, 898, 901, 916, 961, 976],
    [18], [131, 194], [3, 66, 129, 185, 192, 236, 317, 440, 572, 713, 968], [1, 64, 808, 958],
    [506, 956], [183, 504, 637, 751, 817, 826, 877, 955, 1006],
    [7, 22, 37, 52, 82, 259, 322, 385, 447, 448], [46, 394, 396, 481], [568, 964],
    [137, 224, 631, 871, 886],
    [11, 76, 98, 263, 278, 293, 308, 338, 515, 546, 552, 578, 641, 704, 743, 758, 900, 947],
    [57, 108, 348, 408, 453, 468, 588, 732],
    [26, 71, 86, 101, 116, 146, 223, 281, 326, 341, 356, 380, 401, 536, 569, 581, 596, 620,
      656, 836, 860, 920, 965, 980],
    [63, 459, 892, 991, 1021],
    [15, 114, 267, 268, 354, 519, 520, 534, 549, 564, 594, 771, 772, 834, 897, 960]]

private def pool5G6 : Array (List ℕ) :=
  #[[], [381, 510, 570, 621, 816, 861, 921, 966, 981, 996], [296, 478, 644, 718],
    [30, 90, 135, 150, 165, 180, 206, 210, 271, 330, 370, 417, 446, 523, 610, 632, 775, 790,
      801, 805, 809, 813, 820, 850, 872],
    [503], [382, 560, 571, 622, 824, 862, 922, 967, 982, 997, 1012],
    [99, 255, 279, 294, 309, 339, 579, 642, 705],
    [4, 138, 225, 256, 318, 527, 626, 714, 763, 779, 823, 828, 866], [250, 700],
    [40, 94, 154, 199, 214, 229, 244, 304, 334, 383, 388, 433, 623, 863, 923, 983, 998, 1013],
    [42, 105, 168, 285, 345, 390, 405, 420, 465, 573, 585, 672, 924, 969, 984],
    [107, 170, 233, 287, 347, 407, 422, 437, 467, 587, 674, 783, 882],
    [17, 125, 235, 314, 365, 439, 605, 665, 710, 725, 740, 845, 944],
    [48, 186, 237, 441, 492, 696, 999, 1014],
    [14, 113, 266, 353, 518, 525, 533, 545, 548, 593, 624, 755, 770, 777, 833, 864, 896],
    [158, 218, 445]]

private def pool5G7 : Array (List ℕ) :=
  #[[132, 291, 415, 475, 785, 1007, 1022], [295, 310, 643, 706, 1015],
    [79, 122, 173, 178, 299, 362, 425, 488, 542, 602, 633, 647, 662, 677, 684, 692, 722, 810,
      815, 842, 873, 891, 929, 936, 942],
    [274, 303, 651, 738],
    [139, 226, 300, 375, 615, 630, 648, 655, 754, 795, 855, 870, 885, 915], [222, 703],
    [306, 888],
    [25, 58, 70, 85, 100, 109, 145, 280, 325, 340, 349, 400, 409, 454, 469, 484, 580, 589,
      688, 760, 973, 988],
    [204], [243, 289], [32, 414, 474, 654, 753], [51, 319, 444, 715],
    [23, 38, 45, 53, 83, 311, 323, 386, 393, 449, 480, 668, 707, 728],
    [13, 112, 265, 352, 509, 517, 532, 592, 769, 832, 925, 985], [563]]

private def pool5 (n : ℕ) : (List ℕ) :=
  let bank : Fin 8 → Array (List ℕ) :=
    ![pool5G0, pool5G1, pool5G2, pool5G3, pool5G4, pool5G5, pool5G6, pool5G7];
  (bank (Fin.ofNat 8 (n / 16)))[n % 16]!

private def pool (r h : ℕ) : List ℕ :=
  if r = 2 then pool2 h else if r = 3 then pool3 h else if r = 4 then pool4 h else pool5 h

private def lsize (i : Fin 7) : ℕ :=
  (i.val + 3) / 2

private def rsize (i : Fin 7) : ℕ :=
  i.val + 3 - lsize i

private theorem covered (i : Fin 7) (t : ℕ) (ht : t < 4 ^ (rsize i)) :
    t ∈ pool (rsize i) (key (productW (decode (rsize i) t))) := by
  exact
    (by decide +kernel :
        ∀ i : Fin 7,
          ∀ t : Fin (4 ^ (rsize i)),
            t.val ∈ pool (rsize i) (key (productW (decode (rsize i) t.val))))
      i ⟨t, ht⟩

private def accepted (i : Fin 7) (a : ℕ) : List (List ℤ) :=
  let u := decode (lsize i) a;
  let m := inv (productW u);
  ((pool (rsize i) (key m)).filter (fun t ↦ productW (decode (rsize i) t) = m)).map
    (fun t ↦ u ++ decode (rsize i) t)

private def reps (i : Fin 7) : Finset (List ℤ) :=
  (((List.range (4 ^ (lsize i))).flatMap (accepted i)).filter first).toFinset

private def classes (i : Fin 7) (s : ℤ) : Finset (List ℤ) :=
  (reps i).filter (fun w ↦ weight w = s)

private theorem memC (i : Fin 7) (s : ℤ) (v : List ℤ) :
    v ∈ classes i s ↔ ok (i.val + 3) s v := by
  have tot : lsize i + rsize i = i.val + 3 := by unfold rsize lsize; omega
  simp only [classes, mem_filter, reps, List.mem_toFinset, List.mem_filter, List.mem_flatMap,
    accepted, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨⟨a, _, t, ⟨_, e⟩, rfl⟩, prim⟩, ws⟩; have le := specD (lsize i) a;
    have re := specD (rsize i) t
    refine
      ⟨by rw [List.length_append, le.1, re.1, tot], ?_,
        (mate _ _).mpr (decide_eq_true_eq.mp e), prim, ws⟩;
    intro d hd; rcases List.mem_append.mp hd with hu | hv
    · exact le.2 d hu
    · exact re.2 d hv
  · rintro ⟨hl, letter, cp, prim, ws⟩; refine ⟨⟨?_, prim⟩, ws⟩
    let u := v.take (lsize i); let w := v.drop (lsize i);
    have cat : u ++ w = v := List.take_append_drop ..
    have lu : u.length = lsize i := by
      dsimp [u]
      rw [List.length_take, hl, min_eq_left (by omega)]
    have lr : w.length = rsize i := by dsimp [w]; rw [List.length_drop, hl]; rfl
    obtain ⟨a, ha, ua⟩ := repr u (fun d h ↦ letter d (cat ▸ List.mem_append_left _ h));
    obtain ⟨t, ht, wt⟩ := repr w (fun d h ↦ letter d (cat ▸ List.mem_append_right _ h))
    rw [lu] at ha ua; rw [lr] at ht wt;
    have eq : productW w = inv (productW u) := (mate u w).mp (cat ▸ cp)
    have inc := covered i t ht; rw [wt, eq] at inc; refine ⟨a, ha, t, ?_, ?_⟩
    · rw [ua, wt]; exact ⟨inc, decide_eq_true_eq.mpr eq⟩
    · rw [ua, wt, cat]

private def counts (i : Fin 7) : Prop :=
  (classes i 12).card = (![0, 1, 3, 5, 3, 2, 0] : Fin 7 → ℕ) i ∧
    (classes i 24).card = (![0, 0, 0, 0, 5, 39, 176] : Fin 7 → ℕ) i

private theorem size0 : counts 0 := by unfold counts; decide +kernel

private theorem size1 : counts 1 := by unfold counts; decide +kernel

private theorem size2 : counts 2 := by unfold counts; decide +kernel

private theorem size3 : counts 3 := by unfold counts; decide +kernel

private theorem size4 : counts 4 := by unfold counts; decide +kernel

private theorem size5 : counts 5 := by unfold counts; decide +kernel

private theorem size6 : counts 6 := by unfold counts; decide +kernel

/-- **Primitive double turns of short unimodular continuant words**

A letter $d\in\{-1,0,1,2\}$ acts by $M(d)=\begin{pmatrix}0&1\\-1&d\end{pmatrix}$.
The word closes if multiplying these matrices from the last letter to the first gives
the identity. Keep the strictly least cyclic rotation, so a proper repetition is excluded
and reflections are not identified. The arithmetic turning sum is $\sum(3-d)$.

For lengths three through nine the numbers of primitive rotation classes with turning sum
24 are $0,0,0,0,5,39,176$. With sum 12 the counts are $0,1,3,5,3,2,0$. At length seven
the five double turns are $(-1,-1,-1,-1,0,1,0)$, $(-1,-1,-1,0,-1,0,1)$,
$(-1,-1,-1,0,0,0,0)$, $(-1,-1,-1,1,0,-1,0)$ and $(-1,-1,0,0,-1,0,0)$.

Source: Bjorn Poonen and Fernando Rodriguez-Villegas, *Lattice polygons and the number 12*,
The American Mathematical Monthly 107(3) (2000), 238–250; the locators refer to the authors'
copy, [lattice12.pdf](https://math.mit.edu/~poonen/papers/lattice12.pdf#page=7),
§8.1, (1)–(2), pp. 6–7 and the winding discussion on p. 7. The counts for this restricted
alphabet and the five primitive witnesses are derived here. -/
public theorem primitive_double_turns_of_short_unimodular_continuant_words :
    let advance (m : ℤ × ℤ × ℤ × ℤ) (d : ℤ) : ℤ × ℤ × ℤ × ℤ :=
      (m.2.2.1, m.2.2.2, d * m.2.2.1 - m.1, d * m.2.2.2 - m.2.1)
    let productW (v : List ℤ) : ℤ × ℤ × ℤ × ℤ := v.foldl advance (1, 0, 0, 1)
    let rot (v : List ℤ) (i : ℕ) : List ℤ := v.drop i ++ v.take i
    let first (v : List ℤ) : Bool :=
      (List.range (v.length - 1)).all (fun i ↦ decide (v < rot v (i + 1)))
    let weight (v : List ℤ) : ℤ := (v.map (fun d ↦ 3 - d)).sum
    let ok (n : ℕ) (s : ℤ) (v : List ℤ) : Prop :=
      v.length = n ∧
        (∀ d ∈ v, -1 ≤ d ∧ d ≤ 2) ∧ productW v = (1, 0, 0, 1) ∧ first v = true ∧ weight v = s
    ∃ classes : Fin 7 → ℤ → Finset (List ℤ),
      (∀ n : Fin 7, ∀ s : ℤ, ∀ v : List ℤ, v ∈ classes n s ↔ ok (n.val + 3) s v) ∧
        (∀ n : Fin 7,
            (classes n 12).card = (![0, 1, 3, 5, 3, 2, 0] : Fin 7 → ℕ) n ∧
              (classes n 24).card = (![0, 0, 0, 0, 5, 39, 176] : Fin 7 → ℕ) n) ∧
          classes 4 24 =
            {[-1, -1, -1, -1, 0, 1, 0], [-1, -1, -1, 0, -1, 0, 1], [-1, -1, -1, 0, 0, 0, 0],
              [-1, -1, -1, 1, 0, -1, 0], [-1, -1, 0, 0, -1, 0, 0]} := by
  intro advance productW rot first weight ok
  refine ⟨classes, memC, ?_, ?_⟩
  · intro i; fin_cases i
    · exact size0
    · exact size1
    · exact size2
    · exact size3
    · exact size4
    · exact size5
    · exact size6
  · exact
      (by decide +kernel :
        classes 4 24 =
          {[-1, -1, -1, -1, 0, 1, 0], [-1, -1, -1, 0, -1, 0, 1], [-1, -1, -1, 0, 0, 0, 0],
            [-1, -1, -1, 1, 0, -1, 0], [-1, -1, 0, 0, -1, 0, 0]})

end MetaMathlibExt
