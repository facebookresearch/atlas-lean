/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Four-prime rational unit equations under a simultaneous height bound
-/
namespace FourPrimeUnitHeights
open Finset
private abbrev H : ℕ :=
  1048576

private abbrev M :=
  Fin 16

private abbrev E :=
  Fin 21 × Fin 13 × Fin 9 × Fin 8

private def val (e : E) : ℕ :=
  2 ^ e.1.val * 3 ^ e.2.1.val * 5 ^ e.2.2.1.val * 7 ^ e.2.2.2.val

private def sm (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

private lemma boundedExp {a b c d : ℕ} (h : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ H) :
    a < 21 ∧ b < 13 ∧ c < 9 ∧ d < 8 := by
  have p2 : 0 < 2 ^ a := by positivity
  have p3 : 0 < 3 ^ b := by positivity
  have p5 : 0 < 5 ^ c := by positivity
  have p7 : 0 < 7 ^ d := by positivity
  have x : 2 ^ a ≤ H ∧ 3 ^ b ≤ H ∧ 5 ^ c ≤ H ∧ 7 ^ d ≤ H := by
    have f (u v : ℕ) (hu : 0 < u) (hv : 0 < v) : u ≤ u * v ∧ v ≤ u * v :=
      ⟨Nat.le_mul_of_pos_right _ hv, Nat.le_mul_of_pos_left _ hu⟩
    have h1 := f _ _ p2 p3; have h2 := f _ _ (Nat.mul_pos p2 p3) p5
    have h3 := f _ _ (Nat.mul_pos (Nat.mul_pos p2 p3) p5) p7; omega
  have lt (p k m : ℕ) (hp : 0 < p) (hm : p ^ m ≤ H) (hl : H < p ^ k) : m < k := by
    by_contra! hh; exact (not_le_of_gt hl) ((Nat.pow_le_pow_right hp hh).trans hm)
  exact
    ⟨lt 2 21 a (by decide) x.1 (by decide), lt 3 13 b (by decide) x.2.1 (by decide),
      lt 5 9 c (by decide) x.2.2.1 (by decide), lt 7 8 d (by decide) x.2.2.2 (by decide)⟩

private def mask (n : ℕ) : M :=
  Fin.ofNat 16
    ((if n % 2 = 0 then 1 else 0) + (if n % 3 = 0 then 2 else 0) +
        (if n % 5 = 0 then 4 else 0) +
      (if n % 7 = 0 then 8 else 0))

private def allowed (n : ℕ) : Bool :=
  decide (n ∣ (210 : ℕ) ^ 20)

private def sel (e : E) : ℕ :=
  e.1.val + 21 * (e.2.1.val + 13 * (e.2.2.1.val + 9 * e.2.2.2.val))

private def g0 : Array ℕ :=
  #[1]

private def g1 : Array ℕ :=
  #[2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536,
    131072, 262144, 524288, 1048576]

private def g2 : Array ℕ :=
  #[3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441]

private def g3 : Array ℕ :=
  #[6, 12, 18, 24, 36, 48, 54, 72, 96, 108, 144, 162, 192, 216, 288, 324, 384, 432, 486,
    576, 648, 768, 864, 972, 1152, 1296, 1458, 1536, 1728, 1944, 2304, 2592, 2916, 3072,
    3456, 3888, 4374, 4608, 5184, 5832, 6144, 6912, 7776, 8748, 9216, 10368, 11664, 12288,
    13122, 13824, 15552, 17496, 18432, 20736, 23328, 24576, 26244, 27648, 31104, 34992,
    36864, 39366, 41472, 46656, 49152, 52488, 55296, 62208, 69984, 73728, 78732, 82944,
    93312, 98304, 104976, 110592, 118098, 124416, 139968, 147456, 157464, 165888, 186624,
    196608, 209952, 221184, 236196, 248832, 279936, 294912, 314928, 331776, 354294,
    373248, 393216, 419904, 442368, 472392, 497664, 559872, 589824, 629856, 663552,
    708588, 746496, 786432, 839808, 884736, 944784, 995328]

private def g4 : Array ℕ :=
  #[5, 25, 125, 625, 3125, 15625, 78125, 390625]

private def g5 : Array ℕ :=
  #[10, 20, 40, 50, 80, 100, 160, 200, 250, 320, 400, 500, 640, 800, 1000, 1250, 1280,
    1600, 2000, 2500, 2560, 3200, 4000, 5000, 5120, 6250, 6400, 8000, 10000, 10240, 12500,
    12800, 16000, 20000, 20480, 25000, 25600, 31250, 32000, 40000, 40960, 50000, 51200,
    62500, 64000, 80000, 81920, 100000, 102400, 125000, 128000, 156250, 160000, 163840,
    200000, 204800, 250000, 256000, 312500, 320000, 327680, 400000, 409600, 500000,
    512000, 625000, 640000, 655360, 781250, 800000, 819200, 1000000, 1024000]

private def g6 : Array ℕ :=
  #[15, 45, 75, 135, 225, 375, 405, 675, 1125, 1215, 1875, 2025, 3375, 3645, 5625, 6075,
    9375, 10125, 10935, 16875, 18225, 28125, 30375, 32805, 46875, 50625, 54675, 84375,
    91125, 98415, 140625, 151875, 164025, 234375, 253125, 273375, 295245, 421875, 455625,
    492075, 703125, 759375, 820125, 885735]

private def g7 : Array ℕ :=
  #[30, 60, 90, 120, 150, 180, 240, 270, 300, 360, 450, 480, 540, 600, 720, 750, 810, 900,
    960, 1080, 1200, 1350, 1440, 1500, 1620, 1800, 1920, 2160, 2250, 2400, 2430, 2700,
    2880, 3000, 3240, 3600, 3750, 3840, 4050, 4320, 4500, 4800, 4860, 5400, 5760, 6000,
    6480, 6750, 7200, 7290, 7500, 7680, 8100, 8640, 9000, 9600, 9720, 10800, 11250, 11520,
    12000, 12150, 12960, 13500, 14400, 14580, 15000, 15360, 16200, 17280, 18000, 18750,
    19200, 19440, 20250, 21600, 21870, 22500, 23040, 24000, 24300, 25920, 27000, 28800,
    29160, 30000, 30720, 32400, 33750, 34560, 36000, 36450, 37500, 38400, 38880, 40500,
    43200, 43740, 45000, 46080, 48000, 48600, 51840, 54000, 56250, 57600, 58320, 60000,
    60750, 61440, 64800, 65610, 67500, 69120, 72000, 72900, 75000, 76800, 77760, 81000,
    86400, 87480, 90000, 92160, 93750, 96000, 97200, 101250, 103680, 108000, 109350,
    112500, 115200, 116640, 120000, 121500, 122880, 129600, 131220, 135000, 138240,
    144000, 145800, 150000, 153600, 155520, 162000, 168750, 172800, 174960, 180000,
    182250, 184320, 187500, 192000, 194400, 196830, 202500, 207360, 216000, 218700,
    225000, 230400, 233280, 240000, 243000, 245760, 259200, 262440, 270000, 276480,
    281250, 288000, 291600, 300000, 303750, 307200, 311040, 324000, 328050, 337500,
    345600, 349920, 360000, 364500, 368640, 375000, 384000, 388800, 393660, 405000,
    414720, 432000, 437400, 450000, 460800, 466560, 468750, 480000, 486000, 491520,
    506250, 518400, 524880, 540000, 546750, 552960, 562500, 576000, 583200, 590490,
    600000, 607500, 614400, 622080, 648000, 656100, 675000, 691200, 699840, 720000,
    729000, 737280, 750000, 768000, 777600, 787320, 810000, 829440, 843750, 864000,
    874800, 900000, 911250, 921600, 933120, 937500, 960000, 972000, 983040, 984150,
    1012500, 1036800]

private def g8 : Array ℕ :=
  #[7, 49, 343, 2401, 16807, 117649, 823543]

private def g9 : Array ℕ :=
  #[14, 28, 56, 98, 112, 196, 224, 392, 448, 686, 784, 896, 1372, 1568, 1792, 2744, 3136,
    3584, 4802, 5488, 6272, 7168, 9604, 10976, 12544, 14336, 19208, 21952, 25088, 28672,
    33614, 38416, 43904, 50176, 57344, 67228, 76832, 87808, 100352, 114688, 134456,
    153664, 175616, 200704, 229376, 235298, 268912, 307328, 351232, 401408, 458752,
    470596, 537824, 614656, 702464, 802816, 917504, 941192]

private def g10 : Array ℕ :=
  #[21, 63, 147, 189, 441, 567, 1029, 1323, 1701, 3087, 3969, 5103, 7203, 9261, 11907,
    15309, 21609, 27783, 35721, 45927, 50421, 64827, 83349, 107163, 137781, 151263,
    194481, 250047, 321489, 352947, 413343, 453789, 583443, 750141, 964467]

private def g11 : Array ℕ :=
  #[42, 84, 126, 168, 252, 294, 336, 378, 504, 588, 672, 756, 882, 1008, 1134, 1176, 1344,
    1512, 1764, 2016, 2058, 2268, 2352, 2646, 2688, 3024, 3402, 3528, 4032, 4116, 4536,
    4704, 5292, 5376, 6048, 6174, 6804, 7056, 7938, 8064, 8232, 9072, 9408, 10206, 10584,
    10752, 12096, 12348, 13608, 14112, 14406, 15876, 16128, 16464, 18144, 18522, 18816,
    20412, 21168, 21504, 23814, 24192, 24696, 27216, 28224, 28812, 30618, 31752, 32256,
    32928, 36288, 37044, 37632, 40824, 42336, 43008, 43218, 47628, 48384, 49392, 54432,
    55566, 56448, 57624, 61236, 63504, 64512, 65856, 71442, 72576, 74088, 75264, 81648,
    84672, 86016, 86436, 91854, 95256, 96768, 98784, 100842, 108864, 111132, 112896,
    115248, 122472, 127008, 129024, 129654, 131712, 142884, 145152, 148176, 150528,
    163296, 166698, 169344, 172032, 172872, 183708, 190512, 193536, 197568, 201684,
    214326, 217728, 222264, 225792, 230496, 244944, 254016, 258048, 259308, 263424,
    275562, 285768, 290304, 296352, 301056, 302526, 326592, 333396, 338688, 344064,
    345744, 367416, 381024, 387072, 388962, 395136, 403368, 428652, 435456, 444528,
    451584, 460992, 489888, 500094, 508032, 516096, 518616, 526848, 551124, 571536,
    580608, 592704, 602112, 605052, 642978, 653184, 666792, 677376, 688128, 691488,
    705894, 734832, 762048, 774144, 777924, 790272, 806736, 826686, 857304, 870912,
    889056, 903168, 907578, 921984, 979776, 1000188, 1016064, 1032192, 1037232]

private def g12 : Array ℕ :=
  #[35, 175, 245, 875, 1225, 1715, 4375, 6125, 8575, 12005, 21875, 30625, 42875, 60025,
    84035, 109375, 153125, 214375, 300125, 420175, 546875, 588245, 765625]

private def g13 : Array ℕ :=
  #[70, 140, 280, 350, 490, 560, 700, 980, 1120, 1400, 1750, 1960, 2240, 2450, 2800, 3430,
    3500, 3920, 4480, 4900, 5600, 6860, 7000, 7840, 8750, 8960, 9800, 11200, 12250, 13720,
    14000, 15680, 17150, 17500, 17920, 19600, 22400, 24010, 24500, 27440, 28000, 31360,
    34300, 35000, 35840, 39200, 43750, 44800, 48020, 49000, 54880, 56000, 61250, 62720,
    68600, 70000, 71680, 78400, 85750, 87500, 89600, 96040, 98000, 109760, 112000, 120050,
    122500, 125440, 137200, 140000, 143360, 156800, 168070, 171500, 175000, 179200,
    192080, 196000, 218750, 219520, 224000, 240100, 245000, 250880, 274400, 280000,
    286720, 306250, 313600, 336140, 343000, 350000, 358400, 384160, 392000, 428750,
    437500, 439040, 448000, 480200, 490000, 501760, 548800, 560000, 573440, 600250,
    612500, 627200, 672280, 686000, 700000, 716800, 768320, 784000, 840350, 857500,
    875000, 878080, 896000, 960400, 980000, 1003520]

private def g14 : Array ℕ :=
  #[105, 315, 525, 735, 945, 1575, 2205, 2625, 2835, 3675, 4725, 5145, 6615, 7875, 8505,
    11025, 13125, 14175, 15435, 18375, 19845, 23625, 25515, 25725, 33075, 36015, 39375,
    42525, 46305, 55125, 59535, 65625, 70875, 76545, 77175, 91875, 99225, 108045, 118125,
    127575, 128625, 138915, 165375, 178605, 180075, 196875, 212625, 229635, 231525,
    252105, 275625, 297675, 324135, 328125, 354375, 382725, 385875, 416745, 459375,
    496125, 535815, 540225, 590625, 637875, 643125, 688905, 694575, 756315, 826875,
    893025, 900375, 972405, 984375]

private def g15 : Array ℕ :=
  #[210, 420, 630, 840, 1050, 1260, 1470, 1680, 1890, 2100, 2520, 2940, 3150, 3360, 3780,
    4200, 4410, 5040, 5250, 5670, 5880, 6300, 6720, 7350, 7560, 8400, 8820, 9450, 10080,
    10290, 10500, 11340, 11760, 12600, 13230, 13440, 14700, 15120, 15750, 16800, 17010,
    17640, 18900, 20160, 20580, 21000, 22050, 22680, 23520, 25200, 26250, 26460, 26880,
    28350, 29400, 30240, 30870, 31500, 33600, 34020, 35280, 36750, 37800, 39690, 40320,
    41160, 42000, 44100, 45360, 47040, 47250, 50400, 51030, 51450, 52500, 52920, 53760,
    56700, 58800, 60480, 61740, 63000, 66150, 67200, 68040, 70560, 72030, 73500, 75600,
    78750, 79380, 80640, 82320, 84000, 85050, 88200, 90720, 92610, 94080, 94500, 100800,
    102060, 102900, 105000, 105840, 107520, 110250, 113400, 117600, 119070, 120960,
    123480, 126000, 131250, 132300, 134400, 136080, 141120, 141750, 144060, 147000,
    151200, 153090, 154350, 157500, 158760, 161280, 164640, 168000, 170100, 176400,
    181440, 183750, 185220, 188160, 189000, 198450, 201600, 204120, 205800, 210000,
    211680, 215040, 216090, 220500, 226800, 235200, 236250, 238140, 241920, 246960,
    252000, 255150, 257250, 262500, 264600, 268800, 272160, 277830, 282240, 283500,
    288120, 294000, 302400, 306180, 308700, 315000, 317520, 322560, 329280, 330750,
    336000, 340200, 352800, 357210, 360150, 362880, 367500, 370440, 376320, 378000,
    393750, 396900, 403200, 408240, 411600, 420000, 423360, 425250, 430080, 432180,
    441000, 453600, 459270, 463050, 470400, 472500, 476280, 483840, 493920, 504000,
    504210, 510300, 514500, 525000, 529200, 537600, 544320, 551250, 555660, 564480,
    567000, 576240, 588000, 595350, 604800, 612360, 617400, 630000, 635040, 645120,
    648270, 656250, 658560, 661500, 672000, 680400, 705600, 708750, 714420, 720300,
    725760, 735000, 740880, 752640, 756000, 765450, 771750, 787500, 793800, 806400,
    816480, 823200, 833490, 840000, 846720, 850500, 860160, 864360, 882000, 907200,
    918540, 918750, 926100, 940800, 945000, 952560, 967680, 987840, 992250, 1008000,
    1008420, 1020600, 1029000]

private def bs : Array (Array ℕ) :=
  #[g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

private def len (m : M) : ℕ :=
  (![1, 20, 12, 110, 8, 73, 44, 243, 7, 58, 35, 193, 23, 122, 73, 264] : M → ℕ) m

private def mag (m : M) (k : ℕ) : ℕ :=
  (bs.getD m.val #[]).getD k 0

private def w0 : Array ℕ :=
  #[0x7034180b050241007030140803010040000, 0x1086c2a10060200a0300800001309044200f,
    0x70280e0401004000034978a649200dc5e28, 0x1000000000190b24f228f0682c128783013,
    0x1acc055259087231148883816088341206, 0x2891c7c35168983e190a03c1603000000000,
    0x190a8461d0b848080000000000000000cc5b, 0xd014000000000000000000da622b934863a,
    0x682e948903f1b0b84e20, 0x319609c441d8cc5624030000000,
    0x3517ca84a208e06007000000000000000000, 0x230f41000000000000000000000000000000,
    0x194b450, 0x1b0c256260240000, 0xce5c050000000000000000,
    0xb000000000000000000000000000]

private def w1 : Array ℕ :=
  #[0x0, 0x170a0441d0c050200c048180802008000000, 0x1989434120581806010000000000010c7835,
    0x70240a02008000000003bd90a6441b4ac43, 0x1bcb94c1ecc64e1d8b04016,
    0xce55230e259228d44e1b098300e03, 0x5fa790066288f85c220c0400c00000000000,
    0x2f124702a0f02400000000000000000000e4, 0x680000000000000000000000006b2c52276,
    0x75b114685351508231, 0x36d6c953c9849812000000000, 0x196a8451bc2e00000000000000000000,
    0x4e0740000000000000000000000000000000, 0x1c4bd, 0xd2120000000,
    0x2b000000000000000000]

private def w2 : Array ℕ :=
  #[0x0, 0x0, 0x1b8c054240f8682a11068280e05018040000,
    0x240dc521d0a0341004010000000000008c3e, 0xc84414040000000000000000d558240ea5d,
    0xea61a890869299006023, 0x6d2d528783012c722b0f8540e00,
    0x793294e893715c88341302c0000000000000, 0x3f194a03d078000000000000000000000000,
    0x385789b, 0x1a2ad471ccb614, 0x1cec1502083400000000000,
    0xd8598800000000000000000000000, 0x138000000000000000000000000000000000, 0xf0, 0x0]

private def w3 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x200e4642c130803616090381608010000000,
    0x3213c782d1085c1e05000000000000000048, 0x140701000000000000000000000702ed347d,
    0x341588d391688c36, 0x399809f4099ca43f178300000, 0x1aeb2491dcbe4a088000000000000000,
    0x52a1cd816000000000000000000000000000, 0x1dcc7, 0xdd5c25c3800, 0x6688c0000000000000,
    0x150000000000000000000000000, 0x0, 0x0]

private def w4 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x10876341689c421c0b84c1e03000000000,
    0x431acaa42190901400000000000000000000, 0x1d0380000000000000000000000003b58ca4,
    0x1b8b74b1e8c44d, 0xcc54a2ce058098000000, 0xe35f274fe19000000000000000000,
    0x6a2bc3e00000000000000000000000000000, 0x0, 0x748980000, 0x0, 0x0, 0x0]

private def w5 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x8a3d1b0bc52230f0640800000000000,
    0x5723ce85c238400000000000000000000000, 0xa80000000000000000000000000000000d3,
    0xe8612850668, 0x6cad1261b000000000, 0x78b244400000000000000000000,
    0xa40000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0]

private def w6 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x471f8e0622b128140000000000000,
    0x6fae9327c0c0000000000000000000000000, 0x0, 0x33d561e, 0x3944a00000000000, 0x0, 0x0,
    0x0, 0x0, 0x0]

private def w7 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1047433030000000000000000,
    0x3b18a21000000000000000000000000000, 0x0, 0x5000, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w8 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x8807000000000000000000, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0]

private def w9 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x40180802008000000000000000000000000,
    0xe0642c138883a190a8441c0b, 0x1588f3a978963b168843010050180601,
    0x419acac441a09c3813068200802008000000, 0x1e8b844190882c0e03000000000000017e9f,
    0xa8380a000000000000000000b1499e4c44e, 0x52220de59230d8521e]

private def w10 : Array ℕ :=
  #[0x5ba60fa65280fc60240d0200000, 0x2a518722e124722b058000000000000000,
    0x34950840f000000000000000000000000000, 0x2f13881, 0x15e913b9802600,
    0xa2430600000000000000, 0xb50f0000000000000000000000000, 0x0, 0x0, 0x0,
    0x40140401000000000000000000000000000, 0x682b118702c11064240c,
    0xf75ea38d24c1a08c2c0d0380c0200, 0x6e2a0fc5b200ac3811050140401000000000,
    0x278dc4a18070200800000000000000000000, 0x9820000000000000000000000080b192a6e]

private def w11 : Array ℕ :=
  #[0x39d6083301105e1f, 0x19e9d3a1507628070000000, 0x1e2b8451949016000000000000000000,
    0x521e84200000000000000000000000000000, 0xd8, 0xfb608bc0000, 0x208000000000000000,
    0x0, 0x0, 0x0, 0x0, 0x70240c03008000000000000000000000000, 0x37970963c178903614,
    0x3393873298e84e19078240802, 0x3c16e893211c62210a8300a00000000000,
    0x3c9607c2a0d8280000000000000000000000]

private def w12 : Array ℕ :=
  #[0x8800000000000000000000000000001aea3, 0x1f4c0489ac9a35, 0xe256204bc1b000000000,
    0x106652604e00000000000000000000, 0x760dc0000000000000000000000000000000, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0xb0401403000000000000000000000000000, 0x1d8c450200cc501e,
    0x1c2ab40174842d0f0480e00, 0x208c84b9c0a239130340000000000000]

private def w13 : Array ℕ :=
  #[0x5a21cc6460a8000000000000000000000000, 0xeb, 0x69a80ec20, 0x7b2f05c00000000000,
    0xfc0000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x108600c00000000000000000000000000000, 0x672a9146e2b, 0xf45d230ce4a190400000]

private def w14 : Array ℕ :=
  #[0x6d298f8590d0000000000000000, 0x7fb112626000000000000000000000000000, 0x0, 0x3906c00,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x170280000000000000000000000000000000, 0x3716c943b]

private def w15 : Array ℕ :=
  #[0x33134710f8000000, 0x3b96a2d000000000000000000, 0x7c00000000000000000000000000000,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x78000000000000000000000000000000000]

private def w16 : Array ℕ :=
  #[0x1d0c04e, 0x1bc35000000000, 0x9000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w17 : Array ℕ :=
  #[0x0, 0x14, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w18 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w19 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x188ac4c210e0602810068280e05018040000,
    0x240e0541f0b03c1205010000000000000037, 0xd848180400000000000000000053228e25b,
    0x5ca68fe67291006225, 0x2ad1c742e928742c1005c0e00,
    0x2f93c82351548633130280000000000000, 0x3c1849a3c070000000000000000000000000, 0x16092,
    0xa3439b8b012, 0xb64b9f02e00000000000, 0x540700000000000000000000000,
    0x110000000000000000000000000000000000, 0x0]

private def w20 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x3c994a6431a8a43e170882c0e04010000000,
    0x3111460200a02c0c03000000000000000000, 0xd0400c00000000000000000000003a96686,
    0x1a49f3a9547829, 0x1eabb469a09633110300000, 0xdb539f4b43f0a0000000000000000,
    0x62a50da1e000000000000000000000000000, 0x100, 0x72ab85600, 0xf00000000000000, 0x0,
    0x0]

private def w21 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0xd658238e45a230d04c1a04000000000,
    0x491b09c361205c1200000000000000000000, 0x1703c000000000000000000000000001fcc3,
    0xe356a08be43, 0x66a6ce4520c0000000, 0x77ad91024000000000000000000,
    0x3586600000000000000000000000000000, 0x0, 0x1140000, 0x0, 0x0]

private def w22 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x712f1347c31130700e00000000000,
    0x6aa88f0571e84c0000000000000000000000, 0xe8000000000000000000000000000000000,
    0x7cafd206a, 0x381542a000000000, 0x40c7600000000000000000000, 0x0, 0x0, 0x0, 0x0]

private def w23 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3c190a4421a02c0000000000000,
    0x3a16284118000000000000000000000000, 0x0, 0x1a032, 0x8800000000000, 0x0, 0x0, 0x0,
    0x0]

private def w24 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xd457080000000000000000,
    0x1f83a000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w25 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x16000000000000000000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0]

private def w26 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w27 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w28 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x983c1809010000000000000000000000000, 0xd8602a128803617, 0x142853695c8a35140742806,
    0x166953d18c9e3e1788c1200000000000]

private def w29 : Array ℕ :=
  #[0x449c0b4471b8340000000000000000000000, 0x880000000000000000000000000000000a5,
    0xb84c9f8cc51, 0x55234e616000000000, 0x5ea743600000000000000000000,
    0x840000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0xe8541e05000000000000000000000000000, 0xea61278fc6427, 0xdf549fcb841160741600]

private def w30 : Array ℕ :=
  #[0x10263a58de501c0480000000000000, 0x74ac90a610e0000000000000000000000000, 0x0,
    0x3453c29, 0x3cc7200000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x150801000000000000000000000000000000, 0x331508836]

private def w31 : Array ℕ :=
  #[0x792e516662485c0000, 0x3654a7b110000000000000000,
    0x3f58430000000000000000000000000000, 0x0, 0x8400, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x1d0300000000000000000000000000000000]

private def w32 : Array ℕ :=
  #[0x1b4b449, 0x41d9699140000000, 0x1da38000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w33 : Array ℕ :=
  #[0x88000000000000000000000000000000000, 0xe65f, 0x40000000000, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w34 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w35 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w36 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w37 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w38 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x35178a4481f0d0582403000000000,
    0x4da00d053208c81800000000000000000000, 0x2604000000000000000000000000000000bb,
    0x56a40ec5f, 0x60281086c0a8000000, 0x2c9281a000000000000000000,
    0x4000000000000000000000000000000, 0x0, 0x0, 0x0]

private def w39 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x38174983d180941200000000000,
    0x35142772b0640000000000000000000000, 0x128000000000000000000000000000000000,
    0x3e17c8f, 0x1ba34000000000, 0x8e00000000000000000000, 0x0, 0x0, 0x0]

private def w40 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1dcc651208340000000000000,
    0x1ccaf160000000000000000000000000, 0x0, 0x3d, 0x0, 0x0, 0x0, 0x0]

private def w41 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x69090000000000000000,
    0x46000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w42 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w43 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w44 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w45 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w46 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w47 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x118780800000000000000000000000000000]

private def w48 : Array ℕ :=
  #[0xd05c28, 0x2d12c7b320500000, 0x14e8b0c8000000000000000,
    0x1741f000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0]

private def w49 : Array ℕ :=
  #[0x240380000000000000000000000000000000, 0xd859, 0x20ac9188000000,
    0x43000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w50 : Array ℕ :=
  #[0x0, 0x98000000000000000000000000000000000, 0x72, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w51 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w52 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w53 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w54 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w55 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w56 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w57 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x7233168140000000000000,
    0xae0e8000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w58 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xa8000000000000000, 0x0, 0x0, 0x0,
    0x0, 0x0]

private def w59 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w60 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w61 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w62 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w63 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w64 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w65 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w66 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w67 : Array ℕ :=
  #[0x0, 0x0, 0x30000000000000000000000000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w68 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w69 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w70 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w71 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w72 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w73 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w74 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w75 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def w76 : Array ℕ :=
  #[0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def words : Array (Array ℕ) :=
  #[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18,
    w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35,
    w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52,
    w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69,
    w70, w71, w72, w73, w74, w75, w76]

private def idOf (e : E) : ℕ :=
  let k := sel e
  let x := ((words.getD (k / 256) #[]).getD (k / 16 % 16) 0)
  (x >>> (9 * (k % 16))) % 512

private def finds (a : Fin 21) (b : Fin 13) (c : Fin 9) (d : Fin 8) : Prop :=
  let e : E := ⟨a, b, c, d⟩
  let n := val e
  n ≤ H → idOf e < len (mask n) ∧ mag (mask n) (idOf e) = n ∧ allowed n

private instance instUnitBuckets (a : Fin 21) (b : Fin 13) (c : Fin 9) (d : Fin 8) :
    Decidable (finds a b c d) := by unfold finds; infer_instance

private lemma locate0 : ∀ b c d, finds 0 b c d := by decide +kernel

private lemma locate1 : ∀ b c d, finds 1 b c d := by decide +kernel

private lemma locate2 : ∀ b c d, finds 2 b c d := by decide +kernel

private lemma locate3 : ∀ b c d, finds 3 b c d := by decide +kernel

private lemma locate4 : ∀ b c d, finds 4 b c d := by decide +kernel

private lemma locate5 : ∀ b c d, finds 5 b c d := by decide +kernel

private lemma locate6 : ∀ b c d, finds 6 b c d := by decide +kernel

private lemma locate7 : ∀ b c d, finds 7 b c d := by decide +kernel

private lemma locate8 : ∀ b c d, finds 8 b c d := by decide +kernel

private lemma locate9 : ∀ b c d, finds 9 b c d := by decide +kernel

private lemma locate10 : ∀ b c d, finds 10 b c d := by decide +kernel

private lemma locate11 : ∀ b c d, finds 11 b c d := by decide +kernel

private lemma locate12 : ∀ b c d, finds 12 b c d := by decide +kernel

private lemma locate13 : ∀ b c d, finds 13 b c d := by decide +kernel

private lemma locate14 : ∀ b c d, finds 14 b c d := by decide +kernel

private lemma locate15 : ∀ b c d, finds 15 b c d := by decide +kernel

private lemma locate16 : ∀ b c d, finds 16 b c d := by decide +kernel

private lemma locate17 : ∀ b c d, finds 17 b c d := by decide +kernel

private lemma locate18 : ∀ b c d, finds 18 b c d := by decide +kernel

private lemma locate19 : ∀ b c d, finds 19 b c d := by decide +kernel

private lemma locate20 : ∀ b c d, finds 20 b c d := by decide +kernel

private lemma locate (a : Fin 21) : ∀ b c d, finds a b c d := by
  fin_cases a
  · exact locate0
  · exact locate1
  · exact locate2
  · exact locate3
  · exact locate4
  · exact locate5
  · exact locate6
  · exact locate7
  · exact locate8
  · exact locate9
  · exact locate10
  · exact locate11
  · exact locate12
  · exact locate13
  · exact locate14
  · exact locate15
  · exact locate16
  · exact locate17
  · exact locate18
  · exact locate19
  · exact locate20

private lemma covered {n : ℕ} (hn : n ≤ H) (h : sm n) :
    (∃ k : Fin (len (mask n)), mag (mask n) k.val = n) ∧ allowed n := by
  obtain ⟨a, b, c, d, rfl⟩ := h; have p := boundedExp hn
  let e : E := ⟨⟨a, p.1⟩, ⟨b, p.2.1⟩, ⟨c, p.2.2.1⟩, ⟨d, p.2.2.2⟩⟩
  have q := locate e.1 e.2.1 e.2.2.1 e.2.2.2 hn; exact ⟨⟨⟨_, q.1⟩, q.2.1⟩, q.2.2⟩

private def pairs : Finset (ℕ × ℕ) :=
  ([(1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (1, 5), (1, 6), (2, 5), (3, 4), (1, 7),
        (3, 5), (1, 8), (2, 7), (4, 5), (1, 9), (3, 7), (5, 7), (5, 9), (1, 14), (7, 8),
        (1, 15), (7, 9), (1, 20), (5, 16), (1, 24), (4, 21), (7, 18), (9, 16), (2, 25),
        (7, 20), (1, 27), (3, 25), (5, 27), (7, 25), (3, 32), (8, 27), (1, 35), (1, 48),
        (4, 45), (9, 40), (24, 25), (1, 49), (5, 49), (1, 63), (15, 49), (1, 80),
        (25, 56), (32, 49), (27, 98), (1, 125), (3, 125), (7, 128), (64, 125), (1, 224),
        (2, 243), (7, 243), (81, 175), (100, 243), (32, 343), (49, 576), (5, 1024),
        (1, 2400), (1, 4374)] :
      List (ℕ × ℕ)).toFinset

private def pairCheck (m l : M) (i : Fin (len m)) (j : Fin (len l)) : Prop :=
  let a := mag m i.val
  let b := mag l j.val
  a ≤ b → a + b ≤ H → allowed (a + b) = true → (a, b) ∈ pairs

private instance instUnitCandidates (m l : M) (i : Fin (len m)) (j : Fin (len l)) :
    Decidable (pairCheck m l i j) := by unfold pairCheck; infer_instance

private lemma chk0x0 : ∀ i j, pairCheck 0 0 i j := by decide +kernel

private lemma chk0x1 : ∀ i j, pairCheck 0 1 i j := by decide +kernel

private lemma chk0x2 : ∀ i j, pairCheck 0 2 i j := by decide +kernel

private lemma chk0x3 : ∀ i j, pairCheck 0 3 i j := by decide +kernel

private lemma chk0x4 : ∀ i j, pairCheck 0 4 i j := by decide +kernel

private lemma chk0x5 : ∀ i j, pairCheck 0 5 i j := by decide +kernel

private lemma chk0x6 : ∀ i j, pairCheck 0 6 i j := by decide +kernel

private lemma chk0x7 : ∀ i j, pairCheck 0 7 i j := by decide +kernel

private lemma chk0x8 : ∀ i j, pairCheck 0 8 i j := by decide +kernel

private lemma chk0x9 : ∀ i j, pairCheck 0 9 i j := by decide +kernel

private lemma chk0x10 : ∀ i j, pairCheck 0 10 i j := by decide +kernel

private lemma chk0x11 : ∀ i j, pairCheck 0 11 i j := by decide +kernel

private lemma chk0x12 : ∀ i j, pairCheck 0 12 i j := by decide +kernel

private lemma chk0x13 : ∀ i j, pairCheck 0 13 i j := by decide +kernel

private lemma chk0x14 : ∀ i j, pairCheck 0 14 i j := by decide +kernel

private lemma chk0x15 : ∀ i j, pairCheck 0 15 i j := by decide +kernel

private lemma chk1x0 : ∀ i j, pairCheck 1 0 i j := by decide +kernel

private lemma chk1x2 : ∀ i j, pairCheck 1 2 i j := by decide +kernel

private lemma chk1x4 : ∀ i j, pairCheck 1 4 i j := by decide +kernel

private lemma chk1x6 : ∀ i j, pairCheck 1 6 i j := by decide +kernel

private lemma chk1x8 : ∀ i j, pairCheck 1 8 i j := by decide +kernel

private lemma chk1x10 : ∀ i j, pairCheck 1 10 i j := by decide +kernel

private lemma chk1x12 : ∀ i j, pairCheck 1 12 i j := by decide +kernel

private lemma chk1x14 : ∀ i j, pairCheck 1 14 i j := by decide +kernel

private lemma chk2x0 : ∀ i j, pairCheck 2 0 i j := by decide +kernel

private lemma chk2x1 : ∀ i j, pairCheck 2 1 i j := by decide +kernel

private lemma chk2x4 : ∀ i j, pairCheck 2 4 i j := by decide +kernel

private lemma chk2x5 : ∀ i j, pairCheck 2 5 i j := by decide +kernel

private lemma chk2x8 : ∀ i j, pairCheck 2 8 i j := by decide +kernel

private lemma chk2x9 : ∀ i j, pairCheck 2 9 i j := by decide +kernel

private lemma chk2x12 : ∀ i j, pairCheck 2 12 i j := by decide +kernel

private lemma chk2x13 : ∀ i j, pairCheck 2 13 i j := by decide +kernel

private lemma chk3x0 : ∀ i j, pairCheck 3 0 i j := by decide +kernel

private lemma chk3x4 : ∀ i j, pairCheck 3 4 i j := by decide +kernel

private lemma chk3x8 : ∀ i j, pairCheck 3 8 i j := by decide +kernel

private lemma chk3x12 : ∀ i j, pairCheck 3 12 i j := by decide +kernel

private lemma chk4x0 : ∀ i j, pairCheck 4 0 i j := by decide +kernel

private lemma chk4x1 : ∀ i j, pairCheck 4 1 i j := by decide +kernel

private lemma chk4x2 : ∀ i j, pairCheck 4 2 i j := by decide +kernel

private lemma chk4x3 : ∀ i j, pairCheck 4 3 i j := by decide +kernel

private lemma chk4x8 : ∀ i j, pairCheck 4 8 i j := by decide +kernel

private lemma chk4x9 : ∀ i j, pairCheck 4 9 i j := by decide +kernel

private lemma chk4x10 : ∀ i j, pairCheck 4 10 i j := by decide +kernel

private lemma chk4x11 : ∀ i j, pairCheck 4 11 i j := by decide +kernel

private lemma chk5x0 : ∀ i j, pairCheck 5 0 i j := by decide +kernel

private lemma chk5x2 : ∀ i j, pairCheck 5 2 i j := by decide +kernel

private lemma chk5x8 : ∀ i j, pairCheck 5 8 i j := by decide +kernel

private lemma chk5x10 : ∀ i j, pairCheck 5 10 i j := by decide +kernel

private lemma chk6x0 : ∀ i j, pairCheck 6 0 i j := by decide +kernel

private lemma chk6x1 : ∀ i j, pairCheck 6 1 i j := by decide +kernel

private lemma chk6x8 : ∀ i j, pairCheck 6 8 i j := by decide +kernel

private lemma chk6x9 : ∀ i j, pairCheck 6 9 i j := by decide +kernel

private lemma chk7x0 : ∀ i j, pairCheck 7 0 i j := by decide +kernel

private lemma chk7x8 : ∀ i j, pairCheck 7 8 i j := by decide +kernel

private lemma chk8x0 : ∀ i j, pairCheck 8 0 i j := by decide +kernel

private lemma chk8x1 : ∀ i j, pairCheck 8 1 i j := by decide +kernel

private lemma chk8x2 : ∀ i j, pairCheck 8 2 i j := by decide +kernel

private lemma chk8x3 : ∀ i j, pairCheck 8 3 i j := by decide +kernel

private lemma chk8x4 : ∀ i j, pairCheck 8 4 i j := by decide +kernel

private lemma chk8x5 : ∀ i j, pairCheck 8 5 i j := by decide +kernel

private lemma chk8x6 : ∀ i j, pairCheck 8 6 i j := by decide +kernel

private lemma chk8x7 : ∀ i j, pairCheck 8 7 i j := by decide +kernel

private lemma chk9x0 : ∀ i j, pairCheck 9 0 i j := by decide +kernel

private lemma chk9x2 : ∀ i j, pairCheck 9 2 i j := by decide +kernel

private lemma chk9x4 : ∀ i j, pairCheck 9 4 i j := by decide +kernel

private lemma chk9x6 : ∀ i j, pairCheck 9 6 i j := by decide +kernel

private lemma chk10x0 : ∀ i j, pairCheck 10 0 i j := by decide +kernel

private lemma chk10x1 : ∀ i j, pairCheck 10 1 i j := by decide +kernel

private lemma chk10x4 : ∀ i j, pairCheck 10 4 i j := by decide +kernel

private lemma chk10x5 : ∀ i j, pairCheck 10 5 i j := by decide +kernel

private lemma chk11x0 : ∀ i j, pairCheck 11 0 i j := by decide +kernel

private lemma chk11x4 : ∀ i j, pairCheck 11 4 i j := by decide +kernel

private lemma chk12x0 : ∀ i j, pairCheck 12 0 i j := by decide +kernel

private lemma chk12x1 : ∀ i j, pairCheck 12 1 i j := by decide +kernel

private lemma chk12x2 : ∀ i j, pairCheck 12 2 i j := by decide +kernel

private lemma chk12x3 : ∀ i j, pairCheck 12 3 i j := by decide +kernel

private lemma chk13x0 : ∀ i j, pairCheck 13 0 i j := by decide +kernel

private lemma chk13x2 : ∀ i j, pairCheck 13 2 i j := by decide +kernel

private lemma chk14x0 : ∀ i j, pairCheck 14 0 i j := by decide +kernel

private lemma chk14x1 : ∀ i j, pairCheck 14 1 i j := by decide +kernel

private lemma chk15x0 : ∀ i j, pairCheck 15 0 i j := by decide +kernel

private lemma chk0 (l : M) : (0 &&& l.val) = 0 → ∀ i j, pairCheck 0 l i j := by
  fin_cases l
  · intro _; exact chk0x0
  · intro _; exact chk0x1
  · intro _; exact chk0x2
  · intro _; exact chk0x3
  · intro _; exact chk0x4
  · intro _; exact chk0x5
  · intro _; exact chk0x6
  · intro _; exact chk0x7
  · intro _; exact chk0x8
  · intro _; exact chk0x9
  · intro _; exact chk0x10
  · intro _; exact chk0x11
  · intro _; exact chk0x12
  · intro _; exact chk0x13
  · intro _; exact chk0x14
  · intro _; exact chk0x15

private lemma chk1 (l : M) : (1 &&& l.val) = 0 → ∀ i j, pairCheck 1 l i j := by
  fin_cases l
  · intro _; exact chk1x0
  · decide +kernel
  · intro _; exact chk1x2
  · decide +kernel
  · intro _; exact chk1x4
  · decide +kernel
  · intro _; exact chk1x6
  · decide +kernel
  · intro _; exact chk1x8
  · decide +kernel
  · intro _; exact chk1x10
  · decide +kernel
  · intro _; exact chk1x12
  · decide +kernel
  · intro _; exact chk1x14
  · decide +kernel

private lemma chk2 (l : M) : (2 &&& l.val) = 0 → ∀ i j, pairCheck 2 l i j := by
  fin_cases l
  · intro _; exact chk2x0
  · intro _; exact chk2x1
  · decide +kernel
  · decide +kernel
  · intro _; exact chk2x4
  · intro _; exact chk2x5
  · decide +kernel
  · decide +kernel
  · intro _; exact chk2x8
  · intro _; exact chk2x9
  · decide +kernel
  · decide +kernel
  · intro _; exact chk2x12
  · intro _; exact chk2x13
  · decide +kernel
  · decide +kernel

private lemma chk3 (l : M) : (3 &&& l.val) = 0 → ∀ i j, pairCheck 3 l i j := by
  fin_cases l
  · intro _; exact chk3x0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk3x4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk3x8
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk3x12
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk4 (l : M) : (4 &&& l.val) = 0 → ∀ i j, pairCheck 4 l i j := by
  fin_cases l
  · intro _; exact chk4x0
  · intro _; exact chk4x1
  · intro _; exact chk4x2
  · intro _; exact chk4x3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk4x8
  · intro _; exact chk4x9
  · intro _; exact chk4x10
  · intro _; exact chk4x11
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk5 (l : M) : (5 &&& l.val) = 0 → ∀ i j, pairCheck 5 l i j := by
  fin_cases l
  · intro _; exact chk5x0
  · decide +kernel
  · intro _; exact chk5x2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk5x8
  · decide +kernel
  · intro _; exact chk5x10
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk6 (l : M) : (6 &&& l.val) = 0 → ∀ i j, pairCheck 6 l i j := by
  fin_cases l
  · intro _; exact chk6x0
  · intro _; exact chk6x1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk6x8
  · intro _; exact chk6x9
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk7 (l : M) : (7 &&& l.val) = 0 → ∀ i j, pairCheck 7 l i j := by
  fin_cases l
  · intro _; exact chk7x0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk7x8
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk8 (l : M) : (8 &&& l.val) = 0 → ∀ i j, pairCheck 8 l i j := by
  fin_cases l
  · intro _; exact chk8x0
  · intro _; exact chk8x1
  · intro _; exact chk8x2
  · intro _; exact chk8x3
  · intro _; exact chk8x4
  · intro _; exact chk8x5
  · intro _; exact chk8x6
  · intro _; exact chk8x7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk9 (l : M) : (9 &&& l.val) = 0 → ∀ i j, pairCheck 9 l i j := by
  fin_cases l
  · intro _; exact chk9x0
  · decide +kernel
  · intro _; exact chk9x2
  · decide +kernel
  · intro _; exact chk9x4
  · decide +kernel
  · intro _; exact chk9x6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk10 (l : M) : (10 &&& l.val) = 0 → ∀ i j, pairCheck 10 l i j := by
  fin_cases l
  · intro _; exact chk10x0
  · intro _; exact chk10x1
  · decide +kernel
  · decide +kernel
  · intro _; exact chk10x4
  · intro _; exact chk10x5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk11 (l : M) : (11 &&& l.val) = 0 → ∀ i j, pairCheck 11 l i j := by
  fin_cases l
  · intro _; exact chk11x0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _; exact chk11x4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk12 (l : M) : (12 &&& l.val) = 0 → ∀ i j, pairCheck 12 l i j := by
  fin_cases l
  · intro _; exact chk12x0
  · intro _; exact chk12x1
  · intro _; exact chk12x2
  · intro _; exact chk12x3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk13 (l : M) : (13 &&& l.val) = 0 → ∀ i j, pairCheck 13 l i j := by
  fin_cases l
  · intro _; exact chk13x0
  · decide +kernel
  · intro _; exact chk13x2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk14 (l : M) : (14 &&& l.val) = 0 → ∀ i j, pairCheck 14 l i j := by
  fin_cases l
  · intro _; exact chk14x0
  · intro _; exact chk14x1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chk15 (l : M) : (15 &&& l.val) = 0 → ∀ i j, pairCheck 15 l i j := by
  fin_cases l
  · intro _; exact chk15x0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma checks (m l : M) : (m.val &&& l.val) = 0 → ∀ i j, pairCheck m l i j := by
  fin_cases m
  · exact chk0 l
  · exact chk1 l
  · exact chk2 l
  · exact chk3 l
  · exact chk4 l
  · exact chk5 l
  · exact chk6 l
  · exact chk7 l
  · exact chk8 l
  · exact chk9 l
  · exact chk10 l
  · exact chk11 l
  · exact chk12 l
  · exact chk13 l
  · exact chk14 l
  · exact chk15 l

private def boolMask (a b c d : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0) +
    (if d then 8 else 0)

private lemma copMasks (a b : ℕ) (h : Nat.Coprime a b) :
    ((mask a).val &&& (mask b).val) = 0 := by
  have no (p : ℕ) (hp : 1 < p) : ¬(a % p = 0 ∧ b % p = 0) := by
    rintro ⟨ha, hb⟩
    have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha) (Nat.dvd_of_mod_eq_zero hb)
    rw [h] at d; exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) d
  have tab :
    ∀ a b c d e f g h : Bool,
      ¬(a = true ∧ e = true) →
        ¬(b = true ∧ f = true) →
          ¬(c = true ∧ g = true) →
            ¬(d = true ∧ h = true) →
              ((Fin.ofNat 16 (boolMask a b c d)).val &&&
                  (Fin.ofNat 16 (boolMask e f g h)).val) =
                0 :=
    by decide +kernel
  simpa only [boolMask, mask, decide_eq_true_eq] using
    tab (decide (a % 2 = 0)) (decide (a % 3 = 0)) (decide (a % 5 = 0))
      (decide (a % 7 = 0)) (decide (b % 2 = 0)) (decide (b % 3 = 0)) (decide (b % 5 = 0))
      (decide (b % 7 = 0)) (by simpa only [decide_eq_true_eq] using no 2 (by decide))
      (by simpa only [decide_eq_true_eq] using no 3 (by decide))
      (by simpa only [decide_eq_true_eq] using no 5 (by decide))
      (by simpa only [decide_eq_true_eq] using no 7 (by decide))

private lemma canon (a b : ℕ) (hab : a ≤ b) (h : Nat.Coprime a b) (hH : a + b ≤ H)
    (ha : sm a) (hb : sm b) (hc : sm (a + b)) : (a, b) ∈ pairs := by
  obtain ⟨i, ei⟩ := (covered (by omega) ha).1
  obtain ⟨j, ej⟩ := (covered (by omega) hb).1
  have p := checks (mask a) (mask b) (copMasks _ _ h) i j; unfold pairCheck at p
  dsimp only at p; rw [ei, ej] at p; exact p hab hH (covered hH hc).2

private def orb (p : ℕ × ℕ) : Finset ℚ :=
  let a : ℚ := p.1
  let b : ℚ := p.2
  {a / (a + b), b / (a + b), (a + b) / a, (a + b) / b, -a / b, -b / a}

private def allR : Finset ℚ :=
  pairs.biUnion orb

private lemma memAll (x : ℚ) : x ∈ allR ↔ ∃ p ∈ pairs, x ∈ orb p := by
  unfold allR
  rw [mem_biUnion]

private lemma swapOrb (a b : ℕ) : orb (a, b) = orb (b, a) := by
  ext x
  simp only [orb, mem_insert, mem_singleton, add_comm (b : ℚ)]; tauto

private lemma allPair (a b : ℕ) (h : Nat.Coprime a b) (hh : a + b ≤ H) (ha : sm a)
    (hb : sm b) (hc : sm (a + b)) : ∀ x ∈ orb (a, b), ∃ p ∈ pairs, x ∈ orb p := by
  by_cases hle : a ≤ b
  · exact fun x hx => ⟨_, canon a b hle h hh ha hb hc, hx⟩
  · rw [swapOrb]; rw [Nat.add_comm] at hh hc
    exact fun x hx => ⟨_, canon b a (by omega) h.symm hh hb ha hc, hx⟩

private def gap (x : ℚ) : ℕ :=
  ((x.den : ℤ) - x.num).natAbs

private def box (x : ℚ) : Prop :=
  x ≠ 0 ∧
    x ≠ 1 ∧
      x.num.natAbs ≤ H ∧ x.den ≤ H ∧ gap x ≤ H ∧ sm x.num.natAbs ∧ sm x.den ∧ sm (gap x)

private lemma completeR (x : ℚ) (hx : box x) : ∃ p ∈ pairs, x ∈ orb p := by
  obtain ⟨h0, h1, hn, hd, hg, sn, sd, sg⟩ := hx; have cp := x.reduced
  have repr : ((x.num : ℚ) / (x.den : ℚ)) = x := Rat.num_div_den x; have pos := x.den_pos
  cases z : x.num with
  | negSucc a =>
    let u := a + 1; let v := x.den
    have g : gap x = u + v := by
      unfold gap; rw [z]
      change ((v : ℤ) - Int.negSucc a).natAbs = _; omega
    rw [g] at hg sg; rw [z] at cp sn repr; have use := allPair u v cp hg sn sd sg
    apply use; rw [← repr]; simp [orb, u, v]
  | ofNat m =>
    rw [z] at sn hn cp repr; change sm m at sn; change Nat.Coprime m x.den at cp
    change (m : ℚ) / (x.den : ℚ) = x at repr
    by_cases hmn : m ≤ x.den
    · let a := m; let b := x.den - m; have e : a + b = x.den := by dsimp [a, b]; omega
      have g : gap x = b := by unfold gap; rw [z]; dsimp [b]; omega
      rw [g] at sg
      have ca : Nat.Coprime a b := by
        apply Nat.coprime_add_self_right.mp
        rw [Nat.add_comm b a, e]; exact cp
      apply allPair a b ca (e ▸ hd) sn sg (e ▸ sd); rw [← repr, ← e]; simp [orb, a]
    · let a := x.den; let b := m - x.den; have e : a + b = m := by dsimp [a, b]; omega
      have g : gap x = b := by unfold gap; rw [z]; dsimp [b]; omega
      rw [g] at sg
      have ca : Nat.Coprime a b := by
        apply Nat.coprime_add_self_right.mp
        rw [Nat.add_comm b a, e]; exact cp.symm
      apply allPair a b ca (e ▸ hn) sd sg (e ▸ sn); rw [← repr, ← e]; simp [orb, a]

private def witness (n : ℕ) : Prop :=
  n =
    2 ^ (n.factorization 2) * 3 ^ (n.factorization 3) * 5 ^ (n.factorization 5) *
      7 ^ (n.factorization 7)

private instance instUnitWitness (n : ℕ) : Decidable (witness n) := by
  unfold witness
  infer_instance

private lemma fromW (n : ℕ) (h : witness n) : sm n :=
  ⟨_, _, _, _, h⟩

private def valid (x : ℚ) : Prop :=
  x ≠ 0 ∧
    x ≠ 1 ∧
      x.num.natAbs ≤ H ∧
        x.den ≤ H ∧ gap x ≤ H ∧ witness x.num.natAbs ∧ witness x.den ∧ witness (gap x)

private instance instFourPrimeValid (x : ℚ) : Decidable (valid x) := by
  unfold valid
  infer_instance

private def key (x : ℚ) : ℕ × ℕ :=
  let a := x.num.natAbs
  let b := x.den
  let c := gap x
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, hi - lo)

private def shape (p : ℕ × ℕ) : Prop :=
  (∀ x ∈ orb p, valid x ∧ key x = p ∧ (1 - x) ∈ orb p ∧ x⁻¹ ∈ orb p) ∧
    (orb p).card = (if p = (1, 1) then 3 else 6) ∧
      0 < p.1 ∧
        p.1 ≤ p.2 ∧
          Nat.Coprime p.1 p.2 ∧ p.1 + p.2 ≤ 4375 ∧ (p.1 + p.2 = 4375 ↔ p = (1, 4374))

private instance instFourPrimeOrbitShape (p : ℕ × ℕ) : Decidable (shape p) := by
  unfold shape; infer_instance

private def points : Fin 63 → ℕ × ℕ :=
  ![(1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (1, 5), (1, 6), (2, 5), (3, 4), (1, 7),
    (3, 5), (1, 8), (2, 7), (4, 5), (1, 9), (3, 7), (5, 7), (5, 9), (1, 14), (7, 8),
    (1, 15), (7, 9), (1, 20), (5, 16), (1, 24), (4, 21), (7, 18), (9, 16), (2, 25),
    (7, 20), (1, 27), (3, 25), (5, 27), (7, 25), (3, 32), (8, 27), (1, 35), (1, 48),
    (4, 45), (9, 40), (24, 25), (1, 49), (5, 49), (1, 63), (15, 49), (1, 80), (25, 56),
    (32, 49), (27, 98), (1, 125), (3, 125), (7, 128), (64, 125), (1, 224), (2, 243),
    (7, 243), (81, 175), (100, 243), (32, 343), (49, 576), (5, 1024), (1, 2400),
    (1, 4374)]

private lemma points_eq : pairs = (univ : Finset (Fin 63)).image points := by
  decide +kernel

private lemma part0 : shape (points 0) := by decide +kernel

private lemma part1 : shape (points 1) := by decide +kernel

private lemma part2 : shape (points 2) := by decide +kernel

private lemma part3 : shape (points 3) := by decide +kernel

private lemma part4 : shape (points 4) := by decide +kernel

private lemma part5 : shape (points 5) := by decide +kernel

private lemma part6 : shape (points 6) := by decide +kernel

private lemma part7 : shape (points 7) := by decide +kernel

private lemma part8 : shape (points 8) := by decide +kernel

private lemma part9 : shape (points 9) := by decide +kernel

private lemma part10 : shape (points 10) := by decide +kernel

private lemma part11 : shape (points 11) := by decide +kernel

private lemma part12 : shape (points 12) := by decide +kernel

private lemma part13 : shape (points 13) := by decide +kernel

private lemma part14 : shape (points 14) := by decide +kernel

private lemma part15 : shape (points 15) := by decide +kernel

private lemma part16 : shape (points 16) := by decide +kernel

private lemma part17 : shape (points 17) := by decide +kernel

private lemma part18 : shape (points 18) := by decide +kernel

private lemma part19 : shape (points 19) := by decide +kernel

private lemma part20 : shape (points 20) := by decide +kernel

private lemma part21 : shape (points 21) := by decide +kernel

private lemma part22 : shape (points 22) := by decide +kernel

private lemma part23 : shape (points 23) := by decide +kernel

private lemma part24 : shape (points 24) := by decide +kernel

private lemma part25 : shape (points 25) := by decide +kernel

private lemma part26 : shape (points 26) := by decide +kernel

private lemma part27 : shape (points 27) := by decide +kernel

private lemma part28 : shape (points 28) := by decide +kernel

private lemma part29 : shape (points 29) := by decide +kernel

private lemma part30 : shape (points 30) := by decide +kernel

private lemma part31 : shape (points 31) := by decide +kernel

private lemma part32 : shape (points 32) := by decide +kernel

private lemma part33 : shape (points 33) := by decide +kernel

private lemma part34 : shape (points 34) := by decide +kernel

private lemma part35 : shape (points 35) := by decide +kernel

private lemma part36 : shape (points 36) := by decide +kernel

private lemma part37 : shape (points 37) := by decide +kernel

private lemma part38 : shape (points 38) := by decide +kernel

private lemma part39 : shape (points 39) := by decide +kernel

private lemma part40 : shape (points 40) := by decide +kernel

private lemma part41 : shape (points 41) := by decide +kernel

private lemma part42 : shape (points 42) := by decide +kernel

private lemma part43 : shape (points 43) := by decide +kernel

private lemma part44 : shape (points 44) := by decide +kernel

private lemma part45 : shape (points 45) := by decide +kernel

private lemma part46 : shape (points 46) := by decide +kernel

private lemma part47 : shape (points 47) := by decide +kernel

private lemma part48 : shape (points 48) := by decide +kernel

private lemma part49 : shape (points 49) := by decide +kernel

private lemma part50 : shape (points 50) := by decide +kernel

private lemma part51 : shape (points 51) := by decide +kernel

private lemma part52 : shape (points 52) := by decide +kernel

private lemma part53 : shape (points 53) := by decide +kernel

private lemma part54 : shape (points 54) := by decide +kernel

private lemma part55 : shape (points 55) := by decide +kernel

private lemma part56 : shape (points 56) := by decide +kernel

private lemma part57 : shape (points 57) := by decide +kernel

private lemma part58 : shape (points 58) := by decide +kernel

private lemma part59 : shape (points 59) := by decide +kernel

private lemma part60 : shape (points 60) := by decide +kernel

private lemma part61 : shape (points 61) := by decide +kernel

private lemma part62 : shape (points 62) := by decide +kernel

private lemma shapes (p : ℕ × ℕ) (h : p ∈ pairs) : shape p := by
  rw [points_eq] at h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; fin_cases i
  · exact part0
  · exact part1
  · exact part2
  · exact part3
  · exact part4
  · exact part5
  · exact part6
  · exact part7
  · exact part8
  · exact part9
  · exact part10
  · exact part11
  · exact part12
  · exact part13
  · exact part14
  · exact part15
  · exact part16
  · exact part17
  · exact part18
  · exact part19
  · exact part20
  · exact part21
  · exact part22
  · exact part23
  · exact part24
  · exact part25
  · exact part26
  · exact part27
  · exact part28
  · exact part29
  · exact part30
  · exact part31
  · exact part32
  · exact part33
  · exact part34
  · exact part35
  · exact part36
  · exact part37
  · exact part38
  · exact part39
  · exact part40
  · exact part41
  · exact part42
  · exact part43
  · exact part44
  · exact part45
  · exact part46
  · exact part47
  · exact part48
  · exact part49
  · exact part50
  · exact part51
  · exact part52
  · exact part53
  · exact part54
  · exact part55
  · exact part56
  · exact part57
  · exact part58
  · exact part59
  · exact part60
  · exact part61
  · exact part62

private lemma allBe (x : ℚ) : x ∈ allR ↔ box x := by
  rw [memAll]
  refine ⟨?_, completeR x⟩; intro h; obtain ⟨p, hp, hx⟩ := h
  obtain ⟨h0, h1, hn, hd, hg, a, b, c⟩ := ((shapes p hp).1 x hx).1
  exact ⟨h0, h1, hn, hd, hg, fromW _ a, fromW _ b, fromW _ c⟩

private lemma disj {p q : ℕ × ℕ} (hp : p ∈ pairs) (hq : q ∈ pairs) (h : p ≠ q) :
    Disjoint (orb p) (orb q) := by
  rw [Finset.disjoint_left]; intro x hx hy
  exact h ((((shapes p hp).1 x hx).2.1).symm.trans (((shapes q hq).1 x hy).2.1))

private def support (p : ℕ × ℕ) : M :=
  mask (p.1 * p.2 * (p.1 + p.2))

private def nums : M → ℕ :=
  ![0, 1, 0, 3, 0, 1, 0, 12, 0, 1, 0, 8, 0, 3, 0, 34]

private lemma counts :
    pairs.card = 63 ∧
      (1, 4374) ∈ pairs ∧
        (∀ m : M, (pairs.filter (fun p => support p = m)).card = nums m) ∧
          allR.card = 375 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rw [allR, Finset.card_biUnion (fun p hp q hq ne => disj hp hq ne)]
  have e : ∀ p ∈ pairs, (orb p).card = (if p = (1, 1) then 3 else 6) := fun p hp =>
    (shapes p hp).2.1
  rw [Finset.sum_congr rfl e]; decide +kernel

/-- **Four-prime rational unit equations in a bounded height range.**
Write $x=m/n$ in lowest terms, $n>0$, and exclude zero and one. Require the
finite slopes of both $-\log|x|$ and $-\log|1-x|$ to vanish outside 2, 3, 5 and 7.
Equivalently, only these primes may divide $|mn(n-m)|$. Impose the simultaneous
height bound $\max(|m|,n,|n-m|)\le 2^{20}$.

There are 375 rational values in this range and 63 orbits under $x\mapsto1-x$
and $x\mapsto1/x$. Each orbit corresponds to one positive primitive sum
$a+b=c$ with $a\le b$. Recording the presence of 3, 5 and 7 in $abc$ by
$u,v,w$ gives $1+3u+v+w+12uv+8uw+3vw+34uvw$; two is always present.
Only $1+1=2$ gives an orbit of size three; the others have size six.
The largest height attained is 4375, uniquely from $1+4374=4375$.
No assertion is made about solutions outside the stated height range.

Source: Matthew Baker,
[An introduction to Berkovich analytic spaces and non-archimedean potential theory on curves](https://swc-math.github.io/aws/2007/BakerNotesMarch21.pdf#page=35),
§4.5, Examples 4.5.8–4.5.9, p. 35. The slopes and the height interpretation
come from the lecture; the bounded support and orbit counts are derived here. -/
public theorem bounded_four_prime_unit_equations_on_the_berkovich_integer_spectrum :
    let smooth (n : ℕ) : Prop := ∃ a b c d : ℕ, n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d
    let orbit (p : ℕ × ℕ) : Finset ℚ :=
      let a : ℚ := p.1
      let b : ℚ := p.2
      {a / (a + b), b / (a + b), (a + b) / a, (a + b) / b, -a / b, -b / a}
    ∃ (S : Finset ℚ) (P : Finset (ℕ × ℕ)),
      S.card = 375 ∧
        P.card = 63 ∧
          (1, 4374) ∈ P ∧
            (∀ x : ℚ,
                x ∈ S ↔
                  let m := x.num
                  let n := x.den
                  let g := ((n : ℤ) - m).natAbs
                  x ≠ 0 ∧
                    x ≠ 1 ∧
                      m.natAbs ≤ 2 ^ 20 ∧
                        n ≤ 2 ^ 20 ∧ g ≤ 2 ^ 20 ∧ smooth m.natAbs ∧ smooth n ∧ smooth g) ∧
              S = P.biUnion orbit ∧
                (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (orbit p) (orbit q)) ∧
                  (∀ p ∈ P,
                      (∀ x ∈ orbit p, 1 - x ∈ orbit p ∧ x⁻¹ ∈ orbit p) ∧
                        (orbit p).card = (if p = (1, 1) then 3 else 6) ∧
                          0 < p.1 ∧
                            p.1 ≤ p.2 ∧
                              Nat.Coprime p.1 p.2 ∧
                                p.1 + p.2 ≤ 4375 ∧ (p.1 + p.2 = 4375 ↔ p = (1, 4374))) ∧
                    ∀ m : Fin 16,
                      (P.filter
                            (fun p =>
                              let t := p.1 * p.2 * (p.1 + p.2)
                              Fin.ofNat 16
                                  ((if t % 2 = 0 then 1 else 0) +
                                        (if t % 3 = 0 then 2 else 0) +
                                      (if t % 5 = 0 then 4 else 0) +
                                    (if t % 7 = 0 then 8 else 0)) =
                                m)).card =
                        (![0, 1, 0, 3, 0, 1, 0, 12, 0, 1, 0, 8, 0, 3, 0, 34] : Fin 16 → ℕ)
                          m := by
  intro smooth orbit
  refine
    ⟨allR, pairs, counts.2.2.2, counts.1, counts.2.1, allBe, rfl, fun _ hp _ hq ne =>
      disj hp hq ne, ?_, counts.2.2.1⟩
  intro p hp; have h := shapes p hp; exact ⟨fun x hx => (h.1 x hx).2.2, h.2⟩


end FourPrimeUnitHeights
