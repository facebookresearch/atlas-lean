/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The finite curvature and horizontal polynomial of the Apéry equation
-/
namespace AperyCurvatureFibers
open Matrix Polynomial Finset
private def addL {R : Type*} [Ring R] (a b : List R) : List R :=
  List.zipWithAll (fun x y => x.getD 0 + y.getD 0) a b

private def subL {R : Type*} [Ring R] (a b : List R) : List R :=
  List.zipWithAll (fun x y => x.getD 0 - y.getD 0) a b

private def mulL {R : Type*} [Ring R] : List R → List R → List R
  | [], _ => []
  | a :: l, b => addL (b.map (a * ·)) (0 :: mulL l b)

private lemma addP {R : Type*} [Ring R] (a b : List R) :
    ofCoeffList (addL a b) = ofCoeffList a + ofCoeffList b :=
  ofCoeffList_zipWithAll_add ..

private lemma subP {R : Type*} [Ring R] (a b : List R) :
    ofCoeffList (subL a b) = ofCoeffList a - ofCoeffList b :=
  ofCoeffList_zipWithAll_sub ..

private lemma mulP {R : Type*} [CommRing R] (a b : List R) :
    ofCoeffList (mulL a b) = ofCoeffList a * ofCoeffList b := by
  induction a with
  | nil => simp [mulL]
  | cons a l ih =>
    rw [mulL, addP, ofCoeffList_map_mul, ofCoeffList_zero_cons, ih, ofCoeffList_cons]
    ring

private def derL {R : Type*} [Ring R] : List R → List R
  | [] => []
  | _ :: l => addL l (0 :: derL l)

private lemma derP {R : Type*} [CommRing R] (a : List R) :
    ofCoeffList (derL a) = (ofCoeffList a).derivative := by
  induction a with
  | nil => simp [derL]
  | cons a l ih =>
    rw [derL, addP, ofCoeffList_zero_cons, ih, ofCoeffList_cons, derivative_add,
      derivative_mul]
    simp

private def normal {R : Type*} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | a :: l =>
    let v := normal l
    if a = 0 ∧ v = [] then [] else a :: v

private lemma normP {R : Type*} [Semiring R] [DecidableEq R] (a : List R) :
    ofCoeffList (normal a) = ofCoeffList a := by
  induction a with
  | nil => rfl
  | cons a l
    ih =>
    change
      ofCoeffList (if a = 0 ∧ normal l = [] then [] else a :: normal l) =
        ofCoeffList (a :: l)
    split_ifs with h
    · rw [ofCoeffList_cons, ← ih, h.1, h.2]; simp
    · rw [ofCoeffList_cons, ih, ofCoeffList_cons]

private lemma same {R : Type*} [Semiring R] [DecidableEq R] {a b : List R}
    (h : normal a = normal b) : ofCoeffList a = ofCoeffList b := by
  rw [← normP a, ← normP b, h]

private def linRem {R : Type*} [Ring R] (x : R) : List R → R
  | [] => 0
  | a :: l => a + x * linRem x l

private lemma value {R : Type*} [CommRing R] (x : R) (l : List R) :
    (ofCoeffList l).eval x = linRem x l := by
  induction l with
  | nil => simp [linRem]
  | cons a l ih => simp [ofCoeffList_cons, linRem, ih]

private def quadRem {R : Type*} [Ring R] (a b : R) : List R → R × R
  | [] => (0, 0)
  | c :: l =>
    let w := quadRem a b l
    (c - b * w.2, w.1 - a * w.2)

private lemma divideQ {R : Type*} [CommRing R] (a b : R) (l : List R) :
    ∃ s : R[X],
      ofCoeffList l =
        (X ^ 2 + C a * X + C b) * s + C (quadRem a b l).1 + X * C (quadRem a b l).2 := by
  induction l with
  | nil => exact ⟨0, by simp [quadRem]⟩
  | cons c l ih =>
    obtain ⟨v, hv⟩ := ih; refine ⟨X * v + C (quadRem a b l).2, ?_⟩
    rw [ofCoeffList_cons, hv]; simp only [quadRem, map_sub, map_mul]; ring

private def regular {R : Type*} [Field R] (l : List R) (d : ℕ) : Prop :=
  l.length = d + 1 ∧
    l.getD d 0 = 1 ∧
      0 < d ∧
        d ≤ 4 ∧
          (d < 2 ∨ ∀ z : R, linRem z l ≠ 0) ∧ (d < 4 ∨ ∀ a b : R, quadRem a b l ≠ (0, 0))

private lemma irred {R : Type*} [Field R] (l : List R) (d : ℕ) (h : regular l d) :
    Irreducible (ofCoeffList l) ∧ (ofCoeffList l).natDegree = d ∧ (ofCoeffList l).Monic := by
  obtain ⟨hlen, hle, hpos, hmax, hlin, hquad⟩ := h
  have hb : (ofCoeffList l).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr
      (fun n hn => by
        rw [coeff_ofCoeffList]
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show l.length ≤ n by omega), Option.getD_none])
  have hc : (ofCoeffList l).coeff d = 1 := by rw [coeff_ofCoeffList, hle]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hb (hc.trans_ne one_ne_zero)
  have hm := monic_of_natDegree_le_of_coeff_eq_one d hb hc
  refine ⟨?_, hd, hm⟩
  apply
    (hm.irreducible_iff_lt_natDegree_lt
        (fun e => by rw [e, natDegree_one] at hd; omega)).mpr
  intro q mq dq dvd; rw [hd, mem_Ioc] at dq
  rcases show q.natDegree = 1 ∨ q.natDegree = 2 by omega with q1 | q2
  · have eq := mq.eq_X_add_C q1; obtain ⟨s, hs⟩ := dvd
    have eh := congrArg (eval (-(q.coeff 0))) hs
    have hz : q.eval (-q.coeff 0) = 0 := by
      have ee := congrArg (eval (-q.coeff 0)) eq
      simpa only [eval_add, eval_X, eval_C, neg_add_cancel] using ee
    have hh : linRem (-(q.coeff 0)) l = 0 := by
      simpa only [value, eval_mul, hz, zero_mul] using eh
    exact (hlin.resolve_left (by omega)) _ hh
  · have eq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simpa [q2] using mq.coeff_natDegree
      | n + 3 =>
        rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
        simp [coeff_X_pow]
    let a := q.coeff 1; let b := q.coeff 0; let w := quadRem a b l
    obtain ⟨v, hv⟩ := divideQ a b l
    change ofCoeffList l = (X ^ 2 + C a * X + C b) * v + C w.1 + X * C w.2 at hv
    rw [← eq] at hv
    have rd : q ∣ C w.1 + X * C w.2 := by
      obtain ⟨s, hs⟩ := dvd; refine ⟨s - v, ?_⟩
      linear_combination hs - hv
    have low : (C w.1 + X * C w.2).natDegree ≤ 1 := by compute_degree
    have zero : C w.1 + X * C w.2 = 0 := by
      by_contra ne
      have := natDegree_le_of_dvd rd ne; omega
    have z0 := congrArg (fun f : R[X] => f.coeff 0) zero
    have z1 := congrArg (fun f : R[X] => f.coeff 1) zero
    apply (hquad.resolve_left (by omega)) a b
    exact Prod.ext (by simpa using z0) (by simpa using z1)

private abbrev T :=
  Fin 6

private def prime : T → ℕ :=
  ![5, 7, 11, 13, 17, 19]

private instance instAperyPrime (t : T) : Fact (prime t).Prime :=
  ⟨(by decide +kernel : ∀ t : T, (prime t).Prime) t⟩

private abbrev K (t : T) :=
  ZMod (prime t)

private abbrev J :=
  Fin 2

private def unpack (t : T) (a : ℕ) : List (K t) :=
  (List.range (if a = 0 then 0 else a.log2 / 5 + 1)).map fun i =>
    ((a >>> (5 * i)) % 32 : ℕ)

private def pL (t : T) : List (K t) :=
  [0, -1, 11, 1]

private def linL (t : T) : List (K t) :=
  [3, 1]

private noncomputable def P (t : T) : (K t)[X] :=
  X ^ 3 + 11 * X ^ 2 - X

private lemma liftP (t : T) : ofCoeffList (pL t) = P t := by
  simp [pL, P, ofCoeffList_cons, Polynomial.C_ofNat]; ring

private lemma liftLin (t : T) : ofCoeffList (linL t) = X + 3 := by
  simp [linL, ofCoeffList_cons, Polynomial.C_ofNat]; ring

private def steps0 : Array (Array ℕ) :=
  #[#[0x1, 0x0, 0x0, 0x1], #[0x0, 0x1, 0x408c60, 0x0],
    #[0x408c60, 0x861, 0x106111000, 0x408c60],
    #[0x2220c20, 0x110c42, 0x11800019000, 0x40000060],
    #[0x40040010060, 0x4408c61, 0xc410808118c00, 0x31880021020],
    #[0x10611104418440, 0x408c6010c84, 0x1000000800001000, 0x4441846111060]]

private def steps1 : Array (Array ℕ) :=
  #[#[0x1, 0x0, 0x0, 0x1], #[0x0, 0x1, 0x600c60, 0x0],
    #[0x600c60, 0x10c1, 0x18c009800, 0x600c60],
    #[0x1421298c0, 0x408802, 0x10042220800, 0x4c421460],
    #[0x21006211080, 0x18a609006, 0x14453040531000, 0x520c6628cc0],
    #[0xc32946601440, 0x1198a528c23, 0x6114a008ca401400, 0x18602886130c80],
    #[0x6184663048431060, 0x41014a028ca1, 0x1041090a2008a109800, 0x4294463000100c40],
    #[0x18a628844314c330080, 0x6308401848028826, 0x119483194633002510800,
      0x441114a30882408060]]

private def steps2 : Array (Array ℕ) :=
  #[#[0x1, 0x0, 0x0, 0x1], #[0x0, 0x1, 0xa40460, 0x0],
    #[0xa40460, 0x2001, 0x280202800, 0xa40460],
    #[0x14e5484c0, 0x41862, 0x131d4532400, 0x52052860],
    #[0x741ce7004e0, 0x146738026, 0x252321d2701c00, 0x919121220c0],
    #[0x10728922280c0, 0xa49ce739942, 0x649d482902942800, 0x18a948904204e0],
    #[0x1090a0528c81a900, 0x1c42298480284a, 0x24e428d070012321c00, 0x9088c730900308c0],
    #[0x2465311283890438480, 0x281410a107108e5, 0xa19d29480040992610800,
      0x2800088220008441100],
    #[0x3224a330d48105480a4c0, 0x2505489080054939442, 0x18e35208a4a1402888630400,
      0x618d4920522190a830080],
    #[0xc92a4c949c0a0248651c80, 0x12144a10c415286008925, 0x23a46130468100e92280809c00,
      0x84200c2429ca509065504c0],
    #[0xa5186818cea1044650c8401060, 0x434294511d2a4986011d41,
      0x18410854918c4009d214946a20400, 0x64892318ce90a1273186820c80],
    #[0x292650942518a21114820c443a100, 0xa32026114a34844331526520aa,
      0x15142a3944129c621a8ca0114242400, 0x4450a429094c949c233a12720c60]]

private def steps3 : Array (Array ℕ) :=
  #[#[0x1, 0x0, 0x0, 0x1], #[0x0, 0x1, 0xc61c60, 0x0],
    #[0xc61c60, 0x2881, 0x308b4b000, 0xc61c60],
    #[0x144b32cc0, 0xb33042, 0x1100c41a400, 0x4e951060],
    #[0x9807500a0, 0x94443106, 0x2d480a96609400, 0xb014e1590c0],
    #[0x2d253a42c118e0, 0x1210464b10b, 0x6318a262ce258800, 0x194c5a08b398a0],
    #[0x9314a4381822ad20, 0x10e35ac814a183, 0x821624c2124461a000, 0x258c6c08067618e0],
    #[0x1d8128d6b2b04c28040, 0x35848258c2c09965, 0x30098b21c652284910400,
      0xc403b0810944a09120],
    #[0x384403a44b3896628c20, 0x18a2604615aca858c09, 0x2124588850a42518c6919800,
      0x852d0c5acc802ccb02040],
    #[0x1c805a569228452042341d00, 0x5128c719d4b0000b08067, 0x9225852b18c095282946a00c00,
      0x25460a504520c22898762820],
    #[0xa29cac281800b0295a968008e0, 0x100341542400232218a0ad6b,
      0x18824084a314aa0912a291221ac00, 0x64312858164088203996c10d00],
    #[0xc75254c124c6514e62a42b388a0, 0x142c07598aa59d056300232406,
      0xb2018b198232198c01d434a0470a000, 0x2ce9510e75a486300a951c86504e0],
    #[0xc500c81a0a04a4cc61d244994552860, 0x4b42004304cc610e542d4060921,
      0x1c4108ce36188001d60499024804c18800, 0x75a8e861c2358ca850d8b294e80b0a0],
    #[0x3166184223904a50c000052c1b00463140, 0xc314ac2290519c2c61d452a92c414ec,
      0x15146a3a404210c4201826000b60cc222400, 0x4475318b325631a800030815040908460]]

private def steps4 : Array (Array ℕ) :=
  #[#[0x1, 0x0, 0x0, 0x1], #[0x0, 0x1, 0x1018860, 0x0],
    #[0x1018860, 0x3981, 0x41802c000, 0x1018860],
    #[0x148739cc0, 0xb4a0a2, 0x1594c562400, 0x46c58860],
    #[0x843c4738820, 0x5c032c66, 0x3c0f0246738400, 0xf82d47140c0],
    #[0x4047412c34080, 0x23a84912927, 0x6109ed33a0108c00, 0x18a2724e94b420],
    #[0xa8402f118805c060, 0x10408046938821, 0x282c19c0f13ca903000, 0xa315282b96f02c80],
    #[0x10070a948228880b020, 0xc608c70196781186, 0x10ac651098d2002d6a400,
      0x5501850f0b0b073860],
    #[0xb385e91144e12db00c0e0, 0x3ce57218d73ca65a608, 0x2d2910069524eb6a80600c00,
      0xb314621a98d3a8a571c20],
    #[0x41275800169d880c1c06a0a0, 0xe42c68034472b5031246d, 0x810d295a60318c8c42c4019000,
      0x20c9201c25b4e5795ac340e0],
    #[0xc6284973907005843ac4431960, 0x3dac7808b30d2433d84624af,
      0x110002942038a501580141032bc00, 0x45108162120184815400d838a0],
    #[0x448518615400d5ad2d6102c59100, 0x231d0d3844b138218286e82c6e,
      0xf0986e0b06d8392e090687058c3c000, 0x3c06409a738ccb3a5678390c28160],
    #[0x45382a0416a0948361943384a412860, 0x254a129073a4104a84d015cc18a01,
      0xd0c3a1ea325a183da8781423a46949c00, 0x3085c67b80b635435c143432030a100],
    #[0x2cc7809ef130ec828c4694456aca480c40, 0xe131ee3c0e952da3430c758a022a40c,
      0x11b12e7b50069ca77a4440a1a1211e842400, 0x5821060772c0d1c18863d6b71c0660460],
    #[0xd3b9404102d6bc28741405a1834b42c08120, 0x14c87288b684ed438057aca46c1a512083,
      0x15608148c4b1a86a04e22a013bd852098641800, 0x529d4b1aca27aa04841eb685ea5342f2ac40],
    #[0xcd62862382074206c5a5c98050750c6c338e0, 0x180cc428ded1c06a4890f4296172d8811888,
      0x35a0ad440855154a7ac5058946339ad709e93a800,
      0xc810960a09425109c76a88883047139c770d20],
    #[0x1053daa6a8c64944b4048880525291ea60d2e38060,
      0x4a515653160e518c27a424119c41298d60ce1,
      0x244109dcb61c1008108241861914b1bcc86940b31000,
      0x9791680298c705cc7284250de6540cd38daf580e0],
    #[0x41e65acb03342d3b58d41d2b0a46a39a017bd0350dc0,
      0x103100c035c72a96b398288194b329871b40c01170,
      0x1514ea71d10491c002c422252769d44039a2720c96a400,
      0x44b3198159204510a44a906821c752c301092e3b860]]

private def steps5 : Array (Array ℕ) :=
  #[#[0x1, 0x0, 0x0, 0x1], #[0x0, 0x1, 0x1229860, 0x0],
    #[0x1229860, 0x4201, 0x4a0e1c800, 0x1229860],
    #[0x1563830c0, 0xb511a2, 0x14b6098a400, 0x42d1b860],
    #[0xc0c96f94a40, 0x1dae115c6, 0x450f4b02734800, 0x112a9c8228c0],
    #[0xa227216d785e0, 0x81b9475c8e5, 0x6615a1219ca2c000, 0x18439462a33640],
    #[0x15a56e848c42b640, 0xce0734c3424c6, 0x3a2d544646882219c00, 0xe0208502090409e0],
    #[0x28e64384b8162f349a0, 0xf7b4e0821050b611, 0x6440651450800c8a04000,
      0x1a313b24c18a0841640],
    #[0xa221ee09d4a5b64e13de0, 0x204f721680aa0438e45, 0x847794c770222795a330400,
      0x22b90d4b5812b810035a0],
    #[0x1c4a6c4a4419ad624212c4c0, 0x67ca43390107324880842, 0x581c478b0cc212092ca1061c00,
      0x15c513a4068c6f04549215e0],
    #[0x77320e79822184ac40d4138e00, 0x45b20346f188c2891eb088d2,
      0x458190523609062ba45915d24c800, 0x11480695c165120095a6510acc0],
    #[0x21a90c6441344d3886b021a884500, 0xc1b0e29104f7a8509346e72ca9,
      0x1202003889e194532841c3439cf3a800, 0x49116120032152818410ad650ae00],
    #[0xe7b18b7192d6b02a7a5876c9ce12180, 0x1162121ce685a53a8269498c93504,
      0x2872245b093092335ad940078008191400, 0xa938a21182e131b063d205394d49100],
    #[0x488d485926ca434b4c031643840625c960, 0xf4b8072197012103681c12a24d30daa,
      0x450e259306a528ab6444c9343200c6804400, 0x121160e2a3ca2d7a030214702a9d254180],
    #[0x11525c843847238d143c1230d27488048a140, 0x8b03204a8b52773e055c02a581ea080b0,
      0x2543605b101c4659a4f4806c58d8412e4913800, 0x9738115822b2a529111423414f7260c92560],
    #[0x1ce4021e700e210088f1ba26918031b07062ce0, 0x471de45b524608ed6c9655b1af31c406c56f,
      0x1023c6e148e6480ee20dcf94a4f5012e2a9d132c00,
      0x412c808c203a0833c71680f0435ed49a0632540],
    #[0x5420c8006019390b49d6d72de1939e42ac861a540,
      0x3d231a8a37912e295708b8a0690282012378250,
      0x10d27920b42891448837aa4b918e07c06594a2b08800,
      0x46112e090a8449e231440195872b987041640c0e0],
    #[0xca2c46b34231818a649c125960a480905b49188500,
      0x10ae254ba034a86221ca6504a03c0ed7c8a7880c9,
      0x103388362c2c6a9669398e4c9526998c8414a136476ac00,
      0x41706c464884a493c8d0b1828ad2d1b8d020c2b51540],
    #[0x1252969415e30819223ccb939a8628423899073d2e23860,
      0x50389af82d447c1a22b9460b06f88dd15c20b614c1,
      0x28410a52c310a66206e129c774622700e4721728819171400,
      0xa885c3221e2299e6725c37292c1499104a491a0aa12500],
    #[0x4a2678ce591dec38a2d8182d709b012da280c912016b19600,
      0x12329315bc2d51db00494c339ac4c81031d2d93d11529b2,
      0x15152a8b62e68250944e5008874bd8521421445702c60c5a400,
      0x44d2418e0b087644461b6462c4c38a0d11c1e27810883860]]

private def steps : T → Array (Array ℕ) :=
  ![steps0, steps1, steps2, steps3, steps4, steps5]

private def hval : T → ℕ :=
  ![0x111061, 0x48501461, 0x5083a00822061, 0x1519232a90321861, 0x1708ca084447860a58861,
    0x6002c1c37481228cb070061]

private def gval : T → ℕ :=
  ![0x12084018821, 0x1, 0x1, 0x1, 0x1, 0x1]

private def quot : T → Fin 4 → ℕ :=
  ![![0x1040, 0x4, 0x109000, 0x460],
    ![0x18a628844314c330080, 0x6308401848028826, 0x119483194633002510800,
      0x441114a30882408060],
    ![0x292650942518a21114820c443a100, 0xa32026114a34844331526520aa,
      0x15142a3944129c621a8ca0114242400, 0x4450a429094c949c233a12720c60],
    ![0x3166184223904a50c000052c1b00463140, 0xc314ac2290519c2c61d452a92c414ec,
      0x15146a3a404210c4201826000b60cc222400, 0x4475318b325631a800030815040908460],
    ![0x41e65acb03342d3b58d41d2b0a46a39a017bd0350dc0,
      0x103100c035c72a96b398288194b329871b40c01170,
      0x1514ea71d10491c002c422252769d44039a2720c96a400,
      0x44b3198159204510a44a906821c752c301092e3b860],
    ![0x4a2678ce591dec38a2d8182d709b012da280c912016b19600,
      0x12329315bc2d51db00494c339ac4c81031d2d93d11529b2,
      0x15152a8b62e68250944e5008874bd8521421445702c60c5a400,
      0x44d2418e0b087644461b6462c4c38a0d11c1e27810883860]]

private def bez : T → Fin 4 → ℕ :=
  ![![0x0, 0x4, 0x0, 0x0],
    ![0x120c62104651842119866284a1, 0x18451840430c04210242942310066, 0xa6298c0, 0x0],
    ![0x2a42528c0051c4111042518c110d0338903080a0,
      0xc6398a8118403a4e9498c0308a321ce84a84a4a4ca, 0x146409294952a, 0x0],
    ![0x56c4b0aa12cc92a8a04006821c04524a522847008845a4a3,
      0xc3a4661042361d8861d24630e66290a2294731000108611a14c, 0x3a0e6314ea52440, 0x0],
    ![0x608621406044e785ce1bd094b844484ea2b86509de6005264b4a5185c060cae,
      0x10515a05bce52904c231905bdaf70d0b5b04059d8a1ade76c20073de07348d519f0,
      0x1b5a3480a73182a101ea, 0x0],
    ![0x3064f495ec0316323c8748d268061018550038a4248ce93d8c89031320638c5a98a1ac,
      0x1a8202218b5247107282586008e54154f4924142d2a59c8d3210e4012b025a06b1d04a512,
      0x18873d0e120c8190d0018c3, 0x0]]

private def facs : T → List ℕ :=
  ![[0x23, 0x23, 0x23, 0x23], [0x401, 0x121061], [0x401, 0x44a, 0x46a, 0x4aa, 0x52a],
    [0x121d21, 0x149c81, 0x152061], [0x1231a1, 0x12ad81, 0x1504e1, 0x1638a1],
    [0x21, 0x24, 0x2b, 0x2c, 0x2d, 0x2e, 0x30, 0x32, 0x401, 0x42a, 0x4ef, 0x60e, 0x622]]

private def atB (t : T) (n : ℕ) (i j : J) : List (K t) :=
  unpack t (((steps t).getD n #[]).getD (2 * i.val + j.val) 0)

private def next (t : T) (n : ℕ) (i j : J) : List (K t) :=
  let M := atB t n
  let p := pL t
  addL
    (subL (mulL p (derL (M i j))) ((mulL (derL p) (M i j)).map (fun z => (n : K t) * z)))
    (if j = 0 then subL [] (mulL (M i 1) (mulL p (linL t))) else M i 0)

private def recOK (t : T) (n : ℕ) : Prop :=
  ∀ i j : J, normal (atB t (n + 1) i j) = normal (next t n i j)

private instance instAperyRecCheck (t : T) (n : ℕ) : Decidable (recOK t n) := by
  unfold recOK; infer_instance

private lemma recur (t : T) : ∀ n : Fin (prime t), recOK t n.val := by
  fin_cases t <;> decide +kernel

private def pr {R : Type*} [CommRing R] : List (List R) → List R
  | [] => [1]
  | f :: l => mulL f (pr l)

private lemma liftPr {R : Type*} [CommRing R] (l : List (List R)) :
    ofCoeffList (pr l) = (l.map ofCoeffList).prod := by
  induction l with
  | nil => simp [pr, ofCoeffList_cons]
  | cons a l h => simp [pr, mulP, h]

private def hlist (t : T) :=
  unpack t (hval t)

private def glist (t : T) :=
  unpack t (gval t)

private def flist (t : T) :=
  (facs t).map (unpack t)

private def nf (t : T) (i j : J) :=
  atB t (prime t) i j

private def qlist (t : T) (i j : J) :=
  unpack t (quot t ⟨2 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩)

private def wlist (t : T) (i j : J) :=
  unpack t (bez t ⟨2 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩)

private def plus4 {R : Type*} [Ring R] (f : J → J → List R) :=
  addL (addL (f 0 0) (f 0 1)) (addL (f 1 0) (f 1 1))

private def counts : T → List ℕ :=
  ![[1, 1, 1, 1], [2, 4], [2, 2, 2, 2, 2], [4, 4, 4], [4, 4, 4, 4],
    [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]]

private def results (t : T) : Prop :=
  let f := nf t
  let h := hlist t
  let p := pL t
  let g := glist t
  (∀ i j : J, atB t 0 i j = if i = j then [1] else []) ∧
    (∀ i j : J, normal (addL (mulL (f i 0) (f 0 j)) (mulL (f i 1) (f 1 j))) = []) ∧
      (∀ i : J, normal (addL (mulL (f i 0) h) (mulL (f i 1) (mulL p (derL h)))) = []) ∧
        normal (addL (derL (mulL p (derL h))) (mulL (linL t) h)) = [] ∧
          (∀ i j : J, normal (f i j) = normal (mulL g (qlist t i j))) ∧
            normal g = normal (plus4 fun i j => mulL (f i j) (wlist t i j)) ∧
              normal h = normal (pr (flist t)) ∧
                h.getD 0 0 = 1 ∧
                  h.getD 1 0 = 3 ∧
                    (∀ n : Fin (prime t),
                        0 < n.val →
                          n.val + 1 < prime t →
                            ((n.val + 1 : ℕ) : K t) ^ 2 * h.getD (n.val + 1) 0 =
                              (11 * (n.val : K t) ^ 2 + 11 * n.val + 3) * h.getD n.val 0 +
                                (n.val : K t) ^ 2 * h.getD (n.val - 1) 0) ∧
                      (flist t).map (fun l => l.length - 1) = counts t ∧
                        (t ≠ 0 → (flist t).Nodup) ∧
                          (t = 0 → flist t = List.replicate 4 [(-2 : K t), 1]) ∧
                            normal g =
                              normal
                                (if t = 0 then pr (List.replicate 8 [(-2 : K t), 1])
                                else [1])

private instance instAperyFinalCheck (t : T) : Decidable (results t) := by
  unfold results
  infer_instance

private lemma checked (t : T) : results t := by fin_cases t <;> decide +kernel

private def fOK (t : T) : Prop :=
  ∀ l ∈ flist t, regular l (l.length - 1)

private instance instAperyFactorCheck (t : T) : Decidable (fOK t) := by
  unfold fOK regular; infer_instance

private lemma factors (t : T) : fOK t := by fin_cases t <;> decide +kernel

private noncomputable def BM (t : T) (n : ℕ) : Matrix J J (K t)[X] := fun i j =>
  ofCoeffList (atB t n i j)

private lemma start (t : T) : BM t 0 = 1 := by
  apply Matrix.ext; intro i j
  change ofCoeffList (atB t 0 i j) = _; rw [(checked t).1 i j]
  split_ifs with h <;> simp [h, ofCoeffList_cons, Matrix.one_apply]

private lemma step (t : T) (n : ℕ) (hn : n < prime t) (i j : J) :
    BM t (n + 1) i j =
      P t * (BM t n i j).derivative - C (n : K t) * (P t).derivative * BM t n i j +
        (if j = 0 then -(BM t n i 1 * (P t * (X + 3))) else BM t n i 0) := by
  have r := same ((recur t ⟨n, hn⟩) i j)
  by_cases e : j = 0 <;>
    simpa only [next, BM, e, ↓reduceIte, addP, subP, mulP, derP, liftP, liftLin,
      ofCoeffList_map_mul, ofCoeffList_nil, zero_sub, mul_assoc] using r

private lemma zeroP {R : Type*} [CommRing R] [DecidableEq R] {l : List R}
    (h : normal l = []) : ofCoeffList l = 0 := by rw [← normP l, h, ofCoeffList_nil]

private lemma divisibility (t : T) (d : (K t)[X]) :
    (∀ i j : J, d ∣ BM t (prime t) i j) ↔ d ∣ ofCoeffList (glist t) := by
  have h := checked t; constructor
  · intro e; have b := same h.2.2.2.2.2.1; rw [b]; unfold plus4; rw [addP, addP, addP]
    simp only [mulP]
    exact
      dvd_add (dvd_add (dvd_mul_of_dvd_left (e 0 0) _) (dvd_mul_of_dvd_left (e 0 1) _))
        (dvd_add (dvd_mul_of_dvd_left (e 1 0) _) (dvd_mul_of_dvd_left (e 1 1) _))
  · intro e i j; have b := same (h.2.2.2.2.1 i j); change d ∣ ofCoeffList (nf t i j)
    rw [b, mulP]; exact dvd_mul_of_dvd_left e _

private lemma distinct (t : T) :
    ∀ l ∈ flist t, ∀ m ∈ flist t, l ≠ m → ∃ i : Fin 5, l.getD i.val 0 ≠ m.getD i.val 0 :=
  by fin_cases t <;> decide +kernel

private lemma separation (t : T) {l m : List (K t)} (hl : l ∈ flist t) (hm : m ∈ flist t)
    (e : ofCoeffList l = ofCoeffList m) : l = m := by
  by_contra ne
  obtain ⟨i, h⟩ := distinct t l hl m hm ne; apply h
  simpa only [coeff_ofCoeffList] using congrArg (fun p : (K t)[X] => p.coeff i.val) e

private lemma gcdP (t : T) : ofCoeffList (glist t) = (if t = 0 then (X - 2) ^ 8 else 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := checked t
  have e := same h; by_cases b : t = 0
  · rw [e, ite_eq_left b, ite_eq_left b, liftPr]
    norm_num [ofCoeffList_cons, Polynomial.C_ofNat]; ring
  · rw [e, ite_eq_right b, ite_eq_right b]; simp [ofCoeffList_cons]

private lemma result (t : T) :
    ∃ B : ℕ → Matrix (Fin 2) (Fin 2) (K t)[X],
      ∃ H : (K t)[X],
        ∃ f : List (K t)[X],
          B 0 = 1 ∧
            (∀ k < (prime t),
                ∀ i j,
                  B (k + 1) i j =
                    (P t) * (B k i j).derivative -
                        C (k : K t) * (P t).derivative * B k i j +
                      (if j = 0 then -(B k i 1 * ((P t) * (X + 3))) else B k i 0)) ∧
              B (prime t) * B (prime t) = 0 ∧
                (∀ d : (K t)[X],
                    (∀ i j, d ∣ B (prime t) i j) ↔
                      d ∣ (if t = 0 then (X - 2) ^ 8 else 1)) ∧
                  ((P t) * H.derivative).derivative + (X + 3) * H = 0 ∧
                    (∀ i,
                        B (prime t) i 0 * H + B (prime t) i 1 * ((P t) * H.derivative) =
                          0) ∧
                      H.coeff 0 = 1 ∧
                        H.coeff 1 = 3 ∧
                          (∀ n < (prime t),
                              0 < n →
                                n + 1 < (prime t) →
                                  ((n + 1 : ℕ) : K t) ^ 2 * H.coeff (n + 1) =
                                    (11 * (n : K t) ^ 2 + 11 * n + 3) * H.coeff n +
                                      (n : K t) ^ 2 * H.coeff (n - 1)) ∧
                            H = f.prod ∧
                              (∀ q ∈ f, Irreducible q ∧ q.Monic) ∧
                                f.map natDegree =
                                    (![[1, 1, 1, 1], [2, 4], [2, 2, 2, 2, 2], [4, 4, 4],
                                          [4, 4, 4, 4],
                                          [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]]
                                        t :
                                      List ℕ) ∧
                                  (t ≠ 0 → f.Nodup) ∧ (t = 0 → H = (X - 2) ^ 4) := by
  let h := hlist t; let f := flist t
  refine
    ⟨BM t, ofCoeffList h, f.map ofCoeffList, start t, step t, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨_, nil, ker, diff, _, _, fac, h0, h1, rec, sz, nd, rep, _⟩ := checked t
  · apply Matrix.ext; intro i j
    simpa only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, BM, nf, addP,
      mulP] using zeroP (nil i j)
  · intro d; simpa only [gcdP] using divisibility t d
  · simpa only [addP, mulP, derP, liftP, liftLin] using zeroP diff
  · intro i; simpa only [addP, mulP, derP, liftP, BM, nf, h] using zeroP (ker i)
  · exact (coeff_ofCoeffList _ _).trans h0
  · exact (coeff_ofCoeffList _ _).trans h1
  · intro n hn hpos hn'; simpa only [coeff_ofCoeffList, h] using rec ⟨n, hn⟩ hpos hn'
  · rw [← liftPr]; exact same fac
  · intro q hq; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
    have r := irred l _ (factors t l hl); exact ⟨r.1, r.2.2⟩
  · rw [List.map_map]; change f.map _ = counts t; rw [← sz]; apply List.map_congr_left
    intro l hl; exact (irred l _ (factors t l hl)).2.1
  · intro ne; exact (nd ne).map_on (fun a ha b hb e => separation t ha hb e)
  · intro tz; have hh := same fac; rw [liftPr, rep tz] at hh
    rw [show ofCoeffList h = ofCoeffList (hlist t) from rfl, hh]
    simp [ofCoeffList_cons, Polynomial.C_ofNat]; ring

/-- **Nilpotent curvature of the Apéry equation at six primes.**
Let $p$ be $5,7,11,13,17$ or $19$ and $P=z^3+11z^2-z$. Consider
$$(P y')'+(z+3)y=0.$$
In the frame $y,Py'$ put $G=P^{-1}\begin{pmatrix}0&1\\-(z+3)P&0\end{pmatrix}$.
Then $B_0=I$, $B_{k+1}=P B_k'-kP'B_k+B_k(PG)$, and $B_p/P^p$ is the
iterated derivative matrix of order $p$. Its numerator $B_p$ is nonzero
and has square zero. At any affine parameter with $P(z)\ne0$ the rank is
one. The monic greatest common divisor of its entries is $(z-2)^8$ at
five and one at the other five primes.

There is a polynomial solution $H_p=\sum_{j=0}^{p-1}a_jz^j$ with $a_0=1$,
$a_1=3$ and
$$(j+1)^2a_{j+1}=(11j^2+11j+3)a_j+j^2a_{j-1}\qquad(1\le j<p-1).$$
The vector with entries $H_p,PH_p'$ is in the kernel of $B_p$. At five,
$H_p=(z-2)^4$. At seven it has one irreducible quadratic and one irreducible
quartic; at eleven, five quadratics; at thirteen, three quartics; and at
seventeen, four quartics. At nineteen the factors are eight linear polynomials
and five quadratics. For $p>5$ these monic factors are distinct.

Source: posed as an exercise in Frits Beukers, [E-functions and G-functions](https://swc-math.github.io/aws/2008/08BeukersNotesDraft.pdf#page=10),
Exercise 2.2.5, p. 10, and §4.4, p. 20. The equation and the question about
the local recurrence are from the lectures. The six curvature matrices, common
divisors and factorizations are derived here. -/
public theorem nilpotent_curvature_of_the_apery_zeta_two_equation_at_six_primes
    (t : Fin 6) :
    let p := (![5, 7, 11, 13, 17, 19] t : ℕ)
    let R := ZMod p
    let P : R[X] := X ^ 3 + 11 * X ^ 2 - X
    ∃ B : ℕ → Matrix (Fin 2) (Fin 2) R[X],
      ∃ H : R[X],
        ∃ f : List R[X],
          B 0 = 1 ∧
            (∀ k < p,
                ∀ i j,
                  B (k + 1) i j =
                    P * (B k i j).derivative - C (k : R) * P.derivative * B k i j +
                      (if j = 0 then -(B k i 1 * (P * (X + 3))) else B k i 0)) ∧
              B p * B p = 0 ∧
                (∀ d : R[X],
                    (∀ i j, d ∣ B p i j) ↔ d ∣ (if t = 0 then (X - 2) ^ 8 else 1)) ∧
                  (P * H.derivative).derivative + (X + 3) * H = 0 ∧
                    (∀ i, B p i 0 * H + B p i 1 * (P * H.derivative) = 0) ∧
                      H.coeff 0 = 1 ∧
                        H.coeff 1 = 3 ∧
                          (∀ n < p,
                              0 < n →
                                n + 1 < p →
                                  ((n + 1 : ℕ) : R) ^ 2 * H.coeff (n + 1) =
                                    (11 * (n : R) ^ 2 + 11 * n + 3) * H.coeff n +
                                      (n : R) ^ 2 * H.coeff (n - 1)) ∧
                            H = f.prod ∧
                              (∀ q ∈ f, Irreducible q ∧ q.Monic) ∧
                                f.map natDegree =
                                    (![[1, 1, 1, 1], [2, 4], [2, 2, 2, 2, 2], [4, 4, 4],
                                          [4, 4, 4, 4],
                                          [1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]]
                                        t :
                                      List ℕ) ∧
                                  (t ≠ 0 → f.Nodup) ∧ (t = 0 → H = (X - 2) ^ 4) :=
  result t


end AperyCurvatureFibers
