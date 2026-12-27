/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Exact discrepancy extrema for four primorial reduced-residue systems -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def w : Fin 4 → ℕ :=
  ![30, 210, 2310, 30030]

private def count (w t : ℕ) : ℕ :=
  ((range t).filter (fun j ↦ Nat.gcd (j + 1) w = 1)).card

private def err (w t : ℕ) : ℤ :=
  (w : ℤ) * (count w t : ℤ) - (w.totient : ℤ) * t

private def mx : Fin 4 → ℤ :=
  ![28, 318, 5820, 106530]

private def mn : Fin 4 → ℤ :=
  ![-20, -270, -5340, -100770]

private def high : Fin 4 → ℕ :=
  ![19, 199, 113, 11029]

private def low : Fin 4 → ℕ :=
  ![10, 10, 2196, 19000]

private def phi : Fin 4 → ℕ :=
  ![8, 48, 480, 5760]

private def blocksN : Fin 4 → ℕ :=
  ![1, 7, 77, 1001]

private abbrev S :=
  ℕ × ℕ × ℕ

private def value (i : Fin 4) (t c : ℕ) : ℤ :=
  (w i : ℤ) * c - (phi i : ℤ) * t

private def st (i : Fin 4) (t : ℕ) : S :=
  (count (w i) t, ((range t).filter (fun n ↦ err (w i) n = 0)).card,
    ((range t).filter (fun n ↦ 0 < err (w i) n)).card)

private def step (i : Fin 4) (t : ℕ) (s : S) : S :=
  (s.1 + (if Nat.gcd (t + 1) (w i) = 1 then 1 else 0),
    s.2.1 + (if value i t s.1 = 0 then 1 else 0),
    s.2.2 + (if 0 < value i t s.1 then 1 else 0))

private def walk (i : Fin 4) (t : ℕ) (s : S) : ℕ → S
  | 0 => s
  | d + 1 => step i (t + d) (walk i t s d)

private theorem totient (i : Fin 4) : (w i).totient = phi i := by
  fin_cases i <;> decide +kernel

private theorem sizeW (i : Fin 4) : w i = 30 * blocksN i :=
  (by decide +kernel : ∀ i : Fin 4, w i = 30 * blocksN i) i

private theorem eval (i : Fin 4) (t : ℕ) : err (w i) t = value i t (st i t).1 := by
  simp [err, value, st, totient]

private theorem next (i : Fin 4) (t : ℕ) : st i (t + 1) = step i t (st i t) := by
  simp only [st, step, count, Finset.card_filter, Finset.sum_range_succ, value, err, totient,
    eq_self]

private theorem walked (i : Fin 4) (t d : ℕ) : walk i t (st i t) d = st i (t + d) := by
  induction d with
  | zero => simp [walk]
  | succ d ih => rw [walk, ih, ← next]; rfl

private def bank0G0 : Array ℕ :=
  #[0, 77309542408]

private def bank0 (n : ℕ) : ℕ :=
  let bank : Fin 1 → Array ℕ := ![bank0G0];
  (bank (Fin.ofNat 1 (n / 24)))[n % 24]!

private def bank1G0 : Array ℕ :=
  #[0, 60129607687, 167503855630, 283468038165, 352187580443, 377957449762, 416612220969,
    506806534192]

private def bank1 (n : ℕ) : ℕ :=
  let bank : Fin 1 → Array ℕ := ![bank1G0];
  (bank (Fin.ofNat 1 (n / 24)))[n % 24]!

private def bank2G0 : Array ℕ :=
  #[0, 30064836614, 128849084429, 257698103316, 386547122202, 481036402719, 562640846886,
    665720061995, 695784898610, 785979211832, 897648361535, 992137707588, 1000727642186,
    1022202544209, 1108101890135, 1172526399582, 1232656007267, 1275605680234, 1292785549423,
    1297080516726, 1309965418620, 1374389993603, 1434519535753, 1477469208719]

private def bank2G1 : Array ℕ :=
  #[1563368620182, 1619203195035, 1636383129762, 1636383129767, 1657857966254, 1696512671924,
    1748052279483, 1803886919873, 1855426527431, 1876901363917, 1906966134996, 2027225219291,
    2143189401825, 2272038420712, 2388002537709, 2456722079987, 2478196916472, 2478196916479,
    2499671818501, 2521146654988, 2632815804691, 2753074888985, 2847564169503, 2937758548261]

private def bank2G2 : Array ℕ :=
  #[3036542796076, 3139622011186, 3255586128185, 3384435147070, 3504694296901, 3599183577418,
    3663608152401, 3770982334807, 3865471615325, 3942781092196, 4067335143786, 4196184162673,
    4320738214262, 4423817429373, 4509716840834, 4595616186761, 4651450761615, 4767414944150,
    4891968995740, 4943508668833, 4977868407208, 5046587883950, 5153962131893, 5192616837562]

private def bank2G3 : Array ℕ :=
  #[5257041412545, 5312875987398, 5317170954700, 5317170954707, 5364415594970, 5476084744672]

private def bank2 (n : ℕ) : ℕ :=
  let bank : Fin 4 → Array ℕ := ![bank2G0, bank2G1, bank2G2, bank2G3];
  (bank (Fin.ofNat 4 (n / 24)))[n % 24]!

private def bank3G0 : Array ℕ :=
  #[0, 21474902021, 98784313356, 227633332243, 356482351129, 485331370014, 614180388900,
    743029407785, 846108622895, 949187838004, 1078036856890, 1172526137407, 1211180843077,
    1284195287115, 1370094633040, 1430224175191, 1520418488412, 1559073194082, 1576253063270,
    1576253063276, 1576253063282, 1584842997880, 1584842997886, 1602022867075]

private def bank3G1 : Array ℕ :=
  #[1623497703562, 1657857441935, 1662152409237, 1662152409241, 1662152409248, 1683627245734,
    1683627245740, 1700807114929, 1700807114934, 1700807114940, 1700807114947, 1726576918729,
    1748051755214, 1791001428181, 1825361166554, 1825361166559, 1825361166564, 1825361166571,
    1838246068465, 1838246068471, 1915555479805, 1954210185474, 1984274956552, 1988569923853]

private def bank3G2 : Array ℕ :=
  #[1988569923859, 1992864891160, 1992864891167, 2001454825764, 2010044760363, 2022929662256,
    2052994433335, 2173253517629, 2224793125186, 2284922667336, 2392296849742, 2521145868629,
    2645699920217, 2675764691295, 2723009331556, 2800318742891, 2899102990705, 3027952009591,
    3135326191996, 3178275930497, 3255585341832, 3307124949389, 3423089066388, 3496103510424]

private def bank3G3 : Array ℕ :=
  #[3590592790943, 3650722333091, 3650722333096, 3650722333102, 3655017300405, 3740916646331,
    3758096515520, 3762391482822, 3852585796045, 3959959978451, 4058744226264, 4174708343262,
    4260607689186, 4273492591081, 4303557362158, 4303557362164, 4307852329465, 4307852329471,
    4333622133254, 4449586250252, 4539780563474, 4629974876695, 4741644026398, 4840428274211]

private def bank3G4 : Array ℕ :=
  #[4964982325801, 5042291737134, 5153960886837, 5261335069242, 5295694807615, 5394479120965,
    5420248924746, 5454608663121, 5463198597717, 5463198597723, 5480378466913, 5536213041768,
    5549097943661, 5583457682034, 5583457682040, 5617817420415, 5738076504709, 5854040621707,
    5982889640593, 6098853757590, 6184753103516, 6236292711072, 6236292711078, 6244882645676]

private def bank3G5 : Array ℕ :=
  #[6292127285939, 6390911533753, 6502580683454, 6545530356419, 6554120291017, 6622839767760,
    6687264277205, 6777458590427, 6871947870944, 6966437151463, 7022271726315, 7048041530098,
    7164005647096, 7292854665982, 7370164142852, 7486128259849, 7602092376847, 7696581657364,
    7735236363034, 7773891068703, 7838315578149, 7846905512747, 7949984727858, 8078833746744]

private def bank3G6 : Array ℕ :=
  #[8156143158076, 8229157602115, 8358006621001, 8473970737999, 8568460018516, 8697309037403,
    8826158056288, 8924942304101, 8985071846251, 9113920865137, 9242769884023, 9350144066429,
    9478993085315, 9607842104201, 9736691123087, 9865540141972, 9981504258970, 10110353277855,
    10230612362149, 10359461381035, 10488310399921, 10591389615029, 10612864451514,
    10630044386241]

private def bank3G7 : Array ℕ :=
  #[10746008503239, 10844792751053, 10883447456721, 10909217260504, 10939282031581,
    10939282031587, 10952166933480, 10973641769966, 10973641769972, 10977936737274,
    10995116606464, 11016591442949, 11046656214028, 11072426017809, 11141145494551,
    11166915298332, 11214159938595, 11325829088297, 11424613336111, 11536282485812,
    11617886864442, 11746735883329, 11871289934918, 11991549019212]

private def bank3G8 : Array ℕ :=
  #[12094628234320, 12128987972694, 12141872874587, 12141872874593, 12150462809191,
    12184822547566, 12313671566453, 12442520585338, 12558484702335, 12627204244612,
    12691628754059, 12760348230800, 12846247576727, 12975096595612, 13103945614499,
    13232794633384, 13361643652270, 13477607769267, 13602161820857, 13722420905152,
    13851269924037, 13980118942923, 14100378027215, 14190572340438]

private def bank3G9 : Array ℕ :=
  #[14297946522843, 14388140836065, 14469745214694, 14568529462509, 14697378481395,
    14783277827319, 14843407369470, 14972256388356, 15101105407243, 15229954426128,
    15358803445014, 15483357496602, 15547782006048, 15625091417382, 15702400828716,
    15826954880305, 15861314618679, 15985868670270, 16114717689157, 16243566708042,
    16372415726927, 16501264745814, 16630113764698, 16746077881696]

private def bank3G10 : Array ℕ :=
  #[16874926900582, 17003775919469, 17132624938353, 17171279644022, 17257178989948,
    17364553172354, 17471927354761, 17575006569869, 17630841144723, 17652315981208,
    17699560621471, 17721035457956, 17824114673067, 17952963691953, 18081812710839,
    18210661729725, 18330920814017, 18438294996423, 18455474865612, 18549964146131,
    18670223230424, 18756122576350, 18859201791460, 18957986039274]

private def bank3G11 : Array ℕ :=
  #[19018115581423, 19104014927349, 19219979044347, 19327353292289, 19456202311175,
    19494857016843, 19524921787921, 19529216755222, 19537806689821, 19593641264674,
    19593641264680, 19675245643311, 19804094662197, 19920058779195, 20040317863488,
    20164871915078, 20267951130188, 20375325312594, 20504174331479, 20633023350365,
    20718922696290, 20822001911401, 20937966028398, 21010980472435]

private def bank3G12 : Array ℕ :=
  #[21079699949178, 21208548968064, 21333103019654, 21461952038539, 21590801057425,
    21698175239830, 21801254454940, 21878563866274, 22007412885160, 22136261904046,
    22247931053747, 22363895170745, 22424024712894, 22527103993541, 22608708372170,
    22686017783504, 22776212096724, 22776212096729, 22776212096736, 22819161769703,
    22909356082924, 22935125886705, 22982370526968, 23111219545855]

private def bank3G13 : Array ℕ :=
  #[23240068564740, 23317377976073, 23420457191184, 23549306210069, 23613730719515,
    23725399869216, 23815594182438, 23880018691883, 23892903593777, 23918673397559,
    24013162678076, 24047522416451, 24111946925896, 24215026141007, 24257975813971,
    24296630519642, 24399709734752, 24507083917158, 24618753066859, 24721832281969,
    24850681300856, 24979530319740, 25018185090946, 25035364960134]

private def bank3G14 : Array ℕ :=
  #[25056839796621, 25125559273363, 25211458619289, 25310242867103, 25400437180325,
    25529286199211, 25628070447025, 25756919465912, 25885768484797, 26014617503684,
    26143466522568, 26237955803085, 26315265214418, 26388279658457, 26517128677343,
    26645977696229, 26774826715115, 26903675734001, 27032524752887, 27161373771772,
    27290222790658, 27419071809543, 27543625861134, 27672474880018]

private def bank3G15 : Array ℕ :=
  #[27766964160536, 27844273571869, 27938762852388, 28067611871274, 28192165922863,
    28290950170677, 28419799189563, 28548648208450, 28677497227335, 28806346246221,
    28935195265105, 29051159382104, 29137058728029, 29253022845027, 29381871863912,
    29403346700397, 29442001406068, 29566555457658, 29695404476544, 29772713887877,
    29897267939468, 30004642121872, 30043296827541, 30043296827547]

private def bank3G16 : Array ℕ :=
  #[30077656565922, 30176440813735, 30202210617517, 30313879767219, 30438433818810,
    30567282837696, 30674657020100, 30730491594954, 30816390940879, 30867930548438,
    30923765123291, 31022549371105, 31082678913254, 31086973880556, 31164283291891,
    31275952441592, 31370441722110, 31426276362499, 31525060610314, 31568010283278,
    31602370021653, 31701154269467, 31830003288354, 31954557339943]

private def bank3G17 : Array ℕ :=
  #[32074816424236, 32199370475826, 32293859756343, 32336809429309, 32341104396609,
    32358284265799, 32362579233101, 32396938971476, 32487133284698, 32538672892255,
    32573032630629, 32658931976556, 32783486028146, 32908040079735, 33036889098622,
    33165738117507, 33273112299912, 33341831776653, 33401961318803, 33479270730137,
    33565170076064, 33694019094950, 33818573146539, 33925947328945]

private def bank3G18 : Array ℕ :=
  #[34054796347831, 34179350399421, 34308199418307, 34437048437193, 34565897456078,
    34694746474964, 34784940788184, 34875135101406, 34952444512740, 35064113662442,
    35175782812144, 35270272092661, 35381941242364, 35506495293953, 35575214770695,
    35652524182027, 35678293985809, 35678293985815, 35691178887709, 35708358756898,
    35708358756903, 35708358756910, 35712653724212, 35789963135546]

private def bank3G19 : Array ℕ :=
  #[35789963135550, 35789963135557, 35794258102858, 35798553070160, 35802848037462,
    35802848037468, 35854387645026, 35867272546920, 35918812154478, 36043366206068,
    36129265551994, 36189395094143, 36240934767237, 36275294505609, 36275294505616,
    36313949211286, 36339719015068, 36369783786144, 36369783786149, 36369783786156,
    36369783786161, 36369783786168, 36369783786172, 36369783786179]

private def bank3G20 : Array ℕ :=
  #[36369783786184, 36369783786190, 36369783786196, 36399848557275, 36447093197537,
    36447093197542, 36481452935916, 36481452935920, 36481452935927, 36481452935932,
    36481452935938, 36485747903240, 36515812674319, 36593122085653, 36648956660506,
    36674726464288, 36756330842919, 36885179861806, 37014028880691, 37142877899577,
    37254547049277, 37318971624259, 37344741428039, 37344741428045]

private def bank3G21 : Array ℕ :=
  #[37344741428050, 37344741428057, 37404870970208, 37525130054502, 37619619335019,
    37692633779057, 37808597896056, 37937446914942, 38066295933828, 38195144952713,
    38323993971600, 38452842990484, 38560217172890, 38689066191775, 38792145406885,
    38899519589292, 39028368608178, 39157217627064, 39286066645949, 39414915664836,
    39543764683720, 39672613702607, 39801462721492, 39930311740379]

private def bank3G22 : Array ℕ :=
  #[40059160759264, 40166534941668, 40286794025962, 40398463175664, 40527312194551,
    40634686376955, 40729175723009, 40819370036230, 40870909643788, 40888089512978,
    40982578793496, 41107132845086, 41197327158308, 41326176177194, 41455025196080,
    41583874214966, 41712723233851, 41841572252738, 41970421271622, 42043435715660,
    42172284734546, 42301133753433, 42429982772318, 42550241856611]

private def bank3G23 : Array ℕ :=
  #[42679090875497, 42807939894383, 42919609044085, 42988328520825, 43074227866751,
    43082817801348, 43108587605131, 43155832245392, 43194486951062, 43233141656732,
    43306156100770, 43366285642920, 43426415185068, 43426415185074, 43426415185079,
    43426415185085, 43426415185091, 43443595054281, 43443595054287, 43473659825365,
    43486544727258, 43486544727264, 43538084334823, 43611098778861]

private def bank3G24 : Array ℕ :=
  #[43696998124787, 43774307536120, 43808667274493, 43808667274498, 43808667274505,
    43817257209102, 43830142110996, 43885976685851, 44001940802849, 44096430083366,
    44156559625516, 44268228775219, 44397077794105, 44513041911103, 44641890929987,
    44744970145097, 44796509752654, 44813689621844, 44826574523737, 44835164458334,
    44835164458341, 44886704065899, 44989783281010, 45092862496118]

private def bank3G25 : Array ℕ :=
  #[45140107136381, 45221711580546, 45268956220808, 45294726024589, 45363445501332,
    45492294520218, 45578193866143, 45621143539109, 45719927786922, 45814417067441,
    45874546609590, 45964740922812, 45999100661184, 45999100661190, 46016280530381,
    46042050334163, 46158014451161, 46196669156830, 46299748371941, 46428597390827,
    46531676605936, 46574626278900, 46587511180795, 46651935690240]

private def bank3G26 : Array ℕ :=
  #[46651935690246, 46673410526732, 46776489741843, 46892453858840, 46896748826141,
    46922518629923, 46978353204776, 46999828041263, 47004123008563, 47004123008569,
    47004123008574, 47004123008581, 47004123008587, 47051367648849, 47059957583446,
    47059957583452, 47107202223715, 47180216667752, 47236051242606, 47236051242610,
    47244641177209, 47248936144510, 47248936144516, 47248936144521]

private def bank3G27 : Array ℕ :=
  #[47248936144527, 47248936144533, 47248936144539, 47253231111841, 47253231111847,
    47330540523182, 47403554967219, 47446504640184, 47446504640188, 47446504640195,
    47446504640200, 47446504640207, 47489454313173, 47493749280475, 47540993920737,
    47596828495591, 47656958037741, 47734267449075, 47850231566074, 47970490650366,
    48069274963716, 48077864898312, 48077864898319, 48129404505877]

private def bank3G28 : Array ℕ :=
  #[48155174309658, 48185239080736, 48228188753702, 48331267968813, 48430052216625,
    48468706922296, 48550311300925, 48653390516036, 48700635156297, 48816599273295,
    48941153324885, 49027052670810, 49082887245664, 49108657049445, 49185966460779,
    49185966460784, 49224621166455, 49297635610492, 49297635610497, 49306225545096,
    49400714825615, 49516678942612, 49568218550169, 49667002797984]

private def bank3G29 : Array ℕ :=
  #[49795851816871, 49924700835756, 49980535410608, 50053549854646, 50113679396795,
    50143744233410, 50221053644743, 50251118415821, 50281183186898, 50281183186904,
    50281183186910, 50349902663652, 50397147303914, 50427212074991, 50431507042293,
    50435802009594, 50448686911488, 50448686911494, 50525996322829, 50599010766866,
    50620485603351, 50659140309022, 50723564818467, 50727859785769]

private def bank3G30 : Array ℕ :=
  #[50732154753070, 50762219524148, 50796579262522, 50818054099008, 50830939000901,
    50852413837387, 50856708804689, 50921133314136, 51049982333022, 51140176646243,
    51269025665130, 51397874684015, 51505248866421, 51608328081529, 51608328081535,
    51646982852741, 51672752656523, 51732882198673, 51827371479190, 51870321152156,
    51917565792418, 51981990301864, 51999170171053, 52050709778612]

private def bank3G31 : Array ℕ :=
  #[52170968862905, 52205328601279, 52222508470467, 52222508470473, 52222508470479,
    52226803437781, 52261163176156, 52381422260449, 52480206508264, 52596170625261,
    52694954873075, 52725019644151, 52759379382526, 52793739120900, 52853868663050,
    52952652910863, 52952652910867, 52952652910874, 52952652910880, 52978422714662,
    52978422714666, 52978422714673, 52978422714678, 52978422714683]

private def bank3G32 : Array ℕ :=
  #[52978422714690, 52995602583881, 53102976766287, 53111566700884, 53180286177626,
    53253300621664, 53322020098406, 53330610033002, 53330610033008, 53334905000309,
    53334905000316, 53343494934914, 53433689248137, 53498113757581, 53498113757587,
    53536768463258, 53605487939999, 53661322514853, 53691387285930, 53747221860785,
    53760106762677, 53760106762683, 53760106762688, 53772991664583]

private def bank3G33 : Array ℕ :=
  #[53785876566477, 53811646370258, 53811646370264, 53811646370269, 53811646370276,
    53811646370281, 53863185977840, 53949085323765, 54034984669692, 54103704211969,
    54125179048454, 54125179048459, 54125179048466, 54228258263577, 54352812315167,
    54481661334053, 54606215385642, 54709294600752, 54747949306420, 54760834208314,
    54778014077503, 54782309044806, 54851028521548, 54876798325329]

private def bank3G34 : Array ℕ :=
  #[54919747998295, 54954107736669, 55048597017188, 55164561134185, 55246165512815,
    55357834662516, 55465208844923, 55585467929216, 55710021980806, 55838870999692,
    55967720018578, 56083684135576, 56208238187165, 56337087206051, 56448756355752,
    56564720472751, 56672094655155, 56723634262713, 56753699033791, 56869663216326,
    56989922300619, 57032871973583, 57032871973589, 57032871973595]

private def bank3G35 : Array ℕ :=
  #[57045756875489, 57045756875494, 57071526679276, 57071526679281, 57071526679287,
    57071526679293, 57071526679299, 57101591450377, 57101591450383, 57105886417685,
    57191785763611, 57234735436576, 57234735436581, 57234735436588, 57286275044145,
    57307749880631, 57312044847933, 57393649226564, 57462368703304, 57462368703310,
    57496728441685, 57621282493275, 57698591904609, 57801671119718]

private def bank3G36 : Array ℕ :=
  #[57913340269420, 57964879876977, 57994944648055, 58012124517244, 58067959157634,
    58076549092232, 58110908830606, 58222577980309, 58317067260825, 58372901835680,
    58428736410533, 58475981050795, 58557585429424, 58634894840759, 58763743859645,
    58862528107458, 58888297911239, 58935542551501, 59030031832020, 59154585883610,
    59283434902496, 59373629215716, 59425168823274, 59450938627055]

private def bank3G37 : Array ℕ :=
  #[59450938627061, 59476708430843, 59498183267329, 59601262482440, 59730111501326,
    59837485683731, 59962039735320, 60047939081247, 60168198165541, 60297047184427,
    60421601236015, 60524680451126, 60640644568123, 60683594306625, 60786673521734,
    60825328227403, 60851098031186, 60919817507927, 60928407442525, 60967062148194,
    60992831951977, 61048666526830, 61108796068980, 61134565872762]

private def bank3G38 : Array ℕ :=
  #[61246235022465, 61375084041351, 61503933060236, 61632782079122, 61740156261527,
    61864710313118, 61920544887970, 61954904626344, 62002149266605, 62032214037683,
    62092343579834, 62221192598720, 62337156715717, 62397286257867, 62526135276754,
    62654984295640, 62783833314525, 62869732660449, 62921272268008, 62994286712044,
    63015761548531, 63118840763640, 63191855207679, 63286344553732]

private def bank3G39 : Array ℕ :=
  #[63316409324809, 63316409324815, 63363653965077, 63432373441820, 63526862722337,
    63642826839335, 63651416773931, 63655711741234, 63698661414200, 63780265792830,
    63879050040643, 63904819844425, 64012194026832, 64136748078421, 64265597097308,
    64394446116193, 64523295135080, 64652144153965, 64780993172851, 64909842191736,
    65017216374142, 65120295589251, 65189015065993, 65317864084879]

private def bank3G40 : Array ℕ :=
  #[65438123169173, 65566972188060, 65695821206945, 65824670225830, 65932044408235,
    66030828656050, 66151087740343, 66267051857341, 66395900876228, 66524749895114,
    66653598913999, 66778152965588, 66907001984474, 67022966101472, 67151815120359,
    67280664139243, 67409513158129, 67516887340534, 67641441392125, 67765995443714,
    67894844462600, 68019398514190, 68148247533076, 68277096551962]

private def bank3G41 : Array ℕ :=
  #[68397355636254, 68500434851364, 68556269426217, 68637873804848, 68693708379701,
    68771017791035, 68882686940737, 68934226548294, 68938521515596, 68981471188561,
    69015830926935, 69015830926940, 69015830926946, 69015830926951, 69015830926957,
    69015830926964, 69088845371003, 69200514520704]

private def bank3 (n : ℕ) : ℕ :=
  let bank : Fin 42 → Array ℕ :=
    ![bank3G0, bank3G1, bank3G2, bank3G3, bank3G4, bank3G5, bank3G6, bank3G7, bank3G8,
      bank3G9, bank3G10, bank3G11, bank3G12, bank3G13, bank3G14, bank3G15, bank3G16, bank3G17,
      bank3G18, bank3G19, bank3G20, bank3G21, bank3G22, bank3G23, bank3G24, bank3G25,
      bank3G26, bank3G27, bank3G28, bank3G29, bank3G30, bank3G31, bank3G32, bank3G33,
      bank3G34, bank3G35, bank3G36, bank3G37, bank3G38, bank3G39, bank3G40, bank3G41];
  (bank (Fin.ofNat 42 (n / 24)))[n % 24]!

private def bank (i : Fin 4) (g : ℕ) : S :=
  let a := (![bank0, bank1, bank2, bank3] i) g;
  (a % 65536, (a >>> 16) % 65536, a >>> 32)

private def naturalS (i : Fin 4) (t : ℕ) : S :=
  walk i (30 * (t / 30)) (bank i (t / 30)) (t % 30)

private def probe (i : Fin 4) (t : ℕ) :=
  value i t (naturalS i t).1

private def ok (i : Fin 4) (g : ℕ) : Prop :=
  walk i (30 * g) (bank i g) 30 = bank i (g + 1) ∧
    ∀ r : Fin 30,
      let t := 30 * g + r.val;
      mn i ≤ probe i t ∧
        probe i t ≤ mx i ∧
          (probe i t = mn i ↔ t = low i) ∧
            (probe i t = mx i ↔ t = high i) ∧
              (Nat.gcd (t + 1) (w i) = Nat.gcd (w i - (t + 1)) (w i))

private def ok0 (g : ℕ) : Prop :=
  ok 0 g

private theorem v0C0 : ∀ t : Fin 1, ok0 (0 + t.val) := by unfold ok0 ok; decide +kernel

private theorem v0 (n : ℕ) (hn : n ≤ 0) : ok0 n := by
  let b : Fin 1 := ⟨n / 1, by omega⟩; let t : Fin 1 := Fin.ofNat 1 n;
  have h : ∀ b : Fin 1, ok0 (1 * b.val + t.val) := by
    intro b; fin_cases b
    · exact v0C0 t
  have e : 1 * b.val + t.val = n := by change 1 * (n / 1) + n % 1 = n; omega
  exact e ▸ h b

private def ok1 (g : ℕ) : Prop :=
  ok 1 g

private theorem v1C0 : ∀ t : Fin 7, ok1 (0 + t.val) := by unfold ok1 ok; decide +kernel

private theorem v1 (n : ℕ) (hn : n ≤ 6) : ok1 n := by
  let b : Fin 1 := ⟨n / 7, by omega⟩; let t : Fin 7 := Fin.ofNat 7 n;
  have h : ∀ b : Fin 1, ok1 (7 * b.val + t.val) := by
    intro b; fin_cases b
    · exact v1C0 t
  have e : 7 * b.val + t.val = n := by change 7 * (n / 7) + n % 7 = n; omega
  exact e ▸ h b

private def ok2 (g : ℕ) : Prop :=
  ok 2 g

private theorem v2C0 : ∀ t : Fin 8, ok2 (0 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C1 : ∀ t : Fin 8, ok2 (8 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C2 : ∀ t : Fin 8, ok2 (16 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C3 : ∀ t : Fin 8, ok2 (24 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C4 : ∀ t : Fin 8, ok2 (32 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C5 : ∀ t : Fin 8, ok2 (40 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C6 : ∀ t : Fin 8, ok2 (48 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C7 : ∀ t : Fin 8, ok2 (56 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C8 : ∀ t : Fin 8, ok2 (64 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2C9 : ∀ t : Fin 5, ok2 (72 + t.val) := by unfold ok2 ok; decide +kernel

private theorem v2 (n : ℕ) (hn : n ≤ 76) : ok2 n := by
  by_cases high : 72 ≤ n
  · let t : Fin 5 := ⟨n - 72, by omega⟩; have e : 72 + t.val = n := by dsimp [t]; omega
    exact e ▸ v2C9 t
  let b : Fin 9 := ⟨n / 8, by omega⟩; let t : Fin 8 := Fin.ofNat 8 n;
  have h : ∀ b : Fin 9, ok2 (8 * b.val + t.val) := by
    intro b; fin_cases b
    · exact v2C0 t
    · exact v2C1 t
    · exact v2C2 t
    · exact v2C3 t
    · exact v2C4 t
    · exact v2C5 t
    · exact v2C6 t
    · exact v2C7 t
    · exact v2C8 t
  have e : 8 * b.val + t.val = n := by change 8 * (n / 8) + n % 8 = n; omega
  exact e ▸ h b

private def ok3 (g : ℕ) : Prop :=
  ok 3 g

private theorem v3C0 : ∀ t : Fin 8, ok3 (0 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C1 : ∀ t : Fin 8, ok3 (8 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C2 : ∀ t : Fin 8, ok3 (16 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C3 : ∀ t : Fin 8, ok3 (24 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C4 : ∀ t : Fin 8, ok3 (32 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C5 : ∀ t : Fin 8, ok3 (40 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C6 : ∀ t : Fin 8, ok3 (48 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C7 : ∀ t : Fin 8, ok3 (56 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C8 : ∀ t : Fin 8, ok3 (64 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C9 : ∀ t : Fin 8, ok3 (72 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C10 : ∀ t : Fin 8, ok3 (80 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C11 : ∀ t : Fin 8, ok3 (88 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C12 : ∀ t : Fin 8, ok3 (96 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C13 : ∀ t : Fin 8, ok3 (104 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C14 : ∀ t : Fin 8, ok3 (112 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C15 : ∀ t : Fin 8, ok3 (120 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C16 : ∀ t : Fin 8, ok3 (128 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C17 : ∀ t : Fin 8, ok3 (136 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C18 : ∀ t : Fin 8, ok3 (144 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C19 : ∀ t : Fin 8, ok3 (152 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C20 : ∀ t : Fin 8, ok3 (160 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C21 : ∀ t : Fin 8, ok3 (168 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C22 : ∀ t : Fin 8, ok3 (176 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C23 : ∀ t : Fin 8, ok3 (184 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C24 : ∀ t : Fin 8, ok3 (192 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C25 : ∀ t : Fin 8, ok3 (200 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C26 : ∀ t : Fin 8, ok3 (208 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C27 : ∀ t : Fin 8, ok3 (216 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C28 : ∀ t : Fin 8, ok3 (224 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C29 : ∀ t : Fin 8, ok3 (232 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C30 : ∀ t : Fin 8, ok3 (240 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C31 : ∀ t : Fin 8, ok3 (248 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C32 : ∀ t : Fin 8, ok3 (256 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C33 : ∀ t : Fin 8, ok3 (264 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C34 : ∀ t : Fin 8, ok3 (272 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C35 : ∀ t : Fin 8, ok3 (280 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C36 : ∀ t : Fin 8, ok3 (288 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C37 : ∀ t : Fin 8, ok3 (296 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C38 : ∀ t : Fin 8, ok3 (304 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C39 : ∀ t : Fin 8, ok3 (312 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C40 : ∀ t : Fin 8, ok3 (320 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C41 : ∀ t : Fin 8, ok3 (328 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C42 : ∀ t : Fin 8, ok3 (336 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C43 : ∀ t : Fin 8, ok3 (344 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C44 : ∀ t : Fin 8, ok3 (352 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C45 : ∀ t : Fin 8, ok3 (360 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C46 : ∀ t : Fin 8, ok3 (368 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C47 : ∀ t : Fin 8, ok3 (376 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C48 : ∀ t : Fin 8, ok3 (384 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C49 : ∀ t : Fin 8, ok3 (392 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C50 : ∀ t : Fin 8, ok3 (400 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C51 : ∀ t : Fin 8, ok3 (408 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C52 : ∀ t : Fin 8, ok3 (416 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C53 : ∀ t : Fin 8, ok3 (424 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C54 : ∀ t : Fin 8, ok3 (432 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C55 : ∀ t : Fin 8, ok3 (440 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C56 : ∀ t : Fin 8, ok3 (448 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C57 : ∀ t : Fin 8, ok3 (456 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C58 : ∀ t : Fin 8, ok3 (464 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C59 : ∀ t : Fin 8, ok3 (472 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C60 : ∀ t : Fin 8, ok3 (480 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C61 : ∀ t : Fin 8, ok3 (488 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C62 : ∀ t : Fin 8, ok3 (496 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C63 : ∀ t : Fin 8, ok3 (504 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C64 : ∀ t : Fin 8, ok3 (512 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C65 : ∀ t : Fin 8, ok3 (520 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C66 : ∀ t : Fin 8, ok3 (528 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C67 : ∀ t : Fin 8, ok3 (536 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C68 : ∀ t : Fin 8, ok3 (544 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C69 : ∀ t : Fin 8, ok3 (552 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C70 : ∀ t : Fin 8, ok3 (560 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C71 : ∀ t : Fin 8, ok3 (568 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C72 : ∀ t : Fin 8, ok3 (576 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C73 : ∀ t : Fin 8, ok3 (584 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C74 : ∀ t : Fin 8, ok3 (592 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C75 : ∀ t : Fin 8, ok3 (600 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C76 : ∀ t : Fin 8, ok3 (608 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C77 : ∀ t : Fin 8, ok3 (616 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C78 : ∀ t : Fin 8, ok3 (624 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C79 : ∀ t : Fin 8, ok3 (632 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C80 : ∀ t : Fin 8, ok3 (640 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C81 : ∀ t : Fin 8, ok3 (648 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C82 : ∀ t : Fin 8, ok3 (656 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C83 : ∀ t : Fin 8, ok3 (664 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C84 : ∀ t : Fin 8, ok3 (672 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C85 : ∀ t : Fin 8, ok3 (680 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C86 : ∀ t : Fin 8, ok3 (688 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C87 : ∀ t : Fin 8, ok3 (696 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C88 : ∀ t : Fin 8, ok3 (704 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C89 : ∀ t : Fin 8, ok3 (712 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C90 : ∀ t : Fin 8, ok3 (720 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C91 : ∀ t : Fin 8, ok3 (728 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C92 : ∀ t : Fin 8, ok3 (736 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C93 : ∀ t : Fin 8, ok3 (744 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C94 : ∀ t : Fin 8, ok3 (752 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C95 : ∀ t : Fin 8, ok3 (760 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C96 : ∀ t : Fin 8, ok3 (768 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C97 : ∀ t : Fin 8, ok3 (776 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C98 : ∀ t : Fin 8, ok3 (784 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C99 : ∀ t : Fin 8, ok3 (792 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C100 : ∀ t : Fin 8, ok3 (800 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C101 : ∀ t : Fin 8, ok3 (808 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C102 : ∀ t : Fin 8, ok3 (816 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C103 : ∀ t : Fin 8, ok3 (824 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C104 : ∀ t : Fin 8, ok3 (832 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C105 : ∀ t : Fin 8, ok3 (840 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C106 : ∀ t : Fin 8, ok3 (848 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C107 : ∀ t : Fin 8, ok3 (856 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C108 : ∀ t : Fin 8, ok3 (864 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C109 : ∀ t : Fin 8, ok3 (872 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C110 : ∀ t : Fin 8, ok3 (880 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C111 : ∀ t : Fin 8, ok3 (888 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C112 : ∀ t : Fin 8, ok3 (896 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C113 : ∀ t : Fin 8, ok3 (904 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C114 : ∀ t : Fin 8, ok3 (912 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C115 : ∀ t : Fin 8, ok3 (920 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C116 : ∀ t : Fin 8, ok3 (928 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C117 : ∀ t : Fin 8, ok3 (936 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C118 : ∀ t : Fin 8, ok3 (944 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C119 : ∀ t : Fin 8, ok3 (952 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C120 : ∀ t : Fin 8, ok3 (960 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C121 : ∀ t : Fin 8, ok3 (968 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C122 : ∀ t : Fin 8, ok3 (976 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C123 : ∀ t : Fin 8, ok3 (984 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C124 : ∀ t : Fin 8, ok3 (992 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3C125 : ∀ t : Fin 1, ok3 (1000 + t.val) := by unfold ok3 ok; decide +kernel

private theorem v3 (n : ℕ) (hn : n ≤ 1000) : ok3 n := by
  by_cases high : 1000 ≤ n
  · let t : Fin 1 := ⟨n - 1000, by omega⟩; have e : 1000 + t.val = n := by dsimp [t]; omega
    exact e ▸ v3C125 t
  let b : Fin 125 := ⟨n / 8, by omega⟩; let t : Fin 8 := Fin.ofNat 8 n;
  have h : ∀ b : Fin 125, ok3 (8 * b.val + t.val) := by
    intro b; fin_cases b
    · exact v3C0 t
    · exact v3C1 t
    · exact v3C2 t
    · exact v3C3 t
    · exact v3C4 t
    · exact v3C5 t
    · exact v3C6 t
    · exact v3C7 t
    · exact v3C8 t
    · exact v3C9 t
    · exact v3C10 t
    · exact v3C11 t
    · exact v3C12 t
    · exact v3C13 t
    · exact v3C14 t
    · exact v3C15 t
    · exact v3C16 t
    · exact v3C17 t
    · exact v3C18 t
    · exact v3C19 t
    · exact v3C20 t
    · exact v3C21 t
    · exact v3C22 t
    · exact v3C23 t
    · exact v3C24 t
    · exact v3C25 t
    · exact v3C26 t
    · exact v3C27 t
    · exact v3C28 t
    · exact v3C29 t
    · exact v3C30 t
    · exact v3C31 t
    · exact v3C32 t
    · exact v3C33 t
    · exact v3C34 t
    · exact v3C35 t
    · exact v3C36 t
    · exact v3C37 t
    · exact v3C38 t
    · exact v3C39 t
    · exact v3C40 t
    · exact v3C41 t
    · exact v3C42 t
    · exact v3C43 t
    · exact v3C44 t
    · exact v3C45 t
    · exact v3C46 t
    · exact v3C47 t
    · exact v3C48 t
    · exact v3C49 t
    · exact v3C50 t
    · exact v3C51 t
    · exact v3C52 t
    · exact v3C53 t
    · exact v3C54 t
    · exact v3C55 t
    · exact v3C56 t
    · exact v3C57 t
    · exact v3C58 t
    · exact v3C59 t
    · exact v3C60 t
    · exact v3C61 t
    · exact v3C62 t
    · exact v3C63 t
    · exact v3C64 t
    · exact v3C65 t
    · exact v3C66 t
    · exact v3C67 t
    · exact v3C68 t
    · exact v3C69 t
    · exact v3C70 t
    · exact v3C71 t
    · exact v3C72 t
    · exact v3C73 t
    · exact v3C74 t
    · exact v3C75 t
    · exact v3C76 t
    · exact v3C77 t
    · exact v3C78 t
    · exact v3C79 t
    · exact v3C80 t
    · exact v3C81 t
    · exact v3C82 t
    · exact v3C83 t
    · exact v3C84 t
    · exact v3C85 t
    · exact v3C86 t
    · exact v3C87 t
    · exact v3C88 t
    · exact v3C89 t
    · exact v3C90 t
    · exact v3C91 t
    · exact v3C92 t
    · exact v3C93 t
    · exact v3C94 t
    · exact v3C95 t
    · exact v3C96 t
    · exact v3C97 t
    · exact v3C98 t
    · exact v3C99 t
    · exact v3C100 t
    · exact v3C101 t
    · exact v3C102 t
    · exact v3C103 t
    · exact v3C104 t
    · exact v3C105 t
    · exact v3C106 t
    · exact v3C107 t
    · exact v3C108 t
    · exact v3C109 t
    · exact v3C110 t
    · exact v3C111 t
    · exact v3C112 t
    · exact v3C113 t
    · exact v3C114 t
    · exact v3C115 t
    · exact v3C116 t
    · exact v3C117 t
    · exact v3C118 t
    · exact v3C119 t
    · exact v3C120 t
    · exact v3C121 t
    · exact v3C122 t
    · exact v3C123 t
    · exact v3C124 t
  have e : 8 * b.val + t.val = n := by change 8 * (n / 8) + n % 8 = n; omega
  exact e ▸ h b

private theorem checkG (i : Fin 4) (g : ℕ) (lt : g < blocksN i) : ok i g := by
  fin_cases i
  · apply v0; change g < 1 at lt; omega
  · apply v1; change g < 7 at lt; omega
  · apply v2; change g < 77 at lt; omega
  · apply v3; change g < 1001 at lt; omega

private theorem baseOK (i : Fin 4) (g : ℕ) (h : g ≤ blocksN i) : bank i g = st i (30 * g) := by
  induction g with
  | zero =>
    change bank i 0 = (0, 0, 0)
    exact (by decide +kernel : ∀ i : Fin 4, bank i 0 = (0, 0, 0)) i
  | succ g ih =>
    have a := (checkG i g (by
    omega)).1; rw [ih (by omega), walked] at a
    have e : 30 * g + 30 = 30 * (g + 1) := by omega
    exact e ▸ a.symm

private theorem nth (i : Fin 4) (t : ℕ) (h : t < w i) : naturalS i t = st i t := by
  rw [sizeW] at h; unfold naturalS; rw [baseOK i _ (by omega), walked]; congr 1; omega

private theorem probeEq (i : Fin 4) (t : ℕ) (h : t < w i) : probe i t = err (w i) t := by
  rw [probe, nth i t h, eval]

private theorem extrema (i : Fin 4) (t : ℕ) (h : t < w i) :
    mn i ≤ err (w i) t ∧
      err (w i) t ≤ mx i ∧
        (err (w i) t = mn i ↔ t = low i) ∧
          (err (w i) t = mx i ↔ t = high i) ∧
            (Nat.gcd (t + 1) (w i) = Nat.gcd (w i - (t + 1)) (w i)) := by
  have v := checkG i (t / 30) (by
  rw [sizeW] at h; omega); have z := v.2 (Fin.ofNat 30 t)
  dsimp only at z;
  have e : 30 * (t / 30) + (Fin.ofNat 30 t).val = t := by
    change 30 * (t / 30) + t % 30 = t
    omega
  rw [e, probeEq i t h] at z; exact z

private theorem endOK (i : Fin 4) :
    st i (w i) =
      (phi i, (![2, 6, 22, 22] : Fin 4 → ℕ) i, (![18, 118, 1275, 16112] : Fin 4 → ℕ) i) := by
  rw [sizeW, ← baseOK i _ le_rfl]
  exact
    (by decide +kernel :
        ∀ i : Fin 4,
          bank i (blocksN i) =
            (phi i, (![2, 6, 22, 22] : Fin 4 → ℕ) i, (![18, 118, 1275, 16112] : Fin 4 → ℕ) i))
      i

private theorem rise (w t : ℕ) :
    count w (t + 1) = count w t + (if Nat.gcd (t + 1) w = 1 then 1 else 0) := by
  simp only [count, Finset.card_filter, Finset.sum_range_succ]

private theorem periodic (i : Fin 4) (t : ℕ) : err (w i) (w i + t) = err (w i) t := by
  have h : count (w i) (w i + t) = phi i + count (w i) t := by
    induction t with
    | zero =>
      have z : count (w i) (w i) = phi i := congrArg Prod.fst (endOK i)
      simpa only [Nat.add_zero, show count (w i) 0 = 0 from rfl] using z
    | succ t ih =>
      rw [← Nat.add_assoc, rise, rise (w i) t, ih];
      have e : Nat.gcd (w i + t + 1) (w i) = Nat.gcd (t + 1) (w i) := by
        rw [show w i + t + 1 = (t + 1) + w i by omega, Nat.gcd_add_self_left]
      simp only [e]
      omega
  unfold err; rw [h, totient]; push_cast; ring

private theorem reflSum (i : Fin 4) (t : ℕ) (h : t < w i) :
    count (w i) t + count (w i) (w i - 1 - t) = phi i := by
  have wp : 1 < w i := (by decide +kernel : ∀ j : Fin 4, 1 < w j) i
  induction t with
  | zero =>
    have z : count (w i) (w i) = phi i := congrArg Prod.fst (endOK i)
    have e : w i - 1 + 1 = w i := by omega
    have q := rise (w i) (w i - 1);
    simp only [e, Nat.gcd_self, show w i ≠ 1 by omega, ite_false, Nat.add_zero] at q;
    simpa only [show count (w i) 0 = 0 from rfl, Nat.zero_add, Nat.sub_zero] using
      (q.symm.trans z)
  | succ t ih =>
    have hh := ih (by omega); have e : w i - 1 - (t + 1) + 1 = w i - 1 - t := by omega
    have q := rise (w i) (w i - 1 - (t + 1)); rw [e] at q
    have v := (extrema i t (by omega)).2.2.2.2
    have a : w i - 1 - t = w i - (t + 1) := by omega
    have congrD :
      (if Nat.gcd (w i - 1 - t) (w i) = 1 then 1 else 0 : ℕ) =
        (if Nat.gcd (t + 1) (w i) = 1 then 1 else 0) :=
      by simp only [a, ← v]
    rw [congrD] at q; rw [rise]; omega

private theorem symmetric (i : Fin 4) (t : ℕ) (h : t < w i) :
    err (w i) t + err (w i) (w i - 1 - t) = (w i).totient := by
  have z := reflSum i t h; have e : t + (w i - 1 - t) + 1 = w i := by omega
  unfold err; rw [totient]
  have a : ((count (w i) t : ℕ) : ℤ) + (count (w i) (w i - 1 - t) : ℤ) = phi i := by
    exact_mod_cast z
  have b : (t : ℤ) + ((w i - 1 - t : ℕ) : ℤ) + 1 = w i := by exact_mod_cast e
  linear_combination (w i : ℤ) * a - (phi i : ℤ) * b

/-- **Exact discrepancy extrema for four primorial reduced-residue systems**

For $W=30,210,2310,30030$ let $C(t)$ count the positive integers at most $t$ coprime to
$W$ and put $E(t)=WC(t)-\varphi(W)t$. It repeats after $W$ and satisfies
$E(t)+E(W-1-t)=\varphi(W)$ for $0\le t < W$.

The maxima are $28,318,5820,106530$, attained only at $19,199,113,11029$ respectively.
The minima are $-20,-270,-5340,-100770$, attained only at $10,10,2196,19000$. In a full
period, the discrepancy vanishes at $2,6,22,22$ indices and is positive at
$18,118,1275,16112$ indices, respectively.

Source: Jeffrey C. Lagarias, [Euler’s constant: Euler’s work and modern developments](https://arxiv.org/pdf/1303.1856v6#page=36),
arXiv:1303.1856v6 (25 October 2013), §3.3, (3.3.3)–(3.3.4), p. 36, for the finite density
product. The discrepancy extrema and their equality cases are derived here. -/
public theorem exact_discrepancy_extrema_for_four_primorial_reduced_residue_systems :
    let w : Fin 4 → ℕ := ![30, 210, 2310, 30030]
    let count (w t : ℕ) : ℕ := ((range t).filter (fun j ↦ Nat.gcd (j + 1) w = 1)).card
    let err (w t : ℕ) : ℤ := (w : ℤ) * (count w t : ℤ) - (w.totient : ℤ) * t
    let mx : Fin 4 → ℤ := ![28, 318, 5820, 106530]
    let mn : Fin 4 → ℤ := ![-20, -270, -5340, -100770]
    let high : Fin 4 → ℕ := ![19, 199, 113, 11029]
    let low : Fin 4 → ℕ := ![10, 10, 2196, 19000]
    ∀ i : Fin 4,
      (∀ t : ℕ, err (w i) (w i + t) = err (w i) t) ∧
        (∀ t : ℕ,
            t < w i →
              err (w i) t + err (w i) (w i - 1 - t) = (w i).totient ∧
                mn i ≤ err (w i) t ∧
                  err (w i) t ≤ mx i ∧
                    (err (w i) t = mn i ↔ t = low i) ∧ (err (w i) t = mx i ↔ t = high i)) ∧
          ((range (w i)).filter (fun t ↦ err (w i) t = 0)).card =
              (![2, 6, 22, 22] : Fin 4 → ℕ) i ∧
            ((range (w i)).filter (fun t ↦ 0 < err (w i) t)).card =
              (![18, 118, 1275, 16112] : Fin 4 → ℕ) i := by
  intro w count err mx mn high low i; refine ⟨periodic i, ?_, ?_, ?_⟩
  · intro t h; have a := extrema i t h;
    exact ⟨symmetric i t h, a.1, a.2.1, a.2.2.1, a.2.2.2.1⟩
  · exact congrArg (fun s : S ↦ s.2.1) (endOK i)
  · exact congrArg (fun s : S ↦ s.2.2) (endOK i)

end MetaMathlibExt
