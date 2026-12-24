/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Group.Even
import Mathlib

/-! # Minimal prime tests excluding pseudosquares through 100000 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
namespace PseudosquareTests

/-- The eleven testing primes $3,5,\dots,37$, indexed by `Fin 11`. -/
@[expose] public def q : Fin 11 → ℕ :=
  ![3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- The six heights $1000,5000,10000,20000,50000,100000$. -/
@[expose] public def height : Fin 6 → ℕ :=
  ![1000, 5000, 10000, 20000, 50000, 100000]

/-- The least number of tests sufficient at each height. -/
@[expose] public def sizeS : Fin 6 → ℕ :=
  ![3, 5, 6, 7, 7, 8]

/-- The number of minimizing choices of tests at each height. -/
@[expose] public def numS : Fin 6 → ℕ :=
  ![1, 18, 50, 91, 2, 6]

/-- `n` passes the test at `p` when it is a nonzero square modulo `p`. -/
@[expose] public def pass (n p : ℕ) : Prop :=
  (n : ZMod p) ≠ 0 ∧ IsSquare (n : ZMod p)

/-- The tests indexed by `S` are enough at height `H` when every positive `n ≤ H` with
`n % 8 = 1` that passes all of them is a square. -/
@[expose] public def enough (S : Finset (Fin 11)) (H : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ H → n % 8 = 1 → (∀ i ∈ S, pass n (q i)) → IsSquare n

/-- The minimizing choices of tests at the heights $50000$ and $100000$. -/
@[expose] public def opts : Fin 2 → Finset (Finset (Fin 11)) :=
  ![{({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 11)), ({0, 1, 2, 3, 4, 5, 7} : Finset (Fin 11))},
    {({0, 1, 2, 3, 4, 5, 6, 9} : Finset (Fin 11)),
      ({0, 1, 2, 3, 4, 5, 7, 8} : Finset (Fin 11)),
      ({0, 1, 2, 3, 4, 7, 8, 9} : Finset (Fin 11)),
      ({0, 1, 2, 5, 6, 7, 9, 10} : Finset (Fin 11)),
      ({0, 1, 3, 4, 5, 6, 7, 8} : Finset (Fin 11)),
      ({0, 2, 4, 5, 6, 7, 8, 10} : Finset (Fin 11))}]

private abbrev B :=
  BitVec 11

private def addr (S : Finset (Fin 11)) : B :=
  S.fold (· ||| ·) 0 (fun i ↦ (1 : B) <<< i.val)

private def decSet (b : B) :=
  (univ : Finset (Fin 11)).filter (fun i ↦ b.getLsbD i.val)

private theorem addrEq (S : Finset (Fin 11)) : decSet (addr S) = S := by
  induction S using Finset.induction_on with
  | empty => decide +kernel
  | insert i S hi
    ih =>
    have eq : addr (insert i S) = ((1 : B) <<< i.val) ||| addr S := Finset.fold_insert hi
    ext j;
    have h : ((1 : B) <<< i.val).getLsbD j.val = decide (j = i) :=
      (by decide +kernel : ∀ i j : Fin 11, ((1 : B) <<< i.val).getLsbD j.val = decide (j = i))
        i j
    change j ∈ decSet _ ↔ _; rw [eq];
    simp only [decSet, mem_filter, mem_univ, true_and, BitVec.getLsbD_or, h,
      Bool.or_eq_true_iff, decide_eq_true_eq, mem_insert];
    have t : j ∈ decSet (addr S) ↔ j ∈ S := by rw [ih]
    simpa [decSet] using or_congr Iff.rfl t

private theorem inverse (m : B) : addr (decSet m) = m := by
  have bij : Function.Bijective addr :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e ↦ (addrEq _).symm.trans ((congrArg decSet e).trans (addrEq _)), by
        rw [Fintype.card_finset, Fintype.card_fin]; decide +kernel⟩
  obtain ⟨S, rfl⟩ := bij.2 m; rw [addrEq]

private def rootMask : Fin 11 → ℕ :=
  ![2, 18, 22, 570, 5658, 107286, 199410, 340830, 332473074, 303908790, 96068509338]

private def passes (n : ℕ) (i : Fin 11) : Bool :=
  (rootMask i).testBit (n % q i)

private theorem passIff (n p : ℕ) [NeZero p] :
    (∃ x : ℕ, n % p ≠ 0 ∧ x ^ 2 % p = n % p) ↔ pass n p := by
  unfold pass
  constructor
  · rintro ⟨x, h0, hx⟩
    refine ⟨fun h ↦ h0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff n p).mp h)), ?_⟩
    have e := (ZMod.natCast_eq_natCast_iff' (x ^ 2) n p).mpr hx
    push_cast at e
    exact ⟨(x : ZMod p), by rw [← e, sq]⟩
  · rintro ⟨h0, r, hr⟩
    refine ⟨r.val, fun h ↦ h0 ((ZMod.natCast_eq_zero_iff n p).mpr (Nat.dvd_of_mod_eq_zero h)), ?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    rw [ZMod.natCast_zmod_val, hr, sq]

private theorem symbolOld (n : ℕ) (i : Fin 11) :
    passes n i = true ↔ ∃ x : ℕ, n % q i ≠ 0 ∧ x ^ 2 % q i = n % q i := by
  have qpos : 0 < q i ∧ q i ≤ 37 := (by
  decide +kernel : ∀ i : Fin 11, 0 < q i ∧ q i ≤ 37) i
  let t : Fin 37 := ⟨n % q i, lt_of_lt_of_le (Nat.mod_lt _ qpos.1) qpos.2⟩
  have law :
    ∀ i : Fin 11,
      ∀ t : Fin 37,
        t.val < q i →
          ((rootMask i).testBit t.val = true ↔
            t.val ≠ 0 ∧ ∃ u : Fin 37, u.val ^ 2 % q i = t.val) :=
    by decide +kernel
  have e := law i t (Nat.mod_lt _ qpos.1);
  change (rootMask i).testBit t.val = true ↔ ∃ x : ℕ, t.val ≠ 0 ∧ x ^ 2 % q i = t.val; rw [e];
  constructor
  · rintro ⟨nz, u, hu⟩; exact ⟨u.val, nz, hu⟩
  · rintro ⟨x, nz, h⟩;
    refine ⟨nz, ⟨x % q i, lt_of_lt_of_le (Nat.mod_lt _ qpos.1) qpos.2⟩, ?_⟩;
    exact (Nat.pow_mod _ _ _).symm.trans h

private theorem symbol (n : ℕ) (i : Fin 11) : passes n i = true ↔ pass n (q i) := by
  have qpos : 0 < q i := (by decide +kernel : ∀ i : Fin 11, 0 < q i) i
  have : NeZero (q i) := ⟨qpos.ne'⟩
  rw [symbolOld, passIff]

private def pack : List ℕ → ℕ :=
  List.foldr (fun x acc ↦ x + 2 ^ 17 * acc) 0

private def valBlock0 : Array ℕ :=
  #[670596786460954227882367782093405159441, 1755247601772508091083837049755039563865,
    1675494773872689666637157386171026898961, 5376065879280689444419391947183903342705,
    1196971235061270771701953874351918022689, 4100010897529388103989042503031118233689,
    4706134604333788976769440814282231120057, 11963745585074140861539145560906140876985,
    798204864566756374998016281816469733393, 5104906410502007161179939667479689822345,
    2425180580477096674657114573602565521425, 9124508298507371992597836816626140447033,
    5663179329139548469826598640788922564745, 6380975022064129633626247423520749518985,
    8374811782865899364177093565754979254593, 35810116923403846396746847991067118274017]

private def valBlock1 : Array ℕ :=
  #[750351480328529398258244326963828359209, 3701237631041605218348178052716073975985,
    5216559371601280176983369947376161783913, 5376085958889408739905323069844660289721,
    1914760072452487273309838371842264531129, 12282738439624967830647711147455379800249,
    7338010660388453498063023577258406314169, 44774429553179331185227968735839876415673,
    2026412181741621896255798261190319276105, 6141707898190023830662201251005779280049,
    13080272194688982311854031977193640427753, 22124405558317297354308924756745695396377,
    5774841823128244123150333412396029313329, 20210280573822951495732984129997003424097,
    19093706340920955358886827587898603340409, 58141189481782575724584257392197963483289]

private def valBlock2 : Array ℕ :=
  #[670596948730444062419835562451183730721, 2345424831901010823656696859052779634945,
    2425183582249578184334759591427339059329, 12521999438304218800694479298792753594625,
    2792044830003169861690144551159853088801, 9491368126491362897918333594467479716097,
    4706150789794140468898054347249182441729, 24676489235734421467080442155806327177473,
    2026412749616594888997720067389625860257, 5104906410512220492355816166958038122809,
    2425185042698198070912353520687521071337, 31934069225104236886902584749218012987705,
    5663200625669632398529386652270473642145, 15265578391324386071692439427744963625313,
    20337882607714055690908635894156994151033, 35810126294774899297358782654390834694081]

private def valBlock3 : Array ℕ :=
  #[2026412749624950984261275089203968999633, 3701246758125927076470516175989269201153,
    5583441266856204452840565944839059931345, 12522029862130312232722955223492775248129,
    3908613992269340553452152290602324721921, 13399331697363108611573032165666667495681,
    15425045347803702068008405724557003063553, 66462167889760480212695913544696201347329,
    2026412749716868032181835478198985556201, 27914463929480437903311935856676936221025,
    27595492168791578477979735164341057618153, 31934123014268979440219599514342578589145,
    13032471301415013495830246821330916868449, 30945154872549621618979388601651479839073,
    39430939298953145664072567302315986518649, 66462329906967734325720544819305226833369]

private def valBlock4 : Array ℕ :=
  #[1308626224437713863405018293027016409121, 3701241646911355515984628540694146973793,
    1675497572888852356953944711861235744881, 5822705794826064637523142801137713938545,
    2584685262676506721016526040847886712865, 5025153582686678392343699552368639213825,
    7338008834986444456958040020804940464385, 24915759036931160805281012857074434048257,
    3031310737024616491103398466219120132329, 7928186673619731199138805766607153004817,
    4020258029086104966255163114395230404841, 32173344502527429380285132696461035831833,
    5774842999419798122011756386417314496785, 17386993617423711849990232241387031626001,
    20337880782154209344388045161287646315433, 66462142497144607098820616663893617543105]

private def valBlock5 : Array ℕ :=
  #[2584690373817730074439356143485004677161, 3701242498819910274199006158036473610497,
    7338019381785587909814855334058827841769, 30897265546947550680556093441723301232897,
    2584690982433000324647194762130904711425, 12282738439750309408384385711717084168449,
    7338022221524407216760055216151819583745, 49767023657523098829074769749579892130049,
    5774837563952211039173211630148893409513, 12920770676934493269582192778817008959865,
    14866766750112826155346144537072039493865, 43338947652844933000386967706641041064473,
    5774851761638934339127659413150806180417, 31264204030303532562204460367868862792257,
    47007556276114886894093403137318821432001, 66462329906609345066962431953878631189185]

private def valBlock6 : Array ℕ :=
  #[2792044830018953583022312404640306692129, 3701241646958706911381953650995007455489,
    10799323403783099481922131108739721330817, 14037357119472903234257774398439724024065,
    2792044830018953597196437471279299297313, 20896173577723069204554549629518581203201,
    15744060066832005913643684751124133445889, 42110652390450326833608398783233303642369,
    3589586495325772194995889474652767125737, 17307219412022008312104850722223074444257,
    10799333139622888018710465383909588861161, 56386597533115270304466966661485747636161,
    20337877699520412900016719946821263295057, 34805262178393919209561128724697063753665,
    20337925768831173578098806220201359705001, 66462315141669714177710687473435677951937]

private def valBlock7 : Array ℕ :=
  #[3701241890328124446104992229316576280809, 3701263592525898435561438625254864978177,
    17418887341492217290491479910725792694505, 66462122659704813617751079912271360688385,
    19620088902670804810805846222227735970049, 46337622122205965682447583365735781630209,
    40435799316662587397048279888714202743041, 66462247398807881801949816680881475158273,
    9283999473079714076741980037378026373353, 37086293072477166125113885210433177125857,
    58699445727360251608644138731366429884649, 66462311856305596703197013289036799939921,
    45571990040922503351994287066744794251857, 66462329907650143622448449337484359373041,
    66462137224758911890188932734700257153169, 66462329907650157796818960141295142706921]

private def valBlock8 : Array ℕ :=
  #[670596786466524960421145882698200514593, 1787150290619636118335159723090199576713,
    2903701807061324834348091365741478150377, 9682764585721304806566732198844116894129,
    1196975494389570459261771264052097581089, 4100010897620376696878409487757126795401,
    8374806671807308076270301634576435511617, 32572120567981238181586995369098950607281,
    3031309114452274181286044239770099515465, 6141713982781064300171735790771021938825,
    3142976476157996657818647845682068717801, 12633670207477038038798313106248173748689,
    5663187847773864924239096570018480128137, 23687523527202303399437579651573647278217,
    8374830645649812983528916522720176505153, 35810144913785517234007893244231444202977]

private def valBlock9 : Array ℕ :=
  #[2584688507854615650880603835657828302889, 6141705099094942826467621655786865951097,
    8933084255260718371103045717792729989353, 20736654048835110949351137027407203140913,
    2584690982328084873258221023868485763377, 13399289956233778572389648557713137992497,
    15425033787096694587095991896090777616801, 45859083614068230056547244191418566183857,
    6141702624709676506047908188266148528201, 6141731020279955158986276042214567182713,
    13080289800161261277328988285540981932265, 22124405559032208532174417013502337223121,
    9044763746189055275090913787052993675569, 31822497028867325190159925931967539971593,
    29110857963330769018623658876749919421049, 66462214743189751684984304605796893855193]

private def valBlock10 : Array ℕ :=
  #[670600193924336744315192341293256802337, 6492626766223469184791728243162457702865,
    11804219768517577204327994286532724916457, 20768560347979930556121499845577551249873,
    5663187645163313785339811061877098807329, 9491368126910096397200281511769315345201,
    11804230356162862005235782494457053708785, 32572197235685444303071930726591944067321,
    3589584872724647807597349459231713132777, 17307233001032182916689606169265441997265,
    21853189744990809025035876773431650418921, 35810183246980738207899272632767523979729,
    5663200625905460519087666949168135537233, 35810126862233924512412635627353196856433,
    35810096478650476600263494293635732734585, 35810340031655910567727596463919980480761]

private def valBlock11 : Array ℕ :=
  #[4817791540773274317361972085052456173801, 13399315877000057245060382223118226293553,
    15425047416453501148290736681015815831785, 56179194155690089615744934376993915536689,
    13032437024320118036786713796654760329761, 13399331697967533414244013356539348910897,
    15425047416875949001319520576836119691809, 66462194217075552051394271547872547834801,
    13032420554858680391194214355686637306089, 35969607246500294767554925444826059113377,
    27595492168812004488627943938877160554729, 56179328427301907759954254153489647275481,
    13032504767767813020988665128581215683153, 66462189349348312839013823224032367087065,
    66462164647851154818305622325087267062393, 66462380006476331825031249814697185250777]

private def valBlock12 : Array ℕ :=
  #[2584685100414444512548751954829846380577, 6492621289920882270927095174677371421017,
    7497516194475063577222498091568545792233, 20768545379529147432689272303199894766089,
    2584689521989022713214759298947567714337, 20896135852358574042319050889596691939993,
    15744046680474162966768641328349252288929, 39191700934878510490677521701871691106025,
    3031316416119731524221595760197567119593, 12920803371865884961558904813612836192633,
    14866777499906901424446747861920105234665, 65510412817155595911394855182300064385489,
    14196831580713025092759353173979018953297, 44854212196254691984405949179954741775553,
    25234806978805434588664016424545673151401, 66462142498718342333521576342408730382817]

private def valBlock13 : Array ℕ :=
  #[2584690982341083222422392188879753052201, 12920767877714070656960042064675890921849,
    8933103726625549189701242165413644730601, 49766993476777673941811070895290343098425,
    2584690982433000324647194769140448625057, 49766967921405800295801068562287334393217,
    49767093226215892315707606275665831264673, 49767324244932663326829683682378118207089,
    12920787714119565062846590063000751833321, 12920859311089530802422165160755622707577,
    14866777500221647679465049830804634599657, 66462211253942167991264805637070823492049,
    66462096252114282751978796263284241728081, 66462202735089661183589415175500047979553,
    66462293398565453619643354166207546791537, 66462475333232640165388579658732590470769]

private def valBlock14 : Array ℕ :=
  #[3589590754599293035813167454261047590945, 6492626766450940667010416868675237839369,
    15744051548102986529136182882733395149033, 20768641071970153387301573718547579929097,
    10129406691743706177211978986255671230497, 20896185504361129259924912381872341911361,
    15744140222947256826423075987589656871409, 66462212105821941189076570893994351006177,
    3589604952436425306764825282531285926121, 17307255758248571951491745775774687430721,
    42509417138561903257742119498207441584361, 66462191620022808158940198779406716637665,
    44854158853887888286720923441938706858577, 44854225827372778220669047180496503706081,
    66462248979858163443392604403816583005097, 66462489328400724309563739449349491528161]

private def valBlock15 : Array ℕ :=
  #[20656897894414928386023495493583694332137, 33018820113727287762396888469132174035849,
    49798921924313779798822545202818811298025, 66462196487675771124702448890998188805353,
    23129315918239362039634866585109545484833, 66462390145222886546240021192450521568289,
    66462204398330813092478791170509127156257, 66462427872963003434437027901235127264833,
    20656904020157571653296415669221148721385, 66462285731785838705341613162747016647713,
    66462178843541076400689523324913914609897, 66462489328664103511944960713963899856249,
    66462153286346647543577848147137056080465, 66462392784394374454099265067409098282017,
    66462429333296493608151248435863102823065, 66462489328664111048842930735949495348385]

private def bank (n : ℕ) :=
  let blocks : Fin 16 → Array ℕ :=
    ![valBlock0, valBlock1, valBlock2, valBlock3, valBlock4, valBlock5, valBlock6, valBlock7,
      valBlock8, valBlock9, valBlock10, valBlock11, valBlock12, valBlock13, valBlock14,
      valBlock15];
  (blocks (Fin.ofNat 16 (n / 16)))[n % 16]!

private def val (w : B) :=
  (bank (w.toNat / 8) >>> (17 * (w.toNat % 8))) % 131072

private def F (S : Finset (Fin 11)) :=
  val (addr S)

private def acceptance (n : ℕ) : Finset (Fin 11) :=
  univ.filter (fun i ↦ passes n i)

private def code (n : ℕ) :=
  addr (acceptance n)

private def edge (w : ℕ) :=
  ∀ i : Fin 11, val (BitVec.ofNat 11 w) ≤ val (((1 : B) <<< i.val) ||| BitVec.ofNat 11 w)

private theorem edge0 : ∀ t : Fin 32, edge (0 + t.val) := by unfold edge; decide +kernel

private theorem edge1 : ∀ t : Fin 32, edge (32 + t.val) := by unfold edge; decide +kernel

private theorem edge2 : ∀ t : Fin 32, edge (64 + t.val) := by unfold edge; decide +kernel

private theorem edge3 : ∀ t : Fin 32, edge (96 + t.val) := by unfold edge; decide +kernel

private theorem edge4 : ∀ t : Fin 32, edge (128 + t.val) := by unfold edge; decide +kernel

private theorem edge5 : ∀ t : Fin 32, edge (160 + t.val) := by unfold edge; decide +kernel

private theorem edge6 : ∀ t : Fin 32, edge (192 + t.val) := by unfold edge; decide +kernel

private theorem edge7 : ∀ t : Fin 32, edge (224 + t.val) := by unfold edge; decide +kernel

private theorem edge8 : ∀ t : Fin 32, edge (256 + t.val) := by unfold edge; decide +kernel

private theorem edge9 : ∀ t : Fin 32, edge (288 + t.val) := by unfold edge; decide +kernel

private theorem edge10 : ∀ t : Fin 32, edge (320 + t.val) := by unfold edge; decide +kernel

private theorem edge11 : ∀ t : Fin 32, edge (352 + t.val) := by unfold edge; decide +kernel

private theorem edge12 : ∀ t : Fin 32, edge (384 + t.val) := by unfold edge; decide +kernel

private theorem edge13 : ∀ t : Fin 32, edge (416 + t.val) := by unfold edge; decide +kernel

private theorem edge14 : ∀ t : Fin 32, edge (448 + t.val) := by unfold edge; decide +kernel

private theorem edge15 : ∀ t : Fin 32, edge (480 + t.val) := by unfold edge; decide +kernel

private theorem edge16 : ∀ t : Fin 32, edge (512 + t.val) := by unfold edge; decide +kernel

private theorem edge17 : ∀ t : Fin 32, edge (544 + t.val) := by unfold edge; decide +kernel

private theorem edge18 : ∀ t : Fin 32, edge (576 + t.val) := by unfold edge; decide +kernel

private theorem edge19 : ∀ t : Fin 32, edge (608 + t.val) := by unfold edge; decide +kernel

private theorem edge20 : ∀ t : Fin 32, edge (640 + t.val) := by unfold edge; decide +kernel

private theorem edge21 : ∀ t : Fin 32, edge (672 + t.val) := by unfold edge; decide +kernel

private theorem edge22 : ∀ t : Fin 32, edge (704 + t.val) := by unfold edge; decide +kernel

private theorem edge23 : ∀ t : Fin 32, edge (736 + t.val) := by unfold edge; decide +kernel

private theorem edge24 : ∀ t : Fin 32, edge (768 + t.val) := by unfold edge; decide +kernel

private theorem edge25 : ∀ t : Fin 32, edge (800 + t.val) := by unfold edge; decide +kernel

private theorem edge26 : ∀ t : Fin 32, edge (832 + t.val) := by unfold edge; decide +kernel

private theorem edge27 : ∀ t : Fin 32, edge (864 + t.val) := by unfold edge; decide +kernel

private theorem edge28 : ∀ t : Fin 32, edge (896 + t.val) := by unfold edge; decide +kernel

private theorem edge29 : ∀ t : Fin 32, edge (928 + t.val) := by unfold edge; decide +kernel

private theorem edge30 : ∀ t : Fin 32, edge (960 + t.val) := by unfold edge; decide +kernel

private theorem edge31 : ∀ t : Fin 32, edge (992 + t.val) := by unfold edge; decide +kernel

private theorem edge32 : ∀ t : Fin 32, edge (1024 + t.val) := by unfold edge; decide +kernel

private theorem edge33 : ∀ t : Fin 32, edge (1056 + t.val) := by unfold edge; decide +kernel

private theorem edge34 : ∀ t : Fin 32, edge (1088 + t.val) := by unfold edge; decide +kernel

private theorem edge35 : ∀ t : Fin 32, edge (1120 + t.val) := by unfold edge; decide +kernel

private theorem edge36 : ∀ t : Fin 32, edge (1152 + t.val) := by unfold edge; decide +kernel

private theorem edge37 : ∀ t : Fin 32, edge (1184 + t.val) := by unfold edge; decide +kernel

private theorem edge38 : ∀ t : Fin 32, edge (1216 + t.val) := by unfold edge; decide +kernel

private theorem edge39 : ∀ t : Fin 32, edge (1248 + t.val) := by unfold edge; decide +kernel

private theorem edge40 : ∀ t : Fin 32, edge (1280 + t.val) := by unfold edge; decide +kernel

private theorem edge41 : ∀ t : Fin 32, edge (1312 + t.val) := by unfold edge; decide +kernel

private theorem edge42 : ∀ t : Fin 32, edge (1344 + t.val) := by unfold edge; decide +kernel

private theorem edge43 : ∀ t : Fin 32, edge (1376 + t.val) := by unfold edge; decide +kernel

private theorem edge44 : ∀ t : Fin 32, edge (1408 + t.val) := by unfold edge; decide +kernel

private theorem edge45 : ∀ t : Fin 32, edge (1440 + t.val) := by unfold edge; decide +kernel

private theorem edge46 : ∀ t : Fin 32, edge (1472 + t.val) := by unfold edge; decide +kernel

private theorem edge47 : ∀ t : Fin 32, edge (1504 + t.val) := by unfold edge; decide +kernel

private theorem edge48 : ∀ t : Fin 32, edge (1536 + t.val) := by unfold edge; decide +kernel

private theorem edge49 : ∀ t : Fin 32, edge (1568 + t.val) := by unfold edge; decide +kernel

private theorem edge50 : ∀ t : Fin 32, edge (1600 + t.val) := by unfold edge; decide +kernel

private theorem edge51 : ∀ t : Fin 32, edge (1632 + t.val) := by unfold edge; decide +kernel

private theorem edge52 : ∀ t : Fin 32, edge (1664 + t.val) := by unfold edge; decide +kernel

private theorem edge53 : ∀ t : Fin 32, edge (1696 + t.val) := by unfold edge; decide +kernel

private theorem edge54 : ∀ t : Fin 32, edge (1728 + t.val) := by unfold edge; decide +kernel

private theorem edge55 : ∀ t : Fin 32, edge (1760 + t.val) := by unfold edge; decide +kernel

private theorem edge56 : ∀ t : Fin 32, edge (1792 + t.val) := by unfold edge; decide +kernel

private theorem edge57 : ∀ t : Fin 32, edge (1824 + t.val) := by unfold edge; decide +kernel

private theorem edge58 : ∀ t : Fin 32, edge (1856 + t.val) := by unfold edge; decide +kernel

private theorem edge59 : ∀ t : Fin 32, edge (1888 + t.val) := by unfold edge; decide +kernel

private theorem edge60 : ∀ t : Fin 32, edge (1920 + t.val) := by unfold edge; decide +kernel

private theorem edge61 : ∀ t : Fin 32, edge (1952 + t.val) := by unfold edge; decide +kernel

private theorem edge62 : ∀ t : Fin 32, edge (1984 + t.val) := by unfold edge; decide +kernel

private theorem edge63 : ∀ t : Fin 32, edge (2016 + t.val) := by unfold edge; decide +kernel

private theorem unitEdge (w : B) (i : Fin 11) : val w ≤ val (((1 : B) <<< i.val) ||| w) := by
  let b : Fin 64 := ⟨w.toNat / 32, by have q := w.isLt; omega⟩;
  let t : Fin 32 := Fin.ofNat 32 w.toNat
  have h : ∀ j : Fin 64, edge (32 * j.val + t.val) := by
    intro j; fin_cases j
    · exact edge0 t
    · exact edge1 t
    · exact edge2 t
    · exact edge3 t
    · exact edge4 t
    · exact edge5 t
    · exact edge6 t
    · exact edge7 t
    · exact edge8 t
    · exact edge9 t
    · exact edge10 t
    · exact edge11 t
    · exact edge12 t
    · exact edge13 t
    · exact edge14 t
    · exact edge15 t
    · exact edge16 t
    · exact edge17 t
    · exact edge18 t
    · exact edge19 t
    · exact edge20 t
    · exact edge21 t
    · exact edge22 t
    · exact edge23 t
    · exact edge24 t
    · exact edge25 t
    · exact edge26 t
    · exact edge27 t
    · exact edge28 t
    · exact edge29 t
    · exact edge30 t
    · exact edge31 t
    · exact edge32 t
    · exact edge33 t
    · exact edge34 t
    · exact edge35 t
    · exact edge36 t
    · exact edge37 t
    · exact edge38 t
    · exact edge39 t
    · exact edge40 t
    · exact edge41 t
    · exact edge42 t
    · exact edge43 t
    · exact edge44 t
    · exact edge45 t
    · exact edge46 t
    · exact edge47 t
    · exact edge48 t
    · exact edge49 t
    · exact edge50 t
    · exact edge51 t
    · exact edge52 t
    · exact edge53 t
    · exact edge54 t
    · exact edge55 t
    · exact edge56 t
    · exact edge57 t
    · exact edge58 t
    · exact edge59 t
    · exact edge60 t
    · exact edge61 t
    · exact edge62 t
    · exact edge63 t
  have eq : 32 * b.val + t.val = w.toNat := by
    change 32 * (w.toNat / 32) + w.toNat % 32 = w.toNat; omega
  have v := h b; rw [eq] at v; simpa using v i

private theorem single (i : Fin 11) (S : Finset (Fin 11)) : F S ≤ F (insert i S) := by
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h]
  · unfold F;
    rw [show addr (insert i S) = ((1 : B) <<< i.val) ||| addr S from Finset.fold_insert h];
    exact unitEdge _ _

private theorem bigger (S T : Finset (Fin 11)) (h : S ⊆ T) : F S ≤ F T := by
  have unionC (R : Finset (Fin 11)) : F S ≤ F (R ∪ S) := by
    induction R using Finset.induction_on with
    | empty => simp
    | insert i R _ ih => rw [insert_union]; exact ih.trans (single _ _)
  simpa only [union_eq_left.mpr h] using unionC T

private def nsq (n : ℕ) :=
  n.sqrt * n.sqrt != n

private theorem ns (n : ℕ) : nsq n = true ↔ ¬IsSquare n := by
  simp only [nsq, bne_iff_ne]; constructor
  · rintro ne ⟨a, rfl⟩; apply ne; rw [Nat.sqrt_eq]
  · intro h e; exact h ⟨n.sqrt, e.symm⟩

private def cutoff (k : ℕ) :=
  let n := 8 * k + 1;
  nsq n = true → val (code n) ≤ n

private theorem floor0 : ∀ i : Fin 125, cutoff (0 + i.val) := by unfold cutoff; decide +kernel

private theorem floor1 : ∀ i : Fin 125, cutoff (125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor2 : ∀ i : Fin 125, cutoff (250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor3 : ∀ i : Fin 125, cutoff (375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor4 : ∀ i : Fin 125, cutoff (500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor5 : ∀ i : Fin 125, cutoff (625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor6 : ∀ i : Fin 125, cutoff (750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor7 : ∀ i : Fin 125, cutoff (875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor8 : ∀ i : Fin 125, cutoff (1000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor9 : ∀ i : Fin 125, cutoff (1125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor10 : ∀ i : Fin 125, cutoff (1250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor11 : ∀ i : Fin 125, cutoff (1375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor12 : ∀ i : Fin 125, cutoff (1500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor13 : ∀ i : Fin 125, cutoff (1625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor14 : ∀ i : Fin 125, cutoff (1750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor15 : ∀ i : Fin 125, cutoff (1875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor16 : ∀ i : Fin 125, cutoff (2000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor17 : ∀ i : Fin 125, cutoff (2125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor18 : ∀ i : Fin 125, cutoff (2250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor19 : ∀ i : Fin 125, cutoff (2375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor20 : ∀ i : Fin 125, cutoff (2500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor21 : ∀ i : Fin 125, cutoff (2625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor22 : ∀ i : Fin 125, cutoff (2750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor23 : ∀ i : Fin 125, cutoff (2875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor24 : ∀ i : Fin 125, cutoff (3000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor25 : ∀ i : Fin 125, cutoff (3125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor26 : ∀ i : Fin 125, cutoff (3250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor27 : ∀ i : Fin 125, cutoff (3375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor28 : ∀ i : Fin 125, cutoff (3500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor29 : ∀ i : Fin 125, cutoff (3625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor30 : ∀ i : Fin 125, cutoff (3750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor31 : ∀ i : Fin 125, cutoff (3875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor32 : ∀ i : Fin 125, cutoff (4000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor33 : ∀ i : Fin 125, cutoff (4125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor34 : ∀ i : Fin 125, cutoff (4250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor35 : ∀ i : Fin 125, cutoff (4375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor36 : ∀ i : Fin 125, cutoff (4500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor37 : ∀ i : Fin 125, cutoff (4625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor38 : ∀ i : Fin 125, cutoff (4750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor39 : ∀ i : Fin 125, cutoff (4875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor40 : ∀ i : Fin 125, cutoff (5000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor41 : ∀ i : Fin 125, cutoff (5125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor42 : ∀ i : Fin 125, cutoff (5250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor43 : ∀ i : Fin 125, cutoff (5375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor44 : ∀ i : Fin 125, cutoff (5500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor45 : ∀ i : Fin 125, cutoff (5625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor46 : ∀ i : Fin 125, cutoff (5750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor47 : ∀ i : Fin 125, cutoff (5875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor48 : ∀ i : Fin 125, cutoff (6000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor49 : ∀ i : Fin 125, cutoff (6125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor50 : ∀ i : Fin 125, cutoff (6250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor51 : ∀ i : Fin 125, cutoff (6375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor52 : ∀ i : Fin 125, cutoff (6500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor53 : ∀ i : Fin 125, cutoff (6625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor54 : ∀ i : Fin 125, cutoff (6750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor55 : ∀ i : Fin 125, cutoff (6875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor56 : ∀ i : Fin 125, cutoff (7000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor57 : ∀ i : Fin 125, cutoff (7125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor58 : ∀ i : Fin 125, cutoff (7250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor59 : ∀ i : Fin 125, cutoff (7375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor60 : ∀ i : Fin 125, cutoff (7500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor61 : ∀ i : Fin 125, cutoff (7625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor62 : ∀ i : Fin 125, cutoff (7750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor63 : ∀ i : Fin 125, cutoff (7875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor64 : ∀ i : Fin 125, cutoff (8000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor65 : ∀ i : Fin 125, cutoff (8125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor66 : ∀ i : Fin 125, cutoff (8250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor67 : ∀ i : Fin 125, cutoff (8375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor68 : ∀ i : Fin 125, cutoff (8500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor69 : ∀ i : Fin 125, cutoff (8625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor70 : ∀ i : Fin 125, cutoff (8750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor71 : ∀ i : Fin 125, cutoff (8875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor72 : ∀ i : Fin 125, cutoff (9000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor73 : ∀ i : Fin 125, cutoff (9125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor74 : ∀ i : Fin 125, cutoff (9250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor75 : ∀ i : Fin 125, cutoff (9375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor76 : ∀ i : Fin 125, cutoff (9500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor77 : ∀ i : Fin 125, cutoff (9625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor78 : ∀ i : Fin 125, cutoff (9750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor79 : ∀ i : Fin 125, cutoff (9875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor80 : ∀ i : Fin 125, cutoff (10000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor81 : ∀ i : Fin 125, cutoff (10125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor82 : ∀ i : Fin 125, cutoff (10250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor83 : ∀ i : Fin 125, cutoff (10375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor84 : ∀ i : Fin 125, cutoff (10500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor85 : ∀ i : Fin 125, cutoff (10625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor86 : ∀ i : Fin 125, cutoff (10750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor87 : ∀ i : Fin 125, cutoff (10875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor88 : ∀ i : Fin 125, cutoff (11000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor89 : ∀ i : Fin 125, cutoff (11125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor90 : ∀ i : Fin 125, cutoff (11250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor91 : ∀ i : Fin 125, cutoff (11375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor92 : ∀ i : Fin 125, cutoff (11500 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor93 : ∀ i : Fin 125, cutoff (11625 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor94 : ∀ i : Fin 125, cutoff (11750 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor95 : ∀ i : Fin 125, cutoff (11875 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor96 : ∀ i : Fin 125, cutoff (12000 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor97 : ∀ i : Fin 125, cutoff (12125 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor98 : ∀ i : Fin 125, cutoff (12250 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floor99 : ∀ i : Fin 125, cutoff (12375 + i.val) := by
  unfold cutoff
  decide +kernel

private theorem floorAll (k : ℕ) (hk : k < 12500) : cutoff k := by
  let b : Fin 100 := ⟨k / 125, by omega⟩; let t : Fin 125 := Fin.ofNat 125 k;
  have h : ∀ b : Fin 100, cutoff (125 * b.val + t.val) := by
    intro i; fin_cases i
    · exact floor0 t
    · exact floor1 t
    · exact floor2 t
    · exact floor3 t
    · exact floor4 t
    · exact floor5 t
    · exact floor6 t
    · exact floor7 t
    · exact floor8 t
    · exact floor9 t
    · exact floor10 t
    · exact floor11 t
    · exact floor12 t
    · exact floor13 t
    · exact floor14 t
    · exact floor15 t
    · exact floor16 t
    · exact floor17 t
    · exact floor18 t
    · exact floor19 t
    · exact floor20 t
    · exact floor21 t
    · exact floor22 t
    · exact floor23 t
    · exact floor24 t
    · exact floor25 t
    · exact floor26 t
    · exact floor27 t
    · exact floor28 t
    · exact floor29 t
    · exact floor30 t
    · exact floor31 t
    · exact floor32 t
    · exact floor33 t
    · exact floor34 t
    · exact floor35 t
    · exact floor36 t
    · exact floor37 t
    · exact floor38 t
    · exact floor39 t
    · exact floor40 t
    · exact floor41 t
    · exact floor42 t
    · exact floor43 t
    · exact floor44 t
    · exact floor45 t
    · exact floor46 t
    · exact floor47 t
    · exact floor48 t
    · exact floor49 t
    · exact floor50 t
    · exact floor51 t
    · exact floor52 t
    · exact floor53 t
    · exact floor54 t
    · exact floor55 t
    · exact floor56 t
    · exact floor57 t
    · exact floor58 t
    · exact floor59 t
    · exact floor60 t
    · exact floor61 t
    · exact floor62 t
    · exact floor63 t
    · exact floor64 t
    · exact floor65 t
    · exact floor66 t
    · exact floor67 t
    · exact floor68 t
    · exact floor69 t
    · exact floor70 t
    · exact floor71 t
    · exact floor72 t
    · exact floor73 t
    · exact floor74 t
    · exact floor75 t
    · exact floor76 t
    · exact floor77 t
    · exact floor78 t
    · exact floor79 t
    · exact floor80 t
    · exact floor81 t
    · exact floor82 t
    · exact floor83 t
    · exact floor84 t
    · exact floor85 t
    · exact floor86 t
    · exact floor87 t
    · exact floor88 t
    · exact floor89 t
    · exact floor90 t
    · exact floor91 t
    · exact floor92 t
    · exact floor93 t
    · exact floor94 t
    · exact floor95 t
    · exact floor96 t
    · exact floor97 t
    · exact floor98 t
    · exact floor99 t
  have e : 125 * b.val + t.val = k := by change 125 * (k / 125) + k % 125 = k; omega
  exact e ▸ h b

private def witness (w : B) : Prop :=
  let n := val w;
  n ≤ 100000 → 0 < n ∧ n % 8 = 1 ∧ nsq n = true ∧ ∀ i ∈ decSet w, passes n i = true

private theorem found (w : B) : witness w :=
  (by unfold witness; decide +kernel : ∀ t : Fin 2048, witness (BitVec.ofFin t)) w.toFin

private theorem equivS (S : Finset (Fin 11)) (H : ℕ) (h : H ≤ 100000) :
    enough S H ↔ H < F S := by
  constructor
  · intro e; by_contra! v; have f := found (addr S) (le_trans v h); rw [addrEq] at f;
    obtain ⟨pos, mod, non, a⟩ := f;
    exact (ns _).mp non (e _ pos v mod (fun i hi ↦ (symbol _ _).mp (a _ hi)))
  · intro e n _ hn hh mask; by_contra ne;
    have incl : S ⊆ acceptance n := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (symbol _ _).mpr (mask i hi)⟩
    have k : n / 8 < 12500 := by omega
    have bound := floorAll (n / 8) k; have z : 8 * (n / 8) + 1 = n := by omega
    unfold cutoff at bound; rw [z] at bound;
    have f : F (acceptance n) ≤ n := bound ((ns _).mpr ne);
    exact (not_le_of_gt e) ((bigger _ _ incl).trans (f.trans hn))

private def pop (w : B) : ℕ :=
  let lookup : Array ℕ :=
    #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3,
      4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4,
      4, 5, 4, 5, 5, 6];
  lookup[w.toNat / 64]! + lookup[w.toNat % 64]!

private theorem popOK (w : B) : pop w = (decSet w).card :=
  (by decide +kernel : ∀ t : Fin 2048, pop (BitVec.ofFin t) = (decSet (BitVec.ofFin t)).card)
    w.toFin

private def winners (i : Fin 6) :=
  ((univ : Finset (Fin 2048)).filter
    (fun t ↦
      let w := BitVec.ofFin (w := 11) t;
      height i < val w ∧ pop w = sizeS i))

private def decode (t : Fin 2048) : Finset (Fin 11) :=
  decSet (BitVec.ofFin t)

private theorem dInj : Function.Injective decode := by
  intro a b h; have e := congrArg addr h
  change addr (decSet (BitVec.ofFin a)) = addr (decSet (BitVec.ofFin b)) at e;
  rw [inverse, inverse] at e; exact congrArg BitVec.toFin e

private theorem winnerOK (i : Fin 6) :
    (winners i).image decode =
      univ.filter (fun S : Finset (Fin 11) ↦ height i < F S ∧ S.card = sizeS i) := by
  ext S; simp only [mem_image, mem_filter, mem_univ, true_and]; constructor
  · rintro ⟨t, ht, rfl⟩; obtain ⟨lt, pc⟩ := (mem_filter.mp ht).2;
    change height i < val (addr (decSet _)) ∧ (decSet _).card = _; rw [inverse, ← popOK];
    exact ⟨lt, pc⟩
  · rintro ⟨a, b⟩; let t : Fin 2048 := (addr S).toFin; have z : decode t = S := addrEq S;
    refine ⟨t, mem_filter.mpr ⟨mem_univ _, ?_⟩, z⟩;
    change height i < val (addr S) ∧ pop (addr S) = _; rw [popOK, addrEq]; exact ⟨a, b⟩

set_option maxHeartbeats 1500000 in
-- Compare the minimum with every choice from the eleven testing primes.
private theorem minS (i : Fin 6) (S : Finset (Fin 11)) (h : enough S (height i)) :
    sizeS i ≤ S.card := by
  have hh : height i ≤ 100000 := (by
  decide +kernel : ∀ i : Fin 6, height i ≤ 100000) i
  have yes := (equivS _ _ hh).mp h
  have test :
    ∀ i : Fin 6,
      ∀ t : Fin 2048,
        height i < val (BitVec.ofFin (w := 11) t) → sizeS i ≤ pop (BitVec.ofFin t) :=
    by intro i; fin_cases i <;> decide +kernel
  have z := test i (addr S).toFin yes; rw [popOK, addrEq] at z; exact z

end PseudosquareTests
open PseudosquareTests

set_option maxHeartbeats 1500000 in
-- Count the minimizing subfamilies and identify the extremizers at the two largest heights.
open Classical in
/-- **Minimal prime tests excluding pseudosquares through 100000**

From $Q=\{3,5,7,11,13,17,19,23,29,31,37\}$ choose primes at which to test for a nonzero
square residue. A choice is sufficient at height $H$ if no positive nonsquare $n\le H$ with
$n\equiv1\pmod8$ passes every test. At $H=1000,5000,10000,20000,50000,100000$ the least
numbers of tests are $3,5,6,7,7,8$, with $1,18,50,91,2,6$ minimizing choices, respectively.
At 50000 the minimizers are $\{3,5,7,11,13,17,p\}$ with $p=19,23$. At 100000 they are
$\{3,5,7,11,13,17,19,31\}$, $\{3,5,7,11,13,17,23,29\}$, $\{3,5,7,11,13,23,29,31\}$,
$\{3,5,7,17,19,23,31,37\}$, $\{3,5,11,13,17,19,23,29\}$ and $\{3,7,13,17,19,23,29,37\}$.
Squares divisible by a testing prime need not pass. The conclusion concerns only these heights.

Source: Andrew Granville, *On the research contributions of Hugh C. Williams*, in *High Primes
and Misdemeanours: Lectures in Honour of the 60th Birthday of Hugh Cowie Williams*, Fields Inst.
Commun. 41, AMS, 2004, pp. 197–216, DOI 10.1090/fic/041/16 (not read; unverified);
[author manuscript](https://dms.umontreal.ca/~andrew/PDF/HCWilliams.pdf#page=9), pp. 7–9,
“The generalized sieving problem” and “Pseudosquares” (not read; unverified). The minimum
numbers of tests over all subsets of the fixed prime set are derived here. -/
public theorem minimal_prime_tests_excluding_pseudosquares_through_one_hundred_thousand :
    (∀ i : Fin 6, ∀ S : Finset (Fin 11), enough S (height i) → sizeS i ≤ S.card) ∧
      (∀ i : Fin 6,
          ((univ : Finset (Finset (Fin 11))).filter
                (fun S ↦ enough S (height i) ∧ S.card = sizeS i)).card =
            numS i) ∧
        ∀ j : Fin 2,
          let i : Fin 6 := Fin.ofNat 6 (4 + j.val);
          (univ.filter (fun S : Finset (Fin 11) ↦ enough S (height i) ∧ S.card = sizeS i)) =
            opts j := by
  have toW (i : Fin 6) :
    ((univ : Finset (Finset (Fin 11))).filter
        (fun S ↦ enough S (height i) ∧ S.card = sizeS i)) =
      (winners i).image decode := by
    rw [winnerOK]; ext S; simp only [mem_filter, mem_univ, true_and]; apply and_congr_left
    intro _;
    exact equivS _ _ ((by decide +kernel : ∀ j : Fin 6, PseudosquareTests.height j ≤ 100000) i)
  refine ⟨minS, ?_, ?_⟩
  · intro i; rw [toW, card_image_of_injective _ dInj];
    exact (by decide +kernel : ∀ i : Fin 6, (winners i).card = PseudosquareTests.numS i) i
  · intro j i; rw [toW];
    exact
      (by decide +kernel :
          ∀ j : Fin 2,
            (winners (Fin.ofNat 6 (4 + j.val))).image decode = PseudosquareTests.opts j)
        j

end MetaMathlibExt
