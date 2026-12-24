/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FriendlyContinuants
/-- **Continuant pair of a list of partial quotients.** `pair [] = (1, 0)`, and
`pair (a :: w) = (a * p + q, p)` where `(p, q) = pair w`. Read as a continued fraction,
this is the usual continuant recursion for the numerator and denominator of the finite
continued fraction with partial quotients `w`; the module proves facts about the recursion
only and does not formalize continued-fraction values. -/
public def pair : List ℕ → ℕ × ℕ
  | [] => (1,0)
  | a::w => let t:=pair w; (a*t.1+t.2,t.1)
/-- **Numerator of a list of partial quotients.** The first entry of `pair w`. -/
public def num (w : List ℕ) := (pair w).1
private lemma cop (w : List ℕ) : (pair w).1.Coprime (pair w).2 := by
  induction w with
  | nil => decide
  | cons a w ih =>
    change Nat.gcd (a*(pair w).1+(pair w).2) (pair w).1=1
    simpa [Nat.gcd_comm,Nat.gcd_add_mul_left_left,add_comm,mul_comm] using (show
      (pair w).1.gcd (pair w).2=1 from ih)
private abbrev M := Matrix (Fin 2) (Fin 2) ℕ
private def letter (a : ℕ) : M := !![a,1;1,0]
private def matrix (w : List ℕ) := (w.map letter).prod
private lemma col (w : List ℕ) : pair w=((matrix w) 0 0,(matrix w) 1 0) := by
  induction w with
  | nil => simp [matrix,pair]
  | cons a w ih =>
    rw [pair,ih]; change _=((letter a*matrix w) 0 0,(letter a*matrix w) 1 0)
    simp [letter,Matrix.mul_apply,Fin.sum_univ_succ]
private lemma rev (w : List ℕ) : matrix w.reverse=(matrix w).transpose := by
  induction w with
  | nil => simp [matrix]
  | cons a w ih =>
    have h : (letter a).transpose=letter a := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    simp only [List.reverse_cons,matrix,List.map_append,List.prod_append,List.map_cons,
      List.map_nil,List.prod_cons,List.prod_nil,mul_one,Matrix.transpose_mul,h]
    exact congrArg (fun u:M => u*letter a) ih
private lemma reversal (w : List ℕ) : num w.reverse=num w := by simp only [num,col,rev]; rfl
/-- **The word of partial quotients one and two coded by a number.** `word n k` has
length `n`, and its entries are $1$ plus the binary digits of $k$, least significant digit
first; only the lowest `n` digits are read. -/
public def word : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,k => (k%2+1)::word n (k/2)
/-- **Code of a word.** `code [a₁, …, aₙ]` is $\sum_i (a_i - 1)\,2^{i-1}$, with truncated
subtraction. On words whose entries are one or two it inverts `word`. -/
public def code : List ℕ → ℕ
  | [] => 0
  | a::w => (a-1)+2*code w
/-- **Words of ones and twos.** Every entry of `w` is $1$ or $2$. -/
public def admissible (w : List ℕ) := ∀ a∈w, a=1 ∨ a=2
private lemma representation (w : List ℕ) (h : admissible w) :
    code w<2^w.length ∧ word w.length (code w)=w := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha:=h a (by simp); have hw:=ih (fun b hb => h b (by simp [hb]))
    obtain ⟨bound,rec⟩:=hw
    have d : a-1<2 ∧ 0<a := by omega
    simp only [List.length_cons,pow_succ,code]; constructor
    · omega
    · rw [word,show (a-1+2*code w)%2+1=a by omega,show (a-1+2*code w)/2=code w by omega,rec]
private lemma inverse (n k : ℕ) (h : k < 2 ^ n) : code (word n k) = k := by
  induction n generalizing k with
  | zero => simp [word,code]; omega
  | succ n ih =>
    simp only [pow_succ] at h; rw [word,code,ih _ (by omega)]; omega
/-- **Representative of a reversal class.** `canonical n k` is the smaller of `k` and the
code of the reversal of `word n k`. -/
public def canonical (n k : ℕ) := min k (code (word n k).reverse)
/-- **Reversal classes with a given numerator.** The codes `k < 2 ^ n` that are their own
`canonical` representative and whose word `word n k` has numerator `v`. -/
public def classes (n v : ℕ) := (Finset.range (2^n)).filter
  (fun k => k=canonical n k ∧ num (word n k)=v)
/-- **Index type of the numerators at length ten.** -/
public abbrev I := Fin 415
/-- **Table of the numerators at length ten.** 415 numbers; the main theorem shows that they
are distinct and that they are exactly the `v` for which `classes 10 v` is nonempty. -/
public def values (i : I) := (#[89,123,128,129,131,144,170,175,177,178,179,181,183,185,186,
    187,188,191,192,193,194,
    196,199,207,208,209,212,233,242,247,250,253,254,257,258,263,265,266,267,269,271,273,
    274,277,281,282,283,284,286,287,288,289,290,292,293,295,297,299,301,302,303,305,307,
    308,311,312,313,317,335,337,338,343,346,347,362,363,365,367,373,374,376,377,383,387,
    389,390,391,393,394,397,398,400,401,403,406,407,409,410,413,415,417,418,419,425,426,
    430,431,432,433,434,436,437,438,443,445,446,448,449,453,455,456,457,462,463,467,468,
    473,478,482,485,487,490,493,495,498,499,503,505,507,511,513,515,545,547,551,552,556,
    559,567,570,571,574,575,578,579,582,583,587,592,593,597,599,601,606,608,611,612,613,
    614,615,616,617,618,619,620,622,623,625,626,627,628,632,633,634,635,637,639,640,641,
    642,643,646,647,649,653,654,657,658,660,663,665,669,670,671,673,678,680,683,685,687,
    691,693,695,697,698,702,703,705,714,715,718,719,721,722,727,732,733,734,737,738,741,
    743,745,747,750,755,765,797,802,811,812,818,829,857,865,867,877,884,885,886,892,898,
    899,900,901,903,907,911,915,919,920,934,938,941,943,947,948,949,952,953,955,957,959,
    961,965,966,967,971,972,973,982,983,985,986,987,988,989,993,997,1002,1007,1010,1011,
    1019,1021,1026,1034,1037,1043,1045,1049,1053,1055,1057,1061,1062,1063,1064,1065,1073,
    1075,1077,1078,1083,1084,1090,1093,1097,1098,1102,1103,1105,1106,1115,1117,1118,1120,
    1127,1130,1142,1253,1273,1277,1369,1379,1383,1385,1389,1393,1397,1403,1405,1412,1417,
    1427,1430,1432,1463,1475,1477,1478,1480,1492,1519,1531,1533,1537,1538,1549,1557,1559,
    1562,1565,1567,1576,1589,1603,1617,1619,1623,1628,1630,1637,1642,1647,1648,1649,1654,
    1657,1658,1673,1678,1682,1702,1970,2139,2168,2173,2174,2175,2180,2209,2371,2378,2379,
    2386,2393,2396,2405,2419,2431,2437,2439,2441,2477,2518,2522,2523,2547,3363,3701,3711,
    3713,3771,5741]:Array ℕ)[i.val]!
private def entry (i : I) := (#[([0]:List ℕ),([2]:List ℕ),([8]:List ℕ),([16]:List ℕ),
    ([4]:List ℕ),([1]:List ℕ),
    ([258]:List ℕ),([10]:List ℕ),([66]:List ℕ),([34]:List ℕ),([18]:List ℕ),([130]:List ℕ),
    ([40]:List ℕ),([72]:List ℕ),([6]:List ℕ),([20]:List ℕ),([68]:List ℕ),([36]:List ℕ),
    ([24]:List ℕ),([132]:List ℕ),([48]:List ℕ),([12]:List ℕ),([257]:List ℕ),
    ([5,65]:List ℕ),([17]:List ℕ),([9,33]:List ℕ),([3,129]:List ℕ),([513]:List ℕ),
    ([266]:List ℕ),([274]:List ℕ),([42]:List ℕ),([74]:List ℕ),([82]:List ℕ),
    ([138,262]:List ℕ),([162]:List ℕ),([26]:List ℕ),([84,98,146]:List ℕ),([22]:List ℕ),
    ([70]:List ℕ),([50]:List ℕ),([38,194]:List ℕ),([88]:List ℕ),([134]:List ℕ),
    ([14,148]:List ℕ),([44]:List ℕ),([52]:List ℕ),([76,321]:List ℕ),([100]:List ℕ),
    ([261]:List ℕ),([56,273]:List ℕ),([140]:List ℕ),([265]:List ℕ),([289]:List ℕ),
    ([28]:List ℕ),([259]:List ℕ),([21,81]:List ℕ),([69]:List ℕ),([41]:List ℕ),
    ([385]:List ℕ),([37,73]:List ℕ),([11,161]:List ℕ),([67,133]:List ℕ),([35,137]:List ℕ),
    ([19,145]:List ℕ),([13,97]:List ℕ),([131]:List ℕ),([25,49]:List ℕ),([7,193]:List ℕ),
    ([517]:List ℕ),([529]:List ℕ),([521]:List ℕ),([515]:List ℕ),([330]:List ℕ),
    ([298]:List ℕ),([170]:List ℕ),([282]:List ℕ),([326]:List ℕ),([278]:List ℕ),
    ([106,306]:List ℕ),([90]:List ℕ),([294]:List ℕ),([86]:List ℕ),([270]:List ℕ),
    ([202]:List ℕ),([154,390]:List ℕ),([210]:List ℕ),([178]:List ℕ),([58,166]:List ℕ),
    ([150]:List ℕ),([46]:List ℕ),([114]:List ℕ),([78]:List ℕ),([54]:List ℕ),
    ([102,226,337]:List ℕ),([325]:List ℕ),([142,172,277]:List ℕ),([198]:List ℕ),
    ([180]:List ℕ),([30,329]:List ℕ),([92,297]:List ℕ),([116,323]:List ℕ),([85]:List ℕ),
    ([108,267,293]:List ℕ),([120,275]:List ℕ),([291,353]:List ℕ),([269]:List ℕ),
    ([417]:List ℕ),([156,281]:List ℕ),([43,169,204,389]:List ℕ),([305]:List ℕ),
    ([393]:List ℕ),([60,83,149,401]:List ℕ),([75,165,263]:List ℕ),([387]:List ℕ),
    ([53,89,139,163]:List ℕ),([45,105]:List ℕ),([449]:List ℕ),([77,101]:List ℕ),
    ([23,209]:List ℕ),([27,71,177,197]:List ℕ),([147]:List ℕ),([99,141]:List ℕ),
    ([39,201]:List ℕ),([29,51,113,153]:List ℕ),([135,195]:List ℕ),([57]:List ℕ),
    ([15,225]:List ℕ),([533]:List ℕ),([553,645]:List ℕ),([581]:List ℕ),([549]:List ℕ),
    ([523]:List ℕ),([585,643]:List ℕ),([547]:List ℕ),([579]:List ℕ),([531]:List ℕ),
    ([525]:List ℕ),([561,771]:List ℕ),([537]:List ℕ),([346]:List ℕ),([519]:List ℕ),
    ([342]:List ℕ),([314]:List ℕ),([334]:List ℕ),([302]:List ℕ),([358]:List ℕ),
    ([310]:List ℕ),([406]:List ℕ),([234]:List ℕ),([286]:List ℕ),([186,341]:List ℕ),
    ([218]:List ℕ),([174]:List ℕ),([398]:List ℕ),([214]:List ℕ),([122]:List ℕ),
    ([182]:List ℕ),([94]:List ℕ),([110]:List ℕ),([118]:List ℕ),([339]:List ℕ),
    ([331]:List ℕ),([299]:List ℕ),([242]:List ℕ),([345]:List ℕ),([158,361]:List ℕ),
    ([206]:List ℕ),([230]:List ℕ),([333]:List ℕ),([357]:List ℕ),([425]:List ℕ),
    ([309]:List ℕ),([62]:List ℕ),([301]:List ℕ),([405]:List ℕ),([327]:List ℕ),
    ([421]:List ℕ),([279]:List ℕ),([355]:List ℕ),([171]:List ℕ),([283]:List ℕ),
    ([395]:List ℕ),([419]:List ℕ),([369]:List ℕ),([188]:List ℕ),([220]:List ℕ),
    ([285]:List ℕ),([465]:List ℕ),([295]:List ℕ),([87,213,307]:List ℕ),([453]:List ℕ),
    ([107,173]:List ℕ),([91,124,181,403,433]:List ℕ),([313,397]:List ℕ),([457]:List ℕ),
    ([271]:List ℕ),([409]:List ℕ),([93,117]:List ℕ),([451]:List ℕ),([391]:List ℕ),
    ([109]:List ℕ),([481]:List ℕ),([167,203]:List ℕ),([151,211]:List ℕ),
    ([155,179]:List ℕ),([47,233]:List ℕ),([59,185]:List ℕ),([55,79,217,229,597]:List ℕ),
    ([115,157]:List ℕ),([103,205]:List ℕ),([661]:List ℕ),([61,121]:List ℕ),
    ([143,227]:List ℕ),([199]:List ℕ),([555]:List ℕ),([675]:List ℕ),([651]:List ℕ),
    ([31,241]:List ℕ),([595]:List ℕ),([587]:List ℕ),([565]:List ℕ),([557]:List ℕ),
    ([659]:List ℕ),([653,779]:List ℕ),([601]:List ℕ),([613]:List ℕ),([589,787]:List ℕ),
    ([535]:List ℕ),([539]:List ℕ),([647]:List ℕ),([707]:List ℕ),([583]:List ℕ),
    ([551,611]:List ℕ),([563]:List ℕ),([541]:List ℕ),([569,775]:List ℕ),([527]:List ℕ),
    ([378]:List ℕ),([350]:List ℕ),([366]:List ℕ),([374]:List ℕ),([430]:List ℕ),
    ([438]:List ℕ),([318]:List ℕ),([462]:List ℕ),([414]:List ℕ),([343]:List ℕ),
    ([347]:List ℕ),([363]:List ℕ),([250]:List ℕ),([427]:List ℕ),([190]:List ℕ),
    ([349]:List ℕ),([238]:List ℕ),([222,373]:List ℕ),([246]:List ℕ),([469]:List ℕ),
    ([365]:List ℕ),([126]:List ℕ),([429]:List ℕ),([437]:List ℕ),([335]:List ℕ),
    ([371]:List ℕ),([303,359]:List ℕ),([315]:List ℕ),([311,459]:List ℕ),([467]:List ℕ),
    ([377]:List ℕ),([407]:List ℕ),([423]:List ℕ),([411]:List ℕ),([435]:List ℕ),
    ([489]:List ℕ),([317]:List ℕ),([473]:List ℕ),([485]:List ℕ),([441]:List ℕ),
    ([461]:List ℕ),([413]:List ℕ),([287]:List ℕ),([175,235]:List ℕ),([483]:List ℕ),
    ([252,455]:List ℕ),([215]:List ℕ),([399]:List ℕ),([187]:List ℕ),([683]:List ℕ),
    ([183,219]:List ℕ),([497]:List ℕ),([95,245]:List ℕ),([123,189]:List ℕ),
    ([119,221]:List ℕ),([111,237]:List ℕ),([685]:List ℕ),([693]:List ℕ),([125]:List ℕ),
    ([811]:List ℕ),([843]:List ℕ),([159,243]:List ℕ),([207,231]:List ℕ),([599]:List ℕ),
    ([619]:List ℕ),([63,249]:List ℕ),([603,679]:List ℕ),([663]:List ℕ),([691]:List ℕ),
    ([715]:List ℕ),([667]:List ℕ),([723]:List ℕ),([629]:List ℕ),([605]:List ℕ),
    ([839]:List ℕ),([791]:List ℕ),([669,795]:List ℕ),([621]:List ℕ),([717]:List ℕ),
    ([559]:List ℕ),([571]:List ℕ),([655]:List ℕ),([567,739]:List ℕ),([807]:List ℕ),
    ([819]:List ℕ),([711]:List ℕ),([591]:List ℕ),([627]:List ℕ),([573]:List ℕ),
    ([615]:List ℕ),([783]:List ℕ),([633,903]:List ℕ),([543]:List ℕ),([382]:List ℕ),
    ([478]:List ℕ),([446]:List ℕ),([351]:List ℕ),([379]:List ℕ),([375]:List ℕ),
    ([367]:List ℕ),([491]:List ℕ),([254,471]:List ℕ),([431]:List ℕ),([475]:List ℕ),
    ([381,443]:List ℕ),([439]:List ℕ),([501]:List ℕ),([477]:List ℕ),([493]:List ℕ),
    ([445]:List ℕ),([319]:List ℕ),([499]:List ℕ),([463]:List ℕ),([487]:List ℕ),
    ([415]:List ℕ),([505]:List ℕ),([855]:List ℕ),([859]:List ℕ),([191,251]:List ℕ),
    ([239]:List ℕ),([223,247]:List ℕ),([687]:List ℕ),([747]:List ℕ),([699]:List ℕ),
    ([127,253]:List ℕ),([727]:List ℕ),([695]:List ℕ),([731]:List ℕ),([701]:List ℕ),
    ([733]:List ℕ),([847]:List ℕ),([815]:List ℕ),([827,919]:List ℕ),([871]:List ℕ),
    ([823]:List ℕ),([607]:List ℕ),([635]:List ℕ),([631]:List ℕ),([623]:List ℕ),
    ([671]:List ℕ),([755]:List ℕ),([743]:List ℕ),([719]:List ℕ),([637]:List ℕ),
    ([799]:List ℕ),([911]:List ℕ),([575]:List ℕ),([510]:List ℕ),([383]:List ℕ),
    ([507]:List ℕ),([479]:List ℕ),([495]:List ℕ),([503]:List ℕ),([447]:List ℕ),
    ([509]:List ℕ),([863]:List ℕ),([255]:List ℕ),([943]:List ℕ),([891]:List ℕ),
    ([887]:List ℕ),([879]:List ℕ),([951]:List ℕ),([703]:List ℕ),([763]:List ℕ),
    ([751]:List ℕ),([759]:List ℕ),([735]:List ℕ),([765]:List ℕ),([831]:List ℕ),
    ([975]:List ℕ),([927]:List ℕ),([639]:List ℕ),([511]:List ℕ),([895]:List ℕ),
    ([991]:List ℕ),([959]:List ℕ),([767]:List ℕ),([1023]:List ℕ)]:Array (List ℕ))[i.val]!
private def locate (k : Fin 1024) : I := (#[0,5,1,26,4,23,14,67,2,25,7,60,21,64,43,126,3,24,
    10,63,15,55,37,118,18,66,35,119,53,
    123,98,217,3,25,9,62,17,59,40,122,12,57,30,108,44,115,89,205,20,66,39,123,45,114,92,
    207,49,125,87,206,111,211,172,302,2,23,8,61,16,56,38,119,13,59,31,112,46,117,91,207,
    12,55,32,111,36,101,81,189,41,114,79,192,99,197,157,289,18,64,36,121,47,117,93,209,41,
    115,78,191,102,200,158,292,49,123,90,208,100,197,159,291,103,211,155,290,192,295,258,
    361,4,26,11,65,19,61,42,124,16,62,33,114,50,121,95,212,17,63,36,120,43,111,88,203,47,
    123,84,204,107,208,165,298,15,60,34,114,43,112,87,202,36,108,74,179,95,191,152,280,45,
    119,86,204,97,192,156,287,100,206,150,285,184,290,251,355,21,67,40,124,50,119,96,213,
    46,122,83,202,108,209,166,299,44,118,85,203,95,189,154,283,102,207,151,287,185,291,
    254,357,53,126,93,212,107,207,167,299,99,205,148,280,185,292,253,356,111,217,163,298,
    184,289,255,357,192,302,249,355,282,361,338,393,1,22,6,54,11,48,33,112,8,51,28,102,40,
    105,82,195,9,49,29,103,34,95,77,177,36,107,75,180,93,186,149,279,10,52,29,104,36,102,
    80,188,32,99,73,162,85,173,144,263,39,109,78,189,86,171,146,265,90,193,142,264,163,
    273,243,347,7,46,28,100,33,94,76,175,31,98,72,161,83,168,143,261,30,93,73,160,74,150,
    141,246,78,164,139,247,148,252,238,333,35,104,75,178,84,169,145,263,79,165,139,248,
    151,257,239,336,87,183,142,262,150,254,240,335,155,267,237,334,249,341,330,385,14,58,
    33,113,42,108,84,199,38,110,76,181,96,193,153,284,40,111,80,192,87,174,147,268,93,196,
    145,270,167,278,245,351,37,106,77,182,88,176,147,269,81,170,141,250,154,259,241,339,
    92,192,146,271,156,260,242,342,159,276,240,341,255,346,332,390,43,116,82,198,95,190,
    153,282,91,194,143,265,166,277,244,349,89,187,144,266,152,256,241,338,158,274,239,340,
    253,344,331,387,98,201,149,281,165,275,245,350,157,272,238,337,254,345,331,388,172,
    288,243,348,251,343,332,389,258,352,330,386,338,391,384,409,5,27,22,71,26,68,58,140,
    23,70,46,131,67,136,116,236,25,69,52,135,60,127,106,227,64,138,104,228,126,234,201,
    329,24,69,49,133,63,130,111,232,55,128,93,214,118,221,187,316,66,137,109,233,119,220,
    192,319,123,235,183,317,217,325,288,383,25,70,51,134,62,129,110,231,59,132,98,219,122,
    226,194,323,57,128,99,218,108,207,170,300,115,224,165,303,205,310,272,372,66,138,107,
    232,123,225,196,326,114,224,164,301,207,314,274,375,125,235,193,324,206,309,276,374,
    211,328,267,373,302,380,352,408,23,68,48,132,61,128,108,229,56,129,94,216,119,223,190,
    318,59,130,102,222,112,210,176,304,117,225,169,307,207,313,275,376,55,127,95,215,111,
    210,174,303,101,207,150,286,189,293,256,358,114,220,171,305,192,294,260,363,197,309,
    254,360,289,365,343,399,64,136,105,230,121,223,193,322,117,226,168,306,209,315,277,
    379,115,221,173,308,191,293,259,362,200,314,257,364,292,366,345,403,123,234,186,319,
    208,313,278,378,197,310,252,359,291,366,344,401,211,325,273,377,290,365,346,402,295,
    380,341,400,361,404,391,413,26,71,54,137,65,132,113,235,61,134,100,223,124,230,198,
    327,62,133,104,226,114,215,182,312,121,232,178,313,212,319,281,381,63,135,103,226,120,
    222,192,320,111,218,160,296,203,308,266,368,123,233,189,321,204,305,271,371,208,324,
    262,369,298,377,348,405,60,131,102,223,114,216,181,311,112,219,161,297,202,306,265,
    367,108,214,162,296,179,286,250,353,191,301,248,354,280,359,337,392,119,228,180,313,
    204,307,270,370,192,303,247,354,287,364,340,397,206,317,264,369,285,360,341,396,290,
    373,334,395,355,400,386,410,67,140,112,235,124,229,199,328,119,231,175,311,213,322,
    282,382,122,232,188,320,202,303,269,369,209,326,263,370,299,378,350,407,118,227,177,
    312,203,304,268,369,189,300,246,353,283,362,338,394,207,319,265,371,287,363,342,398,
    291,374,335,396,357,402,389,412,126,236,195,327,212,318,284,382,207,323,261,367,299,
    379,349,406,205,316,263,368,280,358,339,394,292,375,336,397,356,401,388,411,217,329,
    279,381,298,376,351,407,289,372,333,392,357,403,387,411,302,383,347,405,355,399,390,
    412,361,408,385,410,393,413,409,414]:Array I)[k.val]!
private lemma idValue (k : Fin 1024) : values (locate k)=num (word 10 k.val) ∧
    (k.val=canonical 10 k.val → k.val∈entry (locate k)) :=
  (by decide +kernel : ∀ k : Fin 1024, values (locate k)=num (word 10 k.val) ∧
    (k.val=canonical 10 k.val → k.val∈entry (locate k))) k
private lemma indexInj : Function.Injective values := by
  have h := (by decide +kernel : (List.ofFn values).Nodup)
  exact List.nodup_ofFn.mp h
private lemma groupEq (i : I) : classes 10 (values i)=(entry i).toFinset := by
  ext k; simp only [classes,Finset.mem_filter,Finset.mem_range,List.mem_toFinset]; constructor
  · rintro ⟨hk,can,v⟩; let j : Fin 1024 := ⟨k,hk⟩; have q:=idValue j
    have e : locate j=i := indexInj (q.1.trans v); rw [←e]; exact q.2 can
  · exact (by decide +kernel : ∀ i : I, ∀ k∈entry i,
      k<2^10 ∧ k=canonical 10 k ∧ num (word 10 k)=values i) i k
private lemma covers (v : ℕ) : (classes 10 v).Nonempty ↔ ∃ i, values i=v := by
  constructor
  · rintro ⟨k,hk⟩; obtain ⟨bound,_,e⟩:=Finset.mem_filter.mp hk
    let j : Fin 1024 := ⟨k,Finset.mem_range.mp bound⟩; exact ⟨locate j,(idValue j).1.trans e⟩
  · rintro ⟨i,rfl⟩; rw [groupEq]; exact (by decide +kernel : ∀ i : I, (entry i).toFinset.Nonempty) i
/-- **Class-count histogram at length ten.** The values $324, 78, 6, 5, 2$; the main
theorem shows that `histogram j` numerators of the table have exactly $j+1$ reversal
classes. -/
public def histogram : Fin 5 → ℕ := ![324,78,6,5,2]
private lemma hist (j : Fin 5) : (Finset.univ.filter (fun i : I => (classes 10
    (values i)).card=j.val+1)).card=histogram j := by
  simp_rw [groupEq]; exact (by decide +kernel : ∀ j : Fin 5,
    (Finset.univ.filter fun i : I => (entry i).toFinset.card=j.val+1).card=histogram j) j
end FriendlyContinuants
open FriendlyContinuants

/-- **Equal numerators of continued fractions with ten partial quotients one or two.**
For finite regular continued fractions whose partial quotients are all one or two,
reversing the order preserves the numerator. Up to length four, reversal explains all
equalities. At length five the first further equality occurs at 19, from $11122$ and
$11212$. At length ten the 1024 words give 528 reversal classes and 415 different
numerators. Exactly $324,78,6,5,2$ numerators have respectively $1,2,3,4,5$ classes.
Only 647 and 683 have five. Each numerator is taken in lowest terms.

Source: The underlying problem is posed as an exercise in Joseph H. Silverman,
  *A Friendly Introduction to Number Theory*, 4th edition, online supplement,
[ch. 47, Table 47.2 and exercise 47.9, pp. 417 and 424](https://www.math.brown.edu/johsilve/frintonlinechapters.pdf#page=15). -/
public theorem equal_numerators_of_continued_fractions_with_ten_digits_one_or_two :
    (∀ w : List ℕ, (pair w).1.Coprime (pair w).2 ∧ num w.reverse=num w) ∧
    (∀ w : List ℕ, admissible w → code w<2^w.length ∧ word w.length (code w)=w) ∧
    (∀ n k : ℕ, k<2^n → code (word n k)=k) ∧
    (∀ (n : Fin 5) (j k : Fin (2^n.val)), num (word n.val j.val)=num (word n.val k.val) →
      canonical n.val j.val=canonical n.val k.val) ∧
    (classes 5 19={3,5}) ∧
    (∀ j k : Fin 32, num (word 5 j.val)=num (word 5 k.val) → canonical 5 j.val≠canonical 5 k.val →
      num (word 5 j.val)=19) ∧ Function.Injective values ∧
    (∀ v : ℕ, (classes 10 v).Nonempty ↔ ∃ i, values i=v) ∧
    (Finset.univ.filter (fun k : Fin 1024 => k.val=canonical 10 k.val)).card=528 ∧
    (∀ j : Fin 5, (Finset.univ.filter (fun i : I => (classes 10
      (values i)).card=j.val+1)).card=histogram j) ∧
    (∀ i : I, (classes 10 (values i)).card≤5 ∧ ((classes 10 (values i)).card=5 ↔ values i=647 ∨
      values i=683)) := by
  refine ⟨fun w => ⟨cop w,reversal w⟩,representation,inverse,by decide +kernel,by decide +kernel,
    by decide +kernel,indexInj,covers,by decide +kernel,hist,?_⟩
  intro i; rw [groupEq]; exact (by decide +kernel : ∀ i : I,(entry i).toFinset.card≤5 ∧
    ((entry i).toFinset.card=5 ↔ values i=647 ∨ values i=683)) i
end MetaMathlibExt
