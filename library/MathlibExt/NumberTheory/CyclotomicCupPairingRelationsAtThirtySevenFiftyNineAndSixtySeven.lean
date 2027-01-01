/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# A finite Steinberg relation for three cyclotomic cup products
-/
namespace FiniteCyclotomicCups
open Finset
private def p (t : Fin 3) : ℕ :=
  ![37, 59, 67] t

private def k (t : Fin 3) : ℕ :=
  ![32, 44, 58] t

private def m (t : Fin 3) : ℕ :=
  ![(18 : ℕ), 29, 33] t

private instance instCupWidthNonzero (t : Fin 3) : NeZero (m t) :=
  ⟨by fin_cases t <;> decide⟩

private abbrev I (t : Fin 3) :=
  Fin (m t)

private abbrev K (t : Fin 3) :=
  ZMod (p t)

private instance instCyclotomicPrime (t : Fin 3) : Fact (p t).Prime :=
  ⟨by fin_cases t <;> decide⟩

private def opp (t : Fin 3) (i : I t) : I t :=
  ⟨(k t / 2 + m t - 1 - i.val) % (m t), Nat.mod_lt _ (by fin_cases t <;> decide)⟩

private def L (t : Fin 3) (i : I t) (a : K t) : K t :=
  a ^ ((2 * m t - 2 * i.val) % (2 * m t))

private def rel (t : Fin 3) (b : K t) (i : I t) : K t :=
  (L t i 2 + L t i (1 + b) - 1 - L t i (2 * (1 + b))) *
    (L t (opp t i) b + L t (opp t i) (1 + b) - L t (opp t i) (2 * (1 + b)))

private def dot {t : Fin 3} (a b : I t → K t) : K t :=
  ∑ i, a i * b i

private def cond (t : Fin 3) (x : I t → K t) : Prop :=
  (∀ i, x i + x (opp t i) = 0) ∧
    ∀ b : Fin (p t - 2), dot (rel t ((b.val : K t) + 1)) x = 0

private def unpack {t : Fin 3} (n : ℕ) (i : I t) : K t :=
  (n / 128 ^ i.val % 128 : ℕ)

private def result (t : Fin 3) : ℕ :=
  ![17338543030203188395625729738231778561,
      3235331031796432325719239617093260480797529903904975074186881,
      1761492914914731680475548579821975107382753861071253966398721960285825]
    t

private def codes (t : Fin 3) : ℕ :=
  ![17410752266197809338076992557660799104,
      4654730374250612845037582349146766792447633781995677155360896,
      1358183589518124669752141391450388278024581884890051725424346208960640]
    t

private def coeffs (t : Fin 3) (r : I t) : ℕ :=
  match t with
  | 0 =>
    ![1, 8126399430187730241533949491881805210, 16632027817871427783714545766874071040,
        17415335152099277942997544291811917988, 16750356982344865950306676798780658177,
        3443182805644740437442666396721185059, 10723189563391770019793461992432370463,
        18023609058016944348789518504548401570, 6760736564177392557079508528417526019,
        14061156058802566886004070396449050502, 21341162816549596468354307440253325698,
        8032487741538800731878920577911914660, 7369010470095058962799425147384517121,
        8152317804322909122082423672056020992, 16657946192006606664263019947046210827,
        164, 3349521812462577910345472582088903947,
        21434823809731759004674868893693871514]
      r
  | 1 =>
    ![1, 2045900817502757921441103768939464474619885271509783959471917,
        325651392023190280784619543078548152058847814050788083127061,
        1525565167360551645850177407038841503630922826957250225770142,
        947857114946732827184690298400767737180663799204202496415374,
        238561248127031106430339789017846767711779292077200283061283,
        928412429561785770323913466172757897165308485669929225526021,
        4529752199885254032071659625677664575935297639340457109225472,
        525015352124318658642726610483329713020221952697169181722032,
        2333760309240511741053882827447617884561346991065750024601913,
        2750512844788004055442975305959428394393685994371941799729671,
        3221729335450133031610616092347884585210026686351368880669620,
        3638481870997625345999708570859695094892430553826449420262530,
        5447226828113818427768411679077251447413532965115171323385867,
        1442489980352883054339478663882916584498448127157440579026944,
        5043829750676351316729677932134555073371460548506612597998262,
        5733680932111105980623251609289466211740817661198679797010840,
        5024385065291404259868901099906545242271933154067313896884013,
        4446677012877585441203413991268471475821674126314232076226333,
        5646590788214946806268971855228764827393749139220693952531110,
        3926341362735379165612487629367848504832711681761698074105486, 186,
        3353880113483287946926710037788153128191211758502554483675163,
        204934039760835690392149929447898756582703327472680161267104,
        5164510414378710726078918934700275727440569930074347742385679,
        1216944576219100225436835077160960,
        807731765859426278740674544025681321333295030498785250215852,
        5767308140477301396661441468859416698749972196559351670542363,
        2618362066754849140126881360519158729378224592393053422554528]
      r
  | 2 =>
    ![1, 28495928671975665894313825451754434488973294383983286571274368404269,
        1189474812669998169257604221103678529009237634497669642133578973286054,
        1546201893491609364532204735080967124546202359299800884821760647628216,
        1415083363863416163179167823003472148518585952694461023256284435120128,
        1571968903166754367429581415106241988703791715175613810233451178052143,
        1251763386977230339977900685885594379200035836864726673729288757953214,
        929978683032010536281222284176072489041673812331558666553719261551881,
        1172366492495727708193929555146848618553972821986963396547903545004829,
        1173271274933154919620857537263648674520600290185712926940931165395471,
        788433713670625633744876989932461785162477037201892890385201674551617,
        13919982497950917055686263281832781310042619292517961051892913099930,
        459878044432598280199824018532323642920833429510927073640327286033197,
        1105588831296397055688328488912502820567466464050901037841895550715193,
        1379203853048313588828413087449088,
        714950559392452447296429947199940901142394941258273732878120841600138,
        1360661346256251222784934417580120078788713539028269210489864728729238,
        302981439234992652518710603170948846449010164337283070487922969897,
        1032105677018223869239881446179981936547067445483586811163749850636418,
        647268115755694583363900898848795047188944202474585378049428462421940,
        648172898193121794790828880965595103155571670672163540193775526284966,
        890560707656838966703536151936371232667870680327554291014698466542778,
        568776003711619163006857750226849342509508655794391040203303411982085,
        248570487522095135555177021006201733005752777483503903140589084972948,
        405456026825433339805590613108971573190958539964656690113374155948032,
        274337497197240138452553701031476597163342133359316828547881837321227,
        631064577966280606693290763611640456280942651926590844388676956279581,
        1792043462016873837090444610660689287220571198275134426798367848126102, 194,
        894369691361044492692415621887248680397803466947647363325257842974850,
        463032605239811702275828230524733821790519710567774456675155366008216,
        1357506785449037800708930205587710564533022674549279708598016990678059,
        926169699327805010292342814225195046504037884246293150716080161587521]
      r

private def v (t : Fin 3) : I t → K t :=
  unpack (result t)

private def rowCode (t : Fin 3) (r : I t) : ℕ :=
  codes t / 128 ^ r.val % 128

private def sel (t : Fin 3) (r i : I t) : K t :=
  let c := rowCode t r
  if c = 0 then (if i.val = 0 then 1 else 0)
  else
    if hi : c ≤ m t then
      let j : I t := ⟨c - 1, by have e := i.isLt; omega⟩
      (if i = j then 1 else 0) + (if i = opp t j then 1 else 0)
    else rel t ((c - m t : ℕ) : K t) i

private def zeroI (t : Fin 3) : I t :=
  ⟨0, by fin_cases t <;> decide⟩

private lemma selection (t : Fin 3) (r : I t) (x : I t → K t) (h : cond t x) :
    dot (sel t r) x = (if rowCode t r = 0 then x (zeroI t) else 0) := by
  let c := rowCode t r
  have hmax : c ≤ m t + p t - 2 :=
    (by decide +kernel : ∀ t : Fin 3, ∀ r : I t, rowCode t r ≤ m t + p t - 2) t r
  by_cases h0 : c = 0
  · have zero : sel t r = fun i => if i = zeroI t then 1 else 0 := by
      funext i
      dsimp [sel]; rw [ite_eq_left (show rowCode t r = 0 from h0)]; congr 1
      exact propext (Fin.ext_iff (a := i) (b := zeroI t)).symm
    rw [zero, dot, ite_eq_left h0]; simp [ite_mul]
  · rw [ite_eq_right h0]; by_cases hi : c ≤ m t
    · let j : I t := ⟨c - 1, by have e := r.isLt; omega⟩
      have z :
        sel t r = fun i => (if i = j then 1 else 0) + (if i = opp t j then 1 else 0) := by
        funext i; dsimp only [sel]; rw [ite_eq_right h0, dite_eq_left hi]
      rw [z, dot]; simpa [add_mul, ite_mul, sum_add_distrib] using h.1 j
    · let b : Fin (p t - 2) := ⟨c - m t - 1, by omega⟩
      have bval : (b.val : K t) + 1 = ((c - m t : ℕ) : K t) := by
        rw [← Nat.cast_one, ← Nat.cast_add]; congr 1; dsimp [b]; omega
      have e : sel t r = rel t ((b.val : K t) + 1) := by
        funext i; unfold sel
        rw [ite_eq_right h0, dite_eq_right hi, bval]
      rw [e]; exact h.2 b

private def lin (t : Fin 3) (i : I t) : I t → K t :=
  unpack (coeffs t i)

private lemma dual0x0 (j : I 0) : (∑ r, lin 0 0 r * sel 0 r j) = if j = 0 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 0 r * sel 0 r j) = if j = 0 then 1 else 0) j

private lemma dual0x1 (j : I 0) : (∑ r, lin 0 1 r * sel 0 r j) = if j = 1 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 1 r * sel 0 r j) = if j = 1 then 1 else 0) j

private lemma dual0x2 (j : I 0) : (∑ r, lin 0 2 r * sel 0 r j) = if j = 2 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 2 r * sel 0 r j) = if j = 2 then 1 else 0) j

private lemma dual0x3 (j : I 0) : (∑ r, lin 0 3 r * sel 0 r j) = if j = 3 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 3 r * sel 0 r j) = if j = 3 then 1 else 0) j

private lemma dual0x4 (j : I 0) : (∑ r, lin 0 4 r * sel 0 r j) = if j = 4 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 4 r * sel 0 r j) = if j = 4 then 1 else 0) j

private lemma dual0x5 (j : I 0) : (∑ r, lin 0 5 r * sel 0 r j) = if j = 5 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 5 r * sel 0 r j) = if j = 5 then 1 else 0) j

private lemma dual0x6 (j : I 0) : (∑ r, lin 0 6 r * sel 0 r j) = if j = 6 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 6 r * sel 0 r j) = if j = 6 then 1 else 0) j

private lemma dual0x7 (j : I 0) : (∑ r, lin 0 7 r * sel 0 r j) = if j = 7 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 7 r * sel 0 r j) = if j = 7 then 1 else 0) j

private lemma dual0x8 (j : I 0) : (∑ r, lin 0 8 r * sel 0 r j) = if j = 8 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 8 r * sel 0 r j) = if j = 8 then 1 else 0) j

private lemma dual0x9 (j : I 0) : (∑ r, lin 0 9 r * sel 0 r j) = if j = 9 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 9 r * sel 0 r j) = if j = 9 then 1 else 0) j

private lemma dual0x10 (j : I 0) :
    (∑ r, lin 0 10 r * sel 0 r j) = if j = 10 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 10 r * sel 0 r j) = if j = 10 then 1 else 0)
    j

private lemma dual0x11 (j : I 0) :
    (∑ r, lin 0 11 r * sel 0 r j) = if j = 11 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 11 r * sel 0 r j) = if j = 11 then 1 else 0)
    j

private lemma dual0x12 (j : I 0) :
    (∑ r, lin 0 12 r * sel 0 r j) = if j = 12 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 12 r * sel 0 r j) = if j = 12 then 1 else 0)
    j

private lemma dual0x13 (j : I 0) :
    (∑ r, lin 0 13 r * sel 0 r j) = if j = 13 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 13 r * sel 0 r j) = if j = 13 then 1 else 0)
    j

private lemma dual0x14 (j : I 0) :
    (∑ r, lin 0 14 r * sel 0 r j) = if j = 14 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 14 r * sel 0 r j) = if j = 14 then 1 else 0)
    j

private lemma dual0x15 (j : I 0) :
    (∑ r, lin 0 15 r * sel 0 r j) = if j = 15 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 15 r * sel 0 r j) = if j = 15 then 1 else 0)
    j

private lemma dual0x16 (j : I 0) :
    (∑ r, lin 0 16 r * sel 0 r j) = if j = 16 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 16 r * sel 0 r j) = if j = 16 then 1 else 0)
    j

private lemma dual0x17 (j : I 0) :
    (∑ r, lin 0 17 r * sel 0 r j) = if j = 17 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 0, (∑ r, lin 0 17 r * sel 0 r j) = if j = 17 then 1 else 0)
    j

private lemma dual1x0 (j : I 1) : (∑ r, lin 1 0 r * sel 1 r j) = if j = 0 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 0 r * sel 1 r j) = if j = 0 then 1 else 0) j

private lemma dual1x1 (j : I 1) : (∑ r, lin 1 1 r * sel 1 r j) = if j = 1 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 1 r * sel 1 r j) = if j = 1 then 1 else 0) j

private lemma dual1x2 (j : I 1) : (∑ r, lin 1 2 r * sel 1 r j) = if j = 2 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 2 r * sel 1 r j) = if j = 2 then 1 else 0) j

private lemma dual1x3 (j : I 1) : (∑ r, lin 1 3 r * sel 1 r j) = if j = 3 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 3 r * sel 1 r j) = if j = 3 then 1 else 0) j

private lemma dual1x4 (j : I 1) : (∑ r, lin 1 4 r * sel 1 r j) = if j = 4 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 4 r * sel 1 r j) = if j = 4 then 1 else 0) j

private lemma dual1x5 (j : I 1) : (∑ r, lin 1 5 r * sel 1 r j) = if j = 5 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 5 r * sel 1 r j) = if j = 5 then 1 else 0) j

private lemma dual1x6 (j : I 1) : (∑ r, lin 1 6 r * sel 1 r j) = if j = 6 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 6 r * sel 1 r j) = if j = 6 then 1 else 0) j

private lemma dual1x7 (j : I 1) : (∑ r, lin 1 7 r * sel 1 r j) = if j = 7 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 7 r * sel 1 r j) = if j = 7 then 1 else 0) j

private lemma dual1x8 (j : I 1) : (∑ r, lin 1 8 r * sel 1 r j) = if j = 8 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 8 r * sel 1 r j) = if j = 8 then 1 else 0) j

private lemma dual1x9 (j : I 1) : (∑ r, lin 1 9 r * sel 1 r j) = if j = 9 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 9 r * sel 1 r j) = if j = 9 then 1 else 0) j

private lemma dual1x10 (j : I 1) :
    (∑ r, lin 1 10 r * sel 1 r j) = if j = 10 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 10 r * sel 1 r j) = if j = 10 then 1 else 0)
    j

private lemma dual1x11 (j : I 1) :
    (∑ r, lin 1 11 r * sel 1 r j) = if j = 11 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 11 r * sel 1 r j) = if j = 11 then 1 else 0)
    j

private lemma dual1x12 (j : I 1) :
    (∑ r, lin 1 12 r * sel 1 r j) = if j = 12 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 12 r * sel 1 r j) = if j = 12 then 1 else 0)
    j

private lemma dual1x13 (j : I 1) :
    (∑ r, lin 1 13 r * sel 1 r j) = if j = 13 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 13 r * sel 1 r j) = if j = 13 then 1 else 0)
    j

private lemma dual1x14 (j : I 1) :
    (∑ r, lin 1 14 r * sel 1 r j) = if j = 14 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 14 r * sel 1 r j) = if j = 14 then 1 else 0)
    j

private lemma dual1x15 (j : I 1) :
    (∑ r, lin 1 15 r * sel 1 r j) = if j = 15 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 15 r * sel 1 r j) = if j = 15 then 1 else 0)
    j

private lemma dual1x16 (j : I 1) :
    (∑ r, lin 1 16 r * sel 1 r j) = if j = 16 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 16 r * sel 1 r j) = if j = 16 then 1 else 0)
    j

private lemma dual1x17 (j : I 1) :
    (∑ r, lin 1 17 r * sel 1 r j) = if j = 17 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 17 r * sel 1 r j) = if j = 17 then 1 else 0)
    j

private lemma dual1x18 (j : I 1) :
    (∑ r, lin 1 18 r * sel 1 r j) = if j = 18 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 18 r * sel 1 r j) = if j = 18 then 1 else 0)
    j

private lemma dual1x19 (j : I 1) :
    (∑ r, lin 1 19 r * sel 1 r j) = if j = 19 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 19 r * sel 1 r j) = if j = 19 then 1 else 0)
    j

private lemma dual1x20 (j : I 1) :
    (∑ r, lin 1 20 r * sel 1 r j) = if j = 20 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 20 r * sel 1 r j) = if j = 20 then 1 else 0)
    j

private lemma dual1x21 (j : I 1) :
    (∑ r, lin 1 21 r * sel 1 r j) = if j = 21 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 21 r * sel 1 r j) = if j = 21 then 1 else 0)
    j

private lemma dual1x22 (j : I 1) :
    (∑ r, lin 1 22 r * sel 1 r j) = if j = 22 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 22 r * sel 1 r j) = if j = 22 then 1 else 0)
    j

private lemma dual1x23 (j : I 1) :
    (∑ r, lin 1 23 r * sel 1 r j) = if j = 23 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 23 r * sel 1 r j) = if j = 23 then 1 else 0)
    j

private lemma dual1x24 (j : I 1) :
    (∑ r, lin 1 24 r * sel 1 r j) = if j = 24 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 24 r * sel 1 r j) = if j = 24 then 1 else 0)
    j

private lemma dual1x25 (j : I 1) :
    (∑ r, lin 1 25 r * sel 1 r j) = if j = 25 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 25 r * sel 1 r j) = if j = 25 then 1 else 0)
    j

private lemma dual1x26 (j : I 1) :
    (∑ r, lin 1 26 r * sel 1 r j) = if j = 26 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 26 r * sel 1 r j) = if j = 26 then 1 else 0)
    j

private lemma dual1x27 (j : I 1) :
    (∑ r, lin 1 27 r * sel 1 r j) = if j = 27 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 27 r * sel 1 r j) = if j = 27 then 1 else 0)
    j

private lemma dual1x28 (j : I 1) :
    (∑ r, lin 1 28 r * sel 1 r j) = if j = 28 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 1, (∑ r, lin 1 28 r * sel 1 r j) = if j = 28 then 1 else 0)
    j

private lemma dual2x0 (j : I 2) : (∑ r, lin 2 0 r * sel 2 r j) = if j = 0 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 0 r * sel 2 r j) = if j = 0 then 1 else 0) j

private lemma dual2x1 (j : I 2) : (∑ r, lin 2 1 r * sel 2 r j) = if j = 1 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 1 r * sel 2 r j) = if j = 1 then 1 else 0) j

private lemma dual2x2 (j : I 2) : (∑ r, lin 2 2 r * sel 2 r j) = if j = 2 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 2 r * sel 2 r j) = if j = 2 then 1 else 0) j

private lemma dual2x3 (j : I 2) : (∑ r, lin 2 3 r * sel 2 r j) = if j = 3 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 3 r * sel 2 r j) = if j = 3 then 1 else 0) j

private lemma dual2x4 (j : I 2) : (∑ r, lin 2 4 r * sel 2 r j) = if j = 4 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 4 r * sel 2 r j) = if j = 4 then 1 else 0) j

private lemma dual2x5 (j : I 2) : (∑ r, lin 2 5 r * sel 2 r j) = if j = 5 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 5 r * sel 2 r j) = if j = 5 then 1 else 0) j

private lemma dual2x6 (j : I 2) : (∑ r, lin 2 6 r * sel 2 r j) = if j = 6 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 6 r * sel 2 r j) = if j = 6 then 1 else 0) j

private lemma dual2x7 (j : I 2) : (∑ r, lin 2 7 r * sel 2 r j) = if j = 7 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 7 r * sel 2 r j) = if j = 7 then 1 else 0) j

private lemma dual2x8 (j : I 2) : (∑ r, lin 2 8 r * sel 2 r j) = if j = 8 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 8 r * sel 2 r j) = if j = 8 then 1 else 0) j

private lemma dual2x9 (j : I 2) : (∑ r, lin 2 9 r * sel 2 r j) = if j = 9 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 9 r * sel 2 r j) = if j = 9 then 1 else 0) j

private lemma dual2x10 (j : I 2) :
    (∑ r, lin 2 10 r * sel 2 r j) = if j = 10 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 10 r * sel 2 r j) = if j = 10 then 1 else 0)
    j

private lemma dual2x11 (j : I 2) :
    (∑ r, lin 2 11 r * sel 2 r j) = if j = 11 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 11 r * sel 2 r j) = if j = 11 then 1 else 0)
    j

private lemma dual2x12 (j : I 2) :
    (∑ r, lin 2 12 r * sel 2 r j) = if j = 12 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 12 r * sel 2 r j) = if j = 12 then 1 else 0)
    j

private lemma dual2x13 (j : I 2) :
    (∑ r, lin 2 13 r * sel 2 r j) = if j = 13 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 13 r * sel 2 r j) = if j = 13 then 1 else 0)
    j

private lemma dual2x14 (j : I 2) :
    (∑ r, lin 2 14 r * sel 2 r j) = if j = 14 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 14 r * sel 2 r j) = if j = 14 then 1 else 0)
    j

private lemma dual2x15 (j : I 2) :
    (∑ r, lin 2 15 r * sel 2 r j) = if j = 15 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 15 r * sel 2 r j) = if j = 15 then 1 else 0)
    j

private lemma dual2x16 (j : I 2) :
    (∑ r, lin 2 16 r * sel 2 r j) = if j = 16 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 16 r * sel 2 r j) = if j = 16 then 1 else 0)
    j

private lemma dual2x17 (j : I 2) :
    (∑ r, lin 2 17 r * sel 2 r j) = if j = 17 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 17 r * sel 2 r j) = if j = 17 then 1 else 0)
    j

private lemma dual2x18 (j : I 2) :
    (∑ r, lin 2 18 r * sel 2 r j) = if j = 18 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 18 r * sel 2 r j) = if j = 18 then 1 else 0)
    j

private lemma dual2x19 (j : I 2) :
    (∑ r, lin 2 19 r * sel 2 r j) = if j = 19 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 19 r * sel 2 r j) = if j = 19 then 1 else 0)
    j

private lemma dual2x20 (j : I 2) :
    (∑ r, lin 2 20 r * sel 2 r j) = if j = 20 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 20 r * sel 2 r j) = if j = 20 then 1 else 0)
    j

private lemma dual2x21 (j : I 2) :
    (∑ r, lin 2 21 r * sel 2 r j) = if j = 21 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 21 r * sel 2 r j) = if j = 21 then 1 else 0)
    j

private lemma dual2x22 (j : I 2) :
    (∑ r, lin 2 22 r * sel 2 r j) = if j = 22 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 22 r * sel 2 r j) = if j = 22 then 1 else 0)
    j

private lemma dual2x23 (j : I 2) :
    (∑ r, lin 2 23 r * sel 2 r j) = if j = 23 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 23 r * sel 2 r j) = if j = 23 then 1 else 0)
    j

private lemma dual2x24 (j : I 2) :
    (∑ r, lin 2 24 r * sel 2 r j) = if j = 24 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 24 r * sel 2 r j) = if j = 24 then 1 else 0)
    j

private lemma dual2x25 (j : I 2) :
    (∑ r, lin 2 25 r * sel 2 r j) = if j = 25 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 25 r * sel 2 r j) = if j = 25 then 1 else 0)
    j

private lemma dual2x26 (j : I 2) :
    (∑ r, lin 2 26 r * sel 2 r j) = if j = 26 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 26 r * sel 2 r j) = if j = 26 then 1 else 0)
    j

private lemma dual2x27 (j : I 2) :
    (∑ r, lin 2 27 r * sel 2 r j) = if j = 27 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 27 r * sel 2 r j) = if j = 27 then 1 else 0)
    j

private lemma dual2x28 (j : I 2) :
    (∑ r, lin 2 28 r * sel 2 r j) = if j = 28 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 28 r * sel 2 r j) = if j = 28 then 1 else 0)
    j

private lemma dual2x29 (j : I 2) :
    (∑ r, lin 2 29 r * sel 2 r j) = if j = 29 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 29 r * sel 2 r j) = if j = 29 then 1 else 0)
    j

private lemma dual2x30 (j : I 2) :
    (∑ r, lin 2 30 r * sel 2 r j) = if j = 30 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 30 r * sel 2 r j) = if j = 30 then 1 else 0)
    j

private lemma dual2x31 (j : I 2) :
    (∑ r, lin 2 31 r * sel 2 r j) = if j = 31 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 31 r * sel 2 r j) = if j = 31 then 1 else 0)
    j

private lemma dual2x32 (j : I 2) :
    (∑ r, lin 2 32 r * sel 2 r j) = if j = 32 then 1 else 0 :=
  (by decide +kernel : ∀ j : I 2, (∑ r, lin 2 32 r * sel 2 r j) = if j = 32 then 1 else 0)
    j

private lemma inverse (t : Fin 3) (i j : I t) :
    (∑ r, lin t i r * sel t r j) = if j = i then 1 else 0 := by
  fin_cases t
  · fin_cases i
    · exact dual0x0 j
    · exact dual0x1 j
    · exact dual0x2 j
    · exact dual0x3 j
    · exact dual0x4 j
    · exact dual0x5 j
    · exact dual0x6 j
    · exact dual0x7 j
    · exact dual0x8 j
    · exact dual0x9 j
    · exact dual0x10 j
    · exact dual0x11 j
    · exact dual0x12 j
    · exact dual0x13 j
    · exact dual0x14 j
    · exact dual0x15 j
    · exact dual0x16 j
    · exact dual0x17 j
  · fin_cases i
    · exact dual1x0 j
    · exact dual1x1 j
    · exact dual1x2 j
    · exact dual1x3 j
    · exact dual1x4 j
    · exact dual1x5 j
    · exact dual1x6 j
    · exact dual1x7 j
    · exact dual1x8 j
    · exact dual1x9 j
    · exact dual1x10 j
    · exact dual1x11 j
    · exact dual1x12 j
    · exact dual1x13 j
    · exact dual1x14 j
    · exact dual1x15 j
    · exact dual1x16 j
    · exact dual1x17 j
    · exact dual1x18 j
    · exact dual1x19 j
    · exact dual1x20 j
    · exact dual1x21 j
    · exact dual1x22 j
    · exact dual1x23 j
    · exact dual1x24 j
    · exact dual1x25 j
    · exact dual1x26 j
    · exact dual1x27 j
    · exact dual1x28 j
  · fin_cases i
    · exact dual2x0 j
    · exact dual2x1 j
    · exact dual2x2 j
    · exact dual2x3 j
    · exact dual2x4 j
    · exact dual2x5 j
    · exact dual2x6 j
    · exact dual2x7 j
    · exact dual2x8 j
    · exact dual2x9 j
    · exact dual2x10 j
    · exact dual2x11 j
    · exact dual2x12 j
    · exact dual2x13 j
    · exact dual2x14 j
    · exact dual2x15 j
    · exact dual2x16 j
    · exact dual2x17 j
    · exact dual2x18 j
    · exact dual2x19 j
    · exact dual2x20 j
    · exact dual2x21 j
    · exact dual2x22 j
    · exact dual2x23 j
    · exact dual2x24 j
    · exact dual2x25 j
    · exact dual2x26 j
    · exact dual2x27 j
    · exact dual2x28 j
    · exact dual2x29 j
    · exact dual2x30 j
    · exact dual2x31 j
    · exact dual2x32 j

private lemma actual (t : Fin 3) : cond t (v t) ∧ v t (zeroI t) = 1 := by
  fin_cases t <;> unfold cond <;> decide +kernel

private lemma unique (t : Fin 3) (x : I t → K t) (h : cond t x) (h0 : x (zeroI t) = 0) :
    ∀ i, x i = 0 := by
  intro i
  have allr (r : I t) : dot (sel t r) x = 0 := by rw [selection _ _ _ h, h0, ite_self]
  calc
    x i = ∑ j, (∑ r, lin t i r * sel t r j) * x j := by simp_rw [inverse]; simp [ite_mul]
    _ = ∑ r, lin t i r * dot (sel t r) x := by
      simp only [dot, mul_sum, sum_mul, mul_assoc]; rw [sum_comm]
    _ = 0 := by simp [allr]

private lemma allSolutions (t : Fin 3) (x : I t → K t) :
    cond t x ↔ ∀ i, x i = x (zeroI t) * v t i := by
  constructor
  · intro h; let y (i : I t) := x i - x (zeroI t) * v t i; have c := actual t
    have hy : cond t y := by
      constructor
      · intro i; dsimp [y]; linear_combination h.1 i - x (zeroI t) * c.1.1 i
      · intro b; unfold dot; dsimp only [y]
        simp_rw [mul_sub,
          show ∀ a d : K t, a * (x (zeroI t) * d) = x (zeroI t) * (a * d) by
            intros
            ring]
        rw [sum_sub_distrib, ← mul_sum]; change dot _ x - x (zeroI t) * dot _ (v t) = _
        rw [h.2 b, c.1.2 b]; ring
    have z : y (zeroI t) = 0 := by simp [y, c.2]
    exact fun i => sub_eq_zero.mp (unique _ _ hy z i)
  · intro h; constructor
    · intro i; rw [h i, h (opp t i), ← mul_add, (actual t).1.1 i, mul_zero]
    · intro b; unfold dot
      have e (i : I t) :
        rel t ((b.val : K t) + 1) i * x i =
          x (zeroI t) * (rel t ((b.val : K t) + 1) i * v t i) :=
        by rw [h i]; ring
      simp_rw [e]; rw [← mul_sum]; change x (zeroI t) * dot _ (v t) = _
      rw [(actual t).1.2 b, mul_zero]

private noncomputable def relationMap (t : Fin 3) :
    (I t → K t) →ₗ[K t] ((I t → K t) × (Fin (p t - 2) → K t))
    where
  toFun x := (fun i => x i + x (opp t i), fun b => dot (rel t ((b.val : K t) + 1)) x)
  map_add' x
    y := by
    apply Prod.ext <;> funext i
    · simp; ring
    · simp [dot, mul_add, sum_add_distrib]
  map_smul' s
    x := by
    apply Prod.ext <;> funext i
    · dsimp; ring
    · dsimp [dot]; rw [mul_sum]; apply sum_congr rfl; intros; ring

private lemma kerEq (t : Fin 3) (x : I t → K t) :
    x ∈ LinearMap.ker (relationMap t) ↔ cond t x := by
  rw [LinearMap.mem_ker]
  change (_, _) = (0, 0) ↔ _; rw [Prod.mk.injEq]; exact and_congr funext_iff funext_iff

private lemma ranks (t : Fin 3) :
    Module.finrank (K t) (LinearMap.range (relationMap t)) = m t - 1 := by
  let e : LinearMap.ker (relationMap t) ≃ₗ[K t] K t :=
    { toFun := fun x => x.val (zeroI t),
      invFun := fun a =>
        ⟨fun i => a * v t i,
          (kerEq ..).mpr
            ((allSolutions ..).mpr (by intro i; rw [(actual t).2, mul_one]))⟩,
      left_inv := by
        intro x; ext i
        exact ((allSolutions ..).mp ((kerEq ..).mp x.property) i).symm,
      right_inv := by intro a; exact (by simp [(actual t).2] : a * v t (zeroI t) = a),
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have z := (relationMap t).finrank_range_add_finrank_ker
  rw [e.finrank_eq, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at z; omega

/-- **Cyclotomic cup-pairing coordinates at three irregular primes.**
Use the irregular weights $k=32,44,58$ at $p=37,59,67$, respectively. Write
$e_i$ for odd $i$ modulo $p-1$ and $L_i(t)=t^{1-i}$ for $t\ne0$ in $\mathbf F_p$.
Impose $e_i+e_{k-i}=0$. For $b\ne0,-1$ also impose
$\sum_i A_i(b)B_{k-i}(b)e_i=0$, where
$A_i(b)=L_i(2)+L_i(1+b)-1-L_i(2+2b)$ and
$B_i(b)=L_i(b)+L_i(1+b)-L_i(2+2b)$. These equations are finite: their ranks
are $17,28,32$ in dimensions $18,29,33$. At each prime $e_1=1$ uniquely
specifies the coordinates. At $37$ they are
$1,26,0,36,1,35,31,34,3,6,2,36,1,0,11,36,11,26$ in increasing odd index.
At $59$ they start $1,45,21,30,14$; at $67$ they start $1,45,38,56,0$.

For the arithmetic interpretation assume a one-dimensional target over $\mathbf F_p$,
an equivariant alternating cup pairing satisfying Steinberg on the relevant units,
with target character selecting $i+j\equiv k$ modulo $p-1$ and the stated projections
after removing roots of unity, and a nonzero first coordinate. The identity
$(1+x)/(1+x^{1+b})-x(1-x^b)/(1+x^{1+b})=1$
gives the second family by the Steinberg relation, after removing roots of unity
and projecting to the character components. Scaling the two input exponents by
a common unit multiplies the equation by a nonzero scalar. No nonvanishing or
surjectivity of an arithmetic cup product is deduced from its linear constraints.

Source: R. T. Sharifi, [Modular curves and cyclotomic fields](https://swc-math.github.io/aws/2018/2018SharifiNotes.pdf#page=55),
Remark 5.1.10, equation (5.1.2), and Example 5.1.11, p. 55. The notes give
the relative values. Their uniqueness here is verified directly from the equations. -/
public theorem
  cyclotomic_cup_pairing_relations_at_thirty_seven_fifty_nine_and_sixty_seven :
    let p : Fin 3 → ℕ := ![37, 59, 67]
    let k : Fin 3 → ℕ := ![32, 44, 58]
    let m : Fin 3 → ℕ := ![18, 29, 33]
    let C := fun t : Fin 3 => Fin (m t)
    let F := fun t : Fin 3 => ZMod (p t)
    let j (t : Fin 3) (i : C t) : C t :=
      ⟨(k t / 2 + m t - 1 - i.val) % m t, Nat.mod_lt _ (by fin_cases t <;> decide)⟩
    let L (t : Fin 3) (i : C t) (a : F t) : F t :=
      a ^ ((2 * m t - 2 * i.val) % (2 * m t))
    let coef (t : Fin 3) (b : F t) (i : C t) : F t :=
      (L t i 2 + L t i (1 + b) - 1 - L t i (2 * (1 + b))) *
        (L t (j t i) b + L t (j t i) (1 + b) - L t (j t i) (2 * (1 + b)))
    let values (t : Fin 3) : List ℕ :=
      ![[1, 26, 0, 36, 1, 35, 31, 34, 3, 6, 2, 36, 1, 0, 11, 36, 11, 26],
          [1, 45, 21, 30, 14, 35, 5, 0, 48, 57, 7, 52, 2, 11, 0, 54, 24, 45, 29, 38, 14,
            58, 27, 32, 15, 0, 44, 27, 32],
          [1, 45, 38, 56, 0, 47, 62, 9, 29, 15, 65, 26, 45, 57, 0, 10, 22, 41, 2, 52, 38,
            58, 5, 20, 0, 11, 29, 22, 66, 2, 24, 43, 65]]
        t
    ∀ t : Fin 3,
      ∃ f : (C t → F t) →ₗ[F t] ((C t → F t) × (Fin (p t - 2) → F t)),
        (∀ x,
            f x =
              (fun i => x i + x (j t i), fun b =>
                ∑ i, coef t ((b.val : F t) + 1) i * x i)) ∧
          Module.finrank (F t) (LinearMap.range f) = m t - 1 ∧
            (values t).length = m t ∧
              (∀ x : C t → F t,
                f x = 0 ↔
                  ∀ i,
                    x i =
                      x ⟨0, by fin_cases t <;> decide⟩ *
                        ((values t)[i.val]?.getD 0 : ℕ)) := by
  intro p k m C F j L coef values t; refine ⟨relationMap t, fun _ => rfl, ranks t, ?_, ?_⟩
  · fin_cases t <;> rfl
  · intro x
    have ve : ∀ i : I t, v t i = ((values t)[i.val]?.getD 0 : ℕ) := by
      fin_cases t <;> decide +kernel
    let y : I t → K t := x; have e := (kerEq t y).trans (allSolutions t y)
    exact e.trans (forall_congr' fun i => by rw [ve]; rfl)


end FiniteCyclotomicCups
