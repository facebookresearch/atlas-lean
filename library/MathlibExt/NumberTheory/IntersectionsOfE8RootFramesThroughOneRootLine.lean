/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Intersections of E8 root frames through one root line -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pairAB : Fin 28 → Fin 8 × Fin 8 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5),
    (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7),
    (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

private def coord (i : Fin 120) (j : Fin 8) : ℤ :=
  if i.val < 56 then
    let ab := pairAB (Fin.ofNat 28 (i.val / 2));
    if j = ab.1 then 2 else if j = ab.2 then (if i.val % 2 = 0 then -2 else 2) else 0
  else
    let n := i.val - 56;
    if j.val = 0 then 1
    else
      if j.val = 7 then (-1 : ℤ) ^ (∑ k : Fin 6, (n.testBit k.val).toNat)
      else if n.testBit (j.val - 1) then -1 else 1

private def orth (a b : Fin 120) : Prop :=
  ∑ j : Fin 8, coord a j * coord b j = 0

private def frame (l : List (Fin 120)) : Prop :=
  l.length = 8 ∧ 0 ∈ l ∧ l.Pairwise (fun a b ↦ a < b ∧ orth a b)

private def meet (l s : List (Fin 120)) : ℕ :=
  (l.filter (fun a ↦ decide (a ∈ s))).length

private abbrev A :=
  Fin 120

private def sqs (l : List ℤ) :=
  (l.map (fun a ↦ a.natAbs ^ 2)).sum

private def signOK (l : List ℤ) : Bool :=
  ((l.find? (· != 0)).getD 0 > 0) && (l.sum % 4 == 0)

private def model (l : List ℤ) : Prop :=
  l.length = 8 ∧ sqs l = 8 ∧ ((∀ a ∈ l, a % 2 = 0) ∨ (∀ a ∈ l, a % 2 = 1)) ∧ signOK l = true

private def words (w : List ℤ) : ℕ → ℕ → List (List ℤ)
  | 0, t => if t = 0 then [[]] else []
  | n + 1, t =>
    w.flatMap
      (fun x ↦ if x.natAbs ^ 2 ≤ t then (words w n (t - x.natAbs ^ 2)).map (x :: ·) else [])

private theorem wordOK (w l : List ℤ) (n t : ℕ) :
    l ∈ words w n t ↔ l.length = n ∧ sqs l = t ∧ ∀ a ∈ l, a ∈ w := by
  induction n generalizing t l with
  | zero => by_cases ht : t = 0 <;> cases l <;> simp [words, ht, sqs, eq_comm]
  | succ n ih =>
    cases l with
    | nil => simp [words, List.mem_flatMap, List.mem_map]
    | cons x xs =>
      rw [words, List.mem_flatMap]; constructor
      · rintro ⟨b, hb, h⟩; split_ifs at h with ht
        · obtain ⟨s, hs, eq⟩ := List.mem_map.mp h; rcases List.cons.inj eq with ⟨rfl, rfl⟩
          obtain ⟨le, ss, al⟩ := (ih _ _).mp hs
          have sq : sqs (b :: s) = b.natAbs ^ 2 + sqs s := rfl
          refine ⟨by simp [le], by omega, ?_⟩
          intro a ha; rcases List.mem_cons.mp ha with rfl | ha
          · exact hb
          · exact al a ha
        · contradiction
      · rintro ⟨le, ss, al⟩; have sq : sqs (x :: xs) = x.natAbs ^ 2 + sqs xs := rfl
        have ht : x.natAbs ^ 2 ≤ t := by omega
        refine ⟨x, al x (by simp), ?_⟩; simp only [ht, ite_true]; apply List.mem_map.mpr
        refine ⟨xs, (ih _ _).mpr ⟨by simpa using le, by omega, ?_⟩, rfl⟩
        intro a ha; exact al a (by simp [ha])

private def cand :=
  ((words [-2, 0, 2] 8 8) ++ (words [-1, 1] 8 8)).filter signOK

private theorem allModel (l : List ℤ) : l ∈ cand ↔ model l := by
  unfold cand model; rw [List.mem_filter, List.mem_append, wordOK, wordOK]
  have lim (a : ℤ) (h : a ∈ l) (s : sqs l = 8) : -2 ≤ a ∧ a ≤ 2 := by
    have z : a.natAbs ^ 2 ≤ sqs l := List.le_sum_of_mem (List.mem_map_of_mem h)
    have w : a.natAbs ≤ 2 := by nlinarith
    omega
  constructor
  · rintro ⟨h, sg⟩; rcases h with ⟨le, s, al⟩ | ⟨le, s, al⟩
    · refine ⟨le, s, Or.inl ?_, sg⟩; intro a ha; have v := al a ha;
      simp only [List.mem_cons, List.not_mem_nil, or_false] at v;
      rcases v with rfl | rfl | rfl <;> decide
    · refine ⟨le, s, Or.inr ?_, sg⟩; intro a ha; have v := al a ha;
      simp only [List.mem_cons, List.not_mem_nil, or_false] at v;
      rcases v with rfl | rfl <;> decide
  · rintro ⟨le, s, h, sg⟩; refine ⟨?_, sg⟩; rcases h with h | h
    · left; refine ⟨le, s, ?_⟩; intro a ha; have v := lim a ha s; have e := h a ha;
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · right; refine ⟨le, s, ?_⟩; intro a ha; have v := lim a ha s; have e := h a ha;
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private theorem corresponds (l : List ℤ) : model l ↔ ∃ i : A, List.ofFn (coord i) = l := by
  rw [← allModel];
  have eq : cand.toFinset = (List.ofFn (fun i : A ↦ List.ofFn (coord i))).toFinset := by
    decide +kernel
  rw [← List.mem_toFinset, eq, List.mem_toFinset, List.mem_ofFn]

private instance orthDec (a b : A) : Decidable (orth a b) := by unfold orth; infer_instance

private def adj : Array ℕ :=
  #[443075998594971957682640749384957954, 886151997189943915293223904799096832,
    265845599156983174638407418633977864, 1063382396627932698337457098379427840,
    78189882104995051415084156619374624, 1251038113679920821560745450362683392,
    5172093368812902299866392450809984, 1324055902416102970673781232496787456,
    20282100123364198619645152838144, 1329207713684792508743360803127672832,
    309485009763709755810891776, 1329227995475430863096884272679600128,
    780982547296071381244567411109126144, 548245448488844491594473913068797952,
    797536797470949523771107205063933952, 531691198313966349204757311815417856,
    860088703154945564845525019048148992, 469139292629970308130304587800248320,
    884427966067006281215809619082346496, 444800029717909591757838005733163008,
    886145236489902793895113750407544832, 443082759295013079046866697747169280,
    886151997086782245319159433677242368, 443075998698133627541434594712616960,
    315508349681617601944380415045271552, 1013719646103298270894660909132677120,
    1016468467364935667531613123230302208, 312759528419980205444216346850099200,
    1060279140606644956998998197111095296, 268948855178270915974649292546637824,
    1063370227367858679834412508185100288, 265857768417057193107567811252715520,
    1063382396442241692430249322073817088, 265845599342674180430344603362656256,
    470666415553102195044442764285575168, 858561580231813677794598559993036800,
    1246474501883909437240004288240943104, 82753493901006435733608703702597632,
    1251020217709223735534830402792325120, 78207778075692137407117066588127232,
    1251038113406845812900803101721624576, 78189882378070059959764564284801024,
    532729641901696032284472129502576640, 796498353883219840554569297855250432,
    1324035778153334652148764387892527104, 5192217631581220791106653778870272,
    1324055902109026404522832693230043136, 5172093675889468336079108264951808,
    547332753983718111635356502410133504, 781895241801197761203711313226760192,
    1329207713375316943530060188450029568, 20282409598929303941077606072320,
    548241897148357618526063151716237312, 780986098636558254314693513780920320,
    548245448434656163096819187515916288, 780982547350259709770959075745464320,
    121988466058784752951677671094353920, 227117180295117068744860045766819840,
    404266112131902436864890600140308480, 742009727487533541371784611401564160,
    591433127565226307394067063554179072, 928688063585455210948854500143661056,
    1104615297083735076112157865534291968, 1207178444809205835465628842421387264,
    654714319806154985941070664431566848, 982233104996345305509465823723388928,
    1138688928164976703644447140103585792, 1202309700896364879413505271762255872,
    1201723808669630448257920080963174400, 1140729449368429483582280959193513984,
    985647442455587883031566552326471680, 658936784474684846330419656928526336,
    658936784727359787362842893732544512, 985647442659306050736080177200103424,
    1140729449489647908831061882183876608, 1201723808633556290695278861175750656,
    1202309700930332566376881450431545344, 1138688928041840407307810782450810880,
    982233104791143134137710412841353216, 654714319552892110281530156798443520,
    1207178444811514648400638403611197440, 1104615296932415493691570654441111552,
    928688063359021040062444206156677120, 591433127304634060698695834615676928,
    742009727207735963993239168349110272, 404266111866303815309047884517736448,
    227117180065625031821897122109718528, 121988465905360221788211499921047552,
    658953343751220035191688798748540928, 985660793276550228527794853198692352,
    1140737393445025101318775156844265472, 1201721444340882089960119861508046848,
    1202311926884340744926683444973404160, 1138680858127122027624817337332400128,
    982219656687027556987010060417761280, 654697721844010097694357975772168192,
    1207178595994941946127704475666743296, 1104605380026874535876197239100538880,
    928673223823599490160075788039225344, 591416049283479286121279396952145920,
    741991390530389059119262293796323328, 404248705810381443219692665381584896,
    227102140332087753736937372649521152, 121978411356361145929618769234100224,
    1207209019609347423633340396543672320, 1102065008224017164155597845876965376,
    924877877926516171331994658642329600, 587054063568093948750729241222447104,
    737306153911945523251330478749253632, 399806858107181727396848217349947392,
    223268764916997588026811342156464128, 119422827746301035456201415572062208,
    664613997892457936451903530140172288, 332306998946228968225951765070086144,
    166153499473114484112975882535043072, 83076749736557242056487941267521536, 0, 0, 0, 0]

private def ok (a b : A) : Bool :=
  adj[a.val]!.testBit b.val

private theorem v0 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (0 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v1 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (8 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v2 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (16 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v3 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (24 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v4 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (32 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v5 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (40 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v6 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (48 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v7 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (56 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v8 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (64 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v9 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (72 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v10 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (80 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v11 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (88 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v12 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (96 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v13 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (104 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem v14 :
    ∀ t : Fin 8,
      ∀ b : A,
        let a := Fin.ofNat 120 (112 + t.val);
        ok a b = true ↔ a < b ∧ orth a b :=
  by decide +kernel

private theorem adjOK (a b : A) : ok a b = true ↔ a < b ∧ orth a b := by
  let u : Fin 15 := ⟨a.val / 8, by omega⟩; let t : Fin 8 := Fin.ofNat 8 a.val;
  have h :
    ∀ u : Fin 15,
      let x := Fin.ofNat 120 (8 * u.val + t.val);
      ok x b = true ↔ x < b ∧ orth x b := by
    intro u; fin_cases u
    · exact v0 t b
    · exact v1 t b
    · exact v2 t b
    · exact v3 t b
    · exact v4 t b
    · exact v5 t b
    · exact v6 t b
    · exact v7 t b
    · exact v8 t b
    · exact v9 t b
    · exact v10 t b
    · exact v11 t b
    · exact v12 t b
    · exact v13 t b
    · exact v14 t b
  have e : Fin.ofNat 120 (8 * u.val + t.val) = a := by
    apply Fin.ext
    change (8 * (a.val / 8) + a.val % 8) % 120 = a.val; omega
  have z := h u; dsimp only at z; rw [e] at z; exact z

private def allA : List A :=
  List.ofFn id

private def allowed :=
  allA.filter (ok 0)

private def grow : ℕ → List A → List (List A)
  | 0, _ => [[]]
  | n + 1, c => c.flatMap (fun x ↦ (grow n (c.filter (ok x))).map (x :: ·))

private theorem growOK (n : ℕ) (c l : List A) :
    l ∈ grow n c ↔
      l.length = n ∧ (∀ x ∈ l, x ∈ c) ∧ l.Pairwise (fun a b ↦ a < b ∧ orth a b) := by
  induction n generalizing c l with
  | zero => cases l <;> simp [grow]
  | succ n ih =>
    cases l with
    | nil => simp [grow, List.mem_flatMap, List.mem_map]
    | cons x
      xs =>
      simp only [grow, List.mem_flatMap, List.mem_map, List.cons.injEq, List.length_cons,
        Nat.add_right_cancel_iff, List.pairwise_cons]
      constructor
      · rintro ⟨a, ha, s, hs, rfl, rfl⟩; obtain ⟨le, all, ord⟩ := (ih _ _).mp hs
        refine ⟨le, ?_, ?_, ord⟩
        · intro b hb; rcases List.mem_cons.mp hb with rfl | h
          · exact ha
          · exact (List.mem_filter.mp (all b h)).1
        · intro b hb; exact (adjOK _ _).mp (List.mem_filter.mp (all b hb)).2
      · rintro ⟨le, all, edge, ord⟩;
        refine ⟨x, all x (by simp), xs, (ih _ _).mpr ⟨le, ?_, ord⟩, rfl, rfl⟩
        intro b hb;
        exact List.mem_filter.mpr ⟨all b (by simp [hb]), (adjOK _ _).mpr (edge b hb)⟩

private def allFrames :=
  (grow 7 allowed).map (0 :: ·)

private theorem framesOK (l : List A) : l ∈ allFrames ↔ frame l := by
  cases l with
  | nil => simp [allFrames, frame]
  | cons x xs =>
    constructor
    · intro h; obtain ⟨s, hs, eq⟩ := List.mem_map.mp h;
      rcases List.cons.inj eq with ⟨rfl, rfl⟩; obtain ⟨len, all, ord⟩ := (growOK _ _ _).mp hs;
      refine ⟨by simp [len], by simp, List.pairwise_cons.mpr ⟨?_, ord⟩⟩; intro b hb;
      exact (adjOK _ _).mp (List.mem_filter.mp (all b hb)).2
    · rintro ⟨len, hz, ord⟩; obtain ⟨edge, tailOrder⟩ := List.pairwise_cons.mp ord;
      have h : x = 0 := by
        rcases List.mem_cons.mp hz with eq | hx
        · exact eq.symm
        · have lt := (edge 0 hx).1; omega
      subst x; apply List.mem_map.mpr;
      refine ⟨xs, (growOK _ _ _).mpr ⟨by simpa using len, ?_, tailOrder⟩, rfl⟩; intro b hb;
      exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨b, rfl⟩, (adjOK _ _).mpr (edge b hb)⟩

private def nine0 : Array (List A) :=
  #[[0, 1, 26, 27, 44, 45, 54, 55], [0, 1, 26, 27, 46, 47, 52, 53],
    [0, 1, 26, 27, 48, 49, 50, 51], [0, 1, 28, 29, 38, 39, 54, 55],
    [0, 1, 28, 29, 40, 41, 52, 53], [0, 1, 28, 29, 42, 43, 50, 51],
    [0, 1, 30, 31, 36, 37, 54, 55], [0, 1, 30, 31, 40, 41, 48, 49],
    [0, 1, 30, 31, 42, 43, 46, 47]]

private def nine1 : Array (List A) :=
  #[[0, 1, 32, 33, 36, 37, 52, 53], [0, 1, 32, 33, 38, 39, 48, 49],
    [0, 1, 32, 33, 42, 43, 44, 45], [0, 1, 34, 35, 36, 37, 50, 51],
    [0, 1, 34, 35, 38, 39, 46, 47], [0, 1, 34, 35, 40, 41, 44, 45],
    [0, 26, 44, 54, 56, 86, 94, 112], [0, 26, 44, 54, 62, 80, 88, 118],
    [0, 26, 45, 55, 64, 78, 102, 104]]

private def nine2 : Array (List A) :=
  #[[0, 26, 45, 55, 70, 72, 96, 110], [0, 26, 46, 52, 56, 78, 102, 112],
    [0, 26, 46, 52, 62, 72, 96, 118], [0, 26, 47, 53, 64, 86, 94, 104],
    [0, 26, 47, 53, 70, 80, 88, 110], [0, 26, 48, 50, 56, 70, 110, 112],
    [0, 26, 48, 50, 62, 64, 104, 118], [0, 26, 49, 51, 72, 86, 94, 96],
    [0, 26, 49, 51, 78, 80, 88, 102]]

private def nine3 : Array (List A) :=
  #[[0, 27, 44, 55, 58, 84, 92, 114], [0, 27, 44, 55, 60, 82, 90, 116],
    [0, 27, 45, 54, 66, 76, 100, 106], [0, 27, 45, 54, 68, 74, 98, 108],
    [0, 27, 46, 53, 58, 76, 100, 114], [0, 27, 46, 53, 60, 74, 98, 116],
    [0, 27, 47, 52, 66, 84, 92, 106], [0, 27, 47, 52, 68, 82, 90, 108],
    [0, 27, 48, 51, 74, 84, 92, 98]]

private def nine4 : Array (List A) :=
  #[[0, 27, 48, 51, 76, 82, 90, 100], [0, 27, 49, 50, 58, 68, 108, 114],
    [0, 27, 49, 50, 60, 66, 106, 116], [0, 28, 38, 54, 56, 86, 98, 108],
    [0, 28, 38, 54, 66, 76, 88, 118], [0, 28, 39, 55, 60, 82, 102, 104],
    [0, 28, 39, 55, 70, 72, 92, 114], [0, 28, 40, 52, 56, 82, 102, 108],
    [0, 28, 40, 52, 66, 72, 92, 118]]

private def nine5 : Array (List A) :=
  #[[0, 28, 41, 53, 60, 86, 98, 104], [0, 28, 41, 53, 70, 76, 88, 114],
    [0, 28, 42, 50, 56, 70, 108, 114], [0, 28, 42, 50, 60, 66, 104, 118],
    [0, 28, 43, 51, 72, 86, 92, 98], [0, 28, 43, 51, 76, 82, 88, 102],
    [0, 29, 38, 55, 58, 84, 96, 110], [0, 29, 38, 55, 64, 78, 90, 116],
    [0, 29, 39, 54, 62, 80, 100, 106]]

private def nine6 : Array (List A) :=
  #[[0, 29, 39, 54, 68, 74, 94, 112], [0, 29, 40, 53, 58, 80, 100, 110],
    [0, 29, 40, 53, 64, 74, 94, 116], [0, 29, 41, 52, 62, 84, 96, 106],
    [0, 29, 41, 52, 68, 78, 90, 112], [0, 29, 42, 51, 74, 84, 94, 96],
    [0, 29, 42, 51, 78, 80, 90, 100], [0, 29, 43, 50, 58, 68, 110, 112],
    [0, 29, 43, 50, 62, 64, 106, 116]]

private def nine7 : Array (List A) :=
  #[[0, 30, 36, 54, 56, 86, 100, 106], [0, 30, 36, 54, 68, 74, 88, 118],
    [0, 30, 37, 55, 60, 82, 96, 110], [0, 30, 37, 55, 64, 78, 92, 114],
    [0, 30, 40, 48, 56, 82, 100, 110], [0, 30, 40, 48, 64, 74, 92, 118],
    [0, 30, 41, 49, 60, 86, 96, 106], [0, 30, 41, 49, 68, 78, 88, 114],
    [0, 30, 42, 46, 56, 78, 100, 114]]

private def nine8 : Array (List A) :=
  #[[0, 30, 42, 46, 60, 74, 96, 118], [0, 30, 43, 47, 64, 86, 92, 106],
    [0, 30, 43, 47, 68, 82, 88, 110], [0, 31, 36, 55, 58, 84, 102, 104],
    [0, 31, 36, 55, 70, 72, 90, 116], [0, 31, 37, 54, 62, 80, 98, 108],
    [0, 31, 37, 54, 66, 76, 94, 112], [0, 31, 40, 49, 58, 80, 102, 108],
    [0, 31, 40, 49, 66, 72, 94, 116]]

private def nine9 : Array (List A) :=
  #[[0, 31, 41, 48, 62, 84, 98, 104], [0, 31, 41, 48, 70, 76, 90, 112],
    [0, 31, 42, 47, 66, 84, 94, 104], [0, 31, 42, 47, 70, 80, 90, 108],
    [0, 31, 43, 46, 58, 76, 102, 112], [0, 31, 43, 46, 62, 72, 98, 116],
    [0, 32, 36, 52, 56, 84, 102, 106], [0, 32, 36, 52, 68, 72, 90, 118],
    [0, 32, 37, 53, 60, 80, 98, 110]]

private def nine10 : Array (List A) :=
  #[[0, 32, 37, 53, 64, 76, 94, 114], [0, 32, 38, 48, 56, 84, 98, 110],
    [0, 32, 38, 48, 64, 76, 90, 118], [0, 32, 39, 49, 60, 80, 102, 106],
    [0, 32, 39, 49, 68, 72, 94, 114], [0, 32, 42, 44, 56, 84, 94, 114],
    [0, 32, 42, 44, 60, 80, 90, 118], [0, 32, 43, 45, 64, 76, 102, 106],
    [0, 32, 43, 45, 68, 72, 98, 110]]

private def nine11 : Array (List A) :=
  #[[0, 33, 36, 53, 58, 86, 100, 104], [0, 33, 36, 53, 70, 74, 88, 116],
    [0, 33, 37, 52, 62, 82, 96, 108], [0, 33, 37, 52, 66, 78, 92, 112],
    [0, 33, 38, 49, 58, 86, 96, 108], [0, 33, 38, 49, 66, 78, 88, 116],
    [0, 33, 39, 48, 62, 82, 100, 104], [0, 33, 39, 48, 70, 74, 92, 112],
    [0, 33, 42, 45, 66, 78, 100, 104]]

private def nine12 : Array (List A) :=
  #[[0, 33, 42, 45, 70, 74, 96, 108], [0, 33, 43, 44, 58, 86, 92, 112],
    [0, 33, 43, 44, 62, 82, 88, 116], [0, 34, 36, 50, 56, 70, 106, 116],
    [0, 34, 36, 50, 58, 68, 104, 118], [0, 34, 37, 51, 76, 82, 94, 96],
    [0, 34, 37, 51, 78, 80, 92, 98], [0, 34, 38, 46, 56, 78, 98, 116],
    [0, 34, 38, 46, 58, 76, 96, 118]]

private def nine13 : Array (List A) :=
  #[[0, 34, 39, 47, 68, 82, 94, 104], [0, 34, 39, 47, 70, 80, 92, 106],
    [0, 34, 40, 44, 56, 82, 94, 116], [0, 34, 40, 44, 58, 80, 92, 118],
    [0, 34, 41, 45, 68, 78, 98, 104], [0, 34, 41, 45, 70, 76, 96, 106],
    [0, 35, 36, 51, 72, 86, 90, 100], [0, 35, 36, 51, 74, 84, 88, 102],
    [0, 35, 37, 50, 60, 66, 110, 112]]

private def nine14 : Array (List A) :=
  #[[0, 35, 37, 50, 62, 64, 108, 114], [0, 35, 38, 47, 64, 86, 90, 108],
    [0, 35, 38, 47, 66, 84, 88, 110], [0, 35, 39, 46, 60, 74, 102, 112],
    [0, 35, 39, 46, 62, 72, 100, 114], [0, 35, 40, 45, 64, 74, 102, 108],
    [0, 35, 40, 45, 66, 72, 100, 110], [0, 35, 41, 44, 60, 86, 90, 112],
    [0, 35, 41, 44, 62, 84, 88, 114]]

private def frameAt (i : Fin 135) : List A :=
  let a : Fin 15 → Array (List A) :=
    ![nine0, nine1, nine2, nine3, nine4, nine5, nine6, nine7, nine8, nine9, nine10, nine11,
      nine12, nine13, nine14];
  (a (Fin.ofNat 15 (i.val / 9)))[i.val % 9]!

private def group (x : A) : List (List A) :=
  if ok 0 x then (grow 6 (allowed.filter (ok x))).map (fun s ↦ 0 :: x :: s) else []

private theorem splitAll : allFrames = allA.flatMap group := by
  change
    ((allowed.flatMap (fun x ↦ (grow 6 (allowed.filter (ok x))).map (x :: ·))).map (0 :: ·)) =
      _
  rw [List.map_flatMap]; simp only [List.map_map, Function.comp_def]
  have h (c : List A) :
    (c.filter (ok 0)).flatMap
        (fun x ↦ (grow 6 (allowed.filter (ok x))).map (fun l ↦ 0 :: x :: l)) =
      c.flatMap group := by
    induction c with
    | nil => rfl
    | cons x xs ih => cases v : ok 0 x <;> simp [group, v, ih, List.flatMap_cons]
  exact h allA

private def sliceS (x : A) : List (List A) :=
  ((List.range 135).filter (fun j ↦ (frameAt (Fin.ofNat 135 j))[1]? = some x)).map
    (fun j ↦ frameAt (Fin.ofNat 135 j))

private theorem gr0 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (0 + t.val)) = sliceS (Fin.ofNat 120 (0 + t.val)) := by
  decide +kernel

private theorem gr1 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (8 + t.val)) = sliceS (Fin.ofNat 120 (8 + t.val)) := by
  decide +kernel

private theorem gr2 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (16 + t.val)) = sliceS (Fin.ofNat 120 (16 + t.val)) :=
  by decide +kernel

private theorem gr3 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (24 + t.val)) = sliceS (Fin.ofNat 120 (24 + t.val)) :=
  by decide +kernel

private theorem gr4 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (32 + t.val)) = sliceS (Fin.ofNat 120 (32 + t.val)) :=
  by decide +kernel

private theorem gr5 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (40 + t.val)) = sliceS (Fin.ofNat 120 (40 + t.val)) :=
  by decide +kernel

private theorem gr6 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (48 + t.val)) = sliceS (Fin.ofNat 120 (48 + t.val)) :=
  by decide +kernel

private theorem gr7 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (56 + t.val)) = sliceS (Fin.ofNat 120 (56 + t.val)) :=
  by decide +kernel

private theorem gr8 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (64 + t.val)) = sliceS (Fin.ofNat 120 (64 + t.val)) :=
  by decide +kernel

private theorem gr9 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (72 + t.val)) = sliceS (Fin.ofNat 120 (72 + t.val)) :=
  by decide +kernel

private theorem gr10 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (80 + t.val)) = sliceS (Fin.ofNat 120 (80 + t.val)) :=
  by decide +kernel

private theorem gr11 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (88 + t.val)) = sliceS (Fin.ofNat 120 (88 + t.val)) :=
  by decide +kernel

private theorem gr12 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (96 + t.val)) = sliceS (Fin.ofNat 120 (96 + t.val)) :=
  by decide +kernel

private theorem gr13 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (104 + t.val)) = sliceS (Fin.ofNat 120 (104 + t.val)) :=
  by decide +kernel

private theorem gr14 :
    ∀ t : Fin 8, group (Fin.ofNat 120 (112 + t.val)) = sliceS (Fin.ofNat 120 (112 + t.val)) :=
  by decide +kernel

private theorem gr (x : A) : group x = sliceS x := by
  let u : Fin 15 := ⟨x.val / 8, by omega⟩; let t : Fin 8 := Fin.ofNat 8 x.val;
  have h :
    ∀ u : Fin 15,
      group (Fin.ofNat 120 (8 * u.val + t.val)) =
        sliceS (Fin.ofNat 120 (8 * u.val + t.val)) := by
    intro u; fin_cases u
    · exact gr0 t
    · exact gr1 t
    · exact gr2 t
    · exact gr3 t
    · exact gr4 t
    · exact gr5 t
    · exact gr6 t
    · exact gr7 t
    · exact gr8 t
    · exact gr9 t
    · exact gr10 t
    · exact gr11 t
    · exact gr12 t
    · exact gr13 t
    · exact gr14 t
  have e : Fin.ofNat 120 (8 * u.val + t.val) = x := by
    apply Fin.ext
    change (8 * (x.val / 8) + x.val % 8) % 120 = x.val; omega
  have v := h u; rw [e] at v; exact v

private theorem members (l : List A) : frame l ↔ ∃ i : Fin 135, frameAt i = l := by
  rw [← framesOK, splitAll, show group = sliceS from funext gr,
    (by decide +kernel : allA.flatMap sliceS = List.ofFn frameAt), List.mem_ofFn]

private def tally (i : Fin 135) (v : Fin 9) : ℕ :=
  ((univ : Finset (Fin 135)).filter
      (fun j ↦ i < j ∧ meet (frameAt i) (frameAt j) = v.val)).card

private def weights : Array ℕ :=
  #[60133228544, 55838261248, 51543293952, 55838130176, 51543162880, 47248195584, 51543031808,
    47248064512, 42953097216, 47247933440, 42952966144, 38657998848, 42952835072, 38657867776,
    34362900480, 55837865984, 51542898688, 55837734912, 51542767616, 47247800320, 42952833024,
    47247669248, 42952701952, 38657734656, 34362767360, 38657603584, 34362636288, 55837601792,
    51542634496, 55837470720, 51542503424, 47247536128, 42952568832, 47247405056, 42952437760,
    38657470464, 34362503168, 38657339392, 34362372096, 47247272960, 42952305664, 47247141888,
    42952174592, 38657207296, 34362240000, 38657076224, 34362108928, 30067141632, 25772174336,
    30067010560, 25772043264, 47247008768, 42952041472, 47246877696, 42951910400, 38656943104,
    34361975808, 38656812032, 34361844736, 30066877440, 25771910144, 30066746368, 25771779072,
    38656679936, 34361712640, 38656548864, 34361581568, 30066614272, 25771646976, 30066483200,
    25771515904, 21476548608, 17181581312, 21476417536, 17181450240, 38656415744, 34361448448,
    38656284672, 34361317376, 30066350080, 25771382784, 30066219008, 25771251712, 21476284416,
    17181317120, 21476153344, 17181186048, 30066086912, 25771119616, 30065955840, 25770988544,
    21476021248, 17181053952, 21475890176, 17180922880, 12885955584, 8590988288, 12885824512,
    8590857216, 30065822720, 25770855424, 30065691648, 25770724352, 21475757056, 17180789760,
    21475625984, 17180658688, 12885691392, 8590724096, 12885560320, 8590593024, 21475493888,
    17180526592, 21475362816, 17180395520, 12885428224, 8590460928, 12885297152, 8590329856,
    4295362560, 395264, 4295231488, 264192, 21475229696, 17180262400, 21475098624,
    17180131328, 12885164032, 8590196736, 12885032960, 8590065664, 4295098368, 131072,
    4294967296, 0]

private def cell (i : Fin 135) (v : Fin 9) : ℕ :=
  (weights[i.val]! >>> (8 * v.val)) % 256

private def countF (s : List A) :=
  (s.filter (fun x ↦ decide (x.val < 56))).length

private theorem tw0 :
    ∀ t : Fin 5,
      ∀ v : Fin 9, tally (Fin.ofNat 135 (0 + t.val)) v = cell (Fin.ofNat 135 (0 + t.val)) v :=
  by decide +kernel

private theorem tw1 :
    ∀ t : Fin 5,
      ∀ v : Fin 9, tally (Fin.ofNat 135 (5 + t.val)) v = cell (Fin.ofNat 135 (5 + t.val)) v :=
  by decide +kernel

private theorem tw2 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (10 + t.val)) v = cell (Fin.ofNat 135 (10 + t.val)) v :=
  by decide +kernel

private theorem tw3 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (15 + t.val)) v = cell (Fin.ofNat 135 (15 + t.val)) v :=
  by decide +kernel

private theorem tw4 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (20 + t.val)) v = cell (Fin.ofNat 135 (20 + t.val)) v :=
  by decide +kernel

private theorem tw5 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (25 + t.val)) v = cell (Fin.ofNat 135 (25 + t.val)) v :=
  by decide +kernel

private theorem tw6 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (30 + t.val)) v = cell (Fin.ofNat 135 (30 + t.val)) v :=
  by decide +kernel

private theorem tw7 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (35 + t.val)) v = cell (Fin.ofNat 135 (35 + t.val)) v :=
  by decide +kernel

private theorem tw8 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (40 + t.val)) v = cell (Fin.ofNat 135 (40 + t.val)) v :=
  by decide +kernel

private theorem tw9 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (45 + t.val)) v = cell (Fin.ofNat 135 (45 + t.val)) v :=
  by decide +kernel

private theorem tw10 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (50 + t.val)) v = cell (Fin.ofNat 135 (50 + t.val)) v :=
  by decide +kernel

private theorem tw11 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (55 + t.val)) v = cell (Fin.ofNat 135 (55 + t.val)) v :=
  by decide +kernel

private theorem tw12 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (60 + t.val)) v = cell (Fin.ofNat 135 (60 + t.val)) v :=
  by decide +kernel

private theorem tw13 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (65 + t.val)) v = cell (Fin.ofNat 135 (65 + t.val)) v :=
  by decide +kernel

private theorem tw14 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (70 + t.val)) v = cell (Fin.ofNat 135 (70 + t.val)) v :=
  by decide +kernel

private theorem tw15 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (75 + t.val)) v = cell (Fin.ofNat 135 (75 + t.val)) v :=
  by decide +kernel

private theorem tw16 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (80 + t.val)) v = cell (Fin.ofNat 135 (80 + t.val)) v :=
  by decide +kernel

private theorem tw17 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (85 + t.val)) v = cell (Fin.ofNat 135 (85 + t.val)) v :=
  by decide +kernel

private theorem tw18 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (90 + t.val)) v = cell (Fin.ofNat 135 (90 + t.val)) v :=
  by decide +kernel

private theorem tw19 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (95 + t.val)) v = cell (Fin.ofNat 135 (95 + t.val)) v :=
  by decide +kernel

private theorem tw20 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (100 + t.val)) v = cell (Fin.ofNat 135 (100 + t.val)) v :=
  by decide +kernel

private theorem tw21 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (105 + t.val)) v = cell (Fin.ofNat 135 (105 + t.val)) v :=
  by decide +kernel

private theorem tw22 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (110 + t.val)) v = cell (Fin.ofNat 135 (110 + t.val)) v :=
  by decide +kernel

private theorem tw23 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (115 + t.val)) v = cell (Fin.ofNat 135 (115 + t.val)) v :=
  by decide +kernel

private theorem tw24 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (120 + t.val)) v = cell (Fin.ofNat 135 (120 + t.val)) v :=
  by decide +kernel

private theorem tw25 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (125 + t.val)) v = cell (Fin.ofNat 135 (125 + t.val)) v :=
  by decide +kernel

private theorem tw26 :
    ∀ t : Fin 5,
      ∀ v : Fin 9,
        tally (Fin.ofNat 135 (130 + t.val)) v = cell (Fin.ofNat 135 (130 + t.val)) v :=
  by decide +kernel

private theorem two (i : Fin 135) (v : Fin 9) : tally i v = cell i v := by
  let u : Fin 27 := ⟨i.val / 5, by omega⟩; let t : Fin 5 := Fin.ofNat 5 i.val;
  have h :
    ∀ u : Fin 27,
      tally (Fin.ofNat 135 (5 * u.val + t.val)) v =
        cell (Fin.ofNat 135 (5 * u.val + t.val)) v := by
    intro u; fin_cases u
    · exact tw0 t v
    · exact tw1 t v
    · exact tw2 t v
    · exact tw3 t v
    · exact tw4 t v
    · exact tw5 t v
    · exact tw6 t v
    · exact tw7 t v
    · exact tw8 t v
    · exact tw9 t v
    · exact tw10 t v
    · exact tw11 t v
    · exact tw12 t v
    · exact tw13 t v
    · exact tw14 t v
    · exact tw15 t v
    · exact tw16 t v
    · exact tw17 t v
    · exact tw18 t v
    · exact tw19 t v
    · exact tw20 t v
    · exact tw21 t v
    · exact tw22 t v
    · exact tw23 t v
    · exact tw24 t v
    · exact tw25 t v
    · exact tw26 t v
  have e : Fin.ofNat 135 (5 * u.val + t.val) = i := by
    apply Fin.ext
    change (5 * (i.val / 5) + i.val % 5) % 135 = i.val; omega
  have a := h u; rw [e] at a; exact a

set_option maxHeartbeats 1600000 in
-- Relate the finite root and frame counts to their quantified incidence statements.
private def basisB : Fin 8 → Fin 8 → ℤ :=
  ![![1, -1, -1, -1, -1, -1, -1, 1], ![-2, 2, 0, 0, 0, 0, 0, 0], ![0, -2, 2, 0, 0, 0, 0, 0],
    ![2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, -2, 2, 0, 0, 0, 0], ![0, 0, 0, -2, 2, 0, 0, 0],
    ![0, 0, 0, 0, -2, 2, 0, 0], ![0, 0, 0, 0, 0, -2, 2, 0]]

private def gramE8 : Fin 8 → Fin 8 → ℤ :=
  ![![2, -1, 0, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0, 0], ![0, -1, 2, -1, -1, 0, 0, 0],
    ![0, 0, -1, 2, 0, 0, 0, 0], ![0, 0, -1, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
    ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]

private theorem gramOK : ∀ i j : Fin 8, ∑ k : Fin 8, basisB i k * basisB j k = 4 * gramE8 i j := by
  decide +kernel

private theorem normOK : ∀ i : Fin 8, ∑ k : Fin 8, basisB i k ^ 2 = 8 := by
  decide +kernel

private theorem latticeFwd (v c : Fin 8 → ℤ)
    (hc : ∀ k : Fin 8, ∑ i : Fin 8, c i * basisB i k = v k) :
    (∀ k : Fin 8, v k % 2 = v 0 % 2) ∧ (∑ k : Fin 8, v k) % 4 = 0 := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
  simp only [basisB, Fin.sum_univ_eight, Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5 h6 h7
  have e1 : v 1 = v 0 + 2 * (-c 0 + 2 * c 1 - c 2) := by linarith
  have e2 : v 2 = v 0 + 2 * (-c 0 + c 1 + c 2 - c 3 - c 4) := by linarith
  have e3 : v 3 = v 0 + 2 * (-c 0 + c 1 - c 3 + c 4 - c 5) := by linarith
  have e4 : v 4 = v 0 + 2 * (-c 0 + c 1 - c 3 + c 5 - c 6) := by linarith
  have e5 : v 5 = v 0 + 2 * (-c 0 + c 1 - c 3 + c 6 - c 7) := by linarith
  have e6 : v 6 = v 0 + 2 * (-c 0 + c 1 - c 3 + c 7) := by linarith
  have e7 : v 7 = v 0 + 2 * (c 1 - c 3) := by linarith
  have es : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 = 4 * (c 3 - c 0) := by linarith
  refine ⟨fun k ↦ ?_, ?_⟩
  · have r (x L : ℤ) (e : x = v 0 + 2 * L) : x % 2 = v 0 % 2 :=
      (congrArg (· % 2) e).trans (Int.add_mul_emod_self_left _ _ _)
    fin_cases k
    exacts [rfl, r _ _ e1, r _ _ e2, r _ _ e3, r _ _ e4, r _ _ e5, r _ _ e6, r _ _ e7]
  · rw [Fin.sum_univ_eight, es]; exact Int.mul_emod_right _ _

private theorem latticeBwd (v : Fin 8 → ℤ) (hp : ∀ k : Fin 8, v k % 2 = v 0 % 2)
    (hs : (∑ k : Fin 8, v k) % 4 = 0) :
    ∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ i : Fin 8, c i * basisB i k = v k := by
  have w (k : Fin 8) : ∃ m, v k - v 0 = 2 * m :=
    Int.dvd_of_emod_eq_zero (Int.emod_emod_of_dvd _ (dvd_refl _) ▸
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hp k))
  obtain ⟨m1, hm1⟩ := w 1; obtain ⟨m2, hm2⟩ := w 2; obtain ⟨m3, hm3⟩ := w 3
  obtain ⟨m4, hm4⟩ := w 4; obtain ⟨m5, hm5⟩ := w 5; obtain ⟨m6, hm6⟩ := w 6
  obtain ⟨m7, hm7⟩ := w 7
  obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hs
  rw [Fin.sum_univ_eight] at ht
  refine ⟨![v 0 + 2 * m7, 3 * v 0 - (t - 2 * v 0) + m1 + m2 + m3 + m4 + m5 + m6 + 4 * m7,
    5 * v 0 + m2 + m3 + m4 + m5 + m6 + 5 * m7, 3 * v 0 + (t - 2 * v 0) + 2 * m7,
    4 * v 0 + m3 + m4 + m5 + m6 + 4 * m7, 3 * v 0 + m4 + m5 + m6 + 3 * m7,
    2 * v 0 + m5 + m6 + 2 * m7, v 0 + m6 + m7], fun k ↦ ?_⟩
  fin_cases k <;> simp [basisB, Fin.sum_univ_eight] <;> linarith


private theorem latticeNeg (v : Fin 8 → ℤ)
    (h : ∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ i : Fin 8, c i * basisB i k = v k) :
    ∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ i : Fin 8, c i * basisB i k = -v k := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i ↦ -c i, fun k ↦ ?_⟩
  rw [← hc k, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ ↦ by ring)

private theorem coordLattice (i : A) :
    ∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ j : Fin 8, c j * basisB j k = coord i k :=
  latticeBwd (coord i)
    ((by decide +kernel : ∀ i : A, ∀ k : Fin 8, coord i k % 2 = coord i 0 % 2) i)
    ((by decide +kernel : ∀ i : A, (∑ k : Fin 8, coord i k) % 4 = 0) i)

private theorem signChoice : ∀ l ∈ words [-2, 0, 2] 8 8 ++ words [-1, 1] 8 8,
    l.sum % 4 = 0 → l ∈ cand ∨ l.map (fun a ↦ -a) ∈ cand := by
  decide +kernel

private theorem rootsOfLattice (v : Fin 8 → ℤ)
    (hv : ∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ i : Fin 8, c i * basisB i k = v k)
    (hn : ∑ k : Fin 8, v k ^ 2 = 8) : ∃ i : A, v = coord i ∨ v = fun k ↦ -coord i k := by
  obtain ⟨c, hc⟩ := hv
  obtain ⟨hp, hs⟩ := latticeFwd v c hc
  have bd (k : Fin 8) : -2 ≤ v k ∧ v k ≤ 2 := by
    have le : v k ^ 2 ≤ 8 := by
      rw [← hn]
      exact Finset.single_le_sum (f := fun k ↦ v k ^ 2) (fun j _ ↦ sq_nonneg (v j))
        (Finset.mem_univ k)
    constructor <;> nlinarith
  have sq : sqs (List.ofFn v) = 8 := by
    have e : ((sqs (List.ofFn v) : ℕ) : ℤ) = ∑ k : Fin 8, v k ^ 2 := by
      simp only [sqs, List.map_ofFn, List.sum_ofFn, Function.comp_def, Nat.cast_sum,
        Nat.cast_pow, Int.natCast_natAbs, sq_abs]
    omega
  have inW : List.ofFn v ∈ words [-2, 0, 2] 8 8 ++ words [-1, 1] 8 8 := by
    rw [List.mem_append, wordOK, wordOK]
    rcases Int.emod_two_eq_zero_or_one (v 0) with h0 | h0
    · left; refine ⟨List.length_ofFn, sq, fun a ha ↦ ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      have := hp k; have := bd k; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    · right; refine ⟨List.length_ofFn, sq, fun a ha ↦ ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
      have := hp k; have := bd k; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have sm : (List.ofFn v).sum % 4 = 0 := by rw [List.sum_ofFn]; exact hs
  rcases signChoice _ inW sm with h | h
  · obtain ⟨i, hi⟩ := (corresponds _).mp ((allModel _).mp h)
    exact ⟨i, Or.inl (List.ofFn_injective hi).symm⟩
  · rw [List.map_ofFn] at h
    obtain ⟨i, hi⟩ := (corresponds _).mp ((allModel _).mp h)
    refine ⟨i, Or.inr ?_⟩
    funext k; have := congrFun (List.ofFn_injective hi) k; simp only [Function.comp_apply] at this
    omega

/-- **The doubled-coordinate model is the $E_8$ lattice of Cohn's (3.1), with these roots.**
The eight rows `b i` are integer vectors in doubled coordinates. After halving, their Gram matrix is
`gram`, the Gram matrix of Cohn's basis of $E_8$ in (3.1), whose diagram has nodes 1, 2, 3, 5, 6, 7,
8 in a row, with node 4 attached to node 3. In doubled coordinates the lattice they span consists of
exactly the integer vectors whose entries all have one parity and whose sum is divisible by four.
Its vectors of squared length eight in doubled coordinates, that is of norm two after halving, are
exactly the 120 vectors `coord i` of `intersections_of_e8_root_frames_through_one_root_line` and
their negatives.

Source: Henry Cohn, *A conceptual breakthrough in sphere packing*,
[arXiv:1611.01685v1](https://arxiv.org/pdf/1611.01685v1#page=8) (2016), §3, (3.1) and the
minimal squared length on pp. 8–9, for the definition of $E_8$ by its Gram matrix and for its
roots as the vectors of norm two. The identification with the coordinate model is proved here. -/
public theorem e8_doubled_coordinate_model :
    let pairAB : Fin 28 → Fin 8 × Fin 8 :=
      ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4),
        (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5),
        (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
    let coord (i : Fin 120) (j : Fin 8) : ℤ :=
      if i.val < 56 then
        let ab := pairAB (Fin.ofNat 28 (i.val / 2));
        if j = ab.1 then 2 else if j = ab.2 then (if i.val % 2 = 0 then -2 else 2) else 0
      else
        let n := i.val - 56;
        if j.val = 0 then 1
        else
          if j.val = 7 then (-1 : ℤ) ^ (∑ k : Fin 6, (n.testBit k.val).toNat)
          else if n.testBit (j.val - 1) then -1 else 1
    let b : Fin 8 → Fin 8 → ℤ :=
      ![![1, -1, -1, -1, -1, -1, -1, 1], ![-2, 2, 0, 0, 0, 0, 0, 0], ![0, -2, 2, 0, 0, 0, 0, 0],
        ![2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, -2, 2, 0, 0, 0, 0], ![0, 0, 0, -2, 2, 0, 0, 0],
        ![0, 0, 0, 0, -2, 2, 0, 0], ![0, 0, 0, 0, 0, -2, 2, 0]]
    let gram : Fin 8 → Fin 8 → ℤ :=
      ![![2, -1, 0, 0, 0, 0, 0, 0], ![-1, 2, -1, 0, 0, 0, 0, 0], ![0, -1, 2, -1, -1, 0, 0, 0],
        ![0, 0, -1, 2, 0, 0, 0, 0], ![0, 0, -1, 0, 2, -1, 0, 0], ![0, 0, 0, 0, -1, 2, -1, 0],
        ![0, 0, 0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, 0, 0, -1, 2]]
    (∀ i j : Fin 8, ∑ k : Fin 8, b i k * b j k = 4 * gram i j) ∧
      (∀ v : Fin 8 → ℤ,
        (∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ i : Fin 8, c i * b i k = v k) ↔
          (∀ k : Fin 8, v k % 2 = v 0 % 2) ∧ (∑ k : Fin 8, v k) % 4 = 0) ∧
      ∀ v : Fin 8 → ℤ,
        ((∃ c : Fin 8 → ℤ, ∀ k : Fin 8, ∑ i : Fin 8, c i * b i k = v k) ∧
            ∑ k : Fin 8, v k ^ 2 = 8) ↔
          ∃ i : Fin 120, v = coord i ∨ v = fun k ↦ -coord i k := by
  intro pairAB coord b gram
  refine ⟨gramOK, fun v ↦ ⟨fun ⟨c, hc⟩ ↦ latticeFwd v c hc, fun ⟨hp, hs⟩ ↦ latticeBwd v hp hs⟩,
    fun v ↦ ⟨fun ⟨hv, hn⟩ ↦ rootsOfLattice v hv hn, ?_⟩⟩
  rintro ⟨i, rfl | rfl⟩
  · exact ⟨coordLattice i,
      (by decide +kernel : ∀ i : A, (∑ j : Fin 8, MetaMathlibExt.coord i j ^ 2) = 8) i⟩
  · refine ⟨latticeNeg _ (coordLattice i), ?_⟩
    simp only [neg_sq]
    exact (by decide +kernel : ∀ i : A, (∑ j : Fin 8, MetaMathlibExt.coord i j ^ 2) = 8) i

private theorem perpendicularFrameMultiplicity :
    ∀ x : A, orth 0 x →
      ((univ : Finset (Fin 135)).filter (fun i ↦ x ∈ frameAt i)).card = 15 := by
  decide +kernel

private theorem rootFrameIntersectionCellCounts :
    ∀ v : Fin 9,
      (∑ i : Fin 135, cell i v) = (![0, 4320, 3780, 0, 945, 0, 0, 0, 0] : Fin 9 → ℕ) v := by
  decide +kernel

private theorem rootFrameIntersectionCounts (v : Fin 9) :
    (∑ i : Fin 135, tally i v) = (![0, 4320, 3780, 0, 945, 0, 0, 0, 0] : Fin 9 → ℕ) v := by
  calc
    (∑ i : Fin 135, tally i v) = ∑ i : Fin 135, cell i v :=
      sum_congr rfl fun i _ => two i v
    _ = _ := rootFrameIntersectionCellCounts v

/-- **Intersections of E8 root frames through one root line**

In doubled coordinates an $E_8$ root has squared length eight. Up to sign, either its only
nonzero coordinates are two entries of absolute value two, or all eight entries are signs
with an even number of minus signs. Choose the first nonzero coordinate positive, and fix
the root line represented by $(2,-2,0,0,0,0,0,0)$.

There are 135 unordered frames of eight mutually orthogonal root lines through this line.
There are 63 perpendicular lines, each in 15 such frames. Exactly 120 frames have four
integral lines, and 15 have eight. Distinct unordered pairs of frames intersect in one,
two, or four lines, with respective multiplicities 4320, 3780, and 945. A line is integral
when all its doubled coordinates are even. Increasing indices distinguish each unordered
frame once; the fixed line has index zero.

Source: Henry Cohn, *A conceptual breakthrough in sphere packing*,
[arXiv:1611.01685v1](https://arxiv.org/pdf/1611.01685v1#page=8) (2016), §3, (3.1) and the
minimal squared length on pp. 8–9. That these vectors and their negatives are the roots of the
lattice of (3.1) is `e8_doubled_coordinate_model`; the frame counts are derived here. -/
public theorem intersections_of_e8_root_frames_through_one_root_line :
    let pairAB : Fin 28 → Fin 8 × Fin 8 :=
      ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4),
        (1, 5), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5),
        (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
    let coord (i : Fin 120) (j : Fin 8) : ℤ :=
      if i.val < 56 then
        let ab := pairAB (Fin.ofNat 28 (i.val / 2));
        if j = ab.1 then 2 else if j = ab.2 then (if i.val % 2 = 0 then -2 else 2) else 0
      else
        let n := i.val - 56;
        if j.val = 0 then 1
        else
          if j.val = 7 then (-1 : ℤ) ^ (∑ k : Fin 6, (n.testBit k.val).toNat)
          else if n.testBit (j.val - 1) then -1 else 1
    let orth (a b : Fin 120) : Prop := ∑ j : Fin 8, coord a j * coord b j = 0
    letI dOrth (a b : Fin 120) : Decidable (orth a b) := by unfold orth; infer_instance
    let frame (l : List (Fin 120)) : Prop :=
      l.length = 8 ∧ 0 ∈ l ∧ l.Pairwise (fun a b ↦ a < b ∧ orth a b)
    let meet (l s : List (Fin 120)) : ℕ := (l.filter (fun a ↦ decide (a ∈ s))).length
    (∀ l : List ℤ,
        (l.length = 8 ∧
            (l.map (fun a ↦ a.natAbs ^ 2)).sum = 8 ∧
              ((∀ a ∈ l, a % 2 = 0) ∨ (∀ a ∈ l, a % 2 = 1)) ∧
                (((l.find? (· != 0)).getD 0 > 0) && (l.sum % 4 == 0)) = true) ↔
          ∃ i : Fin 120, List.ofFn (coord i) = l) ∧
      (∀ i : Fin 120, (∑ j : Fin 8, coord i j ^ 2) = 8) ∧
        Function.Injective coord ∧
          ∃ f : Fin 135 → List (Fin 120),
            Function.Injective f ∧
              (∀ l : List (Fin 120), frame l ↔ ∃ i : Fin 135, f i = l) ∧
                (((univ : Finset (Fin 120)).filter (fun x ↦ orth 0 x)).card = 63) ∧
                  (∀ x : Fin 120,
                      orth 0 x →
                        ((univ : Finset (Fin 135)).filter (fun i ↦ x ∈ f i)).card = 15) ∧
                    (∀ v : Fin 9,
                        ((univ : Finset (Fin 135)).filter
                              (fun i ↦
                                ((f i).filter (fun x ↦ decide (x.val < 56))).length =
                                  v.val)).card =
                          (if v.val = 4 then 120 else if v.val = 8 then 15 else 0)) ∧
                      ∀ v : Fin 9,
                        (∑ i : Fin 135,
                            ((univ : Finset (Fin 135)).filter
                                (fun j ↦ i < j ∧ meet (f i) (f j) = v.val)).card) =
                          (![0, 4320, 3780, 0, 945, 0, 0, 0, 0] : Fin 9 → ℕ) v := by
  intro pairAB coord orth frame meet
  refine ⟨corresponds, ?_, ?_, frameAt, ?_, members, ?_, ?_, ?_, ?_⟩
  · exact (by decide +kernel : ∀ i : A, (∑ j : Fin 8, MetaMathlibExt.coord i j ^ 2) = 8)
  · intro i j eq;
    exact
      (by decide +kernel :
          ∀ i j : A,
            (∀ k : Fin 8, MetaMathlibExt.coord i k = MetaMathlibExt.coord j k) → i = j)
        i j (congrFun eq)
  · intro i j h;
    exact (by decide +kernel : ∀ i j : Fin 135, frameAt i = frameAt j → i = j) i j h
  · exact
      (by decide +kernel :
        ((univ : Finset A).filter (fun x ↦ MetaMathlibExt.orth 0 x)).card = 63)
  · exact perpendicularFrameMultiplicity
  · exact
      (by decide +kernel :
        ∀ v : Fin 9,
          ((univ : Finset (Fin 135)).filter (fun i ↦ countF (frameAt i) = v.val)).card =
            (if v.val = 4 then 120 else if v.val = 8 then 15 else 0))
  · exact rootFrameIntersectionCounts

end MetaMathlibExt
