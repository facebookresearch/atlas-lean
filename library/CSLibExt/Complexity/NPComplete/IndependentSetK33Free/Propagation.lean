/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetK33Free.Cell

/-!
# Propagation in a tight cell

A rule names a group member and, for each other member, a neighbor blocking it.
When all the blocking neighbors are selected, the named vertex must be selected.
The rules follow the tap pairs in both directions and visit the gates in circuit
order. Checking every rule against the actual groups and edges avoids depending
on any convention for ordering taps. In the other direction a table of bitsets
supplies witnesses for all input choices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Cell

private abbrev Rule := ℕ × List (ℕ × ℕ)

private def rules (d neg : Bool) : List Rule :=
  (310, []) :: (186 + d.toNat, [(186 + (!d).toNat, 310)]) ::
  [(16, [(17, 18)]), (14, [(15, 16)]), (12, [(13, 14)]), (10, [(11, 12)]), (8, [(9, 10)]),
   (6, [(7, 8)]), (4, [(5, 6)]), (2, [(3, 4)]), (0, [(1, 2)]), (1, [(0, 19)]), (3, [(2, 1)]),
   (5, [(4, 3)]), (7, [(6, 5)]), (9, [(8, 7)]), (11, [(10, 9)]), (13, [(12, 11)]),
   (15, [(14, 13)]), (17, [(16, 15)]), (38, [(39, 40)]), (36, [(37, 38)]), (34, [(35, 36)]),
   (32, [(33, 34)]), (30, [(31, 32)]), (28, [(29, 30)]), (26, [(27, 28)]), (24, [(25, 26)]),
   (22, [(23, 24)]), (20, [(21, 22)]), (21, [(20, 41)]), (23, [(22, 21)]), (25, [(24, 23)]),
   (27, [(26, 25)]), (29, [(28, 27)]), (31, [(30, 29)]), (33, [(32, 31)]), (35, [(34, 33)]),
   (37, [(36, 35)]), (39, [(38, 37)]), (184, [(185, 186)]), (188, [(189, 184)]),
   (189, [(188, 187)]), (185, [(184, 189)]), (212, [(210, 17), (211, 21)]), (54, [(55, 212)]),
   (214, [(213, 14)]), (43, [(42, 214)]), (216, [(215, 22)]), (53, [(52, 216)]),
   (52, [(53, 54)]), (50, [(51, 52)]), (48, [(49, 50)]), (46, [(47, 48)]), (44, [(45, 46)]),
   (42, [(43, 44)]), (45, [(44, 43)]), (47, [(46, 45)]), (49, [(48, 47)]), (51, [(50, 49)]),
   (53, [(52, 51)]), (55, [(54, 53)]), (43, [(42, 55)]), (45, [(44, 43)]), (47, [(46, 45)]),
   (49, [(48, 47)]), (51, [(50, 49)]), (219, [(217, 13), (218, 45)]), (64, [(65, 219)]),
   (221, [(220, 10)]), (57, [(56, 221)]), (223, [(222, 46)]), (63, [(62, 223)]),
   (62, [(63, 64)]), (60, [(61, 62)]), (58, [(59, 60)]), (56, [(57, 58)]), (59, [(58, 57)]),
   (61, [(60, 59)]), (63, [(62, 61)]), (65, [(64, 63)]), (57, [(56, 65)]), (59, [(58, 57)]),
   (61, [(60, 59)]), (226, [(224, 25), (225, 51)]), (74, [(75, 226)]), (228, [(227, 26)]),
   (73, [(72, 228)]), (230, [(229, 48)]), (67, [(66, 230)]), (72, [(73, 74)]), (70, [(71, 72)]),
   (68, [(69, 70)]), (66, [(67, 68)]), (69, [(68, 67)]), (71, [(70, 69)]), (73, [(72, 71)]),
   (75, [(74, 73)]), (67, [(66, 75)]), (69, [(68, 67)]), (71, [(70, 69)]),
   (233, [(231, 61), (232, 69)]), (94, [(95, 233)]), (235, [(234, 58)]), (97, [(96, 235)]),
   (237, [(236, 70)]), (93, [(92, 237)]), (92, [(93, 94)]), (90, [(91, 92)]), (88, [(89, 90)]),
   (86, [(87, 88)]), (84, [(85, 86)]), (82, [(83, 84)]), (80, [(81, 82)]), (78, [(79, 80)]),
   (76, [(77, 78)]), (96, [(97, 76)]), (95, [(94, 93)]), (97, [(96, 95)]), (77, [(76, 97)]),
   (79, [(78, 77)]), (81, [(80, 79)]), (83, [(82, 81)]), (85, [(84, 83)]), (87, [(86, 85)]),
   (89, [(88, 87)]), (91, [(90, 89)]), (93, [(92, 91)]), (95, [(94, 93)]),
   (240, [(238, 29), (239, 91)]), (110, [(111, 240)]), (242, [(241, 30)]), (109, [(108, 242)]),
   (244, [(243, 88)]), (99, [(98, 244)]), (108, [(109, 110)]), (106, [(107, 108)]),
   (104, [(105, 106)]), (102, [(103, 104)]), (100, [(101, 102)]), (98, [(99, 100)]),
   (101, [(100, 99)]), (103, [(102, 101)]), (105, [(104, 103)]), (107, [(106, 105)]),
   (109, [(108, 107)]), (111, [(110, 109)]), (99, [(98, 111)]), (101, [(100, 99)]),
   (103, [(102, 101)]), (105, [(104, 103)]), (107, [(106, 105)]),
   (247, [(245, 33), (246, 107)]), (120, [(121, 247)]), (249, [(248, 34)]), (119, [(118, 249)]),
   (251, [(250, 104)]), (113, [(112, 251)]), (118, [(119, 120)]), (116, [(117, 118)]),
   (114, [(115, 116)]), (112, [(113, 114)]), (115, [(114, 113)]), (117, [(116, 115)]),
   (119, [(118, 117)]), (121, [(120, 119)]), (113, [(112, 121)]), (115, [(114, 113)]),
   (117, [(116, 115)]), (254, [(252, 87), (253, 101)]), (130, [(131, 254)]), (256, [(255, 84)]),
   (123, [(122, 256)]), (258, [(257, 102)]), (129, [(128, 258)]), (128, [(129, 130)]),
   (126, [(127, 128)]), (124, [(125, 126)]), (122, [(123, 124)]), (125, [(124, 123)]),
   (127, [(126, 125)]), (129, [(128, 127)]), (131, [(130, 129)]), (123, [(122, 131)]),
   (125, [(124, 123)]), (127, [(126, 125)]), (261, [(259, 115), (260, 127)]),
   (138, [(139, 261)]), (263, [(262, 116)]), (137, [(136, 263)]), (265, [(264, 124)]),
   (141, [(140, 265)]), (136, [(137, 138)]), (134, [(135, 136)]), (132, [(133, 134)]),
   (140, [(141, 132)]), (139, [(138, 137)]), (141, [(140, 139)]), (133, [(132, 141)]),
   (135, [(134, 133)]), (137, [(136, 135)]), (139, [(138, 137)]), (268, [(266, 9), (267, 77)]),
   (150, [(151, 268)]), (270, [(269, 6)]), (153, [(152, 270)]), (272, [(271, 78)]),
   (149, [(148, 272)]), (148, [(149, 150)]), (146, [(147, 148)]), (144, [(145, 146)]),
   (142, [(143, 144)]), (154, [(155, 142)]), (152, [(153, 154)]), (151, [(150, 149)]),
   (153, [(152, 151)]), (155, [(154, 153)]), (143, [(142, 155)]), (145, [(144, 143)]),
   (147, [(146, 145)]), (149, [(148, 147)]), (151, [(150, 149)]), (275, [(273, 5), (274, 155)]),
   (162, [(163, 275)]), (277, [(276, 2)]), (165, [(164, 277)]), (279, [(278, 142)]),
   (161, [(160, 279)]), (160, [(161, 162)]), (158, [(159, 160)]), (156, [(157, 158)]),
   (164, [(165, 156)]), (163, [(162, 161)]), (165, [(164, 163)]), (157, [(156, 165)]),
   (159, [(158, 157)]), (161, [(160, 159)]), (163, [(162, 161)]),
   (282, [(280, 81), (281, 147)]), (172, [(173, 282)]), (284, [(283, 82)]), (171, [(170, 284)]),
   (286, [(285, 144)]), (175, [(174, 286)]), (170, [(171, 172)]), (168, [(169, 170)]),
   (166, [(167, 168)]), (174, [(175, 166)]), (173, [(172, 171)]), (175, [(174, 173)]),
   (167, [(166, 175)]), (169, [(168, 167)]), (171, [(170, 169)]), (173, [(172, 171)]),
   (289, [(287, 159), (288, 167)]), (180, [(181, 289)]), (291, [(290, 156)]),
   (183, [(182, 291)]), (293, [(292, 168)]), (179, [(178, 293)]), (178, [(179, 180)]),
   (176, [(177, 178)]), (182, [(183, 176)]), (181, [(180, 179)]), (183, [(182, 181)]),
   (177, [(176, 183)]), (179, [(178, 177)]), (181, [(180, 179)]),
   (296, [(294, (if neg then 38 else 39)), (295, 189)]), (196, [(197, 296)]),
   (298, [(297, (if neg then 37 else 36))]), (199, [(198, 298)]), (300, [(299, 184)]),
   (195, [(194, 300)]), (194, [(195, 196)]), (192, [(193, 194)]), (190, [(191, 192)]),
   (198, [(199, 190)]), (197, [(196, 195)]), (199, [(198, 197)]), (191, [(190, 199)]),
   (193, [(192, 191)]), (195, [(194, 193)]), (197, [(196, 195)]),
   (303, [(301, 134), (302, 191)]), (206, [(207, 303)]), (305, [(304, 133)]),
   (209, [(208, 305)]), (307, [(306, 192)]), (205, [(204, 307)]), (204, [(205, 206)]),
   (202, [(203, 204)]), (200, [(201, 202)]), (208, [(209, 200)]), (207, [(206, 205)]),
   (209, [(208, 207)]), (201, [(200, 209)]), (203, [(202, 201)]), (205, [(204, 203)]),
   (207, [(206, 205)])]

private def witness : Bool → Bool → Bool → Bool → ℕ
  | false, false, false, false =>
    3832216796221682221094357998849047974631083250883111599895355350438966396345499955291913278805
  | false, false, false, true =>
    3831993995411770636678672387601878198894718246527554388117942022577318260890838340339674469717
  | false, false, true, false =>
    3831198278233514978051223776004843286065476018417217288178441881336793091391514631992511911253
  | false, false, true, true =>
    3953261293377933011501840794990546423809901350038343004019469367819348256833349115481240720725
  | false, true, false, false =>
    3832001445543178229491908127769526427878060550983581670716954537892256917117195211190313506133
  | false, true, false, true =>
    3832224246353089813907593739016696203614425555339138882494367865753905052571856826142552315221
  | false, true, true, false =>
    3953268743509340604315076535158194652793243654494370286618481883134286913059705986331879757141
  | false, true, true, true =>
    3831205728364922570864459516172491515048818322873244570777454396651731747617871502843150947669
  | true, false, false, false =>
    3852587204926817528838355047880575579255573453026668766709140360077024034064839141059687262890
  | true, false, false, true =>
    3852364404116905944422669436633405803519208448671111554931727032215375898610177526107448453802
  | true, false, true, false =>
    3851568686938650285795220825036370890689966220560774454992226890974850729110853817760285895338
  | true, false, true, true =>
    3981779845988406263590911626775163575205505110072604106762310602807363348530861715716910525098
  | true, true, false, false =>
    3852365598406495652107524267743863546985002421269629302974469068335464242353713077348362529450
  | true, true, false, true =>
    3852588399216407236523209878991033322721367425625186514751882396197112377808374692300601338538
  | true, true, true, false =>
    3981781040277995971275766457885621318671299082671121854805052638927451692274397266957824600746
  | true, true, true, true =>
    3851569881228239993480075656146828634155760193159292203034968927094939072854389369001199970986

private def valid (es : List (ℕ × ℕ)) (r : Rule) : Bool :=
  (groups.any fun g => g.all fun v =>
    v == r.1 || r.2.any (fun e => e.1 == v)) &&
    r.2.all fun e => es.contains (min e.1 e.2, max e.1 e.2)

private def fire (p : ℕ) (r : Rule) : ℕ :=
  if r.2.all (fun e => p.testBit e.2) then p ||| 2 ^ r.1 else p

private def initial (w n : Bool) := 2 ^ port 18 w ||| 2 ^ port 40 n

private def output (w n d neg : Bool) := (rules d neg).foldl fire (initial w n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Check all 300 implications against the 150 groups and the edges for each sign and pin.
private theorem rules_valid (d neg : Bool) :
    (rules d neg).all (valid (edges d neg false false)) = true := by
  cases d <;> cases neg <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Run the checked propagation order on the sixteen choices of inputs.
private theorem propagated (w n d neg : Bool) :
    let p := output w n d neg
    p.testBit (port 176 n) && p.testBit (port 202 (east w n d neg)) &&
      p.testBit (port 0 w) && p.testBit (port 200 (east w n d neg)) = true := by
  cases w <;> cases n <;> cases d <;> cases neg <;> decide +kernel

private def check (w n d neg : Bool) : Bool :=
  let s := (witness w n d neg).testBit
  groups.all (fun g => g.any s) &&
    (edges d neg (!w) (east w n d neg)).all (fun e => !(s e.1 && s e.2)) &&
    s (port 18 w) && s (port 40 n) && s (port 176 n) && s (port 202 (east w n d neg))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Compare all sixteen selected sets with every group and enabled edge.
private theorem check_true (w n d neg : Bool) : check w n d neg = true := by
  cases w <;> cases n <;> cases d <;> cases neg <;> decide +kernel

private theorem weaken (d neg : Bool) {l r l' r' : Bool}
    (hl : l → l') (hr : r → r') : edges d neg l r ⊆ edges d neg l' r' := by
  intro e he
  simp only [edges, List.mem_append] at he ⊢
  refine he.imp_right (Or.imp_right (Or.imp ?_ ?_))
  · split <;> simp_all
  · split <;> simp_all

variable {d neg l r : Bool} {s : ℕ → Bool}

private theorem forced (hs : Tight s d neg l r) {w n : Bool}
    (hw : s (port 18 w)) (hn : s (port 40 n)) :
    ∀ v, (output w n d neg).testBit v → s v := by
  unfold output
  refine List.foldlRecOn (motive := fun p : ℕ => ∀ v, p.testBit v → s v)
    _ _ ?_ ?_
  · intro v h
    simp only [initial, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with rfl | rfl <;> assumption
  intro p hp t ht v hv
  unfold fire at hv
  split at hv
  next h =>
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hv
    rcases hv with hv | rfl
    · exact hp _ hv
    have hv := List.all_eq_true.mp (rules_valid d neg) _ ht
    simp only [valid, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, List.contains_iff_mem] at hv
    obtain ⟨⟨g, hg, hg'⟩, hblock⟩ := hv
    obtain ⟨x, hx, hx'⟩ := hs.1 g hg
    rcases hg' x hx with hxt | ⟨⟨a, b⟩, he, rfl⟩
    · exact hxt ▸ hx'
    have hb := hp b (List.all_eq_true.mp h _ he)
    have hbad := hs.2 _ (weaken d neg (by simp) (by simp) (hblock _ he))
    rcases Nat.le_total a b with hab | hab
    · simp [Nat.min_eq_left hab, Nat.max_eq_right hab, hx', hb] at hbad
    · simp [Nat.min_eq_right hab, Nat.max_eq_left hab, hx', hb] at hbad
  next => exact hp v hv

private theorem input (hs : Tight s d neg l r) (i : ℕ) (hi : [i, i + 1] ∈ groups) :
    ∃ b, s (port i b) := by
  obtain ⟨v, hv, hv'⟩ := hs.1 _ hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl
  · exact ⟨false, hv'⟩
  · exact ⟨true, hv'⟩

private theorem pin (hs : Tight s d neg l r) (i : ℕ) (hi : [i] ∈ groups) : s i := by
  simpa using hs.1 _ hi

/-- For every tight selection there exist bits `w` and `n` selected at the west and north
ports, respectively. The south port selects `n` and the east port selects `east w n d neg`.
If the left flag is set then `w = false`, and if the right flag is set the east bit is true. -/
public theorem read (hs : Tight s d neg l r) :
    ∃ w n, Signals s w n d neg ∧ (l → w = false) ∧ (r → east w n d neg) := by
  obtain ⟨w, hw⟩ := input hs 18 (by decide +kernel)
  obtain ⟨n, hn⟩ := input hs 40 (by decide +kernel)
  have h := propagated w n d neg
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hS, hE⟩, hW⟩, hR⟩ := h
  have hf := forced hs hw hn
  refine ⟨w, n, ⟨hw, hn, hf _ hS, hf _ hE⟩, ?_, ?_⟩
  · intro hl
    cases w with
    | false => rfl
    | true =>
      have hm : (1, 308) ∈ edges d neg l r :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (by simp [hl])))
      exact (hs.2 _ hm ⟨hf _ hW, pin hs 308 (by decide +kernel)⟩).elim
  · intro hr
    cases he : east w n d neg with
    | true => rfl
    | false =>
      rw [he] at hR
      have hm : (200, 309) ∈ edges d neg l r :=
        List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp [hr])))
      exact (hs.2 _ hm ⟨hf _ hR, pin hs 309 (by decide +kernel)⟩).elim

/-- Suppose `w = false` if the left flag is set and `east w n d neg` is true if the right
flag is set. There exists a tight selection with `w` at the west port, `n` at both north
and south ports and `east w n d neg` at the east port. -/
public theorem realize (w n d neg l r : Bool) (hl : l → w = false)
    (hr : r → east w n d neg) :
    ∃ s, Tight s d neg l r ∧ Signals s w n d neg := by
  have h := check_true w n d neg
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, he⟩, hw⟩, hn⟩, hS⟩, hE⟩ := h
  refine ⟨(witness w n d neg).testBit, ⟨hg, ?_⟩, hw, hn, hS, hE⟩
  intro e hm
  have hn' := he e (weaken d neg (l' := !w) (fun h => by simp [hl h]) hr hm)
  simpa only [Bool.not_eq_true', ← Bool.and_eq_true, Bool.not_eq_true] using hn'

/-- In a tight selection the two values at any tap pair cannot both be chosen. -/
public theorem exclusive (hs : Tight s d neg l r) {i : ℕ} (hi : [i, i + 1] ∈ groups)
    {a b : Bool} (ha : s (port i a)) (hb : s (port i b)) : a = b := by
  have h := hs.2 (i, i + 1) (List.mem_append_left _
    (clique _ hi _ (by simp) _ (by simp) (Nat.lt_succ_self i)))
  cases a <;> cases b
  · rfl
  · exact (h ⟨ha, hb⟩).elim
  · exact (h ⟨hb, ha⟩).elim
  · rfl

end MetaMathlibExt.Complexity.NPComplete.IndependentSetK33Free.Cell
