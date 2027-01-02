/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Tile

/-!
# Norinori crossings and switches

A column carries an assignment bit. On an unsatisfied literal or a blank, the row also
carries a bit, represented by a black square at the west or east port. A satisfied literal
can omit both of these squares. These are sufficient patterns, not a uniqueness claim.

The central room of a crossing is a two-by-two square: its four possible dominoes block
one vertical and one horizontal wire each. The positive switch replaces it by the six
squares shown below, with the first square of each wire labelled by its direction. The
bottom horizontal domino blocks the south wire alone.

```
  N
 ###E
 W#
  ##
  S
```

The lists are local certificates checked by `Tile`. In each `Corners` list the rooms are
grouped in triples. The `Wires` list includes the centre last, after the rooms along the
four wires, in elimination order. `Paths` traverses each wire in geometric order instead.
The `Ink` lists give the positions of the black squares in the forward construction.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Tile

@[expose] def ports (s : Option Bool) (a d : Bool) : Ports :=
  ⟨!a, d && s != some a, a, !d && s != some a⟩

-- Keep the connectivity order when the switch moves squares between wires and corners.
private def tileCorners (switch : Bool) : Rooms :=
  let crossOnly (x : ℕ) := if switch then [] else [x]
  let switchOnly (x : ℕ) := if switch then [x] else []
  let westTip := if switch then 218 else 219
  [[65, 66, 67],
   [87, 108],
   [westTip, 198, 197, 177, 196, 176, 156, 195, 175, 155, 135, 194, 174, 154, 134, 173, 153, 133,
    113, 93, 192, 172, 152, 132, 112, 92, 191, 171, 151, 131, 109, 111, 91, 71, 51, 190, 170,
    150, 130, 110, 88, 90, 70, 50, 30, 189, 169, 149, 129, 89, 69, 49, 29, 9, 168, 148, 128, 68,
    48, 28, 8, 147, 127, 107, 47, 27, 7, 126, 106, 86, 46, 26, 6, 105, 85, 45, 25, 5, 84, 64,
    44, 24, 4, 63, 43, 23, 3, 42, 22, 2, 21, 1, 0],
   [79, 80, 81],
   [101, 122],
   [209, 208, 188, 207, 187, 167, 206, 186, 166, 146, 185, 165, 145, 123, 125, 204, 184, 164,
    144, 124, 102, 104, 183, 163, 143, 103, 83, 200, 202, 182, 162, 142, 82, 62, 179, 181, 161,
    141, 121, 61, 41, 180, 158, 160, 140, 120, 100, 60, 40, 20, 159, 139, 119, 99, 59, 39, 19,
    138, 116, 118, 98, 78, 58, 38, 18, 117, 97, 77, 57, 37, 17, 96, 76, 56, 36, 16, 75, 55, 35,
    15, 74, 54, 34, 14, 53, 33, 13, 32, 12, 11],
   [359, 360, 361],
   [339, 318],
   [429, 428, 408, 427, 407, 387, 426, 406, 386, 366, 425, 405, 385, 365, 424, 404, 384, 364,
    344, 324, 423, 403, 383, 363, 343, 323] ++ switchOnly 303 ++
    [422, 402, 382, 362, 342, 322, 302, 282] ++ crossOnly 262 ++
    [421, 401, 381, 341, 321, 301, 281, 261, 420, 400, 380, 340, 320, 300, 280, 260] ++
    crossOnly 238 ++ [399, 379, 319, 299, 279, 259, 237, 378, 358, 338, 298, 278, 258, 236,
    357, 337, 317, 297, 277, 257, 235, 336, 316, 296, 276, 256, 315, 295, 275, 255, 294, 274,
    254, 273, 253, 233, 252, 232, 231],
   [373, 374, 375],
   [353, 332],
   [440, 439, 419, 438, 418, 398, 437, 417, 397, 377, 436, 416, 396, 376, 356, 435, 415, 395,
    355, 335, 434, 414, 394, 354, 334, 314, 431, 433, 413, 393, 333, 313, 293, 251, 432, 410,
    412, 392, 372, 352, 312, 292, 272, 250, 411, 389, 391, 371, 351, 331, 311, 291, 271, 249,
    390, 370, 350, 330, 310, 290, 270, 369, 347, 349, 329, 309, 289, 269, 247, 348] ++
    switchOnly 326 ++ [328, 308, 288, 268, 327, 305, 307, 287, 267, 245, 306] ++
    switchOnly 284 ++ [286, 266, 285, 265, 264, 243] ++ switchOnly 242]

private def tileWires (south : Rooms) (westOut : ℕ) (centre : List ℕ) : Rooms :=
  [[137, 136, 115, 114],
   [199, 178, 157],
   [95, 94, 73, 72],
   [52, 31, 10],
   [244, 223, 222, 201],
   [246, 225, 224, 203],
   [248, 227, 226, 205],
   [230, 229, 228]] ++ south ++
  [[430, 409, 388],
   [234, 213, 214, 193],
   [217, 216, 215],
   [240, 239, westOut],
   [212, 211, 210],
   centre]

private def wirePaths (southStart : List Step) (westOut : ℕ) : Paths :=
  ⟨[([199, 178, 157], 199, 157),
     ([137, 136, 115, 114], 136, 115),
     ([95, 94, 73, 72], 94, 73),
     ([52, 31, 10], 52, 10)],
   [([244, 223, 222, 201], 222, 223),
     ([246, 225, 224, 203], 224, 225),
     ([248, 227, 226, 205], 226, 227),
     ([230, 229, 228], 228, 230)],
   southStart ++ [([368, 367, 346, 345], 346, 367), ([430, 409, 388], 388, 430)],
   [([240, 239, westOut], 240, westOut),
     ([217, 216, 215], 217, 215),
     ([234, 213, 214, 193], 214, 213),
     ([212, 211, 210], 212, 210)]⟩

-- The corner ink is fixed. Each wire's black squares depend only on its port and shape.
private def outerInk (switch : Bool) (p : Ports) : List ℕ :=
  let north := if p.north then [157, 178, 115, 114, 73, 72, 10, 31]
    else [199, 178, 136, 137, 94, 95, 52, 31]
  let east := if p.east then [223, 244, 225, 246, 227, 248, 230, 229]
    else [222, 201, 224, 203, 226, 205, 228, 229]
  let south := match switch, p.south with
    | false, false => [263, 284, 304, 303, 346, 345, 388, 409]
    | false, true => [283, 284, 325, 326, 367, 368, 430, 409]
    | true, false => [283, 304, 346, 345, 388, 409]
    | true, true => [325, 304, 367, 368, 430, 409]
  let westOut := if switch then 238 else 218
  let west := if p.west then [westOut, 239, 215, 216, 213, 234, 210, 211]
    else [240, 239, 217, 216, 214, 193, 212, 211]
  [87, 108, 65, 67, 44, 46, 101, 122, 79, 81, 58, 60, 339, 318, 359, 361, 380, 382,
   353, 332, 373, 375, 394, 396] ++ north ++ east ++ south ++ west

/-! ### Crossing with no literal -/

private def crossCorners : Rooms := tileCorners false

private def crossWires : Rooms :=
  tileWires [[326, 325, 304, 303], [283, 284, 263], [368, 367, 346, 345]] 218 [242, 241, 221, 220]

private def crossPaths : Paths :=
  wirePaths [([283, 284, 263], 263, 283), ([326, 325, 304, 303], 304, 325)] 218

def cross : Rooms := crossWires ++ crossCorners

theorem cross_valid : valid cross := by decide +kernel

private theorem cross_sound {B : ℕ → Prop} (h : Local cross B) :
    Gates (Occupied B) none :=
  gate_sound h cross_valid (by decide +kernel) (by decide +kernel)
    (r := [242, 241, 221, 220]) (t := crossPaths) (by decide +kernel)

private def crossInk (a d : Bool) : List ℕ :=
  let centre := match a, d with
    | false, false => [220, 241]
    | false, true => [220, 221]
    | true, false => [242, 241]
    | true, true => [221, 242]
  centre ++ outerInk false (ports none a d)

private theorem cross_fill (a d : Bool) :
    ∃ B, Filling cross (ports none a d) B := by
  refine check_sound cross_valid (black := crossInk a d) ?_
  cases a <;> cases d <;> decide +kernel

/-! ### Positive literal -/

private def positiveCorners : Rooms := tileCorners true

private def positiveWires : Rooms :=
  tileWires [[368, 367, 346, 345], [325, 304, 283]] 238 [263, 262, 241, 221, 220, 219]

private def positivePaths : Paths :=
  wirePaths [([325, 304, 283], 283, 325)] 238

def positive : Rooms := positiveWires ++ positiveCorners

theorem positive_valid : valid positive := by decide +kernel

private theorem positive_sound {B : ℕ → Prop} (h : Local positive B) :
    Gates (Occupied B) (some true) :=
  gate_sound h positive_valid (by decide +kernel) (by decide +kernel)
    (r := [263, 262, 241, 221, 220, 219]) (t := positivePaths) (by decide +kernel)

private def positiveInk (a d : Bool) : List ℕ :=
  let centre := if a then [262, 263] else if d then [220, 221] else [220, 219]
  centre ++ outerInk true (ports (some true) a d)

private theorem positive_fill (a d : Bool) :
    ∃ B, Filling positive (ports (some true) a d) B := by
  refine check_sound positive_valid (black := positiveInk a d) ?_
  cases a <;> cases d <;> decide +kernel

/-! ### Negative literal (a half turn of the positive tile) -/

private def halfTurnSquares (xs : List ℕ) : List ℕ := xs.map (440 - ·)

private def negativeCorners : Rooms :=
  positiveCorners.map halfTurnSquares

private def negativeWires : Rooms :=
  positiveWires.map halfTurnSquares

private def halfTurnPath (path : List Step) : List Step :=
  path.map fun (r, i, o) => (halfTurnSquares r, 440 - i, 440 - o)

private def negativePaths : Paths :=
  ⟨halfTurnPath positivePaths.south, halfTurnPath positivePaths.west,
   halfTurnPath positivePaths.north, halfTurnPath positivePaths.east⟩

def negative : Rooms := negativeWires ++ negativeCorners

theorem negative_valid : valid negative := by decide +kernel

private theorem negative_sound {B : ℕ → Prop} (h : Local negative B) :
    Gates (Occupied B) (some false) :=
  gate_sound h negative_valid (by decide +kernel) (by decide +kernel)
    (r := [177, 178, 199, 219, 220, 221]) (t := negativePaths) (by decide +kernel)

private def negativeInk (a d : Bool) : List ℕ :=
  halfTurnSquares (positiveInk (!a) (!d))

private theorem negative_fill (a d : Bool) :
    ∃ B, Filling negative (ports (some false) a d) B := by
  refine check_sound negative_valid (black := negativeInk a d) ?_
  cases a <;> cases d <;> decide +kernel

/-! ### The frame closing each row -/

def cap : Rooms :=
  [[210, 211], [229, 230], (List.range 207) ++ [209, 208, 207] ++
    List.range' 212 17 ++ List.range' 231 210]

@[expose] def ends : Ports := ⟨false, true, false, true⟩

theorem cap_valid : valid cap := by decide +kernel

theorem cap_fill : ∃ B, Filling cap ends B :=
  check_sound cap_valid (black := [210, 211, 229, 230, 220, 221]) (by decide +kernel)

theorem cap_sound {B : ℕ → Prop} (h : Local cap B) : Occupied B 210 ∧ Occupied B 230 := by
  obtain ⟨a, b⟩ := h.forced (show [210, 211] ∈ cap by decide +kernel)
  obtain ⟨c, d⟩ := h.forced (show [229, 230] ∈ cap by decide +kernel)
  exact ⟨⟨a, 211, b, by decide⟩, d, 229, c, by decide⟩

/-! ### Uniform interface -/

def tile : Option Bool → Rooms
  | none => cross
  | some false => negative
  | some true => positive

theorem tile_valid (s : Option Bool) : valid (tile s) := by
  match s with
  | none => exact cross_valid
  | some false => exact negative_valid
  | some true => exact positive_valid

theorem tile_fill (s : Option Bool) (a d : Bool) : ∃ B, Filling (tile s) (ports s a d) B := by
  match s with
  | none => exact cross_fill a d
  | some false => exact negative_fill a d
  | some true => exact positive_fill a d

theorem tile_sound (s : Option Bool) {B : ℕ → Prop} (h : Local (tile s) B) :
    Gates (Occupied B) s := by
  match s with
  | none => exact cross_sound h
  | some false => exact negative_sound h
  | some true => exact positive_sound h

end MetaMathlibExt.Complexity.NPComplete.Norinori.Tile
