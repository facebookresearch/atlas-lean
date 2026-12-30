/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HeyawakeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Tactic.Ring

/-!
# HEYAWAKE is NP-hard

This module proves `satDec_polyManyOneRed_heyawake`: SAT reduces in polynomial time to HEYAWAKE
(`heyawakeDec`). The reduction is derived here, from MONOTONE 3-SAT
(`MonotoneThreeSat.monotoneThreeSat_npComplete`); the source below is credited for the result
only.

Source:
M. Holzer and O. Ruepp, "The troubles of interior design: a complexity analysis of the game
Heyawake", Fun with Algorithms (FUN 2007), Lecture Notes in Computer Science 4475 (2007),
198-212, doi:10.1007/978-3-540-72914-3_18.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Heyawake

namespace Tiles

/-- The kinds of tiles: no literal, a positive literal, a negative literal, and the two ends of a
row. -/
private inductive Kind
  | plain | pos | neg | start | stop
  deriving DecidableEq

/-- A room of a tile: a rectangle with its number, if any. -/
private structure Rect where
  /-- The top row. -/
  top : ℕ
  /-- The left column. -/
  left : ℕ
  /-- The height. -/
  height : ℕ
  /-- The width. -/
  width : ℕ
  /-- The number of the room, if it has one. -/
  num : Option ℕ

/-- One step of a certificate; cells are numbered row by row. -/
private inductive Step
  | adj (x y : ℕ) | run (a d n x : ℕ) | most (t x : ℕ) | least (t x : ℕ)

/-- A certificate: propagation steps, or a case distinction on one cell followed by them. -/
private inductive Proof
  | leaf (steps : List Step) | split (x : ℕ) (painted unpainted : Proof)

/-- The rooms of each kind of tile: top row, left column, height, width and number. -/
private def rects : Kind → List Rect
  | .plain =>
    [⟨0, 0, 6, 3, none⟩, ⟨0, 3, 6, 3, none⟩, ⟨0, 6, 2, 2, some 2⟩, ⟨0, 8, 5, 4, none⟩,
     ⟨0, 12, 5, 2, none⟩, ⟨0, 14, 5, 6, none⟩, ⟨2, 6, 2, 2, some 0⟩, ⟨4, 6, 2, 2, some 2⟩,
     ⟨5, 8, 7, 4, none⟩, ⟨5, 12, 4, 2, none⟩, ⟨5, 14, 7, 2, none⟩, ⟨5, 16, 1, 4, none⟩,
     ⟨6, 0, 2, 6, none⟩, ⟨6, 6, 2, 2, some 0⟩, ⟨6, 16, 1, 4, none⟩, ⟨7, 16, 5, 4, none⟩,
     ⟨8, 0, 4, 6, none⟩, ⟨8, 6, 4, 2, some 4⟩, ⟨9, 12, 3, 2, none⟩, ⟨12, 0, 2, 2, some 2⟩,
     ⟨12, 2, 2, 2, some 0⟩, ⟨12, 4, 2, 2, some 2⟩, ⟨12, 6, 2, 2, some 0⟩, ⟨12, 8, 2, 2, some 2⟩,
     ⟨12, 10, 2, 2, some 0⟩, ⟨12, 12, 2, 2, some 2⟩, ⟨12, 14, 2, 2, some 0⟩,
     ⟨12, 16, 2, 2, some 2⟩, ⟨12, 18, 2, 2, some 0⟩, ⟨14, 0, 4, 4, none⟩, ⟨14, 4, 4, 2, none⟩,
     ⟨14, 6, 2, 2, some 2⟩, ⟨14, 8, 4, 5, none⟩, ⟨14, 13, 1, 3, none⟩, ⟨14, 16, 4, 4, none⟩,
     ⟨15, 13, 3, 3, none⟩, ⟨16, 6, 2, 2, some 0⟩]
  | .pos =>
    [⟨0, 0, 12, 6, none⟩, ⟨0, 6, 2, 2, some 2⟩, ⟨0, 8, 4, 8, none⟩, ⟨0, 16, 4, 4, none⟩,
     ⟨2, 6, 2, 2, some 0⟩, ⟨4, 6, 2, 2, some 2⟩, ⟨4, 8, 2, 6, some 0⟩, ⟨4, 14, 2, 2, some 2⟩,
     ⟨4, 16, 8, 4, none⟩, ⟨6, 6, 2, 2, some 0⟩, ⟨6, 8, 6, 2, none⟩, ⟨6, 10, 3, 3, none⟩,
     ⟨6, 13, 4, 1, none⟩, ⟨6, 14, 2, 2, some 0⟩, ⟨8, 6, 4, 2, some 4⟩, ⟨8, 14, 2, 2, some 2⟩,
     ⟨9, 10, 1, 1, some 1⟩, ⟨9, 11, 1, 1, none⟩, ⟨9, 12, 1, 1, some 1⟩, ⟨10, 10, 2, 5, some 3⟩,
     ⟨10, 15, 1, 1, none⟩, ⟨11, 15, 1, 1, some 1⟩, ⟨12, 0, 2, 2, some 2⟩, ⟨12, 2, 2, 2, some 0⟩,
     ⟨12, 4, 2, 2, some 2⟩, ⟨12, 6, 2, 2, some 0⟩, ⟨12, 8, 2, 2, some 2⟩, ⟨12, 10, 2, 1, none⟩,
     ⟨12, 11, 2, 2, some 2⟩, ⟨12, 13, 2, 3, some 0⟩, ⟨12, 16, 2, 2, some 2⟩,
     ⟨12, 18, 2, 2, some 0⟩, ⟨14, 0, 4, 3, none⟩, ⟨14, 3, 4, 3, none⟩, ⟨14, 6, 2, 2, some 2⟩,
     ⟨14, 8, 4, 12, none⟩, ⟨16, 6, 2, 2, some 0⟩]
  | .neg =>
    [⟨0, 0, 12, 6, none⟩, ⟨0, 6, 3, 2, some 3⟩, ⟨0, 8, 4, 9, none⟩, ⟨0, 17, 6, 3, none⟩,
     ⟨3, 6, 1, 2, some 0⟩, ⟨4, 6, 2, 2, some 2⟩, ⟨4, 8, 2, 6, some 0⟩, ⟨4, 14, 2, 2, some 2⟩,
     ⟨4, 16, 2, 1, none⟩, ⟨6, 6, 2, 2, some 0⟩, ⟨6, 8, 6, 2, none⟩, ⟨6, 10, 3, 3, none⟩,
     ⟨6, 13, 4, 1, none⟩, ⟨6, 14, 2, 2, some 0⟩, ⟨6, 16, 6, 4, none⟩, ⟨8, 6, 4, 2, some 4⟩,
     ⟨8, 14, 2, 2, some 2⟩, ⟨9, 10, 1, 1, some 1⟩, ⟨9, 11, 1, 1, none⟩, ⟨9, 12, 1, 1, some 1⟩,
     ⟨10, 10, 2, 5, some 3⟩, ⟨10, 15, 1, 1, none⟩, ⟨11, 15, 1, 1, some 1⟩, ⟨12, 0, 2, 2, some 2⟩,
     ⟨12, 2, 2, 2, some 0⟩, ⟨12, 4, 2, 2, some 2⟩, ⟨12, 6, 2, 2, some 0⟩, ⟨12, 8, 2, 2, some 2⟩,
     ⟨12, 10, 2, 1, none⟩, ⟨12, 11, 2, 2, some 2⟩, ⟨12, 13, 2, 3, some 0⟩, ⟨12, 16, 2, 2, some 2⟩,
     ⟨12, 18, 2, 2, some 0⟩, ⟨14, 0, 4, 6, none⟩, ⟨14, 6, 3, 2, some 3⟩, ⟨14, 8, 4, 12, none⟩,
     ⟨17, 6, 1, 2, some 0⟩]
  | .start =>
    [⟨0, 0, 2, 4, none⟩, ⟨0, 4, 5, 2, none⟩, ⟨0, 6, 2, 2, some 2⟩, ⟨0, 8, 6, 2, none⟩,
     ⟨0, 10, 10, 4, none⟩, ⟨0, 14, 10, 6, none⟩, ⟨2, 0, 3, 4, none⟩, ⟨2, 6, 2, 2, some 0⟩,
     ⟨4, 6, 2, 2, some 2⟩, ⟨5, 0, 5, 3, none⟩, ⟨5, 3, 1, 1, none⟩, ⟨5, 4, 6, 2, none⟩,
     ⟨6, 3, 5, 1, none⟩, ⟨6, 6, 2, 2, some 0⟩, ⟨6, 8, 9, 2, none⟩, ⟨8, 6, 4, 2, some 4⟩,
     ⟨10, 0, 5, 2, none⟩, ⟨10, 2, 1, 1, none⟩, ⟨10, 10, 5, 5, none⟩, ⟨10, 15, 5, 1, none⟩,
     ⟨10, 16, 2, 1, none⟩, ⟨10, 17, 2, 2, none⟩, ⟨10, 19, 2, 1, none⟩, ⟨11, 2, 4, 4, none⟩,
     ⟨12, 6, 2, 2, some 0⟩, ⟨12, 16, 1, 1, some 1⟩, ⟨12, 17, 1, 1, some 0⟩,
     ⟨12, 18, 2, 2, some 0⟩, ⟨13, 16, 1, 1, some 0⟩, ⟨13, 17, 1, 1, some 1⟩,
     ⟨14, 6, 2, 2, some 2⟩, ⟨14, 16, 1, 1, none⟩, ⟨14, 17, 4, 3, none⟩, ⟨15, 0, 3, 6, none⟩,
     ⟨15, 8, 3, 5, none⟩, ⟨15, 13, 3, 4, none⟩, ⟨16, 6, 2, 2, some 0⟩]
  | .stop =>
    [⟨0, 0, 2, 5, none⟩, ⟨0, 5, 2, 1, none⟩, ⟨0, 6, 2, 2, some 2⟩, ⟨0, 8, 3, 4, none⟩,
     ⟨0, 12, 3, 2, none⟩, ⟨0, 14, 3, 2, none⟩, ⟨0, 16, 5, 4, none⟩, ⟨2, 0, 7, 6, none⟩,
     ⟨2, 6, 2, 2, some 0⟩, ⟨3, 8, 5, 6, none⟩, ⟨3, 14, 3, 1, none⟩, ⟨3, 15, 1, 1, none⟩,
     ⟨4, 6, 2, 2, some 2⟩, ⟨4, 15, 1, 1, none⟩, ⟨5, 15, 1, 5, none⟩, ⟨6, 6, 2, 2, some 0⟩,
     ⟨6, 14, 3, 2, none⟩, ⟨6, 16, 3, 4, none⟩, ⟨8, 6, 4, 2, some 4⟩, ⟨8, 8, 10, 6, none⟩,
     ⟨9, 0, 3, 4, none⟩, ⟨9, 4, 5, 2, none⟩, ⟨9, 14, 3, 2, none⟩, ⟨9, 16, 3, 1, none⟩,
     ⟨9, 17, 4, 3, none⟩, ⟨12, 0, 1, 1, some 0⟩, ⟨12, 1, 1, 1, some 1⟩, ⟨12, 2, 2, 2, some 0⟩,
     ⟨12, 6, 2, 2, some 0⟩, ⟨12, 14, 1, 3, none⟩, ⟨13, 0, 1, 1, some 1⟩, ⟨13, 1, 1, 1, some 0⟩,
     ⟨13, 14, 5, 3, none⟩, ⟨13, 17, 5, 3, none⟩, ⟨14, 0, 4, 6, none⟩, ⟨14, 6, 2, 2, some 2⟩,
     ⟨16, 6, 2, 2, some 0⟩]

/-- The painted cells of a tile in a given state: bit `c` of entry `r` is
cell `(r, c)`. -/
private def paintTable : Kind → Bool → Bool → List ℕ
  | .plain, false, false =>
    [541844, 139841, 297226, 152612, 565384, 332114, 150053, 598280, 300165, 150088, 598162,
     300356, 139810, 69905, 673928, 41540, 267298, 65800]
  | .plain, false, true =>
    [271508, 152129, 297226, 136228, 598664, 297042, 152101, 598280, 300197, 150088, 598162,
     279624, 69905, 139810, 559252, 82241, 271394, 69896]
  | .plain, true, false =>
    [270916, 148625, 297220, 139816, 608324, 299666, 149769, 598564, 300353, 149650, 598600,
     300180, 139810, 69905, 673866, 41616, 267301, 65800]
  | .plain, true, true =>
    [270916, 148625, 297506, 135432, 559172, 331922, 149545, 599300, 299592, 149649, 599108,
     281258, 69905, 139810, 562244, 82065, 272418, 69896]
  | .pos, false, false =>
    [664722, 37448, 329761, 152848, 295076, 147530, 272929, 594196, 303266, 152645, 592016,
     304200, 135714, 67857, 545444, 141386, 295969, 69896]
  | .pos, false, true =>
    [664722, 37448, 329765, 152848, 295076, 147530, 272929, 594180, 303778, 152657, 592004,
     304200, 67857, 135714, 608404, 140617, 295458, 69896]
  | .pos, true, false =>
    [664642, 37012, 330273, 136456, 606288, 295050, 141861, 594184, 150082, 300181, 148032,
     305288, 135714, 67857, 545860, 139402, 297505, 69896]
  | .pos, true, true =>
    [664658, 69768, 297509, 136464, 606280, 163989, 272930, 594184, 148037, 300178, 150080,
     303272, 136465, 68130, 675924, 74889, 295458, 69896]
  | .neg, true, false =>
    [139842, 299152, 150085, 70946, 557192, 147538, 272933, 595208, 303269, 152648, 592018,
     304196, 135714, 67857, 545928, 139842, 296068, 69672]
  | .neg, true, true =>
    [139842, 299156, 150089, 70946, 557192, 147538, 272933, 594184, 303781, 152648, 592018,
     304200, 67857, 135714, 608404, 140353, 295058, 69896]
  | .neg, false, false =>
    [541842, 139844, 297097, 70946, 671816, 295058, 141861, 594184, 148037, 300168, 150098,
     303240, 135714, 67857, 545860, 139409, 297538, 69928]
  | .neg, false, true =>
    [148626, 74312, 297125, 136464, 606280, 163986, 272933, 594184, 148036, 300169, 150082,
     303240, 136465, 68130, 676180, 74889, 295490, 69896]
  | .start, _, _ =>
    [271506, 149832, 271397, 149776, 599202, 299593, 132132, 592146, 278697, 140356, 608914,
     299332, 74785, 147732, 600226, 168520, 279829, 69664]
  | .stop, _, _ =>
    [149650, 299592, 140325, 37136, 673954, 74825, 299284, 672802, 76432, 151621, 557714, 74056,
     152610, 297233, 598692, 169034, 280848, 69664]

/-- Certificates for the painted state of the vertical wire. -/
private def certOne : Kind → Proof
  | .plain =>
    .split 0
    (.split 226
    (.leaf
      [.adj 6 26, .adj 226 206, .adj 226 227, .most 6 46, .most 6 66, .most 13 126, .most 13 146,
       .most 22 247, .most 22 266, .most 22 267, .most 36 326, .most 36 346, .run 26 20 3 86,
       .run 227 20 3 287, .adj 86 106, .adj 287 286, .run 106 20 3 166, .run 266 20 3 306,
       .adj 166 167, .adj 166 186, .least 17 187, .least 17 207, .adj 187 207])
    (.leaf
      [.most 22 246, .most 22 266, .most 36 326, .most 36 346, .run 226 20 3 286, .adj 286 306]))
    (.split 226
    (.leaf
      [.adj 6 26, .adj 226 206, .adj 226 227, .most 6 46, .most 6 66, .most 13 126, .most 13 146,
       .most 22 247, .most 22 266, .most 22 267, .most 36 326, .most 36 346, .run 26 20 3 86,
       .run 227 20 3 287, .adj 86 106, .adj 287 286, .run 106 20 3 166, .run 266 20 3 306,
       .adj 166 167, .adj 166 186, .least 17 187, .least 17 207, .adj 187 207])
    (.leaf
      [.most 22 246, .most 22 266, .most 36 326, .most 36 346, .run 226 20 3 286, .adj 286 306]))
  | .pos =>
    .split 211
    (.split 226
    (.leaf
      [.adj 6 26, .adj 226 206, .adj 226 227, .most 4 46, .most 4 66, .most 9 126, .most 9 146,
       .most 25 247, .most 25 266, .most 25 267, .most 36 326, .most 36 346, .run 26 20 3 86,
       .run 227 20 3 287, .adj 86 106, .adj 287 286, .run 106 20 3 166, .run 266 20 3 306,
       .adj 166 167, .adj 166 186, .least 14 187, .least 14 207, .adj 187 207])
    (.leaf
      [.most 25 246, .most 25 266, .most 36 326, .most 36 346, .run 226 20 3 286, .adj 286 306]))
    (.split 226
    (.leaf
      [.adj 6 26, .adj 226 206, .adj 226 227, .most 4 46, .most 4 66, .most 9 126, .most 9 146,
       .most 25 247, .most 25 266, .most 25 267, .most 36 326, .most 36 346, .run 26 20 3 86,
       .run 227 20 3 287, .adj 86 106, .adj 287 286, .run 106 20 3 166, .run 266 20 3 306,
       .adj 166 167, .adj 166 186, .least 14 187, .least 14 207, .adj 187 207])
    (.leaf
      [.most 25 246, .most 25 266, .most 36 326, .most 36 346, .run 226 20 3 286, .adj 286 306]))
  | .neg =>
    .split 286
    (.split 27
    (.leaf
      [.adj 27 47, .adj 286 287, .most 4 67, .most 9 127, .most 9 147, .most 26 247, .most 26 267,
       .most 36 346, .run 47 20 2 87, .run 227 20 3 227, .adj 87 107, .adj 227 207, .adj 227 226,
       .run 107 20 3 167, .adj 167 166, .adj 167 187, .least 15 186, .least 15 206, .adj 186 206])
    (.leaf
      [.adj 6 7, .adj 6 26, .least 1 46, .least 1 47, .most 36 346, .adj 46 47]))
    (.split 306
    (.leaf
      [.adj 306 326, .most 36 346])
    (.leaf
      [.most 26 246, .most 26 247, .most 26 266, .most 26 267, .most 36 346, .run 226 20 3 226,
       .run 266 20 4 326, .adj 226 227, .adj 326 327, .run 227 20 3 287, .least 34 307,
       .adj 287 307]))
  | _ => .leaf []

/-- Certificates for the unpainted state of the vertical wire. -/
private def certZero : Kind → Proof
  | .plain =>
    .split 7
    (.split 226
    (.leaf
      [.adj 226 227, .most 22 247, .most 22 267, .most 36 327, .most 36 347, .run 227 20 3 287,
       .adj 287 307])
    (.leaf
      [.adj 7 27, .most 6 47, .most 6 67, .most 13 127, .most 13 147, .most 22 246, .most 22 247,
       .most 22 266, .most 22 267, .most 36 327, .most 36 347, .run 27 20 3 87, .run 226 20 3 286,
       .adj 87 107, .adj 286 287, .run 107 20 3 167, .run 227 20 3 227, .run 267 20 3 307,
       .adj 167 166, .adj 167 187, .adj 227 207, .least 17 186, .least 17 206, .adj 186 206]))
    (.leaf
      [.least 2 26, .least 2 27, .most 36 327, .most 36 347, .adj 26 27])
  | .pos =>
    .split 214
    (.split 7
    (.leaf
      [.adj 7 27, .adj 214 194, .most 4 47, .most 4 67, .most 6 108, .most 6 109, .most 6 110,
       .most 6 111, .most 6 112, .most 6 113, .most 13 135, .most 13 155, .most 36 327,
       .most 36 347, .run 27 20 3 87, .adj 87 107, .run 107 1 7 114, .adj 114 115,
       .run 115 20 3 175, .adj 175 174, .adj 175 195, .least 15 174])
    (.leaf
      [.least 1 26, .least 1 27, .most 36 327, .most 36 347, .adj 26 27]))
    (.split 226
    (.leaf
      [.adj 226 227, .most 25 247, .most 25 267, .most 36 327, .most 36 347, .run 227 20 3 287,
       .adj 287 307])
    (.leaf
      [.most 6 88, .most 6 89, .most 6 90, .most 6 91, .most 6 92, .most 6 93, .most 9 127,
       .most 9 147, .most 13 134, .most 13 154, .least 21 235, .most 25 246, .most 25 247,
       .most 25 266, .most 25 267, .most 29 254, .most 36 327, .most 36 347, .adj 235 234,
       .run 194 20 3 194, .run 226 20 3 286, .adj 194 174, .adj 286 287, .run 114 20 3 114,
       .run 227 20 3 227, .run 267 20 3 307, .adj 114 94, .adj 227 207, .run 87 1 7 87,
       .adj 87 107, .run 107 20 3 167, .adj 167 166, .adj 167 187, .least 14 186, .least 14 206,
       .adj 186 206]))
  | .neg =>
    .split 286
    (.split 307
    (.leaf
      [.adj 307 327, .most 36 347])
    (.leaf
      [.adj 286 287, .adj 286 306, .least 34 326, .least 34 327, .most 36 347, .adj 326 327]))
    (.split 46
    (.leaf
      [.adj 46 26, .adj 46 47, .least 1 7, .least 1 27, .most 36 347, .adj 7 27])
    (.leaf
      [.most 4 66, .most 9 126, .most 9 146, .most 26 246, .most 26 266, .most 36 347,
       .run 46 20 2 86, .run 226 20 3 226, .adj 86 106, .adj 226 206, .adj 226 227,
       .run 106 20 3 166, .adj 166 167, .adj 166 186, .least 15 187, .least 15 207, .adj 187 207]))
  | _ => .leaf []

/-- Certificates for the state of the horizontal wire. -/
private def certRow : Kind → Proof
  | .plain =>
    .leaf
      [.adj 240 241, .most 20 242, .most 20 243, .most 22 246, .most 22 247, .most 24 250,
       .most 24 251, .most 26 254, .most 26 255, .most 28 258, .most 28 259, .run 241 1 3 244,
       .adj 244 245, .run 245 1 3 248, .adj 248 249, .run 249 1 3 252, .adj 252 253,
       .run 253 1 3 256, .adj 256 257]
  | .pos =>
    .split 211
    (.split 7
    (.leaf
      [.adj 7 27, .adj 211 210, .adj 211 212, .adj 211 231, .adj 240 241, .most 4 47, .most 4 67,
       .most 6 108, .most 6 109, .most 6 110, .most 6 111, .most 6 112, .most 6 113, .most 13 135,
       .most 13 155, .least 21 235, .most 23 242, .most 23 243, .most 25 246, .most 25 247,
       .most 29 253, .most 29 254, .most 29 255, .most 29 273, .most 29 274, .most 31 258,
       .most 31 259, .adj 235 234, .run 27 20 3 87, .run 241 1 3 244, .run 234 20 3 294,
       .adj 87 107, .adj 244 245, .adj 294 293, .run 107 1 7 114, .run 245 1 3 248,
       .run 233 20 3 233, .adj 114 115, .adj 233 213, .adj 233 232, .adj 248 249,
       .run 115 20 3 175, .adj 175 174, .adj 175 195, .least 15 194, .adj 194 214, .least 19 230,
       .adj 230 250, .run 249 1 2 251, .adj 251 252, .run 252 1 4 256, .adj 256 257])
    (.leaf
      [.least 1 26, .least 1 27, .most 31 258, .most 31 259, .adj 26 27]))
    (.split 7
    (.leaf
      [.adj 7 27, .most 4 47, .most 4 67, .most 6 108, .most 6 109, .most 6 110, .most 6 111,
       .most 6 112, .most 6 113, .most 13 135, .most 13 155, .least 16 190, .least 18 192,
       .least 21 235, .most 29 253, .most 29 254, .most 29 273, .most 29 274, .most 31 258,
       .most 31 259, .adj 190 210, .adj 192 212, .adj 235 234, .run 27 20 3 87, .run 234 20 3 294,
       .adj 87 107, .adj 294 293, .run 107 1 7 114, .run 233 20 3 233, .adj 114 115, .adj 233 213,
       .adj 233 232, .run 115 20 3 175, .adj 175 174, .adj 175 195, .least 15 194, .adj 194 214,
       .least 19 230, .least 19 231, .adj 230 231])
    (.leaf
      [.least 1 26, .least 1 27, .most 31 258, .most 31 259, .adj 26 27]))
  | .neg =>
    .split 27
    (.split 211
    (.leaf
      [.adj 27 47, .adj 211 210, .adj 211 212, .adj 211 231, .adj 240 241, .most 4 67,
       .most 6 108, .most 6 109, .most 6 110, .most 6 111, .most 6 112, .most 6 113, .most 13 135,
       .most 13 155, .least 22 235, .most 24 242, .most 24 243, .most 26 246, .most 26 247,
       .most 30 253, .most 30 254, .most 30 255, .most 30 273, .most 30 274, .most 32 258,
       .most 32 259, .adj 235 234, .run 47 20 2 87, .run 241 1 3 244, .run 234 20 3 294,
       .adj 87 107, .adj 244 245, .adj 294 293, .run 107 1 7 114, .run 245 1 3 248,
       .run 233 20 3 233, .adj 114 115, .adj 233 213, .adj 233 232, .adj 248 249,
       .run 115 20 3 175, .adj 175 174, .adj 175 195, .least 16 194, .adj 194 214, .least 20 230,
       .adj 230 250, .run 249 1 2 251, .adj 251 252, .run 252 1 4 256, .adj 256 257])
    (.leaf
      [.adj 27 47, .most 4 67, .most 6 108, .most 6 109, .most 6 110, .most 6 111, .most 6 112,
       .most 6 113, .most 13 135, .most 13 155, .least 17 190, .least 19 192, .least 22 235,
       .most 30 253, .most 30 254, .most 30 273, .most 30 274, .most 32 258, .most 32 259,
       .adj 190 210, .adj 192 212, .adj 235 234, .run 47 20 2 87, .run 234 20 3 294, .adj 87 107,
       .adj 294 293, .run 107 1 7 114, .run 233 20 3 233, .adj 114 115, .adj 233 213,
       .adj 233 232, .run 115 20 3 175, .adj 175 174, .adj 175 195, .least 16 194, .adj 194 214,
       .least 20 230, .least 20 231, .adj 230 231]))
    (.leaf
      [.adj 6 7, .adj 6 26, .least 1 46, .least 1 47, .most 32 258, .most 32 259, .adj 46 47])
  | .start =>
    .leaf
      [.most 26 257, .most 27 258, .most 27 259]
  | .stop =>
    .leaf
      [.most 25 240]

/-! ### Cells of a tile -/

/-- Whether a room contains the cell `(r, c)`. -/
private def Rect.has (R : Rect) (r c : ℕ) : Bool :=
  R.top ≤ r && r < R.top + R.height && R.left ≤ c && c < R.left + R.width

/-- The cells of a room, numbered row by row. -/
private def Rect.cells (R : Rect) : List ℕ :=
  (List.range R.height).flatMap fun i =>
    (List.range R.width).map fun j => 20 * (R.top + i) + (R.left + j)

/-- The local index of the room of a cell. -/
private def rid (k : Kind) (r c : ℕ) : ℕ := (rects k).findIdx fun R => R.has r c

/-- Whether a cell is painted in a state. -/
private def painted (k : Kind) (v h : Bool) (r c : ℕ) : Bool :=
  ((paintTable k v h).getD r 0).testBit c

/-- The outgoing state of the horizontal wire. -/
private def out (k : Kind) (v h : Bool) : Bool :=
  match k with
  | .plain => h
  | .pos => h && !v
  | .neg => h && v
  | .start => true
  | .stop => false

/-- The states that occur: the ends of a row have a fixed state. -/
private def Valid (k : Kind) (v h : Bool) : Bool :=
  match k with
  | .start => !v
  | .stop => !v && !h
  | _ => true

/-- `rowFlag k v h r c` records that the run of unpainted cells ending at `(r, c)` has met a wall,
where the left side of the tile counts as a wall. -/
private def rowFlag (k : Kind) (v h : Bool) (r : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => !painted k v h r c && (rowFlag k v h r c || rid k r c != rid k r (c + 1))

/-- `colFlag k v h c r` is the same for the column `c`. -/
private def colFlag (k : Kind) (v h : Bool) (c : ℕ) : ℕ → Bool
  | 0 => true
  | r + 1 => !painted k v h r c && (colFlag k v h c r || rid k r c != rid k (r + 1) c)

/-- Rows whose last cell may be painted; in the others the first cell may be. -/
private def rightRows : List ℕ := [0, 4, 7, 10, 14]

/-- Columns whose last cell may be painted; in the others the first cell may be. -/
private def bottomCols : List ℕ := [3, 5, 8, 12, 16]

private theorem rects_length (k : Kind) : (rects k).length = 37 := by cases k <;> decide +kernel

private theorem rid_ok : ∀ k : Kind, (∀ r < 18, ∀ c < 20, rid k r c < 37) ∧
    (∀ R ∈ rects k, 0 < R.height ∧ 0 < R.width ∧ R.top + R.height ≤ 18 ∧ R.left + R.width ≤ 20) ∧
    (∀ t < 37, ∀ i < ((rects k)[t]?.map Rect.height).getD 0,
      ∀ j < ((rects k)[t]?.map Rect.width).getD 0,
      rid k (((rects k)[t]?.map Rect.top).getD 0 + i)
        (((rects k)[t]?.map Rect.left).getD 0 + j) = t) := by
  intro k; cases k <;> decide +kernel

/-- Whether a test holds for all numbers below `n`. -/
private def every (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p

private theorem every_iff {n : ℕ} {p : ℕ → Bool} : every n p = true ↔ ∀ i < n, p i = true := by
  simp [every]

private theorem forall_state {p : Kind → Bool → Bool → Bool}
    (h : ([Kind.plain, .pos, .neg, .start, .stop].all fun k => [false, true].all fun v =>
      [false, true].all fun h => !Valid k v h || p k v h) = true) (k : Kind) (v h' : Bool)
    (hk : Valid k v h' = true) : p k v h' = true := by
  have h₁ := List.all_eq_true.mp h k (by cases k <;> simp)
  have h₂ := List.all_eq_true.mp h₁ v (by cases v <;> simp)
  have h₃ := List.all_eq_true.mp h₂ h' (by cases h' <;> simp)
  simpa [hk] using h₃

private theorem paint_right {k : Kind} {v h : Bool} (hk : Valid k v h = true) {r c : ℕ}
    (hr : r < 18) (hc : c < 19) (hp : painted k v h r c = true) :
    painted k v h r (c + 1) = false := by
  have := forall_state (p := fun k v h => every 18 fun r => every 19 fun c =>
    !(painted k v h r c && painted k v h r (c + 1))) (by decide +kernel) k v h hk
  simpa [hp] using every_iff.mp (every_iff.mp this r hr) c hc

private theorem paint_below {k : Kind} {v h : Bool} (hk : Valid k v h = true) {r c : ℕ}
    (hr : r < 17) (hc : c < 20) (hp : painted k v h r c = true) :
    painted k v h (r + 1) c = false := by
  have := forall_state (p := fun k v h => every 17 fun r => every 20 fun c =>
    !(painted k v h r c && painted k v h (r + 1) c)) (by decide +kernel) k v h hk
  simpa [hp] using every_iff.mp (every_iff.mp this r hr) c hc

private theorem paint_sides {k k' : Kind} {v h v' h' : Bool} (hk : Valid k v h = true)
    (hk' : Valid k' v' h' = true) {r : ℕ} (hr : r < 18) (hp : painted k v h r 19 = true) :
    painted k' v' h' r 0 = false := by
  have h₁ := forall_state (p := fun k v h => every 18 fun r =>
    !painted k v h r 19 || rightRows.contains r) (by decide +kernel) k v h hk
  have h₂ := forall_state (p := fun k v h => every 18 fun r =>
    !painted k v h r 0 || !rightRows.contains r) (by decide +kernel) k' v' h' hk'
  have h₃ := every_iff.mp h₁ r hr
  have h₄ := every_iff.mp h₂ r hr
  simp only [hp, Bool.not_true, Bool.false_or] at h₃
  rw [h₃] at h₄
  simpa using h₄

private theorem paint_ends {k k' : Kind} {v h v' h' : Bool} (hk : Valid k v h = true)
    (hk' : Valid k' v' h' = true) {c : ℕ} (hc : c < 20) (hp : painted k v h 17 c = true) :
    painted k' v' h' 0 c = false := by
  have h₁ := forall_state (p := fun k v h => every 20 fun c =>
    !painted k v h 17 c || bottomCols.contains c) (by decide +kernel) k v h hk
  have h₂ := forall_state (p := fun k v h => every 20 fun c =>
    !painted k v h 0 c || !bottomCols.contains c) (by decide +kernel) k' v' h' hk'
  have h₃ := every_iff.mp h₁ c hc
  have h₄ := every_iff.mp h₂ c hc
  simp only [hp, Bool.not_true, Bool.false_or] at h₃
  rw [h₃] at h₄
  simpa using h₄

private theorem row_wall {k : Kind} {v h : Bool} (hk : Valid k v h = true) {r c : ℕ}
    (hr : r < 18) (hc : c < 19) (hp : painted k v h r c = false)
    (hq : painted k v h r (c + 1) = false) (hf : rowFlag k v h r c = true) :
    rid k r c = rid k r (c + 1) := by
  have := forall_state (p := fun k v h => every 18 fun r => every 19 fun c =>
    painted k v h r c || painted k v h r (c + 1) || !rowFlag k v h r c ||
      rid k r c == rid k r (c + 1)) (by decide +kernel) k v h hk
  simpa [hp, hq, hf] using every_iff.mp (every_iff.mp this r hr) c hc

private theorem col_wall {k : Kind} {v h : Bool} (hk : Valid k v h = true) {r c : ℕ}
    (hr : r < 17) (hc : c < 20) (hp : painted k v h r c = false)
    (hq : painted k v h (r + 1) c = false) (hf : colFlag k v h c r = true) :
    rid k r c = rid k (r + 1) c := by
  have := forall_state (p := fun k v h => every 17 fun r => every 20 fun c =>
    painted k v h r c || painted k v h (r + 1) c || !colFlag k v h c r ||
      rid k r c == rid k (r + 1) c) (by decide +kernel) k v h hk
  simpa [hp, hq, hf] using every_iff.mp (every_iff.mp this r hr) c hc

private theorem row_end {k : Kind} {v h : Bool} (hk : Valid k v h = true) {r : ℕ}
    (hr : r < 18) (hp : painted k v h r 19 = false) (hf : rowFlag k v h r 19 = true) :
    r = 12 ∧ out k v h = true ∨ r = 13 ∧ out k v h = false := by
  have := forall_state (p := fun k v h => every 18 fun r =>
    painted k v h r 19 || !rowFlag k v h r 19 || (r == 12 && out k v h) ||
      (r == 13 && !out k v h)) (by decide +kernel) k v h hk
  simpa [hp, hf, or_assoc] using every_iff.mp this r hr

private theorem col_end {k : Kind} {v h : Bool} (hk : Valid k v h = true) {c : ℕ}
    (hc : c < 20) (hp : painted k v h 17 c = false) (hf : colFlag k v h c 17 = true) :
    c = 6 ∧ v = true ∨ c = 7 ∧ v = false := by
  have := forall_state (p := fun k v h => every 20 fun c =>
    painted k v h 17 c || !colFlag k v h c 17 || (c == 6 && v) || (c == 7 && !v))
      (by decide +kernel) k v h hk
  simpa [hp, hf, or_assoc] using every_iff.mp this c hc

private theorem wire_top {k : Kind} {v h : Bool} (hk : Valid k v h = true) :
    painted k v h 0 6 = v ∧ painted k v h 0 7 = !v := by
  have := forall_state (p := fun k v h =>
    painted k v h 0 6 == v && painted k v h 0 7 == !v) (by decide +kernel) k v h hk
  simpa using this

private theorem wire_left {k : Kind} {v h : Bool} (hk : Valid k v h = true) (hs : k ≠ .start) :
    painted k v h 12 0 = h ∧ painted k v h 13 0 = !h := by
  have := forall_state (p := fun k v h => k == .start ||
    (painted k v h 12 0 == h && painted k v h 13 0 == !h)) (by decide +kernel) k v h hk
  simpa [hs] using this

private theorem wire_white {k : Kind} {v h : Bool} (hk : Valid k v h = true) :
    painted k v h 12 19 = false ∧ painted k v h 13 19 = false ∧
      painted k v h 17 6 = false ∧ painted k v h 17 7 = false := by
  have := forall_state (p := fun k v h => !painted k v h 12 19 && !painted k v h 13 19 &&
    !painted k v h 17 6 && !painted k v h 17 7) (by decide +kernel) k v h hk
  simpa [and_assoc] using this

private theorem num_ok {k : Kind} {v h : Bool} (hk : Valid k v h = true) {R : Rect}
    (hR : R ∈ rects k) {n : ℕ} (hn : R.num = some n) :
    (R.cells.countP fun x => painted k v h (x / 20) (x % 20)) = n := by
  have := forall_state (p := fun k v h => (rects k).all fun R => R.num.isNone ||
    R.num == some (R.cells.countP fun x => painted k v h (x / 20) (x % 20)))
      (by decide +kernel) k v h hk
  have h₁ := List.all_eq_true.mp this R hR
  simp only [hn, Option.isNone_some, Bool.false_or, beq_iff_eq, Option.some.injEq] at h₁
  exact h₁.symm

/-! ### Every unpainted cell of a tile is connected to the wires -/

/-- One round of a flood fill of the unpainted cells, from top to bottom; each row is a bit mask
and `up` is the filled row above. -/
private def flood (k : Kind) (v h : Bool) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | r, up, m :: l =>
    let m₁ := m ||| up ||| l.headD 0 ||| (m <<< 1) ||| (m >>> 1)
    let m₂ := m₁ &&& (2 ^ 20 - 1) &&& ((2 ^ 20 - 1) ^^^ (paintTable k v h).getD r 0)
    m₂ :: flood k v h (r + 1) m₂ l

/-- The flood fill from the cell `(17, 6)`. -/
private def filled (k : Kind) (v h : Bool) (n : ℕ) : List ℕ :=
  (flood k v h 0 0)^[n] ((List.range 18).map fun r => if r = 17 then 2 ^ 6 else 0)

private theorem filled_ok {k : Kind} {v h : Bool} (hk : Valid k v h = true) {r c : ℕ}
    (hr : r < 18) (hc : c < 20) (hp : painted k v h r c = false) :
    ((filled k v h 60).getD r 0).testBit c = true := by
  have := forall_state (p := fun k v h => let l := filled k v h 60
    every 18 fun r => every 20 fun c => painted k v h r c || (l.getD r 0).testBit c)
      (by decide +kernel) k v h hk
  simpa [hp] using every_iff.mp (every_iff.mp this r hr) c hc

/-- A set of cells that contains `(17, 6)` and, with a cell, every unpainted neighbour of it in the
tile, contains every unpainted cell. -/
private theorem tile_connected {k : Kind} {v h : Bool} (hk : Valid k v h = true)
    {S : ℕ → ℕ → Prop} (h₀ : S 17 6)
    (hr : ∀ r < 18, ∀ c < 19, painted k v h r (c + 1) = false → S r c → S r (c + 1))
    (hl : ∀ r < 18, ∀ c < 19, painted k v h r c = false → S r (c + 1) → S r c)
    (hd : ∀ r < 17, ∀ c < 20, painted k v h (r + 1) c = false → S r c → S (r + 1) c)
    (hu : ∀ r < 17, ∀ c < 20, painted k v h r c = false → S (r + 1) c → S r c)
    {r c : ℕ} (hr' : r < 18) (hc' : c < 20) (hp : painted k v h r c = false) : S r c := by
  have key : ∀ (l : List ℕ) (r up : ℕ), r + l.length = 18 →
      (∀ c, up.testBit c = true → c < 20 ∧ ∃ r', r = r' + 1 ∧ S r' c) →
      (∀ i c, (l.getD i 0).testBit c = true → c < 20 ∧ S (r + i) c) →
      (flood k v h r up l).length = l.length ∧
      ∀ i c, ((flood k v h r up l).getD i 0).testBit c = true → c < 20 ∧ S (r + i) c := by
    intro l
    induction l with
    | nil => intro r up _ _ _; simp [flood]
    | cons m l ih =>
      intro r up hlen hup hl'
      simp only [List.length_cons] at hlen
      have hm : ∀ c, m.testBit c = true → c < 20 ∧ S r c := fun c hc => by simpa using hl' 0 c hc
      have hn : ∀ c, (l.headD 0).testBit c = true → c < 20 ∧ 0 < l.length ∧ S (r + 1) c := by
        intro c hc
        cases l with
        | nil => simp at hc
        | cons a l => simpa using hl' 1 c (by simpa using hc)
      set m₂ := (m ||| up ||| l.headD 0 ||| (m <<< 1) ||| (m >>> 1)) &&& (2 ^ 20 - 1) &&&
        ((2 ^ 20 - 1) ^^^ (paintTable k v h).getD r 0) with hm₂
      have h₂ : ∀ c, m₂.testBit c = true → c < 20 ∧ S r c := by
        intro c hc
        rw [hm₂] at hc
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hc
        obtain ⟨⟨hc, hlt⟩, hw⟩ := hc
        have hw : painted k v h r c = false := by simpa [painted, hlt] using hw
        refine ⟨hlt, ?_⟩
        rcases hc with (((hc | hc) | hc) | ⟨hge, hc⟩) | hc
        · exact (hm c hc).2
        · obtain ⟨-, r', rfl, hs⟩ := hup c hc
          exact hd r' (by omega) c hlt hw hs
        · obtain ⟨-, hl₀, hs⟩ := hn c hc
          exact hu r (by omega) c hlt hw hs
        · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          exact hr r (by omega) c' (by omega) hw (hm c' (by simpa using hc)).2
        · have h₃ := hm (c + 1) (by rwa [Nat.add_comm])
          exact hl r (by omega) c (by omega) hw h₃.2
      obtain ⟨ihl, ih⟩ := ih (r + 1) m₂ (by omega) (fun c hc => ⟨(h₂ c hc).1, r, rfl, (h₂ c hc).2⟩)
        (fun i c hc => by
          have := hl' (i + 1) c (by simpa using hc)
          rwa [show r + 1 + i = r + (i + 1) by omega])
      have he : flood k v h r up (m :: l) = m₂ :: flood k v h (r + 1) m₂ l := rfl
      refine ⟨by rw [he]; simp [ihl], fun i c hc => ?_⟩
      rw [he] at hc
      cases i with
      | zero => exact h₂ c (by simpa using hc)
      | succ i =>
        have := ih i c (by simpa using hc)
        rwa [show r + (i + 1) = r + 1 + i by omega]
  have all : ∀ n, (filled k v h n).length = 18 ∧
      ∀ i c, ((filled k v h n).getD i 0).testBit c = true → c < 20 ∧ S (0 + i) c := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [filled], fun i c hc => ?_⟩
      have hc : (if i = 17 then 2 ^ 6 else 0).testBit c = true := by
        by_cases hi : i < 18
        · simpa [filled, List.getD_eq_getElem?_getD, List.getElem?_range hi] using hc
        · have h₁ : ((List.range 18).map fun r => if r = 17 then 2 ^ 6 else 0)[i]? = none :=
            List.getElem?_eq_none (by simp; omega)
          rw [filled, Function.iterate_zero_apply, List.getD_eq_getElem?_getD, h₁] at hc
          simp at hc
      split_ifs at hc with hi
      · rw [Nat.testBit_two_pow, decide_eq_true_eq] at hc
        subst hc hi
        exact ⟨by omega, h₀⟩
      · simp at hc
    | succ n ih =>
      rw [show filled k v h (n + 1) = flood k v h 0 0 (filled k v h n) from
        Function.iterate_succ_apply' _ _ _]
      obtain ⟨h₁, h₂⟩ := key _ 0 0 (by omega) (by simp) ih.2
      exact ⟨h₁.trans ih.1, h₂⟩
  simpa using ((all 60).2 r c (filled_ok hk hr' hc' hp)).2

/-! ### Certificates for the wires -/

/-- Whether two numbered cells of a tile share a side. -/
private def beside (x y : ℕ) : Bool :=
  x < 360 && y < 360 && (y == x + 1 && y % 20 != 0 || x == y + 1 && x % 20 != 0 ||
    y == x + 20 || x == y + 20)

/-- The room of a numbered cell. -/
private def ridOf (k : Kind) (x : ℕ) : ℕ := rid k (x / 20) (x % 20)

/-- Whether the line of cells `a, a + d, …, a + n * d` lies in the tile, along a row or a column,
and meets three rooms. -/
private def crosses (k : Kind) (a d n : ℕ) : Bool :=
  2 ≤ n && (d == 1 && a < 360 && a % 20 + n < 20 || d == 20 && a + 20 * n < 360) &&
    ridOf k a != ridOf k (a + d) && ridOf k (a + d) != ridOf k (a + n * d) &&
    ridOf k a != ridOf k (a + n * d)

/-- The rules that a painting of the whole board obeys inside a tile. -/
private structure Local (k : Kind) (q : ℕ → Bool) : Prop where
  beside : ∀ x y, beside x y = true → q x = true → q y = false
  crosses : ∀ a d n, crosses k a d n = true → ∃ i ≤ n, q (a + i * d) = true
  num : ∀ R ∈ rects k, ∀ n, R.num = some n → R.cells.countP q = n

/-- One step of a certificate; the two masks hold the cells known to be painted and unpainted. -/
private def step (k : Kind) (s : ℕ × ℕ) : Step → ℕ × ℕ
  | .adj x y => if s.1.testBit x && beside x y then (s.1, s.2 ||| 2 ^ y) else s
  | .run a d n x =>
    if crosses k a d n && every (n + 1) fun i => a + i * d == x || s.2.testBit (a + i * d) then
      (s.1 ||| 2 ^ x, s.2)
    else s
  | .most t x =>
    match (rects k)[t]? with
    | some ⟨r, c, a, b, some n⟩ =>
      if Rect.cells ⟨r, c, a, b, some n⟩ |>.contains x then
        if n ≤ (Rect.cells ⟨r, c, a, b, some n⟩).countP fun y => s.1.testBit y && y != x then
          (s.1, s.2 ||| 2 ^ x)
        else s
      else s
    | _ => s
  | .least t x =>
    match (rects k)[t]? with
    | some ⟨r, c, a, b, some n⟩ =>
      if Rect.cells ⟨r, c, a, b, some n⟩ |>.contains x then
        if ((Rect.cells ⟨r, c, a, b, some n⟩).countP fun y => !s.2.testBit y || y == x) ≤ n then
          (s.1 ||| 2 ^ x, s.2)
        else s
      else s
    | _ => s

/-- Whether a certificate shows that the cells `goal` are unpainted. -/
private def check (k : Kind) (goal : List ℕ) : Proof → ℕ × ℕ → Bool
  | .leaf l, s => let s' := l.foldl (step k) s
    s'.1 &&& s'.2 != 0 || goal.all s'.2.testBit
  | .split x p p', s => check k goal p (s.1 ||| 2 ^ x, s.2) && check k goal p' (s.1, s.2 ||| 2 ^ x)

/-- A painting agrees with the two masks. -/
private def Agrees (q : ℕ → Bool) (s : ℕ × ℕ) : Prop :=
  (∀ x, s.1.testBit x = true → q x = true) ∧ ∀ x, s.2.testBit x = true → q x = false

private theorem Agrees.left {q : ℕ → Bool} {s : ℕ × ℕ} (h : Agrees q s) {x : ℕ}
    (hx : q x = true) : Agrees q (s.1 ||| 2 ^ x, s.2) := by
  refine ⟨fun y hy => ?_, h.2⟩
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with hy | rfl
  · exact h.1 y hy
  · exact hx

private theorem Agrees.right {q : ℕ → Bool} {s : ℕ × ℕ} (h : Agrees q s) {x : ℕ}
    (hx : q x = false) : Agrees q (s.1, s.2 ||| 2 ^ x) := by
  refine ⟨h.1, fun y hy => ?_⟩
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with hy | rfl
  · exact h.2 y hy
  · exact hx

private theorem countP_lt {l : List ℕ} {p q : ℕ → Bool} (h : ∀ x ∈ l, p x = true → q x = true)
    {x : ℕ} (hx : x ∈ l) (hp : p x = false) (hq : q x = true) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hle : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.countP_cons_of_neg (by simp [hp]), List.countP_cons_of_pos hq]
      omega
    · have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hx
      have ha := h a List.mem_cons_self
      have h₁ : (if p a = true then 1 else 0) ≤ if q a = true then 1 else 0 := by
        split <;> simp_all
      rw [List.countP_cons, List.countP_cons]
      omega

private theorem step_agrees {k : Kind} {q : ℕ → Bool} (hq : Local k q) {s : ℕ × ℕ}
    (hs : Agrees q s) (e : Step) : Agrees q (step k s e) := by
  cases e with
  | adj x y =>
    simp only [step]
    split
    · rename_i h
      rw [Bool.and_eq_true] at h
      exact hs.right (hq.beside x y h.2 (hs.1 x h.1))
    · exact hs
  | run a d n x =>
    simp only [step]
    split
    · rename_i h
      rw [Bool.and_eq_true, every_iff] at h
      obtain ⟨i, hi, hp⟩ := hq.crosses a d n h.1
      have h₁ := h.2 i (by omega)
      rw [Bool.or_eq_true, beq_iff_eq] at h₁
      rcases h₁ with h₁ | h₁
      · exact hs.left (h₁ ▸ hp)
      · exact absurd (hs.2 _ h₁) (by simp [hp])
    · exact hs
  | most t x =>
    simp only [step]
    split
    · rename_i r c a b n hR
      split
      · rename_i hx
        split
        · rename_i hn
          refine hs.right ?_
          by_contra hp
          rw [Bool.not_eq_false] at hp
          have h₁ := hq.num _ (List.mem_of_getElem? hR) n rfl
          have h₂ := countP_lt (l := Rect.cells ⟨r, c, a, b, some n⟩)
            (p := fun y => s.1.testBit y && y != x) (q := q)
            (fun y _ hy => hs.1 y (Bool.and_eq_true _ _ |>.mp hy).1) (by simpa using hx)
            (by simp) hp
          omega
        · exact hs
      · exact hs
    · exact hs
  | least t x =>
    simp only [step]
    split
    · rename_i r c a b n hR
      split
      · rename_i hx
        split
        · rename_i hn
          refine hs.left ?_
          by_contra hp
          rw [Bool.not_eq_true] at hp
          have h₁ := hq.num _ (List.mem_of_getElem? hR) n rfl
          have h₂ := countP_lt (l := Rect.cells ⟨r, c, a, b, some n⟩) (p := q)
            (q := fun y => !s.2.testBit y || y == x)
            (fun y _ hy => by
              cases h₃ : s.2.testBit y
              · simp
              · exact absurd (hs.2 y h₃) (by simp [hy])) (by simpa using hx) hp (by simp)
          omega
        · exact hs
      · exact hs
    · exact hs

private theorem check_sound {k : Kind} {q : ℕ → Bool} (hq : Local k q) {goal : List ℕ} :
    ∀ (p : Proof) (s : ℕ × ℕ), Agrees q s → check k goal p s = true → ∀ x ∈ goal, q x = false
  | .leaf l, s, hs, h, x, hx => by
    have hs' : Agrees q (l.foldl (step k) s) := by
      clear h
      induction l generalizing s with
      | nil => exact hs
      | cons e l ih => exact ih _ (step_agrees hq hs e)
    simp only [check, Bool.or_eq_true, bne_iff_ne, List.all_eq_true] at h
    rcases h with h | h
    · obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero h
      rw [Nat.testBit_and, Bool.and_eq_true] at hy
      exact absurd (hs'.1 y hy.1) (by simp [hs'.2 y hy.2])
    · exact hs'.2 x (h x hx)
  | .split y p p', s, hs, h, x, hx => by
    simp only [check, Bool.and_eq_true] at h
    cases hy : q y
    · exact check_sound hq p' _ (hs.right hy) h.2 x hx
    · exact check_sound hq p _ (hs.left hy) h.1 x hx

/-- The last cells of the vertical wire above the lower side of the tile start in this row. -/
private def lastRow : Kind → ℕ
  | .neg => 16
  | _ => 15

private theorem wire_one {k : Kind} (hk : k = .plain ∨ k = .pos ∨ k = .neg) {q : ℕ → Bool}
    (hq : Local k q) (h : q 6 = true) {r : ℕ} (hr : lastRow k ≤ r) (hr' : r < 18) :
    q (20 * r + 6) = false := by
  have hs : Agrees q (2 ^ 6, 0) := by
    refine ⟨fun x hx => ?_, by simp⟩
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
    exact hx ▸ h
  refine check_sound hq (goal := (List.range' (lastRow k) (18 - lastRow k)).map (20 * · + 6))
    (certOne k) _ hs ?_ _
    (List.mem_map.mpr ⟨r, List.mem_range'_1.mpr ⟨hr, by omega⟩, rfl⟩)
  rcases hk with rfl | rfl | rfl <;> decide +kernel

private theorem wire_zero {k : Kind} (hk : k = .plain ∨ k = .pos ∨ k = .neg) {q : ℕ → Bool}
    (hq : Local k q) (h : q 6 = false) {r : ℕ} (hr : lastRow k ≤ r) (hr' : r < 18) :
    q (20 * r + 7) = false := by
  have hs : Agrees q (0, 2 ^ 6) := by
    refine ⟨by simp, fun x hx => ?_⟩
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
    exact hx ▸ h
  refine check_sound hq (goal := (List.range' (lastRow k) (18 - lastRow k)).map (20 * · + 7))
    (certZero k) _ hs ?_ _
    (List.mem_map.mpr ⟨r, List.mem_range'_1.mpr ⟨hr, by omega⟩, rfl⟩)
  rcases hk with rfl | rfl | rfl <;> decide +kernel

/-- If the horizontal wire enters painted and no literal of the tile is true, it leaves so. -/
private theorem wire_row {k : Kind} (hk : k ≠ .stop) {q : ℕ → Bool} (hq : Local k q)
    (h : k = .start ∨ q 240 = true) (hp : k = .pos → q 6 = false) (hn : k = .neg → q 6 = true)
    {c : ℕ} (hc : 17 ≤ c) (hc' : c < 20) : q (240 + c) = false := by
  have mem : 240 + c ∈ [257, 258, 259] := by simp; omega
  have one : ∀ {x y : ℕ}, q x = true → (2 ^ x).testBit y = true → q y = true := by
    intro x y hx hy
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hy
    exact hy ▸ hx
  have nil : ∀ {y : ℕ} {b : Bool}, (0 : ℕ).testBit y = true → q y = b := by simp
  cases k with
  | plain =>
    have h : q 240 = true := by simpa using h
    exact check_sound hq (certRow .plain) (2 ^ 240, 0) ⟨fun _ => one h, fun _ => nil⟩
      (by decide +kernel) _ mem
  | pos =>
    have h : q 240 = true := by simpa using h
    refine check_sound hq (certRow .pos) (2 ^ 240, 2 ^ 6) ⟨fun _ => one h, fun x hx => ?_⟩
      (by decide +kernel) _ mem
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hx
    exact hx ▸ hp rfl
  | neg =>
    have h : q 240 = true := by simpa using h
    exact check_sound hq (certRow .neg) (0 ||| 2 ^ 240 ||| 2 ^ 6, 0)
      (Agrees.left (Agrees.left (s := (0, 0)) ⟨fun _ => nil, fun _ => nil⟩ h) (hn rfl))
      (by decide +kernel) _ mem
  | start =>
    exact check_sound hq (certRow .start) (0, 0) ⟨fun _ => nil, fun _ => nil⟩
      (by decide +kernel) _ mem
  | stop => exact absurd rfl hk

private theorem wire_stop {q : ℕ → Bool} (hq : Local .stop q) : q 240 = false :=
  check_sound hq (goal := [240]) (certRow .stop) (0, 0) ⟨by simp, by simp⟩ (by decide +kernel) _
    (by simp)

/-! ### The board -/

/-- The board of an `m × N` array of tiles. -/
private def board (m N : ℕ) (K : ℕ → ℕ → Kind) : HeyawakeInstance :=
  ((List.range m).flatMap fun i => (List.range 18).map fun y =>
      (List.range N).flatMap fun j => (List.range 20).map fun x =>
        37 * (N * i + j) + rid (K i j) y x,
    (List.range m).flatMap fun i => (List.range N).flatMap fun j =>
      (rects (K i j)).map fun R => (R.num.isSome, R.num.getD 0))

private theorem length_blocks {α : Type} {L : ℕ} (f : ℕ → List α) (n : ℕ)
    (hf : ∀ i, (f i).length = L) : ((List.range n).flatMap f).length = L * n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, hf, Nat.mul_succ]

private theorem getElem?_blocks {α : Type} {L : ℕ} (f : ℕ → List α) (n : ℕ)
    (hf : ∀ i, (f i).length = L) {i y : ℕ} (hi : i < n) (hy : y < L) :
    ((List.range n).flatMap f)[L * i + y]? = (f i)[y]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl := length_blocks f n hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getElem?_append_left, ih hi]
      rw [hl]
      calc L * i + y < L * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ L * n := Nat.mul_le_mul_left L hi
    · rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

private theorem coords {L n r : ℕ} (h : r < L * n) : ∃ i < n, ∃ y < L, r = L * i + y := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  exact ⟨r / L, Nat.div_lt_of_lt_mul h, r % L, Nat.mod_lt r hL, (Nat.div_add_mod r L).symm⟩

private theorem lt_block {L n i y : ℕ} (hi : i < n) (hy : y < L) : L * i + y < L * n := by
  calc L * i + y < L * (i + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ L * n := Nat.mul_le_mul_left L hi

private theorem block_inj {L i y i' y' : ℕ} (hy : y < L) (hy' : y' < L)
    (h : L * i + y = L * i' + y') : i = i' ∧ y = y' := by
  have h₁ : (L * i + y) / L = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy, Nat.add_zero]
  have h₂ : (L * i' + y') / L = i' := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy', Nat.add_zero]
  have h₃ : i = i' := by rw [← h₁, ← h₂, h]
  subst h₃
  exact ⟨rfl, by omega⟩

private theorem has_iff {R : Rect} {r c : ℕ} : R.has r c = true ↔
    (R.top ≤ r ∧ r < R.top + R.height) ∧ R.left ≤ c ∧ c < R.left + R.width := by
  simp [Rect.has, and_assoc]

private theorem rid_lt (k : Kind) {r c : ℕ} (hr : r < 18) (hc : c < 20) : rid k r c < 37 :=
  (rid_ok k).1 r hr c hc

private theorem rid_eq_iff {k : Kind} {r c t : ℕ} {R : Rect} (hr : r < 18) (hc : c < 20)
    (hR : (rects k)[t]? = some R) : rid k r c = t ↔ R.has r c = true := by
  constructor
  · rintro rfl
    have h := rid_lt k hr hc
    rw [← rects_length k] at h
    have h₁ := List.findIdx_getElem (w := h)
    obtain ⟨h₂, rfl⟩ := List.getElem?_eq_some_iff.mp hR
    exact h₁
  · intro h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := has_iff.mp h
    have ht : t < 37 := by
      rw [← rects_length k]
      exact (List.getElem?_eq_some_iff.mp hR).1
    have := (rid_ok k).2.2 t ht (r - R.top) (by simp [hR]; omega) (c - R.left)
      (by simp [hR]; omega)
    simpa [hR, h₁, h₃] using this

private theorem exists_rect (k : Kind) {t : ℕ} (ht : t < 37) : ∃ R, (rects k)[t]? = some R :=
  ⟨(rects k)[t]'(by rw [rects_length]; exact ht), List.getElem?_eq_getElem _⟩

private theorem mem_cells {R : Rect} (hR : R.left + R.width ≤ 20) {x : ℕ} :
    x ∈ R.cells ↔ R.has (x / 20) (x % 20) = true := by
  rw [has_iff]
  simp only [Rect.cells, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    omega
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨x / 20 - R.top, by omega, x % 20 - R.left, by omega, by omega⟩

private theorem nodup_cells {R : Rect} (hR : R.left + R.width ≤ 20) : R.cells.Nodup := by
  rw [Rect.cells, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun a b h => by simpa using h, ?_⟩
  refine List.nodup_range.imp_of_mem ?_
  intro i i' hi hi' hne x hx hx'
  simp only [List.mem_map, List.mem_range] at hx hx'
  obtain ⟨j, hj, rfl⟩ := hx
  obtain ⟨j', hj', h⟩ := hx'
  omega

section Board

variable {m N : ℕ} {K : ℕ → ℕ → Kind}

private theorem rows_board : rows (board m N K) = 18 * m :=
  length_blocks _ m fun i => by simp

private theorem row_board {i y : ℕ} (hi : i < m) (hy : y < 18) :
    (board m N K).1[18 * i + y]? = some ((List.range N).flatMap fun j =>
      (List.range 20).map fun x => 37 * (N * i + j) + rid (K i j) y x) := by
  rw [board, getElem?_blocks _ m (fun i => by simp) hi hy]
  simp [hy]

private theorem length_row (i y : ℕ) : ((List.range N).flatMap fun j =>
    (List.range 20).map fun x => 37 * (N * i + j) + rid (K i j) y x).length = 20 * N :=
  length_blocks _ N fun j => by simp

private theorem cols_board (hm : 0 < m) : cols (board m N K) = 20 * N := by
  have h := row_board (N := N) (K := K) hm (by omega : 0 < 18)
  rw [cols, List.headD_eq_head?_getD, List.head?_eq_getElem?]
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h, Option.getD_some, length_row]

private theorem roomOf_board {i j y x : ℕ} (hi : i < m) (hj : j < N) (hy : y < 18) (hx : x < 20) :
    roomOf (board m N K) (18 * i + y) (20 * j + x) = 37 * (N * i + j) + rid (K i j) y x := by
  rw [roomOf, List.getD_eq_getElem?_getD (l := (board m N K).1), row_board hi hy,
    Option.getD_some, List.getD_eq_getElem?_getD, getElem?_blocks _ N (fun j => by simp) hj hx]
  simp [hx]

private theorem length_rooms : (board m N K).2.length = 37 * (N * m) := by
  rw [board, length_blocks (L := 37 * N) _ m, Nat.mul_assoc]
  intro i
  exact length_blocks _ N fun j => by simp [rects_length]

private theorem room_board {i j t : ℕ} {R : Rect} (hi : i < m) (hj : j < N) (ht : t < 37)
    (hR : (rects (K i j))[t]? = some R) :
    (board m N K).2.getD (37 * (N * i + j) + t) (false, 0) = (R.num.isSome, R.num.getD 0) := by
  have h₁ : 37 * (N * i + j) + t = 37 * N * i + (37 * j + t) := by ring
  rw [board, List.getD_eq_getElem?_getD, h₁, getElem?_blocks _ m
      (fun i => length_blocks _ N fun j => by simp [rects_length]) hi (lt_block hj ht),
    getElem?_blocks _ N (fun j => by simp [rects_length]) hj ht]
  simp [hR]

private theorem room_inj {i j i' j' t t' : ℕ} (hj : j < N) (hj' : j' < N) (ht : t < 37)
    (ht' : t' < 37) (h : 37 * (N * i + j) + t = 37 * (N * i' + j') + t') :
    i = i' ∧ j = j' ∧ t = t' := by
  obtain ⟨h₁, h₂⟩ := block_inj ht ht' h
  obtain ⟨h₃, h₄⟩ := block_inj hj hj' h₁
  exact ⟨h₃, h₄, h₂⟩

private theorem wellFormed_board (hm : 0 < m) (hN : 0 < N) : WellFormed (board m N K) := by
  unfold WellFormed
  rw [rows_board, cols_board hm, length_rooms]
  refine ⟨by omega, by omega, fun row hr => ?_, fun row hr k hk => ?_, fun k hk => ?_, ?_⟩
  · simp only [board, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨i, -, y, -, rfl⟩ := hr
    exact length_row i y
  · simp only [board, List.mem_flatMap, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, y, hy, rfl⟩ := hr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hk
    obtain ⟨j, hj, x, hx, rfl⟩ := hk
    exact lt_block (lt_block hi hj) (rid_lt _ hy hx)
  · obtain ⟨u, hu, t, ht, rfl⟩ := coords hk
    obtain ⟨i, hi, j, hj, rfl⟩ := coords hu
    obtain ⟨R, hR⟩ := exists_rect (K i j) ht
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (rid_ok (K i j)).2.1 R (List.mem_of_getElem? hR)
    refine ⟨18 * i + R.top, lt_block hi (by omega), 20 * j + R.left, lt_block hj (by omega), ?_⟩
    rw [roomOf_board hi hj (by omega) (by omega),
      (rid_eq_iff (by omega) (by omega) hR).mpr (has_iff.mpr (by omega))]
  · intro r₁ hr₁ c₁ hc₁ r₂ hr₂ c₂ hc₂ h r hr c hc h₁ h₂ h₃ h₄
    obtain ⟨i₁, hi₁, y₁, hy₁, rfl⟩ := coords hr₁
    obtain ⟨j₁, hj₁, x₁, hx₁, rfl⟩ := coords hc₁
    obtain ⟨i₂, hi₂, y₂, hy₂, rfl⟩ := coords hr₂
    obtain ⟨j₂, hj₂, x₂, hx₂, rfl⟩ := coords hc₂
    rw [roomOf_board hi₁ hj₁ hy₁ hx₁, roomOf_board hi₂ hj₂ hy₂ hx₂] at h
    obtain ⟨rfl, rfl, ht⟩ := room_inj hj₁ hj₂ (rid_lt _ hy₁ hx₁) (rid_lt _ hy₂ hx₂) h
    obtain ⟨y, rfl⟩ : ∃ y, r = 18 * i₁ + y := ⟨r - 18 * i₁, by omega⟩
    obtain ⟨x, rfl⟩ : ∃ x, c = 20 * j₁ + x := ⟨c - 20 * j₁, by omega⟩
    have hy : y < 18 := by omega
    have hx : x < 20 := by omega
    obtain ⟨R, hR⟩ := exists_rect (K i₁ j₁) (rid_lt (K i₁ j₁) hy₁ hx₁)
    have h₅ := has_iff.mp ((rid_eq_iff hy₁ hx₁ hR).mp rfl)
    have h₆ := has_iff.mp ((rid_eq_iff hy₂ hx₂ hR).mp ht.symm)
    rw [roomOf_board hi₁ hj₁ hy hx, roomOf_board hi₁ hj₁ hy₁ hx₁,
      (rid_eq_iff hy hx hR).mpr (has_iff.mpr (by omega))]

/-- The painted cells of a room of the board, counted in its tile. -/
private theorem card_room (hm : 0 < m) {p : ℕ → ℕ → Bool} {i j t : ℕ} {R : Rect} (hi : i < m)
    (hj : j < N) (ht : t < 37) (hR : (rects (K i j))[t]? = some R) :
    ((Finset.range (rows (board m N K)) ×ˢ Finset.range (cols (board m N K))).filter
      fun x => roomOf (board m N K) x.1 x.2 = 37 * (N * i + j) + t ∧ p x.1 x.2 = true).card =
      R.cells.countP fun x => p (18 * i + x / 20) (20 * j + x % 20) := by
  obtain ⟨-, -, h₃, h₄⟩ := (rid_ok (K i j)).2.1 R (List.mem_of_getElem? hR)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_cells h₄).filter _),
    rows_board, cols_board hm]
  symm
  refine Finset.card_nbij (fun x => (18 * i + x / 20, 20 * j + x % 20)) ?_ ?_ ?_
  · intro x hx
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, mem_cells h₄] at hx
    have hb := has_iff.mp hx.1
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨⟨lt_block hi (by omega), lt_block hj (by omega)⟩, ?_, hx.2⟩
    rw [roomOf_board hi hj (by omega) (by omega), (rid_eq_iff (by omega) (by omega) hR).mpr hx.1]
  · intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    omega
  · rintro ⟨r, c⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at h
    obtain ⟨⟨hr, hc⟩, hroom, hp⟩ := h
    obtain ⟨i', hi', y, hy, rfl⟩ := coords hr
    obtain ⟨j', hj', x, hx, rfl⟩ := coords hc
    rw [roomOf_board hi' hj' hy hx] at hroom
    obtain ⟨rfl, rfl, hrid⟩ := room_inj hj' hj (rid_lt _ hy hx) ht hroom
    refine ⟨20 * y + x, ?_, by simp only [Prod.mk.injEq]; omega⟩
    have h₅ : (20 * y + x) / 20 = y := by omega
    have h₆ : (20 * y + x) % 20 = x := by omega
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, mem_cells h₄, h₅, h₆]
    exact ⟨(rid_eq_iff hy hx hR).mp hrid, hp⟩

/-! ### From states of the wires to a painting -/

/-- The painting given by the states of the vertical and horizontal wires. -/
private def paint (K : ℕ → ℕ → Kind) (V : ℕ → Bool) (h : ℕ → ℕ → Bool) (r c : ℕ) : Bool :=
  painted (K (r / 18) (c / 20)) (V (c / 20)) (h (r / 18) (c / 20)) (r % 18) (c % 20)

private theorem paint_at {V : ℕ → Bool} {h : ℕ → ℕ → Bool} {i j y x : ℕ} (hy : y < 18)
    (hx : x < 20) :
    paint K V h (18 * i + y) (20 * j + x) = painted (K i j) (V j) (h i j) y x := by
  have h₁ : (18 * i + y) / 18 = i := by omega
  have h₂ : (18 * i + y) % 18 = y := by omega
  have h₃ : (20 * j + x) / 20 = j := by omega
  have h₄ : (20 * j + x) % 20 = x := by omega
  rw [paint, h₁, h₂, h₃, h₄]

/-- A line on which a flag, once raised, stays raised, and which meets a new room only when it
raises the flag, meets at most two rooms. -/
private theorem two_rooms {f : ℕ → ℕ} {X : ℕ → Bool} {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (h : ∀ i, a ≤ i → i < c → (X i = true → f i = f (i + 1)) ∧
      (X i = true ∨ f i ≠ f (i + 1) → X (i + 1) = true)) :
    f a = f b ∨ f a = f c ∨ f b = f c := by
  have key : ∀ s d, a ≤ s → s + d ≤ c → (X s = true → f s = f (s + d) ∧ X (s + d) = true) ∧
      (f s = f (s + d) ∨ X (s + d) = true) := by
    intro s d hs
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      obtain ⟨h₁, h₂⟩ := h (s + d) (by omega) (by omega)
      refine ⟨fun hx => ?_, ?_⟩
      · obtain ⟨h₃, h₄⟩ := ih₁ hx
        exact ⟨h₃.trans (h₁ h₄), h₂ (Or.inl h₄)⟩
      · by_cases he : f (s + d) = f (s + d + 1)
        · rcases ih₂ with h₃ | h₃
          · exact Or.inl (h₃.trans he)
          · exact Or.inr (h₂ (Or.inl h₃))
        · exact Or.inr (h₂ (Or.inr he))
  have h₁ := (key a (b - a) le_rfl (by omega)).2
  have h₂ := (key b (c - b) hab.le (by omega)).1
  rw [Nat.add_sub_cancel' hab.le] at h₁
  rw [Nat.add_sub_cancel' hbc.le] at h₂
  rcases h₁ with h₁ | h₁
  · exact Or.inl h₁
  · exact Or.inr (Or.inr (h₂ h₁).1)

/-- Two unpainted cells of an `R × C` grid are joined by unpainted cells. -/
private def Joined (R C : ℕ) (p : ℕ → ℕ → Bool) (r c r' c' : ℕ) : Prop :=
  ∃ (h₁ : r < R) (h₂ : c < C) (h₃ : p r c = false) (h₄ : r' < R) (h₅ : c' < C)
    (h₆ : p r' c' = false),
    ((gridGraph R C).induce {x | p x.1 x.2 = false}).Reachable
      ⟨(⟨r, h₁⟩, ⟨c, h₂⟩), h₃⟩ ⟨(⟨r', h₄⟩, ⟨c', h₅⟩), h₆⟩

private theorem Joined.refl {R C : ℕ} {p : ℕ → ℕ → Bool} {r c : ℕ} (h₁ : r < R) (h₂ : c < C)
    (h₃ : p r c = false) : Joined R C p r c r c := ⟨h₁, h₂, h₃, h₁, h₂, h₃, .refl _⟩

private theorem Joined.symm {R C : ℕ} {p : ℕ → ℕ → Bool} {r c r' c' : ℕ}
    (h : Joined R C p r c r' c') : Joined R C p r' c' r c := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h⟩ := h
  exact ⟨h₄, h₅, h₆, h₁, h₂, h₃, h.symm⟩

private theorem Joined.trans {R C : ℕ} {p : ℕ → ℕ → Bool} {r c r' c' r'' c'' : ℕ}
    (h : Joined R C p r c r' c') (h' : Joined R C p r' c' r'' c'') : Joined R C p r c r'' c'' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h⟩ := h
  obtain ⟨_, _, _, h₇, h₈, h₉, h'⟩ := h'
  exact ⟨h₁, h₂, h₃, h₇, h₈, h₉, h.trans h'⟩

private theorem Joined.right {R C : ℕ} {p : ℕ → ℕ → Bool} {r c : ℕ} (h₁ : r < R)
    (h₂ : c + 1 < C) (h₃ : p r c = false) (h₄ : p r (c + 1) = false) :
    Joined R C p r c r (c + 1) :=
  ⟨h₁, by omega, h₃, h₁, h₂, h₄, SimpleGraph.Adj.reachable (by
    simp [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])⟩

private theorem Joined.down {R C : ℕ} {p : ℕ → ℕ → Bool} {r c : ℕ} (h₁ : r + 1 < R)
    (h₂ : c < C) (h₃ : p r c = false) (h₄ : p (r + 1) c = false) :
    Joined R C p r c (r + 1) c :=
  ⟨by omega, h₂, h₃, h₁, h₂, h₄, SimpleGraph.Adj.reachable (by
    simp [gridGraph, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj])⟩

/-- States of the wires that fit together give a solution of the board. -/
private theorem solves_board (hm : 0 < m) (hN : 0 < N) {V : ℕ → Bool} {h : ℕ → ℕ → Bool}
    (hv : ∀ i < m, ∀ j < N, Valid (K i j) (V j) (h i j) = true)
    (hs : ∀ i j, K i (j + 1) ≠ .start)
    (hh : ∀ i < m, ∀ j, j + 1 < N → h i (j + 1) = out (K i j) (V j) (h i j)) :
    Solves (board m N K) (paint K V h) := by
  unfold Solves
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- painted cells are not adjacent
    rw [rows_board, cols_board hm]
    intro r hr c hc hp
    obtain ⟨i, hi, y, hy, rfl⟩ := coords hr
    obtain ⟨j, hj, x, hx, rfl⟩ := coords hc
    rw [paint_at hy hx] at hp
    refine ⟨fun hr' => ?_, fun hc' => ?_⟩
    · by_cases hy' : y < 17
      · rw [Nat.add_assoc, paint_at (by omega) hx]
        exact paint_below (hv i hi j hj) hy' hx hp
      · obtain rfl : y = 17 := by omega
        rw [show 18 * i + 17 + 1 = 18 * (i + 1) + 0 by ring, paint_at (by omega) hx]
        exact paint_ends (hv i hi j hj) (hv (i + 1) (by omega) j hj) hx hp
    · by_cases hx' : x < 19
      · rw [Nat.add_assoc, paint_at hy (by omega)]
        exact paint_right (hv i hi j hj) hy hx' hp
      · obtain rfl : x = 19 := by omega
        rw [show 20 * j + 19 + 1 = 20 * (j + 1) + 0 by ring, paint_at hy (by omega)]
        exact paint_sides (hv i hi j hj) (hv i hi (j + 1) (by omega)) hy hp
  · -- the unpainted cells are connected
    rw [rows_board, cols_board hm]
    have hub : ∀ i < m, ∀ j < N, paint K V h (18 * i + 17) (20 * j + 6) = false := by
      intro i hi j hj
      rw [paint_at (by omega) (by omega)]
      exact (wire_white (hv i hi j hj)).2.2.1
    have tile : ∀ i < m, ∀ j < N, ∀ y < 18, ∀ x < 20,
        paint K V h (18 * i + y) (20 * j + x) = false →
        Joined (18 * m) (20 * N) (paint K V h) (18 * i + 17) (20 * j + 6)
          (18 * i + y) (20 * j + x) := by
      intro i hi j hj y hy x hx hp
      rw [paint_at hy hx] at hp
      refine tile_connected (hv i hi j hj)
        (S := fun y x => Joined (18 * m) (20 * N) (paint K V h) (18 * i + 17) (20 * j + 6)
          (18 * i + y) (20 * j + x)) ?_ ?_ ?_ ?_ ?_ hy hx hp
      · exact .refl (lt_block hi (by omega)) (lt_block hj (by omega)) (hub i hi j hj)
      · intro r hr c hc hp hS
        obtain ⟨-, -, -, -, -, hw, -⟩ := id hS
        exact hS.trans (.right (lt_block hi hr) (lt_block hj (y := c + 1) (by omega)) hw
          (by rw [Nat.add_assoc, paint_at hr (by omega)]; exact hp))
      · intro r hr c hc hp hS
        obtain ⟨-, -, -, -, -, hw, -⟩ := id hS
        exact hS.trans (Joined.right (lt_block hi hr) (lt_block hj (y := c + 1) (by omega))
          (by change paint K V h (18 * i + r) (20 * j + c) = false
              rwa [paint_at hr (by omega)]) hw).symm
      · intro r hr c hc hp hS
        obtain ⟨-, -, -, -, -, hw, -⟩ := id hS
        exact hS.trans (.down (lt_block hi (y := r + 1) (by omega)) (lt_block hj hc) hw
          (by rw [Nat.add_assoc, paint_at (by omega) hc]; exact hp))
      · intro r hr c hc hp hS
        obtain ⟨-, -, -, -, -, hw, -⟩ := id hS
        exact hS.trans (Joined.down (lt_block hi (y := r + 1) (by omega)) (lt_block hj hc)
          (by change paint K V h (18 * i + r) (20 * j + c) = false
              rwa [paint_at (by omega) hc]) hw).symm
    have across : ∀ i < m, ∀ j, j + 1 < N → Joined (18 * m) (20 * N) (paint K V h)
        (18 * i + 17) (20 * j + 6) (18 * i + 17) (20 * (j + 1) + 6) := by
      intro i hi j hj
      have h₁ := wire_white (hv i hi j (by omega))
      have h₂ := wire_left (hv i hi (j + 1) hj) (hs i j)
      have go : ∀ y < 18, painted (K i j) (V j) (h i j) y 19 = false →
          painted (K i (j + 1)) (V (j + 1)) (h i (j + 1)) y 0 = false →
          Joined (18 * m) (20 * N) (paint K V h) (18 * i + 17) (20 * j + 6)
            (18 * i + 17) (20 * (j + 1) + 6) := by
        intro y hy hp hp'
        rw [← paint_at (K := K) (V := V) (h := h) hy (by omega)] at hp hp'
        have h₃ := tile i hi j (by omega) y hy 19 (by omega) hp
        have h₄ := tile i hi (j + 1) hj y hy 0 (by omega) hp'
        have h₅ : 20 * (j + 1) + 0 = 20 * j + 19 + 1 := by ring
        rw [h₅] at hp' h₄
        exact h₃.trans ((Joined.right (lt_block hi hy) (by omega) hp hp').trans h₄.symm)
      cases hh' : h i (j + 1)
      · exact go 12 (by omega) h₁.1 (by rw [h₂.1, hh'])
      · exact go 13 (by omega) h₁.2.1 (by rw [h₂.2, hh']; rfl)
    have below : ∀ i, i + 1 < m → ∀ j < N, Joined (18 * m) (20 * N) (paint K V h)
        (18 * i + 17) (20 * j + 6) (18 * (i + 1) + 17) (20 * j + 6) := by
      intro i hi j hj
      have h₁ := wire_white (hv i (by omega) j hj)
      have h₂ := wire_top (hv (i + 1) hi j hj)
      have go : ∀ x < 20, painted (K i j) (V j) (h i j) 17 x = false →
          painted (K (i + 1) j) (V j) (h (i + 1) j) 0 x = false →
          Joined (18 * m) (20 * N) (paint K V h) (18 * i + 17) (20 * j + 6)
            (18 * (i + 1) + 17) (20 * j + 6) := by
        intro x hx hp hp'
        rw [← paint_at (K := K) (V := V) (h := h) (by omega) hx] at hp hp'
        have h₃ := tile i (by omega) j hj 17 (by omega) x hx hp
        have h₄ := tile (i + 1) hi j hj 0 (by omega) x hx hp'
        have h₅ : 18 * (i + 1) + 0 = 18 * i + 17 + 1 := by ring
        rw [h₅] at hp' h₄
        exact h₃.trans ((Joined.down (by omega) (lt_block hj hx) hp hp').trans h₄.symm)
      cases hV : V j
      · exact go 6 (by omega) h₁.2.2.1 (by rw [h₂.1, hV])
      · exact go 7 (by omega) h₁.2.2.2 (by rw [h₂.2, hV]; rfl)
    have all : ∀ i < m, ∀ j < N, Joined (18 * m) (20 * N) (paint K V h)
        (18 * 0 + 17) (20 * 0 + 6) (18 * i + 17) (20 * j + 6) := by
      intro i hi j hj
      have h₁ : Joined (18 * m) (20 * N) (paint K V h)
          (18 * 0 + 17) (20 * 0 + 6) (18 * i + 17) (20 * 0 + 6) := by
        induction i with
        | zero => exact .refl (by omega) (by omega) (hub 0 hm 0 hN)
        | succ i ih => exact (ih (by omega)).trans (below i hi 0 hN)
      refine h₁.trans ?_
      clear h₁
      induction j with
      | zero => exact .refl (lt_block hi (by omega)) (by omega) (hub i hi 0 hN)
      | succ j ih => exact (ih (by omega)).trans (across i hi j hj)
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨(⟨18 * 0 + 17, by omega⟩, ⟨20 * 0 + 6, by omega⟩), hub 0 hm 0 hN⟩, ?_⟩
    rintro ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, hp⟩
    obtain ⟨i, hi, y, hy, rfl⟩ := coords hr
    obtain ⟨j, hj, x, hx, rfl⟩ := coords hc
    obtain ⟨_, _, _, _, _, _, h₁⟩ := (all i hi j hj).trans (tile i hi j hj y hy x hx hp)
    exact h₁
  · -- the numbers
    intro k hk hnum
    rw [length_rooms] at hk
    obtain ⟨u, hu, t, ht, rfl⟩ := coords hk
    obtain ⟨i, hi, j, hj, rfl⟩ := coords hu
    obtain ⟨R, hR⟩ := exists_rect (K i j) ht
    rw [room_board hi hj ht hR] at hnum ⊢
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hnum
    obtain ⟨-, -, h₃, h₄⟩ := (rid_ok (K i j)).2.1 R (List.mem_of_getElem? hR)
    rw [card_room hm hi hj ht hR, hn, Option.getD_some,
      ← num_ok (hv i hi j hj) (List.mem_of_getElem? hR) hn]
    refine List.countP_congr fun x hx => ?_
    have hb := has_iff.mp ((mem_cells h₄).mp hx)
    rw [paint_at (by omega) (by omega)]
  · -- rows
    rw [rows_board, cols_board hm]
    intro r hr c₁ c₂ c₃ h₁₂ h₂₃ hc₃ hw
    obtain ⟨i, hi, y, hy, rfl⟩ := coords hr
    refine two_rooms (X := fun c => rowFlag (K i (c / 20)) (V (c / 20)) (h i (c / 20)) y (c % 20))
      h₁₂ h₂₃ fun c hc hc' => ?_
    have hw₁ := hw c hc hc'.le
    have hw₂ := hw (c + 1) (by omega) hc'
    obtain ⟨j, hj, x, hx, rfl⟩ := coords (show c < 20 * N by omega)
    have e₁ : (20 * j + x) / 20 = j := by omega
    have e₂ : (20 * j + x) % 20 = x := by omega
    rw [paint_at hy hx] at hw₁
    rw [e₁, e₂, roomOf_board hi hj hy hx]
    by_cases hx' : x < 19
    · have e₃ : (20 * j + x + 1) / 20 = j := by omega
      have e₄ : (20 * j + x + 1) % 20 = x + 1 := by omega
      rw [Nat.add_assoc, paint_at hy (by omega)] at hw₂
      rw [e₃, e₄, Nat.add_assoc (20 * j), roomOf_board hi hj hy (by omega)]
      refine ⟨fun hf => by rw [row_wall (hv i hi j hj) hy hx' hw₁ hw₂ hf], fun hf => ?_⟩
      simp only [rowFlag, hw₁, Bool.not_false, Bool.true_and, Bool.or_eq_true, bne_iff_ne]
      exact hf.imp_right fun hne he => hne (by rw [he])
    · obtain rfl : x = 19 := by omega
      have e₃ : (20 * j + 19 + 1) / 20 = j + 1 := by omega
      have e₄ : (20 * j + 19 + 1) % 20 = 0 := by omega
      rw [show 20 * j + 19 + 1 = 20 * (j + 1) + 0 by ring, paint_at hy (by omega)] at hw₂
      rw [e₃, e₄]
      refine ⟨fun hf => ?_, fun _ => rfl⟩
      have hj' : j + 1 < N := by omega
      obtain ⟨h₁, h₂⟩ := wire_left (hv i hi (j + 1) hj') (hs i j)
      rcases row_end (hv i hi j hj) hy hw₁ hf with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · rw [h₁, hh i hi j hj', ho] at hw₂
        exact absurd hw₂ (by simp)
      · rw [h₂, hh i hi j hj', ho] at hw₂
        exact absurd hw₂ (by simp)
  · -- columns
    rw [rows_board, cols_board hm]
    intro c hc r₁ r₂ r₃ h₁₂ h₂₃ hr₃ hw
    obtain ⟨j, hj, x, hx, rfl⟩ := coords hc
    refine two_rooms (f := fun r => roomOf (board m N K) r (20 * j + x))
      (X := fun r => colFlag (K (r / 18) j) (V j) (h (r / 18) j) x (r % 18))
      h₁₂ h₂₃ fun r hr hr' => ?_
    have hw₁ := hw r hr hr'.le
    have hw₂ := hw (r + 1) (by omega) hr'
    obtain ⟨i, hi, y, hy, rfl⟩ := coords (show r < 18 * m by omega)
    have e₁ : (18 * i + y) / 18 = i := by omega
    have e₂ : (18 * i + y) % 18 = y := by omega
    rw [paint_at hy hx] at hw₁
    rw [e₁, e₂, roomOf_board hi hj hy hx]
    by_cases hy' : y < 17
    · have e₃ : (18 * i + y + 1) / 18 = i := by omega
      have e₄ : (18 * i + y + 1) % 18 = y + 1 := by omega
      rw [Nat.add_assoc, paint_at (by omega) hx] at hw₂
      rw [e₃, e₄, Nat.add_assoc (18 * i), roomOf_board hi hj (by omega) hx]
      refine ⟨fun hf => by rw [col_wall (hv i hi j hj) hy' hx hw₁ hw₂ hf], fun hf => ?_⟩
      simp only [colFlag, hw₁, Bool.not_false, Bool.true_and, Bool.or_eq_true, bne_iff_ne]
      exact hf.imp_right fun hne he => hne (by rw [he])
    · obtain rfl : y = 17 := by omega
      have e₃ : (18 * i + 17 + 1) / 18 = i + 1 := by omega
      have e₄ : (18 * i + 17 + 1) % 18 = 0 := by omega
      rw [show 18 * i + 17 + 1 = 18 * (i + 1) + 0 by ring, paint_at (by omega) hx] at hw₂
      rw [e₃, e₄]
      refine ⟨fun hf => ?_, fun _ => rfl⟩
      obtain ⟨h₁, h₂⟩ := wire_top (hv (i + 1) (by omega) j hj)
      rcases col_end (hv i hi j hj) hx hw₁ hf with ⟨rfl, ho⟩ | ⟨rfl, ho⟩
      · rw [h₁, ho] at hw₂
        exact absurd hw₂ (by simp)
      · rw [h₂, ho] at hw₂
        exact absurd hw₂ (by simp)

/-! ### From a painting to states of the wires -/

/-- A solution of the board obeys the rules inside each tile. -/
private theorem local_board (hm : 0 < m) {p : ℕ → ℕ → Bool} (hp : Solves (board m N K) p)
    {i j : ℕ} (hi : i < m) (hj : j < N) :
    Local (K i j) fun x => p (18 * i + x / 20) (20 * j + x % 20) := by
  unfold Solves at hp
  obtain ⟨h₁, -, h₃, h₄, h₅⟩ := hp
  rw [rows_board, cols_board hm] at h₁ h₄ h₅
  have right : ∀ y < 18, ∀ x < 19, ¬ (p (18 * i + y) (20 * j + x) = true ∧
      p (18 * i + y) (20 * j + (x + 1)) = true) := by
    rintro y hy x hx ⟨h, h'⟩
    have := (h₁ _ (lt_block hi hy) _ (lt_block hj (by omega)) h).2
      (lt_block hj (y := x + 1) (by omega))
    rw [Nat.add_assoc] at this
    simp [this] at h'
  have down : ∀ y < 17, ∀ x < 20, ¬ (p (18 * i + y) (20 * j + x) = true ∧
      p (18 * i + (y + 1)) (20 * j + x) = true) := by
    rintro y hy x hx ⟨h, h'⟩
    have := (h₁ _ (lt_block hi (by omega)) _ (lt_block hj hx) h).1
      (lt_block hi (y := y + 1) (by omega))
    rw [Nat.add_assoc] at this
    simp [this] at h'
  refine ⟨fun x y hxy hx => ?_, fun a d n hc => ?_, fun R hR n hn => ?_⟩
  · simp only [Tiles.beside, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne] at hxy
    obtain ⟨⟨hx', hy'⟩, h⟩ := hxy
    rw [← Bool.not_eq_true]
    intro hy
    rcases h with ((⟨rfl, h⟩ | ⟨rfl, h⟩) | rfl) | rfl
    · refine right (x / 20) (by omega) (x % 20) (by omega) ⟨hx, ?_⟩
      rwa [show (x + 1) / 20 = x / 20 by omega, show (x + 1) % 20 = x % 20 + 1 by omega] at hy
    · refine right (y / 20) (by omega) (y % 20) (by omega) ⟨hy, ?_⟩
      rwa [show (y + 1) / 20 = y / 20 by omega, show (y + 1) % 20 = y % 20 + 1 by omega] at hx
    · refine down (x / 20) (by omega) (x % 20) (by omega) ⟨hx, ?_⟩
      rwa [show (x + 20) / 20 = x / 20 + 1 by omega, show (x + 20) % 20 = x % 20 by omega] at hy
    · refine down (y / 20) (by omega) (y % 20) (by omega) ⟨hy, ?_⟩
      rwa [show (y + 20) / 20 = y / 20 + 1 by omega, show (y + 20) % 20 = y % 20 by omega] at hx
  · by_contra hno
    push Not at hno
    simp only [Bool.not_eq_true] at hno
    simp only [Tiles.crosses, ridOf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, bne_iff_ne] at hc
    obtain ⟨⟨⟨⟨h2, hc⟩, hab⟩, hbc⟩, hac⟩ := hc
    rcases hc with ⟨⟨rfl, ha⟩, hc⟩ | ⟨rfl, hc⟩
    · have e : ∀ s ≤ n, (a + s * 1) / 20 = a / 20 ∧ (a + s * 1) % 20 = a % 20 + s := by omega
      have := h₄ (18 * i + a / 20) (lt_block hi (by omega)) (20 * j + a % 20)
        (20 * j + (a % 20 + 1)) (20 * j + (a % 20 + n)) (by omega) (by omega)
        (lt_block hj (by omega)) (fun c hc₁ hc₂ => by
          have := hno (c - (20 * j + a % 20)) (by omega)
          rw [(e _ (by omega)).1, (e _ (by omega)).2] at this
          rwa [show 20 * j + (a % 20 + (c - (20 * j + a % 20))) = c by omega] at this)
      rw [roomOf_board hi hj (by omega) (by omega), roomOf_board hi hj (by omega) (by omega),
        roomOf_board hi hj (by omega) (by omega)] at this
      have e₁ := e 1 (by omega)
      have e₂ := e n le_rfl
      rw [Nat.one_mul] at e₁
      rw [e₁.1, e₁.2] at hab hbc
      rw [e₂.1, e₂.2] at hbc hac
      omega
    · have e : ∀ s ≤ n, (a + s * 20) / 20 = a / 20 + s ∧ (a + s * 20) % 20 = a % 20 := by omega
      have := h₅ (20 * j + a % 20) (lt_block hj (by omega)) (18 * i + a / 20)
        (18 * i + (a / 20 + 1)) (18 * i + (a / 20 + n)) (by omega) (by omega)
        (lt_block hi (by omega)) (fun r hr₁ hr₂ => by
          have := hno (r - (18 * i + a / 20)) (by omega)
          rw [(e _ (by omega)).1, (e _ (by omega)).2] at this
          rwa [show 18 * i + (a / 20 + (r - (18 * i + a / 20))) = r by omega] at this)
      rw [roomOf_board hi hj (by omega) (by omega), roomOf_board hi hj (by omega) (by omega),
        roomOf_board hi hj (by omega) (by omega)] at this
      have e₁ := e 1 (by omega)
      have e₂ := e n le_rfl
      rw [Nat.one_mul] at e₁
      rw [e₁.1, e₁.2] at hab hbc
      rw [e₂.1, e₂.2] at hbc hac
      omega
  · obtain ⟨t, ht, hR'⟩ := List.mem_iff_getElem.mp hR
    have hR' : (rects (K i j))[t]? = some R := List.getElem?_eq_some_iff.mpr ⟨ht, hR'⟩
    rw [rects_length] at ht
    have := h₃ (37 * (N * i + j) + t)
      (by rw [length_rooms]; exact lt_block (lt_block hi hj) ht)
      (by rw [room_board hi hj ht hR', hn]; rfl)
    rwa [room_board hi hj ht hR', hn, Option.getD_some, card_room hm hi hj ht hR'] at this

/-- A kind of tile with a vertical wire that carries a variable. -/
private def Kind.Inner (k : Kind) : Prop := k = .plain ∨ k = .pos ∨ k = .neg

private theorem last_rooms {k : Kind} (hk : k.Inner) :
    rid k (lastRow k) 6 ≠ rid k 17 6 ∧ rid k (lastRow k) 7 ≠ rid k 17 7 := by
  rcases hk with rfl | rfl | rfl <;> decide +kernel

private theorem lastRow_lt (k : Kind) : lastRow k < 17 := by cases k <;> decide

/-- The vertical wire has the same state in two tiles above each other. -/
private theorem vertical (hm : 0 < m) {p : ℕ → ℕ → Bool} (hp : Solves (board m N K) p)
    {i j : ℕ} (hi : i + 1 < m) (hj : j < N) (hk : (K i j).Inner) :
    p (18 * (i + 1)) (20 * j + 6) = p (18 * i) (20 * j + 6) := by
  have hq := local_board hm hp (show i < m by omega) hj
  obtain ⟨hr₆, hr₇⟩ := last_rooms hk
  have hl := lastRow_lt (K i j)
  have hp' := hp
  unfold Solves at hp'
  obtain ⟨h₁, -, -, -, h₅⟩ := hp'
  rw [rows_board, cols_board hm] at h₁ h₅
  have next : ∀ x < 20, rid (K i j) (lastRow (K i j)) x ≠ rid (K i j) 17 x →
      (∀ y, lastRow (K i j) ≤ y → y < 18 → p (18 * i + y) (20 * j + x) = false) →
      p (18 * (i + 1)) (20 * j + x) = true := by
    intro x hx hne hw
    by_contra hf
    rw [Bool.not_eq_true] at hf
    have := h₅ (20 * j + x) (lt_block hj hx) (18 * i + lastRow (K i j)) (18 * i + 17)
      (18 * (i + 1) + 0) (by omega) (by omega) (lt_block hi (by omega)) (fun r hr₁ hr₂ => by
        by_cases hr : r < 18 * (i + 1)
        · have := hw (r - 18 * i) (by omega) (by omega)
          rwa [show 18 * i + (r - 18 * i) = r by omega] at this
        · rwa [show r = 18 * (i + 1) by omega])
    rw [roomOf_board (by omega) hj (by omega) hx, roomOf_board (by omega) hj (by omega) hx,
      roomOf_board hi hj (by omega) hx] at this
    have hlt : ∀ y < 18, rid (K i j) y x < 37 := fun y hy => rid_lt _ hy hx
    have ha := hlt (lastRow (K i j)) (by omega)
    have hb := hlt 17 (by omega)
    have hN : N * (i + 1) + j = N * i + j + N := by ring
    rw [hN] at this
    omega
  cases hv : p (18 * i) (20 * j + 6)
  · have h₇ := next 7 (by omega) hr₇ fun y hy hy' => by
      have := wire_zero hk hq (by simpa using hv) hy hy'
      simpa [show (20 * y + 7) / 20 = y by omega, show (20 * y + 7) % 20 = 7 by omega] using this
    by_contra h₆
    rw [Bool.not_eq_false] at h₆
    have := (h₁ (18 * (i + 1)) (by omega) (20 * j + 6) (lt_block hj (by omega)) h₆).2
      (lt_block hj (y := 7) (by omega))
    exact absurd this (by simp [h₇])
  · exact next 6 (by omega) hr₆ fun y hy hy' => by
      have := wire_one hk hq (by simpa using hv) hy hy'
      simpa [show (20 * y + 6) / 20 = y by omega, show (20 * y + 6) % 20 = 6 by omega] using this

/-- The horizontal wire stays painted across a tile with no true literal. -/
private theorem horizontal (hm : 0 < m) {p : ℕ → ℕ → Bool} (hp : Solves (board m N K) p)
    {i j : ℕ} (hi : i < m) (hj : j + 1 < N) (hk : K i j ≠ .stop)
    (h : K i j = .start ∨ p (18 * i + 12) (20 * j) = true)
    (hpos : K i j = .pos → p (18 * i) (20 * j + 6) = false)
    (hneg : K i j = .neg → p (18 * i) (20 * j + 6) = true) :
    p (18 * i + 12) (20 * (j + 1)) = true := by
  have hq := local_board hm hp hi (show j < N by omega)
  have hw : ∀ x, 17 ≤ x → x < 20 → p (18 * i + 12) (20 * j + x) = false := by
    intro x hx hx'
    have := wire_row hk hq (by simpa using h) (by simpa using hpos) (by simpa using hneg) hx hx'
    simpa [show (240 + x) / 20 = 12 by omega, show (240 + x) % 20 = x by omega] using this
  have hr : rid (K i j) 12 17 ≠ rid (K i j) 12 19 := by
    cases h : K i j <;> first | exact absurd h hk | decide +kernel
  unfold Solves at hp
  obtain ⟨-, -, -, h₄, -⟩ := hp
  rw [rows_board, cols_board hm] at h₄
  by_contra hf
  rw [Bool.not_eq_true] at hf
  have := h₄ (18 * i + 12) (lt_block hi (by omega)) (20 * j + 17) (20 * j + 19)
    (20 * (j + 1) + 0) (by omega) (by omega) (lt_block hj (by omega)) (fun c hc₁ hc₂ => by
      by_cases hc : c < 20 * (j + 1)
      · have := hw (c - 20 * j) (by omega) (by omega)
        rwa [show 20 * j + (c - 20 * j) = c by omega] at this
      · rwa [show c = 20 * (j + 1) by omega])
  rw [roomOf_board hi (by omega) (by omega) (by omega), roomOf_board hi (by omega) (by omega)
    (by omega), roomOf_board hi hj (by omega) (by omega)] at this
  have ha := rid_lt (K i j) (show 12 < 18 by omega) (show 17 < 20 by omega)
  have hb := rid_lt (K i j) (show 12 < 18 by omega) (show 19 < 20 by omega)
  omega

end Board

/-- The tiles of a formula: `A i j` is the tile of variable `j` in clause `i`. -/
private def tiles (n : ℕ) (A : ℕ → ℕ → Kind) (i j : ℕ) : Kind :=
  if j = 0 then .start else if j = n + 1 then .stop else A i (j - 1)

/-- The states of a horizontal wire from left to right. -/
private def states (k : ℕ → Kind) (V : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j + 1 => out (k j) (V j) (states k V j)

/-- The board of a formula has a solution exactly when the formula is satisfiable. -/
private theorem feasible_board {m n : ℕ} (hm : 0 < m) {A : ℕ → ℕ → Kind}
    (hA : ∀ i j, (A i j).Inner) :
    HeyawakeFeasible (board m (n + 2) (tiles n A)) ↔ ∃ a : ℕ → Bool, ∀ i < m, ∃ j < n,
      A i j = .pos ∧ a j = true ∨ A i j = .neg ∧ a j = false := by
  have h₀ : ∀ i, tiles n A i 0 = .start := fun i => rfl
  have h₁ : ∀ i, ∀ j < n, tiles n A i (j + 1) = A i j := fun i j hj => by
    simp [tiles, show ¬ j = n by omega]
  have h₂ : ∀ i, tiles n A i (n + 1) = .stop := fun i => by simp [tiles]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun j => p 0 (20 * (j + 1) + 6), fun i hi => ?_⟩
    have hv : ∀ j < n, p (18 * i) (20 * (j + 1) + 6) = p 0 (20 * (j + 1) + 6) := by
      intro j hj
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [vertical hm hp hi (by omega) (h₁ i j hj ▸ hA i j)]
        exact ih (by omega)
    by_contra hno
    push Not at hno
    have hrow : ∀ j ≤ n, p (18 * i + 12) (20 * (j + 1)) = true := by
      intro j hj
      induction j with
      | zero =>
        exact horizontal hm hp hi (by omega) (by rw [h₀]; decide) (Or.inl (h₀ i))
          (by rw [h₀]; intro h; cases h) (by rw [h₀]; intro h; cases h)
      | succ j ih =>
        have hj' : j < n := by omega
        have hA' := hA i j
        refine horizontal hm hp hi (by omega) ?_ (Or.inr (ih (by omega))) ?_ ?_
        · rw [h₁ i j hj']
          rcases hA' with h | h | h <;> rw [h] <;> decide
        · intro h
          rw [h₁ i j hj'] at h
          rw [hv j hj']
          simpa using (hno j hj').1 h
        · intro h
          rw [h₁ i j hj'] at h
          rw [hv j hj']
          simpa using (hno j hj').2 h
    have hq := local_board hm hp hi (show n + 1 < n + 2 by omega)
    rw [h₂] at hq
    have := wire_stop hq
    simp only [Nat.reduceDiv, Nat.reduceMod, Nat.add_zero] at this
    exact absurd this (by simp [hrow n le_rfl])
  · rintro ⟨a, ha⟩
    let V : ℕ → Bool := fun j => decide (j ≠ 0 ∧ j ≤ n) && a (j - 1)
    have hV : ∀ j < n, V (j + 1) = a j := fun j hj => by simp [V]; omega
    refine ⟨paint (tiles n A) V fun i => states (tiles n A i) V,
      solves_board hm (by omega) ?_ ?_ fun i _ j _ => rfl⟩
    · intro i hi j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj₀
      · rw [h₀]; simp [Valid, V]
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        by_cases hjn : j < n
        · rw [h₁ i j hjn]
          rcases hA i j with h | h | h <;> rw [h] <;> rfl
        · obtain rfl : j = n := by omega
          obtain ⟨j₀, hj₀, hlit⟩ := ha i hi
          have hs : ∀ d, j₀ + d < j → states (tiles j A i) V (j₀ + d + 2) = false := by
            intro d
            induction d with
            | zero =>
              intro _
              rw [Nat.add_zero, states, h₁ i j₀ hj₀, hV j₀ hj₀]
              rcases hlit with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h', out]
            | succ d ih =>
              intro hd
              have h₃ := ih (by omega)
              rw [show j₀ + (d + 1) + 2 = j₀ + d + 2 + 1 by ring, states, h₃,
                show j₀ + d + 2 = j₀ + d + 1 + 1 by ring, h₁ i _ (by omega)]
              rcases hA i (j₀ + d + 1) with h | h | h <;> simp [h, out]
          have := hs (j - 1 - j₀) (by omega)
          rw [show j₀ + (j - 1 - j₀) + 2 = j + 1 by omega] at this
          rw [h₂, this]
          simp [Valid, V]
    · intro i j h
      by_cases hj : j < n
      · rw [h₁ i j hj] at h
        rcases hA i j with h' | h' | h' <;> simp [h'] at h
      · by_cases hj' : j = n
        · simp [hj', h₂] at h
        · simp only [tiles, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_right_cancel_iff, hj', Nat.add_sub_cancel] at h
          rcases hA i j with h' | h' | h' <;> simp [h'] at h

/-! ### The tiles of a formula of MONOTONE 3-SAT -/

open Cslib.Logic.LegacyPL MonotoneThreeSat

/-- Whether the literal `l` at position `p` of the literals of `φ` is the first occurrence of
its variable. -/
private def first (φ : CNF) (l : ℕ × Bool) (p : ℕ) : Bool :=
  !(φ.flatten.zipIdx.any fun e => decide (e.2 < p) && decide (e.1.1 = l.1))

/-- The code of the tile of clause `c` in the column of the literal `l` at position `p`, in
unary: `1` when `c` holds the variable of `l` positively, `2` when negatively, `0` otherwise, and
`0` unless `l` is the first occurrence of its variable. -/
private def piece (φ : CNF) (c : CNFClause) (l : ℕ × Bool) (p : ℕ) : List ℕ :=
  if first φ l p then
    if c.any (fun e => decide (e.1 = l.1) && e.2) then [0]
    else if c.any (fun e => decide (e.1 = l.1) && !e.2) then [0, 0] else []
  else []

/-- The code of the tile of clause `r` in the column of the literal at position `p`. -/
private def litCode (φ : CNF) (r p : ℕ) : ℕ :=
  (((φ.drop r).take 1).flatMap fun c => ((φ.flatten.drop p).take 1).flatMap fun l =>
    piece φ c l p).length

/-- The kind of the tile of clause `r` in the column of the literal at position `p`. -/
private def litKind (φ : CNF) (r p : ℕ) : Kind :=
  match litCode φ r p with
  | 1 => .pos
  | 2 => .neg
  | _ => .plain

/-- The kinds of tiles, numbered. -/
private def kindOf : ℕ → Kind
  | 0 => .plain
  | 1 => .pos
  | 2 => .neg
  | 3 => .start
  | _ => .stop

/-- The number of the kind of each tile of the board of `φ`. -/
private def code (φ : CNF) (r j : ℕ) : ℕ :=
  if j = 0 then 3 else if j = φ.flatten.length + 1 then 4 else
    if litCode φ r (j - 1) = 1 then 1 else if litCode φ r (j - 1) = 2 then 2 else 0

private theorem kindOf_code (φ : CNF) (r j : ℕ) :
    kindOf (code φ r j) = tiles φ.flatten.length (litKind φ) r j := by
  unfold code tiles litKind
  split_ifs <;> simp_all [kindOf]

private theorem inner_litKind (φ : CNF) (r p : ℕ) : (litKind φ r p).Inner := by
  unfold litKind Kind.Inner
  split <;> simp

private theorem first_iff {φ : CNF} {l : ℕ × Bool} {p : ℕ} :
    first φ l p = true ↔ ∀ q (hq : q < φ.flatten.length), q < p → φ.flatten[q].1 ≠ l.1 := by
  simp only [first, Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    not_and]
  constructor
  · intro h q hq hqp he
    exact h (φ.flatten[q], q) (List.mem_zipIdx_iff_getElem?.mpr (by simp)) hqp he
  · rintro h ⟨e, q⟩ he hqp hev
    obtain ⟨hq, he'⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    simp only at hq hqp hev he'
    exact h q hq hqp (by rw [he']; exact hev)

private theorem litKind_pos {φ : CNF} {r p : ℕ} (hr : r < φ.length) (hp : p < φ.flatten.length) :
    litKind φ r p = .pos ↔ first φ φ.flatten[p] p = true ∧ (φ.flatten[p].1, true) ∈ φ[r] := by
  have h : litCode φ r p = (piece φ φ[r] φ.flatten[p] p).length := by
    simp [litCode, List.take_one_drop_eq_of_lt_length hr,
      List.take_one_drop_eq_of_lt_length hp]
  rw [litKind, h, piece]
  have e₁ : (φ[r].any fun e => decide (e.1 = φ.flatten[p].1) && e.2) = true ↔
      (φ.flatten[p].1, true) ∈ φ[r] := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, he, h₁, h₂⟩ => by rwa [← h₁, ← h₂], fun he => ⟨_, he, rfl, rfl⟩⟩
  split_ifs with h₁ h₂ h₃ <;> simp_all

private theorem litKind_neg {φ : CNF} {r p : ℕ} (hr : r < φ.length) (hp : p < φ.flatten.length) :
    litKind φ r p = .neg ↔ first φ φ.flatten[p] p = true ∧ (φ.flatten[p].1, true) ∉ φ[r] ∧
      (φ.flatten[p].1, false) ∈ φ[r] := by
  have h : litCode φ r p = (piece φ φ[r] φ.flatten[p] p).length := by
    simp [litCode, List.take_one_drop_eq_of_lt_length hr,
      List.take_one_drop_eq_of_lt_length hp]
  rw [litKind, h, piece]
  have e₁ : (φ[r].any fun e => decide (e.1 = φ.flatten[p].1) && e.2) = true ↔
      (φ.flatten[p].1, true) ∈ φ[r] := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, he, h₁, h₂⟩ => by rwa [← h₁, ← h₂], fun he => ⟨_, he, rfl, rfl⟩⟩
  have e₂ : (φ[r].any fun e => decide (e.1 = φ.flatten[p].1) && !e.2) = true ↔
      (φ.flatten[p].1, false) ∈ φ[r] := by
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨fun ⟨e, he, h₁, h₂⟩ => by rwa [← h₁, ← h₂], fun he => ⟨_, he, rfl, rfl⟩⟩
  split_ifs with h₁ h₂ h₃ <;> simp_all

/-- The tiles of a well-formed formula show a satisfiable formula exactly when it is. -/
private theorem rows_iff {n : ℕ} {φ : CNF} (hw : MonotoneThreeSat.WellFormed (n, φ)) :
    (∃ a : ℕ → Bool, ∀ r < φ.length, ∃ p < φ.flatten.length,
      litKind φ r p = .pos ∧ a p = true ∨ litKind φ r p = .neg ∧ a p = false) ↔
      MonotoneThreeSatFeasible (n, φ) := by
  have hvar : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n := fun c hc => (hw c hc).2.1
  have mem_flat : ∀ {c l}, c ∈ φ → l ∈ c → ∃ q, ∃ hq : q < φ.flatten.length,
      φ.flatten[q] = l := fun hc hl =>
    List.getElem_of_mem (List.mem_flatten.mpr ⟨_, hc, hl⟩)
  constructor
  · rintro ⟨a, ha⟩
    let σ : ℕ → Bool := fun v => a (φ.flatten.findIdx fun e => e.1 == v)
    refine ⟨List.ofFn fun x : Fin n => σ x, by simp, fun c hc => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨p, hp, h⟩ := ha r hr
    have key : ∀ b, first φ φ.flatten[p] p = true → (φ.flatten[p].1, b) ∈ φ[r] → a p = b →
        CNFClause.Satisfies (fun x => (List.ofFn fun x : Fin n => σ x).getD x false) φ[r] := by
      intro b hf hm hab
      refine ⟨_, hm, ?_⟩
      have hn := hvar _ hc _ hm
      have hidx : (φ.flatten.findIdx fun e => e.1 == φ.flatten[p].1) = p :=
        (List.findIdx_eq hp).mpr ⟨by simp, fun q hq => by
          simpa using (first_iff.mp hf) q (by omega) hq⟩
      simp [CNFLiteral.Satisfies, List.getD_eq_getElem?_getD, hn, σ, hidx, hab]
    rcases h with ⟨hk, hv⟩ | ⟨hk, hv⟩
    · obtain ⟨hf, hm⟩ := (litKind_pos hr hp).mp hk
      exact key true hf hm hv
    · obtain ⟨hf, -, hm⟩ := (litKind_neg hr hp).mp hk
      exact key false hf hm hv
  · rintro ⟨as, -, hs⟩
    refine ⟨fun p => as.getD (φ.flatten.getD p (0, false)).1 false, fun r hr => ?_⟩
    obtain ⟨l, hl, hsat⟩ := hs φ[r] (List.getElem_mem hr)
    obtain ⟨q, hq, hql⟩ := mem_flat (List.getElem_mem hr) hl
    have hex : ∃ x ∈ φ.flatten, (x.1 == l.1) = true := ⟨l, by rw [← hql]; simp, by simp⟩
    let p := φ.flatten.findIdx fun e => e.1 == l.1
    have hp : p < φ.flatten.length := List.findIdx_lt_length_of_exists hex
    have hpl : φ.flatten[p].1 = l.1 := by
      simpa using List.findIdx_getElem (w := hp)
    have hf : first φ φ.flatten[p] p = true := first_iff.mpr fun q' hq' hqp he => by
      have := List.not_of_lt_findIdx hqp
      simp [hpl, he] at this
    have hap : as.getD (φ.flatten.getD p (0, false)).1 false = l.2 := by
      rw [List.getD_eq_getElem _ _ hp, hpl]
      simpa [CNFLiteral.Satisfies] using hsat
    refine ⟨p, hp, ?_⟩
    cases hb : l.2
    · right
      refine ⟨(litKind_neg hr hp).mpr ⟨hf, fun ht => ?_, by rw [hpl, ← hb]; exact hl⟩,
        hap.trans hb⟩
      rcases (hw _ (List.getElem_mem hr)).2.2 with hall | hall
      · simpa [hb] using hall l hl
      · simpa using hall _ ht
    · left
      exact ⟨(litKind_pos hr hp).mpr ⟨hf, by rw [hpl, ← hb]; exact hl⟩, hap.trans hb⟩

/-! ### The reduction -/

/-- The board of a formula. -/
private def boardOf (φ : CNF) : HeyawakeInstance :=
  board φ.length (φ.flatten.length + 2) fun r j => kindOf (code φ r j)

/-- A fixed instance with a solution: one cell, in a room without a number. -/
private def yes : HeyawakeInstance := ([[0]], [(false, 0)])

/-- A clause that a well-formed instance with `n` variables cannot hold. -/
private def bad (n : ℕ) (c : CNFClause) : Bool :=
  !decide (c.length = 3) || c.any (fun l => !decide (l.1 < n)) ||
    (c.any (fun l => !l.2) && c.any (fun l => l.2))

/-- The check of well-formedness. -/
private def wf (i : MonotoneThreeSatInstance) : Bool := !(i.2.any (bad i.1))

/-- The reduction on instances. -/
private def toBoard (i : MonotoneThreeSatInstance) : HeyawakeInstance :=
  if wf i then (if i.2.length = 0 then yes else boardOf i.2) else ([], [])

private theorem bad_eq_false {n : ℕ} {c : CNFClause} : bad n c = false ↔
    c.length = 3 ∧ (∀ l ∈ c, l.1 < n) ∧ ((∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false)) := by
  have h₁ : (!decide (c.length = 3)) = false ↔ c.length = 3 := by simp
  have h₂ : c.any (fun l => !decide (l.1 < n)) = false ↔ ∀ l ∈ c, l.1 < n := by simp
  have h₃ : (c.any (fun l => !l.2) && c.any (fun l => l.2)) = false ↔
      (∀ l ∈ c, l.2 = true) ∨ (∀ l ∈ c, l.2 = false) := by
    rw [Bool.and_eq_false_iff]
    simp
  rw [bad, Bool.or_eq_false_iff, Bool.or_eq_false_iff, h₁, h₂, h₃, and_assoc]

private theorem wf_iff (i : MonotoneThreeSatInstance) :
    wf i = true ↔ MonotoneThreeSat.WellFormed i := by
  rw [wf, Bool.not_eq_true', List.any_eq_false, MonotoneThreeSat.WellFormed]
  refine forall₂_congr fun c _ => ?_
  rw [Bool.not_eq_true, bad_eq_false]

private theorem yes_ok : WellFormed yes ∧ HeyawakeFeasible yes := by
  refine ⟨?_, fun _ _ => false, ?_⟩
  · refine ⟨by decide, by decide, by simp [yes, cols], by simp [yes], ?_, ?_⟩
    · intro k hk
      simp only [yes, List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      exact ⟨0, by decide, 0, by decide, rfl⟩
    · intro r₁ hr₁ c₁ hc₁ r₂ hr₂ c₂ hc₂ _ r hr c hc _ _ _ _
      simp only [yes, rows, cols, List.length_singleton, List.headD_cons, Nat.lt_one_iff] at *
      subst_vars
      rfl
  · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · have : rows yes = 1 := rfl
      have h' : cols yes = 1 := rfl
      rw [this, h']
      have : Nonempty {x : Fin 1 × Fin 1 | (fun _ _ => false : ℕ → ℕ → Bool) x.1 x.2 = false} :=
        ⟨⟨(0, 0), rfl⟩⟩
      refine SimpleGraph.Connected.mk fun u v => ?_
      obtain rfl : u = v := Subsingleton.elim u v
      exact .refl _
    · intro k hk
      simp only [yes, List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simp [yes]
    · intro r hr c₁ c₂ c₃ h₁ h₂ h₃
      simp only [yes, cols, List.headD_cons, List.length_singleton] at h₃
      omega
    · intro c hc r₁ r₂ r₃ h₁ h₂ h₃
      simp only [yes, rows, List.length_singleton] at h₃
      omega

private theorem toBoard_correct (i : MonotoneThreeSatInstance) :
    (MonotoneThreeSat.WellFormed i ∧ MonotoneThreeSatFeasible i) ↔
      (WellFormed (toBoard i) ∧ HeyawakeFeasible (toBoard i)) := by
  by_cases hw : wf i = true
  · have hw' := (wf_iff i).mp hw
    by_cases hm : i.2.length = 0
    · have hφ : i.2 = [] := List.eq_nil_of_length_eq_zero hm
      simp only [toBoard, hw, hm, ↓reduceIte]
      refine ⟨fun _ => yes_ok, fun _ => ⟨hw', List.replicate i.1 false, by simp, ?_⟩⟩
      simp [hφ]
    · simp only [toBoard, hw, hm, ↓reduceIte, boardOf]
      have hb : board i.2.length (i.2.flatten.length + 2) (fun r j => kindOf (code i.2 r j)) =
          board i.2.length (i.2.flatten.length + 2) (tiles i.2.flatten.length (litKind i.2)) := by
        congr 1
        funext r j
        exact kindOf_code i.2 r j
      rw [hb, feasible_board (by omega) (inner_litKind i.2), rows_iff (n := i.1) hw']
      exact ⟨fun h => ⟨wellFormed_board (by omega) (by omega), h.2⟩, fun h => ⟨hw', h.2⟩⟩
  · simp only [toBoard, hw, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h => absurd ((wf_iff i).mpr h.1) hw, fun h => ?_⟩
    exact absurd h.1.1 (by simp [rows])

/-! ### The reduction takes polynomial time -/

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

private theorem polyAny {γ α : Type} [BitstringEncoding γ] [BitstringEncoding α]
    {xs : γ → List α} {t : γ → α → Bool} (hxs : PolyRaw xs)
    (ht : PolyRaw fun q : γ × α => t q.1 q.2) : PolyRaw fun c => (xs c).any (t c) := by
  have hl := (PolyRaw.listFlatMap (f := fun c a => if t c a then [0] else ([] : List ℕ)) hxs
    (PolyRaw.ite ht (PolyRaw.const [0]) PolyRaw.nil)).comp PolyRaw.length
  have he := (PolyRaw.pair hl (PolyRaw.const 0)).comp PolyRaw.natEq
  refine (PolyRaw.boolOp (fun a _ => !a) he he).congr fun c => ?_
  simp only
  generalize xs c = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.any_cons, List.length_append]
    cases h : t c a <;> simp_all

private theorem polyLookup {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (tab : List (List β)) {g : α → ℕ} (hg : PolyRaw g) :
    PolyRaw fun a => ((tab.drop (g a)).take 1).flatten :=
  ((PolyRaw.pair (PolyRaw.const tab) hg).comp PolyRaw.dropTakeOne).comp PolyRaw.flatten

/-- The number of a kind of tile, at most `4`. -/
private def cap (c : ℕ) : ℕ := if c < 4 then c else 4

private theorem polyCap {α : Type} [BitstringEncoding α] {g : α → ℕ} (hg : PolyRaw g) :
    PolyRaw fun a => cap (g a) :=
  (PolyRaw.ite ((PolyRaw.pair hg (PolyRaw.const 4)).comp PolyRaw.natLt) hg
    (PolyRaw.const 4)).congr fun a => by simp [cap]

private theorem cap_le (c : ℕ) : cap c ≤ 4 := by
  unfold cap
  split_ifs <;> omega

private theorem kindOf_cap (c : ℕ) : kindOf (cap c) = kindOf c := by
  unfold cap
  split_ifs with h
  · rfl
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 4 := ⟨c - 4, by omega⟩
    rfl

/-- The rows of the room indices of the tiles, by kind and row. -/
private def ridTab : List (List ℕ) :=
  (List.range 90).map fun t => (List.range 20).map (rid (kindOf (t / 18)) (t % 18))

/-- The rooms of the tiles, by kind. -/
private def roomTab : List (List (Bool × ℕ)) :=
  (List.range 5).map fun c => (rects (kindOf c)).map fun R => (R.num.isSome, R.num.getD 0)

private theorem ridTab_lookup (c : ℕ) {y : ℕ} (hy : y < 18) :
    ((ridTab.drop (18 * cap c + y)).take 1).flatten = (List.range 20).map (rid (kindOf c) y) := by
  have hc := cap_le c
  rw [List.take_one_drop_eq_of_lt_length (by simp [ridTab]; omega)]
  simp only [ridTab, List.get_eq_getElem, List.getElem_map, List.getElem_range, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [show (18 * cap c + y) / 18 = cap c by omega, show (18 * cap c + y) % 18 = y by omega,
    kindOf_cap]

private theorem roomTab_lookup (c : ℕ) :
    ((roomTab.drop (cap c)).take 1).flatten =
      (rects (kindOf c)).map fun R => (R.num.isSome, R.num.getD 0) := by
  have hc := cap_le c
  rw [List.take_one_drop_eq_of_lt_length (by simp [roomTab]; omega)]
  simp [roomTab, kindOf_cap]

/-- The board of tiles given by the numbers of their kinds takes polynomial time. -/
private theorem polyRaw_board {α : Type} [BitstringEncoding α] {m N : α → ℕ}
    {cd : α → ℕ → ℕ → ℕ} (hm : PolyRaw fun a => List.range (m a))
    (hn : PolyRaw fun a => List.range (N a)) (hN : PolyRaw N)
    (hc : PolyRaw fun q : α × ℕ × ℕ => cd q.1 q.2.1 q.2.2) :
    PolyRaw fun a => board (m a) (N a) fun r j => kindOf (cd a r j) := by
  -- the cells
  have wa : PolyRaw fun w : ((α × ℕ) × ℕ) × ℕ => w.1.1.1 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)
  have wi : PolyRaw fun w : ((α × ℕ) × ℕ) × ℕ => w.1.1.2 :=
    PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)
  have wy : PolyRaw fun w : ((α × ℕ) × ℕ) × ℕ => w.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have wj : PolyRaw fun w : ((α × ℕ) × ℕ) × ℕ => w.2 := PolyRaw.snd
  have wc : PolyRaw fun w : ((α × ℕ) × ℕ) × ℕ => cd w.1.1.1 w.1.1.2 w.2 :=
    (PolyRaw.pair wa (PolyRaw.pair wi wj)).comp hc
  have hlook : PolyRaw fun w : ((α × ℕ) × ℕ) × ℕ =>
      ((ridTab.drop (18 * cap (cd w.1.1.1 w.1.1.2 w.2) + w.1.2)).take 1).flatten :=
    polyLookup ridTab (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 18) (polyCap wc)) wy)
  have hoff : PolyRaw fun v : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
      37 * (N v.1.1.1.1 * v.1.1.1.2 + v.1.2) + v.2 :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 37) (PolyRaw.natAdd
      (PolyRaw.natMul (PolyRaw.fst.comp (wa.comp hN)) (PolyRaw.fst.comp wi))
      (PolyRaw.fst.comp wj))) PolyRaw.snd
  have h₃ := PolyRaw.listMap (f := fun w t => 37 * (N w.1.1.1 * w.1.1.2 + w.2) + t) hlook hoff
  have h₂ := PolyRaw.listFlatMap (h := fun q : (α × ℕ) × ℕ => List.range (N q.1.1))
    (f := fun q j => ((ridTab.drop (18 * cap (cd q.1.1 q.1.2 j) + q.2)).take 1).flatten.map
      fun t => 37 * (N q.1.1 * q.1.2 + j) + t) ((PolyRaw.fst.comp PolyRaw.fst).comp hn) h₃
  have h₁ := PolyRaw.listMap (h := fun _ : α × ℕ => List.range 18)
    (f := fun p y => (List.range (N p.1)).flatMap fun j =>
      ((ridTab.drop (18 * cap (cd p.1 p.2 j) + y)).take 1).flatten.map
        fun t => 37 * (N p.1 * p.2 + j) + t) (PolyRaw.const _) h₂
  have hrows := PolyRaw.listFlatMap (f := fun a i => (List.range 18).map fun y =>
    (List.range (N a)).flatMap fun j =>
      ((ridTab.drop (18 * cap (cd a i j) + y)).take 1).flatten.map
        fun t => 37 * (N a * i + j) + t) hm h₁
  -- the rooms
  have ua : PolyRaw fun w : (α × ℕ) × ℕ => w.1.1 := PolyRaw.fst.comp PolyRaw.fst
  have ui : PolyRaw fun w : (α × ℕ) × ℕ => w.1.2 := PolyRaw.fst.comp PolyRaw.snd
  have uc : PolyRaw fun w : (α × ℕ) × ℕ => cd w.1.1 w.1.2 w.2 :=
    (PolyRaw.pair ua (PolyRaw.pair ui PolyRaw.snd)).comp hc
  have g₂ := PolyRaw.listFlatMap (h := fun p : α × ℕ => List.range (N p.1))
    (f := fun p j => ((roomTab.drop (cap (cd p.1 p.2 j))).take 1).flatten) (PolyRaw.fst.comp hn)
    (polyLookup roomTab (polyCap uc))
  have hrooms := PolyRaw.listFlatMap (f := fun a i => (List.range (N a)).flatMap fun j =>
    ((roomTab.drop (cap (cd a i j))).take 1).flatten) hm g₂
  refine (PolyRaw.pair hrows hrooms).congr fun a => ?_
  simp only [board]
  congr 1
  · refine List.flatMap_congr fun i _ => List.map_congr_left fun y hy => ?_
    refine List.flatMap_congr fun j _ => ?_
    rw [ridTab_lookup _ (List.mem_range.mp hy), List.map_map]
    rfl
  · refine List.flatMap_congr fun i _ => List.flatMap_congr fun j _ => ?_
    rw [roomTab_lookup]

private theorem polyFirst {γ : Type} [BitstringEncoding γ] {φ : γ → CNF} {l : γ → ℕ × Bool}
    {p : γ → ℕ} (hφ : PolyRaw φ) (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw fun g => first (φ g) (l g) (p g) := by
  have ht : PolyRaw fun v : γ × ((ℕ × Bool) × ℕ) =>
      decide (v.2.2 < p v.1) && decide (v.2.1.1 = (l v.1).1) :=
    PolyRaw.boolOp (· && ·) ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.snd)
      (PolyRaw.fst.comp hp)).comp PolyRaw.natLt)
      ((PolyRaw.pair (PolyRaw.snd.comp (PolyRaw.fst.comp PolyRaw.fst))
        (PolyRaw.fst.comp (hl.comp PolyRaw.fst))).comp PolyRaw.natEq)
  have h := polyAny (xs := fun g => (φ g).flatten.zipIdx)
    (t := fun g e => decide (e.2 < p g) && decide (e.1.1 = (l g).1))
    (hφ.comp (PolyRaw.flatten.comp PolyRaw.zipIdx)) ht
  exact (PolyRaw.boolOp (fun a _ => !a) h h).congr fun g => rfl

private theorem polyPiece {γ : Type} [BitstringEncoding γ] {φ : γ → CNF} {c : γ → CNFClause}
    {l : γ → ℕ × Bool} {p : γ → ℕ} (hφ : PolyRaw φ) (hc : PolyRaw c) (hl : PolyRaw l)
    (hp : PolyRaw p) : PolyRaw fun g => piece (φ g) (c g) (l g) (p g) := by
  have hv : PolyRaw fun v : γ × (ℕ × Bool) => decide (v.2.1 = (l v.1).1) :=
    (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (hl.comp PolyRaw.fst))).comp
      PolyRaw.natEq
  have hpos := polyAny (t := fun g e => decide (e.1 = (l g).1) && e.2) hc
    (PolyRaw.boolOp (· && ·) hv (PolyRaw.snd.comp PolyRaw.snd))
  have hneg := polyAny (t := fun g e => decide (e.1 = (l g).1) && !e.2) hc
    (PolyRaw.boolOp (fun a b => a && !b) hv (PolyRaw.snd.comp PolyRaw.snd))
  exact (PolyRaw.ite (polyFirst hφ hl hp) (PolyRaw.ite hpos (PolyRaw.const [0])
    (PolyRaw.ite hneg (PolyRaw.const [0, 0]) PolyRaw.nil)) PolyRaw.nil).congr fun g => rfl

private theorem polyLitCode :
    PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => litCode q.1.2 q.2.1 q.2.2 := by
  have qφ : PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => q.1.2 :=
    PolyRaw.fst.comp PolyRaw.snd
  have h₁ : PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => (q.1.2.drop q.2.1).take 1 :=
    (PolyRaw.pair qφ (PolyRaw.snd.comp PolyRaw.fst)).comp PolyRaw.dropTakeOne
  have xφ : PolyRaw fun x : (MonotoneThreeSatInstance × ℕ × ℕ) × CNFClause => x.1.1.2 :=
    PolyRaw.fst.comp qφ
  have xp : PolyRaw fun x : (MonotoneThreeSatInstance × ℕ × ℕ) × CNFClause => x.1.2.2 :=
    PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)
  have h₂ : PolyRaw fun x : (MonotoneThreeSatInstance × ℕ × ℕ) × CNFClause =>
      (x.1.1.2.flatten.drop x.1.2.2).take 1 :=
    (PolyRaw.pair (xφ.comp PolyRaw.flatten) xp).comp PolyRaw.dropTakeOne
  have h₃ := polyPiece (γ := ((MonotoneThreeSatInstance × ℕ × ℕ) × CNFClause) × (ℕ × Bool))
    (PolyRaw.fst.comp xφ) (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd (PolyRaw.fst.comp xp)
  have h₄ := PolyRaw.listFlatMap (f := fun x l => piece x.1.1.2 x.2 l x.1.2.2) h₂ h₃
  exact ((PolyRaw.listFlatMap (f := fun q c => ((q.1.2.flatten.drop q.2.2).take 1).flatMap
    fun l => piece q.1.2 c l q.2.2) h₁ h₄).comp PolyRaw.length).congr fun q => rfl

private theorem polyCode :
    PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => code q.1.2 q.2.1 q.2.2 := by
  have qj : PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => q.2.2 :=
    PolyRaw.snd.comp PolyRaw.snd
  have hL : PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => q.1.2.flatten.length + 1 :=
    PolyRaw.natAdd (PolyRaw.fst.comp (PolyRaw.snd.comp (PolyRaw.flatten.comp PolyRaw.length)))
      (PolyRaw.const 1)
  have hlc : PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ => litCode q.1.2 q.2.1 (q.2.2 - 1) :=
    (PolyRaw.pair PolyRaw.fst (PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.natSub qj (PolyRaw.const 1)))).comp polyLitCode
  have eq {f : MonotoneThreeSatInstance × ℕ × ℕ → ℕ} (hf : PolyRaw f) (k : ℕ) :
      PolyRaw fun q => decide (f q = k) := (PolyRaw.pair hf (PolyRaw.const k)).comp PolyRaw.natEq
  have heq : PolyRaw fun q : MonotoneThreeSatInstance × ℕ × ℕ =>
      decide (q.2.2 = q.1.2.flatten.length + 1) := (PolyRaw.pair qj hL).comp PolyRaw.natEq
  exact (PolyRaw.ite (eq qj 0) (PolyRaw.const 3) (PolyRaw.ite heq (PolyRaw.const 4)
    (PolyRaw.ite (eq hlc 1) (PolyRaw.const 1) (PolyRaw.ite (eq hlc 2) (PolyRaw.const 2)
      (PolyRaw.const 0))))).congr fun q => by simp [code]

private theorem length_flatten_le {β : Type} [BitstringEncoding β] (φ : List (List β)) :
    φ.flatten.length ≤ (bitEncode φ).length := by
  induction φ with
  | nil => simp
  | cons c φ ih =>
    rw [List.flatten_cons, List.length_append, PolyRaw.encode_cons, List.length_append,
      length_delimit]
    have := PolyRaw.length_le_encode_list c
    omega

private theorem polyToBoard : PolyRaw toBoard := by
  have hφ : PolyRaw fun a : MonotoneThreeSatInstance => a.2 := PolyRaw.snd
  have hle : ∀ a : MonotoneThreeSatInstance, (bitEncode a.2).length ≤ (bitEncode a).length := by
    intro a
    rw [PolyRaw.encode_prod a, List.length_append]
    omega
  have hm := PolyRaw.range (hφ.comp PolyRaw.length) Polynomial.X fun a => by
    simpa using (PolyRaw.length_le_encode_list a.2).trans (hle a)
  have hN : PolyRaw fun a : MonotoneThreeSatInstance => a.2.flatten.length + 2 :=
    PolyRaw.natAdd (hφ.comp (PolyRaw.flatten.comp PolyRaw.length)) (PolyRaw.const 2)
  have hn := PolyRaw.range hN (Polynomial.X + Polynomial.C 2) fun a => by
    simpa using (length_flatten_le a.2).trans (hle a)
  have hb := polyRaw_board (cd := fun a r j => code a.2 r j) hm hn hN polyCode
  have hw : PolyRaw wf := by
    have hbad : PolyRaw fun v : MonotoneThreeSatInstance × CNFClause => bad v.1.1 v.2 := by
      have hc : PolyRaw fun v : MonotoneThreeSatInstance × CNFClause => v.2 := PolyRaw.snd
      have h₁ : PolyRaw fun v : MonotoneThreeSatInstance × CNFClause =>
          !decide (v.2.length = 3) :=
        PolyRaw.boolOp (fun a _ => !a) ((PolyRaw.pair (hc.comp PolyRaw.length)
          (PolyRaw.const 3)).comp PolyRaw.natEq) (PolyRaw.const true)
      have h₂ := polyAny (t := fun v (l : ℕ × Bool) => !decide (l.1 < v.1.1)) hc
        (PolyRaw.boolOp (fun a _ => !a) ((PolyRaw.pair (PolyRaw.snd.comp PolyRaw.fst)
          (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))).comp PolyRaw.natLt)
          (PolyRaw.const true))
      have h₃ := polyAny (t := fun _ (l : ℕ × Bool) => !l.2) hc
        (PolyRaw.boolOp (fun a _ => !a) (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const true))
      have h₄ := polyAny (t := fun _ (l : ℕ × Bool) => l.2) hc (PolyRaw.snd.comp PolyRaw.snd)
      exact (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (· || ·) h₁ h₂)
        (PolyRaw.boolOp (· && ·) h₃ h₄)).congr fun v => rfl
    have h := polyAny (t := fun a c => bad a.1 c) hφ hbad
    exact (PolyRaw.boolOp (fun a _ => !a) h h).congr fun a => rfl
  have hz := (PolyRaw.pair (hφ.comp PolyRaw.length) (PolyRaw.const 0)).comp PolyRaw.natEq
  exact (PolyRaw.ite hw (PolyRaw.ite hz (PolyRaw.const yes) hb) (PolyRaw.const ([], []))).congr
    fun a => by simp [toBoard, boardOf]

end Tiles

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding MonotoneThreeSat Tiles

/-- **SAT reduces to HEYAWAKE.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Holzer and Ruepp (2007). -/
public theorem satDec_polyManyOneRed_heyawake :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec heyawakeDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans (monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨fun x => bitEncode ((bitDecode (α := MonotoneThreeSatInstance) x).elim ([], []) toBoard),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_bool))))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_list
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
            FrameLoop.polyDecodable_bool))))
        polyToBoard ([], [])).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := MonotoneThreeSatInstance) x with
  | none => simp [monotoneThreeSatDec, heyawakeDec, hx, bitDecode_bitEncode,
      WellFormed, rows]
  | some i =>
    simp only [monotoneThreeSatDec, heyawakeDec, hx, Option.elim_some,
      bitDecode_bitEncode]
    exact decide_eq_decide.mpr (toBoard_correct i)

end MetaMathlibExt.Complexity.NPComplete.Heyawake
