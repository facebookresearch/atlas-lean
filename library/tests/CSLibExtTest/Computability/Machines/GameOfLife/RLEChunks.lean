/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.RLEScanChunks

open Cslib.Computability.GameOfLife
open RLE

namespace RLEChunksTests

-- Split the vertical blinker body as "bo$b" and "o$bo".
private def firstTokens : List Token := [.dead 1, .live 1, .rows 1, .dead 1]
private def secondTokens : List Token := [.live 1, .rows 1, .dead 1, .live 1]

private def firstRuns : List (Run 3 3) :=
  [⟨⟨1, by decide⟩, ⟨0, by decide⟩, 1, by decide, by decide⟩]

private def secondRuns : List (Run 3 3) :=
  [⟨⟨1, by decide⟩, ⟨1, by decide⟩, 1, by decide, by decide⟩,
   ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 1, by decide, by decide⟩]

private def blinkerRuns : List (Run 3 3) :=
  [⟨⟨1, by decide⟩, ⟨0, by decide⟩, 1, by decide, by decide⟩,
   ⟨⟨1, by decide⟩, ⟨1, by decide⟩, 1, by decide, by decide⟩,
   ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 1, by decide, by decide⟩]

private theorem firstPrefix :
    RLEChunks.Prefix 3 3 firstTokens 0 0 1 1 firstRuns := by
  exact .dead (by decide) (.live (by decide)
    (.rows (by decide) (.dead (by decide) (.nil 1 1))))

private theorem secondPrefix :
    RLEChunks.Prefix 3 3 secondTokens 1 1 2 2 secondRuns := by
  exact .live (by decide) (.rows (by decide)
    (.dead (by decide) (.live (by decide) (.nil 2 2))))

-- append must retain both the intermediate cursor and every live run.
private theorem joinedPrefix :
    RLEChunks.Prefix 3 3 (firstTokens ++ secondTokens) 0 0 2 2 blinkerRuns :=
  firstPrefix.append secondPrefix

example : decodeAt 3 3 (firstTokens ++ [.stop]) 0 0 = some firstRuns :=
  firstPrefix.decodeAt_stop

example : decodeAt 3 3 (secondTokens ++ [.stop]) 1 1 = some secondRuns :=
  secondPrefix.decodeAt_stop

example : decodeAt 3 3 (firstTokens ++ secondTokens ++ [.stop]) 0 0 =
    some blinkerRuns := joinedPrefix.decodeAt_stop

-- Supply our own literal certificate, without importing another test module.
private theorem characterPrefix :
    RLEScanChunks.Prefix "bo$bo$bo".toList 0 false 0 false
      (firstTokens ++ secondTokens) := by
  exact .dead (by decide) (.live (by decide) (.rows (by decide)
    (.dead (by decide) (.live (by decide) (.rows (by decide)
      (.dead (by decide) (.live (by decide) (.nil 0 false))))))))

example : decodeBody 3 3 "bo$bo$bo!" =
    some [⟨⟨1, by decide⟩, ⟨0, by decide⟩, 1, by decide, by decide⟩,
      ⟨⟨1, by decide⟩, ⟨1, by decide⟩, 1, by decide, by decide⟩,
      ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 1, by decide, by decide⟩] :=
  RLEScanChunks.decodeBody_of_prefix (by decide) characterPrefix joinedPrefix

end RLEChunksTests
