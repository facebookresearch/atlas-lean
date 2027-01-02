/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Machine.Control

/-! # Register code for reading the USTCON input tape

The parser keeps spans as pairs of physical input offsets with an exclusive end. Scans of
a framed payload double the stride. Only the current vertex has a variable stride: it is
either the source, a first endpoint, or a second endpoint. -/

@[expose] public section

namespace Cslib.Complexity.USTCON.Machine

open Cslib.Complexity.FOTC.Internal

/-- **Register address for the input walk.** The machine uses 48 binary register tapes. -/
abbrev Reg := Fin 48

/-- **Instruction block for the input walk.** A structured block operates on the 48 register
tapes, using only the input-head operations and fixed-width register instructions. -/
abbrev Block := Code 48

namespace Blocks

-- Register allocation: 0 stays zero, 1 and 2 hold their respective constants; 3 holds input
-- length, 4 edge count, 5 port, 6 current edge, 7 input-seek counter, 8 scanned bit.
-- Offsets: 9/10 vertex count, 11/12 edge list, 13/14 source, 15/16 target,
-- 17/18 current label (19 stride tag), 20/21 edge payload, 22/23 and 24/25 endpoints.
-- Registers 26–27 are block-scan scratch, 28–35 comparison scratch; 36–47 are loop counters.

/-- **No operation.** Branch to the continuation regardless of the scanned input symbol. -/
def nop : Block := .atom (fun yes _ => .inBranch yes yes yes)

/-- **Sequencing blocks.** Run the given instruction blocks from left to right. -/
def series : List Block → Block
  | [] => nop
  | [b] => b
  | b :: bs => .seq b (series bs)

/-- **Clear a register.** Write zero to the designated register. -/
def clear (a : Reg) : Block := .atom fun yes _ => .zero a yes

/-- **Increment or reject.** Increment a register, rejecting instead of wrapping on overflow. -/
def inc (a : Reg) : Block := .atom fun yes bad => .inc a yes bad

/-- **Copy a register.** Write the source register to the destination register. -/
def copy (a b : Reg) : Block := .atom fun yes _ => .copy a b yes

/-- **Read a random port register.** Fill the register's bit cells from successive fair coins. -/
def guess (a : Reg) : Block := .atom fun yes _ => .guess a yes

/-- **Halting verdict.** Accept or reject as indicated by the specified bit. -/
def stop (b : Bool) : Block := .atom fun _ _ => if b then .accept else .reject

/-- **Register equality branch.** Take the first exit just when the registers are equal. -/
def eqR (a b : Reg) : Op 48 := fun yes no => .eq a b yes no

/-- **Register order branch.** Take the first exit just when the first register is smaller. -/
def ltR (a b : Reg) : Op 48 := fun yes no => .lt a b yes no

/-- **Input-symbol test.** Take the first exit when the input head is not on a boundary. -/
def onData : Op 48 := fun yes no => .inBranch no yes yes

/-- **Move the input head by one cell.** True means move right and false means move left. -/
def move (right : Bool) : Block := .atom fun yes _ =>
  if right then .inMoveRight yes else .inMoveLeft yes

/-- **Advance by a fixed stride.** Increment the register the specified constant number of times. -/
def bump (k : ℕ) (a : Reg) : Block := series (List.replicate k (inc a))

/-- **Conditional guard.** Continue if the test takes its first exit, otherwise reject. -/
def guardR (test : Op 48) : Block := .branch test nop (stop false)

/-- **Random-access bit read by rescanning.** From the first input cell, advance to the given
zero-based offset, put the scanned bit in register 8, then return to the first cell. Reading
an end marker rejects. Register 7 counts input moves. -/
def readAt (addr : Reg) : Block := series [clear 7,
  .loop (ltR 7 addr) (series [move true, inc 7]),
  .branch onData (.branch (fun yes no => .inBranch no no yes) (copy 1 8) (clear 8)) (stop false),
  .loop onData (move false), move true]

/-- **Framed-block scanner.** For a field with the given start, exclusive end and constant
stride, return the physical offsets of its first payload bit and first cell after the frame.
Reject a missing terminator or a tag with no following payload bit. The exclusive end of the
resulting double-stride payload is also the start of the remaining field. -/
def splitFrame (start limit outStart outEnd : Reg) (stride : ℕ) : Block := series [
  copy start 26, copy start outStart, bump stride outStart, clear 27,
  .loop (eqR 27 0) (series [guardR (ltR 26 limit), readAt 26, bump stride 26,
    .branch (eqR 8 0) (copy 1 27) (series [guardR (ltR 26 limit), bump stride 26])]),
  copy 26 outEnd]

/-- **Initialization on nonempty input.** Start at the first bit with registers 1 and 2 zero.
If two is representable and the local loop fuel exceeds the input length, register 3 receives
the length, registers 1 and 2 receive one and two, and the head returns to the first bit.
On a one-bit input the registers hold only zero or one, so initializing two rejects. -/
def measureInput : Block := series [clear 3, .loop onData (series [inc 3, move true]),
  move false, .loop onData (move false), move true, inc 1, inc 2, inc 2]

/-- **Read the outer fields.** Split the vertex count, edge list and source frames; the target
is the remaining suffix. Register pairs 9/10 through 15/16 hold their physical extents. -/
def outerFields : Block := series [splitFrame 0 3 9 10 1, splitFrame 10 3 11 12 1,
  splitFrame 12 3 13 14 1, copy 14 15, copy 3 16]

/-- **Read one edge.** From the edge-list cursor in register 6, read its framed pair and the
first endpoint frame; the second endpoint is the rest of the pair. Advance register 6 to
the next edge. -/
def readEdge : Block := series [splitFrame 6 12 20 21 2, splitFrame 20 21 22 23 4,
  copy 23 24, copy 21 25, copy 21 6]

/-- **Validate and count every edge.** Start at the first edge, validate every entry with the
edge reader and store the number of entries in register 4. -/
def validateEdges : Block := series [clear 4, copy 11 6,
  .loop (ltR 6 12) (series [readEdge, inc 4])]

end Blocks
end Cslib.Complexity.USTCON.Machine
