/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GameOfLife.IOComposition
public import CSLibExt.Computability.Machines.GameOfLife.IOPorts

/-!
# Concrete spatial and temporal interfaces for Life circuits

Gate tiles occupy 150 by 150 cells, with their centres on the even sites of the
75-cell coordinate lattice. Port regions are 12 by 12 cells. North/south ports exchange
lightweight spaceships at generation 29 of each 60-generation period; east/west ports
exchange them at generation 59.

## References

* [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
  `gol_circuitScript.sml`, `circuit_run_def`][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife

/-- The four directions in the original circuit coordinate system, whose vertical axis
increases southwards. -/
inductive Direction where
  | north | south | east | west
  deriving DecidableEq, Repr

/-- Displacement to the next tile centre, in 75-cell coordinate units. -/
def Direction.offset : Direction → Point
  | .north => ![0, -1]
  | .south => ![0, 1]
  | .east => ![1, 0]
  | .west => ![-1, 0]

/-- North/south ports use the early exchange phase. -/
def Direction.vertical : Direction → Bool
  | .north | .south => true
  | .east | .west => false

/-- A port position, direction, and Boolean stream, indexed by 60-generation ticks. -/
structure Port where
  position : Point
  direction : Direction
  value : ℕ → Bool

/-- Possibly infinitely many ports. -/
abbrev Ports := Set Port

/-- A half-open integer rectangle. -/
def box (origin : Point) (width height : ℕ) : State :=
  {p | origin 0 ≤ p 0 ∧ p 0 < origin 0 + width ∧
    origin 1 ≤ p 1 ∧ p 1 < origin 1 + height}

/-- The physical cells covered by a set of gate tile centres. -/
def baseArea (area : Set Point) : State :=
  ⋃ p ∈ area, box (75 • p - ![75, 75]) 150 150

/-- The physical region reserved for one port. -/
def ioBox (p : Point) : State := box (75 • p - ![6, 6]) 12 12

/-- The union of all port regions in a given family. -/
def ioArea (ports : Ports) : State := ⋃ p ∈ ports, ioBox p.position

/-- The ports in one of the two directional phases. -/
def phasePorts (ports : Ports) (vertical : Bool) : Ports :=
  {p | p ∈ ports ∧ p.direction.vertical = vertical}

/-- The region temporarily cut out of the base area during a directional phase. -/
def ioCutout (inputs outputs : Ports) (vertical : Bool) : State :=
  ioArea (phasePorts inputs vertical ∪ phasePorts outputs (!vertical))

/-- The permitted influence region changes at the half-period boundary. -/
def circuitArea (area : Set Point) (inputs outputs : Ports) (n : ℕ) : State :=
  let early := decide (n % 60 < 30)
  (baseArea area \ ioCutout inputs outputs early) ∪ ioCutout inputs outputs (!early)

/-- Ports checked or replaced at this generation; all other generations exchange nothing. -/
def activePorts (ports : Ports) (n : ℕ) : Ports :=
  if n % 60 = 29 then phasePorts ports true else
    if n % 60 = 59 then phasePorts ports false else ∅

/-- The nine live cells of the original lightweight spaceship at each port orientation.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
`gol_simScript.sml`, `io_gate`][myreenCarneiro2025GolFormalization]. -/
def lwssLocal : Direction → Finset Point
  | .east => {![5, 1], ![8, 1], ![9, 2], ![5, 3], ![9, 3],
      ![6, 4], ![7, 4], ![8, 4], ![9, 4]}
  | .west => {![0, 5], ![1, 5], ![2, 5], ![3, 5], ![0, 6],
      ![4, 6], ![0, 7], ![1, 8], ![4, 8]}
  | .north => {![2, 0], ![3, 0], ![4, 0], ![1, 1], ![4, 1],
      ![4, 2], ![4, 3], ![1, 4], ![3, 4]}
  | .south => {![6, 5], ![8, 5], ![5, 6], ![5, 7], ![5, 8],
      ![8, 8], ![5, 9], ![6, 9], ![7, 9]}

/-- One port's spaceship, present exactly when its current tick's stream value is true. -/
def lwssAt (p : Port) (n : ℕ) : State :=
  if p.value (n / 60) then
    translate (75 • p.position - ![5, 5]) (lwssLocal p.direction : Set Point)
  else ∅

/-- Spaceships inserted or checked at this generation's active ports. -/
def ioContent (ports : Ports) (n : ℕ) : State := ⋃ p ∈ activePorts ports n, lwssAt p n

/-- The original circuit interface, with concrete port geometry and exchange phases. -/
def circuitModifiers (area : Set Point) (inputs outputs : Ports) : Modifiers := fun n =>
  { area := circuitArea area inputs outputs n
    deletions := ioArea (activePorts outputs n)
    insertions := ioContent inputs n
    assertArea := ioArea (activePorts outputs n)
    assertContent := ioContent outputs n }

/-- Geometric and stream consistency obligations for the original circuit interfaces. -/
structure CircuitWellFormed (area : Set Point) (inputs outputs : Ports) : Prop where
  even_centres : ∀ p ∈ area, p 0 % 2 = 0 ∧ p 1 % 2 = 0
  inputs_unique : ∀ a ∈ inputs, ∀ b ∈ inputs, a.position = b.position → a = b
  outputs_unique : ∀ a ∈ outputs, ∀ b ∈ outputs, a.position = b.position → a = b
  shared_direction : ∀ a ∈ inputs, ∀ b ∈ outputs,
    a.position = b.position → a.direction = b.direction
  input_receiver : ∀ p ∈ inputs, p.position + p.direction.offset ∈ area
  output_sender : ∀ p ∈ outputs, p.position - p.direction.offset ∈ area
  internal_input : ∀ p ∈ inputs, p.position - p.direction.offset ∈ area → p ∈ outputs
  internal_output : ∀ p ∈ outputs, p.position + p.direction.offset ∈ area → p ∈ inputs

/-- An unbounded circuit execution together with its spatial interface obligations.

Source: [Myreen and Carneiro, *Verified compilation into Conway’s Game of Life*,
`gol_circuitScript.sml`,
`circuit_run_def`][myreenCarneiro2025GolFormalization]. -/
def CircuitRun (area : Set Point) (inputs outputs : Ports) (s : State) : Prop :=
  Run (circuitModifiers area inputs outputs) s ∧ CircuitWellFormed area inputs outputs

/-- When every output is also the identical input, all port replacements can be cleared. -/
theorem circuitModifiers_canClear (area : Set Point) (ports : Ports) (n : ℕ) :
    (circuitModifiers area ports ports n).CanClear := ⟨rfl, rfl⟩

/-- A closed concrete circuit has ordinary Game of Life evolution for every finite prefix.
All original port assertions remain checked along that evolution. -/
theorem CircuitRun.closed {area : Set Point} {ports : Ports} {s : State}
    (h : CircuitRun area ports ports s) (k : ℕ) :
    ioSteps k (fun n => (circuitModifiers area ports ports n).clear) 0 s (step^[k] s) := by
  obtain ⟨t, ht⟩ := h.1.clear (circuitModifiers_canClear area ports) k
  have he := ioSteps_clear_eq_iterate k ht
  simpa only [he] using ht

end Cslib.Computability.GameOfLife
