# A transition table for one tape

Given tape symbols and a label type with a distinguished initial label, a Post–Turing machine is a table indexed by a label and the symbol currently read. Each entry either halts the machine or supplies the next label and one instruction: move one cell to the left, move one cell to the right, or write a specified symbol.

Source: Mathlib, [`Turing.TM0.Machine`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/PostTuringMachine.lean#L133 "Turing.TM0.Machine").
