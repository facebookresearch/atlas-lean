# Single-tape Post–Turing machines

Given tape symbols and a label type with a distinguished initial label, a Post–Turing machine is a table indexed by a label and the symbol currently read. Each entry either halts the machine or supplies the next label and one instruction: move one cell to the left, move one cell to the right, or write a specified symbol.

## Idea

Writing and moving are separate instructions in this model. A transition that would do both in another convention can be broken into stages with an intermediate label.

## Statements

- [A transition table for one tape](a-transition-table-for-one-tape.md) (`Turing.TM0.Machine`)
