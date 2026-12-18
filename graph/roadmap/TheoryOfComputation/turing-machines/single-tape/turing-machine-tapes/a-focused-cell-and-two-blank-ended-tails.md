# A focused cell and two blank-ended tails

For a symbol type with a distinguished blank, a tape consists of the symbol at the head and two finite lists modulo trailing blanks, one on each side of the head. Each side is read from the nearest cell outwards; beyond its recorded symbols it continues with blanks.

Source: Mathlib, [`Turing.Tape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/TuringMachine/Tape.lean#L407 "Turing.Tape").
