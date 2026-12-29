# Turing machine tapes

For a symbol type with a distinguished blank, a tape consists of the symbol at the head and two finite lists modulo trailing blanks, one on each side of the head. Each side is read from the nearest cell outwards; beyond its recorded symbols it continues with blanks.

## Idea

Appending a blank at the far end of a side does not change the tape. Inserting a blank next to the head can change it by shifting later symbols away from the head.

## Statements

- [A focused cell and two blank-ended tails](a-focused-cell-and-two-blank-ended-tails.md) (`Turing.Tape`)
