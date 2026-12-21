# Three simultaneous public bits compute parity of majorities

On any three binary words $x,y,z$ of the same length, each player writes the parity of the
coordinatewise AND of the two words they see. Adding all three messages modulo two gives the
answer for every input. The messages are single bits and no player needs their hidden word.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 12.18, p. 228, <https://theory.cs.princeton.edu/complexity/book.pdf>. The example states a three-bit bound. The messages proved correct here count precisely the columns with two visible ones.
