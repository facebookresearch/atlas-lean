# Three-cell update

A marked centre writes and keeps the new state only for a stay
move or a left move against a left endpoint. An unmarked centre keeps its symbol and takes
the state of a head moving into it. On malformed windows a marked centre takes priority,
then an incoming head from the left. A halted head stays unchanged.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The local update, including its behaviour on malformed neighbourhoods, is defined here.
