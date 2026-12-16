# Trim higher layers at the designated wire

For a circuit with one output, retain each
operation whose depth is at most the depth of that output. Keep the relative order of those
operations and reconnect their arguments and the output using their new indices. This need
not delete an unused gate on a shallow layer.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Pruning by the depth of the designated output wire is defined here.
