# Exact compiled gate count

With a finite library of single-bit-result, finite-arity
procedures calling only earlier bodies, compile a straight-line Boolean main circuit on $n$
inputs and $m$ outputs. Its NAND count is the sum over main lines of their recursively expanded
costs. Binary NAND ($\neg(a\land b)$) costs one, forwarding a wire costs zero, and each call
site pays for its body but not again for its already computed arguments.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The exact gate count of the compiled circuit is proved here.
