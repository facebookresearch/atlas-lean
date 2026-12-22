# Elimination compiler

Given a finite, earlier-call-only library of finite-arity,
single-result Boolean procedures and a straight-line main circuit with $n$ input wires and
$m$ designated outputs, inline each call. The target is a straight-line circuit with the same
interface and only binary NAND gates ($\neg(a\land b)$). Actual arguments are wires, not
expressions to duplicate when used twice in a body.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The compiler passing actual wires into inlined bodies is defined here.
