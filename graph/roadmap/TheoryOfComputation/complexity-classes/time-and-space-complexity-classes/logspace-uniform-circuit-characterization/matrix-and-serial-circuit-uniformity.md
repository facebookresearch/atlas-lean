# Logspace conversion between matrix queries and serial gate lists

Let $(C_n)_{n\ge 0}$ be a polynomial-size family of single-output Boolean
circuits. Suppose its vertices are numbered in topological order, with the
output last. There is one vertex per named input, and fan-in is represented
by a set of predecessors, not a list with repetitions. A constant has no
predecessors. For each $C_n$ form the corresponding flat list in that order,
using its input numbers, constants, and NOT, AND and OR gates. For each
binary gate, put the two predecessor numbers in increasing order. In this
common circuit convention, the following conditions are equivalent:

- The family is adjacency-matrix logspace-uniform.
- Its flat lists are [log-space uniform](../uniform-circuit-family.md): from
  $1^n$ a logarithmic-space transducer can emit a word that decodes under the
  canonical bitstring decoder to the list of serial gate records.

The representations give the same output on every assignment. This is a
conversion for the stated numbering and gate conventions, not a claim that
an arbitrarily numbered directed acyclic graph can be topologically sorted
in logarithmic space. A general adjacency *list* also need not be an
already topologically ordered *gate list*.

## Proof sketch

From the matrix queries, enumerate the vertices. Read each label and scan
its incoming column in increasing vertex order to find its predecessors.
Output the corresponding kind and references as a framed record in the
serial list. Each index fits in logarithmic space. Natural-number fields
are binary and the record and list delimiters add only a fixed nesting
of frames, so each field can be written using logarithmic work space.

For the reverse direction, scan the declared transducer's output as it is
written, without saving the output tape. Count records for the size; find
one record for its kind and input label; for an edge, test whether the
source number occurs among the target record's gate references (not its
input number or constant value). The output mark is on the last record.
The framing is of fixed depth, and well-formed indices have logarithmic
binary length; a numeric field can be read with a bounded accumulator
without storing its entire spelling. The transducer has bounded input-head
positions and an append-only output, so the count of its work configurations
bounds the length of a halting run by a polynomial. Hence even a scan of the
whole output uses only logarithmically many counter bits. The same scan
allows length and indexed-bit queries on an emitted description: count to
its end or stop at the requested bit. In the reverse direction, query the
length and emit its bits in order. Input end markers and a write-only
stream are sufficient for these routines; no polynomial-time machine-model
comparison is used to infer a logspace bound.

## Depends on

- [Adjacency-matrix logspace uniformity](matrix-uniform-circuit-family.md)
- [Log-space uniform circuit families](../uniform-circuit-family.md)
- [Serial circuits](../serial-circuit.md)
- [Well-formed flat circuits](../well-formed-circuit.md)

## Proof depends on

- [Evaluation of a flat Boolean circuit](../circuit-eval.md)
- [Self-delimiting form of a bitstring](../../the-classes-p-np-and-conp/delimit.md)
- [Uniform constants for the exponential time-from-space bound](../../containments-between-time-and-space-classes/exists-exponential-time-bound.md)

## Sources

- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*,
  Cambridge University Press, 2009, [Chapter 6](https://doi.org/10.1017/CBO9780511804090.009),
  Definition 6.14, the representation observation on p. 112, and the
  matrix-to-list exercise on p. 121; [web draft of 2007-01-08](https://theory.cs.princeton.edu/complexity/book.pdf),
  Definition 4.14, Remark 6.6 and Chapter 6 Exercise 7. The latter
  compares graph encodings; the flat-list specialization here spells out
  the requisite numbering and the framing of the declared serial format.
