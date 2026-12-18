# SAT reduces to EVEN LENGTH PATH (directed)

The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: LaPaugh and Papadimitriou (1984) (not read; unverified);
Johnson (1982), problem [3] (not read; unverified). The reduction proved here does not follow their
transformation from DIRECTED SUBGRAPH HOMEOMORPHISM; it is derived here by composing the library's
SAT-to-3-COLOR reduction with a switch chain adapted from Fortune, Hopcroft, and Wyllie (1978),
Cornell TR 78-342, Lemmas 2 and 3 (pp. 6-8), and a parity-breaking bridge arc.
