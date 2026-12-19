# Reducing binary non-erasing inclusion to terminal-free inclusion

Fix positive integers $m,n$ and a binary terminal alphabet. The non-erasing pattern-language inclusion problem for patterns over variable alphabets of sizes $m,n$ reduces in polynomial time to the same problem for terminal-free patterns over variable alphabets of sizes $\max\{m,n\}+6$ and $n+8$, respectively.

The input patterns $U,V$ may contain terminals. The output patterns $U',V'$ contain none, and $L_{NE}(U)\subseteq L_{NE}(V)$ if and only if $L_{NE}(U')\subseteq L_{NE}(V')$. Neither problem imposes regular or length constraints.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)
- [Polynomial-time many-one reduction](../../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Saarela's binary pattern construction](saarela-binary-pattern-construction.md)
- [Renaming variables in binary non-erasing patterns](binary-pattern-variable-renaming.md)

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2 (the input parameters) and §3, Theorem 11 and its proof from construction (1) and Lemmas 9–10.
