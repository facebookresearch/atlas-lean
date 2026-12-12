# Binary terminal-free non-erasing pattern inclusion

Let $\Sigma$ consist of two letters. Given terminal-free patterns $U,V$, it is undecidable whether $L_{NE}(U)\subseteq L_{NE}(V)$. The patterns are nonempty words of variables; each variable is replaced by a nonempty word over $\Sigma$, with no other constraint. Saarela proves undecidability even with variable alphabets of sizes $2560$ for $U$ and $2562$ for $V$.

## Depends on

- [Pattern](pattern.md)
- [Non-erasing pattern language](non-erasing-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Binary non-erasing pattern inclusion with bounded variable alphabets](bounded-variable-binary-pattern-inclusion.md)
- [Reducing binary non-erasing inclusion to terminal-free inclusion](binary-pattern-inclusion-terminal-elimination.md)

## Sources

- Aleksi Saarela, [“Hardness Results for Constant-Free Pattern Languages and Word Equations”](https://doi.org/10.4230/LIPIcs.ICALP.2020.140), ICALP 2020, §2 (input alphabets) and §3, Corollary 12 and its proof from Theorems 3 and 11.
- Dirk Nowotka and Max Wiedenhöft, [CPM 2025](https://doi.org/10.4230/LIPIcs.CPM.2025.4), §3, Theorem 10, p. 4:9 (the unrestricted variable-alphabet statement).
