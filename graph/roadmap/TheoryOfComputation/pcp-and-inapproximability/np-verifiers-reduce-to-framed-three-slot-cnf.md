# Finite-alphabet NP verifiers reduce to framed three-slot CNF satisfiability

An *NP verifier* consists of a polynomial bound $p$ on the length of a binary witness and a deterministic polynomial-time [finite-alphabet TM2](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md) machine computing a Boolean verdict on the pair $(x, w)$ encoded as $1^{|x|}0\,x\,w$; it *accepts* $x$ when some witness $w$ with $|w| \le p(|x|)$ gets verdict true. Let $L_{\mathrm{SAT}}$ be the set of binary words that are the canonical framed encoding of a satisfiable three-slot CNF, with the encoding of [Binary 3SAT gap reduction to simple translation unique games, as a statement](pcp-constructions/translation-unique-games-binary-sat-gap.md).

**Theorem.** For every such NP verifier $V$ there are a map $b_V$ from binary words to binary words and a finite-alphabet TM2 machine that computes $b_V$, from the raw input word to the raw output word, in time polynomial in the input length, such that for every binary word $x$, $V$ accepts $x$ if and only if $b_V(x) \in L_{\mathrm{SAT}}$.

## Expansion

This is the formal development's bridge from its verifier model to the input code of the unique-games reduction. A good expansion states its steps as pages:
- the tableau of a finite-alphabet TM2 verifier run, as a local constraint problem with fixed query slots (`canonicalVerifier`);
- its conversion to a CNF with clauses of three literals (`canonicalFormula_correct`);
- the binary renaming of variables (`BinaryEmbed.satisfiable_iff`);
- the bound on the printer machine's running time and its finite alphabets (`BinaryCNFPrinter.Family.computation`).

## Depends on

- [Finite-alphabet TM2 with binary input and output](../turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)
- [Binary 3SAT gap reduction to simple translation unique games, as a statement](pcp-constructions/translation-unique-games-binary-sat-gap.md)

## Sources

- Formal development in the openai/math repository at commit 3344da59, module `OAI.Computability.DirectedFeedback.Main`: the theorem `OAI.DirectedFeedback.CookLevin.NPTableau.binaryInput_correct` ($L_{\mathrm{SAT}}$ membership of `binaryInput V x` iff `V.Accepts x`), the computation `binaryComputation` with identity encodings, and `binaryComputation_finite`, [Main.lean, lines 1043–1059](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/DirectedFeedback/Main.lean#L1043-L1059). This library's maintainers checked the formal development containing them independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.
