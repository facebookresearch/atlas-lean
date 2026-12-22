# Catalytic Space: Randomness, Time and Matching

## Catalytic space classes

- [Deterministic catalytic space (CSPACE)](cspace.md)
- [Catalytic logspace (CL)](cl.md)
- [Functions in polynomial-time catalytic logspace (FCLP)](fclp.md)
- [Polynomial-time catalytic logspace (CLP)](clp.md)
- [Zero-error randomized catalytic logspace (CZPL)](czpl.md)
- [Zero-error polynomial-time catalytic logspace (CZPLP)](czplp.md)

## Inclusions

- [CLP is contained in CL](clp-subset-cl.md)
- [CLP is contained in P](clp-subset-p.md)
- [CLP is contained in CZPLP](clp-subset-czplp.md)
- [CZPLP is contained in CZPL](czplp-subset-czpl.md)
- [CZPLP is contained in ZPP](czplp-subset-zpp.md)

## Randomness, time and matching

- [The lossy coding problem LossyCode and the classes LOSSY[C]](lossy-code-problem-and-classes.md)
- [Agarwala–Mertz: isolating weights on the catalytic tape let CLP extend a maximum matching one edge at a time](isolating-weights-extend-matching-in-clp.md)
- [Buhrman et al.: a random catalytic content gives expected running time 2^{O(s)}, hence CL is in ZPP](random-catalytic-content-expected-runtime.md)
- [Cook–Li–Mertz–Pyne compress-or-compute: a long-running catalytic computation compresses its own tape](clmp-runtime-compress-or-compute.md)
- [Pyne: randomized space S runs in catalytic space with S work and S^2 catalytic cells, with a tradeoff](pyne-bpspace-in-small-catalytic-space.md)
- [Agarwala–Mertz: a non-isolated weight is redundant and can be erased from the catalytic tape](non-isolated-weight-is-redundant.md)
- [Cook–Li–Mertz–Pyne: randomized catalytic logspace is derandomized unconditionally (CBPL = CL)](clmp-cbpl-equals-cl.md)
- [Cook–Li–Mertz–Pyne: catalytic logspace and polynomial time are simultaneously achievable (CL ∩ P = CLP)](clmp-cl-cap-p-equals-clp.md)
- [Agarwala–Mertz: bipartite maximum matching is in polynomial-time catalytic logspace (MATCH ∈ CLP)](agarwala-mertz-bipartite-matching-in-clp.md)
- [Cook–Li–Mertz–Pyne: catalytic logspace equals zero-error polynomial-time catalytic logspace (CL = CZPLP)](clmp-cl-equals-czplp.md)
- [CL ⊆ P iff CL = CLP, and ZPP = P implies CL = CLP](cl-in-p-iff-cl-equals-clp.md)
- [Agarwala–Mertz: bipartite matching reduces to lossy coding for NC circuits and the isolation lemma is derandomized in CL](bipartite-matching-in-lossy-nc.md)
- [Cook–Li–Mertz–Pyne: catalytic logspace reduces to lossy coding (CL ⊆ LOSSY), so LOSSY = P implies CL = CLP](clmp-cl-in-lossy.md)

## Sources for the catalytic space classes

The zero-error convention here allows an empty answer with probability at most $1/2$ for each input and each initial catalytic string.

- [James Cook, Jiatu Li, Ian Mertz and Edward Pyne, *The Structure of Catalytic Space: Capturing Randomness and Time via Compression*, STOC 2025 (Sections 1.2–1.3, pp. 555–556; Definitions 2.1, 2.3 and 2.4, pp. 558–559)][cook2025catalytic] (not read; unverified).
- [Aryan Agarwala and Ian Mertz, *Bipartite Matching is in Catalytic Logspace*, arXiv:2504.09991v1, 2025 (Section 1.1, p. 2; Definitions 2.4 and 2.5, p. 8)][agarwala2025matching] (not read; unverified).

[cook2025catalytic]: https://dl.acm.org/doi/10.1145/3717823.3718112
[agarwala2025matching]: https://arxiv.org/abs/2504.09991v1
