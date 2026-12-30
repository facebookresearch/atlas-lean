# Feasibility of the basic integer program

Let $\mathbb I$ and $\mathbb A$ be well-formed finite relational structures over the same signature: every arity is at least $1$, each domain $\{0,\dots,n-1\}$ is nonempty ($n\ge1$), each structure lists one relation for each symbol, and every listed tuple has the arity of its symbol and entries in the domain. Then the basic integer program $\mathrm{IP}_{\mathbb A}(\mathbb I)$ of [The basic integer program for a homomorphism](basic-integer-program.md) has a $0/1$ solution if and only if there is a homomorphism $\mathbb I\to\mathbb A$, as defined in [Finite relational templates and the homomorphism problem CSP(A)](../../finite-domain-csp-dichotomy/finite-templates-and-csp-of-a.md).

## Sources

- Alberto Larrauri, “Ineffectiveness for Search and Undecidability of PCSP Meta-Problems,” FOCS 2025, doi:10.1109/FOCS63196.2025.00070 (not read; unverified); arXiv:2504.04639v4, §2, the sentence introducing equation (1), p. 6. The well-formedness conditions spell out the encoding of the structures used here.
