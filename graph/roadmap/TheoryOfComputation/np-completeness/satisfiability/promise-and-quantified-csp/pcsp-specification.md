# Pcsp specification

Promise constraint satisfaction for finite templates `A → B`: decision accepts
`X → A` and rejects `X ↛ B`, excluding `X → B` but `X ↛ A`; search produces
an actual `X → B` homomorphism when `X → A` is promised. Validating the output of
a total search procedure reduces decision to search and preserves polynomial time.
On the diagonal, the decision problem is exactly `cspDec A`.

Approximate graph colouring is `PCSP(K_k, K_c)` for `3 ≤ k ≤ c`, with the
decision and search versions obtained through `graphPcspInstance`. The added
isolated vertex preserves colourability and allows empty graphs. We follow the
prerequisite's conventions of nonempty relational domains and positive relation
arities; undecodable, malformed, or wrong-signature inputs are rejected.
Polynomial time uses the existing canonical bitstring encodings. Search procedures
are total, with correctness required only on promised inputs.

## Sources

- Libor Barto, Jakub Bulín, Andrei Krokhin and Jakub Opršal, "Algebraic approach to promise constraint satisfaction", Journal of the ACM 68(4) (2021), arXiv:1811.00970; Joshua Brakensiek and Venkatesan Guruswami, "Promise Constraint Satisfaction: Algebraic Structure and a Symmetric Boolean Dichotomy", ECCC TR16-183 (2016), arXiv:1704.01937.
