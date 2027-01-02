# Work alphabet of the dense-SAT verifier

The work alphabet is $G = \{0,1\} \sqcup (\{0,1\} \cup \{\#\})$, the disjoint union of the bits and the bits
together with a separator. Its elements are the left symbols $\mathrm{inl}(b)$ for a bit $b$, the right symbols
$\mathrm{inr}(b)$ for a bit $b$, and the separator $\#$. This is the alphabet of the pair encoding.

On the input stack, which initially holds the pair encoding of a formula and an assignment, the
assignment bits are right symbols $\mathrm{inr}(b)$; on its three other work stacks the verifier
stores formula and assignment bits as left symbols $\mathrm{inl}(b)$.
