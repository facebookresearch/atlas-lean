# Separated palette families

OpenAI's unrefereed formal development defines this notion as follows. Let $\mathcal F$ be a finite set of finite subsets of a color set, and let $s$ be a natural number. The family is **separated at level $s$** if

$$
|P\setminus Q|\ge s\qquad(P,Q\in\mathcal F,\ P\ne Q).
$$

The quantifier is over ordered pairs, so the requirement applies to $Q\setminus P$ as well. It does not require $P$ and $Q$ to be disjoint. In a palette stage each member of $\mathcal F$ has size $t$ and is contained in $[N]=\{0,\ldots,N-1\}$; uniform size is a separate input, not part of the definition of separation.

## Sources

- OpenAI's ten-proofs formal development at revision 94bc0feb, unrefereed.
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
