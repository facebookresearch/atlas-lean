# Common stuttering expansions preserve the configuration sequence

Fix a finite transition alphabet and the five markers of the segment code. For an infinite word $w$ over $2^{AP}$, a stuttering expansion of $w$ replaces each individual letter of $w$, in order, by a positive finite number of copies of that letter. If two stuttering expansions of the same $w$ are each infinite concatenations of configuration segments, then the $i$th segments of the two expansions encode the same transition label and the same two counter values for every integer $i\ge 1$. Their padding lengths need not agree.

## Depends on

- [Segment code for a two-counter configuration](counter-machine-configuration-segment.md)

## Proof depends on

None.

## Sources

- L. Bozzelli, A. Peron, and C. Sánchez, "Expressiveness and Decidability of Temporal Logics for Asynchronous Hyperproperties", CONCUR 2022, LIPIcs 243, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; arXiv:2207.02956v1, Section 2, definition of stuttering expansion, and Appendix 7.3, concluding observation in the proof of Theorem 3.6.
