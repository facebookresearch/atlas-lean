# Retaining side information changes the strong data-processing recursion

On finite nonempty alphabets draw $B$, then $U$ given $B$, then $A$ given both. Generate
$W$ from $A$ through a channel chosen by $B$, independently of $U$ conditional on $(A,B)$.
Assume these probability tables are strictly positive. If every branch contracts relative
entropy between positive input laws by a common factor $c$, then
$I(U;B,W)\le(1-c)I(U;B)+c I(U;B,A)$. Logs are natural. The statement applies also when
one of the displayed informations vanishes; there is no division by information.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §33.3, (33.7) and its conditional-channel proof, p. 634. The display gives the conditional mutual-information contraction inequality for the channel in that section. The version in nats with finite positive rows, an observed side variable and bounded branch-specific contraction factors is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
