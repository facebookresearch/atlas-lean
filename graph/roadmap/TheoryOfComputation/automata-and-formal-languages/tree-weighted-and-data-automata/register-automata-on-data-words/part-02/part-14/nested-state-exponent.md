# Nested State Exponent

The polynomial $\mathrm{nestedStateExponent}(n) = n + 2n^2 + 2n(2R + 2) + 2R + 2(R + 2) + 4$,
where $R = \mathrm{nestedRegExponent}(n)$; `nestedDetStateBound_le_doublyExp` shows that
$2^{2^{\mathrm{nestedStateExponent}(n)}}$ bounds `nestedDetStateBound` for
$n = \mathrm{pairDimension}(q_1, r_1, q_2, r_2)$.
