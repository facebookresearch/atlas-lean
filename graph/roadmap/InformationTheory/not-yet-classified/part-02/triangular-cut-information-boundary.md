# Two symmetric one-bit cuts for triangular location and scale noise

The difference of two independent unit-uniform errors has a triangular density. Around
location zero and scale one, use upper-tail bits from cutoffs $t$ and $-t$, $0\lt t<1$.
Mix the two cutoff settings in proportions $w,1-w$. At fixed $t$ balanced allocation is
the unique maximizer of the location-scale information determinant. Unlike a design
with an interior optimal cutoff, the balanced determinant increases right up to the edge:
its supremum is $4$, not attained by any regular interior pair.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise III.20, p. 334 (independent uniform observations). Proved here: the interior tail integral and its derivatives, the best allocation between the cuts, and the sharp but unattained upper bound for the stated determinant. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
