# Equal spacing minimizes the chance of any reversal among three jittered packets

Three successive transmissions have independent unit-uniform delays. The first and second
nominal gaps are $a,b\in[0,1]$. Condition on the middle delay $u$: the adjacent-reversal
probabilities are $(1-a-u)_+$ and $(u-b)_+$. Their joint probability is $(1-a-b)_+^3/6$.
For a fixed total gap the joint correction is constant. Unequal spacing increases the chance
of at least one reversal by exactly $(a-b)^2/4$ over equal spacing with the same total gap.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise III.20, p. 334 (independent uniform coordinates). Proved here: consecutive arrival reversals and the exact cost of unequal transmission gaps. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
