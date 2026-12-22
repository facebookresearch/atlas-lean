# The first square hit comes from the closest factor pair

For an odd positive integer $N$, choose the largest divisor $a\le\sqrt N$ and put $b=N/a$.
Starting from $s=1+\lfloor\sqrt{N-1}\rfloor=\lceil\sqrt N\rceil$, the least nonnegative
offset $j$ at which $(s+j)^2-N$ is a square is $(a+b)/2-s$. The square root at that hit is
$(b-a)/2$, so subtracting it from and adding it to the midpoint recovers $a$ and $b$.

## Sources

- B. Green, [*Part A Number Theory 2019*](https://people.maths.ox.ac.uk/greenbj/papers/numbertheory-2019.pdf), Oxford (2019), §5.2, pp. 29–30. The least-offset characterization is derived here from the factor-pair description.
