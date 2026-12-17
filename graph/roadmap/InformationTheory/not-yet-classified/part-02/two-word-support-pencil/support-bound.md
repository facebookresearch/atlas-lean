# Support bound with exact projective defect

For a finite linear code over a field of size $q$, suppose $d$ is a lower bound on its minimum
distance and $u,v$ are independent codewords. Their support union $U$ has size at least
$d+\lceil d/q\rceil$. The sum of the $q+1$ directional excess weights over $d$ is exactly the
difference between $q|U|$ and $(q+1)d$, with no rounding in this second identity.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §23.7, Exercise 23.23, p. 451, asks for d+d/q at the actual distance d. Here any distance lower bound suffices, integrality gives d+ceil(d/q), and the unrounded defect q|U|−(q+1)d equals the summed directional excess.
