# Exact multinomial triangle count

For the length-$n$ binary graph at strict distance threshold $d$, sum over admissible mismatch
types. If $c_a$ is the count of bit pair $a$ in a type, then that type contributes
$n!/\prod_a c_a!$ ordered pairs per anchor. Multiplying the sum by $2^n$ counts all ordered
triangles, with the three positive-distance tests excluding coincidences.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Exercise 4.10(2), pp. 90–91 (exact type-count refinement).
