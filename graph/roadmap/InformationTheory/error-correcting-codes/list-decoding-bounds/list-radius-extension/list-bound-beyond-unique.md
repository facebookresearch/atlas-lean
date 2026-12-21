# Polynomial list budget beyond unique decoding

Fix a nonempty finite alphabet of size
$q$ with decidable equality and a finite code of positive length $n$. Assume each Hamming ball
of radius $e$ contains at most one codeword. Increasing the radius by any natural $s$ leaves
at most $(nq)^s$ codewords per ball. The statement concerns numbers of candidates, not the
running time of an algorithm.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.2, p. 151. The exercise asks for cap (qn)^c after c≥1 extra errors beyond unique decoding. Here it is proved with integer radii and also includes zero extra errors; the budget counts words, not operations.
