# Unique-candidate syndrome decoder

Given a binary $h\times n$ check matrix $H$, a
finite set $T$ of allowed error words and received word $y$, retain those $e\in T$ satisfying
$He=Hy$. Return $y-e$ if exactly one candidate remains, and report failure otherwise. The sum
used in the successful branch simply extracts the sole element; no tie is broken arbitrarily.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §6.5, Exercise 6.4, p. 129, asks for linear-code achievability without prescribing a decoder. The unique-candidate syndrome search with failure on a tie is defined here.
