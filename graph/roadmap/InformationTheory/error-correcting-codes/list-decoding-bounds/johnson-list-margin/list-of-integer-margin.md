# A finite integer test for lists of size at most length divided by margin

Fix a finite
length-$n$ code over an alphabet with decidable equality, with pairwise Hamming distance at
least $d\le n$. Fix $e\le n$ and a positive integer $h$. Write $t=\max\{n-e,0\}$ for the
required agreements and $D=\max\{n-d,0\}$ for the largest allowed pairwise agreement. If
$t>D$ and $nD+h\max\{t-D,0\}\le t^2$, every radius-$e$ ball contains at most
$\lfloor n/h\rfloor$ words of the code.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §7.6, Exercise 7.5(3)–(4), p. 152, asks for the one-coordinate margin bound $L\le n$. The integer condition yielding $L\le\lfloor n/h\rfloor$ for positive $h$ is proved here.
