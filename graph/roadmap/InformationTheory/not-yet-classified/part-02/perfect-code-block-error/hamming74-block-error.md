# Hamming (7,4) block error and its coefficient $21$

For each four-bit message, transmit
its length-seven encoding over the iid BSC and apply the Hamming syndrome decoder. Its word
error is exactly $1-(1-p)^7-7p(1-p)^6$ for every $p\in[0,1]$; the ratio to $p^2$ tends to
$21$ as $p\downarrow0$. This is a block error statement, not a bit error rate.

Independent support: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §1.7, Definition 1.7.3, p. 22; §6.2, pp. 116–117.
GRS identifies the binary (7,4,3) code as perfect and defines the independent crossover channel.
The seven-bit error polynomial, its coefficient 21 and the link to the concrete decoder are
proved here.

## Sources

- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge University Press (2003). The statement and proof here are this formalization's own.
